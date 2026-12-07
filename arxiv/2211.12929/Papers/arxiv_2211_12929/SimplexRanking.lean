module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?",
   arXiv:2211.12929, https://arxiv.org/abs/2211.12929, DOI: https://doi.org/10.1063/5.0156226.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?"
("Parametric control of PageRank centrality rankings: a geometrical approach"),
arXiv:2211.12929 (v2), https://arxiv.org/abs/2211.12929, DOI: 10.1063/5.0156226,
Chaos 33, 083152 (2023). Original paper copyright (c) 2022 Gonzalo Contreras-Aso,
Regino Criado, Miguel Romance, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12929.Preliminaries
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex Barycenter, Bisecting Hyperplanes, and the Geometric Ranking Control Engine

Formalization of the geometric ranking-control machinery on the open probability simplex
$\Delta_n = \{x \in \mathbb{R}_+^n \mid \|x\|_1 = 1\}$ from Section 3.2 and Section 4 of
G. Contreras-Aso, R. Criado, and M. Romance, *Can the PageRank centrality be manipulated to obtain
any desired ranking?* (`arXiv:2211.12929v2`).

We formalize:
1. **Ranking Equivalence and Node Permutations**:
   - The positive affine-scaling and shift equivalence relation `RankingEquiv`
     ($\pi_1 \sim \pi_2 \iff \exists \alpha > 0, \exists \beta \ge -\min_i (\pi_2)_i,
     \pi_1 = \alpha(\pi_2 + \beta e)$) proved reflexive, symmetric, and transitive on nonnegative
     centrality vectors, together with pairwise order equivalence `SameRanking`.
   - Weak and strict node-ordering predicates `OrdersNodesBy` and `StrictlyOrdersNodesBy` with
     respect to a permutation $\sigma \in S_n$.
2. **Simplex Barycenter, Bisecting Hyperplanes, Ranking Chambers, and $\ell_1$-Closeness**:
   - The simplex barycenter `simplexBarycenter` ($\tilde{e} = \frac{1}{n} e$), bridged to
     Mathlib's `Convexity.StdSimplex.barycenter`, and its uniqueness in its ranking class.
   - The $\binom{n}{2}$ bisecting hyperplanes `bisectingHyperplane`
     ($\mathcal{H}_n^{i,j} =
     \mathrm{span}_{\mathbb{R}}(\{\tilde{e}\} \cup \{e_k \mid k \neq i, j\})$)
     and their characterization $x \in \mathcal{H}_n^{i,j} \iff x_i = x_j$.
   - The $n!$ strict ranking chambers `rankingChamber σ`, proved nonempty, pairwise disjoint, and
     partitioning $\Delta_n \setminus \bigcup_{i \neq j} \mathcal{H}_n^{i,j}$.
   - The $\ell_1$-closeness ranking theorem (`l1Norm_sub_single_eq_two_mul_one_sub` and
     `l1Norm_sub_single_le_iff`).
3. **General Ranking Control Characterization Engine**:
   - The achievable centrality cone `IsAchievableCentrality`, the barycenter criterion
     `isAchievableCentrality_simplexBarycenter_iff`, the Lagrange–Chebyshev double-sum identity
     `two_mul_card_mul_sum_mul_eq`, and full equivalences between universal ranking
     controllability and the maximum column-sum bound $\max_j \sum_i M_{ij} < \gamma^{-1}$.

## Main declarations

- `Papers.arxiv_2211_12929.RankingEquiv`, `Papers.arxiv_2211_12929.RankingEquiv.refl`,
  `Papers.arxiv_2211_12929.RankingEquiv.symm`, `Papers.arxiv_2211_12929.RankingEquiv.trans`,
  `Papers.arxiv_2211_12929.SameRanking`, `Papers.arxiv_2211_12929.OrdersNodesBy`,
  `Papers.arxiv_2211_12929.StrictlyOrdersNodesBy`.
- `Papers.arxiv_2211_12929.simplexBarycenter`,
  `Papers.arxiv_2211_12929.simplexBarycenter_eq_stdSimplex_barycenter`,
  `Papers.arxiv_2211_12929.bisectingHyperplane`,
  `Papers.arxiv_2211_12929.mem_bisectingHyperplane_iff`,
  `Papers.arxiv_2211_12929.rankingChamber`,
  `Papers.arxiv_2211_12929.rankingChamber_nonempty`,
  `Papers.arxiv_2211_12929.disjoint_rankingChamber`,
  `Papers.arxiv_2211_12929.iUnion_rankingChamber_eq`,
  `Papers.arxiv_2211_12929.l1Norm_sub_single_le_iff`.
- `Papers.arxiv_2211_12929.IsAchievableCentrality`,
  `Papers.arxiv_2211_12929.isAchievableCentrality_simplexBarycenter_iff`,
  `Papers.arxiv_2211_12929.two_mul_card_mul_sum_mul_eq`,
  `Papers.arxiv_2211_12929.exists_isAchievableCentrality_sameRanking_iff`,
  `Papers.arxiv_2211_12929.exists_isAchievableCentrality_strictlyOrdersNodesBy_iff`,
  `Papers.arxiv_2211_12929.exists_isAchievableCentrality_ordersNodesBy_iff`.

## Source correspondence

- `monoplex.tex`, Section 3.2:
  - Eq. (III.9) (`\label{equivalence}`, lines 130–135): `RankingEquiv`, `SameRanking`,
    `RankingEquiv.sameRanking`.
  - Problem 3.9, Eq. (III.12) (lines 175–182), Figure 3, and
    Remark 3.10 (lines 205–207): `OrdersNodesBy`, `StrictlyOrdersNodesBy`, `simplexBarycenter`,
    `bisectingHyperplane`, `mem_bisectingHyperplane_iff`, `rankingChamber`,
    `iUnion_rankingChamber_eq`, `l1Norm_sub_single_le_iff`.
  - Eq. (III.13) (`\label{eq-rankingcenter}`, lines 212–216) and Theorem 3.11
    (`\label{thm:ranking}`, Eq. `\label{eq-necessary}`, lines 220–233):
    `isAchievableCentrality_simplexBarycenter_iff`,
    `exists_isAchievableCentrality_sameRanking_iff`,
    `exists_isAchievableCentrality_strictlyOrdersNodesBy_iff`,
    `exists_isAchievableCentrality_ordersNodesBy_iff`.
- `biplex.tex`, Section 4:
  - Eq. (IV.8) (`\label{eq-rankingcenter-biplex}`, lines 78–82) and Theorem 4.4
    (`\label{thm:biplex}`, Eq. `\label{eq-necessaryBiplex}`, lines 85–90):
    instantiated via `IsAchievableCentrality`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_12929

open Matrix

@[expose] public section

/-! ### 1. Ranking Equivalence Relation and Permutation Node Orderings -/

section RankingEquiv

variable {V : Type*}

/-- Positive affine-scaling and shift equivalence relation on centrality score vectors:
$\pi_1 \sim \pi_2$ if and only if there exist $\alpha > 0$ and $\beta \ge -\min_i (\pi_2)_i$
(i.e. $\forall i, -(\pi_2)_i \le \beta$) such that $\pi_1 = \alpha(\pi_2 + \beta e)$. -/
def RankingEquiv (π₁ π₂ : V → ℝ) : Prop :=
  ∃ α > (0 : ℝ), ∃ β : ℝ, (∀ i, -π₂ i ≤ β) ∧ π₁ = α • (π₂ + fun _ ↦ β)

/-- Definitional unfolding of `RankingEquiv`. -/
theorem rankingEquiv_def (π₁ π₂ : V → ℝ) :
    RankingEquiv π₁ π₂ ↔
      ∃ α > (0 : ℝ), ∃ β : ℝ, (∀ i, -π₂ i ≤ β) ∧ π₁ = α • (π₂ + fun _ ↦ β) :=
  Iff.rfl

@[simp, grind =]
theorem rankingEquiv_iff {π₁ π₂ : V → ℝ} :
    RankingEquiv π₁ π₂ ↔
      ∃ α > (0 : ℝ), ∃ β : ℝ, (∀ i, -π₂ i ≤ β) ∧ π₁ = α • (π₂ + fun _ ↦ β) :=
  Iff.rfl

/-- Any nonnegative centrality vector is ranking-equivalent to itself ($\alpha = 1, \beta = 0$). -/
theorem RankingEquiv.refl {π : V → ℝ} (hπ : ∀ i, 0 ≤ π i) : RankingEquiv π π := by
  refine ⟨1, one_pos, 0, fun i ↦ neg_nonpos.mpr (hπ i), ?_⟩
  ext i
  simp

/-- Symmetry of `RankingEquiv` on nonnegative centrality vectors. -/
theorem RankingEquiv.symm {π₁ π₂ : V → ℝ} (hπ₂ : ∀ i, 0 ≤ π₂ i) (h : RankingEquiv π₁ π₂) :
    RankingEquiv π₂ π₁ := by
  rcases h with ⟨α, hα, β, -, rfl⟩
  refine ⟨α⁻¹, inv_pos.mpr hα, -(α * β), fun i ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hmul : 0 ≤ α * π₂ i := mul_nonneg hα.le (hπ₂ i)
    linarith
  · ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp
    ring

/-- Transitivity of `RankingEquiv` on nonnegative centrality vectors. -/
theorem RankingEquiv.trans {π₁ π₂ π₃ : V → ℝ} (hπ₁ : ∀ i, 0 ≤ π₁ i)
    (h₁₂ : RankingEquiv π₁ π₂) (h₂₃ : RankingEquiv π₂ π₃) : RankingEquiv π₁ π₃ := by
  rcases h₁₂ with ⟨α₁, hα₁, β₁, -, h1⟩
  rcases h₂₃ with ⟨α₂, hα₂, β₂, -, h2⟩
  have h13 : ∀ i, π₁ i = (α₁ * α₂) * (π₃ i + (β₂ + β₁ / α₂)) := by
    intro i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi1 hi2
    rw [hi1, hi2]
    have hα₂_ne : α₂ ≠ 0 := hα₂.ne'
    field_simp
    ring
  refine ⟨α₁ * α₂, mul_pos hα₁ hα₂, β₂ + β₁ / α₂, fun i ↦ ?_, ?_⟩
  · have hnn : 0 ≤ (α₁ * α₂) * (π₃ i + (β₂ + β₁ / α₂)) := h13 i ▸ hπ₁ i
    have hsum : 0 ≤ π₃ i + (β₂ + β₁ / α₂) :=
      nonneg_of_mul_nonneg_right hnn (mul_pos hα₁ hα₂)
    linarith
  · ext i
    simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using h13 i

/-- Positive affine-scaling and shift equivalence preserves all pairwise weak inequalities between
node scores. -/
theorem RankingEquiv.le_iff_le {π₁ π₂ : V → ℝ} (h : RankingEquiv π₁ π₂) (i j : V) :
    π₁ i ≤ π₁ j ↔ π₂ i ≤ π₂ j := by
  rcases h with ⟨α, hα, β, -, rfl⟩
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_le_mul_iff_right₀ hα, add_le_add_iff_right]

/-- Positive affine-scaling and shift equivalence preserves all pairwise strict inequalities
between node scores. -/
theorem RankingEquiv.lt_iff_lt {π₁ π₂ : V → ℝ} (h : RankingEquiv π₁ π₂) (i j : V) :
    π₁ i < π₁ j ↔ π₂ i < π₂ j :=
  lt_iff_lt_of_le_iff_le (h.le_iff_le j i)

/-- Two centrality vectors induce the same ranking of nodes if they satisfy the same pairwise
weak inequalities across all pairs of vertices. -/
def SameRanking (π₁ π₂ : V → ℝ) : Prop :=
  ∀ i j : V, π₁ i ≤ π₁ j ↔ π₂ i ≤ π₂ j

/-- Definitional unfolding of `SameRanking`. -/
theorem sameRanking_def (π₁ π₂ : V → ℝ) :
    SameRanking π₁ π₂ ↔ ∀ i j : V, π₁ i ≤ π₁ j ↔ π₂ i ≤ π₂ j :=
  Iff.rfl

@[simp, grind =]
theorem sameRanking_iff {π₁ π₂ : V → ℝ} :
    SameRanking π₁ π₂ ↔ ∀ i j : V, π₁ i ≤ π₁ j ↔ π₂ i ≤ π₂ j :=
  Iff.rfl

/-- Reflexivity of `SameRanking`. -/
theorem SameRanking.refl (π : V → ℝ) : SameRanking π π :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameRanking`. -/
theorem SameRanking.symm {π₁ π₂ : V → ℝ} (h : SameRanking π₁ π₂) : SameRanking π₂ π₁ :=
  fun i j ↦ (h i j).symm

/-- Transitivity of `SameRanking`. -/
theorem SameRanking.trans {π₁ π₂ π₃ : V → ℝ}
    (h₁₂ : SameRanking π₁ π₂) (h₂₃ : SameRanking π₂ π₃) : SameRanking π₁ π₃ :=
  fun i j ↦ (h₁₂ i j).trans (h₂₃ i j)

/-- Vectors with the same ranking satisfy the same pairwise strict inequalities. -/
theorem SameRanking.lt_iff_lt {π₁ π₂ : V → ℝ} (h : SameRanking π₁ π₂) (i j : V) :
    π₁ i < π₁ j ↔ π₂ i < π₂ j :=
  lt_iff_lt_of_le_iff_le (h j i)

/-- Vectors with the same ranking have the same pairwise score ties. -/
theorem SameRanking.eq_iff_eq {π₁ π₂ : V → ℝ} (h : SameRanking π₁ π₂) (i j : V) :
    π₁ i = π₁ j ↔ π₂ i = π₂ j := by
  rw [le_antisymm_iff, le_antisymm_iff, h i j, h j i]

/-- Positive affine-scaling and shift equivalence implies `SameRanking`. -/
theorem RankingEquiv.sameRanking {π₁ π₂ : V → ℝ} (h : RankingEquiv π₁ π₂) :
    SameRanking π₁ π₂ :=
  fun i j ↦ h.le_iff_le i j

/-- A centrality vector $\pi : \mathrm{Fin}\, n \to \mathbb{R}$ orders the nodes weakly according to
a permutation $\sigma \in S_n$ if $\pi(\sigma(i)) \le \pi(\sigma(j))$ whenever $i \le j$. -/
def OrdersNodesBy {n : ℕ} (π : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j → π (σ i) ≤ π (σ j)

/-- Definitional unfolding of `OrdersNodesBy`. -/
theorem ordersNodesBy_def {n : ℕ} (π : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    OrdersNodesBy π σ ↔ ∀ i j : Fin n, i ≤ j → π (σ i) ≤ π (σ j) :=
  Iff.rfl

@[simp, grind =]
theorem ordersNodesBy_iff {n : ℕ} {π : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} :
    OrdersNodesBy π σ ↔ ∀ i j : Fin n, i ≤ j → π (σ i) ≤ π (σ j) :=
  Iff.rfl

/-- A centrality vector $\pi : \mathrm{Fin}\, n \to \mathbb{R}$ strictly orders the nodes according
to a permutation $\sigma \in S_n$ if $\pi(\sigma(i)) < \pi(\sigma(j))$ whenever $i < j$. -/
def StrictlyOrdersNodesBy {n : ℕ} (π : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → π (σ i) < π (σ j)

/-- Definitional unfolding of `StrictlyOrdersNodesBy`. -/
theorem strictlyOrdersNodesBy_def {n : ℕ} (π : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    StrictlyOrdersNodesBy π σ ↔ ∀ i j : Fin n, i < j → π (σ i) < π (σ j) :=
  Iff.rfl

@[simp, grind =]
theorem strictlyOrdersNodesBy_iff {n : ℕ} {π : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} :
    StrictlyOrdersNodesBy π σ ↔ ∀ i j : Fin n, i < j → π (σ i) < π (σ j) :=
  Iff.rfl

/-- Strict node ordering along a permutation $\sigma$ implies weak node ordering along $\sigma$. -/
theorem StrictlyOrdersNodesBy.ordersNodesBy {n : ℕ} {π : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : StrictlyOrdersNodesBy π σ) : OrdersNodesBy π σ :=
  StrictMono.monotone h

/-- Two vectors with the same ranking strictly order nodes along identical permutations. -/
theorem SameRanking.strictlyOrdersNodesBy_iff {n : ℕ} {π₁ π₂ : Fin n → ℝ}
    (h : SameRanking π₁ π₂) (σ : Equiv.Perm (Fin n)) :
    StrictlyOrdersNodesBy π₁ σ ↔ StrictlyOrdersNodesBy π₂ σ :=
  forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ h.lt_iff_lt (σ i) (σ j)

end RankingEquiv

/-! ### 2. Simplex Barycenter, Bisecting Hyperplanes, Ranking Chambers, and `ℓ¹` Closeness -/

section SimplexBarycenter

/-- The barycenter $\tilde{e} = \frac{1}{|V|} e$ of the standard probability simplex on $V$. -/
noncomputable def simplexBarycenter (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ)⁻¹

/-- Definitional formula for `simplexBarycenter`. -/
theorem simplexBarycenter_def (V : Type*) [Fintype V] :
    simplexBarycenter V = fun _ ↦ (Fintype.card V : ℝ)⁻¹ :=
  rfl

variable {V : Type*} [Fintype V]

@[simp, grind =]
theorem simplexBarycenter_apply (i : V) :
    simplexBarycenter V i = (Fintype.card V : ℝ)⁻¹ :=
  rfl

/-- Bridge to Mathlib's `Convexity.StdSimplex.barycenter`. -/
theorem simplexBarycenter_eq_stdSimplex_barycenter [Nonempty V] :
    simplexBarycenter V = ⇑(Convexity.StdSimplex.barycenter (K := ℝ) (M := V)).weights := by
  ext i
  rw [simplexBarycenter_apply, Convexity.StdSimplex.weights_barycenter_apply]

/-- Every coordinate of the simplex barycenter on a nonempty vertex set is strictly positive. -/
theorem simplexBarycenter_pos [Nonempty V] (i : V) : 0 < simplexBarycenter V i := by
  simp [Fintype.card_pos]

/-- The coordinates of the simplex barycenter on a nonempty vertex set sum to $1$. -/
theorem sum_simplexBarycenter [Nonempty V] : ∑ i : V, simplexBarycenter V i = 1 := by
  simp [Fintype.card_ne_zero]

/-- The simplex barycenter on a nonempty finite vertex set lies in `posSimplex V`. -/
theorem simplexBarycenter_mem_posSimplex [Nonempty V] :
    simplexBarycenter V ∈ posSimplex V :=
  mem_posSimplex_iff.mpr ⟨simplexBarycenter_pos, sum_simplexBarycenter⟩

/-- Any constant vector on a finite vertex set whose coordinates sum to $1$ equals the simplex
barycenter. -/
theorem eq_simplexBarycenter_of_sum_eq_one_of_const {π : V → ℝ}
    (hsum : ∑ i, π i = 1) (hconst : ∀ i j, π i = π j) :
    π = simplexBarycenter V := by
  ext i
  have hsum_eq : ∑ j : V, π j = (Fintype.card V : ℝ) * π i := by
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [simplexBarycenter_apply]
  exact eq_inv_of_mul_eq_one_right (hsum_eq.symm.trans hsum)

/-- Any normalized vector having the same ranking as the simplex barycenter equals the simplex
barycenter. -/
theorem eq_simplexBarycenter_of_sum_eq_one_of_sameRanking {π : V → ℝ}
    (hsum : ∑ i, π i = 1) (hrank : SameRanking π (simplexBarycenter V)) :
    π = simplexBarycenter V :=
  eq_simplexBarycenter_of_sum_eq_one_of_const hsum fun i j ↦
    (hrank.eq_iff_eq i j).mpr (by simp)

/-- For any probability vector $x$ (in particular $x \in \Delta_n$), the $\ell_1$ distance from
$x$ to the $i$-th simplex vertex $e_i$ equals $2(1 - x_i)$. -/
theorem l1Norm_sub_single_eq_two_mul_one_sub [DecidableEq V] {x : V → ℝ} (hx : IsProbVec x)
    (i : V) :
    l1Norm (x - Pi.single i (1 : ℝ)) = 2 * (1 - x i) := by
  let e : V → ℝ := Pi.single i (1 : ℝ)
  change l1Norm (x - e) = 2 * (1 - x i)
  rw [l1Norm_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : V ↦ |(x - e) k|) (Finset.mem_univ i)
  rw [← hsplit]
  have hi : |(x - e) i| = 1 - x i := by
    simp only [Pi.sub_apply, e, Pi.single_eq_same]
    rw [abs_of_nonpos (sub_nonpos.mpr (hx.le_one i)), neg_sub]
  have hrest : (∑ k ∈ Finset.univ.erase i, |(x - e) k|) = 1 - x i := by
    have hcongr : (∑ k ∈ Finset.univ.erase i, |(x - e) k|) = ∑ k ∈ Finset.univ.erase i, x k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [e, Pi.single_eq_of_ne hki, abs_of_nonneg (hx.nonneg k)]
    rw [hcongr]
    have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    linarith [hx.sum_eq_one]
  rw [hi, hrest]
  ring

/-- Node ranking via $\ell_1$-closeness to simplex vertices: for any probability vector $x$,
vertex $e_i$ is $\ell_1$-closer to $x$ than vertex $e_j$ if and only if $x_j \le x_i$. -/
theorem l1Norm_sub_single_le_iff [DecidableEq V] {x : V → ℝ} (hx : IsProbVec x) (i j : V) :
    l1Norm (x - Pi.single i (1 : ℝ)) ≤ l1Norm (x - Pi.single j (1 : ℝ)) ↔ x j ≤ x i := by
  rw [l1Norm_sub_single_eq_two_mul_one_sub hx i, l1Norm_sub_single_eq_two_mul_one_sub hx j]
  constructor <;> intro h <;> linarith

end SimplexBarycenter

section BisectingHyperplane

/-- The bisecting hyperplane $\mathcal{H}_n^{i,j}$ spanned by the simplex barycenter $\tilde{e}$
and the standard basis vectors $e_k$ for $k \neq i, j$. -/
noncomputable def bisectingHyperplane (V : Type*) [Fintype V] [DecidableEq V] (i j : V) :
    Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ
    (insert (simplexBarycenter V) {v : V → ℝ | ∃ k : V, k ≠ i ∧ k ≠ j ∧ v = Pi.single k 1})

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Definitional formula for `bisectingHyperplane`. -/
theorem bisectingHyperplane_def (i j : V) :
    bisectingHyperplane V i j =
      Submodule.span ℝ (insert (simplexBarycenter V)
        {v : V → ℝ | ∃ k : V, k ≠ i ∧ k ≠ j ∧ v = Pi.single k 1}) :=
  rfl

/-- The simplex barycenter lies in every bisecting hyperplane $\mathcal{H}_n^{i,j}$. -/
theorem simplexBarycenter_mem_bisectingHyperplane (i j : V) :
    simplexBarycenter V ∈ bisectingHyperplane V i j :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- A vector $x \in \mathbb{R}^V$ lies in the bisecting hyperplane $\mathcal{H}_n^{i,j}$ if and
only if its $i$-th and $j$-th coordinates are equal ($x_i = x_j$). -/
theorem mem_bisectingHyperplane_iff [Nonempty V] (i j : V) (x : V → ℝ) :
    x ∈ bisectingHyperplane V i j ↔ x i = x j := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | ⟨k, hki, hkj, rfl⟩)
      · simp
      · simp [Pi.single_eq_of_ne' hki, Pi.single_eq_of_ne' hkj]
    · rfl
    · intro y₁ y₂ _ _ hy₁ hy₂
      simp [hy₁, hy₂]
    · intro c y _ hy
      simp [hy]
  · intro h_eq
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let w : V → ℝ := x - (x i * (Fintype.card V : ℝ)) • simplexBarycenter V
    have hw_apply : ∀ k : V, w k = x k - x i := by
      intro k
      simp [w, hcard]
    have hw_decomp : w = ∑ k : V, w k • (Pi.single k (1 : ℝ) : V → ℝ) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    have hw_mem : w ∈ bisectingHyperplane V i j := by
      rw [hw_decomp]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        simp [hw_apply]
      · by_cases hkj : k = j
        · subst hkj
          simp [hw_apply, h_eq]
        · refine Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ?_))
          exact ⟨k, hki, hkj, rfl⟩
    have hx_decomp : x = w + (x i * (Fintype.card V : ℝ)) • simplexBarycenter V :=
      (sub_add_cancel x _).symm
    rw [hx_decomp]
    exact Submodule.add_mem _ hw_mem
      (Submodule.smul_mem _ _ (simplexBarycenter_mem_bisectingHyperplane i j))

/-- The open ranking chamber in $\Delta_n$ associated with a permutation $\sigma \in S_n$:
the set of strictly positive probability vectors strictly ordered by $\sigma$. -/
def rankingChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x ∈ posSimplex (Fin n) | StrictlyOrdersNodesBy x σ}

/-- Definitional formula for `rankingChamber`. -/
theorem rankingChamber_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rankingChamber σ = {x ∈ posSimplex (Fin n) | StrictlyOrdersNodesBy x σ} :=
  rfl

@[simp, grind =]
theorem mem_rankingChamber_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n → ℝ} :
    x ∈ rankingChamber σ ↔ IsPosProbVec x ∧ StrictlyOrdersNodesBy x σ :=
  Iff.rfl

/-- Every strict ranking chamber `rankingChamber σ` on a nonempty simplex (`[NeZero n]`) is
nonempty. -/
theorem rankingChamber_nonempty {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (rankingChamber σ).Nonempty := by
  let r : Fin n → ℝ := fun i ↦ ((σ.symm i : ℕ) : ℝ) + 1
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i ↦ by
    dsimp [r]
    positivity
  let S : ℝ := ∑ i : Fin n, r i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hr_pos i) Finset.univ_nonempty
  refine ⟨fun i ↦ r i / S, ⟨fun i ↦ div_pos (hr_pos i) hS, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self hS.ne']
  · intro i j hij
    refine div_lt_div_of_pos_right ?_ hS
    dsimp [r]
    simp only [Equiv.symm_apply_apply, add_lt_add_iff_right, Nat.cast_lt]
    exact hij

/-- Every strictly monotone function on `Fin n` satisfies `k ≤ f k` for all `k`. -/
private lemma le_apply_of_strictMono_fin {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (k : Fin n) : k ≤ f k := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    induction k using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih =>
      have hlt : f i.castSucc < f i.succ := hf Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

/-- Distinct permutations $\sigma_1 \neq \sigma_2 \in S_n$ determine disjoint ranking chambers. -/
theorem disjoint_rankingChamber {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} (h : σ₁ ≠ σ₂) :
    Disjoint (rankingChamber σ₁) (rankingChamber σ₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply h
  have hmono : ∀ (τ₁ τ₂ : Equiv.Perm (Fin n)),
      StrictlyOrdersNodesBy x τ₁ → StrictlyOrdersNodesBy x τ₂ →
      StrictMono (fun a : Fin n ↦ τ₁.symm (τ₂ a)) := by
    intro τ₁ τ₂ hτ₁ hτ₂ a b hab
    by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hgt
    · exact ne_of_lt hab (τ₂.injective (τ₁.symm.injective heq.symm))
    · have h1 := hτ₁ (τ₁.symm (τ₂ b)) (τ₁.symm (τ₂ a)) hgt
      simp only [Equiv.apply_symm_apply] at h1
      exact lt_asymm (hτ₂ a b hab) h1
  have hf : StrictMono (fun a : Fin n ↦ σ₁.symm (σ₂ a)) := hmono σ₁ σ₂ hx₁.2 hx₂.2
  have hg : StrictMono (fun a : Fin n ↦ σ₂.symm (σ₁ a)) := hmono σ₂ σ₁ hx₂.2 hx₁.2
  ext k
  have h1 : k ≤ σ₁.symm (σ₂ k) := le_apply_of_strictMono_fin hf k
  have h2 : σ₁.symm (σ₂ k) ≤ k := by
    simpa using le_apply_of_strictMono_fin hg (σ₁.symm (σ₂ k))
  have heq : σ₁.symm (σ₂ k) = k := le_antisymm h2 h1
  exact congr_arg Fin.val (σ₁.symm_apply_eq.mp heq).symm

/-- The $n!$ strict ranking chambers `rankingChamber σ` partition the complement in $\Delta_n$ of
the union of all bisecting hyperplanes $\mathcal{H}_n^{i,j}$ ($i \neq j$). -/
theorem iUnion_rankingChamber_eq {n : ℕ} [NeZero n] :
    (⋃ σ : Equiv.Perm (Fin n), rankingChamber σ) =
      posSimplex (Fin n) \ ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j),
        (bisectingHyperplane (Fin n) i j : Set (Fin n → ℝ)) := by
  ext x
  simp only [Set.mem_iUnion, mem_rankingChamber_iff, Set.mem_sdiff, mem_posSimplex_iff,
    SetLike.mem_coe, mem_bisectingHyperplane_iff, not_exists]
  constructor
  · rintro ⟨σ, hx, hstrict⟩
    refine ⟨hx, fun i j hij hEq ↦ ?_⟩
    have hneq : σ.symm i ≠ σ.symm j := fun heq ↦ hij (σ.symm.injective heq)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have h := hstrict (σ.symm i) (σ.symm j) hlt
      simp only [Equiv.apply_symm_apply] at h
      exact h.ne hEq
    · have h := hstrict (σ.symm j) (σ.symm i) hgt
      simp only [Equiv.apply_symm_apply] at h
      exact h.ne hEq.symm
  · rintro ⟨hx, hdistinct⟩
    refine ⟨Tuple.sort x, hx, fun i j hij ↦ ?_⟩
    have hle : x (Tuple.sort x i) ≤ x (Tuple.sort x j) := Tuple.monotone_sort x hij.le
    have hne : Tuple.sort x i ≠ Tuple.sort x j := fun h ↦ hij.ne ((Tuple.sort x).injective h)
    exact lt_of_le_of_ne hle (hdistinct (Tuple.sort x i) (Tuple.sort x j) hne)

end BisectingHyperplane

/-! ### 3. Lagrange–Chebyshev Sum Identity and the General Ranking Control Engine -/

section RankingControlEngine

variable {V : Type*} [Fintype V]

/-- A vector $\pi \in \mathbb{R}^V$ is an achievable centrality vector for transition matrix $M$
and damping factor $\gamma$ if $\pi$ lies in the open probability simplex ($\pi_i > 0$ and
$\sum_i \pi_i = 1$) and satisfies the componentwise positivity condition
$\gamma (\pi^T M)_j < \pi_j$ for every node $j$. -/
def IsAchievableCentrality (M : Matrix V V ℝ) (γ : ℝ) (π : V → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ ∀ j, γ * (π ᵥ* M) j < π j

/-- Definitional unfolding of `IsAchievableCentrality`. -/
theorem isAchievableCentrality_def (M : Matrix V V ℝ) (γ : ℝ) (π : V → ℝ) :
    IsAchievableCentrality M γ π ↔
      (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ ∀ j, γ * (π ᵥ* M) j < π j :=
  Iff.rfl

@[simp, grind =]
theorem isAchievableCentrality_iff {M : Matrix V V ℝ} {γ : ℝ} {π : V → ℝ} :
    IsAchievableCentrality M γ π ↔
      (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ ∀ j, γ * (π ᵥ* M) j < π j :=
  Iff.rfl

/-- The simplex barycenter $\tilde{e}$ is an achievable centrality vector for $(M, \gamma)$ with
$\gamma > 0$ if and only if every column sum of $M$ is strictly less than $\gamma^{-1}$. -/
theorem isAchievableCentrality_simplexBarycenter_iff [Nonempty V] {M : Matrix V V ℝ} {γ : ℝ}
    (hγ : 0 < γ) :
    IsAchievableCentrality M γ (simplexBarycenter V) ↔ ∀ j : V, ∑ i : V, M i j < γ⁻¹ := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  simp only [isAchievableCentrality_iff, simplexBarycenter_pos, implies_true,
    sum_simplexBarycenter, true_and]
  refine forall_congr' fun j ↦ ?_
  have hvec : (simplexBarycenter V ᵥ* M) j = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, M i j := by
    simp [vecMul, dotProduct, ← Finset.mul_sum]
  rw [hvec, simplexBarycenter_apply, ← mul_assoc, mul_comm γ, mul_assoc,
    mul_lt_iff_lt_one_right hinv_pos, ← mul_inv_cancel₀ hγ.ne', mul_lt_mul_iff_right₀ hγ]

/-- The simplex barycenter $\tilde{e}$ is an achievable centrality vector for $(M, \gamma)$ with
$\gamma > 0$ if and only if the maximum column sum of $M$ is strictly less than $\gamma^{-1}$. -/
theorem isAchievableCentrality_simplexBarycenter_iff_sup'_lt [Nonempty V]
    {M : Matrix V V ℝ} {γ : ℝ} (hγ : 0 < γ) :
    IsAchievableCentrality M γ (simplexBarycenter V) ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : V, M i j) < γ⁻¹ := by
  rw [isAchievableCentrality_simplexBarycenter_iff hγ, Finset.sup'_lt_iff]
  simp

/-- The Lagrange–Chebyshev double-sum identity on a finite index type $V$:
$2 |V| \sum_i c_i \pi_i = 2 (\sum_i c_i)(\sum_i \pi_i) + \sum_{k, m} (c_k - c_m)(\pi_k - \pi_m)$. -/
theorem two_mul_card_mul_sum_mul_eq (c π : V → ℝ) :
    2 * (Fintype.card V : ℝ) * (∑ i : V, c i * π i) =
      2 * (∑ i : V, c i) * (∑ i : V, π i) +
        ∑ k : V, ∑ m : V, (c k - c m) * (π k - π m) := by
  have h_expand :
      (∑ k : V, ∑ m : V, (c k - c m) * (π k - π m)) =
        (∑ k : V, ∑ m : V, (c k * π k + c m * π m)) -
          (∑ k : V, ∑ m : V, (c k * π m + c m * π k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have h_diag :
      (∑ k : V, ∑ m : V, (c k * π k + c m * π m)) =
        2 * (Fintype.card V : ℝ) * (∑ i : V, c i * π i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    ring
  have h_cross :
      (∑ k : V, ∑ m : V, (c k * π m + c m * π k)) =
        2 * (∑ i : V, c i) * (∑ i : V, π i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h_expand, h_diag, h_cross]
  ring

/-- Chebyshev's antitone sum inequality consequence: if $\sum_i c_i \le 0$, $\sum_i \pi_i \ge 0$,
and $c, \pi$ are oppositely ordered on all pairs ($(c_k - c_m)(\pi_k - \pi_m) \le 0$), then
$\sum_i c_i \pi_i \le 0$. -/
theorem sum_mul_le_zero_of_sum_le_zero_of_antitone_pair [Nonempty V] {c π : V → ℝ}
    (hc : ∑ i, c i ≤ 0) (hπ : 0 ≤ ∑ i, π i)
    (hanti : ∀ k m : V, (c k - c m) * (π k - π m) ≤ 0) :
    ∑ i : V, c i * π i ≤ 0 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_pos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) := mul_pos zero_lt_two hcard
  have h_term1 : 2 * (∑ i : V, c i) * (∑ i : V, π i) ≤ 0 := by
    have h2c : 2 * (∑ i : V, c i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos zero_le_two hc
    exact mul_nonpos_of_nonpos_of_nonneg h2c hπ
  have h_term2 : (∑ k : V, ∑ m : V, (c k - c m) * (π k - π m)) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun m _ ↦ hanti k m
  have h_prod : 2 * (Fintype.card V : ℝ) * (∑ i : V, c i * π i) ≤ 0 := by
    rw [two_mul_card_mul_sum_mul_eq]
    linarith
  exact nonpos_of_mul_nonpos_right h_prod hcard_pos

/-- If every column sum of $M$ is strictly less than $\gamma^{-1}$, then any positive target score
vector $r : V \to \mathbb{R}$ is ranking-equivalent to an achievable centrality vector $\pi$
obtained by perturbing the simplex barycenter toward the normalized target vector. -/
theorem exists_isAchievableCentrality_rankingEquiv_of_forall_colSum_lt [Nonempty V]
    {M : Matrix V V ℝ} {γ : ℝ} (hγ : 0 < γ) (hcol : ∀ j : V, ∑ i : V, M i j < γ⁻¹)
    {r : V → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ π : V → ℝ, IsAchievableCentrality M γ π ∧ RankingEquiv π r := by
  let S : ℝ := ∑ i : V, r i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  let u : V → ℝ := fun i ↦ r i / S
  have hu_pos : ∀ i : V, 0 < u i := fun i ↦ div_pos (hr i) hS
  have hu_sum : ∑ i : V, u i = 1 := by
    dsimp [u]
    rw [← Finset.sum_div, div_self hS.ne']
  let e : V → ℝ := simplexBarycenter V
  have he : IsAchievableCentrality M γ e :=
    (isAchievableCentrality_simplexBarycenter_iff hγ).mpr hcol
  have he_gap : ∀ j : V, 0 < e j - γ * (e ᵥ* M) j := fun j ↦ sub_pos.mpr (he.2.2 j)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ e j - γ * (e ᵥ* M) j
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ he_gap j
  have hδ_le : ∀ j : V, δ ≤ e j - γ * (e ᵥ* M) j := fun j ↦
    Finset.inf'_le (fun k ↦ e k - γ * (e ᵥ* M) k) (Finset.mem_univ j)
  let B : ℝ :=
    max 1 (Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ |(e j - γ * (e ᵥ* M) j) - (u j - γ * (u ᵥ* M) j)|)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB_ge : ∀ j : V, (e j - γ * (e ᵥ* M) j) - (u j - γ * (u ᵥ* M) j) ≤ B := by
    intro j
    refine le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _))
    exact Finset.le_sup'
      (fun k ↦ |(e k - γ * (e ᵥ* M) k) - (u k - γ * (u ᵥ* M) k)|) (Finset.mem_univ j)
  let ε : ℝ := min (1 / 2) (δ / (2 * B))
  have hε_pos : 0 < ε :=
    lt_min (div_pos one_pos zero_lt_two) (div_pos hδ_pos (mul_pos zero_lt_two hB_pos))
  have hε_lt_one : 0 < 1 - ε := by
    have hle : ε ≤ 1 / 2 := min_le_left _ _
    linarith
  have hεB_lt : ε * B < δ := by
    have hle : ε ≤ δ / (2 * B) := min_le_right _ _
    have hmul : ε * B ≤ (δ / (2 * B)) * B := mul_le_mul_of_nonneg_right hle hB_pos.le
    have hsimp : (δ / (2 * B)) * B = δ / 2 := by
      have hB_ne : B ≠ 0 := hB_pos.ne'
      field_simp
    linarith
  let π : V → ℝ := fun i ↦ (1 - ε) * e i + ε * u i
  refine ⟨π, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact add_pos (mul_pos hε_lt_one (simplexBarycenter_pos i)) (mul_pos hε_pos (hu_pos i))
  · dsimp [π]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_simplexBarycenter, hu_sum]
    ring
  · intro j
    have hvec : (π ᵥ* M) j = (1 - ε) * (e ᵥ* M) j + ε * (u ᵥ* M) j := by
      simp only [π, vecMul, dotProduct]
      have h_term :
          (∑ i : V, ((1 - ε) * e i + ε * u i) * M i j) =
            (∑ i : V, (1 - ε) * (e i * M i j)) + ∑ i : V, ε * (u i * M i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h_term, ← Finset.mul_sum, ← Finset.mul_sum]
    have h_diff :
        π j - γ * (π ᵥ* M) j =
          (e j - γ * (e ᵥ* M) j) -
            ε * ((e j - γ * (e ᵥ* M) j) - (u j - γ * (u ᵥ* M) j)) := by
      dsimp [π]
      rw [hvec]
      ring
    have h_mul :
        ε * ((e j - γ * (e ᵥ* M) j) - (u j - γ * (u ᵥ* M) j)) ≤ ε * B :=
      mul_le_mul_of_nonneg_left (hB_ge j) hε_pos.le
    linarith [hδ_le j]
  · refine ⟨ε / S, div_pos hε_pos hS, (1 - ε) * S * (Fintype.card V : ℝ)⁻¹ / ε, ?_, ?_⟩
    · intro i
      have h_nonpos : -r i ≤ 0 := neg_nonpos.mpr (hr i).le
      have h_nonneg : 0 ≤ (1 - ε) * S * (Fintype.card V : ℝ)⁻¹ / ε := by
        have hcard_pos : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ :=
          inv_nonneg.mpr (Nat.cast_nonneg _)
        positivity
      exact le_trans h_nonpos h_nonneg
    · ext i
      simp only [π, e, u, simplexBarycenter_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hS_ne : S ≠ 0 := hS.ne'
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      field_simp
      ring

/-- If every column sum of $M$ is strictly less than $\gamma^{-1}$, then for any target vector
$r : V \to \mathbb{R}$ there exists an achievable centrality vector $\pi$ inducing the same node
ranking as $r$. -/
theorem exists_isAchievableCentrality_sameRanking_of_forall_colSum_lt [Nonempty V]
    {M : Matrix V V ℝ} {γ : ℝ} (hγ : 0 < γ) (hcol : ∀ j : V, ∑ i : V, M i j < γ⁻¹)
    (r : V → ℝ) :
    ∃ π : V → ℝ, IsAchievableCentrality M γ π ∧ SameRanking π r := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let r' : V → ℝ := fun i ↦ r i - m + 1
  have hr'_pos : ∀ i : V, 0 < r' i := by
    intro i
    have hm : m ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
    dsimp [r']
    linarith
  have hr'_same : SameRanking r' r := by
    intro i j
    dsimp [r']
    constructor <;> intro h <;> linarith
  rcases exists_isAchievableCentrality_rankingEquiv_of_forall_colSum_lt hγ hcol hr'_pos with
    ⟨π, hπ, hequiv⟩
  exact ⟨π, hπ, hequiv.sameRanking.trans hr'_same⟩

/-- Universal ranking controllability equivalence: every target ranking vector
$r : V \to \mathbb{R}$ is inducible by an achievable centrality vector for $(M, \gamma)$ if and
only if every column sum of $M$ is strictly less than $\gamma^{-1}$. -/
theorem exists_isAchievableCentrality_sameRanking_iff [Nonempty V]
    {M : Matrix V V ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (∀ r : V → ℝ, ∃ π : V → ℝ, IsAchievableCentrality M γ π ∧ SameRanking π r) ↔
      ∀ j : V, ∑ i : V, M i j < γ⁻¹ := by
  constructor
  · intro hall
    rcases hall (simplexBarycenter V) with ⟨π, hπ, hrank⟩
    have h_eq : π = simplexBarycenter V :=
      eq_simplexBarycenter_of_sum_eq_one_of_sameRanking hπ.2.1 hrank
    rw [h_eq] at hπ
    exact (isAchievableCentrality_simplexBarycenter_iff hγ).mp hπ
  · intro hcol r
    exact exists_isAchievableCentrality_sameRanking_of_forall_colSum_lt hγ hcol r

/-- Necessity of the column-sum bound from weak permutation ranking controllability on `Fin n`. -/
private lemma forall_colSum_lt_of_forall_perm_ordersNodesBy {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hall : ∀ σ : Equiv.Perm (Fin n),
      ∃ π : Fin n → ℝ, IsAchievableCentrality M γ π ∧ OrdersNodesBy π σ) :
    ∀ j : Fin n, ∑ i : Fin n, M i j < γ⁻¹ := by
  intro j
  by_contra h_not_lt
  have hcol_ge : γ⁻¹ ≤ ∑ i : Fin n, M i j := le_of_not_gt h_not_lt
  let c : Fin n → ℝ := fun i ↦ (if i = j then (1 : ℝ) else 0) - γ * M i j
  have hc_sum : ∑ i : Fin n, c i ≤ 0 := by
    have h_split :
        ∑ i : Fin n, c i =
          (∑ i : Fin n, if i = j then (1 : ℝ) else 0) - γ * ∑ i : Fin n, M i j := by
      dsimp [c]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h_one : (∑ i : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by
      simp
    have h_mul : 1 ≤ γ * ∑ i : Fin n, M i j := by
      rw [← mul_inv_cancel₀ hγ.ne']
      exact mul_le_mul_of_nonneg_left hcol_ge hγ.le
    linarith
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ -c i)
  have hσ_anti : ∀ a b : Fin n, a ≤ b → c (σ b) ≤ c (σ a) := by
    intro a b hab
    have h_mono := Tuple.monotone_sort (fun i ↦ -c i) hab
    exact neg_le_neg_iff.mp h_mono
  rcases hall σ with ⟨π, hπ, hord⟩
  have hanti : ∀ k m : Fin n, (c k - c m) * (π k - π m) ≤ 0 := by
    intro k m
    rcases le_total (σ.symm k) (σ.symm m) with hle | hle
    · have hc_le : c m ≤ c k := by
        simpa [σ] using hσ_anti (σ.symm k) (σ.symm m) hle
      have hπ_le : π k ≤ π m := by
        simpa [σ] using hord (σ.symm k) (σ.symm m) hle
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_le) (sub_nonpos.mpr hπ_le)
    · have hc_le : c k ≤ c m := by
        simpa [σ] using hσ_anti (σ.symm m) (σ.symm k) hle
      have hπ_le : π m ≤ π k := by
        simpa [σ] using hord (σ.symm m) (σ.symm k) hle
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc_le) (sub_nonneg.mpr hπ_le)
  have hπ_sum_nonneg : 0 ≤ ∑ i : Fin n, π i := by
    rw [hπ.2.1]
    exact zero_le_one
  have h_le_zero : ∑ i : Fin n, c i * π i ≤ 0 :=
    sum_mul_le_zero_of_sum_le_zero_of_antitone_pair hc_sum hπ_sum_nonneg hanti
  have h_eval : ∑ i : Fin n, c i * π i = π j - γ * (π ᵥ* M) j := by
    have h_step :
        (∑ i : Fin n, c i * π i) =
          (∑ i : Fin n, if i = j then π i else 0) - γ * ∑ i : Fin n, π i * M i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((if i = j then (1 : ℝ) else 0) - γ * M i j) * π i =
        (if i = j then π i else 0) - γ * (π i * M i j)
      split_ifs <;> ring
    rw [h_step]
    simp [vecMul, dotProduct]
  have h_pos : 0 < π j - γ * (π ᵥ* M) j := sub_pos.mpr (hπ.2.2 j)
  linarith

/-- Strict permutation ranking controllability theorem: every strict node permutation
$\sigma \in S_n$ is inducible by an achievable centrality vector for $(M, \gamma)$ with
$\gamma > 0$ if and only if the maximum column sum of $M$ is strictly less than $\gamma^{-1}$. -/
theorem exists_isAchievableCentrality_strictlyOrdersNodesBy_iff {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (∀ σ : Equiv.Perm (Fin n),
      ∃ π : Fin n → ℝ, IsAchievableCentrality M γ π ∧ StrictlyOrdersNodesBy π σ) ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, M i j) < γ⁻¹ := by
  rw [Finset.sup'_lt_iff]
  constructor
  · intro hall j _
    refine forall_colSum_lt_of_forall_perm_ordersNodesBy hγ (fun σ ↦ ?_) j
    rcases hall σ with ⟨π, hπ, hstrict⟩
    exact ⟨π, hπ, hstrict.ordersNodesBy⟩
  · intro hcol σ
    have hcol' : ∀ j : Fin n, ∑ i : Fin n, M i j < γ⁻¹ := fun j ↦ hcol j (Finset.mem_univ j)
    let r : Fin n → ℝ := fun i ↦ ((σ.symm i : Fin n) : ℕ)
    have hr_strict : StrictlyOrdersNodesBy r σ := by
      intro i j hij
      dsimp [r]
      simp [hij]
    rcases exists_isAchievableCentrality_sameRanking_of_forall_colSum_lt hγ hcol' r with
      ⟨π, hπ, hrank⟩
    exact ⟨π, hπ, (hrank.strictlyOrdersNodesBy_iff σ).mpr hr_strict⟩

/-- Weak permutation ranking controllability theorem: every node permutation $\sigma \in S_n$ is
weakly inducible by an achievable centrality vector for $(M, \gamma)$ with $\gamma > 0$ if and
only if the maximum column sum of $M$ is strictly less than $\gamma^{-1}$. -/
theorem exists_isAchievableCentrality_ordersNodesBy_iff {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (∀ σ : Equiv.Perm (Fin n),
      ∃ π : Fin n → ℝ, IsAchievableCentrality M γ π ∧ OrdersNodesBy π σ) ↔
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, M i j) < γ⁻¹ := by
  rw [← exists_isAchievableCentrality_strictlyOrdersNodesBy_iff hγ]
  constructor
  · intro hall
    have hcol := forall_colSum_lt_of_forall_perm_ordersNodesBy hγ hall
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : Fin n, M i j) < γ⁻¹ :=
      (Finset.sup'_lt_iff _).mpr fun j _ ↦ hcol j
    exact (exists_isAchievableCentrality_strictlyOrdersNodesBy_iff hγ).mpr hsup
  · intro hall σ
    rcases hall σ with ⟨π, hπ, hstrict⟩
    exact ⟨π, hπ, hstrict.ordersNodesBy⟩

end RankingControlEngine

end

end Papers.arxiv_2211_12929
