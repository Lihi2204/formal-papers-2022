module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Path Recommendation Horizon and System-Optimal Flow Formulation

This module formalizes the discrete-continuous recommendation time horizon, the fibered path index
set, path-share simplex constraints, flow-share coupling, and redundancy elimination for the
system-optimal passenger flow problem from Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen,
and Jinhua Zhao, *Robust Path Recommendations During Public Transit Disruptions Under Demand
Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **Recommendation time horizon** (`Papers.arxiv_2201_01437`): `recommendationPeriod`,
  `recommendationPeriod_zero`, `recommendationPeriod_succ`, `recommendationPeriod_nonempty`,
  `pairwise_disjoint_recommendationPeriod`, `iUnion_recommendationPeriod`,
  `existsUnique_mem_recommendationPeriod`.
- **Path index set and fibered sums** (`Papers.arxiv_2201_01437`): `PathIndex`, `mkPathIndex`,
  `sum_pathIndex`, `card_pathIndex`, `card_pathIndex_eq_mul_sum`.
- **Valid path shares and simplex geometry** (`Papers.arxiv_2201_01437`): `ValidPathShares`,
  `validPathShares_iff_sum_eq_one_and_nonneg`, `exists_validPathShares_iff`,
  `convex_setOf_validPathShares`, `isClosed_setOf_validPathShares`,
  `isCompact_setOf_validPathShares`.
- **Flow-share coupling and optimal flow formulation** (`Papers.arxiv_2201_01437`):
  `flowOfShares`, `OptimalFlowFeasible`, `OptimalFlowFeasible.sum_flow_eq_demand`,
  `optimalFlowFeasible_iff_validPathShares_and_eq`, `isMinOn_optimalFlow_iff`,
  `optimalFlowFeasible_and_isMinOn_iff`, `sharesOfFlow`, `validPathShares_sharesOfFlow`,
  `flowOfShares_sharesOfFlow`, `sharesOfFlow_flowOfShares`, `validPathSharesEquivFeasibleFlows`.

## Source correspondence

- `main.tex`, Section 3.2 (Problem description, lines 285–311):
  - Line 289 (recommendation periods $h_0 = \{T_s + \eta\}$ and
    $h_t = (T_s + \eta + (t - 1)\tau, T_s + \eta + t\tau]$ partitioning
    $[T_s + \eta, T_s + \eta + H\tau]$): `recommendationPeriod`,
    `pairwise_disjoint_recommendationPeriod`, `iUnion_recommendationPeriod`,
    `existsUnique_mem_recommendationPeriod`.
  - Lines 293–297 (OD demand conservation $\sum_{r \in R_k} f_{hkr} = d_{hk}$, path index set
    $\mathcal{F}$, and share recovery $p_{hkr} = f_{hkr} / d_{hk}$): `PathIndex`,
    `OptimalFlowFeasible.sum_flow_eq_demand`, `sharesOfFlow`, `validPathShares_sharesOfFlow`,
    `flowOfShares_sharesOfFlow`.
  - Lines 298–308 (Eqs. (2)–(2d) and elimination of redundant flow variables):
    `ValidPathShares`, `flowOfShares`, `OptimalFlowFeasible`,
    `optimalFlowFeasible_iff_validPathShares_and_eq`, `isMinOn_optimalFlow_iff`,
    `optimalFlowFeasible_and_isMinOn_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. Recommendation time horizon -/

section RecommendationHorizon

/-- Recommendation time period indexed by `t : Fin (H + 1)` starting at incident time `T_s` plus
operator response time `η` with interval length `τ`: period `0` is `{T_s + η}` for passengers
already in the transit network or arriving during `[T_s, T_s + η]`, and period `t ≥ 1` is
`(T_s + η + (t - 1) * τ, T_s + η + t * τ]`. -/
def recommendationPeriod (T_s η τ : ℝ) {H : ℕ} (t : Fin (H + 1)) : Set ℝ :=
  if (t : ℕ) = 0 then {T_s + η}
  else Set.Ioc (T_s + η + (((t : ℕ) - 1 : ℕ) : ℝ) * τ) (T_s + η + (t : ℝ) * τ)

theorem recommendationPeriod_def (T_s η τ : ℝ) {H : ℕ} (t : Fin (H + 1)) :
    recommendationPeriod T_s η τ t =
      if (t : ℕ) = 0 then {T_s + η}
      else Set.Ioc (T_s + η + (((t : ℕ) - 1 : ℕ) : ℝ) * τ) (T_s + η + (t : ℝ) * τ) := by rfl

@[simp, grind =]
theorem recommendationPeriod_zero (T_s η τ : ℝ) {H : ℕ} :
    recommendationPeriod T_s η τ (0 : Fin (H + 1)) = {T_s + η} := by simp [recommendationPeriod]

/-- For every `j : Fin H`, the `(j + 1)`-st recommendation period is the half-open interval
`(T_s + η + j * τ, T_s + η + (j + 1) * τ]`. -/
@[simp, grind =]
theorem recommendationPeriod_succ (T_s η τ : ℝ) {H : ℕ} (j : Fin H) :
    recommendationPeriod T_s η τ j.succ =
      Set.Ioc (T_s + η + (j : ℝ) * τ) (T_s + η + ((j : ℝ) + 1) * τ) := by
  simp [recommendationPeriod, Fin.val_succ]

/-- For any nonzero period index `t`, `recommendationPeriod T_s η τ t` is the half-open interval
`(T_s + η + (t - 1) * τ, T_s + η + t * τ]`. -/
theorem recommendationPeriod_of_ne_zero (T_s η τ : ℝ) {H : ℕ} {t : Fin (H + 1)} (ht : t ≠ 0) :
    recommendationPeriod T_s η τ t =
      Set.Ioc (T_s + η + (((t : ℕ) - 1 : ℕ) : ℝ) * τ) (T_s + η + (t : ℝ) * τ) := by
  simp [recommendationPeriod, ht]

@[simp, grind =]
theorem recommendationPeriod_castSucc (T_s η τ : ℝ) {H : ℕ} (t : Fin (H + 1)) :
    recommendationPeriod T_s η τ t.castSucc = recommendationPeriod T_s η τ t := by
  simp [recommendationPeriod, Fin.val_castSucc]

private lemma mem_recommendationPeriod_upper {T_s η τ : ℝ} {H : ℕ} {t : Fin (H + 1)} {x : ℝ}
    (hx : x ∈ recommendationPeriod T_s η τ t) : x ≤ T_s + η + (t : ℝ) * τ := by
  by_cases ht : (t : ℕ) = 0
  · simp only [recommendationPeriod, ht, ↓reduceIte, Set.mem_singleton_iff] at hx
    simp [hx, ht]
  · simp only [recommendationPeriod, ht, ↓reduceIte, Set.mem_Ioc] at hx
    exact hx.2

/-- When the interval length `τ` is positive, every recommendation period is nonempty. -/
theorem recommendationPeriod_nonempty {T_s η τ : ℝ} {H : ℕ} (hτ : 0 < τ) (t : Fin (H + 1)) :
    (recommendationPeriod T_s η τ t).Nonempty := by
  refine Fin.cases (by simp) (fun j ↦ ?_) t
  rw [recommendationPeriod_succ, Set.nonempty_Ioc]
  linarith

/-- When `τ ≤ 0`, every positive-index recommendation period is empty. -/
theorem recommendationPeriod_succ_eq_empty_of_nonpos {T_s η τ : ℝ} {H : ℕ} (hτ : τ ≤ 0)
    (j : Fin H) : recommendationPeriod T_s η τ j.succ = ∅ := by
  rw [recommendationPeriod_succ, Set.Ioc_eq_empty_iff]
  linarith

/-- When `0 < τ`, the recommendation periods for `t : Fin (H + 1)` are pairwise disjoint. -/
theorem pairwise_disjoint_recommendationPeriod {T_s η τ : ℝ} {H : ℕ} (hτ : 0 < τ) :
    Pairwise (fun t₁ t₂ : Fin (H + 1) ↦
      Disjoint (recommendationPeriod T_s η τ t₁) (recommendationPeriod T_s η τ t₂)) := by
  have hlt : ∀ ⦃t₁ t₂ : Fin (H + 1)⦄, (t₁ : ℕ) < (t₂ : ℕ) →
      Disjoint (recommendationPeriod T_s η τ t₁) (recommendationPeriod T_s η τ t₂) := by
    intro t₁ t₂ hlt
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hupper : x ≤ T_s + η + (t₁ : ℝ) * τ := mem_recommendationPeriod_upper hx₁
    have ht₂ : (t₂ : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hlt)
    simp only [recommendationPeriod, ht₂, ↓reduceIte, Set.mem_Ioc] at hx₂
    have hcast : (t₁ : ℝ) ≤ (((t₂ : ℕ) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hlt
    linarith [hx₂.1, mul_le_mul_of_nonneg_right hcast hτ.le]
  intro t₁ t₂ hne
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm

/-- When `0 < τ`, the union of all `H + 1` recommendation periods equals
`[T_s + η, T_s + η + H * τ]`. -/
theorem iUnion_recommendationPeriod {T_s η τ : ℝ} {H : ℕ} (hτ : 0 < τ) :
    (⋃ t : Fin (H + 1), recommendationPeriod T_s η τ t) =
      Set.Icc (T_s + η) (T_s + η + (H : ℝ) * τ) := by
  induction H with
  | zero =>
    ext x
    simp [Fin.exists_fin_one]
  | succ n ih =>
    have hsplit : (⋃ t : Fin (n + 2), recommendationPeriod T_s η τ t) =
        (⋃ t : Fin (n + 1), recommendationPeriod T_s η τ t.castSucc) ∪
          recommendationPeriod T_s η τ (Fin.last (n + 1)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨t, ht⟩ ↦ Fin.lastCases Or.inr (fun i hi ↦ Or.inl ⟨i, hi⟩) t ht,
        fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) fun hlast ↦ ⟨Fin.last (n + 1), hlast⟩⟩
    have hlast_eq :
        (Fin.last (n + 1) : Fin (n + 2)) = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ :=
      Fin.ext rfl
    rw [hsplit]
    simp only [recommendationPeriod_castSucc, ih, hlast_eq, recommendationPeriod_succ,
      Nat.cast_succ]
    exact Set.Icc_union_Ioc_eq_Icc
      (by linarith [mul_nonneg (Nat.cast_nonneg n) hτ.le]) (by linarith)

/-- When `0 < τ`, every departure time `x ∈ [T_s + η, T_s + η + H * τ]` belongs to a unique
recommendation period `t : Fin (H + 1)`. -/
theorem existsUnique_mem_recommendationPeriod {T_s η τ : ℝ} {H : ℕ} (hτ : 0 < τ) {x : ℝ}
    (hx : x ∈ Set.Icc (T_s + η) (T_s + η + (H : ℝ) * τ)) :
    ∃! t : Fin (H + 1), x ∈ recommendationPeriod T_s η τ t := by
  rw [← iUnion_recommendationPeriod hτ, Set.mem_iUnion] at hx
  rcases hx with ⟨t, ht⟩
  refine ⟨t, ht, fun t' ht' ↦ by_contra fun hne ↦ ?_⟩
  exact Set.disjoint_left.mp (pairwise_disjoint_recommendationPeriod hτ (Ne.symm hne)) ht ht'

end RecommendationHorizon

/-! ### 2. Path index set and fibered summations -/

section PathIndex

/-- Fibered path index type `Σ hk : H_idx × K_idx, R hk.2` indexing triples `(h, k, r)` of a
recommendation period `h : H_idx`, an origin-destination pair `k : K_idx`, and a feasible transit
route `r : R k`. -/
abbrev PathIndex (H_idx K_idx : Type*) (R : K_idx → Type*) : Type _ :=
  Σ hk : H_idx × K_idx, R hk.2

/-- Constructs a `PathIndex` element from period `h`, OD pair `k`, and route `r : R k`. -/
@[expose]
def mkPathIndex {H_idx K_idx : Type*} {R : K_idx → Type*} (h : H_idx) (k : K_idx) (r : R k) :
    PathIndex H_idx K_idx R := ⟨(h, k), r⟩

theorem mkPathIndex_def {H_idx K_idx : Type*} {R : K_idx → Type*}
    (h : H_idx) (k : K_idx) (r : R k) : mkPathIndex (R := R) h k r = ⟨(h, k), r⟩ := rfl

@[simp, grind =]
theorem fst_mkPathIndex {H_idx K_idx : Type*} {R : K_idx → Type*}
    (h : H_idx) (k : K_idx) (r : R k) : (mkPathIndex (R := R) h k r).1 = (h, k) := rfl

@[simp, grind =]
theorem snd_mkPathIndex {H_idx K_idx : Type*} {R : K_idx → Type*}
    (h : H_idx) (k : K_idx) (r : R k) : (mkPathIndex (R := R) h k r).2 = r := rfl

/-- Fubini decomposition of a finite sum over `PathIndex H_idx K_idx R` into nested sums over
time periods `h : H_idx`, OD pairs `k : K_idx`, and routes `r : R k`. -/
theorem sum_pathIndex {H_idx K_idx M : Type*} {R : K_idx → Type*} [AddCommMonoid M]
    [Fintype H_idx] [Fintype K_idx] [∀ k, Fintype (R k)] (g : PathIndex H_idx K_idx R → M) :
    ∑ idx : PathIndex H_idx K_idx R, g idx =
      ∑ h : H_idx, ∑ k : K_idx, ∑ r : R k, g ⟨(h, k), r⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]

/-- Cardinality of `PathIndex H_idx K_idx R` as a double sum over `H_idx` and `K_idx`. -/
theorem card_pathIndex {H_idx K_idx : Type*} {R : K_idx → Type*}
    [Fintype H_idx] [Fintype K_idx] [∀ k, Fintype (R k)] :
    Fintype.card (PathIndex H_idx K_idx R) = ∑ _ : H_idx, ∑ k : K_idx, Fintype.card (R k) := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type]

/-- Factored cardinality formula `|PathIndex H_idx K_idx R| = |H_idx| * ∑ k, |R k|`. -/
theorem card_pathIndex_eq_mul_sum {H_idx K_idx : Type*} {R : K_idx → Type*}
    [Fintype H_idx] [Fintype K_idx] [∀ k, Fintype (R k)] :
    Fintype.card (PathIndex H_idx K_idx R) =
      Fintype.card H_idx * ∑ k : K_idx, Fintype.card (R k) := by
  rw [card_pathIndex, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end PathIndex

/-! ### 3. Valid path shares and simplex geometry -/

section ValidPathShares

variable {H_idx K_idx : Type*}

/-- A vector `p : PathIndex H_idx K_idx R → ℝ` is a valid path-share profile if for every time
period `h` and OD pair `k` the route shares sum to `1`, and every individual share lies in
`[0, 1]`. -/
def ValidPathShares (R : K_idx → Type*) [∀ k, Fintype (R k)]
    (p : PathIndex H_idx K_idx R → ℝ) : Prop :=
  (∀ (h : H_idx) (k : K_idx), ∑ r : R k, p ⟨(h, k), r⟩ = 1) ∧
    ∀ idx : PathIndex H_idx K_idx R, 0 ≤ p idx ∧ p idx ≤ 1

theorem validPathShares_def (R : K_idx → Type*) [∀ k, Fintype (R k)]
    (p : PathIndex H_idx K_idx R → ℝ) :
    ValidPathShares R p =
      ((∀ (h : H_idx) (k : K_idx), ∑ r : R k, p ⟨(h, k), r⟩ = 1) ∧
        ∀ idx : PathIndex H_idx K_idx R, 0 ≤ p idx ∧ p idx ≤ 1) := by rfl

section ValidPathSharesAPI

variable {R : K_idx → Type*} [∀ k, Fintype (R k)]

@[grind =]
theorem validPathShares_iff {p : PathIndex H_idx K_idx R → ℝ} :
    ValidPathShares R p ↔
      (∀ (h : H_idx) (k : K_idx), ∑ r : R k, p ⟨(h, k), r⟩ = 1) ∧
        ∀ idx : PathIndex H_idx K_idx R, 0 ≤ p idx ∧ p idx ≤ 1 := by rfl

/-- For valid path shares `p`, the shares across `R k` sum to `1` at every `(h, k)`. -/
theorem ValidPathShares.sum_eq_one {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) : ∑ r : R k, p ⟨(h, k), r⟩ = 1 :=
  hp.1 h k

/-- Every entry of a valid path-share vector is nonnegative. -/
theorem ValidPathShares.nonneg {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (idx : PathIndex H_idx K_idx R) : 0 ≤ p idx :=
  (hp.2 idx).1

/-- Every entry of a valid path-share vector is at most `1`. -/
theorem ValidPathShares.le_one {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (idx : PathIndex H_idx K_idx R) : p idx ≤ 1 :=
  (hp.2 idx).2

/-- Every entry of a valid path-share vector belongs to `Set.Icc 0 1`. -/
theorem ValidPathShares.mem_Icc {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (idx : PathIndex H_idx K_idx R) : p idx ∈ Set.Icc 0 1 :=
  hp.2 idx

/-- The upper bound `p idx ≤ 1` in `ValidPathShares` is implied by unit fiber sums and
nonnegativity. -/
theorem validPathShares_iff_sum_eq_one_and_nonneg {p : PathIndex H_idx K_idx R → ℝ} :
    ValidPathShares R p ↔
      (∀ (h : H_idx) (k : K_idx), ∑ r : R k, p ⟨(h, k), r⟩ = 1) ∧
        ∀ idx : PathIndex H_idx K_idx R, 0 ≤ p idx := by
  refine ⟨fun hp ↦ ⟨hp.sum_eq_one, hp.nonneg⟩, fun ⟨hsum, hnn⟩ ↦ ⟨hsum, fun ⟨⟨h, k⟩, r⟩ ↦ ?_⟩⟩
  exact ⟨hnn ⟨(h, k), r⟩,
    hsum h k ▸ Finset.single_le_sum (fun r' _ ↦ hnn ⟨(h, k), r'⟩) (Finset.mem_univ r)⟩

/-- A valid path-share profile exists if and only if either the time index set `H_idx` is empty
or every OD pair `k : K_idx` admits at least one feasible route. -/
theorem exists_validPathShares_iff :
    (∃ p : PathIndex H_idx K_idx R → ℝ, ValidPathShares R p) ↔
      (IsEmpty H_idx ∨ ∀ k : K_idx, Nonempty (R k)) := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases hH : IsEmpty H_idx
    · exact Or.inl hH
    · refine Or.inr fun k ↦ by_contra fun hRk ↦ ?_
      rcases not_isEmpty_iff.mp hH with ⟨h₀⟩
      rw [not_nonempty_iff] at hRk
      have hsum := hp.sum_eq_one h₀ k
      simp [Finset.univ_eq_empty] at hsum
  · rintro (hH | hne)
    · exact ⟨0, fun h _ ↦ hH.elim h, fun idx ↦ hH.elim idx.1.1⟩
    · classical
      refine ⟨fun idx ↦ if idx.2 = (hne idx.1.2).some then 1 else 0, ?_⟩
      rw [validPathShares_iff_sum_eq_one_and_nonneg]
      refine ⟨fun h k ↦ ?_, fun idx ↦ by split_ifs <;> norm_num⟩
      change (∑ r ∈ (Finset.univ : Finset (R k)), if r = (hne k).some then (1 : ℝ) else 0) = 1
      simp

/-- The set of valid path-share vectors is convex over `ℝ`. -/
theorem convex_setOf_validPathShares :
    Convex ℝ {p : PathIndex H_idx K_idx R → ℝ | ValidPathShares R p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, validPathShares_iff_sum_eq_one_and_nonneg]
  refine ⟨fun h k ↦ ?_, fun idx ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp₁.sum_eq_one h k, hp₂.sum_eq_one h k, mul_one, hab]
  · exact add_nonneg (mul_nonneg ha (hp₁.nonneg idx)) (mul_nonneg hb (hp₂.nonneg idx))

/-- The set of valid path-share vectors is closed in `PathIndex H_idx K_idx R → ℝ`. -/
theorem isClosed_setOf_validPathShares :
    IsClosed {p : PathIndex H_idx K_idx R → ℝ | ValidPathShares R p} := by
  have heq : {p : PathIndex H_idx K_idx R → ℝ | ValidPathShares R p} =
      (⋂ h : H_idx, ⋂ k : K_idx, {p | ∑ r : R k, p ⟨(h, k), r⟩ = 1}) ∩ Set.Icc 0 1 := by
    ext p
    simp [ValidPathShares, Pi.le_def, forall_and]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun h ↦ isClosed_iInter fun k ↦ ?_) isClosed_Icc
  exact isClosed_eq
    (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_apply (⟨(h, k), r⟩ : PathIndex H_idx K_idx R))
    continuous_const

/-- The set of valid path-share vectors is compact in `PathIndex H_idx K_idx R → ℝ`. -/
theorem isCompact_setOf_validPathShares :
    IsCompact {p : PathIndex H_idx K_idx R → ℝ | ValidPathShares R p} :=
  (isCompact_Icc (a := (0 : PathIndex H_idx K_idx R → ℝ)) (b := 1)).of_isClosed_subset
    isClosed_setOf_validPathShares fun _ hp ↦ ⟨hp.nonneg, hp.le_one⟩

end ValidPathSharesAPI

end ValidPathShares

/-! ### 4. Flow-share coupling and optimal flow formulation -/

section OptimalFlow

variable {H_idx K_idx : Type*}

/-- Passenger path flows `f_{hkr} = d_{hk} * p_{hkr}` induced by demand `d` and shares `p`. -/
def flowOfShares {R : K_idx → Type*} (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) : ℝ :=
  d idx.1 * p idx

theorem flowOfShares_def {R : K_idx → Type*} (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) :
    flowOfShares d p = fun idx ↦ d idx.1 * p idx := by rfl

@[simp, grind =]
theorem flowOfShares_apply {R : K_idx → Type*} (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) :
    flowOfShares d p idx = d idx.1 * p idx := by rfl

/-- Joint feasibility predicate for the nominal optimal passenger flow problem over flow vector `f`
and path-share vector `p` given OD demand `d`: `p` is a valid path-share profile,
`f idx = d idx.1 * p idx` for every path index `idx`, and `0 ≤ f idx` for every `idx`. -/
def OptimalFlowFeasible (R : K_idx → Type*) [∀ k, Fintype (R k)]
    (d : H_idx × K_idx → ℝ) (f p : PathIndex H_idx K_idx R → ℝ) : Prop :=
  ValidPathShares R p ∧ (∀ idx, f idx = d idx.1 * p idx) ∧ ∀ idx, 0 ≤ f idx

theorem optimalFlowFeasible_def (R : K_idx → Type*) [∀ k, Fintype (R k)]
    (d : H_idx × K_idx → ℝ) (f p : PathIndex H_idx K_idx R → ℝ) :
    OptimalFlowFeasible R d f p =
      (ValidPathShares R p ∧ (∀ idx, f idx = d idx.1 * p idx) ∧ ∀ idx, 0 ≤ f idx) := by rfl

/-- Path shares `p_{hkr} = f_{hkr} / d_{hk}` recovered from passenger path flows `f` and positive
OD demands `d`. -/
noncomputable def sharesOfFlow {R : K_idx → Type*} (d : H_idx × K_idx → ℝ)
    (f : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) : ℝ :=
  f idx / d idx.1

theorem sharesOfFlow_def {R : K_idx → Type*} (d : H_idx × K_idx → ℝ)
    (f : PathIndex H_idx K_idx R → ℝ) :
    sharesOfFlow d f = fun idx ↦ f idx / d idx.1 := by rfl

@[simp, grind =]
theorem sharesOfFlow_apply {R : K_idx → Type*} (d : H_idx × K_idx → ℝ)
    (f : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) :
    sharesOfFlow d f idx = f idx / d idx.1 := by rfl

/-- Under strictly positive demand `d`, `flowOfShares d` is a left inverse to `sharesOfFlow d`. -/
theorem flowOfShares_sharesOfFlow {R : K_idx → Type*} {d : H_idx × K_idx → ℝ}
    (hd : ∀ hk, 0 < d hk) (f : PathIndex H_idx K_idx R → ℝ) :
    flowOfShares d (sharesOfFlow d f) = f := by
  ext idx
  simp [mul_div_cancel₀ _ (hd idx.1).ne']

/-- Under strictly positive demand `d`, `sharesOfFlow d` is a left inverse to `flowOfShares d`. -/
theorem sharesOfFlow_flowOfShares {R : K_idx → Type*} {d : H_idx × K_idx → ℝ}
    (hd : ∀ hk, 0 < d hk) (p : PathIndex H_idx K_idx R → ℝ) :
    sharesOfFlow d (flowOfShares d p) = p := by
  ext idx
  simp [mul_div_cancel_left₀ _ (hd idx.1).ne']

section OptimalFlowAPI

variable {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- For valid path shares `p`, the induced path flows `flowOfShares d p` sum across `R k` to the
OD demand `d (h, k)`. -/
theorem sum_flowOfShares_eq_demand {p : PathIndex H_idx K_idx R → ℝ} (hp : ValidPathShares R p)
    (d : H_idx × K_idx → ℝ) (h : H_idx) (k : K_idx) :
    ∑ r : R k, flowOfShares d p ⟨(h, k), r⟩ = d (h, k) := by
  simp [← Finset.mul_sum, hp.sum_eq_one h k]

/-- When OD demands and path shares are nonnegative, every induced path flow is nonnegative. -/
theorem flowOfShares_nonneg {d : H_idx × K_idx → ℝ} (hd : ∀ hk, 0 ≤ d hk)
    {p : PathIndex H_idx K_idx R → ℝ} (hp : ValidPathShares R p) (idx : PathIndex H_idx K_idx R) :
    0 ≤ flowOfShares d p idx :=
  mul_nonneg (hd idx.1) (hp.nonneg idx)

@[grind =]
theorem optimalFlowFeasible_iff {d : H_idx × K_idx → ℝ} {f p : PathIndex H_idx K_idx R → ℝ} :
    OptimalFlowFeasible R d f p ↔
      ValidPathShares R p ∧ (∀ idx, f idx = d idx.1 * p idx) ∧ ∀ idx, 0 ≤ f idx := by rfl

/-- Extracts the valid path-share condition from `OptimalFlowFeasible`. -/
theorem OptimalFlowFeasible.validPathShares {d : H_idx × K_idx → ℝ}
    {f p : PathIndex H_idx K_idx R → ℝ} (hfp : OptimalFlowFeasible R d f p) :
    ValidPathShares R p := hfp.1

/-- Pointwise flow-share coupling equation `f idx = d idx.1 * p idx` for feasible `(f, p)`. -/
theorem OptimalFlowFeasible.flow_eq {d : H_idx × K_idx → ℝ} {f p : PathIndex H_idx K_idx R → ℝ}
    (hfp : OptimalFlowFeasible R d f p) (idx : PathIndex H_idx K_idx R) :
    f idx = d idx.1 * p idx := hfp.2.1 idx

/-- Functional identity `f = flowOfShares d p` for feasible `(f, p)`. -/
theorem OptimalFlowFeasible.flow_eq_flowOfShares {d : H_idx × K_idx → ℝ}
    {f p : PathIndex H_idx K_idx R → ℝ} (hfp : OptimalFlowFeasible R d f p) :
    f = flowOfShares d p := funext hfp.flow_eq

/-- Nonnegativity of every path flow component under `OptimalFlowFeasible`. -/
theorem OptimalFlowFeasible.flow_nonneg {d : H_idx × K_idx → ℝ}
    {f p : PathIndex H_idx K_idx R → ℝ} (hfp : OptimalFlowFeasible R d f p)
    (idx : PathIndex H_idx K_idx R) : 0 ≤ f idx := hfp.2.2 idx

/-- Demand conservation: for any feasible `(f, p)`, summing the route flows `f ⟨(h, k), r⟩` over
`r : R k` recovers the OD demand `d (h, k)`. -/
theorem OptimalFlowFeasible.sum_flow_eq_demand {d : H_idx × K_idx → ℝ}
    {f p : PathIndex H_idx K_idx R → ℝ} (hfp : OptimalFlowFeasible R d f p)
    (h : H_idx) (k : K_idx) : ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k) := by
  rw [hfp.flow_eq_flowOfShares]
  exact sum_flowOfShares_eq_demand hfp.validPathShares d h k

/-- Every OD demand `d (h, k)` admitting a feasible pair `(f, p)` is nonnegative. -/
theorem OptimalFlowFeasible.demand_nonneg {d : H_idx × K_idx → ℝ}
    {f p : PathIndex H_idx K_idx R → ℝ} (hfp : OptimalFlowFeasible R d f p)
    (h : H_idx) (k : K_idx) : 0 ≤ d (h, k) := by
  rw [← hfp.sum_flow_eq_demand h k]
  exact Finset.sum_nonneg fun r _ ↦ hfp.flow_nonneg ⟨(h, k), r⟩

/-- When OD demands are nonnegative, `(flowOfShares d p, p)` is feasible for every valid `p`. -/
theorem optimalFlowFeasible_flowOfShares {d : H_idx × K_idx → ℝ} (hd : ∀ hk, 0 ≤ d hk)
    {p : PathIndex H_idx K_idx R → ℝ} (hp : ValidPathShares R p) :
    OptimalFlowFeasible R d (flowOfShares d p) p :=
  ⟨hp, fun _ ↦ rfl, flowOfShares_nonneg hd hp⟩

/-- Redundancy elimination: under nonnegative OD demand `d`, joint feasibility of `(f, p)` is
equivalent to validity of the path shares `p` together with `f = flowOfShares d p`. -/
theorem optimalFlowFeasible_iff_validPathShares_and_eq {d : H_idx × K_idx → ℝ}
    (hd : ∀ hk, 0 ≤ d hk) {f p : PathIndex H_idx K_idx R → ℝ} :
    OptimalFlowFeasible R d f p ↔ ValidPathShares R p ∧ f = flowOfShares d p :=
  ⟨fun hfp ↦ ⟨hfp.validPathShares, hfp.flow_eq_flowOfShares⟩,
    fun ⟨hp, hfeq⟩ ↦ hfeq ▸ optimalFlowFeasible_flowOfShares hd hp⟩

/-- Equivalence between optimality of `(flowOfShares d p, p)` in the joint flow-share problem and
optimality of `p` in the reduced path-share problem under nonnegative OD demand `d`. -/
theorem isMinOn_optimalFlow_iff {d : H_idx × K_idx → ℝ} (hd : ∀ hk, 0 ≤ d hk)
    {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ} {p : PathIndex H_idx K_idx R → ℝ} :
    IsMinOn (fun fp : (PathIndex H_idx K_idx R → ℝ) × (PathIndex H_idx K_idx R → ℝ) ↦ Z fp.1)
      {fp | OptimalFlowFeasible R d fp.1 fp.2} (flowOfShares d p, p) ↔
      IsMinOn (fun q ↦ Z (flowOfShares d q)) {q | ValidPathShares R q} p := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq]
  refine ⟨fun hmin q hq ↦ hmin (flowOfShares d q, q) (optimalFlowFeasible_flowOfShares hd hq), ?_⟩
  rintro hmin ⟨f', p'⟩ hfp'
  dsimp only at hfp' ⊢
  rw [hfp'.flow_eq_flowOfShares]
  exact hmin p' hfp'.validPathShares

/-- Coupled feasibility and optimality equivalence between a pair `(f, p)` for the joint optimal
flow problem and a path-share vector `p` for the reduced problem under nonnegative OD demand `d`. -/
theorem optimalFlowFeasible_and_isMinOn_iff {d : H_idx × K_idx → ℝ} (hd : ∀ hk, 0 ≤ d hk)
    {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ} {f p : PathIndex H_idx K_idx R → ℝ} :
    (OptimalFlowFeasible R d f p ∧
      IsMinOn (fun fp : (PathIndex H_idx K_idx R → ℝ) × (PathIndex H_idx K_idx R → ℝ) ↦ Z fp.1)
        {fp | OptimalFlowFeasible R d fp.1 fp.2} (f, p)) ↔
      (ValidPathShares R p ∧ f = flowOfShares d p ∧
        IsMinOn (fun q ↦ Z (flowOfShares d q)) {q | ValidPathShares R q} p) := by
  rw [optimalFlowFeasible_iff_validPathShares_and_eq hd]
  exact ⟨fun ⟨⟨hp, hfeq⟩, hmin⟩ ↦ ⟨hp, hfeq, (isMinOn_optimalFlow_iff hd).mp (hfeq ▸ hmin)⟩,
    fun ⟨hp, hfeq, hmin⟩ ↦ ⟨⟨hp, hfeq⟩, hfeq.symm ▸ (isMinOn_optimalFlow_iff hd).mpr hmin⟩⟩

/-- Under strictly positive OD demand `d`, dividing any nonnegative demand-conserving flow vector
`f` by `d` produces valid path shares. -/
theorem validPathShares_sharesOfFlow {d : H_idx × K_idx → ℝ} {f : PathIndex H_idx K_idx R → ℝ}
    (hd : ∀ hk, 0 < d hk) (hf_nonneg : ∀ idx, 0 ≤ f idx)
    (hf_sum : ∀ (h : H_idx) (k : K_idx), ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k)) :
    ValidPathShares R (sharesOfFlow d f) := by
  rw [validPathShares_iff_sum_eq_one_and_nonneg]
  refine ⟨fun h k ↦ ?_, fun idx ↦ div_nonneg (hf_nonneg idx) (hd idx.1).le⟩
  simp only [sharesOfFlow_apply, ← Finset.sum_div, hf_sum h k]
  exact div_self (hd (h, k)).ne'

/-- Under strictly positive OD demand `d`, any nonnegative demand-conserving flow vector `f` forms
a feasible optimal-flow pair `(f, sharesOfFlow d f)`. -/
theorem optimalFlowFeasible_sharesOfFlow {d : H_idx × K_idx → ℝ} {f : PathIndex H_idx K_idx R → ℝ}
    (hd : ∀ hk, 0 < d hk) (hf_nonneg : ∀ idx, 0 ≤ f idx)
    (hf_sum : ∀ (h : H_idx) (k : K_idx), ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k)) :
    OptimalFlowFeasible R d f (sharesOfFlow d f) := by
  rw [optimalFlowFeasible_iff_validPathShares_and_eq (fun hk ↦ (hd hk).le)]
  exact ⟨validPathShares_sharesOfFlow hd hf_nonneg hf_sum, (flowOfShares_sharesOfFlow hd f).symm⟩

/-- Bijection between valid path-share profiles and nonnegative demand-conserving flow vectors when
all OD demands `d hk` are strictly positive. -/
noncomputable def validPathSharesEquivFeasibleFlows {d : H_idx × K_idx → ℝ}
    (hd : ∀ hk, 0 < d hk) :
    {p : PathIndex H_idx K_idx R → ℝ // ValidPathShares R p} ≃
      {f : PathIndex H_idx K_idx R → ℝ //
        (∀ idx, 0 ≤ f idx) ∧ ∀ (h : H_idx) (k : K_idx), ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k)} where
  toFun p := ⟨flowOfShares d p.1, flowOfShares_nonneg (fun hk ↦ (hd hk).le) p.2,
    sum_flowOfShares_eq_demand p.2 d⟩
  invFun f := ⟨sharesOfFlow d f.1, validPathShares_sharesOfFlow hd f.2.1 f.2.2⟩
  left_inv p := Subtype.ext (sharesOfFlow_flowOfShares hd p.1)
  right_inv f := Subtype.ext (flowOfShares_sharesOfFlow hd f.1)

@[simp, grind =]
theorem coe_validPathSharesEquivFeasibleFlows_apply {d : H_idx × K_idx → ℝ} (hd : ∀ hk, 0 < d hk)
    (p : {p : PathIndex H_idx K_idx R → ℝ // ValidPathShares R p}) :
    ((validPathSharesEquivFeasibleFlows hd p) : PathIndex H_idx K_idx R → ℝ) =
      flowOfShares d p.1 := by rfl

@[simp, grind =]
theorem coe_validPathSharesEquivFeasibleFlows_symm_apply {d : H_idx × K_idx → ℝ}
    (hd : ∀ hk, 0 < d hk)
    (f : {f : PathIndex H_idx K_idx R → ℝ //
      (∀ idx, 0 ≤ f idx) ∧ ∀ (h : H_idx) (k : K_idx), ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k)}) :
    ((validPathSharesEquivFeasibleFlows hd).symm f : PathIndex H_idx K_idx R → ℝ) =
      sharesOfFlow d f.1 := by rfl

end OptimalFlowAPI

end OptimalFlow

end Papers.arxiv_2201_01437
