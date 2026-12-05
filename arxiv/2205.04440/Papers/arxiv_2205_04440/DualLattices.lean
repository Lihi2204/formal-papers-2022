module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04440.MobiusEntropy
public import Papers.arxiv_2205_04440.ModelFreeInteractions
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information and Model-Free Outeractions on Dual Boolean Lattices

This module formalizes Section 3.3 of `infoPaper_for_arxiv.tex` (Abel Jansma, *"Higher-Order
Interactions and Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information"*,
`arXiv:2205.04440v2`, *Entropy* 2023):

- **Dual Boolean powerset Möbius function and dual mutual information ($MI^*$)**:
  closed-form evaluation `mu_orderDual_finset_eq` on `(Finset ι)ᵒᵈ`, dual higher-order mutual
  information `dualHigherMutualInfo` (`MI*(τ; T)`), its dual Möbius formula
  `dualHigherMutualInfo_eq_mobius`, the empty-subset identity `dualHigherMutualInfo_empty`
  ($MI^*(\emptyset; T) = MI(T)$), the singleton differential mutual information identity
  `dualHigherMutualInfo_singleton` ($MI^*(\{x\}; T) = MI(T) - MI(T \setminus \{x\})$), and the
  three-variable singleton expansion `dualHigherMutualInfo_fin3_singleton`.
- **Model-free outeractions ($I^*(\tau; T)$)**: upper-interval Möbius inversion `outeraction` on
  `P^{op}`, its alternating-sign expansion `outeraction_eq_sum_pow`, empty-set identity
  `outeraction_empty`, singleton decomposition `outeraction_singleton_eq`, three-variable singleton
  log-ratio formula `outeraction_fin3_singleton`, conditioned-$(X_x = 1)$ derivative identity
  `outeraction_singleton_eq_cond_mfi`, and comparison with the string-lattice formula
  `outeractionStringFormula` (`outeractionStringFormula_eq`).
- **Formal surprisal space and commutative diagram**: the formal vector space `SurprisalSpace T`
  with canonical basis `surprisalBasis`, linear Möbius operators `mobiusPOpOp` ($M_P$) and
  `mobiusPOpDualOp` ($M_{P^{\mathrm{op}}}$), linear maps `expectationMap`, `pointwiseLogMap`,
  and `evalMap`, the six commutative diagram identities, explicit evaluations of all nine diagram
  cells for $T = \{0, 1, 2\}$ and $R = \{0, 1\}$, and linear dependence of empirical log-marginal
  functions (`not_linearIndependent_log_marginalProb` and
  `not_linearIndependent_log_marginalProb_nonempty_of_indep`).
- **Domain-authentic non-vacuity witness**: a strictly positive non-product joint distribution on
  `Fin 3 → Bool` witnessing non-vanishing `dualHigherMutualInfo`, `outeraction`, separation from
  `outeractionStringFormula`, and all nine commutative diagram identities.

## Main declarations

- `Papers.«arxiv-2205.04440».mu_orderDual_finset_eq`,
  `Papers.«arxiv-2205.04440».mu_orderDual_finset_apply`.
- `Papers.«arxiv-2205.04440».dualHigherMutualInfo`,
  `Papers.«arxiv-2205.04440».dualHigherMutualInfo_def`,
  `Papers.«arxiv-2205.04440».dualHigherMutualInfo_eq_mobius`,
  `Papers.«arxiv-2205.04440».dualHigherMutualInfo_empty`,
  `Papers.«arxiv-2205.04440».dualHigherMutualInfo_self`,
  `Papers.«arxiv-2205.04440».dualHigherMutualInfo_singleton`,
  `Papers.«arxiv-2205.04440».dualHigherMutualInfo_fin3_singleton`.
- `Papers.«arxiv-2205.04440».outeraction`, `Papers.«arxiv-2205.04440».outeraction_def`,
  `Papers.«arxiv-2205.04440».outeraction_eq_sum_pow`,
  `Papers.«arxiv-2205.04440».outeraction_self`, `Papers.«arxiv-2205.04440».outeraction_empty`,
  `Papers.«arxiv-2205.04440».outeraction_singleton_eq`,
  `Papers.«arxiv-2205.04440».outeraction_fin3_singleton_eq_add`,
  `Papers.«arxiv-2205.04440».outeraction_fin3_singleton`,
  `Papers.«arxiv-2205.04440».outeraction_singleton_eq_cond_mfi`,
  `Papers.«arxiv-2205.04440».outeractionStringFormula`,
  `Papers.«arxiv-2205.04440».outeractionStringFormula_def`,
  `Papers.«arxiv-2205.04440».outeractionStringFormula_eq`,
  `Papers.«arxiv-2205.04440».outeractionStringFormula_singleton`.
- `Papers.«arxiv-2205.04440».SurprisalSpace`, `Papers.«arxiv-2205.04440».surprisalBasis`,
  `Papers.«arxiv-2205.04440».surprisalBasis_def`,
  `Papers.«arxiv-2205.04440».surprisalBasis_apply`,
  `Papers.«arxiv-2205.04440».mobiusPOpOp`, `Papers.«arxiv-2205.04440».mobiusPOpOp_def`,
  `Papers.«arxiv-2205.04440».mobiusPOpOp_apply`,
  `Papers.«arxiv-2205.04440».mobiusPOpDualOp`, `Papers.«arxiv-2205.04440».mobiusPOpDualOp_def`,
  `Papers.«arxiv-2205.04440».mobiusPOpDualOp_apply`,
  `Papers.«arxiv-2205.04440».linearMap_comp_mobiusPOpOp`,
  `Papers.«arxiv-2205.04440».linearMap_comp_mobiusPOpDualOp`,
  `Papers.«arxiv-2205.04440».pointwiseLogMap`, `Papers.«arxiv-2205.04440».pointwiseLogMap_def`,
  `Papers.«arxiv-2205.04440».pointwiseLogMap_apply`,
  `Papers.«arxiv-2205.04440».pointwiseLogMap_basis`,
  `Papers.«arxiv-2205.04440».expectationMap`, `Papers.«arxiv-2205.04440».expectationMap_def`,
  `Papers.«arxiv-2205.04440».expectationMap_apply`,
  `Papers.«arxiv-2205.04440».expectationMap_eq_sum_pointwiseLogMap`,
  `Papers.«arxiv-2205.04440».expectationMap_basis`,
  `Papers.«arxiv-2205.04440».evalMap`, `Papers.«arxiv-2205.04440».evalMap_def`,
  `Papers.«arxiv-2205.04440».evalMap_apply`, `Papers.«arxiv-2205.04440».evalMap_basis`.
- `Papers.«arxiv-2205.04440».expectationMap_comp_mobiusP`,
  `Papers.«arxiv-2205.04440».expectationMap_comp_mobiusPDual`,
  `Papers.«arxiv-2205.04440».evalMap_comp_mobiusP`,
  `Papers.«arxiv-2205.04440».evalMap_comp_mobiusPDual`,
  `Papers.«arxiv-2205.04440».pointwiseLogMap_comp_mobiusP`,
  `Papers.«arxiv-2205.04440».pointwiseLogMap_comp_mobiusPDual`,
  `Papers.«arxiv-2205.04440».commDiag_fin3_cells`,
  `Papers.«arxiv-2205.04440».not_linearIndependent_log_marginalProb`,
  `Papers.«arxiv-2205.04440».not_linearIndependent_log_marginalProb_nonempty_of_indep`,
  `Papers.«arxiv-2205.04440».dualLattices_non_product_fin3_witness`.

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Section 3.3 (dual information $MI^*$): `mu_orderDual_finset_eq`,
  `dualHigherMutualInfo`, `dualHigherMutualInfo_def`, `dualHigherMutualInfo_eq_mobius`,
  `dualHigherMutualInfo_empty`, `dualHigherMutualInfo_singleton`,
  `dualHigherMutualInfo_fin3_singleton`.
- Section 3.3 (outeractions $I^*(\tau; T)$): `outeraction`, `outeraction_def`,
  `outeraction_eq_sum_pow`, `outeraction_empty`, `outeraction_singleton_eq`,
  `outeraction_fin3_singleton`, `outeraction_singleton_eq_cond_mfi`, `outeractionStringFormula`,
  `outeractionStringFormula_def`, `outeractionStringFormula_eq`,
  `outeractionStringFormula_singleton`.
- Section 3.3 (formal surprisal space, commutative diagram, 3-variable evaluations, and linear
  dependence of log-marginals): `SurprisalSpace`, `surprisalBasis`,
  `mobiusPOpOp`, `mobiusPOpDualOp`, `pointwiseLogMap`, `expectationMap`, `evalMap`,
  `expectationMap_comp_mobiusP`, `expectationMap_comp_mobiusPDual`, `evalMap_comp_mobiusP`,
  `evalMap_comp_mobiusPDual`, `pointwiseLogMap_comp_mobiusP`, `pointwiseLogMap_comp_mobiusPDual`,
  `commDiag_fin3_cells`, `not_linearIndependent_log_marginalProb`,
  `not_linearIndependent_log_marginalProb_nonempty_of_indep`.

## Formalization notes

1. **String-lattice sum vs. $P^{\mathrm{op}}$ outeractions (`infoPaper_for_arxiv.tex`,
   Section 3.3, `arXiv:2205.04440v2`)**:
   The display $I^*(\tau; T) \coloneqq \sum_{s \preceq \hat{1}_{S^{\mathrm{op}}}}
   \mu_{S^{\mathrm{op}}}(s, \hat{1}_{S^{\mathrm{op}}}) \log p(\tau = s, T \setminus \tau = 0)$
   sums only over subconfigurations of $\tau$ (with $T \setminus \tau$ fixed to $0$) and therefore
   evaluates to $(-1)^{|\tau|} I(\tau; T)$ (`outeractionStringFormula_eq`), whereas the subsequent
   singleton and three-variable formulas (`outeraction_singleton_eq`, `outeraction_fin3_singleton`)
   correspond to Möbius inversion on $P^{\mathrm{op}}$ over $\{\eta \subseteq T : \tau \subseteq
   \eta\}$ (`outeraction`).
2. **Left-column signs and missing logarithm in the 3-variable diagram (`infoPaper_for_arxiv.tex`,
   Section 3.3, `arXiv:2205.04440v2`)**:
   For $T = \{X, Y, Z\}$ and $R = \{X, Y\}$, the interval $\{\eta : R \subseteq \eta \subseteq T\}$
   consists of $\{X, Y\}$ and $\{X, Y, Z\}$ with $\mu_{P^{\mathrm{op}}}(\{X, Y\}, \{X, Y\}) = 1$
   and $\mu_{P^{\mathrm{op}}}(\{X, Y, Z\}, \{X, Y\}) = -1$. Consequently, applying
   $M_{P^{\mathrm{op}}}$ yields $-H(X, Y) + H(X, Y, Z)$ at the top-left,
   $\log \frac{p(x, y)}{p(x, y, z)}$ at the middle-left, and $\log \frac{p(1, 1, 0)}{p(1, 1, 1)}$
   at the bottom-left (`commDiag_fin3_cells`), whereas the explicit diagram in Section 3.3 of
   `infoPaper_for_arxiv.tex` writes the negated ratios $\log \frac{p(x, y, z)}{p(x, y)}$ and
   $\log \frac{p(1, 1, 1)}{p(1, 1, 0)}$ and omits $\log p(x, y)$ in the second term of the
   top-left cell.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_04440

/-! ### 1. Dual Boolean powerset Möbius function and dual mutual information -/

section DualMutualInfo

private lemma neg_one_zpow_sub_one_mul_pow {n k : ℕ} (hnk : n ≤ k) :
    (-1 : ℝ) ^ ((n : ℤ) - 1) * (-1 : ℝ) ^ (k - n) = (-1 : ℝ) ^ (k + 1) := by
  have h1 : (-1 : ℝ) ^ ((n : ℤ) - 1) = -((-1 : ℝ) ^ n) := by
    cases n with
    | zero => norm_num
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast, pow_succ]
      ring
  rw [h1, neg_mul, ← pow_add, Nat.add_sub_cancel' hnk, pow_succ]
  ring

private lemma neg_one_pow_mul_sub {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
  have hn : n = k + (n - k) := (Nat.add_sub_cancel' hkn).symm
  nth_rw 1 [hn]
  have hsq : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [pow_add, mul_assoc, hsq, mul_one]

private lemma filter_singleton_subset_powerset {ι : Type*} [DecidableEq ι]
    {x : ι} {S : Finset ι} (hx : x ∉ S) :
    (insert x S).powerset.filter ({x} ⊆ ·) = S.powerset.image (insert x) := by
  ext η
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hxη⟩
    refine ⟨η.erase x, fun y hy ↦ ?_, Finset.insert_erase hxη⟩
    rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hy)) with rfl | hyS
    · exact absurd hy (Finset.notMem_erase _ η)
    · exact hyS
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨Finset.insert_subset_insert x hξ, Finset.mem_insert_self x ξ⟩

private lemma insert_injOn_powerset {ι : Type*} [DecidableEq ι] {x : ι} {S : Finset ι}
    (hx : x ∉ S) :
    Set.InjOn (insert x) (S.powerset : Set (Finset ι)) := by
  intro ξ₁ h₁ ξ₂ h₂ hEq
  have hx₁ : x ∉ ξ₁ := fun h ↦ hx (Finset.mem_powerset.mp h₁ h)
  have hx₂ : x ∉ ξ₂ := fun h ↦ hx (Finset.mem_powerset.mp h₂ h)
  rw [← Finset.erase_insert hx₁, hEq, Finset.erase_insert hx₂]

private lemma sum_powerset_insert_local {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : Finset ι → M) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    ∑ η ∈ (insert i s).powerset, f η =
      ∑ η ∈ s.powerset, f η + ∑ η ∈ s.powerset, f (insert i η) := by
  have hdisj : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro η h₁ h₂
    rcases Finset.mem_image.mp h₂ with ⟨ξ, _, rfl⟩
    exact hi (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self i ξ))
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image (insert_injOn_powerset hi)]

private lemma sum_powerset_pair_local {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : Finset ι → M) {j k : ι} (hjk : j ≠ k) :
    ∑ η ∈ ({j, k} : Finset ι).powerset, f η = f ∅ + f {k} + (f {j} + f {j, k}) := by
  rw [sum_powerset_insert_local _ (Finset.notMem_singleton.mpr hjk),
    show ({k} : Finset ι) = insert k ∅ from rfl,
    sum_powerset_insert_local _ (Finset.notMem_empty k),
    sum_powerset_insert_local _ (Finset.notMem_empty k),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- Closed-form evaluation of the incidence-algebra Möbius function on `(Finset ι)ᵒᵈ`:
for comparable finite subsets `s ⊆ t`,
`IncidenceAlgebra.mu 𝕜 (OrderDual.toDual t) (OrderDual.toDual s) = (-1 : 𝕜) ^ (#t - #s)`. -/
theorem mu_orderDual_finset_eq {𝕜 ι : Type*} [Ring 𝕜] [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) :
    IncidenceAlgebra.mu 𝕜 (OrderDual.toDual t) (OrderDual.toDual s) = (-1 : 𝕜) ^ (#t - #s) := by
  rw [IncidenceAlgebra.mu_toDual, IncidenceAlgebra.mu_finset_of_subset hst]

/-- Full piecewise evaluation of `IncidenceAlgebra.mu` on `(Finset ι)ᵒᵈ`. -/
theorem mu_orderDual_finset_apply {𝕜 ι : Type*} [Ring 𝕜] [DecidableEq ι] (s t : Finset ι) :
    IncidenceAlgebra.mu 𝕜 (OrderDual.toDual t) (OrderDual.toDual s) =
      if s ⊆ t then (-1 : 𝕜) ^ #(t \ s) else 0 := by
  rw [IncidenceAlgebra.mu_toDual, IncidenceAlgebra.mu_finset_apply]

/-- Dual higher-order mutual information `MI*(τ; T)` of a subset `τ` within an ambient variable
set `T` under a joint measure `μ`, defined as
`∑ η ∈ T.powerset.filter (τ ⊆ ·), (-1 : ℝ) ^ (#η + 1) * subsetEntropyReal μ η`. -/
def dualHigherMutualInfo {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i)) (T τ : Finset ι) : ℝ :=
  ∑ η ∈ T.powerset.filter (τ ⊆ ·),
    (-1 : ℝ) ^ (#η + 1) * InformationTheory.subsetEntropyReal μ η

/-- Definitional unfolding of `dualHigherMutualInfo`. -/
theorem dualHigherMutualInfo_def {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) (T τ : Finset ι) :
    dualHigherMutualInfo μ T τ =
      ∑ η ∈ T.powerset.filter (τ ⊆ ·),
        (-1 : ℝ) ^ (#η + 1) * InformationTheory.subsetEntropyReal μ η :=
  rfl

/-- Dual Möbius-inversion representation of `dualHigherMutualInfo μ T τ` over `(Finset ι)ᵒᵈ`. -/
theorem dualHigherMutualInfo_eq_mobius {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) (T τ : Finset ι) :
    dualHigherMutualInfo μ T τ =
      (-1 : ℝ) ^ ((#τ : ℤ) - 1) *
        ∑ η ∈ T.powerset.filter (τ ⊆ ·),
          IncidenceAlgebra.mu ℝ (OrderDual.toDual η) (OrderDual.toDual τ) *
            InformationTheory.subsetEntropyReal μ η := by
  rw [dualHigherMutualInfo_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hsub : τ ⊆ η := (Finset.mem_filter.mp hη).2
  rw [mu_orderDual_finset_eq hsub, ← mul_assoc,
    neg_one_zpow_sub_one_mul_pow (Finset.card_le_card hsub)]

/-- Dual mutual information at the dual top element `∅` equals `higherMutualInfo μ T`. -/
@[simp, grind =]
theorem dualHigherMutualInfo_empty {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) (T : Finset ι) :
    dualHigherMutualInfo μ T ∅ = higherMutualInfo μ T := by
  rw [dualHigherMutualInfo_def, higherMutualInfo_eq_sum_pow]
  congr 1
  ext η
  simp

/-- Dual mutual information at the ambient set `T` reduces to `(-1 : ℝ) ^ (#T + 1) * H(T)`. -/
@[simp, grind =]
theorem dualHigherMutualInfo_self {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) (T : Finset ι) :
    dualHigherMutualInfo μ T T =
      (-1 : ℝ) ^ (#T + 1) * InformationTheory.subsetEntropyReal μ T := by
  rw [dualHigherMutualInfo_def]
  have hfilt : T.powerset.filter (T ⊆ ·) = {T} := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2, fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
  rw [hfilt, Finset.sum_singleton]

/-- Differential mutual information identity for a singleton `{x}` with `x ∈ T`:
`dualHigherMutualInfo μ T {x} = higherMutualInfo μ T - higherMutualInfo μ (T.erase x)`. -/
theorem dualHigherMutualInfo_singleton {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) {T : Finset ι} {x : ι}
    (hx : x ∈ T) :
    dualHigherMutualInfo μ T {x} =
      higherMutualInfo μ T - higherMutualInfo μ (T.erase x) := by
  have hx' : x ∉ T.erase x := Finset.notMem_erase x T
  have hT : insert x (T.erase x) = T := Finset.insert_erase hx
  have hfilt : T.powerset.filter ({x} ⊆ ·) = (T.erase x).powerset.image (insert x) := by
    nth_rw 1 [← hT]
    exact filter_singleton_subset_powerset hx'
  rw [higherMutualInfo_eq_sum_pow μ T, higherMutualInfo_eq_sum_pow μ (T.erase x),
    dualHigherMutualInfo_def, hfilt]
  have hpow :
      ∑ η ∈ T.powerset, (-1 : ℝ) ^ (#η + 1) * InformationTheory.subsetEntropyReal μ η =
        ∑ η ∈ (T.erase x).powerset, (-1 : ℝ) ^ (#η + 1) * InformationTheory.subsetEntropyReal μ η +
          ∑ η ∈ (T.erase x).powerset.image (insert x),
            (-1 : ℝ) ^ (#η + 1) * InformationTheory.subsetEntropyReal μ η := by
    nth_rw 1 [← hT]
    have hdisj : Disjoint (T.erase x).powerset ((T.erase x).powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro η h₁ h₂
      rcases Finset.mem_image.mp h₂ with ⟨ξ, _, rfl⟩
      exact hx' (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self x ξ))
    rw [Finset.powerset_insert, Finset.sum_union hdisj]
  linarith

/-- Explicit three-variable singleton expansion of dual mutual information for distinct `i, j, k`:
`dualHigherMutualInfo μ {i, j, k} {i} = H({i}) - H({i, j}) - H({i, k}) + H({i, j, k})`. -/
theorem dualHigherMutualInfo_fin3_singleton {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (μ : Measure (∀ m : ι, α m))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dualHigherMutualInfo μ {i, j, k} {i} =
      InformationTheory.subsetEntropyReal μ {i} -
        InformationTheory.subsetEntropyReal μ {i, j} -
        InformationTheory.subsetEntropyReal μ {i, k} +
        InformationTheory.subsetEntropyReal μ {i, j, k} := by
  have hi : i ∉ ({j, k} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  rw [dualHigherMutualInfo_def, filter_singleton_subset_powerset hi,
    Finset.sum_image (insert_injOn_powerset hi), sum_powerset_pair_local _ hjk]
  have hci : (#(insert i (∅ : Finset ι))) = 1 := by simp
  have hcij : (#(insert i ({j} : Finset ι))) = 2 := Finset.card_pair hij
  have hcik : (#(insert i ({k} : Finset ι))) = 2 := Finset.card_pair hik
  have hcijk : (#(insert i ({j, k} : Finset ι))) = 3 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_pair hjk]
  have hs_i : insert i (∅ : Finset ι) = {i} := rfl
  have hs_ij : insert i ({j} : Finset ι) = {i, j} := rfl
  have hs_ik : insert i ({k} : Finset ι) = {i, k} := by ext m; simp
  have hs_ijk : insert i ({j, k} : Finset ι) = {i, j, k} := rfl
  rw [hci, hcij, hcik, hcijk, hs_i, hs_ij, hs_ik, hs_ijk]
  ring

end DualMutualInfo

/-! ### 2. Model-free outeractions and comparison with string-lattice sums -/

section Outeractions

/-- Model-free outeraction `I*(τ; T)` of a variable subset `τ` inside an ambient set `T` under a
joint Boolean distribution `p : PMF (ι → Bool)`, defined by Möbius inversion of `stateLogProb p`
on the dual powerset lattice `(Finset ι)ᵒᵈ`. -/
def outeraction {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T τ : Finset ι) : ℝ :=
  ∑ η ∈ T.powerset.filter (τ ⊆ ·),
    IncidenceAlgebra.mu ℝ (OrderDual.toDual η) (OrderDual.toDual τ) * stateLogProb p η

/-- Definitional unfolding of `outeraction`. -/
theorem outeraction_def {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T τ : Finset ι) :
    outeraction p T τ =
      ∑ η ∈ T.powerset.filter (τ ⊆ ·),
        IncidenceAlgebra.mu ℝ (OrderDual.toDual η) (OrderDual.toDual τ) * stateLogProb p η :=
  rfl

/-- Alternating-sign subset expansion of `outeraction p T τ`:
`outeraction p T τ = ∑ η ∈ T.powerset.filter (τ ⊆ ·), (-1 : ℝ) ^ (#η - #τ) * stateLogProb p η`. -/
theorem outeraction_eq_sum_pow {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (T τ : Finset ι) :
    outeraction p T τ =
      ∑ η ∈ T.powerset.filter (τ ⊆ ·), (-1 : ℝ) ^ (#η - #τ) * stateLogProb p η := by
  rw [outeraction_def]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [mu_orderDual_finset_eq (Finset.mem_filter.mp hη).2]

/-- Outeraction at the full ambient variable set `T` equals `stateLogProb p T`. -/
@[simp, grind =]
theorem outeraction_self {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T : Finset ι) :
    outeraction p T T = stateLogProb p T := by
  rw [outeraction_eq_sum_pow]
  have hfilt : T.powerset.filter (T ⊆ ·) = {T} := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2, fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
  rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]

/-- Outeraction at the empty subset `∅` equals `(-1 : ℝ) ^ (#T) * mfi p T`. -/
@[simp, grind =]
theorem outeraction_empty {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T : Finset ι) :
    outeraction p T ∅ = (-1 : ℝ) ^ (#T) * mfi p T := by
  rw [outeraction_eq_sum_pow, ← mfiMobius_eq_mfi, mfiMobius_def, Finset.mul_sum]
  have hfilt : T.powerset.filter ((∅ : Finset ι) ⊆ ·) = T.powerset := by
    ext η; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hsub : η ⊆ T := Finset.mem_powerset.mp hη
  rw [IncidenceAlgebra.mu_finset_of_subset hsub, Finset.card_empty, Nat.sub_zero, ← mul_assoc,
    neg_one_pow_mul_sub (Finset.card_le_card hsub)]

/-- Singleton outeraction decomposition for `x ∈ T`:
`outeraction p T {x} = (-1 : ℝ) ^ ((#T : ℤ) - 1) * (mfi p T + mfi p (T.erase x))`. -/
theorem outeraction_singleton_eq {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {T : Finset ι} {x : ι} (hx : x ∈ T) :
    outeraction p T {x} = (-1 : ℝ) ^ ((#T : ℤ) - 1) * (mfi p T + mfi p (T.erase x)) := by
  set T' := T.erase x
  have hx' : x ∉ T' := Finset.notMem_erase x T
  have hT : insert x T' = T := Finset.insert_erase hx
  have hcard : (#T : ℤ) - 1 = (#T' : ℤ) := by
    rw [← hT, Finset.card_insert_of_notMem hx', Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [hcard, zpow_natCast, outeraction_eq_sum_pow, ← hT, filter_singleton_subset_powerset hx',
    Finset.sum_image (insert_injOn_powerset hx')]
  have hmfiT :
      mfi p (insert x T') =
        ∑ η ∈ (insert x T').powerset, (-1 : ℝ) ^ (#(insert x T') - #η) * stateLogProb p η := by
    rw [← mfiMobius_eq_mfi, mfiMobius_def]
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [IncidenceAlgebra.mu_finset_of_subset (Finset.mem_powerset.mp hη)]
  have hmfiT' :
      mfi p T' = ∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#T' - #ξ) * stateLogProb p ξ := by
    rw [← mfiMobius_eq_mfi, mfiMobius_def]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    rw [IncidenceAlgebra.mu_finset_of_subset (Finset.mem_powerset.mp hξ)]
  have hdisj : Disjoint T'.powerset (T'.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro η h₁ h₂
    rcases Finset.mem_image.mp h₂ with ⟨ξ, _, rfl⟩
    exact hx' (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self x ξ))
  rw [hmfiT, hmfiT', Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image (insert_injOn_powerset hx')]
  have hcancel :
      (∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#(insert x T') - #ξ) * stateLogProb p ξ) +
        (∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#T' - #ξ) * stateLogProb p ξ) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
    have hle : #ξ ≤ #T' := Finset.card_le_card (Finset.mem_powerset.mp hξ)
    rw [Finset.card_insert_of_notMem hx', Nat.sub_add_comm hle, pow_succ]
    ring
  have hadd :
      (∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#(insert x T') - #ξ) * stateLogProb p ξ) +
        (∑ ξ ∈ T'.powerset,
          (-1 : ℝ) ^ (#(insert x T') - #(insert x ξ)) * stateLogProb p (insert x ξ)) +
        (∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#T' - #ξ) * stateLogProb p ξ) =
        ∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#T' - #ξ) * stateLogProb p (insert x ξ) := by
    have h1 :
        ∑ ξ ∈ T'.powerset,
          (-1 : ℝ) ^ (#(insert x T') - #(insert x ξ)) * stateLogProb p (insert x ξ) =
          ∑ ξ ∈ T'.powerset, (-1 : ℝ) ^ (#T' - #ξ) * stateLogProb p (insert x ξ) := by
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hxξ : x ∉ ξ := fun h ↦ hx' (Finset.mem_powerset.mp hξ h)
      rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hxξ, Nat.add_sub_add_right]
    rw [h1, add_right_comm, hcancel, zero_add]
  rw [hadd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  have hxξ : x ∉ ξ := fun h ↦ hx' (Finset.mem_powerset.mp hξ h)
  rw [Finset.card_insert_of_notMem hxξ, Finset.card_singleton, Nat.add_sub_cancel, ← mul_assoc,
    neg_one_pow_mul_sub (Finset.card_le_card (Finset.mem_powerset.mp hξ))]

/-- Three-variable singleton outeraction as the sum of 3-point and 2-point interactions:
`outeraction p {i, j, k} {i} = mfi p {i, j, k} + mfi p {j, k}` for distinct `i, j, k`. -/
theorem outeraction_fin3_singleton_eq_add {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    outeraction p {i, j, k} {i} = mfi p {i, j, k} + mfi p {j, k} := by
  have hi : i ∉ ({j, k} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  have hcard : (#({i, j, k} : Finset ι)) = 3 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_pair hjk]
  have herase : ({i, j, k} : Finset ι).erase i = {j, k} := Finset.erase_insert hi
  rw [outeraction_singleton_eq p (Finset.mem_insert_self i {j, k}), hcard, herase]
  norm_num

/-- Three-variable singleton outeraction identities: for distinct `i, j, k` and positive state
probabilities on `{i} ⊆ η ⊆ {i, j, k}`, `outeraction p {i, j, k} {i}` equals both
`mfi p {i, j, k} + mfi p {j, k}` and `Real.log ((p_111 * p_100) / (p_101 * p_110))`. -/
theorem outeraction_fin3_singleton {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h111 : 0 < (p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal)
    (h100 : 0 < (p (fun m ↦ decide (m = i))).toReal)
    (h101 : 0 < (p (fun m ↦ decide (m = i ∨ m = k))).toReal)
    (h110 : 0 < (p (fun m ↦ decide (m = i ∨ m = j))).toReal) :
    outeraction p {i, j, k} {i} = mfi p {i, j, k} + mfi p {j, k} ∧
      outeraction p {i, j, k} {i} =
        Real.log
          (((p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal *
              (p (fun m ↦ decide (m = i))).toReal) /
            ((p (fun m ↦ decide (m = i ∨ m = k))).toReal *
              (p (fun m ↦ decide (m = i ∨ m = j))).toReal)) := by
  refine ⟨outeraction_fin3_singleton_eq_add p hij hik hjk, ?_⟩
  have hi : i ∉ ({j, k} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  rw [outeraction_eq_sum_pow, filter_singleton_subset_powerset hi,
    Finset.sum_image (insert_injOn_powerset hi), sum_powerset_pair_local _ hjk]
  have hci : (#(insert i (∅ : Finset ι))) = 1 := by simp
  have hcij : (#(insert i ({j} : Finset ι))) = 2 := Finset.card_pair hij
  have hcik : (#(insert i ({k} : Finset ι))) = 2 := Finset.card_pair hik
  have hcijk : (#(insert i ({j, k} : Finset ι))) = 3 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_pair hjk]
  have hs_i : insert i (∅ : Finset ι) = {i} := rfl
  have hs_ij : insert i ({j} : Finset ι) = {i, j} := rfl
  have hs_ik : insert i ({k} : Finset ι) = {i, k} := by ext m; simp
  have hs_ijk : insert i ({j, k} : Finset ι) = {i, j, k} := rfl
  rw [hci, hcij, hcik, hcijk, hs_i, hs_ij, hs_ik, hs_ijk]
  simp only [Finset.card_singleton, stateLogProb_apply]
  have hp100 : (fun m : ι ↦ decide (m ∈ ({i} : Finset ι))) = fun m ↦ decide (m = i) := by
    ext m; simp
  have hp110 :
      (fun m : ι ↦ decide (m ∈ ({i, j} : Finset ι))) = fun m ↦ decide (m = i ∨ m = j) := by
    ext m; simp
  have hp101 :
      (fun m : ι ↦ decide (m ∈ ({i, k} : Finset ι))) = fun m ↦ decide (m = i ∨ m = k) := by
    ext m; simp
  have hp111 :
      (fun m : ι ↦ decide (m ∈ ({i, j, k} : Finset ι))) =
        fun m ↦ decide (m = i ∨ m = j ∨ m = k) := by
    ext m; simp
  rw [hp100, hp110, hp101, hp111]
  have hnum : 0 <
      (p (fun m ↦ decide (m = i ∨ m = j ∨ m = k))).toReal *
        (p (fun m ↦ decide (m = i))).toReal := mul_pos h111 h100
  have hden : 0 <
      (p (fun m ↦ decide (m = i ∨ m = k))).toReal *
        (p (fun m ↦ decide (m = i ∨ m = j))).toReal := mul_pos h101 h110
  rw [Real.log_div hnum.ne' hden.ne', Real.log_mul h111.ne' h100.ne',
    Real.log_mul h101.ne' h110.ne']
  norm_num
  ring

/-- Singleton outeraction as a conditioned iterated Boolean derivative on `T.erase x` with
`X_x = true` instead of `false`: for `x ∈ T`, `outeraction p T {x}` equals
`(-1 : ℝ) ^ ((#T : ℤ) - 1) * iterBoolDeriv (T.erase x) (fun y ↦ Real.log (p y).toReal)
(Function.update (fun _ ↦ false) x true)`. -/
theorem outeraction_singleton_eq_cond_mfi {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    {T : Finset ι} {x : ι} (hx : x ∈ T) :
    outeraction p T {x} =
      (-1 : ℝ) ^ ((#T : ℤ) - 1) *
        iterBoolDeriv (T.erase x) (fun y ↦ Real.log (p y).toReal)
          (Function.update (fun _ ↦ false) x true) := by
  have hmfi := mfi_insert_eq_sub p (Finset.notMem_erase x T)
  rw [Finset.insert_erase hx] at hmfi
  rw [outeraction_singleton_eq p hx, hmfi]
  ring

/-- Literal dual-string lattice sum
`∑ s : τ → Bool, (-1 : ℝ) ^ #{i ∈ τ | s i = true} * log p(τ = s, T \ τ = 0)`. -/
def outeractionStringFormula {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (_T τ : Finset ι) : ℝ :=
  ∑ s : τ → Bool,
    (-1 : ℝ) ^ (Finset.univ.filter (fun i : τ ↦ s i = true)).card *
      Real.log (p (fun i ↦ if hi : i ∈ τ then s ⟨i, hi⟩ else false)).toReal

/-- Definitional unfolding of `outeractionStringFormula`. -/
theorem outeractionStringFormula_def {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (T τ : Finset ι) :
    outeractionStringFormula p T τ =
      ∑ s : τ → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : τ ↦ s i = true)).card *
          Real.log (p (fun i ↦ if hi : i ∈ τ then s ⟨i, hi⟩ else false)).toReal :=
  rfl

/-- Evaluation of `outeractionStringFormula p T τ` as `(-1 : ℝ) ^ (#τ) * mfi p τ`, showing that
inverting over `S^{op} = (τ → Bool)^{op}` yields `(-1)^|τ| I(τ)` rather than `outeraction p T τ`.
-/
theorem outeractionStringFormula_eq {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (T τ : Finset ι) :
    outeractionStringFormula p T τ = (-1 : ℝ) ^ (#τ) * mfi p τ := by
  rw [outeractionStringFormula_def, ← mfiMobius_eq_mfi, mfiMobius_eq_sum_strings, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcomp :
      #τ + (Finset.univ.filter (fun i : τ ↦ !(s i))).card =
        (Finset.univ.filter (fun i : τ ↦ s i = true)).card +
          2 * (Finset.univ.filter (fun i : τ ↦ !(s i))).card := by
    have hfilt :
        Finset.univ.filter (fun i : τ ↦ !(s i)) =
          Finset.univ.filter (fun i : τ ↦ ¬ (s i = true)) := by
      ext i; simp
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset τ)) (p := fun i ↦ s i = true)
    rw [← hfilt, Finset.card_univ, Fintype.card_coe] at hsum
    omega
  rw [← mul_assoc, ← pow_add, hcomp, pow_add, pow_mul]
  have hsq : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  rw [hsq, one_pow, mul_one]

/-- Specialization of `outeractionStringFormula` to a singleton `{x}`, giving `-mfi p {x}`. -/
theorem outeractionStringFormula_singleton {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool))
    (T : Finset ι) (x : ι) :
    outeractionStringFormula p T {x} = -mfi p {x} := by
  rw [outeractionStringFormula_eq, Finset.card_singleton, pow_one, neg_one_mul]

end Outeractions

/-! ### 3. Formal surprisal space and commutative diagram -/

section SurprisalDiagram

/-- Formal surprisal vector space `T.powerset → ℝ` spanned by subset indicators on `T.powerset`.
-/
abbrev SurprisalSpace {ι : Type*} (T : Finset ι) : Type _ := T.powerset → ℝ

/-- Canonical basis `surprisalBasis` of `SurprisalSpace T` indexed by `R : T.powerset`. -/
def surprisalBasis {ι : Type*} {T : Finset ι} :
    Module.Basis T.powerset ℝ (SurprisalSpace T) :=
  Pi.basisFun ℝ T.powerset

/-- Definitional unfolding of `surprisalBasis`. -/
theorem surprisalBasis_def {ι : Type*} {T : Finset ι} :
    (surprisalBasis : Module.Basis T.powerset ℝ (SurprisalSpace T)) =
      Pi.basisFun ℝ T.powerset :=
  rfl

/-- Coordinate evaluation of `surprisalBasis R` at `η : T.powerset`. -/
@[simp, grind =]
theorem surprisalBasis_apply {ι : Type*} [DecidableEq ι] {T : Finset ι} (R η : T.powerset) :
    surprisalBasis R η = if η = R then 1 else 0 := by
  rw [surprisalBasis_def, Pi.basisFun_apply, Pi.single_apply]

/-- Linear Möbius operator `M_P` on `(T.powerset → V) →ₗ[ℝ] (T.powerset → V)` defined by
`(mobiusPOpOp f) y = ∑ x : T.powerset, IncidenceAlgebra.mu ℝ x.1 y.1 • f x`. -/
def mobiusPOpOp {ι : Type*} [DecidableEq ι] {T : Finset ι} {V : Type*}
    [AddCommGroup V] [Module ℝ V] :
    (T.powerset → V) →ₗ[ℝ] (T.powerset → V) where
  toFun f y := ∑ x : T.powerset, IncidenceAlgebra.mu ℝ x.1 y.1 • f x
  map_add' f g := by
    ext y
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_comm c, Finset.smul_sum]

/-- Function-level unfolding of `mobiusPOpOp`. -/
theorem mobiusPOpOp_def {ι : Type*} [DecidableEq ι] {T : Finset ι} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : T.powerset → V) :
    mobiusPOpOp f = fun y ↦ ∑ x : T.powerset, IncidenceAlgebra.mu ℝ x.1 y.1 • f x :=
  rfl

/-- Pointwise evaluation of `mobiusPOpOp`. -/
@[simp, grind =]
theorem mobiusPOpOp_apply {ι : Type*} [DecidableEq ι] {T : Finset ι} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : T.powerset → V) (y : T.powerset) :
    mobiusPOpOp f y = ∑ x : T.powerset, IncidenceAlgebra.mu ℝ x.1 y.1 • f x :=
  rfl

/-- Linear dual-lattice Möbius operator `M_{P^{op}}` on `(T.powerset → V) →ₗ[ℝ] (T.powerset → V)`
defined by
`(mobiusPOpDualOp f) y = ∑ x : T.powerset, IncidenceAlgebra.mu ℝ (toDual x.1) (toDual y.1) • f x`.
-/
def mobiusPOpDualOp {ι : Type*} [DecidableEq ι] {T : Finset ι} {V : Type*}
    [AddCommGroup V] [Module ℝ V] :
    (T.powerset → V) →ₗ[ℝ] (T.powerset → V) where
  toFun f y :=
    ∑ x : T.powerset, IncidenceAlgebra.mu ℝ (OrderDual.toDual x.1) (OrderDual.toDual y.1) • f x
  map_add' f g := by
    ext y
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_comm c, Finset.smul_sum]

/-- Function-level unfolding of `mobiusPOpDualOp`. -/
theorem mobiusPOpDualOp_def {ι : Type*} [DecidableEq ι] {T : Finset ι} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : T.powerset → V) :
    mobiusPOpDualOp f =
      fun y ↦
        ∑ x : T.powerset,
          IncidenceAlgebra.mu ℝ (OrderDual.toDual x.1) (OrderDual.toDual y.1) • f x :=
  rfl

/-- Pointwise evaluation of `mobiusPOpDualOp`. -/
@[simp, grind =]
theorem mobiusPOpDualOp_apply {ι : Type*} [DecidableEq ι] {T : Finset ι} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : T.powerset → V) (y : T.powerset) :
    mobiusPOpDualOp f y =
      ∑ x : T.powerset,
        IncidenceAlgebra.mu ℝ (OrderDual.toDual x.1) (OrderDual.toDual y.1) • f x :=
  rfl

/-- Naturality of `mobiusPOpOp` with respect to postcomposition by any `ℝ`-linear map `φ`. -/
theorem linearMap_comp_mobiusPOpOp {ι : Type*} [DecidableEq ι] {T : Finset ι}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (φ : V →ₗ[ℝ] W) (f : T.powerset → V) :
    φ ∘ mobiusPOpOp f = mobiusPOpOp (φ ∘ f) := by
  ext y
  simp [mobiusPOpOp_apply, map_sum, map_smul]

/-- Naturality of `mobiusPOpDualOp` with respect to postcomposition by any `ℝ`-linear map `φ`. -/
theorem linearMap_comp_mobiusPOpDualOp {ι : Type*} [DecidableEq ι] {T : Finset ι}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (φ : V →ₗ[ℝ] W) (f : T.powerset → V) :
    φ ∘ mobiusPOpDualOp f = mobiusPOpDualOp (φ ∘ f) := by
  ext y
  simp [mobiusPOpDualOp_apply, map_sum, map_smul]

/-- Point-surprisal linear map `pointwiseLogMap p x : SurprisalSpace T →ₗ[ℝ] ℝ` sending the
basis vector `surprisalBasis η` to `Real.log (marginalProb p η.1 x)`. -/
def pointwiseLogMap {ι : Type*} [Fintype ι] {T : Finset ι}
    (p : PMF (ι → Bool)) (x : ι → Bool) : SurprisalSpace T →ₗ[ℝ] ℝ where
  toFun v := ∑ η : T.powerset, v η * Real.log (marginalProb p η.1 x)
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `pointwiseLogMap`. -/
theorem pointwiseLogMap_def {ι : Type*} [Fintype ι] {T : Finset ι}
    (p : PMF (ι → Bool)) (x : ι → Bool) :
    ⇑(pointwiseLogMap (T := T) p x) =
      fun v ↦ ∑ η : T.powerset, v η * Real.log (marginalProb p η.1 x) :=
  rfl

/-- Pointwise evaluation of `pointwiseLogMap`. -/
@[simp, grind =]
theorem pointwiseLogMap_apply {ι : Type*} [Fintype ι] {T : Finset ι}
    (p : PMF (ι → Bool)) (x : ι → Bool) (v : SurprisalSpace T) :
    pointwiseLogMap p x v = ∑ η : T.powerset, v η * Real.log (marginalProb p η.1 x) :=
  rfl

/-- Action of `pointwiseLogMap p x` on a canonical basis element `surprisalBasis R`. -/
@[grind =]
theorem pointwiseLogMap_basis {ι : Type*} [Fintype ι] {T : Finset ι}
    (p : PMF (ι → Bool)) (x : ι → Bool) (R : T.powerset) :
    pointwiseLogMap p x (surprisalBasis R) = Real.log (marginalProb p R.1 x) := by
  classical
  simp [pointwiseLogMap_apply]

/-- Expectation linear map `expectationMap p : SurprisalSpace T →ₗ[ℝ] ℝ` sending `surprisalBasis η`
to the expected log-marginal `∑ x, (p x).toReal * Real.log (marginalProb p η.1 x)`. -/
def expectationMap {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    (p : PMF (ι → Bool)) : SurprisalSpace T →ₗ[ℝ] ℝ where
  toFun v :=
    ∑ η : T.powerset,
      v η * ∑ x : ι → Bool, (p x).toReal * Real.log (marginalProb p η.1 x)
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `expectationMap`. -/
theorem expectationMap_def {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    (p : PMF (ι → Bool)) :
    ⇑(expectationMap (T := T) p) =
      fun v ↦
        ∑ η : T.powerset,
          v η * ∑ x : ι → Bool, (p x).toReal * Real.log (marginalProb p η.1 x) :=
  rfl

/-- Pointwise evaluation of `expectationMap`. -/
@[simp, grind =]
theorem expectationMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    (p : PMF (ι → Bool)) (v : SurprisalSpace T) :
    expectationMap p v =
      ∑ η : T.powerset,
        v η * ∑ x : ι → Bool, (p x).toReal * Real.log (marginalProb p η.1 x) :=
  rfl

/-- `expectationMap p v` is the `p`-expectation of `pointwiseLogMap p x v`. -/
theorem expectationMap_eq_sum_pointwiseLogMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} (p : PMF (ι → Bool)) (v : SurprisalSpace T) :
    expectationMap p v = ∑ x : ι → Bool, (p x).toReal * pointwiseLogMap p x v := by
  simp only [expectationMap_apply, pointwiseLogMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  ring

private lemma marginalProb_eq_map_measureReal_local {ι : Type*} [Fintype ι]
    (p : PMF (ι → Bool)) (η : Finset ι) (x : ι → Bool) :
    marginalProb p η x = (p.toMeasure.map η.restrict).real {η.restrict x} := by
  classical
  have hmeas : Measurable (η.restrict : (ι → Bool) → (η → Bool)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  rw [Measure.real,
    Measure.map_apply hmeas (measurableSet_singleton (η.restrict x) :
      MeasurableSet ({η.restrict x} : Set (η → Bool))),
    p.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by
      by_cases hy : y ∈ η.restrict ⁻¹' ({η.restrict x} : Set (η → Bool)) <;>
        [simp [hy, p.apply_ne_top y]; simp [hy]],
    marginalProb_def]
  refine Finset.sum_congr (by ext y; simp) fun y _ ↦ ?_
  have hiff :
      (y ∈ η.restrict ⁻¹' ({η.restrict x} : Set (η → Bool))) ↔ (∀ i ∈ η, y i = x i) := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Subtype.forall]
    rfl
  by_cases hy : ∀ i ∈ η, y i = x i
  · rw [ite_eq_left hy, Set.indicator_of_mem (hiff.mpr hy)]
  · rw [ite_eq_right hy, Set.indicator_of_notMem (mt hiff.mp hy), ENNReal.toReal_zero]

private lemma sum_mul_log_marginalProb_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (η : Finset ι) :
    ∑ x : ι → Bool, (p x).toReal * Real.log (marginalProb p η x) =
      -InformationTheory.subsetEntropyReal p.toMeasure η := by
  classical
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyReal_def, ← Finset.sum_neg_distrib]
  have hmeas : Measurable (η.restrict : (ι → Bool) → (η → Bool)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  have hsing : ∀ z : η → Bool,
      (p.toMeasure.map η.restrict).real {z} =
        ∑ x : ι → Bool, if η.restrict x = z then (p x).toReal else 0 := fun z ↦ by
    rw [Measure.real,
      Measure.map_apply hmeas (measurableSet_singleton z : MeasurableSet ({z} : Set (η → Bool))),
      p.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        by_cases hx : x ∈ η.restrict ⁻¹' ({z} : Set (η → Bool)) <;>
          [simp [hx, p.apply_ne_top x]; simp [hx]]]
    refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
    by_cases hx : η.restrict x = z
    · have hxmem : x ∈ η.restrict ⁻¹' ({z} : Set (η → Bool)) := hx
      rw [Set.indicator_of_mem hxmem, ite_eq_left hx]
    · have hxmem : x ∉ η.restrict ⁻¹' ({z} : Set (η → Bool)) := hx
      rw [Set.indicator_of_notMem hxmem, ENNReal.toReal_zero, ite_eq_right hx]
  have hterm : ∀ z : η → Bool,
      -Real.negMulLog ((p.toMeasure.map η.restrict).real {z}) =
        ∑ x : ι → Bool,
          if η.restrict x = z then (p x).toReal * Real.log (marginalProb p η x) else 0 :=
    fun z ↦ by
      rw [Real.negMulLog, neg_mul, neg_neg, hsing z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : η.restrict x = z
      · rw [ite_eq_left hx, ite_eq_left hx, marginalProb_eq_map_measureReal_local, hx, ← hsing z]
      · rw [ite_eq_right hx, zero_mul, ite_eq_right hx]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
  rw [Finset.sum_eq_single (η.restrict x)]
  · exact (ite_eq_left rfl).symm
  · intro z _ hz
    exact ite_eq_right fun h ↦ hz h.symm
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Action of `expectationMap p` on a canonical basis element `surprisalBasis R`. -/
@[grind =]
theorem expectationMap_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    (p : PMF (ι → Bool)) (R : T.powerset) :
    expectationMap p (surprisalBasis R) = -InformationTheory.subsetEntropyReal p.toMeasure R.1 := by
  simp [expectationMap_apply, sum_mul_log_marginalProb_local]

/-- All-ones/zeros state evaluation linear map `evalMap p T : SurprisalSpace T →ₗ[ℝ] ℝ` sending
`surprisalBasis η` to `stateLogProb p η.1`. -/
def evalMap {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T : Finset ι) :
    SurprisalSpace T →ₗ[ℝ] ℝ where
  toFun v := ∑ η : T.powerset, v η * stateLogProb p η.1
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `evalMap`. -/
theorem evalMap_def {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T : Finset ι) :
    ⇑(evalMap p T) = fun v ↦ ∑ η : T.powerset, v η * stateLogProb p η.1 :=
  rfl

/-- Pointwise evaluation of `evalMap`. -/
@[simp, grind =]
theorem evalMap_apply {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T : Finset ι)
    (v : SurprisalSpace T) :
    evalMap p T v = ∑ η : T.powerset, v η * stateLogProb p η.1 :=
  rfl

/-- Action of `evalMap p T` on a canonical basis element `surprisalBasis R`. -/
@[grind =]
theorem evalMap_basis {ι : Type*} [DecidableEq ι] (p : PMF (ι → Bool)) (T : Finset ι)
    (R : T.powerset) :
    evalMap p T (surprisalBasis R) = stateLogProb p R.1 := by
  simp [evalMap_apply]

private lemma sum_powerset_coe_eq_filter_subset {ι : Type*} [DecidableEq ι]
    {T : Finset ι} (R : T.powerset) (f : Finset ι → ℝ) :
    (∑ η : T.powerset, IncidenceAlgebra.mu ℝ η.1 R.1 * f η.1) =
      ∑ η ∈ R.1.powerset, IncidenceAlgebra.mu ℝ η R.1 * f η := by
  have hRsub : R.1 ⊆ T := Finset.mem_powerset.mp R.2
  refine (Finset.sum_attach T.powerset (fun η ↦ IncidenceAlgebra.mu ℝ η R.1 * f η)).trans ?_
  refine (Finset.sum_subset_zero_on_sdiff (Finset.powerset_mono.mpr hRsub) (fun η hη ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  have hnot : ¬ (η ≤ R.1) := fun h ↦ (Finset.mem_sdiff.mp hη).2 (Finset.mem_powerset.mpr h)
  rw [IncidenceAlgebra.apply_eq_zero_of_not_le hnot, zero_mul]

private lemma sum_powerset_coe_eq_filter_superset {ι : Type*} [DecidableEq ι]
    {T : Finset ι} (R : T.powerset) (f : Finset ι → ℝ) :
    (∑ η : T.powerset,
        IncidenceAlgebra.mu ℝ (OrderDual.toDual η.1) (OrderDual.toDual R.1) * f η.1) =
      ∑ η ∈ T.powerset.filter (R.1 ⊆ ·),
        IncidenceAlgebra.mu ℝ (OrderDual.toDual η) (OrderDual.toDual R.1) * f η := by
  refine (Finset.sum_attach T.powerset
    (fun η ↦ IncidenceAlgebra.mu ℝ (OrderDual.toDual η) (OrderDual.toDual R.1) * f η)).trans ?_
  refine (Finset.sum_filter_of_ne fun η _ hne ↦ ?_).symm
  by_contra hnot
  apply hne
  have hle : ¬ (OrderDual.toDual η ≤ OrderDual.toDual R.1) := hnot
  rw [IncidenceAlgebra.apply_eq_zero_of_not_le hle, zero_mul]

private lemma neg_one_pow_mul_zpow_sub_one (n : ℕ) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ ((n : ℤ) - 1) = -1 := by
  cases n with
  | zero => norm_num
  | succ m =>
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast, pow_succ]
    calc
      ((-1 : ℝ) ^ m * -1) * (-1 : ℝ) ^ m = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * -1 := by ring
      _ = -1 := by rw [hsq, one_mul]

/-- Commutative diagram identity for `expectationMap` and `mobiusPOpOp` (`M_P`):
applying `expectationMap p` after `mobiusPOpOp` on `surprisalBasis` equals
`(-1 : ℝ) ^ (#R.1) * higherMutualInfo p.toMeasure R.1`. -/
theorem expectationMap_comp_mobiusP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (T : Finset ι) :
    ⇑(expectationMap (T := T) p) ∘ mobiusPOpOp surprisalBasis =
      fun R : T.powerset ↦ (-1 : ℝ) ^ (#R.1) * higherMutualInfo p.toMeasure R.1 := by
  ext R
  rw [Function.comp_apply, mobiusPOpOp_apply, map_sum]
  simp only [map_smul, expectationMap_basis, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  rw [sum_powerset_coe_eq_filter_subset R (InformationTheory.subsetEntropyReal p.toMeasure),
    higherMutualInfo_def, ← mul_assoc, neg_one_pow_mul_zpow_sub_one, neg_one_mul]

/-- Commutative diagram identity for `expectationMap` and `mobiusPOpDualOp` (`M_{P^{op}}`):
applying `expectationMap p` after `mobiusPOpDualOp` on `surprisalBasis` equals
`(-1 : ℝ) ^ (#R.1) * dualHigherMutualInfo p.toMeasure T R.1`. -/
theorem expectationMap_comp_mobiusPDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (T : Finset ι) :
    ⇑(expectationMap (T := T) p) ∘ mobiusPOpDualOp surprisalBasis =
      fun R : T.powerset ↦ (-1 : ℝ) ^ (#R.1) * dualHigherMutualInfo p.toMeasure T R.1 := by
  ext R
  rw [Function.comp_apply, mobiusPOpDualOp_apply, map_sum]
  simp only [map_smul, expectationMap_basis, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  rw [sum_powerset_coe_eq_filter_superset R (InformationTheory.subsetEntropyReal p.toMeasure),
    dualHigherMutualInfo_eq_mobius, ← mul_assoc, neg_one_pow_mul_zpow_sub_one, neg_one_mul]

/-- Commutative diagram identity for `evalMap` and `mobiusPOpOp` (`M_P`):
`⇑(evalMap p T) ∘ mobiusPOpOp surprisalBasis = fun R ↦ mfi p R.1`. -/
theorem evalMap_comp_mobiusP {ι : Type*} [DecidableEq ι]
    (p : PMF (ι → Bool)) (T : Finset ι) :
    ⇑(evalMap p T) ∘ mobiusPOpOp surprisalBasis = fun R : T.powerset ↦ mfi p R.1 := by
  ext R
  rw [Function.comp_apply, mobiusPOpOp_apply, map_sum]
  simp only [map_smul, evalMap_basis, smul_eq_mul]
  rw [sum_powerset_coe_eq_filter_subset R (stateLogProb p), ← mfiMobius_def, mfiMobius_eq_mfi]

/-- Commutative diagram identity for `evalMap` and `mobiusPOpDualOp` (`M_{P^{op}}`):
`⇑(evalMap p T) ∘ mobiusPOpDualOp surprisalBasis = fun R ↦ outeraction p T R.1`. -/
theorem evalMap_comp_mobiusPDual {ι : Type*} [DecidableEq ι]
    (p : PMF (ι → Bool)) (T : Finset ι) :
    ⇑(evalMap p T) ∘ mobiusPOpDualOp surprisalBasis =
      fun R : T.powerset ↦ outeraction p T R.1 := by
  ext R
  rw [Function.comp_apply, mobiusPOpDualOp_apply, map_sum]
  simp only [map_smul, evalMap_basis, smul_eq_mul]
  rw [sum_powerset_coe_eq_filter_superset R (stateLogProb p), ← outeraction_def]

/-- Commutative diagram identity for `pointwiseLogMap` and `mobiusPOpOp` (`M_P`):
`⇑(pointwiseLogMap p x) ∘ mobiusPOpOp surprisalBasis =
fun R ↦ (-1 : ℝ) ^ (#R.1) * pointwiseMutualInfo p R.1 x`. -/
theorem pointwiseLogMap_comp_mobiusP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (x : ι → Bool) (T : Finset ι) :
    ⇑(pointwiseLogMap (T := T) p x) ∘ mobiusPOpOp surprisalBasis =
      fun R : T.powerset ↦ (-1 : ℝ) ^ (#R.1) * pointwiseMutualInfo p R.1 x := by
  ext R
  rw [Function.comp_apply, mobiusPOpOp_apply, map_sum]
  simp only [map_smul, pointwiseLogMap_basis, smul_eq_mul]
  rw [sum_powerset_coe_eq_filter_subset R (fun η ↦ Real.log (marginalProb p η x)),
    pointwiseMutualInfo_def, ← mul_assoc]
  have hsq : (-1 : ℝ) ^ (#R.1) * (-1 : ℝ) ^ (#R.1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hsq, one_mul]

/-- Commutative diagram identity for `pointwiseLogMap` and `mobiusPOpDualOp` (`M_{P^{op}}`):
`⇑(pointwiseLogMap p x) ∘ mobiusPOpDualOp surprisalBasis` equals the dual Möbius inversion of
pointwise log-marginals. -/
theorem pointwiseLogMap_comp_mobiusPDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (ι → Bool)) (x : ι → Bool) (T : Finset ι) :
    ⇑(pointwiseLogMap (T := T) p x) ∘ mobiusPOpDualOp surprisalBasis =
      fun R : T.powerset ↦
        ∑ η ∈ T.powerset.filter (R.1 ⊆ ·),
          IncidenceAlgebra.mu ℝ (OrderDual.toDual η) (OrderDual.toDual R.1) *
            Real.log (marginalProb p η x) := by
  ext R
  rw [Function.comp_apply, mobiusPOpDualOp_apply, map_sum]
  simp only [map_smul, pointwiseLogMap_basis, smul_eq_mul]
  exact sum_powerset_coe_eq_filter_superset R (fun η ↦ Real.log (marginalProb p η x))

private lemma fin3_pair01_card : (#({0, 1} : Finset (Fin 3))) = 2 := by decide

private lemma fin3_pair01_filter_superset :
    ({0, 1, 2} : Finset (Fin 3)).powerset.filter (({0, 1} : Finset (Fin 3)) ⊆ ·) =
      {{0, 1}, {0, 1, 2}} := by
  decide

private lemma fin3_state110_eq :
    (fun m : Fin 3 ↦ decide (m ∈ ({0, 1} : Finset (Fin 3)))) = ![true, true, false] := by
  ext m; fin_cases m <;> decide

private lemma fin3_state000_eq :
    (fun _ : Fin 3 ↦ false) = ![false, false, false] := by
  ext m; fin_cases m <;> rfl

private lemma fin3_state100_eq :
    (fun m : Fin 3 ↦ decide (m = (0 : Fin 3))) = ![true, false, false] := by
  ext m; fin_cases m <;> decide

private lemma fin3_state010_eq :
    (fun m : Fin 3 ↦ decide (m = (1 : Fin 3))) = ![false, true, false] := by
  ext m; fin_cases m <;> decide

private lemma fin3_state111_eq :
    (fun m : Fin 3 ↦ decide (m ∈ ({0, 1, 2} : Finset (Fin 3)))) = ![true, true, true] := by
  ext m; fin_cases m <;> decide

/-- Explicit evaluations of all nine cells of the commutative diagram for `T = {0, 1, 2}` and
`R = {0, 1}` on `Fin 3 → Bool` under a strictly positive joint distribution `p`. -/
theorem commDiag_fin3_cells (p : PMF (Fin 3 → Bool)) (hp : ∀ y : Fin 3 → Bool, 0 < (p y).toReal)
    (x : Fin 3 → Bool) :
    let T : Finset (Fin 3) := {0, 1, 2}
    let R : T.powerset := ⟨{0, 1}, by decide⟩
    expectationMap p (surprisalBasis R) =
      -InformationTheory.subsetEntropyReal p.toMeasure {0, 1} ∧
    expectationMap p (mobiusPOpOp surprisalBasis R) =
      higherMutualInfo p.toMeasure {0, 1} ∧
    expectationMap p (mobiusPOpDualOp surprisalBasis R) =
      dualHigherMutualInfo p.toMeasure {0, 1, 2} {0, 1} ∧
    pointwiseLogMap p x (surprisalBasis R) =
      Real.log (marginalProb p {0, 1} x) ∧
    pointwiseLogMap p x (mobiusPOpOp surprisalBasis R) =
      Real.log (marginalProb p {0, 1} x /
        (marginalProb p {0} x * marginalProb p {1} x)) ∧
    pointwiseLogMap p x (mobiusPOpDualOp surprisalBasis R) =
      Real.log (marginalProb p {0, 1} x / marginalProb p {0, 1, 2} x) ∧
    evalMap p T (surprisalBasis R) =
      Real.log (p ![true, true, false]).toReal ∧
    evalMap p T (mobiusPOpOp surprisalBasis R) =
      Real.log
        (((p ![true, true, false]).toReal * (p ![false, false, false]).toReal) /
          ((p ![true, false, false]).toReal * (p ![false, true, false]).toReal)) ∧
    evalMap p T (mobiusPOpDualOp surprisalBasis R) =
      Real.log ((p ![true, true, false]).toReal / (p ![true, true, true]).toReal) := by
  intro T R
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hne_pair : ({0, 1} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  have hsign2 : (-1 : ℝ) ^ (#R.1) = 1 := by
    change (-1 : ℝ) ^ (#({0, 1} : Finset (Fin 3))) = 1
    rw [fin3_pair01_card]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact expectationMap_basis p R
  · have h := congr_fun (expectationMap_comp_mobiusP p T) R
    rw [Function.comp_apply, hsign2, one_mul] at h
    exact h
  · have h := congr_fun (expectationMap_comp_mobiusPDual p T) R
    rw [Function.comp_apply, hsign2, one_mul] at h
    exact h
  · exact pointwiseLogMap_basis p x R
  · have h := congr_fun (pointwiseLogMap_comp_mobiusP p x T) R
    rw [Function.comp_apply, hsign2, one_mul] at h
    exact h.trans (pointwiseMutualInfo_pair p h01
      (marginalProb_pos_of_pos (hp x)) (marginalProb_pos_of_pos (hp x))
      (marginalProb_pos_of_pos (hp x)))
  · have h := congr_fun (pointwiseLogMap_comp_mobiusPDual p x T) R
    rw [Function.comp_apply] at h
    change pointwiseLogMap p x (mobiusPOpDualOp surprisalBasis R) = _
    rw [h]
    change ∑ η ∈ ({0, 1, 2} : Finset (Fin 3)).powerset.filter (({0, 1} : Finset (Fin 3)) ⊆ ·),
        IncidenceAlgebra.mu ℝ (OrderDual.toDual η)
          (OrderDual.toDual ({0, 1} : Finset (Fin 3))) *
          Real.log (marginalProb p η x) = _
    rw [fin3_pair01_filter_superset, Finset.sum_pair hne_pair,
      mu_orderDual_finset_eq Subset.rfl,
      mu_orderDual_finset_eq (by decide : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1, 2})]
    have hc01 : (#({0, 1} : Finset (Fin 3))) = 2 := fin3_pair01_card
    have hc012 : (#({0, 1, 2} : Finset (Fin 3))) = 3 := by decide
    rw [hc01, hc012]
    norm_num
    rw [Real.log_div (marginalProb_pos_of_pos (hp x)).ne'
      (marginalProb_pos_of_pos (hp x)).ne']
    ring
  · rw [evalMap_basis]
    change stateLogProb p {0, 1} = _
    rw [stateLogProb_apply, fin3_state110_eq]
  · have h := congr_fun (evalMap_comp_mobiusP p T) R
    rw [Function.comp_apply] at h
    change evalMap p T (mobiusPOpOp surprisalBasis R) = _
    rw [h]
    change mfi p {0, 1} = _
    have h11 : 0 < (p (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1))).toReal := hp _
    have h00 : 0 < (p (fun _ : Fin 3 ↦ false)).toReal := hp _
    have h10 : 0 < (p (fun m : Fin 3 ↦ decide (m = 0))).toReal := hp _
    have h01' : 0 < (p (fun m : Fin 3 ↦ decide (m = 1))).toReal := hp _
    rw [mfi_pair p h01 h11 h00 h10 h01']
    have h11_eq : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1)) = ![true, true, false] := by
      ext m; fin_cases m <;> decide
    rw [h11_eq, fin3_state000_eq, fin3_state100_eq, fin3_state010_eq]
  · have h := congr_fun (evalMap_comp_mobiusPDual p T) R
    rw [Function.comp_apply] at h
    change evalMap p T (mobiusPOpDualOp surprisalBasis R) = _
    rw [h]
    change outeraction p {0, 1, 2} {0, 1} = _
    rw [outeraction_eq_sum_pow, fin3_pair01_filter_superset, Finset.sum_pair hne_pair]
    have hc01 : (#({0, 1} : Finset (Fin 3))) = 2 := fin3_pair01_card
    have hc012 : (#({0, 1, 2} : Finset (Fin 3))) = 3 := by decide
    rw [hc01, hc012]
    norm_num
    have hs110' : (fun i : Fin 3 ↦ decide (i = 0) || decide (i = 1)) = ![true, true, false] := by
      ext m; fin_cases m <;> decide
    have hs111' :
        (fun i : Fin 3 ↦ decide (i = 0) || (decide (i = 1) || decide (i = 2))) =
          ![true, true, true] := by
      ext m; fin_cases m <;> decide
    rw [hs110', hs111', Real.log_div (hp _).ne' (hp _).ne']
    ring

/-- Linear dependence of `{fun x ↦ Real.log (marginalProb p η x) | η ∈ T.powerset}` for any
joint distribution `p`: the empty subset `∅ ∈ T.powerset` maps to `fun _ ↦ Real.log 1 = 0`. -/
theorem not_linearIndependent_log_marginalProb {ι : Type*} [Fintype ι]
    (p : PMF (ι → Bool)) (T : Finset ι) :
    ¬ LinearIndependent ℝ
      (fun η : T.powerset ↦ fun x : ι → Bool ↦ Real.log (marginalProb p η.1 x)) := by
  intro hli
  have hne := hli.ne_zero ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset T)⟩
  apply hne
  ext x
  simp

/-- Linear dependence of `{fun x ↦ Real.log (marginalProb p η x) | η ∈ T.powerset.erase ∅}`
even on nonempty subsets when two distinct variables `a, b ∈ T` are independent under `p`
(`log p(a, b) = log p(a) + log p(b)`). -/
theorem not_linearIndependent_log_marginalProb_nonempty_of_indep {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : PMF (ι → Bool)) {T : Finset ι} {a b : ι}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hpos_a : ∀ x : ι → Bool, 0 < marginalProb p {a} x)
    (hpos_b : ∀ x : ι → Bool, 0 < marginalProb p {b} x)
    (hind : ∀ x : ι → Bool, marginalProb p {a, b} x = marginalProb p {a} x * marginalProb p {b} x) :
    ¬ LinearIndependent ℝ
      (fun η : T.powerset.erase ∅ ↦ fun x : ι → Bool ↦ Real.log (marginalProb p η.1 x)) := by
  intro hli
  let f : T.powerset.erase ∅ → (ι → Bool) → ℝ :=
    fun η x ↦ Real.log (marginalProb p η.1 x)
  have hab_mem : ({a, b} : Finset ι) ∈ T.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.insert_ne_empty a {b},
      Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)⟩
  have ha_mem : ({a} : Finset ι) ∈ T.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty a,
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha)⟩
  have hb_mem : ({b} : Finset ι) ∈ T.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty b,
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hb)⟩
  let e_ab : T.powerset.erase ∅ := ⟨{a, b}, hab_mem⟩
  let e_a : T.powerset.erase ∅ := ⟨{a}, ha_mem⟩
  let e_b : T.powerset.erase ∅ := ⟨{b}, hb_mem⟩
  have hne1 : e_ab ≠ e_a := by
    intro h
    have hmem : b ∈ ({a} : Finset ι) := by
      change b ∈ e_a.1
      rw [← Subtype.ext_iff.mp h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact hab (Finset.mem_singleton.mp hmem).symm
  have hne2 : e_ab ≠ e_b := by
    intro h
    have hmem : a ∈ ({b} : Finset ι) := by
      change a ∈ e_b.1
      rw [← Subtype.ext_iff.mp h]
      exact Finset.mem_insert_self a {b}
    exact hab (Finset.mem_singleton.mp hmem)
  let c : (T.powerset.erase ∅) →₀ ℝ :=
    Finsupp.single e_ab 1 - Finsupp.single e_a 1 - Finsupp.single e_b 1
  have hcomb : Finsupp.linearCombination ℝ f c = 0 := by
    simp only [c, map_sub, Finsupp.linearCombination_single, one_smul]
    ext x
    simp only [Pi.sub_apply, Pi.zero_apply, f, e_ab, e_a, e_b]
    rw [hind x, Real.log_mul (hpos_a x).ne' (hpos_b x).ne']
    ring
  have hc0 : c = 0 := (linearIndependent_iff.mp hli) c hcomb
  have h1 : c e_ab = (0 : (T.powerset.erase ∅) →₀ ℝ) e_ab := DFunLike.congr_fun hc0 e_ab
  simp only [c, Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply,
    Finsupp.single_apply, hne1.symm, hne2.symm, ↓reduceIte] at h1
  norm_num at h1

end SurprisalDiagram

/-! ### 4. Domain-authentic non-vacuity witness on `Fin 3 → Bool` -/

section Witness

private def witnessWeight (x : Fin 3 → Bool) : ENNReal :=
  if x 0 then
    if x 1 != x 2 then ENNReal.ofReal (3 / 16) else ENNReal.ofReal (1 / 16)
  else
    ENNReal.ofReal (2 / 16)

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  let e : (Fin 3 → Bool) ≃ (Bool × Bool) × Bool :=
    { toFun := fun x ↦ ((x 0, x 1), x 2)
      invFun := fun t ↦ ![t.1.1, t.1.2, t.2]
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun t : (Bool × Bool) × Bool ↦ f ![t.1.1, t.1.2, t.2])
    (fun x ↦ by congr 1; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type]

private lemma witnessWeight_sum : ∑ x : Fin 3 → Bool, witnessWeight x = 1 := by
  rw [sum_fin3_bool]
  simp only [Fintype.sum_bool, witnessWeight]
  norm_num [← ENNReal.ofReal_add]

private lemma witness_subsetEntropyReal_eq (p : PMF (Fin 3 → Bool)) (η : Finset (Fin 3)) :
    InformationTheory.subsetEntropyReal p.toMeasure η =
      ∑ z : η → Bool,
        Real.negMulLog (marginalProb p η (fun i ↦ if hi : i ∈ η then z ⟨i, hi⟩ else false)) := by
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyReal_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hres : η.restrict (fun i ↦ if hi : i ∈ η then z ⟨i, hi⟩ else false) = z := by
    ext ⟨i, hi⟩
    simp [hi]
  rw [marginalProb_eq_map_measureReal_local, hres]

/-- Concrete non-vacuity witness on a strictly positive non-product distribution `p` on
`Fin 3 → Bool`: verifies non-vanishing `dualHigherMutualInfo`, non-vanishing `outeraction`,
strict inequality between `outeractionStringFormula` and `outeraction`, and explicit values
across the commutative diagram. -/
theorem dualLattices_non_product_fin3_witness :
    ∃ p : PMF (Fin 3 → Bool),
      (∀ x : Fin 3 → Bool, 0 < (p x).toReal) ∧
      (p ![true, false, false]).toReal ≠
        marginalProb p {0} ![true, false, false] *
          marginalProb p {1} ![true, false, false] *
          marginalProb p {2} ![true, false, false] ∧
      dualHigherMutualInfo p.toMeasure {0, 1, 2} {0} =
        (1 / 2 : ℝ) * Real.log 2 - (3 / 8 : ℝ) * Real.log 3 ∧
      dualHigherMutualInfo p.toMeasure {0, 1, 2} {0} ≠ 0 ∧
      outeraction p {0, 1, 2} {0} = -2 * Real.log 3 ∧
      outeraction p {0, 1, 2} {0} ≠ 0 ∧
      outeractionStringFormula p {0, 1, 2} {0} = Real.log 2 ∧
      outeractionStringFormula p {0, 1, 2} {0} ≠ outeraction p {0, 1, 2} {0} ∧
      (let T : Finset (Fin 3) := {0, 1, 2}
       let R : T.powerset := ⟨{0, 1}, by decide⟩
       expectationMap p (mobiusPOpDualOp surprisalBasis R) =
         dualHigherMutualInfo p.toMeasure {0, 1, 2} {0, 1} ∧
       evalMap p T (mobiusPOpDualOp surprisalBasis R) = Real.log 3) := by
  let p : PMF (Fin 3 → Bool) := PMF.ofFintype witnessWeight witnessWeight_sum
  have hp_val : ∀ x : Fin 3 → Bool,
      (p x).toReal =
        if x 0 then (if x 1 != x 2 then (3 / 16 : ℝ) else 1 / 16) else 2 / 16 := by
    intro x
    change (witnessWeight x).toReal = _
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [witnessWeight, h0, h1, h2] <;> norm_num
  have hp_abc : ∀ a b c : Bool,
      (p ![a, b, c]).toReal =
        if a then (if b != c then (3 / 16 : ℝ) else 1 / 16) else 2 / 16 :=
    fun a b c ↦ hp_val ![a, b, c]
  have hp_pos : ∀ x : Fin 3 → Bool, 0 < (p x).toReal := by
    intro x
    rw [hp_val x]
    split_ifs <;> norm_num
  have hm_eval : ∀ (η : Finset (Fin 3)) (x : Fin 3 → Bool),
      marginalProb p η x =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          if (∀ i ∈ η, (![a, b, c] : Fin 3 → Bool) i = x i) then (p ![a, b, c]).toReal else 0 := by
    intro η x
    rw [marginalProb_def]
    convert sum_fin3_bool _
  have hm0_t : marginalProb p {0} ![true, false, false] = 1 / 2 := by
    rw [hm_eval]; simp only [Fintype.sum_bool, hp_abc]; norm_num
  have hm1_f : marginalProb p {1} ![true, false, false] = 1 / 2 := by
    rw [hm_eval]; simp only [Fintype.sum_bool, hp_abc]; norm_num
  have hm2_f : marginalProb p {2} ![true, false, false] = 1 / 2 := by
    rw [hm_eval]; simp only [Fintype.sum_bool, hp_abc]; norm_num
  have hnonprod :
      (p ![true, false, false]).toReal ≠
        marginalProb p {0} ![true, false, false] *
          marginalProb p {1} ![true, false, false] *
          marginalProb p {2} ![true, false, false] := by
    rw [hp_abc, hm0_t, hm1_f, hm2_f]
    norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hout0 : outeraction p {0, 1, 2} {0} = -2 * Real.log 3 := by
    have h := (outeraction_fin3_singleton p h01 h02 h12
      (hp_pos _) (hp_pos _) (hp_pos _) (hp_pos _)).2
    have hs111 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1 ∨ m = 2)) = ![true, true, true] := by
      ext m; fin_cases m <;> decide
    have hs100 : (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] := fin3_state100_eq
    have hs101 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 2)) = ![true, false, true] := by
      ext m; fin_cases m <;> decide
    have hs110 : (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1)) = ![true, true, false] := by
      ext m; fin_cases m <;> decide
    rw [hs111, hs100, hs101, hs110, hp_abc, hp_abc, hp_abc, hp_abc] at h
    norm_num at h
    have h9 : (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [h, h9, Real.log_zpow]
    ring
  have hout0_ne : outeraction p {0, 1, 2} {0} ≠ 0 := by
    rw [hout0]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hstr0 : outeractionStringFormula p {0, 1, 2} {0} = Real.log 2 := by
    rw [outeractionStringFormula_singleton, mfi_singleton p 0 (hp_pos _) (hp_pos _),
      fin3_state100_eq, fin3_state000_eq, hp_abc, hp_abc]
    norm_num
    have hhalf : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf, Real.log_inv, neg_neg]
  have hstr_ne : outeractionStringFormula p {0, 1, 2} {0} ≠ outeraction p {0, 1, 2} {0} := by
    rw [hstr0, hout0]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hH0 : InformationTheory.subsetEntropyReal p.toMeasure {0} = Real.log 2 := by
    rw [witness_subsetEntropyReal_eq]
    let e : (({0} : Finset (Fin 3)) → Bool) ≃ Bool :=
      { toFun := fun z ↦ z ⟨0, Finset.mem_singleton_self 0⟩
        invFun := fun b _ ↦ b
        left_inv := fun z ↦ by
          ext ⟨i, hi⟩
          obtain rfl := Finset.mem_singleton.mp hi
          rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun b ↦ Real.negMulLog (marginalProb p {0} ![b, false, false]))
      (fun z ↦ by
        congr 2; ext i; fin_cases i
        · rfl
        · simp
        · simp)]
    have hmarg : ∀ b : Bool, marginalProb p {0} ![b, false, false] = 1 / 2 := by
      intro b
      rw [hm_eval]
      cases b <;> simp only [Fintype.sum_bool, hp_abc] <;> norm_num
    have hhalf : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    simp_rw [hmarg, Fintype.sum_bool, Real.negMulLog, hhalf, Real.log_inv]
    ring
  have hH01 : InformationTheory.subsetEntropyReal p.toMeasure {0, 1} = 2 * Real.log 2 := by
    rw [witness_subsetEntropyReal_eq]
    let e : (({0, 1} : Finset (Fin 3)) → Bool) ≃ Bool × Bool :=
      { toFun := fun z ↦
          (z ⟨0, Finset.mem_insert_self 0 {1}⟩,
            z ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩)
        invFun := fun ab i ↦ if i.1 = 0 then ab.1 else ab.2
        left_inv := fun z ↦ by
          ext ⟨i, hi⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rfl
          · obtain rfl := Finset.mem_singleton.mp hi
            rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun ab : Bool × Bool ↦
      Real.negMulLog (marginalProb p {0, 1} ![ab.1, ab.2, false])) (fun z ↦ by
        congr 2; ext i; fin_cases i <;> rfl)]
    have hmarg : ∀ a b : Bool, marginalProb p {0, 1} ![a, b, false] = 1 / 4 := by
      intro a b
      rw [hm_eval]
      cases a <;> cases b <;> simp only [Fintype.sum_bool, hp_abc] <;> norm_num
    rw [Fintype.sum_prod_type]
    simp only [hmarg, Fintype.sum_bool, Real.negMulLog]
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [h4, Real.log_zpow]
    ring
  have hH02 : InformationTheory.subsetEntropyReal p.toMeasure {0, 2} = 2 * Real.log 2 := by
    rw [witness_subsetEntropyReal_eq]
    let e : (({0, 2} : Finset (Fin 3)) → Bool) ≃ Bool × Bool :=
      { toFun := fun z ↦
          (z ⟨0, Finset.mem_insert_self 0 {2}⟩,
            z ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)⟩)
        invFun := fun ac i ↦ if i.1 = 0 then ac.1 else ac.2
        left_inv := fun z ↦ by
          ext ⟨i, hi⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rfl
          · obtain rfl := Finset.mem_singleton.mp hi
            rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun ac : Bool × Bool ↦
      Real.negMulLog (marginalProb p {0, 2} ![ac.1, false, ac.2])) (fun z ↦ by
        congr 2; ext i; fin_cases i <;> rfl)]
    have hmarg : ∀ a c : Bool, marginalProb p {0, 2} ![a, false, c] = 1 / 4 := by
      intro a c
      rw [hm_eval]
      cases a <;> cases c <;> simp only [Fintype.sum_bool, hp_abc] <;> norm_num
    rw [Fintype.sum_prod_type]
    simp only [hmarg, Fintype.sum_bool, Real.negMulLog]
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [h4, Real.log_zpow]
    ring
  have hH012 :
      InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} =
        (7 / 2 : ℝ) * Real.log 2 - (3 / 8 : ℝ) * Real.log 3 := by
    have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    rw [huniv, InformationTheory.subsetEntropyReal_univ,
      InformationTheory.shannonEntropyReal_toMeasure,
      InformationTheory.pmfShannonEntropyReal_def, sum_fin3_bool]
    simp only [Fintype.sum_bool, hp_abc, Real.negMulLog]
    norm_num
    have h1_8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
    have h1_16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) := by norm_num
    have h3_16 : (3 / 16 : ℝ) = 3 * (2 : ℝ) ^ (-4 : ℤ) := by norm_num
    rw [h1_8, h1_16, h3_16, Real.log_mul (by norm_num) (zpow_ne_zero _ (by norm_num)),
      Real.log_zpow, Real.log_zpow]
    ring
  have hd0 :
      dualHigherMutualInfo p.toMeasure {0, 1, 2} {0} =
        (1 / 2 : ℝ) * Real.log 2 - (3 / 8 : ℝ) * Real.log 3 := by
    rw [dualHigherMutualInfo_fin3_singleton p.toMeasure h01 h02 h12, hH0, hH01, hH02, hH012]
    ring
  have hd0_ne : dualHigherMutualInfo p.toMeasure {0, 1, 2} {0} ≠ 0 := by
    rw [hd0]
    intro heq
    have h4 : 4 * Real.log 2 = 3 * Real.log 3 := by linarith
    have hpow : Real.log ((2 : ℝ) ^ 4) = Real.log ((3 : ℝ) ^ 3) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      exact h4
    have hinj : (2 : ℝ) ^ 4 = (3 : ℝ) ^ 3 :=
      Real.log_injOn_pos (by norm_num) (by norm_num) hpow
    norm_num at hinj
  refine ⟨p, hp_pos, hnonprod, hd0, hd0_ne, hout0, hout0_ne, hstr0, hstr_ne, ?_⟩
  intro T R
  have hcells := commDiag_fin3_cells p hp_pos (fun _ ↦ false)
  refine ⟨hcells.2.2.1, ?_⟩
  rw [hcells.2.2.2.2.2.2.2.2, hp_abc, hp_abc]
  norm_num

end Witness

end Papers.arxiv_2205_04440

end
