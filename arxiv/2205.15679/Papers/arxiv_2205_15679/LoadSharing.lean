module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilio De Santis, Fabio Spizzichino,
   "Existence and construction of voting situations concordant with ranking patterns",
   arXiv:2205.15679v1, https://arxiv.org/abs/2205.15679v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2205_15679.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-Dependent Load-Sharing Models and `LS(ε, σ)`

Formalization of the Appendix (`main.tex:2308-2504`) of Emilio De Santis and Fabio Spizzichino,
*Existence and construction of voting situations concordant with ranking patterns*
(`arXiv:2205.15679`).

## Main declarations

* `PrefixTuple`, `PrefixTuple.toFinset`, `PrefixTuple.ofPerm`, `AvoidTuple`: injective `k`-tuples
  and avoidance sets `D(A, k)` (eq. `insiemeD`).
* `OrderDependentLS`, `OrderDependentLS.totalRate`, `LoadSharingParams`,
  `LoadSharingParams.totalRate`, `LoadSharingParams.toOrderDependent`: order-dependent and
  non-order-dependent load-sharing parameter families (eqs. `DefTHLSMNv`, `muodeNv`).
* `lsPrefixWeight`, `lsPermWeight`, `sum_lsPrefixWeight_eq_one`, `sum_lsPermWeight_eq_one`:
  explicit prefix and permutation weights (eqs. `ProbConditJinLSNv`, `dispoNv`).
* `cumSumEquiv`, `lsConeMeasure`, `lsMeasure`, `isProbabilityMeasure_lsMeasure`,
  `lsMeasure_absolutelyContinuous_volume`, `lsMeasure_ae_pos`, `isNoTie_lsMeasure`: genuine
  absolutely continuous joint probability law on `Fin m → ℝ`.
* `permProb_lsMeasure`, `prefixEvent`, `prefixProb_lsMeasure`, `cond_prefixEvent_snoc_lsMeasure`,
  `winProb_lsMeasure`: exact permutation, prefix, conditional prefix-transition, and winning
  probability formulas (eqs. `ProbConditJinLSNv`, `dispoNv`, `formulata`).
* `exists_orderDependentLS_of_pmf`: realization of any permutation `PMF` (Theorem 1 of [DS22]).
* `IsAdmissibleEps`, `lsEpsilonParams`, `lsEpsilonMeasure`, `totalRate_lsEpsilonParams`,
  `winProb_lsEpsilon_eq_of_eq_above`, `winProb_lsEpsilon_eq_inv_card_of_zero_above`: the special
  family `LS(ε, σ)` (eq. `scelta1Nv`, Remark `richiamare`, eqs. `MdefNv`, `UltimeAlfsCostanti`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### Prefix tuples and avoidance tuples -/

/-- An injective `k`-tuple `(i_1, ..., i_k)` of distinct elements of `Fin m`. -/
abbrev PrefixTuple (m k : ℕ) := {t : Fin k → Fin m // Function.Injective t}

/-- Underlying set of coordinates `{i_1, ..., i_k}` of a prefix tuple. -/
def PrefixTuple.toFinset {m k : ℕ} (t : PrefixTuple m k) : Finset (Fin m) := Finset.univ.image t.1

@[simp] theorem PrefixTuple.mem_toFinset_iff {m k : ℕ} (t : PrefixTuple m k) (j : Fin m) :
    j ∈ t.toFinset ↔ ∃ r : Fin k, t.1 r = j := by simp [PrefixTuple.toFinset]

@[simp] theorem PrefixTuple.card_toFinset {m k : ℕ} (t : PrefixTuple m k) :
    t.toFinset.card = k := by
  rw [PrefixTuple.toFinset, Finset.card_image_of_injective _ t.2, Finset.card_univ,
    Fintype.card_fin]

/-- The unique empty prefix tuple of length `0`. -/
def PrefixTuple.empty (m : ℕ) : PrefixTuple m 0 := ⟨Fin.elim0, fun a _ ↦ Fin.elim0 a⟩

@[simp] theorem PrefixTuple.toFinset_empty (m : ℕ) : (PrefixTuple.empty m).toFinset = ∅ := by
  ext j; simp [PrefixTuple.empty]

/-- Any prefix tuple of length `0` equals `PrefixTuple.empty m`. -/
theorem PrefixTuple.eq_empty {m : ℕ} (t : PrefixTuple m 0) : t = PrefixTuple.empty m :=
  Subtype.ext (funext fun r ↦ Fin.elim0 r)

/-- Truncation of a prefix tuple of length `k` to its first `r ≤ k` coordinates. -/
def PrefixTuple.take {m k : ℕ} (t : PrefixTuple m k) (r : ℕ) (hr : r ≤ k) : PrefixTuple m r :=
  ⟨fun i ↦ t.1 ⟨i.1, lt_of_lt_of_le i.2 hr⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (t.2 h))⟩

@[simp] theorem PrefixTuple.take_apply {m k : ℕ} (t : PrefixTuple m k) (r : ℕ) (hr : r ≤ k)
    (i : Fin r) : (t.take r hr).1 i = t.1 ⟨i.1, lt_of_lt_of_le i.2 hr⟩ := rfl

@[simp] theorem PrefixTuple.take_self {m k : ℕ} (t : PrefixTuple m k) : t.take k le_rfl = t :=
  Subtype.ext (funext fun _ ↦ rfl)

theorem PrefixTuple.take_take {m k : ℕ} (t : PrefixTuple m k) {r s : ℕ} (hs : s ≤ r)
    (hr : r ≤ k) : (t.take r hr).take s hs = t.take s (le_trans hs hr) :=
  Subtype.ext (funext fun _ ↦ rfl)

theorem PrefixTuple.take_toFinset_subset {m k : ℕ} (t : PrefixTuple m k) (r : ℕ) (hr : r ≤ k) :
    (t.take r hr).toFinset ⊆ t.toFinset := fun _ hj ↦ by
  rcases (PrefixTuple.mem_toFinset_iff _ _).mp hj with ⟨i, rfl⟩
  exact (PrefixTuple.mem_toFinset_iff _ _).mpr ⟨⟨i.1, lt_of_lt_of_le i.2 hr⟩, rfl⟩

/-- The `r`-th entry of a prefix tuple does not lie in the first `r` entries. -/
theorem PrefixTuple.not_mem_take_toFinset {m k : ℕ} (t : PrefixTuple m k) (r : Fin k) :
    t.1 r ∉ (t.take r.1 (le_of_lt r.2)).toFinset := fun hmem ↦ by
  rcases (PrefixTuple.mem_toFinset_iff _ _).mp hmem with ⟨i, hi⟩
  have h1 : i.1 = r.1 := congrArg Fin.val (t.2 hi); have := i.2; omega

/-- Append a fresh element `j ∉ t.toFinset` to the end of a prefix tuple `t`. -/
def PrefixTuple.snoc {m k : ℕ} (t : PrefixTuple m k) (j : Fin m) (hj : j ∉ t.toFinset) :
    PrefixTuple m (k + 1) :=
  ⟨fun r ↦ if h : r.1 < k then t.1 ⟨r.1, h⟩ else j, by
    intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
    · exact Fin.ext (Fin.mk.inj (t.2 hab))
    · exact absurd ((PrefixTuple.mem_toFinset_iff t j).mpr ⟨⟨a.1, ha⟩, hab⟩) hj
    · exact absurd ((PrefixTuple.mem_toFinset_iff t j).mpr ⟨⟨b.1, hb⟩, hab.symm⟩) hj
    · have := a.2; have := b.2; exact Fin.ext (by omega)⟩

theorem PrefixTuple.snoc_apply {m k : ℕ} (t : PrefixTuple m k) (j : Fin m) (hj : j ∉ t.toFinset)
    (r : Fin (k + 1)) : (t.snoc j hj).1 r = if h : r.1 < k then t.1 ⟨r.1, h⟩ else j := rfl

@[simp] theorem PrefixTuple.snoc_castSucc {m k : ℕ} (t : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t.toFinset) (r : Fin k) : (t.snoc j hj).1 r.castSucc = t.1 r := by
  simp [PrefixTuple.snoc, r.2]

@[simp] theorem PrefixTuple.snoc_last {m k : ℕ} (t : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t.toFinset) : (t.snoc j hj).1 (Fin.last k) = j := by simp [PrefixTuple.snoc]

@[simp] theorem PrefixTuple.take_snoc {m k : ℕ} (t : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t.toFinset) : (t.snoc j hj).take k (Nat.le_succ k) = t :=
  Subtype.ext (funext fun _ ↦ by simp [PrefixTuple.take, PrefixTuple.snoc])

theorem PrefixTuple.take_snoc_of_le {m k : ℕ} (t : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t.toFinset) {r : ℕ} (hr : r ≤ k) :
    (t.snoc j hj).take r (le_trans hr (Nat.le_succ k)) = t.take r hr := by
  rw [← PrefixTuple.take_take (t.snoc j hj) hr (Nat.le_succ k), PrefixTuple.take_snoc]

/-- Decomposition of length-`(k + 1)` prefix tuples into a length-`k` prefix and a fresh entry. -/
def PrefixTuple.snocEquiv (m k : ℕ) :
    (Σ t : PrefixTuple m k, {j : Fin m // j ∉ t.toFinset}) ≃ PrefixTuple m (k + 1) where
  toFun p := p.1.snoc p.2.1 p.2.2
  invFun s := ⟨s.take k (Nat.le_succ k), ⟨s.1 (Fin.last k), s.not_mem_take_toFinset (Fin.last k)⟩⟩
  left_inv := fun ⟨t, ⟨j, hj⟩⟩ ↦ by
    refine Sigma.ext (PrefixTuple.take_snoc t j hj) ?_; dsimp only
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [PrefixTuple.take_snoc])).mpr
      (PrefixTuple.snoc_last t j hj)
  right_inv s := Subtype.ext (funext fun r ↦ by
    simp only [PrefixTuple.snoc, PrefixTuple.take]; split_ifs with hr
    · rfl
    · exact congrArg s.1 (Fin.ext (show k = r.1 by have := r.2; omega)))

/-- The length-`k` prefix tuple `(π 0, ..., π (k - 1))` extracted from a permutation `π`. -/
def PrefixTuple.ofPerm {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) : PrefixTuple m k :=
  ⟨fun r ↦ π ⟨r.1, lt_of_lt_of_le r.2 hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (π.injective h))⟩

@[simp] theorem PrefixTuple.ofPerm_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m)
    (r : Fin k) :
    (PrefixTuple.ofPerm π k hk).1 r = π ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := rfl

theorem PrefixTuple.take_ofPerm {m : ℕ} (π : Equiv.Perm (Fin m)) {r k : ℕ} (hrk : r ≤ k)
    (hkm : k ≤ m) :
    (PrefixTuple.ofPerm π k hkm).take r hrk = PrefixTuple.ofPerm π r (le_trans hrk hkm) :=
  Subtype.ext (funext fun _ ↦ rfl)

/-- Equivalence between `Equiv.Perm (Fin m)` and full-length prefix tuples `PrefixTuple m m`. -/
noncomputable def PrefixTuple.ofPermEquiv (m : ℕ) : Equiv.Perm (Fin m) ≃ PrefixTuple m m where
  toFun π := PrefixTuple.ofPerm π m le_rfl
  invFun t := Equiv.ofBijective t.1 (Finite.injective_iff_bijective.mp t.2)
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Set `D(A, k)` of all injective `k`-tuples of elements outside `A` (eq. `insiemeD`). -/
def AvoidTuple {m : ℕ} (A : Finset (Fin m)) (k : ℕ) : Finset (PrefixTuple m k) :=
  Finset.univ.filter fun t ↦ Disjoint t.toFinset A

theorem mem_avoidTuple_iff {m : ℕ} {A : Finset (Fin m)} {k : ℕ} {t : PrefixTuple m k} :
    t ∈ AvoidTuple A k ↔ Disjoint t.toFinset A := by simp [AvoidTuple]

theorem not_mem_toFinset_of_mem_avoidTuple {m : ℕ} {A : Finset (Fin m)} {k : ℕ}
    {t : PrefixTuple m k} (ht : t ∈ AvoidTuple A k) {j : Fin m} (hj : j ∈ A) :
    j ∉ t.toFinset := Finset.disjoint_right.mp (mem_avoidTuple_iff.mp ht) hj

private theorem card_subtype_not_mem {m : ℕ} (s : Finset (Fin m)) :
    Fintype.card {j : Fin m // j ∉ s} = m - s.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-! ### Order-dependent and non-order-dependent load-sharing parameters -/

/-- Parameter family `M` of an order-dependent load-sharing model on `m` components, specifying
non-negative conditional failure rates `μ_j(i_1, ..., i_k)` with positive total rate at every
prefix `t` of length `k < m`. -/
structure OrderDependentLS (m : ℕ) where
  /-- Rate `μ_j(i_1, ..., i_k)` for surviving component `j ∉ {i_1, ..., i_k}`. -/
  rate : ∀ (k : ℕ), k < m → ∀ (t : PrefixTuple m k) (j : Fin m), j ∉ t.toFinset → ℝ
  /-- Every component rate is non-negative. -/
  rate_nonneg : ∀ k hk t j hj, 0 ≤ rate k hk t j hj
  /-- Total hazard rate over all surviving components is strictly positive. -/
  totalRate_pos : ∀ k hk t, 0 < ∑ j : {j : Fin m // j ∉ t.toFinset}, rate k hk t j.1 j.2

/-- Total hazard rate `M(i_1, ..., i_k) = ∑_{j ∉ {i_1, ..., i_k}} μ_j(i_1, ..., i_k)`
(eq. `muodeNv`). -/
def OrderDependentLS.totalRate {m : ℕ} (M : OrderDependentLS m) (k : ℕ) (hk : k < m)
    (t : PrefixTuple m k) : ℝ := ∑ j : {j : Fin m // j ∉ t.toFinset}, M.rate k hk t j.1 j.2

theorem OrderDependentLS.totalRate_def {m : ℕ} (M : OrderDependentLS m) (k : ℕ) (hk : k < m)
    (t : PrefixTuple m k) :
    M.totalRate k hk t = ∑ j : {j : Fin m // j ∉ t.toFinset}, M.rate k hk t j.1 j.2 := rfl

theorem OrderDependentLS.totalRate_pos' {m : ℕ} (M : OrderDependentLS m) (k : ℕ) (hk : k < m)
    (t : PrefixTuple m k) : 0 < M.totalRate k hk t := M.totalRate_pos k hk t

theorem OrderDependentLS.rate_congr {m : ℕ} (M : OrderDependentLS m) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hk : k₁ = k₂) {t₁ : PrefixTuple m k₁} {t₂ : PrefixTuple m k₂}
    (ht : HEq t₁ t₂) {j₁ j₂ : Fin m} (hj : j₁ = j₂)
    (h1 : j₁ ∉ t₁.toFinset) (h2 : j₂ ∉ t₂.toFinset) :
    M.rate k₁ hk₁ t₁ j₁ h1 = M.rate k₂ hk₂ t₂ j₂ h2 := by
  subst hk; subst hj; cases eq_of_heq ht; rfl

theorem OrderDependentLS.totalRate_congr {m : ℕ} (M : OrderDependentLS m) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hk : k₁ = k₂) {t₁ : PrefixTuple m k₁} {t₂ : PrefixTuple m k₂}
    (ht : HEq t₁ t₂) : M.totalRate k₁ hk₁ t₁ = M.totalRate k₂ hk₂ t₂ := by
  subst hk; cases eq_of_heq ht; rfl

/-- Parameter family of a non-order-dependent load-sharing model, where the hazard rate `μ_j(I)`
depends only on the unordered subset `I ⊆ Fin m` of already-failed components. -/
structure LoadSharingParams (m : ℕ) where
  /-- Rate `μ_j(I)` for surviving component `j ∉ I`. -/
  rate : ∀ (I : Finset (Fin m)) (j : Fin m), j ∉ I → ℝ
  /-- Every component rate is non-negative. -/
  rate_nonneg : ∀ I j hj, 0 ≤ rate I j hj
  /-- Total hazard rate over surviving components is strictly positive when `I ≠ Finset.univ`. -/
  totalRate_pos : ∀ I : Finset (Fin m), I ≠ Finset.univ →
    0 < ∑ j : {j : Fin m // j ∉ I}, rate I j.1 j.2

/-- Total hazard rate `M(I) = ∑_{j ∉ I} μ_j(I)` of a non-order-dependent load-sharing model. -/
def LoadSharingParams.totalRate {m : ℕ} (M : LoadSharingParams m) (I : Finset (Fin m)) : ℝ :=
  ∑ j : {j : Fin m // j ∉ I}, M.rate I j.1 j.2

/-- Embed a non-order-dependent load-sharing parameter family as an order-dependent one. -/
def LoadSharingParams.toOrderDependent {m : ℕ} (M : LoadSharingParams m) : OrderDependentLS m where
  rate _ _ t j hj := M.rate t.toFinset j hj
  rate_nonneg _ _ t j hj := M.rate_nonneg t.toFinset j hj
  totalRate_pos _ hk t := M.totalRate_pos t.toFinset fun heq ↦ by
    have hc := congrArg Finset.card heq
    rw [t.card_toFinset, Finset.card_univ, Fintype.card_fin] at hc; omega

@[simp] theorem LoadSharingParams.toOrderDependent_rate {m : ℕ} (M : LoadSharingParams m) (k : ℕ)
    (hk : k < m) (t : PrefixTuple m k) (j : Fin m) (hj : j ∉ t.toFinset) :
    M.toOrderDependent.rate k hk t j hj = M.rate t.toFinset j hj := rfl

@[simp] theorem LoadSharingParams.toOrderDependent_totalRate {m : ℕ} (M : LoadSharingParams m)
    (k : ℕ) (hk : k < m) (t : PrefixTuple m k) :
    M.toOrderDependent.totalRate k hk t = M.totalRate t.toFinset := rfl

/-! ### Explicit prefix and permutation weights -/

/-- Explicit prefix probability weight
`∏_{k=0}^{h-1} μ_{t_k}(t_0, ..., t_{k-1}) / M(t_0, ..., t_{k-1})` (eq. `dispoNv`). -/
noncomputable def lsPrefixWeight {m : ℕ} (M : OrderDependentLS m) (h : ℕ) (hh : h ≤ m)
    (t : PrefixTuple m h) : ℝ :=
  ∏ k : Fin h,
    M.rate k.1 (lt_of_lt_of_le k.2 hh) (t.take k.1 (le_of_lt k.2)) (t.1 k)
      (t.not_mem_take_toFinset k) /
    M.totalRate k.1 (lt_of_lt_of_le k.2 hh) (t.take k.1 (le_of_lt k.2))

/-- Explicit full permutation probability weight `p_m(π)` (eq. `dispoNv` for `h = m`). -/
noncomputable def lsPermWeight {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) : ℝ :=
  lsPrefixWeight M m le_rfl (PrefixTuple.ofPerm π m le_rfl)

theorem lsPrefixWeight_def {m : ℕ} (M : OrderDependentLS m) (h : ℕ) (hh : h ≤ m)
    (t : PrefixTuple m h) :
    lsPrefixWeight M h hh t =
      ∏ k : Fin h,
        M.rate k.1 (lt_of_lt_of_le k.2 hh) (t.take k.1 (le_of_lt k.2)) (t.1 k)
          (t.not_mem_take_toFinset k) /
        M.totalRate k.1 (lt_of_lt_of_le k.2 hh) (t.take k.1 (le_of_lt k.2)) := rfl

theorem lsPermWeight_def {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    lsPermWeight M π = lsPrefixWeight M m le_rfl (PrefixTuple.ofPerm π m le_rfl) := rfl

@[simp] theorem lsPrefixWeight_zero {m : ℕ} (M : OrderDependentLS m) (t : PrefixTuple m 0) :
    lsPrefixWeight M 0 (Nat.zero_le m) t = 1 := by simp [lsPrefixWeight]

/-- Recursive factorization of `lsPrefixWeight` on appending one surviving component. -/
theorem lsPrefixWeight_snoc {m : ℕ} (M : OrderDependentLS m) (k : ℕ) (hk : k < m)
    (t : PrefixTuple m k) (j : Fin m) (hj : j ∉ t.toFinset) :
    lsPrefixWeight M (k + 1) hk (t.snoc j hj) =
      lsPrefixWeight M k (le_of_lt hk) t * (M.rate k hk t j hj / M.totalRate k hk t) := by
  unfold lsPrefixWeight; rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have ht := t.take_snoc_of_le j hj (le_of_lt r.2)
    exact congrArg₂ (· / ·) (M.rate_congr _ _ rfl (heq_of_eq ht) (t.snoc_castSucc j hj r) _ _)
      (M.totalRate_congr _ _ rfl (heq_of_eq ht))
  · have ht := t.take_snoc j hj
    exact congrArg₂ (· / ·) (M.rate_congr _ _ rfl (heq_of_eq ht) (t.snoc_last j hj) _ _)
      (M.totalRate_congr _ _ rfl (heq_of_eq ht))

/-- Every prefix weight is non-negative. -/
theorem lsPrefixWeight_nonneg {m : ℕ} (M : OrderDependentLS m) (h : ℕ) (hh : h ≤ m)
    (t : PrefixTuple m h) : 0 ≤ lsPrefixWeight M h hh t :=
  Finset.prod_nonneg fun _ _ ↦
    div_nonneg (M.rate_nonneg _ _ _ _ _) (le_of_lt (M.totalRate_pos' _ _ _))

/-- Every permutation weight is non-negative. -/
theorem lsPermWeight_nonneg {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    0 ≤ lsPermWeight M π := lsPrefixWeight_nonneg M m le_rfl _

/-- Summing `lsPrefixWeight` over all length-`r` extensions of a fixed length-`h` prefix `t`
recovers `lsPrefixWeight M h hh t`. -/
theorem sum_lsPrefixWeight_take_eq {m : ℕ} (M : OrderDependentLS m) (h : ℕ) (hh : h ≤ m)
    (t : PrefixTuple m h) (r : ℕ) (hhr : h ≤ r) (hrm : r ≤ m) :
    ∑ s ∈ Finset.univ.filter (fun s : PrefixTuple m r ↦ s.take h hhr = t),
      lsPrefixWeight M r hrm s = lsPrefixWeight M h hh t := by
  induction r, hhr using Nat.le_induction with
  | base =>
    rw [show Finset.univ.filter (fun s : PrefixTuple m h ↦ s.take h le_rfl = t) = {t} by
      ext s; simp [PrefixTuple.take_self], Finset.sum_singleton]
  | succ r hhr ih =>
    have hrm' : r ≤ m := le_of_lt hrm
    let S := Finset.univ.filter (fun s : PrefixTuple m r ↦ s.take h hhr = t)
    have hbij : ∑ s ∈ Finset.univ.filter (fun s : PrefixTuple m (r + 1) ↦
          s.take h (le_trans hhr (Nat.le_succ r)) = t), lsPrefixWeight M (r + 1) hrm s =
        ∑ p : Σ s : PrefixTuple m r, {j : Fin m // j ∉ s.toFinset},
          if p.1 ∈ S then lsPrefixWeight M (r + 1) hrm (p.1.snoc p.2.1 p.2.2) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ ↦ (PrefixTuple.snocEquiv m r).symm s) ?_
        (fun _ _ _ _ heq ↦ (PrefixTuple.snocEquiv m r).symm.injective heq) ?_
        (fun s _ ↦ congrArg (lsPrefixWeight M (r + 1) hrm)
          ((PrefixTuple.snocEquiv m r).apply_symm_apply s).symm)
      · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        change (s.take r (Nat.le_succ r)).take h hhr = t; rwa [PrefixTuple.take_take]
      · intro p hp
        refine ⟨PrefixTuple.snocEquiv m r p, ?_, (PrefixTuple.snocEquiv m r).symm_apply_apply p⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        change (p.1.snoc p.2.1 p.2.2).take h (le_trans hhr (Nat.le_succ r)) = t
        rwa [PrefixTuple.take_snoc_of_le _ _ _ hhr]
    rw [hbij, Fintype.sum_sigma]
    have hinner : ∀ s : PrefixTuple m r,
        (∑ j : {j : Fin m // j ∉ s.toFinset},
          if s ∈ S then lsPrefixWeight M (r + 1) hrm (s.snoc j.1 j.2) else 0) =
        if s ∈ S then lsPrefixWeight M r hrm' s else 0 := fun s ↦ by
      by_cases hs : s ∈ S
      · simp only [hs, ↓reduceIte, lsPrefixWeight_snoc M r hrm s]
        rw [← Finset.mul_sum, ← Finset.sum_div]
        change lsPrefixWeight M r hrm' s * (M.totalRate r hrm s / M.totalRate r hrm s) = _
        rw [div_self (ne_of_gt (M.totalRate_pos' r hrm s)), mul_one]
      · simp [hs]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; exact ih hrm'

/-- The prefix weights over all length-`h` prefix tuples sum to `1`. -/
theorem sum_lsPrefixWeight_eq_one {m : ℕ} (M : OrderDependentLS m) (h : ℕ) (hh : h ≤ m) :
    ∑ t : PrefixTuple m h, lsPrefixWeight M h hh t = 1 := by
  have h1 := sum_lsPrefixWeight_take_eq M 0 (Nat.zero_le m) (PrefixTuple.empty m) h
    (Nat.zero_le h) hh
  rwa [show Finset.univ.filter (fun s : PrefixTuple m h ↦
    s.take 0 (Nat.zero_le h) = PrefixTuple.empty m) = Finset.univ by
      ext s; simp [PrefixTuple.eq_empty], lsPrefixWeight_zero] at h1

/-- Summing `lsPermWeight` over all permutations beginning with prefix `t` equals
`lsPrefixWeight M h hh t`. -/
theorem sum_lsPermWeight_of_prefix {m : ℕ} (M : OrderDependentLS m) (h : ℕ) (hh : h ≤ m)
    (t : PrefixTuple m h) :
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ PrefixTuple.ofPerm π h hh = t),
      lsPermWeight M π = lsPrefixWeight M h hh t := by
  rw [← sum_lsPrefixWeight_take_eq M h hh t m hh le_rfl]
  refine Finset.sum_bij (fun π _ ↦ PrefixTuple.ofPermEquiv m π) ?_
    (fun _ _ _ _ heq ↦ (PrefixTuple.ofPermEquiv m).injective heq) ?_ fun _ _ ↦ rfl
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    change (PrefixTuple.ofPerm π m le_rfl).take h hh = t; rwa [PrefixTuple.take_ofPerm]
  · intro s hs
    refine ⟨(PrefixTuple.ofPermEquiv m).symm s, ?_, (PrefixTuple.ofPermEquiv m).apply_symm_apply s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [← PrefixTuple.take_ofPerm ((PrefixTuple.ofPermEquiv m).symm s) hh le_rfl]
    change ((PrefixTuple.ofPermEquiv m) ((PrefixTuple.ofPermEquiv m).symm s)).take h hh = t
    rwa [(PrefixTuple.ofPermEquiv m).apply_symm_apply]

/-- The full permutation weights sum to `1`. -/
theorem sum_lsPermWeight_eq_one {m : ℕ} (M : OrderDependentLS m) :
    ∑ π : Equiv.Perm (Fin m), lsPermWeight M π = 1 := by
  have h1 := sum_lsPermWeight_of_prefix M 0 (Nat.zero_le m) (PrefixTuple.empty m)
  rwa [show Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    PrefixTuple.ofPerm π 0 (Nat.zero_le m) = PrefixTuple.empty m) = Finset.univ by
      ext π; simp [PrefixTuple.eq_empty], lsPrefixWeight_zero] at h1

/-! ### Cumulative-sum linear equivalence and exponential measure properties -/

private theorem fin_Iic_zero {m : ℕ} (hm : 0 < m) :
    Finset.Iic (⟨0, hm⟩ : Fin m) = {⟨0, hm⟩} := by
  ext r; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]; omega

private theorem fin_Iic_succ {m n : ℕ} (hn : n + 1 < m) :
    Finset.Iic (⟨n + 1, hn⟩ : Fin m) =
      insert ⟨n + 1, hn⟩ (Finset.Iic ⟨n, Nat.lt_of_succ_lt hn⟩) := by
  ext r; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]; omega

/-- Cumulative-sum linear equivalence mapping inter-failure waiting times `s : Fin m → ℝ` to
ordered failure times `x : Fin m → ℝ` realizing permutation `π`, so
`x (π k) = ∑_{r ≤ k} s r`. -/
def cumSumEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun s i := ∑ r ∈ Finset.Iic (π.symm i), s r
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ ↦ (Finset.mul_sum _ _ _).symm
  invFun x k := if hk : k.1 = 0 then x (π k) else x (π k) - x (π ⟨k.1 - 1, by omega⟩)
  left_inv s := funext fun k ↦ by
    dsimp only; split_ifs with hk
    · rw [Equiv.symm_apply_apply, show k = ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ from Fin.ext hk,
        fin_Iic_zero, Finset.sum_singleton]
    · have hk2 := k.2
      have hkm : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (show k.1 = (k.1 - 1) + 1 by omega)
      have hnot : (⟨(k.1 - 1) + 1, by omega⟩ : Fin m) ∉ Finset.Iic ⟨k.1 - 1, by omega⟩ := by
        simp [Fin.le_iff_val_le_val]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      conv_lhs => rw [hkm, fin_Iic_succ, Finset.sum_insert hnot]
      rw [← hkm]; ring
  right_inv x := by
    have hrec : ∀ (n : ℕ) (hn : n < m),
        (∑ r ∈ Finset.Iic (⟨n, hn⟩ : Fin m),
          if hr : r.1 = 0 then x (π r) else x (π r) - x (π ⟨r.1 - 1, by omega⟩)) =
        x (π ⟨n, hn⟩) := fun n ↦ by
      induction n with
      | zero => intro hn; rw [fin_Iic_zero hn, Finset.sum_singleton]; simp
      | succ n ih =>
        intro hn
        have hnot : (⟨n + 1, hn⟩ : Fin m) ∉ Finset.Iic ⟨n, Nat.lt_of_succ_lt hn⟩ := by
          simp [Fin.le_iff_val_le_val]
        rw [fin_Iic_succ hn, Finset.sum_insert hnot, ih (Nat.lt_of_succ_lt hn)]; simp
    funext i; simpa using hrec (π.symm i).1 (π.symm i).2

@[simp] theorem cumSumEquiv_apply_perm {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Fin m → ℝ)
    (k : Fin m) : cumSumEquiv π s (π k) = ∑ r ∈ Finset.Iic k, s r := by simp [cumSumEquiv]

theorem measurable_cumSumEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) : Measurable (cumSumEquiv π) :=
  (cumSumEquiv π).toLinearMap.continuous_of_finiteDimensional.measurable

theorem det_cumSumEquiv_ne_zero {m : ℕ} (π : Equiv.Perm (Fin m)) :
    LinearMap.det (cumSumEquiv π : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ≠ 0 := fun h0 ↦ by
  have hid : (cumSumEquiv π).toLinearMap.comp (cumSumEquiv π).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ (cumSumEquiv π).apply_symm_apply x
  have hmul : LinearMap.det ((cumSumEquiv π).toLinearMap.comp (cumSumEquiv π).symm.toLinearMap) =
      1 := by rw [hid, LinearMap.det_id]
  rw [LinearMap.det_comp, h0, zero_mul] at hmul; exact zero_ne_one hmul

theorem quasiMeasurePreserving_cumSumEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) :
    QuasiMeasurePreserving (cumSumEquiv π) volume volume :=
  Measure.LinearMap.quasiMeasurePreserving volume (cumSumEquiv π).toLinearMap
    (det_cumSumEquiv_ne_zero π)

private theorem cumSumEquiv_pos {m : ℕ} (π : Equiv.Perm (Fin m)) {s : Fin m → ℝ}
    (hs : ∀ k, 0 < s k) (i : Fin m) : 0 < cumSumEquiv π s i :=
  Finset.sum_pos (fun r _ ↦ hs r) ⟨π.symm i, Finset.mem_Iic.mpr le_rfl⟩

theorem cumSumEquiv_mem_permEvent {m : ℕ} (π : Equiv.Perm (Fin m)) {s : Fin m → ℝ}
    (hs : ∀ k, 0 < s k) : cumSumEquiv π s ∈ permEvent (fun i x ↦ x i) π := fun a b hab ↦ by
  simp only [cumSumEquiv_apply_perm]
  exact Finset.sum_lt_sum_of_subset
    (fun _ hr ↦ Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hr) (le_of_lt hab)))
    (Finset.mem_Iic.mpr le_rfl) (fun hb ↦ not_le_of_gt hab (Finset.mem_Iic.mp hb))
    (hs b) (fun r _ _ ↦ le_of_lt (hs r))

private theorem expMeasure_Iic_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ProbabilityTheory.expMeasure r (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  change (volume.withDensity (ProbabilityTheory.exponentialPDF r)) (Set.Iic x) = _
  rw [withDensity_apply _ measurableSet_Iic,
    ProbabilityTheory.lintegral_exponentialPDF_eq_antiDeriv hr x, ite_eq_left hx]

theorem expMeasure_Ioi_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ProbabilityTheory.expMeasure r (Set.Ioi x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic_of_nonneg hr hx,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  ring_nf

private theorem expMeasure_Ioi_zero {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.expMeasure r (Set.Ioi 0) = 1 := by
  rw [expMeasure_Ioi_of_nonneg hr le_rfl]; simp

theorem expMeasure_Ioc_of_nonneg {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    ProbabilityTheory.expMeasure r (Set.Ioc a b) =
      ENNReal.ofReal (Real.exp (-(r * a)) - Real.exp (-(r * b))) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hdiff : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext y; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]; tauto
  rw [hdiff, measure_sdiff (Set.Iic_subset_Iic.mpr hab) measurableSet_Iic.nullMeasurableSet
    (measure_ne_top _ _), expMeasure_Iic_of_nonneg hr (le_trans ha hab),
    expMeasure_Iic_of_nonneg hr ha,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  ring_nf

private theorem measure_pi_absolutelyContinuous {n : ℕ}
    {μ ν : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    by_cases hne : s.Nonempty
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        rcases hne with ⟨y, hy⟩; rwa [Subsingleton.elim x y]
      rw [huniv] at hs
      exact absurd ((show Measure.pi ν Set.univ = 1 by simp).symm.trans hs) one_ne_zero
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    rw [((measurePreserving_piFinSuccAbove μ 0).symm).map_eq.symm,
      ((measurePreserving_piFinSuccAbove ν 0).symm).map_eq.symm]
    exact ((h 0).prod (ih fun i ↦ h i.succ)).map e.symm.measurable

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-! ### Joint probability measure `lsMeasure` of an order-dependent load-sharing model -/

/-- Product exponential waiting-time measure on `Fin m → ℝ` for permutation `π`, with step-`k`
exponential rate `M.totalRate k (PrefixTuple.ofPerm π k)`. -/
noncomputable def lsExpPi {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    Measure (Fin m → ℝ) :=
  Measure.pi fun k : Fin m ↦ ProbabilityTheory.expMeasure
    (M.totalRate k.1 k.2 (PrefixTuple.ofPerm π k.1 (le_of_lt k.2)))

theorem lsExpPi_def {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    lsExpPi M π = Measure.pi fun k : Fin m ↦ ProbabilityTheory.expMeasure
      (M.totalRate k.1 k.2 (PrefixTuple.ofPerm π k.1 (le_of_lt k.2))) := rfl

theorem lsExpFactor_prob {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m))
    (k : Fin m) : IsProbabilityMeasure (ProbabilityTheory.expMeasure
      (M.totalRate k.1 k.2 (PrefixTuple.ofPerm π k.1 (le_of_lt k.2)))) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (M.totalRate_pos' _ _ _)

theorem isProbabilityMeasure_lsExpPi {m : ℕ} (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) : IsProbabilityMeasure (lsExpPi M π) := by
  have := lsExpFactor_prob M π; unfold lsExpPi; infer_instance

theorem lsExpPi_ae_pos {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    ∀ᵐ s ∂(lsExpPi M π), ∀ k : Fin m, 0 < s k := by
  have := lsExpFactor_prob M π; have := isProbabilityMeasure_lsExpPi M π
  have hset : {s : Fin m → ℝ | ∀ k, 0 < s k} = Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ) := by
    ext s; simp
  have hm : MeasurableSet {s : Fin m → ℝ | ∀ k, 0 < s k} := by
    rw [hset]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have h1 : lsExpPi M π {s : Fin m → ℝ | ∀ k, 0 < s k} = 1 := by
    rw [hset, lsExpPi, Measure.pi_pi]
    exact Finset.prod_eq_one fun k _ ↦ expMeasure_Ioi_zero (M.totalRate_pos' _ _ _)
  rw [ae_iff]; change lsExpPi M π ({s : Fin m → ℝ | ∀ k, 0 < s k}ᶜ) = 0
  rw [prob_compl_eq_one_sub hm, h1, tsub_self]

/-- Cone component measure on `Fin m → ℝ` associated to permutation `π`: pushforward of
independent exponential waiting times with rates `M(π|_k)` under `cumSumEquiv π`. -/
noncomputable def lsConeMeasure {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    Measure (Fin m → ℝ) :=
  (Measure.pi fun k : Fin m ↦ ProbabilityTheory.expMeasure
    (M.totalRate k.1 k.2 (PrefixTuple.ofPerm π k.1 (le_of_lt k.2)))).map (cumSumEquiv π)

theorem lsConeMeasure_eq_map_lsExpPi {m : ℕ} (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) : lsConeMeasure M π = (lsExpPi M π).map (cumSumEquiv π) := rfl

/-- Joint probability measure of an order-dependent load-sharing model on `Fin m → ℝ` as a
mixture of the cone measures `lsConeMeasure M π` weighted by `lsPermWeight M π`. -/
noncomputable def lsMeasure {m : ℕ} (M : OrderDependentLS m) : Measure (Fin m → ℝ) :=
  ∑ π : Equiv.Perm (Fin m), ENNReal.ofReal (lsPermWeight M π) • lsConeMeasure M π

theorem lsMeasure_apply {m : ℕ} (M : OrderDependentLS m) (s : Set (Fin m → ℝ)) :
    lsMeasure M s =
      ∑ π : Equiv.Perm (Fin m), ENNReal.ofReal (lsPermWeight M π) * lsConeMeasure M π s := by
  rw [lsMeasure, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul]

/-- Each cone component measure `lsConeMeasure M π` is a probability measure. -/
instance isProbabilityMeasure_lsConeMeasure {m : ℕ} (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) : IsProbabilityMeasure (lsConeMeasure M π) := by
  have := isProbabilityMeasure_lsExpPi M π; rw [lsConeMeasure_eq_map_lsExpPi]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_cumSumEquiv π).aemeasurable).mpr this

/-- `lsMeasure M` is a probability measure on `Fin m → ℝ`. -/
instance isProbabilityMeasure_lsMeasure {m : ℕ} (M : OrderDependentLS m) :
    IsProbabilityMeasure (lsMeasure M) := by
  constructor; rw [lsMeasure_apply]; simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ lsPermWeight_nonneg M π),
    sum_lsPermWeight_eq_one, ENNReal.ofReal_one]

/-- Each cone component measure is absolutely continuous with respect to Lebesgue measure. -/
theorem lsConeMeasure_absolutelyContinuous_volume {m : ℕ} (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) : lsConeMeasure M π ≪ volume := by
  have := lsExpFactor_prob M π
  have hpi : lsExpPi M π ≪ volume := by
    rw [lsExpPi, volume_pi]
    exact measure_pi_absolutelyContinuous fun _ ↦ withDensity_absolutelyContinuous volume _
  rw [lsConeMeasure_eq_map_lsExpPi]
  exact (hpi.map (measurable_cumSumEquiv π)).trans
    (quasiMeasurePreserving_cumSumEquiv π).absolutelyContinuous

/-- The joint distribution `lsMeasure M` is absolutely continuous with respect to Lebesgue
measure on `Fin m → ℝ`. -/
theorem lsMeasure_absolutelyContinuous_volume {m : ℕ} (M : OrderDependentLS m) :
    lsMeasure M ≪ volume :=
  Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ by
    rw [lsMeasure_apply]
    exact Finset.sum_eq_zero fun π _ ↦ by
      rw [lsConeMeasure_absolutelyContinuous_volume M π hs, mul_zero]

private theorem lsConeMeasure_eq_one_of_pos_subset {m : ℕ} (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) {S : Set (Fin m → ℝ)} (hSm : MeasurableSet S)
    (hS : ∀ s : Fin m → ℝ, (∀ k, 0 < s k) → cumSumEquiv π s ∈ S) :
    lsConeMeasure M π S = 1 := by
  have := isProbabilityMeasure_lsExpPi M π; refine le_antisymm prob_le_one ?_
  rw [lsConeMeasure_eq_map_lsExpPi, Measure.map_apply (measurable_cumSumEquiv π) hSm]
  have hae : (Set.univ : Set (Fin m → ℝ)) ≤ᵐ[lsExpPi M π] cumSumEquiv π ⁻¹' S := by
    filter_upwards [lsExpPi_ae_pos M π] with s hs _; exact hS s hs
  simpa [measure_univ] using measure_mono_ae hae

private theorem lsConeMeasure_permEvent_self {m : ℕ} (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) : lsConeMeasure M π (permEvent (fun i x ↦ x i) π) = 1 :=
  lsConeMeasure_eq_one_of_pos_subset M π
    (measurableSet_permEvent (fun i ↦ measurable_pi_apply i) π)
    (fun _ hs ↦ cumSumEquiv_mem_permEvent π hs)

private theorem lsConeMeasure_permEvent_of_ne {m : ℕ} (M : OrderDependentLS m)
    {π₁ π₂ : Equiv.Perm (Fin m)} (hne : π₁ ≠ π₂) :
    lsConeMeasure M π₁ (permEvent (fun i x ↦ x i) π₂) = 0 := by
  have hc : lsConeMeasure M π₁ ((permEvent (fun i (x : Fin m → ℝ) ↦ x i) π₁)ᶜ) = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_permEvent (fun i ↦ measurable_pi_apply i) π₁),
      lsConeMeasure_permEvent_self, tsub_self]
  exact measure_mono_null (pairwise_disjoint_permEvent _ hne).subset_compl_left hc

theorem measurableSet_all_gt {m : ℕ} (t : ℝ) :
    MeasurableSet {x : Fin m → ℝ | ∀ i, t < x i} := by
  rw [show {x : Fin m → ℝ | ∀ i, t < x i} = ⋂ i : Fin m, {x | t < x i} by ext x; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

/-- Under `lsMeasure M`, all failure times `x i` are almost surely strictly positive. -/
theorem lsMeasure_ae_pos {m : ℕ} (M : OrderDependentLS m) :
    ∀ᵐ x ∂(lsMeasure M), ∀ i : Fin m, 0 < x i := by
  have h1 : lsMeasure M {x : Fin m → ℝ | ∀ i, 0 < x i} = 1 := by
    rw [lsMeasure_apply]
    have hcone : ∀ π : Equiv.Perm (Fin m),
        lsConeMeasure M π {x : Fin m → ℝ | ∀ i, 0 < x i} = 1 := fun π ↦
      lsConeMeasure_eq_one_of_pos_subset M π (measurableSet_all_gt 0)
        (fun _ hs i ↦ cumSumEquiv_pos π hs i)
    simp_rw [hcone, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ lsPermWeight_nonneg M π),
      sum_lsPermWeight_eq_one, ENNReal.ofReal_one]
  rw [ae_iff]; change lsMeasure M ({x : Fin m → ℝ | ∀ i, 0 < x i}ᶜ) = 0
  rw [prob_compl_eq_one_sub (measurableSet_all_gt 0), h1, tsub_self]

/-- The coordinate random variables under `lsMeasure M` satisfy the no-tie condition. -/
theorem isNoTie_lsMeasure {m : ℕ} (M : OrderDependentLS m) :
    IsNoTie (lsMeasure M) (fun i x ↦ x i) := fun i j hij ↦ by
  have hcone : ∀ π : Equiv.Perm (Fin m), lsConeMeasure M π {x : Fin m → ℝ | x i ≠ x j} = 1 := by
    intro π; refine le_antisymm prob_le_one ?_; rw [← lsConeMeasure_permEvent_self M π]
    refine measure_mono fun x hx heq ↦ hij ?_
    exact π.symm.injective ((show StrictMono (fun r : Fin m ↦ x (π r)) from hx).injective
      (by simpa using heq))
  rw [lsMeasure_apply]; simp_rw [hcone, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ lsPermWeight_nonneg M π),
    sum_lsPermWeight_eq_one, ENNReal.ofReal_one]

/-! ### Exact permutation, prefix, and winning probabilities -/

/-- Exact permutation probability under `lsMeasure M`: `p_m(π) = lsPermWeight M π`
(eq. `dispoNv` for `h = m`). -/
theorem permProb_lsMeasure {m : ℕ} (M : OrderDependentLS m) (π : Equiv.Perm (Fin m)) :
    permProb (lsMeasure M) (fun i x ↦ x i) π = lsPermWeight M π := by
  rw [permProb_def, measureReal_def, lsMeasure_apply, Finset.sum_eq_single π]
  · rw [lsConeMeasure_permEvent_self, mul_one, ENNReal.toReal_ofReal (lsPermWeight_nonneg M π)]
  · intro π' _ hne; rw [lsConeMeasure_permEvent_of_ne M hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ π) h

/-- Event `{J_1 = t_0, ..., J_h = t_{h-1}}` that the first `h` order statistics occur in the
exact strict order specified by `t : PrefixTuple m h`. -/
def prefixEvent {m h : ℕ} (t : PrefixTuple m h) : Set (Fin m → ℝ) :=
  {x | StrictMono (fun r : Fin h ↦ x (t.1 r)) ∧
    ∀ r : Fin h, ∀ j : Fin m, j ∉ t.toFinset → x (t.1 r) < x j}

theorem prefixEvent_def {m h : ℕ} (t : PrefixTuple m h) :
    prefixEvent t = {x | StrictMono (fun r : Fin h ↦ x (t.1 r)) ∧
      ∀ r : Fin h, ∀ j : Fin m, j ∉ t.toFinset → x (t.1 r) < x j} := rfl

theorem measurableSet_prefixEvent {m h : ℕ} (t : PrefixTuple m h) :
    MeasurableSet (prefixEvent t) := by
  have heq : prefixEvent t =
      (⋂ (a : Fin h) (b : Fin h) (_ : a < b), {x : Fin m → ℝ | x (t.1 a) < x (t.1 b)}) ∩
      (⋂ (r : Fin h) (j : Fin m) (_ : j ∉ t.toFinset), {x : Fin m → ℝ | x (t.1 r) < x j}) := by
    ext x; simp only [prefixEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, StrictMono]
  rw [heq]
  exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply (t.1 a)) (measurable_pi_apply (t.1 b))).inter
    (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply (t.1 r)) (measurable_pi_apply j))

private theorem mem_prefixEvent_of_mem_permEvent_iff {m h : ℕ} (hh : h ≤ m)
    {t : PrefixTuple m h} {π : Equiv.Perm (Fin m)} {x : Fin m → ℝ}
    (hx : x ∈ permEvent (fun i y ↦ y i) π) :
    x ∈ prefixEvent t ↔ PrefixTuple.ofPerm π h hh = t := by
  have hsm : StrictMono (fun r : Fin m ↦ x (π r)) := hx
  refine ⟨fun ⟨hsmt, hdom⟩ ↦ Subtype.ext (funext fun ⟨n, hn⟩ ↦ ?_), fun hEq ↦ ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hnm : n < m := lt_of_lt_of_le hn hh; let j := π ⟨n, hnm⟩
      have hlt_absurd : ¬ (x (t.1 ⟨n, hn⟩) < x j) := fun hlt ↦ by
        have hidx : π.symm (t.1 ⟨n, hn⟩) < ⟨n, hnm⟩ := hsm.lt_iff_lt.mp (by simpa [j] using hlt)
        have hprev := ih (π.symm (t.1 ⟨n, hn⟩)).1 hidx (lt_trans hidx hn)
        have heq : t.1 ⟨(π.symm (t.1 ⟨n, hn⟩)).1, lt_trans hidx hn⟩ = t.1 ⟨n, hn⟩ := by
          simpa [PrefixTuple.ofPerm] using hprev.symm
        have hval : (π.symm (t.1 ⟨n, hn⟩)).1 = n := congrArg Fin.val (t.2 heq)
        exact ne_of_lt hidx (Fin.ext hval)
      have hjmem : j ∈ t.toFinset := by by_contra hnot; exact hlt_absurd (hdom ⟨n, hn⟩ j hnot)
      rcases (PrefixTuple.mem_toFinset_iff t j).mp hjmem with ⟨s, hs⟩
      have hsn : s.1 = n := by
        rcases lt_trichotomy s.1 n with hlt | heq | hgt
        · have : π ⟨s.1, lt_of_lt_of_le s.2 hh⟩ = π ⟨n, hnm⟩ := by
            simpa [PrefixTuple.ofPerm, j] using (ih s.1 hlt s.2).trans hs
          exact absurd (congrArg Fin.val (π.injective this)) (ne_of_lt hlt)
        · exact heq
        · exact absurd (hs ▸ hsmt (show (⟨n, hn⟩ : Fin h) < s from hgt)) hlt_absurd
      exact ((Fin.ext hsn : s = (⟨n, hn⟩ : Fin h)) ▸ hs).symm
  · subst hEq
    refine ⟨fun _ _ hab ↦ hsm (show (⟨_, _⟩ : Fin m) < ⟨_, _⟩ from hab), fun r j hj ↦ ?_⟩
    have hge : h ≤ (π.symm j).1 := by
      by_contra hlt; push Not at hlt
      exact hj ((PrefixTuple.mem_toFinset_iff _ _).mpr
        ⟨⟨(π.symm j).1, hlt⟩, by simp [PrefixTuple.ofPerm]⟩)
    have hlt : (⟨r.1, lt_of_lt_of_le r.2 hh⟩ : Fin m) < π.symm j := by
      change r.1 < (π.symm j).1; have := r.2; omega
    simpa [PrefixTuple.ofPerm] using hsm hlt

theorem lsConeMeasure_prefixEvent {m h : ℕ} (M : OrderDependentLS m) (hh : h ≤ m)
    (t : PrefixTuple m h) (π : Equiv.Perm (Fin m)) :
    lsConeMeasure M π (prefixEvent t) = if PrefixTuple.ofPerm π h hh = t then 1 else 0 := by
  split_ifs with heq
  · refine le_antisymm prob_le_one ?_; rw [← lsConeMeasure_permEvent_self M π]
    exact measure_mono fun _ hx ↦ (mem_prefixEvent_of_mem_permEvent_iff hh hx).mpr heq
  · have hsub : prefixEvent t ⊆ (permEvent (fun i x ↦ x i) π)ᶜ := fun _ hx hp ↦
      heq ((mem_prefixEvent_of_mem_permEvent_iff hh hp).mp hx)
    have hc : lsConeMeasure M π ((permEvent (fun i (x : Fin m → ℝ) ↦ x i) π)ᶜ) = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_permEvent (fun i ↦ measurable_pi_apply i) π),
        lsConeMeasure_permEvent_self, tsub_self]
    exact measure_mono_null hsub hc

/-- Exact `ℝ≥0∞`-valued prefix measure under `lsMeasure M`. -/
theorem prefixMeasure_lsMeasure {m h : ℕ} (M : OrderDependentLS m) (hh : h ≤ m)
    (t : PrefixTuple m h) :
    lsMeasure M (prefixEvent t) = ENNReal.ofReal (lsPrefixWeight M h hh t) := by
  rw [lsMeasure_apply]
  simp_rw [lsConeMeasure_prefixEvent M hh t, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter,
    ← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ lsPermWeight_nonneg M π),
    sum_lsPermWeight_of_prefix]

/-- Exact prefix probability `P(J_1 = t_0, ..., J_h = t_{h-1}) = lsPrefixWeight M h hh t`
(eq. `dispoNv`). -/
theorem prefixProb_lsMeasure {m h : ℕ} (M : OrderDependentLS m) (hh : h ≤ m)
    (t : PrefixTuple m h) : (lsMeasure M).real (prefixEvent t) = lsPrefixWeight M h hh t := by
  rw [measureReal_def, prefixMeasure_lsMeasure M hh t,
    ENNReal.toReal_ofReal (lsPrefixWeight_nonneg M h hh t)]

/-- Extending a prefix tuple shrinks the corresponding prefix event. -/
theorem prefixEvent_snoc_subset {m k : ℕ} (t : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t.toFinset) : prefixEvent (t.snoc j hj) ⊆ prefixEvent t := by
  intro x ⟨hsm, hlt⟩
  refine ⟨fun a b hab ↦ ?_, fun r i hi ↦ ?_⟩
  · have := hsm (show (⟨a.1, Nat.lt_succ_of_lt a.2⟩ : Fin (k + 1)) <
      ⟨b.1, Nat.lt_succ_of_lt b.2⟩ from hab)
    simpa [PrefixTuple.snoc, a.2, b.2] using this
  · by_cases hij : i = j
    · subst hij
      have := hsm (show (⟨r.1, Nat.lt_succ_of_lt r.2⟩ : Fin (k + 1)) < Fin.last k from r.2)
      simpa [PrefixTuple.snoc, PrefixTuple.snoc_last, r.2] using this
    · have hi' : i ∉ (t.snoc j hj).toFinset := fun hmem ↦ by
        rcases (PrefixTuple.mem_toFinset_iff _ _).mp hmem with ⟨u, hu⟩
        simp only [PrefixTuple.snoc] at hu; split_ifs at hu with h
        · exact hi ((PrefixTuple.mem_toFinset_iff t i).mpr ⟨⟨u.1, h⟩, hu⟩)
        · exact hij hu.symm
      simpa [PrefixTuple.snoc, r.2] using hlt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ i hi'

/-- Conditional next-failure probability given the first `k` failed components
`P(J_{k+1} = j | J_1 = t_0, ..., J_k = t_{k-1}) = μ_j(t) / M(t)` (eq. `ProbConditJinLSNv`). -/
theorem cond_prefixEvent_snoc_lsMeasure {m k : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (t : PrefixTuple m k) (hpos : 0 < lsPrefixWeight M k (le_of_lt hk) t)
    (j : Fin m) (hj : j ∉ t.toFinset) :
    ((lsMeasure M)[|prefixEvent t]).real (prefixEvent (t.snoc j hj)) =
      M.rate k hk t j hj / M.totalRate k hk t := by
  rw [measureReal_def, cond_apply (measurableSet_prefixEvent t),
    Set.inter_eq_self_of_subset_right (prefixEvent_snoc_subset t j hj),
    prefixMeasure_lsMeasure M (le_of_lt hk) t, prefixMeasure_lsMeasure M hk (t.snoc j hj),
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (le_of_lt hpos),
    ENNReal.toReal_ofReal (lsPrefixWeight_nonneg M (k + 1) hk (t.snoc j hj)),
    lsPrefixWeight_snoc M k hk t j hj, inv_mul_cancel_left₀ (ne_of_gt hpos)]

/-- Index bound `k < m` for `k ∈ Finset.range (m - A.card + 1)` when `A` is nonempty. -/
theorem lt_m_of_mem_range_sub_card {m : ℕ} {A : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ A) {k : ℕ} (hk : k ∈ Finset.range (m - A.card + 1)) : k < m := by
  have h1 : 0 < A.card := Finset.card_pos.mpr ⟨j, hj⟩
  have h2 : A.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  have h3 : k < m - A.card + 1 := Finset.mem_range.mp hk
  omega

/-- Exact winning probability formula (eq. `formulata`) for an order-dependent load-sharing model:
for `j ∈ A`, `α_j(A)` equals the sum over `k = 0, ..., m - |A|` and avoidance prefixes
`t ∈ D(A, k)` of `lsPrefixWeight M k t * (μ_j(t) / M(t))`. -/
theorem winProb_lsMeasure {m : ℕ} (M : OrderDependentLS m) (A : Finset (Fin m))
    {j : Fin m} (hj : j ∈ A) :
    winProb (lsMeasure M) (fun i x ↦ x i) A j =
      ∑ k ∈ (Finset.range (m - A.card + 1)).attach,
        ∑ t ∈ (AvoidTuple A k.1).attach,
          lsPrefixWeight M k.1 (le_of_lt (lt_m_of_mem_range_sub_card hj k.2)) t.1 *
            (M.rate k.1 (lt_m_of_mem_range_sub_card hj k.2) t.1 j
              (not_mem_toFinset_of_mem_avoidTuple t.2 hj) /
             M.totalRate k.1 (lt_m_of_mem_range_sub_card hj k.2) t.1) := by
  rw [winProb_eq_sum_permProb (lsMeasure M) (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure M)]
  simp_rw [permProb_lsMeasure]; rw [← Finset.sum_filter]
  let piece : ∀ (k : {k // k ∈ Finset.range (m - A.card + 1)})
      (t : {t // t ∈ AvoidTuple A k.1}), Finset (Equiv.Perm (Fin m)) :=
    fun k t ↦ Finset.univ.filter fun π ↦
      PrefixTuple.ofPerm π (k.1 + 1) (lt_m_of_mem_range_sub_card hj k.2) =
        t.1.snoc j (not_mem_toFinset_of_mem_avoidTuple t.2 hj)
  have hterm : ∀ k t,
      lsPrefixWeight M k.1 (le_of_lt (lt_m_of_mem_range_sub_card hj k.2)) t.1 *
        (M.rate k.1 (lt_m_of_mem_range_sub_card hj k.2) t.1 j
          (not_mem_toFinset_of_mem_avoidTuple t.2 hj) /
         M.totalRate k.1 (lt_m_of_mem_range_sub_card hj k.2) t.1) =
      ∑ π ∈ piece k t, lsPermWeight M π := fun k t ↦ by
    rw [← lsPrefixWeight_snoc M k.1 (lt_m_of_mem_range_sub_card hj k.2) t.1 j
      (not_mem_toFinset_of_mem_avoidTuple t.2 hj)]
    exact (sum_lsPermWeight_of_prefix M (k.1 + 1) (lt_m_of_mem_range_sub_card hj k.2) _).symm
  have hinner : ∀ k ∈ (Finset.range (m - A.card + 1)).attach,
      (∑ t ∈ (AvoidTuple A k.1).attach, ∑ π ∈ piece k t, lsPermWeight M π) =
      ∑ π ∈ (AvoidTuple A k.1).attach.biUnion (piece k), lsPermWeight M π := fun k _ ↦ by
    rw [Finset.sum_biUnion]
    intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro π h1 h2; simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have htake := congrArg (fun u : PrefixTuple m (k.1 + 1) ↦ u.take k.1 (Nat.le_succ k.1))
      (h1.symm.trans h2)
    rw [PrefixTuple.take_snoc, PrefixTuple.take_snoc] at htake; exact hne (Subtype.ext htake)
  simp_rw [hterm]; symm; rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext π; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, piece, Finset.mem_filter,
      Finset.mem_univ]
    refine ⟨fun ⟨k, t, hpref⟩ ↦ (isWinnerIn_iff_le π A j).mpr ⟨hj, fun i hi ↦ ?_⟩, fun hw ↦ ?_⟩
    · have hπk : π ⟨k.1, lt_m_of_mem_range_sub_card hj k.2⟩ = j := by
        simpa [PrefixTuple.ofPerm, PrefixTuple.snoc_last] using
          congrArg (fun u : PrefixTuple m (k.1 + 1) ↦ u.1 (Fin.last k.1)) hpref
      rw [π.symm_apply_eq.mpr hπk.symm]; by_contra hlt; push Not at hlt
      have hr : (π.symm i).1 < k.1 := hlt
      have hval := congrArg (fun u : PrefixTuple m (k.1 + 1) ↦ u.1 ⟨(π.symm i).1, by omega⟩) hpref
      exact not_mem_toFinset_of_mem_avoidTuple t.2 hi
        ((PrefixTuple.mem_toFinset_iff t.1 i).mpr ⟨⟨(π.symm i).1, hr⟩, by
          simpa [PrefixTuple.ofPerm, PrefixTuple.snoc, hr] using hval.symm⟩)
    · let k := (π.symm j).1; have hkm : k < m := (π.symm j).2
      let t := PrefixTuple.ofPerm π k (le_of_lt hkm)
      have hdisj : Disjoint t.toFinset A := Finset.disjoint_left.mpr fun i hi hiA ↦ by
        rcases (PrefixTuple.mem_toFinset_iff t i).mp hi with ⟨r, rfl⟩
        have hle := ((isWinnerIn_iff_le π A j).mp hw).2
          (π ⟨r.1, lt_of_lt_of_le r.2 (le_of_lt hkm)⟩) hiA
        rw [Equiv.symm_apply_apply] at hle; have : k ≤ r.1 := hle; have := r.2; omega
      have hkmem : k ∈ Finset.range (m - A.card + 1) := by
        have hu := Finset.card_union_of_disjoint hdisj
        have hle : (t.toFinset ∪ A).card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (t.toFinset ∪ A)
        rw [t.card_toFinset] at hu; rw [Finset.mem_range]; omega
      refine ⟨⟨k, hkmem⟩, ⟨t, mem_avoidTuple_iff.mpr hdisj⟩, Subtype.ext (funext fun r ↦ ?_)⟩
      simp only [PrefixTuple.ofPerm, PrefixTuple.snoc]; split_ifs with hr
      · rfl
      · have hfin : (⟨r.1, lt_of_lt_of_le r.2 (lt_m_of_mem_range_sub_card hj hkmem)⟩ : Fin m) =
            π.symm j := Fin.ext (show r.1 = k by have := r.2; omega)
        rw [hfin, Equiv.apply_symm_apply]
  · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, piece, Finset.mem_filter,
      Finset.mem_univ] at h1 h2
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
    have hπ1 : π ⟨k₁.1, lt_m_of_mem_range_sub_card hj k₁.2⟩ = j := by
      simpa [PrefixTuple.ofPerm, PrefixTuple.snoc_last] using
        congrArg (fun u : PrefixTuple m (k₁.1 + 1) ↦ u.1 (Fin.last k₁.1)) h1
    have hπ2 : π ⟨k₂.1, lt_m_of_mem_range_sub_card hj k₂.2⟩ = j := by
      simpa [PrefixTuple.ofPerm, PrefixTuple.snoc_last] using
        congrArg (fun u : PrefixTuple m (k₂.1 + 1) ↦ u.1 (Fin.last k₂.1)) h2
    exact hne (Subtype.ext (congrArg Fin.val (π.injective (hπ1.trans hπ2.symm))))

/-! ### Realizing any permutation `PMF` by an order-dependent load-sharing model -/

/-- Theorem 1 of [DS22]: for every probability mass function `p` on `Equiv.Perm (Fin m)`, there
exists an order-dependent load-sharing model `M` whose induced permutation probabilities match
`p` exactly. -/
theorem exists_orderDependentLS_of_pmf {m : ℕ} (p : PMF (Equiv.Perm (Fin m))) :
    ∃ M : OrderDependentLS m,
      ∀ π : Equiv.Perm (Fin m), permProb (lsMeasure M) (fun i x ↦ x i) π = (p π).toReal := by
  let mass : ∀ (k : ℕ) (hk : k ≤ m), PrefixTuple m k → ℝ := fun k hk t ↦
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ PrefixTuple.ofPerm π k hk = t),
      (p π).toReal
  have hmass_nn : ∀ k hk t, 0 ≤ mass k hk t := fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hmass_sum : ∀ (k : ℕ) (hk : k < m) (t : PrefixTuple m k),
      ∑ j : {j : Fin m // j ∉ t.toFinset}, mass (k + 1) hk (t.snoc j.1 j.2) =
        mass k (le_of_lt hk) t := fun k hk t ↦ by
    simp only [mass]; rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Subtype.exists]
      refine ⟨fun ⟨_, _, hpref⟩ ↦ ?_, fun ht ↦ ?_⟩
      · have htake := congrArg (fun u : PrefixTuple m (k + 1) ↦ u.take k (Nat.le_succ k)) hpref
        rwa [PrefixTuple.take_ofPerm, PrefixTuple.take_snoc] at htake
      · have hnot : π ⟨k, hk⟩ ∉ t.toFinset := by
          rw [← ht]; intro hmem; rcases (PrefixTuple.mem_toFinset_iff _ _).mp hmem with ⟨r, hr⟩
          have h1 := congrArg Fin.val (π.injective hr); dsimp only at h1; have := r.2; omega
        refine ⟨π ⟨k, hk⟩, hnot, Subtype.ext (funext fun r ↦ ?_)⟩
        simp only [PrefixTuple.ofPerm, PrefixTuple.snoc]; split_ifs with hr
        · rw [← ht]; rfl
        · congr 1; exact Fin.ext (show r.1 = k by have := r.2; omega)
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro π h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hlast := congrArg (fun u : PrefixTuple m (k + 1) ↦ u.1 (Fin.last k)) (h1.symm.trans h2)
      rw [PrefixTuple.snoc_last, PrefixTuple.snoc_last] at hlast; exact hne (Subtype.ext hlast)
  let M : OrderDependentLS m :=
    { rate := fun k hk t j hj ↦
        if mass k (le_of_lt hk) t = 0 then 1 else mass (k + 1) hk (t.snoc j hj)
      rate_nonneg := fun _ _ _ _ _ ↦ by split_ifs <;> [exact zero_le_one; exact hmass_nn _ _ _]
      totalRate_pos := fun k hk t ↦ by
        by_cases h0 : mass k (le_of_lt hk) t = 0
        · simp only [h0, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            card_subtype_not_mem, PrefixTuple.card_toFinset]
          exact_mod_cast (by omega : 0 < m - k)
        · simp only [h0, ↓reduceIte]; rw [hmass_sum k hk t]
          exact lt_of_le_of_ne (hmass_nn k (le_of_lt hk) t) (Ne.symm h0) }
  have hpref : ∀ (h : ℕ) (hh : h ≤ m) (t : PrefixTuple m h),
      lsPrefixWeight M h hh t = mass h hh t := fun h ↦ by
    induction h with
    | zero =>
      intro hh t; rw [lsPrefixWeight_zero]; simp only [mass]
      have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          PrefixTuple.ofPerm π 0 hh = t) = Finset.univ := by
        ext π; simp [PrefixTuple.eq_empty t, PrefixTuple.eq_empty (PrefixTuple.ofPerm π 0 hh)]
      rw [hfilt, ← ENNReal.toReal_sum (fun π _ ↦ p.apply_ne_top π),
        show ∑ π : Equiv.Perm (Fin m), p π = 1 by simpa [tsum_fintype] using p.tsum_coe,
        ENNReal.toReal_one]
    | succ h ih =>
      intro hh s
      set t := s.take h (Nat.le_succ h); set j := s.1 (Fin.last h)
      have hj : j ∉ t.toFinset := s.not_mem_take_toFinset (Fin.last h)
      have hs : s = t.snoc j hj := ((PrefixTuple.snocEquiv m h).apply_symm_apply s).symm
      rw [hs, lsPrefixWeight_snoc M h hh t j hj, ih (le_of_lt hh) t]
      by_cases h0 : mass h (le_of_lt hh) t = 0
      · rw [h0, zero_mul]; symm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hmass_nn _ _ _).mp
          (show ∑ i : {i : Fin m // i ∉ t.toFinset}, mass (h + 1) hh (t.snoc i.1 i.2) = 0 by
            rw [hmass_sum h hh t, h0]) ⟨j, hj⟩ (Finset.mem_univ _)
      · have htot : M.totalRate h hh t = mass h (le_of_lt hh) t := by
          simp only [OrderDependentLS.totalRate, M, h0, ↓reduceIte]; exact hmass_sum h hh t
        have hrate : M.rate h hh t j hj = mass (h + 1) hh (t.snoc j hj) := by simp [M, h0]
        rw [hrate, htot]; field_simp [h0]
  refine ⟨M, fun π ↦ ?_⟩
  rw [permProb_lsMeasure, lsPermWeight, hpref m le_rfl (PrefixTuple.ofPerm π m le_rfl)]
  simp only [mass]; rw [Finset.sum_eq_single π]
  · intro π' hπ' hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
    exact absurd ((PrefixTuple.ofPermEquiv m).injective hπ') hne
  · intro h; simp at h

/-! ### Special load-sharing family `LS(ε, σ)` -/

/-- Admissibility condition on the perturbation vector `ε : ℕ → ℝ` for `LS(ε, σ)`:
`ε 1 = 0`, and for every `2 ≤ h ≤ m`, `0 ≤ ε h` and `(h - 1) * ε h < 1`. -/
def IsAdmissibleEps (m : ℕ) (ε : ℕ → ℝ) : Prop :=
  ε 1 = 0 ∧ ∀ h ∈ Finset.Icc 2 m, 0 ≤ ε h ∧ ((h - 1 : ℕ) : ℝ) * ε h < 1

/-- Unfolding lemma for `IsAdmissibleEps`. -/
theorem isAdmissibleEps_def (m : ℕ) (ε : ℕ → ℝ) :
    IsAdmissibleEps m ε ↔
      ε 1 = 0 ∧ ∀ h ∈ Finset.Icc 2 m, 0 ≤ ε h ∧ ((h - 1 : ℕ) : ℝ) * ε h < 1 := Iff.rfl

/-- The zero perturbation vector is admissible for every `m`. -/
theorem isAdmissibleEps_zero (m : ℕ) : IsAdmissibleEps m (fun _ ↦ 0) :=
  ⟨rfl, fun _ _ ↦ ⟨le_rfl, by simp⟩⟩

/-- Every component rate formula for `LS(ε, σ)` is strictly positive. -/
theorem lsEpsilon_rate_pos {m : ℕ} (σ : RankingPattern m) {ε : ℕ → ℝ}
    (hε : IsAdmissibleEps m ε) {I : Finset (Fin m)} {j : Fin m} (hj : j ∉ I) :
    0 < (if hA : 2 ≤ Iᶜ.card then
      1 - ((σ.rank Iᶜ hA ⟨j, Finset.mem_compl.mpr hj⟩ - 1 : ℕ) : ℝ) * ε Iᶜ.card
    else 1) := by
  split_ifs with hA
  · have hle_m : Iᶜ.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ Iᶜ
    have ⟨hε0, hε1⟩ := hε.2 Iᶜ.card (Finset.mem_Icc.mpr ⟨hA, hle_m⟩)
    have hrank := (σ.isRanking Iᶜ hA).le_card ⟨j, Finset.mem_compl.mpr hj⟩
    have hsub : ((σ.rank Iᶜ hA ⟨j, Finset.mem_compl.mpr hj⟩ - 1 : ℕ) : ℝ) ≤
        ((Iᶜ.card - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hrank 1
    linarith [mul_le_mul_of_nonneg_right hsub hε0]
  · exact one_pos

/-- Non-order-dependent load-sharing parameters of the model `LS(ε, σ)` (eq. `scelta1Nv`):
`μ_j([m] \ A) = 1 - (σ(A, j) - 1) * ε(|A|)` for `|A| ≥ 2` and `1` for `|A| = 1`. -/
def lsEpsilonParams {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ) (hε : IsAdmissibleEps m ε) :
    LoadSharingParams m where
  rate I j hj :=
    if hA : 2 ≤ Iᶜ.card then
      1 - ((σ.rank Iᶜ hA ⟨j, Finset.mem_compl.mpr hj⟩ - 1 : ℕ) : ℝ) * ε Iᶜ.card
    else 1
  rate_nonneg _ _ hj := le_of_lt (lsEpsilon_rate_pos σ hε hj)
  totalRate_pos I hI := by
    have hne : Iᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hI (by simpa using congrArg Compl.compl h)
    rcases hne with ⟨j₀, hj₀⟩
    exact Finset.sum_pos (fun j _ ↦ lsEpsilon_rate_pos σ hε j.2)
      ⟨⟨j₀, Finset.mem_compl.mp hj₀⟩, Finset.mem_univ _⟩

theorem lsEpsilonParams_rate_of_two_le {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (hε : IsAdmissibleEps m ε) {I : Finset (Fin m)} (hA : 2 ≤ Iᶜ.card) {j : Fin m}
    (hj : j ∉ I) :
    (lsEpsilonParams σ ε hε).rate I j hj =
      1 - ((σ.rank Iᶜ hA ⟨j, Finset.mem_compl.mpr hj⟩ - 1 : ℕ) : ℝ) * ε Iᶜ.card := by
  simp [lsEpsilonParams, hA]

theorem lsEpsilonParams_rate_of_lt_two {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (hε : IsAdmissibleEps m ε) {I : Finset (Fin m)} (hA : Iᶜ.card < 2) {j : Fin m}
    (hj : j ∉ I) : (lsEpsilonParams σ ε hε).rate I j hj = 1 := by
  simp [lsEpsilonParams, not_le.mpr hA]

/-- Joint probability measure of the load-sharing model `LS(ε, σ)`. -/
noncomputable def lsEpsilonMeasure {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (hε : IsAdmissibleEps m ε) : Measure (Fin m → ℝ) :=
  lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent

theorem lsEpsilonMeasure_def {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (hε : IsAdmissibleEps m ε) :
    lsEpsilonMeasure σ ε hε = lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent := rfl

/-- `lsEpsilonMeasure σ ε hε` is a probability measure on `Fin m → ℝ`. -/
instance isProbabilityMeasure_lsEpsilonMeasure {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (hε : IsAdmissibleEps m ε) : IsProbabilityMeasure (lsEpsilonMeasure σ ε hε) :=
  isProbabilityMeasure_lsMeasure _

/-- Exact total hazard rate of `LS(ε, σ)` for a strict ranking pattern `σ` (eq. `MdefNv`):
`M(I) = h - (h * (h - 1) / 2) * ε(h)` where `h = |Iᶜ| ≥ 1`. -/
theorem totalRate_lsEpsilonParams {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict)
    (ε : ℕ → ℝ) (hε : IsAdmissibleEps m ε) (I : Finset (Fin m)) (hpos : 1 ≤ Iᶜ.card) :
    (lsEpsilonParams σ ε hε).totalRate I =
      (Iᶜ.card : ℝ) - ((Iᶜ.card * (Iᶜ.card - 1) : ℕ) : ℝ) / 2 * ε Iᶜ.card := by
  set A : Finset (Fin m) := Iᶜ; set h := A.card with hh_def
  by_cases h2 : 2 ≤ h
  · have hsum_rate : (lsEpsilonParams σ ε hε).totalRate I =
        ∑ j : A, (1 - ((σ.rank A h2 j - 1 : ℕ) : ℝ) * ε h) :=
      Fintype.sum_equiv
        { toFun := fun j ↦ ⟨j.1, Finset.mem_compl.mpr j.2⟩
          invFun := fun j ↦ ⟨j.1, Finset.mem_compl.mp j.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun j ↦
        lsEpsilonParams_rate_of_two_le σ ε hε h2 j.2
    rw [hsum_rate, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← hh_def]
    congr 1; congr 1
    have hinj : Function.Injective (fun j : A ↦ σ.rank A h2 j - 1) := fun a b hab ↦ by
      have ha := (σ.isRanking A h2).one_le a; have hb := (σ.isRanking A h2).one_le b
      exact hσ A h2 (by dsimp only at hab; omega)
    have himg : Finset.univ.image (fun j : A ↦ σ.rank A h2 j - 1) = Finset.range h := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        have h1 := (σ.isRanking A h2).one_le j; have hle := (σ.isRanking A h2).le_card j
        rw [Finset.mem_range]; omega
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
          Finset.card_range, ← hh_def]
    have hsum_nat : (∑ j : A, (σ.rank A h2 j - 1)) = ∑ u ∈ Finset.range h, u := by
      rw [← himg, Finset.sum_image fun _ _ _ _ hab ↦ hinj hab]
    have hmul2 : (∑ u ∈ Finset.range h, (u : ℝ)) * 2 = ((h * (h - 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Finset.sum_range_id_mul_two]
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]; linarith
  · have hh1 : h = 1 := by omega
    unfold LoadSharingParams.totalRate
    simp_rw [lsEpsilonParams_rate_of_lt_two σ ε hε (show Iᶜ.card < 2 by rw [← hh_def]; omega)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_subtype_not_mem]
    have hcard : m - I.card = h := by
      rw [hh_def, show A = Iᶜ from rfl, Finset.card_compl, Fintype.card_fin]
    rw [hcard, hh1]; simp

/-- Remark `richiamare`: for a subset `B ⊆ Fin m` and `j : Fin m`, the winning probability
`α_j(B)` in `LS(ε, σ)` depends only on `ε(h)` for `|B| ≤ h ≤ m` and on `σ.rank D` for `D ⊇ B`. -/
theorem winProb_lsEpsilon_eq_of_eq_above {m : ℕ}
    {σ₁ σ₂ : RankingPattern m} {ε₁ ε₂ : ℕ → ℝ}
    (hε₁ : IsAdmissibleEps m ε₁) (hε₂ : IsAdmissibleEps m ε₂)
    (B : Finset (Fin m)) (j : Fin m)
    (hεeq : ∀ h ∈ Finset.Icc B.card m, ε₁ h = ε₂ h)
    (hσeq : ∀ (D : Finset (Fin m)) (hD : 2 ≤ D.card), B ⊆ D → σ₁.rank D hD = σ₂.rank D hD) :
    winProb (lsEpsilonMeasure σ₁ ε₁ hε₁) (fun i x ↦ x i) B j =
      winProb (lsEpsilonMeasure σ₂ ε₂ hε₂) (fun i x ↦ x i) B j := by
  by_cases hj : j ∈ B
  · have hrate_eq : ∀ (I : Finset (Fin m)) (_ : B ⊆ Iᶜ) (i : Fin m) (hi : i ∉ I),
        (lsEpsilonParams σ₁ ε₁ hε₁).rate I i hi = (lsEpsilonParams σ₂ ε₂ hε₂).rate I i hi := by
      intro I hBI i hi
      by_cases h2 : 2 ≤ Iᶜ.card
      · rw [lsEpsilonParams_rate_of_two_le σ₁ ε₁ hε₁ h2 hi,
          lsEpsilonParams_rate_of_two_le σ₂ ε₂ hε₂ h2 hi, hσeq Iᶜ h2 hBI,
          hεeq Iᶜ.card (Finset.mem_Icc.mpr ⟨Finset.card_le_card hBI, by
            simpa [Fintype.card_fin] using Finset.card_le_univ Iᶜ⟩)]
      · rw [lsEpsilonParams_rate_of_lt_two σ₁ ε₁ hε₁ (by omega) hi,
          lsEpsilonParams_rate_of_lt_two σ₂ ε₂ hε₂ (by omega) hi]
    have htot_eq : ∀ (I : Finset (Fin m)), B ⊆ Iᶜ →
        (lsEpsilonParams σ₁ ε₁ hε₁).totalRate I = (lsEpsilonParams σ₂ ε₂ hε₂).totalRate I :=
      fun I hBI ↦ Finset.sum_congr rfl fun i _ ↦ hrate_eq I hBI i.1 i.2
    rw [lsEpsilonMeasure, lsEpsilonMeasure, winProb_lsMeasure _ B hj, winProb_lsMeasure _ B hj]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hBt : B ⊆ t.1.toFinsetᶜ :=
      Finset.subset_compl_iff_disjoint_left.mpr (mem_avoidTuple_iff.mp t.2)
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hBr : B ⊆ (t.1.take r.1 (le_of_lt r.2)).toFinsetᶜ :=
        hBt.trans (Finset.compl_subset_compl.mpr (t.1.take_toFinset_subset _ _))
      simp only [LoadSharingParams.toOrderDependent_rate,
        LoadSharingParams.toOrderDependent_totalRate, hrate_eq _ hBr, htot_eq _ hBr]
    · simp only [LoadSharingParams.toOrderDependent_rate,
        LoadSharingParams.toOrderDependent_totalRate, hrate_eq _ hBt, htot_eq _ hBt]
  · rw [lsEpsilonMeasure, lsEpsilonMeasure,
      winProb_eq_sum_permProb _ (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure _),
      winProb_eq_sum_permProb _ (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure _)]
    have hnot : ∀ π : Equiv.Perm (Fin m), ¬isWinnerIn π B j := fun _ hw ↦ hj hw.1
    simp [hnot]

/-- Eq. `UltimeAlfsCostanti`: if `ε(h) = 0` for all `|B| ≤ h ≤ m`, then every candidate `j ∈ B`
has uniform winning probability `α_j(B) = 1 / |B|` in `LS(ε, σ)`. -/
theorem winProb_lsEpsilon_eq_inv_card_of_zero_above {m : ℕ}
    (σ : RankingPattern m) {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε)
    {B : Finset (Fin m)} {j : Fin m} (hj : j ∈ B)
    (hzero : ∀ h ∈ Finset.Icc B.card m, ε h = 0) :
    winProb (lsEpsilonMeasure σ ε hε) (fun i x ↦ x i) B j = (B.card : ℝ)⁻¹ := by
  have hred := winProb_lsEpsilon_eq_of_eq_above (σ₁ := σ) (σ₂ := σ) hε (isAdmissibleEps_zero m)
    B j hzero (fun _ _ _ ↦ rfl)
  let M₀ := (lsEpsilonParams σ (fun _ ↦ 0) (isAdmissibleEps_zero m)).toOrderDependent
  have hrate0 : ∀ k hk t i hi, M₀.rate k hk t i hi = 1 := fun _ _ t i hi ↦ by
    change (lsEpsilonParams σ (fun _ ↦ 0) (isAdmissibleEps_zero m)).rate t.toFinset i hi = 1
    by_cases h2 : 2 ≤ t.toFinsetᶜ.card
    · rw [lsEpsilonParams_rate_of_two_le _ _ _ h2 hi]; simp
    · exact lsEpsilonParams_rate_of_lt_two _ _ _ (by omega) hi
  have htot0 : ∀ k hk t, M₀.totalRate k hk t = (m - k : ℝ) := fun k hk t ↦ by
    simp only [OrderDependentLS.totalRate, hrate0, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_subtype_not_mem, PrefixTuple.card_toFinset,
      Nat.cast_sub (le_of_lt hk)]
  have hconst_perm : ∀ π₁ π₂ : Equiv.Perm (Fin m), lsPermWeight M₀ π₁ = lsPermWeight M₀ π₂ :=
    fun _ _ ↦ by simp only [lsPermWeight, lsPrefixWeight, hrate0, htot0]
  have hconst_win : ∀ a ∈ B, ∀ b ∈ B,
      winProb (lsMeasure M₀) (fun i x ↦ x i) B a =
        winProb (lsMeasure M₀) (fun i x ↦ x i) B b := fun a ha b hb ↦ by
    rw [winProb_eq_sum_permProb _ (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure M₀),
      winProb_eq_sum_permProb _ (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure M₀)]
    simp_rw [permProb_lsMeasure, ← Finset.sum_filter,
      hconst_perm _ (Equiv.refl (Fin m)), Finset.sum_const, nsmul_eq_mul,
      card_isWinnerIn_eq B ha hb]
  have hsum_one : ∑ a ∈ B, winProb (lsMeasure M₀) (fun i x ↦ x i) B a = 1 := by
    simp_rw [winProb_eq_sum_permProb _ (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure M₀)]
    rw [Finset.sum_comm]
    have hinner : ∀ π : Equiv.Perm (Fin m),
        (∑ a ∈ B, if isWinnerIn π B a then permProb (lsMeasure M₀) (fun i x ↦ x i) π else 0) =
        permProb (lsMeasure M₀) (fun i x ↦ x i) π := fun π ↦ by
      obtain ⟨w, hw, huniq⟩ := existsUnique_isWinnerIn π ⟨j, hj⟩
      rw [Finset.sum_eq_single w]
      · simp [hw]
      · intro b _ hbw; simp [show ¬isWinnerIn π B b from fun hb ↦ hbw (huniq b hb)]
      · intro hwB; exact absurd hw.1 hwB
    simp_rw [hinner]
    exact sum_permProb_eq_one (lsMeasure M₀) (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure M₀)
  have hBsum : ∑ a ∈ B, winProb (lsMeasure M₀) (fun i x ↦ x i) B a =
      (B.card : ℝ) * winProb (lsMeasure M₀) (fun i x ↦ x i) B j := by
    rw [Finset.sum_congr rfl (fun a ha ↦ hconst_win a ha j hj), Finset.sum_const, nsmul_eq_mul]
  rw [hred]; exact eq_inv_of_mul_eq_one_right (hBsum.symm.trans hsum_one)

end Papers.arxiv_2205_15679
