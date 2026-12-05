module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.ENat
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Partition Index Sets and Combinatorial Coefficients

This module formalizes the combinatorial partition index sets, finiteness results, canonical
bijections, and combinatorial coefficients from Shaul Zemel's paper "On Higher Partial Derivatives
of Implicit Functions and their Combinatorics" (`arXiv:2212.10172v1`):

- Core index carriers `PartPair`, `PartMult`, and summary functionals `totalParts`, `totalYOrder`,
  `totalMultiIndex`, and `totalDegree`.
- Proposition 5 (`prop_genrec`): existence of a base pair `(0, 1)`, `(|J|=1, 1)`, or `(|J|=2, 0)`.
- Definition 6 (`IsATilde`, `IsA`, `ATilde`, `ASet`, `AhSet`, `IsAGlobal`).
- Lemma 7 (`lemma_AItilde_raw_finite`, `lemma_AI_raw_finite`, `aTildeEquivA`): raw finite-support
  finiteness without a priori finiteness and the canonical bijection `ATilde I ≃ ASet I`.
- Remark 9 (`rmk_setpart_bounds`, `rmk_setpart_global_partition`): part-count bounds and global
  disjoint-union decomposition.
- Section 4 index sets `B_I`, `B_{I,g}`, `B`, and `Z_γ` (`IsB`, `BSet`, `BgSet`, `IsBGlobal`,
  `IsZGamma`, `ZSet`), together with `Fintype` instances and degree-2 singleton characterizations.
- Multinomial coefficients `multinomialMulti`, combinatorial coefficients `combCoeff` / `clasCoeff`
  (Definition 13 and Equation 9), and sigma-type decompositions `aSet_equiv_sigma_ahSet` and
  `bSet_equiv_sigma_bgSet`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2212_10172

open scoped BigOperators
open Finset MultiIndex

public section

/-! ### Core Index Types and Functionals -/

/-- A pair `(J, r)` consisting of a multi-index `J` of variables and a non-negative integer
`r` recording the number of `y`-derivatives. -/
abbrev PartPair (N : ℕ) : Type := MultiIndex N × ℕ

/-- Finitely supported multiplicities `m_{J,r}` indexed by `PartPair N`. -/
abbrev PartMult (N : ℕ) : Type := PartPair N →₀ ℕ

/-- The total number of parts `∑ m_{J,r}` in a multiplicity vector `m`. -/
def totalParts {N : ℕ} (m : PartMult N) : ℕ :=
  m.sum fun _ c ↦ c

/-- Unfolded definition of `totalParts`. -/
theorem totalParts_def {N : ℕ} (m : PartMult N) :
    totalParts m = m.sum fun _ c ↦ c := by rfl

/-- The total `y`-derivative order `∑ r * m_{J,r}` in a multiplicity vector `m`. -/
def totalYOrder {N : ℕ} (m : PartMult N) : ℕ :=
  m.sum fun p c ↦ p.2 * c

/-- Unfolded definition of `totalYOrder`. -/
theorem totalYOrder_def {N : ℕ} (m : PartMult N) :
    totalYOrder m = m.sum fun p c ↦ p.2 * c := by rfl

/-- The combined multi-index `∑ m_{J,r} • J` of a multiplicity vector `m`. -/
def totalMultiIndex {N : ℕ} (m : PartMult N) : MultiIndex N :=
  fun i ↦ m.sum fun p c ↦ c * p.1 i

/-- Unfolded definition of `totalMultiIndex`. -/
theorem totalMultiIndex_def {N : ℕ} (m : PartMult N) :
    totalMultiIndex m = fun i ↦ m.sum fun p c ↦ c * p.1 i := by rfl

/-- Evaluation of `totalMultiIndex` at coordinate `i`. -/
@[simp] theorem totalMultiIndex_apply {N : ℕ} (m : PartMult N) (i : Fin N) :
    totalMultiIndex m i = m.sum fun p c ↦ c * p.1 i := by rfl

/-- The total degree `|∑ m_{J,r} J|` of a multiplicity vector `m`. -/
def totalDegree {N : ℕ} (m : PartMult N) : ℕ :=
  (totalMultiIndex m).degree

/-- Unfolded definition of `totalDegree`. -/
theorem totalDegree_def {N : ℕ} (m : PartMult N) :
    totalDegree m = (totalMultiIndex m).degree := by rfl

/-- Admissibility predicate `|J| + r ≥ 2` for entries of `A_I`. -/
def isValidAEntry {N : ℕ} (p : PartPair N) : Prop :=
  2 ≤ p.1.degree + p.2

/-- Characterization of `isValidAEntry`. -/
@[simp] theorem isValidAEntry_iff {N : ℕ} (p : PartPair N) :
    isValidAEntry p ↔ 2 ≤ p.1.degree + p.2 := by rfl

/-- Admissibility predicate `(J, r) ≠ (0, 0) ∧ (J, r) ≠ (0, 1)` for entries of `B_I`. -/
def isValidBEntry {N : ℕ} (p : PartPair N) : Prop :=
  p ≠ (0, 0) ∧ p ≠ (0, 1)

/-- Characterization of `isValidBEntry`. -/
@[simp] theorem isValidBEntry_iff {N : ℕ} (p : PartPair N) :
    isValidBEntry p ↔ p ≠ (0, 0) ∧ p ≠ (0, 1) := by rfl

/-- A multi-index has degree `1` if and only if it is a unit vector `Pi.single i 1`. -/
theorem degree_eq_one_iff {N : ℕ} {J : MultiIndex N} :
    J.degree = 1 ↔ ∃ i : Fin N, J = Pi.single i 1 := by
  constructor
  · intro hJ
    rw [MultiIndex.degree_def] at hJ
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin N, J i ≠ 0)
    have hle : J i ≤ ∑ k : Fin N, J k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hi1 : J i = 1 := by omega
    refine ⟨i, funext fun k ↦ ?_⟩
    by_cases hk : k = i
    · subst hk; simp [hi1]
    · have hpair : J i + J k ≤ ∑ j : Fin N, J j := by
        have hsub : ({i, k} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := J) hsub
        rw [Finset.sum_pair (Ne.symm hk)] at hsum
        exact hsum
      simp only [Pi.single_eq_of_ne hk]
      omega
  · rintro ⟨i, rfl⟩
    exact MultiIndex.degree_single i 1

/-- Degree-based characterization of `isValidBEntry`. -/
theorem isValidBEntry_iff_degree {N : ℕ} (p : PartPair N) :
    isValidBEntry p ↔ 2 ≤ p.1.degree + p.2 ∨ (p.1.degree = 1 ∧ p.2 = 0) := by
  rcases p with ⟨J, r⟩
  simp only [isValidBEntry_iff, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases h2 : 2 ≤ J.degree + r
    · exact Or.inl h2
    · right
      have hlt : J.degree + r ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos J.degree with hJ0 | hJpos
      · have hJ : J = 0 := MultiIndex.eq_zero_of_degree_eq_zero hJ0
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · exact absurd ⟨hJ, hr0⟩ h0
        · have hr1 : r = 1 := by omega
          exact absurd ⟨hJ, hr1⟩ h1
      · omega
  · rintro (h2 | ⟨hJ1, hr0⟩)
    · constructor
      · rintro ⟨rfl, rfl⟩; simp at h2
      · rintro ⟨rfl, rfl⟩; simp at h2
    · constructor
      · rintro ⟨rfl, _⟩; simp at hJ1
      · rintro ⟨_, rfl⟩; omega

@[simp] theorem totalParts_zero {N : ℕ} : totalParts (0 : PartMult N) = 0 := by
  simp [totalParts_def]

@[simp] theorem totalParts_single {N : ℕ} (p : PartPair N) (c : ℕ) :
    totalParts (Finsupp.single p c) = c := by
  simp [totalParts_def]

@[simp] theorem totalParts_add {N : ℕ} (m₁ m₂ : PartMult N) :
    totalParts (m₁ + m₂) = totalParts m₁ + totalParts m₂ := by
  simp only [totalParts_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem totalParts_erase {N : ℕ} (m : PartMult N) (p : PartPair N) :
    totalParts (m.erase p) + m p = totalParts m := by
  have h := congrArg totalParts (Finsupp.erase_add_single p m)
  simpa using h

theorem totalParts_update {N : ℕ} (m : PartMult N) (p : PartPair N) (c : ℕ) :
    totalParts (m.update p c) + m p = totalParts m + c := by
  classical
  have hupd : m.update p c = m.erase p + Finsupp.single p c := by
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  rw [hupd, totalParts_add, totalParts_single]
  have he := totalParts_erase m p
  omega

@[simp] theorem totalYOrder_zero {N : ℕ} : totalYOrder (0 : PartMult N) = 0 := by
  simp [totalYOrder_def]

@[simp] theorem totalYOrder_single {N : ℕ} (p : PartPair N) (c : ℕ) :
    totalYOrder (Finsupp.single p c) = p.2 * c := by
  simp [totalYOrder_def]

@[simp] theorem totalYOrder_add {N : ℕ} (m₁ m₂ : PartMult N) :
    totalYOrder (m₁ + m₂) = totalYOrder m₁ + totalYOrder m₂ := by
  simp only [totalYOrder_def]
  exact Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)

theorem totalYOrder_erase {N : ℕ} (m : PartMult N) (p : PartPair N) :
    totalYOrder (m.erase p) + p.2 * m p = totalYOrder m := by
  have h := congrArg totalYOrder (Finsupp.erase_add_single p m)
  simpa using h

theorem totalYOrder_update {N : ℕ} (m : PartMult N) (p : PartPair N) (c : ℕ) :
    totalYOrder (m.update p c) + p.2 * m p = totalYOrder m + p.2 * c := by
  classical
  have hupd : m.update p c = m.erase p + Finsupp.single p c := by
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  rw [hupd, totalYOrder_add, totalYOrder_single]
  have he := totalYOrder_erase m p
  omega

@[simp] theorem totalMultiIndex_zero {N : ℕ} :
    totalMultiIndex (0 : PartMult N) = 0 := by
  ext i; simp

@[simp] theorem totalMultiIndex_single {N : ℕ} (p : PartPair N) (c : ℕ) :
    totalMultiIndex (Finsupp.single p c) = c • p.1 := by
  ext i; simp [Pi.smul_apply, smul_eq_mul]

@[simp] theorem totalMultiIndex_add {N : ℕ} (m₁ m₂ : PartMult N) :
    totalMultiIndex (m₁ + m₂) = totalMultiIndex m₁ + totalMultiIndex m₂ := by
  ext i
  simp only [totalMultiIndex_apply, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

theorem totalMultiIndex_erase {N : ℕ} (m : PartMult N) (p : PartPair N) :
    totalMultiIndex (m.erase p) + m p • p.1 = totalMultiIndex m := by
  have h := congrArg totalMultiIndex (Finsupp.erase_add_single p m)
  simpa using h

theorem totalMultiIndex_update {N : ℕ} (m : PartMult N) (p : PartPair N) (c : ℕ) :
    totalMultiIndex (m.update p c) + m p • p.1 = totalMultiIndex m + c • p.1 := by
  classical
  have hupd : m.update p c = m.erase p + Finsupp.single p c := by
    ext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  rw [hupd, totalMultiIndex_add, totalMultiIndex_single]
  ext i
  have he := congrFun (totalMultiIndex_erase m p) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
  omega

/-- The total degree equals `∑ p, |J| * m_{J,r}`. -/
theorem totalDegree_eq_sum {N : ℕ} (m : PartMult N) :
    totalDegree m = m.sum fun p c ↦ p.1.degree * c := by
  rw [totalDegree_def, MultiIndex.degree_def]
  simp only [totalMultiIndex_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MultiIndex.degree_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _

@[simp] theorem totalDegree_zero {N : ℕ} : totalDegree (0 : PartMult N) = 0 := by
  simp [totalDegree_def]

@[simp] theorem totalDegree_single {N : ℕ} (p : PartPair N) (c : ℕ) :
    totalDegree (Finsupp.single p c) = p.1.degree * c := by
  rw [totalDegree_eq_sum]
  exact Finsupp.sum_single_index (Nat.mul_zero _)

@[simp] theorem totalDegree_add {N : ℕ} (m₁ m₂ : PartMult N) :
    totalDegree (m₁ + m₂) = totalDegree m₁ + totalDegree m₂ := by
  simp [totalDegree_def, MultiIndex.degree_add]

private theorem degree_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MultiIndex N) :
    (∑ e ∈ s, f e).degree = ∑ e ∈ s, (f e).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MultiIndex.degree_add, ih, Finset.sum_insert ha]

private theorem eq_single_one_of_totalParts_eq_one {N : ℕ} {m : PartMult N}
    (hm : totalParts m = 1) : ∃ p : PartPair N, m = Finsupp.single p 1 := by
  rw [totalParts_def, Finsupp.sum] at hm
  obtain ⟨p, hp, hmp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x ∈ m.support, m x ≠ 0)
  have hle : m p ≤ ∑ x ∈ m.support, m x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  have hmp1 : m p = 1 := by omega
  refine ⟨p, ?_⟩
  ext q
  by_cases hqp : q = p
  · subst hqp; simp [hmp1]
  · simp only [Finsupp.single_eq_of_ne hqp]
    by_contra hq0
    have hqmem : q ∈ m.support := Finsupp.mem_support_iff.mpr hq0
    have hpair : m p + m q ≤ ∑ x ∈ m.support, m x := by
      have hsub : ({p, q} : Finset (PartPair N)) ⊆ m.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hqmem
      have hsum := Finset.sum_le_sum_of_subset (f := fun x ↦ m x) hsub
      rw [Finset.sum_pair (Ne.symm hqp)] at hsum
      exact hsum
    omega

/-! ### Proposition 5 (`genrec`) -/

/-- Any tuple of `n - 1` pairs `(J_e, r_e)` summing to `(I, n - 2)` with `|I| = n ≥ 2` and no
pairs of the form `(0, 0)` or `(e_i, 0)` must contain at least one pair of type `(0, 1)`,
`(|J|=1, 1)`, or `(|J|=2, 0)`. -/
theorem prop_genrec {N n : ℕ} (hn : 2 ≤ n) (I : MultiIndex N) (hI : I.degree = n)
    (J : Fin (n - 1) → MultiIndex N) (r : Fin (n - 1) → ℕ)
    (h_forbid : ∀ e, r e = 0 → 2 ≤ (J e).degree)
    (hJ : ∑ e, J e = I) (hr : ∑ e, r e = n - 2) :
    (∃ e, J e = 0 ∧ r e = 1) ∨ (∃ e, (J e).degree = 1 ∧ r e = 1) ∨
      (∃ e, (J e).degree = 2 ∧ r e = 0) := by
  by_cases h1 : ∃ e, J e = 0 ∧ r e = 1
  · exact Or.inl h1
  · right
    have hge2 : ∀ e : Fin (n - 1), 2 ≤ (J e).degree + r e := by
      intro e
      by_contra hlt
      have hle : (J e).degree + r e ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos (r e) with hr0 | hrpos
      · have hJ2 := h_forbid e hr0; omega
      · have hr1 : r e = 1 := by omega
        have hJ0 : J e = 0 := MultiIndex.eq_zero_of_degree_eq_zero (by omega)
        exact h1 ⟨e, hJ0, hr1⟩
    have hsumJ : ∑ e : Fin (n - 1), (J e).degree = n := by
      rw [← degree_finset_sum, hJ, hI]
    have hsum_tot : ∑ e : Fin (n - 1), ((J e).degree + r e) = 2 * (n - 1) := by
      rw [Finset.sum_add_distrib, hsumJ, hr]
      omega
    have hsum_two : ∑ _e : Fin (n - 1), 2 = 2 * (n - 1) := by
      simp [Nat.mul_comm]
    have heq2 : ∀ e : Fin (n - 1), (J e).degree + r e = 2 := by
      have hsub := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun _ : Fin (n - 1) ↦ 2) (g := fun e ↦ (J e).degree + r e)
        (fun e _ ↦ hge2 e)
      have h := hsub.mp (hsum_two.trans hsum_tot.symm)
      intro e
      exact (h e (mem_univ e)).symm
    obtain ⟨e, _, heJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ e : Fin (n - 1), (J e).degree ≠ 0)
    have h2e := heq2 e
    by_cases hJ1 : (J e).degree = 1
    · exact Or.inl ⟨e, hJ1, by omega⟩
    · exact Or.inr ⟨e, by omega, by omega⟩

/-! ### Definition 6 (`AIdef`) -/

/-- Membership predicate for the partition set `Ã_I` (multiplicity form). -/
def IsATilde {N : ℕ} (I : MultiIndex N) (m : PartMult N) : Prop :=
  (∀ p, p.2 = 0 → p.1.degree ≤ 1 → m p = 0) ∧
    totalParts m = I.degree - 1 ∧ totalYOrder m = I.degree - 2 ∧ totalMultiIndex m = I

/-- Characterization of `IsATilde`. -/
theorem isATilde_iff {N : ℕ} (I : MultiIndex N) (m : PartMult N) :
    IsATilde I m ↔
      (∀ p, p.2 = 0 → p.1.degree ≤ 1 → m p = 0) ∧
        totalParts m = I.degree - 1 ∧ totalYOrder m = I.degree - 2 ∧ totalMultiIndex m = I := by
  rfl

/-- Equivalence of the degree-based vanishing condition in `IsATilde` with vanishing at `(0, 0)`
and all singletons `(e_i, 0)`. -/
theorem isATilde_vanish_iff {N : ℕ} (m : PartMult N) :
    (∀ p : PartPair N, p.2 = 0 → p.1.degree ≤ 1 → m p = 0) ↔
      (m (0, 0) = 0 ∧ ∀ i : Fin N, m (Pi.single i 1, 0) = 0) := by
  constructor
  · intro h
    refine ⟨h (0, 0) rfl (by simp), fun i ↦ h (Pi.single i 1, 0) rfl (by simp)⟩
  · rintro ⟨h0, h1⟩ ⟨J, r⟩ hr hdeg
    dsimp only at hr hdeg
    subst hr
    rcases Nat.eq_zero_or_pos J.degree with hJ0 | hJpos
    · rw [MultiIndex.eq_zero_of_degree_eq_zero hJ0]; exact h0
    · obtain ⟨i, rfl⟩ := degree_eq_one_iff.mp (by omega : J.degree = 1)
      exact h1 i

/-- Membership predicate for the reduced partition set `A_I`. -/
def IsA {N : ℕ} (I : MultiIndex N) (m : PartMult N) : Prop :=
  (∀ p, p.1.degree + p.2 < 2 → m p = 0) ∧
    totalMultiIndex m = I ∧ totalYOrder m + 1 = totalParts m

/-- Characterization of `IsA`. -/
theorem isA_iff {N : ℕ} (I : MultiIndex N) (m : PartMult N) :
    IsA I m ↔
      (∀ p, p.1.degree + p.2 < 2 → m p = 0) ∧
        totalMultiIndex m = I ∧ totalYOrder m + 1 = totalParts m := by
  rfl

/-- Equivalence of `IsA` with the integer-sum formulation `∑ (r - 1) m_{J,r} = -1`. -/
theorem isA_iff_int_sum {N : ℕ} (I : MultiIndex N) (m : PartMult N) :
    IsA I m ↔
      (∀ p, p.1.degree + p.2 < 2 → m p = 0) ∧
        totalMultiIndex m = I ∧
        (∑ p ∈ m.support, ((p.2 : ℤ) - 1) * (m p : ℤ) = -1) := by
  have hint :
      ∑ p ∈ m.support, ((p.2 : ℤ) - 1) * (m p : ℤ) =
        (totalYOrder m : ℤ) - (totalParts m : ℤ) := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, totalYOrder_def, totalParts_def,
      Finsupp.sum, Nat.cast_sum, Nat.cast_mul]
  rw [isA_iff, hint]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, by omega⟩

/-- The subtype `Ã_I` of multiplicity vectors in `IsATilde I`. -/
abbrev ATilde {N : ℕ} (I : MultiIndex N) : Type :=
  {m : PartMult N // IsATilde I m}

/-- The subtype `A_I` of multiplicity vectors in `IsA I`. -/
abbrev ASet {N : ℕ} (I : MultiIndex N) : Type :=
  {m : PartMult N // IsA I m}

/-- Membership predicate for `A_{I,h}`, the elements of `A_I` with `h` parts. -/
def IsAh {N : ℕ} (I : MultiIndex N) (h : ℕ) (m : PartMult N) : Prop :=
  IsA I m ∧ totalParts m = h

/-- Characterization of `IsAh`. -/
@[simp] theorem isAh_iff {N : ℕ} (I : MultiIndex N) (h : ℕ) (m : PartMult N) :
    IsAh I h m ↔ IsA I m ∧ totalParts m = h := by rfl

/-- The subtype `A_{I,h}` of multiplicity vectors in `IsAh I h`. -/
abbrev AhSet {N : ℕ} (I : MultiIndex N) (h : ℕ) : Type :=
  {m : PartMult N // IsAh I h m}

/-- Membership predicate for the global set `A = ⋃_{|I|≥2} A_I`. -/
def IsAGlobal {N : ℕ} (m : PartMult N) : Prop :=
  (∀ p, p.1.degree + p.2 < 2 → m p = 0) ∧ totalYOrder m + 1 = totalParts m

/-- Characterization of `IsAGlobal`. -/
theorem isAGlobal_iff {N : ℕ} (m : PartMult N) :
    IsAGlobal m ↔ (∀ p, p.1.degree + p.2 < 2 → m p = 0) ∧ totalYOrder m + 1 = totalParts m := by
  rfl

/-! ### Lemma 7 (`AItildeAI`): Raw Finite Support and Canonical Bijection -/

/-- Raw (unrestricted-support) defining conditions for `Ã_I` via `ℕ∞` infinite sums. -/
def IsATildeRaw {N : ℕ} (I : MultiIndex N) (m : PartPair N → ℕ) : Prop :=
  (∀ p, p.2 = 0 → p.1.degree ≤ 1 → m p = 0) ∧
    (∑' p, (m p : ℕ∞)) = (I.degree - 1 : ℕ) ∧
    (∑' p, ((p.2 * m p : ℕ) : ℕ∞)) = (I.degree - 2 : ℕ) ∧
    (∀ i, (∑' p, ((m p * p.1 i : ℕ) : ℕ∞)) = (I i : ℕ))

/-- Raw (unrestricted-support) defining conditions for `A_I` via `ℕ∞` infinite sums. -/
def IsARaw {N : ℕ} (I : MultiIndex N) (m : PartPair N → ℕ) : Prop :=
  (∀ p, p.1.degree + p.2 < 2 → m p = 0) ∧
    (∀ i, (∑' p, ((m p * p.1 i : ℕ) : ℕ∞)) = (I i : ℕ)) ∧
    (∑' p : {p : PartPair N // p.2 = 0}, (m p.1 : ℕ∞)) =
      1 + ∑' p : {p : PartPair N // 2 ≤ p.2}, (((p.1.2 - 1) * m p.1 : ℕ) : ℕ∞)

private theorem finite_support_of_tsum_le_coe {α : Type*} {f : α → ℕ} {k : ℕ}
    (hf : (∑' a, (f a : ℕ∞)) ≤ (k : ℕ∞)) : (Function.support f).Finite := by
  classical
  by_contra hinf
  have hinf' : (Function.support f).Infinite := hinf
  obtain ⟨s, hs, hcard⟩ := hinf'.exists_subset_card_eq (k + 1)
  have hle1 : ((s.card : ℕ) : ℕ∞) ≤ ∑ a ∈ s, (f a : ℕ∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hfa : f a ≠ 0 := hs ha
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hfa
  have hle2 : ∑ a ∈ s, (f a : ℕ∞) ≤ ∑' a, (f a : ℕ∞) :=
    Summable.sum_le_tsum s (fun _ _ ↦ zero_le) CompleteLattice.summable
  have hle3 : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
    rw [← hcard]
    exact hle1.trans (hle2.trans hf)
  have hk : k + 1 ≤ k := Nat.cast_le.mp hle3
  omega

/-- Every raw element of `Ã_I` has finite support. -/
theorem lemma_AItilde_raw_finite {N : ℕ} {I : MultiIndex N} (_hI : 2 ≤ I.degree)
    {m : PartPair N → ℕ} (hm : IsATildeRaw I m) : (Function.support m).Finite :=
  finite_support_of_tsum_le_coe (k := I.degree - 1) (le_of_eq hm.2.1)

/-- Every raw element of `A_I` has finite support, following the paper's `r = 0`, `r = 1`, `r ≥ 2`
estimate without a priori finiteness. -/
theorem lemma_AI_raw_finite {N : ℕ} {I : MultiIndex N} (_hI : 2 ≤ I.degree)
    {m : PartPair N → ℕ} (hm : IsARaw I m) : (Function.support m).Finite := by
  rcases hm with ⟨hvan, hmulti, hbal⟩
  have hdeg_tsum : (∑' p, ((p.1.degree * m p : ℕ) : ℕ∞)) = (I.degree : ℕ∞) := by
    have h1 :
        ∑ i : Fin N, ∑' p : PartPair N, ((m p * p.1 i : ℕ) : ℕ∞) =
          ∑' p : PartPair N, ∑ i : Fin N, ((m p * p.1 i : ℕ) : ℕ∞) :=
      (Summable.tsum_finsetSum (s := Finset.univ)
        (f := fun i p ↦ ((m p * p.1 i : ℕ) : ℕ∞))
        (fun _ _ ↦ CompleteLattice.summable)).symm
    have h2 : ∑ i : Fin N, ∑' p : PartPair N, ((m p * p.1 i : ℕ) : ℕ∞) = (I.degree : ℕ∞) := by
      rw [MultiIndex.degree_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ hmulti i
    rw [← h2, h1]
    refine tsum_congr fun p ↦ ?_
    rw [MultiIndex.degree_def, Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Nat.mul_comm]
  have hsub0 :
      (∑' p : {p : PartPair N // p.2 = 0}, (m p.1 : ℕ∞)) ≤ (I.degree : ℕ∞) := by
    calc (∑' p : {p : PartPair N // p.2 = 0}, (m p.1 : ℕ∞))
        ≤ ∑' p : {p : PartPair N // p.2 = 0}, ((p.1.1.degree * m p.1 : ℕ) : ℕ∞) := by
          refine tsum_le_tsum fun p ↦ ?_
          by_cases hmp : m p.1 = 0
          · simp [hmp]
          · have hge : 2 ≤ p.1.1.degree + p.1.2 := by
              by_contra hlt; exact hmp (hvan p.1 (by omega))
            have hd : 1 ≤ p.1.1.degree := by have := p.2; omega
            exact_mod_cast Nat.le_mul_of_pos_left (m p.1) hd
      _ ≤ ∑' p : PartPair N, ((p.1.degree * m p : ℕ) : ℕ∞) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun p : PartPair N ↦ ((p.1.degree * m p : ℕ) : ℕ∞))
      _ = (I.degree : ℕ∞) := hdeg_tsum
  have hsub1 :
      (∑' p : {p : PartPair N // p.2 = 1}, (m p.1 : ℕ∞)) ≤ (I.degree : ℕ∞) := by
    calc (∑' p : {p : PartPair N // p.2 = 1}, (m p.1 : ℕ∞))
        ≤ ∑' p : {p : PartPair N // p.2 = 1}, ((p.1.1.degree * m p.1 : ℕ) : ℕ∞) := by
          refine tsum_le_tsum fun p ↦ ?_
          by_cases hmp : m p.1 = 0
          · simp [hmp]
          · have hge : 2 ≤ p.1.1.degree + p.1.2 := by
              by_contra hlt; exact hmp (hvan p.1 (by omega))
            have hd : 1 ≤ p.1.1.degree := by have := p.2; omega
            exact_mod_cast Nat.le_mul_of_pos_left (m p.1) hd
      _ ≤ ∑' p : PartPair N, ((p.1.degree * m p : ℕ) : ℕ∞) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun p : PartPair N ↦ ((p.1.degree * m p : ℕ) : ℕ∞))
      _ = (I.degree : ℕ∞) := hdeg_tsum
  have hsub2 :
      (∑' p : {p : PartPair N // 2 ≤ p.2}, (m p.1 : ℕ∞)) ≤ (I.degree : ℕ∞) := by
    calc (∑' p : {p : PartPair N // 2 ≤ p.2}, (m p.1 : ℕ∞))
        ≤ ∑' p : {p : PartPair N // 2 ≤ p.2}, (((p.1.2 - 1) * m p.1 : ℕ) : ℕ∞) := by
          refine tsum_le_tsum fun p ↦ ?_
          have hp2 : 1 ≤ p.1.2 - 1 := by have := p.2; omega
          exact_mod_cast Nat.le_mul_of_pos_left (m p.1) hp2
      _ ≤ 1 + ∑' p : {p : PartPair N // 2 ≤ p.2}, (((p.1.2 - 1) * m p.1 : ℕ) : ℕ∞) :=
          le_add_self
      _ = ∑' p : {p : PartPair N // p.2 = 0}, (m p.1 : ℕ∞) := hbal.symm
      _ ≤ (I.degree : ℕ∞) := hsub0
  have hf0 : (Function.support fun p : {p : PartPair N // p.2 = 0} ↦ m p.1).Finite :=
    finite_support_of_tsum_le_coe hsub0
  have hf1 : (Function.support fun p : {p : PartPair N // p.2 = 1} ↦ m p.1).Finite :=
    finite_support_of_tsum_le_coe hsub1
  have hf2 : (Function.support fun p : {p : PartPair N // 2 ≤ p.2} ↦ m p.1).Finite :=
    finite_support_of_tsum_le_coe hsub2
  have hcov : Function.support m ⊆
      (Subtype.val '' Function.support fun p : {p : PartPair N // p.2 = 0} ↦ m p.1) ∪
      (Subtype.val '' Function.support fun p : {p : PartPair N // p.2 = 1} ↦ m p.1) ∪
      (Subtype.val '' Function.support fun p : {p : PartPair N // 2 ≤ p.2} ↦ m p.1) := by
    intro p hp
    rcases p with ⟨J, r⟩
    rcases r with _ | _ | r
    · exact Or.inl (Or.inl ⟨⟨(J, 0), rfl⟩, hp, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨(J, 1), rfl⟩, hp, rfl⟩)
    · exact Or.inr ⟨⟨(J, r + 2), by omega⟩, hp, rfl⟩
  exact ((hf0.image _).union (hf1.image _)).union (hf2.image _) |>.subset hcov

/-- For any `m ∈ A_I` with `|I| ≥ 2`, the total number of parts satisfies `1 ≤ h ≤ |I| - 1`. -/
theorem lemma_AItilde_totalParts_le {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsA I m) :
    totalParts m ≤ I.degree - 1 ∧ 1 ≤ totalParts m := by
  rcases hm with ⟨hvan, hmulti, hbal⟩
  have hge1 : 1 ≤ totalParts m := by omega
  have h2le : 2 * totalParts m ≤ totalDegree m + totalYOrder m := by
    rw [totalParts_def, totalDegree_eq_sum, totalYOrder_def]
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hmp : m p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hp2 : 2 ≤ p.1.degree + p.2 := by
      by_contra hlt; exact hmp (hvan p (by omega))
    have hmul : 2 * m p ≤ (p.1.degree + p.2) * m p := Nat.mul_le_mul_right (m p) hp2
    rw [Nat.add_mul] at hmul
    exact hmul
  have hdeg : totalDegree m = I.degree := by rw [totalDegree_def, hmulti]
  omega

/-- The canonical bijection between `Ã_I` and `A_I` given by forgetting and restoring the
multiplicity `m_{0,1}`. -/
noncomputable def aTildeEquivA {N : ℕ} (I : MultiIndex N) (hI : 2 ≤ I.degree) :
    ATilde I ≃ ASet I where
  toFun α :=
    ⟨α.1.erase (0, 1), by
      rcases α with ⟨m, hvan, hparts, hy, hmulti⟩
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        by_cases hp01 : p = (0, 1)
        · subst hp01; simp
        · rw [Finsupp.erase_ne hp01]
          have hr0 : p.2 = 0 := by
            rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
            · exact h0
            · have hr1 : p.2 = 1 := by omega
              have hJ0 : p.1 = 0 := MultiIndex.eq_zero_of_degree_eq_zero (by omega)
              exact absurd (Prod.ext hJ0 hr1) hp01
          exact hvan p hr0 (by omega)
      · have he := totalMultiIndex_erase m (0, 1)
        simpa [hmulti] using he
      · have hp := totalParts_erase m (0, 1)
        have hy' := totalYOrder_erase m (0, 1)
        simp only [one_mul] at hy'
        omega⟩
  invFun α :=
    ⟨α.1 + Finsupp.single (0, 1) (I.degree - 1 - totalParts α.1), by
      rcases α with ⟨m, hm⟩
      dsimp only
      have ⟨hle, _⟩ := lemma_AItilde_totalParts_le hI hm
      rcases hm with ⟨hvan, hmulti, hbal⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hr hdeg
        have hpne : p ≠ (0, 1) := by intro h; rw [h] at hr; exact Nat.one_ne_zero hr
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpne, add_zero]
        exact hvan p (by omega)
      · simp only [totalParts_add, totalParts_single]; omega
      · simp only [totalYOrder_add, totalYOrder_single, one_mul]; omega
      · simp only [totalMultiIndex_add, totalMultiIndex_single, smul_zero, add_zero, hmulti]⟩
  left_inv α := by
    rcases α with ⟨m, hvan, hparts, hy, hmulti⟩
    apply Subtype.ext
    ext p
    dsimp only
    have hp := totalParts_erase m (0, 1)
    by_cases hp01 : p = (0, 1)
    · subst hp01
      simp only [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same, zero_add]
      omega
    · rw [Finsupp.add_apply, Finsupp.erase_ne hp01, Finsupp.single_eq_of_ne hp01,
        add_zero]
  right_inv α := by
    rcases α with ⟨m, hvan, hmulti, hbal⟩
    apply Subtype.ext
    ext p
    dsimp only
    by_cases hp01 : p = (0, 1)
    · subst hp01
      rw [Finsupp.erase_same, hvan (0, 1) (by simp)]
    · rw [Finsupp.erase_ne hp01, Finsupp.add_apply, Finsupp.single_eq_of_ne hp01,
        add_zero]

/-- Evaluation of `aTildeEquivA` on a pair `p`. -/
@[simp] theorem aTildeEquivA_apply {N : ℕ} (I : MultiIndex N) (hI : 2 ≤ I.degree)
    (α : ATilde I) (p : PartPair N) :
    (aTildeEquivA I hI α).1 p = if p = (0, 1) then 0 else α.1 p := by
  by_cases hp : p = (0, 1)
  · subst hp
    simp only [aTildeEquivA, Equiv.coe_fn_mk, Finsupp.erase_same, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    exact Finsupp.erase_ne hp

/-- Evaluation of `(aTildeEquivA I hI).symm` on a pair `p`. -/
@[simp] theorem aTildeEquivA_symm_apply {N : ℕ} (I : MultiIndex N) (hI : 2 ≤ I.degree)
    (α : ASet I) (p : PartPair N) :
    ((aTildeEquivA I hI).symm α).1 p =
      if p = (0, 1) then I.degree - 1 - totalParts α.1 else α.1 p := by
  by_cases hp : p = (0, 1)
  · subst hp
    have h0 : α.1 (0, 1) = 0 := α.2.1 (0, 1) (by simp)
    simp only [aTildeEquivA, Equiv.coe_fn_symm_mk, Finsupp.add_apply, Finsupp.single_eq_same,
      h0, zero_add, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    change ((α.1 + Finsupp.single (0, 1) (I.degree - 1 - totalParts α.1) : PartMult N) p) = α.1 p
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, add_zero]

/-! ### Remark 9 (`setpart`) -/

/-- Bounds and `y`-order identity for elements of `A_I` (`|I| ≥ 2`). -/
theorem rmk_setpart_bounds {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsA I m) :
    1 ≤ totalParts m ∧ totalParts m ≤ I.degree - 1 ∧ totalYOrder m = totalParts m - 1 := by
  have ⟨hle, hge⟩ := lemma_AItilde_totalParts_le hI hm
  have hbal := hm.2.2
  exact ⟨hge, hle, by omega⟩

/-- Every element of the global set `A` has total multi-index of degree at least `2` and lies in
`A_{totalMultiIndex m}`. -/
theorem rmk_setpart_global_partition {N : ℕ} {m : PartMult N} (hm : IsAGlobal m) :
    2 ≤ (totalMultiIndex m).degree ∧ IsA (totalMultiIndex m) m := by
  rcases hm with ⟨hvan, hbal⟩
  have h2le : 2 * totalParts m ≤ totalDegree m + totalYOrder m := by
    rw [totalParts_def, totalDegree_eq_sum, totalYOrder_def]
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hmp : m p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hp2 : 2 ≤ p.1.degree + p.2 := by
      by_contra hlt; exact hmp (hvan p (by omega))
    have hmul : 2 * m p ≤ (p.1.degree + p.2) * m p := Nat.mul_le_mul_right (m p) hp2
    rw [Nat.add_mul] at hmul
    exact hmul
  rw [totalDegree_def] at h2le
  exact ⟨by omega, ⟨hvan, rfl, hbal⟩⟩

/-- Disjoint-union characterization: `m ∈ A_I` iff `m ∈ A` and `totalMultiIndex m = I`. -/
theorem isA_iff_isAGlobal {N : ℕ} {I : MultiIndex N} {m : PartMult N} :
    IsA I m ↔ IsAGlobal m ∧ totalMultiIndex m = I := by
  rw [isA_iff, isAGlobal_iff]
  tauto

/-! ### Section 4 Index Sets `B_I`, `B_{I,g}`, `B`, and `Z_γ` -/

/-- Membership predicate for `B_I` (allowing singleton parts `(e_i, 0)`). -/
def IsB {N : ℕ} (I : MultiIndex N) (s : PartMult N) : Prop :=
  s (0, 0) = 0 ∧ s (0, 1) = 0 ∧ totalMultiIndex s = I ∧ totalYOrder s + 1 = totalParts s

/-- Characterization of `IsB`. -/
theorem isB_iff {N : ℕ} (I : MultiIndex N) (s : PartMult N) :
    IsB I s ↔
      s (0, 0) = 0 ∧ s (0, 1) = 0 ∧ totalMultiIndex s = I ∧ totalYOrder s + 1 = totalParts s := by
  rfl

/-- The subtype `B_I` of multiplicity vectors in `IsB I`. -/
abbrev BSet {N : ℕ} (I : MultiIndex N) : Type :=
  {s : PartMult N // IsB I s}

/-- Membership predicate for `B_{I,g}`, the elements of `B_I` with `g` parts. -/
def IsBg {N : ℕ} (I : MultiIndex N) (g : ℕ) (s : PartMult N) : Prop :=
  IsB I s ∧ totalParts s = g

/-- Characterization of `IsBg`. -/
@[simp] theorem isBg_iff {N : ℕ} (I : MultiIndex N) (g : ℕ) (s : PartMult N) :
    IsBg I g s ↔ IsB I s ∧ totalParts s = g := by rfl

/-- The subtype `B_{I,g}` of multiplicity vectors in `IsBg I g`. -/
abbrev BgSet {N : ℕ} (I : MultiIndex N) (g : ℕ) : Type :=
  {s : PartMult N // IsBg I g s}

/-- Membership predicate for the global set `B = ⋃_{|I|≥1} B_I`. -/
def IsBGlobal {N : ℕ} (s : PartMult N) : Prop :=
  s (0, 0) = 0 ∧ s (0, 1) = 0 ∧ totalYOrder s + 1 = totalParts s

/-- Characterization of `IsBGlobal`. -/
theorem isBGlobal_iff_def {N : ℕ} (s : PartMult N) :
    IsBGlobal s ↔ s (0, 0) = 0 ∧ s (0, 1) = 0 ∧ totalYOrder s + 1 = totalParts s := by
  rfl

/-- Every element of `A_I` lies in `B_I`. -/
theorem isB_of_isA {N : ℕ} {I : MultiIndex N} {m : PartMult N} (hm : IsA I m) : IsB I m :=
  ⟨hm.1 (0, 0) (by simp), hm.1 (0, 1) (by simp), hm.2.1, hm.2.2⟩

private theorem isBGlobal_two_mul_parts_le {N : ℕ} {s : PartMult N} (hs : IsBGlobal s) :
    2 * totalParts s ≤ 2 * totalDegree s + totalYOrder s := by
  rcases hs with ⟨h00, h01, _⟩
  rw [totalParts_def, totalDegree_eq_sum, totalYOrder_def]
  simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hsp : s p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hvalid : isValidBEntry p := by
    refine ⟨?_, ?_⟩
    · intro h; rw [h] at hsp; exact hsp h00
    · intro h; rw [h] at hsp; exact hsp h01
  have h2 : 2 ≤ 2 * p.1.degree + p.2 := by
    rcases (isValidBEntry_iff_degree p).mp hvalid with h | ⟨h1, h0⟩ <;> omega
  have hmul : 2 * s p ≤ (2 * p.1.degree + p.2) * s p := Nat.mul_le_mul_right (s p) h2
  rw [Nat.add_mul, Nat.mul_assoc] at hmul
  exact hmul

/-- Part-count bounds `1 ≤ g ≤ 2 |I| - 1` for elements of `B_I`. -/
theorem isB_bounds {N : ℕ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    {s : PartMult N} (hs : IsB I s) :
    1 ≤ totalParts s ∧ totalParts s ≤ 2 * I.degree - 1 := by
  have h2 := isBGlobal_two_mul_parts_le ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hdeg : totalDegree s = I.degree := by rw [totalDegree_def, hs.2.2.1]
  have hbal := hs.2.2.2
  omega

/-- For a singleton multi-index `I = e_i`, `B_I` consists solely of `Finsupp.single (e_i, 0) 1`. -/
theorem isB_singleton {N : ℕ} (i : Fin N) (s : PartMult N) :
    IsB (Pi.single i 1) s ↔ s = Finsupp.single (Pi.single i 1, 0) 1 := by
  constructor
  · intro hs
    have hdeg : MultiIndex.degree (Pi.single i 1 : MultiIndex N) = 1 :=
      MultiIndex.degree_single i 1
    have ⟨hge, hle⟩ := isB_bounds (I := (Pi.single i 1 : MultiIndex N)) (by omega) hs
    have hparts : totalParts s = 1 := by omega
    obtain ⟨p, rfl⟩ := eq_single_one_of_totalParts_eq_one hparts
    have hy : p.2 = 0 := by
      have hbal := hs.2.2.2
      simp only [totalYOrder_single, totalParts_single, mul_one] at hbal
      omega
    have hJ : p.1 = Pi.single i 1 := by
      have hmulti := hs.2.2.1
      simpa using hmulti
    rw [show p = (Pi.single i 1, 0) from Prod.ext hJ hy]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finsupp.single_eq_of_ne]
      intro h
      have h0 := congrArg (fun p : PartPair N ↦ p.1 i) h
      simp at h0
    · rw [Finsupp.single_eq_of_ne]
      intro h
      have h0 := congrArg Prod.snd h
      simp at h0
    · simp
    · simp

/-- `B_0` is empty. -/
theorem isB_zero_empty {N : ℕ} (s : PartMult N) : ¬ IsB (0 : MultiIndex N) s := by
  intro hs
  have h2 := isBGlobal_two_mul_parts_le ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hdeg : totalDegree s = 0 := by rw [totalDegree_def, hs.2.2.1, MultiIndex.degree_zero]
  have hbal := hs.2.2.2
  omega

/-- Every element of `B` has total multi-index of degree at least `1` and lies in
`B_{totalMultiIndex s}`. -/
theorem isBGlobal_iff {N : ℕ} {s : PartMult N} (hs : IsBGlobal s) :
    1 ≤ (totalMultiIndex s).degree ∧ IsB (totalMultiIndex s) s := by
  have h2 := isBGlobal_two_mul_parts_le hs
  rw [totalDegree_def] at h2
  have hbal := hs.2.2
  exact ⟨by omega, ⟨hs.1, hs.2.1, rfl, hbal⟩⟩

/-- Disjoint-union characterization: `s ∈ B_I` iff `s ∈ B` and `totalMultiIndex s = I`. -/
theorem isB_iff_isBGlobal {N : ℕ} {I : MultiIndex N} {s : PartMult N} :
    IsB I s ↔ IsBGlobal s ∧ totalMultiIndex s = I := by
  rw [isB_iff, isBGlobal_iff_def]
  tauto

/-- For `|I| ≥ 2` and `s ∈ B_I`, the sum of singleton multiplicities is strictly smaller than
`totalParts s` (so `g - ∑ s_{i,0} - 1` never underflows). -/
theorem isB_ge_two_sum_single_lt {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {s : PartMult N} (hs : IsB I s) :
    ∑ i : Fin N, s (Pi.single i 1, 0) < totalParts s := by
  have hinj : Function.Injective (fun i : Fin N ↦ ((Pi.single i 1 : MultiIndex N), (0 : ℕ))) := by
    intro i j hij
    have h1 := congrArg (fun p : PartPair N ↦ p.1 i) hij
    by_contra hne
    simp [Pi.single_eq_of_ne hne] at h1
  let S : Finset (PartPair N) := Finset.univ.image (fun i : Fin N ↦ (Pi.single i 1, 0))
  have hsumS : ∑ i : Fin N, s (Pi.single i 1, 0) = ∑ p ∈ S, s p := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  have hsum_le : ∑ p ∈ S, s p ≤ totalParts s := by
    rw [totalParts_def, Finsupp.sum]
    have hsplit : ∑ p ∈ S, s p = ∑ p ∈ S ∩ s.support, s p := by
      refine (Finset.sum_subset Finset.inter_subset_left fun p hp hpi ↦ ?_).symm
      exact Finsupp.notMem_support_iff.mp fun h ↦ hpi (Finset.mem_inter.mpr ⟨hp, h⟩)
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  rw [hsumS]
  by_contra hnotlt
  have heq : ∑ p ∈ S, s p = totalParts s := by omega
  have hsupp : s.support ⊆ S := by
    intro p hp
    by_contra hpS
    have hsp : 0 < s p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hlt : ∑ q ∈ S ∩ s.support, s q < ∑ q ∈ s.support, s q :=
      Finset.sum_lt_sum_of_subset Finset.inter_subset_right hp
        (fun hmem ↦ hpS (Finset.mem_inter.mp hmem).1) hsp (fun _ _ _ ↦ Nat.zero_le _)
    have hsplit : ∑ q ∈ S, s q = ∑ q ∈ S ∩ s.support, s q := by
      refine (Finset.sum_subset Finset.inter_subset_left fun q hq hqi ↦ ?_).symm
      exact Finsupp.notMem_support_iff.mp fun h ↦ hqi (Finset.mem_inter.mpr ⟨hq, h⟩)
    rw [totalParts_def, Finsupp.sum] at heq
    omega
  have hy0 : totalYOrder s = 0 := by
    rw [totalYOrder_def, Finsupp.sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsupp hp)
    simp
  have hparts1 : totalParts s = 1 := by have := hs.2.2.2; omega
  have hdeg1 : totalDegree s = 1 := by
    rw [totalDegree_eq_sum, Finsupp.sum]
    have hcongr : ∑ p ∈ s.support, p.1.degree * s p = ∑ p ∈ s.support, s p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsupp hp)
      simp [MultiIndex.degree_single]
    rw [hcongr]
    simpa [totalParts_def, Finsupp.sum] using hparts1
  have hdegI : totalDegree s = I.degree := by rw [totalDegree_def, hs.2.2.1]
  omega

/-- A triple `(H, t, K)` indexing the expansion variables `q_{H,t,K}` in `Z_γ`. -/
abbrev ZTriple (N : ℕ) : Type := MultiIndex N × ℕ × MultiIndex N

/-- Finitely supported multiplicities `q_{H,t,K}` indexed by `ZTriple N`. -/
abbrev ZMult (N : ℕ) : Type := ZTriple N →₀ ℕ

/-- Membership predicate for `Z_γ` associated with a multiplicity vector `s` (`γ ∈ B`). -/
def IsZGamma {N : ℕ} (s : PartMult N) (q : ZMult N) : Prop :=
  (∀ p, q p ≠ 0 → 2 ≤ p.1.degree + p.2.1 ∧ p.2.2.degree ≤ p.2.1) ∧
    (∀ H t, 2 ≤ H.degree + t →
      (q.sum fun p c ↦ if p.1 = H ∧ p.2.1 = t then c else 0) = s (H, t)) ∧
    (∀ i : Fin N, (q.sum fun p c ↦ p.2.2 i * c) = s (Pi.single i 1, 0))

/-- Characterization of `IsZGamma`. -/
theorem isZGamma_iff {N : ℕ} (s : PartMult N) (q : ZMult N) :
    IsZGamma s q ↔
      (∀ p, q p ≠ 0 → 2 ≤ p.1.degree + p.2.1 ∧ p.2.2.degree ≤ p.2.1) ∧
        (∀ H t, 2 ≤ H.degree + t →
          (q.sum fun p c ↦ if p.1 = H ∧ p.2.1 = t then c else 0) = s (H, t)) ∧
        (∀ i : Fin N, (q.sum fun p c ↦ p.2.2 i * c) = s (Pi.single i 1, 0)) := by
  rfl

/-- The subtype `Z_γ` of expansion multiplicities in `IsZGamma s`. -/
abbrev ZSet {N : ℕ} (s : PartMult N) : Type :=
  {q : ZMult N // IsZGamma s q}

/-! ### Finiteness (`Fintype` Instances) and Degree-2 Singletons -/

private theorem mem_box_of_bounded {N : ℕ} {I : MultiIndex N} {B : ℕ} {m : PartMult N}
    {p : PartPair N} (hmulti : totalMultiIndex m = I) (hy : totalYOrder m ≤ B)
    (hp : p ∈ m.support) :
    p.1 ∈ MultiIndex.iicFinset I ∧ p.2 ∈ Finset.range (B + 1) := by
  have hmp : 1 ≤ m p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  constructor
  · rw [MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff]
    intro i
    have hle : m p * p.1 i ≤ totalMultiIndex m i := by
      rw [totalMultiIndex_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun x ↦ m x * x.1 i) (fun _ _ ↦ Nat.zero_le _) hp
    rw [hmulti] at hle
    exact (Nat.le_mul_of_pos_left (p.1 i) hmp).trans hle
  · rw [Finset.mem_range]
    have hle : p.2 * m p ≤ totalYOrder m := by
      rw [totalYOrder_def, Finsupp.sum]
      exact Finset.single_le_sum (f := fun x ↦ x.2 * m x) (fun _ _ ↦ Nat.zero_le _) hp
    have hp2 : p.2 ≤ p.2 * m p := Nat.le_mul_of_pos_right p.2 hmp
    omega

private theorem val_lt_of_totalParts_le {N : ℕ} {B : ℕ} {m : PartMult N}
    (hparts : totalParts m ≤ B) (p : PartPair N) : m p < B + 1 := by
  by_cases hp : p ∈ m.support
  · have hle : m p ≤ totalParts m := by
      rw [totalParts_def, Finsupp.sum]
      exact Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hp
    omega
  · rw [Finsupp.notMem_support_iff.mp hp]
    omega

private theorem finite_of_box {α : Type*} {P : (α →₀ ℕ) → Prop} (S : Finset α) (B : ℕ)
    (hsupp : ∀ m, P m → m.support ⊆ S) (hval : ∀ m, P m → ∀ p, m p < B + 1) :
    Finite {m : α →₀ ℕ // P m} := by
  let f : {m : α →₀ ℕ // P m} → (S → Fin (B + 1)) :=
    fun m p ↦ ⟨m.1 p.1, hval m.1 m.2 p.1⟩
  have hinj : Function.Injective f := by
    intro m₁ m₂ h
    apply Subtype.ext
    ext p
    by_cases hp : p ∈ S
    · exact congrArg Fin.val (congrFun h ⟨p, hp⟩)
    · have h1 : m₁.1 p = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hp (hsupp m₁.1 m₁.2 hmem)
      have h2 : m₂.1 p = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hp (hsupp m₂.1 m₂.2 hmem)
      rw [h1, h2]
  exact Finite.of_injective f hinj

theorem finite_aTilde {N : ℕ} (I : MultiIndex N) : Finite (ATilde I) := by
  refine finite_of_box
    (MultiIndex.iicFinset I ×ˢ Finset.range (I.degree + 1)) I.degree ?_ ?_
  · intro m hm p hp
    rw [Finset.mem_product]
    exact mem_box_of_bounded (B := I.degree) hm.2.2.2 (by have := hm.2.2.1; omega) hp
  · intro m hm p
    exact val_lt_of_totalParts_le (B := I.degree) (by have := hm.2.1; omega) p

noncomputable instance instFintypeATilde {N : ℕ} (I : MultiIndex N) : Fintype (ATilde I) :=
  let _ : Finite (ATilde I) := finite_aTilde I
  Fintype.ofFinite (ATilde I)

theorem finite_bSet {N : ℕ} (I : MultiIndex N) : Finite (BSet I) := by
  refine finite_of_box
    (MultiIndex.iicFinset I ×ˢ Finset.range (2 * I.degree + 1)) (2 * I.degree) ?_ ?_
  · intro s hs p hp
    rw [Finset.mem_product]
    have hdeg1 : 1 ≤ I.degree := by
      have h := isBGlobal_iff ⟨hs.1, hs.2.1, hs.2.2.2⟩
      rw [hs.2.2.1] at h; exact h.1
    have hle := (isB_bounds hdeg1 hs).2
    exact mem_box_of_bounded (B := 2 * I.degree) hs.2.2.1 (by have := hs.2.2.2; omega) hp
  · intro s hs p
    have hdeg1 : 1 ≤ I.degree := by
      have h := isBGlobal_iff ⟨hs.1, hs.2.1, hs.2.2.2⟩
      rw [hs.2.2.1] at h; exact h.1
    have hle := (isB_bounds hdeg1 hs).2
    exact val_lt_of_totalParts_le (B := 2 * I.degree) (by omega) p

noncomputable instance instFintypeBSet {N : ℕ} (I : MultiIndex N) : Fintype (BSet I) :=
  let _ : Finite (BSet I) := finite_bSet I
  Fintype.ofFinite (BSet I)

theorem finite_aSet {N : ℕ} (I : MultiIndex N) : Finite (ASet I) := by
  have : Finite (BSet I) := finite_bSet I
  exact Finite.of_injective (fun α : ASet I ↦ (⟨α.1, isB_of_isA α.2⟩ : BSet I))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : BSet I → PartMult N) h)

noncomputable instance instFintypeASet {N : ℕ} (I : MultiIndex N) : Fintype (ASet I) :=
  let _ : Finite (ASet I) := finite_aSet I
  Fintype.ofFinite (ASet I)

theorem finite_ahSet {N : ℕ} (I : MultiIndex N) (h : ℕ) : Finite (AhSet I h) := by
  have : Finite (ASet I) := finite_aSet I
  exact Finite.of_injective (fun α : AhSet I h ↦ (⟨α.1, α.2.1⟩ : ASet I))
    fun _ _ h' ↦ Subtype.ext (congrArg (Subtype.val : ASet I → PartMult N) h')

noncomputable instance instFintypeAhSet {N : ℕ} (I : MultiIndex N) (h : ℕ) :
    Fintype (AhSet I h) :=
  let _ : Finite (AhSet I h) := finite_ahSet I h
  Fintype.ofFinite (AhSet I h)

theorem finite_bgSet {N : ℕ} (I : MultiIndex N) (g : ℕ) : Finite (BgSet I g) := by
  have : Finite (BSet I) := finite_bSet I
  exact Finite.of_injective (fun γ : BgSet I g ↦ (⟨γ.1, γ.2.1⟩ : BSet I))
    fun _ _ h' ↦ Subtype.ext (congrArg (Subtype.val : BSet I → PartMult N) h')

noncomputable instance instFintypeBgSet {N : ℕ} (I : MultiIndex N) (g : ℕ) :
    Fintype (BgSet I g) :=
  let _ : Finite (BgSet I g) := finite_bgSet I g
  Fintype.ofFinite (BgSet I g)

theorem finite_zSet {N : ℕ} (s : PartMult N) : Finite (ZSet s) := by
  classical
  let Kmax : MultiIndex N := fun _ ↦ totalYOrder s
  let S : Finset (ZTriple N) :=
    (s.support ×ˢ MultiIndex.iicFinset Kmax).image fun x ↦ (x.1.1, x.1.2, x.2)
  refine finite_of_box S (totalParts s) ?_ ?_
  · intro q hq p hp
    have hqp : q p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have ⟨hge2, hKle⟩ := hq.1 p hqp
    have hsum : (q.sum fun x c ↦ if x.1 = p.1 ∧ x.2.1 = p.2.1 then c else 0) = s (p.1, p.2.1) :=
      hq.2.1 p.1 p.2.1 hge2
    have hspos : 0 < s (p.1, p.2.1) := by
      rw [← hsum, Finsupp.sum]
      have hle : q p ≤ ∑ x ∈ q.support, if x.1 = p.1 ∧ x.2.1 = p.2.1 then q x else 0 := by
        have h := Finset.single_le_sum
          (f := fun x ↦ if x.1 = p.1 ∧ x.2.1 = p.2.1 then q x else 0)
          (fun _ _ ↦ Nat.zero_le _) hp
        simpa using h
      omega
    have hsmem : (p.1, p.2.1) ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
    have htle : p.2.1 ≤ totalYOrder s := by
      have h1 : p.2.1 * s (p.1, p.2.1) ≤ totalYOrder s := by
        rw [totalYOrder_def, Finsupp.sum]
        exact Finset.single_le_sum (f := fun x ↦ x.2 * s x) (fun _ _ ↦ Nat.zero_le _) hsmem
      exact (Nat.le_mul_of_pos_right p.2.1 hspos).trans h1
    have hKmem : p.2.2 ∈ MultiIndex.iicFinset Kmax := by
      rw [MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff]
      intro i
      exact ((MultiIndex.apply_le_degree p.2.2 i).trans hKle).trans htle
    exact Finset.mem_image.mpr ⟨((p.1, p.2.1), p.2.2), Finset.mem_product.mpr ⟨hsmem, hKmem⟩, rfl⟩
  · intro q hq p
    by_cases hp : p ∈ q.support
    · have hqp : q p ≠ 0 := Finsupp.mem_support_iff.mp hp
      have ⟨hge2, _⟩ := hq.1 p hqp
      have hsum : (q.sum fun x c ↦ if x.1 = p.1 ∧ x.2.1 = p.2.1 then c else 0) = s (p.1, p.2.1) :=
        hq.2.1 p.1 p.2.1 hge2
      have hle1 : q p ≤ s (p.1, p.2.1) := by
        rw [← hsum, Finsupp.sum]
        have h := Finset.single_le_sum
          (f := fun x ↦ if x.1 = p.1 ∧ x.2.1 = p.2.1 then q x else 0)
          (fun _ _ ↦ Nat.zero_le _) hp
        simpa using h
      have hle2 : s (p.1, p.2.1) < totalParts s + 1 :=
        val_lt_of_totalParts_le le_rfl (p.1, p.2.1)
      omega
    · rw [Finsupp.notMem_support_iff.mp hp]
      omega

noncomputable instance instFintypeZSet {N : ℕ} (s : PartMult N) : Fintype (ZSet s) :=
  let _ : Finite (ZSet s) := finite_zSet s
  Fintype.ofFinite (ZSet s)

/-- For `|I| = 2`, `A_I` consists solely of `Finsupp.single (I, 0) 1`. -/
theorem isA_degree_two_iff {N : ℕ} {I : MultiIndex N} (hI : I.degree = 2) (m : PartMult N) :
    IsA I m ↔ m = Finsupp.single (I, 0) 1 := by
  constructor
  · intro hm
    have ⟨hle, hge⟩ := lemma_AItilde_totalParts_le (by omega) hm
    have hparts : totalParts m = 1 := by omega
    obtain ⟨p, rfl⟩ := eq_single_one_of_totalParts_eq_one hparts
    have hy : p.2 = 0 := by
      have hbal := hm.2.2
      simp only [totalYOrder_single, totalParts_single, mul_one] at hbal
      omega
    have hJ : p.1 = I := by simpa using hm.2.1
    rw [show p = (I, 0) from Prod.ext hJ hy]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [Finsupp.single_eq_of_ne]
      intro h; rw [h] at hp; simp [hI] at hp
    · simp
    · simp

/-- For `|I| = 2`, `Ã_I` consists solely of `Finsupp.single (I, 0) 1`. -/
theorem isATilde_degree_two_iff {N : ℕ} {I : MultiIndex N} (hI : I.degree = 2) (m : PartMult N) :
    IsATilde I m ↔ m = Finsupp.single (I, 0) 1 := by
  constructor
  · intro hm
    have hparts : totalParts m = 1 := by rw [hm.2.1, hI]
    obtain ⟨p, rfl⟩ := eq_single_one_of_totalParts_eq_one hparts
    have hy : p.2 = 0 := by
      have hy0 := hm.2.2.1
      rw [hI, totalYOrder_single, mul_one] at hy0
      exact hy0
    have hJ : p.1 = I := by simpa using hm.2.2.2
    rw [show p = (I, 0) from Prod.ext hJ hy]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p _ hdeg
      rw [Finsupp.single_eq_of_ne]
      intro h; rw [h] at hdeg; simp [hI] at hdeg
    · simp [hI]
    · simp [hI]
    · simp

/-- For `|I| = 2`, `A_I` has cardinality `1`. -/
theorem card_aSet_degree_two {N : ℕ} {I : MultiIndex N} (hI : I.degree = 2) :
    Fintype.card (ASet I) = 1 := by
  have : Unique (ASet I) :=
    { default := ⟨Finsupp.single (I, 0) 1, (isA_degree_two_iff hI _).mpr rfl⟩
      uniq := fun α ↦ Subtype.ext ((isA_degree_two_iff hI α.1).mp α.2) }
  exact Fintype.card_unique

/-- For `|I| = 2`, `Ã_I` has cardinality `1`. -/
theorem card_aTilde_degree_two {N : ℕ} {I : MultiIndex N} (hI : I.degree = 2) :
    Fintype.card (ATilde I) = 1 := by
  have : Unique (ATilde I) :=
    { default := ⟨Finsupp.single (I, 0) 1, (isATilde_degree_two_iff hI _).mpr rfl⟩
      uniq := fun α ↦ Subtype.ext ((isATilde_degree_two_iff hI α.1).mp α.2) }
  exact Fintype.card_unique

/-! ### Multinomial Coefficients and Combinatorial Coefficients `C_α`, `D_γ` -/

/-- The multinomial coefficient `\binom{t}{K} = t! / (K! (t - |K|)!)` for `|K| ≤ t`, and `0`
otherwise. -/
def multinomialMulti {N : ℕ} (t : ℕ) (K : MultiIndex N) : ℕ :=
  if K.degree ≤ t then t.factorial / (K.factorial * (t - K.degree).factorial) else 0

/-- Unfolded definition of `multinomialMulti`. -/
theorem multinomialMulti_def {N : ℕ} (t : ℕ) (K : MultiIndex N) :
    multinomialMulti t K =
      if K.degree ≤ t then t.factorial / (K.factorial * (t - K.degree).factorial) else 0 := by
  rfl

/-- `multinomialMulti t K = 0` whenever `t < |K|`. -/
theorem multinomialMulti_eq_zero_of_lt {N : ℕ} {t : ℕ} {K : MultiIndex N} (h : t < K.degree) :
    multinomialMulti t K = 0 := by
  rw [multinomialMulti_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)

/-- Exact divisibility `K! * (t - |K|)! ∣ t!` for `|K| ≤ t`. -/
theorem factorial_mul_sub_degree_dvd_factorial {N : ℕ} {t : ℕ} {K : MultiIndex N}
    (h : K.degree ≤ t) :
    K.factorial * (t - K.degree).factorial ∣ t.factorial := by
  have h1 : K.factorial ∣ K.degree.factorial := by
    refine ⟨Nat.multinomial Finset.univ K, ?_⟩
    rw [MultiIndex.factorial_def, MultiIndex.degree_def]
    exact (Nat.multinomial_spec Finset.univ K).symm
  have h2 :
      K.factorial * (t - K.degree).factorial ∣ K.degree.factorial * (t - K.degree).factorial :=
    Nat.mul_dvd_mul_right h1 _
  exact h2.trans (Nat.factorial_mul_factorial_dvd_factorial h)

/-- Multiplication identity `\binom{t}{K} * (K! * (t - |K|)!) = t!` for `|K| ≤ t`. -/
theorem multinomialMulti_mul_denom {N : ℕ} {t : ℕ} {K : MultiIndex N} (h : K.degree ≤ t) :
    multinomialMulti t K * (K.factorial * (t - K.degree).factorial) = t.factorial := by
  rw [multinomialMulti_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
  exact Nat.div_mul_cancel (factorial_mul_sub_degree_dvd_factorial h)

/-- Real-valued formula for `multinomialMulti t K` when `|K| ≤ t`. -/
theorem cast_multinomialMulti_eq_div {N : ℕ} {t : ℕ} {K : MultiIndex N} (h : K.degree ≤ t) :
    (multinomialMulti t K : ℝ) =
      (t.factorial : ℝ) / ((K.factorial : ℝ) * ((t - K.degree).factorial : ℝ)) := by
  have hd : (K.factorial : ℝ) * ((t - K.degree).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (MultiIndex.cast_factorial_ne_zero K)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hd]
  exact_mod_cast multinomialMulti_mul_denom h

@[simp] theorem multinomialMulti_zero {N : ℕ} (t : ℕ) :
    multinomialMulti t (0 : MultiIndex N) = 1 := by
  rw [multinomialMulti_def, MultiIndex.degree_zero,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.zero_le t) hnot,
    MultiIndex.factorial_zero, one_mul, Nat.sub_zero, Nat.div_self (Nat.factorial_pos t)]

theorem multinomialMulti_pos {N : ℕ} {t : ℕ} {K : MultiIndex N} (h : K.degree ≤ t) :
    0 < multinomialMulti t K := by
  by_contra h0
  have heq : multinomialMulti t K = 0 := by omega
  have hmul := multinomialMulti_mul_denom h
  rw [heq, zero_mul] at hmul
  exact Nat.factorial_ne_zero t hmul.symm

/-- The denominator `∏ (r!^{m_{J,r}} * m_{J,r}! * J!^{m_{J,r}})` of `C_α` and `D_γ`. -/
def combCoeffDenom {N : ℕ} (m : PartMult N) : ℕ :=
  m.prod fun p c ↦ p.2.factorial ^ c * c.factorial * p.1.factorial ^ c

/-- Unfolded definition of `combCoeffDenom`. -/
theorem combCoeffDenom_def {N : ℕ} (m : PartMult N) :
    combCoeffDenom m = m.prod fun p c ↦ p.2.factorial ^ c * c.factorial * p.1.factorial ^ c := by
  rfl

theorem combCoeffDenom_pos {N : ℕ} (m : PartMult N) : 0 < combCoeffDenom m := by
  rw [combCoeffDenom_def, Finsupp.prod]
  refine Finset.prod_pos fun p _ ↦ ?_
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos p.2)) (Nat.factorial_pos (m p)))
    (Nat.pow_pos (MultiIndex.factorial_pos p.1))

theorem combCoeffDenom_ne_zero {N : ℕ} (m : PartMult N) : combCoeffDenom m ≠ 0 :=
  Nat.ne_of_gt (combCoeffDenom_pos m)

@[simp] theorem combCoeffDenom_zero {N : ℕ} : combCoeffDenom (0 : PartMult N) = 1 := by
  simp [combCoeffDenom_def]

@[simp] theorem combCoeffDenom_single {N : ℕ} (p : PartPair N) (c : ℕ) :
    combCoeffDenom (Finsupp.single p c) = p.2.factorial ^ c * c.factorial * p.1.factorial ^ c := by
  rw [combCoeffDenom_def]
  exact Finsupp.prod_single_index (by simp)

private theorem factorial_pow_mul_factorial_dvd {a c : ℕ} (ha : 1 ≤ a) :
    a.factorial ^ c * c.factorial ∣ (a * c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hsplit : a * (c + 1) = a * c + a := by ring
    rw [hsplit, pow_succ, Nat.factorial_succ]
    have hstep :
        a.factorial ^ c * a.factorial * ((c + 1) * c.factorial) =
          (a.factorial ^ c * c.factorial) * (a.factorial * (c + 1)) := by ring
    rw [hstep]
    have hsub : a * (c + 1) - 1 = a * c + (a - 1) := by omega
    have hfac : (a * c + a).factorial = a * (c + 1) * (a * c + (a - 1)).factorial := by
      have hne : a * (c + 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos ha (Nat.succ_pos c))
      rw [← hsplit, ← hsub, ← Nat.mul_factorial_pred hne]
    have hdvd2 : (a * c).factorial * (a - 1).factorial ∣ (a * c + (a - 1)).factorial := by
      have h := Nat.factorial_mul_factorial_dvd_factorial
        (n := a * c + (a - 1)) (k := a * c) (by omega)
      simpa [Nat.add_sub_cancel_left] using h
    have hafac : a.factorial = a * (a - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : a ≠ 0)).symm
    have hmul :
        (a.factorial ^ c * c.factorial) * (a.factorial * (c + 1)) ∣
          (a * c).factorial * (a * (c + 1) * (a - 1).factorial) := by
      have h0 := Nat.mul_dvd_mul_right ih (a.factorial * (c + 1))
      have hrew : a.factorial * (c + 1) = a * (c + 1) * (a - 1).factorial := by
        rw [hafac]; ring
      simpa [hrew] using h0
    have hmul2 :
        (a * c).factorial * (a * (c + 1) * (a - 1).factorial) ∣
          a * (c + 1) * (a * c + (a - 1)).factorial := by
      have hrew :
          (a * c).factorial * (a * (c + 1) * (a - 1).factorial) =
            a * (c + 1) * ((a * c).factorial * (a - 1).factorial) := by ring
      rw [hrew]
      exact Nat.mul_dvd_mul_left _ hdvd2
    rw [hfac]
    exact hmul.trans hmul2

private theorem factorial_pow_dvd {a c : ℕ} : a.factorial ^ c ∣ (a * c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hsplit : a * (c + 1) = a * c + a := by ring
    rw [hsplit, pow_succ]
    have h1 := Nat.mul_dvd_mul_right ih a.factorial
    have h2 : (a * c).factorial * a.factorial ∣ (a * c + a).factorial := by
      have h := Nat.factorial_mul_factorial_dvd_factorial (n := a * c + a) (k := a * c) (by omega)
      simpa [Nat.add_sub_cancel_left] using h
    exact h1.trans h2

private theorem prod_factorial_dvd_sum_factorial {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ∣ (∑ i ∈ s, f i).factorial := by
  refine ⟨Nat.multinomial s f, (Nat.multinomial_spec s f).symm⟩

/-- Exact divisibility of the denominator of `C_α` / `D_γ` into its numerator whenever
`m (0, 0) = 0` (in particular for all elements of `A` and `B`). -/
theorem combCoeffDenom_dvd_num {N : ℕ} {m : PartMult N} (h00 : m (0, 0) = 0) :
    combCoeffDenom m ∣ (totalYOrder m).factorial * (totalMultiIndex m).factorial := by
  classical
  have hcol : ∀ p : PartPair N, p ∈ m.support →
      (1 ≤ p.2) ∨ ∃ i : Fin N, 1 ≤ p.1 i := by
    intro p hp
    have hne : p ≠ (0, 0) := by
      intro h; rw [h] at hp; exact (Finsupp.mem_support_iff.mp hp) h00
    by_cases hr : 1 ≤ p.2
    · exact Or.inl hr
    · right
      have hr0 : p.2 = 0 := by omega
      have hJne : p.1 ≠ 0 := fun hJ ↦ hne (Prod.ext hJ hr0)
      have hdeg : p.1.degree ≠ 0 := fun hd ↦ hJne (MultiIndex.eq_zero_of_degree_eq_zero hd)
      rw [MultiIndex.degree_def] at hdeg
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdeg
      exact ⟨i, by omega⟩
  let pick : PartPair N → Option (Fin N) := fun p ↦
    if 1 ≤ p.2 then none
    else if h : ∃ i : Fin N, 1 ≤ p.1 i then some h.choose else none
  have hpick_pos : ∀ p ∈ m.support,
      match pick p with
      | none => 1 ≤ p.2
      | some i => 1 ≤ p.1 i := by
    intro p hp
    dsimp only [pick]
    split_ifs with hr hex
    · exact hr
    · exact hex.choose_spec
    · exfalso
      rcases hcol p hp with h | h
      · exact hr h
      · exact hex h
  have hred :
      (∏ p ∈ m.support, p.2.factorial ^ m p * (if pick p = none then (m p).factorial else 1)) ∣
        (totalYOrder m).factorial := by
    have h1 :
        (∏ p ∈ m.support, p.2.factorial ^ m p * (if pick p = none then (m p).factorial else 1)) ∣
          ∏ p ∈ m.support, (p.2 * m p).factorial := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      split_ifs with hpn
      · have hp2 : 1 ≤ p.2 := by
          have := hpick_pos p hp
          rw [hpn] at this
          exact this
        exact factorial_pow_mul_factorial_dvd hp2
      · rw [mul_one]; exact factorial_pow_dvd
    rw [totalYOrder_def, Finsupp.sum]
    exact h1.trans (prod_factorial_dvd_sum_factorial m.support fun p ↦ p.2 * m p)
  have hcoord : ∀ i : Fin N,
      (∏ p ∈ m.support,
          (p.1 i).factorial ^ m p * (if pick p = some i then (m p).factorial else 1)) ∣
        (totalMultiIndex m i).factorial := by
    intro i
    have h1 :
        (∏ p ∈ m.support, (p.1 i).factorial ^ m p *
            (if pick p = some i then (m p).factorial else 1)) ∣
          ∏ p ∈ m.support, (m p * p.1 i).factorial := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      rw [Nat.mul_comm (m p) (p.1 i)]
      split_ifs with hpi
      · have hpi1 : 1 ≤ p.1 i := by
          have := hpick_pos p hp
          rw [hpi] at this
          exact this
        exact factorial_pow_mul_factorial_dvd hpi1
      · rw [mul_one]; exact factorial_pow_dvd
    rw [totalMultiIndex_apply, Finsupp.sum]
    exact h1.trans (prod_factorial_dvd_sum_factorial m.support fun p ↦ m p * p.1 i)
  have hall :
      (∏ p ∈ m.support, p.2.factorial ^ m p * (if pick p = none then (m p).factorial else 1)) *
        (∏ i : Fin N, ∏ p ∈ m.support,
          (p.1 i).factorial ^ m p * (if pick p = some i then (m p).factorial else 1)) ∣
        (totalYOrder m).factorial * (totalMultiIndex m).factorial := by
    rw [MultiIndex.factorial_def]
    exact Nat.mul_dvd_mul hred (Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hcoord i)
  have hden_eq :
      combCoeffDenom m =
        (∏ p ∈ m.support, p.2.factorial ^ m p * (if pick p = none then (m p).factorial else 1)) *
          (∏ i : Fin N, ∏ p ∈ m.support,
            (p.1 i).factorial ^ m p * (if pick p = some i then (m p).factorial else 1)) := by
    rw [combCoeffDenom_def, Finsupp.prod, Finset.prod_comm]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hfac_eq : p.1.factorial ^ m p = ∏ i : Fin N, (p.1 i).factorial ^ m p := by
      rw [MultiIndex.factorial_def, Finset.prod_pow]
    have hpick_fac :
        (m p).factorial =
          (if pick p = none then (m p).factorial else 1) *
            ∏ i : Fin N, (if pick p = some i then (m p).factorial else 1) := by
      cases h : pick p with
      | none => simp
      | some j =>
        simp only [reduceCtorEq, ↓reduceIte, one_mul, Option.some.injEq]
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hij
        · intro hj; exact absurd (mem_univ j) hj
    conv_lhs => rw [hfac_eq, hpick_fac]
    ring
  rw [hden_eq]
  exact hall

/-- Natural-number combinatorial coefficient `C_α` (Definition 13) / `D_γ` (Equation 9). -/
def combCoeffNat {N : ℕ} (m : PartMult N) : ℕ :=
  ((totalYOrder m).factorial * (totalMultiIndex m).factorial) / combCoeffDenom m

/-- Unfolded definition of `combCoeffNat`. -/
theorem combCoeffNat_def {N : ℕ} (m : PartMult N) :
    combCoeffNat m =
      ((totalYOrder m).factorial * (totalMultiIndex m).factorial) / combCoeffDenom m := by rfl

/-- Real-valued combinatorial coefficient `C_α` (Definition 13). -/
noncomputable def combCoeff {N : ℕ} (m : PartMult N) : ℝ :=
  (((totalYOrder m).factorial : ℝ) * ((totalMultiIndex m).factorial : ℝ)) /
    (combCoeffDenom m : ℝ)

/-- Unfolded definition of `combCoeff`. -/
theorem combCoeff_def {N : ℕ} (m : PartMult N) :
    combCoeff m =
      (((totalYOrder m).factorial : ℝ) * ((totalMultiIndex m).factorial : ℝ)) /
        (combCoeffDenom m : ℝ) := by rfl

/-- Real-valued combinatorial coefficient `D_γ` (Equation 9), identical in formula to `C_α`. -/
noncomputable def clasCoeff {N : ℕ} (s : PartMult N) : ℝ :=
  combCoeff s

/-- `clasCoeff` agrees with `combCoeff`. -/
@[simp] theorem clasCoeff_eq_combCoeff {N : ℕ} (s : PartMult N) :
    clasCoeff s = combCoeff s := by rfl

theorem combCoeff_pos {N : ℕ} (m : PartMult N) : 0 < combCoeff m := by
  rw [combCoeff_def]
  exact div_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (MultiIndex.cast_factorial_pos _))
    (Nat.cast_pos.mpr (combCoeffDenom_pos m))

/-- Whenever `m (0, 0) = 0`, `combCoeff m` is the natural number `combCoeffNat m`. -/
theorem combCoeff_eq_natCast {N : ℕ} {m : PartMult N} (h00 : m (0, 0) = 0) :
    combCoeff m = (combCoeffNat m : ℝ) := by
  rw [combCoeff_def, combCoeffNat_def]
  have hd : (combCoeffDenom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (combCoeffDenom_ne_zero m)
  rw [div_eq_iff hd]
  exact_mod_cast (Nat.div_mul_cancel (combCoeffDenom_dvd_num h00)).symm

/-- For the singleton partition `{(I, 0)}` of multiplicity `1`, `C_α = 1`. -/
theorem combCoeff_single_pair {N : ℕ} (I : MultiIndex N) :
    combCoeff (Finsupp.single (I, 0) 1) = 1 := by
  rw [combCoeff_def]
  simp only [totalYOrder_single, totalMultiIndex_single, combCoeffDenom_single, mul_one, one_smul,
    Nat.factorial_zero, pow_one, Nat.factorial_one, one_mul, Nat.cast_one]
  exact div_self (MultiIndex.cast_factorial_ne_zero I)

/-- For the singleton element `{(e_i, 0)}` of `B_{e_i}`, `D_γ = 1`. -/
theorem combCoeff_single_one {N : ℕ} (i : Fin N) :
    combCoeff (Finsupp.single (Pi.single i 1, 0) 1) = 1 :=
  combCoeff_single_pair (Pi.single i 1)

theorem combCoeffNat_single_pair {N : ℕ} (I : MultiIndex N) :
    combCoeffNat (Finsupp.single (I, 0) 1) = 1 := by
  rw [combCoeffNat_def]
  simp [Nat.div_self (MultiIndex.factorial_pos I)]

theorem combCoeffNat_single_one {N : ℕ} (i : Fin N) :
    combCoeffNat (Finsupp.single (Pi.single i 1, 0) 1) = 1 :=
  combCoeffNat_single_pair (Pi.single i 1)

/-! ### Sigma-Type Decompositions of `A_I` and `B_I` -/

/-- Decomposition `A_I ≃ Σ h ∈ [1, |I| - 1], A_{I,h}` for `|I| ≥ 2`. -/
def aSet_equiv_sigma_ahSet {N : ℕ} (I : MultiIndex N) (hI : 2 ≤ I.degree) :
    ASet I ≃ Σ h : Finset.Icc 1 (I.degree - 1), AhSet I h.1 where
  toFun α :=
    let bounds := rmk_setpart_bounds hI α.2
    ⟨⟨totalParts α.1, Finset.mem_Icc.mpr ⟨bounds.1, bounds.2.1⟩⟩, ⟨α.1, α.2, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨h, hh⟩, ⟨m, hm, hm_eq⟩⟩
    dsimp only at hm_eq ⊢
    subst hm_eq
    rfl

/-- Decomposition `B_I ≃ Σ g ∈ [1, 2|I| - 1], B_{I,g}` for `|I| ≥ 1`. -/
def bSet_equiv_sigma_bgSet {N : ℕ} (I : MultiIndex N) (hI : 1 ≤ I.degree) :
    BSet I ≃ Σ g : Finset.Icc 1 (2 * I.degree - 1), BgSet I g.1 where
  toFun γ :=
    let bounds := isB_bounds hI γ.2
    ⟨⟨totalParts γ.1, Finset.mem_Icc.mpr bounds⟩, ⟨γ.1, γ.2, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨g, hg⟩, ⟨s, hs, hs_eq⟩⟩
    dsimp only at hs_eq ⊢
    subst hs_eq
    rfl

end

end Papers.arxiv_2212_10172
