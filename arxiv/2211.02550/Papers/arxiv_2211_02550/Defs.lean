module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

/-!
# Core Definitions for Permutations Avoiding Fixed-Lag Differences

This module defines the combinatorial objects studied by George Spahn and Doron Zeilberger in
*Counting Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be
$s$ (For any given positive integers $r$ and $s$)* (`arXiv:2211.02550`):

- The permutation counting sequences $a_{r,s}(n)$ and $b_{r,s}(n)$ avoiding directed or
  undirected differences $s$ at lag $r$ (`countAvoidDiff`, `countAvoidAbsDiff`).
- Arithmetic-progression tilings of $\{1, \dots, n\}$ with step $r$, their multivariate weight
  enumerators $f_{r,n}(x_1, x_2, \dots)$, and their partition coefficients $C^{(n,r)}_\alpha$
  (`IsStepRTiling`, `stepRTilings`, `tilingWeight`, `tilingWeightPoly`, `tilingCoeff`).
- The auxiliary permutation sets $A(n)$, $B(n)$, and $C(n)$ used in the combinatorial proofs of
  the recurrences for $a_{1,1}(n)$ and $b_{1,1}(n)$ (`avoidDiffPerms`, `avoidAbsDiffPerms`,
  `singleUpViolationPerms`, `singleAbsViolationPerms`, `lastPairAbsViolationPerms`,
  `lastPosAbsViolationPerms`).
- Matsuo's restricted-exemption permutation counts $R_{A,B}(n)$ and its undirected variant
  (`countMatsuoAllowed`, `countMatsuoAbsAllowed`).
- The open holonomicity question (Challenge 3) stated on canonical `PowerSeries.IsDFinite` /
  P-recursive sequences (`Challenge3Conjecture`).

## Source correspondence

- `main.tex:106-112`: $a_{r,s}(n)$ and $b_{r,s}(n)$ (`countAvoidDiff`, `countAvoidAbsDiff`).
- `main.tex:188-280`: step-$r$ tilings, $f_{r,n}$, and $C^{(n,r)}_\alpha$ (`IsStepRTiling`,
  `tilingWeightPoly`, `tilingCoeff`).
- `main.tex:425-449`: auxiliary sequences for Propositions 1 and 2 (`countSingleUpViolation`,
  `countSingleAbsViolation`, `countLastPairAbsViolation`, `countLastPosAbsViolation`).
- `main.tex:495-497`: Challenge 3 (`Challenge3Conjecture`).
- `main.tex:551-558`: Matsuo exemption counts $R_{A,B}(n)$ (`countMatsuoAllowed`,
  `countMatsuoAbsAllowed`, `countMatsuoAbsLiteral`).

## Formalization Notes

See `README.md#formalization-notes`. Note that `main.tex:107,111` writes $\pi_{i+r} - \pi_r$
where the surrounding prose (`main.tex:88,178,320`) unambiguously intends $\pi_{i+r} - \pi_i$.
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Permutation avoidance sets and sequences $a_{r,s}(n)$, $b_{r,s}(n)$ -/

/-- A permutation `π : Equiv.Perm (Fin n)` avoids directed lag-`r` difference `s` if
`(π (i + r) : ℤ) - (π i : ℤ) ≠ s` for all `i` with `i + r < n`. -/
def AvoidsDiff (r s n : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i + r < n),
    (π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ) ≠ (s : ℤ)

theorem avoidsDiff_def (r s n : ℕ) (π : Equiv.Perm (Fin n)) :
    AvoidsDiff r s n π =
      (∀ (i : ℕ) (hi : i + r < n),
        (π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ) ≠ (s : ℤ)) := by
  rfl

@[simp]
theorem avoidsDiff_iff {r s n : ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsDiff r s n π ↔
      ∀ (i : ℕ) (hi : i + r < n),
        (π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ) ≠ (s : ℤ) := by
  rfl

/-- Decidability of `AvoidsDiff r s n`. -/
instance instDecidablePredAvoidsDiff (r s n : ℕ) : DecidablePred (AvoidsDiff r s n) := fun π ↦
  decidable_of_iff
    (∀ i : Fin (n - r),
      (π ⟨i.1 + r, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ) ≠ (s : ℤ))
    ⟨fun h ↦ avoidsDiff_iff.mpr fun i hi ↦ h ⟨i, by omega⟩,
      fun h i ↦ avoidsDiff_iff.mp h i.1 (by omega)⟩

/-- A permutation `π : Equiv.Perm (Fin n)` avoids undirected lag-`r` difference `s` if
`|(π (i + r) : ℤ) - (π i : ℤ)| ≠ s` for all `i` with `i + r < n`. -/
def AvoidsAbsDiff (r s n : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i + r < n),
    |(π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| ≠ (s : ℤ)

theorem avoidsAbsDiff_def (r s n : ℕ) (π : Equiv.Perm (Fin n)) :
    AvoidsAbsDiff r s n π =
      (∀ (i : ℕ) (hi : i + r < n),
        |(π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| ≠ (s : ℤ)) := by
  rfl

@[simp]
theorem avoidsAbsDiff_iff {r s n : ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsAbsDiff r s n π ↔
      ∀ (i : ℕ) (hi : i + r < n),
        |(π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| ≠ (s : ℤ) := by
  rfl

/-- Decidability of `AvoidsAbsDiff r s n`. -/
instance instDecidablePredAvoidsAbsDiff (r s n : ℕ) : DecidablePred (AvoidsAbsDiff r s n) :=
  fun π ↦
    decidable_of_iff
      (∀ i : Fin (n - r),
        |(π ⟨i.1 + r, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| ≠ (s : ℤ))
      ⟨fun h ↦ avoidsAbsDiff_iff.mpr fun i hi ↦ h ⟨i, by omega⟩,
        fun h i ↦ avoidsAbsDiff_iff.mp h i.1 (by omega)⟩

/-- The finite set of permutations in `S_n` avoiding directed lag-`r` difference `s`. -/
def avoidDiffPerms (r s n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (AvoidsDiff r s n)

theorem avoidDiffPerms_def (r s n : ℕ) :
    avoidDiffPerms r s n = Finset.univ.filter (AvoidsDiff r s n) := by
  rfl

@[simp]
theorem mem_avoidDiffPerms {r s n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ avoidDiffPerms r s n ↔ AvoidsDiff r s n π := by
  simp [avoidDiffPerms]

/-- The finite set of permutations in `S_n` avoiding undirected lag-`r` difference `s`. -/
def avoidAbsDiffPerms (r s n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (AvoidsAbsDiff r s n)

theorem avoidAbsDiffPerms_def (r s n : ℕ) :
    avoidAbsDiffPerms r s n = Finset.univ.filter (AvoidsAbsDiff r s n) := by
  rfl

@[simp]
theorem mem_avoidAbsDiffPerms {r s n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ avoidAbsDiffPerms r s n ↔ AvoidsAbsDiff r s n π := by
  simp [avoidAbsDiffPerms]

/-- The sequence `a_{r,s}(n)` counting permutations `π ∈ S_n` such that `π_{i+r} - π_i ≠ s`
for all `1 ≤ i ≤ n - r`. -/
def countAvoidDiff (r s n : ℕ) : ℕ :=
  (avoidDiffPerms r s n).card

theorem countAvoidDiff_def (r s n : ℕ) :
    countAvoidDiff r s n = (avoidDiffPerms r s n).card := by
  rfl

/-- The sequence `b_{r,s}(n)` counting permutations `π ∈ S_n` such that `|π_{i+r} - π_i| ≠ s`
for all `1 ≤ i ≤ n - r`. -/
def countAvoidAbsDiff (r s n : ℕ) : ℕ :=
  (avoidAbsDiffPerms r s n).card

theorem countAvoidAbsDiff_def (r s n : ℕ) :
    countAvoidAbsDiff r s n = (avoidAbsDiffPerms r s n).card := by
  rfl

/-- When `n ≤ r`, no lag-`r` pairs exist, so every permutation avoids directed difference `s`. -/
theorem countAvoidDiff_of_le (r s n : ℕ) (h : n ≤ r) :
    countAvoidDiff r s n = n.factorial := by
  rw [countAvoidDiff_def, avoidDiffPerms_def]
  have hfilt : Finset.univ.filter (AvoidsDiff r s n) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsDiff_iff, iff_true]
    intro i hi
    omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- When `n ≤ r`, no lag-`r` pairs exist, so every permutation avoids undirected difference `s`. -/
theorem countAvoidAbsDiff_of_le (r s n : ℕ) (h : n ≤ r) :
    countAvoidAbsDiff r s n = n.factorial := by
  rw [countAvoidAbsDiff_def, avoidAbsDiffPerms_def]
  have hfilt : Finset.univ.filter (AvoidsAbsDiff r s n) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsAbsDiff_iff, iff_true]
    intro i hi
    omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Base value `a_{r,s}(0) = 1`. -/
theorem countAvoidDiff_zero (r s : ℕ) : countAvoidDiff r s 0 = 1 := by
  simpa using countAvoidDiff_of_le r s 0 (Nat.zero_le r)

/-- Base value `b_{r,s}(0) = 1`. -/
theorem countAvoidAbsDiff_zero (r s : ℕ) : countAvoidAbsDiff r s 0 = 1 := by
  simpa using countAvoidAbsDiff_of_le r s 0 (Nat.zero_le r)

/-- When `n ≤ s`, no two entries in `{0, ..., n - 1}` differ by `s`, so `a_{r,s}(n) = n!`. -/
theorem countAvoidDiff_of_le_s {r s n : ℕ} (h : n ≤ s) :
    countAvoidDiff r s n = n.factorial := by
  rw [countAvoidDiff_def, avoidDiffPerms_def]
  have hfilt : Finset.univ.filter (AvoidsDiff r s n) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsDiff_iff, iff_true]
    intro i hi
    have h1 : (π ⟨i + r, hi⟩ : ℕ) < n := (π ⟨i + r, hi⟩).isLt
    have h2 : (π ⟨i, by omega⟩ : ℕ) < n := (π ⟨i, by omega⟩).isLt
    omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- When `n ≤ s`, no two entries in `{0, ..., n - 1}` differ by `±s`, so `b_{r,s}(n) = n!`. -/
theorem countAvoidAbsDiff_of_le_s {r s n : ℕ} (h : n ≤ s) :
    countAvoidAbsDiff r s n = n.factorial := by
  rw [countAvoidAbsDiff_def, avoidAbsDiffPerms_def]
  have hfilt : Finset.univ.filter (AvoidsAbsDiff r s n) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsAbsDiff_iff, iff_true]
    intro i hi
    have h1 : (π ⟨i + r, hi⟩ : ℕ) < n := (π ⟨i + r, hi⟩).isLt
    have h2 : (π ⟨i, by omega⟩ : ℕ) < n := (π ⟨i, by omega⟩).isLt
    rcases abs_cases ((π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
      omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### Step-`r` arithmetic progression tilings and weight enumerators `f_{r,n}` -/

/-- A finite subset `I ⊆ ℕ` is a step-`r` arithmetic progression tile of length `k ≥ 1` starting
at `a ≥ 1` if `I = {a, a + r, ..., a + (k - 1) * r}`. -/
def IsStepRTile (r : ℕ) (I : Finset ℕ) : Prop :=
  ∃ a k : ℕ, 1 ≤ a ∧ 1 ≤ k ∧ I = (Finset.range k).image (fun j ↦ a + j * r)

theorem isStepRTile_def (r : ℕ) (I : Finset ℕ) :
    IsStepRTile r I =
      (∃ a k : ℕ, 1 ≤ a ∧ 1 ≤ k ∧ I = (Finset.range k).image (fun j ↦ a + j * r)) := by
  rfl

@[simp]
theorem isStepRTile_iff {r : ℕ} {I : Finset ℕ} :
    IsStepRTile r I ↔
      ∃ a k : ℕ, 1 ≤ a ∧ 1 ≤ k ∧ I = (Finset.range k).image (fun j ↦ a + j * r) := by
  rfl

/-- A partition `T` of `{1, ..., n}` is a step-`r` tiling if every part of `T` is a horizontal
shift of `{1, 1 + r, ..., 1 + (k - 1) * r}` for some `k ≥ 1`. -/
def IsStepRTiling (r n : ℕ) (T : Finpartition (Finset.Icc 1 n)) : Prop :=
  ∀ I ∈ T.parts, IsStepRTile r I

theorem isStepRTiling_def (r n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    IsStepRTiling r n T = (∀ I ∈ T.parts, IsStepRTile r I) := by
  rfl

@[simp]
theorem isStepRTiling_iff {r n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    IsStepRTiling r n T ↔ ∀ I ∈ T.parts, IsStepRTile r I := by
  rfl

/-- The finite set of all step-`r` tilings of `{1, ..., n}`. -/
noncomputable def stepRTilings (r n : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  @Finset.filter _ (IsStepRTiling r n) (Classical.decPred _) Finset.univ

theorem stepRTilings_def (r n : ℕ) :
    stepRTilings r n =
      @Finset.filter _ (IsStepRTiling r n) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_stepRTilings {r n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    T ∈ stepRTilings r n ↔ IsStepRTiling r n T := by
  simp [stepRTilings]

/-- The integer partition of `n` recording the multiset of tile sizes of a partition `T` of
`{1, ..., n}`. -/
def tilingPartition {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : Nat.Partition n where
  parts := T.parts.val.map Finset.card
  parts_pos := by
    intro i hi
    rcases Multiset.mem_map.mp hi with ⟨I, hI, rfl⟩
    exact Finset.Nonempty.card_pos (T.nonempty_of_mem_parts hI)
  parts_sum := by
    change ∑ I ∈ T.parts, (id I).card = n
    rw [← Finset.card_biUnion (fun I hI J hJ hIJ ↦ T.disjoint hI hJ hIJ)]
    have hbi : T.parts.biUnion id = Finset.Icc 1 n := T.biUnion_parts
    simpa using congrArg Finset.card hbi

@[simp]
theorem tilingPartition_parts {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    (tilingPartition T).parts = T.parts.val.map Finset.card := by
  rfl

/-- The monomial weight `∏_{I ∈ T} x_{|I|}` of a tiling `T` in `MvPolynomial ℕ ℤ`. -/
noncomputable def tilingWeight {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : MvPolynomial ℕ ℤ :=
  ∏ I ∈ T.parts, MvPolynomial.X I.card

theorem tilingWeight_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    tilingWeight T = ∏ I ∈ T.parts, MvPolynomial.X I.card := by
  rfl

/-- The tiling weight-enumerator polynomial `f_{r,n}(x_1, x_2, ...) = ∑_T weight(T)`. -/
noncomputable def tilingWeightPoly (r n : ℕ) : MvPolynomial ℕ ℤ :=
  ∑ T ∈ stepRTilings r n, tilingWeight T

theorem tilingWeightPoly_def (r n : ℕ) :
    tilingWeightPoly r n = ∑ T ∈ stepRTilings r n, tilingWeight T := by
  rfl

/-- The number `C^{(n,r)}_α` of step-`r` tilings of `{1, ..., n}` whose multiset of tile sizes
equals the integer partition `α : Nat.Partition n`. -/
noncomputable def tilingCoeff (r n : ℕ) (α : Nat.Partition n) : ℕ :=
  ((stepRTilings r n).filter (fun T ↦ tilingPartition T = α)).card

theorem tilingCoeff_def (r n : ℕ) (α : Nat.Partition n) :
    tilingCoeff r n α = ((stepRTilings r n).filter (fun T ↦ tilingPartition T = α)).card := by
  rfl

/-- The frequency exponent vector `partitionFreq α : ℕ →₀ ℕ` of an integer partition
`α : Nat.Partition n`, sending part size `k` to its multiplicity `a_k = α.parts.count k`. -/
def partitionFreq {n : ℕ} (α : Nat.Partition n) : ℕ →₀ ℕ where
  support := α.parts.toFinset
  toFun k := α.parts.count k
  mem_support_toFun k := by
    simp only [Multiset.mem_toFinset, ne_eq, Multiset.count_eq_zero, not_not]

@[simp]
theorem partitionFreq_apply {n : ℕ} (α : Nat.Partition n) (k : ℕ) :
    partitionFreq α k = α.parts.count k := by
  rfl

theorem partitionFreq_injective (n : ℕ) :
    Function.Injective (partitionFreq (n := n)) := by
  intro α β h
  ext k
  have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f k) h
  simpa only [partitionFreq_apply] using hk

/-- The monomial `∏_k x_k^{a_k}` associated to an integer partition `α` (`a_k = α.parts.count k`).
-/
noncomputable def partitionMonomial {n : ℕ} (α : Nat.Partition n) : MvPolynomial ℕ ℤ :=
  MvPolynomial.monomial (partitionFreq α) 1

theorem partitionMonomial_def {n : ℕ} (α : Nat.Partition n) :
    partitionMonomial α = MvPolynomial.monomial (partitionFreq α) 1 := by
  rfl

/-- The monomial weight of any partition `T` of `{1, ..., n}` equals the partition monomial
corresponding to its multiset of part sizes. -/
theorem tilingWeight_eq_partitionMonomial {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    tilingWeight T = partitionMonomial (tilingPartition T) := by
  rw [tilingWeight_def, partitionMonomial_def]
  have h1 : ∀ I ∈ T.parts, (MvPolynomial.X I.card : MvPolynomial ℕ ℤ) =
      MvPolynomial.monomial (Finsupp.single I.card 1) 1 := fun I _ ↦ by
    have := MvPolynomial.X_pow_eq_monomial (R := ℤ) (n := I.card) (e := 1)
    simpa only [pow_one] using this
  rw [Finset.prod_congr rfl h1, ← MvPolynomial.monomial_sum_one]
  refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : ℤ)) ?_
  ext k
  have hsum : ∀ s : Finset (Finset ℕ),
      (∑ i ∈ s, Finsupp.single i.card 1) k = ∑ i ∈ s, Finsupp.single i.card 1 k := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum, partitionFreq_apply, tilingPartition_parts]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  simp only [Finset.card_def]
  congr 1
  exact Multiset.filter_congr fun I _ ↦ by simp [eq_comm]

/-- Expansion of `f_{r,n}` in the partition-monomial basis:
`f_{r,n}(x_1, ..., x_n) = ∑_α C^{(n,r)}_α ∏_k x_k^{a_k}`. -/
theorem tilingWeightPoly_eq_sum_partitions (r n : ℕ) :
    tilingWeightPoly r n =
      ∑ α : Nat.Partition n, (tilingCoeff r n α : ℤ) • partitionMonomial α := by
  rw [tilingWeightPoly_def]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := stepRTilings r n)
    (t := (Finset.univ : Finset (Nat.Partition n))) (g := tilingPartition)
    (fun _ _ ↦ Finset.mem_univ _) (fun T ↦ tilingWeight T)
  rw [← hfib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcongr : ∀ T ∈ (stepRTilings r n).filter (fun T ↦ tilingPartition T = α),
      tilingWeight T = partitionMonomial α := fun T hT ↦ by
    rw [tilingWeight_eq_partitionMonomial, (Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← tilingCoeff_def, natCast_zsmul]

/-- The coefficient of the monomial `∏_k x_k^{a_k}` in `f_{r,n}` equals `C^{(n,r)}_α`. -/
theorem coeff_tilingWeightPoly (r n : ℕ) (α : Nat.Partition n) :
    (tilingWeightPoly r n).coeff (partitionFreq α) = (tilingCoeff r n α : ℤ) := by
  rw [tilingWeightPoly_eq_sum_partitions]
  change (MvPolynomial.coeffAddMonoidHom (partitionFreq α))
    (∑ β : Nat.Partition n, (tilingCoeff r n β : ℤ) • partitionMonomial β) = _
  rw [map_sum, Finset.sum_eq_single α]
  · simp [partitionMonomial_def, MvPolynomial.coeffAddMonoidHom, MvPolynomial.smul_monomial]
  · intro β _ hβα
    have hne : partitionFreq β ≠ partitionFreq α :=
      fun h ↦ hβα (partitionFreq_injective n h)
    simp [partitionMonomial_def, MvPolynomial.coeffAddMonoidHom, MvPolynomial.smul_monomial,
      MvPolynomial.coeff_monomial, hne]
  · intro h
    exact (h (Finset.mem_univ α)).elim

/-! ### Auxiliary violation sets and counts for Propositions 1 and 2 -/

/-- The set of up-violation positions `{i < n - 1 | π(i + 1) - π(i) = 1}` of `π ∈ S_n`. -/
def upViolations {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i ↦ (π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ) = 1

theorem upViolations_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    upViolations π =
      Finset.univ.filter fun i : Fin (n - 1) ↦
        (π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ) = 1 := by
  rfl

@[simp]
theorem mem_upViolations {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)} :
    i ∈ upViolations π ↔ (π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ) = 1 := by
  simp [upViolations]

/-- The set of undirected-violation positions `{i < n - 1 | |π(i + 1) - π(i)| = 1}` of `π ∈ S_n`. -/
def absViolations {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i ↦ |(π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = 1

theorem absViolations_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    absViolations π =
      Finset.univ.filter fun i : Fin (n - 1) ↦
        |(π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = 1 := by
  rfl

@[simp]
theorem mem_absViolations {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin (n - 1)} :
    i ∈ absViolations π ↔ |(π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = 1 := by
  simp [absViolations]

/-- A permutation avoids directed step-1 difference 1 iff it has no up-violations. -/
theorem avoidsDiff_one_one_iff_upViolations_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsDiff 1 1 n π ↔ upViolations π = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    exact avoidsDiff_iff.mp h i.1 (by omega) (mem_upViolations.mp hi)
  · intro h
    refine avoidsDiff_iff.mpr fun i hi heq ↦ ?_
    exact h ⟨i, by omega⟩ (mem_upViolations.mpr heq)

/-- A permutation avoids undirected step-1 difference 1 iff it has no undirected violations. -/
theorem avoidsAbsDiff_one_one_iff_absViolations_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsAbsDiff 1 1 n π ↔ absViolations π = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    exact avoidsAbsDiff_iff.mp h i.1 (by omega) (mem_absViolations.mp hi)
  · intro h
    refine avoidsAbsDiff_iff.mpr fun i hi heq ↦ ?_
    exact h ⟨i, by omega⟩ (mem_absViolations.mpr heq)

/-- Permutations in `S_n` with exactly one up-violation `π_{i+1} - π_i = 1`. -/
def singleUpViolationPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ (upViolations π).card = 1

theorem singleUpViolationPerms_def (n : ℕ) :
    singleUpViolationPerms n = Finset.univ.filter fun π ↦ (upViolations π).card = 1 := by
  rfl

@[simp]
theorem mem_singleUpViolationPerms {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ singleUpViolationPerms n ↔ (upViolations π).card = 1 := by
  simp [singleUpViolationPerms]

/-- Auxiliary sequence `b(n)` in Proposition 1: permutations with a single up-violation. -/
def countSingleUpViolation (n : ℕ) : ℕ :=
  (singleUpViolationPerms n).card

theorem countSingleUpViolation_def (n : ℕ) :
    countSingleUpViolation n = (singleUpViolationPerms n).card := by
  rfl

/-- Auxiliary set `B(n)` in Proposition 2: permutations in `S_n` with exactly one
up- or down-violation `|π_{i+1} - π_i| = 1`. -/
def singleAbsViolationPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ (absViolations π).card = 1

theorem singleAbsViolationPerms_def (n : ℕ) :
    singleAbsViolationPerms n = Finset.univ.filter fun π ↦ (absViolations π).card = 1 := by
  rfl

@[simp]
theorem mem_singleAbsViolationPerms {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ singleAbsViolationPerms n ↔ (absViolations π).card = 1 := by
  simp [singleAbsViolationPerms]

/-- Auxiliary sequence `b(n) = #B(n)` in Proposition 2. -/
def countSingleAbsViolation (n : ℕ) : ℕ :=
  (singleAbsViolationPerms n).card

theorem countSingleAbsViolation_def (n : ℕ) :
    countSingleAbsViolation n = (singleAbsViolationPerms n).card := by
  rfl

/-- Auxiliary set `C(n)` in the proof of Proposition 2 (value-pair interpretation): permutations
in `S_n` with a single undirected violation, specifically between the two largest values
`n - 2` and `n - 1` (i.e. `n - 1` and `n` in 1-based indexing). -/
def lastPairAbsViolationPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦
    (absViolations π).card = 1 ∧
      ∃ i ∈ absViolations π,
        (π ⟨i.1, by omega⟩ : ℕ) + (π ⟨i.1 + 1, by omega⟩ : ℕ) = 2 * n - 3

theorem lastPairAbsViolationPerms_def (n : ℕ) :
    lastPairAbsViolationPerms n =
      Finset.univ.filter fun π ↦
        (absViolations π).card = 1 ∧
          ∃ i ∈ absViolations π,
            (π ⟨i.1, by omega⟩ : ℕ) + (π ⟨i.1 + 1, by omega⟩ : ℕ) = 2 * n - 3 := by
  rfl

@[simp]
theorem mem_lastPairAbsViolationPerms {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ lastPairAbsViolationPerms n ↔
      (absViolations π).card = 1 ∧
        ∃ i ∈ absViolations π,
          (π ⟨i.1, by omega⟩ : ℕ) + (π ⟨i.1 + 1, by omega⟩ : ℕ) = 2 * n - 3 := by
  simp [lastPairAbsViolationPerms]

/-- Auxiliary sequence `c(n) = #C(n)` in Proposition 2 (value-pair version). -/
def countLastPairAbsViolation (n : ℕ) : ℕ :=
  (lastPairAbsViolationPerms n).card

theorem countLastPairAbsViolation_def (n : ℕ) :
    countLastPairAbsViolation n = (lastPairAbsViolationPerms n).card := by
  rfl

/-- Literal position-`n-1` reading of `C(n)`: permutations in `S_n` whose unique undirected
violation occurs at the final adjacent position `(n - 2, n - 1)`. -/
def lastPosAbsViolationPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦
    ∃ h : 2 ≤ n, absViolations π = {⟨n - 2, by omega⟩}

theorem lastPosAbsViolationPerms_def (n : ℕ) :
    lastPosAbsViolationPerms n =
      Finset.univ.filter fun π ↦
        ∃ h : 2 ≤ n, absViolations π = {⟨n - 2, by omega⟩} := by
  rfl

@[simp]
theorem mem_lastPosAbsViolationPerms {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ lastPosAbsViolationPerms n ↔
      ∃ h : 2 ≤ n, absViolations π = {⟨n - 2, by omega⟩} := by
  simp [lastPosAbsViolationPerms]

/-- Cardinality of `lastPosAbsViolationPerms n`. Under `π ↦ π⁻¹`, this equals
`countLastPairAbsViolation n` for all `n`. -/
def countLastPosAbsViolation (n : ℕ) : ℕ :=
  (lastPosAbsViolationPerms n).card

theorem countLastPosAbsViolation_def (n : ℕ) :
    countLastPosAbsViolation n = (lastPosAbsViolationPerms n).card := by
  rfl

/-! ### Matsuo exemption sequences `R_{A,B}(n)` -/

/-- A permutation `π ∈ S_n` satisfies the directed Matsuo exemption condition for 1-based sets
`A, B ⊆ ℕ` if `π(i + 1) - π(i) = 1` implies `(i + 1) ∈ A ∨ (π(i) + 1) ∈ B`. -/
def AvoidsMatsuoDiff (n : ℕ) (A B : Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    (π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ) = 1 →
      (i + 1) ∈ A ∨ ((π ⟨i, by omega⟩ : ℕ) + 1) ∈ B

theorem avoidsMatsuoDiff_def (n : ℕ) (A B : Finset ℕ) (π : Equiv.Perm (Fin n)) :
    AvoidsMatsuoDiff n A B π =
      (∀ (i : ℕ) (hi : i + 1 < n),
        (π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ) = 1 →
          (i + 1) ∈ A ∨ ((π ⟨i, by omega⟩ : ℕ) + 1) ∈ B) := by
  rfl

@[simp]
theorem avoidsMatsuoDiff_iff {n : ℕ} {A B : Finset ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsMatsuoDiff n A B π ↔
      ∀ (i : ℕ) (hi : i + 1 < n),
        (π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ) = 1 →
          (i + 1) ∈ A ∨ ((π ⟨i, by omega⟩ : ℕ) + 1) ∈ B := by
  rfl

/-- Decidability of `AvoidsMatsuoDiff n A B`. -/
instance instDecidablePredAvoidsMatsuoDiff (n : ℕ) (A B : Finset ℕ) :
    DecidablePred (AvoidsMatsuoDiff n A B) := fun π ↦
  decidable_of_iff
    (∀ i : Fin (n - 1),
      (π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ) = 1 →
        (i.1 + 1) ∈ A ∨ ((π ⟨i.1, by omega⟩ : ℕ) + 1) ∈ B)
    ⟨fun h ↦ avoidsMatsuoDiff_iff.mpr fun i hi ↦ h ⟨i, by omega⟩,
      fun h i ↦ avoidsMatsuoDiff_iff.mp h i.1 (by omega)⟩

/-- Matsuo's directed sequence `R_{A,B}(n)`. -/
def countMatsuoAllowed (n : ℕ) (A B : Finset ℕ) : ℕ :=
  (Finset.univ.filter (AvoidsMatsuoDiff n A B)).card

theorem countMatsuoAllowed_def (n : ℕ) (A B : Finset ℕ) :
    countMatsuoAllowed n A B = (Finset.univ.filter (AvoidsMatsuoDiff n A B)).card := by
  rfl

/-- The undirected Matsuo exemption condition matching `|π_{i+r} - π_i| ≠ s`:
`|σ(i + 1) - σ(i)| = 1` implies `(i + 1) ∈ A` or `min(σ(i), σ(i + 1)) + 1 ∈ B`. -/
def AvoidsMatsuoAbsDiff (n : ℕ) (A B : Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    |(π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = 1 →
      (i + 1) ∈ A ∨ (min (π ⟨i, by omega⟩ : ℕ) (π ⟨i + 1, hi⟩ : ℕ) + 1) ∈ B

theorem avoidsMatsuoAbsDiff_def (n : ℕ) (A B : Finset ℕ) (π : Equiv.Perm (Fin n)) :
    AvoidsMatsuoAbsDiff n A B π =
      (∀ (i : ℕ) (hi : i + 1 < n),
        |(π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = 1 →
          (i + 1) ∈ A ∨ (min (π ⟨i, by omega⟩ : ℕ) (π ⟨i + 1, hi⟩ : ℕ) + 1) ∈ B) := by
  rfl

@[simp]
theorem avoidsMatsuoAbsDiff_iff {n : ℕ} {A B : Finset ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsMatsuoAbsDiff n A B π ↔
      ∀ (i : ℕ) (hi : i + 1 < n),
        |(π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = 1 →
          (i + 1) ∈ A ∨ (min (π ⟨i, by omega⟩ : ℕ) (π ⟨i + 1, hi⟩ : ℕ) + 1) ∈ B := by
  rfl

/-- Decidability of `AvoidsMatsuoAbsDiff n A B`. -/
instance instDecidablePredAvoidsMatsuoAbsDiff (n : ℕ) (A B : Finset ℕ) :
    DecidablePred (AvoidsMatsuoAbsDiff n A B) := fun π ↦
  decidable_of_iff
    (∀ i : Fin (n - 1),
      |(π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = 1 →
        (i.1 + 1) ∈ A ∨ (min (π ⟨i.1, by omega⟩ : ℕ) (π ⟨i.1 + 1, by omega⟩ : ℕ) + 1) ∈ B)
    ⟨fun h ↦ avoidsMatsuoAbsDiff_iff.mpr fun i hi ↦ h ⟨i, by omega⟩,
      fun h i ↦ avoidsMatsuoAbsDiff_iff.mp h i.1 (by omega)⟩

/-- Cardinality of permutations satisfying the undirected Matsuo exemption condition. -/
def countMatsuoAbsAllowed (n : ℕ) (A B : Finset ℕ) : ℕ :=
  (Finset.univ.filter (AvoidsMatsuoAbsDiff n A B)).card

theorem countMatsuoAbsAllowed_def (n : ℕ) (A B : Finset ℕ) :
    countMatsuoAbsAllowed n A B = (Finset.univ.filter (AvoidsMatsuoAbsDiff n A B)).card := by
  rfl

/-- The literal condition printed in the Postscript (`main.tex:557`):
`|π(i + 1) - π(i)| = 1` allowed whenever `(i + 1) ∈ A` or `π(i) + 1 ∈ B`. -/
def AvoidsMatsuoAbsLiteral (n : ℕ) (A B : Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    |(π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = 1 →
      (i + 1) ∈ A ∨ ((π ⟨i, by omega⟩ : ℕ) + 1) ∈ B

theorem avoidsMatsuoAbsLiteral_def (n : ℕ) (A B : Finset ℕ) (π : Equiv.Perm (Fin n)) :
    AvoidsMatsuoAbsLiteral n A B π =
      (∀ (i : ℕ) (hi : i + 1 < n),
        |(π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = 1 →
          (i + 1) ∈ A ∨ ((π ⟨i, by omega⟩ : ℕ) + 1) ∈ B) := by
  rfl

@[simp]
theorem avoidsMatsuoAbsLiteral_iff {n : ℕ} {A B : Finset ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsMatsuoAbsLiteral n A B π ↔
      ∀ (i : ℕ) (hi : i + 1 < n),
        |(π ⟨i + 1, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = 1 →
          (i + 1) ∈ A ∨ ((π ⟨i, by omega⟩ : ℕ) + 1) ∈ B := by
  rfl

/-- Decidability of `AvoidsMatsuoAbsLiteral n A B`. -/
instance instDecidablePredAvoidsMatsuoAbsLiteral (n : ℕ) (A B : Finset ℕ) :
    DecidablePred (AvoidsMatsuoAbsLiteral n A B) := fun π ↦
  decidable_of_iff
    (∀ i : Fin (n - 1),
      |(π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = 1 →
        (i.1 + 1) ∈ A ∨ ((π ⟨i.1, by omega⟩ : ℕ) + 1) ∈ B)
    ⟨fun h ↦ avoidsMatsuoAbsLiteral_iff.mpr fun i hi ↦ h ⟨i, by omega⟩,
      fun h i ↦ avoidsMatsuoAbsLiteral_iff.mp h i.1 (by omega)⟩

/-- Cardinality of permutations satisfying the literal undirected condition from `main.tex:557`. -/
def countMatsuoAbsLiteral (n : ℕ) (A B : Finset ℕ) : ℕ :=
  (Finset.univ.filter (AvoidsMatsuoAbsLiteral n A B)).card

theorem countMatsuoAbsLiteral_def (n : ℕ) (A B : Finset ℕ) :
    countMatsuoAbsLiteral n A B = (Finset.univ.filter (AvoidsMatsuoAbsLiteral n A B)).card := by
  rfl

/-! ### P-recursiveness and Open Challenge 3 -/

/-- A sequence `u : ℕ → ℕ` is P-recursive (holonomic) over `ℚ` if its ordinary generating
series `∑_{n ≥ 0} (u n : ℚ) X^n` is D-finite over `ℚ`, equivalently satisfies a nontrivial
homogeneous linear recurrence with polynomial coefficients (`PowerSeries.isDFinite_iff_pRecursive`).
-/
def IsPRecursiveNat (u : ℕ → ℕ) : Prop :=
  PowerSeries.IsDFinite ℚ (PowerSeries.mk fun n ↦ (u n : ℚ))

theorem isPRecursiveNat_def (u : ℕ → ℕ) :
    IsPRecursiveNat u = PowerSeries.IsDFinite ℚ (PowerSeries.mk fun n ↦ (u n : ℚ)) := by
  rfl

/-- Characterization of `IsPRecursiveNat` as a nontrivial homogeneous linear recurrence with
polynomial coefficients over `ℚ`. -/
theorem isPRecursiveNat_iff (u : ℕ → ℕ) :
    IsPRecursiveNat u ↔
      ∃ (d : ℕ) (q : Fin (d + 1) → Polynomial ℚ),
        q (Fin.last d) ≠ 0 ∧
          ∀ n : ℕ, ∑ i : Fin (d + 1), (q i).eval (n : ℚ) * (u (n + i.1) : ℚ) = 0 := by
  rw [isPRecursiveNat_def, PowerSeries.isDFinite_iff_pRecursive]
  simp [PowerSeries.coeff_mk]

/-- Open Challenge 3 (`main.tex:495-497`): for all `r > 1` and `s > 1`, both `a_{r,s}(n)` and
`b_{r,s}(n)` are P-recursive (holonomic). -/
def Challenge3Conjecture : Prop :=
  ∀ r s : ℕ, 1 < r → 1 < s →
    IsPRecursiveNat (countAvoidDiff r s) ∧ IsPRecursiveNat (countAvoidAbsDiff r s)

theorem challenge3Conjecture_def :
    Challenge3Conjecture =
      (∀ r s : ℕ, 1 < r → 1 < s →
        IsPRecursiveNat (countAvoidDiff r s) ∧ IsPRecursiveNat (countAvoidAbsDiff r s)) := by
  rfl

end Papers.arxiv_2211_02550
