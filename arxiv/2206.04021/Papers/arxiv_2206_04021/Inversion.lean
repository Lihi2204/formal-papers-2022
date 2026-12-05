module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04021.Sigmas

/-!
# Fixed-Point Counting, Finite/Infinite Decomposition, and Möbius Inversion

This module formalizes Section 2 (together with the finite-set folklore result from Sections 1–2)
of Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*
(`arXiv:2206.04021`, `main.tex`), built over
`Papers.arxiv_2206_04021.Sigmas` and `PaperLib.GroupTheory.Perm.CycleCount`:

1. **Disjoint-union and partition addition formulas**:
   `Papers.arxiv_2206_04021.disjointUnion_fixedPointEncard` and
   `Papers.arxiv_2206_04021.partition_fixedPointEncard_eq_tsum` express the fixed-point counting
   function $F_X(\sigma^k)$ of a permutation glued from or invariant under a pairwise disjoint
   family of subsets as the extended-natural sum $\sum_{i \in I} F_{X_i}(\sigma_i^k)$.
2. **Partition into finite and infinite parts**:
   `Papers.arxiv_2206_04021.partition_finitePart_infinitePart` and
   `Papers.arxiv_2206_04021.cycleEncard_finitePart_eq` decompose any permutation $\sigma$ into
   its finite part $\hat\sigma_0$ on $\hat X_0(\sigma)$ and its infinite part $\hat\sigma_\infty$
   on $\hat X_\infty(\sigma)$, showing that $F_X(\sigma^k) = F_{\hat X_0}(\hat\sigma_0^k)$ while
   $F_{\hat X_\infty}(\hat\sigma_\infty^k) = 0$.
3. **Fixed-point divisor sum, Möbius inversion, and conjugacy**:
   `Papers.arxiv_2206_04021.fixedPointEncard_eq_sum_divisors_general`,
   `Papers.arxiv_2206_04021.int_mul_cycleNatCount_eq_sum_moebius`,
   `Papers.arxiv_2206_04021.cycleNatCount_eq_rat_sum_moebius`,
   `Papers.arxiv_2206_04021.moebiusCycleSum_fixedPointNatCount_eq`,
   `Papers.arxiv_2206_04021.moebiusCycleSum_fixedPointNatCount_nonneg`,
   `Papers.arxiv_2206_04021.dvd_toNat_moebiusCycleSum_fixedPointNatCount`,
   `Papers.arxiv_2206_04021.cycleNatCount_eq_toNat_div`,
   `Papers.arxiv_2206_04021.isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult`,
   `Papers.arxiv_2206_04021.isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult_left`,
   `Papers.arxiv_2206_04021.finite_isConj_iff_fixedPointEncard_eq`, and the $\sigma_0$
   divisor-sum identity `Papers.arxiv_2206_04021.moebiusCycleSum_divisorSum_eq`.
4. **Characterization of realizable arithmetic functions**:
   `Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization`,
   `Papers.arxiv_2206_04021.arithFunction_fixedPoint_fin_or_pnat_iff`, and the zero-function
   sharpness witness `Papers.arxiv_2206_04021.not_realizable_zero_arithFunction`.

## Main declarations

- `Papers.arxiv_2206_04021.disjointUnion_fixedPointEncard`,
  `Papers.arxiv_2206_04021.partition_fixedPointEncard_eq_tsum`
- `Papers.arxiv_2206_04021.partition_finitePart_infinitePart`,
  `Papers.arxiv_2206_04021.cycleEncard_finitePart_eq`
- `Papers.arxiv_2206_04021.fixedPointEncard_eq_sum_divisors_general`,
  `Papers.arxiv_2206_04021.int_mul_cycleNatCount_eq_sum_moebius`,
  `Papers.arxiv_2206_04021.cycleNatCount_eq_rat_sum_moebius`,
  `Papers.arxiv_2206_04021.moebiusCycleSum_fixedPointNatCount_eq`,
  `Papers.arxiv_2206_04021.moebiusCycleSum_fixedPointNatCount_nonneg`,
  `Papers.arxiv_2206_04021.dvd_toNat_moebiusCycleSum_fixedPointNatCount`,
  `Papers.arxiv_2206_04021.cycleNatCount_eq_toNat_div`,
  `Papers.arxiv_2206_04021.isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult`,
  `Papers.arxiv_2206_04021.isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult_left`,
  `Papers.arxiv_2206_04021.finite_isConj_iff_fixedPointEncard_eq`,
  `Papers.arxiv_2206_04021.moebiusCycleSum_divisorSum_eq`
- `Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization`,
  `Papers.arxiv_2206_04021.arithFunction_fixedPoint_fin_or_pnat_iff`,
  `Papers.arxiv_2206_04021.not_realizable_zero_arithFunction`

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 416–418`) & Section 2 (`lines 614–616`), finite-set conjugacy folklore:
    `Papers.arxiv_2206_04021.finite_isConj_iff_fixedPointEncard_eq`.
  - Section 2 (`\label{FixedPoint:lemma:disjointX}`, `lines 438–449`):
    `Papers.arxiv_2206_04021.disjointUnion_fixedPointEncard`,
    `Papers.arxiv_2206_04021.partition_fixedPointEncard_eq_tsum`.
  - Section 2 (`\label{FixedPoint:theorem:PartitionFinite}`, `lines 474–494`):
    `Papers.arxiv_2206_04021.partition_finitePart_infinitePart`,
    `Papers.arxiv_2206_04021.cycleEncard_finitePart_eq`.
  - Section 2 (`\label{FixedPoint:theorem:InversionFormula}`, `lines 560–575`):
    `Papers.arxiv_2206_04021.fixedPointEncard_eq_sum_divisors_general`,
    `Papers.arxiv_2206_04021.int_mul_cycleNatCount_eq_sum_moebius`,
    `Papers.arxiv_2206_04021.cycleNatCount_eq_rat_sum_moebius`,
    `Papers.arxiv_2206_04021.moebiusCycleSum_fixedPointNatCount_eq`,
    `Papers.arxiv_2206_04021.moebiusCycleSum_fixedPointNatCount_nonneg`,
    `Papers.arxiv_2206_04021.dvd_toNat_moebiusCycleSum_fixedPointNatCount`,
    `Papers.arxiv_2206_04021.cycleNatCount_eq_toNat_div`,
    `Papers.arxiv_2206_04021.isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult`,
    `Papers.arxiv_2206_04021.isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult_left`.
  - Section 2 (`lines 599–612`), sum-of-divisors Möbius example for $\sigma_0$:
    `Papers.arxiv_2206_04021.moebiusCycleSum_divisorSum_eq`.
  - Section 2 (`lines 622–634`), arithmetic function characterization:
    `Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization`,
    `Papers.arxiv_2206_04021.arithFunction_fixedPoint_fin_or_pnat_iff`,
    `Papers.arxiv_2206_04021.not_realizable_zero_arithFunction`.

## Formalization Notes

- In `main.tex` (Section 2, `lines 622–634`), the characterization
  theorem omits the nonvanishing condition $\exists k_0 \in \mathbb{N}_+, f(k_0) > 0$ required by
  the standing nonempty-carrier convention (`line 203`). The zero function $f \equiv 0$ satisfies
  both Möbius inequalities and congruences yet cannot be realized by a finite-type permutation on
  any nonempty set
  (`Papers.arxiv_2206_04021.not_realizable_zero_arithFunction`);
  `Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization` and
  `Papers.arxiv_2206_04021.arithFunction_fixedPoint_fin_or_pnat_iff` include
  $\exists k_0, 0 < f(k_0)$.
- In `main.tex` (Section 2, `lines 605–606`), the divisor-sum
  example for $\sigma_0$ writes $F_X(\sigma^\ell) = \sum_{k=1, k\mid\ell}^\ell k C_\sigma(k) =
  \sum_{k=1, k\mid\ell}^\ell k = s(k)$, omitting the subscript $0$ on $\sigma_0$ and writing $s(k)$
  with the dummy index $k$ in place of $s(\ell)$.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section DisjointUnionAndPartition

/-- Fixed-point addition formula on a pairwise disjoint union of subsets:
`(iUnionPerm hDisj σ).fixedPointEncard k = ∑' i, (σ i).fixedPointEncard k` for every `k : ℕ+`. -/
theorem disjointUnion_fixedPointEncard {ι α : Type*} {X : ι → Set α}
    (hDisj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (σ : ∀ i, Perm (X i)) (k : ℕ+) :
    (iUnionPerm hDisj σ).fixedPointEncard k = ∑' i, (σ i).fixedPointEncard k :=
  fixedPointEncard_iUnionPerm hDisj σ k

/-- Partition addition formula for fixed-point counts: if `(X i)_{i : ι}` is a pairwise disjoint
family of `σ`-invariant subsets covering `α`, then for every `k : ℕ+`,
`σ.fixedPointEncard k` equals the sum of fixed-point counts of the restrictions of `σ` to `X i`. -/
theorem partition_fixedPointEncard_eq_tsum {ι α : Type*} (σ : Perm α)
    {X : ι → Set α}
    (hDisj : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (hcov : (⋃ i, X i) = Set.univ)
    (hinv : ∀ i x, x ∈ X i → σ x ∈ X i) (k : ℕ+) :
    σ.fixedPointEncard k =
      ∑' i, (σ.subtypePerm (p := (· ∈ X i)) fun x ↦
        ⟨fun hσx ↦ by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
          rcases eq_or_ne j i with rfl | hne
          · exact hj
          · exact False.elim (Set.disjoint_left.mp (hDisj hne) (hinv j x hj) hσx),
         hinv i x⟩).fixedPointEncard k := by
  let hiff : ∀ i x, σ x ∈ X i ↔ x ∈ X i := fun i x ↦
    ⟨fun hσx ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
      rcases eq_or_ne j i with rfl | hne
      · exact hj
      · exact False.elim (Set.disjoint_left.mp (hDisj hne) (hinv j x hj) hσx),
     hinv i x⟩
  let σi : ∀ i, Perm (X i) := fun i ↦ σ.subtypePerm (hiff i)
  let e : ↥(⋃ i, X i) ≃ α :=
    ⟨Subtype.val, fun x ↦ ⟨x, hcov ▸ Set.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hconj : e.permCongr (iUnionPerm hDisj σi) = σ := by
    ext x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    have he_symm : e.symm x = ⟨x, hcov ▸ Set.mem_univ x⟩ := rfl
    rw [Equiv.permCongr_apply, he_symm]
    change ((iUnionPerm hDisj σi ⟨x, _⟩ : ↥(⋃ j, X j)) : α) = σ x
    rw [iUnionPerm_apply_of_mem hDisj σi hi]
    rfl
  calc
    σ.fixedPointEncard k = (e.permCongr (iUnionPerm hDisj σi)).fixedPointEncard k := by
      rw [hconj]
    _ = (iUnionPerm hDisj σi).fixedPointEncard k := fixedPointEncard_permCongr e _ k
    _ = ∑' i, (σi i).fixedPointEncard k := disjointUnion_fixedPointEncard hDisj σi k

end DisjointUnionAndPartition

section FiniteInfinitePartition

/-- Decomposition of a permutation `σ : Perm α` into its finite part `σ.finitePart` and infinite
part `σ.infinitePart`: `σ.finitePartSet` and `σ.infinitePartSet` partition `α`,
`σ.fixedPointEncard k = σ.finitePart.fixedPointEncard k`, and
`σ.infinitePart.fixedPointEncard k = 0` for all `k : ℕ+`. -/
theorem partition_finitePart_infinitePart {α : Type*} (σ : Perm α) :
    Disjoint σ.finitePartSet σ.infinitePartSet ∧
      σ.finitePartSet ∪ σ.infinitePartSet = Set.univ ∧
      ∀ k : ℕ+,
        σ.fixedPointEncard k = σ.finitePart.fixedPointEncard k ∧
          σ.infinitePart.fixedPointEncard k = 0 :=
  ⟨disjoint_finitePartSet_infinitePartSet σ, union_finitePartSet_infinitePartSet σ,
    fun k ↦ ⟨fixedPointEncard_eq_finitePart σ k, fixedPointEncard_infinitePart_eq_zero σ k⟩⟩

/-- Cycle-count agreement between `σ.finitePart` and `σ`: `σ.finitePart` preserves every finite
cycle multiplicity `some ℓ` and has zero infinite cycles (`none`). -/
theorem cycleEncard_finitePart_eq {α : Type*} (σ : Perm α) :
    (∀ ℓ : ℕ+, σ.finitePart.cycleEncard (some ℓ) = σ.cycleEncard (some ℓ)) ∧
      σ.finitePart.cycleEncard none = 0 :=
  ⟨cycleEncard_finitePart_some σ, cycleEncard_finitePart_none σ⟩

end FiniteInfinitePartition

section InversionAndConjugacy

/-- Fixed-point divisor sum formula: for every `σ : Perm α` (generalizing the finite-type
assumption) and every `ℓ : ℕ+`, `σ.fixedPointEncard ℓ = ∑ k ∣ ℓ, k * σ.cycleEncard (some k)`
in `ℕ∞`. -/
theorem fixedPointEncard_eq_sum_divisors_general {α : Type*} (σ : Perm α) (ℓ : ℕ+) :
    σ.fixedPointEncard ℓ =
      ∑ k ∈ (ℓ : ℕ).divisors,
        if hk : 0 < k then (k : ℕ∞) * σ.cycleEncard (some ⟨k, hk⟩) else 0 :=
  fixedPointEncard_eq_sum_divisors σ ℓ

/-- Integer Möbius inversion formula for `σ.cycleNatCount` under finite multiplicity:
`(ℓ : ℤ) * σ.cycleNatCount ℓ = ∑ k ∣ ℓ, μ(ℓ / k) * σ.fixedPointNatCount k`. -/
theorem int_mul_cycleNatCount_eq_sum_moebius {α : Type*} {σ : Perm α}
    (hm : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    (ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ) =
      ∑ k ∈ (ℓ : ℕ).divisors,
        ArithmeticFunction.moebius ((ℓ : ℕ) / k) *
          if hk : 0 < k then (σ.fixedPointNatCount ⟨k, hk⟩ : ℤ) else 0 :=
  pnat_mul_cycleNatCount_eq_sum_moebius hm ℓ

/-- Rational Möbius inversion formula for `σ.cycleNatCount` under finite multiplicity:
`σ.cycleNatCount ℓ = (1 / ℓ) * ∑ k ∣ ℓ, μ(ℓ / k) * σ.fixedPointNatCount k` in `ℚ`. -/
theorem cycleNatCount_eq_rat_sum_moebius {α : Type*} {σ : Perm α}
    (hm : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    (σ.cycleNatCount ℓ : ℚ) =
      (1 / (ℓ : ℚ)) *
        ∑ k ∈ (ℓ : ℕ).divisors,
          (ArithmeticFunction.moebius ((ℓ : ℕ) / k) : ℚ) *
            if hk : 0 < k then (σ.fixedPointNatCount ⟨k, hk⟩ : ℚ) else 0 := by
  have hZ := pnat_mul_cycleNatCount_eq_sum_moebius hm ℓ
  have hQ : ((ℓ : ℕ) : ℚ) * (σ.cycleNatCount ℓ : ℚ) =
      ∑ k ∈ (ℓ : ℕ).divisors,
        (ArithmeticFunction.moebius ((ℓ : ℕ) / k) : ℚ) *
          if hk : 0 < k then (σ.fixedPointNatCount ⟨k, hk⟩ : ℚ) else 0 := by
    have hZ' : ((((ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ)) : ℤ) : ℚ) =
        ((∑ k ∈ (ℓ : ℕ).divisors, ArithmeticFunction.moebius ((ℓ : ℕ) / k) *
          if hk : 0 < k then (σ.fixedPointNatCount ⟨k, hk⟩ : ℤ) else 0 : ℤ) : ℚ) :=
      congrArg Int.cast hZ
    push_cast at hZ'
    refine hZ'.trans (Finset.sum_congr rfl fun k hkmem ↦ ?_)
    have hk : 0 < k := Nat.pos_of_mem_divisors hkmem
    rw [dite_eq_left hk, dite_eq_left hk, Int.cast_natCast]
  have hℓ0 : ((ℓ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.ne_zero
  rw [← hQ]
  change (σ.cycleNatCount ℓ : ℚ) =
    (1 / ((ℓ : ℕ) : ℚ)) * (((ℓ : ℕ) : ℚ) * (σ.cycleNatCount ℓ : ℚ))
  field_simp

/-- Under finite multiplicity, `moebiusCycleSum σ.fixedPointNatCount ℓ` equals
`(ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ)`. -/
theorem moebiusCycleSum_fixedPointNatCount_eq {α : Type*} {σ : Perm α}
    (hm : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    moebiusCycleSum σ.fixedPointNatCount ℓ = (ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ) := by
  rw [moebiusCycleSum_def, pnat_mul_cycleNatCount_eq_sum_moebius hm ℓ]

/-- Under finite multiplicity, `moebiusCycleSum σ.fixedPointNatCount ℓ` is always nonnegative. -/
theorem moebiusCycleSum_fixedPointNatCount_nonneg {α : Type*} {σ : Perm α}
    (hm : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    0 ≤ moebiusCycleSum σ.fixedPointNatCount ℓ := by
  rw [moebiusCycleSum_fixedPointNatCount_eq hm ℓ]
  exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Under finite multiplicity, `(ℓ : ℕ)` divides `(moebiusCycleSum σ.fixedPointNatCount ℓ).toNat`
without remainder. -/
theorem dvd_toNat_moebiusCycleSum_fixedPointNatCount {α : Type*} {σ : Perm α}
    (hm : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    (ℓ : ℕ) ∣ (moebiusCycleSum σ.fixedPointNatCount ℓ).toNat := by
  rw [moebiusCycleSum_fixedPointNatCount_eq hm ℓ]
  have hnat : ((ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ)).toNat = (ℓ : ℕ) * σ.cycleNatCount ℓ := by
    exact_mod_cast Int.toNat_natCast ((ℓ : ℕ) * σ.cycleNatCount ℓ)
  rw [hnat]
  exact dvd_mul_right _ _

/-- Exact natural-number division form of the Möbius inversion formula under finite multiplicity:
dividing `(moebiusCycleSum σ.fixedPointNatCount ℓ).toNat` by `(ℓ : ℕ)` recovers
`σ.cycleNatCount ℓ`. -/
theorem cycleNatCount_eq_toNat_div {α : Type*} {σ : Perm α}
    (hm : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    σ.cycleNatCount ℓ = (moebiusCycleSum σ.fixedPointNatCount ℓ).toNat / (ℓ : ℕ) := by
  rw [moebiusCycleSum_fixedPointNatCount_eq hm ℓ]
  have hnat : ((ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ)).toNat = (ℓ : ℕ) * σ.cycleNatCount ℓ := by
    exact_mod_cast Int.toNat_natCast ((ℓ : ℕ) * σ.cycleNatCount ℓ)
  rw [hnat, Nat.mul_div_right _ ℓ.pos]

/-- On a countable type `α`, two permutations of finite type and finite multiplicity are conjugate
in `Perm α` if and only if they have the same fixed-point counting function `fixedPointEncard`. -/
theorem isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult
    {α : Type*} [Countable α] {σ₁ σ₂ : Perm α}
    (hft₁ : σ₁.IsFiniteType) (hft₂ : σ₂.IsFiniteType)
    (hm₁ : σ₁.HasFiniteMultiplicity) (hm₂ : σ₂.HasFiniteMultiplicity) :
    IsConj σ₁ σ₂ ↔ ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k := by
  constructor
  · intro h k
    rw [isConj_iff] at h
    obtain ⟨g, rfl⟩ := h
    exact (fixedPointEncard_conj g σ₁ k).symm
  · exact isConj_of_isFiniteType_of_hasFiniteMultiplicity_of_fixedPointEncard_eq
      hft₁ hft₂ hm₁ hm₂

/-- On a countable type `α`, a finite-type finite-multiplicity permutation `σ₁` is determined
up to conjugacy among all finite-type permutations `σ₂` by its fixed-point counting function
(finite multiplicity of `σ₂` is automatically implied by agreement of `fixedPointEncard`). -/
theorem isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult_left
    {α : Type*} [Countable α] {σ₁ σ₂ : Perm α}
    (hft₁ : σ₁.IsFiniteType) (hft₂ : σ₂.IsFiniteType)
    (hm₁ : σ₁.HasFiniteMultiplicity) :
    IsConj σ₁ σ₂ ↔ ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k := by
  refine ⟨fun h k ↦ ?_, fun hf ↦ ?_⟩
  · rw [isConj_iff] at h
    obtain ⟨g, rfl⟩ := h
    exact (fixedPointEncard_conj g σ₁ k).symm
  · have hm₂ : σ₂.HasFiniteMultiplicity :=
      (hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top σ₂).mpr fun k ↦
        hf k ▸ (hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top σ₁).mp hm₁ k
    exact (isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult hft₁ hft₂ hm₁ hm₂).mpr hf

/-- Finite-set conjugacy folklore: on any finite type `α`, two permutations are conjugate in
`Perm α` if and only if they have the same fixed-point counting function `fixedPointEncard`. -/
theorem finite_isConj_iff_fixedPointEncard_eq {α : Type*} [Finite α] (σ₁ σ₂ : Perm α) :
    IsConj σ₁ σ₂ ↔ ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k := by
  have hall := (finite_iff_forall_perm_finiteType_finiteMult_bounded α).mp inferInstance
  exact isConj_iff_fixedPointEncard_eq_of_finiteType_finiteMult
    (hall σ₁).1 (hall σ₂).1 (hall σ₁).2.1 (hall σ₂).2.1

private lemma isFiniteType_nathansonSigma0 : nathansonSigma0.IsFiniteType := by
  rw [isFiniteType_iff_forall_minimalPeriod_pos]
  intro n
  rw [minimalPeriod_nathansonSigma0]
  exact (triBlockIndex n).pos

private lemma cycleEncard_nathansonSigma0_some (ℓ : ℕ+) :
    nathansonSigma0.cycleEncard (some ℓ) = 1 := by
  let x₀ : ℕ+ := (triangularNumber ((ℓ : ℕ) - 1)).succPNat
  have hx₀ : triBlockIndex x₀ = ℓ := triBlockIndex_add_offset ℓ ℓ.pos
  have hmem₀ : mkOrbitQuotient nathansonSigma0 x₀ ∈
      nathansonSigma0.orbitClassSet (some ℓ) := by
    rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff,
      minimalPeriod_nathansonSigma0, hx₀]
  have huniq : Unique (nathansonSigma0.orbitClassSet (some ℓ)) :=
    { default := ⟨mkOrbitQuotient nathansonSigma0 x₀, hmem₀⟩
      uniq := fun ⟨o, ho⟩ ↦ Subtype.ext (by
        obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective nathansonSigma0 o
        rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff,
          minimalPeriod_nathansonSigma0] at ho
        rw [mkOrbitQuotient_eq_iff, sameCycle_nathansonSigma0_iff]
        exact (PNat.coe_inj.mp ho).trans hx₀.symm) }
  rw [cycleEncard_eq_card_subtype]
  exact ENat.card_eq_one_iff_unique.mpr ⟨huniq⟩

private lemma hasFiniteMultiplicity_nathansonSigma0 : nathansonSigma0.HasFiniteMultiplicity :=
  fun ℓ ↦ by rw [cycleEncard_nathansonSigma0_some]; exact ENat.natCast_lt_top 1

/-- Divisor-sum Möbius identity $\ell = \sum_{k \mid \ell} \mu(\ell / k) s(k)$, where
$s(k) = \sum_{d \mid k} d$, derived by applying fixed-point Möbius inversion to
`Papers.arxiv_2206_04021.nathansonSigma0`. -/
theorem moebiusCycleSum_divisorSum_eq (ℓ : ℕ+) :
    moebiusCycleSum (fun k ↦ ∑ d ∈ (k : ℕ).divisors, d) ℓ = (ℓ : ℤ) := by
  have hm := hasFiniteMultiplicity_nathansonSigma0
  have hcycle1 : ∀ j : ℕ+, nathansonSigma0.cycleNatCount j = 1 := fun j ↦ by
    rw [cycleNatCount_def, cycleEncard_nathansonSigma0_some j, ENat.toNat_one]
  have hfix : ∀ k : ℕ+, nathansonSigma0.fixedPointNatCount k = ∑ d ∈ (k : ℕ).divisors, d := by
    intro k
    apply Nat.cast_injective (R := ℕ∞)
    rw [coe_fixedPointNatCount hm k,
      fixedPointEncard_eq_sum_divisors_general nathansonSigma0 k,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hdmem ↦ ?_
    have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
    rw [dite_eq_left hd, cycleEncard_nathansonSigma0_some ⟨d, hd⟩, mul_one]
  have hsum : moebiusCycleSum (fun k ↦ ∑ d ∈ (k : ℕ).divisors, d) ℓ =
      moebiusCycleSum nathansonSigma0.fixedPointNatCount ℓ := by
    rw [moebiusCycleSum_def, moebiusCycleSum_def]
    refine Finset.sum_congr rfl fun d hdmem ↦ ?_
    have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
    rw [dite_eq_left hd, dite_eq_left hd, hfix ⟨d, hd⟩]
  rw [hsum, moebiusCycleSum_fixedPointNatCount_eq hm ℓ, hcycle1 ℓ, Nat.cast_one, mul_one]

end InversionAndConjugacy

section ArithmeticFunctionCharacterization

/-- Characterization of arithmetic functions `f : ℕ+ → ℕ` realized as `σ.fixedPointEncard` for
permutations `σ` of finite type and finite multiplicity on nonempty countable sets. -/
theorem arithFunction_fixedPoint_characterization (f : ℕ+ → ℕ) :
    (∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ ∀ k : ℕ+, σ.fixedPointEncard k = f k) ↔
      (∃ k₀ : ℕ+, 0 < f k₀) ∧
        ∀ ℓ : ℕ+, 0 ≤ moebiusCycleSum f ℓ ∧ ((ℓ : ℕ) : ℤ) ∣ moebiusCycleSum f ℓ :=
  exists_finiteType_finiteMult_perm_fixedPointEncard_eq_iff f

/-- Concrete characterization of arithmetic functions `f : ℕ+ → ℕ` realized as `σ.fixedPointEncard`
for permutations `σ` of finite type and finite multiplicity on `Fin n` (`0 < n`) or on `ℕ+`. -/
theorem arithFunction_fixedPoint_fin_or_pnat_iff (f : ℕ+ → ℕ) :
    ((∃ n : ℕ, 0 < n ∧ ∃ σ : Perm (Fin n),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ ∀ k : ℕ+, σ.fixedPointEncard k = f k) ∨
      (∃ σ : Perm ℕ+,
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ ∀ k : ℕ+, σ.fixedPointEncard k = f k)) ↔
      (∃ k₀ : ℕ+, 0 < f k₀) ∧
        ∀ ℓ : ℕ+, 0 ≤ moebiusCycleSum f ℓ ∧ ((ℓ : ℕ) : ℤ) ∣ moebiusCycleSum f ℓ :=
  exists_fin_or_pnat_finiteType_finiteMult_perm_fixedPointEncard_eq_iff f

/-- Sharpness witness for the nonvanishing hypothesis in
`Papers.arxiv_2206_04021.arithFunction_fixedPoint_characterization`: the identically zero
arithmetic function satisfies both Möbius nonnegativity and divisibility conditions for every
`ℓ : ℕ+`, yet has no finite-type, finite-multiplicity permutation realization on any nonempty
countable set. -/
theorem not_realizable_zero_arithFunction :
    (∀ ℓ : ℕ+,
      0 ≤ moebiusCycleSum (fun _ ↦ 0) ℓ ∧
        ((ℓ : ℕ) : ℤ) ∣ moebiusCycleSum (fun _ ↦ 0) ℓ) ∧
      ¬ ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ ∀ k : ℕ+, σ.fixedPointEncard k = 0 := by
  refine ⟨fun ℓ ↦ ?_, fun h ↦ ?_⟩
  · rw [moebiusCycleSum_zero]
    exact ⟨le_rfl, dvd_zero _⟩
  · have h' : ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧
          ∀ k : ℕ+, σ.fixedPointEncard k = ((0 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_zero] using h
    obtain ⟨k₀, hk₀⟩ := ((arithFunction_fixedPoint_characterization (fun _ ↦ 0)).mp h').1
    exact lt_irrefl 0 hk₀

end ArithmeticFunctionCharacterization

end Papers.arxiv_2206_04021
