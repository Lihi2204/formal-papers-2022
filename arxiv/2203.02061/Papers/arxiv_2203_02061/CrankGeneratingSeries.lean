module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02061.TruncatedPentagonalSeries

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Vector Partitions, Andrews–Garvan Crank Theorem, and Crank Generating Series

This module formalizes Section 3 (`main.tex` lines 373–398) of Cristina Ballantine and Mircea
Merca, *Dyson's crank and unimodal compositions* (`arXiv:2203.02061v1`), proving Garvan's vector
crank generating function, the Andrews–Garvan crank theorem relating $N_V(k, n)$ to the ordinary
partition crank $c(\lambda)$, and the generating functions for $C_0(n)$, $C_1(n)$, and $C_2(n)$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.vectorCrank_typo_counterexample`, `weightedVectorCount_neg`,
  `vectorCrankSeries`: typo witness (`main.tex` line 374), symmetry $N_V(-k, n) = N_V(k, n)$, and
  series $\sum_{n=0}^\infty N_V(k, n) X^n$.
* `Papers.arxiv_2203_02061.durfeeRectSeries`: generalized Durfee-rectangle series and shifts.
* `Papers.arxiv_2203_02061.vectorCrankSeries_eq_garvan`: Garvan's Eq. .
* `Papers.arxiv_2203_02061.weightedVectorCount_eq_card_crank`,
  `crankCount_zero_eq_finsum_weightedVectorCount`, `crankCount_one_eq_finsum_weightedVectorCount`,
  `crankCount_two_eq_weightedVectorCount_zero`: Andrews–Garvan crank theorem (`main.tex` line 381)
  and `finsum` identities for $C_0(n)$, $C_1(n)$, $C_2(n)$.
* `Papers.arxiv_2203_02061.crankSeries_zero_eq`, `crankSeries_one_eq`, `crankSeries_two_eq`:
  generating functions for $C_0(n)$, $C_1(n)$, and $C_2(n)$ (`main.tex` lines 390–397).

## Formalization Notes

* In `main.tex` line 374 (Definition 3, `arXiv:2203.02061v1`), $r(\pi)$ is printed as
  $\ell(\pi_2) - \ell(\pi_2) = 0$, giving weighted sum $0 \ne 1$ at $k = 2, n = 2$
  (`vectorCrank_typo_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

private noncomputable abbrev invQPoch (k : ℕ) : ℤ⟦X⟧ := Ring.inverse (finiteQPoch k)

/-! ### Section 1: Typo counterexample, symmetry of $N_V(k, n)$, and `vectorCrankSeries` -/

/-- Counterexample showing that defining the vector-partition statistic as
$\ell(\pi_2) - \ell(\pi_2) = 0$ fails to count ordinary partitions of $2$ with crank $2$. -/
theorem vectorCrank_typo_counterexample :
    (∑ π ∈ Finset.univ.filter (fun π : VectorPartition 2 ↦
        (π.part₂.parts.card : ℤ) - (π.part₂.parts.card : ℤ) = (2 : ℤ)),
        (-1 : ℤ) ^ π.part₁.parts.card) = 0 ∧
      #(Finset.univ.filter fun p : Nat.Partition 2 ↦ partitionCrank p = 2) = 1 ∧
      (∑ π ∈ Finset.univ.filter (fun π : VectorPartition 2 ↦
          (π.part₂.parts.card : ℤ) - (π.part₂.parts.card : ℤ) = (2 : ℤ)),
          (-1 : ℤ) ^ π.part₁.parts.card) ≠
        (#(Finset.univ.filter fun p : Nat.Partition 2 ↦ partitionCrank p = 2) : ℤ) := by
  have h0 : (∑ π ∈ Finset.univ.filter (fun π : VectorPartition 2 ↦
      (π.part₂.parts.card : ℤ) - (π.part₂.parts.card : ℤ) = (2 : ℤ)),
      (-1 : ℤ) ^ π.part₁.parts.card) = 0 := by simp [sub_self]
  have h1 : #(Finset.univ.filter fun p : Nat.Partition 2 ↦ partitionCrank p = 2) = 1 := by
    suffices (Finset.univ.filter fun p : Nat.Partition 2 ↦ partitionCrank p = 2) =
        {Nat.Partition.indiscrete 2} by rw [this, Finset.card_singleton]
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hcr ↦ ?_, fun h ↦ ?_⟩
    · by_cases hw : onesCount p = 0
      · apply Nat.Partition.ext; rw [Nat.Partition.indiscrete_parts (by decide)]
        have hrep : p.parts = Multiset.replicate p.parts.card 2 :=
          Multiset.eq_replicate_card.mpr fun x hx ↦ by
            have := p.parts_pos hx; have := p.le_of_mem_parts hx
            have : x ≠ 1 := fun h1 ↦ by
              have := onesCount_def p ▸ Multiset.one_le_count_iff_mem.mpr (h1 ▸ hx); omega
            omega
        have hs : p.parts.card * 2 = 2 := by
          simpa [p.parts_sum] using (congrArg Multiset.sum hrep).symm
        simpa [show p.parts.card = 1 by omega] using hrep
      · exfalso; have hw_pos := Nat.pos_of_ne_zero hw
        rw [partitionCrank_of_onesCount_pos hw_pos] at hcr
        have h1m : 1 ∈ p.parts := Multiset.count_pos.mp (onesCount_def p ▸ hw_pos)
        have hmu0 : partsGtOnesCount p = 0 := by
          rw [partsGtOnesCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]; intro x hx hgt
          have hle := Multiset.le_sum_of_mem ((Multiset.mem_erase_of_ne (by omega : x ≠ 1)).mpr hx)
          have htot : 1 + (p.parts.erase 1).sum = 2 := by
            simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase h1m)
          omega
        omega
    · subst h; have hw : onesCount (Nat.Partition.indiscrete 2) = 0 := by
        rw [onesCount_def, Nat.Partition.indiscrete_parts (by decide)]; decide
      rw [partitionCrank_of_onesCount_eq_zero hw, Nat.Partition.largestPart_indiscrete]; rfl
  exact ⟨h0, h1, by rw [h0, h1]; decide⟩

private def vectorPartitionSwap {n : ℕ} (π : VectorPartition n) : VectorPartition n :=
  ⟨π.size₁, π.size₃, π.size₂, π.part₁, π.part₃, π.part₂, π.part₁_distinct,
    by have := π.size_sum; omega⟩

/-- Symmetry $N_V(-k, n) = N_V(k, n)$ of Garvan's weighted vector-partition count. -/
theorem weightedVectorCount_neg (k : ℤ) (n : ℕ) :
    weightedVectorCount (-k) n = weightedVectorCount k n := by
  rw [weightedVectorCount_def, weightedVectorCount_def]
  refine Finset.sum_nbij' vectorPartitionSwap vectorPartitionSwap
    (fun π hπ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, vectorCrank_def,
      vectorPartitionSwap] at hπ ⊢; omega)
    (fun π hπ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, vectorCrank_def,
      vectorPartitionSwap] at hπ ⊢; omega)
    (fun π _ ↦ by cases π; rfl) (fun π _ ↦ by cases π; rfl) (fun _ _ ↦ rfl)

/-- Absolute-value reduction $N_V(|k|, n) = N_V(k, n)$. -/
theorem weightedVectorCount_natAbs (k : ℤ) (n : ℕ) :
    weightedVectorCount (k.natAbs : ℤ) n = weightedVectorCount k n := by
  rcases Int.natAbs_eq k with h | h
  · rw [← h]
  · conv_rhs => rw [h]
    exact (weightedVectorCount_neg _ n).symm

/-- Formal power series $\sum_{n=0}^\infty N_V(k, n) X^n \in \mathbb{Z}\llbracket X \rrbracket$. -/
def vectorCrankSeries (k : ℤ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ weightedVectorCount k n

/-- Definitional unfolding of `vectorCrankSeries`. -/
theorem vectorCrankSeries_def (k : ℤ) :
    vectorCrankSeries k = PowerSeries.mk fun n ↦ weightedVectorCount k n := by rfl

/-- Coefficient extraction for `vectorCrankSeries`. -/
@[simp] theorem coeff_vectorCrankSeries (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (vectorCrankSeries k) = weightedVectorCount k n := by
  simp [vectorCrankSeries_def]

/-- Negation invariance of `vectorCrankSeries`. -/
@[simp] theorem vectorCrankSeries_neg (k : ℤ) :
    vectorCrankSeries (-k) = vectorCrankSeries k := by ext n; simp [weightedVectorCount_neg]

/-! ### Section 2: Vector crank series via Euler's pentagonal series and `finiteQPoch` -/

private theorem hasSum_of_coeff_zero {f : ℕ → ℤ⟦X⟧} (B : ℕ → ℕ)
    (hB : ∀ d i, B d ≤ i → coeff d (f i) = 0) :
    HasSum f (mk fun d ↦ ∑ i ∈ Finset.range (B d), coeff d (f i)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    hB d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
private theorem coeff_tsum_of_zero {f : ℕ → ℤ⟦X⟧} (d B : ℕ)
    (h0 : ∀ i, B ≤ i → coeff d (f i) = 0) (hf : Summable f) :
    coeff d (∑' i, f i) = ∑ i ∈ Finset.range B, coeff d (f i) := by
  have h := hf.hasSum; rw [WithPiTopology.hasSum_iff_hasSum_coeff] at h
  exact (h d).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦ h0 i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
private theorem tsum_mul_left_series (c : ℤ⟦X⟧) {f : ℕ → ℤ⟦X⟧} (hf : Summable f) :
    (∑' i, c * f i) = c * ∑' i, f i := (hf.hasSum.mul_left c).tsum_eq
private theorem ringInverse_finiteQPoch_mul_one_sub (k : ℕ) :
    invQPoch (k + 1) * (1 - (X : ℤ⟦X⟧) ^ (k + 1)) = invQPoch k := by
  refine (isUnit_finiteQPoch k).mul_left_cancel ?_
  calc _ = invQPoch (k + 1) * (finiteQPoch k * (1 - X ^ (k + 1))) := by ring
    _ = 1 := by rw [← finiteQPoch_succ, Ring.inverse_mul_cancel _ (isUnit_finiteQPoch (k + 1))]
    _ = finiteQPoch k * invQPoch k := (Ring.mul_inverse_cancel _ (isUnit_finiteQPoch k)).symm
private theorem coeff_pow_mul_ringInverse_finiteQPoch (t n : ℕ) :
    coeff n ((X : ℤ⟦X⟧) ^ t * invQPoch t) = (#{p : n.Partition | p.parts.card = t} : ℤ) := by
  rcases t with _ | k
  · rw [pow_zero, one_mul, invQPoch, finiteQPoch_zero, Ring.inverse_one, coeff_one]
    rcases n with _ | n
    · simp only [↓reduceIte]
      rw [show ({p : Nat.Partition 0 | p.parts.card = 0} : Finset _) = Finset.univ by ext p; simp,
        Finset.card_univ, Fintype.card_unique]; rfl
    · simp only [Nat.succ_ne_zero, ↓reduceIte]; symm
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hc
      have hs := p.parts_sum; rw [Multiset.card_eq_zero.mp hc, Multiset.sum_zero] at hs; omega
  · rw [show (X : ℤ⟦X⟧) ^ (k + 1) * invQPoch (k + 1) = invQPoch (k + 1) - invQPoch k by
        rw [← ringInverse_finiteQPoch_mul_one_sub k]; ring,
      map_sub, invQPoch, coeff_ringInverse_finiteQPoch_eq_card_parts_le,
      invQPoch, coeff_ringInverse_finiteQPoch_eq_card_parts_le]
    have hunion : (Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ k + 1) =
        (Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ k) ∪
          Finset.univ.filter (fun p : n.Partition ↦ p.parts.card = k + 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hunion, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]; push_cast; ring

/-- Signed generating series of distinct-parts partitions equals $(X; X)_\infty$. -/
theorem mk_sum_distincts_neg_one_pow_eq_pentagonalSeries :
    PowerSeries.mk (fun n₁ ↦ ∑ p₁ ∈ Nat.Partition.distincts n₁, (-1 : ℤ) ^ p₁.parts.card) =
      PowerSeries.pentagonalSeries ℤ := by
  let f : ℕ → ℕ → ℤ := fun _ c ↦ if c = 1 then -1 else 0
  have hprod : HasProd (fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (i + 1)) (Nat.Partition.genFun f) := by
    convert Nat.Partition.hasProd_genFun f using 2 with i
    rw [tsum_eq_single 0 fun j hj ↦ by
      have hj1 : j + 1 ≠ 1 := by omega
      simp only [f, hj1, ↓reduceIte, PowerSeries.smul_eq_C_mul, map_zero, zero_mul]]
    rw [Nat.zero_add, Nat.mul_one]
    simp only [f, ↓reduceIte, PowerSeries.smul_eq_C_mul, map_neg, map_one, neg_one_mul,
      ← sub_eq_add_neg]
  rw [← hprod.unique (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)]
  ext n₁; rw [coeff_mk, Nat.Partition.coeff_genFun,
    ← Finset.sum_subset (Finset.subset_univ (Nat.Partition.distincts n₁))]
  · refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    have hnd : p₁.parts.Nodup := (Finset.mem_filter.mp hp₁).2
    have hpeq : p₁.parts.toFinsupp.prod f = ∏ _x ∈ p₁.parts.toFinset, (-1 : ℤ) := by
      rw [Finsupp.prod, Multiset.toFinsupp_support]; refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp hx)]
      rfl
    rw [hpeq, Finset.prod_const, Multiset.toFinset_card_of_nodup hnd]
  · intro p₁ _ hp₁
    have hnot : ¬ p₁.parts.Nodup := fun h ↦ hp₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Multiset.nodup_iff_count_le_one] at hnot; push Not at hnot; obtain ⟨x, hx⟩ := hnot
    have hne : p₁.parts.count x ≠ 1 := by omega
    have hxm : x ∈ p₁.parts.toFinsupp.support := Multiset.toFinsupp_support p₁.parts ▸
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
    exact Finset.prod_eq_zero hxm (by simp only [Multiset.toFinsupp_apply, f, hne, ↓reduceIte])

private theorem card_parts_le_size {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  simpa [p.parts_sum] using Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun _ ↦ p.parts_pos

/-- Generating series expansion of `vectorCrankSeries k` via `(X; X)_∞` and `finiteQPoch`. -/
theorem vectorCrankSeries_eq_pentagonalSeries_mul_tsum (k : ℤ) :
    vectorCrankSeries k = PowerSeries.pentagonalSeries ℤ * ∑' s : ℕ,
      (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + k.natAbs) *
        Ring.inverse (finiteQPoch s) * Ring.inverse (finiteQPoch (s + k.natAbs)) := by
  ext n; rw [coeff_vectorCrankSeries, ← weightedVectorCount_natAbs,
    ← mk_sum_distincts_neg_one_pow_eq_pentagonalSeries, coeff_mul]; set m := k.natAbs
  let term (s : ℕ) : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (2 * s + m) * invQPoch s * invQPoch (s + m)
  have hB : ∀ d s, d + 1 ≤ s → coeff d (term s) = 0 := fun d s hs ↦ by
    have hnot : ¬ 2 * s + m ≤ d := by omega
    dsimp only [term]; rw [mul_assoc, coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]
  have htsum_eq : ∀ b ≤ n, coeff b (∑' s, term s) = ∑ bc ∈ Finset.antidiagonal b,
      (#({p₂₃ : bc.1.Partition × bc.2.Partition |
        p₂₃.1.parts.card = p₂₃.2.parts.card + m}) : ℤ) := fun b hb ↦ by
    rw [coeff_tsum_of_zero b (n + 1) (fun s hs ↦ hB b s (by omega))
      (hasSum_of_coeff_zero (· + 1) hB).summable]
    have hte : ∀ s, coeff b (term s) = ∑ bc ∈ Finset.antidiagonal b,
        (#{p₂ : bc.1.Partition | p₂.parts.card = s + m} : ℤ) *
          (#{p₃ : bc.2.Partition | p₃.parts.card = s} : ℤ) := fun s ↦ by
      rw [show term s = ((X : ℤ⟦X⟧) ^ (s + m) * invQPoch (s + m)) * ((X : ℤ⟦X⟧) ^ s * invQPoch s) by
          dsimp only [term]; rw [show 2 * s + m = (s + m) + s by omega, pow_add]; ring, coeff_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [coeff_pow_mul_ringInverse_finiteQPoch, coeff_pow_mul_ringInverse_finiteQPoch]
    simp_rw [hte]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ⟨n₂, n₃⟩ hbc ↦ ?_
    have hn₃ : n₃ ≤ n := by rw [Finset.mem_antidiagonal] at hbc; omega
    have hmaps : ∀ p₂₃ ∈ ({p₂₃ : n₂.Partition × n₃.Partition |
          p₂₃.1.parts.card = p₂₃.2.parts.card + m} : Finset _),
        p₂₃.2.parts.card ∈ Finset.range (n + 1) := fun p₂₃ _ ↦
      Finset.mem_range.mpr (by have := card_parts_le_size p₂₃.2; omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Nat.cast_mul, ← Finset.card_product]; congr 1; congr 1; ext ⟨p₂, p₃⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
  have hm1 : ∀ π ∈ Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = (m : ℤ)),
      (π.size₁, π.size₂ + π.size₃) ∈ Finset.antidiagonal n := fun π _ ↦
    Finset.mem_antidiagonal.mpr (by have := π.size_sum; omega)
  rw [weightedVectorCount_def, ← Finset.sum_fiberwise_of_maps_to hm1]
  refine Finset.sum_congr rfl fun ⟨n₁, b⟩ hnb ↦ ?_
  have hm2 : ∀ π ∈ (Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = (m : ℤ))).filter
        (fun π ↦ (π.size₁, π.size₂ + π.size₃) = (n₁, b)),
      (π.size₂, π.size₃) ∈ Finset.antidiagonal b := fun _ hπ ↦
    Finset.mem_antidiagonal.mpr (Prod.mk.inj (Finset.mem_filter.mp hπ).2).2
  rw [coeff_mk, htsum_eq b (by rw [Finset.mem_antidiagonal] at hnb; omega), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to hm2]; refine Finset.sum_congr rfl fun ⟨n₂, n₃⟩ hn₂₃ ↦ ?_
  have hsn : n₁ + n₂ + n₃ = n := by
    have := Finset.mem_antidiagonal.mp hnb; have := Finset.mem_antidiagonal.mp hn₂₃; omega
  rw [Finset.sum_mul, show (∑ p₁ ∈ Nat.Partition.distincts n₁, (-1 : ℤ) ^ p₁.parts.card *
      (#({p₂₃ : n₂.Partition × n₃.Partition | p₂₃.1.parts.card = p₂₃.2.parts.card + m}) : ℤ)) =
      ∑ q ∈ Nat.Partition.distincts n₁ ×ˢ
        ({p₂₃ : n₂.Partition × n₃.Partition | p₂₃.1.parts.card = p₂₃.2.parts.card + m} : Finset _),
        (-1 : ℤ) ^ q.1.parts.card by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
  refine Finset.sum_bij
    (fun π hπ ↦ ((Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2).1 ▸ π.part₁,
      ((Prod.mk.inj (Finset.mem_filter.mp hπ).2).1 ▸ π.part₂,
       (Prod.mk.inj (Finset.mem_filter.mp hπ).2).2 ▸ π.part₃)))
    (fun π hπ ↦ by
      obtain ⟨hπ1, h23⟩ := Finset.mem_filter.mp hπ; obtain ⟨hπc, h1⟩ := Finset.mem_filter.mp hπ1
      have hcr := (Finset.mem_filter.mp hπc).2
      obtain ⟨rfl, _⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
      exact Finset.mem_product.mpr ⟨π.part₁_distinct, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [vectorCrank_def] at hcr; dsimp; omega⟩⟩)
    (fun π₁ hπ₁ π₂ hπ₂ heq ↦ by
      have h1a := (Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₁).1).2).1
      have ⟨h2a, h3a⟩ := Prod.mk.inj (Finset.mem_filter.mp hπ₁).2
      have h1b := (Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₂).1).2).1
      have ⟨h2b, h3b⟩ := Prod.mk.inj (Finset.mem_filter.mp hπ₂).2
      rcases π₁ with ⟨_, _, _, _, _, _, _, _⟩; rcases π₂ with ⟨_, _, _, _, _, _, _, _⟩
      dsimp at h1a h2a h3a h1b h2b h3b; subst h1a h2a h3a h1b h2b h3b
      dsimp at heq; obtain ⟨rfl, hp⟩ := Prod.mk.inj heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; rfl)
    (fun ⟨p₁, p₂, p₃⟩ hq ↦ by
      obtain ⟨hp₁, hp₂₃⟩ := Finset.mem_product.mp hq; have hcard := (Finset.mem_filter.mp hp₂₃).2
      exact ⟨⟨n₁, n₂, n₃, p₁, p₂, p₃, hp₁, hsn⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [vectorCrank_def]; dsimp at hcard ⊢; omega⟩,
          Prod.ext rfl (Finset.mem_antidiagonal.mp hn₂₃)⟩, rfl⟩, rfl⟩)
    (fun π hπ ↦ by
      have h1 := (Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2).1
      rcases π with ⟨_, _, _, _, _, _, _, _⟩; dsimp at h1; subst h1; rfl)

/-! ### Section 3: Euler's shifted product expansion and Garvan's Eq.  -/

private theorem mul_pred_div_two_add_self (r : ℕ) : r * (r - 1) / 2 + r = r * (r + 1) / 2 := by
  rcases r with _ | j
  · rfl
  · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
    rw [Nat.add_sub_cancel, show (j + 1) * j = 2 * t by linarith,
      show (j + 1) * (j + 2) = 2 * (t + j + 1) by linarith]; omega
private noncomputable def eulerShiftedSeries (t : ℕ) : ℤ⟦X⟧ :=
  ∑' r : ℕ, (-1 : ℤ) ^ r • ((X : ℤ⟦X⟧) ^ (r * (r - 1) / 2 + r * (t + 1)) * invQPoch r)
private theorem summable_eulerShiftedTerm (t : ℕ) :
    Summable fun r : ℕ ↦
      (-1 : ℤ) ^ r • ((X : ℤ⟦X⟧) ^ (r * (r - 1) / 2 + r * (t + 1)) * invQPoch r) :=
  (hasSum_of_coeff_zero (· + 1) fun d r hr ↦ by
    rw [map_zsmul, coeff_X_pow_mul']; have := Nat.le_mul_of_pos_right r (by omega : 0 < t + 1)
    simp [show ¬ r * (r - 1) / 2 + r * (t + 1) ≤ d by omega]).summable
private theorem eulerShiftedSeries_eq_mul_succ (t : ℕ) :
    eulerShiftedSeries t = (1 - (X : ℤ⟦X⟧) ^ (t + 1)) * eulerShiftedSeries (t + 1) := by
  have hs0 := summable_eulerShiftedTerm t; have hs1 := summable_eulerShiftedTerm (t + 1)
  have hdiff : eulerShiftedSeries (t + 1) - eulerShiftedSeries t =
      (X : ℤ⟦X⟧) ^ (t + 1) * eulerShiftedSeries (t + 1) := by
    conv_lhs => rw [eulerShiftedSeries, hs1.tsum_eq_zero_add, eulerShiftedSeries,
      hs0.tsum_eq_zero_add]
    simp only [invQPoch, pow_zero, Nat.zero_mul, Nat.zero_div, add_zero, one_mul, finiteQPoch_zero,
      Ring.inverse_one, one_smul]
    rw [show ∀ a b c : ℤ⟦X⟧, (a + b) - (a + c) = b - c from fun _ _ _ ↦ by abel,
      ← ((summable_nat_add_iff 1).mpr hs1).tsum_sub ((summable_nat_add_iff 1).mpr hs0),
      eulerShiftedSeries, ← tsum_mul_left_series ((X : ℤ⟦X⟧) ^ (t + 1)) hs1]
    congr 1; funext j; simp only [invQPoch, Nat.add_sub_cancel, show t + 1 + 1 = t + 2 from rfl,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hexp2 : (j + 1) * j / 2 + (j + 1) * (t + 1) = (t + 1) + (j * (j - 1) / 2 + j * (t + 2)) :=
      by rw [Nat.mul_comm (j + 1) j, ← mul_pred_div_two_add_self j]; ring
    calc _ = -((-1 : ℤ⟦X⟧) ^ (j + 1)) * X ^ ((j + 1) * j / 2 + (j + 1) * (t + 1)) *
            (invQPoch (j + 1) * (1 - X ^ (j + 1))) := by
            rw [show (j + 1) * j / 2 + (j + 1) * (t + 2) =
              ((j + 1) * j / 2 + (j + 1) * (t + 1)) + (j + 1) by ring, pow_add]; ring
      _ = _ := by
            rw [ringInverse_finiteQPoch_mul_one_sub, hexp2, pow_add (X : ℤ⟦X⟧),
              pow_succ (-1 : ℤ⟦X⟧) j]; ring
  linear_combination -hdiff
private theorem shiftedInfQPoch_eq_eulerShiftedSeries (t : ℕ) :
    shiftedInfQPoch t = eulerShiftedSeries t := by
  ext n; suffices ∀ d m : ℕ, n ≤ m + d → X ^ (n + 1) ∣ shiftedInfQPoch m - eulerShiftedSeries m by
    have h0 := X_pow_dvd_iff.mp (this n t (by omega)) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  intro d; induction d with
  | zero =>
    intro m hm
    have h1 : X ^ (n + 1) ∣ shiftedInfQPoch m - 1 := by
      have hinv : X ^ (n + 1) ∣ Ring.inverse (shiftedInfQPoch m) - 1 := by
        rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, coeff_ringInverse_shiftedInfQPoch, coeff_one]
        rcases k with _ | k
        · simp only [↓reduceIte]; rw [show Nat.Partition.restricted 0 (m + 1 ≤ ·) = Finset.univ by
            ext p; simp [Nat.Partition.restricted], Finset.card_univ, Fintype.card_unique]; simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]; intro p hp
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun h0 ↦ by
            have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
          have := (Finset.mem_filter.mp hp).2 x hx; have := p.le_of_mem_parts hx; omega
      exact dvd_neg.mp ((show shiftedInfQPoch m * (Ring.inverse (shiftedInfQPoch m) - 1) =
        -(shiftedInfQPoch m - 1) by
          rw [mul_sub, mul_one, Ring.mul_inverse_cancel _ (isUnit_shiftedInfQPoch m)]; ring) ▸
        dvd_mul_of_dvd_right hinv _)
    have h2 : X ^ (n + 1) ∣ eulerShiftedSeries m - 1 := by
      rw [X_pow_dvd_iff]; intro k hk; dsimp only [eulerShiftedSeries]
      rw [map_sub, coeff_tsum_of_zero k (n + 1) (fun r hr ↦ by
          rw [map_zsmul, coeff_X_pow_mul']
          have := Nat.le_mul_of_pos_right r (by omega : 0 < m + 1)
          simp [show ¬ r * (r - 1) / 2 + r * (m + 1) ≤ k by omega])
        (summable_eulerShiftedTerm m), coeff_one, Finset.sum_eq_single 0]
      · simp [invQPoch]
      · intro r _ hr0; rw [map_zsmul, coeff_X_pow_mul']
        have := Nat.le_mul_of_pos_left (m + 1) (Nat.pos_of_ne_zero hr0)
        simp [show ¬ r * (r - 1) / 2 + r * (m + 1) ≤ k by omega]
      · simp
    simpa using dvd_sub h1 h2
  | succ d ih =>
    intro m hm; rw [shiftedInfQPoch_eq_mul_succ, eulerShiftedSeries_eq_mul_succ, ← mul_sub]
    exact dvd_mul_of_dvd_right (ih (m + 1) (by omega)) _

/-- Garvan's generating function identity for the weighted vector-partition crank count
$N_V(k, n)$: $\sum_{n=0}^\infty N_V(k, n) X^n = (X; X)_\infty^{-1} \sum_{r=0}^\infty (-1)^r
X^{r(r+1)/2 + (r+1)|k|} (1 - X^{r+1})$. -/
theorem vectorCrankSeries_eq_garvan (k : ℤ) :
    vectorCrankSeries k = Nat.Partition.partitionSeries ℤ * ∑' r : ℕ, (-1 : ℤ) ^ r •
      ((PowerSeries.X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + (r + 1) * k.natAbs) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (r + 1))) := by
  set m := k.natAbs
  let g (s r : ℕ) : ℤ⟦X⟧ := (-1 : ℤ) ^ r •
    ((X : ℤ⟦X⟧) ^ ((r * (r + 1) / 2 + (r + 1) * m) + (r + 2) * s) * invQPoch r * invQPoch s)
  have hg0 : ∀ d s r, (d + 1 ≤ s ∨ d + 1 ≤ r) → coeff d (g s r) = 0 := fun d s r hsr ↦ by
    have : s ≤ (r + 2) * s := Nat.le_mul_of_pos_left s (by omega)
    have : r ≤ r * (r + 1) / 2 := by rw [← mul_pred_div_two_add_self r]; omega
    have hnot : ¬ (r * (r + 1) / 2 + (r + 1) * m) + (r + 2) * s ≤ d := by
      rcases hsr with hs | hr <;> omega
    rw [show g s r = (X : ℤ⟦X⟧) ^ ((r * (r + 1) / 2 + (r + 1) * m) + (r + 2) * s) *
        ((-1 : ℤ) ^ r • (invQPoch r * invQPoch s)) by simp only [g, zsmul_eq_mul]; ring,
      coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]
  have hsr : ∀ s, Summable (g s) := fun s ↦
    (hasSum_of_coeff_zero (· + 1) fun d r hr ↦ hg0 d s r (Or.inr hr)).summable
  have hrs : ∀ r, Summable (fun s ↦ g s r) := fun r ↦
    (hasSum_of_coeff_zero (· + 1) fun d s hs ↦ hg0 d s r (Or.inl hs)).summable
  have hlhs : vectorCrankSeries k = ∑' s : ℕ, ∑' r : ℕ, g s r := by
    rw [vectorCrankSeries_eq_pentagonalSeries_mul_tsum,
      ← tsum_mul_left_series _ (hasSum_of_coeff_zero (· + 1) fun d s hs ↦ by
        have hnot : ¬ 2 * s + k.natAbs ≤ d := by omega
        rw [mul_assoc, coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]).summable]
    congr 1; funext s
    have hp_inv : PowerSeries.pentagonalSeries ℤ * invQPoch (s + m) = shiftedInfQPoch (s + m) := by
      rw [← finiteQPoch_mul_shiftedInfQPoch (s + m), mul_comm (finiteQPoch (s + m)), mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_finiteQPoch _), mul_one]
    rw [show PowerSeries.pentagonalSeries ℤ * ((X : ℤ⟦X⟧) ^ (2 * s + m) * invQPoch s *
          invQPoch (s + m)) = ((X : ℤ⟦X⟧) ^ (2 * s + m) * invQPoch s) * shiftedInfQPoch (s + m) by
        rw [← hp_inv]; ring,
      shiftedInfQPoch_eq_eulerShiftedSeries, eulerShiftedSeries,
      ← tsum_mul_left_series _ (summable_eulerShiftedTerm (s + m))]
    congr 1; funext r
    have hexp : (2 * s + m) + (r * (r - 1) / 2 + r * (s + m + 1)) =
        (r * (r + 1) / 2 + (r + 1) * m) + (r + 2) * s := by
      have := mul_pred_div_two_add_self r
      rw [show r * (s + m + 1) = r * s + r * m + r by ring]; linarith
    simp only [g, zsmul_eq_mul]; rw [← hexp, pow_add]; ring
  have h10 : ∀ d s, d + 1 ≤ s → coeff d (∑' r, g s r) = 0 := fun d s hs ↦ by
    rw [coeff_tsum_of_zero d (d + 1) (fun r hr ↦ hg0 d s r (Or.inr hr)) (hsr s)]
    exact Finset.sum_eq_zero fun r _ ↦ hg0 d s r (Or.inl hs)
  have h20 : ∀ d r, d + 1 ≤ r → coeff d (∑' s, g s r) = 0 := fun d r hr ↦ by
    rw [coeff_tsum_of_zero d (d + 1) (fun s hs ↦ hg0 d s r (Or.inl hs)) (hrs r)]
    exact Finset.sum_eq_zero fun s _ ↦ hg0 d s r (Or.inr hr)
  have hswap : (∑' s : ℕ, ∑' r : ℕ, g s r) = ∑' r : ℕ, ∑' s : ℕ, g s r := by
    ext d; rw [coeff_tsum_of_zero d (d + 1) (h10 d) (hasSum_of_coeff_zero (· + 1) h10).summable,
      coeff_tsum_of_zero d (d + 1) (h20 d) (hasSum_of_coeff_zero (· + 1) h20).summable]
    simp_rw [coeff_tsum_of_zero d (d + 1) (fun r hr ↦ hg0 d _ r (Or.inr hr)) (hsr _),
      coeff_tsum_of_zero d (d + 1) (fun s hs ↦ hg0 d s _ (Or.inl hs)) (hrs _)]
    exact Finset.sum_comm
  rw [hlhs, hswap]
  have hinner : ∀ r : ℕ, (∑' s : ℕ, g s r) = Nat.Partition.partitionSeries ℤ *
      ((-1 : ℤ) ^ r • ((X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + (r + 1) * m) *
        (1 - (X : ℤ⟦X⟧) ^ (r + 1)))) := fun r ↦ by
    rw [show (fun s : ℕ ↦ g s r) = fun s : ℕ ↦
        ((-1 : ℤ) ^ r • ((X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + (r + 1) * m) * invQPoch r)) *
        ((X : ℤ⟦X⟧) ^ ((r + 1 + 1) * s) * invQPoch s) by
        funext s; simp only [g, zsmul_eq_mul, pow_add]; ring,
      tsum_mul_left_series _ (hasSum_pow_mul_ringInverse_finiteQPoch (r + 1)).summable,
      (hasSum_pow_mul_ringInverse_finiteQPoch (r + 1)).tsum_eq]
    have hinv_sh : Ring.inverse (shiftedInfQPoch (r + 1)) =
        finiteQPoch (r + 1) * Nat.Partition.partitionSeries ℤ :=
      (isUnit_shiftedInfQPoch (r + 1)).mul_left_cancel <| by
        rw [Ring.mul_inverse_cancel _ (isUnit_shiftedInfQPoch (r + 1)), ← mul_assoc,
          mul_comm (shiftedInfQPoch (r + 1)), finiteQPoch_mul_shiftedInfQPoch,
          Nat.Partition.pentagonalSeries_mul_partitionSeries]
    rw [hinv_sh, finiteQPoch_succ]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    calc _ = Nat.Partition.partitionSeries ℤ * ((-1 : ℤ⟦X⟧) ^ r *
            (X ^ (r * (r + 1) / 2 + (r + 1) * m) * (1 - X ^ (r + 1))) *
            (invQPoch r * finiteQPoch r)) := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ (isUnit_finiteQPoch r), mul_one]
  simp_rw [hinner]
  exact tsum_mul_left_series _ (hasSum_of_coeff_zero (· + 1) fun d r hr ↦ by
    rw [map_zsmul, coeff_X_pow_mul']
    have : r ≤ r * (r + 1) / 2 := by rw [← mul_pred_div_two_add_self r]; omega
    simp [show ¬ r * (r + 1) / 2 + (r + 1) * m ≤ d by omega]).summable

/-! ### Section 4: Generalized Durfee-rectangle series and shift identities -/

/-- Generalized Durfee-rectangle series
$D(z, m) = \sum_{w=0}^\infty z^w X^{w(w+m)} (X; X)_w^{-1} (X; X)_{w+m}^{-1}$. -/
noncomputable def durfeeRectSeries (z : ℤ⟦X⟧) (m : ℕ) : ℤ⟦X⟧ :=
  ∑' w : ℕ, z ^ w * X ^ (w * (w + m)) * Ring.inverse (finiteQPoch w) *
    Ring.inverse (finiteQPoch (w + m))

/-- Definitional unfolding of `durfeeRectSeries`. -/
theorem durfeeRectSeries_def (z : ℤ⟦X⟧) (m : ℕ) :
    durfeeRectSeries z m = ∑' w : ℕ, z ^ w * X ^ (w * (w + m)) *
      Ring.inverse (finiteQPoch w) * Ring.inverse (finiteQPoch (w + m)) := by rfl

private theorem summable_durfeeRectTerm (z : ℤ⟦X⟧) (m : ℕ) :
    Summable fun w : ℕ ↦ z ^ w * (X : ℤ⟦X⟧) ^ (w * (w + m)) * invQPoch w * invQPoch (w + m) :=
  (hasSum_of_coeff_zero (· + 1) fun d w hw ↦ by
    have hnot : ¬ w * (w + m) ≤ d := by have : w ≤ w * (w + m) := by nlinarith
                                        omega
    rw [show z ^ w * (X : ℤ⟦X⟧) ^ (w * (w + m)) * invQPoch w * invQPoch (w + m) =
        (X : ℤ⟦X⟧) ^ (w * (w + m)) * (z ^ w * invQPoch w * invQPoch (w + m)) by ring,
      coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]).summable
private theorem durfeeRectSeries_sub_mul_X (z : ℤ⟦X⟧) (m : ℕ) :
    durfeeRectSeries z m - durfeeRectSeries (z * X) m =
      z * X ^ (m + 1) * durfeeRectSeries (z * X) (m + 1) := by
  have hs1 := summable_durfeeRectTerm z m; have hs2 := summable_durfeeRectTerm (z * X) m
  rw [durfeeRectSeries_def, hs1.tsum_eq_zero_add, durfeeRectSeries_def, hs2.tsum_eq_zero_add]
  simp only [invQPoch, pow_zero, Nat.zero_mul, one_mul, finiteQPoch_zero, Ring.inverse_one]
  rw [show ∀ a b c : ℤ⟦X⟧, (a + b) - (a + c) = b - c from fun _ _ _ ↦ by abel,
    ← ((summable_nat_add_iff 1).mpr hs1).tsum_sub ((summable_nat_add_iff 1).mpr hs2),
    durfeeRectSeries_def,
    ← tsum_mul_left_series (z * (X : ℤ⟦X⟧) ^ (m + 1)) (summable_durfeeRectTerm (z * X) (m + 1))]
  congr 1; funext j
  calc _ = z ^ (j + 1) * (X : ℤ⟦X⟧) ^ ((j + 1) * (j + 1 + m)) *
          (invQPoch (j + 1) * (1 - X ^ (j + 1))) * invQPoch (j + (m + 1)) := by
            rw [mul_pow, show j + 1 + m = j + (m + 1) by omega]; ring
    _ = _ := by
          rw [ringInverse_finiteQPoch_mul_one_sub,
            show (j + 1) * (j + 1 + m) = (m + 1) + j + j * (j + (m + 1)) by ring,
            pow_add, pow_add, pow_one, mul_pow]; ring
private theorem durfeeRectSeries_succ_sub_mul_X (z : ℤ⟦X⟧) (m : ℕ) :
    durfeeRectSeries z (m + 1) - X ^ (m + 1) * durfeeRectSeries (z * X) (m + 1) =
      durfeeRectSeries (z * X) m := by
  have hs1 := summable_durfeeRectTerm z (m + 1); have hs2 := summable_durfeeRectTerm (z * X) (m + 1)
  rw [durfeeRectSeries_def, durfeeRectSeries_def, durfeeRectSeries_def,
    ← tsum_mul_left_series ((X : ℤ⟦X⟧) ^ (m + 1)) hs2, ← hs1.tsum_sub (hs2.mul_left _)]
  congr 1; funext w
  calc _ = z ^ w * (X : ℤ⟦X⟧) ^ (w * (w + (m + 1))) * invQPoch w *
          (invQPoch (w + m + 1) * (1 - X ^ (w + m + 1))) := by
            rw [mul_pow, show w + (m + 1) = w + m + 1 by omega,
              show (X : ℤ⟦X⟧) ^ (w + m + 1) = X ^ (m + 1) * X ^ w by
                rw [← pow_add]; congr 1; omega]; ring
    _ = _ := by
          rw [ringInverse_finiteQPoch_mul_one_sub,
            show w * (w + (m + 1)) = w + w * (w + m) by ring, pow_add, mul_pow]; ring

/-- First Durfee-rectangle shift identity: $D(1, m) - D(X, m) = X^{m+1} D(X, m+1)$. -/
theorem durfeeRectSeries_one_sub_X (m : ℕ) :
    durfeeRectSeries 1 m - durfeeRectSeries X m = X ^ (m + 1) * durfeeRectSeries X (m + 1) := by
  simpa using durfeeRectSeries_sub_mul_X 1 m

/-- Second Durfee-rectangle shift identity: $D(1, m+1) - X^{m+1} D(X, m+1) = D(X, m)$. -/
theorem durfeeRectSeries_one_succ_sub (m : ℕ) :
    durfeeRectSeries 1 (m + 1) - X ^ (m + 1) * durfeeRectSeries X (m + 1) =
      durfeeRectSeries X m := by simpa using durfeeRectSeries_succ_sub_mul_X 1 m

/-- For every $m \ge 0$, $D(1, m) = (X; X)_\infty^{-1}$. -/
theorem durfeeRectSeries_one_eq_partitionSeries (m : ℕ) :
    durfeeRectSeries 1 m = Nat.Partition.partitionSeries ℤ := by
  induction m with
  | zero =>
    have hw0 : ∀ w : ℕ, (1 : ℤ⟦X⟧) ^ w * (X : ℤ⟦X⟧) ^ (w * (w + 0)) *
        invQPoch w * invQPoch (w + 0) = (X : ℤ⟦X⟧) ^ (w ^ 2) * (invQPoch w * invQPoch w) :=
      fun w ↦ by simp [sq]; ring
    ext n; rw [durfeeRectSeries_def, Nat.Partition.coeff_partitionSeries,
      Nat.Partition.card_partition_eq_sum_durfee n, Nat.cast_sum,
      coeff_tsum_of_zero n (n + 1) (fun w hw ↦ by
        have hnot : ¬ w ^ 2 ≤ n := by have := Nat.le_mul_self w; rw [sq]; omega
        rw [hw0, coeff_X_pow_mul']; simp only [hnot, ↓reduceIte])
      (summable_durfeeRectTerm 1 0), Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hw0, coeff_X_pow_mul']; split_ifs with hle
    · rw [coeff_mul, Nat.cast_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [invQPoch, coeff_ringInverse_finiteQPoch, coeff_ringInverse_finiteQPoch, Nat.cast_mul]
    · rfl
  | succ m ih =>
    rw [show durfeeRectSeries 1 (m + 1) = durfeeRectSeries 1 m by
      linear_combination durfeeRectSeries_one_succ_sub m - durfeeRectSeries_one_sub_X m, ih]

private theorem summable_tri_shift (m : ℕ) :
    Summable fun r : ℕ ↦ (-1 : ℤ) ^ r • (X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + r * m) :=
  (hasSum_of_coeff_zero (· + 1) fun d r hr ↦ by
    rw [map_zsmul, coeff_X_pow]
    have : r ≤ r * (r + 1) / 2 := by rw [← mul_pred_div_two_add_self r]; omega
    simp [show d ≠ r * (r + 1) / 2 + r * m by omega]).summable

/-- Alternating triangular-number expansion
$D(X, m) = (X; X)_\infty^{-1} \sum_{r=0}^\infty (-1)^r X^{r(r+1)/2 + r m}$. -/
theorem durfeeRectSeries_X_eq_partitionSeries_mul_tsum (m : ℕ) :
    durfeeRectSeries X m = Nat.Partition.partitionSeries ℤ *
      ∑' r : ℕ, (-1 : ℤ) ^ r • (PowerSeries.X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + r * m) := by
  let R (t : ℕ) : ℤ⟦X⟧ := Nat.Partition.partitionSeries ℤ *
    ∑' r : ℕ, (-1 : ℤ) ^ r • (X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + r * t)
  have hrec_D : ∀ t : ℕ, durfeeRectSeries X t =
      Nat.Partition.partitionSeries ℤ - X ^ (t + 1) * durfeeRectSeries X (t + 1) := fun t ↦ by
    have h := durfeeRectSeries_one_sub_X t
    rw [durfeeRectSeries_one_eq_partitionSeries] at h; linear_combination -h
  have hrec_R : ∀ t : ℕ, R t = Nat.Partition.partitionSeries ℤ - X ^ (t + 1) * R (t + 1) :=
    fun t ↦ by
      simp only [R]; rw [(summable_tri_shift t).tsum_eq_zero_add]
      simp only [pow_zero, Nat.zero_mul, Nat.zero_div, add_zero, one_smul]
      rw [show (∑' j : ℕ, (-1 : ℤ) ^ (j + 1) • (X : ℤ⟦X⟧) ^ ((j + 1) * (j + 2) / 2 + (j + 1) * t)) =
          -(X : ℤ⟦X⟧) ^ (t + 1) *
            ∑' j : ℕ, (-1 : ℤ) ^ j • (X : ℤ⟦X⟧) ^ (j * (j + 1) / 2 + j * (t + 1)) by
        rw [← tsum_mul_left_series (-(X : ℤ⟦X⟧) ^ (t + 1)) (summable_tri_shift (t + 1))]
        congr 1; funext j
        have htri : (j + 1) * (j + 2) / 2 = j * (j + 1) / 2 + (j + 1) := by
          simpa [Nat.add_sub_cancel, Nat.mul_comm (j + 1) j] using
            (mul_pred_div_two_add_self (j + 1)).symm
        simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [show (j + 1) * (j + 2) / 2 + (j + 1) * t =
          (t + 1) + (j * (j + 1) / 2 + j * (t + 1)) by rw [htri]; ring, pow_add, pow_one]; ring]
      ring
  have hdvd : ∀ N t : ℕ, (X : ℤ⟦X⟧) ^ N ∣ durfeeRectSeries X t - R t := by
    intro N; induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro t; rw [show durfeeRectSeries X t - R t =
        -X ^ (t + 1) * (durfeeRectSeries X (t + 1) - R (t + 1)) by
        rw [hrec_D t, hrec_R t]; ring, neg_mul, dvd_neg, pow_succ']
      exact mul_dvd_mul (dvd_pow_self (X : ℤ⟦X⟧) (Nat.succ_ne_zero t)) (ih (t + 1))
  ext n; have h0 := X_pow_dvd_iff.mp (hdvd (n + 1) m) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

/-- Third Durfee-rectangle shift identity: $D(X, m) - D(X^2, m) = X^{m+2} D(X^2, m+1)$. -/
theorem durfeeRectSeries_X_sub_X_sq (m : ℕ) :
    durfeeRectSeries X m - durfeeRectSeries (X ^ 2) m =
      X ^ (m + 2) * durfeeRectSeries (X ^ 2) (m + 1) := by
  simpa [sq, pow_succ'] using durfeeRectSeries_sub_mul_X X m

/-- Fourth Durfee-rectangle shift identity: $D(X, m+1) - X^{m+1} D(X^2, m+1) = D(X^2, m)$. -/
theorem durfeeRectSeries_X_succ_sub (m : ℕ) :
    durfeeRectSeries X (m + 1) - X ^ (m + 1) * durfeeRectSeries (X ^ 2) (m + 1) =
      durfeeRectSeries (X ^ 2) m := by simpa [sq] using durfeeRectSeries_succ_sub_mul_X X m

/-- Combined Durfee-rectangle identity: $(1 - X) D(X^2, m) = D(X, m) - X \, D(X, m+1)$. -/
theorem one_sub_X_mul_durfeeRectSeries_X_sq (m : ℕ) :
    (1 - X) * durfeeRectSeries (X ^ 2) m =
      durfeeRectSeries X m - X * durfeeRectSeries X (m + 1) := by
  have h3 := durfeeRectSeries_X_sub_X_sq m; have h4 := durfeeRectSeries_X_succ_sub m
  rw [pow_succ' (X : ℤ⟦X⟧) (m + 1)] at h3; linear_combination -h3 + (X : ℤ⟦X⟧) * h4

private theorem vectorCrankSeries_eq_X_pow_mul_sub (k : ℤ) :
    vectorCrankSeries k = X ^ k.natAbs * durfeeRectSeries X k.natAbs -
      X ^ (k.natAbs + 1) * durfeeRectSeries X (k.natAbs + 1) := by
  set m := k.natAbs
  rw [vectorCrankSeries_eq_garvan, durfeeRectSeries_X_eq_partitionSeries_mul_tsum,
    durfeeRectSeries_X_eq_partitionSeries_mul_tsum]
  have hs0 := summable_tri_shift m; have hs1 := summable_tri_shift (m + 1)
  have hmul : ∀ c : ℤ⟦X⟧, ∀ {f : ℕ → ℤ⟦X⟧}, Summable f →
      c * (Nat.Partition.partitionSeries ℤ * ∑' r, f r) =
        Nat.Partition.partitionSeries ℤ * ∑' r, c * f r := fun c {_} hf ↦ by
    rw [tsum_mul_left_series c hf]; ring
  rw [hmul _ hs0, hmul _ hs1, ← mul_sub, ← (hs0.mul_left _).tsum_sub (hs1.mul_left _)]
  congr 2; funext r; simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  calc _ = (-1 : ℤ⟦X⟧) ^ r * X ^ (m + (r * (r + 1) / 2 + r * m)) -
          (-1 : ℤ⟦X⟧) ^ r * X ^ ((m + 1) + (r * (r + 1) / 2 + r * (m + 1))) := by
          rw [show m + (r * (r + 1) / 2 + r * m) = r * (r + 1) / 2 + (r + 1) * m by ring,
            show (m + 1) + (r * (r + 1) / 2 + r * (m + 1)) =
              (r * (r + 1) / 2 + (r + 1) * m) + (r + 1) by ring, pow_add]; ring
    _ = _ := by rw [pow_add, pow_add]; ring
private theorem vectorCrankSeries_eq_one_sub_X_mul_durfeeRectSeries (k : ℤ) :
    vectorCrankSeries k = (1 - X) * X ^ k.natAbs * durfeeRectSeries (X ^ 2) k.natAbs := by
  rw [vectorCrankSeries_eq_X_pow_mul_sub,
    show (1 - X) * X ^ k.natAbs * durfeeRectSeries (X ^ 2) k.natAbs =
      X ^ k.natAbs * ((1 - X) * durfeeRectSeries (X ^ 2) k.natAbs) by ring,
    one_sub_X_mul_durfeeRectSeries_X_sq, pow_succ]; ring

/-! ### Section 5: Andrews–Garvan crank theorem and `crankCount` `finsum` relations -/

private theorem multiset_sum_sub_const {M : Multiset ℕ} {c : ℕ} (hc : ∀ x ∈ M, c ≤ x) :
    (M.map (· - c)).sum + c * M.card = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have := hc a (Multiset.mem_cons_self a M)
    have := ih fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]; omega
private theorem multiset_sum_add_const (M : Multiset ℕ) (c : ℕ) :
    (M.map (· + c)).sum = M.sum + c * M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, Nat.mul_succ]; omega
private theorem onesCount_le_size {n : ℕ} (p : n.Partition) : onesCount p ≤ n := by
  have h : Multiset.replicate (p.parts.count 1) 1 ≤ p.parts :=
    Multiset.le_iff_count.mpr fun x ↦ by
      rw [Multiset.count_replicate]; split_ifs with hx <;> [subst hx; skip] <;> simp
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp h; have hs := congrArg Multiset.sum ht
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum,
    ← onesCount_def] at hs; omega
private theorem mk_restricted_two_le_eq {w : ℕ} (hw : 1 ≤ w) :
    PowerSeries.mk (fun a ↦ (#(Nat.Partition.restricted a (fun x ↦ 2 ≤ x ∧ x ≤ w)) : ℤ)) =
      (1 - (X : ℤ⟦X⟧)) * invQPoch w := by
  refine (isUnit_finiteQPoch w).mul_right_cancel ?_
  rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_finiteQPoch w), mul_one,
    Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun x ↦ 2 ≤ x ∧ x ≤ w),
    tprod_eq_prod (s := Finset.range w) (fun i hi ↦ by
      have hnw : ¬ i + 1 ≤ w := by rw [Finset.mem_range] at hi; omega
      simp only [hnw, and_false, ↓reduceIte]),
    finiteQPoch_eq_prod_range, ← Finset.prod_mul_distrib]
  rcases w with _ | w'
  · omega
  · rw [Finset.prod_range_succ']; have h0 : ¬ 2 ≤ 0 + 1 := by omega
    simp only [h0, false_and, ↓reduceIte, one_mul, Nat.zero_add, pow_one]
    rw [Finset.prod_eq_one (fun k hk ↦ by
      have hkw : 2 ≤ k + 1 + 1 ∧ k + 1 + 1 ≤ w' + 1 := by rw [Finset.mem_range] at hk; omega
      simp only [hkw.1, hkw.2, and_self, ↓reduceIte, pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)),
      one_mul]
private theorem coeff_onesCount_and_partsGt {w : ℕ} (hw : 1 ≤ w) (s n : ℕ) :
    coeff n ((1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ (w + (w + 1) * s) * invQPoch w * invQPoch s) =
      (#{p : n.Partition | onesCount p = w ∧ partsGtOnesCount p = s} : ℤ) := by
  have hdec : ∀ {p : n.Partition}, onesCount p = w →
      p.parts = Multiset.replicate w 1 + p.parts.filter (fun x ↦ 2 ≤ x ∧ x ≤ w) +
        p.parts.filter (w < ·) := fun {p} hpw ↦ by
    ext x; rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_filter, Multiset.count_filter]
    rcases x with _ | _ | x'
    · simp [Multiset.count_eq_zero.mpr fun h ↦ (p.parts_pos h).ne' rfl]
    · have h1 : ¬ 2 ≤ 1 := by omega
      have h2 : ¬ w < 1 := by omega
      simp only [Nat.zero_add, ↓reduceIte, h1, false_and, h2, add_zero, ← onesCount_def, hpw]
    · have h1 : 1 ≠ x' + 2 := by omega
      have h2 : 2 ≤ x' + 2 := by omega
      rcases le_or_gt (x' + 2) w with hle | hgt
      · have hnw : ¬ w < x' + 2 := by omega
        simp only [h1, h2, hle, and_self, hnw, ↓reduceIte, zero_add, add_zero]
      · have hnw : ¬ x' + 2 ≤ w := by omega
        simp only [h1, hnw, and_false, hgt, ↓reduceIte, add_zero, zero_add]
  have hsum_eq : ∀ {p : n.Partition}, onesCount p = w → partsGtOnesCount p = s →
      (p.parts.filter (fun x ↦ 2 ≤ x ∧ x ≤ w)).sum +
        ((p.parts.filter (w < ·)).map (· - w)).sum + (w + w * s) = n := fun {p} hpw hps ↦ by
    have hd := congrArg Multiset.sum (hdec hpw)
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, mul_one] at hd
    have hc : (p.parts.filter (w < ·)).card = s := by rwa [partsGtOnesCount_def, hpw] at hps
    have hsub := multiset_sum_sub_const (M := p.parts.filter (w < ·)) (c := w)
      fun y hy ↦ Nat.le_of_lt (Multiset.mem_filter.mp hy).2
    rw [hc] at hsub; omega
  rw [show (1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ (w + (w + 1) * s) * invQPoch w * invQPoch s =
      (X : ℤ⟦X⟧) ^ (w + w * s) * (((1 - X) * invQPoch w) * (X ^ s * invQPoch s)) by
      rw [show w + (w + 1) * s = (w + w * s) + s by ring, pow_add]; ring, coeff_X_pow_mul']
  split_ifs with hle
  · have hmaps : ∀ p ∈ ({p : n.Partition | onesCount p = w ∧ partsGtOnesCount p = s} : Finset _),
        ((p.parts.filter (fun x ↦ 2 ≤ x ∧ x ≤ w)).sum,
         ((p.parts.filter (w < ·)).map (· - w)).sum) ∈ Finset.antidiagonal (n - (w + w * s)) :=
      fun p hp ↦ Finset.mem_antidiagonal.mpr (by
        obtain ⟨_, hpw, hps⟩ := Finset.mem_filter.mp hp; have := hsum_eq hpw hps; omega)
    rw [coeff_mul, ← mk_restricted_two_le_eq hw, Finset.card_eq_sum_card_fiberwise hmaps,
      Nat.cast_sum]; refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_mk, coeff_pow_mul_ringInverse_finiteQPoch, ← Nat.cast_mul, ← Finset.card_product]
    congr 1; symm; refine Finset.card_bij
      (fun p hp ↦
        (⟨p.parts.filter (fun x ↦ 2 ≤ x ∧ x ≤ w),
            fun {x} hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx),
            (Prod.mk.inj (Finset.mem_filter.mp hp).2).1⟩,
         ⟨(p.parts.filter (w < ·)).map (· - w),
            fun {x} hx ↦ by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
                            have := (Multiset.mem_filter.mp hy).2; omega,
            (Prod.mk.inj (Finset.mem_filter.mp hp).2).2⟩))
      (fun p hp ↦ by
        obtain ⟨_, hpw, hps⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only; rw [Multiset.card_map]; rwa [partsGtOnesCount_def, hpw] at hps)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Nat.Partition.ext <| by
        obtain ⟨_, hpw₁, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
        obtain ⟨_, hpw₂, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1
        have h1 := congrArg (fun z ↦ z.1.parts) heq
        have h2m := congrArg (fun z ↦ z.2.parts.map (· + w)) heq
        have hid : ∀ p : n.Partition, ((p.parts.filter (w < ·)).map (· - w)).map (· + w) =
            p.parts.filter (w < ·) := fun p ↦ by
          rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun y hy ↦ by
            dsimp; have := (Multiset.mem_filter.mp hy).2; omega).trans (Multiset.map_id' _)
        dsimp only at h1 h2m; rw [hid p₁, hid p₂] at h2m; rw [hdec hpw₁, hdec hpw₂, h1, h2m])
      fun ⟨q₁, q₂⟩ hq12 ↦ ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq12
    have hq₁p := (Finset.mem_filter.mp hq₁).2; have hq₂c := (Finset.mem_filter.mp hq₂).2
    let M := Multiset.replicate w 1 + q₁.parts + q₂.parts.map (· + w)
    have hc1 : M.count 1 = w := by
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem fun h ↦ by have := (hq₁p 1 h).1; omega,
        Multiset.count_eq_zero_of_notMem fun h ↦ by
          obtain ⟨z, hz, _⟩ := Multiset.mem_map.mp h; have := q₂.parts_pos hz; omega,
        add_zero, add_zero]
    have hf1 : M.filter (fun x ↦ 2 ≤ x ∧ x ≤ w) = q₁.parts := by
      rw [Multiset.filter_add, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega,
        Multiset.filter_eq_self.mpr hq₁p, Multiset.filter_eq_nil.mpr fun x hx ↦ by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx; have := q₂.parts_pos hz; omega,
        zero_add, add_zero]
    have hf2 : M.filter (w < ·) = q₂.parts.map (· + w) := by
      rw [Multiset.filter_add, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega,
        Multiset.filter_eq_nil.mpr fun x hx ↦ by have := (hq₁p x hx).2; omega,
        Multiset.filter_eq_self.mpr fun x hx ↦ by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx; have := q₂.parts_pos hz; omega,
        zero_add, zero_add]
    have hmap_id : (q₂.parts.map (· + w)).map (· - w) = q₂.parts := by
      rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun _ _ ↦ by dsimp; omega).trans
        (Multiset.map_id' _)
    exact ⟨⟨M, fun {x} hx ↦ by
        rcases Multiset.mem_add.mp hx with h12 | h3
        · exact (Multiset.mem_add.mp h12).elim
            (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; decide) q₁.parts_pos
        · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp h3; have := q₂.parts_pos hz; omega,
      by rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
           multiset_sum_add_const, q₁.parts_sum, q₂.parts_sum, hq₂c]; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [onesCount_def]; exact hc1,
        by rw [partsGtOnesCount_def, onesCount_def]; dsimp only
           rw [hc1, hf2, Multiset.card_map, hq₂c]⟩,
        Prod.ext (by dsimp only; rw [hf1, q₁.parts_sum])
          (by dsimp only; rw [hf2, hmap_id, q₂.parts_sum])⟩,
      Prod.ext (Nat.Partition.ext hf1) (Nat.Partition.ext (by dsimp only; rw [hf2, hmap_id]))⟩
  · symm; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hpw, hps⟩; have := hsum_eq hpw hps; omega
private theorem card_mem_one_filter {Q : Multiset ℕ → Prop} [DecidablePred Q]
    (hQ : ∀ M : Multiset ℕ, Q (1 ::ₘ M) ↔ Q M) (a : ℕ) :
    #{p : (a + 1).Partition | 1 ∈ p.parts ∧ Q p.parts} = #{q : a.Partition | Q q.parts} :=
  Finset.card_bij
    (fun p hp ↦ ⟨p.parts.erase 1, fun {x} hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by
      have hs := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2.1)
      rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩)
    (fun p hp ↦ by
      obtain ⟨_, h1, hQp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hQ _).mp ((Multiset.cons_erase h1).symm ▸ hQp)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Nat.Partition.ext <| by
      have he : p₁.parts.erase 1 = p₂.parts.erase 1 := congrArg Nat.Partition.parts heq
      rw [← Multiset.cons_erase (Finset.mem_filter.mp hp₁).2.1, he,
        Multiset.cons_erase (Finset.mem_filter.mp hp₂).2.1])
    fun q hq ↦ ⟨⟨1 ::ₘ q.parts,
        fun {x} hx ↦ (Multiset.mem_cons.mp hx).elim (by rintro rfl; decide) q.parts_pos,
        by rw [Multiset.sum_cons, q.parts_sum, Nat.add_comm]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self 1 _,
        (hQ q.parts).mpr (Finset.mem_filter.mp hq).2⟩,
      Nat.Partition.ext (Multiset.erase_cons_head 1 q.parts)⟩
private theorem coeff_onesCount_zero_largestPart (m : ℕ) {n : ℕ} (hn : n ≠ 1) :
    coeff n ((1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ m * invQPoch m) =
      (#{p : n.Partition | onesCount p = 0 ∧ p.largestPart = m} : ℤ) := by
  have hcard_lg : ∀ a : ℕ, #{p : a.Partition | p.largestPart = m} =
      #{p : a.Partition | p.parts.card = m} := fun a ↦
    Finset.card_equiv ⟨Nat.Partition.conjugate, Nat.Partition.conjugate,
      Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate⟩ fun p ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk,
        Nat.Partition.card_conjugate_parts]
  rcases m with _ | _ | m''
  · rw [pow_zero, mul_one, invQPoch, finiteQPoch_zero, Ring.inverse_one, mul_one]
    rcases n with _ | _ | n'
    · rw [show ({p : Nat.Partition 0 | onesCount p = 0 ∧ p.largestPart = 0} : Finset _) =
          Finset.univ by ext p; simp, Finset.card_univ, Fintype.card_unique]; simp
    · exact absurd rfl hn
    · rw [show coeff (n' + 2) (1 - (X : ℤ⟦X⟧)) = 0 by simp [coeff_X]]; symm
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ ⟨_, hlg⟩
      exact absurd (Nat.Partition.largestPart_eq_zero_iff.mp hlg) (by omega)
  · have h1 : finiteQPoch 1 = 1 - (X : ℤ⟦X⟧) := by simp [finiteQPoch_succ]
    rw [show (1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ 1 * invQPoch 1 = X * (finiteQPoch 1 * invQPoch 1) by
        rw [← h1]; ring,
      Ring.mul_inverse_cancel _ (isUnit_finiteQPoch 1), mul_one, coeff_X]
    simp only [hn, ↓reduceIte]; symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ ⟨hw0, hlg⟩
    have hmem := (Nat.Partition.largestPart_eq_iff Nat.one_pos).mp hlg
    have : 1 ≤ onesCount p := onesCount_def p ▸ Multiset.one_le_count_iff_mem.mpr hmem.1; omega
  · set M := m'' + 2
    rw [mul_assoc, sub_mul, one_mul, map_sub, coeff_pow_mul_ringInverse_finiteQPoch, ← hcard_lg]
    rcases n with _ | n'
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, coeff_pow_mul_ringInverse_finiteQPoch, ← hcard_lg]
      have hsplit : #{p : (n' + 1).Partition | p.largestPart = M} =
          #{p : (n' + 1).Partition | onesCount p = 0 ∧ p.largestPart = M} +
            #{p : (n' + 1).Partition | 1 ∈ p.parts ∧ (M ∈ p.parts ∧ ∀ x ∈ p.parts, x ≤ M)} := by
        rw [← Finset.card_filter_add_card_filter_not
          (s := ({p : (n' + 1).Partition | p.largestPart = M} : Finset _)) (fun p ↦ 1 ∈ p.parts),
          add_comm]; congr 2 <;> ext p
        · simp [onesCount_def, Multiset.count_eq_zero, and_comm]
        · simp [Nat.Partition.largestPart_eq_iff (by omega : 0 < M), and_comm]
      have hbij := card_mem_one_filter (Q := fun S ↦ M ∈ S ∧ ∀ x ∈ S, x ≤ M)
        (fun S ↦ by simp only [Multiset.mem_cons, forall_eq_or_imp, show M ≠ 1 by omega, false_or,
          show 1 ≤ M by omega, true_and]) n'
      rw [hsplit, hbij, show #{q : n'.Partition | M ∈ q.parts ∧ ∀ x ∈ q.parts, x ≤ M} =
        #{q : n'.Partition | q.largestPart = M} by
          congr 1; ext q; simp [Nat.Partition.largestPart_eq_iff (by omega : 0 < M)]]
      push_cast; ring
private theorem durfeeCrank_term_eq (m w : ℕ) :
    ((1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ m) *
        (((X : ℤ⟦X⟧) ^ 2) ^ w * (X : ℤ⟦X⟧) ^ (w * (w + m)) * invQPoch w * invQPoch (w + m)) =
      (1 - (X : ℤ⟦X⟧)) * (X : ℤ⟦X⟧) ^ (m + 2 * w + w * (w + m)) *
        invQPoch w * invQPoch (w + m) := by rw [← pow_mul, pow_add, pow_add]; ring

/-- Andrews–Garvan crank theorem: for every integer $k$ and every $n \ne 1$, the weighted
vector-partition count $N_V(k, n)$ equals the number of ordinary partitions of $n$ with crank
$k$. -/
theorem weightedVectorCount_eq_card_crank (k : ℤ) {n : ℕ} (hn : n ≠ 1) :
    weightedVectorCount k n =
      (#(Finset.univ.filter fun p : n.Partition ↦ partitionCrank p = k) : ℤ) := by
  rw [← coeff_vectorCrankSeries, vectorCrankSeries_eq_one_sub_X_mul_durfeeRectSeries,
    durfeeRectSeries_def, ← tsum_mul_left_series _ (summable_durfeeRectTerm (X ^ 2) k.natAbs),
    coeff_tsum_of_zero n (n + 1) (fun w hw ↦ by
      have hnot : ¬ k.natAbs + 2 * w + w * (w + k.natAbs) ≤ n := by omega
      rw [durfeeCrank_term_eq, mul_comm (1 - (X : ℤ⟦X⟧)), mul_assoc, mul_assoc, coeff_X_pow_mul']
      simp only [hnot, ↓reduceIte]) ((summable_durfeeRectTerm (X ^ 2) k.natAbs).mul_left _)]
  set m := k.natAbs; rcases le_or_gt 0 k with hk0 | hkneg
  · rw [(Int.natAbs_of_nonneg hk0).symm]
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : n.Partition ↦ partitionCrank p = (m : ℤ)),
        onesCount p ∈ Finset.range (n + 1) := fun p _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (onesCount_le_size p))
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rcases w with _ | j
    · rw [durfeeCrank_term_eq, Nat.mul_zero, Nat.zero_mul, add_zero, add_zero, invQPoch,
        finiteQPoch_zero, Ring.inverse_one, mul_one, zero_add,
        coeff_onesCount_zero_largestPart m hn]
      congr 1; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hw0, hlg⟩ ↦ ⟨by rw [partitionCrank_of_onesCount_eq_zero hw0, hlg], hw0⟩,
        fun ⟨hcr, hw0⟩ ↦ ⟨hw0,
          by rw [partitionCrank_of_onesCount_eq_zero hw0] at hcr; exact_mod_cast hcr⟩⟩
    · rw [durfeeCrank_term_eq, show m + 2 * (j + 1) + (j + 1) * (j + 1 + m) =
        (j + 1) + ((j + 1) + 1) * (j + 1 + m) by ring,
        coeff_onesCount_and_partsGt (Nat.succ_pos j)]
      congr 1; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hw_eq, hgt_eq⟩ ↦ ⟨by
          rw [partitionCrank_of_onesCount_pos (hw_eq ▸ Nat.succ_pos j), hw_eq, hgt_eq]
          push_cast; ring, hw_eq⟩,
        fun ⟨hcr, hw_eq⟩ ↦ by
          rw [partitionCrank_of_onesCount_pos (hw_eq ▸ Nat.succ_pos j), hw_eq] at hcr
          exact ⟨hw_eq, by omega⟩⟩
  · rw [show k = -(m : ℤ) by rcases Int.natAbs_eq k with h | h <;> omega]
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : n.Partition ↦ partitionCrank p = -(m : ℤ)),
        partsGtOnesCount p ∈ Finset.range (n + 1) := fun p _ ↦ by
      rw [Finset.mem_range, partsGtOnesCount_def]
      exact Nat.lt_succ_of_le
        ((Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_parts_le_size p))
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [durfeeCrank_term_eq, show (1 - (X : ℤ⟦X⟧)) * X ^ (m + 2 * u + u * (u + m)) *
        invQPoch u * invQPoch (u + m) = (1 - X) * X ^ ((u + m) + (u + m + 1) * u) *
          invQPoch (u + m) * invQPoch u by
        rw [show m + 2 * u + u * (u + m) = (u + m) + (u + m + 1) * u by ring]; ring,
      coeff_onesCount_and_partsGt (by omega : 1 ≤ u + m)]
    congr 1; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hw_eq, hgt_eq⟩ ↦ ⟨by
        rw [partitionCrank_of_onesCount_pos (by omega), hw_eq, hgt_eq]; push_cast; ring, hgt_eq⟩,
      fun ⟨hcr, hgt_eq⟩ ↦ ?_⟩
    have hw_pos : 0 < onesCount p := by
      by_contra h0; rw [partitionCrank_of_onesCount_eq_zero (by omega)] at hcr; omega
    rw [partitionCrank_of_onesCount_pos hw_pos, hgt_eq] at hcr; exact ⟨by omega, hgt_eq⟩

private theorem weightedVectorCount_eq_zero_of_lt {k : ℤ} {n : ℕ} (h : n < k.natAbs) :
    weightedVectorCount k n = 0 := by
  have hnot : ¬ k.natAbs ≤ n := by omega
  rw [← coeff_vectorCrankSeries, vectorCrankSeries_eq_one_sub_X_mul_durfeeRectSeries,
    mul_comm (1 - (X : ℤ⟦X⟧)), mul_assoc, coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]
private theorem weightedVectorCount_one (k : ℤ) :
    weightedVectorCount k 1 = if k = 0 then -1 else if k.natAbs = 1 then 1 else 0 := by
  rw [← coeff_vectorCrankSeries, vectorCrankSeries_eq_one_sub_X_mul_durfeeRectSeries,
    durfeeRectSeries_def, ← tsum_mul_left_series _ (summable_durfeeRectTerm (X ^ 2) k.natAbs),
    coeff_tsum_of_zero 1 1 (fun w hw ↦ by
      have hnot : ¬ k.natAbs + 2 * w + w * (w + k.natAbs) ≤ 1 := by omega
      rw [durfeeCrank_term_eq, mul_comm (1 - (X : ℤ⟦X⟧)), mul_assoc, mul_assoc, coeff_X_pow_mul']
      simp only [hnot, ↓reduceIte]) ((summable_durfeeRectTerm (X ^ 2) k.natAbs).mul_left _),
    Finset.sum_range_one, durfeeCrank_term_eq, Nat.mul_zero, Nat.zero_mul, add_zero, add_zero,
    invQPoch, finiteQPoch_zero, Ring.inverse_one, mul_one, zero_add]
  by_cases hk0 : k = 0
  · subst hk0; simp [invQPoch, coeff_X]
  · simp only [hk0, ↓reduceIte]; by_cases hk1 : k.natAbs = 1
    · simp only [hk1, ↓reduceIte, pow_one]
      have h1 : finiteQPoch 1 = 1 - (X : ℤ⟦X⟧) := by simp [finiteQPoch_succ]
      rw [show (1 - (X : ℤ⟦X⟧)) * X * invQPoch 1 = X * (finiteQPoch 1 * invQPoch 1) by
          rw [← h1]; ring, Ring.mul_inverse_cancel _ (isUnit_finiteQPoch 1), mul_one, coeff_X]; rfl
    · have hnot : ¬ k.natAbs ≤ 1 := by omega
      simp only [hk1, ↓reduceIte]
      rw [mul_comm (1 - (X : ℤ⟦X⟧)), mul_assoc, coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]
private theorem partitionCrank_le_size {n : ℕ} (p : n.Partition) : partitionCrank p ≤ (n : ℤ) := by
  by_cases hw : onesCount p = 0
  · rw [partitionCrank_of_onesCount_eq_zero hw]; exact_mod_cast Nat.Partition.largestPart_le p
  · rw [partitionCrank_of_onesCount_pos (Nat.pos_of_ne_zero hw)]
    have hmu : partsGtOnesCount p ≤ n := by
      rw [partsGtOnesCount_def]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_parts_le_size p)
    omega

/-- Positive-crank sum identity $C_0(n) = \sum_{k > 0} N_V(k, n)$ for all $n \ge 0$. -/
theorem crankCount_zero_eq_finsum_weightedVectorCount (n : ℕ) :
    crankCount 0 n = ∑ᶠ k : ℤ, if 0 < k then weightedVectorCount k n else 0 := by
  rw [Int.finsum_eq_sum_Icc (a := 1) (b := (n : ℤ)) fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    split_ifs with hpos <;> [exact weightedVectorCount_eq_zero_of_lt (by omega); rfl]]
  by_cases hn : n = 1
  · subst hn; simp [weightedVectorCount_one]
  · have hmaps : ∀ p ∈ Finset.univ.filter (fun p : n.Partition ↦ 0 < partitionCrank p),
        partitionCrank p ∈ Finset.Icc 1 (n : ℤ) := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2, partitionCrank_le_size p⟩
    rw [crankCount_zero_of_ne_one hn, Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    simp only [hk_pos, ↓reduceIte, weightedVectorCount_eq_card_crank k hn]
    congr 1; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hk_pos, heq⟩⟩

/-- Identity $C_2(n) = N_V(0, n)$ for all $n \ge 0$. -/
theorem crankCount_two_eq_weightedVectorCount_zero (n : ℕ) :
    crankCount 2 n = weightedVectorCount 0 n := by
  by_cases hn : n = 1
  · subst hn; simp [weightedVectorCount_one]
  · rw [crankCount_two_of_ne_one hn, weightedVectorCount_eq_card_crank 0 hn]

/-- Non-negative-crank sum identity $C_1(n) = \sum_{k \ge 0} N_V(k, n)$ for all $n \ge 0$. -/
theorem crankCount_one_eq_finsum_weightedVectorCount (n : ℕ) :
    crankCount 1 n = ∑ᶠ k : ℤ, if 0 ≤ k then weightedVectorCount k n else 0 := by
  rw [Int.finsum_eq_sum_Icc (a := 0) (b := (n : ℤ)) fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    split_ifs with hnn <;> [exact weightedVectorCount_eq_zero_of_lt (by omega); rfl]]
  rw [show Finset.Icc (0 : ℤ) (n : ℤ) = insert 0 (Finset.Icc 1 (n : ℤ)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp),
    show crankCount 1 n = crankCount 2 n + crankCount 0 n by have := crankCount_two_eq_sub n; omega,
    crankCount_two_eq_weightedVectorCount_zero, crankCount_zero_eq_finsum_weightedVectorCount,
    Int.finsum_eq_sum_Icc (a := 1) (b := (n : ℤ)) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      split_ifs with hpos <;> [exact weightedVectorCount_eq_zero_of_lt (by omega); rfl]]
  simp only [le_refl, ↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.mp hk).1; simp [show 0 < k by omega, show 0 ≤ k by omega]

/-! ### Section 6: Generating functions for $C_0(n)$, $C_1(n)$, and $C_2(n)$ -/

/-- Generating function identity $\sum_{n=0}^\infty C_2(n) X^n =
\sum_{n=0}^\infty C_1(n) X^n - \sum_{n=0}^\infty C_0(n) X^n$. -/
theorem crankSeries_two_eq : crankSeries 2 = crankSeries 1 - crankSeries 0 := by
  ext n; simp [crankCount_two_eq_sub]

/-- Generating function bridge $\sum_{n=0}^\infty C_2(n) X^n = \sum_{n=0}^\infty N_V(0, n) X^n$. -/
theorem crankSeries_two_eq_vectorCrankSeries_zero : crankSeries 2 = vectorCrankSeries 0 := by
  ext n; simp [crankCount_two_eq_weightedVectorCount_zero]

private theorem crankSeries_one_eq_durfeeRectSeries : crankSeries 1 = durfeeRectSeries X 0 := by
  have hsV : Summable fun m : ℕ ↦ vectorCrankSeries (m : ℤ) :=
    (hasSum_of_coeff_zero (· + 1) fun d m hm ↦ by
      rw [coeff_vectorCrankSeries]; exact weightedVectorCount_eq_zero_of_lt (by omega)).summable
  have hsD : Summable fun m : ℕ ↦ X ^ m * durfeeRectSeries X m :=
    (hasSum_of_coeff_zero (· + 1) fun d m hm ↦ by
      have hnot : ¬ m ≤ d := by omega
      rw [coeff_X_pow_mul']; simp only [hnot, ↓reduceIte]).summable
  have htsum : crankSeries 1 = ∑' m : ℕ, vectorCrankSeries (m : ℤ) := by
    ext n; rw [coeff_crankSeries, crankCount_one_eq_finsum_weightedVectorCount,
      Int.finsum_eq_sum_Icc (a := 0) (b := (n : ℤ)) (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        split_ifs with hnn <;> [exact weightedVectorCount_eq_zero_of_lt (by omega); rfl]),
      coeff_tsum_of_zero n (n + 1) (fun m hm ↦ by
        rw [coeff_vectorCrankSeries]; exact weightedVectorCount_eq_zero_of_lt (by omega)) hsV]
    refine Finset.sum_nbij' Int.toNat (fun m ↦ (m : ℤ))
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun m _ ↦ Int.toNat_natCast m)
      fun k hk ↦ ?_
    have hk_nn : 0 ≤ k := (Finset.mem_Icc.mp hk).1; simp [hk_nn, Int.toNat_of_nonneg hk_nn]
  rw [htsum, show (fun m : ℕ ↦ vectorCrankSeries (m : ℤ)) =
      fun m : ℕ ↦ X ^ m * durfeeRectSeries X m - X ^ (m + 1) * durfeeRectSeries X (m + 1) by
      funext m; have h := vectorCrankSeries_eq_X_pow_mul_sub (m : ℤ); rwa [Int.natAbs_natCast] at h,
    hsD.tsum_sub ((summable_nat_add_iff 1).mpr hsD), hsD.tsum_eq_zero_add]
  simp [add_sub_cancel_right]

/-- Generating function for $C_1(n)$:
$\sum_{n=0}^\infty C_1(n) X^n = (X; X)_\infty^{-1} \sum_{r=0}^\infty (-1)^r X^{r(r+1)/2}$. -/
theorem crankSeries_one_eq :
    crankSeries 1 = Nat.Partition.partitionSeries ℤ *
      ∑' r : ℕ, (-1 : ℤ) ^ r • (PowerSeries.X : ℤ⟦X⟧) ^ (r * (r + 1) / 2) := by
  rw [crankSeries_one_eq_durfeeRectSeries, durfeeRectSeries_X_eq_partitionSeries_mul_tsum]; simp

/-- Generating function for $C_0(n)$:
$\sum_{n=0}^\infty C_0(n) X^n = -(X; X)_\infty^{-1} \sum_{r=0}^\infty (-1)^{r+1}
X^{(r+1)(r+2)/2}$. -/
theorem crankSeries_zero_eq :
    crankSeries 0 = -Nat.Partition.partitionSeries ℤ *
      ∑' r : ℕ, (-1 : ℤ) ^ (r + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((r + 1) * (r + 2) / 2) := by
  have h0 : crankSeries 0 = X * durfeeRectSeries X 1 := by
    have h2 := crankSeries_two_eq
    rw [crankSeries_two_eq_vectorCrankSeries_zero, crankSeries_one_eq_durfeeRectSeries,
      vectorCrankSeries_eq_X_pow_mul_sub 0] at h2
    simp only [Int.natAbs_zero, pow_zero, one_mul, zero_add, pow_one] at h2; linear_combination h2
  rw [h0, durfeeRectSeries_X_eq_partitionSeries_mul_tsum]
  calc _ = Nat.Partition.partitionSeries ℤ *
          ∑' r : ℕ, (X : ℤ⟦X⟧) * ((-1 : ℤ) ^ r • (X : ℤ⟦X⟧) ^ (r * (r + 1) / 2 + r * 1)) := by
            rw [tsum_mul_left_series _ (summable_tri_shift 1)]; ring
    _ = _ := by
          rw [neg_mul, ← mul_neg, ← tsum_neg]; congr 2; funext r
          have htri : 1 + (r * (r + 1) / 2 + r * 1) = (r + 1) * (r + 2) / 2 := by
            have h := mul_pred_div_two_add_self (r + 1)
            rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r] at h
            change r * (r + 1) / 2 + (r + 1) = (r + 1) * (r + 2) / 2 at h; omega
          simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          rw [pow_succ (-1 : ℤ⟦X⟧) r, ← htri, pow_add (X : ℤ⟦X⟧) 1, pow_one]; ring

end Papers.arxiv_2203_02061
