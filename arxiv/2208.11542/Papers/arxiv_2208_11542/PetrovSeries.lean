module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v1), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11542.BallCubeMoments
public import Papers.arxiv_2208_11542.Defs

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Petrov–Edgeworth Partition Combinatorics, Polynomials, and Cumulant Identities

This module establishes the combinatorial, analytic, and cumulant-theoretic structure of Petrov's
Edgeworth expansion in Section 5 of Noonan and Zhigljavsky, *Improving exploration strategies in
large dimensions and rate of convergence of global random search algorithms*,
`arXiv:2208.11542v1`, under standard Lean axioms.

## Main declarations

* `petrovPartitionEquiv`, `sum_petrovPartitionEquiv_symm_eq_card`, `card_petrovPartitionSet`:
  bijection between `petrovPartitionSet ν` and `Nat.Partition ν`, part-count sum identity, and
  equality of cardinalities.
* `map_card_partition_zero_to_thirteen`, `summable_card_partition_mul_pow`,
  `hasProd_inv_one_sub_pow_partition`, `tprod_inv_one_sub_pow_eq_tsum_partition`,
  `tendsto_prod_inv_one_sub_pow_eq_tsum_partition`: exact partition values `1, 1, 2, ..., 101` for
  `0 ≤ ν ≤ 13` and Euler's infinite-product generating function on `|x| < 1`.
* `petrovPoly_one`, `petrovPoly_one_div_sqrt`, `petrovPoly_two`,
  `hasDerivAt_neg_one_pow_mul_gaussianPDFReal_mul_hermiteℝ`,
  `deriv_neg_gaussianPDFReal_mul_hermiteℝ`, `integral_cexp_mul_gaussianPDFReal_mul_hermiteℝ`,
  `integral_cexp_mul_deriv_petrovPoly`: closed-form Edgeworth polynomials `Q_{1, d}` and
  `Q_{2, d}`, Hermite–Gaussian Rodrigues formula, and Fourier–Stieltjes identity (`ν ≥ 1`).
* `petrovStdCumulant_constVec`, `counterexample_petrovStdCumulant_iid_paper_formula`:
  dimension-free i.i.d. formula for `petrovStdCumulant d δ (constVec d a) ν` and genuine-carrier
  witness for the missing `d`-scaling in `γ_ν / σ_{d, δ, U}^ν`.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v1`),
Section 5 (`\label{Petrov_section}`, lines 1208–1237): `\label{petrov_approx}` (lines 1212–1234).

## Formalization notes

In `arXiv:2208.11542v1`, Section 5 (line 1234), for constant centers `U = constVec d a` (`a = 1/2`
or `a = 3/4`) where the coordinate variables `(u_j - x_j)^2` are i.i.d., `\lambda_{\nu, d}` is
independent of `d`, equaling `coordCumulant δ a ν / (√(coordVar δ a)) ^ ν`; writing
`\gamma_\nu / \sigma_{d, \delta, U}^\nu` introduces an extra factor of `d^{-\nu / 2}`. See
`petrovStdCumulant_constVec`, `counterexample_petrovStdCumulant_iid_paper_formula`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Polynomial Set Real Filter
open scoped Topology NNReal

/-! ### 1. Bijection between `petrovPartitionSet ν` and `Nat.Partition ν` -/

/-- Part-multiplicity tuple `m ↦ Multiset.count (m.1 + 1) P.parts` of `P : Nat.Partition ν`. -/
def partitionToPetrovTuple {ν : ℕ} (P : Nat.Partition ν) : Fin ν → ℕ :=
  fun m ↦ Multiset.count (m.1 + 1) P.parts
theorem partitionToPetrovTuple_def {ν : ℕ} (P : Nat.Partition ν) :
    partitionToPetrovTuple P = fun m ↦ Multiset.count (m.1 + 1) P.parts := by rfl

@[simp]
theorem partitionToPetrovTuple_apply {ν : ℕ} (P : Nat.Partition ν) (m : Fin ν) :
    partitionToPetrovTuple P m = Multiset.count (m.1 + 1) P.parts := by rfl

private lemma parts_toFinset_subset_Icc {ν : ℕ} (P : Nat.Partition ν) :
    P.parts.toFinset ⊆ Finset.Icc 1 ν := fun _ ha ↦
  let hmem := Multiset.mem_toFinset.mp ha
  Finset.mem_Icc.mpr ⟨P.parts_pos hmem, P.le_of_mem_parts hmem⟩

private lemma sum_Icc_eq_sum_fin {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ a ∈ Finset.Icc 1 N, f a = ∑ m : Fin N, f (m.1 + 1) :=
  (Finset.sum_bij (fun (m : Fin N) _ ↦ m.1 + 1)
    (fun m _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m.1, m.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun a ha ↦ ⟨⟨a - 1, by have := Finset.mem_Icc.mp ha; omega⟩, Finset.mem_univ _,
      by dsimp; have := Finset.mem_Icc.mp ha; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_mul_count_parts_fin {ν N : ℕ} (hν : ν ≤ N) (P : Nat.Partition ν) :
    ∑ j : Fin N, (j.1 + 1) * Multiset.count (j.1 + 1) P.parts = ν := by
  have hsub : P.parts.toFinset ⊆ Finset.Icc 1 N :=
    (parts_toFinset_subset_Icc P).trans (Finset.Icc_subset_Icc_right hν)
  have hnsmul := congrArg Multiset.sum (Multiset.toFinset_sum_count_nsmul_eq P.parts)
  rw [P.parts_sum, Multiset.sum_sum] at hnsmul
  have hterm : ∀ a ∈ P.parts.toFinset,
      (Multiset.count a P.parts • ({a} : Multiset ℕ)).sum = a * Multiset.count a P.parts :=
    fun a _ ↦ by
      change Multiset.sumAddMonoidHom (Multiset.count a P.parts • ({a} : Multiset ℕ)) = _
      rw [map_nsmul]; simp [mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_subset hsub fun a _ ha ↦ by
      rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha), mul_zero],
    sum_Icc_eq_sum_fin] at hnsmul
  exact hnsmul

/-- Total part count `s = k_1 + ⋯ + k_ν = P.parts.card` of `partitionToPetrovTuple P`. -/
theorem sum_partitionToPetrovTuple_eq_card {ν : ℕ} (P : Nat.Partition ν) :
    ∑ m : Fin ν, partitionToPetrovTuple P m = P.parts.card := by
  rw [← Multiset.toFinset_sum_count_eq P.parts,
    Finset.sum_subset (parts_toFinset_subset_Icc P) fun a _ ha ↦
      Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha), sum_Icc_eq_sum_fin]
  rfl

/-- Weighted multiplicity sum `∑ m : Fin ν, (m.1 + 1) * count (m.1 + 1) P.parts = ν`. -/
theorem sum_mul_partitionToPetrovTuple_eq {ν : ℕ} (P : Nat.Partition ν) :
    ∑ m : Fin ν, (m.1 + 1) * partitionToPetrovTuple P m = ν :=
  sum_mul_count_parts_fin le_rfl P

private def petrovTupleParts {ν : ℕ} (k : Fin ν → ℕ) : Multiset ℕ :=
  ∑ m : Fin ν, Multiset.replicate (k m) (m.1 + 1)

private lemma sum_petrovTupleParts {ν : ℕ} (k : Fin ν → ℕ) :
    (petrovTupleParts k).sum = ∑ m : Fin ν, (m.1 + 1) * k m := by
  rw [petrovTupleParts, Multiset.sum_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma count_petrovTupleParts {ν : ℕ} (k : Fin ν → ℕ) (a : ℕ) :
    Multiset.count a (petrovTupleParts k) = ∑ m : Fin ν, if a = m.1 + 1 then k m else 0 := by
  change (Multiset.countAddMonoidHom a) (∑ m : Fin ν, Multiset.replicate (k m) (m.1 + 1)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Multiset.count_replicate, eq_comm]

private lemma count_petrovTupleParts_succ {ν : ℕ} (k : Fin ν → ℕ) (r : ℕ) :
    Multiset.count (r + 1) (petrovTupleParts k) = if hr : r < ν then k ⟨r, hr⟩ else 0 := by
  rw [count_petrovTupleParts]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro m _ hm
      have hne : r ≠ m.1 := fun h ↦ hm (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := m.2; omega

/-- Explicit bijection between `petrovPartitionSet ν` and integer partitions `Nat.Partition ν`. -/
def petrovPartitionEquiv (ν : ℕ) : {k // k ∈ petrovPartitionSet ν} ≃ Nat.Partition ν where
  toFun k := Nat.Partition.ofSums ν (petrovTupleParts k.1)
    ((sum_petrovTupleParts k.1).trans (mem_petrovPartitionSet.mp k.2))
  invFun P := ⟨partitionToPetrovTuple P,
    mem_petrovPartitionSet.mpr (sum_mul_partitionToPetrovTuple_eq P)⟩
  left_inv k := by
    ext m; simp only [partitionToPetrovTuple_apply]
    rw [Nat.Partition.count_ofSums_of_ne_zero _ (Nat.succ_ne_zero m.1),
      count_petrovTupleParts_succ]
    simp [m.2]
  right_inv P := by
    ext1; refine Nat.Partition.parts_eq_of_count_succ fun r ↦ ?_
    rw [Nat.Partition.count_ofSums_of_ne_zero _ (Nat.succ_ne_zero r), count_petrovTupleParts_succ]
    split_ifs with hr
    · rfl
    · exact (Multiset.count_eq_zero.mpr fun hmem ↦ by have := P.le_of_mem_parts hmem; omega).symm

/-- Parts multiset of `petrovPartitionEquiv ν k` as a sum of `Multiset.replicate`. -/
theorem petrovPartitionEquiv_apply_parts (ν : ℕ) (k : {k // k ∈ petrovPartitionSet ν}) :
    (petrovPartitionEquiv ν k).parts = ∑ m : Fin ν, Multiset.replicate (k.1 m) (m.1 + 1) := by
  dsimp only [petrovPartitionEquiv, Equiv.coe_fn_mk]
  refine Multiset.ext.mpr fun a ↦ ?_
  rcases a with _ | r
  · rw [Nat.Partition.count_ofSums_zero, ← petrovTupleParts, count_petrovTupleParts]; simp
  · exact Nat.Partition.count_ofSums_of_ne_zero _ (Nat.succ_ne_zero r)

@[simp]
theorem petrovPartitionEquiv_symm_apply (ν : ℕ) (P : Nat.Partition ν) (m : Fin ν) :
    ((petrovPartitionEquiv ν).symm P).1 m = Multiset.count (m.1 + 1) P.parts := by rfl

/-- For any partition `P : Nat.Partition ν`, `∑ m, k_m` equals `P.parts.card`. -/
theorem sum_petrovPartitionEquiv_symm_eq_card (ν : ℕ) (P : Nat.Partition ν) :
    ∑ m : Fin ν, ((petrovPartitionEquiv ν).symm P).1 m = P.parts.card :=
  sum_partitionToPetrovTuple_eq_card P

/-- `(petrovPartitionSet ν).card` equals the partition count `p(ν) = Fintype.card ν.Partition`. -/
theorem card_petrovPartitionSet (ν : ℕ) :
    (petrovPartitionSet ν).card = Fintype.card (Nat.Partition ν) := by
  simpa using Fintype.card_congr (petrovPartitionEquiv ν)

/-! ### 2. Exact partition counts `0 ≤ ν ≤ 13` and Euler's generating function -/

private lemma pentagonal_small_vals :
    pentagonal (-2) = 7 ∧ pentagonal (-1) = 2 ∧ pentagonal 1 = 1 ∧
      pentagonal 2 = 5 ∧ pentagonal 3 = 12 :=
  ⟨by have := two_mul_natCast_pentagonal (-2); omega,
   by have := two_mul_natCast_pentagonal (-1); omega,
   by have := two_mul_natCast_pentagonal 1; omega,
   by have := two_mul_natCast_pentagonal 2; omega,
   by have := two_mul_natCast_pentagonal 3; omega⟩

private lemma filter_pentagonal_eq_small {n : ℕ} (hn13 : n ≤ 13) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) =
      ({-2, -1, 1, 2, 3} : Finset ℤ).filter (fun k ↦ pentagonal k ≤ n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, hk0, hkle⟩ ↦ ⟨?_, hkle⟩, fun ⟨hmem, hkle⟩ ↦
    ⟨neg_le_and_le_of_pentagonal_le hkle,
      by rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide, hkle⟩⟩
  have h2 : k * (3 * k - 1) ≤ 26 := by have := two_mul_natCast_pentagonal k; omega
  have hlo : -2 ≤ k := by by_contra! h; nlinarith
  have hhi : k ≤ 3 := by by_contra! h; nlinarith
  omega

/-- Exact partition counts `p(0), ..., p(13) = 1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101`.
-/
theorem map_card_partition_zero_to_thirteen :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).map
        (fun ν ↦ Fintype.card (Nat.Partition ν)) =
      [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101] := by
  obtain ⟨hp_m2, hp_m1, hp1, hp2, hp3⟩ := pentagonal_small_vals
  have step (n v : ℕ) (hn1 : 1 ≤ n) (hn13 : n ≤ 13)
      (h : (if 7 ≤ n then -(Fintype.card (n - 7).Partition : ℤ) else 0) +
        (if 2 ≤ n then (Fintype.card (n - 2).Partition : ℤ) else 0) +
        (if 1 ≤ n then (Fintype.card (n - 1).Partition : ℤ) else 0) +
        (if 5 ≤ n then -(Fintype.card (n - 5).Partition : ℤ) else 0) +
        (if 12 ≤ n then (Fintype.card (n - 12).Partition : ℤ) else 0) = v) :
      Fintype.card n.Partition = v := by
    have heq : (Fintype.card n.Partition : ℤ) = v := by
      rw [Nat.Partition.card_partition_eq_sum_pentagonal hn1, filter_pentagonal_eq_small hn13,
        Finset.sum_filter]
      have hset : ({-2, -1, 1, 2, 3} : Finset ℤ) =
          insert (-2) (insert (-1) (insert 1 (insert 2 {3}))) := rfl
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hp_m2, hp_m1, hp1, hp2, hp3, ← h]
      have hs : Int.negOnePow (-2 - 1) = -1 ∧ Int.negOnePow (-1 - 1) = 1 ∧
          Int.negOnePow (1 - 1) = 1 ∧ Int.negOnePow (2 - 1) = -1 ∧
          Int.negOnePow (3 - 1) = 1 := by decide
      rcases hs with ⟨s1, s2, s3, s4, s5⟩
      rw [s1, s2, s3, s4, s5]
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
      ac_rfl
    exact_mod_cast heq
  have h0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have h1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
  have h2 := step 2 2 (by decide) (by decide) (by norm_num [h0, h1])
  have h3 := step 3 3 (by decide) (by decide) (by norm_num [h1, h2])
  have h4 := step 4 5 (by decide) (by decide) (by norm_num [h2, h3])
  have h5 := step 5 7 (by decide) (by decide) (by norm_num [h0, h3, h4])
  have h6 := step 6 11 (by decide) (by decide) (by norm_num [h1, h4, h5])
  have h7 := step 7 15 (by decide) (by decide) (by norm_num [h0, h2, h5, h6])
  have h8 := step 8 22 (by decide) (by decide) (by norm_num [h1, h3, h6, h7])
  have h9 := step 9 30 (by decide) (by decide) (by norm_num [h2, h4, h7, h8])
  have h10 := step 10 42 (by decide) (by decide) (by norm_num [h3, h5, h8, h9])
  have h11 := step 11 56 (by decide) (by decide) (by norm_num [h4, h6, h9, h10])
  have h12 := step 12 77 (by decide) (by decide) (by norm_num [h0, h5, h7, h10, h11])
  have h13 := step 13 101 (by decide) (by decide) (by norm_num [h1, h6, h8, h11, h12])
  simp only [List.map, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma sum_geom_le_inv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, u ^ k ≤ (1 - u)⁻¹ := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have heq : (u ^ M - 1) / (u - 1) = (1 - u ^ M) / (1 - u) := by
    field_simp [sub_ne_zero.mpr hu1.ne, h1mu.ne']; ring
  rw [geom_sum_eq hu1.ne, heq, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hu0 M]) h1mu.le

private lemma sum_range_card_partition_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ ν ∈ Finset.range (N + 1), (Fintype.card (Nat.Partition ν) : ℝ) * r ^ ν ≤
      Real.exp (r / (1 - r) ^ 2) := by
  let W (g : Fin N → Fin (N + 1)) : ℕ := ∑ j : Fin N, (j.1 + 1) * (g j).1
  let F (ν : ℕ) : Finset (Fin N → Fin (N + 1)) := Finset.univ.filter fun g ↦ W g = ν
  have hterm_le : ∀ ν ∈ Finset.range (N + 1),
      (Fintype.card (Nat.Partition ν) : ℝ) * r ^ ν ≤
        ∑ g ∈ F ν, ∏ j : Fin N, (r ^ (j.1 + 1)) ^ (g j).1 := by
    intro ν hν_mem
    have hν : ν ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν_mem)
    let ψ : Nat.Partition ν → (Fin N → Fin (N + 1)) := fun P j ↦
      ⟨Multiset.count (j.1 + 1) P.parts,
        Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (P.card_parts_le.trans hν))⟩
    have hψ_inj : Function.Injective ψ := by
      intro P Q hPQ; ext1; refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
      rcases lt_or_ge k N with hk | hk
      · exact congrArg Fin.val (congrFun hPQ ⟨k, hk⟩)
      · rw [Multiset.count_eq_zero.mpr fun hm ↦ by have := P.le_of_mem_parts hm; omega,
          Multiset.count_eq_zero.mpr fun hm ↦ by have := Q.le_of_mem_parts hm; omega]
    have hψ_sub : Finset.univ.image ψ ⊆ F ν := fun g hg ↦ by
      rcases Finset.mem_image.mp hg with ⟨P, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_mul_count_parts_fin hν P⟩
    have hcard : Fintype.card (Nat.Partition ν) ≤ (F ν).card :=
      (Finset.card_image_of_injective _ hψ_inj).symm.trans_le (Finset.card_le_card hψ_sub)
    have hprod_eq : ∀ g ∈ F ν, (∏ j : Fin N, (r ^ (j.1 + 1)) ^ (g j).1) = r ^ ν := fun g hg ↦ by
      simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (r ^ ·) (Finset.mem_filter.mp hg).2
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hr0 ν)
  have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint F := fun _ _ _ _ hab ↦
    Finset.disjoint_filter.mpr fun _ _ ha hb ↦ hab (ha.symm.trans hb)
  have hsum_F : ∑ ν ∈ Finset.range (N + 1), ∑ g ∈ F ν, ∏ j : Fin N, (r ^ (j.1 + 1)) ^ (g j).1 ≤
      ∏ j : Fin N, ∑ c : Fin (N + 1), (r ^ (j.1 + 1)) ^ c.1 := by
    rw [← Finset.sum_biUnion hdisj, Fintype.prod_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hr0 _) _
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hfactor (j : Fin N) :
      ∑ c : Fin (N + 1), (r ^ (j.1 + 1)) ^ c.1 ≤ Real.exp (r ^ (j.1 + 1) / (1 - r)) := by
    let u := r ^ (j.1 + 1)
    have hu0 : 0 ≤ u := pow_nonneg hr0 _
    have hu_le : u ≤ r := pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero j.1)
    have h1mu : 0 < 1 - u := by linarith
    have hfin : ∑ c : Fin (N + 1), u ^ c.1 = ∑ k ∈ Finset.range (N + 1), u ^ k :=
      Finset.sum_bij (fun (c : Fin (N + 1)) _ ↦ c.1) (fun c _ ↦ Finset.mem_range.mpr c.2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hinv : (1 - u)⁻¹ ≤ Real.exp (u / (1 - r)) := by
      have heq : (1 - u)⁻¹ = 1 + u / (1 - u) := by field_simp [h1mu.ne']; ring
      have hdiv : u / (1 - u) ≤ u / (1 - r) := div_le_div_of_nonneg_left hu0 h1mr (by linarith)
      linarith [Real.add_one_le_exp (u / (1 - r))]
    exact hfin ▸ (sum_geom_le_inv hu0 (by linarith) (N + 1)).trans hinv
  have hprod_le : (∏ j : Fin N, ∑ c : Fin (N + 1), (r ^ (j.1 + 1)) ^ c.1) ≤
      ∏ j : Fin N, Real.exp (r ^ (j.1 + 1) / (1 - r)) := by
    gcongr with j _; exact hfactor j
  have hexp_le : (∏ j : Fin N, Real.exp (r ^ (j.1 + 1) / (1 - r))) ≤
      Real.exp (r / (1 - r) ^ 2) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hexp_sum : (∑ j : Fin N, r ^ (j.1 + 1) / (1 - r)) =
        (r / (1 - r)) * ∑ k ∈ Finset.range N, r ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_bij (fun (j : Fin N) _ ↦ j.1) (fun j _ ↦ Finset.mem_range.mpr j.2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        fun j _ ↦ by rw [pow_succ']; ring
    rw [hexp_sum]
    refine (mul_le_mul_of_nonneg_left (sum_geom_le_inv hr0 hr1 N)
      (div_nonneg hr0 h1mr.le)).trans_eq ?_
    field_simp [h1mr.ne']
  exact (Finset.sum_le_sum hterm_le).trans (hsum_F.trans (hprod_le.trans hexp_le))

/-- Absolute summability of Euler's partition series `∑ ν, p(ν) x ^ ν` on `|x| < 1`. -/
theorem summable_card_partition_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun ν : ℕ ↦ (Fintype.card (Nat.Partition ν) : ℝ) * x ^ ν) := by
  have hnorm : Summable (fun ν : ℕ ↦ (Fintype.card (Nat.Partition ν) : ℝ) * |x| ^ ν) :=
    summable_of_sum_range_le (c := Real.exp (|x| / (1 - |x|) ^ 2)) (fun _ ↦ by positivity)
      fun N ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ by positivity).trans (sum_range_card_partition_mul_pow_le (abs_nonneg x) hx N)
  refine Summable.of_norm_bounded hnorm fun ν ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma tsum_partition_mul_eulerFunction_eq_one {x : ℝ} (hx : |x| < 1) :
    (∑' ν : ℕ, (Fintype.card (Nat.Partition ν) : ℝ) * x ^ ν) * eulerFunction x = 1 := by
  let f (n : ℕ) : ℝ := (Fintype.card n.Partition : ℝ) * x ^ n
  let g (n : ℕ) : ℝ := (PowerSeries.pentagonalSeries ℝ).coeff n * x ^ n
  have hf_norm : Summable (fun n ↦ ‖f n‖) := (summable_card_partition_mul_pow hx).norm
  have hg_norm : Summable (fun n ↦ ‖g n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (abs_nonneg x) hx)
    by_cases hn : n ∈ Set.range pentagonal
    · rcases hn with ⟨k, rfl⟩
      dsimp only [g]
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    · simp [g, PowerSeries.coeff_pentagonalSeries_eq_zero ℝ hn]
  have heuler : eulerFunction x = ∑' n, g n :=
    (hasSum_eulerFunction_pentagonalSeries (by simpa [Real.norm_eq_abs] using hx)).tsum_eq.symm
  rw [heuler, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm]
  have hanti (n : ℕ) :
      (∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) = if n = 0 then 1 else 0 := by
    have hcoeff : ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 =
        ((Nat.Partition.partitionSeries ℝ * PowerSeries.pentagonalSeries ℝ).coeff n) * x ^ n := by
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Nat.Partition.coeff_partitionSeries]
      dsimp only [f, g]
      rw [mul_mul_mul_comm, ← pow_add, Finset.mem_antidiagonal.mp hkl]
    rw [hcoeff, Nat.Partition.partitionSeries_mul_pentagonalSeries ℝ, PowerSeries.coeff_one]
    split_ifs with hn0 <;> simp [hn0]
  simp_rw [hanti]
  exact tsum_ite_eq 0 1

/-- Euler's infinite product `HasProd` identity
`∏_{k ≥ 0} (1 - x ^ (k + 1))⁻¹ = ∑_{ν ≥ 0} p(ν) x ^ ν` for `|x| < 1`. -/
theorem hasProd_inv_one_sub_pow_partition {x : ℝ} (hx : |x| < 1) :
    HasProd (fun k : ℕ ↦ (1 - x ^ (k + 1))⁻¹)
      (∑' ν : ℕ, (Fintype.card (Nat.Partition ν) : ℝ) * x ^ ν) := by
  have hmul := tsum_partition_mul_eulerFunction_eq_one hx
  have he_ne : eulerFunction x ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  have hinv : (eulerFunction x)⁻¹ = ∑' ν : ℕ, (Fintype.card (Nat.Partition ν) : ℝ) * x ^ ν :=
    (eq_inv_of_mul_eq_one_left hmul).symm
  have hp := hasProd_eulerFunction (x := x) (by simpa [Real.norm_eq_abs] using hx)
  rw [← hinv, HasProd]
  simpa only [Function.comp_def, Finset.prod_inv_distrib] using
    (continuousAt_inv₀ he_ne).tendsto.comp hp

/-- `tprod` form of Euler's partition generating function on `|x| < 1`. -/
theorem tprod_inv_one_sub_pow_eq_tsum_partition {x : ℝ} (hx : |x| < 1) :
    (∏' k : ℕ, (1 - x ^ (k + 1))⁻¹) =
      ∑' ν : ℕ, (Fintype.card (Nat.Partition ν) : ℝ) * x ^ ν :=
  (hasProd_inv_one_sub_pow_partition hx).tprod_eq

/-- Partial-product limit `lim_{M → ∞} ∏_{k = 1}^M (1 - x ^ k)⁻¹ = ∑_{ν = 0}^∞ p(ν) x ^ ν`
for `|x| < 1`. -/
theorem tendsto_prod_inv_one_sub_pow_eq_tsum_partition {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Icc 1 M, (1 - x ^ k)⁻¹) atTop
      (𝓝 (∑' ν : ℕ, (Fintype.card (Nat.Partition ν) : ℝ) * x ^ ν)) := by
  refine (hasProd_inv_one_sub_pow_partition hx).tendsto_prod_nat.congr fun M ↦ ?_
  exact Finset.prod_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      by have := Finset.mem_Icc.mp hm; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### 3. Explicit Petrov polynomials `Q_{1, d}`, `Q_{2, d}`, Rodrigues & Fourier–Stieltjes -/

private lemma eval_hermiteℝ_small (t : ℝ) :
    (TauCeti.hermiteℝ 0).eval t = 1 ∧ (TauCeti.hermiteℝ 1).eval t = t ∧
      (TauCeti.hermiteℝ 2).eval t = t ^ 2 - 1 ∧
      (TauCeti.hermiteℝ 3).eval t = t ^ 3 - 3 * t ∧
      (TauCeti.hermiteℝ 5).eval t = t ^ 5 - 10 * t ^ 3 + 15 * t := by
  have hrec (n : ℕ) : (TauCeti.hermiteℝ (n + 2)).eval t =
      t * (TauCeti.hermiteℝ (n + 1)).eval t -
        ((n + 1 : ℕ) : ℝ) * (TauCeti.hermiteℝ n).eval t := by
    simp only [TauCeti.eval_hermiteℝ, Polynomial.hermite_add_two, map_sub, map_mul, aeval_X,
      nsmul_eq_mul, map_natCast]
  have h0 : (TauCeti.hermiteℝ 0).eval t = 1 := by simp [TauCeti.eval_hermiteℝ, hermite_zero]
  have h1 : (TauCeti.hermiteℝ 1).eval t = t := by simp [TauCeti.eval_hermiteℝ]
  have h2 : (TauCeti.hermiteℝ 2).eval t = t ^ 2 - 1 := by rw [hrec 0, h1, h0]; norm_num; ring
  have h3 : (TauCeti.hermiteℝ 3).eval t = t ^ 3 - 3 * t := by rw [hrec 1, h2, h1]; push_cast; ring
  have h4 : (TauCeti.hermiteℝ 4).eval t = t ^ 4 - 6 * t ^ 2 + 3 := by
    rw [hrec 2, h3, h2]; push_cast; ring
  have h5 : (TauCeti.hermiteℝ 5).eval t = t ^ 5 - 10 * t ^ 3 + 15 * t := by
    rw [hrec 3, h4, h3]; push_cast; ring
  exact ⟨h0, h1, h2, h3, h5⟩

/-- Explicit closed form of the first Petrov–Edgeworth polynomial `Q_{1, d}(t)`. -/
theorem petrovPoly_one (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    petrovPoly d δ U 1 t =
      -gaussianPDFReal 0 1 t * (t ^ 2 - 1) * (petrovStdCumulant d δ U 3 / 6) := by
  have hset : petrovPartitionSet 1 = {fun _ : Fin 1 ↦ 1} := by
    ext k
    simp only [mem_petrovPartitionSet, Finset.mem_singleton, Fin.sum_univ_one, Fin.val_zero]
    exact ⟨fun hk ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; omega,
      fun hk ↦ by rw [hk]; simp⟩
  have hf : (1 : ℕ).factorial = 1 ∧ (3 : ℕ).factorial = 6 := by decide
  rw [petrovPoly_def, hset, Finset.sum_singleton]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, Fin.val_zero, zero_add]
  rw [show 1 + 2 * 1 - 1 = 2 from rfl, (eval_hermiteℝ_small t).2.2.1, hf.1, hf.2]
  push_cast; ring

/-- Scaled first Petrov–Edgeworth correction `Q_{1, d}(t) / √d` in terms of
`ballSqThirdCentralMoment` (`1 ≤ d`, `0 < δ`). -/
theorem petrovPoly_one_div_sqrt {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    petrovPoly d δ U 1 t / √(d : ℝ) =
      -gaussianPDFReal 0 1 t * (t ^ 2 - 1) *
        (ballSqThirdCentralMoment d δ U / (6 * (ballSqStd d δ U) ^ 3)) := by
  have hsqd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [petrovPoly_one, petrovStdCumulant_three_eq d hδ U]
  field_simp [hsqd_ne, (ballSqStd_pos hd hδ U).ne']

/-- Explicit closed form of the second Petrov–Edgeworth polynomial `Q_{2, d}(t)`. -/
theorem petrovPoly_two (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    petrovPoly d δ U 2 t =
      -gaussianPDFReal 0 1 t *
        ((t ^ 3 - 3 * t) * (petrovStdCumulant d δ U 4 / 24) +
          (t ^ 5 - 10 * t ^ 3 + 15 * t) * (petrovStdCumulant d δ U 3 ^ 2 / 72)) := by
  let k₀ : Fin 2 → ℕ := ![0, 1]
  let k₁ : Fin 2 → ℕ := ![2, 0]
  have hne : k₀ ≠ k₁ := fun h ↦ by have := congrFun h 0; simp [k₀, k₁] at this
  have hset : petrovPartitionSet 2 = {k₀, k₁} := by
    ext k
    simp only [mem_petrovPartitionSet, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one]
    refine ⟨fun hk ↦ ?_, fun hk ↦ by rcases hk with rfl | rfl <;> simp [k₀, k₁]⟩
    rcases (by omega : (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 2 ∧ k 1 = 0)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [k₀, h0, h1]
    · right; ext i; fin_cases i <;> simp [k₁, h0, h1]
  have hk00 : k₀ 0 = 0 := rfl
  have hk01 : k₀ 1 = 1 := rfl
  have hk10 : k₁ 0 = 2 := rfl
  have hk11 : k₁ 1 = 0 := rfl
  have hf : (0 : ℕ).factorial = 1 ∧ (1 : ℕ).factorial = 1 ∧ (2 : ℕ).factorial = 2 ∧
      (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 := by decide
  rcases hf with ⟨hf0, hf1, hf2, hf3, hf4⟩
  rw [petrovPoly_def, hset, Finset.sum_pair hne]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, hk00, hk01, hk10,
    hk11, zero_add]
  rw [show 2 + 2 * 1 - 1 = 3 from rfl, show 2 + 2 * (2 + 0) - 1 = 5 from rfl,
    (eval_hermiteℝ_small t).2.2.2.1, (eval_hermiteℝ_small t).2.2.2.2, hf0, hf1, hf2, hf3, hf4]
  push_cast; ring

/-- Hermite–Gaussian Rodrigues derivative formula:
`d/dx [(-1)^m φ(x) H_m(x)] = (-1)^(m + 1) φ(x) H_{m + 1}(x)`. -/
theorem hasDerivAt_neg_one_pow_mul_gaussianPDFReal_mul_hermiteℝ (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ (-1 : ℝ) ^ m * gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x)
      ((-1 : ℝ) ^ (m + 1) * gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (m + 1)).eval t) t := by
  have hφ : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t :=
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).congr_deriv (by simp)
  have hH : HasDerivAt (fun x : ℝ ↦ (TauCeti.hermiteℝ m).eval x)
      (aeval t (derivative (hermite m))) t := by
    rw [show (fun x : ℝ ↦ (TauCeti.hermiteℝ m).eval x) = fun x : ℝ ↦ aeval x (hermite m)
      from funext (TauCeti.eval_hermiteℝ m)]
    exact (hermite m).hasDerivAt_aeval t
  have hrec : aeval t (hermite (m + 1)) =
      t * aeval t (hermite m) - aeval t (derivative (hermite m)) := by
    rw [hermite_succ, map_sub, map_mul, aeval_X]
  refine ((hφ.const_mul ((-1 : ℝ) ^ m)).mul hH).congr_deriv ?_
  rw [TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ, hrec, pow_succ]
  ring

/-- Single-step derivative `d/dx [-φ(x) H_m(x)] = φ(x) H_{m + 1}(x)`. -/
theorem hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ -gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x)
      (gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (m + 1)).eval t) t := by
  have h := (hasDerivAt_neg_one_pow_mul_gaussianPDFReal_mul_hermiteℝ m t).const_mul
    (-(-1 : ℝ) ^ m)
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hfun : (fun x ↦ -(-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * gaussianPDFReal 0 1 x *
      (TauCeti.hermiteℝ m).eval x)) =
      fun x ↦ -gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x := by
    ext x; linear_combination -gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x * hsq
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [pow_succ]
  linear_combination gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (m + 1)).eval t * hsq

/-- `deriv` form of `hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ`. -/
theorem deriv_neg_gaussianPDFReal_mul_hermiteℝ (m : ℕ) (t : ℝ) :
    deriv (fun x ↦ -gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x) t =
      gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (m + 1)).eval t :=
  (hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ m t).deriv

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]
  fun_prop

private lemma integrable_gaussianPDFReal_mul_hermiteℝ (m : ℕ) :
    Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t) := by
  have heq : (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t) =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (aeval t (hermite m) * Real.exp (-(t ^ 2 / 2))) := by
    ext t; rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.eval_hermiteℝ]; ring
  rw [heq]
  exact (TauCeti.integrable_aeval_mul_gaussian (hermite m)).const_mul _

private lemma integrable_cexp_mul_gaussianPDFReal_mul_hermiteℝ (m : ℕ) (ξ : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      ((gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t : ℝ) : ℂ)) := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      ((gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t : ℝ) : ℂ)) := by
    have hG := continuous_gaussianPDFReal_zero_one
    have hH : Continuous (fun t : ℝ ↦ (TauCeti.hermiteℝ m).eval t) :=
      (TauCeti.hermiteℝ m).continuous
    fun_prop
  refine (integrable_gaussianPDFReal_mul_hermiteℝ m).norm.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- Fourier transform of the Hermite–Gaussian function `φ(t) H_m(t)`:
`∫_{ℝ} e^{i ξ t} φ(t) H_m(t) dt = (i ξ)^m e^{-ξ^2 / 2}` for all `m : ℕ` and `ξ : ℝ`. -/
theorem integral_cexp_mul_gaussianPDFReal_mul_hermiteℝ (m : ℕ) (ξ : ℝ) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        ((gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ m).eval t : ℝ) : ℂ) =
      (Complex.I * (ξ : ℂ)) ^ m * Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
  induction m with
  | zero =>
    have h0 (t : ℝ) : (TauCeti.hermiteℝ 0).eval t = 1 := (eval_hermiteℝ_small t).1
    simp_rw [h0, mul_one, pow_zero, one_mul]
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) ξ
    rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at hcf
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)).trans
      (hcf.trans (by simp))
    rw [Complex.real_smul, mul_comm]; congr 2; ring
  | succ m ih =>
    let u (x : ℝ) : ℂ := Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))
    let v (x : ℝ) : ℂ := ((-gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)
    let f' (x : ℝ) : ℂ := -(Complex.I * (ξ : ℂ)) *
        (u x * ((gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)) +
      u x * ((gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ (m + 1)).eval x : ℝ) : ℂ)
    have hderiv (x : ℝ) : HasDerivAt (fun y ↦ u y * v y) (f' x) x := by
      have hu : HasDerivAt u (u x * (Complex.I * (ξ : ℂ))) x :=
        ((Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ξ : ℂ))).cexp).congr_deriv
          (by dsimp [u]; ring)
      have hv := (hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ m x).ofReal_comp
      exact (hu.mul hv).congr_deriv (by dsimp [v, f']; push_cast; ring)
    have hf_int : Integrable (fun y ↦ u y * v y) := by
      have heq : (fun y ↦ u y * v y) = fun y ↦
          -(u y * ((gaussianPDFReal 0 1 y * (TauCeti.hermiteℝ m).eval y : ℝ) : ℂ)) := by
        ext y; dsimp [u, v]; push_cast; ring
      exact heq ▸ (integrable_cexp_mul_gaussianPDFReal_mul_hermiteℝ m ξ).neg
    have hm_int := integrable_cexp_mul_gaussianPDFReal_mul_hermiteℝ m ξ
    have hm1_int := integrable_cexp_mul_gaussianPDFReal_mul_hermiteℝ (m + 1) ξ
    have hzero : ∫ x : ℝ, f' x = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable hderiv ((hm_int.const_mul _).add hm1_int)
        hf_int
    rw [show f' = _ from rfl, integral_add (hm_int.const_mul _) hm1_int,
      integral_const_mul] at hzero
    have heq_int : ∫ x : ℝ, u x *
          ((gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ (m + 1)).eval x : ℝ) : ℂ) =
        (Complex.I * (ξ : ℂ)) * ∫ x : ℝ, u x *
          ((gaussianPDFReal 0 1 x * (TauCeti.hermiteℝ m).eval x : ℝ) : ℂ) := by
      linear_combination hzero
    dsimp only [u] at heq_int
    rw [heq_int, ih]; ring

/-- Fourier–Stieltjes cumulant identity for Petrov's `ν`-th Edgeworth polynomial (`1 ≤ ν`):
`∫_{ℝ} e^{i ξ t} Q'_{ν, d}(t) dt` reproduces the `ν`-th homogeneous cumulant polynomial
multiplying `e^{-ξ^2 / 2}`. -/
theorem integral_cexp_mul_deriv_petrovPoly (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d))
    {ν : ℕ} (hν : 1 ≤ ν) (ξ : ℝ) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        ((deriv (petrovPoly d δ U ν) t : ℝ) : ℂ) =
      Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
        ∑ k ∈ petrovPartitionSet ν,
          ∏ m : Fin ν,
            (1 / ((k m).factorial : ℝ) : ℂ) *
              ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ) : ℂ) *
                (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m := by
  let coeff (k : Fin ν → ℕ) : ℝ :=
    ∏ m : Fin ν, (1 / ((k m).factorial : ℝ)) *
      (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℝ)) ^ k m
  have hderiv_poly (t : ℝ) : deriv (petrovPoly d δ U ν) t =
      ∑ k ∈ petrovPartitionSet ν,
        gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (ν + 2 * ∑ m : Fin ν, k m)).eval t *
          coeff k := by
    have hfun : petrovPoly d δ U ν = fun x ↦
        ∑ k ∈ petrovPartitionSet ν,
          (-gaussianPDFReal 0 1 x *
            (TauCeti.hermiteℝ (ν + 2 * (∑ m : Fin ν, k m) - 1)).eval x) * coeff k := by
      ext x; rw [petrovPoly_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [coeff]; ring
    have hd : HasDerivAt (petrovPoly d δ U ν)
        (∑ k ∈ petrovPartitionSet ν,
          gaussianPDFReal 0 1 t * (TauCeti.hermiteℝ (ν + 2 * ∑ m : Fin ν, k m)).eval t *
            coeff k) t := by
      rw [hfun]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hsub : ν + 2 * (∑ m : Fin ν, k m) - 1 + 1 = ν + 2 * ∑ m : Fin ν, k m := by omega
      simpa only [hsub] using
        (hasDerivAt_neg_gaussianPDFReal_mul_hermiteℝ
          (ν + 2 * (∑ m : Fin ν, k m) - 1) t).mul_const (coeff k)
    exact hd.deriv
  have hrewrite : (fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      ((deriv (petrovPoly d δ U ν) t : ℝ) : ℂ)) = fun t : ℝ ↦
        ∑ k ∈ petrovPartitionSet ν, (coeff k : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
            ((gaussianPDFReal 0 1 t *
              (TauCeti.hermiteℝ (ν + 2 * ∑ m : Fin ν, k m)).eval t : ℝ) : ℂ)) := by
    ext t; rw [hderiv_poly t]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrewrite, integral_finsetSum _ fun k _ ↦
    (integrable_cexp_mul_gaussianPDFReal_mul_hermiteℝ _ ξ).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul, integral_cexp_mul_gaussianPDFReal_mul_hermiteℝ]
  have hdeg : ν + 2 * ∑ m : Fin ν, k m = ∑ m : Fin ν, (m.1 + 3) * k m := by
    calc ν + 2 * ∑ m : Fin ν, k m
        = (∑ m : Fin ν, (m.1 + 1) * k m) + ∑ m : Fin ν, 2 * k m := by
          rw [mem_petrovPartitionSet.mp hk, Finset.mul_sum]
      _ = ∑ m : Fin ν, ((m.1 + 1) * k m + 2 * k m) := Finset.sum_add_distrib.symm
      _ = ∑ m : Fin ν, (m.1 + 3) * k m := Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hdeg, ← Finset.prod_pow_eq_pow_sum]
  dsimp [coeff]; push_cast
  have hprod : (∏ m : Fin ν, (1 / ((k m).factorial : ℂ)) *
        (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℂ)) ^ k m) *
      (∏ m : Fin ν, (Complex.I * (ξ : ℂ)) ^ ((m.1 + 3) * k m)) =
      ∏ m : Fin ν, (1 / ((k m).factorial : ℂ)) *
        ((petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℂ)) *
          (Complex.I * (ξ : ℂ)) ^ (m.1 + 3)) ^ k m := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [pow_mul, mul_assoc, ← mul_pow]
  calc _ = Complex.exp (-((ξ : ℂ) ^ 2 / 2)) *
          ((∏ m : Fin ν, (1 / ((k m).factorial : ℂ)) *
            (petrovStdCumulant d δ U (m.1 + 3) / ((m.1 + 3).factorial : ℂ)) ^ k m) *
            ∏ m : Fin ν, (Complex.I * (ξ : ℂ)) ^ ((m.1 + 3) * k m)) := by ring
    _ = _ := by rw [hprod]

/-! ### 4. i.i.d. specialization for `U = constVec d a` and scaling discrepancy -/

/-- For a constant center `constVec d a` and `0 < δ`,
`ballSqStd d δ (constVec d a) = √d * √(coordVar δ a)`. -/
theorem ballSqStd_constVec (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ballSqStd d δ (constVec d a) = √(d : ℝ) * √(coordVar δ a) := by
  rw [ballSqStd_def, ballSqVar_eq_sum d hδ]
  simp only [constVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact Real.sqrt_mul (Nat.cast_nonneg d) _

/-- Repaired dimension-free i.i.d. formula for `petrovStdCumulant d δ (constVec d a) ν` (`1 ≤ d`,
`0 < δ`): `λ_{ν, d} = coordCumulant δ a ν / (√(coordVar δ a)) ^ ν`, independent of `d`. -/
theorem petrovStdCumulant_constVec {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (ν : ℕ) :
    petrovStdCumulant d δ (constVec d a) ν = coordCumulant δ a ν / (√(coordVar δ a)) ^ ν := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [petrovStdCumulant_def, ballSqStd_constVec d hδ a, mul_pow]
  simp only [constVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hnum : (d : ℝ) ^ (((ν : ℝ) - 2) / 2) * (d : ℝ) = (d : ℝ) ^ ((ν : ℝ) / 2) := by
    rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring
  have hden : (√(d : ℝ)) ^ ν = (d : ℝ) ^ ((ν : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; ring
  have hd_rpow_ne : (d : ℝ) ^ ((ν : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  rw [hden, show (d : ℝ) ^ (((ν : ℝ) - 2) / 2) /
      ((d : ℝ) ^ ((ν : ℝ) / 2) * (√(coordVar δ a)) ^ ν) * ((d : ℝ) * coordCumulant δ a ν) =
    ((d : ℝ) ^ (((ν : ℝ) - 2) / 2) * (d : ℝ)) * coordCumulant δ a ν /
      ((d : ℝ) ^ ((ν : ℝ) / 2) * (√(coordVar δ a)) ^ ν) by ring, hnum,
    mul_div_mul_left _ _ hd_rpow_ne]

/-- Dimension invariance of `petrovStdCumulant` along `constVec d a` for `1 ≤ d₁, d₂` (`δ > 0`),
covering in particular `a = 1 / 2` and `a = 3 / 4`. -/
theorem petrovStdCumulant_constVec_indep_of_dim {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (ν : ℕ) :
    petrovStdCumulant d₁ δ (constVec d₁ a) ν = petrovStdCumulant d₂ δ (constVec d₂ a) ν := by
  rw [petrovStdCumulant_constVec hd₁ hδ a ν, petrovStdCumulant_constVec hd₂ hδ a ν]

/-- Genuine-carrier witness at `d = 10`, `δ = 1`, `U = constVec 10 (1 / 2)`, and `ν = 3` showing
that `petrovStdCumulant` differs from `coordCumulant 1 (1 / 2) 3 / (ballSqStd 10 1 U) ^ 3` by a
factor of `10 ^ (3 / 2) ≠ 1`. -/
theorem counterexample_petrovStdCumulant_iid_paper_formula :
    petrovStdCumulant 10 1 (constVec 10 (1 / 2)) 3 ≠
      coordCumulant 1 (1 / 2) 3 / (ballSqStd 10 1 (constVec 10 (1 / 2))) ^ 3 := by
  rw [petrovStdCumulant_constVec (by decide) zero_lt_one (1 / 2) 3,
    ballSqStd_constVec 10 zero_lt_one (1 / 2), mul_pow]
  have hc3 : coordCumulant 1 (1 / 2) 3 = 1 / 3780 := by
    rw [coordCumulant_three_eq zero_lt_one (1 / 2), coordCentralMoment_three_one_half]
  have hstd_pos : 0 < (√(coordVar 1 (1 / 2))) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (coordVar_pos zero_lt_one (1 / 2))) 3
  have h10_gt : 1 < (√(10 : ℝ)) ^ 3 :=
    one_lt_pow₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
      (by decide)
  intro heq
  rw [hc3] at heq
  norm_num only [Nat.cast_ofNat] at heq
  have hne : (√(coordVar 1 (1 / 2))) ^ 3 ≠ 0 := hstd_pos.ne'
  have hne10 : (√(10 : ℝ)) ^ 3 ≠ 0 := (lt_trans zero_lt_one h10_gt).ne'
  rw [div_eq_div_iff hne (mul_ne_zero hne10 hne)] at heq
  nlinarith

end Papers.arxiv_2208_11542
