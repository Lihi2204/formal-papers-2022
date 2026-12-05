module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zikang Dong, Bin Wei, "A note on the large
   values of $|\zeta^{(\ell)}(1+{\rm i}t)|$", arXiv:2203.16086,
   https://arxiv.org/abs/2203.16086. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2203_16086.ResonatorMertens

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2203_16086.ResonatorSums

/-!
# Compiled-Source Intermediate Discrepancies: Counterexamples and Sharp Repairs

This module records compiling genuine-carrier counterexamples and sharp repairs for the four
intermediate steps and equations in `main.tex` (`arXiv:2203.16086`)
that require modification under the paper's standing hypotheses. Note that the headline statements
(`resonatorWeightedSum_div_card_ge`, `zetaDerivMax_ge_resonatorWeightedSum_div_card_sub`, and
`zetaDerivMax_ge_asymp`) remain true as stated and are proved unconditionally in the main modules.

## Main declarations

- `Papers.arxiv_2203_16086.one_mem_resonatorSet_notMem_bucket_biUnion`,
  `Papers.arxiv_2203_16086.resonatorSet_eq_zero_union_biUnion_bucket_sdiff`,
  `Papers.arxiv_2203_16086.resonatorWeightedSum_eq_zero_term_add_bucket_sdiff_sum`,
  `Papers.arxiv_2203_16086.resonatorWeightedSum_zero_ne_bucket_sdiff_sum`:
  omission of $\mathcal{M}_0 = \{1\}$ in the bucket partition (`main.tex:241–244, 302–304`),
  counterexample at $\ell = 0$, and exact identity/repair.
- `Papers.arxiv_2203_16086.resonatorSet_sdiff_bucket_card_ne_prod`: counterexample at
  $x = 6, b = 2, J = 2, i = 1$ to writing $\mathcal{M} \setminus \mathcal{M}_i$ for the
  prime-complement divisor set (`main.tex:313–328`).
- `Papers.arxiv_2203_16086.not_bucket_sum_eq_mul_div_at_zero`: counterexample at $i = 0$ to
  placing $i / J$ outside $\{1 + O(\dots)\}$ (`main.tex:335–338`, `\eqref{Mi}`).
- `Papers.arxiv_2203_16086.not_exists_riemann_pow_sum_relative_lower`,
  `Papers.arxiv_2203_16086.bucket_riemann_pow_sum_eventually_lt_at_param`: disproof of the
  uniform relative-error Riemann-sum step (`main.tex:347–362`) and its specialization at
  $J = \lfloor \frac{1}{2} \log_3 T \rfloor$, $\ell = \lfloor \log T / \log_2 T \rfloor$
  (`main.tex:442`).

## Source correspondence

- `main.tex`:
  - Bucket partition (`lines 241–244, 302–304`):
    `Papers.arxiv_2203_16086.resonatorWeightedSum_zero_ne_bucket_sdiff_sum`.
  - Complement factor set (`lines 313–328`):
    `Papers.arxiv_2203_16086.resonatorSet_sdiff_bucket_card_ne_prod`.
  - Equation `\eqref{Mi}` (`lines 335–338`):
    `Papers.arxiv_2203_16086.not_bucket_sum_eq_mul_div_at_zero`.
  - Riemann-sum step (`lines 347–362, 442`):
    `Papers.arxiv_2203_16086.not_exists_riemann_pow_sum_relative_lower`,
    `Papers.arxiv_2203_16086.bucket_riemann_pow_sum_eventually_lt_at_param`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2203_16086

section PartitionErratum

/-- Under all choices of $x, b, J$, $1 \in \mathcal{M}(x, b)$ is absent from
$\bigcup_{j=1}^J (\mathcal{M}_j \setminus \mathcal{M}_{j-1})$. -/
theorem one_mem_resonatorSet_notMem_bucket_biUnion (x : ℝ) (b J : ℕ) :
    1 ∈ resonatorSet x b ∧
      1 ∉ (Finset.Icc 1 J).biUnion
        (fun j ↦ resonatorBucket x b J j \ resonatorBucket x b J (j - 1)) := by
  refine ⟨one_mem_resonatorSet x b, ?_⟩
  intro hmem
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [Finset.mem_sdiff] at hj
  exact hj.2 (by rw [resonatorBucket_def]; exact one_mem_resonatorSet _ _)

/-- Exact disjoint union decomposition of $\mathcal{M}(x, b)$ including $\mathcal{M}_0 = \{1\}$
for $x \ge 1$ and $J \ge 1$. -/
theorem resonatorSet_eq_zero_union_biUnion_bucket_sdiff {x : ℝ} (hx : 1 ≤ x)
    (b : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    resonatorSet x b =
        resonatorBucket x b J 0 ∪
          (Finset.Icc 1 J).biUnion
            (fun j ↦ resonatorBucket x b J j \ resonatorBucket x b J (j - 1)) ∧
      Disjoint (resonatorBucket x b J 0)
        ((Finset.Icc 1 J).biUnion
          (fun j ↦ resonatorBucket x b J j \ resonatorBucket x b J (j - 1))) := by
  have hsub : ∀ N : ℕ,
      resonatorBucket x b J N =
        resonatorBucket x b J 0 ∪
          (Finset.Icc 1 N).biUnion
            (fun j ↦ resonatorBucket x b J j \ resonatorBucket x b J (j - 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hmono := resonatorBucket_subset_of_le hx b J (Nat.le_succ m)
      rw [hIcc, Finset.biUnion_insert, ← Finset.union_left_comm, ← ih, Nat.add_sub_cancel]
      exact (Finset.sdiff_union_of_subset hmono).symm
  refine ⟨?_, ?_⟩
  · have hJ_eq := hsub J
    rwa [resonatorBucket_self x b hJ] at hJ_eq
  · rw [resonatorBucket_zero, Finset.disjoint_singleton_left]
    exact (one_mem_resonatorSet_notMem_bucket_biUnion x b J).2

private lemma resonatorWeightedSum_eq_sum_k_local (x : ℝ) (b ℓ : ℕ) :
    resonatorWeightedSum x b ℓ =
      ∑ k ∈ resonatorSet x b,
        ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
          (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) := by
  classical
  rw [resonatorWeightedSum_def]
  have h1 : ∑ m ∈ resonatorSet x b, ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) =
      ∑ m ∈ resonatorSet x b, ∑ k ∈ resonatorSet x b,
        if k ∣ m then (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := (pos_of_mem_resonatorSet hm).ne'
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext k
      rw [Finset.mem_filter, mem_resonatorSet_iff, Nat.mem_divisors]
      exact ⟨fun ⟨hkm, _⟩ ↦ ⟨hkm.trans (mem_resonatorSet_iff.mp hm), hkm⟩,
        fun ⟨_, hkm⟩ ↦ ⟨hkm, hm_ne⟩⟩) fun _ _ ↦ rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_Icc_bucket_sdiff_telescope_local (x : ℝ) (b J : ℕ) (hx : 1 ≤ x) (f : ℕ → ℝ) :
    ∀ N : ℕ,
      (∑ j ∈ Finset.Icc 1 N,
        ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1), f k) =
      (∑ k ∈ resonatorBucket x b J N, f k) - ∑ k ∈ resonatorBucket x b J 0, f k := by
  intro N
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hsub := resonatorBucket_subset_of_le hx b J (by omega : m ≤ m + 1)
    have hsdiff := Finset.sum_sdiff_eq_sub hsub (f := f)
    simp only [Nat.add_sub_cancel] at hsdiff ⊢
    linarith

/-- Exact identity splitting the swapped sum over $\mathcal{M}_0 = \{1\}$ and the buckets
$1 \le j \le J$. -/
theorem resonatorWeightedSum_eq_zero_term_add_bucket_sdiff_sum {x : ℝ} (hx : 1 ≤ x)
    (b : ℕ) {J : ℕ} (hJ : 1 ≤ J) (ℓ : ℕ) :
    resonatorWeightedSum x b ℓ =
      (if ℓ = 0 then ((resonatorSet x b).card : ℝ) else 0) +
        ∑ j ∈ Finset.Icc 1 J,
          ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1),
            ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
              (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) := by
  let f : ℕ → ℝ := fun k ↦
    ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
      (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)
  have htel := sum_Icc_bucket_sdiff_telescope_local x b J hx f J
  rw [resonatorBucket_self x b hJ, resonatorBucket_zero] at htel
  have hM0 : ∑ k ∈ ({1} : Finset ℕ), f k =
      if ℓ = 0 then ((resonatorSet x b).card : ℝ) else 0 := by
    simp only [Finset.sum_singleton, f, Nat.cast_one, Real.log_one, div_one, one_dvd,
      Finset.filter_true]
    by_cases hℓ : ℓ = 0
    · simp [hℓ]
    · simp [hℓ, zero_pow]
  rw [resonatorWeightedSum_eq_sum_k_local, ← hM0]
  linarith

/-- For all $x \ge 1$, $b \in \mathbb{N}$, and $J \ge 1$, the $\ell = 0$ bucket-difference sum
is strictly smaller than $\mathcal{S}(x; b, 0)$ by $|\mathcal{M}(x, b)| \ge 1$. -/
theorem resonatorWeightedSum_zero_ne_bucket_sdiff_sum {x : ℝ} (hx : 1 ≤ x)
    (b : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Icc 1 J,
        ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1),
          ((Real.log (k : ℝ)) ^ 0 / (k : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) ≠
      resonatorWeightedSum x b 0 := by
  have heq := resonatorWeightedSum_eq_zero_term_add_bucket_sdiff_sum hx b hJ 0
  simp only [↓reduceIte] at heq
  have hcard_pos : (0 : ℝ) < ((resonatorSet x b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_resonatorSet x b⟩)
  linarith

end PartitionErratum

section ComplementFactorErratum

/-- Concrete counterexample under $x \ge 3$, $b \ge 1$, $J \ge 1$, $0 \le i \le J$ showing that
$\mathcal{M} \setminus \mathcal{M}_i$ does not have cardinality $\prod_{x^{i/J} < p \le x} b$
and does not factor $\mathcal{M}$ as $\mathcal{M}_i \times (\mathcal{M} \setminus \mathcal{M}_i)$.
-/
theorem resonatorSet_sdiff_bucket_card_ne_prod :
    (resonatorSet 6 2 \ resonatorBucket 6 2 2 1).card = 6 ∧
      (∏ _p ∈ resonatorPrimes 6 \ resonatorPrimes ((6 : ℝ) ^ ((1 : ℝ) / 2)), 2) = 4 ∧
      (resonatorSet 6 2 \ resonatorBucket 6 2 2 1).card ≠
        ∏ _p ∈ resonatorPrimes 6 \ resonatorPrimes ((6 : ℝ) ^ ((1 : ℝ) / 2)), 2 := by
  have hp6 : resonatorPrimes 6 = {2, 3, 5} := by
    rw [resonatorPrimes_def, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num]
    decide
  have hsqrt_lo : (2 : ℝ) ≤ (6 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_hi : (6 : ℝ) ^ ((1 : ℝ) / 2) < 3 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hfloor : ⌊(6 : ℝ) ^ ((1 : ℝ) / 2)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num [hsqrt_lo], by norm_num [hsqrt_hi]⟩
  have hpsqrt : resonatorPrimes ((6 : ℝ) ^ ((1 : ℝ) / 2)) = {2} := by
    rw [resonatorPrimes_def, hfloor]
    decide
  have hM_card : (resonatorSet 6 2).card = 8 := by
    rw [resonatorSet_card (by norm_num), hp6]
    decide
  have hM1_card : (resonatorBucket 6 2 2 1).card = 2 := by
    rw [resonatorBucket_def, Nat.cast_one, Nat.cast_ofNat, resonatorSet_card (by norm_num), hpsqrt]
    decide
  have hsub : resonatorBucket 6 2 2 1 ⊆ resonatorSet 6 2 := by
    simpa [resonatorBucket_self (6 : ℝ) 2 (by norm_num : 1 ≤ 2)] using
      resonatorBucket_subset_of_le (by norm_num : (1 : ℝ) ≤ 6) 2 2 (by norm_num : 1 ≤ 2)
  have hsdiff_card : (resonatorSet 6 2 \ resonatorBucket 6 2 2 1).card = 6 := by
    rw [Finset.card_sdiff_of_subset hsub, hM_card, hM1_card]
  have hprod_eq :
      (∏ _p ∈ resonatorPrimes 6 \ resonatorPrimes ((6 : ℝ) ^ ((1 : ℝ) / 2)), 2) = 4 := by
    rw [hp6, hpsqrt]
    decide
  refine ⟨hsdiff_card, hprod_eq, ?_⟩
  omega

end ComplementFactorErratum

section BucketAsympErratum

/-- Concrete counterexample at $i = 0$ (under $x = 3 \ge 3$, $b = 1 \ge 1$, $J = 1 \ge 1$) showing
that the factor $i / J$ cannot sit outside the $\{1 + O(\dots)\}$ bracket in the bucket sum
asymptotic. -/
theorem not_bucket_sum_eq_mul_div_at_zero (err : ℝ) :
    (∑ k ∈ resonatorBucket 3 1 1 0, (1 / (k : ℝ)) *
        (((resonatorSet 3 1).filter (fun m ↦ k ∣ m)).card : ℝ)) = 1 ∧
      ((0 : ℝ) / (1 : ℝ)) * ((resonatorSet 3 1).card : ℝ) * (1 + err) *
          Real.exp Real.eulerMascheroniConstant * Real.log 3 = 0 ∧
      (∑ k ∈ resonatorBucket 3 1 1 0, (1 / (k : ℝ)) *
          (((resonatorSet 3 1).filter (fun m ↦ k ∣ m)).card : ℝ)) ≠
        ((0 : ℝ) / (1 : ℝ)) * ((resonatorSet 3 1).card : ℝ) * (1 + err) *
          Real.exp Real.eulerMascheroniConstant * Real.log 3 := by
  have hcard : (resonatorSet 3 1).card = 1 := by
    rw [resonatorSet_card (by norm_num), one_pow]
  have hLHS : ∑ k ∈ resonatorBucket 3 1 1 0, (1 / (k : ℝ)) *
      (((resonatorSet 3 1).filter (fun m ↦ k ∣ m)).card : ℝ) = 1 := by
    simp [resonatorBucket_zero, hcard]
  have hRHS : ((0 : ℝ) / (1 : ℝ)) * ((resonatorSet 3 1).card : ℝ) * (1 + err) *
      Real.exp Real.eulerMascheroniConstant * Real.log 3 = 0 := by
    ring
  refine ⟨hLHS, hRHS, ?_⟩
  linarith

end BucketAsympErratum

section RiemannSumErratum

private lemma riemann_pow_sum_le_one_sub_inv_pow {J ℓ : ℕ} (hJ : 2 ≤ J) (hℓ : 2 ≤ ℓ) :
    (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ ≤
      2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJm1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have hterm : ∀ j ∈ Finset.Icc 1 J,
      (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ ≤ (1 - 1 / (J : ℝ)) ^ ℓ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hnn : 0 ≤ ((j : ℝ) - 1) / (J : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.1)) hJ_pos.le
    have hle : ((j : ℝ) - 1) / (J : ℝ) ≤ 1 - 1 / (J : ℝ) := by
      have hjJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.2
      have heq : 1 - 1 / (J : ℝ) = ((J : ℝ) - 1) / (J : ℝ) := by
        field_simp [hJ_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hJ_pos.le
    exact pow_le_pow_left₀ hnn hle ℓ
  have hsum_le : (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ ≤
      (1 - 1 / (J : ℝ)) ^ ℓ := by
    calc (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ
        ≤ (1 / (J : ℝ)) * ∑ _j ∈ Finset.Icc 1 J, (1 - 1 / (J : ℝ)) ^ ℓ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (1 / (J : ℝ)) * ((J : ℝ) * (1 - 1 / (J : ℝ)) ^ ℓ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ = (1 - 1 / (J : ℝ)) ^ ℓ := by field_simp [hJ_pos.ne']
  set a : ℝ := 1 / ((J : ℝ) - 1)
  have hinv_eq : 1 - 1 / (J : ℝ) = (1 + a)⁻¹ := by
    dsimp only [a]
    field_simp [hJ_pos.ne', hJm1_pos.ne']
    ring
  have hbin : ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ ℓ := by
    have hadd : (1 + a) ^ ℓ = ∑ k ∈ Finset.range (ℓ + 1), a ^ k * (ℓ.choose k : ℝ) := by
      simpa [add_comm, one_pow, mul_one] using add_pow a (1 : ℝ) ℓ
    have hmem2 : 2 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
    have hterm_le := Finset.single_le_sum
      (f := fun k ↦ a ^ k * (ℓ.choose k : ℝ)) (fun k _ ↦ by positivity) hmem2
    have hchoose2 : (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right,
        Nat.cast_div (Nat.even_mul_pred_self ℓ).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, Nat.cast_ofNat]
    rw [← hadd, hchoose2] at hterm_le
    linarith
  have ha_ge : 1 / (J : ℝ) ≤ a := div_le_div_of_nonneg_left zero_le_one hJm1_pos (by linarith)
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlow : ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (J : ℝ) ^ 2) ≤ (1 + a) ^ ℓ := by
    have hcoeff_nn : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
    calc ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (J : ℝ) ^ 2)
        = ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2) * (1 / (J : ℝ)) ^ 2 := by ring
      _ ≤ ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2) * a ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_ge 2) hcoeff_nn
      _ ≤ (1 + a) ^ ℓ := hbin
  have hlow_pos : 0 < ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (J : ℝ) ^ 2) := by
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hpow_le : (1 - 1 / (J : ℝ)) ^ ℓ ≤ 2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
    rw [hinv_eq, inv_pow, ← one_div]
    calc 1 / (1 + a) ^ ℓ
        ≤ 1 / (((ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (J : ℝ) ^ 2)) :=
          one_div_le_one_div_of_le hlow_pos hlow
      _ = 2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by rw [one_div_div]
  exact hsum_le.trans hpow_le

/-- There is no absolute constant $C \in \mathbb{R}$ for which
$\frac{1}{J} \sum_{j=1}^J (\frac{j-1}{J})^\ell \ge \frac{1}{\ell + 1}(1 - C / J)$ holds uniformly
for all $J \ge 1$ and $\ell \ge 0$. -/
theorem not_exists_riemann_pow_sum_relative_lower :
    ¬ ∃ C : ℝ, ∀ (J ℓ : ℕ), 1 ≤ J →
      (1 / ((ℓ : ℝ) + 1)) * (1 - C / (J : ℝ)) ≤
        (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ := by
  rintro ⟨C, hC⟩
  let J : ℕ := max 2 (Nat.ceil (2 * C) + 1)
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hJ1 : 1 ≤ J := by omega
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hC_le : 2 * C ≤ (J : ℝ) := by
    have h1 : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * C) + 1 : ℕ) ≤ J := le_max_right _ _
    have h3 : ((Nat.ceil (2 * C) + 1 : ℕ) : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - C / (J : ℝ) := by
    have h1 : C / (J : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hJ_pos]
      linarith
    linarith
  let ℓ : ℕ := 16 * J ^ 2 + 2
  have hℓ2 : 2 ≤ ℓ := by omega
  have hbd := hC J ℓ hJ1
  have hup := riemann_pow_sum_le_one_sub_inv_pow hJ2 hℓ2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓm1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < ℓ))
  have hℓm1_ge : 16 * (J : ℝ) ^ 2 ≤ (ℓ : ℝ) - 1 := by
    have : 16 * J ^ 2 + 1 ≤ ℓ - 1 := by omega
    have hR : ((16 * J ^ 2 + 1 : ℕ) : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
    push_cast at hR
    linarith
  have hℓ1_le : (ℓ : ℝ) + 1 ≤ 2 * (ℓ : ℝ) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    linarith
  have hup_quarter : 2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) ≤ 1 / (4 * ((ℓ : ℝ) + 1)) := by
    have hnum_le : 2 * (J : ℝ) ^ 2 * (4 * ((ℓ : ℝ) + 1)) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      calc 2 * (J : ℝ) ^ 2 * (4 * ((ℓ : ℝ) + 1))
          ≤ 2 * (J : ℝ) ^ 2 * (4 * (2 * (ℓ : ℝ))) := by gcongr
        _ = (ℓ : ℝ) * (16 * (J : ℝ) ^ 2) := by ring
        _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by gcongr
    rw [div_le_div_iff₀ (mul_pos hℓ_pos hℓm1_pos) (by positivity)]
    linarith
  have hlo_half : 1 / (2 * ((ℓ : ℝ) + 1)) ≤ (1 / ((ℓ : ℝ) + 1)) * (1 - C / (J : ℝ)) := by
    calc 1 / (2 * ((ℓ : ℝ) + 1)) = (1 / ((ℓ : ℝ) + 1)) * (1 / 2) := by
          rw [div_mul_div_comm, one_mul, mul_comm 2]
      _ ≤ (1 / ((ℓ : ℝ) + 1)) * (1 - C / (J : ℝ)) := by gcongr
  have hcontra : 1 / (2 * ((ℓ : ℝ) + 1)) ≤ 1 / (4 * ((ℓ : ℝ) + 1)) :=
    hlo_half.trans (hbd.trans (hup.trans hup_quarter))
  have hden : 4 * ((ℓ : ℝ) + 1) ≤ 2 * ((ℓ : ℝ) + 1) :=
    (one_div_le_one_div (by positivity) (by positivity)).mp hcontra
  linarith

/-- At the parameter choice $J = \lfloor \frac{1}{2} \log_3 T \rfloor$ and
$\ell = \lfloor \log T / \log_2 T \rfloor$, the bucket sum
$\frac{1}{J} \sum_{j=1}^J (\frac{j-1}{J})^\ell$ is $o(1 / (\ell + 1))$ as $T \to \infty$,
so the bucket Riemann-sum step alone cannot yield the main theorem for $\ell$ near
$(\log T) / (\log_2 T)$. -/
theorem bucket_riemann_pow_sum_eventually_lt_at_param :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      let J : ℕ := ⌊Real.log (Real.log (Real.log T)) / 2⌋₊
      let ℓ : ℕ := ⌊Real.log T / Real.log (Real.log T)⌋₊
      (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ ≤
        ε * (1 / ((ℓ : ℝ) + 1)) := by
  intro ε hε
  have hdiv_zero :
      Tendsto (fun T : ℝ ↦ 256 / (Real.log T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop)
  have hsmall : ∀ᶠ T in atTop, 256 / (Real.log T) ^ (1 / 4 : ℝ) ≤ ε :=
    hdiv_zero.eventually (Iic_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 64)), hsmall] with T hT hε_bd
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL_ge : Real.exp 64 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 64) hL_ge
  have hL2_ge : 64 ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge
  have hL2_pos : 0 < Real.log (Real.log T) := by linarith
  have hexp4_lt64 : Real.exp 4 ≤ 64 := by
    have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have he4 : Real.exp 4 < 64 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 2]
    exact he4.le
  have hL3_ge : 4 ≤ Real.log (Real.log (Real.log T)) :=
    (Real.le_log_iff_exp_le hL2_pos).mpr (hexp4_lt64.trans hL2_ge)
  let J : ℕ := ⌊Real.log (Real.log (Real.log T)) / 2⌋₊
  let ℓ : ℕ := ⌊Real.log T / Real.log (Real.log T)⌋₊
  have hJ2 : 2 ≤ J := Nat.le_floor (by norm_num; linarith)
  have hJ_le : (J : ℝ) ≤ Real.log (Real.log (Real.log T)) / 2 := Nat.floor_le (by positivity)
  have hlog_quarter : ∀ {u : ℝ}, 0 < u → Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
    intro u hu
    have hu4 : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
    have h1 : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow hu]; ring
    have h2 : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos hu4).trans (by linarith)
    linarith
  have hL2_bd : Real.log (Real.log T) ≤ 4 * (Real.log T) ^ (1 / 4 : ℝ) := hlog_quarter hL_pos
  have hL3_bd : Real.log (Real.log (Real.log T)) ≤ 4 * (Real.log T) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log T) ≤ Real.log T :=
      (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    exact (hlog_quarter hL2_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL2_pos.le h1 (by norm_num)) (by norm_num))
  have hL_ratio_ge : 4 ≤ Real.log T / Real.log (Real.log T) := by
    have hL_sqrt : 16 ≤ (Real.log T) ^ (1 / 2 : ℝ) := by
      have h1 : Real.exp 32 ≤ (Real.log T) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hL_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2 : (16 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp 32]
      exact h2.trans h1
    have hL34 : (Real.log T) ^ (3 / 4 : ℝ) =
        (Real.log T) ^ (1 / 2 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hL1 : Real.log T = (Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    rw [le_div_iff₀ hL2_pos]
    calc 4 * Real.log (Real.log T) ≤ 4 * (4 * (Real.log T) ^ (1 / 4 : ℝ)) := by gcongr
      _ = 16 * (Real.log T) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (Real.log T) ^ (1 / 2 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by gcongr
      _ = (Real.log T) ^ (3 / 4 : ℝ) := hL34.symm
      _ ≤ (Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
          have hL14_ge1 : 1 ≤ (Real.log T) ^ (1 / 4 : ℝ) := by
            have h1_le_L : (1 : ℝ) ≤ Real.log T := by
              linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 64)]
            exact Real.one_le_rpow h1_le_L (by norm_num)
          exact le_mul_of_one_le_right (by positivity) hL14_ge1
      _ = Real.log T := hL1.symm
  have hℓ2 : 2 ≤ ℓ := Nat.le_floor (by linarith)
  have hℓ_ge_half : Real.log T / (2 * Real.log (Real.log T)) ≤ (ℓ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log T / Real.log (Real.log T))
    have h1 : Real.log T / (2 * Real.log (Real.log T)) + 1 ≤
        Real.log T / Real.log (Real.log T) := by
      have heq : Real.log T / Real.log (Real.log T) -
          Real.log T / (2 * Real.log (Real.log T)) =
          (Real.log T / Real.log (Real.log T)) / 2 := by ring
      linarith
    have h2 : Real.log T / (2 * Real.log (Real.log T)) ≤ (ℓ : ℝ) := by linarith
    exact h2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓm1_ge : (ℓ : ℝ) / 2 ≤ (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    linarith
  have hℓ1_le : (ℓ : ℝ) + 1 ≤ 2 * (ℓ : ℝ) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    linarith
  have hup := riemann_pow_sum_le_one_sub_inv_pow hJ2 hℓ2
  have hmul : ((ℓ : ℝ) + 1) *
      ((1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ) ≤ ε := by
    have h1 : ((ℓ : ℝ) + 1) * (2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ≤
        2 * (Real.log (Real.log (Real.log T))) ^ 2 / (ℓ : ℝ) := by
      have hnum : ((ℓ : ℝ) + 1) * (2 * (J : ℝ) ^ 2) ≤
          (2 * (ℓ : ℝ)) * (2 * (Real.log (Real.log (Real.log T)) / 2) ^ 2) := by
        gcongr
      have hden : (ℓ : ℝ) * ((ℓ : ℝ) / 2) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by gcongr
      calc ((ℓ : ℝ) + 1) * (2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))
          = (((ℓ : ℝ) + 1) * (2 * (J : ℝ) ^ 2)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by ring
        _ ≤ ((2 * (ℓ : ℝ)) * (2 * (Real.log (Real.log (Real.log T)) / 2) ^ 2)) /
              ((ℓ : ℝ) * ((ℓ : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * (Real.log (Real.log (Real.log T))) ^ 2 / (ℓ : ℝ) := by
            field_simp [hℓ_pos.ne']
    have h2 : 2 * (Real.log (Real.log (Real.log T))) ^ 2 / (ℓ : ℝ) ≤
        256 / (Real.log T) ^ (1 / 4 : ℝ) := by
      have hL3_sq : (Real.log (Real.log (Real.log T))) ^ 2 * Real.log (Real.log T) ≤
          64 * (Real.log T) ^ (3 / 4 : ℝ) := by
        have hr34 : ((Real.log T) ^ (1 / 4 : ℝ)) ^ 2 * (Real.log T) ^ (1 / 4 : ℝ) =
            (Real.log T) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
          congr 1; norm_num
        calc (Real.log (Real.log (Real.log T))) ^ 2 * Real.log (Real.log T)
            ≤ (4 * (Real.log T) ^ (1 / 4 : ℝ)) ^ 2 * (4 * (Real.log T) ^ (1 / 4 : ℝ)) := by
              gcongr
          _ = 64 * (((Real.log T) ^ (1 / 4 : ℝ)) ^ 2 * (Real.log T) ^ (1 / 4 : ℝ)) := by ring
          _ = 64 * (Real.log T) ^ (3 / 4 : ℝ) := by rw [hr34]
      have hdiv_rpow : (Real.log T) ^ (3 / 4 : ℝ) / Real.log T =
          1 / (Real.log T) ^ (1 / 4 : ℝ) := by
        have hsplit : Real.log T = (Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hL_pos]
          norm_num
        have hr34_ne : (Real.log T) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
        have hr14_ne : (Real.log T) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
        conv_lhs => rhs; rw [hsplit]
        field_simp [hr34_ne, hr14_ne]
      calc 2 * (Real.log (Real.log (Real.log T))) ^ 2 / (ℓ : ℝ)
          ≤ 2 * (Real.log (Real.log (Real.log T))) ^ 2 /
              (Real.log T / (2 * Real.log (Real.log T))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hℓ_ge_half
        _ = 4 * ((Real.log (Real.log (Real.log T))) ^ 2 * Real.log (Real.log T)) / Real.log T := by
            field_simp [hL2_pos.ne', hL_pos.ne']
            ring
        _ ≤ 4 * (64 * (Real.log T) ^ (3 / 4 : ℝ)) / Real.log T := by gcongr
        _ = 256 * ((Real.log T) ^ (3 / 4 : ℝ) / Real.log T) := by ring
        _ = 256 / (Real.log T) ^ (1 / 4 : ℝ) := by rw [hdiv_rpow]; ring
    calc ((ℓ : ℝ) + 1) *
          ((1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ)
        ≤ ((ℓ : ℝ) + 1) * (2 * (J : ℝ) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by gcongr
      _ ≤ 2 * (Real.log (Real.log (Real.log T))) ^ 2 / (ℓ : ℝ) := h1
      _ ≤ 256 / (Real.log T) ^ (1 / 4 : ℝ) := h2
      _ ≤ ε := hε_bd
  dsimp only
  rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (ℓ : ℝ) + 1), mul_comm]
  exact hmul

end RiemannSumErratum

end Papers.arxiv_2203_16086
