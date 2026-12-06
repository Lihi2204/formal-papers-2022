module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.GlaisherBijection

/-!
# Coprime Glaisher Bijection and Mixed-Radix Arithmetic Decompositions

Formalization of Section 4.1 (`\label{sec:coprime}`, lines 285–299) and Section 4.2.1 Lemma 4.2
(`\label{lem:decomposition}`, lines 302–338) of Isaac Konan, *The arithmetical combinatorics of
$k,l$-regular partitions*, `arXiv:2207.12366` (`main.tex`),
under standard Lean axioms:

* **Coprime restriction and bijection**: `dvd_mul_pow_iff_of_coprime`,
  `forall_div_pow_mod_eq_zero_iff`, `glaisherBijection_mem_regularPartitions_iff`,
  `glaisherRestrictedCoprimeEquiv`, `card_regularPartitions_eq_card_restricted_not_dvd`,
  `coprimeBijection`, `sameBaseBijection`, `coprimeBijection_eq_sameBaseBijection`.
* **Mixed-radix and non-multiple decompositions**: `prefixProd`, `mixedRadixEquiv`,
  `intNotDvdEquiv`, `existsUnique_int_mul_prefixProd`, `int_compl_multiples_eq_iUnion`,
  `pairwise_disjoint_int_nonmultiples`, `natNotDvdEquiv`, `existsUnique_nat_mul_prefixProd`,
  `sum_Icc_filter_not_dvd_prod`, `partitionOfFreq`, `sum_Icc_filter_not_dvd_eq_weight`.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition

/-! ### Coprime Glaisher Restriction and Bijection -/

/-- By Gauss's lemma, when `k` and `l` are coprime, `l` divides `i * k ^ u` if and only if `l`
divides `i`. -/
theorem dvd_mul_pow_iff_of_coprime {k l : ℕ} (hcop : Nat.Coprime k l) (i u : ℕ) :
    l ∣ i * k ^ u ↔ l ∣ i :=
  ⟨fun h ↦ (hcop.symm.pow_right u).dvd_of_dvd_mul_right h,
    fun h ↦ dvd_mul_of_dvd_left h (k ^ u)⟩

/-- For `2 ≤ k`, all base-`k` digits `(m / k ^ u) % k` vanish if and only if `m = 0`. -/
theorem forall_div_pow_mod_eq_zero_iff {k m : ℕ} (hk2 : 2 ≤ k) :
    (∀ u, (m / k ^ u) % k = 0) ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun hm u ↦ by simp [hm]⟩
  have hlt : m < k ^ (m + 1) :=
    (Nat.lt_succ_self m).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk2 (m + 1)))
  have hsum := sum_div_pow_mod_mul_pow hlt
  simp only [h, zero_mul, Finset.sum_const_zero] at hsum
  exact hsum.symm

/-- For `0 < k` and `Nat.Coprime k l`, the image of a `k`-regular partition `p` under
`glaisherBijection n k hk` is `(l, k)`-regular if and only if no part of `p` is divisible by
`l`. -/
theorem glaisherBijection_mem_regularPartitions_iff {n k l : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime k l) (p : {p : Partition n // p ∈ restricted n (¬ k ∣ ·)}) :
    (glaisherBijection n k hk p).1 ∈ regularPartitions n l k ↔
      p.1 ∈ restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i) := by
  by_cases hk2 : 2 ≤ k
  · rw [regularPartitions_def, Finset.mem_inter, and_iff_left (glaisherBijection n k hk p).2]
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp_k : ∀ i ∈ p.1.parts, ¬ k ∣ i := by
      simpa only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] using p.2
    refine ⟨fun hq i hi ↦ ⟨hp_k i hi, fun hli ↦ ?_⟩, fun hp j hj hlj ↦ ?_⟩
    · have hcnt_ne : p.1.parts.count i ≠ 0 := (Multiset.count_pos.mpr hi).ne'
      have hex : ∃ u, (p.1.parts.count i / k ^ u) % k ≠ 0 := by
        by_contra! hall
        exact hcnt_ne ((forall_div_pow_mod_eq_zero_iff hk2).mp hall)
      obtain ⟨u, hu⟩ := hex
      have hq_mem : i * k ^ u ∈ (glaisherBijection n k hk p).1.parts := by
        rw [← Multiset.count_pos, count_glaisherBijection_apply hk hk2 p (hp_k i hi) u]
        exact Nat.pos_of_ne_zero hu
      exact hq (i * k ^ u) hq_mem ((dvd_mul_pow_iff_of_coprime hcop i u).mpr hli)
    · have hj_pos : 0 < j := (glaisherBijection n k hk p).1.parts_pos hj
      set iu := factorBasePow k j
      have hmul : iu.1 * k ^ iu.2 = j := factorBasePow_fst_mul_pow k j
      have hi_nd : ¬ k ∣ iu.1 := not_dvd_factorBasePow_fst hk2 hj_pos
      have hdig_pos : 0 < (p.1.parts.count iu.1 / k ^ iu.2) % k := by
        rw [← count_glaisherBijection_apply hk hk2 p hi_nd iu.2, hmul]
        exact Multiset.count_pos.mpr hj
      have hi_mem : iu.1 ∈ p.1.parts :=
        Multiset.count_pos.mp (Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hdig_pos)
      exact (hp iu.1 hi_mem).2 ((dvd_mul_pow_iff_of_coprime hcop iu.1 iu.2).mp (hmul.symm ▸ hlj))
  · obtain rfl : k = 1 := by omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (glaisherBijection 0 1 hk p).1 = default := Subsingleton.elim _ _
      have h2 : p.1 = default := Subsingleton.elim _ _
      rw [h1, h2]
      simp [regularPartitions_zero, restricted, partition_zero_parts]
    · exfalso
      have hne : p.1.parts ≠ 0 := fun hz ↦ by
        have hs := p.1.parts_sum; simp [hz] at hs; omega
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      exact (Finset.mem_filter.mp p.2).2 i hi (one_dvd i)

/-- Drop the second divisibility condition in `restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i)`. -/
theorem mem_restricted_left_of_and {n k l : ℕ} {p : Partition n}
    (hp : p ∈ restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i)) : p ∈ restricted n (¬ k ∣ ·) := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact fun i hi ↦ (hp i hi).1

/-- Every `(l, k)`-regular partition belongs to `countRestricted n k`. -/
theorem mem_countRestricted_of_regularPartitions {n l k : ℕ} {q : Partition n}
    (hq : q ∈ regularPartitions n l k) : q ∈ countRestricted n k := by
  rw [regularPartitions_def, Finset.mem_inter] at hq
  exact hq.2

/-- Explicit restriction of the Glaisher bijection `\Phi_k` (`0 < k`, `Nat.Coprime k l`) to a
bijection between partitions of `n` into parts divisible neither by `k` nor by `l` and
`(l, k)`-regular partitions of `n`. -/
noncomputable def glaisherRestrictedCoprimeEquiv (n k l : ℕ) (hk : 0 < k)
    (hcop : Nat.Coprime k l) :
    {p : Partition n // p ∈ restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i)} ≃
      {q : Partition n // q ∈ regularPartitions n l k} where
  toFun p :=
    ⟨(glaisherBijection n k hk ⟨p.1, mem_restricted_left_of_and p.2⟩).1,
      (glaisherBijection_mem_regularPartitions_iff hk hcop
        ⟨p.1, mem_restricted_left_of_and p.2⟩).mpr p.2⟩
  invFun q :=
    let p' := (glaisherBijection n k hk).symm ⟨q.1, mem_countRestricted_of_regularPartitions q.2⟩
    ⟨p'.1, (glaisherBijection_mem_regularPartitions_iff hk hcop p').mp
      (by dsimp only [p']; rw [Equiv.apply_symm_apply]; exact q.2)⟩
  left_inv p := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val
      ((glaisherBijection n k hk).symm_apply_apply ⟨p.1, mem_restricted_left_of_and p.2⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val
      ((glaisherBijection n k hk).apply_symm_apply
        ⟨q.1, mem_countRestricted_of_regularPartitions q.2⟩)

@[simp]
theorem glaisherRestrictedCoprimeEquiv_apply_val (n k l : ℕ) (hk : 0 < k)
    (hcop : Nat.Coprime k l)
    (p : {p : Partition n // p ∈ restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i)}) :
    (glaisherRestrictedCoprimeEquiv n k l hk hcop p).1 =
      (glaisherBijection n k hk ⟨p.1, mem_restricted_left_of_and p.2⟩).1 := by
  dsimp [glaisherRestrictedCoprimeEquiv]; rfl

@[simp]
theorem glaisherRestrictedCoprimeEquiv_symm_apply_val (n k l : ℕ) (hk : 0 < k)
    (hcop : Nat.Coprime k l) (q : {q : Partition n // q ∈ regularPartitions n l k}) :
    ((glaisherRestrictedCoprimeEquiv n k l hk hcop).symm q).1 =
      ((glaisherBijection n k hk).symm
        ⟨q.1, mem_countRestricted_of_regularPartitions q.2⟩).1 := by
  dsimp [glaisherRestrictedCoprimeEquiv]; rfl

/-- For `0 < k` and `Nat.Coprime k l`, `(l, k)`-regular partitions of `n` are equinumerous with
partitions of `n` into parts divisible neither by `k` nor by `l`. -/
theorem card_regularPartitions_eq_card_restricted_not_dvd (n : ℕ) {k l : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime k l) :
    (regularPartitions n l k).card = (restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i)).card := by
  rw [← Fintype.card_coe (regularPartitions n l k),
    ← Fintype.card_coe (restricted n (fun i ↦ ¬ k ∣ i ∧ ¬ l ∣ i))]
  exact Fintype.card_congr (glaisherRestrictedCoprimeEquiv n k l hk hcop).symm

/-- Explicit weight-preserving bijection `\Phi_k \circ \Phi_l^{-1}` between `(k, l)`-regular and
`(l, k)`-regular partitions of `n` when `0 < k`, `0 < l`, and `Nat.Coprime k l`. -/
noncomputable def coprimeBijection (n k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hcop : Nat.Coprime k l) :
    {p : Partition n // p ∈ regularPartitions n k l} ≃
      {q : Partition n // q ∈ regularPartitions n l k} :=
  ((glaisherRestrictedCoprimeEquiv n l k hl hcop.symm).symm.trans
    (Equiv.subtypeEquivRight fun p ↦ by
      simp only [restricted, Finset.mem_filter, and_comm])).trans
    (glaisherRestrictedCoprimeEquiv n k l hk hcop)

/-- Underlying partition of `coprimeBijection n k l hk hl hcop p` as `\Phi_k(\Phi_l^{-1}(p))`. -/
theorem coprimeBijection_apply_val (n k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hcop : Nat.Coprime k l) (p : {p : Partition n // p ∈ regularPartitions n k l}) :
    (coprimeBijection n k l hk hl hcop p).1 =
      (glaisherBijection n k hk
        ⟨((glaisherBijection n l hl).symm
            ⟨p.1, mem_countRestricted_of_regularPartitions p.2⟩).1,
          mem_restricted_left_of_and (l := l) (by
            have h := ((glaisherRestrictedCoprimeEquiv n l k hl hcop.symm).symm p).2
            rw [glaisherRestrictedCoprimeEquiv_symm_apply_val] at h
            simpa only [restricted, Finset.mem_filter, and_comm] using h)⟩).1 := by
  dsimp [coprimeBijection, glaisherRestrictedCoprimeEquiv]; rfl

/-- Symmetry of `coprimeBijection`: the inverse of `\Phi_k \circ \Phi_l^{-1}` is
`\Phi_l \circ \Phi_k^{-1}`. -/
@[simp]
theorem coprimeBijection_symm (n k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hcop : Nat.Coprime k l) :
    (coprimeBijection n k l hk hl hcop).symm = coprimeBijection n l k hl hk hcop.symm := by
  ext1 p
  apply Subtype.ext
  dsimp [coprimeBijection, glaisherRestrictedCoprimeEquiv]
  rfl

/-- Trivial identity equivalence between `(k, l)`-regular and `(l, k)`-regular partitions when
`k = l`. -/
@[expose] def sameBaseBijection (n : ℕ) {k l : ℕ} (hkl : k = l) :
    {p : Partition n // p ∈ regularPartitions n k l} ≃
      {q : Partition n // q ∈ regularPartitions n l k} :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [hkl]

@[simp]
theorem sameBaseBijection_apply_val (n : ℕ) {k l : ℕ} (hkl : k = l)
    (p : {p : Partition n // p ∈ regularPartitions n k l}) :
    (sameBaseBijection n hkl p).1 = p.1 :=
  rfl

@[simp]
theorem sameBaseBijection_rfl (n k : ℕ) :
    sameBaseBijection n (rfl : k = k) = Equiv.refl _ :=
  rfl

@[simp]
theorem sameBaseBijection_symm (n : ℕ) {k l : ℕ} (hkl : k = l) :
    (sameBaseBijection n hkl).symm = sameBaseBijection n hkl.symm := by
  subst hkl
  rfl

/-- Whenever both `k = l` and `Nat.Coprime k l` hold (namely `k = l = 1`), `coprimeBijection` and
`sameBaseBijection` coincide. -/
theorem coprimeBijection_eq_sameBaseBijection (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k = l) (hcop : Nat.Coprime k l) :
    coprimeBijection n k l hk hl hcop = sameBaseBijection n hkl := by
  subst hkl
  have hk1 : k = 1 := by rwa [Nat.Coprime, Nat.gcd_self] at hcop
  subst hk1
  ext1 p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subtype.ext (Subsingleton.elim _ _)
  · exact absurd p.2 (by simp [regularPartitions_one_left hn 1])

/-! ### Prefix Products and Mixed-Radix Bijection -/

/-- Prefix product `∏_{u < j} d_u` of a finite factor tuple `d : Fin t → ℕ`, equal to `1` at the
empty prefix. -/
@[expose] def prefixProd {t : ℕ} (d : Fin t → ℕ) (j : Fin t) : ℕ :=
  ∏ u ∈ Finset.univ.filter (· < j), d u

/-- Definitional unfolding for `Papers.arxiv_2207_12366.prefixProd`. -/
theorem prefixProd_def {t : ℕ} (d : Fin t → ℕ) (j : Fin t) :
    prefixProd d j = ∏ u ∈ Finset.univ.filter (· < j), d u :=
  rfl

/-- When all factors `d j` are positive, every prefix product `prefixProd d j` is positive. -/
theorem prefixProd_pos {t : ℕ} {d : Fin t → ℕ} (hd : ∀ j, 0 < d j) (j : Fin t) :
    0 < prefixProd d j :=
  Finset.prod_pos fun u _ ↦ hd u

@[simp]
theorem prefixProd_zero {t : ℕ} (d : Fin (t + 1) → ℕ) : prefixProd d 0 = 1 := by
  rw [prefixProd_def]
  convert Finset.prod_empty
  ext u
  simp

/-- Recursive step for `prefixProd` along `Fin.succ`:
`prefixProd d j.succ = d 0 * prefixProd (d ∘ Fin.succ) j`. -/
theorem prefixProd_succ {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin t) :
    prefixProd d j.succ = d 0 * prefixProd (fun u ↦ d u.succ) j := by
  rw [prefixProd_def, prefixProd_def]
  have hset : Finset.univ.filter (· < j.succ) =
      insert (0 : Fin (t + 1)) ((Finset.univ.filter (· < j)).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [Fin.succ_pos]
    · intro u
      simp [Fin.succ_lt_succ_iff]
  rw [hset, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

/-- Every `d j * prefixProd d j` divides `∏ u, d u`. -/
theorem mul_prefixProd_dvd_prod {t : ℕ} (d : Fin t → ℕ) (j : Fin t) :
    d j * prefixProd d j ∣ ∏ u : Fin t, d u := by
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  rw [prefixProd_def, ← Finset.prod_insert hnot]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

/-- Whenever `j₁ < j₂`, `d j₁ * prefixProd d j₁` divides `prefixProd d j₂`. -/
theorem mul_prefixProd_dvd_prefixProd_of_lt {t : ℕ} (d : Fin t → ℕ) {j₁ j₂ : Fin t}
    (hlt : j₁ < j₂) : d j₁ * prefixProd d j₁ ∣ prefixProd d j₂ := by
  have hnot : j₁ ∉ Finset.univ.filter (· < j₁) := by simp
  rw [prefixProd_def, prefixProd_def, ← Finset.prod_insert hnot]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun u hu ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with rfl | hu
  · exact hlt
  · exact hu.trans hlt

private theorem sum_digit_mul_prefixProd_lt {t : ℕ} (d : Fin t → ℕ)
    (β : (j : Fin t) → Fin (d j)) :
    ∑ j : Fin t, (β j).1 * prefixProd d j < ∏ j : Fin t, d j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, prefixProd_zero, mul_one]
    have htail : ∑ u : Fin t, (β u.succ).1 * prefixProd d u.succ =
        d 0 * ∑ u : Fin t, (β u.succ).1 * prefixProd (fun w ↦ d w.succ) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [prefixProd_succ, Nat.mul_left_comm]
    rw [htail]
    have ih' := ih (fun w ↦ d w.succ) (fun w ↦ β w.succ)
    calc (β 0).1 + d 0 * ∑ u : Fin t, (β u.succ).1 * prefixProd (fun w ↦ d w.succ) u
        < d 0 + d 0 * ∑ u : Fin t, (β u.succ).1 * prefixProd (fun w ↦ d w.succ) u :=
          Nat.add_lt_add_right (β 0).2 _
      _ = d 0 * (∑ u : Fin t, (β u.succ).1 * prefixProd (fun w ↦ d w.succ) u + 1) := by ring
      _ ≤ d 0 * ∏ u : Fin t, d u.succ := Nat.mul_le_mul_left (d 0) ih'

private theorem div_prefixProd_mod_sum {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (β : (j : Fin t) → Fin (d j)) (j : Fin t) :
    ((∑ u : Fin t, (β u).1 * prefixProd d u) / prefixProd d j) % d j = (β j).1 := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    rw [Fin.sum_univ_succ, prefixProd_zero, mul_one]
    have htail : ∑ u : Fin t, (β u.succ).1 * prefixProd d u.succ =
        d 0 * ∑ u : Fin t, (β u.succ).1 * prefixProd (fun w ↦ d w.succ) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [prefixProd_succ, Nat.mul_left_comm]
    rw [htail]
    refine Fin.cases ?_ ?_ j
    · rw [prefixProd_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (β 0).2]
    · intro u
      rw [prefixProd_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (hd 0),
        Nat.div_eq_of_lt (β 0).2, zero_add]
      exact ih (fun w ↦ d w.succ) (fun w ↦ hd w.succ) (fun w ↦ β w.succ) u

private theorem sum_div_prefixProd_mod_mul {t : ℕ} (d : Fin t → ℕ) {n : ℕ}
    (hn : n < ∏ j : Fin t, d j) :
    ∑ j : Fin t, ((n / prefixProd d j) % d j) * prefixProd d j = n := by
  induction t generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.lt_one_iff] at hn
    simp [hn]
  | succ t ih =>
    rw [Fin.prod_univ_succ] at hn
    rw [Fin.sum_univ_succ, prefixProd_zero, Nat.div_one, mul_one]
    have hdiv : n / d 0 < ∏ u : Fin t, d u.succ := Nat.div_lt_of_lt_mul hn
    have htail : ∑ u : Fin t, ((n / prefixProd d u.succ) % d u.succ) * prefixProd d u.succ =
        d 0 * ∑ u : Fin t,
          (((n / d 0) / prefixProd (fun w ↦ d w.succ) u) % d u.succ) *
            prefixProd (fun w ↦ d w.succ) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [prefixProd_succ, ← Nat.div_div_eq_div_mul, Nat.mul_left_comm]
    rw [htail, ih (fun w ↦ d w.succ) hdiv]
    exact Nat.mod_add_div n (d 0)

/-- Mixed-radix equivalence between digit tuples `((j : Fin t) → Fin (d j))` and
`Fin (∏ j, d j)` when `∀ j, 0 < d j`, mapping `β` to `∑ j, β_j * prefixProd d j` and extracting
digit `j` as `(n / prefixProd d j) % d j`. -/
def mixedRadixEquiv {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) :
    ((j : Fin t) → Fin (d j)) ≃ Fin (∏ j, d j) where
  toFun β := ⟨∑ j : Fin t, (β j).1 * prefixProd d j, sum_digit_mul_prefixProd_lt d β⟩
  invFun n j := ⟨(n.1 / prefixProd d j) % d j, Nat.mod_lt _ (hd j)⟩
  left_inv β := by ext j; exact div_prefixProd_mod_sum d hd β j
  right_inv n := by ext; exact sum_div_prefixProd_mod_mul d n.2

@[simp, grind =]
theorem mixedRadixEquiv_apply {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (β : (j : Fin t) → Fin (d j)) :
    (mixedRadixEquiv d hd β : ℕ) = ∑ j : Fin t, (β j).1 * prefixProd d j := by
  dsimp [mixedRadixEquiv]

@[simp, grind =]
theorem mixedRadixEquiv_symm_apply {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (n : Fin (∏ j, d j)) (j : Fin t) :
    ((mixedRadixEquiv d hd).symm n j : ℕ) = (n.1 / prefixProd d j) % d j := by
  dsimp [mixedRadixEquiv]

/-! ### Disjoint-Union Decomposition of Non-Multiples (`ℤ` and `ℕ`) -/

private def prefixProdUpto {t : ℕ} (d : Fin t → ℕ) (m : ℕ) : ℕ :=
  ∏ u ∈ Finset.univ.filter (fun u : Fin t ↦ u.1 < m), d u

private theorem prefixProdUpto_zero {t : ℕ} (d : Fin t → ℕ) : prefixProdUpto d 0 = 1 := by
  simp [prefixProdUpto]

private theorem prefixProdUpto_self {t : ℕ} (d : Fin t → ℕ) :
    prefixProdUpto d t = ∏ u : Fin t, d u := by
  rw [prefixProdUpto]; congr 1; ext u; simp

private theorem prefixProdUpto_coe {t : ℕ} (d : Fin t → ℕ) (j : Fin t) :
    prefixProdUpto d j.1 = prefixProd d j :=
  rfl

private theorem prefixProdUpto_succ {t : ℕ} (d : Fin t → ℕ) (j : Fin t) :
    prefixProdUpto d (j.1 + 1) = d j * prefixProd d j := by
  have hset : Finset.univ.filter (fun u : Fin t ↦ u.1 < j.1 + 1) =
      insert j (Finset.univ.filter (· < j)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
    omega
  rw [prefixProdUpto, hset, Finset.prod_insert (by simp), prefixProd_def]

private theorem int_not_dvd_prod_of_not_dvd {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (j : Fin t) {γ : ℤ} (hγ : ¬ (d j : ℤ) ∣ γ) :
    ¬ ((∏ u : Fin t, d u : ℕ) : ℤ) ∣ γ * (prefixProd d j : ℤ) := by
  intro hdvd
  obtain ⟨k, hk⟩ := mul_prefixProd_dvd_prod d j
  rw [hk, Nat.cast_mul, Nat.cast_mul] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hp_ne : (prefixProd d j : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (prefixProd_pos hd j).ne'
  exact hγ ⟨(k : ℤ) * q, mul_right_cancel₀ hp_ne (by linarith)⟩

private theorem int_mul_prefixProd_unique {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    {j₁ j₂ : Fin t} {γ₁ γ₂ : ℤ} (hγ₁ : ¬ (d j₁ : ℤ) ∣ γ₁) (hγ₂ : ¬ (d j₂ : ℤ) ∣ γ₂)
    (heq : γ₁ * (prefixProd d j₁ : ℤ) = γ₂ * (prefixProd d j₂ : ℤ)) :
    j₁ = j₂ ∧ γ₁ = γ₂ := by
  have hlt_absurd : ∀ {a b : Fin t} {α β : ℤ}, a < b → ¬ (d a : ℤ) ∣ α →
      α * (prefixProd d a : ℤ) = β * (prefixProd d b : ℤ) → False := by
    intro a b α β hab hα hab_eq
    obtain ⟨k, hk⟩ := mul_prefixProd_dvd_prefixProd_of_lt d hab
    rw [hk, Nat.cast_mul, Nat.cast_mul] at hab_eq
    have hp_ne : (prefixProd d a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (prefixProd_pos hd a).ne'
    exact hα ⟨β * (k : ℤ), mul_right_cancel₀ hp_ne (by linarith)⟩
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact False.elim (hlt_absurd hlt hγ₁ heq)
    · rfl
    · exact False.elim (hlt_absurd hgt hγ₂ heq.symm)
  subst hj
  exact ⟨rfl, mul_right_cancel₀ (Nat.cast_ne_zero.mpr (prefixProd_pos hd j₁).ne') heq⟩

private def intNotDvdToFun {t : ℕ} (d : Fin t → ℕ)
    (i : {i : ℤ // ¬ ((∏ j, d j : ℕ) : ℤ) ∣ i}) : Σ j : Fin t, {γ : ℤ // ¬ (d j : ℤ) ∣ γ} :=
  have hex : ∃ m, ¬ ((prefixProdUpto d m : ℕ) : ℤ) ∣ i.1 :=
    ⟨t, by simpa only [prefixProdUpto_self] using i.2⟩
  let m := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
    Nat.find_spec hex (by simp [m, h0, prefixProdUpto_zero])
  have hm_le : m ≤ t := Nat.find_min' hex (by simpa only [prefixProdUpto_self] using i.2)
  let j : Fin t := ⟨m - 1, by omega⟩
  have hdvd_prev : ((prefixProd d j : ℕ) : ℤ) ∣ i.1 := by
    rw [← prefixProdUpto_coe]
    exact Decidable.not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
  have hndvd_next : ¬ ((d j * prefixProd d j : ℕ) : ℤ) ∣ i.1 := by
    rw [← prefixProdUpto_succ, show j.1 + 1 = m from Nat.sub_add_cancel hm_pos]
    exact Nat.find_spec hex
  ⟨j, ⟨i.1 / (prefixProd d j : ℤ), fun ⟨q, hq⟩ ↦ hndvd_next ⟨q, by
    have hmul : (i.1 / (prefixProd d j : ℤ)) * (prefixProd d j : ℤ) = i.1 :=
      Int.ediv_mul_cancel hdvd_prev
    rw [Nat.cast_mul, ← hmul, hq]
    ring⟩⟩⟩

private theorem intNotDvdToFun_mul {t : ℕ} (d : Fin t → ℕ)
    (i : {i : ℤ // ¬ ((∏ j, d j : ℕ) : ℤ) ∣ i}) :
    (intNotDvdToFun d i).2.1 * (prefixProd d (intNotDvdToFun d i).1 : ℤ) = i.1 := by
  dsimp only [intNotDvdToFun]
  set hex : ∃ m, ¬ ((prefixProdUpto d m : ℕ) : ℤ) ∣ i.1 :=
    ⟨t, by simpa only [prefixProdUpto_self] using i.2⟩
  set m := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
    Nat.find_spec hex (by simp [m, h0, prefixProdUpto_zero])
  have hm_le : m ≤ t := Nat.find_min' hex (by simpa only [prefixProdUpto_self] using i.2)
  let j : Fin t := ⟨m - 1, by omega⟩
  exact Int.ediv_mul_cancel (by
    rw [← prefixProdUpto_coe]
    exact Decidable.not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)))

/-- Disjoint-union decomposition of integer non-multiples
`\mathbb{Z} \setminus d\mathbb{Z} \simeq \bigsqcup_{j=1}^t \{γ \in \mathbb{Z} : d_j \nmid γ\}`
via the inverse `(j, γ) ↦ γ * prefixProd d j`. -/
def intNotDvdEquiv {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) :
    {i : ℤ // ¬ ((∏ j, d j : ℕ) : ℤ) ∣ i} ≃ Σ j : Fin t, {γ : ℤ // ¬ (d j : ℤ) ∣ γ} where
  toFun := intNotDvdToFun d
  invFun x := ⟨x.2.1 * (prefixProd d x.1 : ℤ), int_not_dvd_prod_of_not_dvd d hd x.1 x.2.2⟩
  left_inv i := Subtype.ext (intNotDvdToFun_mul d i)
  right_inv := by
    rintro ⟨j, ⟨γ, hγ⟩⟩
    let i : {i : ℤ // ¬ ((∏ u, d u : ℕ) : ℤ) ∣ i} :=
      ⟨γ * (prefixProd d j : ℤ), int_not_dvd_prod_of_not_dvd d hd j hγ⟩
    obtain ⟨hj, hγ_eq⟩ :=
      int_mul_prefixProd_unique d hd (intNotDvdToFun d i).2.2 hγ (intNotDvdToFun_mul d i)
    rcases hx : intNotDvdToFun d i with ⟨j', ⟨γ', hγ'⟩⟩
    rw [hx] at hj hγ_eq; dsimp only at hj hγ_eq; subst hj hγ_eq; rfl

@[simp, grind =]
theorem intNotDvdEquiv_symm_apply {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (x : Σ j : Fin t, {γ : ℤ // ¬ (d j : ℤ) ∣ γ}) :
    ((intNotDvdEquiv d hd).symm x).1 = x.2.1 * (prefixProd d x.1 : ℤ) := by
  dsimp [intNotDvdEquiv]

/-- Reconstruction identity `(intNotDvdEquiv d hd i).2.1 * prefixProd d _ = i.1`. -/
theorem intNotDvdEquiv_apply_mul {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (i : {i : ℤ // ¬ ((∏ j, d j : ℕ) : ℤ) ∣ i}) :
    (intNotDvdEquiv d hd i).2.1 * (prefixProd d (intNotDvdEquiv d hd i).1 : ℤ) = i.1 := by
  have h := congrArg Subtype.val ((intNotDvdEquiv d hd).symm_apply_apply i)
  rwa [intNotDvdEquiv_symm_apply] at h

/-- Every integer `i` not divisible by `∏ j, d j` decomposes uniquely as `γ * prefixProd d j`
with `j : Fin t` and `¬ (d j : ℤ) ∣ γ`. -/
theorem existsUnique_int_mul_prefixProd {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) {i : ℤ}
    (hi : ¬ ((∏ j, d j : ℕ) : ℤ) ∣ i) :
    ∃! x : Σ j : Fin t, {γ : ℤ // ¬ (d j : ℤ) ∣ γ}, x.2.1 * (prefixProd d x.1 : ℤ) = i := by
  refine ⟨intNotDvdEquiv d hd ⟨i, hi⟩, intNotDvdEquiv_apply_mul d hd ⟨i, hi⟩, fun x hx ↦ ?_⟩
  have hsymm : (intNotDvdEquiv d hd).symm x = ⟨i, hi⟩ :=
    Subtype.ext (by rw [intNotDvdEquiv_symm_apply]; exact hx)
  rw [← hsymm, Equiv.apply_symm_apply]

/-- Set-level identity `\mathbb{Z} \setminus d\mathbb{Z} =
\bigcup_{j} (\prod_{u < j} d_u) (\mathbb{Z} \setminus d_j\mathbb{Z})`. -/
theorem int_compl_multiples_eq_iUnion {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) :
    {i : ℤ | ¬ ((∏ j, d j : ℕ) : ℤ) ∣ i} =
      ⋃ j : Fin t, {i : ℤ | ∃ γ : ℤ, ¬ (d j : ℤ) ∣ γ ∧ i = γ * (prefixProd d j : ℤ)} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun hi ↦ let x := intNotDvdEquiv d hd ⟨i, hi⟩
    ⟨x.1, x.2.1, x.2.2, (intNotDvdEquiv_apply_mul d hd ⟨i, hi⟩).symm⟩,
    by rintro ⟨j, γ, hγ, rfl⟩; exact int_not_dvd_prod_of_not_dvd d hd j hγ⟩

/-- Pairwise disjointness of the scaled non-multiple cosets
`(\prod_{u < j} d_u)(\mathbb{Z} \setminus d_j\mathbb{Z})` across `j : Fin t`. -/
theorem pairwise_disjoint_int_nonmultiples {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) :
    Pairwise (Function.onFun Disjoint fun j : Fin t ↦
      {i : ℤ | ∃ γ : ℤ, ¬ (d j : ℤ) ∣ γ ∧ i = γ * (prefixProd d j : ℤ)}) := by
  intro j₁ j₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro i ⟨γ₁, hγ₁, rfl⟩ ⟨γ₂, hγ₂, heq⟩
  exact hne (int_mul_prefixProd_unique d hd hγ₁ hγ₂ heq).1

/-- Whenever `¬ d j ∣ γ`, the product `∏ u, d u` does not divide `γ * prefixProd d j`. -/
theorem not_dvd_prod_of_not_dvd {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (j : Fin t) {γ : ℕ} (hγ : ¬ d j ∣ γ) : ¬ (∏ u : Fin t, d u) ∣ γ * prefixProd d j :=
  fun hdvd ↦ int_not_dvd_prod_of_not_dvd d hd j (Int.ofNat_dvd.not.mpr hγ)
    (by simpa only [Nat.cast_prod, Nat.cast_mul] using Int.ofNat_dvd.mpr hdvd)

private theorem nat_mul_prefixProd_unique {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    {j₁ j₂ : Fin t} {γ₁ γ₂ : ℕ} (hγ₁ : ¬ d j₁ ∣ γ₁) (hγ₂ : ¬ d j₂ ∣ γ₂)
    (heq : γ₁ * prefixProd d j₁ = γ₂ * prefixProd d j₂) : j₁ = j₂ ∧ γ₁ = γ₂ := by
  obtain ⟨hj, hγ⟩ := int_mul_prefixProd_unique d hd
    (Int.ofNat_dvd.not.mpr hγ₁) (Int.ofNat_dvd.not.mpr hγ₂) (by exact_mod_cast heq)
  exact ⟨hj, Int.ofNat.inj hγ⟩

private def natNotDvdToFun {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (i : {i : ℕ // 0 < i ∧ ¬ (∏ j, d j) ∣ i}) :
    Σ j : Fin t, {γ : ℕ // 0 < γ ∧ ¬ d j ∣ γ} :=
  have hex : ∃ m, ¬ prefixProdUpto d m ∣ i.1 :=
    ⟨t, by simpa only [prefixProdUpto_self] using i.2.2⟩
  let m := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
    Nat.find_spec hex (by simp [m, h0, prefixProdUpto_zero])
  have hm_le : m ≤ t := Nat.find_min' hex (by simpa only [prefixProdUpto_self] using i.2.2)
  let j : Fin t := ⟨m - 1, by omega⟩
  have hdvd_prev : prefixProd d j ∣ i.1 := by
    rw [← prefixProdUpto_coe]
    exact Decidable.not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
  have hndvd_next : ¬ (d j * prefixProd d j) ∣ i.1 := by
    rw [← prefixProdUpto_succ, show j.1 + 1 = m from Nat.sub_add_cancel hm_pos]
    exact Nat.find_spec hex
  ⟨j, ⟨i.1 / prefixProd d j,
    ⟨Nat.div_pos (Nat.le_of_dvd i.2.1 hdvd_prev) (prefixProd_pos hd j), fun ⟨q, hq⟩ ↦
      hndvd_next ⟨q, by
        have hmul : (i.1 / prefixProd d j) * prefixProd d j = i.1 := Nat.div_mul_cancel hdvd_prev
        rw [← hmul, hq]; ring⟩⟩⟩⟩

private theorem natNotDvdToFun_mul {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (i : {i : ℕ // 0 < i ∧ ¬ (∏ j, d j) ∣ i}) :
    (natNotDvdToFun d hd i).2.1 * prefixProd d (natNotDvdToFun d hd i).1 = i.1 := by
  dsimp only [natNotDvdToFun]
  set hex : ∃ m, ¬ prefixProdUpto d m ∣ i.1 :=
    ⟨t, by simpa only [prefixProdUpto_self] using i.2.2⟩
  set m := Nat.find hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
    Nat.find_spec hex (by simp [m, h0, prefixProdUpto_zero])
  have hm_le : m ≤ t := Nat.find_min' hex (by simpa only [prefixProdUpto_self] using i.2.2)
  let j : Fin t := ⟨m - 1, by omega⟩
  exact Nat.div_mul_cancel (by
    rw [← prefixProdUpto_coe]
    exact Decidable.not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)))

/-- Disjoint-union decomposition of positive natural numbers not divisible by `∏ j, d j` into
pairs `(j, γ)` with `j : Fin t`, `0 < γ`, and `¬ d j ∣ γ`, with inverse
`(j, γ) ↦ γ * prefixProd d j`. -/
def natNotDvdEquiv {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) :
    {i : ℕ // 0 < i ∧ ¬ (∏ j, d j) ∣ i} ≃ Σ j : Fin t, {γ : ℕ // 0 < γ ∧ ¬ d j ∣ γ} where
  toFun := natNotDvdToFun d hd
  invFun x :=
    ⟨x.2.1 * prefixProd d x.1,
      Nat.mul_pos x.2.2.1 (prefixProd_pos hd x.1),
      not_dvd_prod_of_not_dvd d hd x.1 x.2.2.2⟩
  left_inv i := Subtype.ext (natNotDvdToFun_mul d hd i)
  right_inv := by
    rintro ⟨j, ⟨γ, hγ_pos, hγ_nd⟩⟩
    let i : {i : ℕ // 0 < i ∧ ¬ (∏ u, d u) ∣ i} :=
      ⟨γ * prefixProd d j, Nat.mul_pos hγ_pos (prefixProd_pos hd j),
        not_dvd_prod_of_not_dvd d hd j hγ_nd⟩
    obtain ⟨hj, hγ_eq⟩ := nat_mul_prefixProd_unique d hd (natNotDvdToFun d hd i).2.2.2 hγ_nd
      (natNotDvdToFun_mul d hd i)
    rcases hx : natNotDvdToFun d hd i with ⟨j', ⟨γ', hγ'⟩⟩
    rw [hx] at hj hγ_eq; dsimp only at hj hγ_eq; subst hj hγ_eq; rfl

@[simp, grind =]
theorem natNotDvdEquiv_symm_apply {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (x : Σ j : Fin t, {γ : ℕ // 0 < γ ∧ ¬ d j ∣ γ}) :
    ((natNotDvdEquiv d hd).symm x).1 = x.2.1 * prefixProd d x.1 := by
  dsimp [natNotDvdEquiv]

/-- Reconstruction identity `(natNotDvdEquiv d hd i).2.1 * prefixProd d _ = i.1`. -/
theorem natNotDvdEquiv_apply_mul {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (i : {i : ℕ // 0 < i ∧ ¬ (∏ j, d j) ∣ i}) :
    (natNotDvdEquiv d hd i).2.1 * prefixProd d (natNotDvdEquiv d hd i).1 = i.1 := by
  have h := congrArg Subtype.val ((natNotDvdEquiv d hd).symm_apply_apply i)
  rwa [natNotDvdEquiv_symm_apply] at h

@[simp]
theorem natNotDvdEquiv_mul_prefixProd {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j)
    (j : Fin t) {γ : ℕ} (hγ_pos : 0 < γ) (hγ_nd : ¬ d j ∣ γ)
    (h : 0 < γ * prefixProd d j ∧ ¬ (∏ u, d u) ∣ γ * prefixProd d j) :
    natNotDvdEquiv d hd ⟨γ * prefixProd d j, h⟩ = ⟨j, ⟨γ, hγ_pos, hγ_nd⟩⟩ := by
  have hsymm : (natNotDvdEquiv d hd).symm ⟨j, ⟨γ, hγ_pos, hγ_nd⟩⟩ = ⟨γ * prefixProd d j, h⟩ :=
    Subtype.ext (natNotDvdEquiv_symm_apply d hd ⟨j, ⟨γ, hγ_pos, hγ_nd⟩⟩)
  rw [← hsymm, Equiv.apply_symm_apply]

/-- Every positive integer `i` not divisible by `∏ j, d j` decomposes uniquely as
`γ * prefixProd d j` with `j : Fin t`, `0 < γ`, and `¬ d j ∣ γ`. -/
theorem existsUnique_nat_mul_prefixProd {t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, 0 < d j) {i : ℕ}
    (hi : 0 < i) (hnd : ¬ (∏ j, d j) ∣ i) :
    ∃! x : Σ j : Fin t, {γ : ℕ // 0 < γ ∧ ¬ d j ∣ γ}, x.2.1 * prefixProd d x.1 = i := by
  refine ⟨natNotDvdEquiv d hd ⟨i, hi, hnd⟩, natNotDvdEquiv_apply_mul d hd ⟨i, hi, hnd⟩, ?_⟩
  intro x hx
  have hsymm : (natNotDvdEquiv d hd).symm x = ⟨i, hi, hnd⟩ :=
    Subtype.ext (by rw [natNotDvdEquiv_symm_apply]; exact hx)
  rw [← hsymm, Equiv.apply_symm_apply]

/-- Finite-sum form of `natNotDvdEquiv`: summing `f i` (`f i = 0` for `i > M`) over `1 ≤ i ≤ M`
not divisible by `∏ u, d u` decomposes over `u : Fin r` and `1 ≤ γ ≤ M` with `¬ d u ∣ γ`. -/
theorem sum_Icc_filter_not_dvd_prod {r : ℕ} (d : Fin r → ℕ) (hd : ∀ u, 0 < d u)
    (M : ℕ) (f : ℕ → ℕ) (hf : ∀ i, M < i → f i = 0) :
    ∑ i ∈ (Finset.Icc 1 M).filter (¬ (∏ u, d u) ∣ ·), f i =
      ∑ u : Fin r, ∑ γ ∈ (Finset.Icc 1 M).filter (¬ d u ∣ ·), f (γ * prefixProd d u) := by
  let S := Finset.univ.sigma fun u : Fin r ↦ (Finset.Icc 1 M).filter (¬ d u ∣ ·)
  have hfilt : ∑ x ∈ S.filter (fun x ↦ x.2 * prefixProd d x.1 ≤ M),
      f (x.2 * prefixProd d x.1) =
      ∑ u : Fin r, ∑ γ ∈ (Finset.Icc 1 M).filter (¬ d u ∣ ·), f (γ * prefixProd d u) := by
    rw [Finset.sum_filter, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
      split_ifs with hle; exacts [rfl, (hf _ (Nat.lt_of_not_ge hle)).symm]
  rw [← hfilt]
  refine Finset.sum_bij'
    (fun i hi ↦
      let y := natNotDvdEquiv d hd
        ⟨i, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩
      ⟨y.1, y.2.1⟩)
    (fun x _ ↦ x.2 * prefixProd d x.1)
    (fun i hi ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ natNotDvdEquiv_apply_mul d hd _)
    (fun x hx ↦ ?_) (fun i hi ↦ by
      dsimp only; exact congrArg f (natNotDvdEquiv_apply_mul d hd
        ⟨i, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,
          (Finset.mem_filter.mp hi).2⟩).symm)
  · have hipos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have hiM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hind := (Finset.mem_filter.mp hi).2
    set y := natNotDvdEquiv d hd ⟨i, hipos, hind⟩
    have hmul := natNotDvdEquiv_apply_mul d hd ⟨i, hipos, hind⟩
    have hγM := (Nat.le_mul_of_pos_right y.2.1 (prefixProd_pos hd y.1)).trans (hmul.le.trans hiM)
    simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨⟨⟨y.2.2.1, hγM⟩, y.2.2.2⟩, hmul.le.trans hiM⟩
  · simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc,
      true_and] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hx.1.1.1 (prefixProd_pos hd x.1), hx.2⟩,
      not_dvd_prod_of_not_dvd d hd x.1 hx.1.2⟩
  · simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc,
      true_and] at hx
    have heq := natNotDvdEquiv_mul_prefixProd d hd x.1 hx.1.1.1 hx.1.2
      ⟨Nat.mul_pos hx.1.1.1 (prefixProd_pos hd x.1), not_dvd_prod_of_not_dvd d hd x.1 hx.1.2⟩
    dsimp only; rw [heq]

private theorem mem_finset_sum_multiset {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (b : β) : b ∈ ∑ x ∈ s, f x ↔ ∃ x ∈ s, b ∈ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    exact ⟨by rintro (hb | ⟨x, hx, hbx⟩); exacts [⟨a, by simp, hb⟩, ⟨x, by simp [hx], hbx⟩],
      by rintro ⟨x, hx, hbx⟩; rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        [exact Or.inl hbx; exact Or.inr ⟨x, hxs, hbx⟩]⟩

private theorem count_finset_sum_multiset {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Multiset β) (b : β) : (∑ x ∈ s, f x).count b = ∑ x ∈ s, (f x).count b := by
  classical induction s using Finset.induction_on <;> simp [*]

private theorem sum_finset_sum_multiset {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ x ∈ s, f x).sum = ∑ x ∈ s, (f x).sum := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- Construct a partition of `n` from part multiplicities `freq` satisfying
`∑ j ∈ Finset.Icc 1 n, freq j * j = n`. -/
def partitionOfFreq (n : ℕ) (freq : ℕ → ℕ) (hsum : ∑ j ∈ Finset.Icc 1 n, freq j * j = n) :
    Partition n where
  parts := ∑ j ∈ Finset.Icc 1 n, Multiset.replicate (freq j) j
  parts_pos hi := by
    obtain ⟨j, hj, hij⟩ := (mem_finset_sum_multiset _ _ _).mp hi
    exact Multiset.eq_of_mem_replicate hij ▸ (Finset.mem_Icc.mp hj).1
  parts_sum := by
    rw [sum_finset_sum_multiset]; simpa [Multiset.sum_replicate, smul_eq_mul] using hsum

/-- Part multiplicity formula for `partitionOfFreq`. -/
theorem count_partitionOfFreq (n : ℕ) (freq : ℕ → ℕ)
    (hsum : ∑ j ∈ Finset.Icc 1 n, freq j * j = n) (a : ℕ) :
    (partitionOfFreq n freq hsum).parts.count a = if a ∈ Finset.Icc 1 n then freq a else 0 := by
  dsimp [partitionOfFreq]; rw [count_finset_sum_multiset]
  simp [Multiset.count_replicate, eq_comm]

/-- Weight sum of a `(K, L)`-regular partition over non-multiples of `K` in `Finset.Icc 1 n`. -/
theorem sum_Icc_filter_not_dvd_eq_weight {n K L : ℕ} {p : Partition n}
    (hp : p ∈ regularPartitions n K L) :
    ∑ i ∈ (Finset.Icc 1 n).filter (¬ K ∣ ·), p.parts.count i * i = n := by
  rw [mem_regularPartitions, isRegularPartition_iff] at hp
  have hsub : p.parts.toFinset ⊆ (Finset.Icc 1 n).filter (¬ K ∣ ·) := fun i hi ↦
    let him := Multiset.mem_toFinset.mp hi
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos him, le_of_mem_parts him⟩,
      (hp i him).1⟩
  calc ∑ i ∈ (Finset.Icc 1 n).filter (¬ K ∣ ·), p.parts.count i * i
      = ∑ i ∈ p.parts.toFinset, p.parts.count i * i :=
        (Finset.sum_subset hsub fun i _ hnot ↦ by
          rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot), zero_mul]).symm
    _ = p.parts.sum := by simpa [smul_eq_mul] using (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

/-- Cast the second component of `x : Σ m : ℕ, P m` along `x.1 = n`. -/
def sigmaCastSecond {P : ℕ → Type*} {n : ℕ} (x : Σ m : ℕ, P m) (h : x.1 = n) : P n := h ▸ x.2

/-- Re-bundling `sigmaCastSecond x h` with `n` recovers `x`. -/
theorem sigma_sigmaCastSecond {P : ℕ → Type*} {n : ℕ} (x : Σ m : ℕ, P m) (h : x.1 = n) :
    (⟨n, sigmaCastSecond x h⟩ : Σ m : ℕ, P m) = x := by
  rcases x with ⟨m, y⟩; dsimp only at h; subst h; rfl

/-- Projecting `x = ⟨n, y⟩` via `sigmaCastSecond` yields `y`. -/
theorem sigmaCastSecond_eq_of_sigma_eq {P : ℕ → Type*} {n : ℕ} (x : Σ m : ℕ, P m)
    (h : x.1 = n) (y : P n) (heq : x = ⟨n, y⟩) : sigmaCastSecond x h = y := by subst heq; rfl

/-- Single-term upper bound for a double `Finset.univ` sum of natural numbers. -/
theorem term_le_sum_sum {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β → ℕ) (a : α) (b : β) : g a b ≤ ∑ x, ∑ y, g x y :=
  le_trans (Finset.single_le_sum (f := g a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
    (Finset.single_le_sum (f := fun x ↦ ∑ y, g x y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))

private theorem prod_map_mul_at_mem {P : List ℕ} (hnd : P.Nodup) {a : ℕ} (ha : a ∈ P)
    (f : ℕ → ℕ) :
    (P.map fun x ↦ if x = a then a * f x else f x).prod = a * (P.map f).prod := by
  induction P with
  | nil => cases ha
  | cons q Q ih =>
    obtain ⟨hqQ, hndQ⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | haQ
    · simp only [List.map_cons, ↓reduceIte, List.prod_cons]
      rw [List.map_congr_left fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_of_not_mem hx hqQ), mul_assoc]
    · have hqa : q ≠ a := fun h ↦ hqQ (h ▸ haQ)
      simp only [List.map_cons, hqa, ↓reduceIte, List.prod_cons, ih hndQ haQ, Nat.mul_left_comm]

/-- Product of `x ^ L.count x` over a duplicate-free superset `P` equals `L.prod`. -/
theorem prod_map_pow_count_eq_prod {L P : List ℕ} (hnd : P.Nodup) (hsub : ∀ x ∈ L, x ∈ P) :
    (P.map fun x ↦ x ^ L.count x).prod = L.prod := by
  induction L with
  | nil => simp
  | cons a M ih =>
    have hstep : (P.map fun x ↦ x ^ (a :: M).count x) =
        P.map fun x ↦ if x = a then a * x ^ M.count x else x ^ M.count x :=
      List.map_congr_left fun x _ ↦ by
        rw [List.count_cons]
        by_cases hxa : x = a <;> [subst hxa; skip] <;> simp [pow_succ', beq_iff_eq, *, Ne.symm]
    rw [hstep, prod_map_mul_at_mem hnd (hsub a List.mem_cons_self),
      ih fun x hx ↦ hsub x (List.mem_cons_of_mem a hx), List.prod_cons]

/-- Complementary boolean filter product factorization on `List ℕ`. -/
theorem prod_filter_mul_prod_filter_not (P : List ℕ) (b : ℕ → Bool) (f : ℕ → ℕ) :
    ((P.filter b).map f).prod * ((P.filter fun x ↦ !b x).map f).prod = (P.map f).prod := by
  induction P with
  | nil => simp
  | cons p Q ih => cases hb : b p <;> simp [hb, ← ih] <;> ring

/-- Product of `P.flatMap g` equals the product of `(g x).prod` mapped across `P`. -/
theorem prod_flatMap_eq_prod_map {α : Type*} (P : List α) (g : α → List ℕ) :
    (P.flatMap g).prod = (P.map fun x ↦ (g x).prod).prod := by
  induction P with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, List.prod_append, ih]

/-! ### Non-Vacuity Witnesses -/

/-- Concrete evaluation of `mixedRadixEquiv ![2, 3]` at `(1, 2) ↦ 1 + 2 * 2 = 5`. -/
theorem mixedRadixEquiv_two_three_witness :
    (mixedRadixEquiv ![2, 3] (by decide)
      (Fin.cases (⟨1, by decide⟩ : Fin (![2, 3] 0))
        (Fin.cases (⟨2, by decide⟩ : Fin (![2, 3] 1)) fun i : Fin 0 ↦ i.elim0)) : ℕ) = 5 := by
  rw [mixedRadixEquiv_apply]
  decide

/-- Concrete evaluation of `coprimeBijection 5 2 3` mapping `3 + 1 + 1` to `4 + 1` via
`\Phi_3^{-1}([3, 1, 1]) = [1, 1, 1, 1, 1]` and `\Phi_2([1, 1, 1, 1, 1]) = [4, 1]`. -/
theorem coprimeBijection_five_two_three_witness :
    let p : Partition 5 := Partition.ofSums 5 ([3, 1, 1] : List ℕ) (by decide)
    let hp : p ∈ regularPartitions 5 2 3 := by
      rw [mem_regularPartitions, isRegularPartition_iff, Partition.ofSums_parts]; decide
    (coprimeBijection 5 2 3 (by decide) (by decide) (by decide) ⟨p, hp⟩).1 =
      Partition.ofSums 5 ([4, 1] : List ℕ) (by decide) := by
  intro p hp
  let r : Partition 5 := Partition.ofSums 5 ([1, 1, 1, 1, 1] : List ℕ) (by decide)
  let r1 : Partition 5 := Partition.ofSums 5 ([2, 1, 1, 1] : List ℕ) (by decide)
  let r2 : Partition 5 := Partition.ofSums 5 ([2, 2, 1] : List ℕ) (by decide)
  let q : Partition 5 := Partition.ofSums 5 ([4, 1] : List ℕ) (by decide)
  have hm3 : 0 < p.parts.count (1 * 3) := by simp only [p, Partition.ofSums_parts]; decide
  have sinv : PhiInvStep 3 p r := ⟨by decide, 1, Nat.one_pos, hm3,
    Partition.ext (by simp only [p, r, phiInvStep_parts, Partition.ofSums_parts]; decide)⟩
  have hr3 : r ∈ restricted 5 (¬ 3 ∣ ·) := by
    simp only [r, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Partition.ofSums_parts]; decide
  have hinv_eq : ((glaisherBijection 5 3 (by decide)).symm
      ⟨p, mem_countRestricted_of_regularPartitions hp⟩).1 = r :=
    (phiInvSteps_confluent (by decide) ⟨p, mem_countRestricted_of_regularPartitions hp⟩
      (.succ (.zero p) sinv) ((not_exists_phiInvStep_iff (by decide) r).mpr hr3)).2.symm
  have hk0 : 2 ≤ r.parts.count 1 := by simp only [r, Partition.ofSums_parts]; decide
  have hk1 : 2 ≤ r1.parts.count 1 := by simp only [r1, Partition.ofSums_parts]; decide
  have hk2 : 2 ≤ r2.parts.count 2 := by simp only [r2, Partition.ofSums_parts]; decide
  have s01 : PhiStep 2 r r1 := ⟨by decide, 1, Nat.one_pos, hk0, Partition.ext
    (by simp only [r, r1, phiStep_parts Nat.two_pos, Partition.ofSums_parts]; decide)⟩
  have s12 : PhiStep 2 r1 r2 := ⟨by decide, 1, Nat.one_pos, hk1, Partition.ext
    (by simp only [r1, r2, phiStep_parts Nat.two_pos, Partition.ofSums_parts]; decide)⟩
  have s23 : PhiStep 2 r2 q := ⟨by decide, 2, Nat.two_pos, hk2, Partition.ext
    (by simp only [r2, q, phiStep_parts Nat.two_pos, Partition.ofSums_parts]; decide)⟩
  have hr2 : r ∈ restricted 5 (¬ 2 ∣ ·) := by
    simp only [r, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Partition.ofSums_parts]; decide
  have hq2 : q ∈ countRestricted 5 2 := by
    simp only [q, countRestricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Partition.ofSums_parts]; decide
  have hfwd_eq : (glaisherBijection 5 2 (by decide) ⟨r, hr2⟩).1 = q :=
    (phiSteps_confluent (by decide) ⟨r, hr2⟩
      (.succ (.succ (.succ (.zero r) s01) s12) s23)
      ((not_exists_phiStep_iff (by decide) q).mpr hq2)).2.symm
  rw [coprimeBijection_apply_val]
  exact (congrArg Subtype.val
    (congrArg (glaisherBijection 5 2 (by decide)) (Subtype.ext hinv_eq))).trans hfwd_eq

end Papers.arxiv_2207_12366
