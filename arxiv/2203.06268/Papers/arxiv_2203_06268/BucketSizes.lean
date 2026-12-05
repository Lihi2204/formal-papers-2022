module

public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.PrimeConstant

import PaperLib.NumberTheory.Sieve.BrunPureSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Bucket Size Estimates and Large-Prime Divisibility Bounds for Coprime Permutations

This module establishes the asymptotic bucket-size estimates for the small-prime divisibility
classes $A_S$, $B_S$, $C_S$, upper bounds on the exceptional classes $A_{\ge k}$, $B_{\ge k}$,
$C_{\ge k}$, and divisibility bounds for primes $p' > W(n)$ inside $B_S$ and $C_S$, using
Bonferroni inclusion-exclusion and Mertens estimates.

## Main declarations

- **Expected bucket weights**: `Papers.arxiv_2203_06268.expectedWeightA`,
`Papers.arxiv_2203_06268.expectedWeightOdd`,
  together with positivity, nonnegativity, and sum-to-one APIs.
- **Bucket sizes for $[n]$**:
  `Papers.arxiv_2203_06268.eventually_card_classA_approx`,
  `Papers.arxiv_2203_06268.eventually_card_classAGe_le`.
- **Odd-prime bucket sizes for $[n]$ and $[n]_{\mathrm{o}}$**:
  `Papers.arxiv_2203_06268.eventually_card_classB_approx`,
  `Papers.arxiv_2203_06268.eventually_card_classC_approx`,
  `Papers.arxiv_2203_06268.eventually_card_classBGe_le`,
  `Papers.arxiv_2203_06268.eventually_card_classCGe_le`.
- **Large-prime divisibility in buckets**:
  `Papers.arxiv_2203_06268.eventually_card_classB_dvd_le`,
  `Papers.arxiv_2203_06268.eventually_card_classC_dvd_le`,
  `Papers.arxiv_2203_06268.card_classB_dvd_le_of_gt_cbrt`,
  `Papers.arxiv_2203_06268.card_classC_dvd_le_of_gt_cbrt`.

## Source correspondence

Formalizes the bucket-size and prime-divisibility lemmas of
`main.tex` (arXiv:2203.06268):
-  (Section 2.1, lines 222–243):
  `Papers.arxiv_2203_06268.eventually_card_classA_approx`,
  `Papers.arxiv_2203_06268.eventually_card_classAGe_le`.
-  (Section 3.1, lines 320–325):
  `Papers.arxiv_2203_06268.eventually_card_classB_approx`,
  `Papers.arxiv_2203_06268.eventually_card_classC_approx`,
  `Papers.arxiv_2203_06268.eventually_card_classBGe_le`,
  `Papers.arxiv_2203_06268.eventually_card_classCGe_le`.
-  (Section 3.1, lines 338–353):
  `Papers.arxiv_2203_06268.eventually_card_classB_dvd_le`,
  `Papers.arxiv_2203_06268.eventually_card_classC_dvd_le`,
  `Papers.arxiv_2203_06268.card_classB_dvd_le_of_gt_cbrt`,
  `Papers.arxiv_2203_06268.card_classC_dvd_le_of_gt_cbrt`.

## Formalization Notes

In  (lines 340 and 347 of `main.tex`), the printed first inequality
writes $|B_S \cap \{m : p' \mid m\}| \le 2 |A_S| / p'$ (and line 347 writes $Y \in A_S$) where
$B_S$ is intended, and the printed second inequality writes $|C_S \cap \{m : p \mid m\}|$ where
$p'$ is intended. The proof itself works over $\mathcal{P}_W'$ and establishes
$(1 \pm \alpha^2)(p')^{-1} n \prod_{p \in S} p^{-1} \prod_{p \in \mathcal{P}_W' \setminus S}
(1 - p^{-1})$, which yields the repaired upper bounds $\le 2 |B_S| / p'$ for $B_S$ and both
$\le 2 |C_S| / p'$ and $\le 2 |B_S| / p'$ for $C_S$ (formalized in
`Papers.arxiv_2203_06268.eventually_card_classB_dvd_le` and
`Papers.arxiv_2203_06268.eventually_card_classC_dvd_le`).
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

@[expose] public section

/-! ### Expected Bucket Weights -/

/-- The expected density of integers in $[n]$ whose prime divisors in $\mathcal{P}_W(n)$ are
precisely $S$: $\prod_{p \in S} p^{-1} \prod_{p \in \mathcal{P}_W(n) \setminus S} (1 - p^{-1})$. -/
noncomputable def expectedWeightA (n : ℕ) (S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ primesW n \ S, (1 - (1 : ℝ) / p))

/-- The expected density of integers in $[n]$ (or $[n]_{\mathrm{o}}$) whose odd prime divisors in
$\mathcal{P}_W'(n)$ are precisely $S$:
$\prod_{p \in S} p^{-1} \prod_{p \in \mathcal{P}_W'(n) \setminus S} (1 - p^{-1})$. -/
noncomputable def expectedWeightOdd (n : ℕ) (S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p))

lemma expectedWeightA_def (n : ℕ) (S : Finset ℕ) :
    expectedWeightA n S =
      (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ primesW n \ S, (1 - (1 : ℝ) / p)) := rfl

lemma expectedWeightOdd_def (n : ℕ) (S : Finset ℕ) :
    expectedWeightOdd n S =
      (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p)) := rfl

private lemma expectedWeight_pos_of_primes {U S : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime) (hS : S ⊆ U) :
    0 < (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p)) := by
  refine mul_pos (prod_pos fun p hp ↦ one_div_pos.mpr (Nat.cast_pos.mpr (hU p (hS hp)).pos))
    (prod_pos fun p hp ↦ ?_)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hU p (Finset.mem_sdiff.mp hp).1).two_le
  linarith [(div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) < p)]

private lemma sum_expectedWeight_eq_one (U : Finset ℕ) :
    ∑ S ∈ U.powerset, (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p)) = 1 := by
  have h := Finset.prod_add (fun p : ℕ ↦ (1 : ℝ) / p) (fun p : ℕ ↦ (1 : ℝ) - 1 / p) U
  rw [prod_eq_one fun _ _ ↦ by ring] at h; exact h.symm

/-- For every subset $S \subseteq \mathcal{P}_W(n)$, `expectedWeightA n S > 0`. -/
theorem expectedWeightA_pos {n : ℕ} {S : Finset ℕ} (hS : S ⊆ primesW n) :
    0 < expectedWeightA n S :=
  expectedWeight_pos_of_primes (fun _ hp ↦ (mem_primesW.mp hp).1) hS

/-- For every subset $S \subseteq \mathcal{P}_W(n)$, `expectedWeightA n S ≥ 0`. -/
theorem expectedWeightA_nonneg {n : ℕ} {S : Finset ℕ} (hS : S ⊆ primesW n) :
    0 ≤ expectedWeightA n S := (expectedWeightA_pos hS).le

/-- For every subset $S \subseteq \mathcal{P}_W'(n)$, `expectedWeightOdd n S > 0`. -/
theorem expectedWeightOdd_pos {n : ℕ} {S : Finset ℕ} (hS : S ⊆ oddPrimesW n) :
    0 < expectedWeightOdd n S :=
  expectedWeight_pos_of_primes (fun _ hp ↦ (mem_oddPrimesW.mp hp).1) hS

/-- For every subset $S \subseteq \mathcal{P}_W'(n)$, `expectedWeightOdd n S ≥ 0`. -/
theorem expectedWeightOdd_nonneg {n : ℕ} {S : Finset ℕ} (hS : S ⊆ oddPrimesW n) :
    0 ≤ expectedWeightOdd n S := (expectedWeightOdd_pos hS).le

/-- The expected weights `expectedWeightA n S` sum to $1$ over all $S \subseteq \mathcal{P}_W(n)$.
-/
@[simp]
theorem sum_expectedWeightA (n : ℕ) :
    ∑ S ∈ (primesW n).powerset, expectedWeightA n S = 1 := sum_expectedWeight_eq_one (primesW n)

/-- The expected weights `expectedWeightOdd n S` sum to $1$ over all
$S \subseteq \mathcal{P}_W'(n)$. -/
@[simp]
theorem sum_expectedWeightOdd (n : ℕ) :
    ∑ S ∈ (oddPrimesW n).powerset, expectedWeightOdd n S = 1 :=
  sum_expectedWeight_eq_one (oddPrimesW n)

end

public section

/-! ### Exact Divisibility Counts in $[n]$ and $[n]_{\mathrm{o}}$ -/

private lemma card_Icc_filter_dvd (n q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 n).filter (fun m ↦ q ∣ m)).card = n / q := by
  have heq : (Finset.Icc 1 n).filter (fun m ↦ q ∣ m) =
      (Finset.Icc 1 (n / q)).image (fun k ↦ q * k) := by
    ext m; simp only [mem_filter, mem_Icc, mem_image]
    refine ⟨fun ⟨⟨hm1, hmn⟩, k, hmk⟩ ↦ ⟨k, ⟨?_, ?_⟩, hmk.symm⟩,
      fun ⟨k, ⟨hk1, hkn⟩, hmk⟩ ↦ ⟨⟨?_, ?_⟩, ⟨k, hmk.symm⟩⟩⟩
    · by_contra hk0; have : k = 0 := by omega
      rw [this, mul_zero] at hmk; omega
    · exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm, ← hmk]; exact hmn)
    · subst hmk; exact Nat.mul_pos hq hk1
    · subst hmk; exact (Nat.mul_le_mul_left q hkn).trans (Nat.mul_div_le n q)
  rw [heq, card_image_of_injective _ (mul_right_injective₀ hq.ne')]; simp

private lemma nat_div_bounds (n q : ℕ) (hq : 0 < q) :
    ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / q ∧ (n : ℝ) / q < ((n / q : ℕ) : ℝ) + 1 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨(le_div_iff₀ hqR).mpr (by exact_mod_cast Nat.div_mul_le_self n q),
    (div_lt_iff₀ hqR).mpr ?_⟩
  have : n < (n / q + 1) * q := by
    have := Nat.div_add_mod n q; have := Nat.mod_lt n hq; nlinarith
  exact_mod_cast this

private lemma abs_card_Icc_filter_dvd_sub_le (n q : ℕ) (hq : 0 < q) :
    |(((Finset.Icc 1 n).filter (fun m ↦ q ∣ m)).card : ℝ) - (n : ℝ) / q| ≤ 1 := by
  rw [card_Icc_filter_dvd n q hq, abs_le]
  have ⟨h1, h2⟩ := nat_div_bounds n q hq; constructor <;> linarith

private lemma abs_card_oddIntervalSet_filter_dvd_sub_le (n q : ℕ) (hq : 0 < q) (hodd : Odd q) :
    |(((oddIntervalSet n).filter (fun m ↦ q ∣ m)).card : ℝ) - (n : ℝ) / q| ≤ 1 := by
  have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hodd with ⟨k, rfl⟩; omega)
  have hdisj : Disjoint ((oddIntervalSet n).filter (fun m ↦ q ∣ m))
      ((Finset.Icc 1 (2 * n)).filter (fun m ↦ 2 * q ∣ m)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have hmo : m % 2 = 1 := (mem_oddIntervalSet_iff_mod.mp (mem_filter.mp hm1).1).1
    have h2 : 2 ∣ m := dvd_trans (dvd_mul_right 2 q) (mem_filter.mp hm2).2
    omega
  have hunion : ((oddIntervalSet n).filter (fun m ↦ q ∣ m)) ∪
      ((Finset.Icc 1 (2 * n)).filter (fun m ↦ 2 * q ∣ m)) =
      (Finset.Icc 1 (2 * n)).filter (fun m ↦ q ∣ m) := by
    ext m; simp only [mem_union, mem_filter, mem_oddIntervalSet_iff_mod, mem_Icc]
    refine ⟨fun h ↦ ?_, fun ⟨⟨hm1, hm2⟩, hqm⟩ ↦ ?_⟩
    · rcases h with ⟨⟨hm1, hm2⟩, hqm⟩ | ⟨⟨hm1, hm2⟩, h2qm⟩
      · exact ⟨⟨by omega, hm2⟩, hqm⟩
      · exact ⟨⟨hm1, hm2⟩, dvd_trans (dvd_mul_left q 2) h2qm⟩
    · by_cases hpar : m % 2 = 1
      · exact Or.inl ⟨⟨hpar, hm2⟩, hqm⟩
      · exact Or.inr ⟨⟨hm1, hm2⟩,
          hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hqm⟩
  have hsum : ((oddIntervalSet n).filter (fun m ↦ q ∣ m)).card + n / q = 2 * n / q := by
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_Icc_filter_dvd (2 * n) q hq,
      card_Icc_filter_dvd (2 * n) (2 * q) (by omega), Nat.mul_div_mul_left _ _ zero_lt_two] at h
    exact h
  have hcard : (((oddIntervalSet n).filter (fun m ↦ q ∣ m)).card : ℝ) =
      ((2 * n / q : ℕ) : ℝ) - ((n / q : ℕ) : ℝ) := by
    have hR : (((oddIntervalSet n).filter (fun m ↦ q ∣ m)).card : ℝ) + ((n / q : ℕ) : ℝ) =
        ((2 * n / q : ℕ) : ℝ) := by exact_mod_cast hsum
    linarith
  have ⟨h1a, h1b⟩ := nat_div_bounds (2 * n) q hq; have ⟨h2a, h2b⟩ := nat_div_bounds n q hq
  rw [hcard, abs_le]; push_cast at h1a h1b
  have : (2 * (n : ℝ)) / q - (n : ℝ) / q = (n : ℝ) / q := by ring
  constructor <;> linarith

private lemma nat_coprime_prod_right {a : ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Coprime a p) :
    Nat.Coprime a (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [prod_insert hxs]
    exact (h x (mem_insert_self x s)).mul_right (ih fun p hp ↦ h p (mem_insert_of_mem hp))

private lemma coprime_mul_dvd_iff {a b m : ℕ} (hcop : Nat.Coprime a b) :
    a * b ∣ m ↔ a ∣ m ∧ b ∣ m :=
  ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right a b) h, dvd_trans (dvd_mul_left b a) h⟩,
    fun ⟨ha, hb⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd ha hb⟩

private lemma prod_dvd_iff_forall_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {m : ℕ} :
    (∏ p ∈ S, p) ∣ m ↔ ∀ p ∈ S, p ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hS a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hS p (mem_insert_of_mem hp)
    rw [prod_insert has, coprime_mul_dvd_iff (nat_coprime_prod_right fun p hp ↦
      (Nat.coprime_primes ha (hs p hp)).mpr fun h ↦ has (h ▸ hp)), ih hs]; simp

private lemma odd_prod_of_forall_odd {S : Finset ℕ} (hS : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has]
    exact (hS a (mem_insert_self a s)).mul (ih fun p hp ↦ hS p (mem_insert_of_mem hp))

/-! ### Unified Bonferroni Inequality and Elementary Symmetric Tail Bounds -/

private noncomputable def elemSym (V : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ V.powersetCard j, ∏ p ∈ T, f p

private noncomputable def truncAlt (V : Finset ℕ) (f : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ range (L + 1), (-1 : ℝ) ^ j * elemSym V f j

private lemma elemSym_insert_succ {a : ℕ} {V : Finset ℕ} (ha : a ∉ V) (f : ℕ → ℝ) (j : ℕ) :
    elemSym (insert a V) f (j + 1) = elemSym V f (j + 1) + f a * elemSym V f j := by
  classical
  unfold elemSym
  rw [Finset.powersetCard_succ_insert ha, sum_union (Finset.disjoint_left.mpr fun T h1 h2 ↦ by
    rcases mem_image.mp h2 with ⟨B, _, rfl⟩
    exact ha ((mem_powersetCard.mp h1).1 (mem_insert_self a B)))]
  congr 1
  rw [sum_image fun B₁ h1 B₂ h2 h ↦ by
    have ha1 : a ∉ B₁ := fun m ↦ ha ((mem_powersetCard.mp h1).1 m)
    have ha2 : a ∉ B₂ := fun m ↦ ha ((mem_powersetCard.mp h2).1 m)
    simpa [erase_insert ha1, erase_insert ha2] using congrArg (Finset.erase · a) h, mul_sum]
  exact sum_congr rfl fun B hB ↦ prod_insert fun m ↦ ha ((mem_powersetCard.mp hB).1 m)

private lemma bonferroni_prod_one_sub (V : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ p ∈ V, 0 ≤ f p) (hf1 : ∀ p ∈ V, f p ≤ 1) (L : ℕ) :
    |(∏ p ∈ V, (1 - f p)) - truncAlt V f L| ≤ elemSym V f L := by
  classical
  have hsign : ∀ (U : Finset ℕ), (∀ p ∈ U, 0 ≤ f p) → (∀ p ∈ U, f p ≤ 1) →
      ∀ m : ℕ, 0 ≤ (-1 : ℝ) ^ m * (truncAlt U f m - ∏ p ∈ U, (1 - f p)) := by
    intro U; induction U using Finset.induction_on with
    | empty =>
      intro _ _ m
      have htr : truncAlt ∅ f m = 1 := by
        unfold truncAlt elemSym; rw [sum_range_succ']
        have hz : ∑ k ∈ range m, (-1 : ℝ) ^ (k + 1) *
            ∑ T ∈ (∅ : Finset ℕ).powersetCard (k + 1), ∏ p ∈ T, f p = 0 :=
          sum_eq_zero fun k _ ↦ by
            rw [Finset.powersetCard_eq_empty.mpr (by simp)]
            simp
        simp [hz]
      simp [htr]
    | @insert a s has ih =>
      intro h0 h1 m
      have ha0 : 0 ≤ f a := h0 a (mem_insert_self a s)
      have ha1 : f a ≤ 1 := h1 a (mem_insert_self a s)
      have hs0 : ∀ p ∈ s, 0 ≤ f p := fun p hp ↦ h0 p (mem_insert_of_mem hp)
      have hs1 : ∀ p ∈ s, f p ≤ 1 := fun p hp ↦ h1 p (mem_insert_of_mem hp)
      rw [prod_insert has]
      cases m with
      | zero =>
        have ht0 : ∀ W : Finset ℕ, truncAlt W f 0 = 1 := fun W ↦ by simp [truncAlt, elemSym]
        rw [pow_zero, one_mul, ht0]
        have hih := ih hs0 hs1 0; rw [pow_zero, one_mul, ht0] at hih
        nlinarith
      | succ m =>
        have htr : truncAlt (insert a s) f (m + 1) =
            truncAlt s f (m + 1) - f a * truncAlt s f m := by
          unfold truncAlt
          rw [sum_range_succ']
          have he0 : elemSym (insert a s) f 0 = 1 := by simp [elemSym]
          have he0' : elemSym s f 0 = 1 := by simp [elemSym]
          have hstep : ∑ k ∈ range (m + 1), (-1 : ℝ) ^ (k + 1) * elemSym (insert a s) f (k + 1) =
              ∑ k ∈ range (m + 1), (-1 : ℝ) ^ (k + 1) * elemSym s f (k + 1) -
                f a * ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * elemSym s f k := by
            calc ∑ k ∈ range (m + 1), (-1 : ℝ) ^ (k + 1) * elemSym (insert a s) f (k + 1)
                = ∑ k ∈ range (m + 1), ((-1 : ℝ) ^ (k + 1) * elemSym s f (k + 1) -
                    f a * ((-1 : ℝ) ^ k * elemSym s f k)) := by
                  refine sum_congr rfl fun k _ ↦ ?_
                  rw [elemSym_insert_succ has, pow_succ']; ring
              _ = ∑ k ∈ range (m + 1), (-1 : ℝ) ^ (k + 1) * elemSym s f (k + 1) -
                    f a * ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * elemSym s f k := by
                  rw [sum_sub_distrib, mul_sum]
          rw [hstep, pow_zero, one_mul, he0]
          conv_rhs => rw [sum_range_succ', pow_zero, one_mul, he0']
          ring
        rw [htr]
        have heq : (-1 : ℝ) ^ (m + 1) * (truncAlt s f (m + 1) - f a * truncAlt s f m -
              (1 - f a) * ∏ p ∈ s, (1 - f p)) =
            (-1 : ℝ) ^ (m + 1) * (truncAlt s f (m + 1) - ∏ p ∈ s, (1 - f p)) +
              f a * ((-1 : ℝ) ^ m * (truncAlt s f m - ∏ p ∈ s, (1 - f p))) := by
          rw [pow_succ]; ring
        rw [heq]
        exact add_nonneg (ih hs0 hs1 (m + 1)) (mul_nonneg ha0 (ih hs0 hs1 m))
  have hA : 0 ≤ (-1 : ℝ) ^ L * (truncAlt V f L - ∏ p ∈ V, (1 - f p)) := hsign V hf0 hf1 L
  have habs : |(∏ p ∈ V, (1 - f p)) - truncAlt V f L| =
      (-1 : ℝ) ^ L * (truncAlt V f L - ∏ p ∈ V, (1 - f p)) := by
    rw [abs_sub_comm, ← abs_of_nonneg hA, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  cases L with
  | zero =>
    have hnn : 0 ≤ ∏ p ∈ V, (1 - f p) := prod_nonneg fun p hp ↦ sub_nonneg.mpr (hf1 p hp)
    have ht0 : truncAlt V f 0 = 1 := by simp [truncAlt, elemSym]
    have he0 : elemSym V f 0 = 1 := by simp [elemSym]
    rw [pow_zero, one_mul, ht0, he0]
    linarith
  | succ L =>
    have hprev := hsign V hf0 hf1 L
    have hstep : truncAlt V f (L + 1) - truncAlt V f L =
        (-1 : ℝ) ^ (L + 1) * elemSym V f (L + 1) := by
      simp [truncAlt, sum_range_succ]
    have hsum_eq : (-1 : ℝ) ^ (L + 1) * (truncAlt V f (L + 1) - ∏ p ∈ V, (1 - f p)) +
        (-1 : ℝ) ^ L * (truncAlt V f L - ∏ p ∈ V, (1 - f p)) = elemSym V f (L + 1) := by
      have : (-1 : ℝ) ^ (L + 1) * (truncAlt V f (L + 1) - ∏ p ∈ V, (1 - f p)) +
          (-1 : ℝ) ^ L * (truncAlt V f L - ∏ p ∈ V, (1 - f p)) =
          (-1 : ℝ) ^ (L + 1) * (truncAlt V f (L + 1) - truncAlt V f L) := by rw [pow_succ]; ring
      rw [this, hstep, ← mul_assoc, ← sq, ← pow_mul, show (L + 1) * 2 = 2 * (L + 1) by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
    linarith

private lemma pow_div_factorial_le_exp_bound (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : 1 ≤ m) :
    x ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * x / (m : ℝ)) ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_ge : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have hfac_ge : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m), ← Real.exp_nat_mul, mul_one]
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_ge]
  calc x ^ m / (m.factorial : ℝ)
      ≤ x ^ m / ((m : ℝ) / Real.exp 1) ^ m :=
        div_le_div_of_nonneg_left (pow_nonneg hx m) (pow_pos (div_pos hmR (Real.exp_pos 1)) m)
          hfac_ge
    _ = (Real.exp 1 * x / (m : ℝ)) ^ m := by
        rw [div_pow, div_pow, mul_pow]; field_simp [(Real.exp_pos 1).ne', hmR.ne']

private lemma sum_range_card_powersetCard_le (V : Finset ℕ) (L : ℕ) :
    ∑ j ∈ range (L + 1), (V.powersetCard j).card ≤ (V.card + 1) ^ L := by
  have hchoose_le : ∀ j : ℕ, V.card.choose j ≤ V.card ^ j := fun j ↦
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans
      ((Nat.descFactorial_eq_factorial_mul_choose V.card j).symm ▸
        Nat.descFactorial_le_pow V.card j)
  calc ∑ j ∈ range (L + 1), (V.powersetCard j).card
      = ∑ j ∈ range (L + 1), V.card.choose j := sum_congr rfl fun j _ ↦ card_powersetCard j V
    _ ≤ ∑ j ∈ range (L + 1), V.card ^ j := sum_le_sum fun j _ ↦ hchoose_le j
    _ ≤ (V.card + 1) ^ L := by
        induction L with
        | zero => simp
        | succ L ih =>
          rw [sum_range_succ]
          calc ∑ x ∈ range (L + 1), V.card ^ x + V.card ^ (L + 1)
              ≤ (V.card + 1) ^ L + (V.card + 1) ^ L * V.card := by
                refine Nat.add_le_add ih ?_
                rw [pow_succ]
                exact Nat.mul_le_mul_right V.card (Nat.pow_le_pow_left (Nat.le_succ _) L)
            _ = (V.card + 1) ^ (L + 1) := by rw [pow_succ]; ring

/-! ### General Sieve Engine for Divisibility Classes -/

private lemma sieve_bucket_error_bound
    (I U S : Finset ℕ) (d L n : ℕ)
    (hU : ∀ p ∈ U, p.Prime) (hS : S ⊆ U) (hcop_d : ∀ p ∈ U, Nat.Coprime d p)
    (hdiv_approx : ∀ T ⊆ U \ S,
      |((I.filter (fun m ↦ (d * (∏ p ∈ S, p) * (∏ p ∈ T, p)) ∣ m)).card : ℝ) -
          (n : ℝ) / ((d : ℝ) * (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ T, (p : ℝ)))| ≤ 1) :
    |((I.filter (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ U \ S, ¬ p ∣ m))).card : ℝ) -
        (n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p))| ≤
      2 * ((n : ℝ) / (d : ℝ)) * (∏ p ∈ S, (1 : ℝ) / p) *
        ((∑ p ∈ U, (1 : ℝ) / p) ^ L / (L.factorial : ℝ)) +
      2 * ((U.card + 1 : ℝ) ^ L) := by
  classical
  set V : Finset ℕ := U \ S; set qS : ℕ := ∏ p ∈ S, p
  set cS : ℝ := (n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ hU p (hS hp)
  have hV_prime : ∀ p ∈ V, p.Prime := fun p hp ↦ hU p (Finset.mem_sdiff.mp hp).1
  have hcS_nn : 0 ≤ cS := by positivity
  have hcop_dS : Nat.Coprime d qS := nat_coprime_prod_right fun p hp ↦ hcop_d p (hS hp)
  have hcop_ST : ∀ T ⊆ V, Nat.Coprime (d * qS) (∏ p ∈ T, p) := fun T hT ↦
    nat_coprime_prod_right fun p hp ↦
      (hcop_d p (Finset.mem_sdiff.mp (hT hp)).1).mul_left
        ((nat_coprime_prod_right fun r hr ↦
          (Nat.coprime_primes (hV_prime p (hT hp)) (hS_prime r hr)).mpr
            (fun h ↦ (Finset.mem_sdiff.mp (hT hp)).2 (h ▸ hr))).symm)
  let A_T : Finset ℕ → ℝ := fun T ↦ ((I.filter (fun m ↦ (d * qS * (∏ p ∈ T, p)) ∣ m)).card : ℝ)
  let M_T : Finset ℕ → ℝ := fun T ↦ cS * (∏ p ∈ T, (1 : ℝ) / p)
  let ind : ℕ → ℕ → ℝ := fun m p ↦ if p ∣ m then 1 else 0
  have hrem_T : ∀ T ⊆ V, |A_T T - M_T T| ≤ 1 := fun T hT ↦ by
    have hMT : M_T T = (n : ℝ) / ((d : ℝ) * (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ T, (p : ℝ))) := by
      simp only [M_T, cS, one_div, Finset.prod_inv_distrib]; ring
    rw [hMT]; exact hdiv_approx T hT
  have hprod_ind_sub : ∀ m : ℕ, ∏ p ∈ V, (1 - ind m p) = if ∀ p ∈ V, ¬ p ∣ m then 1 else 0 :=
    fun m ↦ by
      split_ifs with h
      · exact prod_eq_one fun p hp ↦ by simp [ind, h p hp]
      · push Not at h; rcases h with ⟨p, hp, hpm⟩
        exact prod_eq_zero hp (by simp [ind, hpm])
  have hprod_ind : ∀ m (T : Finset ℕ), ∏ p ∈ T, ind m p = if ∀ p ∈ T, p ∣ m then 1 else 0 :=
    fun m T ↦ by
      split_ifs with h
      · exact prod_eq_one fun p hp ↦ by simp [ind, h p hp]
      · push Not at h; rcases h with ⟨p, hp, hpm⟩
        exact prod_eq_zero hp (by simp [ind, hpm])
  have hcount_eq :
      ((I.filter (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ V, ¬ p ∣ m))).card : ℝ) =
        ∑ m ∈ I.filter (fun m ↦ (d * qS) ∣ m), ∏ p ∈ V, (1 - ind m p) := by
    simp_rw [hprod_ind_sub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; apply congrArg Finset.card; ext m
    simp only [mem_filter, coprime_mul_dvd_iff hcop_dS, qS, prod_dvd_iff_forall_dvd hS_prime]; tauto
  have hsum_elem : ∀ j : ℕ,
      ∑ m ∈ I.filter (fun m ↦ (d * qS) ∣ m), elemSym V (ind m) j =
        ∑ T ∈ V.powersetCard j, A_T T := fun j ↦ by
    simp_rw [elemSym]; rw [sum_comm]; refine sum_congr rfl fun T hT ↦ ?_
    have hTV : T ⊆ V := (mem_powersetCard.mp hT).1
    simp_rw [hprod_ind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; apply congrArg Finset.card; ext m
    simp only [mem_filter, coprime_mul_dvd_iff (hcop_ST T hTV),
      prod_dvd_iff_forall_dvd (fun p hp ↦ hV_prime p (hTV hp))]; tauto
  let S_A : ℝ := ∑ j ∈ range (L + 1), ((-1 : ℝ) ^ j) * ∑ T ∈ V.powersetCard j, A_T T
  let S_M : ℝ := cS * truncAlt V (fun p ↦ (1 : ℝ) / p) L
  have hstep1 : |((I.filter (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ V, ¬ p ∣ m))).card : ℝ) -
      S_A| ≤ ∑ T ∈ V.powersetCard L, A_T T := by
    rw [hcount_eq, ← hsum_elem L]
    have hSA : S_A = ∑ m ∈ I.filter (fun m ↦ (d * qS) ∣ m), truncAlt V (ind m) L := by
      simp_rw [S_A, truncAlt]; rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ by rw [← mul_sum, hsum_elem j]
    rw [hSA, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦
      bonferroni_prod_one_sub V (ind m)
        (fun p _ ↦ by dsimp [ind]; split_ifs <;> norm_num)
        (fun p _ ↦ by dsimp [ind]; split_ifs <;> norm_num) L)
  have hstep2 : |S_A - S_M| ≤ ((V.card + 1 : ℝ) ^ L) := by
    have hSM : S_M = ∑ j ∈ range (L + 1), ((-1 : ℝ) ^ j) * ∑ T ∈ V.powersetCard j, M_T T := by
      simp only [S_M, truncAlt, elemSym, M_T, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [hSM, show S_A - ∑ j ∈ range (L + 1), ((-1 : ℝ) ^ j) * ∑ T ∈ V.powersetCard j, M_T T =
      ∑ j ∈ range (L + 1), ((-1 : ℝ) ^ j) * ∑ T ∈ V.powersetCard j, (A_T T - M_T T) by
      simp only [S_A, ← sum_sub_distrib, ← mul_sub]]
    calc |∑ j ∈ range (L + 1), ((-1 : ℝ) ^ j) * ∑ T ∈ V.powersetCard j, (A_T T - M_T T)|
        ≤ ∑ j ∈ range (L + 1), |∑ T ∈ V.powersetCard j, (A_T T - M_T T)| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
      _ ≤ ∑ j ∈ range (L + 1), ∑ _T ∈ V.powersetCard j, (1 : ℝ) :=
          sum_le_sum fun j _ ↦ (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun T hT ↦ hrem_T T (mem_powersetCard.mp hT).1)
      _ ≤ ((V.card + 1 : ℕ) : ℝ) ^ L := by
          simp only [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast sum_range_card_powersetCard_le V L
      _ = ((V.card + 1 : ℝ) ^ L) := by push_cast; rfl
  have hstep3 : |S_M - cS * (∏ p ∈ V, (1 - (1 : ℝ) / p))| ≤
      cS * elemSym V (fun p ↦ (1 : ℝ) / p) L := by
    rw [show S_M - cS * (∏ p ∈ V, (1 - (1 : ℝ) / p)) =
        cS * (truncAlt V (fun p ↦ (1 : ℝ) / p) L - ∏ p ∈ V, (1 - (1 : ℝ) / p)) by ring,
      abs_mul, abs_of_nonneg hcS_nn, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left (bonferroni_prod_one_sub V (fun p ↦ (1 : ℝ) / p)
      (fun _ _ ↦ by positivity) (fun p hp ↦ ?_) L) hcS_nn
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hV_prime p hp).one_le
    exact (div_le_one (by linarith)).mpr hp1
  have htail_A : ∑ T ∈ V.powersetCard L, A_T T ≤
      cS * elemSym V (fun p ↦ (1 : ℝ) / p) L + ((V.card + 1 : ℝ) ^ L) := by
    have h1 : ∑ T ∈ V.powersetCard L, A_T T - ∑ T ∈ V.powersetCard L, M_T T ≤
        ((V.powersetCard L).card : ℝ) := by
      rw [← sum_sub_distrib]
      exact (sum_le_sum fun T hT ↦
        (le_abs_self _).trans (hrem_T T (mem_powersetCard.mp hT).1)).trans (by simp)
    have hcard_le : ((V.powersetCard L).card : ℝ) ≤ ((V.card + 1 : ℝ) ^ L) := by
      exact_mod_cast (Finset.single_le_sum (f := fun j ↦ (V.powersetCard j).card)
        (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self L))).trans
        (sum_range_card_powersetCard_le V L)
    have hMT_sum : ∑ T ∈ V.powersetCard L, M_T T = cS * elemSym V (fun p ↦ (1 : ℝ) / p) L := by
      simp only [M_T, elemSym, mul_sum]
    linarith
  have hsym_le : elemSym V (fun p ↦ (1 : ℝ) / p) L ≤
      (∑ p ∈ U, (1 : ℝ) / p) ^ L / (L.factorial : ℝ) :=
    (Finset.sum_powersetCard_prod_le_pow_div_factorial (fun _ _ ↦ by positivity) L).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
          (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity) L)
        (Nat.cast_nonneg _))
  have hVcard_le : ((V.card + 1 : ℝ) ^ L) ≤ ((U.card + 1 : ℝ) ^ L) :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (card_le_card sdiff_subset) 1) L
  have htri1 := abs_sub_le
    ((I.filter (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ V, ¬ p ∣ m))).card : ℝ)
    S_A (cS * (∏ p ∈ V, (1 - (1 : ℝ) / p)))
  have htri2 := abs_sub_le S_A S_M (cS * (∏ p ∈ V, (1 - (1 : ℝ) / p)))
  have hmul_sym := mul_le_mul_of_nonneg_left hsym_le hcS_nn
  calc |((I.filter (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ V, ¬ p ∣ m))).card : ℝ) -
          cS * (∏ p ∈ V, (1 - (1 : ℝ) / p))|
      ≤ 2 * (cS * ((∑ p ∈ U, (1 : ℝ) / p) ^ L / (L.factorial : ℝ))) +
          2 * ((U.card + 1 : ℝ) ^ L) := by linarith
    _ = 2 * ((n : ℝ) / (d : ℝ)) * (∏ p ∈ S, (1 : ℝ) / p) *
          ((∑ p ∈ U, (1 : ℝ) / p) ^ L / (L.factorial : ℝ)) + 2 * ((U.card + 1 : ℝ) ^ L) := by
        simp only [cS]; ring

private lemma card_ge_k_bound
    (I U : Finset ℕ) (k n : ℕ) (hU : ∀ p ∈ U, p.Prime)
    (hdiv_approx : ∀ T ∈ U.powersetCard k,
      ((I.filter (fun m ↦ (∏ p ∈ T, p) ∣ m)).card : ℝ) ≤ (n : ℝ) / (∏ p ∈ T, (p : ℝ)) + 1) :
    ((I.filter (fun m ↦ k ≤ (U.filter (· ∣ m)).card)).card : ℝ) ≤
      (n : ℝ) * ((∑ p ∈ U, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) + ((U.card + 1 : ℝ) ^ k) := by
  have hsub : I.filter (fun m ↦ k ≤ (U.filter (· ∣ m)).card) ⊆
      (U.powersetCard k).biUnion (fun T ↦ I.filter (fun m ↦ (∏ p ∈ T, p) ∣ m)) := by
    intro m hm; rcases mem_filter.mp hm with ⟨hmI, hge⟩
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr
      ⟨hTsub.trans (filter_subset _ _), hTcard⟩, mem_filter.mpr ⟨hmI, ?_⟩⟩
    rw [prod_dvd_iff_forall_dvd (fun p hp ↦ hU p (filter_subset _ _ (hTsub hp)))]
    exact fun p hp ↦ (mem_filter.mp (hTsub hp)).2
  have hcard_real : ((I.filter (fun m ↦ k ≤ (U.filter (· ∣ m)).card)).card : ℝ) ≤
      ∑ T ∈ U.powersetCard k, ((I.filter (fun m ↦ (∏ p ∈ T, p) ∣ m)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hcard_pow : ((U.powersetCard k).card : ℝ) ≤ ((U.card + 1 : ℝ) ^ k) := by
    exact_mod_cast (Finset.single_le_sum (f := fun j ↦ (U.powersetCard j).card)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))).trans
      (sum_range_card_powersetCard_le U k)
  calc ((I.filter (fun m ↦ k ≤ (U.filter (· ∣ m)).card)).card : ℝ)
      ≤ ∑ T ∈ U.powersetCard k, ((n : ℝ) / (∏ p ∈ T, (p : ℝ)) + 1) :=
        hcard_real.trans (sum_le_sum fun T hT ↦ hdiv_approx T hT)
    _ = (n : ℝ) * (∑ T ∈ U.powersetCard k, ∏ p ∈ T, (1 : ℝ) / p) +
          ((U.powersetCard k).card : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]; congr 1
        refine sum_congr rfl fun T _ ↦ ?_
        rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
        congr 1; exact prod_congr rfl fun _ _ ↦ (one_div _).symm
    _ ≤ (n : ℝ) * ((∑ p ∈ U, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) + ((U.card + 1 : ℝ) ^ k) := by
        have h1 := mul_le_mul_of_nonneg_left
          (Finset.sum_powersetCard_prod_le_pow_div_factorial
            (S := U) (β := fun p : ℕ ↦ (1 : ℝ) / p) (fun _ _ ↦ by positivity) k)
          (Nat.cast_nonneg n)
        linarith

/-! ### Asymptotic Parameter Estimates for the Sieve Error Terms -/

private lemma eventually_log_le_mul_local {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [(isLittleO_log_rpow_atTop zero_lt_one).bound hc,
    eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] using hx

private lemma eventually_sum_inv_primesW_le :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ primesW n, (1 : ℝ) / p ≤ 2 * Real.log (Real.log (n : ℝ)) := by
  filter_upwards [tendsto_paramW.eventually eventually_sum_inv_prime_le,
    eventually_paramW_pow_paramK_le, tendsto_paramK.eventually (eventually_ge_atTop 1),
    tendsto_paramW.eventually (eventually_ge_atTop (Real.exp 1)), eventually_ge_atTop 3]
    with n hsum hpow hk1 hW hn3
  have hW_le_n : paramW n ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : paramW n ≤ (2 * paramW n) ^ (5 * paramK n) :=
      ((by linarith [paramW_pos n] : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
        (pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega))
    have h2 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/8:ℝ) ≤ 1)
    exact h1.trans (hpow.trans h2)
  have hlogW_pos : 0 < Real.log (paramW n) := by
    have := Real.log_le_log (Real.exp_pos 1) hW; rw [Real.log_exp] at this; linarith
  have hll := Real.log_le_log hlogW_pos (Real.log_le_log (paramW_pos n) hW_le_n)
  rw [primesW_def]; linarith

private lemma eventually_sieve_tail_mul (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop,
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (m * paramK n) / ((m * paramK n).factorial : ℝ) ≤
        Real.exp (-((3 / 4 : ℝ) * (m : ℝ)) * (paramKReal n * Real.log (paramKReal n))) := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  filter_upwards [eventually_sum_inv_primesW_le,
    tendsto_paramKReal.eventually (eventually_ge_atTop (Real.exp 4)),
    hlog_tend.eventually (eventually_gt_atTop (0 : ℝ)),
    hll_tend.eventually (eventually_ge_atTop (100 : ℝ)),
    hll_tend.eventually (eventually_log_le_mul_local (by norm_num : (0 : ℝ) < 1 / 32))]
    with n hsum hkR hlu hlv100 hlogv
  have hlv : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hkR_pos : 0 < paramKReal n := lt_of_lt_of_le (Real.exp_pos 4) hkR
  have hlogkR_ge4 : 4 ≤ Real.log (paramKReal n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hkR
  have hk_pos : 1 ≤ paramK n := by
    have : (1 : ℝ) ≤ (paramK n : ℝ) := by
      linarith [Real.add_one_le_exp (4 : ℝ), paramKReal_le_paramK n]
    exact_mod_cast this
  have hlogkR_eq : Real.log (paramKReal n) =
      -5 * Real.log 2 + (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) -
        (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
    rw [paramKReal_def, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (div_pos hlu hlv)).ne',
      Real.log_pow, Real.log_inv, Real.log_sqrt (div_nonneg hlu.le hlv.le),
      Real.log_div hlu.ne' hlv.ne']; ring
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2e
  have hratio : Real.exp 1 * (2 * Real.log (Real.log (n : ℝ))) / ((m * paramK n : ℕ) : ℝ) ≤
      Real.exp (-(3 / 4 : ℝ) * Real.log (paramKReal n)) := by
    have hmk_ge : paramKReal n ≤ ((m * paramK n : ℕ) : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast; nlinarith [paramKReal_le_paramK n]
    refine (div_le_div_of_nonneg_left (by positivity) hkR_pos hmk_ge).trans ?_
    rw [← Real.exp_log (by positivity : 0 < Real.exp 1 * (2 * Real.log (Real.log (n : ℝ))) /
        paramKReal n),
      Real.exp_le_exp, Real.log_div (by positivity) hkR_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul two_ne_zero hlv.ne']; linarith
  calc (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (m * paramK n) / ((m * paramK n).factorial : ℝ)
      ≤ (Real.exp 1 * (2 * Real.log (Real.log (n : ℝ))) / ((m * paramK n : ℕ) : ℝ)) ^
          (m * paramK n) :=
        (pow_div_factorial_le_exp_bound _ (sum_nonneg fun _ _ ↦ by positivity)
          (m * paramK n) (Nat.mul_pos hm hk_pos)).trans
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (Real.exp_pos 1).le)
              (by positivity)) _)
    _ ≤ (Real.exp (-(3 / 4 : ℝ) * Real.log (paramKReal n))) ^ (m * paramK n) :=
        pow_le_pow_left₀ (by positivity) hratio _
    _ = Real.exp (((m * paramK n : ℕ) : ℝ) * (-(3 / 4 : ℝ) * Real.log (paramKReal n))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-((3 / 4 : ℝ) * (m : ℝ)) * (paramKReal n * Real.log (paramKReal n))) := by
        refine Real.exp_le_exp.mpr ?_
        have hge : (m : ℝ) * paramKReal n ≤ ((m * paramK n : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_left (paramKReal_le_paramK n) (Nat.cast_nonneg m)
        nlinarith

private lemma eventually_paramAlpha_sq_ge_rpow :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramAlpha n) ^ 2 := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exp_neg_sqrt_le_paramAlpha,
    hlog_tend.eventually (eventually_gt_atTop (0 : ℝ)),
    hlog_tend.eventually (eventually_log_le_mul_local (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 2] with n hlb hlu hlog_u hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans (le_of_eq (Real.sqrt_sq hlu.le))
  calc (n : ℝ) ^ (-(1 / 8 : ℝ))
      = Real.exp (Real.log (n : ℝ) * (-(1 / 8 : ℝ))) := Real.rpow_def_of_pos hn_pos _
    _ ≤ Real.exp (-(2 * (2 : ℝ)⁻¹ ^ 5) *
          Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
        refine Real.exp_le_exp.mpr ?_
        have hcoeff : 2 * (2 : ℝ)⁻¹ ^ 5 ≤ (1 / 8 : ℝ) := by norm_num
        nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))]
    _ = (Real.exp (-(2 : ℝ)⁻¹ ^ 5 *
          Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (paramAlpha n) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hlb 2

private lemma sieve_error_to_mult
    {n d : ℕ} {U S : Finset ℕ} {c : ℝ}
    (hc : 0 < c) (hn : 1 ≤ n) (hd : 1 ≤ d) (hd_le : (d : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hU : U ⊆ primesW n) (hS : S ⊆ U) (hScard : S.card < paramK n)
    (hk1 : 1 ≤ paramK n) (hW2 : 2 ≤ paramW n) (hW4c : 4 / c ≤ paramW n)
    (hnPow : 4 / c ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (htail : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ 3)
    (hprod : c / Real.log (paramW n) ≤ ∏ p ∈ U, (1 - (1 : ℝ) / p))
    (hWpow : (2 * paramW n) ^ (5 * paramK n) ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (halphaW : paramAlpha n ≤ (paramW n)⁻¹ ^ 8)
    (halphaLb : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramAlpha n) ^ 2) :
    2 * ((n : ℝ) / (d : ℝ)) * (∏ p ∈ S, (1 : ℝ) / p) *
        ((∑ p ∈ U, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ)) +
      2 * (((U.card + 1 : ℝ)) ^ (4 * paramK n)) ≤
      (paramAlpha n) ^ 2 *
        ((n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
  have hlogW_le_W : Real.log (paramW n) ≤ paramW n :=
    (Real.log_le_sub_one_of_pos (paramW_pos n)).trans (by linarith)
  have hprod_sdiff : c / Real.log (paramW n) ≤ ∏ p ∈ U \ S, (1 - (1 : ℝ) / p) := by
    refine hprod.trans ?_
    rw [show ∏ p ∈ U, (1 - (1 : ℝ) / p) =
        (∏ p ∈ U \ S, (1 - (1 : ℝ) / p)) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) by
      rw [← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset hS]]
    have hnn : 0 ≤ ∏ p ∈ U \ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp ↦ by
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (mem_primesW.mp (hU (Finset.mem_sdiff.mp hp).1)).1.two_le
      linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) ≤ p)]
    have hle1 : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 1 :=
      (Finset.prod_le_prod₀
        (fun p hp ↦ by
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesW.mp (hU (hS hp))).1.two_le
          linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) ≤ p)])
        (fun p _ ↦ sub_le_self 1 (by positivity))).trans_eq prod_const_one
    nlinarith
  have htail_U : (∑ p ∈ U, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ 3 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
      (sum_le_sum_of_subset_of_nonneg hU fun _ _ _ ↦ by positivity) _)
      (Nat.cast_nonneg _)).trans htail
  have h4a : 4 * paramAlpha n ≤ c / Real.log (paramW n) := by
    have h1 : paramAlpha n ≤ (paramW n)⁻¹ ^ 2 :=
      halphaW.trans (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (one_le_paramW n)) (by norm_num))
    have h2 : 4 * (paramW n)⁻¹ ^ 2 ≤ c / paramW n := by
      have h4 : 4 ≤ paramW n * c := (div_le_iff₀ hc).mp hW4c
      rw [inv_pow, ← div_eq_mul_inv,
        div_le_div_iff₀ (sq_pos_of_pos (paramW_pos n)) (paramW_pos n)]
      nlinarith [paramW_pos n]
    linarith [div_le_div_of_nonneg_left hc.le hlogW_pos hlogW_le_W]
  have hterm1 : 2 * ((n : ℝ) / (d : ℝ)) * (∏ p ∈ S, (1 : ℝ) / p) *
      ((∑ p ∈ U, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ)) ≤
      (1 / 2 : ℝ) * (paramAlpha n) ^ 2 *
        ((n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p))) := by
    have hbase_nn : 0 ≤ (n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) := by positivity
    have hcoeff : 2 * (paramAlpha n) ^ 3 ≤
        (1 / 2 : ℝ) * (paramAlpha n) ^ 2 * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p)) := by
      nlinarith [mul_le_mul_of_nonneg_left (h4a.trans hprod_sdiff) (sq_nonneg (paramAlpha n))]
    calc 2 * ((n : ℝ) / (d : ℝ)) * (∏ p ∈ S, (1 : ℝ) / p) *
            ((∑ p ∈ U, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ))
        = ((n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p)) *
            (2 * ((∑ p ∈ U, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ))) := by
          ring
      _ ≤ ((n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p)) *
            ((1 / 2 : ℝ) * (paramAlpha n) ^ 2 * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p))) :=
          mul_le_mul_of_nonneg_left (by linarith) hbase_nn
      _ = (1 / 2 : ℝ) * (paramAlpha n) ^ 2 *
            ((n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p))) := by
          ring
  have hprodS_lb : ((2 * paramW n) ^ (paramK n))⁻¹ ≤ ∏ p ∈ S, (1 : ℝ) / p := by
    have hle : ∏ p ∈ S, (p : ℝ) ≤ (2 * paramW n) ^ (paramK n) :=
      ((Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        fun p hp ↦ by linarith [(mem_primesW.mp (hU (hS hp))).2, paramW_pos n]).trans_eq
        (prod_const _)).trans (pow_le_pow_right₀ (by linarith [one_le_paramW n]) hScard.le)
    have hprod_pos : 0 < ∏ p ∈ S, (p : ℝ) :=
      prod_pos fun p hp ↦ Nat.cast_pos.mpr (mem_primesW.mp (hU (hS hp))).1.pos
    exact (inv_anti₀ hprod_pos hle).trans_eq (by
      rw [← Finset.prod_inv_distrib]; exact prod_congr rfl fun _ _ ↦ (one_div _).symm)
  have hUcard : ((U.card + 1 : ℝ)) ≤ 2 * paramW n := by
    have h1 : (U.card : ℝ) ≤ ((primesW n).card : ℝ) := Nat.cast_le.mpr (card_le_card hU)
    linarith [card_primesW_le n, one_le_paramW n]
  have hnd_lb : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hd_pos).mpr <|
      (mul_le_mul_of_nonneg_left hd_le (Real.rpow_pos_of_pos hn_pos _).le).trans_eq
        (by rw [← Real.rpow_add hn_pos]; norm_num)
  have hlogW_le_n18 : Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    hlogW_le_W.trans (((by linarith [paramW_pos n] : paramW n ≤ 2 * paramW n).trans_eq
      (pow_one _).symm).trans ((pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega)).trans
      hWpow))
  have hterm2_num : 4 * (2 * paramW n) ^ (5 * paramK n) * (Real.log (paramW n) / c) ≤
      (paramAlpha n) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hprod_exp : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤
        (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    calc 4 * (2 * paramW n) ^ (5 * paramK n) * (Real.log (paramW n) / c)
        = (4 / c) * (2 * paramW n) ^ (5 * paramK n) * Real.log (paramW n) := by ring
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul (mul_le_mul hnPow hWpow (by positivity) (by positivity))
            hlogW_le_n18 hlogW_pos.le (by positivity)
      _ ≤ (paramAlpha n) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) :=
          hprod_exp.trans (mul_le_mul_of_nonneg_right halphaLb (Real.rpow_pos_of_pos hn_pos _).le)
  have hterm2 : 2 * (((U.card + 1 : ℝ)) ^ (4 * paramK n)) ≤
      (1 / 2 : ℝ) * (paramAlpha n) ^ 2 *
        ((n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p))) := by
    have hpow_split : (2 * paramW n) ^ (4 * paramK n) * (2 * paramW n) ^ (paramK n) =
        (2 * paramW n) ^ (5 * paramK n) := by rw [← pow_add]; congr 1; omega
    have h2Wk_pos : 0 < (2 * paramW n) ^ (paramK n) := pow_pos (by positivity) _
    have hmain_lb : (n : ℝ) ^ (2 / 3 : ℝ) * ((2 * paramW n) ^ (paramK n))⁻¹ *
        (c / Real.log (paramW n)) ≤
        (n : ℝ) / (d : ℝ) * (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ U \ S, (1 - (1 : ℝ) / p)) :=
      mul_le_mul (mul_le_mul hnd_lb hprodS_lb (by positivity) (by positivity))
        hprod_sdiff (by positivity) (by positivity)
    have hstep : 2 * ((2 * paramW n) ^ (4 * paramK n)) ≤
        (1 / 2 : ℝ) * (paramAlpha n) ^ 2 *
          ((n : ℝ) ^ (2 / 3 : ℝ) * ((2 * paramW n) ^ (paramK n))⁻¹ *
            (c / Real.log (paramW n))) := by
      have hrw : 2 * ((2 * paramW n) ^ (4 * paramK n)) =
          (4 * (2 * paramW n) ^ (5 * paramK n) * (Real.log (paramW n) / c)) *
            ((1 / 2 : ℝ) * ((2 * paramW n) ^ (paramK n))⁻¹ * (c / Real.log (paramW n))) := by
        rw [← hpow_split]; field_simp [h2Wk_pos.ne', hc.ne', hlogW_pos.ne']; ring
      rw [hrw]
      exact (mul_le_mul_of_nonneg_right hterm2_num (by positivity)).trans_eq (by ring)
    have hcard_pow : 2 * (((U.card + 1 : ℝ)) ^ (4 * paramK n)) ≤
        2 * ((2 * paramW n) ^ (4 * paramK n)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hUcard _) (by norm_num)
    exact hcard_pow.trans (hstep.trans (mul_le_mul_of_nonneg_left hmain_lb (by positivity)))
  linarith

private lemma eventually_sieve_params :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ paramK n ∧ 2 ≤ paramW n ∧ 4 / c ≤ paramW n ∧
      4 / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ) ≤
        (paramAlpha n) ^ 3 ∧
      c / Real.log (paramW n) ≤ ∏ p ∈ primesW n, (1 - (1 : ℝ) / p) ∧
      c / Real.log (paramW n) ≤ ∏ p ∈ oddPrimesW n, (1 - (1 : ℝ) / p) ∧
      (2 * paramW n) ^ (5 * paramK n) ≤ (n : ℝ) ^ (1 / 8 : ℝ) ∧
      paramAlpha n ≤ (paramW n)⁻¹ ^ 8 ∧
      (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramAlpha n) ^ 2 := by
  obtain ⟨cA, hcA, hprodA⟩ := eventually_prod_one_sub_inv_prime_ge
  obtain ⟨cO, hcO, hprodO⟩ := eventually_prod_one_sub_inv_oddPrime_ge
  let c : ℝ := min cA cO
  have hc : 0 < c := lt_min hcA hcO
  refine ⟨c, hc, ?_⟩
  have hn14 : ∀ᶠ n : ℕ in atTop, 4 / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / c)
  filter_upwards [eventually_ge_atTop 1, tendsto_paramK.eventually (eventually_ge_atTop 1),
    tendsto_paramW.eventually (eventually_ge_atTop (max 2 (4 / c))), hn14,
    eventually_sieve_tail_mul 4 (by omega),
    tendsto_paramW.eventually hprodA, tendsto_paramW.eventually hprodO,
    eventually_paramW_pow_paramK_le, eventually_paramAlpha_le_inv_paramW_pow,
    eventually_paramAlpha_sq_ge_rpow]
    with n hn1 hk1 hWbig hnpow htail hA hO hWpow halphaW halphaLb
  have hW2 : (2 : ℝ) ≤ paramW n := (le_max_left _ _).trans hWbig
  have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
  have htail3 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (4 * paramK n) / ((4 * paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ 3 := htail.trans_eq (by
    rw [paramAlpha_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring)
  refine ⟨hn1, hk1, hW2, (le_max_right _ _).trans hWbig, hnpow, htail3, ?_, ?_, hWpow,
    halphaW, halphaLb⟩
  · rw [primesW_def]
    exact (div_le_div_of_nonneg_right (min_le_left cA cO) hlogW_pos.le).trans hA
  · rw [oddPrimesW_def, primesW_def]
    exact (div_le_div_of_nonneg_right (min_le_right cA cO) hlogW_pos.le).trans hO

private lemma eventually_ge_k_error_bound :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ((∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ)) +
        ((2 * paramW n) ^ (paramK n)) ≤
        (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_sieve_tail_mul 1 le_rfl,
    tendsto_paramKReal.eventually (eventually_ge_atTop (Real.exp 4)),
    eventually_paramW_pow_paramK_le, eventually_paramAlpha_sq_ge_rpow,
    eventually_ge_atTop 1, htend.eventually_ge_atTop 2]
    with n htail hkR hWpow halphaLb hn1 hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htail_k : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
      (1 / 2 : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
    simp only [one_mul, Nat.cast_one, mul_one] at htail
    refine htail.trans ?_
    have hhalf_eq : (paramAlpha n) ^ (1 / 2 : ℝ) =
        Real.exp (-(1 / 2 : ℝ) * (paramKReal n * Real.log (paramKReal n))) := by
      rw [paramAlpha_def, ← Real.exp_mul]; congr 1; ring
    have h12 : (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2 : ℝ)) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)).symm
    rw [hhalf_eq]; nth_rw 1 [h12]; rw [← Real.exp_add, Real.exp_le_exp]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2e
    have hloghalf : -1 ≤ Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]; linarith
    have hkR_ge4 : (4 : ℝ) ≤ paramKReal n := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hlogkR_ge4 : 4 ≤ Real.log (paramKReal n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hkR
    nlinarith
  have ha_half : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramAlpha n) ^ (1 / 2 : ℝ) := by
    have ha_sq : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramAlpha n) ^ (2 : ℝ) := by
      simpa [Real.rpow_two] using halphaLb
    have h1 : ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ (1 / 4 : ℝ) ≤
        ((paramAlpha n) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le ha_sq (by norm_num)
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul (paramAlpha_pos n).le,
      show (2 : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num] at h1
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)).trans h1
  have hWk_le : (2 * paramW n) ^ (paramK n) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    (pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega)).trans hWpow
  have hhalf_le : (2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    calc (2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hn2 (Real.rpow_pos_of_pos hn_pos _).le
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 8 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
  have h1 := mul_le_mul_of_nonneg_left htail_k (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left ha_half hn_pos.le
  linarith

/-! ### Main Theorems: Bucket Sizes and Large-Prime Divisibility -/

private lemma eventually_classB_dvd_approx :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      (∀ p ∈ oddPrimesW n, Nat.Coprime d p) →
      ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
        |(((classB n S).filter (fun m ↦ d ∣ m)).card : ℝ) -
            (n : ℝ) / (d : ℝ) * expectedWeightOdd n S| ≤
          (paramAlpha n) ^ 2 * ((n : ℝ) / (d : ℝ) * expectedWeightOdd n S) := by
  obtain ⟨c, hc, hparams⟩ := eventually_sieve_params
  filter_upwards [hparams] with n
    ⟨hn1, hk1, hW2, hW4c, hnPow, htail, _, hprodO, hWpow, halphaW, halphaLb⟩
  intro d hd hd_le hcop_d S hS hScard
  have hSsub : S ⊆ oddPrimesW n := mem_powerset.mp hS
  have hUprime : ∀ p ∈ oddPrimesW n, p.Prime := fun _ hp ↦ (mem_oddPrimesW.mp hp).1
  rw [show (classB n S).filter (fun m ↦ d ∣ m) = (Finset.Icc 1 n).filter
      (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)) by
      ext m; simp only [mem_filter, mem_classB_iff]; tauto, expectedWeightOdd_def, ← mul_assoc]
  exact (sieve_bucket_error_bound (Finset.Icc 1 n) (oddPrimesW n) S d (4 * paramK n) n
    hUprime hSsub hcop_d (fun T hT ↦ by
      have hpos : 0 < d * (∏ p ∈ S, p) * (∏ p ∈ T, p) :=
        mul_pos (mul_pos (by omega) (prod_pos fun p hp ↦ (hUprime p (hSsub hp)).pos))
          (prod_pos fun p hp ↦ (hUprime p (Finset.mem_sdiff.mp (hT hp)).1).pos)
      simpa [Nat.cast_mul, Nat.cast_prod] using
        abs_card_Icc_filter_dvd_sub_le n (d * (∏ p ∈ S, p) * (∏ p ∈ T, p)) hpos)).trans
    (sieve_error_to_mult hc hn1 hd hd_le (oddPrimesW_subset_primesW n) hSsub
      hScard hk1 hW2 hW4c hnPow htail hprodO hWpow halphaW halphaLb)

private lemma eventually_classC_dvd_approx :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → Odd d → (d : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      (∀ p ∈ oddPrimesW n, Nat.Coprime d p) →
      ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
        |(((classC n S).filter (fun m ↦ d ∣ m)).card : ℝ) -
            (n : ℝ) / (d : ℝ) * expectedWeightOdd n S| ≤
          (paramAlpha n) ^ 2 * ((n : ℝ) / (d : ℝ) * expectedWeightOdd n S) := by
  obtain ⟨c, hc, hparams⟩ := eventually_sieve_params
  filter_upwards [hparams] with n
    ⟨hn1, hk1, hW2, hW4c, hnPow, htail, _, hprodO, hWpow, halphaW, halphaLb⟩
  intro d hd hd_odd hd_le hcop_d S hS hScard
  have hSsub : S ⊆ oddPrimesW n := mem_powerset.mp hS
  have hUprime : ∀ p ∈ oddPrimesW n, p.Prime := fun _ hp ↦ (mem_oddPrimesW.mp hp).1
  rw [show (classC n S).filter (fun m ↦ d ∣ m) = (oddIntervalSet n).filter
      (fun m ↦ d ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ oddPrimesW n \ S, ¬ p ∣ m)) by
      ext m; simp only [mem_filter, mem_classC_iff]; tauto, expectedWeightOdd_def, ← mul_assoc]
  exact (sieve_bucket_error_bound (oddIntervalSet n) (oddPrimesW n) S d (4 * paramK n) n
    hUprime hSsub hcop_d (fun T hT ↦ by
      have hpos : 0 < d * (∏ p ∈ S, p) * (∏ p ∈ T, p) :=
        mul_pos (mul_pos (by omega) (prod_pos fun p hp ↦ (hUprime p (hSsub hp)).pos))
          (prod_pos fun p hp ↦ (hUprime p (Finset.mem_sdiff.mp (hT hp)).1).pos)
      have hodd : Odd (d * (∏ p ∈ S, p) * (∏ p ∈ T, p)) :=
        (hd_odd.mul (odd_prod_of_forall_odd fun p hp ↦ odd_of_mem_oddPrimesW (hSsub hp))).mul
          (odd_prod_of_forall_odd fun p hp ↦
            odd_of_mem_oddPrimesW (Finset.mem_sdiff.mp (hT hp)).1)
      simpa [Nat.cast_mul, Nat.cast_prod] using
        abs_card_oddIntervalSet_filter_dvd_sub_le n (d * (∏ p ∈ S, p) * (∏ p ∈ T, p)) hpos hodd))
    |>.trans (sieve_error_to_mult hc hn1 hd hd_le (oddPrimesW_subset_primesW n) hSsub
      hScard hk1 hW2 hW4c hnPow htail hprodO hWpow halphaW halphaLb)

/-- Bucket-size approximation for $A_S(n)$: eventually for all
$S \subseteq \mathcal{P}_W(n)$ with $|S| < k(n)$,
$||A_S(n)| - n \cdot \mathrm{expectedWeightA}(n, S)| \le \alpha(n)^2 \cdot n \cdot
\mathrm{expectedWeightA}(n, S)$. -/
theorem eventually_card_classA_approx :
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ (primesW n).powerset, S.card < paramK n →
      |((classA n S).card : ℝ) - (n : ℝ) * expectedWeightA n S| ≤
        (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S) := by
  obtain ⟨c, hc, hparams⟩ := eventually_sieve_params
  filter_upwards [hparams] with n
    ⟨hn1, hk1, hW2, hW4c, hnPow, htail, hprodA, _, hWpow, halphaW, halphaLb⟩
  intro S hS hScard
  have hSsub : S ⊆ primesW n := mem_powerset.mp hS
  have hUprime : ∀ p ∈ primesW n, p.Prime := fun _ hp ↦ (mem_primesW.mp hp).1
  have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  rw [show classA n S = (Finset.Icc 1 n).filter
      (fun m ↦ 1 ∣ m ∧ (∀ p ∈ S, p ∣ m) ∧ (∀ p ∈ primesW n \ S, ¬ p ∣ m)) by
      ext m; simp only [mem_classA_iff, mem_filter, one_dvd, true_and], expectedWeightA_def]
  have hsieve := sieve_bucket_error_bound (Finset.Icc 1 n) (primesW n) S 1 (4 * paramK n) n
    hUprime hSsub (fun _ _ ↦ Nat.coprime_one_left _) (fun T hT ↦ by
      have hpos : 0 < 1 * (∏ p ∈ S, p) * (∏ p ∈ T, p) :=
        mul_pos (mul_pos zero_lt_one (prod_pos fun p hp ↦ (hUprime p (hSsub hp)).pos))
          (prod_pos fun p hp ↦ (hUprime p (Finset.mem_sdiff.mp (hT hp)).1).pos)
      simpa [Nat.cast_mul, Nat.cast_prod] using
        abs_card_Icc_filter_dvd_sub_le n (1 * (∏ p ∈ S, p) * (∏ p ∈ T, p)) hpos)
  have hbound := sieve_error_to_mult hc hn1 le_rfl (by simpa using h1le) Subset.rfl hSsub
    hScard hk1 hW2 hW4c hnPow htail hprodA hWpow halphaW halphaLb
  simpa [div_one, mul_assoc] using hsieve.trans hbound

/-- Upper bound on the exceptional class $A_{\ge k}(n)$: eventually
$|A_{\ge k}(n)| \le n \alpha(n)^{1/2}$. -/
theorem eventually_card_classAGe_le :
    ∀ᶠ n : ℕ in atTop, ((classAGe n).card : ℝ) ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_ge_k_error_bound] with n hbound
  rw [show classAGe n =
      (Finset.Icc 1 n).filter (fun m ↦ paramK n ≤ ((primesW n).filter (· ∣ m)).card) by
      ext m; simp only [mem_classAGe_iff, mem_filter, smallPrimeDivisors_def]]
  have hcard := card_ge_k_bound (Finset.Icc 1 n) (primesW n) (paramK n) n
    (fun _ hp ↦ (mem_primesW.mp hp).1) (fun T hT ↦ by
      have hpos : 0 < ∏ p ∈ T, p :=
        prod_pos fun p hp ↦ (mem_primesW.mp ((mem_powersetCard.mp hT).1 hp)).1.pos
      have habs := abs_card_Icc_filter_dvd_sub_le n (∏ p ∈ T, p) hpos
      rw [Nat.cast_prod, abs_le] at habs; linarith)
  have hUcard : (((primesW n).card + 1 : ℝ)) ^ (paramK n) ≤ (2 * paramW n) ^ (paramK n) :=
    pow_le_pow_left₀ (by positivity) (by linarith [card_primesW_le n, one_le_paramW n]) _
  linarith

/-- Bucket-size approximation for $B_S(n)$: eventually for all
$S \subseteq \mathcal{P}_W'(n)$ with $|S| < k(n)$,
$||B_S(n)| - n \cdot \mathrm{expectedWeightOdd}(n, S)| \le \alpha(n)^2 \cdot n \cdot
\mathrm{expectedWeightOdd}(n, S)$. -/
theorem eventually_card_classB_approx :
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
      |((classB n S).card : ℝ) - (n : ℝ) * expectedWeightOdd n S| ≤
        (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightOdd n S) := by
  filter_upwards [eventually_classB_dvd_approx, eventually_ge_atTop 1] with n hB hn1 S hS hScard
  have h1le : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    simpa using Real.one_le_rpow (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
  simpa [one_dvd, div_one] using hB 1 le_rfl h1le (fun _ _ ↦ Nat.coprime_one_left _) S hS hScard

/-- Bucket-size approximation for $C_S(n)$: eventually for all
$S \subseteq \mathcal{P}_W'(n)$ with $|S| < k(n)$,
$||C_S(n)| - n \cdot \mathrm{expectedWeightOdd}(n, S)| \le \alpha(n)^2 \cdot n \cdot
\mathrm{expectedWeightOdd}(n, S)$. -/
theorem eventually_card_classC_approx :
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
      |((classC n S).card : ℝ) - (n : ℝ) * expectedWeightOdd n S| ≤
        (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightOdd n S) := by
  filter_upwards [eventually_classC_dvd_approx, eventually_ge_atTop 1] with n hC hn1 S hS hScard
  have h1le : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    simpa using Real.one_le_rpow (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
  simpa [one_dvd, div_one] using
    hC 1 le_rfl odd_one h1le (fun _ _ ↦ Nat.coprime_one_left _) S hS hScard

private lemma card_oddGe_le_of_div_bound (I : Finset ℕ) (n : ℕ)
    (hdiv : ∀ T ∈ (oddPrimesW n).powersetCard (paramK n),
      ((I.filter (fun m ↦ (∏ p ∈ T, p) ∣ m)).card : ℝ) ≤ (n : ℝ) / (∏ p ∈ T, (p : ℝ)) + 1)
    (hbound : (n : ℝ) * ((∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) /
        ((paramK n).factorial : ℝ)) + ((2 * paramW n) ^ (paramK n)) ≤
      (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) :
    ((I.filter (fun m ↦ paramK n ≤ ((oddPrimesW n).filter (· ∣ m)).card)).card : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
  have hcard := card_ge_k_bound I (oddPrimesW n) (paramK n) n
    (fun _ hp ↦ (mem_oddPrimesW.mp hp).1) hdiv
  have htail_le : (∑ p ∈ oddPrimesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
      (sum_le_sum_of_subset_of_nonneg (oddPrimesW_subset_primesW n) fun _ _ _ ↦ by positivity) _)
      (Nat.cast_nonneg _)
  have hUcard : (((oddPrimesW n).card + 1 : ℝ)) ^ (paramK n) ≤ (2 * paramW n) ^ (paramK n) := by
    have hle : ((oddPrimesW n).card : ℝ) ≤ ((primesW n).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (oddPrimesW_subset_primesW n))
    exact pow_le_pow_left₀ (by positivity) (by linarith [card_primesW_le n, one_le_paramW n]) _
  have hmul := mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg n)
  linarith

/-- Upper bound on the exceptional class $B_{\ge k}(n)$: eventually
$|B_{\ge k}(n)| \le \alpha(n)^{1/2} n$. -/
theorem eventually_card_classBGe_le :
    ∀ᶠ n : ℕ in atTop, ((classBGe n).card : ℝ) ≤ (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
  filter_upwards [eventually_ge_k_error_bound] with n hbound
  rw [show classBGe n =
      (Finset.Icc 1 n).filter (fun m ↦ paramK n ≤ ((oddPrimesW n).filter (· ∣ m)).card) by
      ext m; simp only [mem_classBGe_iff, mem_filter, smallOddPrimeDivisors_def]]
  exact card_oddGe_le_of_div_bound (Finset.Icc 1 n) n (fun T hT ↦ by
    have hpos : 0 < ∏ p ∈ T, p :=
      prod_pos fun p hp ↦ (mem_oddPrimesW.mp ((mem_powersetCard.mp hT).1 hp)).1.pos
    have habs := abs_card_Icc_filter_dvd_sub_le n (∏ p ∈ T, p) hpos
    rw [Nat.cast_prod, abs_le] at habs; linarith) hbound

/-- Upper bound on the exceptional class $C_{\ge k}(n)$: eventually
$|C_{\ge k}(n)| \le \alpha(n)^{1/2} n$. -/
theorem eventually_card_classCGe_le :
    ∀ᶠ n : ℕ in atTop, ((classCGe n).card : ℝ) ≤ (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) := by
  filter_upwards [eventually_ge_k_error_bound] with n hbound
  rw [show classCGe n =
      (oddIntervalSet n).filter (fun m ↦ paramK n ≤ ((oddPrimesW n).filter (· ∣ m)).card) by
      ext m; simp only [mem_classCGe_iff, mem_filter, smallOddPrimeDivisors_def]]
  exact card_oddGe_le_of_div_bound (oddIntervalSet n) n (fun T hT ↦ by
    have hpos : 0 < ∏ p ∈ T, p :=
      prod_pos fun p hp ↦ (mem_oddPrimesW.mp ((mem_powersetCard.mp hT).1 hp)).1.pos
    have hodd : Odd (∏ p ∈ T, p) :=
      odd_prod_of_forall_odd fun p hp ↦ odd_of_mem_oddPrimesW ((mem_powersetCard.mp hT).1 hp)
    have habs := abs_card_oddIntervalSet_filter_dvd_sub_le n (∏ p ∈ T, p) hpos hodd
    rw [Nat.cast_prod, abs_le] at habs; linarith) hbound

private lemma ratio_le_two_div_of_approx {x y w a p : ℝ}
    (hp : 0 < p) (hw : 0 ≤ w) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx : |x - w / p| ≤ a ^ 2 * (w / p)) (hy : |y - w| ≤ a ^ 2 * w) :
    x ≤ 2 * y / p := by
  rw [abs_le] at hx hy
  have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
  have hup : x ≤ (1 + a ^ 2) * w / p := by
    have heq : (1 + a ^ 2) * w / p = w / p + a ^ 2 * (w / p) := by ring
    linarith
  exact hup.trans (div_le_div_of_nonneg_right (by nlinarith) hp.le)

/-- Large-prime divisibility bound in $B_S(n)$ (, repaired):
eventually for every prime $p'$ with $W(n) < p' \le n^{1/3}$ and every
$S \subseteq \mathcal{P}_W'(n)$ with $|S| < k(n)$,
$|B_S(n) \cap \{m : p' \mid m\}| \le 2 |B_S(n)| / p'$. -/
theorem eventually_card_classB_dvd_le :
    ∀ᶠ n : ℕ in atTop, ∀ p' : ℕ, p'.Prime → paramW n < (p' : ℝ) →
      (p' : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
        (((classB n S).filter (fun m ↦ p' ∣ m)).card : ℝ) ≤
          2 * ((classB n S).card : ℝ) / (p' : ℝ) := by
  filter_upwards [eventually_classB_dvd_approx, eventually_card_classB_approx,
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hBdvd hB halpha p' hp' hWlt hp'le S hS hScard
  have hcop : ∀ p ∈ oddPrimesW n, Nat.Coprime p' p := fun p hp ↦
    (Nat.coprime_primes hp' (mem_oddPrimesW.mp hp).1).mpr fun heq ↦ by
      linarith [heq ▸ (mem_oddPrimesW.mp hp).2.2]
  have hdvd := hBdvd p' hp'.one_le hp'le hcop S hS hScard
  rw [show (n : ℝ) / (p' : ℝ) * expectedWeightOdd n S =
      (n : ℝ) * expectedWeightOdd n S / (p' : ℝ) by ring] at hdvd
  exact ratio_le_two_div_of_approx (Nat.cast_pos.mpr hp'.pos)
    (mul_nonneg (Nat.cast_nonneg n) (expectedWeightOdd_nonneg (mem_powerset.mp hS)))
    (paramAlpha_pos n).le halpha hdvd (hB S hS hScard)

/-- Large-prime divisibility bound in $C_S(n)$:
eventually for every prime $p'$ with $W(n) < p' \le n^{1/3}$ and every
$S \subseteq \mathcal{P}_W'(n)$ with $|S| < k(n)$,
$|C_S(n) \cap \{m : p' \mid m\}| \le 2 |C_S(n)| / p'$ and
$|C_S(n) \cap \{m : p' \mid m\}| \le 2 |B_S(n)| / p'$. -/
theorem eventually_card_classC_dvd_le :
    ∀ᶠ n : ℕ in atTop, ∀ p' : ℕ, p'.Prime → paramW n < (p' : ℝ) →
      (p' : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
        (((classC n S).filter (fun m ↦ p' ∣ m)).card : ℝ) ≤
          2 * ((classC n S).card : ℝ) / (p' : ℝ) ∧
        (((classC n S).filter (fun m ↦ p' ∣ m)).card : ℝ) ≤
          2 * ((classB n S).card : ℝ) / (p' : ℝ) := by
  filter_upwards [eventually_classC_dvd_approx, eventually_card_classC_approx,
    eventually_card_classB_approx, tendsto_paramW.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hCdvd hC hB hW2 halpha p' hp' hWlt hp'le S hS hScard
  have hp'_gt2 : 2 < p' := by exact_mod_cast lt_of_le_of_lt hW2 hWlt
  have hcop : ∀ p ∈ oddPrimesW n, Nat.Coprime p' p := fun p hp ↦
    (Nat.coprime_primes hp' (mem_oddPrimesW.mp hp).1).mpr fun heq ↦ by
      linarith [heq ▸ (mem_oddPrimesW.mp hp).2.2]
  have hdvd := hCdvd p' hp'.one_le (hp'.odd_of_ne_two (ne_of_gt hp'_gt2)) hp'le hcop S hS hScard
  rw [show (n : ℝ) / (p' : ℝ) * expectedWeightOdd n S =
      (n : ℝ) * expectedWeightOdd n S / (p' : ℝ) by ring] at hdvd
  have hw_nn : 0 ≤ (n : ℝ) * expectedWeightOdd n S :=
    mul_nonneg (Nat.cast_nonneg n) (expectedWeightOdd_nonneg (mem_powerset.mp hS))
  exact ⟨ratio_le_two_div_of_approx (Nat.cast_pos.mpr hp'.pos) hw_nn
      (paramAlpha_pos n).le halpha hdvd (hC S hS hScard),
    ratio_le_two_div_of_approx (Nat.cast_pos.mpr hp'.pos) hw_nn
      (paramAlpha_pos n).le halpha hdvd (hB S hS hScard)⟩

private lemma card_dvd_le_two_rpow_of_subset_Icc {n p' : ℕ} {A : Finset ℕ}
    (hn : 1 ≤ n) (hp' : (n : ℝ) ^ (1 / 3 : ℝ) < (p' : ℝ)) (hsub : A ⊆ Finset.Icc 1 (2 * n)) :
    ((A.filter (fun m ↦ p' ∣ m)).card : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp'_pos : 0 < p' := by exact_mod_cast lt_trans (Real.rpow_pos_of_pos hn_pos _) hp'
  have hp'_posR : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr hp'_pos
  have h1 : ((A.filter (fun m ↦ p' ∣ m)).card : ℝ) ≤ (2 * (n : ℝ)) / (p' : ℝ) := by
    have hle : (A.filter (fun m ↦ p' ∣ m)).card ≤ 2 * n / p' :=
      (card_le_card (filter_subset_filter _ hsub)).trans
        (le_of_eq (card_Icc_filter_dvd (2 * n) p' hp'_pos))
    have hmul : (p' : ℝ) * ((A.filter (fun m ↦ p' ∣ m)).card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left p' hle).trans (Nat.mul_div_le (2 * n) p')
    exact (le_div_iff₀ hp'_posR).mpr (by linarith)
  refine h1.trans ((div_le_iff₀ hp'_posR).mpr ?_)
  calc 2 * (n : ℝ) = 2 * (n : ℝ) ^ ((2 / 3 : ℝ) + (1 / 3 : ℝ)) := by norm_num
    _ = (2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_add hn_pos]; ring
    _ ≤ (2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (p' : ℝ) :=
        mul_le_mul_of_nonneg_left hp'.le (by positivity)

/-- Trivial divisibility bound in $B_S(n)$ for $p' > n^{1/3}$:
for every $n \ge 1$, every $p' > n^{1/3}$, and every $S$,
$|B_S(n) \cap \{m : p' \mid m\}| \le 2 n^{2/3}$. -/
theorem card_classB_dvd_le_of_gt_cbrt {n p' : ℕ} (hn : 1 ≤ n)
    (hp' : (n : ℝ) ^ (1 / 3 : ℝ) < (p' : ℝ)) (S : Finset ℕ) :
    (((classB n S).filter (fun m ↦ p' ∣ m)).card : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) :=
  card_dvd_le_two_rpow_of_subset_Icc hn hp'
    ((classB_subset_Icc n S).trans (Finset.Icc_subset_Icc_right (by omega)))

/-- Trivial divisibility bound in $C_S(n)$ for $p' > n^{1/3}$:
for every $n \ge 1$, every $p' > n^{1/3}$, and every $S$,
$|C_S(n) \cap \{m : p' \mid m\}| \le 2 n^{2/3}$. -/
theorem card_classC_dvd_le_of_gt_cbrt {n p' : ℕ} (hn : 1 ≤ n)
    (hp' : (n : ℝ) ^ (1 / 3 : ℝ) < (p' : ℝ)) (S : Finset ℕ) :
    (((classC n S).filter (fun m ↦ p' ∣ m)).card : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) :=
  card_dvd_le_two_rpow_of_subset_Icc hn hp'
    ((classC_subset_oddIntervalSet n S).trans (oddIntervalSet_subset_Icc n))

end

end Papers.arxiv_2203_06268
