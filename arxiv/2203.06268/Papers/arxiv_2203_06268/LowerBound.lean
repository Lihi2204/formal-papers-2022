module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_06268.Assignment
public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.LowerBoundProcedure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_06268.Chernoff
import Papers.arxiv_2203_06268.Matchings
import Papers.arxiv_2203_06268.PrimeConstant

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
# Lower Bound on Valid Procedure Runs via Hypergeometric Concentration and Matchings

This module formalizes the missing-edge degree concentration and perfect-matching lower bound
 of Section 3.2 (lines 450–457) of Ashwin Sah and Mehtaab Sawhney,
*Enumerating coprime permutations* (arXiv:2203.06268):

- **Non-coprime neighbor sets and good permutations**:
  `Papers.arxiv_2203_06268.badLeftInClass`, `Papers.arxiv_2203_06268.badRightInClass`,
  `Papers.arxiv_2203_06268.badRightNeighbors`, `Papers.arxiv_2203_06268.badLeftNeighbors`,
  `Papers.arxiv_2203_06268.IsGoodLeftPerm`, and `Papers.arxiv_2203_06268.IsGoodRightPerm`.
- **Large-prime non-neighbor bounds**: `Papers.arxiv_2203_06268.eventually_card_badLeftInClass_le`
  and `Papers.arxiv_2203_06268.eventually_card_badRightInClass_le`.
- **Hypergeometric Chernoff degree concentration on `LeftPerm` and `RightPerm`**:
  `Papers.arxiv_2203_06268.eventually_card_goodLeftPerm_ge` and
  `Papers.arxiv_2203_06268.eventually_card_goodRightPerm_ge` (each holds with fraction $\ge 3/4$).
- **Procedure-run lower bound**:
  `Papers.arxiv_2203_06268.eventually_card_procedureRun_ge`, applying
  `Papers.arxiv_2203_06268.card_perfectMatchings_ge` across all
  disjoint small-prime bucket pairs.

## Source correspondence

Formalizes Section 3.2 (lines 450–457) of `main.tex`
(arXiv:2203.06268):
- Missing-edge degree concentration for $\sigma_1$ and $\sigma_2$ (lines 452–453):
  `IsGoodLeftPerm`, `IsGoodRightPerm`, `eventually_card_goodLeftPerm_ge`,
  `eventually_card_goodRightPerm_ge`.
- Lower bound on $Y = |\mathrm{ProcedureRun}(n, A)|$ (, lines 454–457):
  `eventually_card_procedureRun_ge`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha

@[expose] public section

/-! ### Non-Coprime Neighbor Sets and Good Permutation Predicates -/

/-- Elements of $B_{S_1}(n)$ not coprime to $m_2$. -/
noncomputable def badLeftInClass (n : ℕ) (S₁ : Finset ℕ) (m₂ : ℕ) : Finset ℕ :=
  (classB n S₁).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)

/-- Elements of $C_{S_2}(n)$ not coprime to $m_1$. -/
noncomputable def badRightInClass (n : ℕ) (S₂ : Finset ℕ) (m₁ : ℕ) : Finset ℕ :=
  (classC n S₂).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)

/-- Non-neighbors of $m_2$ inside the left partition piece `partLeft n A σ₁ p`. -/
noncomputable def badRightNeighbors (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n)
    (p : Finset ℕ × Finset ℕ) (m₂ : ℕ) : Finset ℕ :=
  (partLeft n A σ₁ p).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)

/-- Non-neighbors of $m_1$ inside the right partition piece `partRight n A σ₂ p`. -/
noncomputable def badLeftNeighbors (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n)
    (p : Finset ℕ × Finset ℕ) (m₁ : ℕ) : Finset ℕ :=
  (partRight n A σ₂ p).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)

/-- Degree-regularity event for $\sigma_1 : \mathrm{LeftPerm}\ n$: every right vertex in
$C_{S_2}$ (for $(S_1, S_2) \neq (\emptyset, \emptyset)$) has at most
$4 W(n)^{-1/2} \beta(S_1, S_2)$ non-neighbors in `partLeft n A σ₁ (S₁, S_2)`, and every vertex in
$[n]_{\mathrm{o}}$ has at most $(4 W(n)^{-1/2} + \alpha(n)^{1/3}) \beta(\emptyset, \emptyset)$
non-neighbors in `partLeft n A σ₁ (∅, \emptyset)`. -/
def IsGoodLeftPerm (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n) : Prop :=
  (∀ p ∈ disjSmallOddPairs n, p ≠ (∅, ∅) → ∀ m₂ ∈ classC n p.2,
    ((badRightNeighbors n A σ₁ p m₂).card : ℝ) ≤
      4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ)) ∧
  (∀ m₂ ∈ oddIntervalSet n,
    ((badRightNeighbors n A σ₁ (∅, ∅) m₂).card : ℝ) ≤
      (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) * (A.β ∅ ∅ : ℝ))

/-- Degree-regularity event for $\sigma_2 : \mathrm{RightPerm}\ n$: symmetric to `IsGoodLeftPerm`.
-/
def IsGoodRightPerm (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n) : Prop :=
  (∀ p ∈ disjSmallOddPairs n, p ≠ (∅, ∅) → ∀ m₁ ∈ classB n p.1,
    ((badLeftNeighbors n A σ₂ p m₁).card : ℝ) ≤
      4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ)) ∧
  (∀ m₁ ∈ Finset.Icc 1 n,
    ((badLeftNeighbors n A σ₂ (∅, ∅) m₁).card : ℝ) ≤
      (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) * (A.β ∅ ∅ : ℝ))

end

/-! ### Large-Prime Non-Neighbor Bounds in $B_{S_1}$ and $C_{S_2}$ -/

section LargePrimeNonNeighbors

private lemma mem_badLeftInClass_imp_exists_prime_gt_W {n : ℕ} {S₁ : Finset ℕ}
    (hS₁ : S₁ ⊆ oddPrimesW n) {m₁ m₂ : ℕ} (hm₂_odd : m₂ ∈ oddIntervalSet n)
    (hm₁ : m₁ ∈ badLeftInClass n S₁ m₂)
    (hguard : S₁ = ∅ ∨ ∃ S₂ ⊆ oddPrimesW n, Disjoint S₁ S₂ ∧ m₂ ∈ classC n S₂) :
    ∃ p' ∈ m₂.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ)),
      m₁ ∈ (classB n S₁).filter (fun m : ℕ ↦ p' ∣ m) := by
  obtain ⟨hm₁B, hnotcop⟩ := Finset.mem_filter.mp hm₁
  obtain ⟨p', hp', hp'm₁, hp'm₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
  have hm₂_mem := mem_oddIntervalSet.mp hm₂_odd
  have hm₂_ne : m₂ ≠ 0 := by obtain ⟨k, hk⟩ := hm₂_mem.1; omega
  have hp'2 : p' ≠ 2 := fun h2 ↦ by subst h2; obtain ⟨k, hk⟩ := hm₂_mem.1; omega
  have hgtW : paramW n < (p' : ℝ) := by
    by_contra hle; push Not at hle
    have hp'_odd : p' ∈ oddPrimesW n :=
      mem_oddPrimesW.mpr ⟨hp', by have := hp'.two_le; omega, hle⟩
    have hp'S₁ : p' ∈ S₁ :=
      ((mem_classB_iff_smallOddPrimeDivisors hS₁).mp hm₁B).2 ▸
        mem_smallOddPrimeDivisors.mpr ⟨hp'_odd, hp'm₁⟩
    rcases hguard with rfl | ⟨S₂, hS₂, hdisj, hm₂C⟩
    · simp at hp'S₁
    · have hp'S₂ : p' ∈ S₂ :=
        ((mem_classC_iff_smallOddPrimeDivisors hS₂).mp hm₂C).2 ▸
          mem_smallOddPrimeDivisors.mpr ⟨hp'_odd, hp'm₂⟩
      exact Finset.disjoint_left.mp hdisj hp'S₁ hp'S₂
  exact ⟨p', Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', hp'm₂, hm₂_ne⟩, hgtW⟩,
    Finset.mem_filter.mpr ⟨hm₁B, hp'm₁⟩⟩

private lemma mem_badRightInClass_imp_exists_prime_gt_W {n : ℕ} {S₂ : Finset ℕ}
    (hS₂ : S₂ ⊆ oddPrimesW n) {m₁ m₂ : ℕ} (hm₁_icc : m₁ ∈ Finset.Icc 1 n)
    (hm₂ : m₂ ∈ badRightInClass n S₂ m₁)
    (hguard : S₂ = ∅ ∨ ∃ S₁ ⊆ oddPrimesW n, Disjoint S₁ S₂ ∧ m₁ ∈ classB n S₁) :
    ∃ p' ∈ m₁.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ)),
      m₂ ∈ (classC n S₂).filter (fun m : ℕ ↦ p' ∣ m) := by
  obtain ⟨hm₂C, hnotcop⟩ := Finset.mem_filter.mp hm₂
  obtain ⟨p', hp', hp'm₁, hp'm₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotcop
  have hm₁_mem := Finset.mem_Icc.mp hm₁_icc
  have hm₁_ne : m₁ ≠ 0 := by omega
  have hm₂_odd := mem_oddIntervalSet.mp (classC_subset_oddIntervalSet n S₂ hm₂C)
  have hp'2 : p' ≠ 2 := fun h2 ↦ by subst h2; obtain ⟨k, hk⟩ := hm₂_odd.1; omega
  have hgtW : paramW n < (p' : ℝ) := by
    by_contra hle; push Not at hle
    have hp'_odd : p' ∈ oddPrimesW n :=
      mem_oddPrimesW.mpr ⟨hp', by have := hp'.two_le; omega, hle⟩
    have hp'S₂ : p' ∈ S₂ :=
      ((mem_classC_iff_smallOddPrimeDivisors hS₂).mp hm₂C).2 ▸
        mem_smallOddPrimeDivisors.mpr ⟨hp'_odd, hp'm₂⟩
    rcases hguard with rfl | ⟨S₁, hS₁, hdisj, hm₁B⟩
    · simp at hp'S₂
    · have hp'S₁ : p' ∈ S₁ :=
        ((mem_classB_iff_smallOddPrimeDivisors hS₁).mp hm₁B).2 ▸
          mem_smallOddPrimeDivisors.mpr ⟨hp'_odd, hp'm₁⟩
      exact Finset.disjoint_left.mp hdisj hp'S₁ hp'S₂
  exact ⟨p', Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', hp'm₁, hm₁_ne⟩, hgtW⟩,
    Finset.mem_filter.mpr ⟨hm₂C, hp'm₂⟩⟩

private lemma card_primeFactors_gt_cbrt_le_six {n ℓ : ℕ} (hn : 8 ≤ n)
    (hℓ : ℓ ∈ Finset.Icc 1 (2 * n)) :
    (ℓ.primeFactors.filter (fun p : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ))).card ≤ 6 := by
  by_contra hge; push Not at hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hℓ_pos : 0 < ℓ := (Finset.mem_Icc.mp hℓ).1
  set P : Finset ℕ := ℓ.primeFactors.filter (fun p : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ))
  have hprod_le : (∏ p ∈ P, (p : ℝ)) ≤ 2 * (n : ℝ) := by
    have h1 : ∏ p ∈ P, p ≤ 2 * n :=
      (Nat.le_of_dvd hℓ_pos
        (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
          (Nat.prod_primeFactors_dvd ℓ))).trans (Finset.mem_Icc.mp hℓ).2
    simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr h1
  have hpow_le : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 7 ≤ 2 * (n : ℝ) := by
    calc ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 7
        ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ P.card :=
          pow_le_pow_right₀
            (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)) hge
      _ = ∏ _p ∈ P, (n : ℝ) ^ (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ P, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          (fun p hp ↦ (Finset.mem_filter.mp hp).2.le)
      _ ≤ 2 * (n : ℝ) := hprod_le
  have hpow7 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 7 = (n : ℝ) ^ (7 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have h2n_lt : 2 * (n : ℝ) < (n : ℝ) ^ (7 / 3 : ℝ) := by
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2_lt : (2 : ℝ) < (n : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 : (2 : ℝ) ^ (3 : ℕ) < ((n : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (4 / 3 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
        have h4 : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        have h2 : (64 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        rw [h4]; nlinarith
      by_contra hle; push Not at hle
      linarith [pow_le_pow_left₀ (by positivity) hle 3]
    calc 2 * (n : ℝ) < (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right h2_lt hn_pos
      _ = (n : ℝ) ^ (7 / 3 : ℝ) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
  linarith

private lemma sum_dvd_bound_of_prime_bounds {n ℓ : ℕ} (hn : 8 ≤ n)
    (hℓ : ℓ ∈ Finset.Icc 1 (2 * n)) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsum_inv : ∑ p ∈ ℓ.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ)), (1 : ℝ) / p <
      (paramW n) ^ (-(1 / 2 : ℝ)))
    (hle_cbrt : ∀ p ∈ ℓ.primeFactors, paramW n < (p : ℝ) → (p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
      f p ≤ 2 * B / (p : ℝ))
    (hgt_cbrt : ∀ p ∈ ℓ.primeFactors, (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) →
      f p ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) :
    ∑ p ∈ ℓ.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ)), f p ≤
      2 * B * (paramW n) ^ (-(1 / 2 : ℝ)) + 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  set P : Finset ℕ := ℓ.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ))
  set P₁ : Finset ℕ := P.filter (fun p : ℕ ↦ (p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
  set P₂ : Finset ℕ := P.filter (fun p : ℕ ↦ ¬ ((p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)))
  have hsplit : ∑ p ∈ P, f p = ∑ p ∈ P₁, f p + ∑ p ∈ P₂, f p :=
    (Finset.sum_filter_add_sum_filter_not P (fun p : ℕ ↦ (p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)) f).symm
  have h1 : ∑ p ∈ P₁, f p ≤ 2 * B * (paramW n) ^ (-(1 / 2 : ℝ)) := by
    have hsub : ∑ p ∈ P₁, (1 : ℝ) / p ≤ ∑ p ∈ P, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    calc ∑ p ∈ P₁, f p
        ≤ ∑ p ∈ P₁, 2 * B * ((1 : ℝ) / p) := Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨hpP, hpc⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpf, hpW⟩ := Finset.mem_filter.mp hpP
          simpa [div_eq_mul_inv] using hle_cbrt p hpf hpW hpc
      _ = 2 * B * ∑ p ∈ P₁, (1 : ℝ) / p := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * B * ∑ p ∈ P, (1 : ℝ) / p := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ 2 * B * (paramW n) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv.le (by positivity)
  have h2 : ∑ p ∈ P₂, f p ≤ 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hP₂_sub : P₂ ⊆ ℓ.primeFactors.filter (fun p : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ)) :=
      fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
          lt_of_not_ge (Finset.mem_filter.mp hp).2⟩
    have hcard : P₂.card ≤ 6 :=
      (Finset.card_le_card hP₂_sub).trans (card_primeFactors_gt_cbrt_le_six hn hℓ)
    calc ∑ p ∈ P₂, f p
        ≤ ∑ _p ∈ P₂, 2 * (n : ℝ) ^ (2 / 3 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          have hp' := Finset.mem_filter.mp (hP₂_sub hp); exact hgt_cbrt p hp'.1 hp'.2
      _ = (P₂.card : ℝ) * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
  linarith

/-- Eventually, for every valid small-prime pair `(S₁, S₂)` and every `m₂` in `C_{S₂}` (or any
`m₂ ∈ [n]_o` when `S₁ = ∅`), `|badLeftInClass n S₁ m₂| ≤ 2 |B_{S₁}| W(n)^{-1/2} + 12 n^{2/3}`.
-/
theorem eventually_card_badLeftInClass_le :
    ∀ᶠ n : ℕ in atTop, ∀ S₁ ∈ (oddPrimesW n).powerset, S₁.card < paramK n →
      ∀ m₂ ∈ oddIntervalSet n,
        (S₁ = ∅ ∨ ∃ S₂ ⊆ oddPrimesW n, Disjoint S₁ S₂ ∧ m₂ ∈ classC n S₂) →
        ((badLeftInClass n S₁ m₂).card : ℝ) ≤
          2 * ((classB n S₁).card : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) +
            12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  filter_upwards [eventually_card_classB_dvd_le, sum_inv_prime_dvd_gt_W_lt,
    eventually_ge_atTop 8] with n hBdvd hsum_inv hn8 S₁ hS₁ hS₁card m₂ hm₂ hguard
  have hm₂_icc : m₂ ∈ Finset.Icc 1 (2 * n) := oddIntervalSet_subset_Icc n hm₂
  have hcover : badLeftInClass n S₁ m₂ ⊆
      (m₂.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ))).biUnion
        (fun p' ↦ (classB n S₁).filter (fun m : ℕ ↦ p' ∣ m)) := fun m₁ hm₁ ↦ by
    obtain ⟨p', hp', hm₁'⟩ :=
      mem_badLeftInClass_imp_exists_prime_gt_W (mem_powerset.mp hS₁) hm₂ hm₁ hguard
    exact Finset.mem_biUnion.mpr ⟨p', hp', hm₁'⟩
  have hcard_le : ((badLeftInClass n S₁ m₂).card : ℝ) ≤
      ∑ p' ∈ m₂.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ)),
        (((classB n S₁).filter (fun m : ℕ ↦ p' ∣ m)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  refine hcard_le.trans (sum_dvd_bound_of_prime_bounds hn8 hm₂_icc
    (fun p' ↦ (((classB n S₁).filter (fun m : ℕ ↦ p' ∣ m)).card : ℝ)) ((classB n S₁).card : ℝ)
    (Nat.cast_nonneg _) (by simpa [Finset.sum_filter] using hsum_inv m₂ hm₂_icc)
    (fun p' hpf hpW hpc ↦ hBdvd p' (Nat.prime_of_mem_primeFactors hpf) hpW hpc S₁ hS₁ hS₁card)
    (fun p' _ hpc ↦ card_classB_dvd_le_of_gt_cbrt (by omega) hpc S₁))

/-- Eventually, for every valid small-prime pair `(S₁, S₂)` and every `m₁` in `B_{S₁}` (or any
`m₁ ∈ [n]` when `S₂ = ∅`), `|badRightInClass n S₂ m₁| ≤ 2 |C_{S₂}| W(n)^{-1/2} + 12 n^{2/3}`.
-/
theorem eventually_card_badRightInClass_le :
    ∀ᶠ n : ℕ in atTop, ∀ S₂ ∈ (oddPrimesW n).powerset, S₂.card < paramK n →
      ∀ m₁ ∈ Finset.Icc 1 n,
        (S₂ = ∅ ∨ ∃ S₁ ⊆ oddPrimesW n, Disjoint S₁ S₂ ∧ m₁ ∈ classB n S₁) →
        ((badRightInClass n S₂ m₁).card : ℝ) ≤
          2 * ((classC n S₂).card : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) +
            12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  filter_upwards [eventually_card_classC_dvd_le, sum_inv_prime_dvd_gt_W_lt,
    eventually_ge_atTop 8] with n hCdvd hsum_inv hn8 S₂ hS₂ hS₂card m₁ hm₁ hguard
  have hm₁_icc : m₁ ∈ Finset.Icc 1 (2 * n) := Finset.Icc_subset_Icc_right (by omega) hm₁
  have hcover : badRightInClass n S₂ m₁ ⊆
      (m₁.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ))).biUnion
        (fun p' ↦ (classC n S₂).filter (fun m : ℕ ↦ p' ∣ m)) := fun m₂ hm₂ ↦ by
    obtain ⟨p', hp', hm₂'⟩ :=
      mem_badRightInClass_imp_exists_prime_gt_W (mem_powerset.mp hS₂) hm₁ hm₂ hguard
    exact Finset.mem_biUnion.mpr ⟨p', hp', hm₂'⟩
  have hcard_le : ((badRightInClass n S₂ m₁).card : ℝ) ≤
      ∑ p' ∈ m₁.primeFactors.filter (fun p : ℕ ↦ paramW n < (p : ℝ)),
        (((classC n S₂).filter (fun m : ℕ ↦ p' ∣ m)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  refine hcard_le.trans (sum_dvd_bound_of_prime_bounds hn8 hm₁_icc
    (fun p' ↦ (((classC n S₂).filter (fun m : ℕ ↦ p' ∣ m)).card : ℝ)) ((classC n S₂).card : ℝ)
    (Nat.cast_nonneg _) (by simpa [Finset.sum_filter] using hsum_inv m₁ hm₁_icc)
    (fun p' hpf hpW hpc ↦
      (hCdvd p' (Nat.prime_of_mem_primeFactors hpf) hpW hpc S₂ hS₂ hS₂card).1)
    (fun p' _ hpc ↦ card_classC_dvd_le_of_gt_cbrt (by omega) hpc S₂))

end LargePrimeNonNeighbors

/-! ### Hypergeometric Degree Concentration on `LeftPerm` and `RightPerm` -/

section DegreeConcentration

private noncomputable instance instDecidablePredIsGoodLeftPerm (n : ℕ) (A : BalancedAssignment n) :
    DecidablePred (IsGoodLeftPerm n A) := fun _ ↦ Classical.dec _

private noncomputable instance instDecidablePredIsGoodRightPerm (n : ℕ) (A : BalancedAssignment n) :
    DecidablePred (IsGoodRightPerm n A) := fun _ ↦ Classical.dec _

private lemma card_filter_leftPerm_coord {n : ℕ} (s₁ : smallOddSubsets n)
    (Q : Equiv.Perm (classB n s₁.1) → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun σ₁ : LeftPerm n ↦ Q (σ₁ s₁))).card *
        (classB n s₁.1).card.factorial =
      (Finset.univ.filter Q).card * Fintype.card (LeftPerm n) := by
  classical
  let Rest := ∀ s : {s : smallOddSubsets n // s ≠ s₁}, Equiv.Perm (classB n s.1.1)
  let e : LeftPerm n ≃ Equiv.Perm (classB n s₁.1) × Rest :=
    Equiv.piSplitAt s₁ (fun s : smallOddSubsets n ↦ Equiv.Perm (classB n s.1))
  have hcard_left : Fintype.card (LeftPerm n) =
      (classB n s₁.1).card.factorial * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_coe]
  have hcard_filt : (Finset.univ.filter (fun σ₁ : LeftPerm n ↦ Q (σ₁ s₁))).card =
      (Finset.univ.filter Q).card * Fintype.card Rest := by
    have hbij : (Finset.univ.filter (fun σ₁ : LeftPerm n ↦ Q (σ₁ s₁))).card =
        ((Finset.univ.filter Q) ×ˢ (Finset.univ : Finset Rest)).card := by
      refine Finset.card_bij (fun σ₁ _ ↦ e σ₁) (fun σ₁ hσ₁ ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ?_)
      · rw [Finset.mem_filter] at hσ₁
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁.2⟩, Finset.mem_univ _⟩
      · obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hq := (Finset.mem_filter.mp hp1).2
        dsimp only [e]; rw [Equiv.piSplitAt_symm_apply]; simp only [↓reduceDIte]; exact hq
    rw [hbij, Finset.card_product, Finset.card_univ]
  rw [hcard_filt, hcard_left]; ring

private lemma card_filter_rightPerm_coord {n : ℕ} (s₂ : smallOddSubsets n)
    (Q : Equiv.Perm (classC n s₂.1) → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun σ₂ : RightPerm n ↦ Q (σ₂ s₂))).card *
        (classC n s₂.1).card.factorial =
      (Finset.univ.filter Q).card * Fintype.card (RightPerm n) := by
  classical
  let Rest := ∀ s : {s : smallOddSubsets n // s ≠ s₂}, Equiv.Perm (classC n s.1.1)
  let e : RightPerm n ≃ Equiv.Perm (classC n s₂.1) × Rest :=
    Equiv.piSplitAt s₂ (fun s : smallOddSubsets n ↦ Equiv.Perm (classC n s.1))
  have hcard_right : Fintype.card (RightPerm n) =
      (classC n s₂.1).card.factorial * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_coe]
  have hcard_filt : (Finset.univ.filter (fun σ₂ : RightPerm n ↦ Q (σ₂ s₂))).card =
      (Finset.univ.filter Q).card * Fintype.card Rest := by
    have hbij : (Finset.univ.filter (fun σ₂ : RightPerm n ↦ Q (σ₂ s₂))).card =
        ((Finset.univ.filter Q) ×ˢ (Finset.univ : Finset Rest)).card := by
      refine Finset.card_bij (fun σ₂ _ ↦ e σ₂) (fun σ₂ hσ₂ ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ?_)
      · rw [Finset.mem_filter] at hσ₂
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₂.2⟩, Finset.mem_univ _⟩
      · obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hq := (Finset.mem_filter.mp hp1).2
        dsimp only [e]; rw [Equiv.piSplitAt_symm_apply]; simp only [↓reduceDIte]; exact hq
    rw [hbij, Finset.card_product, Finset.card_univ]
  rw [hcard_filt, hcard_right]; ring

private noncomputable def targetLeftSlice (n : ℕ) (A : BalancedAssignment n)
    (S₁ S₂ : Finset ℕ) : Finset ℕ :=
  (classB n S₁).filter (fun m₁ ↦
    ∃ hm : m₁ ∈ Finset.Icc 1 n, A.φ₁ ⟨m₁, hm⟩ = some S₂)

private noncomputable def targetRightSlice (n : ℕ) (A : BalancedAssignment n)
    (S₁ S₂ : Finset ℕ) : Finset ℕ :=
  (classC n S₂).filter (fun m₂ ↦
    ∃ hm : m₂ ∈ oddIntervalSet n, A.φ₂ ⟨m₂, hm⟩ = some S₁)

private lemma targetLeftSlice_subset (n : ℕ) (A : BalancedAssignment n) (S₁ S₂ : Finset ℕ) :
    targetLeftSlice n A S₁ S₂ ⊆ classB n S₁ := Finset.filter_subset _ _

private lemma targetRightSlice_subset (n : ℕ) (A : BalancedAssignment n) (S₁ S₂ : Finset ℕ) :
    targetRightSlice n A S₁ S₂ ⊆ classC n S₂ := Finset.filter_subset _ _

private lemma badLeftInClass_subset (n : ℕ) (S₁ : Finset ℕ) (m₂ : ℕ) :
    badLeftInClass n S₁ m₂ ⊆ classB n S₁ := Finset.filter_subset _ _

private lemma badRightInClass_subset (n : ℕ) (S₂ : Finset ℕ) (m₁ : ℕ) :
    badRightInClass n S₂ m₁ ⊆ classC n S₂ := Finset.filter_subset _ _

private lemma card_targetLeftSlice_eq {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) {S₁ S₂ : Finset ℕ}
    (hS₁sub : S₁ ⊆ oddPrimesW n) (hS₂sub : S₂ ⊆ oddPrimesW n)
    (hS₁card : S₁.card < paramK n) (hS₂card : S₂.card < paramK n) :
    (targetLeftSlice n A S₁ S₂).card = A.β S₁ S₂ := by
  rw [(hA.2.2.2.2.2.1 S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card).1]
  refine Finset.card_bij (fun m₁ hm₁ ↦ ⟨m₁, (Finset.mem_filter.mp hm₁).2.1⟩)
    (fun m₁ hm₁ ↦ by
      obtain ⟨hmB, hm, hφ⟩ := Finset.mem_filter.mp hm₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmB, hφ⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun y hy ↦ by
      obtain ⟨_, hyB, hyφ⟩ := Finset.mem_filter.mp hy
      exact ⟨(y : ℕ), Finset.mem_filter.mpr ⟨hyB, y.2, hyφ⟩, Subtype.ext rfl⟩)

private lemma card_targetRightSlice_eq {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) {S₁ S₂ : Finset ℕ}
    (hS₁sub : S₁ ⊆ oddPrimesW n) (hS₂sub : S₂ ⊆ oddPrimesW n)
    (hS₁card : S₁.card < paramK n) (hS₂card : S₂.card < paramK n) :
    (targetRightSlice n A S₁ S₂).card = A.β S₁ S₂ := by
  rw [(hA.2.2.2.2.2.1 S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card).2.1]
  refine Finset.card_bij (fun m₂ hm₂ ↦ ⟨m₂, (Finset.mem_filter.mp hm₂).2.1⟩)
    (fun m₂ hm₂ ↦ by
      obtain ⟨hmC, hm, hφ⟩ := Finset.mem_filter.mp hm₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmC, hφ⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x hx ↦ by
      obtain ⟨_, hxC, hxφ⟩ := Finset.mem_filter.mp hx
      exact ⟨(x : ℕ), Finset.mem_filter.mpr ⟨hxC, x.2, hxφ⟩, Subtype.ext rfl⟩)

private lemma card_bad_leftBucket_eq_permSliceInterCard {n : ℕ} (A : BalancedAssignment n)
    (σ₁ : LeftPerm n) {S₁ : Finset ℕ} (hS₁ : S₁ ∈ smallOddSubsets n) (S₂ : Finset ℕ) (m₂ : ℕ) :
    ((leftBucket n A σ₁ S₁ S₂).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card =
      permSliceInterCard (classB n S₁)
        (targetLeftSlice n A S₁ S₂) (badLeftInClass n S₁ m₂) (σ₁ ⟨S₁, hS₁⟩) := by
  rw [permSliceInterCard_def, leftBucket_def]
  refine Finset.card_bij (fun m₁ hm₁ ↦ ⟨m₁, (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1⟩)
    (fun m₁ hm₁ ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ?_)
  · obtain ⟨hmL, hnc⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨hmB, hmI, hφ⟩ := Finset.mem_filter.mp hmL
    have hcoe := liftLeftPerm_coe_bucket σ₁ hS₁ ⟨m₁, hmB⟩
    have hsub : (⟨(σ₁ ⟨S₁, hS₁⟩ ⟨m₁, hmB⟩ : ℕ),
        classB_subset_Icc n S₁ (σ₁ ⟨S₁, hS₁⟩ ⟨m₁, hmB⟩).2⟩ : Finset.Icc 1 n) =
        liftLeftPerm n σ₁ ⟨m₁, hmI⟩ := Subtype.ext hcoe.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨(σ₁ ⟨S₁, hS₁⟩ ⟨m₁, hmB⟩).2,
        classB_subset_Icc n S₁ (σ₁ ⟨S₁, hS₁⟩ ⟨m₁, hmB⟩).2, ?_⟩,
      Finset.mem_filter.mpr ⟨hmB, hnc⟩⟩
    rwa [hsub]
  · obtain ⟨_, hmemT, hmemM⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, _, hφ⟩ := Finset.mem_filter.mp hmemT
    have hcoe := liftLeftPerm_coe_bucket σ₁ hS₁ x
    have hsub : liftLeftPerm n σ₁ ⟨(x : ℕ), classB_subset_Icc n S₁ x.2⟩ =
        ⟨(σ₁ ⟨S₁, hS₁⟩ x : ℕ), classB_subset_Icc n S₁ (σ₁ ⟨S₁, hS₁⟩ x).2⟩ := Subtype.ext hcoe
    rw [← hsub] at hφ
    exact ⟨(x : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.2,
      classB_subset_Icc n S₁ x.2, hφ⟩, (Finset.mem_filter.mp hmemM).2⟩, rfl⟩

private lemma card_bad_rightBucket_eq_permSliceInterCard {n : ℕ} (A : BalancedAssignment n)
    (σ₂ : RightPerm n) (S₁ : Finset ℕ) {S₂ : Finset ℕ} (hS₂ : S₂ ∈ smallOddSubsets n) (m₁ : ℕ) :
    ((rightBucket n A σ₂ S₁ S₂).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card =
      permSliceInterCard (classC n S₂)
        (targetRightSlice n A S₁ S₂) (badRightInClass n S₂ m₁) (σ₂ ⟨S₂, hS₂⟩) := by
  rw [permSliceInterCard_def, rightBucket_def]
  refine Finset.card_bij (fun m₂ hm₂ ↦ ⟨m₂, (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1⟩)
    (fun m₂ hm₂ ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
  · obtain ⟨hmR, hnc⟩ := Finset.mem_filter.mp hm₂
    obtain ⟨hmC, hmO, hφ⟩ := Finset.mem_filter.mp hmR
    have hcoe := liftRightPerm_coe_bucket σ₂ hS₂ ⟨m₂, hmC⟩
    have hsub : (⟨(σ₂ ⟨S₂, hS₂⟩ ⟨m₂, hmC⟩ : ℕ),
        classC_subset_oddIntervalSet n S₂ (σ₂ ⟨S₂, hS₂⟩ ⟨m₂, hmC⟩).2⟩ : oddIntervalSet n) =
        liftRightPerm n σ₂ ⟨m₂, hmO⟩ := Subtype.ext hcoe.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨(σ₂ ⟨S₂, hS₂⟩ ⟨m₂, hmC⟩).2,
        classC_subset_oddIntervalSet n S₂ (σ₂ ⟨S₂, hS₂⟩ ⟨m₂, hmC⟩).2, ?_⟩,
      Finset.mem_filter.mpr ⟨hmC, hnc⟩⟩
    rwa [hsub]
  · obtain ⟨_, hmemT, hmemM⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, _, hφ⟩ := Finset.mem_filter.mp hmemT
    have hcoe := liftRightPerm_coe_bucket σ₂ hS₂ y
    have hsub : liftRightPerm n σ₂ ⟨(y : ℕ), classC_subset_oddIntervalSet n S₂ y.2⟩ =
        ⟨(σ₂ ⟨S₂, hS₂⟩ y : ℕ), classC_subset_oddIntervalSet n S₂ (σ₂ ⟨S₂, hS₂⟩ y).2⟩ :=
      Subtype.ext hcoe
    rw [← hsub] at hφ
    exact ⟨(y : ℕ), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨y.2, classC_subset_oddIntervalSet n S₂ y.2, hφ⟩,
        (Finset.mem_filter.mp hmemM).2⟩, rfl⟩

private lemma alpha_half_mul_n_le_alpha_cbrt_mul_beta0 {n A_β0 : ℕ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hW_big : max 2 ((36 / c₂) ^ 3) ≤ paramW n)
    (haW : paramAlpha n ≤ (paramW n)⁻¹ ^ 8)
    (hβ0_lb : (1 / 2 : ℝ) * (n : ℝ) * (c₂ / (Real.log (paramW n)) ^ 2) ≤ (A_β0 : ℝ)) :
    2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ) ≤ (paramAlpha n) ^ (1 / 3 : ℝ) * (A_β0 : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [CharP.cast_eq_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (paramAlpha_pos 0).le _) (Nat.cast_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hW_pos : 0 < paramW n := paramW_pos n
  have hW1 : (1 : ℝ) ≤ paramW n := one_le_paramW n
  have hW2 : (2 : ℝ) ≤ paramW n := (le_max_left _ _).trans hW_big
  have ha16_le : (paramAlpha n) ^ (1 / 6 : ℝ) ≤ (paramW n)⁻¹ := by
    have h6_le_8 : (paramW n)⁻¹ ^ 8 ≤ (paramW n)⁻¹ ^ 6 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) (by omega)
    have hpow6 : ((paramAlpha n) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) ≤ ((paramW n)⁻¹) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast ((paramAlpha n) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (paramAlpha_pos n).le]
      norm_num; rw [← inv_pow]; exact haW.trans h6_le_8
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 6 ≠ 0)]
  have hlogW_sq_le : (Real.log (paramW n)) ^ 2 ≤ 9 * (paramW n) ^ (2 / 3 : ℝ) := by
    have hlog13 : Real.log (paramW n) ≤ 3 * (paramW n) ^ (1 / 3 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos (1 / 3 : ℝ))
      rw [Real.log_rpow hW_pos] at h1; linarith
    calc (Real.log (paramW n)) ^ 2
        ≤ (3 * (paramW n) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Real.log_nonneg hW1) hlog13 2
      _ = 9 * ((paramW n) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 9 * (paramW n) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((paramW n) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hW_pos.le]; norm_num
  have hW36 : 36 * (paramW n) ^ (-(1 / 3 : ℝ)) ≤ c₂ := by
    have hW_c₂_cube : (36 / c₂) ^ (3 : ℕ) ≤ paramW n := (le_max_right _ _).trans hW_big
    have hW13 : 36 / c₂ ≤ (paramW n) ^ (1 / 3 : ℝ) := by
      by_contra hlt; push Not at hlt
      have hcubed := pow_lt_pow_left₀ hlt (by positivity) (by omega : 3 ≠ 0)
      rw [← Real.rpow_natCast ((paramW n) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hW_pos.le] at hcubed
      norm_num at hcubed; linarith
    have h1 : 36 ≤ c₂ * (paramW n) ^ (1 / 3 : ℝ) := by rwa [div_le_iff₀ hc₂, mul_comm] at hW13
    rw [Real.rpow_neg hW_pos.le,
      show 36 * ((paramW n) ^ (1 / 3 : ℝ))⁻¹ = 36 / (paramW n) ^ (1 / 3 : ℝ) by ring,
      div_le_iff₀ (Real.rpow_pos_of_pos hW_pos _)]
    linarith
  have hcoeff : 4 * (paramAlpha n) ^ (1 / 6 : ℝ) * (Real.log (paramW n)) ^ 2 ≤ c₂ := by
    calc 4 * (paramAlpha n) ^ (1 / 6 : ℝ) * (Real.log (paramW n)) ^ 2
        ≤ 4 * (paramW n)⁻¹ * (9 * (paramW n) ^ (2 / 3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha16_le (by norm_num)) hlogW_sq_le
            (sq_nonneg _) (by positivity)
      _ = 36 * ((paramW n) ^ (2 / 3 : ℝ) / paramW n) := by ring
      _ = 36 * (paramW n) ^ (-(1 / 3 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one (paramW n)]; rw [← Real.rpow_sub hW_pos]; norm_num
      _ ≤ c₂ := hW36
  have hlogW_sq_pos : 0 < (Real.log (paramW n)) ^ 2 := sq_pos_of_pos (Real.log_pos (by linarith))
  have hmain_coeff : 2 * (paramAlpha n) ^ (1 / 6 : ℝ) ≤
      (1 / 2 : ℝ) * (c₂ / (Real.log (paramW n)) ^ 2) := by
    rw [show (1 / 2 : ℝ) * (c₂ / (Real.log (paramW n)) ^ 2) =
      c₂ / (2 * (Real.log (paramW n)) ^ 2) by ring, le_div_iff₀ (by positivity)]
    linarith
  have ha_split : (paramAlpha n) ^ (1 / 2 : ℝ) =
      (paramAlpha n) ^ (1 / 6 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
  have ha13_nn : 0 ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (paramAlpha_pos n).le _
  calc 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ)
      = (paramAlpha n) ^ (1 / 3 : ℝ) * ((2 * (paramAlpha n) ^ (1 / 6 : ℝ)) * (n : ℝ)) := by
        rw [ha_split]; ring
    _ ≤ (paramAlpha n) ^ (1 / 3 : ℝ) *
          (((1 / 2 : ℝ) * (c₂ / (Real.log (paramW n)) ^ 2)) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmain_coeff hn_pos.le) ha13_nn
    _ ≤ (paramAlpha n) ^ (1 / 3 : ℝ) * (A_β0 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) ha13_nn

private lemma eventually_small_bucket_and_beta_lower_bounds :
    ∀ᶠ n : ℕ in atTop,
      (∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
        (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((classB n S).card : ℝ) ∧
        (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((classC n S).card : ℝ) ∧
        12 * (n : ℝ) ^ (2 / 3 : ℝ) / ((classB n S).card : ℝ) ≤ (paramW n) ^ (-(1 / 2 : ℝ)) ∧
        12 * (n : ℝ) ^ (2 / 3 : ℝ) / ((classC n S).card : ℝ) ≤ (paramW n) ^ (-(1 / 2 : ℝ))) ∧
      (∀ (A : BalancedAssignment n), IsBalancedTemplate n A →
        ∀ p ∈ disjSmallOddPairs n,
          (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (A.β p.1 p.2 : ℝ) ∧
          14 * Real.log (n : ℝ) ≤ (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) ∧
          (A.betaStar₁ : ℝ) ≤ (paramAlpha n) ^ (1 / 3 : ℝ) * (A.β ∅ ∅ : ℝ) ∧
          (A.betaStar₂ : ℝ) ≤ (paramAlpha n) ^ (1 / 3 : ℝ) * (A.β ∅ ∅ : ℝ)) := by
  obtain ⟨c₁, hc₁, hW_c₁⟩ := eventually_prod_one_sub_inv_oddPrime_ge
  obtain ⟨c₂, hc₂, hW_c₂⟩ := eventually_prod_one_sub_two_inv_oddPrime_ge
  have hn116_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
  have hn148_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 48 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 48)).comp tendsto_natCast_atTop_atTop
  have hn716_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (7 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_card_classB_approx, eventually_card_classC_approx,
    eventually_paramW_pow_paramK_le, eventually_paramAlpha_le_inv_paramW_pow,
    tendsto_paramW.eventually hW_c₁, tendsto_paramW.eventually hW_c₂,
    tendsto_paramW.eventually (eventually_ge_atTop (max 2 ((36 / c₂) ^ 3))),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hn116_tend.eventually (eventually_ge_atTop (max (1 / c₁) (1 / c₂))),
    hn148_tend.eventually (eventually_ge_atTop (16 : ℝ)),
    hn716_tend.eventually (eventually_ge_atTop (16900 : ℝ)),
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 4]
    with n hB_ap hC_ap hWk haW hprod1 hprod2 hW_big halpha hc12 hn148 hn716 hk1 hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hW_pos : 0 < paramW n := paramW_pos n
  have hW1 : (1 : ℝ) ≤ paramW n := one_le_paramW n
  have hW2 : (2 : ℝ) ≤ paramW n := (le_max_left _ _).trans hW_big
  have hW18 : paramW n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    (((by linarith : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
      (pow_le_pow_right₀ (by linarith) (by omega))).trans hWk
  have hWk_inv : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := by
    have hpow : (paramW n) ^ paramK n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      ((pow_le_pow_left₀ hW_pos.le (by linarith : paramW n ≤ 2 * paramW n) (paramK n)).trans
        (pow_le_pow_right₀ (by linarith) (by omega))).trans hWk
    rw [inv_pow, Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (pow_pos hW_pos _) hpow
  have hlogW_le : Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h14 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hW_pos] at h14
    have hW14 : (paramW n) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
      calc (paramW n) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hW_pos.le hW18 (by norm_num)
        _ = (n : ℝ) ^ (1 / 32 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    calc Real.log (paramW n) ≤ 4 * (paramW n) ^ (1 / 4 : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 32 : ℝ) :=
          mul_le_mul (by linarith) hW14 (Real.rpow_nonneg hW_pos.le _) (by positivity)
      _ = (n : ℝ) ^ (5 / 96 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hc₁_lb : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c₁ / Real.log (paramW n) := by
    have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) hlogW_pos, one_mul]
    have h1 : 1 / c₁ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := (le_max_left _ _).trans hc12
    have h2 : 1 ≤ c₁ * (n : ℝ) ^ (1 / 16 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
        ((one_div_le hc₁ (Real.rpow_pos_of_pos hn_pos _)).mp h1)
    calc Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := hlogW_le
      _ = 1 * (n : ℝ) ^ (1 / 16 : ℝ) := (one_mul _).symm
      _ ≤ (c₁ * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hn_pos _).le
      _ = c₁ * (((n : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ)) := by ring
      _ = c₁ * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hc₂_lb : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ c₂ / (Real.log (paramW n)) ^ 2 := by
    have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (sq_pos_of_pos hlogW_pos), one_mul]
    have h1 : 1 / c₂ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := (le_max_right _ _).trans hc12
    have h2 : 1 ≤ c₂ * (n : ℝ) ^ (1 / 16 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp
        ((one_div_le hc₂ (Real.rpow_pos_of_pos hn_pos _)).mp h1)
    have hsq : (Real.log (paramW n)) ^ 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Real.log (paramW n)) ^ 2 ≤ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hlogW_pos.le hlogW_le 2
        _ = (n : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h316 : (n : ℝ) ^ (3 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (Real.log (paramW n)) ^ 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hsq
      _ = 1 * (n : ℝ) ^ (1 / 8 : ℝ) := (one_mul _).symm
      _ ≤ (c₂ * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hn_pos _).le
      _ = c₂ * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = c₂ * (n : ℝ) ^ (3 / 16 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ c₂ * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h316 hc₂.le
  have hprod1_odd : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ p ∈ oddPrimesW n, (1 - (1 : ℝ) / p) :=
    hc₁_lb.trans (by rw [oddPrimesW_def, primesW_def]; exact hprod1)
  have hprod2_odd : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ∏ p ∈ oddPrimesW n, (1 - 2 / (p : ℝ)) :=
    hc₂_lb.trans (by rw [oddPrimesW_def, primesW_def]; exact hprod2)
  have hwOdd_lb : ∀ S ∈ (oddPrimesW n).powerset, S.card < paramK n →
      (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ expectedWeightOdd n S := fun S hS hScard ↦ by
    rw [expectedWeightOdd_def]
    have h1 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ p ∈ S, (1 : ℝ) / p := by
      calc (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := hWk_inv
        _ ≤ (paramW n)⁻¹ ^ S.card :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) hScard.le
        _ = ∏ _p ∈ S, (paramW n)⁻¹ := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ S, (1 : ℝ) / p :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
              rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (mem_oddPrimesW.mp
                (mem_powerset.mp hS hp)).1.pos) (mem_oddPrimesW.mp (mem_powerset.mp hS hp)).2.2
    have h2 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p) := by
      refine hprod1_odd.trans ?_
      rw [← Finset.prod_sdiff (Finset.sdiff_subset : oddPrimesW n \ S ⊆ oddPrimesW n)]
      have h01 : ∀ p ∈ oddPrimesW n, 0 ≤ 1 - (1 : ℝ) / p := fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (mem_oddPrimesW.mp hp).1.one_le
        linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr hp1]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun p hp ↦ h01 p (Finset.sdiff_subset hp))
        ((Finset.prod_le_prod₀ (fun p hp ↦ h01 p (Finset.sdiff_subset hp))
          (fun p _ ↦ sub_le_self _ (by positivity))).trans_eq Finset.prod_const_one)
    calc (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (∏ p ∈ S, (1 : ℝ) / p) * (∏ p ∈ oddPrimesW n \ S, (1 - (1 : ℝ) / p)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hW_inv_half : (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (paramW n) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hW_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hW_pos _) ?_
    calc (paramW n) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hW_pos.le hW18 (by norm_num)
      _ = (n : ℝ) ^ (1 / 16 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
  have ha2 : (paramAlpha n) ^ 2 ≤ 1 / 4 := by nlinarith [paramAlpha_pos n]
  refine ⟨fun S hS hScard ↦ ?_, fun A hA p hp ↦ ?_⟩
  · have hB_lo : (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((classB n S).card : ℝ) := by
      have habs := (abs_le.mp (hB_ap S hS hScard)).1
      calc (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)
          = (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; ring_nf
        _ ≤ (1 - (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightOdd n S) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hwOdd_lb S hS hScard) hn_pos.le)
              (mul_nonneg hn_pos.le (Real.rpow_pos_of_pos hn_pos _).le) (by linarith)
        _ ≤ ((classB n S).card : ℝ) := by linarith
    have hC_lo : (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((classC n S).card : ℝ) := by
      have habs := (abs_le.mp (hC_ap S hS hScard)).1
      calc (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)
          = (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; ring_nf
        _ ≤ (1 - (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightOdd n S) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hwOdd_lb S hS hScard) hn_pos.le)
              (mul_nonneg hn_pos.le (Real.rpow_pos_of_pos hn_pos _).le) (by linarith)
        _ ≤ ((classC n S).card : ℝ) := by linarith
    have hratio : 12 * (n : ℝ) ^ (2 / 3 : ℝ) / ((3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ≤
        (paramW n) ^ (-(1 / 2 : ℝ)) := by
      have h16 : 16 * (n : ℝ) ^ (-(1 / 12 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le,
          show 16 * ((n : ℝ) ^ (1 / 12 : ℝ))⁻¹ = 16 / (n : ℝ) ^ (1 / 12 : ℝ) by ring,
          div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _), inv_mul_eq_div,
          le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        calc 16 * (n : ℝ) ^ (1 / 16 : ℝ)
            ≤ (n : ℝ) ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hn148 (Real.rpow_pos_of_pos hn_pos _).le
          _ = (n : ℝ) ^ (1 / 12 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      calc 12 * (n : ℝ) ^ (2 / 3 : ℝ) / ((3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ))
          = 16 * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = 16 * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by rw [← Real.rpow_sub hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (-(1 / 16 : ℝ)) := h16
        _ ≤ (paramW n) ^ (-(1 / 2 : ℝ)) := hW_inv_half
    exact ⟨hB_lo, hC_lo,
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hB_lo).trans hratio,
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hC_lo).trans hratio⟩
  · obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, hdisj⟩ := mem_disjSmallOddPairs.mp hp
    have hjoint_lb : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ jointOddWeight n p.1 p.2 := by
      rw [jointOddWeight_def]
      have h1 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ q ∈ p.1, (1 : ℝ) / q := by
        calc (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := hWk_inv
          _ ≤ (paramW n)⁻¹ ^ p.1.card :=
              pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) hS₁card.le
          _ = ∏ _q ∈ p.1, (paramW n)⁻¹ := (Finset.prod_const _).symm
          _ ≤ ∏ q ∈ p.1, (1 : ℝ) / q :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ by
                rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (mem_oddPrimesW.mp
                  (hS₁sub hq)).1.pos) (mem_oddPrimesW.mp (hS₁sub hq)).2.2
      have h2 : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ∏ q ∈ p.2, (1 : ℝ) / q := by
        calc (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramW n)⁻¹ ^ paramK n := hWk_inv
          _ ≤ (paramW n)⁻¹ ^ p.2.card :=
              pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW1) hS₂card.le
          _ = ∏ _q ∈ p.2, (paramW n)⁻¹ := (Finset.prod_const _).symm
          _ ≤ ∏ q ∈ p.2, (1 : ℝ) / q :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ by
                rw [one_div]; exact inv_anti₀ (Nat.cast_pos.mpr (mem_oddPrimesW.mp
                  (hS₂sub hq)).1.pos) (mem_oddPrimesW.mp (hS₂sub hq)).2.2
      have h3 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ∏ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (1 - 2 / (q : ℝ)) := by
        refine hprod2_odd.trans ?_
        rw [← Finset.prod_sdiff (Finset.sdiff_subset : oddPrimesW n \ (p.1 ∪ p.2) ⊆ oddPrimesW n)]
        have h01 : ∀ q ∈ oddPrimesW n, 0 ≤ 1 - 2 / (q : ℝ) := fun q hq ↦ by
          have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (by have := (mem_oddPrimesW.mp hq).2.1; omega : 3 ≤ q)
          linarith [(div_lt_one (by linarith)).mpr (by linarith : (2 : ℝ) < q)]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun q hq ↦ h01 q (Finset.sdiff_subset hq))
          ((Finset.prod_le_prod₀ (fun q hq ↦ h01 q (Finset.sdiff_subset hq))
            (fun q _ ↦ sub_le_self _ (by positivity))).trans_eq Finset.prod_const_one)
      calc (n : ℝ) ^ (-(1 / 2 : ℝ))
          = ((n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ ((∏ q ∈ p.1, (1 : ℝ) / q) * (∏ q ∈ p.2, (1 : ℝ) / q)) *
              (∏ q ∈ oddPrimesW n \ (p.1 ∪ p.2), (1 - 2 / (q : ℝ))) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
              (by positivity) (by positivity)
    have hβ_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (A.β p.1 p.2 : ℝ) := by
      have habs := (abs_le.mp (hA.2.2.2.2.2.2.1 p.1 p.2 hS₁sub hS₂sub hS₁card hS₂card hdisj)).1
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
          = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; ring_nf
        _ ≤ (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n p.1 p.2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hjoint_lb hn_pos.le)
              (mul_nonneg hn_pos.le (Real.rpow_pos_of_pos hn_pos _).le) (by linarith)
        _ ≤ (A.β p.1 p.2 : ℝ) := by linarith
    have hWβ : 14 * Real.log (n : ℝ) ≤ (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) := by
      have hlog_le : 14 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) := by
        have hpow_pos : 0 < (n : ℝ) ^ (7 / 32 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        have hlog1 : Real.log ((n : ℝ) ^ (7 / 32 : ℝ)) ≤ (n : ℝ) ^ (7 / 32 : ℝ) :=
          (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
        rw [Real.log_rpow hn_pos] at hlog1
        have h732_ge : (130 : ℝ) ≤ (n : ℝ) ^ (7 / 32 : ℝ) := by
          have hsq2 : ((n : ℝ) ^ (7 / 32 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (7 / 16 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (7 / 32 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
          by_contra hlt; push Not at hlt
          linarith [pow_lt_pow_left₀ hlt hpow_pos.le (by omega : 2 ≠ 0)]
        have hsq : (n : ℝ) ^ (7 / 32 : ℝ) ≤ (1 / 130 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) := by
          have h716 : (n : ℝ) ^ (7 / 16 : ℝ) = (n : ℝ) ^ (7 / 32 : ℝ) * (n : ℝ) ^ (7 / 32 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith
        linarith
      calc 14 * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (7 / 16 : ℝ) := hlog_le
        _ = (n : ℝ) ^ (-(1 / 16 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [show (n : ℝ) ^ (-(1 / 16 : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) =
              (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring,
              ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) :=
            mul_le_mul hW_inv_half hβ_lo
              (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hn_pos _).le)
              (Real.rpow_pos_of_pos hW_pos _).le
    have hβ0_lb : (1 / 2 : ℝ) * (n : ℝ) * (c₂ / (Real.log (paramW n)) ^ 2) ≤ (A.β ∅ ∅ : ℝ) := by
      have habs := (abs_le.mp (hA.2.2.2.2.2.2.1 ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
        (by simp; omega) (by simp; omega) (Finset.disjoint_empty_left _))).1
      have hw0 : c₂ / (Real.log (paramW n)) ^ 2 ≤ jointOddWeight n ∅ ∅ := by
        rw [jointOddWeight_def]
        simp only [Finset.prod_empty, one_mul, Finset.empty_union, Finset.sdiff_empty]
        rw [oddPrimesW_def, primesW_def]; exact hprod2
      set w₀ : ℝ := jointOddWeight n ∅ ∅
      set α : ℝ := paramAlpha n
      have h1 : (1 / 2 : ℝ) * (n : ℝ) * (c₂ / (Real.log (paramW n)) ^ 2) ≤
          (1 - 2 * α ^ 2) * ((n : ℝ) * w₀) := by
        rw [mul_assoc (1 / 2 : ℝ)]
        exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hw0 hn_pos.le)
          (mul_nonneg hn_pos.le (div_nonneg hc₂.le (sq_nonneg _))) (by linarith)
      linarith
    have hstar := alpha_half_mul_n_le_alpha_cbrt_mul_beta0 hc₂ hW_big haW hβ0_lb
    exact ⟨hβ_lo, hWβ, hA.2.2.2.2.2.2.2.1.trans hstar, hA.2.2.2.2.2.2.2.2.trans hstar⟩

private lemma card_disjSmallOddPairs_le_rpow {n : ℕ} (hn4 : 4 ≤ n)
    (hWk : (2 * paramW n) ^ (5 * paramK n) ≤ (n : ℝ) ^ (1 / 8 : ℝ)) :
    ((disjSmallOddPairs n).card : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h1 : ((disjSmallOddPairs n).card : ℝ) ≤ ((smallOddSubsets n).card : ℝ) ^ 2 := by
    have hnat : (disjSmallOddPairs n).card ≤ (smallOddSubsets n).card ^ 2 := by
      rw [sq, ← Finset.card_product]; exact Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast hnat
  calc ((disjSmallOddPairs n).card : ℝ)
      ≤ ((smallOddSubsets n).card : ℝ) ^ 2 := h1
    _ ≤ ((2 * paramW n) ^ paramK n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (card_oddPrimesW_powerset_lt_k_le n) 2
    _ = (2 * paramW n) ^ (2 * paramK n) := by ring
    _ ≤ (2 * paramW n) ^ (5 * paramK n) :=
        pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega)
    _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hWk
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

private lemma rpow_five_fourths_add_self_le_quarter_sq {n : ℕ} (hn64 : 64 ≤ n) :
    (n : ℝ) ^ (5 / 4 : ℝ) + (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn64R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
  have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ 2 := by
    have hsq : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ ((1 / 8 : ℝ) * (n : ℝ) ^ 2) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
      have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      nlinarith
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)]
  nlinarith

private lemma hypergeom_chernoff_tail_le_inv_sq {B β M w n : ℝ}
    (hB : 0 < B) (hβ : 0 < β) (hn : 0 < n) (hw : 0 < w) (hM0 : 0 ≤ M)
    (hWβ : 14 * Real.log n ≤ w * β) (hM : M ≤ 3 * B * w) :
    M * β / B ≤ 4 * w * β ∧
      Real.exp (-((4 * w * β - M * β / B) ^ 2) / (4 * w * β + M * β / B)) ≤ n⁻¹ ^ 2 := by
  set ϑ : ℝ := 4 * w * β
  set μ : ℝ := M * β / B
  have hμ_le : μ ≤ 3 * w * β := by
    rw [show 3 * w * β = (3 * B * w) * β / B by field_simp [hB.ne']]
    exact (div_le_div_iff_of_pos_right hB).mpr (mul_le_mul_of_nonneg_right hM hβ.le)
  have hϑ_ge : μ ≤ ϑ := by dsimp only [ϑ]; linarith [show 0 ≤ w * β by positivity]
  refine ⟨hϑ_ge, ?_⟩
  have hwβ : 0 < w * β := by positivity
  have hsum_pos : 0 < ϑ + μ :=
    add_pos_of_pos_of_nonneg (by dsimp only [ϑ]; positivity)
      (div_nonneg (mul_nonneg hM0 hβ.le) hB.le)
  have hquad : (1 / 7 : ℝ) * (w * β) ≤ (ϑ - μ) ^ 2 / (ϑ + μ) := by
    rw [show (1 / 7 : ℝ) * (w * β) = (w * β) / 7 by ring,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hsum_pos]
    dsimp only [ϑ] at *; nlinarith
  have hlogn : 2 * Real.log n ≤ (ϑ - μ) ^ 2 / (ϑ + μ) := by linarith
  calc Real.exp (-((ϑ - μ) ^ 2) / (ϑ + μ))
      = Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ))) := by ring_nf
    _ ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-Real.log n)) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ = n⁻¹ ^ 2 := by rw [Real.exp_neg, Real.exp_log hn]

/-- Eventually, for every balanced template $A$, at least $3/4$ of all bucket-preserving
permutations $\sigma_1 \in \mathrm{LeftPerm}\ n$ satisfy `IsGoodLeftPerm n A σ₁`. -/
theorem eventually_card_goodLeftPerm_ge :
    ∀ᶠ n : ℕ in atTop, ∀ (A : BalancedAssignment n), IsBalancedTemplate n A →
      (3 / 4 : ℝ) * (Fintype.card (LeftPerm n) : ℝ) ≤
        ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦ IsGoodLeftPerm n A σ₁)).card : ℝ) := by
  filter_upwards [eventually_card_badLeftInClass_le, eventually_small_bucket_and_beta_lower_bounds,
    eventually_paramW_pow_paramK_le,
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 64]
    with n hbadL hbounds hWk hk1 hn64 A hA
  obtain ⟨hbuck, hbeta⟩ := hbounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsingle : ∀ (p : Finset ℕ × Finset ℕ) (hp : p ∈ disjSmallOddPairs n) (m₂ : ℕ),
      m₂ ∈ oddIntervalSet n → (p = (∅, ∅) ∨ m₂ ∈ classC n p.2) →
      ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦
          4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
            (((leftBucket n A σ₁ p.1 p.2).filter
              (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) ≤
        (Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2) := by
    intro p hp m₂ hm₂ hcase
    obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, hdisj⟩ := mem_disjSmallOddPairs.mp hp
    have hS₁ : p.1 ∈ smallOddSubsets n := mem_smallOddSubsets.mpr ⟨hS₁sub, hS₁card⟩
    obtain ⟨hB_lo, _, hB_ratio, _⟩ := hbuck p.1 (mem_powerset.mpr hS₁sub) hS₁card
    obtain ⟨hβ_lo, hWβ, _, _⟩ := hbeta A hA p hp
    have hB_pos : (0 : ℝ) < ((classB n p.1).card : ℝ) := lt_of_lt_of_le (by positivity) hB_lo
    have hβ_pos : (0 : ℝ) < (A.β p.1 p.2 : ℝ) := lt_of_lt_of_le (by positivity) hβ_lo
    let ϑ : ℝ := 4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ)
    let M : Finset ℕ := badLeftInClass n p.1 m₂
    let T : Finset ℕ := targetLeftSlice n A p.1 p.2
    have hM_le : (M.card : ℝ) ≤ 3 * ((classB n p.1).card : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) := by
      have hguard : p.1 = ∅ ∨ ∃ S₂ ⊆ oddPrimesW n, Disjoint p.1 S₂ ∧ m₂ ∈ classC n S₂ := by
        rcases hcase with hp0 | hm₂C
        · exact Or.inl (congrArg Prod.fst hp0)
        · exact Or.inr ⟨p.2, hS₂sub, hdisj, hm₂C⟩
      have h1 := hbadL p.1 (mem_powerset.mpr hS₁sub) hS₁card m₂ hm₂ hguard
      have h12 : 12 * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ((classB n p.1).card : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) := by
        have h := (div_le_iff₀ hB_pos).mp hB_ratio; linarith
      linarith
    obtain ⟨hϑ_ge, hexp_le⟩ := hypergeom_chernoff_tail_le_inv_sq hB_pos hβ_pos hn_pos
      (Real.rpow_pos_of_pos (paramW_pos n) _) (Nat.cast_nonneg _) hWβ hM_le
    have hT_card : (T.card : ℝ) = (A.β p.1 p.2 : ℝ) := by
      exact_mod_cast card_targetLeftSlice_eq hA hS₁sub hS₂sub hS₁card hS₂card
    have hslice := card_permSliceInterCard_ge_le (ϑ := ϑ) (badLeftInClass_subset n p.1 m₂)
      (targetLeftSlice_subset n A p.1 p.2) (by rw [hT_card]; exact hϑ_ge)
    have hcoordR : ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦
          ϑ ≤ (permSliceInterCard (classB n p.1) T M (σ₁ ⟨p.1, hS₁⟩) : ℝ))).card : ℝ) *
          ((classB n p.1).card.factorial : ℝ) =
        ((Finset.univ.filter (fun τ : Equiv.Perm (classB n p.1) ↦
          ϑ ≤ (permSliceInterCard (classB n p.1) T M τ : ℝ))).card : ℝ) *
          (Fintype.card (LeftPerm n) : ℝ) := by
      exact_mod_cast card_filter_leftPerm_coord ⟨p.1, hS₁⟩
        (fun τ : Equiv.Perm (classB n p.1) ↦ ϑ ≤ (permSliceInterCard (classB n p.1) T M τ : ℝ))
    have hfac_pos : (0 : ℝ) < ((classB n p.1).card.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle_slice : ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦
          4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
            (((leftBucket n A σ₁ p.1 p.2).filter
              (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) ≤
        ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦
          ϑ ≤ (permSliceInterCard (classB n p.1) T M (σ₁ ⟨p.1, hS₁⟩) : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun σ₁ hσ₁ ↦ by
        rw [Finset.mem_filter] at hσ₁ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← card_bad_leftBucket_eq_permSliceInterCard A σ₁ hS₁ p.2 m₂]
        exact hσ₁.2.le
    refine hle_slice.trans ?_
    rw [← mul_le_mul_iff_of_pos_right hfac_pos, hcoordR]
    calc ((Finset.univ.filter (fun τ : Equiv.Perm (classB n p.1) ↦
            ϑ ≤ (permSliceInterCard (classB n p.1) T M τ : ℝ))).card : ℝ) *
          (Fintype.card (LeftPerm n) : ℝ)
        ≤ (((classB n p.1).card.factorial : ℝ) *
            Real.exp (-((ϑ - (M.card : ℝ) * (T.card : ℝ) / ((classB n p.1).card : ℝ)) ^ 2) /
              (ϑ + (M.card : ℝ) * (T.card : ℝ) / ((classB n p.1).card : ℝ)))) *
            (Fintype.card (LeftPerm n) : ℝ) := mul_le_mul_of_nonneg_right hslice (Nat.cast_nonneg _)
      _ ≤ (((classB n p.1).card.factorial : ℝ) * ((n : ℝ)⁻¹ ^ 2)) *
            (Fintype.card (LeftPerm n) : ℝ) := by
          rw [hT_card]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le hfac_pos.le) (Nat.cast_nonneg _)
      _ = ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) *
            ((classB n p.1).card.factorial : ℝ) := by ring
  let Bad₁ := (disjSmallOddPairs n).biUnion fun p ↦ (classC n p.2).biUnion fun m₂ ↦
    Finset.univ.filter (fun σ₁ : LeftPerm n ↦ 4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
      (((leftBucket n A σ₁ p.1 p.2).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))
  let Bad₂ := (oddIntervalSet n).biUnion fun m₂ ↦ Finset.univ.filter (fun σ₁ : LeftPerm n ↦
    4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β ∅ ∅ : ℝ) <
      (((leftBucket n A σ₁ ∅ ∅).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))
  have hnot_good_sub :
      Finset.univ.filter (fun σ₁ : LeftPerm n ↦ ¬ IsGoodLeftPerm n A σ₁) ⊆ Bad₁ ∪ Bad₂ := by
    intro σ₁ hσ₁; by_contra hnot; rw [Finset.mem_union, not_or] at hnot
    apply (Finset.mem_filter.mp hσ₁).2
    refine ⟨fun p hp hpne m₂ hm₂ ↦ ?_, fun m₂ hm₂ ↦ ?_⟩
    · have h1 : σ₁ ∉ Bad₁ := hnot.1
      simp only [Bad₁, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_lt] at h1
      have heq : badRightNeighbors n A σ₁ p m₂ =
          (leftBucket n A σ₁ p.1 p.2).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂) := by
        dsimp only [badRightNeighbors]
        rw [partLeft_def, ite_eq_right (fun h ↦ False.elim (hpne h))]
      rw [heq]; exact h1 p hp m₂ hm₂
    · have h2 : σ₁ ∉ Bad₂ := hnot.2
      simp only [Bad₂, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_lt] at h2
      have hsub_union : badRightNeighbors n A σ₁ (∅, ∅) m₂ ⊆
          (leftBucket n A σ₁ ∅ ∅).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂) ∪ remLeft n A σ₁ := by
        intro m₁ hm₁; obtain ⟨hm_part, hnc⟩ := Finset.mem_filter.mp hm₁
        rw [partLeft_def] at hm_part
        simp only [↓reduceIte, Finset.mem_union] at hm_part
        rcases hm_part with hb | hr
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hnc⟩)
        · exact Finset.mem_union_right _ hr
      have hcard_le : ((badRightNeighbors n A σ₁ (∅, ∅) m₂).card : ℝ) ≤
          (((leftBucket n A σ₁ ∅ ∅).filter (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ) +
            ((remLeft n A σ₁).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      rw [card_remLeft_eq] at hcard_le
      have hstar := (hbeta A hA (∅, ∅) (empty_pair_mem_disjSmallOddPairs hk1)).2.2.1
      linarith [h2 m₂ hm₂]
  have hBad₁_le : (Bad₁.card : ℝ) ≤
      ((n : ℝ) ^ (5 / 4 : ℝ)) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by
    have h1 : (Bad₁.card : ℝ) ≤ ∑ p ∈ disjSmallOddPairs n, ∑ m₂ ∈ classC n p.2,
          ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦
            4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
              (((leftBucket n A σ₁ p.1 p.2).filter
                (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    refine h1.trans ?_
    have h2 : ∑ p ∈ disjSmallOddPairs n, ∑ m₂ ∈ classC n p.2, _ ≤
        ∑ p ∈ disjSmallOddPairs n, ((classC n p.2).card : ℝ) *
          ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) :=
      Finset.sum_le_sum fun p hp ↦ (Finset.sum_le_sum fun m₂ hm₂ ↦
        hsingle p hp m₂ (classC_subset_oddIntervalSet n p.2 hm₂) (Or.inr hm₂)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    refine h2.trans ?_
    have hC_le_n : ∀ p ∈ disjSmallOddPairs n, ((classC n p.2).card : ℝ) ≤ (n : ℝ) := fun p _ ↦ by
      exact_mod_cast (Finset.card_le_card (classC_subset_oddIntervalSet n p.2)).trans_eq
        (card_oddIntervalSet n)
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
    calc ∑ p ∈ disjSmallOddPairs n,
          ((classC n p.2).card : ℝ) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2))
        ≤ ∑ _p ∈ disjSmallOddPairs n,
            (n : ℝ) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hC_le_n p hp) (by positivity)
      _ = ((disjSmallOddPairs n).card : ℝ) *
            ((n : ℝ) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) *
            ((n : ℝ) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2))) :=
          mul_le_mul_of_nonneg_right (card_disjSmallOddPairs_le_rpow (by omega) hWk) (by positivity)
      _ = ((n : ℝ) ^ (5 / 4 : ℝ)) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by
          rw [← mul_assoc, hpow]
  have hBad₂_le : (Bad₂.card : ℝ) ≤
      (n : ℝ) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by
    have h1 : (Bad₂.card : ℝ) ≤ ∑ m₂ ∈ oddIntervalSet n,
          ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦
            4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β ∅ ∅ : ℝ) <
              (((leftBucket n A σ₁ ∅ ∅).filter
                (fun m₁ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_sum fun m₂ hm₂ ↦
      hsingle (∅, ∅) (empty_pair_mem_disjSmallOddPairs hk1) m₂ hm₂ (Or.inl rfl)).trans_eq ?_)
    rw [Finset.sum_const, card_oddIntervalSet, nsmul_eq_mul]
  have hBad_tot : ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦ ¬ IsGoodLeftPerm n A σ₁)).card : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card (LeftPerm n) : ℝ) := by
    have hsub : ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦ ¬ IsGoodLeftPerm n A σ₁)).card : ℝ) ≤
        (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hnot_good_sub).trans (Finset.card_union_le _ _)
    calc ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦ ¬ IsGoodLeftPerm n A σ₁)).card : ℝ)
        ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := hsub
      _ ≤ ((n : ℝ) ^ (5 / 4 : ℝ) + (n : ℝ)) *
            ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by linarith
      _ ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * ((Fintype.card (LeftPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_right (rpow_five_fourths_add_self_le_quarter_sq hn64) (by positivity)
      _ = (1 / 4 : ℝ) * (Fintype.card (LeftPerm n) : ℝ) := by field_simp [hn_pos.ne']
  have hcomp := Finset.card_filter_add_card_filter_not
    (fun σ₁ : LeftPerm n ↦ IsGoodLeftPerm n A σ₁) (s := Finset.univ)
  rw [Finset.card_univ] at hcomp
  have hcompR : ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦ IsGoodLeftPerm n A σ₁)).card : ℝ) +
      ((Finset.univ.filter (fun σ₁ : LeftPerm n ↦ ¬ IsGoodLeftPerm n A σ₁)).card : ℝ) =
      (Fintype.card (LeftPerm n) : ℝ) := by exact_mod_cast hcomp
  linarith

/-- Eventually, for every balanced template $A$, at least $3/4$ of all bucket-preserving
permutations $\sigma_2 \in \mathrm{RightPerm}\ n$ satisfy `IsGoodRightPerm n A σ₂`. -/
theorem eventually_card_goodRightPerm_ge :
    ∀ᶠ n : ℕ in atTop, ∀ (A : BalancedAssignment n), IsBalancedTemplate n A →
      (3 / 4 : ℝ) * (Fintype.card (RightPerm n) : ℝ) ≤
        ((Finset.univ.filter (fun σ₂ : RightPerm n ↦ IsGoodRightPerm n A σ₂)).card : ℝ) := by
  filter_upwards [eventually_card_badRightInClass_le, eventually_small_bucket_and_beta_lower_bounds,
    eventually_paramW_pow_paramK_le,
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 64]
    with n hbadR hbounds hWk hk1 hn64 A hA
  obtain ⟨hbuck, hbeta⟩ := hbounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsingle : ∀ (p : Finset ℕ × Finset ℕ) (hp : p ∈ disjSmallOddPairs n) (m₁ : ℕ),
      m₁ ∈ Finset.Icc 1 n → (p = (∅, ∅) ∨ m₁ ∈ classB n p.1) →
      ((Finset.univ.filter (fun σ₂ : RightPerm n ↦
          4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
            (((rightBucket n A σ₂ p.1 p.2).filter
              (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) ≤
        (Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2) := by
    intro p hp m₁ hm₁ hcase
    obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, hdisj⟩ := mem_disjSmallOddPairs.mp hp
    have hS₂ : p.2 ∈ smallOddSubsets n := mem_smallOddSubsets.mpr ⟨hS₂sub, hS₂card⟩
    obtain ⟨_, hC_lo, _, hC_ratio⟩ := hbuck p.2 (mem_powerset.mpr hS₂sub) hS₂card
    obtain ⟨hβ_lo, hWβ, _, _⟩ := hbeta A hA p hp
    have hC_pos : (0 : ℝ) < ((classC n p.2).card : ℝ) := lt_of_lt_of_le (by positivity) hC_lo
    have hβ_pos : (0 : ℝ) < (A.β p.1 p.2 : ℝ) := lt_of_lt_of_le (by positivity) hβ_lo
    let ϑ : ℝ := 4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ)
    let M : Finset ℕ := badRightInClass n p.2 m₁
    let T : Finset ℕ := targetRightSlice n A p.1 p.2
    have hM_le : (M.card : ℝ) ≤ 3 * ((classC n p.2).card : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) := by
      have hguard : p.2 = ∅ ∨ ∃ S₁ ⊆ oddPrimesW n, Disjoint S₁ p.2 ∧ m₁ ∈ classB n S₁ := by
        rcases hcase with hp0 | hm₁B
        · exact Or.inl (congrArg Prod.snd hp0)
        · exact Or.inr ⟨p.1, hS₁sub, hdisj, hm₁B⟩
      have h1 := hbadR p.2 (mem_powerset.mpr hS₂sub) hS₂card m₁ hm₁ hguard
      have h12 : 12 * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ((classC n p.2).card : ℝ) * (paramW n) ^ (-(1 / 2 : ℝ)) := by
        have h := (div_le_iff₀ hC_pos).mp hC_ratio; linarith
      linarith
    obtain ⟨hϑ_ge, hexp_le⟩ := hypergeom_chernoff_tail_le_inv_sq hC_pos hβ_pos hn_pos
      (Real.rpow_pos_of_pos (paramW_pos n) _) (Nat.cast_nonneg _) hWβ hM_le
    have hT_card : (T.card : ℝ) = (A.β p.1 p.2 : ℝ) := by
      exact_mod_cast card_targetRightSlice_eq hA hS₁sub hS₂sub hS₁card hS₂card
    have hslice := card_permSliceInterCard_ge_le (ϑ := ϑ) (badRightInClass_subset n p.2 m₁)
      (targetRightSlice_subset n A p.1 p.2) (by rw [hT_card]; exact hϑ_ge)
    have hcoordR : ((Finset.univ.filter (fun σ₂ : RightPerm n ↦
          ϑ ≤ (permSliceInterCard (classC n p.2) T M (σ₂ ⟨p.2, hS₂⟩) : ℝ))).card : ℝ) *
          ((classC n p.2).card.factorial : ℝ) =
        ((Finset.univ.filter (fun τ : Equiv.Perm (classC n p.2) ↦
          ϑ ≤ (permSliceInterCard (classC n p.2) T M τ : ℝ))).card : ℝ) *
          (Fintype.card (RightPerm n) : ℝ) := by
      exact_mod_cast card_filter_rightPerm_coord ⟨p.2, hS₂⟩
        (fun τ : Equiv.Perm (classC n p.2) ↦ ϑ ≤ (permSliceInterCard (classC n p.2) T M τ : ℝ))
    have hfac_pos : (0 : ℝ) < ((classC n p.2).card.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle_slice : ((Finset.univ.filter (fun σ₂ : RightPerm n ↦
          4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
            (((rightBucket n A σ₂ p.1 p.2).filter
              (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) ≤
        ((Finset.univ.filter (fun σ₂ : RightPerm n ↦
          ϑ ≤ (permSliceInterCard (classC n p.2) T M (σ₂ ⟨p.2, hS₂⟩) : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun σ₂ hσ₂ ↦ by
        rw [Finset.mem_filter] at hσ₂ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← card_bad_rightBucket_eq_permSliceInterCard A σ₂ p.1 hS₂ m₁]
        exact hσ₂.2.le
    refine hle_slice.trans ?_
    rw [← mul_le_mul_iff_of_pos_right hfac_pos, hcoordR]
    calc ((Finset.univ.filter (fun τ : Equiv.Perm (classC n p.2) ↦
            ϑ ≤ (permSliceInterCard (classC n p.2) T M τ : ℝ))).card : ℝ) *
          (Fintype.card (RightPerm n) : ℝ)
        ≤ (((classC n p.2).card.factorial : ℝ) *
            Real.exp (-((ϑ - (M.card : ℝ) * (T.card : ℝ) / ((classC n p.2).card : ℝ)) ^ 2) /
              (ϑ + (M.card : ℝ) * (T.card : ℝ) / ((classC n p.2).card : ℝ)))) *
            (Fintype.card (RightPerm n) : ℝ) :=
          mul_le_mul_of_nonneg_right hslice (Nat.cast_nonneg _)
      _ ≤ (((classC n p.2).card.factorial : ℝ) * ((n : ℝ)⁻¹ ^ 2)) *
            (Fintype.card (RightPerm n) : ℝ) := by
          rw [hT_card]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le hfac_pos.le) (Nat.cast_nonneg _)
      _ = ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) *
            ((classC n p.2).card.factorial : ℝ) := by ring
  let Bad₁ := (disjSmallOddPairs n).biUnion fun p ↦ (classB n p.1).biUnion fun m₁ ↦
    Finset.univ.filter (fun σ₂ : RightPerm n ↦ 4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
      (((rightBucket n A σ₂ p.1 p.2).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))
  let Bad₂ := (Finset.Icc 1 n).biUnion fun m₁ ↦ Finset.univ.filter (fun σ₂ : RightPerm n ↦
    4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β ∅ ∅ : ℝ) <
      (((rightBucket n A σ₂ ∅ ∅).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))
  have hnot_good_sub :
      Finset.univ.filter (fun σ₂ : RightPerm n ↦ ¬ IsGoodRightPerm n A σ₂) ⊆ Bad₁ ∪ Bad₂ := by
    intro σ₂ hσ₂; by_contra hnot; rw [Finset.mem_union, not_or] at hnot
    apply (Finset.mem_filter.mp hσ₂).2
    refine ⟨fun p hp hpne m₁ hm₁ ↦ ?_, fun m₁ hm₁ ↦ ?_⟩
    · have h1 : σ₂ ∉ Bad₁ := hnot.1
      simp only [Bad₁, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_lt] at h1
      have heq : badLeftNeighbors n A σ₂ p m₁ =
          (rightBucket n A σ₂ p.1 p.2).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂) := by
        dsimp only [badLeftNeighbors]
        rw [partRight_def, ite_eq_right (fun h ↦ False.elim (hpne h))]
      rw [heq]; exact h1 p hp m₁ hm₁
    · have h2 : σ₂ ∉ Bad₂ := hnot.2
      simp only [Bad₂, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_lt] at h2
      have hsub_union : badLeftNeighbors n A σ₂ (∅, ∅) m₁ ⊆
          (rightBucket n A σ₂ ∅ ∅).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂) ∪ remRight n A σ₂ := by
        intro m₂ hm₂; obtain ⟨hm_part, hnc⟩ := Finset.mem_filter.mp hm₂
        rw [partRight_def] at hm_part
        simp only [↓reduceIte, Finset.mem_union] at hm_part
        rcases hm_part with hb | hr
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hnc⟩)
        · exact Finset.mem_union_right _ hr
      have hcard_le : ((badLeftNeighbors n A σ₂ (∅, ∅) m₁).card : ℝ) ≤
          (((rightBucket n A σ₂ ∅ ∅).filter (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ) +
            ((remRight n A σ₂).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      rw [card_remRight_eq] at hcard_le
      have hstar := (hbeta A hA (∅, ∅) (empty_pair_mem_disjSmallOddPairs hk1)).2.2.2
      linarith [h2 m₁ hm₁]
  have hBad₁_le : (Bad₁.card : ℝ) ≤
      ((n : ℝ) ^ (5 / 4 : ℝ)) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by
    have h1 : (Bad₁.card : ℝ) ≤ ∑ p ∈ disjSmallOddPairs n, ∑ m₁ ∈ classB n p.1,
          ((Finset.univ.filter (fun σ₂ : RightPerm n ↦
            4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β p.1 p.2 : ℝ) <
              (((rightBucket n A σ₂ p.1 p.2).filter
                (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    refine h1.trans ?_
    have h2 : ∑ p ∈ disjSmallOddPairs n, ∑ m₁ ∈ classB n p.1, _ ≤
        ∑ p ∈ disjSmallOddPairs n, ((classB n p.1).card : ℝ) *
          ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) :=
      Finset.sum_le_sum fun p hp ↦ (Finset.sum_le_sum fun m₁ hm₁ ↦
        hsingle p hp m₁ (classB_subset_Icc n p.1 hm₁) (Or.inr hm₁)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    refine h2.trans ?_
    have hB_le_n : ∀ p ∈ disjSmallOddPairs n, ((classB n p.1).card : ℝ) ≤ (n : ℝ) := fun p _ ↦ by
      exact_mod_cast (Finset.card_le_card (classB_subset_Icc n p.1)).trans_eq (by simp)
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
    calc ∑ p ∈ disjSmallOddPairs n,
          ((classB n p.1).card : ℝ) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2))
        ≤ ∑ _p ∈ disjSmallOddPairs n,
            (n : ℝ) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hB_le_n p hp) (by positivity)
      _ = ((disjSmallOddPairs n).card : ℝ) *
            ((n : ℝ) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) *
            ((n : ℝ) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2))) :=
          mul_le_mul_of_nonneg_right (card_disjSmallOddPairs_le_rpow (by omega) hWk) (by positivity)
      _ = ((n : ℝ) ^ (5 / 4 : ℝ)) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by
          rw [← mul_assoc, hpow]
  have hBad₂_le : (Bad₂.card : ℝ) ≤
      (n : ℝ) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by
    have h1 : (Bad₂.card : ℝ) ≤ ∑ m₁ ∈ Finset.Icc 1 n,
          ((Finset.univ.filter (fun σ₂ : RightPerm n ↦
            4 * (paramW n) ^ (-(1 / 2 : ℝ)) * (A.β ∅ ∅ : ℝ) <
              (((rightBucket n A σ₂ ∅ ∅).filter
                (fun m₂ ↦ ¬ Nat.Coprime m₁ m₂)).card : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_sum fun m₁ hm₁ ↦
      hsingle (∅, ∅) (empty_pair_mem_disjSmallOddPairs hk1) m₁ hm₁ (Or.inl rfl)).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
  have hBad_tot :
      ((Finset.univ.filter (fun σ₂ : RightPerm n ↦ ¬ IsGoodRightPerm n A σ₂)).card : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card (RightPerm n) : ℝ) := by
    have hsub : ((Finset.univ.filter (fun σ₂ : RightPerm n ↦ ¬ IsGoodRightPerm n A σ₂)).card : ℝ) ≤
        (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hnot_good_sub).trans (Finset.card_union_le _ _)
    calc ((Finset.univ.filter (fun σ₂ : RightPerm n ↦ ¬ IsGoodRightPerm n A σ₂)).card : ℝ)
        ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := hsub
      _ ≤ ((n : ℝ) ^ (5 / 4 : ℝ) + (n : ℝ)) *
            ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) := by linarith
      _ ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * ((Fintype.card (RightPerm n) : ℝ) * ((n : ℝ)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_right (rpow_five_fourths_add_self_le_quarter_sq hn64) (by positivity)
      _ = (1 / 4 : ℝ) * (Fintype.card (RightPerm n) : ℝ) := by field_simp [hn_pos.ne']
  have hcomp := Finset.card_filter_add_card_filter_not
    (fun σ₂ : RightPerm n ↦ IsGoodRightPerm n A σ₂) (s := Finset.univ)
  rw [Finset.card_univ] at hcomp
  have hcompR : ((Finset.univ.filter (fun σ₂ : RightPerm n ↦ IsGoodRightPerm n A σ₂)).card : ℝ) +
      ((Finset.univ.filter (fun σ₂ : RightPerm n ↦ ¬ IsGoodRightPerm n A σ₂)).card : ℝ) =
      (Fintype.card (RightPerm n) : ℝ) := by exact_mod_cast hcomp
  linarith

end DegreeConcentration

/-! ### Lower Bound on Valid Procedure Runs -/

section ProcedureLowerBound

private lemma card_leftPerm_eq_prod (n : ℕ) :
    Fintype.card (LeftPerm n) = ∏ S ∈ smallOddSubsets n, (classB n S).card.factorial := by
  rw [Fintype.card_pi]; simp_rw [Fintype.card_perm, Fintype.card_coe]
  exact Finset.prod_attach (smallOddSubsets n) (fun S ↦ (classB n S).card.factorial)

private lemma card_rightPerm_eq_prod (n : ℕ) :
    Fintype.card (RightPerm n) = ∏ S ∈ smallOddSubsets n, (classC n S).card.factorial := by
  rw [Fintype.card_pi]; simp_rw [Fintype.card_perm, Fintype.card_coe]
  exact Finset.prod_attach (smallOddSubsets n) (fun S ↦ (classC n S).card.factorial)

private lemma beta_le_card_partLeft {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (σ₁ : LeftPerm n) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ disjSmallOddPairs n) : A.β p.1 p.2 ≤ (partLeft n A σ₁ p).card := by
  obtain ⟨⟨hS₁sub, hS₁card⟩, ⟨hS₂sub, hS₂card⟩, _⟩ := mem_disjSmallOddPairs.mp hp
  rw [partLeft_def]; split_ifs with hp0
  · subst hp0
    rw [Finset.card_union_of_disjoint (disjoint_leftBucket_remLeft A σ₁ ∅ ∅),
      card_leftBucket_eq_beta hA σ₁ hS₁sub hS₂sub hS₁card hS₂card]
    exact Nat.le_add_right _ _
  · rw [card_leftBucket_eq_beta hA σ₁ hS₁sub hS₂sub hS₁card hS₂card]

private lemma one_sub_two_mul_ge_exp_neg_four_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    Real.exp (-4 * ε) ≤ 1 - 2 * ε := by
  have hpos : 0 < 1 - 2 * ε := by linarith
  have hlog : Real.log ((1 - 2 * ε)⁻¹) ≤ (1 - 2 * ε)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hbound : (1 - 2 * ε)⁻¹ - 1 ≤ 4 * ε := by
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hpos]; nlinarith
  have hneg : -4 * ε ≤ Real.log (1 - 2 * ε) := by linarith
  simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hneg

/-- **Procedure-run lower bound**: eventually for every balanced
template $A$,
$$(3/4)^2 \Bigl(\prod_{S \in \mathrm{smallOddSubsets}(n)} |B_S|!\Bigr)
  \Bigl(\prod_{S \in \mathrm{smallOddSubsets}(n)} |C_S|!\Bigr)
  \prod_{p \in \mathrm{disjSmallOddPairs}(n)}
    \Bigl(\frac{\beta_p}{e}\Bigr)^{\beta_p} e^{-4(4 W(n)^{-1/2} + \alpha(n)^{1/3})\beta_p}
  \le |\mathrm{ProcedureRun}(n, A)|.$$ -/
public theorem eventually_card_procedureRun_ge :
    ∀ᶠ n : ℕ in atTop, ∀ (A : BalancedAssignment n), IsBalancedTemplate n A →
      (3 / 4 : ℝ) ^ 2 *
          ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
          ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) *
          ∏ p ∈ disjSmallOddPairs n,
            ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
              Real.exp (-4 * (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) *
                (A.β p.1 p.2 : ℝ)) ≤
        (Fintype.card (ProcedureRun n A) : ℝ) := by
  filter_upwards [eventually_card_goodLeftPerm_ge, eventually_card_goodRightPerm_ge,
    eventually_small_bucket_and_beta_lower_bounds,
    tendsto_paramW.eventually (eventually_ge_atTop (1024 : ℝ)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < (1 / 16 : ℝ) ^ 3)),
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 256]
    with n hgoodL hgoodR hbounds hW1024 halpha16 hk1 hn256 A hA
  obtain ⟨_, hbeta⟩ := hbounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hW_pos : 0 < paramW n := paramW_pos n
  let ε : ℝ := 4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)
  have hε_nn : 0 ≤ ε :=
    add_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hW_pos _).le)
      (Real.rpow_pos_of_pos (paramAlpha_pos n) _).le
  have hW_inv_le : (paramW n) ^ (-(1 / 2 : ℝ)) ≤ 1 / 32 := by
    have hW12_pos : 0 < (paramW n) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hW_pos _
    rw [Real.rpow_neg hW_pos.le, inv_le_comm₀ hW12_pos (by norm_num)]
    have h32 : (32 : ℝ) ^ (2 : ℕ) ≤ ((paramW n) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((paramW n) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hW_pos.le]
      norm_num; linarith
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)]
  have ha13_le : (paramAlpha n) ^ (1 / 3 : ℝ) ≤ 1 / 16 := by
    have h16 : ((paramAlpha n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (1 / 16 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((paramAlpha n) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (paramAlpha_pos n).le]
      norm_num; exact halpha16.trans_eq (by norm_num)
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 3 ≠ 0)]
  have hε_le : ε ≤ 1 / 4 := by dsimp only [ε]; linarith
  have hmatch_good : ∀ (σ₁ : LeftPerm n) (σ₂ : RightPerm n),
      IsGoodLeftPerm n A σ₁ → IsGoodRightPerm n A σ₂ →
      (∏ p ∈ disjSmallOddPairs n,
        ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
          Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ))) ≤
      (Fintype.card (ValidMatching n A σ₁ σ₂) : ℝ) := by
    intro σ₁ σ₂ hσ₁ hσ₂
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_coe_sort (disjSmallOddPairs n)
      (fun p ↦ (Fintype.card {π : partLeft n A σ₁ p ≃ partRight n A σ₂ p //
        ∀ x : partLeft n A σ₁ p, Nat.Coprime (x : ℕ) (π x : ℕ)} : ℝ))]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos 1).le) _) (Real.exp_pos _).le)
      fun p hp ↦ ?_
    have hcard_eq := card_partLeft_eq_card_partRight hA hk1 σ₁ σ₂ hp
    have hβ_le_m := beta_le_card_partLeft hA σ₁ hp
    obtain ⟨hβ_lo, _, _, _⟩ := hbeta A hA p hp
    set m : ℕ := (partLeft n A σ₁ p).card
    set β : ℕ := A.β p.1 p.2
    have hβ_ge8 : (8 : ℝ) ≤ (β : ℝ) := by
      have hn16 : (16 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (16 : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
          exact_mod_cast hn256
        by_contra hlt; push Not at hlt
        linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)]
      linarith
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by linarith
    set Δ : ℕ := ⌊ε * (β : ℝ)⌋₊
    have hΔ_le_real : (Δ : ℝ) ≤ ε * (β : ℝ) := Nat.floor_le (by positivity)
    have h3Δ : 3 * Δ ≤ m := by
      have h3ΔR : (3 * Δ : ℝ) ≤ (m : ℝ) := by
        have hmR : (β : ℝ) ≤ (m : ℝ) := by exact_mod_cast hβ_le_m
        nlinarith
      exact_mod_cast h3ΔR
    have hdegL : ∀ x : partLeft n A σ₁ p,
        (Finset.univ.filter fun y : partRight n A σ₂ p ↦ ¬ Nat.Coprime (x : ℕ) (y : ℕ)).card ≤
          Δ := fun x ↦ by
      have hle_bad : (Finset.univ.filter fun y : partRight n A σ₂ p ↦
          ¬ Nat.Coprime (x : ℕ) (y : ℕ)).card ≤ (badLeftNeighbors n A σ₂ p (x : ℕ)).card :=
        Finset.card_le_card_of_injOn (f := fun y : partRight n A σ₂ p ↦ (y : ℕ))
          (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      have hbadR_le : ((badLeftNeighbors n A σ₂ p (x : ℕ)).card : ℝ) ≤ ε * (β : ℝ) := by
        by_cases hp0 : p = (∅, ∅)
        · subst hp0
          have hx_icc : (x : ℕ) ∈ Finset.Icc 1 n := by
            have hbi : (x : ℕ) ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) :=
              Finset.mem_biUnion.mpr ⟨(∅, ∅), hp, x.2⟩
            rwa [biUnion_partLeft_eq hA hk1 σ₁] at hbi
          exact hσ₂.2 (x : ℕ) hx_icc
        · have hx_B : (x : ℕ) ∈ classB n p.1 := by
            have hx_mem : (x : ℕ) ∈ leftBucket n A σ₁ p.1 p.2 := by
              simpa only [partLeft_def, hp0, ↓reduceIte] using x.2
            exact (Finset.mem_filter.mp hx_mem).1
          have hε_ge : 4 * (paramW n) ^ (-(1 / 2 : ℝ)) ≤ ε := by
            dsimp only [ε]
            linarith [Real.rpow_pos_of_pos (paramAlpha_pos n) (1 / 3 : ℝ)]
          exact (hσ₂.1 p hp hp0 (x : ℕ) hx_B).trans
            (mul_le_mul_of_nonneg_right hε_ge hβ_pos.le)
      exact Nat.le_floor ((Nat.cast_le.mpr hle_bad).trans hbadR_le)
    have hdegR : ∀ y : partRight n A σ₂ p,
        (Finset.univ.filter fun x : partLeft n A σ₁ p ↦ ¬ Nat.Coprime (x : ℕ) (y : ℕ)).card ≤
          Δ := fun y ↦ by
      have hle_bad : (Finset.univ.filter fun x : partLeft n A σ₁ p ↦
          ¬ Nat.Coprime (x : ℕ) (y : ℕ)).card ≤ (badRightNeighbors n A σ₁ p (y : ℕ)).card :=
        Finset.card_le_card_of_injOn (f := fun x : partLeft n A σ₁ p ↦ (x : ℕ))
          (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      have hbadL_le : ((badRightNeighbors n A σ₁ p (y : ℕ)).card : ℝ) ≤ ε * (β : ℝ) := by
        by_cases hp0 : p = (∅, ∅)
        · subst hp0
          have hy_odd : (y : ℕ) ∈ oddIntervalSet n := by
            have hbi : (y : ℕ) ∈ (disjSmallOddPairs n).biUnion (partRight n A σ₂) :=
              Finset.mem_biUnion.mpr ⟨(∅, ∅), hp, y.2⟩
            rwa [biUnion_partRight_eq hA hk1 σ₂] at hbi
          exact hσ₁.2 (y : ℕ) hy_odd
        · have hy_C : (y : ℕ) ∈ classC n p.2 := by
            have hy_mem : (y : ℕ) ∈ rightBucket n A σ₂ p.1 p.2 := by
              simpa only [partRight_def, hp0, ↓reduceIte] using y.2
            exact (Finset.mem_filter.mp hy_mem).1
          have hε_ge : 4 * (paramW n) ^ (-(1 / 2 : ℝ)) ≤ ε := by
            dsimp only [ε]
            linarith [Real.rpow_pos_of_pos (paramAlpha_pos n) (1 / 3 : ℝ)]
          exact (hσ₁.1 p hp hp0 (y : ℕ) hy_C).trans
            (mul_le_mul_of_nonneg_right hε_ge hβ_pos.le)
      exact Nat.le_floor ((Nat.cast_le.mpr hle_bad).trans hbadL_le)
    have hpm := card_perfectMatchings_ge
      (E := fun (x : partLeft n A σ₁ p) (y : partRight n A σ₂ p) ↦ Nat.Coprime (x : ℕ) (y : ℕ))
      (Fintype.card_coe _) ((Fintype.card_coe _).trans hcard_eq.symm) h3Δ hdegL hdegR
    have hm_ge : (1 - 2 * ε) * (β : ℝ) ≤ (m : ℝ) - 2 * (Δ : ℝ) := by
      have hmR : (β : ℝ) ≤ (m : ℝ) := by exact_mod_cast hβ_le_m
      nlinarith
    have hexp4 : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]) (Real.exp_pos _).le
          _ = Real.exp 0 := by rw [← Real.exp_add]; norm_num
          _ = 1 := Real.exp_zero
      have heq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hbase_ge1 : (1 : ℝ) ≤ ((m : ℝ) - 2 * (Δ : ℝ)) / Real.exp 1 := by
      rw [one_le_div (Real.exp_pos 1)]; nlinarith
    have h12e_nn : 0 ≤ (1 - 2 * ε) * (β : ℝ) / Real.exp 1 :=
      div_nonneg (mul_nonneg (by linarith) hβ_pos.le) (Real.exp_pos 1).le
    calc ((β : ℝ) / Real.exp 1) ^ β * Real.exp (-4 * ε * (β : ℝ))
        = ((β : ℝ) / Real.exp 1) ^ β * (Real.exp (-4 * ε)) ^ β := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ = (((β : ℝ) / Real.exp 1) * Real.exp (-4 * ε)) ^ β := (mul_pow _ _ β).symm
      _ ≤ (((β : ℝ) / Real.exp 1) * (1 - 2 * ε)) ^ β :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left
              (one_sub_two_mul_ge_exp_neg_four_mul hε_nn hε_le) (by positivity)) β
      _ = ((1 - 2 * ε) * (β : ℝ) / Real.exp 1) ^ β := by ring_nf
      _ ≤ (((m : ℝ) - 2 * (Δ : ℝ)) / Real.exp 1) ^ β :=
          pow_le_pow_left₀ h12e_nn (div_le_div_of_nonneg_right hm_ge (Real.exp_pos 1).le) β
      _ ≤ (((m : ℝ) - 2 * (Δ : ℝ)) / Real.exp 1) ^ m := pow_le_pow_right₀ hbase_ge1 hβ_le_m
      _ ≤ (Fintype.card {π : partLeft n A σ₁ p ≃ partRight n A σ₂ p //
            ∀ x : partLeft n A σ₁ p, Nat.Coprime (x : ℕ) (π x : ℕ)} : ℝ) := hpm
  let GoodL := Finset.univ.filter (fun σ₁ : LeftPerm n ↦ IsGoodLeftPerm n A σ₁)
  let GoodR := Finset.univ.filter (fun σ₂ : RightPerm n ↦ IsGoodRightPerm n A σ₂)
  set C_match : ℝ := ∏ p ∈ disjSmallOddPairs n,
    ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) * Real.exp (-4 * ε * (A.β p.1 p.2 : ℝ))
  have hpart_sum : (Fintype.card (ProcedureRun n A) : ℝ) =
      ∑ σ₁ : LeftPerm n, ∑ σ₂ : RightPerm n, (Fintype.card (ValidMatching n A σ₁ σ₂) : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ₁ _ ↦ by rw [Fintype.card_sigma, Nat.cast_sum]
  have hsub_sum : ∑ σ₁ ∈ GoodL, ∑ σ₂ ∈ GoodR, C_match ≤ (Fintype.card (ProcedureRun n A) : ℝ) := by
    rw [hpart_sum]
    refine (Finset.sum_le_sum fun σ₁ hσ₁ ↦ Finset.sum_le_sum fun σ₂ hσ₂ ↦
      hmatch_good σ₁ σ₂ (Finset.mem_filter.mp hσ₁).2 (Finset.mem_filter.mp hσ₂).2).trans ?_
    refine (Finset.sum_le_sum fun σ₁ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hgood_prod :
      (3 / 4 : ℝ) ^ 2 * ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
        ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) * C_match ≤
      ∑ σ₁ ∈ GoodL, ∑ σ₂ ∈ GoodR, C_match := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc ((GoodL.card : ℝ)), ← card_leftPerm_eq_prod, ← card_rightPerm_eq_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
    calc (3 / 4 : ℝ) ^ 2 * (Fintype.card (LeftPerm n) : ℝ) * (Fintype.card (RightPerm n) : ℝ)
        = ((3 / 4 : ℝ) * (Fintype.card (LeftPerm n) : ℝ)) *
            ((3 / 4 : ℝ) * (Fintype.card (RightPerm n) : ℝ)) := by ring
      _ ≤ (GoodL.card : ℝ) * (GoodR.card : ℝ) :=
          mul_le_mul (hgoodL A hA) (hgoodR A hA) (by positivity) (Nat.cast_nonneg _)
  exact hgood_prod.trans hsub_sum

end ProcedureLowerBound

end Papers.arxiv_2203_06268

