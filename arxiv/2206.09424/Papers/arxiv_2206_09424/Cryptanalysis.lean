module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Defs
public import Papers.arxiv_2206_09424.Nonlinearity
public import CslibFrontier.Crypto.Protocols.Cipher.LinearCryptanalysis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear and Differential Approximation Probabilities (`arXiv:2206.09424`, §§4.4–4.5)

This module formalizes Linear Approximation Probability (LP, Section 4.4, Eq. (7)) and
Differential Approximation Probability (DP, Section 4.5, Eq. (8)) from Khan et al.
(`arXiv:2206.09424`), establishing exact duality between LP and minimum component nonlinearity for
bijective S-boxes, a direct bridge to `Cslib.Crypto.LinearCryptanalysis.HasLinearRelation`, and
the pairing-involution evenness and lower-bound theorems for differential tables.

## Main definitions

* `Papers.arxiv_2206_09424.lpMatchCount`, `Papers.arxiv_2206_09424.lpEntry`,
  `Papers.arxiv_2206_09424.maxNonzeroWalshNat`, `Papers.arxiv_2206_09424.linearApproxProb`:
  Linear Approximation Probability (Eq. (7)).
* `Papers.arxiv_2206_09424.dpCount`, `Papers.arxiv_2206_09424.dpEntry`,
  `Papers.arxiv_2206_09424.diffUniformity`, `Papers.arxiv_2206_09424.maxDiffProb`:
  Differential Approximation Probability and differential uniformity (Eq. (8)).

## Main results

* `Papers.arxiv_2206_09424.lpEntry_eq_abs_walshTransform`: exact identity
  `LP(S, γ₁, γ₂) = |S_{S · γ₂}(γ₁)| / 2^(n + 1)`.
* `Papers.arxiv_2206_09424.linearApproxProb_eq_maxNonzeroWalsh`: exact rational characterization
  of `LP(S)` via `maxNonzeroWalshNat S`.
* `Papers.arxiv_2206_09424.linearApproxProb_eq_of_bijective`: **LP–Nonlinearity Duality** for
  bijective S-boxes: `LP(S) = 1 / 2 - sboxMinNonlinearity S / 2^n`.
* `Papers.arxiv_2206_09424.linearApproxProb_ge_of_bijective`: Parseval lower bound on `LP(S)`
  for bijective S-boxes (`2 ≤ n`).
* `Papers.arxiv_2206_09424.hasLinearRelation_bias_le_linearApproxProb`: every nonzero linear
  relation in the sense of `Cslib.Crypto.LinearCryptanalysis.HasLinearRelation` on the
  key-whitened cipher `m ↦ S (m + k)` has bias at most `linearApproxProb S`.
* `Papers.arxiv_2206_09424.sum_dpEntry_eq_one`, `Papers.arxiv_2206_09424.even_dpCount`, and
  `Papers.arxiv_2206_09424.maxDiffProb_ge_two_div_pow`: row normalization, pairing-involution
  evenness, and the universal `2 / 2^n` lower bound on `maxDiffProb`.
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto.LinearCryptanalysis Finset

/-! ### Linear Approximation Probability — LP (Section 4.4, Eq. (7)) -/

/-- Exact linear-agreement count `#{x ∈ 𝔽₂ⁿ | x · γ₁ = S(x) · γ₂}`. -/
def lpMatchCount {n m : ℕ} (S : SBox n m) (γ₁ : BitString n) (γ₂ : BitString m) : ℕ :=
  #(Finset.univ.filter fun x : BitString n ↦ (x ⬝ᵥ γ₁) = (S x ⬝ᵥ γ₂))

/-- Linear approximation bias `LP(S, γ₁, γ₂) = |#{x | x · γ₁ = S(x) · γ₂} / 2^n - 1/2|`
(Section 4.4, Eq. (7), `paper.md:273`). -/
noncomputable def lpEntry {n m : ℕ} (S : SBox n m) (γ₁ : BitString n) (γ₂ : BitString m) : ℝ :=
  |(lpMatchCount S γ₁ γ₂ : ℝ) / (2 : ℝ) ^ n - 1 / 2|

/-- Exact relation between `lpMatchCount` and `walshInt`:
`2 * lpMatchCount S γ₁ γ₂ - 2^n = walshInt (componentFunc S γ₂) γ₁`. -/
theorem two_mul_lpMatchCount_sub_eq_walshInt {n m : ℕ} (S : SBox n m) (γ₁ : BitString n)
    (γ₂ : BitString m) :
    2 * (lpMatchCount S γ₁ γ₂ : ℤ) - (2 ^ n : ℤ) = walshInt (componentFunc S γ₂) γ₁ := by
  have hsum :
      walshInt (componentFunc S γ₂) γ₁ =
        ∑ x : BitString n, (2 * (if (x ⬝ᵥ γ₁) = (S x ⬝ᵥ γ₂) then (1 : ℤ) else 0) - 1) := by
    rw [walshInt_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [componentFunc_apply]
    cases x ⬝ᵥ γ₁ <;> cases S x ⬝ᵥ γ₂ <;> decide
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, BitString.card, nsmul_eq_mul, mul_one]
  rfl

/-- **Walsh–LP Identity**: `LP(S, γ₁, γ₂) = |S_{S · γ₂}(γ₁)| / 2^(n + 1)`. -/
theorem lpEntry_eq_abs_walshTransform {n m : ℕ} (S : SBox n m) (γ₁ : BitString n)
    (γ₂ : BitString m) :
    lpEntry S γ₁ γ₂ = |walshTransform (componentFunc S γ₂) γ₁| / (2 : ℝ) ^ (n + 1) := by
  have hZ := two_mul_lpMatchCount_sub_eq_walshInt S γ₁ γ₂
  have hR :
      2 * (lpMatchCount S γ₁ γ₂ : ℝ) - (2 : ℝ) ^ n = walshTransform (componentFunc S γ₂) γ₁ := by
    rw [walshTransform_eq_cast_walshInt]
    exact_mod_cast hZ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hdiv :
      (lpMatchCount S γ₁ γ₂ : ℝ) / (2 : ℝ) ^ n - 1 / 2 =
        walshTransform (componentFunc S γ₂) γ₁ / (2 : ℝ) ^ (n + 1) := by
    rw [← hR, pow_succ]
    have hne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [hne]
  unfold lpEntry
  rw [hdiv, abs_div, abs_of_pos hpos]

/-- Integer maximum Walsh magnitude over nonzero input and output masks `(γ₁ ≠ 0, γ₂ ≠ 0)`. -/
def maxNonzeroWalshNat {n m : ℕ} (S : SBox n m) : ℕ :=
  ((Finset.univ.filter fun γ₁ : BitString n ↦ γ₁ ≠ 0) ×ˢ
    (Finset.univ.filter fun γ₂ : BitString m ↦ γ₂ ≠ 0)).sup
      fun p ↦ (walshInt (componentFunc S p.2) p.1).natAbs

/-- Upper-bound characterization for `maxNonzeroWalshNat`. -/
theorem maxNonzeroWalshNat_le_iff {n m : ℕ} (S : SBox n m) (M : ℕ) :
    maxNonzeroWalshNat S ≤ M ↔
      ∀ γ₁ : BitString n, γ₁ ≠ 0 → ∀ γ₂ : BitString m, γ₂ ≠ 0 →
        (walshInt (componentFunc S γ₂) γ₁).natAbs ≤ M := by
  simp only [maxNonzeroWalshNat, Finset.sup_le_iff, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.forall]
  exact ⟨fun h γ₁ h1 γ₂ h2 ↦ h γ₁ γ₂ ⟨h1, h2⟩, fun h γ₁ γ₂ ⟨h1, h2⟩ ↦ h γ₁ h1 γ₂ h2⟩

/-- Every nonzero mask pair's Walsh magnitude is bounded above by `maxNonzeroWalshNat S`. -/
theorem natAbs_walshInt_le_maxNonzeroWalshNat {n m : ℕ} (S : SBox n m)
    {γ₁ : BitString n} {γ₂ : BitString m} (h1 : γ₁ ≠ 0) (h2 : γ₂ ≠ 0) :
    (walshInt (componentFunc S γ₂) γ₁).natAbs ≤ maxNonzeroWalshNat S :=
  Finset.le_sup (b := (γ₁, γ₂))
    (f := fun p : BitString n × BitString m ↦ (walshInt (componentFunc S p.2) p.1).natAbs)
    (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ γ₁, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ γ₂, h2⟩⟩)

/-- Exact characterization of `maxNonzeroWalshNat S = M` by an upper bound and witness pair. -/
theorem maxNonzeroWalshNat_eq_of_bounds {n m : ℕ} (S : SBox n m) (M : ℕ)
    (hub : ∀ γ₁ : BitString n, γ₁ ≠ 0 → ∀ γ₂ : BitString m, γ₂ ≠ 0 →
      (walshInt (componentFunc S γ₂) γ₁).natAbs ≤ M)
    (hlb : ∃ γ₁ : BitString n, ∃ γ₂ : BitString m,
      γ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ (walshInt (componentFunc S γ₂) γ₁).natAbs = M) :
    maxNonzeroWalshNat S = M := by
  apply le_antisymm
  · exact (maxNonzeroWalshNat_le_iff S M).mpr hub
  · obtain ⟨γ₁, γ₂, h1, h2, heq⟩ := hlb
    rw [← heq]
    exact natAbs_walshInt_le_maxNonzeroWalshNat S h1 h2

/-- Linear Approximation Probability `LP(S) = max_{γ₁ ≠ 0, γ₂ ≠ 0} LP(S, γ₁, γ₂)`
(Section 4.4, Eq. (7), `paper.md:273`). -/
noncomputable def linearApproxProb {n m : ℕ} (S : SBox n m) : ℝ :=
  ((Finset.univ.filter fun γ₁ : BitString n ↦ γ₁ ≠ 0) ×ˢ
    (Finset.univ.filter fun γ₂ : BitString m ↦ γ₂ ≠ 0)).fold max (0 : ℝ)
      fun p ↦ lpEntry S p.1 p.2

private theorem fold_max_eq_nat_sup_div {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℝ)
    (hc : 0 < c) :
    s.fold max (0 : ℝ) (fun a ↦ (f a : ℝ) / c) = ((s.sup f : ℕ) : ℝ) / c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sup_insert, ih, Nat.cast_max, max_div_div_right hc.le]

/-- Exact formula `linearApproxProb S = maxNonzeroWalshNat S / 2^(n + 1)`. -/
theorem linearApproxProb_eq_maxNonzeroWalsh {n m : ℕ} (S : SBox n m) :
    linearApproxProb S = (maxNonzeroWalshNat S : ℝ) / (2 : ℝ) ^ (n + 1) := by
  unfold linearApproxProb maxNonzeroWalshNat
  have hfun :
      (fun p : BitString n × BitString m ↦ lpEntry S p.1 p.2) =
        fun p ↦ (((walshInt (componentFunc S p.2) p.1).natAbs : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    funext p
    rw [lpEntry_eq_abs_walshTransform, walshTransform_eq_cast_walshInt, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hfun]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  exact fold_max_eq_nat_sup_div _ _ _ hpos

/-- Every individual nonzero mask pair has bias at most `linearApproxProb S`. -/
theorem lpEntry_le_linearApproxProb {n m : ℕ} (S : SBox n m) {γ₁ : BitString n}
    {γ₂ : BitString m} (h1 : γ₁ ≠ 0) (h2 : γ₂ ≠ 0) :
    lpEntry S γ₁ γ₂ ≤ linearApproxProb S := by
  rw [lpEntry_eq_abs_walshTransform, linearApproxProb_eq_maxNonzeroWalsh,
    walshTransform_eq_cast_walshInt, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast natAbs_walshInt_le_maxNonzeroWalshNat S h1 h2

/-- `linearApproxProb` is always nonnegative. -/
theorem linearApproxProb_nonneg {n m : ℕ} (S : SBox n m) : 0 ≤ linearApproxProb S := by
  rw [linearApproxProb_eq_maxNonzeroWalsh]
  positivity

/-- `linearApproxProb` is always at most `1 / 2`. -/
theorem linearApproxProb_le_half {n m : ℕ} (S : SBox n m) : linearApproxProb S ≤ 1 / 2 := by
  rw [linearApproxProb_eq_maxNonzeroWalsh]
  have hle : maxNonzeroWalshNat S ≤ 2 ^ n := by
    rw [maxNonzeroWalshNat_le_iff]
    intro γ₁ _ γ₂ _
    have htri : (walshInt (componentFunc S γ₂) γ₁).natAbs ≤ ∑ _x : BitString n, 1 := by
      rw [walshInt_eq_sum]
      have h1 :
          |∑ x : BitString n, if componentFunc S γ₂ x ^^ x ⬝ᵥ γ₁ then (-1 : ℤ) else 1| ≤
            ∑ x : BitString n,
              |if componentFunc S γ₂ x ^^ x ⬝ᵥ γ₁ then (-1 : ℤ) else 1| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 :
          (∑ x : BitString n, |if componentFunc S γ₂ x ^^ x ⬝ᵥ γ₁ then (-1 : ℤ) else 1|) =
            ∑ _x : BitString n, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        cases componentFunc S γ₂ x ^^ x ⬝ᵥ γ₁ <;> simp
      rw [h2, Int.abs_eq_natAbs] at h1
      exact_mod_cast h1
    simpa [BitString.card] using htri
  have hleR : (maxNonzeroWalshNat S : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  rw [div_le_iff₀ hpos, pow_succ]
  linarith

/-- For a bijective S-box (`1 ≤ n`), `maxNonzeroWalshNat S = maxComponentAbsWalshNat S`, because
every nonzero output component has zero DC Walsh coefficient (`walshInt _ 0 = 0`). -/
theorem maxNonzeroWalshNat_eq_maxComponentAbsWalshNat_of_bijective {n : ℕ} (hn : 1 ≤ n)
    (S : BijectiveSBox n) :
    maxNonzeroWalshNat S = maxComponentAbsWalshNat S := by
  apply le_antisymm
  · rw [maxNonzeroWalshNat_le_iff]
    intro γ₁ _ γ₂ h2
    exact (natAbs_walshInt_le_maxAbsWalshNat (componentFunc S γ₂) γ₁).trans
      (maxAbsWalshNat_le_maxComponentAbsWalshNat S h2)
  · rw [maxComponentAbsWalshNat_le_iff]
    intro γ₂ h2
    rw [maxAbsWalshNat_le_iff]
    intro γ₁
    by_cases h1 : γ₁ = 0
    · subst h1
      rw [walshInt_componentFunc_zero_of_bijective hn S h2]
      exact Nat.zero_le _
    · exact ((maxNonzeroWalshNat_le_iff S (maxNonzeroWalshNat S)).mp le_rfl) γ₁ h1 γ₂ h2

/-- **LP–Nonlinearity Duality for Bijective S-boxes**: for every bijective `n`-bit S-box
(`1 ≤ n`), `linearApproxProb S = 1 / 2 - sboxMinNonlinearity S / 2^n`. -/
theorem linearApproxProb_eq_of_bijective {n : ℕ} (hn : 1 ≤ n) (S : BijectiveSBox n) :
    linearApproxProb S = 1 / 2 - sboxMinNonlinearity S / (2 : ℝ) ^ n := by
  rw [linearApproxProb_eq_maxNonzeroWalsh,
    maxNonzeroWalshNat_eq_maxComponentAbsWalshNat_of_bijective hn S,
    sboxMinNonlinearity_eq_sub_div_two hn, pow_succ]
  have hne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hne]
  ring

/-- **Parseval lower bound on LP for bijective S-boxes**: for `2 ≤ n` and any bijective `S`,
`1 / (2 * √(2^n - 1)) ≤ linearApproxProb S`. -/
theorem linearApproxProb_ge_of_bijective {n : ℕ} (hn : 2 ≤ n) (S : BijectiveSBox n) :
    1 / (2 * Real.sqrt ((2 : ℝ) ^ n - 1)) ≤ linearApproxProb S := by
  set β : BitString n := unitVec ⟨0, by omega⟩
  have hβ : β ≠ 0 := unitVec_ne_zero _
  have hparseval := walshTransform_parseval (componentFunc S β)
  have hzero : walshTransform (componentFunc S β) 0 = 0 := by
    rw [walshTransform_eq_cast_walshInt, walshInt_componentFunc_zero_of_bijective (by omega) S hβ]
    simp
  have hsplit :
      ∑ γ₁ : BitString n, walshTransform (componentFunc S β) γ₁ ^ 2 =
        walshTransform (componentFunc S β) 0 ^ 2 +
          ∑ γ₁ ∈ Finset.univ.erase (0 : BitString n),
            walshTransform (componentFunc S β) γ₁ ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
  rw [hsplit, hzero, zero_pow two_ne_zero, zero_add] at hparseval
  have hbound :
      ∑ γ₁ ∈ Finset.univ.erase (0 : BitString n),
          walshTransform (componentFunc S β) γ₁ ^ 2 ≤
        ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ) ^ 2 := by
    have hcard : ((Finset.univ.erase (0 : BitString n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card,
        Nat.cast_sub (Nat.one_le_pow n 2 (by omega))]
      norm_num
    rw [← hcard]
    calc
      ∑ γ₁ ∈ Finset.univ.erase (0 : BitString n),
          walshTransform (componentFunc S β) γ₁ ^ 2
        ≤ ∑ _γ₁ ∈ Finset.univ.erase (0 : BitString n), (maxNonzeroWalshNat S : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun γ₁ hγ₁ ↦ ?_
          have hne : γ₁ ≠ 0 := (Finset.mem_erase.mp hγ₁).1
          have hnat : (walshInt (componentFunc S β) γ₁).natAbs ≤ maxNonzeroWalshNat S :=
            ((maxNonzeroWalshNat_le_iff S (maxNonzeroWalshNat S)).mp le_rfl) γ₁ hne β hβ
          have habs : |walshTransform (componentFunc S β) γ₁| ≤ (maxNonzeroWalshNat S : ℝ) := by
            rw [walshTransform_eq_cast_walshInt, ← Int.cast_abs, Int.abs_eq_natAbs,
              Int.cast_natCast]
            exact_mod_cast hnat
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (walshTransform (componentFunc S β) γ₁)]) habs
      _ = ((Finset.univ.erase (0 : BitString n)).card : ℝ) * (maxNonzeroWalshNat S : ℝ) ^ 2 := by
          simp
  have hpow_gt_one : (1 : ℝ) < (2 : ℝ) ^ n := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      exact_mod_cast this
    linarith
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := sub_pos.mpr hpow_gt_one
  have hsq_ge : ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ) ^ 2 := by
    linarith
  have hsqrt_le :
      (2 : ℝ) ^ n ≤ Real.sqrt ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ) := by
    have hrhs_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    have hsq_eq :
        (Real.sqrt ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ)) ^ 2 =
          ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsub_pos.le]
    nlinarith [sq_nonneg ((2 : ℝ) ^ n - Real.sqrt ((2 : ℝ) ^ n - 1) * (maxNonzeroWalshNat S : ℝ)),
      show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  rw [linearApproxProb_eq_maxNonzeroWalsh, pow_succ]
  have hden1 : (0 : ℝ) < 2 * Real.sqrt ((2 : ℝ) ^ n - 1) := by positivity
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ n * 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- **Bridge to `Cslib.Crypto.LinearCryptanalysis.HasLinearRelation`**: any linear relation with
nonempty input and output masks `(S₀, S₁)` holding for the key-whitened cipher `m ↦ S (m + k)`
has bias `ε ≤ linearApproxProb S`. -/
theorem hasLinearRelation_bias_le_linearApproxProb {n : ℕ} (S : SBox n n)
    {S₀ S₁ S₂ : Finset (Fin n)} (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty) {ε : ℝ}
    (hrel : HasLinearRelation (fun k m ↦ S (m + k)) S₀ S₁ S₂ ε) :
    ε ≤ linearApproxProb S := by
  have hk0 := hrel (0 : BitString n)
  set γ₁ : BitString n := (maskSupportEquiv n).symm S₀
  set γ₂ : BitString n := (maskSupportEquiv n).symm S₁
  have hγ₁_supp : maskSupport γ₁ = S₀ := by
    rw [← maskSupportEquiv_apply]
    exact (maskSupportEquiv n).apply_symm_apply S₀
  have hγ₂_supp : maskSupport γ₂ = S₁ := by
    rw [← maskSupportEquiv_apply]
    exact (maskSupportEquiv n).apply_symm_apply S₁
  have hγ₁ : γ₁ ≠ 0 := by
    intro h
    have he := (maskSupport_eq_empty_iff γ₁).mpr h
    rw [hγ₁_supp] at he
    exact hS₀.ne_empty he
  have hγ₂ : γ₂ ≠ 0 := by
    intro h
    have he := (maskSupport_eq_empty_iff γ₂).mpr h
    rw [hγ₂_supp] at he
    exact hS₁.ne_empty he
  have hpar0 : parityOn S₂ (0 : BitString n) = false := by
    rw [parityOn_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ rfl
  have hset :
      {m : BitString n | (parityOn S₀ m ^^ parityOn S₁ (S (m + 0))) = parityOn S₂ 0} =
        ((Finset.univ.filter fun m : BitString n ↦
          (m ⬝ᵥ γ₁) = (S m ⬝ᵥ γ₂)) : Set (BitString n)) := by
    ext m
    simp only [Set.mem_ofPred_eq, add_zero, hpar0, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, dotProduct_eq_parityOn_maskSupport, hγ₁_supp, hγ₂_supp]
    cases parityOn S₀ m <;> cases parityOn S₁ (S m) <;> decide
  have hprob :
      ((Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {m : BitString n | (parityOn S₀ m ^^ parityOn S₁ (S (m + 0))) = parityOn S₂ 0}).toReal =
        (lpMatchCount S γ₁ γ₂ : ℝ) / (2 : ℝ) ^ n := by
    rw [hset]
    have hcard :
        (Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          ((Finset.univ.filter fun m : BitString n ↦ (m ⬝ᵥ γ₁) = (S m ⬝ᵥ γ₂)) : Set (BitString n)) =
          ((lpMatchCount S γ₁ γ₂ : ℕ) : ENNReal) / ((2 ^ n : ℕ) : ENNReal) := by
      rw [_root_.PMF.toOuterMeasure_apply_finset]
      simp only [Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
        BitString.card, div_eq_mul_inv, lpMatchCount]
    rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hprob] at hk0
  have hlp := lpEntry_le_linearApproxProb S hγ₁ hγ₂
  unfold lpEntry at hlp
  have hle : (lpMatchCount S γ₁ γ₂ : ℝ) / (2 : ℝ) ^ n - 1 / 2 ≤ linearApproxProb S :=
    (le_abs_self _).trans hlp
  linarith

/-! ### Differential Approximation Probability — DP (Section 4.5, Eq. (8)) -/

/-- Differential distribution table entry `DDT(S, Δx, Δy) = #{x ∈ 𝔽₂ⁿ | S(x) ⊕ S(x ⊕ Δx) = Δy}`. -/
def dpCount {n m : ℕ} (S : SBox n m) (Δx : BitString n) (Δy : BitString m) : ℕ :=
  #(Finset.univ.filter fun x : BitString n ↦ S x + S (x + Δx) = Δy)

/-- Cardinality formula for `dpCount`. -/
theorem dpCount_eq_card {n m : ℕ} (S : SBox n m) (Δx : BitString n) (Δy : BitString m) :
    dpCount S Δx Δy = #(Finset.univ.filter fun x : BitString n ↦ S x + S (x + Δx) = Δy) := by
  rfl

/-- Differential Approximation Probability `DP(Δx → Δy) = DDT(S, Δx, Δy) / 2^n`
(Section 4.5, Eq. (8), `paper.md:284`). -/
noncomputable def dpEntry {n m : ℕ} (S : SBox n m) (Δx : BitString n) (Δy : BitString m) : ℝ :=
  (dpCount S Δx Δy : ℝ) / (2 : ℝ) ^ n

/-- Zero input difference always produces zero output difference (`DP(0 → Δy) = δ_{Δy, 0}`). -/
theorem dpEntry_zero_left {n m : ℕ} (S : SBox n m) (Δy : BitString m) :
    dpEntry S 0 Δy = if Δy = 0 then 1 else 0 := by
  unfold dpEntry dpCount
  split_ifs with h
  · subst h
    have hfilt :
        (Finset.univ.filter fun x : BitString n ↦ S x + S (x + 0) = 0) = Finset.univ := by
      ext x
      simp [add_zero, BitString.add_self]
    rw [hfilt, Finset.card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      div_self (pow_ne_zero n two_ne_zero)]
  · have hfilt :
        (Finset.univ.filter fun x : BitString n ↦ S x + S (x + 0) = Δy) = ∅ := by
      ext x
      simp [add_zero, BitString.add_self, Ne.symm h]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]

/-- For a bijective S-box, a nonzero input difference never produces a zero output difference. -/
theorem dpCount_zero_right_of_bijective {n : ℕ} (S : BijectiveSBox n) {Δx : BitString n}
    (hΔx : Δx ≠ 0) :
    dpCount S Δx 0 = 0 := by
  unfold dpCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have heq : S x = S (x + Δx) := by
    have h1 := congrArg (fun z ↦ S x + z) h
    simp only [← add_assoc, BitString.add_self, zero_add, add_zero] at h1
    exact h1.symm
  have hx : x = x + Δx := S.injective heq
  have h0 : Δx = 0 := by
    have h1 := congrArg (fun z ↦ x + z) hx
    simp only [← add_assoc, BitString.add_self, zero_add] at h1
    exact h1.symm
  exact hΔx h0

/-- For a bijective S-box and `Δx ≠ 0`, `DP(Δx → 0) = 0`. -/
theorem dpEntry_zero_right_of_bijective {n : ℕ} (S : BijectiveSBox n) {Δx : BitString n}
    (hΔx : Δx ≠ 0) :
    dpEntry S Δx 0 = 0 := by
  unfold dpEntry
  rw [dpCount_zero_right_of_bijective S hΔx, Nat.cast_zero, zero_div]

/-- For every fixed input difference `Δx`, the differential counts sum to `2^n`. -/
theorem sum_dpCount_eq_two_pow {n m : ℕ} (S : SBox n m) (Δx : BitString n) :
    ∑ Δy : BitString m, dpCount S Δx Δy = 2 ^ n := by
  unfold dpCount
  have hpart :=
    Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (BitString n)))
      (t := (Finset.univ : Finset (BitString m)))
      (f := fun x : BitString n ↦ S x + S (x + Δx)) (fun _ _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ, BitString.card] using hpart.symm

/-- For every fixed input difference `Δx`, the differential probabilities sum to `1`. -/
theorem sum_dpEntry_eq_one {n m : ℕ} (S : SBox n m) (Δx : BitString n) :
    ∑ Δy : BitString m, dpEntry S Δx Δy = 1 := by
  unfold dpEntry
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_dpCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat,
    div_self (pow_ne_zero n two_ne_zero)]

/-- **Pairing-involution evenness**: for every nonzero input difference `Δx ≠ 0` and every output
difference `Δy`, `dpCount S Δx Δy` is even, because `x ↦ x + Δx` is a fixed-point-free involution
preserving the solution set. -/
theorem even_dpCount {n m : ℕ} (S : SBox n m) {Δx : BitString n} (hΔx : Δx ≠ 0)
    (Δy : BitString m) :
    Even (dpCount S Δx Δy) := by
  set A := Finset.univ.filter fun x : BitString n ↦ S x + S (x + Δx) = Δy
  have hinv_mem : ∀ x ∈ A, x + Δx ∈ A := by
    intro x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [add_assoc, BitString.add_self, add_zero, add_comm]
    exact hx
  have hinv_ne : ∀ x ∈ A, x + Δx ≠ x := by
    intro x _ h
    have h0 : Δx = 0 := by
      have h1 := congrArg (fun z ↦ x + z) h
      simp only [← add_assoc, BitString.add_self, zero_add] at h1
      exact h1
    exact hΔx h0
  have hinv_invol : ∀ x ∈ A, (x + Δx) + Δx = x := by
    intro x _
    rw [add_assoc, BitString.add_self, add_zero]
  -- Split `A` into `{x ∈ A | x < x + Δx}` and `{x ∈ A | x + Δx < x}` using `BitString.equivFin`.
  set ltA := A.filter fun x ↦ BitString.equivFin n x < BitString.equivFin n (x + Δx)
  set gtA := A.filter fun x ↦ BitString.equivFin n (x + Δx) < BitString.equivFin n x
  have hdisj : Disjoint ltA gtA := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [ltA, gtA, Finset.mem_filter] at hx1 hx2
    exact lt_asymm hx1.2 hx2.2
  have hunion : ltA ∪ gtA = A := by
    ext x
    simp only [ltA, gtA, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy (BitString.equivFin n x) (BitString.equivFin n (x + Δx)) with
        hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd ((BitString.equivFin n).injective heq).symm (hinv_ne x hx)
      · exact Or.inr ⟨hx, hgt⟩
  have hcard_eq : #ltA = #gtA := by
    refine Finset.card_bij (fun x _ ↦ x + Δx) ?_ ?_ ?_
    · intro x hx
      simp only [ltA, gtA, Finset.mem_filter] at hx ⊢
      exact ⟨hinv_mem x hx.1, by rw [hinv_invol x hx.1]; exact hx.2⟩
    · intro x₁ _ x₂ _ h
      have h1 := congrArg (fun z ↦ z + Δx) h
      simpa only [add_assoc, BitString.add_self, add_zero] using h1
    · intro y hy
      simp only [ltA, gtA, Finset.mem_filter] at hy ⊢
      refine ⟨y + Δx, ⟨hinv_mem y hy.1, ?_⟩, hinv_invol y hy.1⟩
      rw [hinv_invol y hy.1]
      exact hy.2
  have htot : #A = #ltA + #ltA := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨#ltA, htot⟩

/-- Differential uniformity `δ(S) = max_{Δx ≠ 0, Δy} DDT(S, Δx, Δy)`. -/
def diffUniformity {n m : ℕ} (S : SBox n m) : ℕ :=
  ((Finset.univ.filter fun Δx : BitString n ↦ Δx ≠ 0) ×ˢ
    (Finset.univ : Finset (BitString m))).sup
      fun p ↦ dpCount S p.1 p.2

/-- Upper-bound characterization for `diffUniformity`. -/
theorem diffUniformity_le_iff {n m : ℕ} (S : SBox n m) (D : ℕ) :
    diffUniformity S ≤ D ↔
      ∀ Δx : BitString n, Δx ≠ 0 → ∀ Δy : BitString m, dpCount S Δx Δy ≤ D := by
  simp only [diffUniformity, Finset.sup_le_iff, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true, Prod.forall]
  exact ⟨fun h Δx hΔx Δy ↦ h Δx Δy hΔx, fun h Δx Δy hΔx ↦ h Δx hΔx Δy⟩

/-- Every nonzero input difference's DDT entry is bounded above by `diffUniformity S`. -/
theorem dpCount_le_diffUniformity {n m : ℕ} (S : SBox n m) {Δx : BitString n} (hΔx : Δx ≠ 0)
    (Δy : BitString m) :
    dpCount S Δx Δy ≤ diffUniformity S :=
  Finset.le_sup (b := (Δx, Δy))
    (f := fun p : BitString n × BitString m ↦ dpCount S p.1 p.2)
    (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ Δx, hΔx⟩,
      Finset.mem_univ Δy⟩)

/-- Exact characterization of `diffUniformity S = D` by an upper bound and witness pair. -/
theorem diffUniformity_eq_of_bounds {n m : ℕ} (S : SBox n m) (D : ℕ)
    (hub : ∀ Δx : BitString n, Δx ≠ 0 → ∀ Δy : BitString m, dpCount S Δx Δy ≤ D)
    (hlb : ∃ Δx : BitString n, ∃ Δy : BitString m, Δx ≠ 0 ∧ dpCount S Δx Δy = D) :
    diffUniformity S = D := by
  apply le_antisymm
  · exact (diffUniformity_le_iff S D).mpr hub
  · obtain ⟨Δx, Δy, hΔx, heq⟩ := hlb
    rw [← heq]
    exact dpCount_le_diffUniformity S hΔx Δy

/-- Maximum Differential Approximation Probability `DP_max(S) = max_{Δx ≠ 0, Δy} DP(Δx → Δy)`. -/
noncomputable def maxDiffProb {n m : ℕ} (S : SBox n m) : ℝ :=
  (diffUniformity S : ℝ) / (2 : ℝ) ^ n

/-- Evaluation formula for `maxDiffProb` from `diffUniformity`. -/
theorem maxDiffProb_eq_div {n m : ℕ} (S : SBox n m) :
    maxDiffProb S = (diffUniformity S : ℝ) / (2 : ℝ) ^ n := by
  rfl

/-- Every nonzero differential entry is at most `maxDiffProb S`. -/
theorem dpEntry_le_maxDiffProb {n m : ℕ} (S : SBox n m) {Δx : BitString n} (hΔx : Δx ≠ 0)
    (Δy : BitString m) :
    dpEntry S Δx Δy ≤ maxDiffProb S := by
  unfold dpEntry maxDiffProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast dpCount_le_diffUniformity S hΔx Δy

/-- **Universal differential uniformity lower bound**: for `1 ≤ n`, every `(n, m)`-S-box has
`2 ≤ diffUniformity S`. -/
theorem two_le_diffUniformity {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m) :
    2 ≤ diffUniformity S := by
  set Δx : BitString n := unitVec ⟨0, hn⟩
  have hΔx : Δx ≠ 0 := unitVec_ne_zero _
  have hsum : 0 < ∑ Δy : BitString m, dpCount S Δx Δy := by
    rw [sum_dpCount_eq_two_pow]
    exact Nat.pos_of_ne_zero (pow_ne_zero n (by omega))
  obtain ⟨Δy, _, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
  obtain ⟨k, hk⟩ := even_dpCount S hΔx Δy
  have h2 : 2 ≤ dpCount S Δx Δy := by omega
  exact h2.trans (dpCount_le_diffUniformity S hΔx Δy)

/-- Universal lower bound `2 / 2^n ≤ maxDiffProb S` for `1 ≤ n`. -/
theorem maxDiffProb_ge_two_div_pow {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m) :
    (2 : ℝ) / (2 : ℝ) ^ n ≤ maxDiffProb S := by
  unfold maxDiffProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast two_le_diffUniformity hn S

/-- `maxDiffProb` is always at most `1`. -/
theorem maxDiffProb_le_one {n m : ℕ} (S : SBox n m) : maxDiffProb S ≤ 1 := by
  unfold maxDiffProb
  have hle : diffUniformity S ≤ 2 ^ n := by
    rw [diffUniformity_le_iff]
    intro Δx _ Δy
    have hcard : dpCount S Δx Δy ≤ #(Finset.univ : Finset (BitString n)) :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa [BitString.card] using hcard
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hle

end Papers.arxiv_2206_09424
