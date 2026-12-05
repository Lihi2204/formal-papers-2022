module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason P. Bell and Jeffrey Shallit, "Counterexamples to a Conjecture of Dombi in Additive Number
Theory", arXiv:2212.12473 (2022), https://arxiv.org/abs/2212.12473. Original paper copyright (c)
2022 Jason P. Bell and Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_12473.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dombi's Conjecture and General Complement Construction (arXiv:2212.12473)

This module formalizes Sections 1 and 2 (`main.tex`, lines 98–212)
of Jason P. Bell and Jeffrey Shallit, *"Counterexamples to a Conjecture of Dombi in Additive Number
Theory"* (`arXiv:2212.12473`), inside `namespace Papers.arxiv_2212_12473`:

1. **Dombi's conjecture and difference sequences**: equivalent formulations of `DombiConjecture`
   (`dombiConjecture_iff_ssubset`, `dombiConjecture_iff_eventually_le_succ`), identification of
   `compCountDiff k A n` with `[X^n] (1 - X) A(X)^k`
   (`compCountDiff_eq_coeff_one_sub_X_mul_indicatorSeries_pow`), strict monotonicity equivalences
   (`strictMono_compCount_iff_forall_pos_compCountDiff`,
   `eventually_strictMono_compCount_iff_eventually_pos_compCountDiff`), and order persistence
   (`strictMono_compCount_mono_order`).
2. **Prefix and complement power-series bounds**: prefix bound
   `sum_range_compCount_le_natCount_pow`, binomial expansion
   `one_sub_X_mul_indicatorSeries_compl_pow`, and coefficient bounds
   (`coeff_mk_one_pow`, `abs_coeff_mk_one_pow_mul_indicatorSeries_pow_le`,
   `abs_coeff_one_sub_X_mul_indicatorSeries_pow_le`).
3. **Asymptotic strict-monotonicity and refutation criteria**:
   `natCount_isLittleO_rpow_iff_tendsto_div`, sharp and 1-to-1 versions of Theorem `\label{main1}`
   (`eventually_strictMono_compCount_compl_of_natCount_isLittleO`,
   `eventually_strictMono_compCount_compl_of_zero_notMem_natCount_isLittleO`,
   `eventually_strictMono_compCount_compl_of_tendsto_div`), and the refutation criterion
   `not_dombiConjecture_of_infinite_natCount_isLittleO`.
-/

public section

namespace Papers.arxiv_2212_12473

open Set PowerSeries TauCeti Matrix

private lemma pow_le_factorial_mul_choose_add (n d : ℕ) :
    n ^ d ≤ d.factorial * (n + d).choose d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', show n + (d + 1) = (n + d) + 1 by omega, Nat.succ_descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-! ### 1. Dombi's conjecture and composition difference sequences -/

section DombiAndDiff

/-- Characterization of `DombiConjecture` explicitly including `A ⊂ Set.univ` alongside
co-infinitude. -/
theorem dombiConjecture_iff_ssubset :
    DombiConjecture ↔
      ∀ A : Set ℕ, A ⊂ Set.univ → (Set.univ \ A).Infinite →
        ¬ ∃ N : ℕ, MonotoneOn (compCount 3 A) (Set.Ici N) := by
  rw [dombiConjecture_iff]
  refine ⟨fun h A _ hinf ↦ h A hinf, fun h A hinf ↦ h A (Set.ssubset_univ_iff.mpr ?_) hinf⟩
  rintro rfl
  simp at hinf

/-- Characterization of `DombiConjecture` via consecutive composition counts
`compCount 3 A n ≤ compCount 3 A (n + 1)`. -/
theorem dombiConjecture_iff_eventually_le_succ :
    DombiConjecture ↔
      ∀ A : Set ℕ, (Set.univ \ A).Infinite →
        ¬ ∃ N : ℕ, ∀ n ≥ N, compCount 3 A n ≤ compCount 3 A (n + 1) := by
  rw [dombiConjecture_iff]
  refine forall₂_congr fun A _ ↦ not_congr (exists_congr fun N ↦ ?_)
  constructor
  · intro hmono n hn
    exact hmono hn (hn.trans (Nat.le_succ n)) (Nat.le_succ n)
  · intro hsucc a ha b _ hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (ih (ha.trans hm)).trans (hsucc m (ha.trans hm))

/-- Identification of `compCountDiff k A n` with the `n`-th coefficient of the formal power
series `(1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k`. -/
theorem compCountDiff_eq_coeff_one_sub_X_mul_indicatorSeries_pow
    (k : ℕ) (A : Set ℕ) (n : ℕ) :
    compCountDiff k A n =
      PowerSeries.coeff n ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k) := by
  cases n with
  | zero => rw [compCountDiff_zero, PowerSeries.coeff_zero_one_sub_X_mul_indicatorSeries_pow]
  | succ m => rw [compCountDiff_succ, PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow]

/-- Global strict monotonicity of `Set.compCount k A` holds if and only if `compCountDiff k A`
is everywhere strictly positive. -/
theorem strictMono_compCount_iff_forall_pos_compCountDiff {k : ℕ} {A : Set ℕ} :
    StrictMono (compCount k A) ↔ ∀ n, 0 < compCountDiff k A n := by
  simp_rw [compCountDiff_eq_coeff_one_sub_X_mul_indicatorSeries_pow]
  exact strictMono_compCount_iff_forall_pos_coeff

/-- Eventual strict monotonicity of `Set.compCount k A` holds if and only if `compCountDiff k A`
is eventually strictly positive. -/
theorem eventually_strictMono_compCount_iff_eventually_pos_compCountDiff {k : ℕ} {A : Set ℕ} :
    (∃ N : ℕ, StrictMonoOn (compCount k A) (Set.Ici N)) ↔
      ∀ᶠ n in Filter.atTop, 0 < compCountDiff k A n := by
  simp_rw [compCountDiff_eq_coeff_one_sub_X_mul_indicatorSeries_pow]
  exact eventually_strictMono_compCount_iff_eventually_pos_coeff

/-- Persistence of global strict monotonicity of `Set.compCount k A` to all higher orders
`k' ≥ k`. -/
theorem strictMono_compCount_mono_order {k k' : ℕ} {A : Set ℕ}
    (hmono : StrictMono (compCount k A)) (hk : k ≤ k') :
    StrictMono (compCount k' A) :=
  Set.StrictMono.compCount_mono_order hmono hk

end DombiAndDiff

/-! ### 2. Prefix bound on `Set.compCount` -/

section PrefixBound

/-- Total number of `i`-compositions from `F` of integers `≤ n` is bounded above by
`F.natCount n ^ i`. -/
theorem sum_range_compCount_le_natCount_pow (i : ℕ) (F : Set ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), compCount i F j ≤ F.natCount n ^ i := by
  classical
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : ∀ j ∈ Finset.range (n + 1),
        compCount (i + 1) F j =
          ∑ a ∈ Finset.range (n + 1), if a ≤ j ∧ a ∈ F then compCount i F (j - a) else 0 := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [compCount_succ_eq_sum]
      have hsub :
          (∑ a ∈ Finset.range (n + 1),
              if a ≤ j then (if a ∈ F then compCount i F (j - a) else 0) else 0) =
            ∑ a ∈ Finset.range (j + 1), if a ∈ F then compCount i F (j - a) else 0 := by
        rw [← Finset.sum_filter, show (Finset.range (n + 1)).filter (· ≤ j) =
          Finset.range (j + 1) by ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      rw [← hsub]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases haj : a ≤ j <;> by_cases haF : a ∈ F <;> simp [haj, haF]
    calc
      ∑ j ∈ Finset.range (n + 1), compCount (i + 1) F j
          = ∑ a ∈ Finset.range (n + 1),
              ∑ j ∈ Finset.range (n + 1),
                if a ≤ j ∧ a ∈ F then compCount i F (j - a) else 0 := by
              rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      _ ≤ ∑ a ∈ Finset.range (n + 1),
            (if a ∈ F then ∑ t ∈ Finset.range (n + 1), compCount i F t else 0) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              by_cases haF : a ∈ F
              · simp only [haF, and_true, ↓reduceIte]
                have hflt :
                    (∑ j ∈ Finset.range (n + 1), if a ≤ j then compCount i F (j - a) else 0) =
                      ∑ j ∈ Finset.Ico a (n + 1), compCount i F (j - a) := by
                  rw [← Finset.sum_filter, show (Finset.range (n + 1)).filter (a ≤ ·) =
                    Finset.Ico a (n + 1) by
                    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
                rw [hflt, Finset.sum_Ico_eq_sum_range]
                simp only [add_comm a _, Nat.add_sub_cancel]
                exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
              · simp [haF]
      _ = F.natCount n * ∑ t ∈ Finset.range (n + 1), compCount i F t := by
            rw [natCount_eq_sum_indicator, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases haF : a ∈ F <;> simp [haF]
      _ ≤ F.natCount n * F.natCount n ^ i := Nat.mul_le_mul_left _ ih
      _ = F.natCount n ^ (i + 1) := by ring

end PrefixBound

/-! ### 3. Power-series complement identity and coefficient bounds -/

section ComplementExpansion

/-- Binomial expansion of `(1 - X) * indicatorSeries ℤ (Set.univ \ F) ^ k` for `k ≥ 2`, isolating
the leading term `(mk 1) ^ (k - 1)`, the intermediate terms (`1 ≤ i ≤ k - 2`), the `i = k - 1`
term, and the `i = k` term. -/
theorem one_sub_X_mul_indicatorSeries_compl_pow {k : ℕ} (hk : 2 ≤ k) (F : Set ℕ) :
    (1 - X) * indicatorSeries ℤ (Set.univ \ F) ^ k =
      (mk 1 : PowerSeries ℤ) ^ (k - 1) +
        (∑ i ∈ Finset.Icc 1 (k - 2),
          (-1 : PowerSeries ℤ) ^ i * (k.choose i : PowerSeries ℤ) *
            (mk 1 : PowerSeries ℤ) ^ (k - i - 1) * indicatorSeries ℤ F ^ i) +
        (-1 : PowerSeries ℤ) ^ (k - 1) * (k : PowerSeries ℤ) * indicatorSeries ℤ F ^ (k - 1) +
        (-1 : PowerSeries ℤ) ^ k * (1 - X) * indicatorSeries ℤ F ^ k := by
  let G : PowerSeries ℤ := mk 1
  let Fs : PowerSeries ℤ := indicatorSeries ℤ F
  have h1X_G : (1 - X) * G = 1 := by
    ext n
    rw [show G = indicatorSeries ℤ Set.univ from (indicatorSeries_univ ℤ).symm,
      ← pow_one (indicatorSeries ℤ Set.univ)]
    cases n with
    | zero =>
      rw [coeff_zero_one_sub_X_mul_indicatorSeries_pow, coeff_one, ite_eq_left rfl,
        compCount_one_of_mem (Set.mem_univ 0), Nat.cast_one]
    | succ m =>
      rw [coeff_succ_one_sub_X_mul_indicatorSeries_pow, coeff_one,
        ite_eq_right (Nat.succ_ne_zero m), compCount_one_of_mem (Set.mem_univ _),
        compCount_one_of_mem (Set.mem_univ _), sub_self]
  have hcompl : indicatorSeries ℤ (Set.univ \ F) = -Fs + G := by
    rw [indicatorSeries_compl_eq_mk_one_sub, sub_eq_add_neg, add_comm]
  rw [hcompl, add_pow, Finset.mul_sum]
  have hterm :
      ∀ i ∈ Finset.range (k + 1),
        (1 - X) * ((-Fs) ^ i * G ^ (k - i) * (k.choose i : PowerSeries ℤ)) =
          (-1 : PowerSeries ℤ) ^ i * (k.choose i : PowerSeries ℤ) *
            ((1 - X) * G ^ (k - i)) * Fs ^ i := by
    intro i _
    rw [show -Fs = (-1 : PowerSeries ℤ) * Fs by ring, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
  have hlast :
      (-1 : PowerSeries ℤ) ^ k * (k.choose k : PowerSeries ℤ) * ((1 - X) * G ^ (k - k)) *
          Fs ^ k = (-1 : PowerSeries ℤ) ^ k * (1 - X) * Fs ^ k := by simp [Nat.choose_self]
  rw [hlast]
  have hk_pred : k = (k - 1) + 1 := by omega
  conv_lhs => lhs; rw [hk_pred, Finset.sum_range_succ, ← hk_pred]
  have hch : k.choose (k - 1) = k := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
      Nat.choose_one_right]
  have hpenult :
      (-1 : PowerSeries ℤ) ^ (k - 1) * (k.choose (k - 1) : PowerSeries ℤ) *
          ((1 - X) * G ^ (k - (k - 1))) * Fs ^ (k - 1) =
        (-1 : PowerSeries ℤ) ^ (k - 1) * (k : PowerSeries ℤ) * Fs ^ (k - 1) := by
    rw [show k - (k - 1) = 1 by omega, pow_one, h1X_G, mul_one, hch]
  rw [hpenult]
  have hsplit : Finset.range (k - 1) = insert 0 (Finset.Icc 1 (k - 2)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hzero :
      (-1 : PowerSeries ℤ) ^ 0 * (k.choose 0 : PowerSeries ℤ) * ((1 - X) * G ^ (k - 0)) *
          Fs ^ 0 = G ^ (k - 1) := by
    rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul, one_mul,
      mul_one, hk_pred, pow_succ', ← mul_assoc, h1X_G, one_mul, ← hk_pred]
  rw [hzero]
  have hmid :
      (∑ i ∈ Finset.Icc 1 (k - 2),
        (-1 : PowerSeries ℤ) ^ i * (k.choose i : PowerSeries ℤ) * ((1 - X) * G ^ (k - i)) *
          Fs ^ i) =
      ∑ i ∈ Finset.Icc 1 (k - 2),
        (-1 : PowerSeries ℤ) ^ i * (k.choose i : PowerSeries ℤ) * G ^ (k - i - 1) * Fs ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hki : k - i = (k - i - 1) + 1 := by omega
    have hpow : (1 - X) * G ^ (k - i) = G ^ (k - i - 1) := by
      rw [hki, pow_succ', Nat.add_sub_cancel,
        show (1 - X) * (G * G ^ (k - i - 1)) = (1 - X) * G * G ^ (k - i - 1) by ring,
        h1X_G, one_mul]
    rw [hpow]
  rw [hmid]

/-- Coefficient of `(PowerSeries.mk 1 : PowerSeries ℤ) ^ (m + 1)` at index `n` is
`((n + m).choose m : ℤ)`. -/
theorem coeff_mk_one_pow (m n : ℕ) :
    coeff n ((mk 1 : PowerSeries ℤ) ^ (m + 1)) = ((n + m).choose m : ℤ) := by
  rw [← indicatorSeries_univ ℤ, coeff_indicatorSeries_pow, compCount_succ_univ, add_comm]

/-- Coefficient upper bound for `(PowerSeries.mk 1 : PowerSeries ℤ) ^ (m + 1) *
PowerSeries.indicatorSeries ℤ F ^ i`. -/
theorem abs_coeff_mk_one_pow_mul_indicatorSeries_pow_le (F : Set ℕ) (m i n : ℕ) :
    |(coeff (R := ℤ) n ((mk 1 : PowerSeries ℤ) ^ (m + 1) * indicatorSeries ℤ F ^ i) : ℝ)| ≤
      ((n + m).choose m : ℝ) * (F.natCount n : ℝ) ^ i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum_nonneg :
      (0 : ℤ) ≤ ∑ j ∈ Finset.range (n + 1),
        coeff (R := ℤ) j ((mk 1 : PowerSeries ℤ) ^ (m + 1)) *
          coeff (R := ℤ) (n - j) (indicatorSeries ℤ F ^ i) := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
    · rw [coeff_mk_one_pow]; exact Int.natCast_nonneg _
    · rw [coeff_indicatorSeries_pow]; exact Int.natCast_nonneg _
  rw [abs_of_nonneg (by exact_mod_cast hsum_nonneg)]
  push_cast
  calc
    ∑ j ∈ Finset.range (n + 1),
        (coeff (R := ℤ) j ((mk 1 : PowerSeries ℤ) ^ (m + 1)) : ℝ) *
          (coeff (R := ℤ) (n - j) (indicatorSeries ℤ F ^ i) : ℝ)
        = ∑ j ∈ Finset.range (n + 1),
            ((j + m).choose m : ℝ) * (compCount i F (n - j) : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coeff_mk_one_pow, coeff_indicatorSeries_pow]
          norm_cast
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          ((n + m).choose m : ℝ) * (compCount i F (n - j) : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.choose_le_choose m (Nat.add_le_add_right hjn m)
    _ = ((n + m).choose m : ℝ) * ∑ j ∈ Finset.range (n + 1), (compCount i F (n - j) : ℝ) := by
        rw [← Finset.mul_sum]
    _ = ((n + m).choose m : ℝ) * ∑ t ∈ Finset.range (n + 1), (compCount i F t : ℝ) := by
        rw [← Finset.sum_range_reflect (fun t ↦ (compCount i F t : ℝ)) (n + 1)]
        simp only [Nat.add_sub_cancel]
    _ ≤ ((n + m).choose m : ℝ) * (F.natCount n : ℝ) ^ i := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact_mod_cast sum_range_compCount_le_natCount_pow i F n

/-- Coefficient upper bound for `(1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ F ^ k`. -/
theorem abs_coeff_one_sub_X_mul_indicatorSeries_pow_le (F : Set ℕ) (k n : ℕ) :
    |(coeff (R := ℤ) n ((1 - X) * indicatorSeries ℤ F ^ k) : ℝ)| ≤
      2 * (F.natCount n : ℝ) ^ k := by
  have hcomp_le : ∀ m : ℕ, compCount k F m ≤ F.natCount m ^ k := fun m ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (sum_range_compCount_le_natCount_pow k F m)
  cases n with
  | zero =>
    rw [coeff_zero_one_sub_X_mul_indicatorSeries_pow]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h0 : (compCount k F 0 : ℝ) ≤ (F.natCount 0 : ℝ) ^ k := by exact_mod_cast hcomp_le 0
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (F.natCount 0)) k]
  | succ m =>
    rw [coeff_succ_one_sub_X_mul_indicatorSeries_pow]
    push_cast
    have h1 : (compCount k F (m + 1) : ℝ) ≤ (F.natCount (m + 1) : ℝ) ^ k := by
      exact_mod_cast hcomp_le (m + 1)
    have h2 : (compCount k F m : ℝ) ≤ (F.natCount (m + 1) : ℝ) ^ k := by
      exact_mod_cast (hcomp_le m).trans (Nat.pow_le_pow_left (F.natCount_mono (Nat.le_succ m)) k)
    calc
      |(compCount k F (m + 1) : ℝ) - (compCount k F m : ℝ)|
          ≤ |(compCount k F (m + 1) : ℝ)| + |(compCount k F m : ℝ)| := abs_sub _ _
      _ = (compCount k F (m + 1) : ℝ) + (compCount k F m : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (F.natCount (m + 1) : ℝ) ^ k + (F.natCount (m + 1) : ℝ) ^ k := add_le_add h1 h2
      _ = 2 * (F.natCount (m + 1) : ℝ) ^ k := by ring

end ComplementExpansion

/-! ### 4. Asymptotic strict-monotonicity and refutation criteria -/

section MainTheorem

private lemma choose_add_le_mul_pow (n m : ℕ) (hn : 1 ≤ n) :
    ((n + m).choose m : ℝ) ≤ ((m + 1 : ℝ) ^ m) * (n : ℝ) ^ m := by
  have hnm : (n + m : ℝ) ≤ (m + 1 : ℝ) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg m)]
  calc
    ((n + m).choose m : ℝ) ≤ (n + m : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow (n + m) m
    _ ≤ ((m + 1 : ℝ) * (n : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hnm m
    _ = ((m + 1 : ℝ) ^ m) * (n : ℝ) ^ m := mul_pow _ _ _

private lemma abs_coeff_mid_sum_le {k n : ℕ} {F : Set ℕ} {α' emax : ℝ}
    (hn1 : 1 ≤ n) (hα'_lt_one : α' < 1) (hfn : (F.natCount n : ℝ) ≤ (n : ℝ) ^ α')
    (hemax_left : (k : ℝ) - 3 + α' ≤ emax) :
    |∑ i ∈ Finset.Icc 1 (k - 2),
        (PowerSeries.coeff (R := ℤ) n
          ((-1 : PowerSeries ℤ) ^ i * (k.choose i : PowerSeries ℤ) *
            (PowerSeries.mk 1 : PowerSeries ℤ) ^ (k - i - 1) *
            PowerSeries.indicatorSeries ℤ F ^ i) : ℝ)| ≤
      (∑ i ∈ Finset.Icc 1 (k - 2),
        (k.choose i : ℝ) * ((k - i - 2 + 1 : ℕ) : ℝ) ^ (k - i - 2)) * (n : ℝ) ^ emax := by
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1_real]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  let m : ℕ := k - i - 2
  have hm1 : k - i - 1 = m + 1 := by omega
  have hCeq :
      (-1 : PowerSeries ℤ) ^ i * (k.choose i : PowerSeries ℤ) *
          (PowerSeries.mk 1 : PowerSeries ℤ) ^ (k - i - 1) *
          PowerSeries.indicatorSeries ℤ F ^ i =
        PowerSeries.C ((-1 : ℤ) ^ i * (k.choose i : ℤ)) *
          ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (m + 1) *
            PowerSeries.indicatorSeries ℤ F ^ i) := by
    rw [hm1]; simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [hCeq, PowerSeries.coeff_C_mul]
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 := abs_coeff_mk_one_pow_mul_indicatorSeries_pow_le F m i n
  have h2 := choose_add_le_mul_pow n m hn1
  have h3 : (F.natCount n : ℝ) ^ i ≤ ((n : ℝ) ^ α') ^ i :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfn i
  have hrpow_prod :
      (n : ℝ) ^ m * ((n : ℝ) ^ α') ^ i = (n : ℝ) ^ ((m : ℝ) + (i : ℝ) * α') := by
    rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_natCast ((n : ℝ) ^ α') i,
      ← Real.rpow_mul hn_pos.le, mul_comm α' (i : ℝ), ← Real.rpow_add hn_pos]
  have hexp_le : (m : ℝ) + (i : ℝ) * α' ≤ emax := by
    have hm_real : (m : ℝ) = (k : ℝ) - (i : ℝ) - 2 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 2 ≤ k - i), Nat.cast_sub (by omega : i ≤ k)]; norm_num
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hnonpos : ((i : ℝ) - 1) * (α' - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hi1]) (by linarith only [hα'_lt_one])
    exact hm_real ▸ (by linarith only [hnonpos] : (k : ℝ) - (i : ℝ) - 2 + (i : ℝ) * α' ≤
      (k : ℝ) - 3 + α').trans hemax_left
  calc
    (k.choose i : ℝ) *
        |(PowerSeries.coeff (R := ℤ) n
          ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (m + 1) *
            PowerSeries.indicatorSeries ℤ F ^ i) : ℝ)|
        ≤ (k.choose i : ℝ) * (((n + m).choose m : ℝ) * (F.natCount n : ℝ) ^ i) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ (k.choose i : ℝ) * ((((m + 1 : ℝ) ^ m) * (n : ℝ) ^ m) * ((n : ℝ) ^ α') ^ i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (by positivity))
          (Nat.cast_nonneg _)
    _ = (k.choose i : ℝ) * ((m : ℝ) + 1) ^ m * (n : ℝ) ^ ((m : ℝ) + (i : ℝ) * α') := by
        rw [← hrpow_prod]; ring
    _ ≤ (k.choose i : ℝ) * ((m : ℝ) + 1) ^ m * (n : ℝ) ^ emax :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_real hexp_le)
          (by positivity)

private lemma abs_coeff_penult_le {k n : ℕ} {F : Set ℕ} {α' emax : ℝ}
    (hn1 : 1 ≤ n) (hα'_pos : 0 < α') (hfn : (F.natCount n : ℝ) ≤ (n : ℝ) ^ α')
    (hemax_right : (k : ℝ) * α' ≤ emax) :
    |(PowerSeries.coeff (R := ℤ) n
        ((-1 : PowerSeries ℤ) ^ (k - 1) * (k : PowerSeries ℤ) *
          PowerSeries.indicatorSeries ℤ F ^ (k - 1)) : ℝ)| ≤ (k : ℝ) * (n : ℝ) ^ emax := by
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1_real]
  have hCeq :
      (-1 : PowerSeries ℤ) ^ (k - 1) * (k : PowerSeries ℤ) *
          PowerSeries.indicatorSeries ℤ F ^ (k - 1) =
        PowerSeries.C ((-1 : ℤ) ^ (k - 1) * (k : ℤ)) *
          PowerSeries.indicatorSeries ℤ F ^ (k - 1) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hCeq, PowerSeries.coeff_C_mul, PowerSeries.coeff_indicatorSeries_pow]
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  have hcomp_le : (compCount (k - 1) F n : ℝ) ≤ (F.natCount n : ℝ) ^ (k - 1) := by
    have hc : compCount (k - 1) F n ≤ ∑ j ∈ Finset.range (n + 1), compCount (k - 1) F j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact_mod_cast hc.trans (sum_range_compCount_le_natCount_pow (k - 1) F n)
  have hrpow_eq : ((n : ℝ) ^ α') ^ (k - 1) = (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) * α') := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α') (k - 1), ← Real.rpow_mul hn_pos.le, mul_comm]
  have hexp_le : ((k - 1 : ℕ) : ℝ) * α' ≤ emax :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hα'_pos.le).trans hemax_right
  calc
    (k : ℝ) * (compCount (k - 1) F n : ℝ)
        ≤ (k : ℝ) * ((n : ℝ) ^ (((k - 1 : ℕ) : ℝ) * α')) :=
          mul_le_mul_of_nonneg_left
            ((hcomp_le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hfn (k - 1))).trans_eq hrpow_eq)
            (Nat.cast_nonneg _)
    _ ≤ (k : ℝ) * (n : ℝ) ^ emax :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_real hexp_le)
          (Nat.cast_nonneg _)

private lemma abs_coeff_last_le {k n : ℕ} {F : Set ℕ} {α' emax : ℝ}
    (hn1 : 1 ≤ n) (hfn : (F.natCount n : ℝ) ≤ (n : ℝ) ^ α')
    (hemax_right : (k : ℝ) * α' ≤ emax) :
    |(PowerSeries.coeff (R := ℤ) n
        ((-1 : PowerSeries ℤ) ^ k * (1 - PowerSeries.X) *
          PowerSeries.indicatorSeries ℤ F ^ k) : ℝ)| ≤ 2 * (n : ℝ) ^ emax := by
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1_real]
  have hCeq :
      (-1 : PowerSeries ℤ) ^ k * (1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ F ^ k =
        PowerSeries.C ((-1 : ℤ) ^ k) *
          ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ F ^ k) := by
    simp only [map_pow, map_neg, map_one]; ring
  rw [hCeq, PowerSeries.coeff_C_mul]
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hrpow_eq : ((n : ℝ) ^ α') ^ k = (n : ℝ) ^ ((k : ℝ) * α') := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α') k, ← Real.rpow_mul hn_pos.le, mul_comm]
  calc
    |(PowerSeries.coeff (R := ℤ) n
        ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ F ^ k) : ℝ)|
        ≤ 2 * (F.natCount n : ℝ) ^ k := abs_coeff_one_sub_X_mul_indicatorSeries_pow_le F k n
    _ ≤ 2 * (n : ℝ) ^ ((k : ℝ) * α') :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (Nat.cast_nonneg _) hfn k).trans_eq hrpow_eq) (by norm_num)
    _ ≤ 2 * (n : ℝ) ^ emax :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_real hemax_right)
          (by norm_num)

/-- Equivalence between `F.natCount n = o(n ^ α)` and convergence of
`F.natCount n / n ^ α` to `0` as `n → ∞`. -/
theorem natCount_isLittleO_rpow_iff_tendsto_div (F : Set ℕ) (α : ℝ) :
    ((fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α) ↔
      Filter.Tendsto (fun n : ℕ ↦ (F.natCount n : ℝ) / (n : ℝ) ^ α)
        Filter.atTop (nhds 0) := by
  refine Asymptotics.isLittleO_iff_tendsto' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact absurd hzero (Real.rpow_pos_of_pos hn_pos α).ne'

/-- **General asymptotic criterion for eventual strict monotonicity** (sharp form omitting the
unused hypothesis `0 ∉ F`): for `k ≥ 3` and `F ⊆ ℕ` with `F.natCount n = o(n ^ α)` and
`α < (k - 2) / k`, `Set.compCount k (Set.univ \ F)` is eventually strictly increasing. -/
theorem eventually_strictMono_compCount_compl_of_natCount_isLittleO
    {k : ℕ} (hk : 3 ≤ k) {F : Set ℕ} {α : ℝ} (hα : α < ((k : ℝ) - 2) / k)
    (hf : (fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α) :
    ∃ N : ℕ, StrictMonoOn (compCount k (Set.univ \ F)) (Set.Ici N) := by
  rw [eventually_strictMono_compCount_iff_eventually_pos_coeff]
  let α' : ℝ := max α (((k : ℝ) - 2) / (2 * k))
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_real]
  have hα'_pos : 0 < α' :=
    (div_pos (by linarith only [hk_real]) (by positivity)).trans_le (le_max_right _ _)
  have hα'_lt : α' < ((k : ℝ) - 2) / k := by
    refine max_lt hα ?_
    rw [div_lt_div_iff₀ (by positivity) hk_pos]
    exact mul_lt_mul_of_pos_left (by linarith only [hk_pos]) (by linarith only [hk_real])
  have hα'_lt_one : α' < 1 := hα'_lt.trans ((div_lt_one hk_pos).mpr (by linarith only [hk_real]))
  let emax : ℝ := max ((k : ℝ) - 3 + α') ((k : ℝ) * α')
  have hemax_lt : emax < (k : ℝ) - 2 := by
    refine max_lt (by linarith only [hα'_lt_one]) ?_
    have hkα : α' * (k : ℝ) < (k : ℝ) - 2 := (lt_div_iff₀ hk_pos).mp hα'_lt
    linarith only [hkα]
  let δ : ℝ := ((k - 2 : ℕ) : ℝ) - emax
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have hδ_pos : 0 < δ := by dsimp [δ]; rw [hk2_cast]; linarith only [hemax_lt]
  let C_sum : ℝ := ∑ i ∈ Finset.Icc 1 (k - 2),
    (k.choose i : ℝ) * ((k - i - 2 + 1 : ℕ) : ℝ) ^ (k - i - 2)
  let C : ℝ := C_sum + (k : ℝ) + 2
  have hf_bound : ∀ᶠ n : ℕ in Filter.atTop, (F.natCount n : ℝ) ≤ (n : ℝ) ^ α' := by
    filter_upwards [hf.bound zero_lt_one, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1_real]
    rw [Real.norm_natCast, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le α)] at hn
    exact hn.trans (Real.rpow_le_rpow_of_exponent_le hn1_real (le_max_left _ _))
  have hdom : ∀ᶠ n : ℕ in Filter.atTop, C * ((k - 2).factorial : ℝ) < (n : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop _)
  filter_upwards [Filter.eventually_ge_atTop 1, hf_bound, hdom] with n hn1 hfn hdn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1_real]
  have hc_real := congrArg (fun p : PowerSeries ℤ ↦ (PowerSeries.coeff (R := ℤ) n p : ℝ))
    (one_sub_X_mul_indicatorSeries_compl_pow (by omega : 2 ≤ k) F)
  simp only [map_add, map_sum, Int.cast_add, Int.cast_sum] at hc_real
  have hmain_lb :
      (n : ℝ) ^ ((k - 2 : ℕ) : ℝ) / ((k - 2).factorial : ℝ) ≤
        (PowerSeries.coeff (R := ℤ) n ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (k - 1)) : ℝ) := by
    rw [show k - 1 = (k - 2) + 1 by omega, coeff_mk_one_pow, Real.rpow_natCast]
    have hreal :
        (n : ℝ) ^ (k - 2) ≤ ((k - 2).factorial : ℝ) * ((n + (k - 2)).choose (k - 2) : ℝ) := by
      exact_mod_cast pow_le_factorial_mul_choose_add n (k - 2)
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hreal)
  have herr_sum :=
    abs_coeff_mid_sum_le (k := k) (emax := emax) hn1 hα'_lt_one hfn (le_max_left _ _)
  have herr_penult :=
    abs_coeff_penult_le (k := k) (emax := emax) hn1 hα'_pos hfn (le_max_right _ _)
  have herr_last := abs_coeff_last_le (k := k) (emax := emax) hn1 hfn (le_max_right _ _)
  have hmain_gt_err :
      C * (n : ℝ) ^ emax < (n : ℝ) ^ ((k - 2 : ℕ) : ℝ) / ((k - 2).factorial : ℝ) := by
    rw [lt_div_iff₀ (by positivity)]
    have hrpow_split : (n : ℝ) ^ ((k - 2 : ℕ) : ℝ) = (n : ℝ) ^ emax * (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring
    rw [hrpow_split]
    calc
      C * (n : ℝ) ^ emax * ((k - 2).factorial : ℝ)
          = (C * ((k - 2).factorial : ℝ)) * (n : ℝ) ^ emax := by ring
      _ < (n : ℝ) ^ δ * (n : ℝ) ^ emax :=
          mul_lt_mul_of_pos_right hdn (Real.rpow_pos_of_pos hn_pos emax)
      _ = (n : ℝ) ^ emax * (n : ℝ) ^ δ := by ring
  have hS := neg_le_of_abs_le herr_sum
  have hP := neg_le_of_abs_le herr_penult
  have hL := neg_le_of_abs_le herr_last
  have hC_eq : C * (n : ℝ) ^ emax =
      C_sum * (n : ℝ) ^ emax + (k : ℝ) * (n : ℝ) ^ emax + 2 * (n : ℝ) ^ emax := by
    dsimp [C]; ring
  have hreal_pos :
      (0 : ℝ) <
        (PowerSeries.coeff (R := ℤ) n
          ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ (Set.univ \ F) ^ k) : ℝ) := by
    linarith only [hc_real, hmain_lb, hmain_gt_err, hS, hP, hL, hC_eq]
  exact_mod_cast hreal_pos

/-- **General asymptotic criterion for eventual strict monotonicity** (exact 1-to-1 statement of
Theorem `\label{main1}` including `(h0 : 0 ∉ F)`). -/
theorem eventually_strictMono_compCount_compl_of_zero_notMem_natCount_isLittleO
    {k : ℕ} (hk : 3 ≤ k) {F : Set ℕ} (_h0 : 0 ∉ F) {α : ℝ} (hα : α < ((k : ℝ) - 2) / k)
    (hf : (fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α) :
    ∃ N : ℕ, StrictMonoOn (compCount k (Set.univ \ F)) (Set.Ici N) :=
  eventually_strictMono_compCount_compl_of_natCount_isLittleO hk hα hf

/-- **General asymptotic criterion for eventual strict monotonicity** (limit-ratio formulation of
Theorem `\label{main1}` with `(h0 : 0 ∉ F)` and `Tendsto` `o(n ^ α)`). -/
theorem eventually_strictMono_compCount_compl_of_tendsto_div
    {k : ℕ} (hk : 3 ≤ k) {F : Set ℕ} (h0 : 0 ∉ F) {α : ℝ} (hα : α < ((k : ℝ) - 2) / k)
    (hf : Filter.Tendsto (fun n : ℕ ↦ (F.natCount n : ℝ) / (n : ℝ) ^ α)
      Filter.atTop (nhds 0)) :
    ∃ N : ℕ, StrictMonoOn (compCount k (Set.univ \ F)) (Set.Ici N) :=
  eventually_strictMono_compCount_compl_of_zero_notMem_natCount_isLittleO hk h0 hα
    ((natCount_isLittleO_rpow_iff_tendsto_div F α).mpr hf)

/-- **Refutation criterion for Dombi's conjecture**: if `F ⊆ ℕ` is infinite and
`F.natCount n = o(n ^ α)` for some `α < 1 / 3`, then `DombiConjecture` is false. -/
theorem not_dombiConjecture_of_infinite_natCount_isLittleO
    {F : Set ℕ} (hFinf : F.Infinite) {α : ℝ} (hα : α < 1 / 3)
    (hf : (fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α) :
    ¬ DombiConjecture := by
  rw [dombiConjecture_iff]
  intro hDombi
  have hcompl_inf : (Set.univ \ (Set.univ \ F)).Infinite := by
    simpa [Set.sdiff_sdiff_cancel_left (Set.subset_univ F)] using hFinf
  have hnotmono := hDombi (Set.univ \ F) hcompl_inf
  obtain ⟨N, hstrict⟩ :=
    eventually_strictMono_compCount_compl_of_natCount_isLittleO (k := 3) (by decide)
      (by norm_num; exact hα) hf
  exact hnotmono ⟨N, hstrict.monotoneOn⟩

end MainTheorem

end Papers.arxiv_2212_12473

end
