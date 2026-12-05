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

import TauCeti.Data.Nat.Digits

/-!
# Explicit Forbidden Set and 28-State Automaton for Dombi's Conjecture (arXiv:2212.12473)

Formalizes the forbidden-set properties, composition recurrences, and `28`-state base-`2` output
automaton from Section 4 (`main.tex`, lines 277–498) of Jason P. Bell
and Jeffrey Shallit, *"Counterexamples to a Conjecture of Dombi in Additive Number Theory"*
(`arXiv:2212.12473`):

1. **Forbidden sets and counting formulas**: scoped decidable membership, oddness, infinite
   cardinality of `dombiForbidden`, binary-shift characterizations of `dombiForbidden` and
   `dombiForbidden0`, the exact counting formulas `natCount_dombiForbidden` and
   `natCount_dombiForbidden_int`, and Walnut item (7) (`ncard_powTwo_Ioc_eq_log`).
2. **Composition-count recurrences (`dombiU`)**: parity reductions for `compCount 2 dombiForbidden`
   and `compCount 3 dombiForbidden`, together with base-`2` recurrences for `dombiU 1`, `dombiU 2`,
   and `dombiU 3`.
3. **28-state DFAO and sharp composition bounds**: verification that `dombiAutE` computes
   `dombiEFormula` (`dombiAutE_output_eval`, `isAutomatic_dombiEFormula`), the global upper bounds
   `compCount 2 dombiForbidden n ≤ 2` and `compCount 3 dombiForbidden n ≤ 6`, and the exact
   sharpness witnesses `compCount 2 dombiForbidden 10 = 2` and `compCount 3 dombiForbidden 25 = 6`.
-/

public section

namespace Papers.arxiv_2212_12473

open Set TauCeti

/-! ### 1. Forbidden sets `F`, `F₀`, and `A` -/

section ForbiddenSets

private lemma lt_two_pow_add {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : m < 2 ^ (m + k) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ m ≤ 2 ^ (m + k) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Computable decidable membership in `dombiForbidden`. -/
scoped instance instDecidableMemDombiForbidden : DecidablePred (· ∈ dombiForbidden) :=
  fun n ↦ decidable_of_iff (∃ m : Fin (n + 1), n = 2 ^ (m.val + 2) - 1)
    ⟨fun ⟨m, hm⟩ ↦ mem_dombiForbidden_iff.mpr ⟨m.val, hm⟩, fun h ↦ by
      obtain ⟨m, hm⟩ := mem_dombiForbidden_iff.mp h
      have := lt_two_pow_add (k := 2) (by decide) m
      exact ⟨⟨m, by omega⟩, hm⟩⟩

/-- Computable decidable membership in `dombiForbidden0`. -/
scoped instance instDecidableMemDombiForbidden0 : DecidablePred (· ∈ dombiForbidden0) :=
  fun n ↦ decidable_of_iff (∃ m : Fin (n + 1), n = 2 ^ (m.val + 1) - 1)
    ⟨fun ⟨m, hm⟩ ↦ mem_dombiForbidden0_iff_exists.mpr ⟨m.val, hm⟩, fun h ↦ by
      obtain ⟨m, hm⟩ := mem_dombiForbidden0_iff_exists.mp h
      have := lt_two_pow_add (k := 1) (by decide) m
      exact ⟨⟨m, by omega⟩, hm⟩⟩

/-- Computable decidable membership in `dombiExample`. -/
scoped instance instDecidableMemDombiExample : DecidablePred (· ∈ dombiExample) :=
  fun n ↦ decidable_of_iff (n ∉ dombiForbidden) mem_dombiExample_iff.symm

/-- `0` does not belong to `dombiForbidden`. -/
theorem zero_notMem_dombiForbidden : (0 : ℕ) ∉ dombiForbidden := by
  rintro ⟨m, hm⟩
  have hpow : 2 ≤ 2 ^ (m + 2) := Nat.le_self_pow (by omega) 2
  omega

/-- `0` does not belong to `dombiForbidden0`. -/
theorem zero_notMem_dombiForbidden0 : (0 : ℕ) ∉ dombiForbidden0 := by
  rintro ⟨m, hm⟩
  have hpow : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  omega

/-- `0` belongs to `dombiExample`. -/
theorem zero_mem_dombiExample : (0 : ℕ) ∈ dombiExample :=
  mem_dombiExample_iff.mpr zero_notMem_dombiForbidden

private lemma two_pow_add_sub_one_inj (k : ℕ) :
    Function.Injective (fun m : ℕ ↦ 2 ^ (m + k) - 1) := by
  intro m₁ m₂ h
  have h1 : 1 ≤ 2 ^ (m₁ + k) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 2 ^ (m₂ + k) := Nat.one_le_pow _ _ (by decide)
  have hadd : 2 ^ (m₁ + k) - 1 + 1 = 2 ^ (m₂ + k) - 1 + 1 := congrArg (· + 1) h
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at hadd
  exact Nat.add_right_cancel (Nat.pow_right_injective (by decide : 1 < 2) hadd)

/-- `dombiForbidden` is infinite. -/
theorem dombiForbidden_infinite : dombiForbidden.Infinite :=
  Set.infinite_of_injective_forall_mem (two_pow_add_sub_one_inj 2) fun m ↦ ⟨m, rfl⟩

private lemma two_mul_pow_sub_one (k : ℕ) : 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 2) - 1 := by
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  rw [show k + 2 = k + 1 + 1 by omega, pow_succ']
  omega

/-- Binary-shift characterization relating `dombiForbidden` and `dombiForbidden0`:
`x ∈ dombiForbidden ↔ ∃ u ∈ dombiForbidden0, x = 2 * u + 1`. -/
theorem mem_dombiForbidden_iff_exists_dombiForbidden0 {x : ℕ} :
    x ∈ dombiForbidden ↔ ∃ u ∈ dombiForbidden0, x = 2 * u + 1 :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨2 ^ (m + 1) - 1, ⟨m, rfl⟩, hm.trans (two_mul_pow_sub_one m).symm⟩,
    fun ⟨_, ⟨m, rfl⟩, hx⟩ ↦ ⟨m, hx.trans (two_mul_pow_sub_one m)⟩⟩

/-- Recursive binary-shift characterization of `dombiForbidden0`. -/
theorem mem_dombiForbidden0_iff {x : ℕ} :
    x ∈ dombiForbidden0 ↔ x = 1 ∨ ∃ u ∈ dombiForbidden0, x = 2 * u + 1 := by
  constructor
  · rintro ⟨_ | k, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨2 ^ (k + 1) - 1, ⟨k, rfl⟩, (two_mul_pow_sub_one k).symm⟩
  · rintro (rfl | ⟨_, ⟨k, rfl⟩, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, two_mul_pow_sub_one k⟩

private lemma mem_dombiForbidden0_iff_exists_insert_zero {x : ℕ} :
    x ∈ dombiForbidden0 ↔ ∃ v ∈ insert (0 : ℕ) dombiForbidden0, x = 2 * v + 1 := by
  rw [mem_dombiForbidden0_iff]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨0, Set.mem_insert 0 _, rfl⟩
    · exact ⟨u, Set.mem_insert_of_mem _ hu, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hv', rfl⟩

/-- Every element of `dombiForbidden` is odd. -/
theorem odd_of_mem_dombiForbidden {x : ℕ} (hx : x ∈ dombiForbidden) : Odd x := by
  obtain ⟨u, _, rfl⟩ := mem_dombiForbidden_iff_exists_dombiForbidden0.mp hx
  exact ⟨u, rfl⟩

/-- Every element of `dombiForbidden0` is odd. -/
theorem odd_of_mem_dombiForbidden0 {x : ℕ} (hx : x ∈ dombiForbidden0) : Odd x := by
  obtain ⟨v, _, rfl⟩ := mem_dombiForbidden0_iff_exists_insert_zero.mp hx
  exact ⟨v, rfl⟩

/-- Exact counting formula for `dombiForbidden`. -/
theorem natCount_dombiForbidden (n : ℕ) :
    dombiForbidden.natCount n = if n < 3 then 0 else Nat.log 2 (n + 1) - 1 := by
  by_cases hn : n < 3
  · rw [ite_eq_left hn, natCount_def]
    have hemp : dombiForbidden ∩ Set.Iic n = ∅ := by
      ext a
      simp only [Set.mem_inter_iff, mem_dombiForbidden_iff, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨m, rfl⟩ hle
      have hpow : 4 ≤ 2 ^ (m + 2) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m + 2)
      omega
    simp [hemp]
  · rw [ite_eq_right hn, natCount_def]
    have hlog_ge : 2 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
    have hset : dombiForbidden ∩ Set.Iic n =
        (((Finset.range (Nat.log 2 (n + 1) - 1)).image fun m ↦ 2 ^ (m + 2) - 1 : Finset ℕ) :
          Set ℕ) := by
      ext a
      simp only [Set.mem_inter_iff, mem_dombiForbidden_iff, Set.mem_Iic, Finset.mem_coe,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨m, rfl⟩, hle⟩
        have hpow : 1 ≤ 2 ^ (m + 2) := Nat.one_le_pow _ _ (by decide)
        have hm_le : m + 2 ≤ Nat.log 2 (n + 1) :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
        exact ⟨m, by omega, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        have hpow_le : 2 ^ (m + 2) ≤ n + 1 :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mp (by omega)
        exact ⟨⟨m, rfl⟩, by omega⟩
    rw [hset, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (two_pow_add_sub_one_inj 2), Finset.card_range]

/-- Integer-valued counting formula for `dombiForbidden`. -/
theorem natCount_dombiForbidden_int (n : ℕ) :
    (dombiForbidden.natCount n : ℤ) =
      if n = 0 then 0 else (Nat.log 2 (n + 1) : ℤ) - 1 := by
  rw [natCount_dombiForbidden]
  by_cases hn0 : n = 0
  · simp [hn0]
  · by_cases hn3 : n < 3
    · have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl <;> decide
    · have hlog_ge : 2 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
      simp only [hn0, ↓reduceIte, hn3]
      rw [Int.ofNat_sub (le_trans (by decide) hlog_ge)]
      rfl

/-- Walnut item (7): the number of powers of `2` in `(1, n + 1]` equals `Nat.log 2 (n + 1)`. -/
theorem ncard_powTwo_Ioc_eq_log (n : ℕ) :
    {x : ℕ | 1 < x ∧ x ≤ n + 1 ∧ ∃ k : ℕ, x = 2 ^ k}.ncard = Nat.log 2 (n + 1) := by
  have hinj : Function.Injective (fun j : ℕ ↦ 2 ^ (j + 1)) := fun _ _ h ↦
    Nat.succ.inj (Nat.pow_right_injective (by decide : 1 < 2) h)
  have hset : {x : ℕ | 1 < x ∧ x ≤ n + 1 ∧ ∃ k : ℕ, x = 2 ^ k} =
      (((Finset.range (Nat.log 2 (n + 1))).image fun j ↦ 2 ^ (j + 1) : Finset ℕ) :
        Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hxn, _ | j, rfl⟩
      · contradiction
      · have hj : j + 1 ≤ Nat.log 2 (n + 1) :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 1 ≠ 0)).mpr hxn
        exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hpow : 2 ^ (j + 1) ≤ n + 1 :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 1 ≠ 0)).mp (by omega)
      exact ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (by decide), hpow, j + 1, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range]

end ForbiddenSets

/-! ### 2. `dombiU` and composition recurrences -/

section CompositionRecurrences

private lemma dombiU_of_nonpos_sub_one (r : ℕ) : dombiU r (-1) = 0 := rfl

private lemma compCount_eq_zero_of_shift_odd {A B : Set ℕ}
    (hshift : ∀ x, x ∈ A ↔ ∃ v ∈ B, x = 2 * v + 1) (r N : ℕ)
    (hnot : ¬ (r ≤ N ∧ (N - r) % 2 = 0)) :
    compCount r A N = 0 := by
  rw [compCount_def]
  have hemp : {c : Fin r → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = N} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hcA hsum
    choose v _ hv using fun i ↦ (hshift (c i)).mp (hcA i)
    have hN : N = 2 * (∑ i : Fin r, v i) + r := by
      calc N = ∑ i : Fin r, c i := hsum.symm
        _ = ∑ i : Fin r, (2 * v i + 1) := Finset.sum_congr rfl fun i _ ↦ hv i
        _ = 2 * (∑ i : Fin r, v i) + r := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    apply hnot
    refine ⟨by omega, ?_⟩
    rw [show N - r = 2 * (∑ i : Fin r, v i) by omega]
    omega
  simp [hemp]

private lemma compCount_shift_odd_eq {A B : Set ℕ}
    (hshift : ∀ x, x ∈ A ↔ ∃ v ∈ B, x = 2 * v + 1) (r m : ℕ) :
    compCount r A (2 * m + r) = compCount r B m := by
  rw [compCount_def, compCount_def]
  refine Set.ncard_congr (fun c _ i ↦ (c i - 1) / 2) ?_ ?_ ?_
  · intro c ⟨hcA, hsum⟩
    have hv : ∀ i, ∃ v ∈ B, c i = 2 * v + 1 := fun i ↦ (hshift (c i)).mp (hcA i)
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only
      obtain ⟨v, hvB, hcv⟩ := hv i
      rwa [show (c i - 1) / 2 = v by omega]
    · dsimp only
      have hsum2 : ∑ i : Fin r, (2 * ((c i - 1) / 2) + 1) = 2 * m + r := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨v, _, hcv⟩ := hv i
        omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_one] at hsum2
      omega
  · intro c₁ c₂ ⟨hc₁, _⟩ ⟨hc₂, _⟩ h
    ext i
    obtain ⟨v₁, _, hv₁⟩ := (hshift (c₁ i)).mp (hc₁ i)
    obtain ⟨v₂, _, hv₂⟩ := (hshift (c₂ i)).mp (hc₂ i)
    have hi := congrFun h i
    omega
  · intro v ⟨hvB, hsum⟩
    refine ⟨fun i ↦ 2 * v i + 1, ⟨fun i ↦ (hshift _).mpr ⟨v i, hvB i, rfl⟩, ?_⟩, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    · ext i
      dsimp only
      omega

/-- No `2`-composition of an odd integer can take both summands in `dombiForbidden`. -/
theorem compCount_two_dombiForbidden_odd (n : ℕ) :
    compCount 2 dombiForbidden (2 * n + 1) = 0 :=
  compCount_eq_zero_of_shift_odd (fun _ ↦ mem_dombiForbidden_iff_exists_dombiForbidden0)
    2 (2 * n + 1) (by omega)

/-- Every `2`-composition of `2 * n` from `dombiForbidden` corresponds bijectively to a
`2`-composition of `n - 1` from `dombiForbidden0` when `1 ≤ n`. -/
theorem compCount_two_dombiForbidden_even (n : ℕ) :
    compCount 2 dombiForbidden (2 * n) =
      if n = 0 then 0 else compCount 2 dombiForbidden0 (n - 1) := by
  cases n with
  | zero =>
    simpa using compCount_eq_zero_of_shift_odd
      (fun _ ↦ mem_dombiForbidden_iff_exists_dombiForbidden0) 2 0 (by omega)
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    exact compCount_shift_odd_eq (fun _ ↦ mem_dombiForbidden_iff_exists_dombiForbidden0) 2 k

/-- No `3`-composition of an even integer can take all summands in `dombiForbidden`. -/
theorem compCount_three_dombiForbidden_even (n : ℕ) :
    compCount 3 dombiForbidden (2 * n) = 0 :=
  compCount_eq_zero_of_shift_odd (fun _ ↦ mem_dombiForbidden_iff_exists_dombiForbidden0)
    3 (2 * n) (by omega)

/-- Every `3`-composition of `2 * n + 1` from `dombiForbidden` corresponds bijectively to a
`3`-composition of `n - 1` from `dombiForbidden0` when `1 ≤ n`. -/
theorem compCount_three_dombiForbidden_odd (n : ℕ) :
    compCount 3 dombiForbidden (2 * n + 1) =
      if n = 0 then 0 else compCount 3 dombiForbidden0 (n - 1) := by
  cases n with
  | zero =>
    simpa using compCount_eq_zero_of_shift_odd
      (fun _ ↦ mem_dombiForbidden_iff_exists_dombiForbidden0) 3 1 (by omega)
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    exact compCount_shift_odd_eq (fun _ ↦ mem_dombiForbidden_iff_exists_dombiForbidden0) 3 k

private lemma indicatorSeries_insert_zero_dombiForbidden0 :
    PowerSeries.indicatorSeries ℤ (insert (0 : ℕ) dombiForbidden0) =
      1 + PowerSeries.indicatorSeries ℤ dombiForbidden0 := by
  ext n
  classical
  rw [map_add, PowerSeries.coeff_indicatorSeries_eq_ite, PowerSeries.coeff_one,
    PowerSeries.coeff_indicatorSeries_eq_ite]
  cases n with
  | zero => simp [zero_notMem_dombiForbidden0]
  | succ n => simp

private lemma compCount_one_insert_zero_dombiForbidden0 (m : ℕ) :
    compCount 1 (insert (0 : ℕ) dombiForbidden0) m =
      (if m = 0 then 1 else 0) + compCount 1 dombiForbidden0 m := by
  classical
  cases m with
  | zero => simp [zero_notMem_dombiForbidden0]
  | succ m => simp [compCount_one]

private lemma compCount_two_insert_zero_dombiForbidden0 (m : ℕ) :
    compCount 2 (insert (0 : ℕ) dombiForbidden0) m =
      (if m = 0 then 1 else 0) + 2 * compCount 1 dombiForbidden0 m +
        compCount 2 dombiForbidden0 m := by
  have hpow : PowerSeries.indicatorSeries ℤ (insert (0 : ℕ) dombiForbidden0) ^ 2 =
      1 + PowerSeries.C (2 : ℤ) * PowerSeries.indicatorSeries ℤ dombiForbidden0 +
        PowerSeries.indicatorSeries ℤ dombiForbidden0 ^ 2 := by
    rw [indicatorSeries_insert_zero_dombiForbidden0, map_ofNat]
    ring
  have hc := congrArg (PowerSeries.coeff m) hpow
  rw [PowerSeries.coeff_indicatorSeries_pow, map_add, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, ← pow_one (PowerSeries.indicatorSeries ℤ dombiForbidden0),
    PowerSeries.coeff_indicatorSeries_pow, pow_one, PowerSeries.coeff_indicatorSeries_pow] at hc
  exact Int.ofNat.inj (by simpa using hc)

private lemma compCount_three_insert_zero_dombiForbidden0 (m : ℕ) :
    compCount 3 (insert (0 : ℕ) dombiForbidden0) m =
      (if m = 0 then 1 else 0) + 3 * compCount 1 dombiForbidden0 m +
        3 * compCount 2 dombiForbidden0 m + compCount 3 dombiForbidden0 m := by
  have hpow : PowerSeries.indicatorSeries ℤ (insert (0 : ℕ) dombiForbidden0) ^ 3 =
      1 + PowerSeries.C (3 : ℤ) * PowerSeries.indicatorSeries ℤ dombiForbidden0 +
        PowerSeries.C (3 : ℤ) * PowerSeries.indicatorSeries ℤ dombiForbidden0 ^ 2 +
        PowerSeries.indicatorSeries ℤ dombiForbidden0 ^ 3 := by
    rw [indicatorSeries_insert_zero_dombiForbidden0, map_ofNat]
    ring
  have hc := congrArg (PowerSeries.coeff m) hpow
  rw [PowerSeries.coeff_indicatorSeries_pow, map_add, map_add, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, ← pow_one (PowerSeries.indicatorSeries ℤ dombiForbidden0),
    PowerSeries.coeff_indicatorSeries_pow, pow_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_indicatorSeries_pow, PowerSeries.coeff_indicatorSeries_pow] at hc
  exact Int.ofNat.inj (by simpa using hc)

private lemma dombiU_zero_eq_zero {r : ℕ} (hr : 1 ≤ r) : dombiU r 0 = 0 := by
  change compCount r dombiForbidden0 0 = 0
  exact compCount_eq_zero_of_shift_odd
    (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) r 0 (by omega)

/-- Even recurrence for `dombiU 1`. -/
theorem dombiU_one_two_mul (n : ℕ) : dombiU 1 (2 * n : ℤ) = 0 := by
  rw [show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by simp, dombiU_ofNat]
  exact compCount_eq_zero_of_shift_odd
    (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 1 (2 * n) (by omega)

/-- Odd recurrence for `dombiU 1`. -/
theorem dombiU_one_two_mul_add_one (n : ℕ) :
    dombiU 1 (2 * n + 1 : ℤ) = (if n = 0 then 1 else 0) + dombiU 1 (n : ℤ) := by
  rw [show (2 * n + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by simp, dombiU_ofNat, dombiU_ofNat,
    compCount_shift_odd_eq (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 1 n,
    compCount_one_insert_zero_dombiForbidden0]

/-- Odd recurrence for `dombiU 2`. -/
theorem dombiU_two_two_mul_add_one (n : ℕ) : dombiU 2 (2 * n + 1 : ℤ) = 0 := by
  rw [show (2 * n + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by simp, dombiU_ofNat]
  exact compCount_eq_zero_of_shift_odd
    (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 2 (2 * n + 1) (by omega)

/-- Even recurrence for `dombiU 2`. -/
theorem dombiU_two_two_mul (n : ℕ) :
    dombiU 2 (2 * n : ℤ) =
      (if n = 1 then 1 else 0) + 2 * dombiU 1 ((n : ℤ) - 1) + dombiU 2 ((n : ℤ) - 1) := by
  cases n with
  | zero => simp [dombiU_zero_eq_zero (by decide : 1 ≤ 2), dombiU_of_nonpos_sub_one]
  | succ k =>
    rw [show (2 * (k + 1 : ℕ) : ℤ) = ((2 * k + 2 : ℕ) : ℤ) by omega, dombiU_ofNat,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, dombiU_ofNat, dombiU_ofNat,
      compCount_shift_odd_eq (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 2 k,
      compCount_two_insert_zero_dombiForbidden0]
    simp

/-- Even recurrence for `dombiU 3`. -/
theorem dombiU_three_two_mul (n : ℕ) : dombiU 3 (2 * n : ℤ) = 0 := by
  rw [show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by simp, dombiU_ofNat]
  exact compCount_eq_zero_of_shift_odd
    (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 3 (2 * n) (by omega)

/-- Odd recurrence for `dombiU 3`. -/
theorem dombiU_three_two_mul_add_one (n : ℕ) :
    dombiU 3 (2 * n + 1 : ℤ) =
      (if n = 1 then 1 else 0) + 3 * dombiU 1 ((n : ℤ) - 1) + 3 * dombiU 2 ((n : ℤ) - 1) +
        dombiU 3 ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_add]
    have h1 : dombiU 3 1 = 0 :=
      compCount_eq_zero_of_shift_odd
        (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 3 1 (by omega)
    simp [h1, dombiU_of_nonpos_sub_one]
  | succ k =>
    rw [show (2 * ((k + 1 : ℕ) : ℤ) + 1 : ℤ) = ((2 * k + 3 : ℕ) : ℤ) by omega, dombiU_ofNat,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, dombiU_ofNat, dombiU_ofNat, dombiU_ofNat,
      compCount_shift_odd_eq (fun _ ↦ mem_dombiForbidden0_iff_exists_insert_zero) 3 k,
      compCount_three_insert_zero_dombiForbidden0]
    simp

end CompositionRecurrences

/-! ### 3. Exact 28-state DFAO and composition bounds -/

section AutomatonAndBounds

private abbrev DombiSig :=
  (Bool × Bool × Bool) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

private def mkDombiSig (b0 b1 b2 : Bool) (a0 a1 a2 c0 c1 c2 d0 d1 d2 : ℕ) : DombiSig :=
  ((b0, b1, b2), (a0, a1, a2), (c0, c1, c2), (d0, d1, d2))

private def isZero (s : DombiSig) : Bool := s.1.1
private def isOne (s : DombiSig) : Bool := s.1.2.1
private def isTwo (s : DombiSig) : Bool := s.1.2.2
private def u10 (s : DombiSig) : ℕ := s.2.1.1
private def u11 (s : DombiSig) : ℕ := s.2.1.2.1
private def u12 (s : DombiSig) : ℕ := s.2.1.2.2
private def u20 (s : DombiSig) : ℕ := s.2.2.1.1
private def u21 (s : DombiSig) : ℕ := s.2.2.1.2.1
private def u22 (s : DombiSig) : ℕ := s.2.2.1.2.2
private def u30 (s : DombiSig) : ℕ := s.2.2.2.1
private def u31 (s : DombiSig) : ℕ := s.2.2.2.2.1
private def u32 (s : DombiSig) : ℕ := s.2.2.2.2.2

private def decEqDombiSig : DecidableEq DombiSig :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))

private lemma mkDombiSig_eq {b0 b1 b2 b0' b1' b2' : Bool}
    {a0 a1 a2 c0 c1 c2 d0 d1 d2 a0' a1' a2' c0' c1' c2' d0' d1' d2' : ℕ}
    (hb0 : b0 = b0') (hb1 : b1 = b1') (hb2 : b2 = b2')
    (ha0 : a0 = a0') (ha1 : a1 = a1') (ha2 : a2 = a2')
    (hc0 : c0 = c0') (hc1 : c1 = c1') (hc2 : c2 = c2')
    (hd0 : d0 = d0') (hd1 : d1 = d1') (hd2 : d2 = d2') :
    mkDombiSig b0 b1 b2 a0 a1 a2 c0 c1 c2 d0 d1 d2 =
      mkDombiSig b0' b1' b2' a0' a1' a2' c0' c1' c2' d0' d1' d2' := by
  subst_vars
  rfl

private noncomputable def sigOfNat (n : ℕ) : DombiSig :=
  mkDombiSig (decide (n = 0)) (decide (n = 1)) (decide (n = 2))
    (dombiU 1 (n : ℤ)) (dombiU 1 ((n : ℤ) - 1)) (dombiU 1 ((n : ℤ) - 2))
    (dombiU 2 (n : ℤ)) (dombiU 2 ((n : ℤ) - 1)) (dombiU 2 ((n : ℤ) - 2))
    (dombiU 3 (n : ℤ)) (dombiU 3 ((n : ℤ) - 1)) (dombiU 3 ((n : ℤ) - 2))

private def stepSig0 (s : DombiSig) : DombiSig :=
  mkDombiSig (isZero s) false (isOne s)
    0 ((if isOne s then 1 else 0) + u11 s) 0
    ((if isOne s then 1 else 0) + 2 * u11 s + u21 s) 0
    ((if isTwo s then 1 else 0) + 2 * u12 s + u22 s)
    0 ((if isTwo s then 1 else 0) + 3 * u12 s + 3 * u22 s + u32 s) 0

private def stepSig1 (s : DombiSig) : DombiSig :=
  mkDombiSig false (isZero s) false
    ((if isZero s then 1 else 0) + u10 s) 0 ((if isOne s then 1 else 0) + u11 s)
    0 ((if isOne s then 1 else 0) + 2 * u11 s + u21 s) 0
    ((if isOne s then 1 else 0) + 3 * u11 s + 3 * u21 s + u31 s) 0
    ((if isTwo s then 1 else 0) + 3 * u12 s + 3 * u22 s + u32 s)

private def sigOfState (q : Fin 28) : DombiSig :=
  match q.val with
  | 0 => mkDombiSig true false false 0 0 0 0 0 0 0 0 0
  | 1 => mkDombiSig false true false 1 0 0 0 0 0 0 0 0
  | 2 => mkDombiSig false false true 0 1 0 1 0 0 0 0 0
  | 3 => mkDombiSig false false false 1 0 1 0 1 0 1 0 0
  | 4 => mkDombiSig false false false 0 1 0 2 0 1 0 1 0
  | 5 => mkDombiSig false false false 0 0 1 0 2 0 3 0 1
  | 6 => mkDombiSig false false false 0 0 0 1 0 2 0 3 0
  | 7 => mkDombiSig false false false 1 0 0 0 1 0 3 0 3
  | 8 => mkDombiSig false false false 0 1 0 2 0 1 0 3 0
  | 9 => mkDombiSig false false false 0 0 1 0 2 0 4 0 3
  | 10 => mkDombiSig false false false 0 0 0 2 0 2 0 4 0
  | 11 => mkDombiSig false false false 0 0 0 0 2 0 6 0 4
  | 12 => mkDombiSig false false false 0 0 0 0 0 2 0 6 0
  | 13 => mkDombiSig false false false 0 0 0 0 0 0 3 0 6
  | 14 => mkDombiSig false false false 0 0 0 1 0 0 0 3 0
  | 15 => mkDombiSig false false false 0 0 1 0 2 0 6 0 3
  | 16 => mkDombiSig false false false 0 0 0 2 0 2 0 6 0
  | 17 => mkDombiSig false false false 0 0 0 0 2 0 6 0 6
  | 18 => mkDombiSig false false false 0 0 0 0 0 0 4 0 6
  | 19 => mkDombiSig false false false 0 0 0 2 0 0 0 4 0
  | 20 => mkDombiSig false false false 0 0 0 0 0 0 6 0 6
  | 21 => mkDombiSig false false false 0 0 0 0 0 0 0 6 0
  | 22 => mkDombiSig false false false 0 0 0 0 0 0 0 0 6
  | 23 => mkDombiSig false false false 0 0 0 0 0 0 0 0 0
  | 24 => mkDombiSig false false false 0 0 0 0 0 0 3 0 0
  | 25 => mkDombiSig false false false 0 0 0 2 0 0 0 6 0
  | 26 => mkDombiSig false false false 0 0 0 0 0 0 4 0 0
  | _ => mkDombiSig false false false 0 0 0 0 0 0 6 0 0

private lemma stepSig0_sigOfState :
    ∀ q : Fin 28, stepSig0 (sigOfState q) = sigOfState (dombiAutE.step q 0) := by
  let : DecidableEq DombiSig := decEqDombiSig
  decide

private lemma stepSig1_sigOfState :
    ∀ q : Fin 28, stepSig1 (sigOfState q) = sigOfState (dombiAutE.step q 1) := by
  let : DecidableEq DombiSig := decEqDombiSig
  decide

private lemma sigOfNat_zero : sigOfNat 0 = sigOfState 0 := by
  have h10 : dombiU 1 0 = 0 := by
    rw [← Nat.cast_zero, dombiU_ofNat, compCount_one_of_notMem zero_notMem_dombiForbidden0]
  have h20 : dombiU 2 0 = 0 := by
    simpa [dombiU_of_nonpos_sub_one] using dombiU_two_two_mul 0
  have h30 : dombiU 3 0 = 0 := by
    simpa using dombiU_three_two_mul 0
  have hn1 : ∀ r, dombiU r (-1) = 0 := fun _ ↦ rfl
  have hn2 : ∀ r, dombiU r (-2) = 0 := fun _ ↦ rfl
  simp only [sigOfNat, Nat.cast_zero, zero_sub, h10, h20, h30, hn1, hn2, decide_true]
  let : DecidableEq DombiSig := decEqDombiSig
  decide

private lemma sigOfNat_two_mul (n : ℕ) : sigOfNat (2 * n) = stepSig0 (sigOfNat n) := by
  cases n with
  | zero =>
    rw [mul_zero, sigOfNat_zero, stepSig0_sigOfState]
    rfl
  | succ k =>
    dsimp only [sigOfNat, stepSig0, mkDombiSig, isZero, isOne, isTwo, u10, u11, u12, u20, u21,
      u22, u30, u31, u32]
    refine mkDombiSig_eq rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [show (2 * (k + 1) = 2) ↔ k + 1 = 1 from by omega]
    · simpa using dombiU_one_two_mul (k + 1)
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 by omega,
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, dombiU_one_two_mul_add_one]
      by_cases hk : k = 0 <;> simp [hk]
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega]
      exact dombiU_one_two_mul k
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) by omega, dombiU_two_two_mul]
      simp
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 by omega]
      exact dombiU_two_two_mul_add_one k
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega,
        show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega, dombiU_two_two_mul k]
      by_cases hk : k = 1 <;> simp [hk, show (k + 1 = 2) ↔ k = 1 from by omega]
    · simpa using dombiU_three_two_mul (k + 1)
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 by omega,
        show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega, dombiU_three_two_mul_add_one k]
      by_cases hk : k = 1 <;> simp [hk, show (k + 1 = 2) ↔ k = 1 from by omega]
    · rw [show ((2 * (k + 1) : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega]
      exact dombiU_three_two_mul k

private lemma sigOfNat_two_mul_add_one (n : ℕ) :
    sigOfNat (2 * n + 1) = stepSig1 (sigOfNat n) := by
  cases n with
  | zero =>
    rw [mul_zero, zero_add, sigOfNat_zero, stepSig1_sigOfState]
    have h11 : dombiU 1 (1 : ℤ) = 1 := compCount_one_of_mem ⟨0, rfl⟩
    have h21 : dombiU 2 1 = 0 := by simpa using dombiU_two_two_mul_add_one 0
    have h31 : dombiU 3 1 = 0 := by
      simpa [dombiU_of_nonpos_sub_one] using dombiU_three_two_mul_add_one 0
    have h10 : dombiU 1 0 = 0 := by
      rw [← Nat.cast_zero, dombiU_ofNat, compCount_one_of_notMem zero_notMem_dombiForbidden0]
    have h20 : dombiU 2 0 = 0 := by
      simpa [dombiU_of_nonpos_sub_one] using dombiU_two_two_mul 0
    have h30 : dombiU 3 0 = 0 := by simpa using dombiU_three_two_mul 0
    have hn1 : ∀ r, dombiU r (-1) = 0 := fun _ ↦ rfl
    simp only [sigOfNat, Nat.cast_one, sub_self, show (1 : ℤ) - 2 = -1 by omega,
      h11, h10, h21, h20, h31, h30, hn1, decide_true]
    let : DecidableEq DombiSig := decEqDombiSig
    decide
  | succ k =>
    dsimp only [sigOfNat, stepSig1, mkDombiSig, isZero, isOne, isTwo, u10, u11, u12, u20, u21,
      u22, u30, u31, u32]
    refine mkDombiSig_eq rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [show 2 * (k + 1) + 1 ≠ 2 from by omega]
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) + 1 by omega,
        dombiU_one_two_mul_add_one]
      simp
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) - 1 = 2 * ((k + 1 : ℕ) : ℤ) by omega]
      exact dombiU_one_two_mul (k + 1)
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) + 1 by omega,
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, dombiU_one_two_mul_add_one]
      by_cases hk : k = 0 <;> simp [hk]
    · simpa using dombiU_two_two_mul_add_one (k + 1)
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) - 1 = 2 * ((k + 1 : ℕ) : ℤ) by omega,
        dombiU_two_two_mul]
      simp
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) + 1 by omega]
      exact dombiU_two_two_mul_add_one k
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) + 1 by omega,
        dombiU_three_two_mul_add_one]
      simp
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) - 1 = 2 * ((k + 1 : ℕ) : ℤ) by omega]
      exact dombiU_three_two_mul (k + 1)
    · rw [show ((2 * (k + 1) + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) + 1 by omega,
        show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega, dombiU_three_two_mul_add_one k]
      by_cases hk : k = 1 <;> simp [hk, show (k + 1 = 2) ↔ k = 1 from by omega]

private lemma sigOfNat_ofDigits_eq_sigOfState (z : List (Fin 2)) :
    sigOfNat (Nat.ofDigits 2 (z.map Fin.val).reverse) =
      sigOfState (dombiAutE.eval z) := by
  induction z using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.reverse_nil, Nat.ofDigits_nil, DFAO.eval_nil, dombiAutE_start]
    exact sigOfNat_zero
  | append_singleton z d ih =>
    rw [DFAO.eval_append_singleton, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
    have hval : d.val + 2 * Nat.ofDigits 2 (z.map Fin.val).reverse =
        2 * Nat.ofDigits 2 (z.map Fin.val).reverse + d.val := by omega
    rw [hval]
    rcases d with ⟨_ | _ | d, hd⟩
    · change sigOfNat (2 * Nat.ofDigits 2 (z.map Fin.val).reverse + 0) =
        sigOfState (dombiAutE.step (dombiAutE.eval z) 0)
      rw [add_zero, sigOfNat_two_mul, ih, stepSig0_sigOfState]
    · change sigOfNat (2 * Nat.ofDigits 2 (z.map Fin.val).reverse + 1) =
        sigOfState (dombiAutE.step (dombiAutE.eval z) 1)
      rw [sigOfNat_two_mul_add_one, ih, stepSig1_sigOfState]
    · omega

private def outOfSigStep (s : DombiSig) (d : Fin 2) : ℤ :=
  if d = 0 then (if isZero s then 0 else 3 + 3 * (u21 s : ℤ) + (u32 s : ℤ))
  else 3 - (u31 s : ℤ)

private lemma dombiAutE_output_step :
    ∀ (q : Fin 28) (d : Fin 2),
      dombiAutE.output (dombiAutE.step q d) = outOfSigStep (sigOfState q) d := by
  decide

private lemma dombiEFormula_two_mul_add (m : ℕ) (d : Fin 2) :
    dombiEFormula (2 * m + d.val) = outOfSigStep (sigOfNat m) d := by
  rcases d with ⟨_ | _ | d, hd⟩
  · change dombiEFormula (2 * m + 0) = outOfSigStep (sigOfNat m) ⟨0, hd⟩
    rw [add_zero]
    cases m with
    | zero =>
      rw [mul_zero, sigOfNat_zero]
      simp [dombiEFormula_def, outOfSigStep, sigOfState, isZero, mkDombiSig]
    | succ k =>
      have hne : 2 * (k + 1) ≠ 0 := by omega
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have h2f : compCount 2 dombiForbidden (2 * (k + 1)) = compCount 2 dombiForbidden0 k := by
        rw [compCount_two_dombiForbidden_even, ite_eq_right (Nat.succ_ne_zero k),
          Nat.add_sub_cancel]
      have h3f : compCount 3 dombiForbidden (2 * (k + 1)) = 0 :=
        compCount_three_dombiForbidden_even (k + 1)
      have h3f1 : compCount 3 dombiForbidden (2 * (k + 1) - 1) =
          if k = 0 then 0 else compCount 3 dombiForbidden0 (k - 1) := by
        rw [hsub, compCount_three_dombiForbidden_odd]
      have hd0 : (⟨0, hd⟩ : Fin 2) = 0 := rfl
      rw [dombiEFormula_def, ite_eq_right hne, h2f, h3f, h3f1]
      simp only [outOfSigStep, hd0, ↓reduceIte, sigOfNat, isZero, u21, u32, mkDombiSig,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true, hk1,
        dombiU_ofNat]
      cases k with
      | zero =>
        change 3 + 3 * (compCount 2 dombiForbidden0 0 : ℤ) - 0 + 0 =
          3 + 3 * (compCount 2 dombiForbidden0 0 : ℤ) + dombiU 3 (-1)
        rw [dombiU_of_nonpos_sub_one]
        ring
      | succ j =>
        have hj2 : ((j + 1 + 1 : ℕ) : ℤ) - 2 = (j : ℤ) := by omega
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, hj2, dombiU_ofNat]
        ring
  · change dombiEFormula (2 * m + 1) = outOfSigStep (sigOfNat m) ⟨1, hd⟩
    have hne : 2 * m + 1 ≠ 0 := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    have h10 : (⟨1, hd⟩ : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
    rw [dombiEFormula_def, ite_eq_right hne, compCount_two_dombiForbidden_odd,
      compCount_three_dombiForbidden_odd, hsub, compCount_three_dombiForbidden_even]
    simp only [outOfSigStep, h10, ↓reduceIte, sigOfNat, u31, mkDombiSig, Nat.cast_zero, mul_zero,
      add_zero]
    cases m with
    | zero =>
      simp only [↓reduceIte, Nat.cast_zero, sub_zero]
      rfl
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hk, dombiU_ofNat]
  · omega

/-- For every binary word `z : List (Fin 2)` (read most significant digit first, including
leading zeros and `[]`), `dombiAutE` outputs `dombiEFormula` at the value of `z`. -/
theorem dombiAutE_output_eval (z : List (Fin 2)) :
    dombiAutE.output (dombiAutE.eval z) =
      dombiEFormula (Nat.ofDigits 2 (z.map Fin.val).reverse) := by
  induction z using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.reverse_nil, Nat.ofDigits_nil, DFAO.eval_nil, dombiAutE_start,
      dombiEFormula_def]
    simp only [↓reduceIte]
    decide
  | append_singleton z d _ =>
    rw [DFAO.eval_append_singleton, dombiAutE_output_step, ← sigOfNat_ofDigits_eq_sigOfState,
      ← dombiEFormula_two_mul_add, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
    congr 1
    omega

/-- `dombiEFormula` is `2`-automatic, witnessed by `dombiAutE`. -/
theorem isAutomatic_dombiEFormula : IsAutomatic 2 dombiEFormula := by
  refine isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 28, inferInstance, dombiAutE, fun n ↦ ?_⟩
  rw [dombiAutE_output_eval]
  simp only [List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits (by decide : 2 ≤ 2) n, Nat.ofDigits_digits]

private lemma sigOfNat_ofDigits_digits_reverse (m : ℕ) :
    sigOfNat m =
      sigOfState (dombiAutE.eval (((Nat.digits 2 m).map (Fin.ofNat 2)).reverse)) := by
  have h := sigOfNat_ofDigits_eq_sigOfState (((Nat.digits 2 m).map (Fin.ofNat 2)).reverse)
  simpa [Nat.map_val_map_ofNat_digits (by decide : 2 ≤ 2) m, Nat.ofDigits_digits] using h

private lemma sigOfState_u20_le : ∀ q : Fin 28, u20 (sigOfState q) ≤ 2 := by decide

private lemma sigOfState_u30_le : ∀ q : Fin 28, u30 (sigOfState q) ≤ 6 := by decide

private lemma compCount_two_dombiForbidden0_le (m : ℕ) :
    compCount 2 dombiForbidden0 m ≤ 2 := by
  have h := sigOfState_u20_le
    (dombiAutE.eval (((Nat.digits 2 m).map (Fin.ofNat 2)).reverse))
  rw [← sigOfNat_ofDigits_digits_reverse] at h
  simpa [sigOfNat, u20, mkDombiSig, dombiU_ofNat] using h

private lemma compCount_three_dombiForbidden0_le (m : ℕ) :
    compCount 3 dombiForbidden0 m ≤ 6 := by
  have h := sigOfState_u30_le
    (dombiAutE.eval (((Nat.digits 2 m).map (Fin.ofNat 2)).reverse))
  rw [← sigOfNat_ofDigits_digits_reverse] at h
  simpa [sigOfNat, u30, mkDombiSig, dombiU_ofNat] using h

/-- Global upper bound `g(n) = r(2, F, n) ≤ 2` for all `n : ℕ`. -/
theorem compCount_two_dombiForbidden_le (n : ℕ) :
    compCount 2 dombiForbidden n ≤ 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [compCount_two_dombiForbidden_even]
    split_ifs
    · omega
    · exact compCount_two_dombiForbidden0_le (k - 1)
  · rw [compCount_two_dombiForbidden_odd]
    omega

/-- Global upper bound `h(n) = r(3, F, n) ≤ 6` for all `n : ℕ`. -/
theorem compCount_three_dombiForbidden_le (n : ℕ) :
    compCount 3 dombiForbidden n ≤ 6 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [compCount_three_dombiForbidden_even]
    omega
  · rw [compCount_three_dombiForbidden_odd]
    split_ifs
    · omega
    · exact compCount_three_dombiForbidden0_le (k - 1)

/-- Sharpness witness for `compCount_two_dombiForbidden_le`: `g(10) = 2` (from `3 + 7` and
`7 + 3`). -/
theorem compCount_two_dombiForbidden_ten : compCount 2 dombiForbidden 10 = 2 := by
  have h10 : compCount 2 dombiForbidden 10 = compCount 2 dombiForbidden0 4 := by
    simpa using compCount_two_dombiForbidden_even 5
  have h4 : (4 : ℕ) = Nat.ofDigits 2 (([1, 0, 0] : List (Fin 2)).map Fin.val).reverse := by
    decide
  have hev : dombiAutE.eval [1, 0, 0] = 4 := by
    rw [show ([1, 0, 0] : List (Fin 2)) = (([] ++ [1]) ++ [0]) ++ [0] from rfl,
      DFAO.eval_append_singleton, DFAO.eval_append_singleton, DFAO.eval_append_singleton,
      DFAO.eval_nil, dombiAutE_start]
    decide
  have hsig := congrArg u20 (sigOfNat_ofDigits_eq_sigOfState [1, 0, 0])
  rw [← h4, hev] at hsig
  have hval : u20 (sigOfState 4) = 2 := by decide
  rw [h10]
  exact hsig.trans hval

/-- Sharpness witness for `compCount_three_dombiForbidden_le`: `h(25) = 6` (from the six
permutations of `3 + 7 + 15`). -/
theorem compCount_three_dombiForbidden_25 : compCount 3 dombiForbidden 25 = 6 := by
  have h25 : compCount 3 dombiForbidden 25 = compCount 3 dombiForbidden0 11 := by
    simpa using compCount_three_dombiForbidden_odd 12
  have h11 : (11 : ℕ) = Nat.ofDigits 2 (([1, 0, 1, 1] : List (Fin 2)).map Fin.val).reverse := by
    decide
  have hev : dombiAutE.eval [1, 0, 1, 1] = 11 := by
    rw [show ([1, 0, 1, 1] : List (Fin 2)) = ((([] ++ [1]) ++ [0]) ++ [1]) ++ [1] from rfl,
      DFAO.eval_append_singleton, DFAO.eval_append_singleton, DFAO.eval_append_singleton,
      DFAO.eval_append_singleton, DFAO.eval_nil, dombiAutE_start]
    decide
  have hsig := congrArg u30 (sigOfNat_ofDigits_eq_sigOfState [1, 0, 1, 1])
  rw [← h11, hev] at hsig
  have hval : u30 (sigOfState 11) = 6 := by decide
  rw [h25]
  exact hsig.trans hval

end AutomatonAndBounds

end Papers.arxiv_2212_12473

end
