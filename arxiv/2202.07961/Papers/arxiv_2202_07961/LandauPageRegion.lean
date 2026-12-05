module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.LandauPage

import Mathlib.Data.Nat.PrimeFin
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Landau–Page Zero-Free Region for Dirichlet `L`-Functions (`arXiv:2202.07961`)

This module proves the classical Landau–Page zero-free region (`exists_landau_page_zero_free`)
for all Dirichlet characters modulo `N` up to height `T ≥ 2`: there exists an absolute constant
`0 < c₀ ≤ 1 / 8` such that in the region `Re ρ ≥ 1 - c₀ / (log N + log T)`, `|Im ρ| ≤ T`,
there is at most one zero among all Dirichlet `L`-functions modulo `N`, which if it exists is
real, simple, and belongs to a unique nonprincipal quadratic character.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real ArithmeticFunction
open scoped BigOperators ComplexConjugate ComplexOrder

namespace Papers.arxiv_2202_07961

/-! ### 0. Primitive-character `StandardLData` wrapper and `L`-series comparison -/

/-- The `StandardLData` associated to the primitive character inducing
`χ : DirichletCharacter ℂ N`. -/
noncomputable def dirichletPrimLData {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    StandardLData :=
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  dirichletStandardLData χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

/-- The conductor of `dirichletPrimLData χ` equals `χ.conductor`. -/
lemma dirichletPrimLData_conductor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ((dirichletPrimLData χ).data.conductor : ℕ) = χ.conductor := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact dirichletStandardLData_conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

/-- The degree of `dirichletPrimLData χ` equals `1`. -/
lemma dirichletPrimLData_degree {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (dirichletPrimLData χ).data.degree = 1 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact dirichletStandardLData_degree χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

/-- The pole order at `1` of `dirichletPrimLData χ` is `1` when `χ = 1` and `0` otherwise. -/
lemma dirichletPrimLData_poleOrderAtOne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (dirichletPrimLData χ).poleOrderAtOne =
      @ite ℕ (χ = 1) (Classical.propDecidable _) 1 0 := by
  classical
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  by_cases h1 : χ = 1
  · subst h1
    simp [dirichletPrimLData,
      dirichletStandardLData_poleOrderAtOne_one _ _ DirichletCharacter.primitiveCharacter_one]
  · have hpne : χ.primitiveCharacter ≠ 1 := fun hp1 => h1 (by
      have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
      rw [hp1, map_one] at hch; exact hch.symm)
    simp only [h1, ↓reduceIte, dirichletPrimLData]
    exact dirichletStandardLData_poleOrderAtOne_ne_one _ _ hpne

/-- The von Mangoldt coefficients of `dirichletPrimLData χ` are `χ.primitiveCharacter n * Λ n`. -/
lemma dirichletPrimLData_vonMangoldtCoeff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (n : ℕ) : (dirichletPrimLData χ).vonMangoldtCoeff n = χ.primitiveCharacter n * (Λ n : ℂ) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact dirichletStandardLData_vonMangoldtCoeff χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive n

/-- Zeros of `(dirichletPrimLData χ).data.entireCompletion` in `Re s > 0`, `s ≠ 1` coincide with
zeros of `χ.primitiveCharacter.LFunction`. -/
lemma dirichletPrimLData_entireCompletion_eq_zero_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (dirichletPrimLData χ).data.entireCompletion s = 0 ↔
      let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      χ.primitiveCharacter.LFunction s = 0 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact dirichletStandardLData_entireCompletion_eq_zero_iff χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive hs hs1

/-- Domination criterion for `LSeriesSummable`: if `‖f n‖ ≤ ‖g n‖` for all `n` and `g` is
`LSeriesSummable` at `s`, then so is `f`. -/
lemma lSeriesSummable_of_norm_le {f g : ℕ → ℂ} {s : ℂ} (hfg : ∀ n, ‖f n‖ ≤ ‖g n‖)
    (hg : LSeriesSummable g s) : LSeriesSummable f s := by
  refine Summable.of_norm_bounded hg.norm fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
    exact div_le_div_of_nonneg_right (hfg n) (norm_nonneg _)

/-! ### 1. Comparing `-L'/L(s, χ)` with `-L'/L(s, χ*)` on `Re s > 1` -/

/-- On `Re s > 1`, the difference between the logarithmic derivative Dirichlet series of `χ`
modulo `N` and that of its primitive character `χ*` has norm at most `log N`. -/
private lemma norm_LSeries_vonMangoldt_sub_primitive_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => (Λ n : ℂ) * χ n) s -
        negLogDerivL (dirichletPrimLData χ).data s‖ ≤
      Real.log (N : ℝ) := by
  classical
  set Lχ := dirichletPrimLData χ
  rw [Lχ.negLogDerivL_eq_LSeries s hs]
  have hsum_χ : LSeriesSummable (fun n => (Λ n : ℂ) * χ n) s := by
    refine lSeriesSummable_of_norm_le (g := fun n => (Λ n : ℂ)) (fun n => ?_)
      (LSeriesSummable_vonMangoldt hs)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ n)
  have hsum_prim : LSeriesSummable Lχ.vonMangoldtCoeff s := by
    refine lSeriesSummable_of_norm_le (g := fun n => (Λ n : ℂ)) (fun n => ?_)
      (LSeriesSummable_vonMangoldt hs)
    have h1 := Lχ.norm_vonMangoldtCoeff_le n
    have hdeg : (Lχ.data.degree : ℝ) = 1 := by simp [Lχ, dirichletPrimLData_degree]
    rw [hdeg, one_mul] at h1
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg] using h1
  have hdiff_eq : LSeries (fun n => (Λ n : ℂ) * χ n) s - LSeries Lχ.vonMangoldtCoeff s =
      ∑' n : ℕ, LSeries.term (fun m => (Λ m : ℂ) * χ m - Lχ.vonMangoldtCoeff m) s n := by
    rw [LSeries, LSeries, ← hsum_χ.tsum_sub hsum_prim]
    congr 1; funext n
    by_cases hn : n = 0 <;> simp [LSeries.term, hn, sub_div]
  rw [hdiff_eq]
  -- Bound each term by `if (∃ p ∈ N.primeFactors, ∃ k ≥ 1, n = p ^ k) then Λ n * n^(-Re s) else 0`.
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun m => (Λ m : ℂ) * χ m - Lχ.vonMangoldtCoeff m) s n‖ ≤
        if ¬ Nat.Coprime n N then Λ n * (n : ℝ) ^ (-s.re) else 0 := by
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · by_cases hcop : Nat.Coprime n N
      · simp only [LSeries.term, hn, ↓reduceIte]
        have heq : (χ n : ℂ) = χ.primitiveCharacter n := by
          have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
          have h1 := congrFun (congrArg DFunLike.coe hch) ((n : ℤ) : ZMod N)
          have hcopZ : IsCoprime (n : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
          have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.conductor_dvd_level
            (χ := χ.primitiveCharacter) hcopZ
          simpa only [Int.cast_natCast] using h1.symm.trans h2
        have hv : Lχ.vonMangoldtCoeff n = (Λ n : ℂ) * χ.primitiveCharacter n := by
          rw [dirichletPrimLData_vonMangoldtCoeff, mul_comm]
        rw [hv, ← heq, sub_self, zero_div, norm_zero]
        split_ifs
        exact le_rfl
      · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte, LSeries.term, hn]
        have hχ0 : χ n = 0 :=
          χ.map_nonunit (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
        have hv : Lχ.vonMangoldtCoeff n = (Λ n : ℂ) * χ.primitiveCharacter n := by
          rw [dirichletPrimLData_vonMangoldtCoeff, mul_comm]
        rw [hv, hχ0, mul_zero, zero_sub, norm_div, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), div_eq_mul_inv,
          ← Real.rpow_neg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right vonMangoldt_nonneg
            (DirichletCharacter.norm_le_one χ.primitiveCharacter n))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsum_maj : Summable fun n : ℕ =>
      if ¬ Nat.Coprime n N then Λ n * (n : ℝ) ^ (-s.re) else 0 := by
    refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_)
      (LSeriesSummable_vonMangoldt (s := (s.re : ℂ)) (by simpa using hs)).norm
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      split_ifs <;> first | exact le_rfl | positivity
  have hsum_diff : Summable fun n : ℕ =>
      ‖LSeries.term (fun m => (Λ m : ℂ) * χ m - Lχ.vonMangoldtCoeff m) s n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_maj
  -- Compare `∑' n, if ¬Coprime n N then Λ n * n^(-s.re) else 0` with `∑ p ∈ N.primeFactors, log p`.
  have hmaj_le : (∑' n : ℕ, if ¬ Nat.Coprime n N then Λ n * (n : ℝ) ^ (-s.re) else 0) ≤
      ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
    have hsplit_p : ∀ p ∈ N.primeFactors,
        Summable (fun k : ℕ => if k =
          0 then (0 : ℝ) else Real.log (p : ℝ) * ((p : ℝ) ^ k) ^ (-s.re)) ∧
        (∑' k : ℕ, if k = 0 then (0 : ℝ) else Real.log (p : ℝ) * ((p : ℝ) ^ k) ^ (-s.re)) ≤
          Real.log (p : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      set r : ℝ := (p : ℝ) ^ (-s.re)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
      have hr_le : r ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ (p : ℝ) ^ s.re := by
          calc (2 : ℝ) ≤ (p : ℝ) := hp2
            _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
        rw [show r = ((p : ℝ) ^ s.re)⁻¹ from Real.rpow_neg (by linarith) s.re]
        calc ((p : ℝ) ^ s.re)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          _ = 1 / 2 := by norm_num
      have hterm_eq : ∀ k : ℕ, (if k =
        0 then (0 : ℝ) else Real.log (p : ℝ) * ((p : ℝ) ^ k) ^ (-s.re)) =
          if k = 0 then 0 else Real.log (p : ℝ) * r ^ k := by
        intro k; split_ifs with hk
        · rfl
        · congr 1
          rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by linarith), mul_comm,
            Real.rpow_mul (by linarith), Real.rpow_natCast]
      simp_rw [hterm_eq]
      have hgeom : Summable (fun k : ℕ => Real.log (p : ℝ) * r ^ k) :=
        (summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left _
      have hsum_k : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else Real.log (p : ℝ) * r ^ k) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun k => by
            split_ifs
            · exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
            · exact le_rfl)
          hgeom
      refine ⟨hsum_k, ?_⟩
      have htsum_eq : (∑' k : ℕ, if k = 0 then (0 : ℝ) else Real.log (p : ℝ) * r ^ k) =
          Real.log (p : ℝ) * (r / (1 - r)) := by
        rw [hsum_k.tsum_eq_zero_add]
        simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, pow_succ', ← mul_assoc,
          tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith)]
        ring
      rw [htsum_eq]
      have hfrac : r / (1 - r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      exact mul_le_of_le_one_right (Real.log_nonneg (by linarith)) hfrac
    -- Bound every finite partial sum of `if ¬Coprime n N then Λ n * n^(-s.re) else 0`.
    refine hsum_maj.tsum_le_of_sum_le fun F => ?_
    have hF_le : ∀ n ∈ F, (if ¬ Nat.Coprime n N then Λ n * (n : ℝ) ^ (-s.re) else 0) ≤
        ∑ p ∈ N.primeFactors,
          if ∃ k ≥ 1, n = p ^ k then Real.log (p : ℝ) * (n : ℝ) ^ (-s.re) else 0 := by
      intro n _
      by_cases hcond : ¬ Nat.Coprime n N
      · simp only [eq_true hcond, ↓reduceIte]
        by_cases hpp : IsPrimePow n
        · obtain ⟨p, k, hp_prime, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
          have hp_dvd : p ∣ N := by
            by_contra hndvd
            exact hcond ((hp_prime.coprime_iff_not_dvd.mpr hndvd).pow_left k)
          have hp_mem : p ∈ N.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, NeZero.ne N⟩
          rw [vonMangoldt_apply_pow hk_pos.ne', vonMangoldt_apply_prime hp_prime]
          have hsingle := Finset.single_le_sum (f := fun q =>
              if ∃ m ≥ 1, p ^ k = q ^ m then Real.log (q : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (-s.re) else 0)
            (fun q hq => by
              split_ifs
              · exact mul_nonneg
                  (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))
                  (by positivity)
              · exact le_rfl) hp_mem
          have hex : ∃ m ≥ 1, p ^ k = p ^ m := ⟨k, hk_pos, rfl⟩
          simpa [hex] using hsingle
        · rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
          exact Finset.sum_nonneg fun q hq => by
            split_ifs
            · exact mul_nonneg
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))
                (by positivity)
            · exact le_rfl
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun q hq => by
          split_ifs
          · exact mul_nonneg
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))
              (by positivity)
          · exact le_rfl
    calc ∑ n ∈ F, (if ¬ Nat.Coprime n N then Λ n * (n : ℝ) ^ (-s.re) else 0)
        ≤ ∑ n ∈ F, ∑ p ∈ N.primeFactors,
            if ∃ k ≥ 1, n = p ^ k then Real.log (p : ℝ) * (n : ℝ) ^ (-s.re) else 0 :=
          Finset.sum_le_sum hF_le
      _ = ∑ p ∈ N.primeFactors, ∑ n ∈ F,
            if ∃ k ≥ 1, n = p ^ k then Real.log (p : ℝ) * (n : ℝ) ^ (-s.re) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          let K_max := F.sup id + 1
          have hsub_img : F.filter (fun n => ∃ k ≥ 1, n = p ^ k) ⊆
              (Finset.Icc 1 K_max).image (fun k => p ^ k) := by
            intro n hn
            obtain ⟨hnF, k, hk1, rfl⟩ := Finset.mem_filter.mp hn
            refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, rfl⟩
            have hle1 : k ≤ p ^ k := Nat.le_of_lt (Nat.lt_pow_self hp_prime.one_lt)
            have hle2 : p ^ k ≤ F.sup id := Finset.le_sup (f := id) hnF
            omega
          calc ∑ n ∈ F, (if ∃ k ≥ 1, n = p ^ k then Real.log (p : ℝ) * (n : ℝ) ^ (-s.re) else 0)
              = ∑ n ∈ F.filter (fun n => ∃ k ≥ 1, n =
                p ^ k), Real.log (p : ℝ) * (n : ℝ) ^ (-s.re) :=
                (Finset.sum_filter _ _).symm
            _ ≤ ∑ n ∈ (Finset.Icc 1 K_max).image (fun k => p ^ k),
                  Real.log (p : ℝ) * (n : ℝ) ^ (-s.re) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
                  mul_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)
            _ = ∑ k ∈ Finset.Icc 1 K_max, Real.log (p : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (-s.re) := by
                rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp_prime.two_le h)]
            _ = ∑ k ∈ Finset.Icc 1 K_max,
                  if k = 0 then (0 : ℝ) else Real.log (p : ℝ) * ((p : ℝ) ^ k) ^ (-s.re) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                simp [hk0]
            _ ≤ ∑' k : ℕ, if k = 0 then (0 : ℝ) else Real.log (p : ℝ) * ((p : ℝ) ^ k) ^ (-s.re) :=
                (hsplit_p p hp).1.sum_le_tsum _ (fun _ _ => by
                  split_ifs
                  · exact le_rfl
                  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
                      (by positivity))
            _ ≤ Real.log (p : ℝ) := (hsplit_p p hp).2
  have hprod_le_logN : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
    have hpos : ∀ p ∈ N.primeFactors, (0 : ℝ) < (p : ℝ) := fun p hp =>
      Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    rw [← Real.log_prod (fun p hp => (hpos p hp).ne'), ← Nat.cast_prod]
    have hdvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
    have hprod_pos : 0 < ∏ p ∈ N.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hdvd))
  calc ‖∑' n : ℕ, LSeries.term (fun m => (Λ m : ℂ) * χ m - Lχ.vonMangoldtCoeff m) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun m => (Λ m : ℂ) * χ m - Lχ.vonMangoldtCoeff m) s n‖ :=
        norm_tsum_le_tsum_norm hsum_diff
    _ ≤ ∑' n : ℕ, if ¬ Nat.Coprime n N then Λ n * (n : ℝ) ^ (-s.re) else 0 :=
        Summable.tsum_le_tsum hterm_le hsum_diff hsum_maj
    _ ≤ Real.log (N : ℝ) := hmaj_le.trans hprod_le_logN

/-! ### 2. Nonnegativity inequalities for Dirichlet `L`-series on `Re s > 1` -/

/-- `3-4-1` nonnegativity for any Dirichlet character `χ` mod `N` at `σ > 1`, `t : ℝ`. -/
private lemma three_four_one_LSeries_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun n => (Λ n : ℂ) * (1 : DirichletCharacter ℂ N) n) (σ : ℂ)).re +
      4 * (LSeries (fun n => (Λ n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)).re +
      (LSeries (fun n => (Λ n : ℂ) * (χ ^ 2) n) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have hsum : ∀ (ψ : DirichletCharacter ℂ N) (y : ℝ),
      HasSum (fun n => (LSeries.term (fun m => (Λ m : ℂ) * ψ m) ((σ : ℂ) + (y : ℂ) * I) n).re)
        (LSeries (fun m => (Λ m : ℂ) * ψ m) ((σ : ℂ) + (y : ℂ) * I)).re := by
    intro ψ y
    have hs : LSeriesSummable (fun m => (Λ m : ℂ) * ψ m) ((σ : ℂ) + (y : ℂ) * I) := by
      refine lSeriesSummable_of_norm_le (g := fun m => (Λ m : ℂ)) (fun m => ?_)
        (LSeriesSummable_vonMangoldt (by
          rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
          exact hσ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one ψ m)
    exact Complex.reCLM.hasSum hs.hasSum
  have h0 := hsum 1 0
  simp only [ofReal_zero, zero_mul, add_zero] at h0
  have h1 := hsum χ t
  have h2 := hsum (χ ^ 2) (2 * t)
  have hcomb := ((h0.mul_left 3).add (h1.mul_left 4)).add h2
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set z : ℂ := χ n * Complex.exp (-(t * Real.log (n : ℝ) : ℝ) * I)
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact DirichletCharacter.norm_le_one χ n
    have hz_sq : z ^ 2 = (χ ^ 2) n * Complex.exp (-((2 * t) * Real.log (n : ℝ) : ℝ) * I) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hχ2 : (χ ^ 2) n = (χ n) ^ 2 := by rw [sq, MulChar.mul_apply, sq]
      rw [hχ2]; congr 2; push_cast; ring
    have hpow_re : ∀ y : ℝ, ((n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I))⁻¹ =
        ((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (-(y * Real.log (n : ℝ) : ℝ) * I) := by
      intro y
      rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log hn_pos.le,
        show (Real.log (n : ℝ) : ℂ) * -((σ : ℂ) + (y : ℂ) * I) =
          ((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + (-(y * Real.log (n : ℝ) : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hn_pos, mul_comm (-σ)]
    have ht0 : (LSeries.term (fun m => (Λ m : ℂ) * (1 : DirichletCharacter ℂ N) m) (σ : ℂ) n).re ≤
        Λ n * (n : ℝ) ^ (-σ) := by
      by_cases hcop : Nat.Coprime n N
      · have h1u : (1 : DirichletCharacter ℂ N) n = 1 :=
          MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop)
        simp only [LSeries.term, hn, ↓reduceIte, h1u, mul_one, div_eq_mul_inv]
        have hp0 := hpow_re 0
        simp only [ofReal_zero, zero_mul, add_zero, neg_zero, Complex.exp_zero, mul_one] at hp0
        rw [hp0, ← Complex.ofReal_mul, Complex.ofReal_re]
      · have h10 : (1 : DirichletCharacter ℂ N) n = 0 :=
          (1 : DirichletCharacter ℂ N).map_nonunit
            (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
        simp only [LSeries.term, hn, ↓reduceIte, h10, mul_zero, zero_div, Complex.zero_re]
        positivity
    by_cases hcop : Nat.Coprime n N
    · have h1u : (1 : DirichletCharacter ℂ N) n = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop)
      have heq0 :
          (LSeries.term (fun m => (Λ m : ℂ) * (1 : DirichletCharacter ℂ N) m) (σ : ℂ) n).re =
          Λ n * (n : ℝ) ^ (-σ) := by
        simp only [LSeries.term, hn, ↓reduceIte, h1u, mul_one, div_eq_mul_inv]
        have hp0 := hpow_re 0
        simp only [ofReal_zero, zero_mul, add_zero, neg_zero, Complex.exp_zero, mul_one] at hp0
        rw [hp0, ← Complex.ofReal_mul, Complex.ofReal_re]
      have heq1 : (LSeries.term (fun m => (Λ m : ℂ) * χ m) ((σ : ℂ) + (t : ℂ) * I) n).re =
          Λ n * (n : ℝ) ^ (-σ) * z.re := by
        simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, hpow_re t]
        have : (Λ n : ℂ) * χ n *
              (((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (-(t * Real.log (n : ℝ) : ℝ) * I)) =
            ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * z := by dsimp only [z]; push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      have heq2 : (LSeries.term (fun m => (Λ m : ℂ) * (χ ^ 2) m)
            ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re =
          Λ n * (n : ℝ) ^ (-σ) * (z ^ 2).re := by
        simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, hpow_re (2 * t)]
        have : (Λ n : ℂ) * (χ ^ 2) n *
              (((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (-((2 * t) * Real.log (n : ℝ) : ℝ) * I)) =
            ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * (z ^ 2) := by rw [hz_sq]; push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      rw [heq0, heq1, heq2]
      have hfac : 3 * (Λ n * (n : ℝ) ^ (-σ)) + 4 * (Λ n * (n : ℝ) ^ (-σ) * z.re) +
          Λ n * (n : ℝ) ^ (-σ) * (z ^ 2).re =
          (Λ n * (n : ℝ) ^ (-σ)) * (3 + 4 * z.re + (z ^ 2).re) := by ring
      rw [hfac]
      refine mul_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity)) ?_
      have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        nlinarith
      have hre_sq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
      rw [hre_sq]; nlinarith
    · have h0_1 : (1 : DirichletCharacter ℂ N) n = 0 :=
        (1 : DirichletCharacter ℂ N).map_nonunit
          (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
      have h0_χ : χ n = 0 :=
        χ.map_nonunit (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
      have h0_χ2 : (χ ^ 2) n = 0 :=
        (χ ^ 2).map_nonunit (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
      simp [LSeries.term, hn, h0_1, h0_χ, h0_χ2]

/-- `1 + χ` nonnegativity at real `σ > 1` for any quadratic character `χ` mod `N`. -/
private lemma one_add_char_LSeries_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries (fun n => (Λ n : ℂ) * (1 : DirichletCharacter ℂ N) n) (σ : ℂ)).re +
      (LSeries (fun n => (Λ n : ℂ) * χ n) (σ : ℂ)).re := by
  have hsum : ∀ ψ : DirichletCharacter ℂ N,
      HasSum (fun n => (LSeries.term (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ) n).re)
        (LSeries (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ)).re := by
    intro ψ
    have hs : LSeriesSummable (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ) := by
      refine lSeriesSummable_of_norm_le (g := fun m => (Λ m : ℂ)) (fun m => ?_)
        (LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; exact hσ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one ψ m)
    exact Complex.reCLM.hasSum hs.hasSum
  have hcomb := (hsum 1).add (hsum χ)
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    by_cases hcop : Nat.Coprime n N
    · have h1u : (1 : DirichletCharacter ℂ N) n = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop)
      have hpow : ((n : ℂ) ^ (σ : ℂ))⁻¹ = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.cpow_neg, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le]
      simp only [LSeries.term, hn, ↓reduceIte, h1u, mul_one, div_eq_mul_inv, hpow]
      have h1 : ((Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)).re = Λ n * (n : ℝ) ^ (-σ) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have h2 : ((Λ n : ℂ) * χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)).re =
          Λ n * (n : ℝ) ^ (-σ) * (χ n).re := by
        have : (Λ n : ℂ) * χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
            ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * χ n := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      rw [h1, h2, show Λ n * (n : ℝ) ^ (-σ) + Λ n * (n : ℝ) ^ (-σ) * (χ n).re =
        (Λ n * (n : ℝ) ^ (-σ)) * (1 + (χ n).re) by ring]
      refine mul_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity)) ?_
      have hre : |(χ n).re| ≤ 1 :=
        (Complex.abs_re_le_norm (χ n)).trans (DirichletCharacter.norm_le_one χ n)
      linarith [neg_abs_le (χ n).re]
    · have h0_1 : (1 : DirichletCharacter ℂ N) n = 0 :=
        (1 : DirichletCharacter ℂ N).map_nonunit
          (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
      have h0_χ : χ n = 0 :=
        χ.map_nonunit (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
      simp [LSeries.term, hn, h0_1, h0_χ]

/-- `(1 + χ₁)(1 + χ₂)` nonnegativity at real `σ > 1` for two quadratic characters `χ₁, χ₂`
mod `N`. -/
private lemma quadratic_pair_LSeries_nonneg {N : ℕ}
    {χ₁ χ₂ : DirichletCharacter ℂ N} (h₁ : χ₁.IsQuadratic) (h₂ : χ₂.IsQuadratic)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries (fun n => (Λ n : ℂ) * (1 : DirichletCharacter ℂ N) n) (σ : ℂ)).re +
      (LSeries (fun n => (Λ n : ℂ) * χ₁ n) (σ : ℂ)).re +
      (LSeries (fun n => (Λ n : ℂ) * χ₂ n) (σ : ℂ)).re +
      (LSeries (fun n => (Λ n : ℂ) * (χ₁ * χ₂) n) (σ : ℂ)).re := by
  have hsum : ∀ ψ : DirichletCharacter ℂ N,
      HasSum (fun n => (LSeries.term (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ) n).re)
        (LSeries (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ)).re := by
    intro ψ
    have hs : LSeriesSummable (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ) := by
      refine lSeriesSummable_of_norm_le (g := fun m => (Λ m : ℂ)) (fun m => ?_)
        (LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; exact hσ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one ψ m)
    exact Complex.reCLM.hasSum hs.hasSum
  have hcomb := (((hsum 1).add (hsum χ₁)).add (hsum χ₂)).add (hsum (χ₁ * χ₂))
  rw [← hcomb.tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    by_cases hcop : Nat.Coprime n N
    · have h1u : (1 : DirichletCharacter ℂ N) n = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop)
      have hpow : ((n : ℂ) ^ (σ : ℂ))⁻¹ = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.cpow_neg, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le]
      have him_zero : ∀ {ψ : DirichletCharacter ℂ N}, ψ.IsQuadratic → (ψ n).im = 0 := by
        intro ψ hψ
        have hsq : ψ n ^ 2 = 1 := by
          have h1 := congrFun (congrArg DFunLike.coe (MulChar.isQuadratic_iff_sq_eq_one.mp hψ))
            (n : ZMod N)
          rw [sq, ← MulChar.mul_apply, ← sq, h1]
          exact h1u
        rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
      have hprod_re : ((χ₁ * χ₂) n).re = (χ₁ n).re * (χ₂ n).re := by
        rw [MulChar.mul_apply, Complex.mul_re, him_zero h₁, him_zero h₂, mul_zero, sub_zero]
      have hterm_re : ∀ ψ : DirichletCharacter ℂ N,
          (LSeries.term (fun m => (Λ m : ℂ) * ψ m) (σ : ℂ) n).re =
            Λ n * (n : ℝ) ^ (-σ) * (ψ n).re := by
        intro ψ
        simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, hpow]
        have : (Λ n : ℂ) * ψ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
            ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * ψ n := by push_cast; ring
        rw [this, Complex.re_ofReal_mul]
      rw [hterm_re 1, hterm_re χ₁, hterm_re χ₂, hterm_re (χ₁ * χ₂), h1u, Complex.one_re, mul_one,
        hprod_re]
      have hfac : Λ n * (n : ℝ) ^ (-σ) + Λ n * (n : ℝ) ^ (-σ) * (χ₁ n).re +
          Λ n * (n : ℝ) ^ (-σ) * (χ₂ n).re + Λ n * (n : ℝ) ^ (-σ) * ((χ₁ n).re * (χ₂ n).re) =
          (Λ n * (n : ℝ) ^ (-σ)) * ((1 + (χ₁ n).re) * (1 + (χ₂ n).re)) := by ring
      rw [hfac]
      have hre1 : |(χ₁ n).re| ≤ 1 :=
        (Complex.abs_re_le_norm (χ₁ n)).trans (DirichletCharacter.norm_le_one χ₁ n)
      have hre2 : |(χ₂ n).re| ≤ 1 :=
        (Complex.abs_re_le_norm (χ₂ n)).trans (DirichletCharacter.norm_le_one χ₂ n)
      exact mul_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity))
        (mul_nonneg (by linarith [neg_abs_le (χ₁ n).re]) (by linarith [neg_abs_le (χ₂ n).re]))
    · have h0 : ∀ ψ : DirichletCharacter ℂ N, ψ n = 0 := fun ψ =>
        ψ.map_nonunit (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))
      simp [LSeries.term, hn, h0 1, h0 χ₁, h0 χ₂, h0 (χ₁ * χ₂)]

/-! ### 3. Landau–Page Zero-Free Region -/

/-- Positivity of `Real.log (N : ℝ) + Real.log T` for `N ≠ 0` and `2 ≤ T`. -/
private lemma log_N_add_log_T_pos {N : ℕ} [NeZero N] {T : ℝ} (hT : 2 ≤ T) :
    0 < Real.log (N : ℝ) + Real.log T := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hlogT_ge : (1 / 2 : ℝ) ≤ Real.log T := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT, Real.log_two_gt_d9]
  linarith

/-- For a quadratic character `χ mod N`, any zero `ρ` with `1 - ρ.re ≤ η / 20` and `|Im ρ| < 4 η`
must be real (`ρ.im = 0`). -/
private lemma landau_page_zero_im_eq_zero {N : ℕ} [NeZero N] {T C_H M η : ℝ}
    (hT : 2 ≤ T) (hCH_pos : 0 < C_H) (hM : M = 24 * (C_H + 1)) (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / 8)
    (hMℒ_le : M * (Real.log (N : ℝ) + Real.log T) ≤ 1 / (40 * η))
    (hL_bound : ∀ (χ : DirichletCharacter ℂ N) {σ : ℝ}, 1 < σ → σ ≤ 2 →
      ∀ (t : ℝ), |t| ≤ 2 * T → ∀ (S : Finset ℂ),
        (LSeries (fun n => (Λ n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)).re ≤
          ((dirichletPrimLData χ).poleOrderAtOne : ℝ) * (((σ : ℂ) + (t : ℂ) * I - 1)⁻¹).re -
            ∑ ρ ∈ S, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re +
            3 * (C_H + 1) * (Real.log (N : ℝ) + Real.log T))
    {χ : DirichletCharacter ℂ N} (hquad : χ.IsQuadratic) {ρ : ℂ}
    (hρ0 : (dirichletPrimLData χ).data.entireCompletion ρ = 0)
    (hβ_close : 1 - ρ.re ≤ η / 20) (ht_lt : |ρ.im| < 4 * η) : ρ.im = 0 := by
  classical
  set ℒ : ℝ := Real.log (N : ℝ) + Real.log T
  have hℒ_pos : 0 < ℒ := log_N_add_log_T_pos hT
  have hstrip := (dirichletPrimLData χ).re_mem_Ioo_of_zero hρ0
  have hord_pos : 1 ≤ (dirichletPrimLData χ).zeroOrder ρ :=
    Nat.pos_of_ne_zero (((dirichletPrimLData χ).zeroOrder_ne_zero_iff ρ).mpr hρ0)
  set t : ℝ := ρ.im
  by_contra ht_ne
  have hσ1 : 1 < 1 + 8 * η := by linarith
  have hσ2 : 1 + 8 * η ≤ 2 := by linarith
  have hconj_zero : (dirichletPrimLData χ).data.entireCompletion (conj ρ) = 0 := by
    have hprim_q : χ.primitiveCharacter.IsQuadratic := hquad.primitiveCharacter
    have hstrip_c : 0 < (conj ρ).re ∧ (conj ρ).re < 1 := by simpa using hstrip
    have hc_ne1 : conj ρ ≠ 1 := fun h => by rw [h] at hstrip_c; norm_num at hstrip_c
    have hρ_ne1 : ρ ≠ 1 := fun h => by rw [h] at hstrip; norm_num at hstrip
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    rw [dirichletPrimLData_entireCompletion_eq_zero_iff χ hstrip_c.1 hc_ne1,
      DirichletCharacter.LFunction_conj_eq_zero_iff_of_isQuadratic hprim_q]
    exact (dirichletPrimLData_entireCompletion_eq_zero_iff χ hstrip.1 hρ_ne1).mp hρ0
  have hρ_ne_conj : ρ ≠ conj ρ := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    exact ht_ne (by dsimp only [t]; linarith)
  have hord_c : 1 ≤ (dirichletPrimLData χ).zeroOrder (conj ρ) :=
    Nat.pos_of_ne_zero (((dirichletPrimLData χ).zeroOrder_ne_zero_iff (conj ρ)).mpr hconj_zero)
  have hterm_ge : ∀ w ∈ ({ρ, conj ρ} : Finset ℂ),
      8 / (81 * η) ≤ ((dirichletPrimLData χ).zeroOrder w : ℝ) *
        (((1 + 8 * η : ℝ) : ℂ) - w)⁻¹.re := by
    intro w hw
    have hw_cases : w = ρ ∨ w = conj ρ := by simpa using hw
    have hw_re : w.re = ρ.re := by rcases hw_cases with rfl | rfl <;> simp
    have hw_im2 : w.im ^ 2 = t ^ 2 := by rcases hw_cases with rfl | rfl <;> simp [t]
    have hw_ord : (1 : ℝ) ≤ ((dirichletPrimLData χ).zeroOrder w : ℝ) := by
      rcases hw_cases with rfl | rfl <;> exact_mod_cast ‹_›
    have hinv_re : (((1 + 8 * η : ℝ) : ℂ) - w)⁻¹.re =
        (1 + 8 * η - ρ.re) / ((1 + 8 * η - ρ.re) ^ 2 + t ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_apply]
      have h1 : (((1 + 8 * η : ℝ) : ℂ) - w).re = 1 + 8 * η - ρ.re := by simp [hw_re]
      have h2 : (((1 + 8 * η : ℝ) : ℂ) - w).im = -w.im := by simp
      rw [h1, h2]
      congr 1
      nlinarith [hw_im2]
    rw [hinv_re]
    have hnum_ge : 8 * η ≤ 1 + 8 * η - ρ.re := by linarith [hstrip.2]
    have hden_le : (1 + 8 * η - ρ.re) ^ 2 + t ^ 2 ≤ 81 * η ^ 2 := by
      have h1 : 1 + 8 * η - ρ.re ≤ (161 / 20 : ℝ) * η := by linarith
      have ht2 : t ^ 2 ≤ 16 * η ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg t) ht_lt.le 2
        rw [sq_abs] at h; linarith
      nlinarith
    have hden_pos : 0 < (1 + 8 * η - ρ.re) ^ 2 + t ^ 2 := by positivity
    have hquot_ge : 8 / (81 * η) ≤ (1 + 8 * η - ρ.re) / ((1 + 8 * η - ρ.re) ^ 2 + t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    calc 8 / (81 * η) = 1 * (8 / (81 * η)) := (one_mul _).symm
      _ ≤ ((dirichletPrimLData χ).zeroOrder w : ℝ) *
            ((1 + 8 * η - ρ.re) / ((1 + 8 * η - ρ.re) ^ 2 + t ^ 2)) :=
        mul_le_mul hw_ord hquot_ge (by positivity) (by positivity)
  have hsum_pair : 16 / (81 * η) ≤ ∑ w ∈ ({ρ, conj ρ} : Finset ℂ),
      ((dirichletPrimLData χ).zeroOrder w : ℝ) * (((1 + 8 * η : ℝ) : ℂ) - w)⁻¹.re := by
    rw [Finset.sum_pair hρ_ne_conj]
    have hadd : 8 / (81 * η) + 8 / (81 * η) = 16 / (81 * η) := by ring
    linarith [hterm_ge ρ (by simp), hterm_ge (conj ρ) (by simp)]
  by_cases hχ1 : χ = 1
  · have hnn := one_add_char_LSeries_nonneg (1 : DirichletCharacter ℂ N) hσ1
    have hb := hL_bound 1 hσ1 hσ2 0 (by rw [abs_zero]; linarith) {ρ, conj ρ}
    simp only [ofReal_zero, zero_mul, add_zero, dirichletPrimLData_poleOrderAtOne, ↓reduceIte,
      Nat.cast_one, one_mul] at hb
    have hpole : (((1 + 8 * η : ℝ) : ℂ) - 1)⁻¹.re = (8 * η)⁻¹ := by
      have : ((1 + 8 * η : ℝ) : ℂ) - 1 = ((8 * η : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hpole] at hb
    subst hχ1
    have hneg : (8 * η)⁻¹ - 16 / (81 * η) + 3 * (C_H + 1) * ℒ < 0 := by
      have h1 : 3 * (C_H + 1) * ℒ ≤ 1 / (40 * η) := by
        have : 3 * (C_H + 1) * ℒ ≤ M * ℒ := by rw [hM]; nlinarith
        linarith
      have h2 : (8 * η)⁻¹ - 16 / (81 * η) + 1 / (40 * η) =
          (1 / 8 - 16 / 81 + 1 / 40) * η⁻¹ := by field_simp [hη_pos.ne']
      have h3 : (1 / 8 - 16 / 81 + 1 / 40 : ℝ) < 0 := by norm_num
      have hinv : 0 < η⁻¹ := inv_pos.mpr hη_pos
      nlinarith
    linarith
  · have hnn := one_add_char_LSeries_nonneg χ hσ1
    have hb0 := hL_bound 1 hσ1 hσ2 0 (by rw [abs_zero]; linarith) ∅
    simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_empty, sub_zero,
      dirichletPrimLData_poleOrderAtOne, ↓reduceIte, Nat.cast_one, one_mul] at hb0
    have hpole : (((1 + 8 * η : ℝ) : ℂ) - 1)⁻¹.re = (8 * η)⁻¹ := by
      have : ((1 + 8 * η : ℝ) : ℂ) - 1 = ((8 * η : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hpole] at hb0
    have hb1 := hL_bound χ hσ1 hσ2 0 (by rw [abs_zero]; linarith) {ρ, conj ρ}
    simp only [ofReal_zero, zero_mul, add_zero, dirichletPrimLData_poleOrderAtOne, hχ1,
      ↓reduceIte, Nat.cast_zero, zero_mul, zero_sub] at hb1
    have hneg : (8 * η)⁻¹ - 16 / (81 * η) + 6 * (C_H + 1) * ℒ < 0 := by
      have h1 : 6 * (C_H + 1) * ℒ ≤ 1 / (40 * η) := by
        have : 6 * (C_H + 1) * ℒ ≤ M * ℒ := by rw [hM]; nlinarith
        linarith
      have h2 : (8 * η)⁻¹ - 16 / (81 * η) + 1 / (40 * η) =
          (1 / 8 - 16 / 81 + 1 / 40) * η⁻¹ := by field_simp [hη_pos.ne']
      have h3 : (1 / 8 - 16 / 81 + 1 / 40 : ℝ) < 0 := by norm_num
      have hinv : 0 < η⁻¹ := inv_pos.mpr hη_pos
      nlinarith
    linarith

/-- Any zero `ρ` in the Landau–Page region `Re ρ ≥ 1 - c₀ / ℒ`, `|Im ρ| ≤ T` must be real,
simple, and belong to a nonprincipal quadratic character. -/
private lemma landau_page_zero_is_real_quad {N : ℕ} [NeZero N] {T C_H M η c₀ : ℝ}
    (hT : 2 ≤ T) (hCH_pos : 0 < C_H) (hM : M = 24 * (C_H + 1)) (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / 8)
    (hc₀_div_le : c₀ / (Real.log (N : ℝ) + Real.log T) ≤ η / 20)
    (hMℒ_le : M * (Real.log (N : ℝ) + Real.log T) ≤ 1 / (40 * η))
    (hL_bound : ∀ (χ : DirichletCharacter ℂ N) {σ : ℝ}, 1 < σ → σ ≤ 2 →
      ∀ (t : ℝ), |t| ≤ 2 * T → ∀ (S : Finset ℂ),
        (LSeries (fun n => (Λ n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)).re ≤
          ((dirichletPrimLData χ).poleOrderAtOne : ℝ) * (((σ : ℂ) + (t : ℂ) * I - 1)⁻¹).re -
            ∑ ρ ∈ S, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re +
            3 * (C_H + 1) * (Real.log (N : ℝ) + Real.log T))
    (χ : DirichletCharacter ℂ N) (ρ : ℂ)
    (hρ0 : (dirichletPrimLData χ).data.entireCompletion ρ = 0)
    (hρim : |ρ.im| ≤ T) (hρre : 1 - c₀ / (Real.log (N : ℝ) + Real.log T) ≤ ρ.re) :
    χ ≠ 1 ∧ χ.IsQuadratic ∧ ρ.im = 0 ∧ (dirichletPrimLData χ).zeroOrder ρ = 1 := by
  classical
  set ℒ : ℝ := Real.log (N : ℝ) + Real.log T
  have hℒ_pos : 0 < ℒ := log_N_add_log_T_pos hT
  have hstrip := (dirichletPrimLData χ).re_mem_Ioo_of_zero hρ0
  have hord_pos : 1 ≤ (dirichletPrimLData χ).zeroOrder ρ :=
    Nat.pos_of_ne_zero (((dirichletPrimLData χ).zeroOrder_ne_zero_iff ρ).mpr hρ0)
  have hβ_close : 1 - ρ.re ≤ η / 20 := by linarith
  set t : ℝ := ρ.im
  -- First rule out `χ = 1` with `t = 0`.
  have hnot_zeta_real : ¬ (χ = 1 ∧ t = 0) := by
    rintro ⟨rfl, ht0⟩
    have hρ_real : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [t, ht0]
    have hζ0 : riemannZeta (ρ.re : ℂ) = 0 := by
      let _ : NeZero (1 : DirichletCharacter ℂ N).conductor :=
        ⟨DirichletCharacter.conductor_ne_zero (1 : DirichletCharacter ℂ N)⟩
      have hL0 := (dirichletPrimLData_entireCompletion_eq_zero_iff (1 : DirichletCharacter ℂ N)
        hstrip.1 (by intro h; rw [h] at hstrip; norm_num at hstrip)).mp hρ0
      rw [hρ_real] at hL0
      have hL_eq : ((1 : DirichletCharacter ℂ N).primitiveCharacter).LFunction (ρ.re : ℂ) =
          riemannZeta (ρ.re : ℂ) := by
        have hprim1 : (1 : DirichletCharacter ℂ N).primitiveCharacter = 1 :=
          DirichletCharacter.primitiveCharacter_one
        have hc1 : (1 : DirichletCharacter ℂ N).conductor = 1 :=
          DirichletCharacter.conductor_one
        rw [hprim1]
        have htr : ∀ (q : ℕ) [NeZero q], q = 1 →
            (1 : DirichletCharacter ℂ q).LFunction (ρ.re : ℂ) = riemannZeta (ρ.re : ℂ) := by
          rintro q _ rfl; exact congrFun DirichletCharacter.LFunction_modOne_eq (ρ.re : ℂ)
        exact htr _ hc1
      exact hL_eq ▸ hL0
    have hlt := TauCeti.riemannZeta_lt_zero hstrip.1 hstrip.2
    exact hlt.ne (by simp [hζ0])
  -- Next rule out `¬ χ.IsQuadratic` or `|t| ≥ 4 * η` via 3-4-1 at `σ = 1 + η`.
  have hnot_341 : ¬ (¬ χ.IsQuadratic ∨ 4 * η ≤ |t|) := by
    intro hcase
    have hσ1 : 1 < 1 + η := by linarith
    have hσ2 : 1 + η ≤ 2 := by linarith
    have h341 := three_four_one_LSeries_nonneg χ hσ1 t
    have hb0 := hL_bound 1 hσ1 hσ2 0 (by rw [abs_zero]; linarith) ∅
    simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_empty, sub_zero,
      dirichletPrimLData_poleOrderAtOne, ↓reduceIte, Nat.cast_one, one_mul] at hb0
    have hpole0 : (((1 + η : ℝ) : ℂ) - 1)⁻¹.re = η⁻¹ := by
      have : ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hpole0] at hb0
    have hb1 := hL_bound χ hσ1 hσ2 t (by dsimp only [t]; linarith [abs_nonneg ρ.im, hρim]) {ρ}
    simp only [Finset.sum_singleton, dirichletPrimLData_poleOrderAtOne] at hb1
    have hzero_term : (((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹.re = (1 + η - ρ.re)⁻¹ := by
      have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((1 + η - ρ.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [t]
      rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hzero_term] at hb1
    have hzero_ge : 20 / (21 * η) ≤
      ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (1 + η - ρ.re)⁻¹ := by
      have h1 : (1 : ℝ) ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := by exact_mod_cast hord_pos
      have h2 : 20 / (21 * η) ≤ (1 + η - ρ.re)⁻¹ := by
        rw [div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
          le_div_iff₀ (by linarith [hstrip.2])]
        linarith
      calc 20 / (21 * η) = 1 * (20 / (21 * η)) := (one_mul _).symm
        _ ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (1 + η - ρ.re)⁻¹ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
    have hb2 := hL_bound (χ ^ 2) hσ1 hσ2 (2 * t)
      (by rw [abs_mul, abs_of_pos two_pos]; dsimp only [t]; linarith [hρim]) ∅
    simp only [Finset.sum_empty, sub_zero, dirichletPrimLData_poleOrderAtOne] at hb2
    have hpole1_le : (if χ = 1 then (1 : ℝ) else 0) *
        (((1 + η : ℝ) : ℂ) + (t : ℂ) * I - 1)⁻¹.re ≤ 1 / (17 * η) := by
      split_ifs with h1
      · subst h1
        have ht4 : 4 * η ≤ |t| := hcase.resolve_left (not_not.mpr MulChar.isQuadratic_one)
        rw [one_mul]
        have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - 1 = (η : ℂ) + (t : ℂ) * I := by
          push_cast; ring
        rw [hsub, Complex.inv_re]
        have hnsq : Complex.normSq ((η : ℂ) + (t : ℂ) * I) = η ^ 2 + t ^ 2 := by
          rw [Complex.normSq_apply]; simp; ring
        have hre_num : ((η : ℂ) + (t : ℂ) * I).re = η := by simp
        rw [hnsq, hre_num]
        have ht2 : 16 * η ^ 2 ≤ t ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) ht4 2
          rw [sq_abs] at h; linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · rw [zero_mul]; positivity
    have hpole2_le : (if χ ^ 2 = 1 then (1 : ℝ) else 0) *
        (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹.re ≤ 1 / (65 * η) := by
      split_ifs with hsq
      · have hq : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
        have ht4 : 4 * η ≤ |t| := hcase.resolve_left (not_not.mpr hq)
        rw [one_mul]
        have hsub : ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1 =
            (η : ℂ) + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
        rw [hsub, Complex.inv_re]
        have hnsq : Complex.normSq ((η : ℂ) + ((2 * t : ℝ) : ℂ) * I) = η ^ 2 + 4 * t ^ 2 := by
          rw [Complex.normSq_apply]; simp; ring
        have hre_num : ((η : ℂ) + ((2 * t : ℝ) : ℂ) * I).re = η := by simp
        rw [hnsq, hre_num]
        have ht2 : 16 * η ^ 2 ≤ t ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) ht4 2
          rw [sq_abs] at h; linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · rw [zero_mul]; positivity
    have hpo1_cast : ((if χ = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) = if χ = 1 then 1 else 0 := by
      split_ifs <;> simp
    have hpo2_cast : ((if χ ^ 2 = 1 then (1 : ℕ) else 0 : ℕ) : ℝ) =
        if χ ^ 2 = 1 then 1 else 0 := by
      split_ifs <;> simp
    rw [hpo1_cast] at hb1
    rw [hpo2_cast] at hb2
    have htot : (0 : ℝ) ≤ 3 * η⁻¹ + 4 * (1 / (17 * η)) + 1 / (65 * η) - 4 * (20 / (21 * η)) +
        M * ℒ := by
      rw [hM]; linarith
    have hneg : 3 * η⁻¹ + 4 * (1 / (17 * η)) + 1 / (65 * η) - 4 * (20 / (21 * η)) +
        1 / (40 * η) < 0 := by
      have hpos_inv : 0 < η⁻¹ := inv_pos.mpr hη_pos
      have h1 : 3 * η⁻¹ + 4 * (1 / (17 * η)) + 1 / (65 * η) - 4 * (20 / (21 * η)) +
          1 / (40 * η) =
          (3 + 4 / 17 + 1 / 65 - 80 / 21 + 1 / 40) * η⁻¹ := by
        field_simp [hη_pos.ne']; ring
      rw [h1]
      have hcoef : (3 + 4 / 17 + 1 / 65 - 80 / 21 + 1 / 40 : ℝ) < 0 := by norm_num
      nlinarith
    linarith
  push Not at hnot_341
  obtain ⟨hquad, ht_lt⟩ := hnot_341
  have ht_zero : t = 0 :=
    landau_page_zero_im_eq_zero hT hCH_pos hM hη_pos hη_le hMℒ_le hL_bound hquad hρ0 hβ_close ht_lt
  have hχ_ne1 : χ ≠ 1 := fun h1 => hnot_zeta_real ⟨h1, ht_zero⟩
  -- Simplicity: `zeroOrder ρ = 1`.
  have hord_eq1 : (dirichletPrimLData χ).zeroOrder ρ = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ (dirichletPrimLData χ).zeroOrder ρ := by omega
    have hσ1 : 1 < 1 + η := by linarith
    have hσ2 : 1 + η ≤ 2 := by linarith
    have hnn := one_add_char_LSeries_nonneg χ hσ1
    have hb0 := hL_bound 1 hσ1 hσ2 0 (by rw [abs_zero]; linarith) ∅
    simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_empty, sub_zero,
      dirichletPrimLData_poleOrderAtOne, ↓reduceIte, Nat.cast_one, one_mul] at hb0
    have hpole : (((1 + η : ℝ) : ℂ) - 1)⁻¹.re = η⁻¹ := by
      have : ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hpole] at hb0
    have hb1 := hL_bound χ hσ1 hσ2 0 (by rw [abs_zero]; linarith) {ρ}
    simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_singleton,
      dirichletPrimLData_poleOrderAtOne, hχ_ne1, ↓reduceIte, Nat.cast_zero, zero_mul,
      zero_sub] at hb1
    have hterm : (((1 + η : ℝ) : ℂ) - ρ)⁻¹.re = (1 + η - ρ.re)⁻¹ := by
      have hsub : ((1 + η : ℝ) : ℂ) - ρ = ((1 + η - ρ.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [t, ht_zero]
      rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hterm] at hb1
    have h2ge : 40 / (21 * η) ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (1 + η - ρ.re)⁻¹ := by
      have h1 : (2 : ℝ) ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := by exact_mod_cast hge2
      have h2 : 20 / (21 * η) ≤ (1 + η - ρ.re)⁻¹ := by
        rw [div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
          le_div_iff₀ (by linarith [hstrip.2])]
        linarith
      calc 40 / (21 * η) = 2 * (20 / (21 * η)) := by ring
        _ ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (1 + η - ρ.re)⁻¹ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
    have hneg : η⁻¹ - 40 / (21 * η) + 6 * (C_H + 1) * ℒ < 0 := by
      have h1 : 6 * (C_H + 1) * ℒ ≤ 1 / (40 * η) := by
        have : 6 * (C_H + 1) * ℒ ≤ M * ℒ := by rw [hM]; nlinarith
        linarith
      have h2 : η⁻¹ - 40 / (21 * η) + 1 / (40 * η) = (1 - 40 / 21 + 1 / 40) * η⁻¹ := by
        field_simp [hη_pos.ne']
      have h3 : (1 - 40 / 21 + 1 / 40 : ℝ) < 0 := by norm_num
      have hinv : 0 < η⁻¹ := inv_pos.mpr hη_pos
      nlinarith
    linarith
  exact ⟨hχ_ne1, hquad, ht_zero, hord_eq1⟩

/-- Uniqueness of any exceptional zero in the Landau–Page zero-free region. -/
private lemma landau_page_zero_unique {N : ℕ} [NeZero N] {T C_H M η c₀ : ℝ}
    (hT : 2 ≤ T) (hCH_pos : 0 < C_H) (hM : M = 24 * (C_H + 1)) (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / 8)
    (hc₀_div_le : c₀ / (Real.log (N : ℝ) + Real.log T) ≤ η / 20)
    (hMℒ_le : M * (Real.log (N : ℝ) + Real.log T) ≤ 1 / (40 * η))
    (hL_bound : ∀ (χ : DirichletCharacter ℂ N) {σ : ℝ}, 1 < σ → σ ≤ 2 →
      ∀ (t : ℝ), |t| ≤ 2 * T → ∀ (S : Finset ℂ),
        (LSeries (fun n => (Λ n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)).re ≤
          ((dirichletPrimLData χ).poleOrderAtOne : ℝ) * (((σ : ℂ) + (t : ℂ) * I - 1)⁻¹).re -
            ∑ ρ ∈ S, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re +
            3 * (C_H + 1) * (Real.log (N : ℝ) + Real.log T))
    (χ₁ χ₂ : DirichletCharacter ℂ N) (ρ₁ ρ₂ : ℂ)
    (h10 : (dirichletPrimLData χ₁).data.entireCompletion ρ₁ = 0) (h1im : |ρ₁.im| ≤ T)
    (h1re : 1 - c₀ / (Real.log (N : ℝ) + Real.log T) ≤ ρ₁.re)
    (h20 : (dirichletPrimLData χ₂).data.entireCompletion ρ₂ = 0) (h2im : |ρ₂.im| ≤ T)
    (h2re : 1 - c₀ / (Real.log (N : ℝ) + Real.log T) ≤ ρ₂.re) :
    χ₁ = χ₂ ∧ ρ₁ = ρ₂ := by
  classical
  set ℒ : ℝ := Real.log (N : ℝ) + Real.log T
  have hℒ_pos : 0 < ℒ := log_N_add_log_T_pos hT
  obtain ⟨hχ1_ne, hq1, him1, _⟩ :=
    landau_page_zero_is_real_quad hT hCH_pos hM hη_pos hη_le hc₀_div_le hMℒ_le hL_bound
      χ₁ ρ₁ h10 h1im h1re
  obtain ⟨hχ2_ne, hq2, him2, _⟩ :=
    landau_page_zero_is_real_quad hT hCH_pos hM hη_pos hη_le hc₀_div_le hMℒ_le hL_bound
      χ₂ ρ₂ h20 h2im h2re
  have hσ1 : 1 < 1 + η := by linarith
  have hσ2 : 1 + η ≤ 2 := by linarith
  have hpole : (((1 + η : ℝ) : ℂ) - 1)⁻¹.re = η⁻¹ := by
    have : ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hterm_ge : ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ),
      (dirichletPrimLData χ).data.entireCompletion ρ = 0 → ρ.im = 0 → 1 - c₀ / ℒ ≤ ρ.re →
      20 / (21 * η) ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
        (((1 + η : ℝ) : ℂ) - ρ)⁻¹.re := by
    intro χ ρ h0 him hre
    have hstrip := (dirichletPrimLData χ).re_mem_Ioo_of_zero h0
    have hord : (1 : ℝ) ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (((dirichletPrimLData χ).zeroOrder_ne_zero_iff ρ).mpr h0)
    have hsub : (((1 + η : ℝ) : ℂ) - ρ)⁻¹.re = (1 + η - ρ.re)⁻¹ := by
      have : ((1 + η : ℝ) : ℂ) - ρ = ((1 + η - ρ.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hsub]
    have hβ_close : 1 - ρ.re ≤ η / 20 := by linarith
    have h2 : 20 / (21 * η) ≤ (1 + η - ρ.re)⁻¹ := by
      rw [div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
        le_div_iff₀ (by linarith [hstrip.2])]
      linarith
    calc 20 / (21 * η) = 1 * (20 / (21 * η)) := (one_mul _).symm
      _ ≤ ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (1 + η - ρ.re)⁻¹ :=
        mul_le_mul hord h2 (by positivity) (by positivity)
  have hχ_eq : χ₁ = χ₂ := by
    by_contra hne
    have hprod_ne1 : χ₁ * χ₂ ≠ 1 := by
      intro hmul
      apply hne
      have hsq1 : χ₁ ^ 2 = 1 := MulChar.isQuadratic_iff_sq_eq_one.mp hq1
      calc χ₁ = χ₁ * 1 := (mul_one χ₁).symm
        _ = χ₁ * (χ₁ * χ₂) := by rw [hmul]
        _ = χ₁ ^ 2 * χ₂ := by rw [sq, mul_assoc]
        _ = χ₂ := by rw [hsq1, one_mul]
    have hnn := quadratic_pair_LSeries_nonneg hq1 hq2 hσ1
    have hb0 := hL_bound 1 hσ1 hσ2 0 (by rw [abs_zero]; linarith) ∅
    have hb1 := hL_bound χ₁ hσ1 hσ2 0 (by rw [abs_zero]; linarith) {ρ₁}
    have hb2 := hL_bound χ₂ hσ1 hσ2 0 (by rw [abs_zero]; linarith) {ρ₂}
    have hb3 := hL_bound (χ₁ * χ₂) hσ1 hσ2 0 (by rw [abs_zero]; linarith) ∅
    simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_empty, Finset.sum_singleton, sub_zero,
      dirichletPrimLData_poleOrderAtOne, ↓reduceIte, hχ1_ne, hχ2_ne, hprod_ne1, Nat.cast_one,
      Nat.cast_zero, one_mul, zero_mul, zero_sub] at hb0 hb1 hb2 hb3
    rw [hpole] at hb0
    have ht1 := hterm_ge χ₁ ρ₁ h10 him1 h1re
    have ht2 := hterm_ge χ₂ ρ₂ h20 him2 h2re
    have hneg : η⁻¹ - 20 / (21 * η) - 20 / (21 * η) + 12 * (C_H + 1) * ℒ < 0 := by
      have h1 : 12 * (C_H + 1) * ℒ ≤ 1 / (40 * η) := by
        have : 12 * (C_H + 1) * ℒ ≤ M * ℒ := by rw [hM]; nlinarith
        linarith
      have h2 : η⁻¹ - 20 / (21 * η) - 20 / (21 * η) + 1 / (40 * η) =
          (1 - 40 / 21 + 1 / 40) * η⁻¹ := by field_simp [hη_pos.ne']; ring
      have h3 : (1 - 40 / 21 + 1 / 40 : ℝ) < 0 := by norm_num
      have hinv : 0 < η⁻¹ := inv_pos.mpr hη_pos
      nlinarith
    linarith
  refine ⟨hχ_eq, ?_⟩
  subst hχ_eq
  by_contra hρ_ne
  have hnn := one_add_char_LSeries_nonneg χ₁ hσ1
  have hb0 := hL_bound 1 hσ1 hσ2 0 (by rw [abs_zero]; linarith) ∅
  have hb1 := hL_bound χ₁ hσ1 hσ2 0 (by rw [abs_zero]; linarith) {ρ₁, ρ₂}
  simp only [ofReal_zero, zero_mul, add_zero, Finset.sum_empty, sub_zero,
    dirichletPrimLData_poleOrderAtOne, ↓reduceIte, hχ1_ne, Nat.cast_one, Nat.cast_zero, one_mul,
    zero_mul, zero_sub] at hb0 hb1
  rw [hpole] at hb0
  rw [Finset.sum_pair hρ_ne] at hb1
  have ht1 := hterm_ge χ₁ ρ₁ h10 him1 h1re
  have ht2 := hterm_ge χ₁ ρ₂ h20 him2 h2re
  have hneg : η⁻¹ - 20 / (21 * η) - 20 / (21 * η) + 6 * (C_H + 1) * ℒ < 0 := by
    have h1 : 6 * (C_H + 1) * ℒ ≤ 1 / (40 * η) := by
      have : 6 * (C_H + 1) * ℒ ≤ M * ℒ := by rw [hM]; nlinarith
      linarith
    have h2 : η⁻¹ - 20 / (21 * η) - 20 / (21 * η) + 1 / (40 * η) =
        (1 - 40 / 21 + 1 / 40) * η⁻¹ := by field_simp [hη_pos.ne']; ring
    have h3 : (1 - 40 / 21 + 1 / 40 : ℝ) < 0 := by norm_num
    have hinv : 0 < η⁻¹ := inv_pos.mpr hη_pos
    nlinarith
  linarith

/-- **Landau–Page zero-free region** for all Dirichlet characters modulo `N` up to height `T ≥ 2`:
there is an absolute constant `0 < c₀ ≤ 1 / 8` such that in `Re ρ ≥ 1 - c₀ / (log N + log T)`,
`|Im ρ| ≤ T`, there is at most one zero across all `χ mod N`, which if it exists is real, simple,
and belongs to a unique nonprincipal quadratic character. -/
theorem exists_landau_page_zero_free :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧
      ∀ (N : ℕ) [NeZero N] (T : ℝ), 2 ≤ T →
        let ℒ : ℝ := Real.log (N : ℝ) + Real.log T
        ∃ exc : Option (DirichletCharacter ℂ N × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            χ₁ ≠ 1 ∧ χ₁.IsQuadratic ∧
            1 - c₀ / ℒ ≤ β₁ ∧ β₁ < 1 ∧
            (dirichletPrimLData χ₁).data.entireCompletion (β₁ : ℂ) = 0 ∧
            (dirichletPrimLData χ₁).zeroOrder (β₁ : ℂ) = 1) ∧
          ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ),
            (dirichletPrimLData χ).data.entireCompletion ρ = 0 →
            |ρ.im| ≤ T →
            1 - c₀ / ℒ ≤ ρ.re →
            ∃ β₁ : ℝ, exc = some (χ, β₁) ∧ ρ = (β₁ : ℂ) := by
  classical
  obtain ⟨C_H, hCH_pos, hCH⟩ := StandardLData.exists_re_negLogDerivL_le
  set M : ℝ := 24 * (C_H + 1)
  have hM_pos : 0 < M := by positivity
  set c₀ : ℝ := min (1 / 320) (1 / (800 * M))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le : c₀ ≤ 1 / 8 := (min_le_left _ _).trans (by norm_num)
  refine ⟨c₀, hc₀_pos, hc₀_le, fun N _ T hT => ?_⟩
  set ℒ : ℝ := Real.log (N : ℝ) + Real.log T
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hlogT_ge : (1 / 2 : ℝ) ≤ Real.log T := by
    have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have hℒ_ge : (1 / 2 : ℝ) ≤ ℒ := by linarith
  have hℒ_pos : 0 < ℒ := by linarith
  set η : ℝ := min (1 / 8) (1 / (40 * M * ℒ))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 8 := min_le_left _ _
  have hc₀_div_le : c₀ / ℒ ≤ η / 20 := by
    rcases le_total (1 / 8 : ℝ) (1 / (40 * M * ℒ)) with h | h
    · simp only [η, min_eq_left h]
      have h1 : c₀ / ℒ ≤ (1 / 320) / (1 / 2) :=
        div_le_div₀ (by norm_num) (min_le_left _ _) (by norm_num) hℒ_ge
      linarith
    · simp only [η, min_eq_right h]
      have h1 : c₀ ≤ 1 / (800 * M) := min_le_right _ _
      calc c₀ / ℒ ≤ (1 / (800 * M)) / ℒ := div_le_div_of_nonneg_right h1 hℒ_pos.le
        _ = (1 / (40 * M * ℒ)) / 20 := by field_simp [hM_pos.ne', hℒ_pos.ne']; ring
  have hMℒ_le : M * ℒ ≤ 1 / (40 * η) := by
    have hη_le2 : η ≤ 1 / (40 * M * ℒ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hη_le2 (by positivity : 0 ≤ 40 * M * ℒ)
    have h2 : (40 * M * ℒ) * (1 / (40 * M * ℒ)) = 1 := by
      field_simp [hM_pos.ne', hℒ_pos.ne']
    linarith
  have hL_bound : ∀ (χ : DirichletCharacter ℂ N) {σ : ℝ}, 1 < σ → σ ≤ 2 →
      ∀ (t : ℝ), |t| ≤ 2 * T → ∀ (S : Finset ℂ),
        (LSeries (fun n => (Λ n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)).re ≤
          ((dirichletPrimLData χ).poleOrderAtOne : ℝ) * (((σ : ℂ) + (t : ℂ) * I - 1)⁻¹).re -
            ∑ ρ ∈ S, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re +
            3 * (C_H + 1) * ℒ := by
    intro χ σ hσ1 hσ2 t ht S
    have hre_st : ((σ : ℂ) + (t : ℂ) * I).re = σ := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have hdiff := norm_LSeries_vonMangoldt_sub_primitive_le χ (s := (σ : ℂ) + (t : ℂ) * I)
      (by rw [hre_st]; exact hσ1)
    have hre_diff : (LSeries (fun n => (Λ n : ℂ) * χ n) ((σ : ℂ) + (t : ℂ) * I)).re -
        (negLogDerivL (dirichletPrimLData χ).data ((σ : ℂ) + (t : ℂ) * I)).re ≤
        Real.log (N : ℝ) := by
      have h1 := Complex.abs_re_le_norm (LSeries (fun n => (Λ n : ℂ) * χ n)
        ((σ : ℂ) + (t : ℂ) * I) - negLogDerivL (dirichletPrimLData χ).data ((σ : ℂ) + (t : ℂ) * I))
      rw [Complex.sub_re] at h1
      exact (le_abs_self _).trans (h1.trans hdiff)
    have hH := hCH (dirichletPrimLData χ) (s := (σ : ℂ) + (t : ℂ) * I)
      (by rw [hre_st]; exact hσ1) (by rw [hre_st]; exact hσ2) S
    have hcond_le : Real.log ((dirichletPrimLData χ).data.conductor : ℕ) ≤ Real.log (N : ℝ) := by
      have hdvd : χ.conductor ∣ N := χ.conductor_dvd_level
      have hle : χ.conductor ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hdvd
      have hpos : (0 : ℝ) < (χ.conductor : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      rw [dirichletPrimLData_conductor]
      exact Real.log_le_log hpos (Nat.cast_le.mpr hle)
    have hdeg_eq : ((dirichletPrimLData χ).data.degree : ℝ) = 1 := by
      rw [dirichletPrimLData_degree]; norm_num
    have hlogt_le : Real.log (|((σ : ℂ) + (t : ℂ) * I).im| + 2) ≤ 3 * Real.log T := by
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero, zero_add]
      have hle : |t| + 2 ≤ T ^ 3 := by
        have hT2 : 2 ≤ T := hT
        nlinarith [sq_nonneg T]
      calc Real.log (|t| + 2) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith [abs_nonneg t]) hle
        _ = 3 * Real.log T := by rw [Real.log_pow]; ring
    rw [hdeg_eq, one_mul] at hH
    have hsum_eq : ∑ ρ ∈ S, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
          (1 / ((σ : ℂ) + (t : ℂ) * I - ρ)).re =
        ∑ ρ ∈ S, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
      refine Finset.sum_congr rfl fun ρ _ => by rw [one_div]
    rw [hsum_eq] at hH
    have hCH_err : C_H * (Real.log ((dirichletPrimLData χ).data.conductor : ℕ) +
          Real.log (|((σ : ℂ) + (t : ℂ) * I).im| + 2)) + Real.log (N : ℝ) ≤
        3 * (C_H + 1) * ℒ := by
      have : Real.log ((dirichletPrimLData χ).data.conductor : ℕ) +
          Real.log (|((σ : ℂ) + (t : ℂ) * I).im| + 2) ≤ 3 * ℒ := by
        dsimp only [ℒ]; linarith
      nlinarith
    linarith
  have hzero_is_real_quad : ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ),
      (dirichletPrimLData χ).data.entireCompletion ρ = 0 → |ρ.im| ≤ T → 1 - c₀ / ℒ ≤ ρ.re →
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ρ.im = 0 ∧ (dirichletPrimLData χ).zeroOrder ρ = 1 :=
    landau_page_zero_is_real_quad hT hCH_pos rfl hη_pos hη_le hc₀_div_le hMℒ_le hL_bound
  have hunique : ∀ (χ₁ χ₂ : DirichletCharacter ℂ N) (ρ₁ ρ₂ : ℂ),
      (dirichletPrimLData χ₁).data.entireCompletion ρ₁ = 0 → |ρ₁.im| ≤ T → 1 - c₀ / ℒ ≤ ρ₁.re →
      (dirichletPrimLData χ₂).data.entireCompletion ρ₂ = 0 → |ρ₂.im| ≤ T → 1 - c₀ / ℒ ≤ ρ₂.re →
      χ₁ = χ₂ ∧ ρ₁ = ρ₂ :=
    landau_page_zero_unique hT hCH_pos rfl hη_pos hη_le hc₀_div_le hMℒ_le hL_bound
  -- Construct `exc` depending on whether any zero exists in the region.
  by_cases hex : ∃ (χ : DirichletCharacter ℂ N) (ρ : ℂ),
      (dirichletPrimLData χ).data.entireCompletion ρ = 0 ∧ |ρ.im| ≤ T ∧ 1 - c₀ / ℒ ≤ ρ.re
  · obtain ⟨χ₁, ρ₁, h10, h1im, h1re⟩ := hex
    obtain ⟨hχ1_ne, hq1, him1, hord1⟩ := hzero_is_real_quad χ₁ ρ₁ h10 h1im h1re
    have hstrip1 := (dirichletPrimLData χ₁).re_mem_Ioo_of_zero h10
    have hρ1_eq : ρ₁ = (ρ₁.re : ℂ) := by apply Complex.ext <;> simp [him1]
    refine ⟨some (χ₁, ρ₁.re), ?_, ?_⟩
    · intro χ β heq
      rcases Option.some.inj heq with ⟨rfl, rfl⟩
      exact ⟨hχ1_ne, hq1, h1re, hstrip1.2, hρ1_eq ▸ h10, hρ1_eq ▸ hord1⟩
    · intro χ ρ h0 him hre
      obtain ⟨rfl, rfl⟩ := hunique χ₁ χ ρ₁ ρ h10 h1im h1re h0 him hre
      exact ⟨ρ₁.re, rfl, hρ1_eq⟩
  · push Not at hex
    refine ⟨none, fun _ _ h => absurd h (by simp), fun χ ρ h0 him hre => ?_⟩
    exfalso; exact (hex χ ρ h0 him).not_ge hre

end Papers.arxiv_2202_07961

end
