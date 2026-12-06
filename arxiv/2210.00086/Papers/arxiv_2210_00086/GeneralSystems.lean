module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.HomogeneousBounds
public import Papers.arxiv_2210_00086.HardnessNonROUPolyTime
public import Papers.arxiv_2210_00086.SolutionVerifier
public import Papers.arxiv_2210_00086.InputValidation

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# General Systems with Mixed Bases & NP-Completeness (`arXiv:2210.00086`, §2–§5)

This module formalizes Section 5 of Mandel–Ushakov (`arXiv:2210.00086v2`, `main.tex:1075–1183`)
and completes all complexity upper-bound and $\mathrm{NP}$-completeness corollaries across §2–§5:

1. **Root-of-unity order and LCM bounds (`§5.2`, `eq:n-bound`–`eq:N-bound`, Erratum 3)**:
   - `orderOf_base_lt_two_mul_uniformSize_sq` (`eq:n-bound`): `orderOf (E.base i) < 2 * size(E)^2`.
   - `rouOrderLcm E t` (`N_E`): LCM of `orderOf (E.base i)` over `t ≤ i < s` (`1` when `t = s`).
   - `rouOrderLcm_lt_exp_uniformSize` (repaired `eq:N-exp-bound` with exponent `s - t`) and
     `erratum3_rouOrderLcm_counterexample` (unconditional disproof of the printed exponent `k` at
     `k = 2, s = 13` over the first `13` odd primes `3..43`).
   - `logb_rouOrderLcm_le_two_mul_uniformSize_sq` (`eq:N-bound`):
     `log₂(N_E) ≤ 2 * uniformSize(E)^2`.
2. **Mixed-base cluster shifting & bounded witness (`Lemma 5.1` & `Theorem 5.2`)**:
   - `isSolution_add_rouOrderLcm_mul_clusterDelta` (`le:shift-blocks3`).
   - `exists_bounded_solution_of_isSplitROU` (`th:non-homogeneous-system-with-1`).
   - `exists_exp_bounded_solution_general`: exponential witness bound for arbitrary non-homogeneous
     mixed-base systems via `E.homogenize` and equation permutation.
3. **Complexity corollaries (`§2–§5`)**:
   - `fixedBaseSingleEqLanguage_inNP_of_isOfFinOrder` &
     `fixedBaseSingleEqLanguage_isNPComplete_of_isOfFinOrder` (`Corollary 2.2`, zero megatheorems).
   - `fixedBaseSingleEqLanguage_inNP` (`Corollary 3.6`) &
     `fixedBaseSingleEqLanguage_isNPComplete` (`Corollary 3.7`, fixed base).
   - `uniformExpSystemLanguage_inNP` (`Corollary 5.3`, combining `isWellFormedSysBytes`, Cantor's
     `primitiveMinpolyCoeffListSet_inNP`, bounded witnesses, and `checkExpSystemSolRaw`).
   - `uniformExpSystemLanguage_isNPComplete` (`Corollary 5.4`), plus `Corollary 4.7` and uniform
     single-equation $\mathrm{NP}$-completeness (`Corollary 3.7`).
-/

public section

namespace Papers.arxiv_2210_00086

open Computability Polynomial PaperLib.Computability

/-! ### Section 1: Root-of-Unity Order Bounds, `rouOrderLcm`, and Erratum 3 -/

/-- Strict inequality `orderOf (E.base i) < 2 * uniformSize E ^ 2` (`eq:n-bound`,
`main.tex:1123`) for every root-of-unity base `E.base i`. -/
theorem orderOf_base_lt_two_mul_uniformSize_sq {s k : ℕ} (E : ExpSystem s k) (i : Fin s)
    (hROU : IsOfFinOrder (E.base i)) :
    (orderOf (E.base i) : ℝ) < 2 * uniformSize E ^ 2 := by
  have hle := (orderOf_le_two_mul_natDegree_sq hROU).2
  have hd_lt : ((minpoly ℚ (E.base i)).natDegree : ℝ) < uniformSize E :=
    natDegree_lt_uniformSize E i
  have hd_nn : (0 : ℝ) ≤ (minpoly ℚ (E.base i)).natDegree := Nat.cast_nonneg _
  have hsq : ((minpoly ℚ (E.base i)).natDegree : ℝ) ^ 2 < uniformSize E ^ 2 :=
    pow_lt_pow_left₀ hd_lt hd_nn (by decide)
  have hcast : (orderOf (E.base i) : ℝ) ≤ 2 * ((minpoly ℚ (E.base i)).natDegree : ℝ) ^ 2 := by
    exact_mod_cast hle
  linarith

/-- Least common multiple `N_E = lcm_{t ≤ i < s} orderOf (E.base i)` (`1` when `t ≥ s`, matching
`main.tex:1196–1199`). -/
@[expose] noncomputable def rouOrderLcm {s k : ℕ} (E : ExpSystem s k) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s)).filter fun i ↦ t ≤ i.1).lcm fun i ↦ orderOf (E.base i)

theorem rouOrderLcm_def {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    rouOrderLcm E t =
      ((Finset.univ : Finset (Fin s)).filter fun i ↦ t ≤ i.1).lcm fun i ↦ orderOf (E.base i) :=
  rfl

theorem rouOrderLcm_eq_one_of_le {s k : ℕ} (E : ExpSystem s k) {t : ℕ} (hts : s ≤ t) :
    rouOrderLcm E t = 1 := by
  rw [rouOrderLcm_def]
  have hemp : ((Finset.univ : Finset (Fin s)).filter fun i : Fin s ↦ t ≤ i.1) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; have := i.2; omega
  rw [hemp, Finset.lcm_empty]

theorem orderOf_dvd_rouOrderLcm {s k : ℕ} (E : ExpSystem s k) {t : ℕ} (i : Fin s)
    (hti : t ≤ i.1) : orderOf (E.base i) ∣ rouOrderLcm E t :=
  Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩)

private lemma finset_lcm_dvd_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    S.lcm f ∣ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private lemma finset_prod_lt_prod {ι : Type*} {S : Finset ι} (hne : S.Nonempty) {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 < f i) (hfg : ∀ i ∈ S, f i < g i) :
    ∏ i ∈ S, f i < ∏ i ∈ S, g i := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (Finset.mem_singleton_self a)
  | cons a t hat htne ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_pos := hf a (Finset.mem_cons_self a t)
    have ha_lt := hfg a (Finset.mem_cons_self a t)
    have ht_lt := ih (fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))
      (fun i hi ↦ hfg i (Finset.mem_cons.mpr (Or.inr hi)))
    have ht_pos : 0 < ∏ i ∈ t, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    exact mul_lt_mul'' ha_lt ht_lt ha_pos.le ht_pos.le

theorem rouOrderLcm_pos_of_rou {s k t : ℕ} {E : ExpSystem s k}
    (hROU : ∀ i : Fin s, t ≤ i.1 → IsOfFinOrder (E.base i)) :
    0 < rouOrderLcm E t := by
  have hdvd := finset_lcm_dvd_prod
    ((Finset.univ : Finset (Fin s)).filter fun i ↦ t ≤ i.1) (fun i ↦ orderOf (E.base i))
  have hprod_pos : 0 < ∏ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i : Fin s ↦ t ≤ i.1),
      orderOf (E.base i) :=
    Finset.prod_pos fun i hi ↦ orderOf_pos_iff.mpr (hROU i (Finset.mem_filter.mp hi).2)
  exact Nat.pos_of_dvd_of_pos hdvd hprod_pos

/-- **Repaired `eq:N-exp-bound` (`main.tex:1136`, Erratum 3)**: when `t < s` and the last `s - t`
bases are roots of unity, `rouOrderLcm E t < 2 ^ (s - t) * uniformSize E ^ (2 * (s - t))`. -/
theorem rouOrderLcm_lt_exp_uniformSize {s k t : ℕ} {E : ExpSystem s k} (hts : t < s)
    (hROU : ∀ i : Fin s, t ≤ i.1 → IsOfFinOrder (E.base i)) :
    (rouOrderLcm E t : ℝ) < (2 : ℝ) ^ (s - t) * uniformSize E ^ (2 * (s - t)) := by
  let S := (Finset.univ : Finset (Fin s)).filter fun i : Fin s ↦ t ≤ i.1
  have hcard : S.card = s - t := by
    have hbij : S = (Finset.Ico t s).attach.image
        (fun x ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin s)) := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun h ↦ ⟨i.1, ⟨h, i.2⟩, Fin.ext rfl⟩, fun ⟨a, ⟨ha1, _⟩, heq⟩ ↦ by subst heq; exact ha1⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  have hne : S.Nonempty := ⟨⟨t, hts⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hprod_pos : 0 < ∏ i ∈ S, orderOf (E.base i) :=
    Finset.prod_pos fun i hi ↦ orderOf_pos_iff.mpr (hROU i (Finset.mem_filter.mp hi).2)
  have hlcm_le : (rouOrderLcm E t : ℝ) ≤ ∏ i ∈ S, (orderOf (E.base i) : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hprod_pos (finset_lcm_dvd_prod S _)
  have hprod_lt : (∏ i ∈ S, (orderOf (E.base i) : ℝ)) <
      ∏ _i ∈ S, (2 * uniformSize E ^ 2) :=
    finset_prod_lt_prod hne (fun i hi ↦ by
        exact_mod_cast orderOf_pos_iff.mpr (hROU i (Finset.mem_filter.mp hi).2))
      (fun i hi ↦ orderOf_base_lt_two_mul_uniformSize_sq E i (hROU i (Finset.mem_filter.mp hi).2))
  rw [Finset.prod_const, hcard, mul_pow, ← pow_mul] at hprod_lt
  exact hlcm_le.trans_lt hprod_lt

private lemma two_mul_eqs_le_uniformSize {s k : ℕ} (E : ExpSystem s k) :
    2 * (s : ℝ) ≤ uniformSize E := by
  have h2 : ∀ i : Fin s, (2 : ℝ) ≤ basePolyBitSize (E.base i) := fun i ↦ by
    have hd1 : 1 ≤ (minpoly ℚ (E.base i)).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (E.base i))
    have hdeg : (TauCeti.primitiveMinpoly (E.base i)).natDegree =
        (minpoly ℚ (E.base i)).natDegree := TauCeti.natDegree_primitiveMinpoly (E.base i)
    have hterm : ∀ j ∈ Finset.range ((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1),
        (1 : ℝ) ≤ Real.logb 2
          ((((TauCeti.primitiveMinpoly (E.base i)).coeff j).natAbs : ℝ) + 2) := fun j _ ↦ by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ _ := (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr
            (by have : (0 : ℝ) ≤ ((TauCeti.primitiveMinpoly (E.base i)).coeff j).natAbs :=
                  Nat.cast_nonneg _; linarith)
    have hsum : (((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1 : ℕ) : ℝ) ≤
        basePolyBitSize (E.base i) := by
      rw [basePolyBitSize_def]
      calc (((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1 : ℕ) : ℝ)
          = ∑ _ ∈ Finset.range ((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1), (1 : ℝ) := by
              simp
        _ ≤ _ := Finset.sum_le_sum hterm
    have h2le : (2 : ℝ) ≤ (((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ (TauCeti.primitiveMinpoly (E.base i)).natDegree + 1 by omega)
    exact h2le.trans hsum
  have hsum_s : 2 * (s : ℝ) ≤ ∑ i : Fin s, basePolyBitSize (E.base i) := by
    calc 2 * (s : ℝ) = ∑ _i : Fin s, (2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ h2 i
  linarith [uniformSize_def E, zero_le_fixedBaseSize E]

/-- **Logarithmic LCM bound (`eq:N-bound`, `main.tex:1140`)**:
`Real.logb 2 (rouOrderLcm E t) ≤ 2 * uniformSize E ^ 2` whenever the last `s - t` bases are roots
of unity. -/
theorem logb_rouOrderLcm_le_two_mul_uniformSize_sq {s k t : ℕ} {E : ExpSystem s k}
    (hROU : ∀ i : Fin s, t ≤ i.1 → IsOfFinOrder (E.base i)) :
    Real.logb 2 (rouOrderLcm E t : ℝ) ≤ 2 * uniformSize E ^ 2 := by
  by_cases hts : t < s
  · have hs1 : 1 ≤ s := by omega
    have hU2 : (2 : ℝ) ≤ uniformSize E := by
      have := two_mul_eqs_le_uniformSize E
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    have hm_le : ((s - t : ℕ) : ℝ) ≤ uniformSize E / 2 := by
      have : ((s - t : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s t
      linarith [two_mul_eqs_le_uniformSize E]
    have hlogU : Real.logb 2 (uniformSize E) ≤ uniformSize E := by
      let u := Nat.ceil (uniformSize E)
      have hu_ge : uniformSize E ≤ u := Nat.le_ceil _
      have hu_lt : u < 2 ^ u := Nat.lt_two_pow_self
      have hu_pow : uniformSize E ≤ (2 : ℝ) ^ u :=
        hu_ge.trans (by exact_mod_cast hu_lt.le)
      have hl1 : Real.logb 2 (uniformSize E) ≤ (u : ℝ) := by
        calc Real.logb 2 (uniformSize E) ≤ Real.logb 2 ((2 : ℝ) ^ u) :=
              (Real.logb_le_logb (by norm_num) (by linarith) (by positivity)).mpr hu_pow
          _ = (u : ℝ) := by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      have hu_ceil : (u : ℝ) < uniformSize E + 1 := Nat.ceil_lt_add_one (by linarith)
      -- In fact `Real.logb 2 U ≤ u - 1` when `U ≥ 2`? Even simpler: `U ≤ 2 ^ ⌊U⌋₊` for `U ≥ 2`!
      have hf_ge2 : 2 ≤ Nat.floor (uniformSize E) := (Nat.le_floor_iff (by linarith)).mpr hU2
      let v := Nat.floor (uniformSize E)
      have hv_le : (v : ℝ) ≤ uniformSize E := Nat.floor_le (by linarith)
      have hv_lt1 : uniformSize E < (v + 1 : ℝ) := Nat.lt_floor_add_one _
      have hv2 : v + 1 ≤ 2 ^ v := by
        have h : ∀ n ≥ 2, n + 1 ≤ 2 ^ n := fun n hn ↦ by
          induction n with
          | zero => omega
          | succ n ih =>
            rcases eq_or_lt_of_le hn with h2 | hgt
            · norm_num [← h2]
            · have := ih (Nat.le_of_lt_succ hgt); rw [pow_succ']; omega
        exact h v hf_ge2
      have hv_pow : uniformSize E ≤ (2 : ℝ) ^ v :=
        hv_lt1.le.trans (by exact_mod_cast hv2)
      calc Real.logb 2 (uniformSize E) ≤ Real.logb 2 ((2 : ℝ) ^ v) :=
            (Real.logb_le_logb (by norm_num) (by linarith) (by positivity)).mpr hv_pow
        _ = (v : ℝ) := by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ uniformSize E := hv_le
    have hlt := rouOrderLcm_lt_exp_uniformSize hts hROU
    have hpos : (0 : ℝ) < rouOrderLcm E t := by exact_mod_cast rouOrderLcm_pos_of_rou hROU
    have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hpos (by positivity)).mpr hlt.le
    rw [Real.logb_mul (by positivity) (by positivity),
      ← Real.rpow_natCast 2 (s - t), Real.logb_rpow (by norm_num) (by norm_num),
      ← Real.rpow_natCast (uniformSize E) (2 * (s - t)),
      Real.logb_rpow_eq_mul_logb_of_pos (by linarith), Nat.cast_mul, Nat.cast_ofNat] at hlog
    nlinarith
  · rw [rouOrderLcm_eq_one_of_le E (not_lt.mp hts), Nat.cast_one, Real.logb_one]
    positivity

private def erratum3Primes : Fin 13 → ℕ := ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private lemma erratum3Primes_prime (i : Fin 13) : Nat.Prime (erratum3Primes i) := by
  fin_cases i <;> decide

private lemma erratum3Primes_ge_three (i : Fin 13) : 3 ≤ erratum3Primes i := by
  fin_cases i <;> decide

private lemma erratum3Primes_le (i : Fin 13) : erratum3Primes i ≤ 43 := by
  fin_cases i <;> decide

private lemma exists_primRoot_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ∃ ζ : AlgebraicClosure ℚ, ζ ≠ 0 ∧ ζ ≠ 1 ∧ IsOfFinOrder ζ ∧ orderOf ζ = p ∧
      TauCeti.primitiveMinpoly ζ = cyclotomic p ℤ := by
  have hp0 : 0 < p := by omega
  have hdeg : (cyclotomic p (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [degree_eq_natDegree (cyclotomic_ne_zero p _), natDegree_cyclotomic,
      Nat.totient_prime hp]
    exact_mod_cast (show p - 1 ≠ 0 by omega)
  obtain ⟨ζ, hroot⟩ := IsAlgClosed.exists_root _ hdeg
  have hprim : IsPrimitiveRoot ζ p := (isRoot_cyclotomic_iff_charZero hp0).mp hroot
  have haev : aeval ζ (cyclotomic p ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hroot
  have hlc : 0 < (cyclotomic p ℤ).leadingCoeff := by
    rw [(cyclotomic.monic p ℤ).leadingCoeff]; decide
  exact ⟨ζ, hprim.ne_zero hp0.ne', hprim.ne_one (by omega),
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp0, hprim.pow_eq_one⟩, hprim.eq_orderOf.symm,
    TauCeti.primitiveMinpoly_eq_of_irreducible (cyclotomic.irreducible hp0) hlc haev⟩

/-- **Erratum 3 Counterexample (`eq:N-exp-bound`, `main.tex:1136`)**: there exists a `2`-variable,
`13`-equation homogeneous pure root-of-unity system `E : ExpSystem 13 2` (in which every variable
occurs with nonzero coefficient in every equation, satisfying `main.tex:1125`) such that
`rouOrderLcm E 0 > 2 ^ 2 * uniformSize E ^ (2 * 2)` — refuting the printed exponent `k` in favour
of the equation-count exponent `s - t`. -/
theorem erratum3_rouOrderLcm_counterexample :
    ∃ E : ExpSystem 13 2, E.IsHomogeneous ∧ E.IsSplitROU 0 ∧
      (∀ (i : Fin 13) (j : Fin 2), E.lhsCoeff i j ≠ 0) ∧
      (2 : ℝ) ^ 2 * uniformSize E ^ (2 * 2) < (rouOrderLcm E 0 : ℝ) := by
  let hζ := fun i : Fin 13 ↦
    exists_primRoot_of_prime (erratum3Primes_prime i) (erratum3Primes_ge_three i)
  let ζ : Fin 13 → AlgebraicClosure ℚ := fun i ↦ Classical.choose (hζ i)
  have hspec := fun i : Fin 13 ↦ Classical.choose_spec (hζ i)
  let E : ExpSystem 13 2 := {
    base := ζ
    base_ne_zero := fun i ↦ (hspec i).1
    base_ne_one := fun i ↦ (hspec i).2.1
    lhsCoord := fun _ j h ↦ if h.1 = 0 then (if j.1 = 0 then 1 else -1) else 0
    rhsCoord := fun _ _ ↦ 0
  }
  have hHom : E.IsHomogeneous := fun _ ↦ rfl
  have hSplit : E.IsSplitROU 0 := ⟨Nat.zero_le _, fun _ h ↦ by omega, fun i _ ↦ (hspec i).2.2.1⟩
  have hcoeff_ne : ∀ (i : Fin 13) (j : Fin 2), E.lhsCoeff i j ≠ 0 := fun i j ↦ by
    have hd_pos : 0 < (minpoly ℚ (E.base i)).natDegree := E.one_le_baseDeg i
    rw [ExpSystem.lhsCoeff_def, Finset.sum_eq_single ⟨0, hd_pos⟩
      (fun h _ hne ↦ by
        have h0 : h.1 ≠ 0 := fun hh ↦ hne (Fin.ext hh)
        simp [E, h0])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [E, ↓reduceIte, pow_zero, mul_one]
    fin_cases j <;> norm_num
  have hdeg_le : ∀ i : Fin 13, (minpoly ℚ (E.base i)).natDegree ≤ 42 := fun i ↦ by
    have hp := erratum3Primes_prime i; have hle := erratum3Primes_le i
    rw [← TauCeti.natDegree_primitiveMinpoly, (hspec i).2.2.2.2, natDegree_cyclotomic,
      Nat.totient_prime hp]
    omega
  have hfb_le : fixedBaseSize E ≤ 1700 := by
    rw [fixedBaseSize_def]
    have hrat1 : ratBitSize 1 = 2 := by
      rw [ratBitSize_def]; norm_num [Real.logb_self_eq_one]
    have hrat_le : ∀ q : ℚ, q = 1 ∨ q = -1 ∨ q = 0 → ratBitSize q ≤ 2 := by
      rintro q (rfl | rfl | rfl)
      · exact hrat1.le
      · rw [ratBitSize_neg, hrat1]
      · rw [ratBitSize_zero]; norm_num
    have heq_le : ∀ i : Fin 13,
        ((∑ j : Fin 2, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
          ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) ≤ 128 :=
      fun i ↦ by
      have hl : ∀ j : Fin 2,
          ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h) ≤ 43 :=
        fun j ↦ by
        have hd42 : ((minpoly ℚ (E.base i)).natDegree : ℝ) ≤ 42 := by exact_mod_cast hdeg_le i
        calc ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)
            ≤ ∑ _h : Fin (minpoly ℚ (E.base i)).natDegree,
                (if _h.1 = 0 then (2 : ℝ) else 1) := Finset.sum_le_sum fun h _ ↦ by
              dsimp only [E]; split_ifs with h0 hj0
              · exact hrat_le 1 (Or.inl rfl)
              · exact hrat_le (-1) (Or.inr (Or.inl rfl))
              · rw [ratBitSize_zero]
          _ ≤ 1 + ((minpoly ℚ (E.base i)).natDegree : ℝ) := by
              have hd_pos := E.one_le_baseDeg i
              have hsub : (∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
                  ((if h.1 = 0 then (2 : ℝ) else 1) - 1)) = 1 := by
                rw [Finset.sum_eq_single ⟨0, hd_pos⟩
                  (fun h _ hne ↦ by
                    have h0 : h.1 ≠ 0 := fun hh ↦ hne (Fin.ext hh); simp [h0])
                  (fun hm ↦ absurd (Finset.mem_univ _) hm)]
                norm_num
              have hsum1 : ∑ _h : Fin (minpoly ℚ (E.base i)).natDegree, (1 : ℝ) =
                  ((minpoly ℚ (E.base i)).natDegree : ℝ) := by simp
              rw [Finset.sum_sub_distrib, hsum1] at hsub; linarith
          _ ≤ 43 := by linarith
      have hr : ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h) ≤ 42 := by
        calc ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)
            = ((minpoly ℚ (E.base i)).natDegree : ℝ) := by simp [E, ratBitSize_zero]
          _ ≤ 42 := by exact_mod_cast hdeg_le i
      rw [Fin.sum_univ_two]; linarith [hl 0, hl 1]
    calc ∑ i : Fin 13, _ ≤ ∑ _i : Fin 13, (128 : ℝ) := Finset.sum_le_sum fun i _ ↦ heq_le i
      _ ≤ 1700 := by norm_num
  have hbp_le : ∑ i : Fin 13, basePolyBitSize (E.base i) ≤ 1150 := by
    have hi_le : ∀ i : Fin 13, basePolyBitSize (E.base i) ≤ 86 := fun i ↦ by
      have hp := erratum3Primes_prime i
      have hprim_eq := (hspec i).2.2.2.2
      have hcyc : cyclotomic (erratum3Primes i) ℤ =
          ∑ m ∈ Finset.range (erratum3Primes i), X ^ m :=
        @Polynomial.cyclotomic_prime ℤ _ (erratum3Primes i) ⟨hp⟩
      rw [basePolyBitSize_def, show E.base i = ζ i from rfl, hprim_eq]
      have hdeg_c : (cyclotomic (erratum3Primes i) ℤ).natDegree + 1 = erratum3Primes i := by
        rw [natDegree_cyclotomic, Nat.totient_prime hp]
        have := erratum3Primes_ge_three i; omega
      rw [hdeg_c]
      have hc_le : ∀ j ∈ Finset.range (erratum3Primes i),
          Real.logb 2 ((((cyclotomic (erratum3Primes i) ℤ).coeff j).natAbs : ℝ) + 2) ≤ 2 :=
        fun j hj ↦ by
          rw [hcyc, finsetSum_coeff]
          have hcj : (∑ m ∈ Finset.range (erratum3Primes i), (X ^ m : ℤ[X]).coeff j) = 1 := by
            rw [Finset.sum_eq_single j
              (fun m _ hne ↦ by
                rw [coeff_X_pow]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hne)
              (fun hm ↦ absurd hj hm), coeff_X_pow]
            simp
          rw [hcj]; simp only [Int.natAbs_one, Nat.cast_one]
          calc Real.logb 2 (1 + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
                (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
            _ = 2 := by
                rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
      calc ∑ j ∈ Finset.range (erratum3Primes i), _
          ≤ ∑ _j ∈ Finset.range (erratum3Primes i), (2 : ℝ) := Finset.sum_le_sum hc_le
        _ = 2 * (erratum3Primes i : ℝ) := by simp [mul_comm]
        _ ≤ 86 := by
            have : (erratum3Primes i : ℝ) ≤ 43 := by exact_mod_cast erratum3Primes_le i
            linarith
    calc ∑ i : Fin 13, basePolyBitSize (E.base i) ≤ ∑ _i : Fin 13, (86 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hi_le i
      _ ≤ 1150 := by norm_num
  have hU_le : uniformSize E ≤ 2850 := by rw [uniformSize_def]; linarith
  have hU_nn : 0 ≤ uniformSize E := by linarith [two_mul_eqs_le_uniformSize E]
  have hlcm_ge : 6541380665835015 ≤ rouOrderLcm E 0 := by
    have hdvd_all : ∀ i : Fin 13, erratum3Primes i ∣ rouOrderLcm E 0 := fun i ↦ by
      rw [← (hspec i).2.2.2.1]; exact orderOf_dvd_rouOrderLcm E i (Nat.zero_le _)
    have hprod_dvd : (∏ i : Fin 13, erratum3Primes i) ∣ rouOrderLcm E 0 := by
      have hcop_list : ∀ (a : Fin 13) (m : List (Fin 13)), a ∉ m →
          Nat.Coprime (erratum3Primes a) (m.map erratum3Primes).prod := fun a m hnm ↦ by
        induction m with
        | nil => simp
        | cons b m ihm =>
          rw [List.mem_cons, not_or] at hnm
          rw [List.map_cons, List.prod_cons]
          have hne : erratum3Primes a ≠ erratum3Primes b := fun heq ↦
            hnm.1 ((show Function.Injective erratum3Primes by decide) heq)
          have hcb : Nat.Coprime (erratum3Primes a) (erratum3Primes b) :=
            (erratum3Primes_prime a).coprime_iff_not_dvd.mpr fun hd ↦
              hne (((erratum3Primes_prime b).dvd_iff_eq (by
                have := erratum3Primes_ge_three a; omega)).mp hd).symm
          exact hcb.mul_right (ihm hnm.2)
      have hlist : ∀ l : List (Fin 13), l.Nodup →
          (l.map erratum3Primes).prod ∣ rouOrderLcm E 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hl
          rw [List.map_cons, List.prod_cons]
          exact (hcop_list a l hl.1).mul_dvd_of_dvd_of_dvd (hdvd_all a) (ih hl.2)
      have h := hlist (List.finRange 13) (List.nodup_finRange 13)
      rwa [← Fin.prod_univ_def] at h
    have hval : (∏ i : Fin 13, erratum3Primes i) = 6541380665835015 := by decide
    rw [hval] at hprod_dvd
    exact Nat.le_of_dvd (rouOrderLcm_pos_of_rou hSplit.2.2) hprod_dvd
  refine ⟨E, hHom, hSplit, hcoeff_ne, ?_⟩
  have hpow : (2 : ℝ) ^ 2 * uniformSize E ^ (2 * 2) ≤ 4 * (2850 : ℝ) ^ 4 := by
    calc (2 : ℝ) ^ 2 * uniformSize E ^ (2 * 2) = 4 * uniformSize E ^ 4 := by norm_num
      _ ≤ 4 * (2850 : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU_nn hU_le 4) (by norm_num)
  have hlcm_R : (6541380665835015 : ℝ) ≤ (rouOrderLcm E 0 : ℝ) := by exact_mod_cast hlcm_ge
  have hnum : 4 * (2850 : ℝ) ^ 4 < 6541380665835015 := by norm_num
  exact hpow.trans_lt (hnum.trans_le hlcm_R)

/-! ### Section 2: Cluster Shifting (`Lemma 5.1`) and Bounded Solutions (`Theorem 5.2`) -/

/-- **Lemma 5.1 (`le:shift-blocks3`, `main.tex:1146–1153`)**: if `E` is a homogeneous system, `x`
is a solution of `E`, and `𝒥` is a cluster structure for `x` with respect to
`E.nonROUSubsystem t`, then for any `β : Finset (Fin k) → ℤ`, shifting each `J ∈ 𝒥` by
`rouOrderLcm E t * β J` yields another solution of `E` with the same cluster structure `𝒥` on
`E.nonROUSubsystem t`. -/
theorem isSolution_add_rouOrderLcm_mul_clusterDelta {s k t : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) {x : Fin k → ℤ} (hx : E.IsSolution x)
    {𝒥 : Finset (Finset (Fin k))} (h𝒥 : (E.nonROUSubsystem t).IsClusterStructure x 𝒥)
    (β : Finset (Fin k) → ℤ) :
    let N := (rouOrderLcm E t : ℤ)
    let x' := fun j ↦ x j + ∑ J ∈ 𝒥, (N * β J) * blockDelta J j
    E.IsSolution x' ∧ (E.nonROUSubsystem t).IsClusterStructure x' 𝒥 := by
  intro N x'
  have hcl' : (E.nonROUSubsystem t).IsClusterStructure x' 𝒥 :=
    isClusterStructure_add_sum_clusterDelta h𝒥 (fun J ↦ N * β J)
  have hsub_hom : (E.nonROUSubsystem t).IsHomogeneous := fun r ↦
    hHom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  have hsub_sol := isSolution_add_sum_clusterDelta hsub_hom h𝒥 (fun J ↦ N * β J)
  refine ⟨(ExpSystem.isSolution_iff E x').mpr fun i ↦ ?_, hcl'⟩
  by_cases hit : i.1 < t
  · have hmin : i.1 < min t s := Nat.lt_min.mpr ⟨hit, i.2⟩
    exact (ExpSystem.isSolution_iff (E.nonROUSubsystem t) x').mp hsub_sol ⟨i.1, hmin⟩
  · have hti : t ≤ i.1 := not_lt.mp hit
    have hdvd : (orderOf (E.base i) : ℤ) ∣ N :=
      Int.ofNat_dvd.mpr (orderOf_dvd_rouOrderLcm E i hti)
    have hpow1 : (E.base i) ^ (orderOf (E.base i) : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    have hpowN : (E.base i) ^ N = 1 := by
      rcases hdvd with ⟨q, hq⟩; rw [hq, zpow_mul, hpow1, one_zpow]
    have hsum_eq : ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (x' j) =
        ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hfactor : ∑ J ∈ 𝒥, (N * β J) * blockDelta J j =
          N * ∑ J ∈ 𝒥, β J * blockDelta J j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
      dsimp only [x']
      rw [hfactor, zpow_add₀ (E.base_ne_zero i), zpow_mul, hpowN, one_zpow, mul_one]
    rw [hsum_eq]
    exact (ExpSystem.isSolution_iff E x).mp hx i

/-- **Theorem 5.2 (`th:non-homogeneous-system-with-1`, `main.tex:1156–1169`)**: if a homogeneous
system `E` satisfying `E.IsSplitROU t` has a solution `y` with `E.nonROUSubsystem t`-cluster
structure `𝒥`, then `E` has a solution `x` in the `N_E`-shift coset of `(y, 𝒥)` (hence with the
same cluster structure `𝒥`) satisfying
`0 ≤ x j < rouOrderLcm E t + maxSpanSys (E.nonROUSubsystem t)` for all `j : Fin k`. -/
theorem exists_bounded_solution_of_isSplitROU_with_cluster {s k t : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hSplit : E.IsSplitROU t) {y : Fin k → ℤ} (hy : E.IsSolution y)
    {𝒥 : Finset (Finset (Fin k))} (h𝒥 : (E.nonROUSubsystem t).IsClusterStructure y 𝒥) :
    ∃ β : Finset (Fin k) → ℤ,
      let x := fun j ↦ y j + ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J j
      E.IsSolution x ∧ (E.nonROUSubsystem t).IsClusterStructure x 𝒥 ∧
        ∀ j : Fin k, 0 ≤ x j ∧
          x j < (rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ) := by
  classical
  let N : ℤ := (rouOrderLcm E t : ℤ)
  have hN_pos : 0 < N := Int.natCast_pos.mpr (rouOrderLcm_pos_of_rou hSplit.2.2)
  let β : Finset (Fin k) → ℤ := fun J ↦
    if hJ : J ∈ 𝒥 then -(((blockSet y J).min' ((h𝒥.1 J hJ).1.image y)) / N) else 0
  obtain ⟨hsol, hcl⟩ := isSolution_add_rouOrderLcm_mul_clusterDelta hHom hy h𝒥 β
  refine ⟨β, hsol, hcl, fun j ↦ ?_⟩
  obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.mp (h𝒥.2.2.symm ▸ Finset.mem_univ j)
  change j ∈ J at hjJ
  have hsum : ∑ J' ∈ 𝒥, (N * β J') * blockDelta J' j = N * β J := by
    rw [Finset.sum_eq_single J
      (fun J' hJ' hne ↦ by
        have hnj : j ∉ J' := Finset.disjoint_right.mp (h𝒥.2.1 hJ' hJ hne) hjJ
        rw [blockDelta_def]; simp only [hnj, ↓reduceIte, mul_zero])
      (fun hm ↦ absurd hJ hm), blockDelta_def]
    simp only [hjJ, ↓reduceIte, mul_one]
  set mJ := (blockSet y J).min' ((h𝒥.1 J hJ).1.image y)
  have hβJ : β J = -(mJ / N) := by dsimp only [β]; split_ifs; rfl
  have hdiv : N * (mJ / N) + mJ % N = mJ := Int.mul_ediv_add_emod mJ N
  have hmod_nn : 0 ≤ mJ % N := Int.emod_nonneg mJ hN_pos.ne'
  have hmod_lt : mJ % N < N := Int.emod_lt_of_pos mJ hN_pos
  have hmem : y j ∈ blockSet y J := Finset.mem_image_of_mem y hjJ
  have hmin_le : mJ ≤ y j := Finset.min'_le _ _ hmem
  have hle_max : y j ≤ (blockSet y J).max' ((h𝒥.1 J hJ).1.image y) := Finset.le_max' _ _ hmem
  have hsub_hom : (E.nonROUSubsystem t).IsHomogeneous := fun r ↦
    hHom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  have hsub_pure : (E.nonROUSubsystem t).IsPureNonROU := fun r ↦
    hSplit.2.1 ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
      (lt_of_lt_of_le r.2 (Nat.min_le_left t s))
  have hsub_sol : (E.nonROUSubsystem t).IsSolution y := fun r ↦
    hy ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  have hspan_le : blockSpan y J (h𝒥.1 J hJ).1 ≤ maxSpanSys (E.nonROUSubsystem t) := by
    rw [maxSpanSys_def]
    exact le_csSup (bddAbove_maxSpanSys_set _ hsub_hom hsub_pure)
      ⟨y, J, (h𝒥.1 J hJ).1, hsub_sol, h𝒥.1 J hJ, rfl⟩
  have hsp : ((blockSpan y J (h𝒥.1 J hJ).1 : ℕ) : ℤ) =
      (blockSet y J).max' ((h𝒥.1 J hJ).1.image y) - mJ := by
    rw [blockSpan_def]; exact Int.toNat_of_nonneg (sub_nonneg.mpr (le_trans hmin_le hle_max))
  have hspan_z : (blockSet y J).max' ((h𝒥.1 J hJ).1.image y) - mJ ≤
      (maxSpanSys (E.nonROUSubsystem t) : ℤ) := by
    rw [← hsp]; exact_mod_cast hspan_le
  have hmul_neg : N * -(mJ / N) = -(N * (mJ / N)) := mul_neg N (mJ / N)
  dsimp only
  rw [hsum, hβJ, hmul_neg]
  change 0 ≤ y j + -(N * (mJ / N)) ∧
    y j + -(N * (mJ / N)) < N + (maxSpanSys (E.nonROUSubsystem t) : ℤ)
  exact ⟨by omega, by omega⟩

/-- **Theorem 5.2 (`th:non-homogeneous-system-with-1`, existential form)**: if a homogeneous
system `E` with `E.IsSplitROU t` has a solution, then it admits a solution `x` satisfying
`0 ≤ x j < rouOrderLcm E t + maxSpanSys (E.nonROUSubsystem t)`. -/
theorem exists_bounded_solution_of_isSplitROU {s k t : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hSplit : E.IsSplitROU t) (hHas : E.HasSolution) :
    ∃ x : Fin k → ℤ, E.IsSolution x ∧
      ∀ j : Fin k, 0 ≤ x j ∧
        x j < (rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ) := by
  obtain ⟨y, hy⟩ := hHas
  have hsub_hom : (E.nonROUSubsystem t).IsHomogeneous := fun r ↦
    hHom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  have hsub_sol : (E.nonROUSubsystem t).IsSolution y := fun r ↦
    hy ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
  obtain ⟨𝒥, h𝒥⟩ := exists_isClusterStructure_of_isSolution hsub_hom hsub_sol
  obtain ⟨β, hx, _, hbd⟩ := exists_bounded_solution_of_isSplitROU_with_cluster hHom hSplit hy h𝒥
  exact ⟨_, hx, hbd⟩

/-! ### Section 3: Equation Permutation, Homogenization, and General Witness Bounds -/

/-- Reindex the equations of `E : ExpSystem s k` by a permutation `σ : Equiv.Perm (Fin s)`. -/
@[expose] def ExpSystem.reindexEqs {s k : ℕ} (E : ExpSystem s k) (σ : Equiv.Perm (Fin s)) :
    ExpSystem s k where
  base i := E.base (σ i)
  base_ne_zero i := E.base_ne_zero (σ i)
  base_ne_one i := E.base_ne_one (σ i)
  lhsCoord i := E.lhsCoord (σ i)
  rhsCoord i := E.rhsCoord (σ i)

theorem ExpSystem.reindexEqs_isSolution_iff {s k : ℕ} (E : ExpSystem s k)
    (σ : Equiv.Perm (Fin s)) (x : Fin k → ℤ) :
    (E.reindexEqs σ).IsSolution x ↔ E.IsSolution x := by
  have hl : ∀ i j, (E.reindexEqs σ).lhsCoeff i j = E.lhsCoeff (σ i) j := fun _ _ ↦ rfl
  have hr : ∀ i, (E.reindexEqs σ).rhsCoeff i = E.rhsCoeff (σ i) := fun _ ↦ rfl
  have hb : ∀ i, (E.reindexEqs σ).base i = E.base (σ i) := fun _ ↦ rfl
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (σ i)⟩
  have hi := h (σ.symm i)
  simp only [hl, hr, hb, Equiv.apply_symm_apply] at hi
  exact hi

theorem uniformSize_reindexEqs {s k : ℕ} (E : ExpSystem s k) (σ : Equiv.Perm (Fin s)) :
    uniformSize (E.reindexEqs σ) = uniformSize E := by
  rw [uniformSize_def, uniformSize_def, fixedBaseSize_def, fixedBaseSize_def]
  congr 1
  · exact Equiv.sum_comp σ fun i ↦
      (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
        ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)
  · exact Equiv.sum_comp σ fun i ↦ basePolyBitSize (E.base i)

/-- Every system `E : ExpSystem s k` can be reindexed by some `σ : Equiv.Perm (Fin s)` so that
`(E.reindexEqs σ).IsSplitROU t` holds for `t` equal to the number of non-root-of-unity bases. -/
theorem exists_perm_isSplitROU {s k : ℕ} (E : ExpSystem s k) :
    ∃ (t : ℕ) (σ : Equiv.Perm (Fin s)), (E.reindexEqs σ).IsSplitROU t := by
  classical
  let S₁ := (Finset.univ : Finset (Fin s)).filter fun i ↦ ¬IsOfFinOrder (E.base i)
  let S₂ := (Finset.univ : Finset (Fin s)).filter fun i ↦ IsOfFinOrder (E.base i)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : IsOfFinOrder (E.base i) <;> simp [h]
  have hcard : S₁.card + S₂.card = s := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  let e₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
  let e₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
  let eSum : S₁ ⊕ S₂ ≃ Fin s :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ S₁ then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ i)).resolve_left hi⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hni : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
          simp [hni]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let σ : Equiv.Perm (Fin s) :=
    ((finCongr hcard.symm).trans finSumFinEquiv.symm).trans ((e₁.sumCongr e₂).trans eSum)
  refine ⟨S₁.card, σ, ⟨by omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hcast : finSumFinEquiv.symm (finCongr hcard.symm i) = Sum.inl ⟨i.1, hi⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; ext; rfl
    have hmem : σ i ∈ S₁ := by
      dsimp only [σ, Equiv.trans_apply]; rw [hcast]; exact (e₁ ⟨i.1, hi⟩).2
    exact (Finset.mem_filter.mp hmem).2
  · have hcast : finSumFinEquiv.symm (finCongr hcard.symm i) =
        Sum.inr ⟨i.1 - S₁.card, by omega⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply, Fin.val_cast]
      omega
    have hmem : σ i ∈ S₂ := by
      dsimp only [σ, Equiv.trans_apply]; rw [hcast]; exact (e₂ ⟨i.1 - S₁.card, by omega⟩).2
    exact (Finset.mem_filter.mp hmem).2

private lemma uniformSize_nonROUSubsystem_le {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    uniformSize (E.nonROUSubsystem t) ≤ uniformSize E := by
  rw [uniformSize_def, uniformSize_def, fixedBaseSize_def, fixedBaseSize_def]
  let emb : Fin (min t s) ↪ Fin s :=
    ⟨fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩,
      fun a b h ↦ Fin.ext (by simpa using h)⟩
  have hmap_le : ∀ (f : Fin s → ℝ), (∀ i, 0 ≤ f i) →
      (∑ r : Fin (min t s), f (emb r)) ≤ ∑ i : Fin s, f i := fun f hf ↦ by
    rw [← Finset.sum_map Finset.univ emb f]
    exact Finset.sum_le_univ_sum_of_nonneg hf
  have hfb := hmap_le (fun i ↦
    (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) +
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h))
    (fun _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        zero_le_one.trans (one_le_ratBitSize _))
      (Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)))
  have hbp := hmap_le (fun i ↦ basePolyBitSize (E.base i)) fun i ↦
    le_trans (Nat.cast_nonneg _) (natDegree_lt_basePolyBitSize (E.base i)).le
  exact add_le_add hfb hbp

private lemma exp_witness_arith (c₀ u : ℕ) :
    8 * u ^ 2 + 1 ≤ (c₀ + 32) * (u + 1) ^ 2 ∧
      c₀ + 20 * (u + 1) + 1 ≤ (c₀ + 32) * (u + 1) ^ 2 := by
  have hu2 : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
  have h1 : (c₀ + 32) * (u + 1) ^ 2 =
      c₀ * (u + 1) ^ 2 + 32 * u ^ 2 + 64 * u + 32 := by ring
  have hc_ge : c₀ ≤ c₀ * (u + 1) ^ 2 :=
    Nat.le_mul_of_pos_right c₀ (by positivity)
  omega

theorem dehomogenize_isSolution {s k : ℕ} {E : ExpSystem s k} {y : Fin (k + 1) → ℤ}
    (hy : E.homogenize.IsSolution y) :
    E.IsSolution (fun j ↦ y j.succ - y 0) := by
  intro i
  have hyi := hy i
  rw [Fin.sum_univ_succ] at hyi
  simp only [ExpSystem.homogenize_lhsCoeff_zero, ExpSystem.homogenize_lhsCoeff_succ,
    ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous E.homogenize_isHomogeneous i] at hyi
  have hbase0 : E.base i ≠ 0 := E.base_ne_zero i
  have hmul : (∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ - y 0)) * (E.base i) ^ (y 0) =
      E.rhsCoeff i * (E.base i) ^ (y 0) := by
    calc (∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ - y 0)) * (E.base i) ^ (y 0)
        = ∑ j : Fin k, E.lhsCoeff i j * ((E.base i) ^ (y j.succ - y 0) * (E.base i) ^ (y 0)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← zpow_add₀ hbase0, sub_add_cancel]
      _ = E.rhsCoeff i * (E.base i) ^ (y 0) := by
            have hyi' : -E.rhsCoeff i * (E.base i) ^ (y 0) +
                ∑ j : Fin k, E.lhsCoeff i j * (E.base i) ^ (y j.succ) = 0 := hyi
            linear_combination hyi'
  exact mul_right_cancel₀ (zpow_ne_zero (y 0) hbase0) hmul

/-- **General Exponential Witness Bound (`§5.1–§5.2`)**: there is a universal constant `C_sol : ℕ`
such that every solvable system `E : ExpSystem s k` (arbitrary bases, homogeneous or not) admits a
solution `x : Fin k → ℤ` with `(x j).natAbs < 2 ^ (C_sol * (Nat.ceil (uniformSize E) + 1) ^ 2)`. -/
theorem exists_exp_bounded_solution_general :
    ∃ C_sol : ℕ, ∀ {s k : ℕ} (E : ExpSystem s k), E.HasSolution →
      ∃ x : Fin k → ℤ, E.IsSolution x ∧
        ∀ j : Fin k, (x j).natAbs < 2 ^ (C_sol * (Nat.ceil (uniformSize E) + 1) ^ 2) := by
  obtain ⟨C₀, _, hspan_poly⟩ := maxSpanSys_le_poly_uniformSize
  let c₀ := Nat.ceil C₀ + 1
  refine ⟨c₀ + 32, fun {s k} E hHas ↦ ?_⟩
  obtain ⟨t, σ, hSplit⟩ := exists_perm_isSplitROU E.homogenize
  let E' := E.homogenize.reindexEqs σ
  have hE'_hom : E'.IsHomogeneous := fun i ↦ E.homogenize_isHomogeneous (σ i)
  have hE'_has : E'.HasSolution := by
    obtain ⟨y, hy⟩ := (E.homogenize_hasSolution_iff).mp hHas
    exact ⟨y, (E.homogenize.reindexEqs_isSolution_iff σ y).mpr hy⟩
  obtain ⟨y, hy_sol, hy_bd⟩ := exists_bounded_solution_of_isSplitROU hE'_hom hSplit hE'_has
  have hx_sol : E.IsSolution (fun j ↦ y j.succ - y 0) :=
    dehomogenize_isSolution ((E.homogenize.reindexEqs_isSolution_iff σ y).mp hy_sol)
  set u := Nat.ceil (uniformSize E)
  have hU_le : uniformSize E ≤ (u : ℝ) := Nat.le_ceil _
  have hU_E' : uniformSize E' ≤ 2 * (u : ℝ) := by
    rw [uniformSize_reindexEqs, uniformSize_homogenize]
    have hle : ∑ i : Fin s, (E.baseDeg i : ℝ) ≤ ∑ i : Fin s, basePolyBitSize (E.base i) :=
      Finset.sum_le_sum fun i _ ↦ (natDegree_lt_basePolyBitSize (E.base i)).le
    linarith [uniformSize_def E, zero_le_fixedBaseSize E]
  have hN_le : rouOrderLcm E' t ≤ 2 ^ (8 * u ^ 2) := by
    have hlog := logb_rouOrderLcm_le_two_mul_uniformSize_sq hSplit.2.2
    have hU_E'_nn : 0 ≤ uniformSize E' := by linarith [two_mul_eqs_le_uniformSize E']
    have hsq : 2 * uniformSize E' ^ 2 ≤ ((8 * u ^ 2 : ℕ) : ℝ) := by
      have hpow2 : uniformSize E' ^ 2 ≤ (2 * (u : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hU_E'_nn hU_E' 2
      have hrew : (2 : ℝ) * (2 * (u : ℝ)) ^ 2 = ((8 * u ^ 2 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hpos : (0 : ℝ) < rouOrderLcm E' t := by exact_mod_cast rouOrderLcm_pos_of_rou hSplit.2.2
    have hrpow : (rouOrderLcm E' t : ℝ) ≤ (2 : ℝ) ^ (8 * u ^ 2 : ℕ) := by
      calc (rouOrderLcm E' t : ℝ)
          = (2 : ℝ) ^ Real.logb 2 (rouOrderLcm E' t : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
        _ ≤ (2 : ℝ) ^ ((8 * u ^ 2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlog.trans hsq)
        _ = (2 : ℝ) ^ (8 * u ^ 2 : ℕ) := Real.rpow_natCast 2 _
    exact_mod_cast hrpow
  have hM_le : maxSpanSys (E'.nonROUSubsystem t) ≤ 2 ^ (c₀ + 20 * (u + 1)) := by
    have hsub_hom : (E'.nonROUSubsystem t).IsHomogeneous := fun r ↦
      hE'_hom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
    have hsub_pure : (E'.nonROUSubsystem t).IsPureNonROU := fun r ↦
      hSplit.2.1 ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
        (lt_of_lt_of_le r.2 (Nat.min_le_left t s))
    have hsp := hspan_poly (E'.nonROUSubsystem t) hsub_hom hsub_pure
    have hsub_U : uniformSize (E'.nonROUSubsystem t) + 1 ≤ ((2 * (u + 1) : ℕ) : ℝ) := by
      have := uniformSize_nonROUSubsystem_le E' t
      push_cast; linarith
    have hsub_nn : 0 ≤ uniformSize (E'.nonROUSubsystem t) + 1 := by
      linarith [two_mul_eqs_le_uniformSize (E'.nonROUSubsystem t)]
    have hc₀_le : C₀ ≤ (c₀ : ℝ) := by
      dsimp only [c₀]; push_cast; linarith [Nat.le_ceil C₀]
    have hsp_nat : maxSpanSys (E'.nonROUSubsystem t) ≤ c₀ * (2 * (u + 1)) ^ 10 := by
      have hR : (maxSpanSys (E'.nonROUSubsystem t) : ℝ) ≤ (c₀ * (2 * (u + 1)) ^ 10 : ℕ) := by
        calc (maxSpanSys (E'.nonROUSubsystem t) : ℝ)
            ≤ C₀ * (uniformSize (E'.nonROUSubsystem t) + 1) ^ 10 := hsp
          _ ≤ (c₀ : ℝ) * ((2 * (u + 1) : ℕ) : ℝ) ^ 10 :=
              mul_le_mul hc₀_le (pow_le_pow_left₀ hsub_nn hsub_U 10) (by positivity) (by positivity)
          _ = _ := by push_cast; rfl
      exact_mod_cast hR
    have hc_pow : c₀ ≤ 2 ^ c₀ := (Nat.lt_two_pow_self (n := c₀)).le
    have hu_pow : 2 * (u + 1) ≤ 2 ^ (2 * (u + 1)) := (Nat.lt_two_pow_self (n := 2 * (u + 1))).le
    calc maxSpanSys (E'.nonROUSubsystem t)
        ≤ c₀ * (2 * (u + 1)) ^ 10 := hsp_nat
      _ ≤ 2 ^ c₀ * (2 ^ (2 * (u + 1))) ^ 10 :=
          Nat.mul_le_mul hc_pow (Nat.pow_le_pow_left hu_pow 10)
      _ = 2 ^ (c₀ + 20 * (u + 1)) := by
          rw [← pow_mul, ← pow_add]
          exact congrArg (2 ^ ·) (by ring)
  obtain ⟨he1, he2⟩ := exp_witness_arith c₀ u
  have hsum_pow : rouOrderLcm E' t + maxSpanSys (E'.nonROUSubsystem t) ≤
      2 ^ ((c₀ + 32) * (u + 1) ^ 2) := by
    let E_exp := (c₀ + 32) * (u + 1) ^ 2
    have hp1 : rouOrderLcm E' t ≤ 2 ^ (E_exp - 1) :=
      hN_le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E_exp]; omega))
    have hp2 : maxSpanSys (E'.nonROUSubsystem t) ≤ 2 ^ (E_exp - 1) :=
      hM_le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E_exp]; omega))
    have hpos : 1 ≤ E_exp := by dsimp only [E_exp]; omega
    calc rouOrderLcm E' t + maxSpanSys (E'.nonROUSubsystem t)
        ≤ 2 ^ (E_exp - 1) + 2 ^ (E_exp - 1) := Nat.add_le_add hp1 hp2
      _ = 2 ^ E_exp := by
          conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          omega
  refine ⟨fun j ↦ y j.succ - y 0, hx_sol, fun j ↦ ?_⟩
  obtain ⟨hyj0, hyjB⟩ := hy_bd j.succ
  obtain ⟨hy00, hy0B⟩ := hy_bd 0
  have habs_lt : (y j.succ - y 0).natAbs <
      rouOrderLcm E' t + maxSpanSys (E'.nonROUSubsystem t) := by omega
  exact habs_lt.trans_le hsum_pow

/-! ### Section 4: $\mathrm{NP}$-Membership and $\mathrm{NP}$-Completeness Corollaries (§2–§5) -/

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hr
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private lemma length_encodeBinaryIntList_ofFn_le {k B : ℕ} {x : Fin k → ℤ}
    (hB : ∀ j : Fin k, (x j).natAbs < 2 ^ B) :
    (encodeBinaryIntList (List.ofFn x)).length ≤ k * (2 * B + 4) := by
  have hl : ∀ z ∈ List.ofFn x, (encodeBinaryInt z).length ≤ B + 1 := fun z hz ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    rw [length_encodeBinaryInt]
    exact Nat.add_le_add_right (length_encodeBinaryNat_le_of_lt_two_pow _ _ (hB j)) 1
  rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map, List.length_map,
    List.length_ofFn]
  have hsum : ∀ l : List ℤ, (∀ z ∈ l, (encodeBinaryInt z).length ≤ B + 1) →
      (l.map (List.length ∘ encodeBinaryInt)).sum ≤ l.length * (B + 1) := fun l h ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons]
      have ha := h a (List.mem_cons.mpr (Or.inl rfl))
      have hl' := ih fun z hz ↦ h z (List.mem_cons.mpr (Or.inr hz))
      nlinarith
  have := hsum (List.ofFn x) hl
  rw [List.length_ofFn] at this
  nlinarith

private lemma length_encodeBinaryIntList_rawBasePolySlice_le {s k : ℕ} {E : ExpSystem s k}
    {inp : RawExpSystemInput} (henc : inp.Encodes E) (i : Fin s) :
    (encodeBinaryIntList (rawBasePolySlice inp.toIntList i.1)).length ≤
      (encodeRawExpSystem inp).length := by
  have hslice : rawBasePolySlice inp.toIntList i.1 ∈ inp.basePolyCoeffs := by
    rw [rawBasePolySlice_eq_of_encodes henc i, henc.2.2.1]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hsub : ∀ (cs : List ℤ) (l : List (List ℤ)), cs ∈ l →
      (encodeBinaryIntList cs).length ≤
        (encodeBinaryIntList (l.flatMap fun c ↦ (c.length : ℤ) :: c)).length := by
    intro cs l hmem
    induction l with
    | nil => cases hmem
    | cons a l ih =>
      rw [List.flatMap_cons, encodeBinaryIntList_append, encodeBinaryIntList_cons,
        List.length_append, List.length_append]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · have := ih hmem'; omega
  have h1 := hsub _ _ hslice
  have htoInt0 : ∀ inp' : RawExpSystemInput, inp'.toIntList =
      [(inp'.numEqs : ℤ), (inp'.numVars : ℤ), (inp'.basePolyCoeffs.length : ℤ)] ++
        inp'.basePolyCoeffs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
        [(inp'.lhsCoords.length : ℤ)] ++
        inp'.lhsCoords.flatMap (fun row ↦ (row.length : ℤ) :: row.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++
        [(inp'.rhsCoords.length : ℤ)] ++
        inp'.rhsCoords.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) := fun _ ↦ rfl
  have htoInt : inp.toIntList =
      [(inp.numEqs : ℤ), (inp.numVars : ℤ), (inp.basePolyCoeffs.length : ℤ)] ++
        inp.basePolyCoeffs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
        ([(inp.lhsCoords.length : ℤ)] ++
          inp.lhsCoords.flatMap (fun row ↦ (row.length : ℤ) :: row.flatMap (fun vec ↦
            (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++
          [(inp.rhsCoords.length : ℤ)] ++
          inp.rhsCoords.flatMap (fun vec ↦
            (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) := by
    rw [htoInt0 inp]; simp only [List.append_assoc]
  conv_rhs =>
    rw [encodeRawExpSystem_def, htoInt, encodeBinaryIntList_append, encodeBinaryIntList_append,
      List.length_append, List.length_append]
  omega

private lemma numEqs_and_numVars_le_length {s k : ℕ} {E : ExpSystem s k}
    {inp : RawExpSystemInput} (henc : inp.Encodes E) :
    s ≤ (encodeRawExpSystem inp).length ∧ (0 < s → k ≤ (encodeRawExpSystem inp).length) := by
  have htoInt : ∀ inp' : RawExpSystemInput, inp'.toIntList =
      [(inp'.numEqs : ℤ), (inp'.numVars : ℤ), (inp'.basePolyCoeffs.length : ℤ)] ++
        inp'.basePolyCoeffs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
        [(inp'.lhsCoords.length : ℤ)] ++
        inp'.lhsCoords.flatMap (fun row ↦ (row.length : ℤ) :: row.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++
        [(inp'.rhsCoords.length : ℤ)] ++
        inp'.rhsCoords.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) := fun _ ↦ rfl
  have hflat_ge : ∀ {α : Type} (l : List (List α)) (f : List α → List ℤ),
      (∀ x : List α, 1 ≤ (f x).length) → l.length ≤ (l.flatMap f).length := by
    intro α l f hf
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := hf a; omega
  have hlen_le := length_le_length_encodeBinaryIntList inp.toIntList
  rw [← encodeRawExpSystem_def] at hlen_le
  have hs_le : s ≤ inp.toIntList.length := by
    have hb : inp.basePolyCoeffs.length = s := by rw [henc.2.2.1]; simp
    have h1 : inp.basePolyCoeffs.length ≤
        (inp.basePolyCoeffs.flatMap fun cs ↦ (cs.length : ℤ) :: cs).length :=
      hflat_ge inp.basePolyCoeffs (fun cs ↦ (cs.length : ℤ) :: cs) fun _ ↦ by
        rw [List.length_cons]; omega
    rw [htoInt inp]
    simp only [List.length_append]
    omega
  refine ⟨hs_le.trans hlen_le, fun hs_pos ↦ ?_⟩
  have hk_le : k ≤ inp.toIntList.length := by
    have hlhs := henc.2.2.2.1
    have hlen_lhs : inp.lhsCoords.length = s := by rw [hlhs]; simp
    rcases hcons : inp.lhsCoords with _ | ⟨row0, rest⟩
    · rw [hcons] at hlen_lhs; simp at hlen_lhs; omega
    · have hk0 : row0.length = k := by
        have hget : inp.lhsCoords[0]'(by rw [hcons]; simp) =
            ((List.finRange s).map fun i ↦
              (List.finRange k).map fun j ↦
                (List.finRange (minpoly ℚ (E.base i)).natDegree).map fun h ↦
                  ((E.lhsCoord i j h).num, ((E.lhsCoord i j h).den : ℤ)))[0]'(by simp [hs_pos]) :=
          by simp only [hlhs]
        have hr0 : inp.lhsCoords[0]'(by rw [hcons]; simp) = row0 := by simp [hcons]
        rw [← hr0, hget]; simp
      have hrow_ge : row0.length ≤
          (row0.flatMap fun vec ↦ (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]).length :=
        hflat_ge row0 (fun vec ↦ (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]) fun _ ↦ by
          rw [List.length_cons]; omega
      rw [htoInt inp, hcons, List.flatMap_cons]
      simp only [List.length_append, List.length_cons]
      omega
  exact hk_le.trans hlen_le

private lemma computableInPolyTime_candRawInput :
    ComputableInPolyTime encodeBinaryIntList encodeRawExpSystem candRawInput := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_encode_candRawInput with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

/-- Equisolvability of any two systems sharing the same raw encoding `inp` (an immediate corollary
of `checkExpSystemSol_eq_true_iff`). -/
theorem hasSolution_iff_of_encodes_same {s₁ k₁ s₂ k₂ : ℕ} {E₁ : ExpSystem s₁ k₁}
    {E₂ : ExpSystem s₂ k₂} {inp : RawExpSystemInput} (h₁ : inp.Encodes E₁)
    (h₂ : inp.Encodes E₂) : E₁.HasSolution ↔ E₂.HasSolution := by
  have hk : k₁ = k₂ := h₁.2.1.symm.trans h₂.2.1
  subst hk
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, (checkExpSystemSol_eq_true_iff h₂ z).mp
      ((checkExpSystemSol_eq_true_iff h₁ z).mpr hz)⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, (checkExpSystemSol_eq_true_iff h₁ z).mp
      ((checkExpSystemSol_eq_true_iff h₂ z).mpr hz)⟩⟩

/-- **Corollary 2.2 (Part 2, $\mathrm{NP}$-membership, zero megatheorems)**: for every root of
unity `α ∈ ℚ̄ \ {0, 1}`, `fixedBaseSingleEqLanguage α` belongs to `InNP id` under standard Lean
axioms alone (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem fixedBaseSingleEqLanguage_inNP_of_isOfFinOrder {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (hROU : IsOfFinOrder α) :
    InNP (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) := by
  let idB : List Bool → List Bool := id
  let B := (encodeBinaryNat (orderOf α)).length
  let q : Polynomial ℕ := Polynomial.X * Polynomial.C (2 * B + 4)
  let V : List Bool × List Bool → Bool := fun p ↦
    isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ α) p.1 &&
      checkExpSystemSol (candRawInput (decodeBinaryIntList p.1)) (decodeBinaryIntList p.2)
  have hV : ComputableInPolyTime (encodeProdList idB idB) encodeBool V := by
    have h1 := (computableInPolyTime_fst idB idB).comp
      (computableInPolyTime_isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ α))
    have hinp := ((computableInPolyTime_fst idB idB).comp
      computableInPolyTime_decodeBinaryIntList).comp computableInPolyTime_candRawInput
    have hzs := (computableInPolyTime_snd idB idB).comp
      computableInPolyTime_decodeBinaryIntList
    exact (h1.and ((hinp.prodMk hzs).comp computableInPolyTime_checkExpSystemSol)).of_eq
      fun ⟨_, _⟩ ↦ rfl
  refine inNP_iff.mpr ⟨q, V, hV, fun bs ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨k, E, inp, hbase, henc, rfl, hHas⟩
    have hbaseVec : E.base = (fun _ : Fin 1 ↦ α) := funext fun i ↦ by
      rw [Subsingleton.elim i 0]; exact hbase
    have hwf : isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ α) (encodeRawExpSystem inp) = true :=
      (isWellFormedFixedBaseBytes_eq_true_iff _ (fun _ ↦ hα0) (fun _ ↦ hα1) _).mpr
        ⟨k, E, inp, hbaseVec, henc, rfl⟩
    obtain ⟨x, hx, hbd⟩ := (exists_bounded_solution_of_isOfFinOrder (hbase ▸ hROU)).mp hHas
    have hx_pow : ∀ j : Fin k, (x j).natAbs < 2 ^ B := fun j ↦ by
      have ⟨h0, hlt⟩ := hbd j; rw [hbase] at hlt
      have hnat : (x j).natAbs < orderOf α := by omega
      exact hnat.trans (lt_two_pow_length_encodeBinaryNat (orderOf α))
    have hk_le : k ≤ (encodeRawExpSystem inp).length :=
      (numEqs_and_numVars_le_length henc).2 Nat.one_pos
    refine ⟨encodeBinaryIntList (List.ofFn x), ?_, ?_⟩
    · simp only [id_eq, q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact (length_encodeBinaryIntList_ofFn_le hx_pow).trans (Nat.mul_le_mul_right _ hk_le)
    · dsimp only [V]
      rw [hwf, Bool.true_and, encodeRawExpSystem_def, decodeBinaryIntList_encodeBinaryIntList,
        candRawInput_eq_of_encodes henc, decodeBinaryIntList_encodeBinaryIntList]
      exact (checkExpSystemSol_eq_true_iff henc x).mpr hx
  · rintro ⟨w, _, hVw⟩
    dsimp only [V] at hVw
    rw [Bool.and_eq_true] at hVw
    obtain ⟨k, E, inp, hbaseVec, henc, rfl⟩ :=
      (isWellFormedFixedBaseBytes_eq_true_iff _ (fun _ ↦ hα0) (fun _ ↦ hα1) bs).mp hVw.1
    rw [encodeRawExpSystem_def, decodeBinaryIntList_encodeBinaryIntList,
      candRawInput_eq_of_encodes henc] at hVw
    have hsol := (checkExpSystemSol_eq_true_iff_list henc (decodeBinaryIntList w)).mp hVw.2
    exact ⟨k, E, inp, congrFun hbaseVec 0, henc, rfl, _, hsol.2⟩

/-- **Corollary 2.2 (`pr:ROU`, full $\mathrm{NP}$-completeness, zero megatheorems)**: for every
root of unity `α ∈ ℚ̄ \ {0, 1}`, `fixedBaseSingleEqLanguage α` is $\mathrm{NP}$-complete under
standard Lean axioms alone. -/
theorem fixedBaseSingleEqLanguage_isNPComplete_of_isOfFinOrder {α : AlgebraicClosure ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hROU : IsOfFinOrder α) :
    IsNPComplete (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) :=
  isNPComplete_iff.mpr ⟨fixedBaseSingleEqLanguage_inNP_of_isOfFinOrder hα0 hα1 hROU,
    fixedBaseSingleEqLanguage_isNPHard_of_isOfFinOrder hα0 hα1 hROU⟩

/-- **Corollary 3.6 (`co:Semenov-NP`)**: for every fixed algebraic base `α ∈ ℚ̄ \ {0, 1}`, the
fixed-base single-equation language `fixedBaseSingleEqLanguage α` belongs to $\mathrm{NP}$. -/
theorem fixedBaseSingleEqLanguage_inNP {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    InNP (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) := by
  by_cases hROU : IsOfFinOrder α
  · exact fixedBaseSingleEqLanguage_inNP_of_isOfFinOrder hα0 hα1 hROU
  · obtain ⟨C_sol, hbound⟩ := exists_exp_bounded_solution_general
    let idB : List Bool → List Bool := id
    let q : Polynomial ℕ :=
      Polynomial.X * (Polynomial.C 2 * Polynomial.C C_sol *
        (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.C 4)
    let V : List Bool × List Bool → Bool := fun p ↦
      isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ α) p.1 &&
        checkExpSystemSol (candRawInput (decodeBinaryIntList p.1)) (decodeBinaryIntList p.2)
    have hV : ComputableInPolyTime (encodeProdList idB idB) encodeBool V := by
      have h1 := (computableInPolyTime_fst idB idB).comp
        (computableInPolyTime_isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ α))
      have hinp := ((computableInPolyTime_fst idB idB).comp
        computableInPolyTime_decodeBinaryIntList).comp computableInPolyTime_candRawInput
      have hzs := (computableInPolyTime_snd idB idB).comp
        computableInPolyTime_decodeBinaryIntList
      exact (h1.and ((hinp.prodMk hzs).comp computableInPolyTime_checkExpSystemSol)).of_eq
        fun ⟨_, _⟩ ↦ rfl
    refine inNP_iff.mpr ⟨q, V, hV, fun bs ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨k, E, inp, hbase, henc, rfl, hHas⟩
      set L := (encodeRawExpSystem inp).length
      have hbaseVec : E.base = (fun _ : Fin 1 ↦ α) := funext fun i ↦ by
        rw [Subsingleton.elim i 0]; exact hbase
      have hwf : isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ α) (encodeRawExpSystem inp) = true :=
        (isWellFormedFixedBaseBytes_eq_true_iff _ (fun _ ↦ hα0) (fun _ ↦ hα1) _).mpr
          ⟨k, E, inp, hbaseVec, henc, rfl⟩
      obtain ⟨x, hx, hbd⟩ := hbound E hHas
      have hu_le : Nat.ceil (uniformSize E) ≤ L :=
        Nat.ceil_le.mpr (uniformSize_le_length_encodeRawExpSystem henc)
      have hx_L : ∀ j : Fin k, (x j).natAbs < 2 ^ (C_sol * (L + 1) ^ 2) := fun j ↦
        (hbd j).trans_le (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left C_sol (Nat.pow_le_pow_left (Nat.add_le_add_right hu_le 1) 2)))
      have hk_le : k ≤ L := (numEqs_and_numVars_le_length henc).2 Nat.one_pos
      refine ⟨encodeBinaryIntList (List.ofFn x), ?_, ?_⟩
      · simp only [id_eq, q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        exact (length_encodeBinaryIntList_ofFn_le hx_L).trans
          ((Nat.mul_le_mul_right _ hk_le).trans_eq (by ring))
      · dsimp only [V]
        rw [hwf, Bool.true_and, encodeRawExpSystem_def, decodeBinaryIntList_encodeBinaryIntList,
          candRawInput_eq_of_encodes henc, decodeBinaryIntList_encodeBinaryIntList]
        exact (checkExpSystemSol_eq_true_iff henc x).mpr hx
    · rintro ⟨w, _, hVw⟩
      dsimp only [V] at hVw; rw [Bool.and_eq_true] at hVw
      obtain ⟨k, E, inp, hbaseVec, henc, rfl⟩ :=
        (isWellFormedFixedBaseBytes_eq_true_iff _ (fun _ ↦ hα0) (fun _ ↦ hα1) bs).mp hVw.1
      rw [encodeRawExpSystem_def, decodeBinaryIntList_encodeBinaryIntList,
        candRawInput_eq_of_encodes henc] at hVw
      have hsol := (checkExpSystemSol_eq_true_iff_list henc (decodeBinaryIntList w)).mp hVw.2
      exact ⟨k, E, inp, congrFun hbaseVec 0, henc, rfl, _, hsol.2⟩

/-- **Corollary 3.7 (`co:Semenov-NP-complete`, fixed base)**: for every algebraic base
`α ∈ ℚ̄ \ {0, 1}`, `fixedBaseSingleEqLanguage α` is $\mathrm{NP}$-complete. -/
theorem fixedBaseSingleEqLanguage_isNPComplete {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) : IsNPComplete (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) :=
  isNPComplete_iff.mpr ⟨fixedBaseSingleEqLanguage_inNP hα0 hα1,
    fixedBaseSingleEqLanguage_isNPHard hα0 hα1⟩

private lemma computableInPolyTime_polyEval_unary (p : Polynomial ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    exact ((hp₁.prodMk hp₂).comp computableInPolyTime_add_unary).of_eq fun _ ↦
      Polynomial.eval_add.symm
  | monomial m c =>
    have hpow : ∀ m : ℕ, ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n ^ m) := fun m ↦ by
      induction m with
      | zero => exact computableInPolyTime_const unaryUnit unaryUnit 1
      | succ m ih =>
        exact ((ih.prodMk (computableInPolyTime_id unaryUnit)).comp
          computableInPolyTime_mul_unary).of_eq fun n ↦ (pow_succ n m).symm
    exact (((computableInPolyTime_const unaryUnit unaryUnit c).prodMk (hpow m)).comp
      computableInPolyTime_mul_unary).of_eq fun _ ↦ Polynomial.eval_monomial.symm

/-- **Corollary 5.3 (`co:Semenov-NP3`, `main.tex:1174–1177`)**: the uniform Diophantine problem
`uniformExpSystemLanguage` for arbitrary systems of algebraic equations with exponents belongs to
`InNP (id : List Bool → List Bool)`. -/
theorem uniformExpSystemLanguage_inNP :
    InNP (id : List Bool → List Bool) uniformExpSystemLanguage := by
  obtain ⟨qC, VC, hVC, hC_iff⟩ := inNP_iff.mp primitiveMinpolyCoeffListSet_inNP
  obtain ⟨C_sol, hbound⟩ := exists_exp_bounded_solution_general
  let qSol : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 2 * Polynomial.C C_sol *
      (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.C 4)
  let q : Polynomial ℕ :=
    Polynomial.C 2 * qSol + Polynomial.C 2 +
      Polynomial.X * (Polynomial.C 2 * qC + Polynomial.C 2)
  let V : List Bool × List Bool → Bool := fun p ↦
    let xs := decodeBinaryIntList p.1
    let s := rawNumEqs xs
    isWellFormedSysBytes p.1 &&
      ((List.range s).all fun i ↦
        let cs := rawBasePolySlice xs i
        let wi := rawFramedGetD p.2 (i + 1)
        decide (wi.length ≤ qC.eval (encodeBinaryIntList cs).length) && VC (cs, wi)) &&
      (decide (s = 0) ||
        checkExpSystemSol (candRawInput xs) (decodeBinaryIntList (rawFramedGetD p.2 0)))
  have hV : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool V := by
    let idB : List Bool → List Bool := id
    let enc := encodeProdList idB idB
    let encI := encodeProdList enc unaryUnit
    have hbs : ComputableInPolyTime enc idB Prod.fst := computableInPolyTime_fst idB idB
    have hw : ComputableInPolyTime enc idB Prod.snd := computableInPolyTime_snd idB idB
    have hxs := hbs.comp computableInPolyTime_decodeBinaryIntList
    have hs := hxs.comp computableInPolyTime_rawNumEqs
    have hwf := hbs.comp computableInPolyTime_isWellFormedSysBytes
    have hfI : ComputableInPolyTime encI enc Prod.fst := computableInPolyTime_fst enc unaryUnit
    have hiI : ComputableInPolyTime encI unaryUnit Prod.snd :=
      computableInPolyTime_snd enc unaryUnit
    have hsliceI := ((hfI.comp hxs).prodMk hiI).comp computableInPolyTime_rawBasePolySlice
    have hsliceEncLen : ComputableInPolyTime encI unaryUnit
        (fun r ↦ (encodeBinaryIntList (rawBasePolySlice (decodeBinaryIntList r.1.1) r.2)).length) :=
      (by
        rcases computableInPolyTime_iff.mp hsliceI with ⟨M⟩
        exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩ :
        ComputableInPolyTime encI idB _).comp (computableInPolyTime_length idB)
    have hwi1 := ((hfI.comp hw).prodMk
      ((hiI.prodMk (computableInPolyTime_const encI unaryUnit 1)).comp
        computableInPolyTime_add_unary)).comp computableInPolyTime_rawFramedGetD
    have hwLenOk := ((hwi1.comp (computableInPolyTime_length idB)).prodMk
      (hsliceEncLen.comp (computableInPolyTime_polyEval_unary qC))).comp
      computableInPolyTime_le_unary
    have hcerts := hs.forall_lt (hwLenOk.and ((hsliceI.prodMk hwi1).comp hVC))
    have hs0 := (hs.prodMk (computableInPolyTime_const enc unaryUnit 0)).comp
      computableInPolyTime_eq_unary
    have hw0 := ((hw.prodMk (computableInPolyTime_const enc unaryUnit 0)).comp
      computableInPolyTime_rawFramedGetD).comp computableInPolyTime_decodeBinaryIntList
    have hchk := ((hxs.comp computableInPolyTime_candRawInput).prodMk hw0).comp
      computableInPolyTime_checkExpSystemSol
    exact ((hwf.and hcerts).and (hs0.or hchk)).of_eq fun ⟨_, _⟩ ↦ rfl
  refine inNP_iff.mpr ⟨q, V, hV, fun bs ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨s, k, E, inp, henc, rfl, hHas⟩
    set L := (encodeRawExpSystem inp).length
    have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
      simp [encodeRawExpSystem_def]
    have hs_eq : rawNumEqs inp.toIntList = s := rawNumEqs_eq_of_encodes henc
    obtain ⟨hwf, hirr⟩ := (isWellFormedSysBytes_and_irred_iff (encodeRawExpSystem inp)).mpr
      ⟨s, k, E, inp, henc, rfl⟩
    rw [hdec, hs_eq] at hirr
    let wCert : Fin s → List Bool := fun i ↦ Classical.choose ((hC_iff _).mp (hirr i.1 i.2))
    have hwCert_spec : ∀ i : Fin s,
        (wCert i).length ≤
            qC.eval (encodeBinaryIntList (rawBasePolySlice inp.toIntList i.1)).length ∧
          VC (rawBasePolySlice inp.toIntList i.1, wCert i) = true :=
      fun i ↦ Classical.choose_spec ((hC_iff _).mp (hirr i.1 i.2))
    have hwCert_L : ∀ i : Fin s, (wCert i).length ≤ qC.eval L := fun i ↦
      (hwCert_spec i).1.trans (poly_eval_mono qC
        (length_encodeBinaryIntList_rawBasePolySlice_le henc i))
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · refine ⟨[], by simp, ?_⟩
      dsimp only [V]; rw [hwf, hdec, hs_eq]; simp
    · obtain ⟨x, hx, hbd⟩ := hbound E hHas
      have hu_le : Nat.ceil (uniformSize E) ≤ L :=
        Nat.ceil_le.mpr (uniformSize_le_length_encodeRawExpSystem henc)
      have hx_L : ∀ j : Fin k, (x j).natAbs < 2 ^ (C_sol * (L + 1) ^ 2) := fun j ↦
        (hbd j).trans_le (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left C_sol (Nat.pow_le_pow_left (Nat.add_le_add_right hu_le 1) 2)))
      have hk_le : k ≤ L := (numEqs_and_numVars_le_length henc).2 hs_pos
      have hs_le : s ≤ L := (numEqs_and_numVars_le_length henc).1
      let w0 := encodeBinaryIntList (List.ofFn x)
      let w := encodeFramedBoolLists (w0 :: (List.finRange s).map wCert)
      have hw0_len : w0.length ≤ qSol.eval L := by
        simp only [qSol, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        exact (length_encodeBinaryIntList_ofFn_le hx_L).trans
          ((Nat.mul_le_mul_right _ hk_le).trans_eq (by ring))
      have hcert_sum : (((List.finRange s).map wCert).map List.length).sum ≤ s * qC.eval L := by
        have haux : ∀ l : List (Fin s),
            ((l.map wCert).map List.length).sum ≤ l.length * qC.eval L := fun l ↦ by
            induction l with
            | nil => simp
            | cons a l ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have ha := hwCert_L a; nlinarith
        simpa using haux (List.finRange s)
      refine ⟨w, ?_, ?_⟩
      · dsimp only [w]
        rw [length_encodeFramedBoolLists]
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map,
          List.length_finRange, id_eq, q, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]
        nlinarith
      · dsimp only [V]
        rw [hwf, Bool.true_and, hdec, hs_eq, Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have hi' : i < s := List.mem_range.mp hi
          have hget : rawFramedGetD w (i + 1) = wCert ⟨i, hi'⟩ := by
            dsimp only [w]
            rw [rawFramedGetD_encodeFramedBoolLists, List.getD_cons_succ,
              List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by simp [hi']), Option.map_some, Option.getD_some]
            simp
          rw [hget, Bool.and_eq_true, decide_eq_true_eq]
          exact hwCert_spec ⟨i, hi'⟩
        · apply Bool.or_eq_true_iff.mpr; right
          have hget0 : rawFramedGetD w 0 = w0 := by
            dsimp only [w]; rw [rawFramedGetD_encodeFramedBoolLists, List.getD_cons_zero]
          rw [candRawInput_eq_of_encodes henc, hget0, decodeBinaryIntList_encodeBinaryIntList]
          exact (checkExpSystemSol_eq_true_iff henc x).mpr hx
  · rintro ⟨w, _, hVw⟩
    dsimp only [V] at hVw
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hVw
    obtain ⟨⟨hwf, hcerts⟩, hsol_or⟩ := hVw
    have hirr : ∀ i < rawNumEqs (decodeBinaryIntList bs),
        rawBasePolySlice (decodeBinaryIntList bs) i ∈ primitiveMinpolyCoeffListSet :=
      fun i hi ↦ (hC_iff _).mpr ⟨rawFramedGetD w (i + 1), hcerts i hi⟩
    obtain ⟨s, k, E, inp, henc, rfl⟩ := (isWellFormedSysBytes_and_irred_iff bs).mp ⟨hwf, hirr⟩
    have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
      simp [encodeRawExpSystem_def]
    rw [hdec, rawNumEqs_eq_of_encodes henc, candRawInput_eq_of_encodes henc] at hsol_or
    rcases hsol_or with rfl | hchk
    · exact ⟨0, k, E, inp, henc, rfl, ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩⟩
    · have hsol := (checkExpSystemSol_eq_true_iff_list henc
        (decodeBinaryIntList (rawFramedGetD w 0))).mp hchk
      exact ⟨s, k, E, inp, henc, rfl, _, hsol.2⟩

/-- **Corollary 5.4 (`co:Semenov-NP-complete2`, `main.tex:1180–1183`)**: the uniform Diophantine
problem `uniformExpSystemLanguage` for systems of algebraic equations with exponents is
$\mathrm{NP}$-complete. -/
theorem uniformExpSystemLanguage_isNPComplete :
    IsNPComplete (id : List Bool → List Bool) uniformExpSystemLanguage :=
  isNPComplete_iff.mpr ⟨uniformExpSystemLanguage_inNP, uniformExpSystemLanguage_isNPHard⟩

/-- The uniform Diophantine language restricted to homogeneous pure non-root-of-unity systems
(`eq:semenov4`, `Corollary 4.7` / `co:Semenov-NP2`). -/
@[expose] def uniformHomPureNonROULanguage : Set (List Bool) :=
  {bs | ∃ (s k : ℕ) (E : ExpSystem s k) (inp : RawExpSystemInput),
    E.IsHomogeneous ∧ E.IsPureNonROU ∧ inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution}

/-- **Corollary 4.7 (`co:Semenov-NP2`, `main.tex:1069–1072`)**: the uniform Diophantine problem
for homogeneous pure non-root-of-unity systems belongs to `InNP (id : List Bool → List Bool)`. -/
theorem uniformHomPureNonROULanguage_inNP :
    InNP (id : List Bool → List Bool) uniformHomPureNonROULanguage := by
  let pred : List Bool → Bool := fun bs ↦
    let xs := decodeBinaryIntList bs
    let s := rawNumEqs xs
    ((List.range s).all fun i ↦ decide (detectROUOrder (rawBasePolySlice xs i) = 0)) &&
      ((List.range s).all fun i ↦
        (List.range ((rawBasePolySlice xs i).length - 1)).all fun h ↦
          decide (rawRhsCoordNum xs i h = 0))
  have hpred : ComputableInPolyTime (id : List Bool → List Bool) encodeBool pred := by
    let enc := (id : List Bool → List Bool)
    let encI := encodeProdList enc unaryUnit
    let encIH := encodeProdList encI unaryUnit
    have hxs := computableInPolyTime_decodeBinaryIntList
    have hs := hxs.comp computableInPolyTime_rawNumEqs
    have hfI := computableInPolyTime_fst enc unaryUnit
    have hiI := computableInPolyTime_snd enc unaryUnit
    have hsliceI := ((hfI.comp hxs).prodMk hiI).comp computableInPolyTime_rawBasePolySlice
    have hc1 := hs.forall_lt
      (((hsliceI.comp computableInPolyTime_detectROUOrder).prodMk
        (computableInPolyTime_const encI unaryUnit 0)).comp computableInPolyTime_eq_unary)
    have hdI := ((hsliceI.comp computableInPolyTime_binaryIntList_length).prodMk
      (computableInPolyTime_const encI unaryUnit 1)).comp computableInPolyTime_sub_unary
    have hfIH := computableInPolyTime_fst encI unaryUnit
    have hhIH := computableInPolyTime_snd encI unaryUnit
    have hrNum := ((((hfIH.comp (hfI.comp hxs)).prodMk (hfIH.comp hiI)).prodMk hhIH).comp
      computableInPolyTime_rawRhsCoordNum)
    have hc2 := hs.forall_lt (hdI.forall_lt
      ((hrNum.prodMk (computableInPolyTime_const encIH encodeBinaryInt 0)).comp
        computableInPolyTime_binaryInt_eq))
    exact (hc1.and hc2).of_eq fun _ ↦ rfl
  have hinP : InP (id : List Bool → List Bool) {bs | pred bs = true} :=
    inP_iff.mpr ⟨pred, fun _ ↦ Iff.rfl, hpred⟩
  have heq : uniformHomPureNonROULanguage = uniformExpSystemLanguage ∩ {bs | pred bs = true} := by
    ext bs; constructor
    · rintro ⟨s, k, E, inp, hHom, hPure, henc, rfl, hHas⟩
      refine ⟨⟨s, k, E, inp, henc, rfl, hHas⟩, ?_⟩
      change pred (encodeRawExpSystem inp) = true
      dsimp only [pred]
      have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
        simp [encodeRawExpSystem_def]
      rw [hdec, rawNumEqs_eq_of_encodes henc, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi' : i < s := List.mem_range.mp hi
        have hdet := @detectROUOrder_eq (E.base ⟨i, hi'⟩) (Classical.dec _)
        dsimp only at hdet
        rw [decide_eq_true_eq, rawBasePolySlice_eq_of_encodes henc ⟨i, hi'⟩, hdet]
        exact @ite_eq_right_of_eq_false _ _ (Classical.dec _) _ _ (eq_false (hPure ⟨i, hi'⟩))
      · have hi' : i < s := List.mem_range.mp hi
        rw [List.all_eq_true]; intro h hh
        have hd : (rawBasePolySlice inp.toIntList i).length - 1 =
            (minpoly ℚ (E.base ⟨i, hi'⟩)).natDegree := by
          rw [rawBasePolySlice_eq_of_encodes henc ⟨i, hi'⟩, List.length_map, List.length_range,
            Nat.add_sub_cancel, TauCeti.natDegree_primitiveMinpoly]
        have hh' : h < (minpoly ℚ (E.base ⟨i, hi'⟩)).natDegree := hd ▸ List.mem_range.mp hh
        rw [decide_eq_true_eq, rawRhsCoordNum_eq_of_encodes henc ⟨i, hi'⟩ ⟨h, hh'⟩,
          congrFun (hHom ⟨i, hi'⟩) ⟨h, hh'⟩, Pi.zero_apply, Rat.num_zero]
    · rintro ⟨⟨s, k, E, inp, henc, rfl, hHas⟩, hpr⟩
      change pred (encodeRawExpSystem inp) = true at hpr
      dsimp only [pred] at hpr
      have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
        simp [encodeRawExpSystem_def]
      rw [hdec, rawNumEqs_eq_of_encodes henc, Bool.and_eq_true, List.all_eq_true,
        List.all_eq_true] at hpr
      have hPure : E.IsPureNonROU := fun i hi_fin ↦ by
        have h0 := decide_eq_true_eq.mp (hpr.1 i.1 (List.mem_range.mpr i.2))
        have hdet := @detectROUOrder_eq (E.base i) (Classical.dec _)
        dsimp only at hdet
        rw [rawBasePolySlice_eq_of_encodes henc i, hdet,
          @ite_eq_left_of_eq_true _ _ (Classical.dec _) _ _ (eq_true hi_fin)] at h0
        exact (orderOf_pos_iff.mpr hi_fin).ne' h0
      have hHom : E.IsHomogeneous := fun i ↦ funext fun h ↦ by
        have hd : (minpoly ℚ (E.base i)).natDegree =
            (rawBasePolySlice inp.toIntList i.1).length - 1 := by
          rw [rawBasePolySlice_eq_of_encodes henc i, List.length_map, List.length_range,
            Nat.add_sub_cancel, TauCeti.natDegree_primitiveMinpoly]
        have hall := List.all_eq_true.mp (hpr.2 i.1 (List.mem_range.mpr i.2))
        have hnum := decide_eq_true_eq.mp (hall h.1 (List.mem_range.mpr (hd ▸ h.2)))
        rw [rawRhsCoordNum_eq_of_encodes henc i h] at hnum
        exact Rat.num_eq_zero.mp hnum
      exact ⟨s, k, E, inp, hHom, hPure, henc, rfl, hHas⟩
  rw [heq]
  exact uniformExpSystemLanguage_inNP.inter_inP hinP

/-- The uniform single-equation Diophantine language (`s = 1`, `Corollary 3.7`). -/
@[expose] def uniformSingleEqLanguage : Set (List Bool) :=
  {bs | ∃ (k : ℕ) (E : ExpEquation k) (inp : RawExpSystemInput),
    inp.Encodes E ∧ encodeRawExpSystem inp = bs ∧ E.HasSolution}

/-- **Corollary 3.7 (`co:Semenov-NP-complete`, uniform single-equation case)**:
`uniformSingleEqLanguage` is $\mathrm{NP}$-complete. -/
theorem uniformSingleEqLanguage_isNPComplete :
    IsNPComplete (id : List Bool → List Bool) uniformSingleEqLanguage := by
  have hs1_inP : InP (id : List Bool → List Bool)
      {bs | decide (rawNumEqs (decodeBinaryIntList bs) = 1) = true} :=
    inP_iff.mpr ⟨_, fun _ ↦ Iff.rfl,
      (((computableInPolyTime_decodeBinaryIntList.comp computableInPolyTime_rawNumEqs).prodMk
        (computableInPolyTime_const id unaryUnit 1)).comp computableInPolyTime_eq_unary)⟩
  have heq : uniformSingleEqLanguage =
      uniformExpSystemLanguage ∩ {bs | decide (rawNumEqs (decodeBinaryIntList bs) = 1) = true} := by
    ext bs; constructor
    · rintro ⟨k, E, inp, henc, rfl, hHas⟩
      refine ⟨⟨1, k, E, inp, henc, rfl, hHas⟩, ?_⟩
      simp [encodeRawExpSystem_def, rawNumEqs_eq_of_encodes henc]
    · rintro ⟨⟨s, k, E, inp, henc, rfl, hHas⟩, hs1⟩
      change decide (rawNumEqs (decodeBinaryIntList (encodeRawExpSystem inp)) = 1) = true at hs1
      simp only [encodeRawExpSystem_def, decodeBinaryIntList_encodeBinaryIntList,
        rawNumEqs_eq_of_encodes henc, decide_eq_true_eq] at hs1
      subst hs1
      exact ⟨k, E, inp, henc, rfl, hHas⟩
  refine isNPComplete_iff.mpr ⟨by rw [heq]; exact uniformExpSystemLanguage_inNP.inter_inP hs1_inP,
    ?_⟩
  have hm1_0 : (-1 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hm1_1 : (-1 : AlgebraicClosure ℚ) ≠ 1 := by norm_num
  let f : List Bool → List Bool := fun bs ↦
    if isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ -1) bs then bs
    else encodeRawExpSystem (unsolvableExpEq (-1) hm1_0 hm1_1).toRawInput
  have hf : ComputableInPolyTime (id : List Bool → List Bool) id f :=
    ComputableInPolyTime.ite (computableInPolyTime_isWellFormedFixedBaseBytes _)
      (computableInPolyTime_id id) (computableInPolyTime_const id id _)
  have hred : PolyTimeManyOneReducible (id : List Bool → List Bool) id
      (fixedBaseSingleEqLanguage (-1)) uniformSingleEqLanguage := by
    refine polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun bs ↦ ?_⟩
    dsimp only [f]
    by_cases hwf : isWellFormedFixedBaseBytes (fun _ : Fin 1 ↦ -1) bs = true
    · simp only [hwf, ↓reduceIte]
      obtain ⟨k₀, E₀, inp₀, hbase₀, henc₀, rfl⟩ :=
        (isWellFormedFixedBaseBytes_eq_true_iff _ (fun _ ↦ hm1_0) (fun _ ↦ hm1_1) bs).mp hwf
      refine ⟨fun ⟨k, E, inp, _, henc, heq_bs, hHas⟩ ↦ ⟨k, E, inp, henc, heq_bs, hHas⟩,
        fun ⟨k, E, inp, henc, heq_bs, hHas⟩ ↦ ?_⟩
      have hinp : inp = inp₀ := encodeRawExpSystem_injective heq_bs
      subst hinp
      exact ⟨k₀, E₀, inp, congrFun hbase₀ 0, henc₀, rfl,
        (hasSolution_iff_of_encodes_same henc henc₀).mp hHas⟩
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨k, E, inp, hbase, henc, rfl, _⟩
        exfalso; apply hwf
        exact (isWellFormedFixedBaseBytes_eq_true_iff _ (fun _ ↦ hm1_0) (fun _ ↦ hm1_1) _).mpr
          ⟨k, E, inp, funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hbase, henc, rfl⟩
      · rintro ⟨k, E, inp, henc, heq_bs, hHas⟩
        have hinp : inp = (unsolvableExpEq (-1) hm1_0 hm1_1).toRawInput :=
          encodeRawExpSystem_injective heq_bs
        subst hinp
        exact absurd ((hasSolution_iff_of_encodes_same henc
          (unsolvableExpEq (-1) hm1_0 hm1_1).toRawInput_encodes).mp hHas)
          (unsolvableExpEq_not_hasSolution hm1_0 hm1_1)
  exact isNPHard_iff.mpr fun L' hL' ↦
    ((isNPHard_iff.mp (fixedBaseSingleEqLanguage_isNPHard hm1_0 hm1_1)) L' hL').trans hred

end Papers.arxiv_2210_00086

end
