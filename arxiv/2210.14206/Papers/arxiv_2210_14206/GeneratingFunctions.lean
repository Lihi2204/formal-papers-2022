module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Papers.arxiv_2210_14206.InsertionDefs

import Mathlib.Tactic.FinCases
import Papers.arxiv_2210_14206.FlattenedPerms
import Papers.arxiv_2210_14206.ManyOnesRecurrence
import Papers.arxiv_2210_14206.RBellBijection

/-!
# Generating Functions and Differential Equations for $\mathbf{1}_r$-Insertion Words

This module formalizes the bivariate exponential generating function $F(x, y)$, Erratum #6, and
the trivariate EGF
definition and $y = 0$ boundary setup from Section 5 of Elder, Harris, Markman, Tahir, and Verga,
*On Flattened Parking Functions* (`arXiv:2210.14206`), under standard Lean axioms. The trivariate
PIDE (`\label{Fxyzgenfunction}`, Erratum #7) and separate-run EGF live in
`TrivariateGenFun`.

## Main declarations

* **PDE uniqueness and bivariate EGF $F(x, y)$**:
  * `eq_of_pderiv_eq_mul_of_coeff_zero`, `eq_of_pderiv_one_eq_mul_of_coeff_zero`: uniqueness for
    first-order linear formal PDEs $\partial_i G = A \cdot G$ from $x_i = 0$ boundary data.
  * `flatOneEgf`, `oldGenFunRhs`, `pderiv_one_pderiv_one_flatOneEgf_eq`, `pderiv_one_oldGenFunRhs`,
    `pderiv_one_flatOneEgf_eq`: full proof that $\partial_y F(x, y) = x \exp(x(\exp(y)-1) +
    y(1-x))$ holds unconditionally (refuting the paper's line 1114 claim to the contrary).
* **Index shifts and Erratum #6**:
  * `flatOneShifted1`, `flatOneShifted2`, `pderiv_one_flatOneEgf_eq_X_add_shifted`,
    `pderiv_one_pderiv_one_flatOneEgf_eq_X_add_shifted`, `pderiv_one_flatOneEgf_ne_shifted`,
    `pderiv_one_pderiv_one_flatOneEgf_ne_shifted`.
  * `coeff_x2_y1_pderiv_one_pderiv_one_flatOneEgf`, `pderiv_one_flatOneEgf_ne_paper_rmk_eq1`,
    `pderiv_one_flatOneEgf_ne_paper_rmk_eq2`, `not_paper_claim_thm_old_gen_fun_fails`: exact
    counterexamples at $x^2 y^1$.
* **Trivariate EGF $F(x, y, z)$, $z$-integral, and $y = 0$ boundary**:
  * `flatOneMultisetEgf`, `flatOneMultisetRunPoly`, `flatOneMultisetSlice`,
    `flatOneMultisetEgf_coeff_eq_sum_flatInsertionPF`, `intZ`, `pderiv_two_intZ`,
    `intZ_pderiv_two_eq_self`, `intZ_flatOneMultisetEgf`, `flatInsCountRuns_oneMultiset_one_one`,
    `flatInsCountRuns_oneMultiset_one_of_ne_one`, `coeff_pderiv_one_flatOneMultisetEgf`,
    `pderiv_one_flatOneMultisetEgf_coeff_y_zero`.
  * `flatInsCountRuns_oneMultiset_zero_one`, `flatInsCountRuns_oneMultiset_zero_of_ne_one`,
    `flatOneMultisetEgfZero`, `flatOneMultisetEgf_zero_indexed_eq`,
    `flatOneMultisetEgf_ne_zero_indexed`, `pderiv_one_flatOneMultisetEgf_zero_indexed_eq`:
    reconciliation of the Section 1 preview ($n \ge 0$, `main.tex` line 221) with Section 5
    ($n \ge 1$, `main.tex` lines 1100, 1177, 1271).

## Source correspondence

* `main.tex`:
  * Section 1 (line 221) and Section 5 (`\label{sec:GenFunc}`, lines 1097–1205):
    `\label{thm:old_gen_fun}`, and the definition / $y = 0$ boundary of
    `\label{Fxyzgenfunction}`.

## Formalization Notes

* **Erratum #6 (`\label{thm:old_gen_fun}` / `\label{rmk:fixed_proof}`, lines 1114, 1163, 1167)**:
  In line 1163 the paper subtracts $x$ from $\partial_y F$ in the product term, dropping the
  $i = n$ ($f_{1, k - 1}$) summand ($x^2 (e^y - 1)$) from the binomial recurrence. The correct
  recurrence yields $\partial_y^2 F = \partial_y F + \partial_y F \cdot x (e^y - 1)$, so
  `\label{thm:old_gen_fun}` holds verbatim (lines 1163 and 1167 fail at $x^2 y^1$, $1 \neq 0$).
* **Erratum #9 (`main.tex` line 221 vs. lines 1100, 1177, 1271)**: The introduction preview
  at line 221 writes $F(x, y, z)$ with $n \ge 0, k \ge 0$, whereas Section 5 (lines 1100, 1177,
  1271; matching $\mathbb{N} \coloneqq \{1, 2, \dots\}$ at line 124) starts at $n \ge 1, k \ge 1$.
  Since $f(\mathbf{1}_r; 0, 1) = 1$ for $r \ge 1$, the $n \ge 0$ series adds
  $x(\exp(z) - 1)$ (differing at $x^1 y^0 z^1$: $0 \neq 1$), while $\partial_y F$ is unchanged.
-/

namespace Papers.arxiv_2210_14206

public section

noncomputable section

open MvPowerSeries

/-! ### Formal Power Series Helpers and PDE Uniqueness -/

private lemma coeff_formalExp_X_of {σ : Type*} [DecidableEq σ] (i : σ) (d : σ →₀ ℕ) :
    coeff d (formalExp (X i : MvPowerSeries σ ℚ)) =
      if d = Finsupp.single i (d i) then 1 / ((d i).factorial : ℚ) else 0 := by
  rw [formalExp_def, PowerSeries.coeff_subst_single, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma coeff_formalExp_X_sub_one {σ : Type*} [DecidableEq σ] (i : σ) (d : σ →₀ ℕ) :
    coeff d (formalExp (X i : MvPowerSeries σ ℚ) - 1) =
      if d = Finsupp.single i (d i) ∧ 1 ≤ d i then 1 / ((d i).factorial : ℚ) else 0 := by
  rw [map_sub, coeff_formalExp_X_of, coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hsingle : d = Finsupp.single i (d i) → 1 ≤ d i := fun hs ↦ by
      by_contra hlt
      have h0 : d i = 0 := by omega
      rw [h0, Finsupp.single_zero] at hs
      exact hd0 hs
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0, sub_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1, hsingle h1⟩ h2
    · exact absurd h2.1 h1
    · rfl

private lemma coeff_X_mul_eq {σ : Type*} (i : σ) (f : MvPowerSeries σ ℚ) (d : σ →₀ ℕ) :
    coeff d (X i * f) = if 1 ≤ d i then coeff (d - Finsupp.single i 1) f else 0 := by
  classical
  rw [X_def, coeff_monomial_mul]
  by_cases hi : 1 ≤ d i
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr hi), ite_eq_left hi, one_mul]
  · rw [ite_eq_right (mt Finsupp.single_le_iff.mp hi), ite_eq_right hi]

private lemma coeff_X0_exp_sub_one_fin2 (e : Fin 2 →₀ ℕ) :
    coeff e (X 0 * (formalExp (X 1 : MvPowerSeries (Fin 2) ℚ) - 1)) =
      if e 0 = 1 ∧ 1 ≤ e 1 then 1 / ((e 1).factorial : ℚ) else 0 := by
  rw [coeff_X_mul_eq]
  by_cases he0 : 1 ≤ e 0
  · rw [ite_eq_left he0, coeff_formalExp_X_sub_one]
    let e' : Fin 2 →₀ ℕ := e - Finsupp.single 0 1
    change (if e' = Finsupp.single 1 (e' 1) ∧ 1 ≤ e' 1 then 1 / ((e' 1).factorial : ℚ)
        else 0) =
      if e 0 = 1 ∧ 1 ≤ e 1 then 1 / ((e 1).factorial : ℚ) else 0
    have hsub1 : e' 1 = e 1 := by simp [e']
    by_cases hB : e 0 = 1 ∧ 1 ≤ e 1
    · have hA : e' = Finsupp.single 1 (e' 1) ∧ 1 ≤ e' 1 := by
        rw [hsub1]; refine ⟨?_, hB.2⟩; ext s; fin_cases s <;> simp [e', hB.1]
      rw [ite_eq_left hA, ite_eq_left hB, hsub1]
    · have hA : ¬ (e' = Finsupp.single 1 (e' 1) ∧ 1 ≤ e' 1) := by
        rintro ⟨heq, h1⟩
        have hc0 : e 0 - 1 = 0 := by simpa [e'] using DFunLike.congr_fun heq 0
        exact hB ⟨by omega, hsub1 ▸ h1⟩
      rw [ite_eq_right hA, ite_eq_right hB]
  · have hB : ¬ (e 0 = 1 ∧ 1 ≤ e 1) := fun h ↦ he0 (by omega)
    rw [ite_eq_right he0, ite_eq_right hB]

private lemma coeff_X0_exp_X2_sub_one_fin3 (e : Fin 3 →₀ ℕ) :
    coeff e (X 0 * (formalExp (X 2 : MvPowerSeries (Fin 3) ℚ) - 1)) =
      if e 0 = 1 ∧ e 1 = 0 ∧ 1 ≤ e 2 then 1 / ((e 2).factorial : ℚ) else 0 := by
  rw [coeff_X_mul_eq]
  by_cases he0 : 1 ≤ e 0
  · rw [ite_eq_left he0, coeff_formalExp_X_sub_one]
    let e' : Fin 3 →₀ ℕ := e - Finsupp.single 0 1
    change (if e' = Finsupp.single 2 (e' 2) ∧ 1 ≤ e' 2 then 1 / ((e' 2).factorial : ℚ)
        else 0) =
      if e 0 = 1 ∧ e 1 = 0 ∧ 1 ≤ e 2 then 1 / ((e 2).factorial : ℚ) else 0
    have hsub2 : e' 2 = e 2 := by simp [e']
    by_cases hB : e 0 = 1 ∧ e 1 = 0 ∧ 1 ≤ e 2
    · have hA : e' = Finsupp.single 2 (e' 2) ∧ 1 ≤ e' 2 := by
        rw [hsub2]; refine ⟨?_, hB.2.2⟩; ext s; fin_cases s <;> simp [e', hB.1, hB.2.1]
      rw [ite_eq_left hA, ite_eq_left hB, hsub2]
    · have hA : ¬ (e' = Finsupp.single 2 (e' 2) ∧ 1 ≤ e' 2) := by
        rintro ⟨heq, h2⟩
        have hc0 : e 0 - 1 = 0 := by simpa [e'] using DFunLike.congr_fun heq 0
        have hc1 : e 1 = 0 := by simpa [e'] using DFunLike.congr_fun heq 1
        exact hB ⟨by omega, hc1, hsub2 ▸ h2⟩
      rw [ite_eq_right hA, ite_eq_right hB]
  · have hB : ¬ (e 0 = 1 ∧ e 1 = 0 ∧ 1 ≤ e 2) := fun h ↦ he0 (by omega)
    rw [ite_eq_right he0, ite_eq_right hB]

private lemma coeff_mul_X0_exp_sub_one_fin2 (G : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    coeff d (G * (X 0 * (formalExp (X 1) - 1))) =
      if d 0 = 0 ∨ d 1 = 0 then 0 else
        ∑ i ∈ Finset.Icc 1 (d 1),
          coeff (Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - i)) G /
            (i.factorial : ℚ) := by
  rw [coeff_mul]
  by_cases hd : d 0 = 0 ∨ d 1 = 0
  · rw [ite_eq_left hd]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hp0 : p.1 0 + p.2 0 = d 0 := by rw [← Finsupp.add_apply, hp]
    have hp1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hp]
    have hnot : ¬ (p.2 0 = 1 ∧ 1 ≤ p.2 1) := by omega
    rw [coeff_X0_exp_sub_one_fin2, ite_eq_right hnot, mul_zero]
  · rw [ite_eq_right hd]
    push Not at hd
    rw [← Finset.sum_filter_of_ne (p := fun p ↦ p.2 0 = 1 ∧ 1 ≤ p.2 1)
      (fun p _ hne ↦ by
        by_contra hp
        apply hne
        rw [coeff_X0_exp_sub_one_fin2, ite_eq_right hp, mul_zero])]
    refine Finset.sum_bij (fun p _ ↦ p.2 1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hp.1]
      exact Finset.mem_Icc.mpr ⟨hp.2.2, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
      have heq2 : p₁.2 = p₂.2 := by
        ext s
        fin_cases s
        · exact hp₁.2.1.trans hp₂.2.1.symm
        · exact h
      have heq1 : p₁.1 = p₂.1 := by
        ext s
        have h1 := DFunLike.congr_fun hp₁.1 s
        have h2 := DFunLike.congr_fun hp₂.1 s
        have h2s := DFunLike.congr_fun heq2 s
        simp only [Finsupp.add_apply] at h1 h2
        omega
      exact Prod.ext heq1 heq2
    · obtain ⟨hi1, hid⟩ := Finset.mem_Icc.mp hi
      refine ⟨(Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - i),
        Finsupp.single 0 1 + Finsupp.single 1 i), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨?_, by simp, by simp [hi1]⟩
        ext s
        fin_cases s <;> simp <;> omega
      · simp
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp0 : p.1 0 + p.2 0 = d 0 := by rw [← Finsupp.add_apply, hp.1]
      have hp1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hp.1]
      have hp1_eq : p.1 = Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - p.2 1) := by
        ext s
        fin_cases s <;> simp <;> omega
      rw [coeff_X0_exp_sub_one_fin2, ite_eq_left hp.2, hp1_eq]
      ring

private lemma coeff_subst_X0_zero (f : MvPowerSeries (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    coeff d (subst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] f) =
      if d 1 = 0 then coeff d f else 0 := by
  have hs : HasSubst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] := HasSubst.X_zero
  rw [coeff_subst hs]
  have hprod_eq (m : Fin 2 →₀ ℕ) :
      (m.prod fun s e ↦ (![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] s) ^ e) =
        if m 1 = 0 then monomial (Finsupp.single 0 (m 0)) (1 : ℚ) else 0 := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hm1 : m 1 = 0
    · rw [hm1, ite_eq_left rfl, pow_zero, mul_one, X_pow_eq]
    · rw [ite_eq_right hm1, zero_pow hm1, mul_zero]
  by_cases hd1 : d 1 = 0
  · have hd_eq : Finsupp.single (0 : Fin 2) (d 0) = d := by
      ext s; fin_cases s <;> simp [hd1]
    rw [ite_eq_left hd1, finsum_eq_single _ (Finsupp.single (0 : Fin 2) (d 0))]
    · rw [hprod_eq, ite_eq_left (by simp), coeff_monomial, Finsupp.single_eq_same,
        ite_eq_left hd_eq.symm, hd_eq, smul_eq_mul, mul_one]
    · intro m hm
      rw [hprod_eq]
      split_ifs with hm1
      · rw [coeff_monomial, smul_eq_mul]
        have hne : d ≠ Finsupp.single 0 (m 0) := fun heq ↦ hm <| by
          ext s; fin_cases s
          · simpa using (DFunLike.congr_fun heq 0).symm
          · simp [hm1]
        rw [ite_eq_right hne, mul_zero]
      · simp
  · rw [ite_eq_right hd1]
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    rw [hprod_eq]
    split_ifs with hm1
    · rw [coeff_monomial, smul_eq_mul]
      have hne : d ≠ Finsupp.single 0 (m 0) := fun heq ↦ hd1 <| by
        simpa using DFunLike.congr_fun heq 1
      rw [ite_eq_right hne, mul_zero]
    · simp

/-- Two formal power series over `ℚ` solving the same homogeneous linear PDE
`pderiv i G = A * G` and agreeing on the hyperplane `d i = 0` are equal. -/
theorem eq_of_pderiv_eq_mul_of_coeff_zero {σ : Type*} (i : σ) {A G H : MvPowerSeries σ ℚ}
    (hG : pderiv i G = A * G) (hH : pderiv i H = A * H)
    (h0 : ∀ d : σ →₀ ℕ, d i = 0 → coeff d G = coeff d H) : G = H := by
  classical
  have hmain : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d i = n → coeff d G = coeff d H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd
      rcases n with _ | m
      · exact h0 d hd
      · let d' := d - Finsupp.single i 1
        have hle : Finsupp.single i 1 ≤ d :=
          Finsupp.single_le_iff.mpr (by omega)
        have hadd : d' + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
        have hdi' : d' i = m := by
          dsimp only [d']
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        have hGd' : coeff d' (pderiv i G) = coeff d' (A * G) := congrArg (coeff d') hG
        have hHd' : coeff d' (pderiv i H) = coeff d' (A * H) := congrArg (coeff d') hH
        rw [coeff_pderiv, hadd] at hGd' hHd'
        have hmul : coeff d' (A * G) = coeff d' (A * H) := by
          rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          have hp2 : p.2 i < m + 1 := by
            have := DFunLike.congr_fun hp i
            simp only [Finsupp.add_apply] at this
            omega
          rw [ih (p.2 i) hp2 p.2 rfl]
        have hmul' : coeff d G * ((d' i : ℚ) + 1) = coeff d H * ((d' i : ℚ) + 1) :=
          hGd'.trans (hmul.trans hHd'.symm)
        have hne : (d' i : ℚ) + 1 ≠ 0 := by positivity
        exact mul_right_cancel₀ hne hmul'
  ext d
  exact hmain (d i) d rfl

/-- Specialization of `eq_of_pderiv_eq_mul_of_coeff_zero` to variable `1` on `Fin 2`. -/
theorem eq_of_pderiv_one_eq_mul_of_coeff_zero {A G H : MvPowerSeries (Fin 2) ℚ}
    (hG : pderiv 1 G = A * G) (hH : pderiv 1 H = A * H)
    (h0 : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → coeff d G = coeff d H) : G = H :=
  eq_of_pderiv_eq_mul_of_coeff_zero 1 hG hH h0

/-! ### Bivariate EGF `flatOneEgf` and Proof of `\label{thm:old_gen_fun}` -/

private lemma flatInsCountRuns_oneMultiset_one_one_aux (r : ℕ) :
    flatInsCountRuns (oneMultiset r) 1 1 = 1 ∧
      ∀ k : ℕ, k ≠ 1 → flatInsCountRuns (oneMultiset r) 1 k = 0 := by
  let w₀ : Fin (1 + (oneMultiset r).card) → ℕ := fun _ ↦ 1
  have hms₀ : wordMultiset w₀ = (Finset.Icc 1 1).val + oneMultiset r := by
    ext x
    rw [count_wordMultiset, Multiset.count_add, count_oneMultiset]
    have hIcc : ((Finset.Icc 1 1).val : Multiset ℕ).count x = if x = 1 then 1 else 0 := by
      have : (Finset.Icc 1 1).val = ({1} : Multiset ℕ) := by decide
      rw [this, Multiset.count_singleton]
    rw [hIcc]
    by_cases hx : x = 1
    · subst hx
      simp [w₀, card_oneMultiset, add_comm]
    · simp only [ite_eq_right hx, zero_add]
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Ne.symm hx)
  have hflat₀ : IsFlattened w₀ := fun _ _ _ _ _ ↦ le_rfl
  have hpos : 0 < 1 + (oneMultiset r).card := Nat.add_pos_left Nat.one_pos _
  have hrun₀ : runCount w₀ = 1 :=
    (runCount_eq_one_iff_monotone hpos w₀).mpr fun _ _ _ ↦ le_rfl
  have hmem_eq : ∀ w : Fin (1 + (oneMultiset r).card) → ℕ,
      w ∈ flatInsertionPF 1 (oneMultiset r) ↔ w = w₀ := fun w ↦ by
    constructor
    · intro hw
      have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
      funext i
      have hm : w i ∈ (Finset.Icc 1 1).val + oneMultiset r := hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
      change w i = 1
      rcases Multiset.mem_add.mp hm with h1 | h1
      · have hI := Finset.mem_Icc.mp (Finset.mem_val.mp h1); omega
      · exact (mem_oneMultiset.mp h1).2
    · rintro rfl
      exact mem_flatInsertionPF.mpr
        ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₀, hflat₀⟩
  constructor
  · rw [flatInsCountRuns_def]
    have heq : flatInsertionPFOfRuns 1 (oneMultiset r) 1 = {w₀} := by
      ext w
      rw [mem_flatInsertionPFOfRuns, Finset.mem_singleton]
      constructor
      · rintro ⟨hw_ins, hw_flat, _⟩
        exact (hmem_eq w).mp (mem_flatInsertionPF.mpr ⟨hw_ins, hw_flat⟩)
      · rintro rfl
        exact ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₀, hflat₀, hrun₀⟩
    rw [heq, Finset.card_singleton]
  · intro k hk
    rw [flatInsCountRuns_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hw_ins, hw_flat, hw_run⟩ := mem_flatInsertionPFOfRuns.mp hw
    have hweq : w = w₀ := (hmem_eq w).mp (mem_flatInsertionPF.mpr ⟨hw_ins, hw_flat⟩)
    rw [hweq, hrun₀] at hw_run
    exact hk hw_run.symm

private lemma flatInsCountRuns_singleton_one_zero (k : ℕ) :
    flatInsCountRuns ({1} : Multiset ℕ) 0 k = if k = 1 then 1 else 0 := by
  let w₀ : Fin (0 + ({1} : Multiset ℕ).card) → ℕ := fun _ ↦ 1
  have hms₀ : wordMultiset w₀ = (Finset.Icc 1 0).val + {1} := by decide
  have hflat₀ : IsFlattened w₀ := isFlattened_one w₀
  have hrun₀ : runCount w₀ = 1 :=
    (runCount_eq_one_iff_monotone (by decide) w₀).mpr fun _ _ _ ↦ le_rfl
  have hmem_eq : ∀ w : Fin (0 + ({1} : Multiset ℕ).card) → ℕ,
      w ∈ flatInsertionPF 0 ({1} : Multiset ℕ) ↔ w = w₀ := fun w ↦ by
    constructor
    · intro hw
      have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
      funext i
      have hm : w i ∈ (Finset.Icc 1 0).val + ({1} : Multiset ℕ) :=
        hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
      have hm1 : w i ∈ ({1} : Multiset ℕ) := by
        simpa [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0)] using hm
      simpa [w₀] using hm1
    · rintro rfl
      exact mem_flatInsertionPF.mpr
        ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₀, hflat₀⟩
  by_cases hk : k = 1
  · subst hk
    rw [ite_eq_left rfl, flatInsCountRuns_def]
    have heq : flatInsertionPFOfRuns 0 ({1} : Multiset ℕ) 1 = {w₀} := by
      ext w
      rw [mem_flatInsertionPFOfRuns, Finset.mem_singleton]
      constructor
      · rintro ⟨hw_ins, hw_flat, _⟩
        exact (hmem_eq w).mp (mem_flatInsertionPF.mpr ⟨hw_ins, hw_flat⟩)
      · rintro rfl
        exact ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₀, hflat₀, hrun₀⟩
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right hk, flatInsCountRuns_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hw_ins, hw_flat, hw_run⟩ := mem_flatInsertionPFOfRuns.mp hw
    have hweq : w = w₀ := (hmem_eq w).mp (mem_flatInsertionPF.mpr ⟨hw_ins, hw_flat⟩)
    rw [hweq, hrun₀] at hw_run
    exact hk hw_run.symm

private lemma flatInsCountRuns_singleton_one_eq_fpc {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    flatInsCountRuns {1} (n - 1) k = flattenedPermCount n k := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.sub_self, flatInsCountRuns_singleton_one_zero]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [ite_eq_left rfl, flattenedPermCount_one_one]
    · rw [ite_eq_right hk1]
      rcases k with _ | k'
      · rw [flattenedPermCount_succ_zero]
      · rw [flattenedPermCount_eq_zero_of_lt (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    rcases k with _ | j
    · rw [flatInsCountRuns_eq_zero_of_zero (by simp), flattenedPermCount_succ_zero]
    · rw [← oneMultiset_one, flatInsCountRuns_oneMultiset_eq_rkBellCount, rkBellCount_one,
        ← rkBellCount_zero_right, ← flatInsCountRuns_oneMultiset_eq_rkBellCount,
        flatInsCountRuns_zero_eq_flattenedPermCount]

/-- The bivariate exponential generating function
$F(x, y) = \sum_{n \ge 1} \sum_{k \ge 1} f(\{1\}; n - 1, k) x^k \frac{y^n}{n!}$ on `Fin 2`
(`0 ↦ x`, `1 ↦ y`). -/
def flatOneEgf : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 then 0
    else (flatInsCountRuns {1} (d 1 - 1) (d 0) : ℚ) / ((d 1).factorial : ℚ)

/-- Definitional expansion of `flatOneEgf`. -/
theorem flatOneEgf_def :
    flatOneEgf =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 then 0
        else (flatInsCountRuns {1} (d 1 - 1) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneEgf`. -/
@[simp, grind =]
theorem coeff_flatOneEgf (d : Fin 2 →₀ ℕ) :
    coeff d flatOneEgf =
      if d 1 = 0 ∨ d 0 = 0 then 0
      else (flatInsCountRuns {1} (d 1 - 1) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneEgf` in terms of flattened permutation counts $f_{n, k}$. -/
theorem coeff_flatOneEgf_eq_flattenedPermCount (d : Fin 2 →₀ ℕ) :
    coeff d flatOneEgf =
      if d 1 = 0 ∨ d 0 = 0 then 0
      else (flattenedPermCount (d 1) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rw [coeff_flatOneEgf]
  split_ifs with h
  · rfl
  · push Not at h
    rw [flatInsCountRuns_singleton_one_eq_fpc (Nat.pos_of_ne_zero h.1)]

/-- Explicit coefficient formula for $\partial_y F(x, y)$:
$\mathrm{coeff}_{(k, n)}(\partial_y F) = f_{n + 1, k} / n!$. -/
theorem coeff_pderiv_one_flatOneEgf (d : Fin 2 →₀ ℕ) :
    coeff d (pderiv 1 flatOneEgf) =
      (flattenedPermCount (d 1 + 1) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rw [coeff_pderiv, coeff_flatOneEgf_eq_flattenedPermCount]
  have hd0 : ((d + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = d 0 := by simp
  have hd1 : ((d + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = d 1 + 1 := by simp
  rw [hd0, hd1]
  by_cases hk : d 0 = 0
  · rw [hk, ite_eq_left (Or.inr rfl), zero_mul, flattenedPermCount_succ_zero, Nat.cast_zero,
      zero_div]
  · have hnot : ¬ (d 1 + 1 = 0 ∨ d 0 = 0) := by omega
    rw [ite_eq_right hnot]
    have hfac : ((d 1 + 1).factorial : ℚ) = ((d 1 : ℚ) + 1) * ((d 1).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : (d 1 : ℚ) + 1 ≠ 0 := by positivity
    rw [hfac]
    field_simp

/-- Boundary coefficients of $\partial_y F(x, y)$ along $y = 0$: `1` at $x^1 y^0$ and `0`
otherwise. -/
theorem pderiv_one_flatOneEgf_coeff_y_zero {d : Fin 2 →₀ ℕ} (hd : d 1 = 0) :
    coeff d (pderiv 1 flatOneEgf) = if d 0 = 1 then 1 else 0 := by
  rw [coeff_pderiv_one_flatOneEgf, hd, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
  rcases d 0 with _ | _ | k
  · simp
  · simp
  · simp [flattenedPermCount_eq_zero_of_lt (by omega : 1 < k + 2)]

/-- Evaluating $\partial_y F(x, y)$ at $y = 0$ gives $x$. -/
theorem pderiv_one_flatOneEgf_at_y_zero :
    subst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] (pderiv 1 flatOneEgf) = X 0 := by
  ext d
  rw [coeff_subst_X0_zero, coeff_X]
  by_cases hd1 : d 1 = 0
  · rw [ite_eq_left hd1, pderiv_one_flatOneEgf_coeff_y_zero hd1]
    have hiff : d = Finsupp.single 0 1 ↔ d 0 = 1 :=
      ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0,
        fun h ↦ by ext s; fin_cases s <;> simp [h, hd1]⟩
    by_cases hd0 : d 0 = 1
    · rw [ite_eq_left hd0, ite_eq_left (hiff.mpr hd0)]
    · rw [ite_eq_right hd0, ite_eq_right (mt hiff.mp hd0)]
  · have hne : d ≠ Finsupp.single 0 1 := fun heq ↦ hd1 <| by
      simpa using DFunLike.congr_fun heq 1
    rw [ite_eq_right hd1, ite_eq_right hne]

/-- The closed form $x \exp(x(\exp(y) - 1) + y(1 - x))$ from `\label{thm:old_gen_fun}`. -/
def oldGenFunRhs : MvPowerSeries (Fin 2) ℚ :=
  X 0 * formalExp (X 0 * (formalExp (X 1) - 1) + X 1 * (1 - X 0))

/-- Definitional expansion of `oldGenFunRhs`. -/
theorem oldGenFunRhs_def :
    oldGenFunRhs = X 0 * formalExp (X 0 * (formalExp (X 1) - 1) + X 1 * (1 - X 0)) := by
  rfl

/-- Second partial derivative PDE satisfied by `pderiv 1 flatOneEgf`:
$\partial_y^2 F = \partial_y F + (\partial_y F) x (\exp(y) - 1)$. -/
theorem pderiv_one_pderiv_one_flatOneEgf_eq :
    pderiv 1 (pderiv 1 flatOneEgf) =
      pderiv 1 flatOneEgf + pderiv 1 flatOneEgf * X 0 * (formalExp (X 1) - 1) := by
  ext d
  rw [map_add, mul_assoc (pderiv 1 flatOneEgf), coeff_pderiv, coeff_pderiv_one_flatOneEgf,
    coeff_pderiv_one_flatOneEgf, coeff_mul_X0_exp_sub_one_fin2]
  have hd0 : ((d + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = d 0 := by simp
  have hd1 : ((d + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = d 1 + 1 := by simp
  rw [hd0, hd1]
  have hfac : ((d 1 + 1).factorial : ℚ) = ((d 1 : ℚ) + 1) * ((d 1).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne1 : (d 1 : ℚ) + 1 ≠ 0 := by positivity
  have hfac_n : ((d 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL : (flattenedPermCount (d 1 + 1 + 1) (d 0) : ℚ) / ((d 1 + 1).factorial : ℚ) *
      ((d 1 : ℚ) + 1) = (flattenedPermCount (d 1 + 2) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
    rw [hfac, add_assoc]
    field_simp
  rw [hL]
  by_cases hk : d 0 = 0
  · rw [hk]
    simp [flattenedPermCount_succ_zero]
  · by_cases hn : d 1 = 0
    · rw [hn, Nat.zero_add, ite_eq_left (Or.inr rfl), add_zero]
      rcases eq_or_ne (d 0) 1 with h1 | hne
      · simp [h1]
      · have hk2 : 2 ≤ d 0 := by omega
        rw [flattenedPermCount_eq_zero_of_two_mul_sub_one_gt (by omega : 2 < 2 * d 0 - 1),
          flattenedPermCount_eq_zero_of_lt (by omega : 1 < d 0)]
    · have hnot : ¬ (d 0 = 0 ∨ d 1 = 0) := by omega
      rw [ite_eq_right hnot,
        flattenedPermCount_succ_succ (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hk),
        Nat.cast_add, Nat.cast_sum, add_div]
      congr 1
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      obtain ⟨hi1, hid⟩ := Finset.mem_Icc.mp hi
      have hsub0 : ((Finsupp.single (0 : Fin 2) (d 0 - 1) +
          Finsupp.single (1 : Fin 2) (d 1 - i) : Fin 2 →₀ ℕ) 0) = d 0 - 1 := by
        simp
      have hsub1 : ((Finsupp.single (0 : Fin 2) (d 0 - 1) +
          Finsupp.single (1 : Fin 2) (d 1 - i) : Fin 2 →₀ ℕ) 1) = d 1 - i := by
        simp
      rw [coeff_pderiv_one_flatOneEgf, hsub0, hsub1,
        show d 1 - i + 1 = d 1 + 1 - i by omega, Nat.cast_mul]
      have hch := Nat.choose_mul_factorial_mul_factorial hid
      have hch_q : ((d 1).choose i : ℚ) * (i.factorial : ℚ) * ((d 1 - i).factorial : ℚ) =
          ((d 1).factorial : ℚ) := by exact_mod_cast hch
      have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfni : ((d 1 - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc
        ((d 1).choose i : ℚ) * (flattenedPermCount (d 1 + 1 - i) (d 0 - 1) : ℚ) /
            ((d 1).factorial : ℚ)
          = ((d 1).choose i : ℚ) * (flattenedPermCount (d 1 + 1 - i) (d 0 - 1) : ℚ) /
              (((d 1).choose i : ℚ) * (i.factorial : ℚ) * ((d 1 - i).factorial : ℚ)) := by
            rw [hch_q]
        _ = (flattenedPermCount (d 1 + 1 - i) (d 0 - 1) : ℚ) / ((d 1 - i).factorial : ℚ) /
              (i.factorial : ℚ) := by
            have hch_ne : ((d 1).choose i : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hid))
            field_simp

/-- Differential equation satisfied by `oldGenFunRhs`:
$\partial_y \mathrm{oldGenFunRhs} = \mathrm{oldGenFunRhs} + \mathrm{oldGenFunRhs} \cdot x
(\exp(y) - 1)$. -/
theorem pderiv_one_oldGenFunRhs :
    pderiv 1 oldGenFunRhs =
      oldGenFunRhs + oldGenFunRhs * X 0 * (formalExp (X 1) - 1) := by
  let E : MvPowerSeries (Fin 2) ℚ := X 0 * (formalExp (X 1) - 1) + X 1 * (1 - X 0)
  have hE0 : constantCoeff E = 0 := by
    simp [E, constantCoeff_formalExp]
  have hX10 : constantCoeff (X 1 : MvPowerSeries (Fin 2) ℚ) = 0 := by simp
  have hdE : pderiv 1 E = X 0 * formalExp (X 1) + (1 - X 0) := by
    simp only [E, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, zero_add, map_sub, pderiv_formalExp hX10, pderiv_X_self, mul_one,
      Derivation.map_one_eq_zero, sub_zero, map_sub, sub_self, mul_zero, add_zero]
  rw [oldGenFunRhs_def, Derivation.leibniz, smul_eq_mul,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, add_zero]
  change X 0 * pderiv 1 (formalExp E) = _
  rw [pderiv_formalExp hE0, hdE]
  ring

/-- Boundary coefficients of `oldGenFunRhs` along $y = 0$: `1` at $x^1 y^0$ and `0` otherwise. -/
theorem oldGenFunRhs_coeff_y_zero {d : Fin 2 →₀ ℕ} (hd : d 1 = 0) :
    coeff d oldGenFunRhs = if d 0 = 1 then 1 else 0 := by
  have hs : HasSubst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] := HasSubst.X_zero
  let E : MvPowerSeries (Fin 2) ℚ := X 0 * (formalExp (X 1) - 1) + X 1 * (1 - X 0)
  have hE0 : constantCoeff E = 0 := by simp [E, constantCoeff_formalExp]
  have hsubstE : subst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] E = 0 := by
    simp only [E, subst_add hs, subst_mul hs, subst_sub hs, subst_X hs,
      show subst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] (1 : MvPowerSeries (Fin 2) ℚ) = 1 from
        subst_C 1,
      subst_formalExp hs (by simp : IsNilpotent (constantCoeff (X 1 : MvPowerSeries (Fin 2) ℚ))),
      Matrix.cons_val_zero, Matrix.cons_val_one, formalExp_zero, sub_self, mul_zero, zero_mul,
      add_zero]
  have hsubst_rhs : subst ![X 0, (0 : MvPowerSeries (Fin 2) ℚ)] oldGenFunRhs = X 0 := by
    rw [oldGenFunRhs_def, subst_mul hs, subst_X hs,
      subst_formalExp hs (hE0 ▸ IsNilpotent.zero)]
    change X 0 * formalExp (subst ![X 0, 0] E) = X 0
    rw [hsubstE, formalExp_zero, mul_one]
  have hc := congrArg (coeff d) hsubst_rhs
  rw [coeff_subst_X0_zero, ite_eq_left hd, coeff_X] at hc
  rw [hc]
  have hiff : d = Finsupp.single 0 1 ↔ d 0 = 1 :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0,
      fun h ↦ by ext s; fin_cases s <;> simp [h, hd]⟩
  by_cases hd0 : d 0 = 1
  · rw [ite_eq_left hd0, ite_eq_left (hiff.mpr hd0)]
  · rw [ite_eq_right hd0, ite_eq_right (mt hiff.mp hd0)]

/-- **Theorem (`\label{thm:old_gen_fun}`, TRUE)**:
$\frac{\partial F(x, y)}{\partial y} = x \exp\bigl(x(\exp(y) - 1) + y(1 - x)\bigr)$. -/
theorem pderiv_one_flatOneEgf_eq :
    pderiv 1 flatOneEgf = X 0 * formalExp (X 0 * (formalExp (X 1) - 1) + X 1 * (1 - X 0)) := by
  rw [← oldGenFunRhs_def]
  refine eq_of_pderiv_one_eq_mul_of_coeff_zero
    (A := 1 + X 0 * (formalExp (X 1) - 1)) ?_ ?_ fun d hd ↦ ?_
  · rw [pderiv_one_pderiv_one_flatOneEgf_eq, mul_assoc (pderiv 1 flatOneEgf)]
    ring
  · rw [pderiv_one_oldGenFunRhs, mul_assoc oldGenFunRhs]
    ring
  · rw [pderiv_one_flatOneEgf_coeff_y_zero hd, oldGenFunRhs_coeff_y_zero hd]

/-- Refutation of `main.tex` line 1114: `\label{thm:old_gen_fun}` does NOT fail. -/
theorem not_paper_claim_thm_old_gen_fun_fails :
    ¬ (pderiv 1 flatOneEgf ≠
        X 0 * formalExp (X 0 * (formalExp (X 1) - 1) + X 1 * (1 - X 0))) :=
  not_not.mpr pderiv_one_flatOneEgf_eq

/-! ### Index-Shift Formulas and Erratum #6 Counterexamples -/

/-- The shifted bivariate series $\sum_{n \ge 1} \sum_{k \ge 1} f_{n + 1, k} x^k \frac{y^n}{n!}$.
-/
def flatOneShifted1 : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 then 0
    else (flattenedPermCount (d 1 + 1) (d 0) : ℚ) / ((d 1).factorial : ℚ)

/-- Definitional expansion of `flatOneShifted1`. -/
theorem flatOneShifted1_def :
    flatOneShifted1 =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 then 0
        else (flattenedPermCount (d 1 + 1) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneShifted1`. -/
@[simp, grind =]
theorem coeff_flatOneShifted1 (d : Fin 2 →₀ ℕ) :
    coeff d flatOneShifted1 =
      if d 1 = 0 ∨ d 0 = 0 then 0
      else (flattenedPermCount (d 1 + 1) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- The shifted bivariate series $\sum_{n \ge 1} \sum_{k \ge 1} f_{n + 2, k} x^k \frac{y^n}{n!}$.
-/
def flatOneShifted2 : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 then 0
    else (flattenedPermCount (d 1 + 2) (d 0) : ℚ) / ((d 1).factorial : ℚ)

/-- Definitional expansion of `flatOneShifted2`. -/
theorem flatOneShifted2_def :
    flatOneShifted2 =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 then 0
        else (flattenedPermCount (d 1 + 2) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneShifted2`. -/
@[simp, grind =]
theorem coeff_flatOneShifted2 (d : Fin 2 →₀ ℕ) :
    coeff d flatOneShifted2 =
      if d 1 = 0 ∨ d 0 = 0 then 0
      else (flattenedPermCount (d 1 + 2) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Valid index-shift expansion (`main.tex` line 1134):
$\partial_y F(x, y) = x + \sum_{n \ge 1} \sum_{k \ge 1} f_{n + 1, k} x^k \frac{y^n}{n!}$. -/
theorem pderiv_one_flatOneEgf_eq_X_add_shifted :
    pderiv 1 flatOneEgf = X 0 + flatOneShifted1 := by
  ext d
  rw [map_add, coeff_X, coeff_flatOneShifted1]
  by_cases hd1 : d 1 = 0
  · rw [pderiv_one_flatOneEgf_coeff_y_zero hd1, ite_eq_left (Or.inl hd1), add_zero]
    have hiff : d = Finsupp.single 0 1 ↔ d 0 = 1 :=
      ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0,
        fun h ↦ by ext s; fin_cases s <;> simp [h, hd1]⟩
    by_cases hd0 : d 0 = 1
    · rw [ite_eq_left hd0, ite_eq_left (hiff.mpr hd0)]
    · rw [ite_eq_right hd0, ite_eq_right (mt hiff.mp hd0)]
  · have hne : d ≠ Finsupp.single 0 1 := fun h ↦ hd1 <| by simpa using DFunLike.congr_fun h 1
    rw [coeff_pderiv_one_flatOneEgf, ite_eq_right hne, zero_add]
    by_cases hd0 : d 0 = 0
    · rw [ite_eq_left (Or.inr hd0), hd0, flattenedPermCount_succ_zero, Nat.cast_zero, zero_div]
    · rw [ite_eq_right (by omega)]

/-- Nabawanda et al.'s index-shift claim (`main.tex` line 1119) fails at $x^1 y^0$ (`1 ≠ 0`). -/
theorem pderiv_one_flatOneEgf_ne_shifted : pderiv 1 flatOneEgf ≠ flatOneShifted1 := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1)) h
  have h1 : coeff (Finsupp.single (0 : Fin 2) 1) (pderiv 1 flatOneEgf) = 1 := by
    rw [pderiv_one_flatOneEgf_coeff_y_zero (by simp)]; simp
  have h2 : coeff (Finsupp.single (0 : Fin 2) 1) flatOneShifted1 = 0 := by simp
  rw [h1, h2] at hc
  norm_num at hc

/-- Valid second-derivative index-shift expansion (`main.tex` line 1155):
$\partial_y^2 F(x, y) = x + \sum_{n \ge 1} \sum_{k \ge 1} f_{n + 2, k} x^k \frac{y^n}{n!}$. -/
theorem pderiv_one_pderiv_one_flatOneEgf_eq_X_add_shifted :
    pderiv 1 (pderiv 1 flatOneEgf) = X 0 + flatOneShifted2 := by
  ext d
  rw [map_add, coeff_pderiv, coeff_pderiv_one_flatOneEgf, coeff_X, coeff_flatOneShifted2]
  have hd0 : ((d + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = d 0 := by simp
  have hd1 : ((d + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = d 1 + 1 := by simp
  rw [hd0, hd1]
  have hfac : ((d 1 + 1).factorial : ℚ) = ((d 1 : ℚ) + 1) * ((d 1).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne1 : (d 1 : ℚ) + 1 ≠ 0 := by positivity
  have hfac_n : ((d 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL : (flattenedPermCount (d 1 + 1 + 1) (d 0) : ℚ) / ((d 1 + 1).factorial : ℚ) *
      ((d 1 : ℚ) + 1) = (flattenedPermCount (d 1 + 2) (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
    rw [hfac, add_assoc]
    field_simp
  rw [hL]
  by_cases hd1z : d 1 = 0
  · rw [hd1z, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, div_one,
      ite_eq_left (Or.inl rfl), add_zero]
    have hiff : d = Finsupp.single 0 1 ↔ d 0 = 1 :=
      ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0,
        fun h ↦ by ext s; fin_cases s <;> simp [h, hd1z]⟩
    rcases hd0 : d 0 with _ | _ | k
    · rw [flattenedPermCount_succ_zero, Nat.cast_zero, ite_eq_right (mt hiff.mp (by omega))]
    · simp [hiff.mpr hd0]
    · rw [flattenedPermCount_eq_zero_of_two_mul_sub_one_gt (by omega : 2 < 2 * (k + 2) - 1),
        Nat.cast_zero, ite_eq_right (mt hiff.mp (by omega))]
  · have hne : d ≠ Finsupp.single 0 1 := fun h ↦ hd1z <| by simpa using DFunLike.congr_fun h 1
    rw [ite_eq_right hne, zero_add]
    by_cases hd0z : d 0 = 0
    · rw [hd0z, flattenedPermCount_succ_zero, Nat.cast_zero, zero_div,
        ite_eq_left (Or.inr rfl)]
    · rw [ite_eq_right (by omega)]

/-- Nabawanda et al.'s second-derivative index-shift claim (`main.tex` line 1140) fails at
$x^1 y^0$ (`1 ≠ 0`). -/
theorem pderiv_one_pderiv_one_flatOneEgf_ne_shifted :
    pderiv 1 (pderiv 1 flatOneEgf) ≠ flatOneShifted2 := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1)) h
  have h1 : coeff (Finsupp.single (0 : Fin 2) 1) (pderiv 1 (pderiv 1 flatOneEgf)) = 1 := by
    rw [pderiv_one_pderiv_one_flatOneEgf_eq_X_add_shifted, map_add, coeff_X,
      coeff_flatOneShifted2]; simp
  have h2 : coeff (Finsupp.single (0 : Fin 2) 1) flatOneShifted2 = 0 := by simp
  rw [h1, h2] at hc
  norm_num at hc

/-- Concrete evaluation at $x^2 y^1$: $[x^2 y^1] \partial_y^2 F = f_{3, 2} = 1$. -/
theorem coeff_x2_y1_pderiv_one_pderiv_one_flatOneEgf :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1) (pderiv 1 (pderiv 1 flatOneEgf)) = 1 := by
  rw [pderiv_one_pderiv_one_flatOneEgf_eq_X_add_shifted, map_add, coeff_X, coeff_flatOneShifted2]
  have hne : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠ Finsupp.single 0 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  have hd0 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) =
      2 := by simp
  have hd1 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) =
      1 := by simp
  rw [ite_eq_right hne, zero_add, hd0, hd1, ite_eq_right (by omega), flattenedPermCount_three_two]
  norm_num

/-- Concrete evaluation of the `main.tex` line 1163 RHS at $x^2 y^1$, yielding `0`. -/
theorem coeff_x2_y1_paper_rmk_eq1 :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
      (X 0 + (pderiv 1 flatOneEgf - X 0) +
        (pderiv 1 flatOneEgf - X 0) * X 0 * (formalExp (X 1) - 1)) = 0 := by
  have hne : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have h21_0 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) =
      2 := by simp
  have h21_1 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) =
      1 := by simp
  rw [map_add, map_add, map_sub, coeff_X, ite_eq_right hne, zero_add,
    sub_zero, coeff_pderiv_one_flatOneEgf, h21_0, h21_1, flattenedPermCount_two_two,
    Nat.cast_zero, zero_div, zero_add, mul_assoc (pderiv 1 flatOneEgf - X 0),
    coeff_mul_X0_exp_sub_one_fin2, h21_0, h21_1, ite_eq_right (by omega),
    Finset.Icc_self, Finset.sum_singleton, map_sub, coeff_pderiv_one_flatOneEgf, coeff_X]
  have h10_0 : ((Finsupp.single (0 : Fin 2) (2 - 1) +
      Finsupp.single (1 : Fin 2) (1 - 1) : Fin 2 →₀ ℕ) 0) = 1 := by simp
  have h10_1 : ((Finsupp.single (0 : Fin 2) (2 - 1) +
      Finsupp.single (1 : Fin 2) (1 - 1) : Fin 2 →₀ ℕ) 1) = 0 := by simp
  have heq10 : Finsupp.single (0 : Fin 2) (2 - 1) + Finsupp.single 1 (1 - 1) =
      Finsupp.single 0 1 := by
    ext s; fin_cases s <;> simp
  rw [h10_0, h10_1, heq10, ite_eq_left rfl]
  norm_num

/-- Concrete evaluation of the `main.tex` line 1167 RHS at $x^2 y^1$, yielding `0`. -/
theorem coeff_x2_y1_paper_rmk_eq2 :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
      (pderiv 1 flatOneEgf + pderiv 1 flatOneEgf * X 0 * (formalExp (X 1) - 1) -
        X 0 ^ 2 * (formalExp (X 1) - 1)) = 0 := by
  have heq :
      pderiv 1 flatOneEgf + pderiv 1 flatOneEgf * X 0 * (formalExp (X 1) - 1) -
          X 0 ^ 2 * (formalExp (X 1) - 1) =
        X 0 + (pderiv 1 flatOneEgf - X 0) +
          (pderiv 1 flatOneEgf - X 0) * X 0 * (formalExp (X 1) - 1) := by
    ring
  rw [heq, coeff_x2_y1_paper_rmk_eq1]

/-- **Erratum #6 disproof (part 1, `main.tex` line 1163)**:
$\partial_y^2 F \neq x + (\partial_y F - x) + (\partial_y F - x) x (\exp(y) - 1)$
(witnessed at $x^2 y^1$: `1 ≠ 0`). -/
theorem pderiv_one_flatOneEgf_ne_paper_rmk_eq1 :
    pderiv 1 (pderiv 1 flatOneEgf) ≠
      X 0 + (pderiv 1 flatOneEgf - X 0) +
        (pderiv 1 flatOneEgf - X 0) * X 0 * (formalExp (X 1) - 1) := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) h
  rw [coeff_x2_y1_pderiv_one_pderiv_one_flatOneEgf, coeff_x2_y1_paper_rmk_eq1] at hc
  norm_num at hc

/-- **Erratum #6 disproof (part 2, `main.tex` line 1167)**:
$\partial_y^2 F \neq \partial_y F + \partial_y F \cdot x (\exp(y) - 1) - x^2 (\exp(y) - 1)$
(witnessed at $x^2 y^1$: `1 ≠ 0`). -/
theorem pderiv_one_flatOneEgf_ne_paper_rmk_eq2 :
    pderiv 1 (pderiv 1 flatOneEgf) ≠
      pderiv 1 flatOneEgf + pderiv 1 flatOneEgf * X 0 * (formalExp (X 1) - 1) -
        X 0 ^ 2 * (formalExp (X 1) - 1) := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) h
  rw [coeff_x2_y1_pderiv_one_pderiv_one_flatOneEgf, coeff_x2_y1_paper_rmk_eq2] at hc
  norm_num at hc

/-! ### Trivariate EGF `flatOneMultisetEgf`, `intZ`, `seriesB`, `seriesC`, and Erratum #7 -/

/-- The trivariate exponential generating function from Section 5 (`main.tex` lines 1100, 1177,
1271): $F(x, y, z) = \sum_{n \ge 1} \sum_{k \ge 1} \sum_{r \ge 1} f(\mathbf{1}_r; n, k) x^k
\frac{y^n}{n!} \frac{z^r}{r!}$ on `Fin 3` (`0 ↦ x`, `1 ↦ y`, `2 ↦ z`). Contrast with the Section 1
($n \ge 0$) variant `flatOneMultisetEgfZero`. -/
def flatOneMultisetEgf : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
    else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
      (((d 1).factorial * (d 2).factorial : ℕ) : ℚ)

/-- Definitional expansion of `flatOneMultisetEgf`. -/
theorem flatOneMultisetEgf_def :
    flatOneMultisetEgf =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
        else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
          (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneMultisetEgf`. -/
@[simp, grind =]
theorem coeff_flatOneMultisetEgf (d : Fin 3 →₀ ℕ) :
    coeff d flatOneMultisetEgf =
      if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
        (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- The run-distribution polynomial $\sum_{\alpha \in \mathrm{flat}(\mathcal{PF}_n(\mathbf{1}_r))}
x^{\mathrm{run}(\alpha)}$ for fixed `n` and `r`. -/
def flatOneMultisetRunPoly (n r : ℕ) : Polynomial ℚ :=
  ∑ α ∈ flatInsertionPF n (oneMultiset r), Polynomial.X ^ runCount α

/-- Definitional expansion of `flatOneMultisetRunPoly`. -/
theorem flatOneMultisetRunPoly_def (n r : ℕ) :
    flatOneMultisetRunPoly n r =
      ∑ α ∈ flatInsertionPF n (oneMultiset r), Polynomial.X ^ runCount α := by
  rfl

/-- Coefficient of $x^k$ in `flatOneMultisetRunPoly n r` equals
$f(\mathbf{1}_r; n, k)$. -/
@[simp, grind =]
theorem coeff_flatOneMultisetRunPoly (n r k : ℕ) :
    (flatOneMultisetRunPoly n r).coeff k = (flatInsCountRuns (oneMultiset r) n k : ℚ) := by
  rw [flatOneMultisetRunPoly_def]
  trans Polynomial.lcoeff ℚ k (∑ α ∈ flatInsertionPF n (oneMultiset r), Polynomial.X ^ runCount α)
  · rfl
  · rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [flatInsCountRuns_def, flatInsertionPFOfRuns_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h : runCount α = k
    · simp [h]
    · simp [h, Ne.symm h]

/-- The $y^n / n!$ coefficient series $g_n(x, z) = \sum_{k \ge 1} \sum_{r \ge 1}
f(\mathbf{1}_r; n, k) x^k \frac{z^r}{r!}$ on `Fin 2` (`0 ↦ x`, `1 ↦ z`). -/
def flatOneMultisetSlice (n : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦
    if d 0 = 0 ∨ d 1 = 0 then 0
    else (flatInsCountRuns (oneMultiset (d 1)) n (d 0) : ℚ) / ((d 1).factorial : ℚ)

/-- Definitional expansion of `flatOneMultisetSlice`. -/
theorem flatOneMultisetSlice_def (n : ℕ) :
    flatOneMultisetSlice n =
      fun d ↦
        if d 0 = 0 ∨ d 1 = 0 then 0
        else (flatInsCountRuns (oneMultiset (d 1)) n (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneMultisetSlice`. -/
@[simp, grind =]
theorem coeff_flatOneMultisetSlice (n : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (flatOneMultisetSlice n) =
      if d 0 = 0 ∨ d 1 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 1)) n (d 0) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Run-distribution equality (`main.tex` lines 1100–1102 and 1179):
at $(k, n, r)$ with $n, k, r \ge 1$, the coefficient of $F(x, y, z)$ equals both the
run-sum over $\mathrm{flat}(\mathcal{PF}_n(\mathbf{1}_r))$ and `coeff (k, r) g_n / n!`. -/
theorem flatOneMultisetEgf_coeff_eq_sum_flatInsertionPF (n k r : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    coeff (Finsupp.single 0 k + Finsupp.single 1 n + Finsupp.single 2 r) flatOneMultisetEgf =
      (∑ α ∈ flatInsertionPF n (oneMultiset r), if runCount α = k then (1 : ℚ) else 0) /
        ((n.factorial * r.factorial : ℕ) : ℚ) ∧
      coeff (Finsupp.single 0 k + Finsupp.single 1 n + Finsupp.single 2 r) flatOneMultisetEgf =
        coeff (Finsupp.single 0 k + Finsupp.single 1 r) (flatOneMultisetSlice n) /
          (n.factorial : ℚ) := by
  have hd0 : ((Finsupp.single (0 : Fin 3) k + Finsupp.single 1 n + Finsupp.single 2 r :
      Fin 3 →₀ ℕ) 0) = k := by simp
  have hd1 : ((Finsupp.single (0 : Fin 3) k + Finsupp.single 1 n + Finsupp.single 2 r :
      Fin 3 →₀ ℕ) 1) = n := by simp
  have hd2 : ((Finsupp.single (0 : Fin 3) k + Finsupp.single 1 n + Finsupp.single 2 r :
      Fin 3 →₀ ℕ) 2) = r := by simp
  have hs0 : ((Finsupp.single (0 : Fin 2) k + Finsupp.single 1 r : Fin 2 →₀ ℕ) 0) = k := by simp
  have hs1 : ((Finsupp.single (0 : Fin 2) k + Finsupp.single 1 r : Fin 2 →₀ ℕ) 1) = r := by simp
  have hsum : (∑ α ∈ flatInsertionPF n (oneMultiset r), if runCount α = k then (1 : ℚ) else 0) =
      (flatInsCountRuns (oneMultiset r) n k : ℚ) := by
    rw [flatInsCountRuns_def, flatInsertionPFOfRuns_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs <;> simp
  have hnot3 : ¬ (n = 0 ∨ k = 0 ∨ r = 0) := by omega
  have hnot2 : ¬ (k = 0 ∨ r = 0) := by omega
  rw [coeff_flatOneMultisetEgf, hd0, hd1, hd2, ite_eq_right hnot3, hsum,
    coeff_flatOneMultisetSlice, hs0, hs1, ite_eq_right hnot2, Nat.cast_mul, div_div,
    mul_comm (r.factorial : ℚ)]
  exact ⟨rfl, rfl⟩

/-- Formal integration $\int_0^z \cdot\,dt$ on `MvPowerSeries (Fin 3) ℚ`. -/
def intZ : MvPowerSeries (Fin 3) ℚ →ₗ[ℚ] MvPowerSeries (Fin 3) ℚ where
  toFun f d := if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) f / (d 2 : ℚ)
  map_add' f g := by
    ext d
    change (if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) (f + g) / (d 2 : ℚ)) =
      (if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) f / (d 2 : ℚ)) +
        (if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) g / (d 2 : ℚ))
    split_ifs <;> simp [map_add, add_div]
  map_smul' a f := by
    ext d
    change (if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) (a • f) / (d 2 : ℚ)) =
      a • (if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) f / (d 2 : ℚ))
    split_ifs <;> simp [smul_eq_mul, mul_div_assoc]

/-- Definitional expansion of `intZ`. -/
theorem intZ_def (f : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    intZ f d = if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) f / (d 2 : ℚ) := by
  rfl

/-- Coefficient formula for `intZ`. -/
@[simp, grind =]
theorem coeff_intZ (f : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    coeff d (intZ f) = if d 2 = 0 then 0 else coeff (d - Finsupp.single 2 1) f / (d 2 : ℚ) := by
  rfl

/-- Differentiating $\int_0^z f$ with respect to $z$ recovers $f$. -/
@[simp]
theorem pderiv_two_intZ (f : MvPowerSeries (Fin 3) ℚ) : pderiv 2 (intZ f) = f := by
  ext d
  rw [coeff_pderiv, coeff_intZ]
  have h2 : ((d + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = d 2 + 1 := by simp
  have hsub : d + Finsupp.single (2 : Fin 3) 1 - Finsupp.single 2 1 = d :=
    add_tsub_cancel_right d _
  have hne : (d 2 : ℚ) + 1 ≠ 0 := by positivity
  rw [h2, ite_eq_right (by omega), hsub, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Coefficient formula for `intZ (pderiv 2 f)`. -/
theorem coeff_intZ_pderiv_two (f : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    coeff d (intZ (pderiv 2 f)) = if d 2 = 0 then 0 else coeff d f := by
  rw [coeff_intZ]
  by_cases hd2 : d 2 = 0
  · rw [ite_eq_left hd2, ite_eq_left hd2]
  · rw [ite_eq_right hd2, ite_eq_right hd2, coeff_pderiv]
    have hle : Finsupp.single (2 : Fin 3) 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hd2)
    have hadd : d - Finsupp.single 2 1 + Finsupp.single 2 1 = d := tsub_add_cancel_of_le hle
    have h2 : (((d - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 : ℚ) + 1) = (d 2 : ℚ) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have hpos : 1 ≤ d 2 := Nat.pos_of_ne_zero hd2
      rw [Nat.cast_sub hpos, Nat.cast_one]
      ring
    have hne : (d 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2
    rw [hadd, h2]
    field_simp

/-- Fundamental theorem of formal calculus in $z$ when $z = 0$ terms vanish. -/
theorem intZ_pderiv_two_eq_self {f : MvPowerSeries (Fin 3) ℚ}
    (hf : ∀ d : Fin 3 →₀ ℕ, d 2 = 0 → coeff d f = 0) :
    intZ (pderiv 2 f) = f := by
  ext d
  rw [coeff_intZ_pderiv_two]
  split_ifs with h
  · exact (hf d h).symm
  · rfl

/-- Termwise $z$-integral of $F(x, y, z)$ (`main.tex` line 1184). -/
theorem intZ_flatOneMultisetEgf (d : Fin 3 →₀ ℕ) :
    coeff (d + Finsupp.single 2 1) (intZ flatOneMultisetEgf) =
      if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
        (((d 1).factorial * (d 2 + 1).factorial : ℕ) : ℚ) := by
  rw [coeff_intZ]
  have h2 : ((d + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = d 2 + 1 := by simp
  have hsub : d + Finsupp.single (2 : Fin 3) 1 - Finsupp.single 2 1 = d :=
    add_tsub_cancel_right d _
  rw [h2, ite_eq_right (by omega), hsub, coeff_flatOneMultisetEgf]
  split_ifs with h
  · rw [zero_div]
  · have hfac : ((d 2 + 1).factorial : ℚ) = ((d 2 : ℚ) + 1) * ((d 2).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : (d 2 : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    rw [hfac]
    field_simp

/-- Base count $f(\mathbf{1}_r; 1, 1) = 1$ (`main.tex` line 1193). -/
theorem flatInsCountRuns_oneMultiset_one_one (r : ℕ) :
    flatInsCountRuns (oneMultiset r) 1 1 = 1 :=
  (flatInsCountRuns_oneMultiset_one_one_aux r).1

/-- Base count $f(\mathbf{1}_r; 1, k) = 0$ for $k \neq 1$ (`main.tex` line 1194). -/
theorem flatInsCountRuns_oneMultiset_one_of_ne_one {r k : ℕ} (hk : k ≠ 1) :
    flatInsCountRuns (oneMultiset r) 1 k = 0 :=
  (flatInsCountRuns_oneMultiset_one_one_aux r).2 k hk

/-- Explicit coefficient formula for $\partial_y F(x, y, z)$. -/
theorem coeff_pderiv_one_flatOneMultisetEgf (d : Fin 3 →₀ ℕ) :
    coeff d (pderiv 1 flatOneMultisetEgf) =
      if d 0 = 0 ∨ d 2 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 2)) (d 1 + 1) (d 0) : ℚ) /
        (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rw [coeff_pderiv, coeff_flatOneMultisetEgf]
  have hd0 : ((d + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 0) = d 0 := by simp
  have hd1 : ((d + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 1) = d 1 + 1 := by simp
  have hd2 : ((d + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = d 2 := by simp
  rw [hd0, hd1, hd2]
  by_cases h02 : d 0 = 0 ∨ d 2 = 0
  · have h3 : d 1 + 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 := by
      rcases h02 with h0 | h2
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h2)
    rw [ite_eq_left h02, ite_eq_left h3, zero_mul]
  · have h3 : ¬ (d 1 + 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0) := by omega
    rw [ite_eq_right h02, ite_eq_right h3]
    have hfac : ((d 1 + 1).factorial : ℚ) = ((d 1 : ℚ) + 1) * ((d 1).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : (d 1 : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    rw [hfac]
    field_simp

/-- At $y = 0$, $\partial_y F(x, y, z)$ matches $x (\exp(z) - 1)$. -/
theorem pderiv_one_flatOneMultisetEgf_coeff_y_zero {d : Fin 3 →₀ ℕ} (hd : d 1 = 0) :
    coeff d (pderiv 1 flatOneMultisetEgf) = coeff d (X 0 * (formalExp (X 2) - 1)) := by
  rw [coeff_pderiv_one_flatOneMultisetEgf, coeff_X0_exp_X2_sub_one_fin3, hd]
  by_cases h02 : d 0 = 0 ∨ d 2 = 0
  · have hnot : ¬ (d 0 = 1 ∧ (0 : ℕ) = 0 ∧ 1 ≤ d 2) := by omega
    rw [ite_eq_left h02, ite_eq_right hnot]
  · rw [ite_eq_right h02]
    rcases eq_or_ne (d 0) 1 with hd0 | hd0
    · rw [hd0, flatInsCountRuns_oneMultiset_one_one, Nat.cast_one, Nat.factorial_zero,
        one_mul, ite_eq_left ⟨rfl, rfl, by omega⟩]
    · have hnot : ¬ (d 0 = 1 ∧ (0 : ℕ) = 0 ∧ 1 ≤ d 2) := fun ⟨h0, _, _⟩ ↦ hd0 h0
      rw [flatInsCountRuns_oneMultiset_one_of_ne_one hd0, Nat.cast_zero, zero_div,
        ite_eq_right hnot]

/-! ### Comparison with the Section 1 $n \ge 0$ index convention (`main.tex` line 221) -/

private lemma flatInsCountRuns_oneMultiset_zero_aux {r : ℕ} (hr : 1 ≤ r) :
    flatInsCountRuns (oneMultiset r) 0 1 = 1 ∧
      ∀ k : ℕ, k ≠ 1 → flatInsCountRuns (oneMultiset r) 0 k = 0 := by
  have hlen : 0 < 0 + (oneMultiset r).card := by rw [card_oneMultiset]; omega
  let w₀ : Fin (0 + (oneMultiset r).card) → ℕ := fun _ ↦ 1
  have hms₀ : wordMultiset w₀ = (Finset.Icc 1 0).val + oneMultiset r := by
    ext x
    rw [count_wordMultiset, Finset.Icc_eq_empty (by decide), Finset.empty_val, Multiset.zero_add,
      count_oneMultiset]
    by_cases hx : x = 1
    · subst hx
      simp [w₀, card_oneMultiset]
    · have hflt : (Finset.univ.filter fun i : Fin (0 + (oneMultiset r).card) ↦ w₀ i = x) =
          ∅ := by
        ext i; simp [w₀, Ne.symm hx]
      rw [hflt, Finset.card_empty, ite_eq_right hx]
  have hflat₀ : IsFlattened w₀ := isFlattened_of_monotone fun _ _ _ ↦ le_rfl
  have hrun₀ : runCount w₀ = 1 :=
    (runCount_eq_one_iff_monotone hlen w₀).mpr fun _ _ _ ↦ le_rfl
  have hw₀ : w₀ ∈ flatInsertionPFOfRuns 0 (oneMultiset r) 1 :=
    mem_flatInsertionPFOfRuns.mpr
      ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₀, hflat₀, hrun₀⟩
  have huniq : ∀ w ∈ flatInsertionPF 0 (oneMultiset r), w = w₀ := fun w hw ↦ by
    have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
    ext i
    have hm : w i ∈ (Finset.Icc 1 0).val + oneMultiset r := hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
    rw [Finset.Icc_eq_empty (by decide), Finset.empty_val, Multiset.zero_add,
      mem_oneMultiset] at hm
    exact hm.2
  constructor
  · have hsub : flatInsertionPFOfRuns 0 (oneMultiset r) 1 = {w₀} := by
      ext w
      rw [Finset.mem_singleton]
      exact ⟨fun hw ↦
          huniq w (mem_flatInsertionPF.mpr ⟨(mem_flatInsertionPFOfRuns.mp hw).1,
            (mem_flatInsertionPFOfRuns.mp hw).2.1⟩),
        fun h ↦ h ▸ hw₀⟩
    rw [flatInsCountRuns_def, hsub, Finset.card_singleton]
  · intro k hk
    rw [flatInsCountRuns_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hw_ins := mem_flatInsertionPF.mpr
      ⟨(mem_flatInsertionPFOfRuns.mp hw).1, (mem_flatInsertionPFOfRuns.mp hw).2.1⟩
    have heq := huniq w hw_ins
    have hrun := (mem_flatInsertionPFOfRuns.mp hw).2.2
    rw [heq, hrun₀] at hrun
    exact hk hrun.symm

/-- Base count at `n = 0` for `1 ≤ r`: $f(\mathbf{1}_r; 0, 1) = 1$ (realized by `1^r`). -/
theorem flatInsCountRuns_oneMultiset_zero_one {r : ℕ} (hr : 1 ≤ r) :
    flatInsCountRuns (oneMultiset r) 0 1 = 1 :=
  (flatInsCountRuns_oneMultiset_zero_aux hr).1

/-- Base count at `n = 0` for `1 ≤ r` and `k ≠ 1`: $f(\mathbf{1}_r; 0, k) = 0$. -/
theorem flatInsCountRuns_oneMultiset_zero_of_ne_one {r k : ℕ} (hr : 1 ≤ r) (hk : k ≠ 1) :
    flatInsCountRuns (oneMultiset r) 0 k = 0 :=
  (flatInsCountRuns_oneMultiset_zero_aux hr).2 k hk

/-- The Section 1 (`n ≥ 0, k ≥ 0, r ≥ 1`) trivariate EGF from `main.tex` line 221:
$\sum_{n \ge 0} \sum_{k \ge 0} \sum_{r \ge 1} f(\mathbf{1}_r; n, k) x^k \frac{y^n}{n!}
\frac{z^r}{r!}$. -/
def flatOneMultisetEgfZero : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦
    if d 2 = 0 then 0
    else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
      (((d 1).factorial * (d 2).factorial : ℕ) : ℚ)

/-- Definitional expansion of `flatOneMultisetEgfZero`. -/
theorem flatOneMultisetEgfZero_def :
    flatOneMultisetEgfZero =
      fun d ↦
        if d 2 = 0 then 0
        else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
          (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneMultisetEgfZero`. -/
@[simp, grind =]
theorem coeff_flatOneMultisetEgfZero (d : Fin 3 →₀ ℕ) :
    coeff d flatOneMultisetEgfZero =
      if d 2 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 2)) (d 1) (d 0) : ℚ) /
        (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- The Section 1 (`n ≥ 0, k ≥ 0, r ≥ 1`) sum from `main.tex` line 221 equals
`flatOneMultisetEgf + X 0 * (formalExp (X 2) - 1)`. -/
theorem flatOneMultisetEgf_zero_indexed_eq :
    flatOneMultisetEgfZero = flatOneMultisetEgf + X 0 * (formalExp (X 2) - 1) := by
  ext d
  rw [coeff_flatOneMultisetEgfZero, map_add, coeff_flatOneMultisetEgf,
    coeff_X0_exp_X2_sub_one_fin3]
  by_cases hd2 : d 2 = 0
  · rw [ite_eq_left hd2, ite_eq_left (Or.inr (Or.inr hd2)),
      ite_eq_right (fun ⟨_, _, h⟩ ↦ by omega), add_zero]
  · have hr : 1 ≤ d 2 := Nat.pos_of_ne_zero hd2
    rw [ite_eq_right hd2]
    by_cases hd1 : d 1 = 0
    · rw [hd1, Nat.factorial_zero, one_mul, ite_eq_left (Or.inl rfl), zero_add]
      rcases eq_or_ne (d 0) 1 with hd0 | hd0
      · rw [hd0, flatInsCountRuns_oneMultiset_zero_one hr, Nat.cast_one,
          ite_eq_left ⟨rfl, rfl, hr⟩]
      · rw [flatInsCountRuns_oneMultiset_zero_of_ne_one hr hd0, Nat.cast_zero, zero_div,
          ite_eq_right (fun ⟨h, _, _⟩ ↦ hd0 h)]
    · have hnot_exp : ¬ (d 0 = 1 ∧ d 1 = 0 ∧ 1 ≤ d 2) := fun ⟨_, h1, _⟩ ↦ hd1 h1
      rw [ite_eq_right hnot_exp, add_zero]
      by_cases hd0 : d 0 = 0
      · have hpos : 0 < d 1 + (oneMultiset (d 2)).card := by omega
        rw [hd0, flatInsCountRuns_eq_zero_of_zero hpos, Nat.cast_zero, zero_div,
          ite_eq_left (Or.inr (Or.inl rfl))]
      · rw [ite_eq_right (by omega)]

/-- **Erratum #9 witness (`main.tex` line 221 vs. line 1100)**: the `n ≥ 1` series
`flatOneMultisetEgf` differs from `flatOneMultisetEgfZero` at $x^1 y^0 z^1$ (`0 ≠ 1`). -/
theorem flatOneMultisetEgf_ne_zero_indexed :
    flatOneMultisetEgf ≠ flatOneMultisetEgfZero := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) h
  have h101_0 : ((Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 0) = 1 := by
    simp
  have h101_1 : ((Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 1) = 0 := by
    simp
  have h101_2 : ((Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2) = 1 := by
    simp
  rw [flatOneMultisetEgf_zero_indexed_eq, coeff_flatOneMultisetEgf, map_add,
    coeff_flatOneMultisetEgf, coeff_X0_exp_X2_sub_one_fin3, h101_0, h101_1, h101_2] at hc
  norm_num at hc

/-- Both the Section 1 (`n ≥ 0`) and Section 5 (`n ≥ 1`) versions of $F(x, y, z)$ have the exact
same partial derivative $\partial_y F(x, y, z)$. -/
theorem pderiv_one_flatOneMultisetEgf_zero_indexed_eq :
    pderiv 1 flatOneMultisetEgfZero = pderiv 1 flatOneMultisetEgf := by
  rw [flatOneMultisetEgf_zero_indexed_eq, map_add]
  have hkill : pderiv (1 : Fin 3)
      ((X 0 : MvPowerSeries (Fin 3) ℚ) * (formalExp (X (2 : Fin 3)) - 1)) = 0 := by
    have hX20 : constantCoeff (X (2 : Fin 3) : MvPowerSeries (Fin 3) ℚ) = 0 := by simp
    have h2 : pderiv (1 : Fin 3)
        (formalExp (X (2 : Fin 3) : MvPowerSeries (Fin 3) ℚ) - 1) = 0 := by
      rw [map_sub, Derivation.map_one_eq_zero, sub_zero, pderiv_formalExp hX20,
        pderiv_X_of_ne (by decide), mul_zero]
    rw [Derivation.leibniz, h2, smul_eq_mul, smul_eq_mul, mul_zero, pderiv_X_of_ne (by decide),
      mul_zero, add_zero]
  rw [hkill, add_zero]

end

end

end Papers.arxiv_2210_14206
