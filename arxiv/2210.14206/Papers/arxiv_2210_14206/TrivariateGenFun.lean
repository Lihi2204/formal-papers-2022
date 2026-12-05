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

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_2210_14206.GeneratingFunctions
public import Papers.arxiv_2210_14206.PermSeparateRuns

import PaperLib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic.FinCases
import Papers.arxiv_2210_14206.ManyOnesRecurrence
import Papers.arxiv_2210_14206.SeparateRuns
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Trivariate PIDE for $F(x, y, z)$, Erratum #7, and Separate-Run Generating Functions

This module completes Section 5 (`\label{Fxyzgenfunction}` and Erratum #7) and formalizes the
exponential generating functions for Remark `\label{gf_fun_2}` in Section 6 of Elder, Harris,
Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`), under standard
Lean axioms.

## Main declarations

* **Bivariate-to-trivariate embedding and $\partial_y F(x, y, z)$**:
  * `liftXY`: canonical inclusion `MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] MvPowerSeries (Fin 3) ℚ`.
  * `flatOneMultisetShifted1`, `pderiv_one_flatOneMultisetEgf_eq`,
    `pderiv_one_flatOneMultisetEgf_at_y_zero`: exact derivative formula
    $\partial_y F(x, y, z) = x(\exp(z) - 1) + \sum_{n, k, r \ge 1} f(\mathbf{1}_r; n + 1, k)
    x^k \frac{y^n}{n!} \frac{z^r}{r!}$.
* **Auxiliary series $B, C$ and trivariate PIDE**:
  * `seriesB`, `seriesB_eq`: integral-derivative identity
    $B = z(\partial_y F(x, y) - x) + \int_0^z (\partial_y F(x, y, t) - x(\exp(t) - 1))\,dt$.
  * `seriesC`, `seriesC_eq`: product identity
    $C = x(\exp(y) - 1)\bigl(B + x(\exp(z) - 1)\bigr)$.
  * `pderiv_one_flatOneMultisetEgf_eq_add`, `pderiv_one_flatOneMultisetEgf_pide`,
    `pderiv_one_flatOneMultisetEgf_pide_intZ`: repaired trivariate partial integro-differential
    equation for $F(x, y, z)$.
* **Erratum #7 disproofs**:
  * `subst_y_zero_pderiv_one_flatOneMultisetEgf_ne_paper`, `pderiv_one_flatOneMultisetEgf_ne_paper`
    (witnessed at $x^1 y^0 z^0$: `0 ≠ 1`), `seriesB_ne_paper` (at $x^1 y^0 z^1$: `0 ≠ -1`),
    `seriesC_ne_paper` (witnessed at $x^2 y^1 z^1$: `1 ≠ 0`), and
    `pderiv_one_flatOneMultisetEgf_ne_paper_pide` (witnessed at $x^1 y^0 z^0$: `0 ≠ 1`).
* **Separate-run generating functions**:
  * `permSepEgf`, `sepDistinctOnesEgf`, `sepSameOneEgf`, `sepAllWaysEgf`,
    `sepDistinctOnesEgf_eq_permSepEgf`, `sepSameOneEgf_eq_permSepEgf`, and
    `sepAllWaysEgf_eq_sum_permSepEgf`.

## Source correspondence

* `main.tex`:
  * Section 5 (`\label{sec:GenFunc}`, lines 1187–1273): `\label{Fxyzgenfunction}`.
  * Section 6 (`\label{sec:flattened_s_in_dif_runs}`, lines 1367–1371): `\label{gf_fun_2}`.

## Formalization Notes

* **Erratum #7 (`\label{Fxyzgenfunction}`, lines 1199–1205, 1214–1216, 1227, 1237, 1262, 1267)**:
  1. Line 1199 evaluates $\sum_{r \ge 1} x z^r / r!$ as $x \exp(z)$ instead of $x(\exp(z) - 1)$,
     introducing a spurious constant-in-$z$ term $x$ at $x^1 y^0 z^0$ in lines 1203–1216, 1227,
     1237, and 1267 (producing $-x z$ at $x^1 y^0 z^1$ in line 1237).
  2. Line 1262 writes $C = x \cdot B \cdot (\exp(y) - 1)$, dropping the $i = n$ ($m = 0$) boundary
     term $x^2 (\exp(y) - 1)(\exp(z) - 1)$ at $x^2 y^1 z^1$ (`1 ≠ 0`).
-/

namespace Papers.arxiv_2210_14206

public section

noncomputable section

open MvPowerSeries

/-! ### Private Fin 3 Power-Series Coefficient Helpers -/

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

private lemma coeff_X0_exp_X1_sub_one_fin3 (e : Fin 3 →₀ ℕ) :
    coeff e (X 0 * (formalExp (X 1 : MvPowerSeries (Fin 3) ℚ) - 1)) =
      if e 0 = 1 ∧ 1 ≤ e 1 ∧ e 2 = 0 then 1 / ((e 1).factorial : ℚ) else 0 := by
  rw [coeff_X_mul_eq]
  by_cases he0 : 1 ≤ e 0
  · rw [ite_eq_left he0, coeff_formalExp_X_sub_one]
    let e' : Fin 3 →₀ ℕ := e - Finsupp.single 0 1
    change (if e' = Finsupp.single 1 (e' 1) ∧ 1 ≤ e' 1 then 1 / ((e' 1).factorial : ℚ)
        else 0) =
      if e 0 = 1 ∧ 1 ≤ e 1 ∧ e 2 = 0 then 1 / ((e 1).factorial : ℚ) else 0
    have hsub1 : e' 1 = e 1 := by simp [e']
    by_cases hB : e 0 = 1 ∧ 1 ≤ e 1 ∧ e 2 = 0
    · have hA : e' = Finsupp.single 1 (e' 1) ∧ 1 ≤ e' 1 := by
        rw [hsub1]; refine ⟨?_, hB.2.1⟩; ext s; fin_cases s <;> simp [e', hB.1, hB.2.2]
      rw [ite_eq_left hA, ite_eq_left hB, hsub1]
    · have hA : ¬ (e' = Finsupp.single 1 (e' 1) ∧ 1 ≤ e' 1) := by
        rintro ⟨heq, h1⟩
        have hc0 : e 0 - 1 = 0 := by simpa [e'] using DFunLike.congr_fun heq 0
        have hc2 : e 2 = 0 := by simpa [e'] using DFunLike.congr_fun heq 2
        exact hB ⟨by omega, hsub1 ▸ h1, hc2⟩
      rw [ite_eq_right hA, ite_eq_right hB]
  · have hB : ¬ (e 0 = 1 ∧ 1 ≤ e 1 ∧ e 2 = 0) := fun h ↦ he0 (by omega)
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

private lemma coeff_mul_X0_exp_X1_sub_one_fin3 (G : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    coeff d (X 0 * (formalExp (X 1) - 1) * G) =
      if d 0 = 0 ∨ d 1 = 0 then 0 else
        ∑ i ∈ Finset.Icc 1 (d 1),
          coeff (Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - i) +
            Finsupp.single 2 (d 2)) G / (i.factorial : ℚ) := by
  rw [mul_comm (X 0 * (formalExp (X 1) - 1)) G, coeff_mul]
  by_cases hd : d 0 = 0 ∨ d 1 = 0
  · rw [ite_eq_left hd]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hp0 : p.1 0 + p.2 0 = d 0 := by rw [← Finsupp.add_apply, hp]
    have hp1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hp]
    have hnot : ¬ (p.2 0 = 1 ∧ 1 ≤ p.2 1 ∧ p.2 2 = 0) := by omega
    rw [coeff_X0_exp_X1_sub_one_fin3, ite_eq_right hnot, mul_zero]
  · rw [ite_eq_right hd]
    push Not at hd
    rw [← Finset.sum_filter_of_ne (p := fun p ↦ p.2 0 = 1 ∧ 1 ≤ p.2 1 ∧ p.2 2 = 0)
      (fun p _ hne ↦ by
        by_contra hp
        apply hne
        rw [coeff_X0_exp_X1_sub_one_fin3, ite_eq_right hp, mul_zero])]
    refine Finset.sum_bij (fun p _ ↦ p.2 1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hp.1]
      exact Finset.mem_Icc.mpr ⟨hp.2.2.1, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
      have heq2 : p₁.2 = p₂.2 := by
        ext s
        fin_cases s
        · exact hp₁.2.1.trans hp₂.2.1.symm
        · exact h
        · exact hp₁.2.2.2.trans hp₂.2.2.2.symm
      have heq1 : p₁.1 = p₂.1 := by
        ext s
        have h1 := DFunLike.congr_fun hp₁.1 s
        have h2 := DFunLike.congr_fun hp₂.1 s
        have h2s := DFunLike.congr_fun heq2 s
        simp only [Finsupp.add_apply] at h1 h2
        omega
      exact Prod.ext heq1 heq2
    · obtain ⟨hi1, hid⟩ := Finset.mem_Icc.mp hi
      refine ⟨(Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - i) + Finsupp.single 2 (d 2),
        Finsupp.single 0 1 + Finsupp.single 1 i), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨?_, by simp, by simp [hi1], by simp⟩
        ext s
        fin_cases s <;> simp <;> omega
      · simp
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp0 : p.1 0 + p.2 0 = d 0 := by rw [← Finsupp.add_apply, hp.1]
      have hp1 : p.1 1 + p.2 1 = d 1 := by rw [← Finsupp.add_apply, hp.1]
      have hp2 : p.1 2 + p.2 2 = d 2 := by rw [← Finsupp.add_apply, hp.1]
      have hp1_eq : p.1 = Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - p.2 1) +
          Finsupp.single 2 (d 2) := by
        ext s
        fin_cases s <;> simp <;> omega
      rw [coeff_X0_exp_X1_sub_one_fin3, ite_eq_left hp.2, hp1_eq]
      ring

private lemma coeff_subst_X0_zero_X2 (f : MvPowerSeries (Fin 3) ℚ) (d : Fin 3 →₀ ℕ) :
    coeff d (subst ![X 0, (0 : MvPowerSeries (Fin 3) ℚ), X 2] f) =
      if d 1 = 0 then coeff d f else 0 := by
  have hs : HasSubst ![X 0, (0 : MvPowerSeries (Fin 3) ℚ), X 2] :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [coeff_subst hs]
  have hprod_eq (m : Fin 3 →₀ ℕ) :
      (m.prod fun s e ↦ (![X 0, (0 : MvPowerSeries (Fin 3) ℚ), X 2] s) ^ e) =
        if m 1 = 0 then monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) (1 : ℚ)
        else 0 := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_three]
    change (X 0 : MvPowerSeries (Fin 3) ℚ) ^ m 0 * (0 : MvPowerSeries (Fin 3) ℚ) ^ m 1 *
        (X 2 : MvPowerSeries (Fin 3) ℚ) ^ m 2 =
      if m 1 = 0 then monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) (1 : ℚ) else 0
    by_cases hm1 : m 1 = 0
    · rw [hm1, ite_eq_left rfl, pow_zero, mul_one, X_pow_eq, X_pow_eq, monomial_mul_monomial,
        one_mul]
    · rw [ite_eq_right hm1, zero_pow hm1, mul_zero, zero_mul]
  by_cases hd1 : d 1 = 0
  · have hd_eq : Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single 2 (d 2) = d := by
      ext s; fin_cases s <;> simp [hd1]
    rw [ite_eq_left hd1,
      finsum_eq_single _ (Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single 2 (d 2))]
    · have hm1z : ((Finsupp.single (0 : Fin 3) (d 0) +
          Finsupp.single (2 : Fin 3) (d 2) : Fin 3 →₀ ℕ) 1) = 0 := by simp
      have hm0 : ((Finsupp.single (0 : Fin 3) (d 0) +
          Finsupp.single (2 : Fin 3) (d 2) : Fin 3 →₀ ℕ) 0) = d 0 := by simp
      have hm2 : ((Finsupp.single (0 : Fin 3) (d 0) +
          Finsupp.single (2 : Fin 3) (d 2) : Fin 3 →₀ ℕ) 2) = d 2 := by simp
      rw [hprod_eq, ite_eq_left hm1z, coeff_monomial, hm0, hm2, ite_eq_left hd_eq.symm, hd_eq,
        smul_eq_mul, mul_one]
    · intro m hm
      rw [hprod_eq]
      split_ifs with hm1
      · rw [coeff_monomial, smul_eq_mul]
        have hne : d ≠ Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2) := fun heq ↦ hm <| by
          ext s; fin_cases s
          · simpa using (DFunLike.congr_fun heq 0).symm
          · simp [hm1]
          · simpa using (DFunLike.congr_fun heq 2).symm
        rw [ite_eq_right hne, mul_zero]
      · simp
  · rw [ite_eq_right hd1]
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    rw [hprod_eq]
    split_ifs with hm1
    · rw [coeff_monomial, smul_eq_mul]
      have hne : d ≠ Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2) := fun heq ↦ hd1 <| by
        simpa using DFunLike.congr_fun heq 1
      rw [ite_eq_right hne, mul_zero]
    · simp

/-! ### Bivariate-to-Trivariate Lifting and $\partial_y F(x, y, z)$ -/

/-- Canonical embedding of bivariate power series in $(x, y)$ into trivariate power series in
$(x, y, z)$. -/
def liftXY : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] MvPowerSeries (Fin 3) ℚ :=
  rename Fin.castSuccEmb

/-- Definitional expansion of `liftXY`. -/
theorem liftXY_def :
    (liftXY : MvPowerSeries (Fin 2) ℚ →ₐ[ℚ] MvPowerSeries (Fin 3) ℚ) =
      rename Fin.castSuccEmb := by
  rfl

/-- Coefficient formula for `liftXY`. -/
@[simp, grind =]
theorem coeff_liftXY (f : MvPowerSeries (Fin 2) ℚ) (e : Fin 3 →₀ ℕ) :
    coeff e (liftXY f) =
      if e 2 = 0 then coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) f else 0 := by
  have hnot2 : (2 : Fin 3) ∉ Set.range Fin.castSuccEmb := by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp at hj
  by_cases he2 : e 2 = 0
  · let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
    have hemb : Finsupp.embDomain Fin.castSuccEmb e2 = e := by
      ext s
      fin_cases s
      · change (Finsupp.embDomain Fin.castSuccEmb e2) (Fin.castSuccEmb 0) = e 0
        rw [Finsupp.embDomain_apply_self]
        simp [e2]
      · change (Finsupp.embDomain Fin.castSuccEmb e2) (Fin.castSuccEmb 1) = e 1
        rw [Finsupp.embDomain_apply_self]
        simp [e2]
      · change (Finsupp.embDomain Fin.castSuccEmb e2) 2 = e 2
        rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot2, he2]
    rw [ite_eq_left he2, liftXY_def]
    conv_lhs => rw [← hemb]
    rw [coeff_embDomain_rename]
  · rw [ite_eq_right he2, liftXY_def]
    exact coeff_rename_eq_zero_of_apply_ne_zero Fin.castSuccEmb f hnot2 he2

/-- Action of `liftXY` on coordinate generators `X i`. -/
@[simp]
theorem liftXY_X (i : Fin 2) : liftXY (X i : MvPowerSeries (Fin 2) ℚ) = X i.castSucc :=
  rename_X Fin.castSuccEmb i

/-- The $n \ge 1$ shifted tail of $\partial_y F(x, y, z)$:
$\sum_{n \ge 1} \sum_{k \ge 1} \sum_{r \ge 1} f(\mathbf{1}_r; n + 1, k)
x^k \frac{y^n}{n!} \frac{z^r}{r!}$. -/
def flatOneMultisetShifted1 : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
    else (flatInsCountRuns (oneMultiset (d 2)) (d 1 + 1) (d 0) : ℚ) /
      (((d 1).factorial * (d 2).factorial : ℕ) : ℚ)

/-- Definitional expansion of `flatOneMultisetShifted1`. -/
theorem flatOneMultisetShifted1_def :
    flatOneMultisetShifted1 =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
        else (flatInsCountRuns (oneMultiset (d 2)) (d 1 + 1) (d 0) : ℚ) /
          (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Coefficient formula for `flatOneMultisetShifted1`. -/
@[simp, grind =]
theorem coeff_flatOneMultisetShifted1 (d : Fin 3 →₀ ℕ) :
    coeff d flatOneMultisetShifted1 =
      if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 2)) (d 1 + 1) (d 0) : ℚ) /
        (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Valid $y$-derivative decomposition (`\label{Fxyzgenfunction}` repaired):
$\partial_y F(x, y, z) = x(\exp(z) - 1) + \sum_{n \ge 1} \sum_{k \ge 1} \sum_{r \ge 1}
f(\mathbf{1}_r; n + 1, k) x^k \frac{y^n}{n!} \frac{z^r}{r!}$. -/
theorem pderiv_one_flatOneMultisetEgf_eq :
    pderiv 1 flatOneMultisetEgf = X 0 * (formalExp (X 2) - 1) + flatOneMultisetShifted1 := by
  ext d
  rw [map_add]
  by_cases hd1 : d 1 = 0
  · rw [pderiv_one_flatOneMultisetEgf_coeff_y_zero hd1, coeff_flatOneMultisetShifted1,
      ite_eq_left (Or.inl hd1), add_zero]
  · rw [coeff_pderiv_one_flatOneMultisetEgf, coeff_X0_exp_X2_sub_one_fin3,
      coeff_flatOneMultisetShifted1]
    have hnot_exp : ¬ (d 0 = 1 ∧ d 1 = 0 ∧ 1 ≤ d 2) := fun ⟨_, h1, _⟩ ↦ hd1 h1
    rw [ite_eq_right hnot_exp, zero_add]
    by_cases h02 : d 0 = 0 ∨ d 2 = 0
    · have h3 : d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 := Or.inr h02
      rw [ite_eq_left h02, ite_eq_left h3]
    · have h3 : ¬ (d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0) := by omega
      rw [ite_eq_right h02, ite_eq_right h3]

/-- Evaluating $\partial_y F(x, y, z)$ at $y = 0$ gives $x(\exp(z) - 1)$ (Erratum #7 repair of
`main.tex` lines 1199–1200). -/
theorem pderiv_one_flatOneMultisetEgf_at_y_zero :
    subst ![X 0, (0 : MvPowerSeries (Fin 3) ℚ), X 2] (pderiv 1 flatOneMultisetEgf) =
      X 0 * (formalExp (X 2) - 1) := by
  ext d
  rw [coeff_subst_X0_zero_X2]
  by_cases hd1 : d 1 = 0
  · rw [ite_eq_left hd1, pderiv_one_flatOneMultisetEgf_coeff_y_zero hd1]
  · rw [ite_eq_right hd1, coeff_X0_exp_X2_sub_one_fin3,
      ite_eq_right (fun ⟨_, h1, _⟩ ↦ hd1 h1)]

/-! ### Auxiliary Series `seriesB`, `seriesC`, and the Trivariate PIDE -/

/-- The auxiliary series $B(x, y, z) = \sum_{n \ge 1} \sum_{k \ge 1} \sum_{r \ge 1}
f(\mathbf{1}_{r - 1}; n + 1, k) x^k \frac{y^n}{n!} \frac{z^r}{r!}$ from
`\label{Fxyzgenfunction}` (`main.tex` line 1221). -/
def seriesB : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
    else (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1) (d 0) : ℚ) /
      (((d 1).factorial * (d 2).factorial : ℕ) : ℚ)

/-- Definitional expansion of `seriesB`. -/
theorem seriesB_def :
    seriesB =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
        else (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1) (d 0) : ℚ) /
          (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Coefficient formula for `seriesB`. -/
@[simp, grind =]
theorem coeff_seriesB (d : Fin 3 →₀ ℕ) :
    coeff d seriesB =
      if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
      else (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1) (d 0) : ℚ) /
        (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Repaired integral-derivative identity for $B(x, y, z)$ (`main.tex` line 1237):
$B = z(\partial_y F(x, y) - x) + \int_0^z (\partial_y F(x, y, t) - x(\exp(t) - 1))\,dt$. -/
theorem seriesB_eq :
    seriesB =
      X 2 * liftXY (pderiv 1 flatOneEgf - X 0) +
        intZ (pderiv 1 flatOneMultisetEgf - X 0 * (formalExp (X 2) - 1)) := by
  ext d
  rw [coeff_seriesB, map_add, coeff_X_mul_eq, coeff_intZ, pderiv_one_flatOneMultisetEgf_eq,
    add_sub_cancel_left]
  by_cases hd2 : d 2 = 0
  · rw [hd2, ite_eq_left (Or.inr (Or.inr rfl)), ite_eq_right (by omega), ite_eq_left rfl,
      add_zero]
  · rw [ite_eq_right hd2, ite_eq_left (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd2))]
    have hsub2 : ((d - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = d 2 - 1 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hsub0 : ((d - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 0) = d 0 := by simp
    have hsub1 : ((d - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 1) = d 1 := by simp
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd2)) with hd2_1 | hd2_gt
    · have hd2_eq : d 2 = 1 := hd2_1.symm
      rw [coeff_liftXY, coeff_flatOneMultisetShifted1, hsub2, hsub0, hsub1, hd2_eq, Nat.sub_self,
        ite_eq_left rfl, ite_eq_left (Or.inr (Or.inr rfl)), zero_div, add_zero, map_sub, coeff_X]
      by_cases hd1 : d 1 = 0
      · have hs0 : ((Finsupp.single (0 : Fin 2) (d 0) +
            Finsupp.single (1 : Fin 2) (d 1) : Fin 2 →₀ ℕ) 0) = d 0 := by simp
        rw [ite_eq_left (Or.inl hd1), pderiv_one_flatOneEgf_coeff_y_zero (by simp [hd1]), hs0]
        have hiff : (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1)) =
            Finsupp.single 0 1 ↔ d 0 = 1 := by
          constructor
          · intro h
            simpa using DFunLike.congr_fun h 0
          · intro h
            ext s; fin_cases s <;> simp [h, hd1]
        by_cases hd0 : d 0 = 1
        · rw [ite_eq_left hd0, ite_eq_left (hiff.mpr hd0), sub_self]
        · rw [ite_eq_right hd0, ite_eq_right (mt hiff.mp hd0), sub_self]
      · have hne : (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1)) ≠
            Finsupp.single 0 1 := fun h ↦ hd1 <| by simpa using DFunLike.congr_fun h 1
        rw [ite_eq_right hne, sub_zero, coeff_pderiv_one_flatOneEgf]
        have hs0 : ((Finsupp.single (0 : Fin 2) (d 0) +
            Finsupp.single (1 : Fin 2) (d 1) : Fin 2 →₀ ℕ) 0) = d 0 := by simp
        have hs1 : ((Finsupp.single (0 : Fin 2) (d 0) +
            Finsupp.single (1 : Fin 2) (d 1) : Fin 2 →₀ ℕ) 1) = d 1 := by simp
        rw [hs0, hs1]
        by_cases hd0 : d 0 = 0
        · rw [hd0, ite_eq_left (Or.inr (Or.inl rfl)), flattenedPermCount_succ_zero, Nat.cast_zero,
            zero_div]
        · have hnot3 : ¬ (d 1 = 0 ∨ d 0 = 0 ∨ (1 : ℕ) = 0) := by omega
          rw [ite_eq_right hnot3, flatInsCountRuns_zero_eq_flattenedPermCount, Nat.factorial_one,
            mul_one]
    · have hd2_sub_ne : d 2 - 1 ≠ 0 := by omega
      rw [coeff_liftXY, hsub2, ite_eq_right hd2_sub_ne, zero_add,
        coeff_flatOneMultisetShifted1, hsub2, hsub0, hsub1]
      by_cases h10 : d 1 = 0 ∨ d 0 = 0
      · have h3a : d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 := by
          rcases h10 with h1 | h0
          · exact Or.inl h1
          · exact Or.inr (Or.inl h0)
        have h3b : d 1 = 0 ∨ d 0 = 0 ∨ d 2 - 1 = 0 := by
          rcases h10 with h1 | h0
          · exact Or.inl h1
          · exact Or.inr (Or.inl h0)
        rw [ite_eq_left h3a, ite_eq_left h3b, zero_div]
      · have h3a : ¬ (d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0) := by omega
        have h3b : ¬ (d 1 = 0 ∨ d 0 = 0 ∨ d 2 - 1 = 0) := by omega
        rw [ite_eq_right h3a, ite_eq_right h3b]
        have hfac : ((d 2).factorial : ℚ) = (d 2 : ℚ) * ((d 2 - 1).factorial : ℚ) := by
          have hd2_succ : d 2 = (d 2 - 1) + 1 := by omega
          conv_lhs => rw [hd2_succ, Nat.factorial_succ]
          conv_rhs => rw [hd2_succ]
          push_cast
          ring
        push_cast
        rw [hfac]
        ring

/-- The auxiliary series $C(x, y, z) = \sum_{n \ge 1} \sum_{k \ge 1} \sum_{r \ge 1}
\left(\sum_{i = 1}^n \binom{n}{i} f(\mathbf{1}_{r - 1}; n + 1 - i, k - 1)\right)
x^k \frac{y^n}{n!} \frac{z^r}{r!}$ from `\label{Fxyzgenfunction}` (`main.tex` line 1242). -/
def seriesC : MvPowerSeries (Fin 3) ℚ :=
  fun d ↦
    if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
    else (∑ i ∈ Finset.Icc 1 (d 1),
        (Nat.choose (d 1) i : ℚ) *
          (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1 - i) (d 0 - 1) : ℚ)) /
      (((d 1).factorial * (d 2).factorial : ℕ) : ℚ)

/-- Definitional expansion of `seriesC`. -/
theorem seriesC_def :
    seriesC =
      fun d ↦
        if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
        else (∑ i ∈ Finset.Icc 1 (d 1),
            (Nat.choose (d 1) i : ℚ) *
              (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1 - i) (d 0 - 1) : ℚ)) /
          (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Coefficient formula for `seriesC`. -/
@[simp, grind =]
theorem coeff_seriesC (d : Fin 3 →₀ ℕ) :
    coeff d seriesC =
      if d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 then 0
      else (∑ i ∈ Finset.Icc 1 (d 1),
          (Nat.choose (d 1) i : ℚ) *
            (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1 - i) (d 0 - 1) : ℚ)) /
        (((d 1).factorial * (d 2).factorial : ℕ) : ℚ) := by
  rfl

/-- Repaired product formula for $C(x, y, z)$ (`main.tex` line 1262):
$C = x(\exp(y) - 1)\bigl(B + x(\exp(z) - 1)\bigr)$. -/
theorem seriesC_eq :
    seriesC = X 0 * (formalExp (X 1) - 1) * (seriesB + X 0 * (formalExp (X 2) - 1)) := by
  ext d
  rw [coeff_seriesC, coeff_mul_X0_exp_X1_sub_one_fin3]
  by_cases h01 : d 0 = 0 ∨ d 1 = 0
  · have h3 : d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 := by
      rcases h01 with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    rw [ite_eq_left h3, ite_eq_left h01]
  · have hnot01 : ¬ (d 0 = 0 ∨ d 1 = 0) := h01
    rw [ite_eq_right hnot01]
    by_cases hd2 : d 2 = 0
    · rw [ite_eq_left (Or.inr (Or.inr hd2))]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_add, coeff_seriesB, coeff_X0_exp_X2_sub_one_fin3]
      have he2 : ((Finsupp.single (0 : Fin 3) (d 0 - 1) + Finsupp.single 1 (d 1 - i) +
          Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 2) = 0 := by simp [hd2]
      rw [he2, ite_eq_left (Or.inr (Or.inr rfl)), ite_eq_right (by omega), add_zero, zero_div]
    · have hnot3 : ¬ (d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0) := by omega
      rw [ite_eq_right hnot3]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hid⟩ := Finset.mem_Icc.mp hi
      let e : Fin 3 →₀ ℕ :=
        Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - i) + Finsupp.single 2 (d 2)
      have he0 : e 0 = d 0 - 1 := by simp [e]
      have he1 : e 1 = d 1 - i := by simp [e]
      have he2 : e 2 = d 2 := by simp [e]
      change (Nat.choose (d 1) i : ℚ) *
          (flatInsCountRuns (oneMultiset (d 2 - 1)) (d 1 + 1 - i) (d 0 - 1) : ℚ) *
          (((d 1).factorial * (d 2).factorial : ℕ) : ℚ)⁻¹ =
        coeff e (seriesB + X 0 * (formalExp (X 2) - 1)) * ((i.factorial : ℚ))⁻¹
      rw [map_add, coeff_seriesB, coeff_X0_exp_X2_sub_one_fin3, he0, he1, he2]
      have hch_q : ((d 1).choose i : ℚ) * (i.factorial : ℚ) * ((d 1 - i).factorial : ℚ) =
          ((d 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
      have hch_ne : ((d 1).choose i : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hid))
      have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfni : ((d 1 - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfd2 : ((d 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      by_cases hd01 : d 0 = 1
      · have he0z : d 0 - 1 = 0 := by omega
        rw [he0z, ite_eq_left (Or.inr (Or.inl rfl)),
          ite_eq_right (fun ⟨h, _, _⟩ ↦ by omega), add_zero, zero_mul,
          flatInsCountRuns_eq_zero_of_zero (by rw [card_oneMultiset]; omega),
          Nat.cast_zero, mul_zero, zero_mul]
      · rcases eq_or_lt_of_le hid with rfl | hilt
        · rw [Nat.sub_self, ite_eq_left (Or.inl rfl), zero_add,
            show d 1 + 1 - d 1 = 1 by omega]
          rcases eq_or_ne (d 0 - 1) 1 with hd02 | hd02
          · rw [hd02, flatInsCountRuns_oneMultiset_one_one, Nat.choose_self, Nat.cast_one,
              one_mul, ite_eq_left ⟨rfl, rfl, Nat.pos_of_ne_zero hd2⟩, one_div]
            push_cast
            field_simp
          · rw [flatInsCountRuns_oneMultiset_one_of_ne_one hd02, Nat.cast_zero, mul_zero,
              zero_mul, ite_eq_right (fun ⟨h, _, _⟩ ↦ hd02 h), zero_mul]
        · have hne_e : ¬ (d 1 - i = 0 ∨ d 0 - 1 = 0 ∨ d 2 = 0) := by omega
          have hne_exp : ¬ (d 0 - 1 = 1 ∧ d 1 - i = 0 ∧ 1 ≤ d 2) := fun ⟨_, h1, _⟩ ↦ by omega
          rw [ite_eq_right hne_e, ite_eq_right hne_exp, add_zero,
            show d 1 + 1 - i = d 1 - i + 1 by omega]
          push_cast
          rw [← hch_q]
          field_simp

/-- Additive decomposition of $\partial_y F(x, y, z)$ (`main.tex` line 1267 repaired):
$\partial_y F(x, y, z) = x(\exp(z) - 1) + B + C$. -/
theorem pderiv_one_flatOneMultisetEgf_eq_add :
    pderiv 1 flatOneMultisetEgf = X 0 * (formalExp (X 2) - 1) + seriesB + seriesC := by
  ext d
  rw [map_add, map_add, coeff_pderiv_one_flatOneMultisetEgf, coeff_X0_exp_X2_sub_one_fin3,
    coeff_seriesB, coeff_seriesC]
  by_cases h02 : d 0 = 0 ∨ d 2 = 0
  · have h3 : d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0 := Or.inr h02
    have hnot_exp : ¬ (d 0 = 1 ∧ d 1 = 0 ∧ 1 ≤ d 2) := fun ⟨h0, _, h2⟩ ↦ by omega
    rw [ite_eq_left h02, ite_eq_right hnot_exp, ite_eq_left h3, ite_eq_left h3, add_zero, add_zero]
  · rw [ite_eq_right h02]
    by_cases hd1 : d 1 = 0
    · rw [hd1, ite_eq_left (Or.inl rfl), add_zero, ite_eq_left (Or.inl rfl), add_zero,
        Nat.factorial_zero, one_mul]
      rcases eq_or_ne (d 0) 1 with h1 | hne1
      · rw [h1, flatInsCountRuns_oneMultiset_one_one, Nat.cast_one,
          ite_eq_left ⟨rfl, rfl, by omega⟩]
      · rw [flatInsCountRuns_oneMultiset_one_of_ne_one hne1, Nat.cast_zero, zero_div,
          ite_eq_right (fun ⟨h0, _, _⟩ ↦ hne1 h0)]
    · have hnot3 : ¬ (d 1 = 0 ∨ d 0 = 0 ∨ d 2 = 0) := by omega
      have hnot_exp : ¬ (d 0 = 1 ∧ d 1 = 0 ∧ 1 ≤ d 2) := fun ⟨_, h1, _⟩ ↦ hd1 h1
      rw [ite_eq_right hnot_exp, zero_add, ite_eq_right hnot3, ite_eq_right hnot3,
        flatInsCountRuns_oneMultiset_rec_binom (Nat.pos_of_ne_zero (by omega))
          (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega)),
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_sum, add_div]
      simp only [Nat.cast_mul]

/-- Repaired trivariate PIDE:
$\partial_y F(x, y, z) = x(\exp(z) - 1) + B + x(\exp(y) - 1)(B + x(\exp(z) - 1))$. -/
theorem pderiv_one_flatOneMultisetEgf_pide :
    pderiv 1 flatOneMultisetEgf =
      X 0 * (formalExp (X 2) - 1) + seriesB +
        X 0 * (formalExp (X 1) - 1) * (seriesB + X 0 * (formalExp (X 2) - 1)) := by
  rw [pderiv_one_flatOneMultisetEgf_eq_add, seriesC_eq]

/-- Expanded integral-differential PIDE substituting `seriesB_eq` into
`pderiv_one_flatOneMultisetEgf_pide`. -/
theorem pderiv_one_flatOneMultisetEgf_pide_intZ :
    let B := X 2 * liftXY (pderiv 1 flatOneEgf - X 0) +
      intZ (pderiv 1 flatOneMultisetEgf - X 0 * (formalExp (X 2) - 1))
    pderiv 1 flatOneMultisetEgf =
      X 0 * (formalExp (X 2) - 1) + B +
        X 0 * (formalExp (X 1) - 1) * (B + X 0 * (formalExp (X 2) - 1)) := by
  dsimp only
  rw [← seriesB_eq]
  exact pderiv_one_flatOneMultisetEgf_pide

/-! ### Erratum #7 Concrete Disproofs -/

private lemma coeff_100_X0_formalExp_X2 :
    coeff (Finsupp.single (0 : Fin 3) 1)
      ((X 0 : MvPowerSeries (Fin 3) ℚ) * formalExp (X 2)) = 1 := by
  have h100_0 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 0) = 1 := by simp
  have h100_1 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 1) = 0 := by simp
  have h100_2 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = 0 := by simp
  rw [show (X 0 : MvPowerSeries (Fin 3) ℚ) * formalExp (X 2) =
      (X 0 : MvPowerSeries (Fin 3) ℚ) * (formalExp (X 2 : MvPowerSeries (Fin 3) ℚ) - 1) +
        X 0 by ring,
    map_add, coeff_X0_exp_X2_sub_one_fin3, coeff_X, h100_0, h100_1, h100_2]
  simp

/-- **Erratum #7 disproof (part 1a, `main.tex` line 1199)**:
$(\partial_y F)(x, 0, z) \neq x \exp(z)$, witnessed at $x^1 y^0 z^0$ (`0 ≠ 1`). -/
theorem subst_y_zero_pderiv_one_flatOneMultisetEgf_ne_paper :
    subst ![X 0, (0 : MvPowerSeries (Fin 3) ℚ), X 2] (pderiv 1 flatOneMultisetEgf) ≠
      X 0 * formalExp (X 2) := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1)) h
  have hL : coeff (Finsupp.single 0 1)
      (subst ![X 0, (0 : MvPowerSeries (Fin 3) ℚ), X 2] (pderiv 1 flatOneMultisetEgf)) = 0 := by
    rw [pderiv_one_flatOneMultisetEgf_at_y_zero, coeff_X0_exp_X2_sub_one_fin3]
    simp
  rw [hL, coeff_100_X0_formalExp_X2] at hc
  norm_num at hc

/-- **Erratum #7 disproof (part 1b, `main.tex` lines 1204–1205)**:
$\partial_y F \neq x \exp(z) + \mathrm{tail}$, witnessed at $x^1 y^0 z^0$ (`0 ≠ 1`). -/
theorem pderiv_one_flatOneMultisetEgf_ne_paper :
    pderiv 1 flatOneMultisetEgf ≠ X 0 * formalExp (X 2) + flatOneMultisetShifted1 := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1)) h
  have hL : coeff (Finsupp.single 0 1) (pderiv 1 flatOneMultisetEgf) = 0 := by
    rw [coeff_pderiv_one_flatOneMultisetEgf]
    simp
  have hR : coeff (Finsupp.single 0 1)
      (X 0 * formalExp (X 2) + flatOneMultisetShifted1) = 1 := by
    rw [map_add, coeff_100_X0_formalExp_X2, coeff_flatOneMultisetShifted1]
    simp
  rw [hL, hR] at hc
  norm_num at hc

/-- **Erratum #7 disproof (part 2, `main.tex` line 1237)**:
$B \neq z(\partial_y F(x, y) - x) + \int_0^z (\partial_y F(x, y, t) - x \exp(t))\,dt$,
witnessed at $x^1 y^0 z^1$ (`0 ≠ -1`). -/
theorem seriesB_ne_paper :
    seriesB ≠
      X 2 * liftXY (pderiv 1 flatOneEgf - X 0) +
        intZ (pderiv 1 flatOneMultisetEgf - X 0 * formalExp (X 2)) := by
  intro h
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hc := congrArg (coeff d) h
  have hd0 : d 0 = 1 := by simp [d]
  have hd1 : d 1 = 0 := by simp [d]
  have hd2 : d 2 = 1 := by simp [d]
  have hL : coeff d seriesB = 0 := by
    rw [coeff_seriesB, hd1, ite_eq_left (Or.inl rfl)]
  have hsub : d - Finsupp.single 2 1 = Finsupp.single 0 1 := by
    ext s; fin_cases s <;> simp [d]
  have hR : coeff d (X 2 * liftXY (pderiv 1 flatOneEgf - X 0) +
      intZ (pderiv 1 flatOneMultisetEgf - X 0 * formalExp (X 2))) = -1 := by
    rw [map_add, coeff_X_mul_eq, hd2, ite_eq_left (le_rfl), hsub, coeff_liftXY]
    have h100_0 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 0) = 1 := by simp
    have h100_1 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 1) = 0 := by simp
    have h100_2 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = 0 := by simp
    rw [h100_2, ite_eq_left rfl, h100_0, h100_1, map_sub,
      pderiv_one_flatOneEgf_coeff_y_zero (by simp), coeff_X]
    simp only [Finsupp.single_zero, add_zero, Finsupp.single_eq_same, ite_true]
    rw [sub_self, zero_add, coeff_intZ, hd2, ite_eq_right (by decide : (1 : ℕ) ≠ 0), hsub,
      map_sub, coeff_pderiv_one_flatOneMultisetEgf, h100_0, h100_2, ite_eq_left (Or.inr rfl),
      coeff_100_X0_formalExp_X2]
    norm_num
  rw [hL, hR] at hc
  norm_num at hc

/-- **Erratum #7 disproof (part 3, `main.tex` line 1262)**:
$C \neq x \cdot B \cdot (\exp(y) - 1)$, witnessed at $x^2 y^1 z^1$ (`1 ≠ 0`). -/
theorem seriesC_ne_paper :
    seriesC ≠ X 0 * seriesB * (formalExp (X 1) - 1) := by
  intro h
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hc := congrArg (coeff d) h
  have hd0 : d 0 = 2 := by simp [d]
  have hd1 : d 1 = 1 := by simp [d]
  have hd2 : d 2 = 1 := by simp [d]
  have hL : coeff d seriesC = 1 := by
    rw [coeff_seriesC, hd0, hd1, hd2, ite_eq_right (by decide), Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_self, Nat.sub_self, flatInsCountRuns_oneMultiset_one_one]
    norm_num
  have hR : coeff d (X 0 * seriesB * (formalExp (X 1) - 1)) = 0 := by
    rw [show X 0 * seriesB * (formalExp (X 1) - 1) =
        X 0 * (formalExp (X 1) - 1) * seriesB by ring,
      coeff_mul_X0_exp_X1_sub_one_fin3, hd0, hd1, hd2, ite_eq_right (by decide), Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, coeff_seriesB]
    have he1 : ((Finsupp.single (0 : Fin 3) (2 - 1) + Finsupp.single 1 0 +
        Finsupp.single 2 1 : Fin 3 →₀ ℕ) 1) = 0 := by simp
    rw [he1, ite_eq_left (Or.inl rfl), zero_div]
  rw [hL, hR] at hc
  norm_num at hc

/-- **Erratum #7 disproof (part 4, `main.tex` line 1267)**:
substituting $x \exp(z)$ for $x(\exp(z) - 1)$ in the full PIDE fails at $x^1 y^0 z^0$ (`0 ≠ 1`). -/
theorem pderiv_one_flatOneMultisetEgf_ne_paper_pide :
    pderiv 1 flatOneMultisetEgf ≠
      X 0 * formalExp (X 2) + seriesB + X 0 * seriesB * (formalExp (X 1) - 1) := by
  intro h
  have hc := congrArg (coeff (Finsupp.single 0 1)) h
  have h100_0 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 0) = 1 := by simp
  have h100_1 : ((Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 1) = 0 := by simp
  have hL : coeff (Finsupp.single 0 1) (pderiv 1 flatOneMultisetEgf) = 0 := by
    rw [coeff_pderiv_one_flatOneMultisetEgf]
    simp
  have hR : coeff (Finsupp.single 0 1)
      (X 0 * formalExp (X 2) + seriesB + X 0 * seriesB * (formalExp (X 1) - 1)) = 1 := by
    rw [map_add, map_add, show X 0 * seriesB * (formalExp (X 1) - 1) =
        X 0 * (formalExp (X 1) - 1) * seriesB by ring,
      coeff_mul_X0_exp_X1_sub_one_fin3, h100_0, h100_1, ite_eq_left (Or.inr rfl), add_zero,
      coeff_seriesB, h100_1, ite_eq_left (Or.inl rfl), add_zero, coeff_100_X0_formalExp_X2]
  rw [hL, hR] at hc
  norm_num at hc

/-! ### Separate-Run Exponential Generating Functions -/

/-- The exponential generating function $F^{[s + 1]}(x, u) = \sum_{n \ge 0} \sum_{k \ge 0}
f^{(s + 1)}(n + s + 1, k) x^k \frac{u^n}{n!}$ on `Fin 2` (`0 ↦ x`, `1 ↦ u`). -/
def permSepEgf (s : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (flattenedPermSepCount (d 1 + s + 1) (d 0) (s + 1) : ℚ) / ((d 1).factorial : ℚ)

/-- Definitional expansion of `permSepEgf`. -/
theorem permSepEgf_def (s : ℕ) :
    permSepEgf s =
      fun d ↦ (flattenedPermSepCount (d 1 + s + 1) (d 0) (s + 1) : ℚ) /
        ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `permSepEgf`. -/
@[simp, grind =]
theorem coeff_permSepEgf (s : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (permSepEgf s) =
      (flattenedPermSepCount (d 1 + s + 1) (d 0) (s + 1) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- The exponential generating function for $h^{(s + 1)}(\mathbf{1}_r; n + s + 1, k)$
(first $s + 1$ distinct integers and all $r + 1$ ones in separate runs) on `Fin 2` (`0 ↦ x`,
`1 ↦ u`). -/
def sepDistinctOnesEgf (r s : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (flatInsSepDistinctOnesCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) /
    ((d 1).factorial : ℚ)

/-- Definitional expansion of `sepDistinctOnesEgf`. -/
theorem sepDistinctOnesEgf_def (r s : ℕ) :
    sepDistinctOnesEgf r s =
      fun d ↦ (flatInsSepDistinctOnesCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) /
        ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `sepDistinctOnesEgf`. -/
@[simp, grind =]
theorem coeff_sepDistinctOnesEgf (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (sepDistinctOnesEgf r s) =
      (flatInsSepDistinctOnesCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) /
        ((d 1).factorial : ℚ) := by
  rfl

/-- The exponential generating function for $g^{(s + 1)}(\mathbf{1}_r; n + s + 1, k)$
(first $s + 1$ distinct integers in separate runs and all ones in the first run) on `Fin 2`. -/
def sepSameOneEgf (r s : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (flatInsSepSameOneCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) /
    ((d 1).factorial : ℚ)

/-- Definitional expansion of `sepSameOneEgf`. -/
theorem sepSameOneEgf_def (r s : ℕ) :
    sepSameOneEgf r s =
      fun d ↦ (flatInsSepSameOneCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) /
        ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `sepSameOneEgf`. -/
@[simp, grind =]
theorem coeff_sepSameOneEgf (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (sepSameOneEgf r s) =
      (flatInsSepSameOneCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- The exponential generating function for $f^{(s + 1)}(\mathbf{1}_r; n + s + 1, k)$
(first $s + 1$ distinct integers in separate runs with all compositions of ones) on `Fin 2`. -/
def sepAllWaysEgf (r s : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (flatInsSepCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) / ((d 1).factorial : ℚ)

/-- Definitional expansion of `sepAllWaysEgf`. -/
theorem sepAllWaysEgf_def (r s : ℕ) :
    sepAllWaysEgf r s =
      fun d ↦ (flatInsSepCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- Coefficient formula for `sepAllWaysEgf`. -/
@[simp, grind =]
theorem coeff_sepAllWaysEgf (r s : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (sepAllWaysEgf r s) =
      (flatInsSepCount r (d 1 + s + 1) (d 0) (s + 1) : ℚ) / ((d 1).factorial : ℚ) := by
  rfl

/-- EGF identity for `sepDistinctOnesEgf`: the exponential generating function
for $h^{(s + 1)}(\mathbf{1}_r; n + s + 1, k)$ equals $F^{[s + r + 1]}(x, u)$. -/
theorem sepDistinctOnesEgf_eq_permSepEgf (r s : ℕ) :
    sepDistinctOnesEgf r s = permSepEgf (s + r) := by
  ext d
  rw [coeff_sepDistinctOnesEgf, coeff_permSepEgf,
    show d 1 + s + 1 = (d 1 + s) + 1 by omega,
    flatInsSepDistinctOnesCount_eq_flattenedPermSepCount,
    show d 1 + s + r + 1 = d 1 + (s + r) + 1 by omega,
    show s + r + 1 = s + r + 1 by rfl]

/-- EGF identity for `sepSameOneEgf` (`\label{thm:s_split_v1}` / `\label{gf_fun_2}`): the
exponential generating function for $g^{(s + 1)}(\mathbf{1}_r; n + s + 1, k)$ equals
$F^{[s + 1]}(x, u)$. -/
theorem sepSameOneEgf_eq_permSepEgf (r s : ℕ) :
    sepSameOneEgf r s = permSepEgf s := by
  ext d
  rw [coeff_sepSameOneEgf, coeff_permSepEgf,
    show d 1 + s + 1 = (d 1 + s) + 1 by omega,
    flatInsSepSameOneCount_eq_flattenedPermSepCount]

/-- EGF decomposition for `sepAllWaysEgf` (`\label{thm:s_split_all_ways}` / `\label{gf_fun_2}`):
$F^{(s + 1)}(\mathbf{1}_r; x, u) = \sum_{x = 1}^{r + 1} \binom{r}{x - 1}
F^{[s + x]}(x, u)$. -/
theorem sepAllWaysEgf_eq_sum_permSepEgf (r s : ℕ) :
    sepAllWaysEgf r s =
      ∑ x ∈ Finset.Icc 1 (r + 1), (r.choose (x - 1) : ℚ) • permSepEgf (s + (x - 1)) := by
  ext d
  rw [coeff_sepAllWaysEgf, map_sum, show d 1 + s + 1 = (d 1 + s) + 1 by omega,
    flatInsSepCount_eq_sum_composition, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul, coeff_smul, coeff_permSepEgf]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Finset.mem_Icc.mp hx).1
  rw [Nat.add_sub_cancel, Composition.card_filter_length_succ_eq_choose,
    flatInsSepDistinctOnesCount_eq_flattenedPermSepCount, Nat.cast_mul, mul_assoc,
    show d 1 + s + m + 1 = d 1 + (s + m) + 1 by omega]

/-- Non-vacuous witness evaluation of `sepDistinctOnesEgf`: at $(x^2, u^3)$ with $r = 1, s = 0$,
`coeff (2, 3) (sepDistinctOnesEgf 1 0) = 7 / 6`. -/
theorem coeff_two_three_sepDistinctOnesEgf_one_zero :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 3) (sepDistinctOnesEgf 1 0) = 7 / 6 := by
  rw [sepDistinctOnesEgf_eq_permSepEgf, coeff_permSepEgf]
  have h0 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 3 : Fin 2 →₀ ℕ) 0) = 2 := by simp
  have h1 : ((Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 3 : Fin 2 →₀ ℕ) 1) = 3 := by simp
  rw [h0, h1, show 3 + (0 + 1) + 1 = 5 from rfl, show 0 + 1 + 1 = 2 from rfl,
    flattenedPermSepCount_five_two_two]
  norm_num [Nat.factorial]

end

end

end Papers.arxiv_2210_14206
