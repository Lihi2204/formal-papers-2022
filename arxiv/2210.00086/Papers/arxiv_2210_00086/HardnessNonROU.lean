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

public import Papers.arxiv_2210_00086.Defs
public import Papers.arxiv_2210_00086.Hardness
public import PaperLib.Computability.Complexity.ThreePartition.Defs
public import PaperLib.NumberTheory.Polynomial.LacunaryPolynomial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Complexity Lower Bounds for a Single Equation: Non-ROU Reduction (`arXiv:2210.00086`, §2.2)

This module formalizes the algebraic reduction of Section 2.2 of Mandel–Ushakov
(`arXiv:2210.00086v2`) for non-root-of-unity bases $\alpha \in \overline{\mathbb{Q}}^\times
\setminus \mathcal{U}$ (see `Papers.arxiv_2210_00086.HardnessNonROUPolyTime` for the
polynomial-time Karp reduction and `Corollary 2.6`):

1. **Lenstra lacunary splitting & uniqueness of exponential representations (`Lemma 2.4`,
   `Proposition 2.3`)**:
   - `lenstraSeparationConstant` ($c(\alpha, s)$) and `lenstra_lacunary_split_iff`.
   - `unique_solution_exp_equality_of_le` and `unique_solution_exp_equality`: any solution $x$
     to $\sum_i \alpha^{x_i} = \sum_i \alpha^{p_i}$ with gap $p_{i+1} - p_i \ge c(\alpha, s)$
     is a permutation of $p$.
2. **Reduction from `3-Partition` (`Proposition 2.5`)**:
   - `threePartToExpEqScaled`, `threePartToExpEqGap`, `threePartToExpEq`,
     `threePartToExpEqGap_hasSolution_iff`, and `threePartToExpEq_hasSolution_iff` (reducing
     `threePartitionLanguage` to `ExpEquation` and bounding every solution by
     $0 \le x_i \le 2 c k L$).
   - **Erratum (`threePartToExpEq_not_perm_unique_example`)**: explicit counterexample under
     standard Lean axioms at $I = \langle 1, 15, [4, 5, 6] \rangle$, $\alpha = 2$ showing
     solutions to `eq:3-part` need not be unique up to a permutation.
-/

public section

namespace Papers.arxiv_2210_00086

open Polynomial Computability PaperLib PaperLib.Polynomial

/-! ### Lenstra Separation Constant and Lacunary Splitting (`Lemma 2.4`) -/

/-- Effective Lenstra separation constant
`c(α, s) = ⌈3 (log 2 + 2 log s) / κ(deg(α))⌉` from `Proposition 2.3`, where
`κ(d) = NumberField.voutierSimpleLowerBound d`. -/
@[expose] noncomputable def lenstraSeparationConstant (α : AlgebraicClosure ℚ) (s : ℕ) : ℕ :=
  Nat.ceil (3 * (Real.log 2 + 2 * Real.log (s : ℝ)) /
    NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree)

theorem lenstraSeparationConstant_def (α : AlgebraicClosure ℚ) (s : ℕ) :
    lenstraSeparationConstant α s =
      Nat.ceil (3 * (Real.log 2 + 2 * Real.log (s : ℝ)) /
        NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) := rfl

private lemma voutierSimpleLowerBound_minpoly_pos (α : AlgebraicClosure ℚ) :
    0 < NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree :=
  NumberField.voutierSimpleLowerBound_pos (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α))

theorem one_le_lenstraSeparationConstant (α : AlgebraicClosure ℚ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ lenstraSeparationConstant α s := by
  rw [lenstraSeparationConstant_def, Nat.one_le_ceil_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
  have hκ : 0 < NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree :=
    voutierSimpleLowerBound_minpoly_pos α
  exact div_pos (by linarith) hκ

theorem lenstraSeparationConstant_mono (α : AlgebraicClosure ℚ) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁)
    (hs : s₁ ≤ s₂) : lenstraSeparationConstant α s₁ ≤ lenstraSeparationConstant α s₂ := by
  rw [lenstraSeparationConstant_def, lenstraSeparationConstant_def]
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (by
    have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast hs₁
    have hs12 : (s₁ : ℝ) ≤ s₂ := by exact_mod_cast hs
    have hl := Real.log_le_log hs1 hs12
    linarith) (voutierSimpleLowerBound_minpoly_pos α).le)

theorem three_mul_div_le_lenstraSeparationConstant (α : AlgebraicClosure ℚ) (s : ℕ) :
    3 * ((Real.log 2 + 2 * Real.log (s : ℝ)) /
      NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) ≤
      (lenstraSeparationConstant α s : ℝ) := by
  rw [lenstraSeparationConstant_def, ← mul_div_assoc]
  exact Nat.le_ceil _

/-- **Lemma 2.4 (`le:Lenstra`)**: if $P = P_0 + X^r P_1 \in \mathbb{Z}[X]$ has $k$ monomials
($P_0 = 0 \lor \deg P_0 < r$) and satisfies Lenstra's gap inequality relative to
$\kappa(d) = \mathrm{voutierSimpleLowerBound}(\deg\alpha)$ when $P_0, P_1 \ne 0$, then
$P(\alpha) = 0 \iff P_0(\alpha) = 0 \land P_1(\alpha) = 0$. -/
theorem lenstra_lacunary_split_iff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      (Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
        Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ)) /
          NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree <
        (r : ℝ) - (P₀.natDegree : ℝ)) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_div_voutierSimple_lt
    (Algebra.IsAlgebraic.isAlgebraic α) hα0 hord le_rfl hdeg hgap

/-! ### Uniqueness of Lacunary Exponential Representations (`Proposition 2.3`) -/

private lemma zpow_sum_shift_eq_iff {s : ℕ} {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (m : ℤ) (x p : Fin s → ℤ) :
    (∑ i : Fin s, α ^ (x i) = ∑ i : Fin s, α ^ (p i)) ↔
      (∑ i : Fin s, α ^ (x i - m) = ∑ i : Fin s, α ^ (p i - m)) := by
  have hshift : ∀ f : Fin s → ℤ,
      (∑ i : Fin s, α ^ (f i - m)) * α ^ m = ∑ i : Fin s, α ^ (f i) := fun f ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zpow_add₀ hα0, sub_add_cancel]
  refine ⟨fun h ↦ mul_right_cancel₀ (zpow_ne_zero m hα0)
    ((hshift x).trans (h.trans (hshift p).symm)),
    fun h ↦ (hshift x).symm.trans ((congrArg (· * α ^ m) h).trans (hshift p))⟩

private lemma poly_diff_of_exps_props (α : AlgebraicClosure ℚ)
    {s : ℕ} (xp pp : Fin s → ℕ)
    (hdiff : ∑ i : Fin s, α ^ (pp i) - ∑ i : Fin s, α ^ (xp i) = 0) :
    let P : ℤ[X] := ∑ i : Fin s, X ^ (pp i) - ∑ i : Fin s, X ^ (xp i)
    aeval α P = 0 ∧ P.support.card ≤ 2 * s ∧ natAbsMax P ≤ s := by
  intro P
  have haev : aeval α P = 0 := by
    simp only [P, map_sub, map_sum, map_pow, aeval_X]
    exact hdiff
  have hsupp_card : P.support.card ≤ 2 * s := by
    have hsub : P.support ⊆ (Finset.univ.image pp) ∪ (Finset.univ.image xp) := by
      intro e he
      rw [mem_support_iff] at he
      simp only [P, coeff_sub, finsetSum_coeff] at he
      by_contra hnone
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hnone
      have h1 : (∑ i : Fin s, (X ^ pp i : ℤ[X]).coeff e) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hnone.1 i))]
      have h2 : (∑ i : Fin s, (X ^ xp i : ℤ[X]).coeff e) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hnone.2 i))]
      rw [h1, h2, sub_self] at he
      exact he rfl
    calc P.support.card
        ≤ ((Finset.univ.image pp) ∪ (Finset.univ.image xp)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image pp).card + (Finset.univ.image xp).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin s)).card + (Finset.univ : Finset (Fin s)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * s := by simp; omega
  have hnatAbs : natAbsMax P ≤ s := by
    refine natAbsMax_le_iff.mpr fun e ↦ ?_
    simp only [P, coeff_sub, finsetSum_coeff, coeff_X_pow]
    set a : ℤ := ∑ i : Fin s, if e = pp i then (1 : ℤ) else 0
    set b : ℤ := ∑ i : Fin s, if e = xp i then (1 : ℤ) else 0
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    have ha_le : a ≤ (s : ℤ) := by
      calc a ≤ ∑ _i : Fin s, (1 : ℤ) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = (s : ℤ) := by simp
    have hb_le : b ≤ (s : ℤ) := by
      calc b ≤ ∑ _i : Fin s, (1 : ℤ) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = (s : ℤ) := by simp
    have hab : (a - b).natAbs ≤ s := by omega
    exact hab
  exact ⟨haev, hsupp_card, hnatAbs⟩

private lemma voutier_gap_lt_of_real_gap (α : AlgebraicClosure ℚ) {s : ℕ} (hs : 1 ≤ s)
    {P : ℤ[X]} (hcard : P.support.card ≤ 2 * s) (hmax : natAbsMax P ≤ s) (hP : P ≠ 0) :
    (Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ)) /
      NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree <
      (lenstraSeparationConstant α s : ℝ) / 3 := by
  have hκ : 0 < NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree :=
    voutierSimpleLowerBound_minpoly_pos α
  have h1_max : 1 ≤ natAbsMax P := one_le_natAbsMax_of_ne_zero hP
  have hlog_max : Real.log (natAbsMax P : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log (by exact_mod_cast h1_max) (by exact_mod_cast hmax)
  have hnum_lt : Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ) <
      Real.log 2 + 2 * Real.log (s : ℝ) := by
    by_cases hc2 : P.support.card ≤ 1
    · have hc_eq : P.support.card = 1 :=
        le_antisymm hc2 (Finset.card_pos.mpr (support_nonempty.mpr hP))
      have hlog0 : Real.log ((P.support.card : ℝ) - 1) = 0 := by simp [hc_eq]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogs : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
      linarith
    · have h2c : 2 ≤ P.support.card := by omega
      have hcm1_pos : (0 : ℝ) < (P.support.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ P.support.card := by exact_mod_cast h2c
        linarith
      have hcm1_lt : (P.support.card : ℝ) - 1 < 2 * (s : ℝ) := by
        have : (P.support.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
        linarith
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
      have hlog_c : Real.log ((P.support.card : ℝ) - 1) < Real.log (2 * (s : ℝ)) :=
        Real.log_lt_log hcm1_pos hcm1_lt
      rw [Real.log_mul (by norm_num) hs_pos.ne'] at hlog_c
      linarith
  have hdiv_lt : (Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ)) /
      NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree <
      (Real.log 2 + 2 * Real.log (s : ℝ)) /
        NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree :=
    div_lt_div_of_pos_right hnum_lt hκ
  have hce := three_mul_div_le_lenstraSeparationConstant α s
  linarith

private lemma aeval_lacunary_split_at (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {s : ℕ} (hs : 1 ≤ s) {P : ℤ[X]} (hcard : P.support.card ≤ 2 * s)
    (hmax : natAbsMax P ≤ s) (r : ℕ) (hP : aeval α P = 0)
    (hgap : (lacunaryLow r P).natDegree + (lenstraSeparationConstant α s + 2) / 3 ≤ r) :
    aeval α (lacunaryLow r P) = 0 ∧ aeval α (lacunaryHigh r P) = 0 := by
  have hdecomp : P = lacunaryLow r P + X ^ r * lacunaryHigh r P :=
    (lacunaryLow_add_X_pow_mul_lacunaryHigh r P).symm
  have hP' : aeval α (lacunaryLow r P + X ^ r * lacunaryHigh r P) = 0 := by
    rwa [← hdecomp]
  refine (lenstra_lacunary_split_iff hα0 hord (lacunaryLow_eq_zero_or_natDegree_lt r P)
    fun h0 h1 ↦ ?_).mp hP'
  have hne0 : lacunaryLow r P + X ^ r * lacunaryHigh r P ≠ 0 := by
    intro hz
    have hlow := lacunaryLow_eq_of_add_X_pow_mul (P₁ := lacunaryHigh r P)
      (lacunaryLow_eq_zero_or_natDegree_lt r P)
    rw [hz, lacunaryLow_zero] at hlow
    exact h0 hlow.symm
  have hv := voutier_gap_lt_of_real_gap α hs (hdecomp ▸ hcard) (hdecomp ▸ hmax) hne0
  have hstep : (lenstraSeparationConstant α s : ℝ) / 3 ≤
      ((lenstraSeparationConstant α s + 2) / 3 : ℕ) := by
    have hnat : lenstraSeparationConstant α s ≤ 3 * ((lenstraSeparationConstant α s + 2) / 3) := by
      omega
    have hreal : (lenstraSeparationConstant α s : ℝ) ≤
        3 * (((lenstraSeparationConstant α s + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hgapR : (((lacunaryLow r P).natDegree : ℝ) +
      ((lenstraSeparationConstant α s + 2) / 3 : ℕ)) ≤ (r : ℝ) := by exact_mod_cast hgap
  linarith

private lemma unique_solution_exp_equality_aux {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {s : ℕ} {c : ℕ} (hc : lenstraSeparationConstant α s ≤ c)
    (p x : Fin s → ℕ)
    (hp_mono : ∀ i j : Fin s, i < j → (c : ℕ) + p i ≤ p j)
    (hx_mono : Monotone x)
    (hsum : ∑ i : Fin s, α ^ (x i) = ∑ i : Fin s, α ^ (p i)) :
    ∀ i : Fin s, x i = p i := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · intro i; exact Fin.elim0 i
    · have hs1 : 1 ≤ s := hs_pos
      set K : ℕ := (lenstraSeparationConstant α s + 2) / 3
      have hK_three : 3 * K ≤ lenstraSeparationConstant α s + 2 := by
        dsimp only [K]; omega
      have h1K : 1 ≤ K := by
        have := one_le_lenstraSeparationConstant α hs1
        dsimp only [K]; omega
      have hcK : 3 * K - 2 ≤ c := by omega
      have hdiff : ∑ i : Fin s, α ^ (p i) - ∑ i : Fin s, α ^ (x i) = 0 := by
        have hsum' : ∑ i : Fin s, α ^ (x i : ℕ) = ∑ i : Fin s, α ^ (p i : ℕ) := hsum
        rw [hsum', sub_self]
      have hprops := poly_diff_of_exps_props α x p hdiff
      set P : ℤ[X] := ∑ i : Fin s, X ^ (p i) - ∑ i : Fin s, X ^ (x i)
      have haevP : aeval α P = 0 := hprops.1
      have hcardP : P.support.card ≤ 2 * s := hprops.2.1
      have hmaxP : natAbsMax P ≤ s := hprops.2.2
      have hsupp_in : ∀ e ∈ P.support, (∃ i : Fin s, e = p i) ∨ (∃ i : Fin s, e = x i) := by
        intro e he
        rw [mem_support_iff] at he
        simp only [P, coeff_sub, finsetSum_coeff] at he
        by_contra hnone
        push Not at hnone
        have h1 : (∑ i : Fin s, (X ^ p i : ℤ[X]).coeff e) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [coeff_X_pow, ite_eq_right_iff.mpr (fun (h : e = p i) ↦ absurd h (hnone.1 i))]
        have h2 : (∑ i : Fin s, (X ^ x i : ℤ[X]).coeff e) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [coeff_X_pow, ite_eq_right_iff.mpr (fun (h : e = x i) ↦ absurd h (hnone.2 i))]
        rw [h1, h2, sub_self] at he
        exact he rfl
      have hsplit_gen : ∀ (r₁ r₂ : ℕ), r₁ < r₂ →
          (∀ e ∈ P.support, e + K ≤ r₁ ∨ e = r₁ ∨ r₂ ≤ e) →
          (r₁ + K ≤ r₂) →
          P.coeff r₁ = 0 := fun r₁ r₂ hr12 hgap_e hrK ↦ by
        have hlow1_deg : lacunaryLow r₁ P = 0 ∨ (lacunaryLow r₁ P).natDegree + K ≤ r₁ := by
          by_cases h0 : lacunaryLow r₁ P = 0
          · exact Or.inl h0
          · right
            have hm := mem_support_iff.mpr (leadingCoeff_ne_zero.mpr h0)
            have hm' : (lacunaryLow r₁ P).coeff (lacunaryLow r₁ P).natDegree ≠ 0 := by
              simpa using hm
            rw [coeff_lacunaryLow] at hm'
            split_ifs at hm' with hlt
            · rcases hgap_e _ (mem_support_iff.mpr hm') with hle | heq | hge
              · exact hle
              · omega
              · omega
            · simp at hm'
        have h1 : aeval α (lacunaryLow r₁ P) = 0 ∧ aeval α (lacunaryHigh r₁ P) = 0 := by
          rcases hlow1_deg with h0 | hle
          · have hdecomp : P = 0 + X ^ r₁ * lacunaryHigh r₁ P := by
              conv_lhs => rw [← lacunaryLow_add_X_pow_mul_lacunaryHigh r₁ P, h0]
            rw [hdecomp] at haevP
            have hsp := (lenstra_lacunary_split_iff hα0 hord (Or.inl rfl)
              (fun hne _ ↦ absurd rfl hne)).mp haevP
            exact ⟨by simp [h0], hsp.2⟩
          · exact aeval_lacunary_split_at α hα0 hord hs1 hcardP hmaxP r₁ haevP hle
        have hlow2_eq : lacunaryLow r₂ P = lacunaryLow r₁ P + monomial r₁ (P.coeff r₁) := by
          ext e
          rw [coeff_add, coeff_lacunaryLow, coeff_lacunaryLow, coeff_monomial_apply]
          by_cases he1 : e < r₁
          · simp [he1, show e < r₂ by omega, show r₁ ≠ e by omega]
          · by_cases he_eq : e = r₁
            · subst he_eq; simp [hr12]
            · simp only [he1, ↓reduceIte, zero_add,
                ite_eq_right_iff.mpr (fun (h : r₁ = e) ↦ absurd h.symm he_eq)]
              split_ifs with he2
              · by_contra hne
                have hne' : P.coeff e ≠ 0 := fun h ↦ hne h
                rcases hgap_e e (mem_support_iff.mpr hne') with h | h | h <;> omega
              · rfl
        have h2_split : aeval α (lacunaryLow r₂ P) = 0 ∧ aeval α (lacunaryHigh r₂ P) = 0 := by
          have hdeg_r2 : (lacunaryLow r₂ P).natDegree + K ≤ r₂ := by
            by_cases h0 : lacunaryLow r₂ P = 0
            · simp [h0]; omega
            · have hm := mem_support_iff.mpr (leadingCoeff_ne_zero.mpr h0)
              have hm' : (lacunaryLow r₂ P).coeff (lacunaryLow r₂ P).natDegree ≠ 0 := by
                simpa using hm
              rw [coeff_lacunaryLow] at hm'
              split_ifs at hm' with hlt
              · rcases hgap_e _ (mem_support_iff.mpr hm') with h | h | h <;> omega
              · simp at hm'
          exact aeval_lacunary_split_at α hα0 hord hs1 hcardP hmaxP r₂ haevP hdeg_r2
        have hmon0 : aeval α (monomial r₁ (P.coeff r₁)) = 0 := by
          have h := h2_split.1
          rw [hlow2_eq, map_add, h1.1, zero_add] at h
          exact h
        rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
          eq_intCast] at hmon0
        have hc0 : ((P.coeff r₁ : ℤ) : AlgebraicClosure ℚ) = 0 :=
          (mul_eq_zero.mp hmon0).resolve_right (pow_ne_zero r₁ hα0)
        exact_mod_cast hc0
      have hwindow : ∀ t : Fin s, ∃ i : Fin s, p t < x i + K ∧ x i < p t + K := by
        intro t
        by_contra hnone
        push Not at hnone
        have hgap_e : ∀ e ∈ P.support, e + K ≤ p t ∨ e = p t ∨ p t + K ≤ e := by
          intro e he
          rcases hsupp_in e he with ⟨j, rfl⟩ | ⟨i, rfl⟩
          · rcases lt_trichotomy j t with hlt | rfl | hgt
            · left
              have hpjt := hp_mono j t hlt
              omega
            · right; left; rfl
            · right; right
              have hptj := hp_mono t j hgt
              omega
          · by_cases hlt : x i < p t + K
            · left
              have hle : x i + K ≤ p t := by
                by_contra hgt
                have := hnone i (by omega)
                omega
              exact hle
            · right; right; omega
        have hcoeff0 : P.coeff (p t) = 0 := hsplit_gen (p t) (p t + K) (by omega) hgap_e le_rfl
        have hno_x : ∀ i : Fin s, p t ≠ x i := fun i hxi ↦ by
          have := hnone i (by omega)
          omega
        have hpos_coeff : 1 ≤ P.coeff (p t) := by
          simp only [P, coeff_sub, finsetSum_coeff]
          have h2 : (∑ i : Fin s, (X ^ x i : ℤ[X]).coeff (p t)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (hno_x i))]
          have h1 : 1 ≤ ∑ i : Fin s, (X ^ p i : ℤ[X]).coeff (p t) := by
            have ht_eq : (X ^ p t : ℤ[X]).coeff (p t) = 1 := by simp [coeff_X_pow]
            calc (1 : ℤ) = (X ^ p t : ℤ[X]).coeff (p t) := ht_eq.symm
              _ ≤ ∑ i : Fin s, (X ^ p i : ℤ[X]).coeff (p t) :=
                  Finset.single_le_sum (f := fun i : Fin s ↦ (X ^ p i : ℤ[X]).coeff (p t))
                    (fun i _ ↦ by rw [coeff_X_pow]; split_ifs <;> norm_num) (Finset.mem_univ t)
          omega
        omega
      have hx_in_t : ∀ t : Fin s, p t < x t + K ∧ x t < p t + K := by
        let f : Fin s → Fin s := fun t ↦ Classical.choose (hwindow t)
        have hf_spec : ∀ t : Fin s, p t < x (f t) + K ∧ x (f t) < p t + K :=
          fun t ↦ Classical.choose_spec (hwindow t)
        have hf_strictMono : StrictMono f := by
          intro t₁ t₂ ht
          have h1 := (hf_spec t₁).2
          have h2 := (hf_spec t₂).1
          have hpt := hp_mono t₁ t₂ ht
          have hx_lt : x (f t₁) < x (f t₂) := by omega
          by_contra hle
          have hge : f t₂ ≤ f t₁ := not_lt.mp hle
          have := hx_mono hge
          omega
        have hf_eq : f = id := by
          have hbij : Function.Bijective f :=
            (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_strictMono.injective, rfl⟩
          have hsum_id : ∑ t : Fin s, (t : ℕ) = ∑ t : Fin s, (f t : ℕ) :=
            (Fintype.sum_bijective f hbij (fun t ↦ (f t : ℕ)) Fin.val fun _ ↦ rfl).symm
          have heq := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin s)))
            fun t _ ↦ show (t : ℕ) ≤ (f t : ℕ) from hf_strictMono.id_le t).mp hsum_id
          exact funext fun t ↦ Fin.ext (heq t (Finset.mem_univ t)).symm
        intro t
        have := hf_spec t
        rw [hf_eq] at this
        exact this
      have hx0_eq : x ⟨0, hs_pos⟩ = p ⟨0, hs_pos⟩ := by
        have hpow_eq : α ^ (x ⟨0, hs_pos⟩) = α ^ (p ⟨0, hs_pos⟩) := by
          by_cases hs2 : 1 < s
          · let z0 : Fin s := ⟨0, hs_pos⟩
            let z1 : Fin s := ⟨1, hs2⟩
            let r2 : ℕ := min (p z1) (x z1)
            have hp01 := hp_mono z0 z1 (Fin.mk_lt_mk.mpr zero_lt_one)
            have hx0 := (hx_in_t z0).2
            have hx1 := (hx_in_t z1).1
            have hdeg_lt : max (p z0) (x z0) < r2 := by dsimp only [r2]; omega
            have hlow_eq : lacunaryLow r2 P = X ^ (p z0) - X ^ (x z0) := by
              ext e
              rw [coeff_lacunaryLow, coeff_sub]
              by_cases he : e < r2
              · simp only [he, ↓reduceIte, coeff_sub, finsetSum_coeff]
                have hp_eq : (∑ i : Fin s, (X ^ p i : ℤ[X]).coeff e) =
                    (X ^ p z0 : ℤ[X]).coeff e := by
                  refine Finset.sum_eq_single z0 (fun j _ hj ↦ ?_)
                    (fun h ↦ absurd (Finset.mem_univ z0) h)
                  have hj1 : z1 ≤ j := Fin.mk_le_mk.mpr (by
                    have : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
                    omega)
                  have hpj : p z1 ≤ p j := by
                    rcases eq_or_lt_of_le hj1 with rfl | hltj
                    · exact le_rfl
                    · exact le_trans (by omega) (hp_mono z1 j hltj)
                  rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
                have hx_eq : (∑ i : Fin s, (X ^ x i : ℤ[X]).coeff e) =
                    (X ^ x z0 : ℤ[X]).coeff e := by
                  refine Finset.sum_eq_single z0 (fun i _ hi ↦ ?_)
                    (fun h ↦ absurd (Finset.mem_univ z0) h)
                  have hi1 : z1 ≤ i := Fin.mk_le_mk.mpr (by
                    have : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
                    omega)
                  have hxi : x z1 ≤ x i := hx_mono hi1
                  rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
                rw [hp_eq, hx_eq]
              · simp only [he, ↓reduceIte]
                have hne1 : e ≠ p z0 := by omega
                have hne2 : e ≠ x z0 := by omega
                simp [coeff_X_pow, hne1, hne2]
            have hsplit : aeval α (lacunaryLow r2 P) = 0 := by
              by_cases h0 : lacunaryLow r2 P = 0
              · simp [h0]
              · have hdeg_le : (lacunaryLow r2 P).natDegree ≤ max (p z0) (x z0) := by
                  rw [hlow_eq]
                  exact (natDegree_sub_le _ _).trans (by simp)
                have hr2_gap : (lacunaryLow r2 P).natDegree + K ≤ r2 := by
                  have hmax_le : max (p z0) (x z0) + K ≤ r2 := by dsimp only [r2]; omega
                  omega
                exact (aeval_lacunary_split_at α hα0 hord hs1 hcardP hmaxP r2 haevP hr2_gap).1
            rw [hlow_eq, map_sub, map_pow, map_pow, aeval_X] at hsplit
            exact (sub_eq_zero.mp hsplit).symm
          · have hs_eq : s = 1 := by omega
            subst hs_eq
            simpa using hsum
        rcases lt_trichotomy (x ⟨0, hs_pos⟩) (p ⟨0, hs_pos⟩) with hlt | heq | hgt
        · exfalso; apply hord
          rw [isOfFinOrder_iff_pow_eq_one]
          refine ⟨p ⟨0, hs_pos⟩ - x ⟨0, hs_pos⟩, by omega, ?_⟩
          have hmul : α ^ (p ⟨0, hs_pos⟩ - x ⟨0, hs_pos⟩) * α ^ (x ⟨0, hs_pos⟩) =
              1 * α ^ (x ⟨0, hs_pos⟩) := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), one_mul, hpow_eq]
          exact mul_right_cancel₀ (pow_ne_zero _ hα0) hmul
        · exact heq
        · exfalso; apply hord
          rw [isOfFinOrder_iff_pow_eq_one]
          refine ⟨x ⟨0, hs_pos⟩ - p ⟨0, hs_pos⟩, by omega, ?_⟩
          have hmul : α ^ (x ⟨0, hs_pos⟩ - p ⟨0, hs_pos⟩) * α ^ (p ⟨0, hs_pos⟩) =
              1 * α ^ (p ⟨0, hs_pos⟩) := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), one_mul, hpow_eq]
          exact mul_right_cancel₀ (pow_ne_zero _ hα0) hmul
      obtain ⟨s', hs'_eq⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      subst hs'_eq
      by_cases hs'0 : s' = 0
      · subst hs'0
        intro i
        have hi0 : i = ⟨0, hs_pos⟩ := Fin.ext (by omega)
        rw [hi0]
        exact hx0_eq
      · have hsub_eq : ∀ k : Fin s', x k.succ = p k.succ := by
          have hlen_c : lenstraSeparationConstant α s' ≤ c :=
            (lenstraSeparationConstant_mono α (by omega) (by omega)).trans hc
          have hsum' : ∑ k : Fin s', α ^ (x k.succ) = ∑ k : Fin s', α ^ (p k.succ) := by
            have h1 := hsum
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
            have hz0 : x 0 = p 0 := hx0_eq
            rw [hz0] at h1
            exact add_left_cancel h1
          exact ih s' (by omega) hlen_c (fun k ↦ p k.succ) (fun k ↦ x k.succ)
            (fun a b hab ↦ hp_mono a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab))
            (fun a b hab ↦ hx_mono (Fin.succ_le_succ_iff.mpr hab)) hsum'
        intro i
        cases i using Fin.cases with
        | zero => exact hx0_eq
        | succ j => exact hsub_eq j

/-- **Proposition 2.3 (`pr:unique_solution_exp_eq`)**, generalized to any separation bound
`c ≥ lenstraSeparationConstant α s`: if `p : Fin s → ℤ` has consecutive gaps at least `c`
(`c ≤ p j - p i` whenever `i < j`) and `∑ i, α ^ (x i) = ∑ i, α ^ (p i)`, then `x` is a
permutation of `p`. -/
theorem unique_solution_exp_equality_of_le {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {s c : ℕ} (hc : lenstraSeparationConstant α s ≤ c)
    (p x : Fin s → ℤ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_gap : ∀ i j : Fin s, i < j → (c : ℤ) ≤ p j - p i)
    (hsum : ∑ i : Fin s, α ^ (x i) = ∑ i : Fin s, α ^ (p i)) :
    ∃ σ : Equiv.Perm (Fin s), x = p ∘ σ := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact ⟨Equiv.refl _, funext fun i ↦ Fin.elim0 i⟩
  · let S : Finset ℤ := Finset.univ.image x
    have hS : S.Nonempty := ⟨x ⟨0, hs_pos⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    let m : ℤ := min 0 (S.min' hS)
    have hm0 : m ≤ 0 := min_le_left _ _
    have hm_x : ∀ i : Fin s, m ≤ x i := fun i ↦
      (min_le_right _ _).trans
        (Finset.min'_le S (x i) (Finset.mem_image_of_mem x (Finset.mem_univ _)))
    have hm_p : ∀ i : Fin s, m ≤ p i := fun i ↦ hm0.trans (hp_nonneg i)
    let rel : Fin s → Fin s → Prop := fun i j ↦ x i < x j ∨ (x i = x j ∧ i ≤ j)
    have hrel_trans : ∀ a b d, rel a b → rel b d → rel a d := by
      intro a b d hab hbd
      rcases hab with hab | ⟨hab, hle1⟩ <;> rcases hbd with hbd | ⟨hbd, hle2⟩
      · exact Or.inl (lt_trans hab hbd)
      · exact Or.inl (hbd ▸ hab)
      · exact Or.inl (hab ▸ hbd)
      · exact Or.inr ⟨hab.trans hbd, hle1.trans hle2⟩
    have hrel_total : ∀ a b, rel a b ∨ rel b a := fun a b ↦ by
      rcases lt_trichotomy (x a) (x b) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total a b with hab | hba
        · exact Or.inl (Or.inr ⟨h, hab⟩)
        · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
      · exact Or.inr (Or.inl h)
    have hrel_anti : ∀ a b, rel a b → rel b a → a = b := fun a b hab hba ↦ by
      rcases hab with h1 | ⟨hxy1, h1⟩ <;> rcases hba with h2 | ⟨hxy2, h2⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · rw [← hxy2] at h1; exact absurd h1 (lt_irrefl _)
      · rw [← hxy1] at h2; exact absurd h2 (lt_irrefl _)
      · exact le_antisymm h1 h2
    have htrans : IsTrans (Fin s) rel := ⟨hrel_trans⟩
    have hanti : Std.Antisymm rel := ⟨hrel_anti⟩
    have htotal : Std.Total rel := ⟨hrel_total⟩
    let l : List (Fin s) := (Finset.univ : Finset (Fin s)).sort rel
    have hl_len : l.length = s := by simp [l]
    let π : Fin s → Fin s := fun i ↦ l[i.1]'(by rw [hl_len]; exact i.2)
    have hπ_inj : Function.Injective π := by
      intro i j hij
      have hnd : l.Nodup := Finset.sort_nodup (Finset.univ : Finset (Fin s)) rel
      have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.1, by rw [hl_len]; exact i.2⟩)
        (a₂ := ⟨j.1, by rw [hl_len]; exact j.2⟩) hij
      exact Fin.ext (by simpa using h)
    have hπ_bij : Function.Bijective π :=
      (Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, rfl⟩
    let τ : Equiv.Perm (Fin s) := Equiv.ofBijective π hπ_bij
    have hx_mono : Monotone (fun i : Fin s ↦ x (τ i)) := by
      intro i j hij
      have hsrt : l.Pairwise rel := Finset.pairwise_sort (Finset.univ : Finset (Fin s)) rel
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hrel_ij : rel (τ i) (τ j) := by
          change rel (l[i.1]'(by rw [hl_len]; exact i.2)) (l[j.1]'(by rw [hl_len]; exact j.2))
          exact (List.pairwise_iff_getElem.mp hsrt) i.1 j.1 (by rw [hl_len]; exact i.2)
            (by rw [hl_len]; exact j.2) hlt
        rcases hrel_ij with h | ⟨h, _⟩
        · exact le_of_lt h
        · exact le_of_eq h
    let pn : Fin s → ℕ := fun i ↦ (p i - m).toNat
    let xn : Fin s → ℕ := fun i ↦ (x (τ i) - m).toNat
    have hpn_cast : ∀ i : Fin s, (pn i : ℤ) = p i - m := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_p i))
    have hxn_cast : ∀ i : Fin s, (xn i : ℤ) = x (τ i) - m := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_x (τ i)))
    have hsum_shift : ∑ i : Fin s, α ^ (x (τ i) - m) = ∑ i : Fin s, α ^ (p i - m) := by
      have hperm : ∑ i : Fin s, α ^ (x (τ i) - m) = ∑ i : Fin s, α ^ (x i - m) :=
        Equiv.sum_comp τ (fun j ↦ α ^ (x j - m))
      rw [hperm]
      exact (zpow_sum_shift_eq_iff hα0 m x p).mp hsum
    have hsum_nat : ∑ i : Fin s, α ^ (xn i) = ∑ i : Fin s, α ^ (pn i) := by
      have h1 : ∀ i : Fin s, α ^ (xn i) = α ^ (x (τ i) - m) := fun i ↦ by
        rw [← zpow_natCast, hxn_cast i]
      have h2 : ∀ i : Fin s, α ^ (pn i) = α ^ (p i - m) := fun i ↦ by
        rw [← zpow_natCast, hpn_cast i]
      simp_rw [h1, h2]
      exact hsum_shift
    have hpn_gap : ∀ i j : Fin s, i < j → c + pn i ≤ pn j := fun i j hij ↦ by
      have hgap := hp_gap i j hij
      have h1 := hpn_cast i
      have h2 := hpn_cast j
      omega
    have hxn_mono : Monotone xn := fun i j hij ↦ by
      have hx : x (τ i) ≤ x (τ j) := hx_mono hij
      have h1 := hxn_cast i
      have h2 := hxn_cast j
      omega
    have haux := unique_solution_exp_equality_aux hα0 hord hc pn xn hpn_gap hxn_mono hsum_nat
    refine ⟨τ.symm, funext fun i ↦ ?_⟩
    have hi := haux (τ.symm i)
    have h1 := hxn_cast (τ.symm i)
    have h2 := hpn_cast (τ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 ⊢
    omega

/-- **Proposition 2.3 (`pr:unique_solution_exp_eq`)**: exact `lenstraSeparationConstant α s`
statement. -/
theorem unique_solution_exp_equality {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {s : ℕ} (p x : Fin s → ℤ) (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_gap : ∀ i j : Fin s, i < j → (lenstraSeparationConstant α s : ℤ) ≤ p j - p i)
    (hsum : ∑ i : Fin s, α ^ (x i) = ∑ i : Fin s, α ^ (p i)) :
    ∃ σ : Equiv.Perm (Fin s), x = p ∘ σ :=
  unique_solution_exp_equality_of_le hα0 hord le_rfl p x hp_nonneg hp_gap hsum

/-! ### Reduction from `3-Partition` (`Proposition 2.5`) -/

/-- Auxiliary polynomial `∑_{t=0}^{y-1} X^{c * t} ∈ ℚ[X]` for `q_y = ∑_{t=0}^{y-1} α^{c * t}`. -/
noncomputable def lacunaryGeomPoly (c y : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.range y, X ^ (c * t)

theorem lacunaryGeomPoly_def (c y : ℕ) :
    lacunaryGeomPoly c y = ∑ t ∈ Finset.range y, X ^ (c * t) := by rfl

/-- Auxiliary right-hand side polynomial for the `3-Partition` reduction. -/
noncomputable def threePartRhsPoly (c k L : ℕ) : ℚ[X] :=
  lacunaryGeomPoly c L * ∑ b ∈ Finset.range k, X ^ (2 * c * L * b)

theorem threePartRhsPoly_def (c k L : ℕ) :
    threePartRhsPoly c k L =
      lacunaryGeomPoly c L * ∑ b ∈ Finset.range k, X ^ (2 * c * L * b) := by rfl

private lemma aeval_sum_modByMonic {α : AlgebraicClosure ℚ} (P : ℚ[X]) :
    ∑ h : Fin (minpoly ℚ α).natDegree,
      ((P %ₘ minpoly ℚ α).coeff h.1 : AlgebraicClosure ℚ) * α ^ (h : ℕ) = aeval α P := by
  have hmon : (minpoly ℚ α).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hdeg_pos : 1 ≤ (minpoly ℚ α).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hne1 : minpoly ℚ α ≠ 1 := fun h1 ↦ by
    have := congrArg Polynomial.natDegree h1
    rw [natDegree_one] at this; omega
  have hlt : (P %ₘ minpoly ℚ α).natDegree < (minpoly ℚ α).natDegree :=
    Polynomial.natDegree_modByMonic_lt P hmon hne1
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℚ α),
    Polynomial.aeval_eq_sum_range' hlt α, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun h _ ↦ by simp [Algebra.smul_def]

/-- Generalized `3-Partition` reduction equation `∑_i D * q_{a_i} α^{x_i} = D * r` with
separation gap `c` and optional nonzero integer scaling `D` (`1` for the unscaled paper equation,
or `(TauCeti.primitiveMinpoly α).leadingCoeff ^ M` to clear denominators for binary encoding). -/
@[expose] noncomputable def threePartToExpEqScaled (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (D : ℤ) (S : List ℕ) : ExpEquation S.length where
  base _ := α
  base_ne_zero _ := hα0
  base_ne_one _ := hα1
  lhsCoord _ j h := (D : ℚ) * ((lacunaryGeomPoly c S[j.1] %ₘ minpoly ℚ α).coeff h.1)
  rhsCoord _ h := (D : ℚ) *
    ((threePartRhsPoly c (S.length / 3) (S.sum / (S.length / 3)) %ₘ minpoly ℚ α).coeff h.1)

@[simp] theorem threePartToExpEqScaled_base (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (D : ℤ) (S : List ℕ) (i : Fin 1) :
    (threePartToExpEqScaled α hα0 hα1 c D S).base i = α := by rfl

@[simp] theorem threePartToExpEqScaled_lhsCoord (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (D : ℤ) (S : List ℕ) (i : Fin 1) (j : Fin S.length)
    (h : Fin (minpoly ℚ α).natDegree) :
    (threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord i j h =
      (D : ℚ) * ((lacunaryGeomPoly c S[j.1] %ₘ minpoly ℚ α).coeff h.1) := by rfl

@[simp] theorem threePartToExpEqScaled_rhsCoord (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (D : ℤ) (S : List ℕ) (i : Fin 1)
    (h : Fin (minpoly ℚ α).natDegree) :
    (threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord i h =
      (D : ℚ) * ((threePartRhsPoly c (S.length / 3)
        (S.sum / (S.length / 3)) %ₘ minpoly ℚ α).coeff h.1) := by rfl

/-- `3-Partition` reduction equation `∑_i q_{a_i} α^{x_i} = r` parametrized by separation `c`. -/
noncomputable def threePartToExpEqGap (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (S : List ℕ) : ExpEquation S.length :=
  threePartToExpEqScaled α hα0 hα1 c 1 S

/-- Exact equation (`eq:3-part`) from `Proposition 2.5` with
`c = lenstraSeparationConstant α S.sum`. -/
noncomputable def threePartToExpEq (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (S : List ℕ) : ExpEquation S.length :=
  threePartToExpEqGap α hα0 hα1 (lenstraSeparationConstant α S.sum) S

private lemma threePartToExpEqScaled_lhsCoeff (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (D : ℤ) (S : List ℕ) (j : Fin S.length) :
    (threePartToExpEqScaled α hα0 hα1 c D S).lhsCoeff 0 j =
      (D : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t) := by
  rw [ExpSystem.lhsCoeff_def]
  have h1 : (∑ h : Fin (minpoly ℚ ((threePartToExpEqScaled α hα0 hα1 c D S).base 0)).natDegree,
      ((threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord 0 j h : AlgebraicClosure ℚ) *
        (threePartToExpEqScaled α hα0 hα1 c D S).base 0 ^ (h : ℕ)) =
      (D : AlgebraicClosure ℚ) * ∑ h : Fin (minpoly ℚ α).natDegree,
        ((lacunaryGeomPoly c S[j.1] %ₘ minpoly ℚ α).coeff h.1 : AlgebraicClosure ℚ) *
          α ^ (h : ℕ) := by
    simp only [threePartToExpEqScaled, Rat.cast_mul, Rat.cast_intCast, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [h1, aeval_sum_modByMonic]
  dsimp only [lacunaryGeomPoly]
  rw [map_sum]
  simp [map_pow]

private lemma threePartToExpEqScaled_rhsCoeff (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) (D : ℤ) (S : List ℕ) :
    let k := S.length / 3
    let L := S.sum / k
    (threePartToExpEqScaled α hα0 hα1 c D S).rhsCoeff 0 =
      (D : AlgebraicClosure ℚ) *
        ((∑ t ∈ Finset.range L, α ^ (c * t)) *
          ∑ b ∈ Finset.range k, α ^ (2 * c * L * b)) := by
  rw [ExpSystem.rhsCoeff_def]
  have h1 : (∑ h : Fin (minpoly ℚ ((threePartToExpEqScaled α hα0 hα1 c D S).base 0)).natDegree,
      ((threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord 0 h : AlgebraicClosure ℚ) *
        (threePartToExpEqScaled α hα0 hα1 c D S).base 0 ^ (h : ℕ)) =
      (D : AlgebraicClosure ℚ) * ∑ h : Fin (minpoly ℚ α).natDegree,
        ((threePartRhsPoly c (S.length / 3) (S.sum / (S.length / 3)) %ₘ minpoly ℚ α).coeff h.1 :
          AlgebraicClosure ℚ) * α ^ (h : ℕ) := by
    simp only [threePartToExpEqScaled, Rat.cast_mul, Rat.cast_intCast, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [h1, aeval_sum_modByMonic]
  dsimp only [threePartRhsPoly, lacunaryGeomPoly]
  rw [map_mul, map_sum, map_sum]
  simp [map_pow]

theorem threePartToExpEqScaled_isSolution_iff (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) {D : ℤ} (hD : D ≠ 0) (S : List ℕ) (x : Fin S.length → ℤ) :
    (threePartToExpEqScaled α hα0 hα1 c D S).IsSolution x ↔
      (threePartToExpEqGap α hα0 hα1 c S).IsSolution x := by
  have hD' : (D : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hD
  simp only [ExpSystem.isSolution_iff, Fin.forall_fin_one, threePartToExpEqGap,
    threePartToExpEqScaled_lhsCoeff, threePartToExpEqScaled_rhsCoeff]
  change (∑ j : Fin S.length,
      ((D : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ (x j)) =
      (D : AlgebraicClosure ℚ) * ((∑ t ∈ Finset.range (S.sum / (S.length / 3)), α ^ (c * t)) *
        ∑ b ∈ Finset.range (S.length / 3), α ^ (2 * c * (S.sum / (S.length / 3)) * b)) ↔
    (∑ j : Fin S.length,
      ((1 : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ (x j)) =
      (1 : AlgebraicClosure ℚ) * ((∑ t ∈ Finset.range (S.sum / (S.length / 3)), α ^ (c * t)) *
        ∑ b ∈ Finset.range (S.length / 3), α ^ (2 * c * (S.sum / (S.length / 3)) * b))
  have hl : (∑ j : Fin S.length,
      ((D : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ (x j)) =
      (D : AlgebraicClosure ℚ) * ∑ j : Fin S.length,
        (∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ (x j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hl1 : (∑ j : Fin S.length,
      ((1 : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ (x j)) =
      ∑ j : Fin S.length, (∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ (x j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hl, hl1, one_mul]
  exact mul_right_inj' hD'

theorem threePartToExpEqScaled_hasSolution_iff (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (c : ℕ) {D : ℤ} (hD : D ≠ 0) (S : List ℕ) :
    (threePartToExpEqScaled α hα0 hα1 c D S).HasSolution ↔
      (threePartToExpEqGap α hα0 hα1 c S).HasSolution := by
  simp only [ExpSystem.hasSolution_iff, threePartToExpEqScaled_isSolution_iff α hα0 hα1 c hD]

private lemma threePart_decode_partition {c k L : ℕ} {S : List ℕ} (hc0 : 0 < c)
    (hlen3 : S.length = 3 * k)
    (hbd : ∀ a ∈ S, L < 4 * a ∧ 2 * a < L) (ha_pos : ∀ j : Fin S.length, 1 ≤ S[j.1])
    (eL : (j : Fin S.length) × Fin S[j.1] ≃ Fin (k * L))
    (eR : Fin k × Fin L ≃ Fin (k * L)) (pR : Fin (k * L) → ℤ)
    (hpR : ∀ b t, pR (eR (b, t)) = (c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ)))
    (σ : Equiv.Perm (Fin (k * L))) (x : Fin S.length → ℤ)
    (hσ : (fun u ↦ x (eL.symm u).1 + (c : ℤ) * ((eL.symm u).2 : ℤ)) = pR ∘ σ) :
    ∃ f : Fin S.length → Fin k,
      ∀ b : Fin k, (Finset.univ.filter fun i ↦ f i = b).card = 3 ∧
        ∑ i ∈ Finset.univ.filter fun i ↦ f i = b, S[i.1] = L := by
  let f : Fin S.length → Fin k := fun j ↦ (eR.symm (σ (eL ⟨j, ⟨0, ha_pos j⟩⟩))).1
  have hmap_pair : ∀ (j : Fin S.length) (t : Fin S[j.1]),
      (eR.symm (σ (eL ⟨j, t⟩))).1 = f j := by
    intro j t
    obtain ⟨⟨b0, t0⟩, hb0⟩ := eR.surjective (σ (eL ⟨j, ⟨0, ha_pos j⟩⟩))
    obtain ⟨⟨b', t'⟩, hb'⟩ := eR.surjective (σ (eL ⟨j, t⟩))
    have h0 : x j = (c : ℤ) * (2 * (L : ℤ) * (b0 : ℤ) + (t0 : ℤ)) := by
      have h := congrArg (· (eL ⟨j, ⟨0, ha_pos j⟩⟩)) hσ
      dsimp only [Function.comp_apply] at h
      rw [Equiv.symm_apply_apply, ← hb0, hpR] at h
      simpa using h
    have ht : x j + (c : ℤ) * (t : ℤ) = (c : ℤ) * (2 * (L : ℤ) * (b' : ℤ) + (t' : ℤ)) := by
      have h := congrArg (· (eL ⟨j, t⟩)) hσ
      dsimp only [Function.comp_apply] at h
      rw [Equiv.symm_apply_apply, ← hb', hpR] at h
      exact h
    have hcZ : (c : ℤ) ≠ 0 := by omega
    have heq_in : 2 * L * b'.1 + t'.1 = 2 * L * b0.1 + (t0.1 + t.1) := by
      have hm : (c : ℤ) * (2 * (L : ℤ) * (b' : ℤ) + (t' : ℤ)) =
          (c : ℤ) * (2 * (L : ℤ) * (b0 : ℤ) + ((t0 : ℤ) + (t : ℤ))) := by
        rw [← ht, h0]; ring
      exact_mod_cast mul_left_cancel₀ hcZ hm
    have hlt_S : S[j.1] < L := by have := (hbd S[j.1] (List.getElem_mem j.2)).2; omega
    have hdiv1 : (2 * L * b'.1 + t'.1) / (2 * L) = b'.1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by have := t'.2; omega), add_zero]
    have hdiv2 : (2 * L * b0.1 + (t0.1 + t.1)) / (2 * L) = b0.1 := by
      rw [Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by have := t0.2; have := t.2; omega), add_zero]
    dsimp only [f]
    rw [← hb', ← hb0, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Fin.ext (by rw [← hdiv1, ← hdiv2, heq_in])
  refine ⟨f, fun b ↦ ?_⟩
  have hsum_b : ∑ j ∈ Finset.univ.filter (fun j ↦ f j = b), S[j.1] = L := by
    let ψ : (j : Fin S.length) × Fin S[j.1] → Fin k × Fin L := fun s ↦ eR.symm (σ (eL s))
    have hψ_bij : Function.Bijective ψ :=
      eR.symm.bijective.comp (σ.bijective.comp eL.bijective)
    have hcard_eq : (Finset.univ.filter (fun s : (j : Fin S.length) × Fin S[j.1] ↦
        (ψ s).1 = b)).card = (Finset.univ.filter (fun p : Fin k × Fin L ↦ p.1 = b)).card :=
      Finset.card_bij (fun s _ ↦ ψ s)
        (fun _ hs ↦ by simpa using hs) (fun _ _ _ _ h ↦ hψ_bij.injective h)
        (fun p hp ↦ by obtain ⟨s, rfl⟩ := hψ_bij.surjective p; exact ⟨s, by simpa using hp, rfl⟩)
    have hcard_rhs : (Finset.univ.filter (fun p : Fin k × Fin L ↦ p.1 = b)).card = L := by
      have heq : Finset.univ.filter (fun p : Fin k × Fin L ↦ p.1 = b) =
          Finset.univ.map ⟨fun t : Fin L ↦ (b, t), fun _ _ h ↦ by simpa using h⟩ := by
        ext ⟨b', t'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨t', Prod.ext h.symm rfl⟩, fun ⟨t, ht⟩ ↦ (congrArg Prod.fst ht).symm⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_lhs : (Finset.univ.filter (fun s : (j : Fin S.length) × Fin S[j.1] ↦
        (ψ s).1 = b)).card = ∑ j ∈ Finset.univ.filter (fun j ↦ f j = b), S[j.1] := by
      rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∑ t : Fin S[j.1], (if (ψ ⟨j, t⟩).1 = b then 1 else 0) =
          ∑ _t : Fin S[j.1], (if f j = b then 1 else 0) :=
        Finset.sum_congr rfl fun t _ ↦ by dsimp only [ψ]; rw [hmap_pair j t]
      rw [hcongr]
      by_cases hfj : f j = b <;> simp [hfj]
    omega
  have hcard_b : (Finset.univ.filter (fun j ↦ f j = b)).card = 3 := by
    set Fb := Finset.univ.filter (fun j : Fin S.length ↦ f j = b)
    have hk_pos : 0 < k := Fin.pos b
    have hL_pos : 0 < L := by
      have hS0 : 0 < S.length := by omega
      have h0 := (hbd S[0] (List.getElem_mem hS0)).2
      omega
    have hne : Fb.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [he] at hsum_b; omega
    have hlo : Fb.card * L < 4 * ∑ j ∈ Fb, S[j.1] := by
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hne
        fun j _ ↦ (hbd S[j.1] (List.getElem_mem j.2)).1
      simpa only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] using hsum_lt
    have hhi : 2 * ∑ j ∈ Fb, S[j.1] < Fb.card * L := by
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hne
        fun j _ ↦ (hbd S[j.1] (List.getElem_mem j.2)).2
      simpa only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] using hsum_lt
    rw [hsum_b] at hlo hhi
    have h1 : Fb.card < 4 := by nlinarith
    have h2 : 2 < Fb.card := by nlinarith
    omega
  exact ⟨hcard_b, hsum_b⟩

private lemma threePart_encode_partition {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {c k L : ℕ} {S : List ℕ} (hk_eq : S.length / 3 = k) (hL_eq : S.sum / k = L)
    (f : Fin S.length → Fin k)
    (hf : ∀ b : Fin k, (Finset.univ.filter (fun i ↦ f i = b)).card = 3 ∧
      ∑ i ∈ Finset.univ.filter (fun i ↦ f i = b), S[i.1] = L) :
    (threePartToExpEqGap α hα0 hα1 c S).HasSolution := by
  let offset : Fin S.length → ℕ := fun i ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin S.length ↦ m < i ∧ f m = f i), S[m.1]
  let x : Fin S.length → ℤ := fun i ↦
    (c : ℤ) * (2 * (L : ℤ) * ((f i : ℕ) : ℤ) + (offset i : ℤ))
  refine ⟨x, fun eqIdx ↦ ?_⟩
  rw [Subsingleton.elim eqIdx 0]
  have hbase : (threePartToExpEqGap α hα0 hα1 c S).base 0 = α := rfl
  simp only [hbase]
  have hlhs_sum : (∑ j : Fin S.length,
      (threePartToExpEqGap α hα0 hα1 c S).lhsCoeff 0 j * α ^ (x j)) =
      ∑ s : (j : Fin S.length) × Fin S[j.1], α ^ (x s.1 + (c : ℤ) * (s.2 : ℤ)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [threePartToExpEqGap, threePartToExpEqScaled_lhsCoeff]
    change ((1 : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ x j = _
    rw [one_mul, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change α ^ (c * t.1) * α ^ x j = α ^ (x j + (c : ℤ) * (t : ℤ))
    rw [← zpow_natCast, ← zpow_add₀ hα0]
    congr 1; push_cast; ring
  have hrhs_sum : (threePartToExpEqGap α hα0 hα1 c S).rhsCoeff 0 =
      ∑ b : Fin k, ∑ t : Fin L, α ^ ((c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ))) := by
    rw [threePartToExpEqGap, threePartToExpEqScaled_rhsCoeff]
    change (1 : AlgebraicClosure ℚ) *
      ((∑ t ∈ Finset.range (S.sum / (S.length / 3)), α ^ (c * t)) *
        ∑ b ∈ Finset.range (S.length / 3), α ^ (2 * c * (S.sum / (S.length / 3)) * b)) = _
    rw [hk_eq, hL_eq, one_mul, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Fintype.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← pow_add, ← zpow_natCast]
    congr 1; push_cast; ring
  rw [hlhs_sum, hrhs_sum, Fintype.sum_sigma, ← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  set Fb : Finset (Fin S.length) := Finset.univ.filter (fun i ↦ f i = b)
  have hFb_card : Fb.card = 3 := (hf b).1
  let emb : Fin 3 ↪o Fin S.length := Fb.orderEmbOfFin hFb_card
  have hFb_eq : Fb = Finset.univ.image emb := by
    ext i; rw [Finset.mem_image]
    refine ⟨fun hi ↦ ?_, fun ⟨idx, _, hidx⟩ ↦ hidx ▸ Finset.orderEmbOfFin_mem Fb hFb_card idx⟩
    have hi' : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
    rcases hi' with ⟨idx, rfl⟩; exact ⟨idx, Finset.mem_univ _, rfl⟩
  have hi012 : emb 0 < emb 1 ∧ emb 1 < emb 2 :=
    ⟨emb.strictMono (by decide : (0 : Fin 3) < 1), emb.strictMono (by decide : (1 : Fin 3) < 2)⟩
  have hf_emb : ∀ idx : Fin 3, f (emb idx) = b := fun idx ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fb hFb_card idx)).2
  have hm_in_emb : ∀ {m : Fin S.length} {idx : Fin 3}, f m = f (emb idx) →
      ∃ j : Fin 3, emb j = m := fun {m idx} hfm ↦ by
    have hmFb : m ∈ Fb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfm.trans (hf_emb idx)⟩
    rw [hFb_eq, Finset.mem_image] at hmFb
    rcases hmFb with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  have hoff0 : offset (emb 0) = 0 := Finset.sum_eq_zero fun m hm ↦ by
    obtain ⟨idx, rfl⟩ := hm_in_emb (Finset.mem_filter.mp hm).2.2
    exact absurd (emb.lt_iff_lt.mp (Finset.mem_filter.mp hm).2.1) (Fin.not_lt_zero _)
  have hoff1 : offset (emb 1) = S[(emb 0).1] := by
    have hfilt : (Finset.univ.filter fun m : Fin S.length ↦ m < emb 1 ∧ f m = f (emb 1)) =
        {emb 0} := by
      ext m; rw [Finset.mem_singleton, Finset.mem_filter]
      refine ⟨fun ⟨_, hlt, hfeq⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨Finset.mem_univ _, hi012.1, (hf_emb 0).trans (hf_emb 1).symm⟩⟩
      obtain ⟨idx, rfl⟩ := hm_in_emb hfeq
      have hlt1 : idx < 1 := emb.lt_iff_lt.mp hlt
      fin_cases idx <;> simp at hlt1 ⊢
    dsimp only [offset]; rw [hfilt, Finset.sum_singleton]
  have hoff2 : offset (emb 2) = S[(emb 0).1] + S[(emb 1).1] := by
    have hfilt : (Finset.univ.filter fun m : Fin S.length ↦ m < emb 2 ∧ f m = f (emb 2)) =
        {emb 0, emb 1} := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨hlt, hfeq⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨idx, rfl⟩ := hm_in_emb hfeq
        have hlt2 : idx < 2 := emb.lt_iff_lt.mp hlt
        fin_cases idx <;> simp at hlt2 ⊢
      · rcases h with rfl | rfl
        · exact ⟨lt_trans hi012.1 hi012.2, (hf_emb 0).trans (hf_emb 2).symm⟩
        · exact ⟨hi012.2, (hf_emb 1).trans (hf_emb 2).symm⟩
    dsimp only [offset]; rw [hfilt, Finset.sum_pair (ne_of_lt hi012.1)]
  have hS_sum3 : S[(emb 0).1] + S[(emb 1).1] + S[(emb 2).1] = L := by
    have hsum_Fb : ∑ i ∈ Fb, S[i.1] = L := (hf b).2
    rw [hFb_eq, Finset.sum_image (fun a _ b _ h ↦ emb.injective h), Fin.sum_univ_three] at hsum_Fb
    simpa [add_assoc] using hsum_Fb
  have hL_sum : (∑ i ∈ Fb, ∑ t : Fin S[i.1], α ^ (x i + (c : ℤ) * (t : ℤ))) =
      ∑ t ∈ Finset.Ico 0 (S[(emb 0).1] + S[(emb 1).1] + S[(emb 2).1]),
        α ^ ((c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ))) := by
    rw [hFb_eq, Finset.sum_image (fun a _ b _ h ↦ emb.injective h), Fin.sum_univ_three]
    have hterm : ∀ idx : Fin 3,
        (∑ t : Fin S[(emb idx).1], α ^ (x (emb idx) + (c : ℤ) * (t : ℤ))) =
        ∑ t ∈ Finset.Ico (offset (emb idx)) (offset (emb idx) + S[(emb idx).1]),
          α ^ ((c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ))) := fun idx ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ α ^ (x (emb idx) + (c : ℤ) * (t : ℤ)))]
      refine Finset.sum_bij (fun t _ ↦ offset (emb idx) + t)
        (fun t ht ↦ by simp only [Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun t ht ↦ by
          simp only [Finset.mem_Ico] at ht
          exact ⟨t - offset (emb idx), Finset.mem_range.mpr (by omega), by omega⟩)
        fun t _ ↦ by congr 1; dsimp only [x]; rw [hf_emb idx]; push_cast; ring
    rw [hterm 0, hterm 1, hterm 2, hoff0, hoff1, hoff2, zero_add,
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ S[(emb 0).1]) (by omega),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ S[(emb 0).1] + S[(emb 1).1]) (by omega)]
  rw [hL_sum, hS_sum3, Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range (fun t ↦ α ^ ((c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ))))]

/-- **Proposition 2.5 (`pr:3-part`, generalized to `c ≥ lenstraSeparationConstant α I.items.sum`)**:
for a well-formed `ThreePartitionInstance` `I` with `1 ≤ I.numTriples`,
`I ∈ threePartitionLanguage ↔ (threePartToExpEqGap α hα0 hα1 c I.items).HasSolution`, AND every
integer solution `x` satisfies `0 ≤ x i ∧ x i ≤ 2 * c * I.numTriples * I.bound`. -/
theorem threePartToExpEqGap_hasSolution_iff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (hord : ¬IsOfFinOrder α) {c : ℕ} (I : ThreePartitionInstance)
    (hc : lenstraSeparationConstant α I.items.sum ≤ c)
    (hm : 1 ≤ I.numTriples) (hI : I.IsWellFormed) :
    (I ∈ threePartitionLanguage ↔ (threePartToExpEqGap α hα0 hα1 c I.items).HasSolution) ∧
      ∀ x : Fin I.items.length → ℤ, (threePartToExpEqGap α hα0 hα1 c I.items).IsSolution x →
        ∀ i : Fin I.items.length,
          0 ≤ x i ∧ x i ≤ 2 * (c : ℤ) * (I.numTriples : ℤ) * (I.bound : ℤ) := by
  let S : List ℕ := I.items
  let k : ℕ := S.length / 3
  let L : ℕ := S.sum / k
  have hk_eq : k = I.numTriples := by dsimp only [k, S]; rw [hI.1]; omega
  have hL_eq : L = I.bound := by
    dsimp only [L, S]; rw [hk_eq, hI.2.2, Nat.mul_div_cancel_left _ hm]
  have hk1 : 1 ≤ k := hk_eq ▸ hm
  have hlen3 : S.length = 3 * k := by dsimp only [S]; rw [hk_eq]; exact hI.1
  have hsumL : S.sum = k * L := by dsimp only [S]; rw [hk_eq, hL_eq]; exact hI.2.2
  have hbd : ∀ a ∈ S, L < 4 * a ∧ 2 * a < L := fun a ha ↦ by
    rw [hL_eq]; exact (hI.2.1 a ha).2
  have hS0 : 0 < S.length := by omega
  have ha0 : L < 4 * S[0] ∧ 2 * S[0] < L := hbd S[0] (List.getElem_mem hS0)
  have hL_pos : 1 ≤ L := by omega
  have hS_pos : 0 < S.sum := by rw [hsumL]; exact Nat.mul_pos hk1 hL_pos
  have h1c : 1 ≤ c := (one_le_lenstraSeparationConstant α hS_pos).trans hc
  have ha_pos : ∀ j : Fin S.length, 1 ≤ S[j.1] := fun j ↦ by
    have := hbd S[j.1] (List.getElem_mem j.2); omega
  have hsum_fin : (∑ j : Fin S.length, S[j.1]) = k * L := by
    rw [Fin.sum_univ_getElem S]; exact hsumL
  let lhsEquiv : (j : Fin S.length) × Fin S[j.1] ≃ Fin (k * L) :=
    finSigmaFinEquiv.trans (Fin.castOrderIso hsum_fin).toEquiv
  let rhsEquiv : Fin k × Fin L ≃ Fin (k * L) := finProdFinEquiv
  let p_rhsFun : Fin k × Fin L → ℤ := fun ⟨b, t⟩ ↦ (c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ))
  let p_rhs : Fin (k * L) → ℤ := fun u ↦ p_rhsFun (rhsEquiv.symm u)
  have hrhs_eq_sum : (threePartToExpEqGap α hα0 hα1 c S).rhsCoeff 0 =
      ∑ u : Fin (k * L), α ^ (p_rhs u) := by
    rw [threePartToExpEqGap, threePartToExpEqScaled_rhsCoeff]
    change (1 : AlgebraicClosure ℚ) * ((∑ t ∈ Finset.range L, α ^ (c * t)) *
        ∑ b ∈ Finset.range k, α ^ (2 * c * L * b)) = _
    rw [one_mul, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Fintype.sum_mul_sum]
    have hswap : (∑ t : Fin L, ∑ b : Fin k, α ^ (c * t.1) * α ^ (2 * c * L * b.1)) =
        ∑ u : Fin k × Fin L, α ^ (p_rhsFun u) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← pow_add, ← zpow_natCast]
      congr 1; dsimp only [p_rhsFun]; push_cast; ring
    rw [hswap]
    exact (Equiv.sum_comp rhsEquiv.symm (fun u ↦ α ^ (p_rhsFun u))).symm
  have hlhs_eq_sum : ∀ x : Fin S.length → ℤ,
      (∑ j : Fin S.length,
        (threePartToExpEqGap α hα0 hα1 c S).lhsCoeff 0 j * α ^ (x j)) =
      ∑ u : Fin (k * L),
        α ^ (x (lhsEquiv.symm u).1 + (c : ℤ) * ((lhsEquiv.symm u).2 : ℤ)) := fun x ↦ by
    have hsum_sig : (∑ j : Fin S.length,
        (threePartToExpEqGap α hα0 hα1 c S).lhsCoeff 0 j * α ^ (x j)) =
        ∑ s : (j : Fin S.length) × Fin S[j.1], α ^ (x s.1 + (c : ℤ) * (s.2 : ℤ)) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [threePartToExpEqGap, threePartToExpEqScaled_lhsCoeff]
      change ((1 : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ x j = _
      rw [one_mul, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change α ^ (c * t.1) * α ^ x j = α ^ (x j + (c : ℤ) * (t : ℤ))
      rw [← zpow_natCast, ← zpow_add₀ hα0]
      congr 1; push_cast; ring
    rw [hsum_sig]
    exact (Equiv.sum_comp lhsEquiv.symm (fun s ↦ α ^ (x s.1 + (c : ℤ) * (s.2 : ℤ)))).symm
  have hp_nonneg : ∀ u : Fin (k * L), 0 ≤ p_rhs u := fun u ↦ by
    dsimp only [p_rhs, p_rhsFun]; positivity
  have hfinProd_val : ∀ (b : Fin k) (t : Fin L),
      (rhsEquiv (b, t) : ℕ) = b.1 * L + t.1 := fun b t ↦ by
    change t.1 + L * b.1 = b.1 * L + t.1; ring
  have hp_gap : ∀ u₁ u₂ : Fin (k * L), u₁ < u₂ → (c : ℤ) ≤ p_rhs u₂ - p_rhs u₁ := by
    intro u₁ u₂ hu
    obtain ⟨⟨b₁, t₁⟩, hbt1⟩ := rhsEquiv.surjective u₁
    obtain ⟨⟨b₂, t₂⟩, hbt2⟩ := rhsEquiv.surjective u₂
    rw [← hbt1, ← hbt2] at hu ⊢
    simp only [p_rhs, Equiv.symm_apply_apply, p_rhsFun]
    have hlt : b₁.1 * L + t₁.1 < b₂.1 * L + t₂.1 := by
      simpa only [Fin.lt_def, hfinProd_val] using hu
    have hb_le : b₁.1 ≤ b₂.1 := by
      by_contra hgt
      have h1 : b₂.1 * L + t₂.1 < (b₂.1 + 1) * L := by
        have := t₂.2; rw [Nat.add_one_mul]; omega
      have h2 : (b₂.1 + 1) * L ≤ b₁.1 * L := Nat.mul_le_mul_right L (by omega)
      omega
    rcases eq_or_lt_of_le hb_le with hbeq | hblt
    · have ht_lt : t₁.1 < t₂.1 := by rw [hbeq] at hlt; omega
      have hdiff : 1 ≤ (2 * (L : ℤ) * (b₂ : ℤ) + (t₂ : ℤ)) -
          (2 * (L : ℤ) * (b₁ : ℤ) + (t₁ : ℤ)) := by rw [hbeq]; omega
      nlinarith
    · have h1 : (b₁.1 + 1 : ℤ) ≤ (b₂.1 : ℤ) := by exact_mod_cast hblt
      have ht1 : (t₁.1 : ℤ) < L := by exact_mod_cast t₁.2
      have ht2 : (0 : ℤ) ≤ t₂.1 := Nat.cast_nonneg _
      have hdiff : 1 ≤ (2 * (L : ℤ) * (b₂ : ℤ) + (t₂ : ℤ)) -
          (2 * (L : ℤ) * (b₁ : ℤ) + (t₁ : ℤ)) := by nlinarith
      nlinarith
  have hsol_perm : ∀ x : Fin S.length → ℤ,
      (threePartToExpEqGap α hα0 hα1 c S).IsSolution x →
      ∃ σ : Equiv.Perm (Fin (k * L)),
        (fun u ↦ x (lhsEquiv.symm u).1 + (c : ℤ) * ((lhsEquiv.symm u).2 : ℤ)) = p_rhs ∘ σ := by
    intro x hx
    have hxeq := hx 0
    have hbase : (threePartToExpEqGap α hα0 hα1 c S).base 0 = α := rfl
    simp only [hbase] at hxeq
    rw [hlhs_eq_sum x, hrhs_eq_sum] at hxeq
    have hlen_c : lenstraSeparationConstant α (k * L) ≤ c := by simpa [← hsumL] using hc
    exact unique_solution_exp_equality_of_le hα0 hord hlen_c p_rhs _ hp_nonneg hp_gap hxeq
  have hbound_of_sol : ∀ x : Fin S.length → ℤ,
      (threePartToExpEqGap α hα0 hα1 c S).IsSolution x →
      ∀ i : Fin S.length, 0 ≤ x i ∧ x i ≤ 2 * (c : ℤ) * (k : ℤ) * (L : ℤ) := by
    intro x hx i
    obtain ⟨σ, hσ⟩ := hsol_perm x hx
    let u0 : Fin (k * L) := lhsEquiv ⟨i, ⟨0, ha_pos i⟩⟩
    have hu0 := congrArg (· u0) hσ
    simp only [Function.comp_apply] at hu0
    have hu0_lhs : x (lhsEquiv.symm u0).1 + (c : ℤ) * ((lhsEquiv.symm u0).2 : ℤ) = x i := by
      have hsymm : lhsEquiv.symm u0 = ⟨i, ⟨0, ha_pos i⟩⟩ := Equiv.symm_apply_apply _ _
      rw [hsymm]; simp
    rw [hu0_lhs] at hu0
    rw [hu0]
    obtain ⟨⟨b, t⟩, hbt⟩ := rhsEquiv.surjective (σ u0)
    rw [← hbt]
    simp only [p_rhs, Equiv.symm_apply_apply, p_rhsFun]
    have hb_le : (b : ℤ) ≤ k := by omega
    have ht_le : (t : ℤ) ≤ L := by omega
    have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
    have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg _
    have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg _
    have hup : (c : ℤ) * (2 * (L : ℤ) * (b : ℤ) + (t : ℤ)) ≤
        2 * (c : ℤ) * (k : ℤ) * (L : ℤ) := by
      by_cases hbk : (b : ℕ) + 1 ≤ k
      · have h1 : (b : ℤ) + 1 ≤ k := by exact_mod_cast hbk
        have h2 : 2 * (L : ℤ) * (b : ℤ) + (t : ℤ) ≤ 2 * (L : ℤ) * ((b : ℤ) + 1) := by linarith
        have h3 : (L : ℤ) * ((b : ℤ) + 1) ≤ (L : ℤ) * (k : ℤ) :=
          mul_le_mul_of_nonneg_left h1 hL0
        nlinarith
      · omega
    exact ⟨by positivity, hup⟩
  refine ⟨⟨fun hS ↦ ?_, fun hsol ↦ ?_⟩, fun x hx i ↦ by
    rw [← hk_eq, ← hL_eq]; exact hbound_of_sol x hx i⟩
  · rw [mem_threePartitionLanguage_iff, ThreePartitionInstance.hasThreePartition_iff] at hS
    rcases hS with ⟨_, g, hg⟩
    let f : Fin S.length → Fin k := fun i ↦ Fin.cast hk_eq.symm (g i)
    have hf : ∀ b : Fin k, (Finset.univ.filter (fun i ↦ f i = b)).card = 3 ∧
        ∑ i ∈ Finset.univ.filter (fun i ↦ f i = b), S[i.1] = L := fun b ↦ by
      have hfilt : (Finset.univ.filter fun i : Fin S.length ↦ f i = b) =
          Finset.univ.filter (fun i ↦ g i = Fin.cast hk_eq b) := by
        ext i; simp [f, Fin.ext_iff]
      rw [hfilt, hL_eq]; exact hg (Fin.cast hk_eq b)
    exact threePart_encode_partition hα0 hα1 rfl rfl f hf
  · obtain ⟨x, hx⟩ := hsol
    obtain ⟨σ, hσ⟩ := hsol_perm x hx
    obtain ⟨f, hf⟩ := threePart_decode_partition h1c hlen3 hbd ha_pos lhsEquiv rhsEquiv p_rhs
      (fun b t ↦ by simp only [p_rhs, Equiv.symm_apply_apply, p_rhsFun]) σ x hσ
    refine mem_threePartitionLanguage_iff.mpr ⟨hI, ⟨fun i ↦ Fin.cast hk_eq (f i), fun b ↦ ?_⟩⟩
    have hfilt : (Finset.univ.filter fun i : Fin S.length ↦ Fin.cast hk_eq (f i) = b) =
        Finset.univ.filter (fun i ↦ f i = Fin.cast hk_eq.symm b) := by
      ext i; simp [Fin.ext_iff]
    rw [hfilt, ← hL_eq]; exact hf (Fin.cast hk_eq.symm b)

/-- **Proposition 2.5 (`pr:3-part`)**: equivalence between `I ∈ threePartitionLanguage` and
solvability of `threePartToExpEq α hα0 hα1 I.items` for well-formed `I` with `1 ≤ I.numTriples`,
together with the exponent bound `0 ≤ x i ∧ x i ≤ 2 * c * I.numTriples * I.bound`. -/
theorem threePartToExpEq_hasSolution_iff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (hord : ¬IsOfFinOrder α) (I : ThreePartitionInstance)
    (hm : 1 ≤ I.numTriples) (hI : I.IsWellFormed) :
    (I ∈ threePartitionLanguage ↔ (threePartToExpEq α hα0 hα1 I.items).HasSolution) ∧
      ∀ x : Fin I.items.length → ℤ, (threePartToExpEq α hα0 hα1 I.items).IsSolution x →
        ∀ i : Fin I.items.length,
          0 ≤ x i ∧ x i ≤ 2 * (lenstraSeparationConstant α I.items.sum : ℤ) *
            (I.numTriples : ℤ) * (I.bound : ℤ) :=
  threePartToExpEqGap_hasSolution_iff hα0 hα1 hord I le_rfl hm hI

/-! ### Erratum Counterexample: Solution to `eq:3-part` Is Not Unique Up to Permutation -/

/-- **Erratum Counterexample (`pr:3-part`, `main.tex:462–466`)**:
On the well-formed positive `3-Partition` instance `I = ⟨1, 15, [4, 5, 6]⟩` (`k = 1`, `L = 15`,
`15/4 < a_i < 15/2`) and non-root-of-unity base `α = 2`, all standing and local hypotheses of
`Proposition 2.5` hold (`¬IsOfFinOrder α`, `1 ≤ I.numTriples`, `I ∈ threePartitionLanguage`), yet
`threePartToExpEq α h2_0 h2_1 I.items` admits BOTH `x = ![0, 4*c, 9*c]` and `y = ![0, 10*c, 4*c]`
as integer solutions while `y` is NOT a permutation of `x`. -/
theorem threePartToExpEq_not_perm_unique_example :
    let α : AlgebraicClosure ℚ := 2
    have h2_0 : α ≠ 0 := by norm_num
    have h2_1 : α ≠ 1 := by norm_num
    let I : ThreePartitionInstance := ⟨1, 15, [4, 5, 6]⟩
    let c : ℕ := lenstraSeparationConstant α I.items.sum
    let x : Fin I.items.length → ℤ := ![0, 4 * (c : ℤ), 9 * (c : ℤ)]
    let y : Fin I.items.length → ℤ := ![0, 10 * (c : ℤ), 4 * (c : ℤ)]
    ¬IsOfFinOrder α ∧
    1 ≤ I.numTriples ∧
    I ∈ threePartitionLanguage ∧
    (threePartToExpEq α h2_0 h2_1 I.items).IsSolution x ∧
    (threePartToExpEq α h2_0 h2_1 I.items).IsSolution y ∧
    ¬∃ σ : Equiv.Perm (Fin I.items.length), y = x ∘ σ := by
  intro α h2_0 h2_1 I c x y
  let S : List ℕ := I.items
  have hnot_rou : ¬IsOfFinOrder α := by
    intro hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hcast : ((2 ^ n : ℕ) : AlgebraicClosure ℚ) = ((1 : ℕ) : AlgebraicClosure ℚ) := by
      simpa [α] using hpow
    exact absurd (Nat.cast_injective hcast) (Nat.one_lt_two_pow hn.ne').ne'
  have hI_mem : I ∈ threePartitionLanguage := ⟨by decide, ![0, 0, 0], by decide⟩
  have hc_pos : 1 ≤ c := one_le_lenstraSeparationConstant α (by decide)
  have hblock : ∀ (a o : ℕ), (∑ t ∈ Finset.range a, α ^ (c * t)) * α ^ ((o : ℤ) * (c : ℤ)) =
      ∑ t ∈ Finset.Ico o (o + a), α ^ (c * t) := fun a o ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun t _ ↦ o + t)
      (fun t ht ↦ by simp only [Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ by
        simp only [Finset.mem_Ico] at ht
        exact ⟨t - o, Finset.mem_range.mpr (by omega), by omega⟩)
      fun t _ ↦ by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h2_0]; congr 1; push_cast; ring
  have hsum_blocks : ∀ (a₀ a₁ a₂ : ℕ), a₀ + a₁ + a₂ = 15 →
      ((∑ t ∈ Finset.range a₀, α ^ (c * t)) * α ^ ((0 : ℕ) * (c : ℤ)) +
        (∑ t ∈ Finset.range a₁, α ^ (c * t)) * α ^ ((a₀ : ℤ) * (c : ℤ)) +
        (∑ t ∈ Finset.range a₂, α ^ (c * t)) * α ^ (((a₀ + a₁ : ℕ) : ℤ) * (c : ℤ))) =
      (∑ t ∈ Finset.range 15, α ^ (c * t)) := fun a₀ a₁ a₂ ha ↦ by
    rw [hblock a₀ 0, zero_add, hblock a₁ a₀, hblock a₂ (a₀ + a₁),
      Finset.sum_Ico_consecutive _ (Nat.zero_le a₀) (by omega),
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega), ha, Nat.Ico_zero_eq_range]
  have hrhs : (threePartToExpEq α h2_0 h2_1 S).rhsCoeff 0 = ∑ t ∈ Finset.range 15, α ^ (c * t) := by
    rw [threePartToExpEq, threePartToExpEqGap, threePartToExpEqScaled_rhsCoeff]
    have hL : S.sum / (S.length / 3) = 15 := by dsimp only [S]; decide
    have hk : S.length / 3 = 1 := by dsimp only [S]; decide
    have hc_eq : lenstraSeparationConstant α S.sum = c := rfl
    rw [hL, hk, hc_eq]
    simp only [Int.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
      mul_one]
  have hlhs_val : ∀ (j : Fin 3) (e : ℤ),
      (threePartToExpEq α h2_0 h2_1 S).lhsCoeff 0 j *
        ((threePartToExpEq α h2_0 h2_1 S).base 0) ^ e =
      (∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ e := fun j e ↦ by
    rw [threePartToExpEq, threePartToExpEqGap, threePartToExpEqScaled_lhsCoeff]
    change ((1 : AlgebraicClosure ℚ) * ∑ t ∈ Finset.range S[j.1], α ^ (c * t)) * α ^ e = _
    simp
  have hS0 : S[0] = 4 := rfl
  have hS1 : S[1] = 5 := rfl
  have hS2 : S[2] = 6 := rfl
  have hx_sol : (threePartToExpEq α h2_0 h2_1 S).IsSolution x := fun eqIdx ↦ by
    rw [Subsingleton.elim eqIdx 0]
    change (∑ j : Fin 3, (threePartToExpEq α h2_0 h2_1 S).lhsCoeff 0 j *
        ((threePartToExpEq α h2_0 h2_1 S).base 0) ^ (x j)) = _
    rw [Fin.sum_univ_three, hrhs, hlhs_val 0, hlhs_val 1, hlhs_val 2]
    change (∑ t ∈ Finset.range S[0], α ^ (c * t)) * α ^ x 0 +
        (∑ t ∈ Finset.range S[1], α ^ (c * t)) * α ^ x 1 +
        (∑ t ∈ Finset.range S[2], α ^ (c * t)) * α ^ x 2 = _
    rw [hS0, hS1, hS2]
    have hx0 : x 0 = ((0 : ℕ) : ℤ) * (c : ℤ) := by simp [x]
    have hx1 : x 1 = (4 : ℤ) * (c : ℤ) := rfl
    have hx2 : x 2 = (((4 + 5 : ℕ) : ℤ) * (c : ℤ)) := by simp [x]
    rw [hx0, hx1, hx2]
    exact hsum_blocks 4 5 6 rfl
  have hy_sol : (threePartToExpEq α h2_0 h2_1 S).IsSolution y := fun eqIdx ↦ by
    rw [Subsingleton.elim eqIdx 0]
    change (∑ j : Fin 3, (threePartToExpEq α h2_0 h2_1 S).lhsCoeff 0 j *
        ((threePartToExpEq α h2_0 h2_1 S).base 0) ^ (y j)) = _
    rw [Fin.sum_univ_three, hrhs, hlhs_val 0, hlhs_val 1, hlhs_val 2]
    change (∑ t ∈ Finset.range S[0], α ^ (c * t)) * α ^ y 0 +
        (∑ t ∈ Finset.range S[1], α ^ (c * t)) * α ^ y 1 +
        (∑ t ∈ Finset.range S[2], α ^ (c * t)) * α ^ y 2 = _
    rw [hS0, hS1, hS2]
    have hy0 : y 0 = ((0 : ℕ) : ℤ) * (c : ℤ) := by simp [y]
    have hy1 : y 1 = (((4 + 6 : ℕ) : ℤ) * (c : ℤ)) := by simp [y]
    have hy2 : y 2 = (4 : ℤ) * (c : ℤ) := rfl
    rw [hy0, hy1, hy2]
    have hcomm : (∑ t ∈ Finset.range 4, α ^ (c * t)) * α ^ ((0 : ℕ) * (c : ℤ)) +
        (∑ t ∈ Finset.range 5, α ^ (c * t)) * α ^ (((4 + 6 : ℕ) : ℤ) * (c : ℤ)) +
        (∑ t ∈ Finset.range 6, α ^ (c * t)) * α ^ ((4 : ℤ) * (c : ℤ)) =
        (∑ t ∈ Finset.range 4, α ^ (c * t)) * α ^ ((0 : ℕ) * (c : ℤ)) +
        (∑ t ∈ Finset.range 6, α ^ (c * t)) * α ^ ((4 : ℤ) * (c : ℤ)) +
        (∑ t ∈ Finset.range 5, α ^ (c * t)) * α ^ (((4 + 6 : ℕ) : ℤ) * (c : ℤ)) := by ring
    rw [hcomm]
    exact hsum_blocks 4 6 5 rfl
  refine ⟨hnot_rou, by decide, hI_mem, hx_sol, hy_sol, ?_⟩
  rintro ⟨σ, hσ⟩
  have hmem : y 1 = x (σ 1) := congrArg (· (1 : Fin 3)) hσ
  have hs : (σ 1).1 < 3 := (σ 1).2
  have hcases : (σ 1).1 = 0 ∨ (σ 1).1 = 1 ∨ (σ 1).1 = 2 := by omega
  rcases hcases with h | h | h
  · have hσ' : σ 1 = 0 := Fin.ext h; simp [x, y, hσ'] at hmem; omega
  · have hσ' : σ 1 = 1 := Fin.ext h; simp [x, y, hσ'] at hmem; omega
  · have hσ' : σ 1 = 2 := Fin.ext h; simp [x, y, hσ'] at hmem; omega


end Papers.arxiv_2210_00086
