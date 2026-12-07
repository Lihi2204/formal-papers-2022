/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.ExpansionSmall
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Analytic and Combinatorial Bounds for Large Bad-Colour Sets in $G_{2,q}(n)$

Analytic and combinatorial bounds for Section 3.3 (`Rkout.tex`,
lines 509–647) of Bal, Frieze, and Prałat (`arXiv:2210.01327v2`): `psiMult` and
`section3_3_psi_ratio_counterexample`; `fTerm`, `sec33ConstA`, `sec33ConstB`, and
`delta_sum_fTerm_le`; `Comp` and `partition_sum_le`; and `cmTerm` / `sum_mul_cmTerm_tendsto_zero`.

## Source correspondence

- `Rkout.tex` (Section 3.3, lines 509–647): `psiMult`, `fTerm`,
  `sec33ConstA`, `sec33ConstB`, `delta_sum_fTerm_le`, `partition_sum_le`, `cmTerm`,
  `sum_mul_cmTerm_tendsto_zero`.

## Formalization Notes

- Section 3.3 (`Rkout.tex`, lines 615–617) claims
  $\Psi(a, n_2, \dots, b, \dots) / \Psi(a + 1, n_2, \dots, b - 1, \dots) \le 2$ for $b > 1$;
  `section3_3_psi_ratio_counterexample` refutes this (`6 / 2 = 3 > 2` on $(a, 2, 2, 2)$ for
  $a \ge 4$), and `partition_sum_le` replaces the step-by-step comparison with a direct
  composition bound.
-/

public section
open Finset Set
open scoped BigOperators
namespace Papers.arxiv_2210_01327

/-- Multiplicity factorial product $\Psi(n_1, \dots, n_p) = \prod_v |\{j \mid n_j = v\}|!$. -/
def psiMult {p : ℕ} (ns : Fin p → ℕ) : ℕ :=
  ∏ v ∈ Finset.image ns Finset.univ, ((Finset.univ.filter (ns · = v)).card).factorial
/-- Unfolding characterization of `psiMult`. -/
theorem psiMult_def {p : ℕ} (ns : Fin p → ℕ) : psiMult ns =
    ∏ v ∈ Finset.image ns Finset.univ, ((Finset.univ.filter (ns · = v)).card).factorial := by rfl
/-- On `[1, n]`, `psiMult ns` equals $\prod_{i = 1}^n |\{j \mid n_j = i\}|!$. -/
theorem psiMult_eq_prod_Icc {p : ℕ} (ns : Fin p → ℕ) (n : ℕ) (hns : ∀ j, 1 ≤ ns j ∧ ns j ≤ n) :
    psiMult ns = ∏ i ∈ Finset.Icc 1 n, ((Finset.univ.filter (ns · = i)).card).factorial := by
  rw [psiMult_def]; refine Finset.prod_subset (fun v hv ↦ ?_) (fun i _ hi ↦ ?_)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_Icc.mpr (hns j)
  · rw [Finset.filter_eq_empty_iff.mpr fun j _ hj ↦
      hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩), Finset.card_empty, Nat.factorial_zero]
private lemma psiMult_vecCons {p : ℕ} (x : ℕ) (t : Fin p → ℕ) (ht : ∀ i, t i < x) :
    psiMult (Matrix.vecCons x t) = psiMult t := by
  let ns : Fin (p + 1) → ℕ := Matrix.vecCons x t
  have himg : Finset.image ns Finset.univ = insert x (Finset.image t Finset.univ) := by
    ext v; simp only [ns, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mem_insert]; tauto
  have hx_not : x ∉ Finset.image t Finset.univ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨i, hi⟩; exact (ht i).ne hi
  have hfx : Finset.univ.filter (ns · = x) = {0} := by
    ext j; refine Fin.cases (by simp [ns]) (fun i ↦ ?_) j; simp only [ns, Finset.mem_filter,
      Finset.mem_univ, true_and, Matrix.cons_val_succ, Finset.mem_singleton, Fin.succ_ne_zero,
      iff_false]; exact (ht i).ne
  rw [psiMult_def, psiMult_def, himg, Finset.prod_insert hx_not, hfx, Finset.card_singleton,
    Nat.factorial_one, one_mul]; refine Finset.prod_congr rfl fun v hv ↦ congrArg Nat.factorial ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hv
  exact (Finset.card_bij (fun i _ ↦ i.succ) (fun i hi ↦ by simpa [ns] using hi)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (Fin.cases (fun h0 ↦ absurd (Finset.mem_filter.mp h0).2
      (by simp only [Matrix.cons_val_zero]; exact (ht i₀).ne'))
      fun i hi ↦ ⟨i, by simpa [ns] using hi, rfl⟩)).symm
/-- For $a \ge 4$, $(a, 2, 2, 2)$ and transfers $(a + 1, 1, 2, 2)$, $(a + 1, 2, 2, 1)$ give ratio
$\Psi(a, 2, 2, 2) / \Psi(a + 1, 1, 2, 2) = 3 > 2$. -/
theorem section3_3_psi_ratio_counterexample (a : ℕ) (ha : 4 ≤ a) :
    Antitone (![a, 2, 2, 2] : Fin 4 → ℕ) ∧ (∀ j : Fin 4, 1 ≤ (![a, 2, 2, 2] : Fin 4 → ℕ) j) ∧
      psiMult (![a, 2, 2, 2] : Fin 4 → ℕ) = 6 ∧ psiMult (![a + 1, 1, 2, 2] : Fin 4 → ℕ) = 2 ∧
      psiMult (![a + 1, 2, 2, 1] : Fin 4 → ℕ) = 2 ∧
      (psiMult (![a, 2, 2, 2] : Fin 4 → ℕ) : ℝ) /
        (psiMult (![a + 1, 1, 2, 2] : Fin 4 → ℕ) : ℝ) = 3 ∧
      (2 : ℝ) < (psiMult (![a, 2, 2, 2] : Fin 4 → ℕ) : ℝ) /
        (psiMult (![a + 1, 1, 2, 2] : Fin 4 → ℕ) : ℝ) := by
  have h1 : psiMult (![a, 2, 2, 2] : Fin 4 → ℕ) = 6 := by
    rw [psiMult_vecCons a ![2, 2, 2] fun i ↦ by fin_cases i <;> (dsimp; omega)]; decide
  have h2 : psiMult (![a + 1, 1, 2, 2] : Fin 4 → ℕ) = 2 := by
    rw [psiMult_vecCons (a + 1) ![1, 2, 2] fun i ↦ by fin_cases i <;> (dsimp; omega)]; decide
  have h3 : psiMult (![a + 1, 2, 2, 1] : Fin 4 → ℕ) = 2 := by
    rw [psiMult_vecCons (a + 1) ![2, 2, 1] fun i ↦ by fin_cases i <;> (dsimp; omega)]; decide
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> omega,
    fun j ↦ by fin_cases j <;> dsimp <;> omega, h1, h2, h3, ?_, ?_⟩ <;> (rw [h1, h2]; norm_num)
/-- Auxiliary binomial-power factor $f(a, x) = a^{2a - x} \binom{2a}{x}$. -/
def fTerm (a x : ℕ) : ℝ := (a : ℝ) ^ (2 * a - x) * (Nat.choose (2 * a) x : ℝ)
/-- Unfolding characterization of `fTerm`. -/
theorem fTerm_def (a x : ℕ) :
    fTerm a x = (a : ℝ) ^ (2 * a - x) * (Nat.choose (2 * a) x : ℝ) := by rfl
/-- For every $a \ge 1$ and $x \in \mathbb{N}$, $f(a, x) \le \frac{2^x}{x!} a^{2a}$. -/
theorem fTerm_le_two_pow_div_factorial {a : ℕ} (ha : 1 ≤ a) (x : ℕ) :
    fTerm a x ≤ (2 : ℝ) ^ x / (x.factorial : ℝ) * (a : ℝ) ^ (2 * a) := by
  by_cases hle : x ≤ 2 * a
  · induction x with
    | zero => simp [fTerm_def]
    | succ x ih =>
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch : (Nat.choose (2 * a) (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * a) x : ℝ) * ((2 * a - x : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (2 * a) x
      have hpow : (a : ℝ) ^ (2 * a - x) = (a : ℝ) ^ (2 * a - (x + 1)) * (a : ℝ) := by
        rw [show 2 * a - x = 2 * a - (x + 1) + 1 by omega, pow_succ]
      have hprod : fTerm a (x + 1) * ((a : ℝ) * ((x + 1 : ℕ) : ℝ)) =
          fTerm a x * ((2 * a - x : ℕ) : ℝ) := by
        rw [fTerm_def, fTerm_def, hpow]
        linear_combination (a : ℝ) ^ (2 * a - (x + 1)) * (a : ℝ) * hch
      have hsub : ((2 * a - x : ℕ) : ℝ) ≤ ((2 * a : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (2 * a) x
      refine ((le_div_iff₀ (mul_pos ha_pos hx_pos)).mpr (hprod ▸ mul_le_mul (ih (by omega)) hsub
        (by positivity) (by positivity))).trans_eq ?_
      push_cast [Nat.factorial_succ, pow_succ]
      field_simp [ha_pos.ne', hx_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)]
  · rw [fTerm_def, Nat.choose_eq_zero_of_lt (by omega : 2 * a < x), Nat.cast_zero, mul_zero]
    positivity
/-- Truncated exponential series $A = \sum_{k = 0}^{18} \frac{2^k}{k!}$. -/
noncomputable def sec33ConstA : ℝ := ∑ k ∈ Finset.range 19, (2 : ℝ) ^ k / (k.factorial : ℝ)
/-- Unfolding characterization of `sec33ConstA`. -/
theorem sec33ConstA_def :
    sec33ConstA = ∑ k ∈ Finset.range 19, (2 : ℝ) ^ k / (k.factorial : ℝ) := by rfl
/-- Geometric-mean constant $B = e \sqrt{A}$. -/
noncomputable def sec33ConstB : ℝ := Real.exp 1 * Real.sqrt sec33ConstA
/-- Unfolding characterization of `sec33ConstB`. -/
theorem sec33ConstB_def : sec33ConstB = Real.exp 1 * Real.sqrt sec33ConstA := by rfl
private lemma sec33ConstA_pos : 0 < sec33ConstA := sec33ConstA_def ▸
  Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
private lemma sec33ConstB_pos : 0 < sec33ConstB :=
  sec33ConstB_def ▸ mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr sec33ConstA_pos)
/-- Explicit upper bound $A \le e^2 - 4 \cdot 10^{-12}$. -/
theorem sec33ConstA_le : sec33ConstA ≤ Real.exp 2 - 4 * (10 : ℝ) ^ (-12 : ℤ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2) 20
  rw [Finset.sum_range_succ, ← sec33ConstA_def] at hexp
  have h19 : 4 * (10 : ℝ) ^ (-12 : ℤ) ≤ (2 : ℝ) ^ 19 / ((19 : ℕ).factorial : ℝ) := by
    norm_num [Nat.factorial]
  exact le_sub_iff_add_le.mpr ((add_le_add_right h19 sec33ConstA).trans hexp)
/-- Explicit strict-contraction bound $B / e^2 \le 1 - 10^{-13}$. -/
theorem sec33ConstB_div_exp_two_le : sec33ConstB / Real.exp 2 ≤ 1 - (10 : ℝ) ^ (-13 : ℤ) := by
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hexp2_lt : Real.exp 2 < 8 := by rw [hexp2_eq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hsq_eq : (sec33ConstB / Real.exp 2) ^ 2 = sec33ConstA / Real.exp 2 := by
    rw [sec33ConstB_def, div_pow, mul_pow, Real.sq_sqrt sec33ConstA_pos.le, hexp2_eq]
    field_simp [(Real.exp_pos 1).ne']
  have hA_le : sec33ConstA ≤ Real.exp 2 - 5 * (10 : ℝ) ^ (-13 : ℤ) * Real.exp 2 := by
    nlinarith [sec33ConstA_le, show (0 : ℝ) < (10 : ℝ) ^ (-13 : ℤ) by positivity,
      show (5 : ℝ) * (10 : ℝ) ^ (-13 : ℤ) * 8 = 4 * (10 : ℝ) ^ (-12 : ℤ) by norm_num]
  have hdiv_le : sec33ConstA / Real.exp 2 ≤ 1 - 5 * (10 : ℝ) ^ (-13 : ℤ) := by
    have := div_le_div_of_nonneg_right hA_le hexp2_pos.le
    rwa [sub_div, div_self hexp2_pos.ne', mul_div_cancel_right₀ _ hexp2_pos.ne'] at this
  have hsq_le : (sec33ConstB / Real.exp 2) ^ 2 ≤ (1 - (10 : ℝ) ^ (-13 : ℤ)) ^ 2 := by
    rw [hsq_eq]; linarith [show 1 - 5 * (10 : ℝ) ^ (-13 : ℤ) ≤
      (1 - (10 : ℝ) ^ (-13 : ℤ)) ^ 2 by norm_num]
  nlinarith [div_nonneg sec33ConstB_pos.le hexp2_pos.le,
    show (0 : ℝ) < 1 - (10 : ℝ) ^ (-13 : ℤ) by norm_num]
private lemma pow_sec33ConstA_exp_two_le (p k : ℕ) (hk : k ≤ p / 2) :
    sec33ConstA ^ (p - k) * Real.exp 2 ^ k ≤ sec33ConstB ^ p := by
  have hA0 : 0 ≤ sec33ConstA := sec33ConstA_pos.le
  have hAle : sec33ConstA ≤ Real.exp 2 := by
    linarith [sec33ConstA_le, show (0 : ℝ) < 4 * (10 : ℝ) ^ (-12 : ℤ) by positivity]
  have hstep1 : sec33ConstA ^ (p - k) * Real.exp 2 ^ k ≤
      sec33ConstA ^ (p - p / 2) * Real.exp 2 ^ (p / 2) := by
    calc sec33ConstA ^ (p - k) * Real.exp 2 ^ k
        = sec33ConstA ^ (p - p / 2) * (sec33ConstA ^ (p / 2 - k) * Real.exp 2 ^ k) := by
          rw [show p - k = (p - p / 2) + (p / 2 - k) by omega, pow_add, mul_assoc]
      _ ≤ sec33ConstA ^ (p - p / 2) * (Real.exp 2 ^ (p / 2 - k) * Real.exp 2 ^ k) := by gcongr
      _ = sec33ConstA ^ (p - p / 2) * Real.exp 2 ^ (p / 2) := by
          rw [← pow_add, show (p / 2 - k) + k = p / 2 by omega]
  have hBsq : sec33ConstB ^ 2 = sec33ConstA * Real.exp 2 := by
    rw [sec33ConstB_def, mul_pow, Real.sq_sqrt hA0, sq, ← Real.exp_add]; norm_num; ring
  have hsq : (sec33ConstA ^ (p - p / 2) * Real.exp 2 ^ (p / 2)) ^ 2 ≤ (sec33ConstB ^ p) ^ 2 := by
    let r := p % 2
    calc (sec33ConstA ^ (p - p / 2) * Real.exp 2 ^ (p / 2)) ^ 2
        = sec33ConstA ^ p * Real.exp 2 ^ (p / 2 * 2) * sec33ConstA ^ r := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (p - p / 2) * 2 = p + r by omega, pow_add]; ring
      _ ≤ sec33ConstA ^ p * Real.exp 2 ^ (p / 2 * 2) * Real.exp 2 ^ r := by gcongr
      _ = (sec33ConstB ^ p) ^ 2 := by
          rw [mul_assoc, ← pow_add, ← (show p = p / 2 * 2 + r by omega), ← mul_pow, ← hBsq,
            ← pow_mul, ← pow_mul, mul_comm 2 p]
  exact hstep1.trans (by nlinarith [pow_nonneg sec33ConstB_pos.le p,
    show 0 ≤ sec33ConstA ^ (p - p / 2) * Real.exp 2 ^ (p / 2) by positivity])
/-- Simplex $\Delta$-sum bound: for $m + 2 \le p$, positive sizes `ns` with
$\sum_{i \ne 0} n_i \le 9m$, and $\Delta_i \le n_i + 1$ on `S`,
$\sum_{\Delta \in S} \prod_{i = 1}^p f(n_i, \Delta_i) \le B^p \prod_{i = 1}^p n_i^{2 n_i}$. -/
theorem delta_sum_fTerm_le {m p : ℕ} (hp : m + 2 ≤ p) (ns : Fin p → ℕ) (hns : ∀ i, 1 ≤ ns i)
    (hsum : ∑ i : Fin p, (if i.1 = 0 then 0 else ns i) ≤ 9 * m)
    (S : Finset (Fin p → ℕ)) (hS : ∀ Δ ∈ S, ∀ i, Δ i ≤ ns i + 1) :
    ∑ Δ ∈ S, ∏ i : Fin p, fTerm (ns i) (Δ i) ≤
      sec33ConstB ^ p * ∏ i : Fin p, ((ns i : ℝ) ^ (2 * ns i)) := by
  classical
  have hf_nn : ∀ a x, 0 ≤ fTerm a x := fun _ _ ↦ by rw [fTerm_def]; positivity
  have hle_box : ∑ Δ ∈ S, ∏ i : Fin p, fTerm (ns i) (Δ i) ≤
      ∏ i : Fin p, ∑ d ∈ Finset.range (ns i + 2), fTerm (ns i) d := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun Δ hΔ ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (by have := hS Δ hΔ i; omega))
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _ _)
  let cFac : ℕ → ℝ := fun a ↦ if a ≤ 17 then sec33ConstA else Real.exp 2
  have hcoord : ∀ i : Fin p, ∑ d ∈ Finset.range (ns i + 2), fTerm (ns i) d ≤
      cFac (ns i) * ((ns i : ℝ) ^ (2 * ns i)) := fun i ↦ by
    refine ((Finset.sum_le_sum fun d _ ↦ fTerm_le_two_pow_div_factorial (hns i) d).trans_eq
      (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp [cFac]; split_ifs with hi17
    · exact sec33ConstA_def ▸ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : ns i + 2 ≤ 19)) (fun _ _ _ ↦ by positivity)
    · simpa using Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2) (ns i + 2)
  have hprod_le : ∏ i : Fin p, ∑ d ∈ Finset.range (ns i + 2), fTerm (ns i) d ≤
      (∏ i : Fin p, cFac (ns i)) * ∏ i : Fin p, ((ns i : ℝ) ^ (2 * ns i)) := by
    rw [← Finset.prod_mul_distrib]; gcongr
    · intro j _; exact Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
    · exact hcoord _
  let S_small := (Finset.univ : Finset (Fin p)).filter fun i ↦ ns i ≤ 17
  let S_big := (Finset.univ : Finset (Fin p)).filter fun i ↦ ¬ ns i ≤ 17
  have hcard_part : S_small.card + S_big.card = p := by
    simpa [S_small, S_big] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p))) (p := fun i : Fin p ↦ ns i ≤ 17)
  let S_big' := S_big.filter fun i : Fin p ↦ i.1 ≠ 0
  have hS_big0_le : (S_big.filter fun i : Fin p ↦ i.1 = 0).card ≤ 1 := Finset.card_le_one.mpr
    fun i hi j hj ↦ Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hS_big_split : S_big.card = (S_big.filter fun i : Fin p ↦ i.1 = 0).card + S_big'.card := by
    simpa [S_big'] using
      (Finset.card_filter_add_card_filter_not (s := S_big) (p := fun i : Fin p ↦ i.1 = 0)).symm
  have h18_mul : 18 * S_big'.card ≤ 9 * m :=
    (show 18 * S_big'.card = ∑ _i ∈ S_big', 18 by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
      ((Finset.sum_le_sum fun i hi ↦ by
        have hi1 : ¬ ns i ≤ 17 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; omega).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hsum))
  have hcFac_prod : ∏ i : Fin p, cFac (ns i) ≤ sec33ConstB ^ p := by
    rw [show ∏ i : Fin p, cFac (ns i) = sec33ConstA ^ S_small.card * Real.exp 2 ^ S_big.card by
      dsimp [cFac]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const],
      show S_small.card = p - S_big.card by omega]
    exact pow_sec33ConstA_exp_two_le p S_big.card (by omega)
  exact hle_box.trans (hprod_le.trans (mul_le_mul_of_nonneg_right hcFac_prod (by positivity)))
private lemma sum_Icc_eq_sum_range (f : ℕ → ℝ) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ j ∈ Finset.range (b + 1 - a), f (a + j) :=
  Finset.sum_bij (fun k _ ↦ k - a)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun j hj ↦ ⟨a + j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩)
    (fun k hk ↦ congrArg f (Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1).symm)
/-- Finite set of positive ordered compositions of `s` into `q` parts. -/
def Comp (q s : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q ↦ Finset.Icc 1 s).filter fun c ↦ ∑ j, c j = s
/-- Membership characterization of `Comp q s`. -/
@[simp] theorem mem_comp_iff {q s : ℕ} {c : Fin q → ℕ} :
    c ∈ Comp q s ↔ (∀ j : Fin q, 1 ≤ c j) ∧ ∑ j : Fin q, c j = s := by
  simp only [Comp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ⟨h1 j, ?_⟩, h2⟩⟩
  rw [← h2]; exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (c i)) (Finset.mem_univ j)
private noncomputable def gFac (k : ℕ) : ℝ := (k : ℝ) ^ (2 * k) / (k.factorial : ℝ)
private lemma gFac_nonneg (k : ℕ) : 0 ≤ gFac k := by unfold gFac; positivity
private lemma gFac_succ {k : ℕ} (hk : 1 ≤ k) :
    gFac (k + 1) = ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) + 1 / (k : ℝ)) ^ (2 * k) * gFac k := by
  unfold gFac; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (1 : ℝ) + 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) by
      push_cast; field_simp [hk_pos.ne'], div_pow, Nat.factorial_succ, Nat.cast_mul,
    show 2 * (k + 1) = 2 * k + 2 by ring, pow_add ((k + 1 : ℕ) : ℝ)]
  field_simp [hk_pos.ne', Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
private lemma one_add_inv_pow_mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    ((1 : ℝ) + 1 / (j : ℝ)) ^ j ≤ ((1 : ℝ) + 1 / (k : ℝ)) ^ k := by
  induction hjk with
  | refl => rfl
  | @step m hjm ih =>
    refine ih.trans ?_; have hm1 : 1 ≤ m := hj.trans hjm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * (-1 / ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        (1 + (-1 / ((m + 1 : ℕ) : ℝ) ^ 2)) ^ (m + 1) := by
      refine one_add_mul_le_pow ?_ (m + 1)
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ m + 1)]
      linarith [div_le_one_of_le₀ this (by positivity), neg_div (((m + 1 : ℕ) : ℝ) ^ 2) 1]
    have h1 : (1 : ℝ) + 1 / (m : ℝ) = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast; field_simp [hm_pos.ne']
    have h2 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 + ((m + 1 : ℕ) : ℝ) *
        (-1 / ((m + 1 : ℕ) : ℝ) ^ 2)) = 1 := by
      push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    refine ((mul_one (((1 : ℝ) + 1 / (m : ℝ)) ^ m)).symm.trans (by rw [h1, h2])).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbern (by positivity))
        (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← pow_succ, ← mul_pow]; congr 1
    push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
private lemma transfer_step_le {a b : ℕ} (hb : 2 ≤ b) (hba : b ≤ a + 1) :
    gFac a * gFac b ≤ ((b : ℝ) / ((a + 1 : ℕ) : ℝ)) * (gFac (a + 1) * gFac (b - 1)) := by
  have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : ((1 : ℝ) + 1 / ((b - 1 : ℕ) : ℝ)) ^ (2 * (b - 1)) ≤
      ((1 : ℝ) + 1 / (a : ℝ)) ^ (2 * a) := by
    rw [mul_comm 2 (b - 1), mul_comm 2 a, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (one_add_inv_pow_mono (by omega) (by omega)) 2
  rw [show gFac b = (b : ℝ) * ((1 : ℝ) + 1 / ((b - 1 : ℕ) : ℝ)) ^ (2 * (b - 1)) * gFac (b - 1)
    by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using gFac_succ (k := b - 1) (by omega),
    gFac_succ (k := a) (by omega)]
  have h0 : 0 ≤ (b : ℝ) * gFac a * gFac (b - 1) := by
    have := gFac_nonneg a; have := gFac_nonneg (b - 1); positivity
  exact (by ring : gFac a * ((b : ℝ) * ((1 : ℝ) + 1 / ((b - 1 : ℕ) : ℝ)) ^ (2 * (b - 1)) *
      gFac (b - 1)) = ((b : ℝ) * gFac a * gFac (b - 1)) *
      ((1 : ℝ) + 1 / ((b - 1 : ℕ) : ℝ)) ^ (2 * (b - 1))).trans_le
    ((mul_le_mul_of_nonneg_left hmono h0).trans_eq (by field_simp [ha1.ne']))
/-- Ordered-composition product domination for $1 \le m$, $q \le s \le 9m$, $90m \le n$, and
`c ∈ Comp q s`. -/
theorem comp_prod_le {n m q s : ℕ} (hm : 1 ≤ m) (hqs : q ≤ s) (hs9 : s ≤ 9 * m)
    (hn90 : 90 * m ≤ n) {c : Fin q → ℕ} (hc : c ∈ Comp q s) :
    (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
        (∏ j : Fin q, ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ))) ≤
      (10 * (m : ℝ) / (n : ℝ)) ^ (s - q) *
        (((n - q : ℕ) : ℝ) ^ (2 * (n - q)) / ((n - q).factorial : ℝ)) := by
  classical
  change gFac (n - s) * (∏ j : Fin q, gFac (c j)) ≤
    (10 * (m : ℝ) / (n : ℝ)) ^ (s - q) * gFac (n - q)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqs; rw [Nat.add_sub_cancel_left]
  induction d generalizing c with
  | zero =>
    rw [add_zero] at hc ⊢; obtain ⟨hc1, hcsum⟩ := mem_comp_iff.mp hc
    have hcj1 : ∀ j : Fin q, c j = 1 := fun j ↦ by
      by_contra hne; have : q < ∑ i : Fin q, c i := (show q = ∑ _i : Fin q, 1 by simp).trans_lt
        (Finset.sum_lt_sum (fun i _ ↦ hc1 i) ⟨j, Finset.mem_univ j, by have := hc1 j; omega⟩)
      omega
    simp [hcj1, gFac]
  | succ d ih =>
    obtain ⟨hc1, hcsum⟩ := mem_comp_iff.mp hc
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin q, 2 ≤ c j₀ := by
      by_contra hall; push Not at hall
      have := (Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hall j)).trans_eq
        (by simp : ∑ _j : Fin q, 1 = q); omega
    let c' : Fin q → ℕ := Function.update c j₀ (c j₀ - 1)
    have hc'_mem : c' ∈ Comp q (q + d) := by
      rw [mem_comp_iff]; refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = j₀
        · subst hj; rw [show c' j = c j - 1 from Function.update_self j (c j - 1) c]; omega
        · simp [c', hj, hc1 j]
      · have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j₀)
        have := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ j₀)
        have herase : ∑ j ∈ Finset.univ.erase j₀, c' j = ∑ j ∈ Finset.univ.erase j₀, c j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [c', Finset.ne_of_mem_erase hj]
        have hc'j0 : c' j₀ = c j₀ - 1 := Function.update_self j₀ (c j₀ - 1) c; omega
    let a := n - (q + (d + 1))
    have hc_le_s : c j₀ ≤ q + (d + 1) :=
      hcsum ▸ Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    have hprod_split' : ∏ j : Fin q, gFac (c' j) =
        gFac (c j₀ - 1) * ∏ j ∈ Finset.univ.erase j₀, gFac (c j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        show c' j₀ = c j₀ - 1 from Function.update_self j₀ (c j₀ - 1) c]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [c', Finset.ne_of_mem_erase hj])
    have hrat_le : (c j₀ : ℝ) / ((a + 1 : ℕ) : ℝ) ≤ 10 * (m : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (show c j₀ * n ≤ 10 * m * (a + 1) by
        have := Nat.mul_le_mul_right n (hc_le_s.trans hs9)
        nlinarith [show 9 * n ≤ 10 * (a + 1) by omega])
    have hsplit_c : gFac (n - (q + (d + 1))) * (∏ j : Fin q, gFac (c j)) =
        (gFac a * gFac (c j₀)) * ∏ j ∈ Finset.univ.erase j₀, gFac (c j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; dsimp [a]; ring
    rw [hsplit_c]; exact ((mul_le_mul_of_nonneg_right
      (transfer_step_le hj₀ (by omega : c j₀ ≤ a + 1))
      (Finset.prod_nonneg fun i _ ↦ gFac_nonneg (c i))).trans_eq
      (by rw [show a + 1 = n - (q + d) by omega, hprod_split']; ring)).trans
      ((mul_le_mul hrat_le (ih (by omega) (by omega) hc'_mem)
        (mul_nonneg (gFac_nonneg _) (Finset.prod_nonneg fun i _ ↦ gFac_nonneg (c' i)))
        (by positivity)).trans_eq (by rw [pow_succ]; ring))
private lemma hockey_stick_sum (N k : ℕ) :
    ∑ r ∈ Finset.range N, Nat.choose r k = Nat.choose N (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]
/-- Stars-and-bars cardinality bound: for $1 \le q \le s$, `|Comp q s| ≤ choose (s - 1) (q - 1)`. -/
theorem card_comp_le {q s : ℕ} (hq : 1 ≤ q) (hqs : q ≤ s) :
    (Comp q s).card ≤ Nat.choose (s - 1) (q - 1) := by
  induction q generalizing s with
  | zero => omega
  | succ q ih =>
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq_pos
    · rw [Nat.add_sub_cancel, Nat.choose_zero_right, Finset.card_le_one]; intro c₁ hc₁ c₂ hc₂
      ext j; fin_cases j; exact (by simpa using (mem_comp_iff.mp hc₁).2 : c₁ 0 = s).trans
        (by simpa using (mem_comp_iff.mp hc₂).2 : c₂ 0 = s).symm
    · have hmaps : ∀ c ∈ Comp (q + 1) s, c 0 ∈ Finset.Icc 1 (s - q) := fun c hc ↦ by
        obtain ⟨hc1, hcsum⟩ := mem_comp_iff.mp hc; rw [Fin.sum_univ_succ] at hcsum
        have : q ≤ ∑ j : Fin q, c j.succ :=
          (show q = ∑ _j : Fin q, 1 by simp).trans_le (Finset.sum_le_sum fun j _ ↦ hc1 j.succ)
        exact Finset.mem_Icc.mpr ⟨hc1 0, by omega⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ a ∈ Finset.Icc 1 (s - q),
          ((Comp (q + 1) s).filter (fun c ↦ c 0 = a)).card ≤ Nat.choose (s - a - 1) (q - 1) := by
        intro a ha; obtain ⟨ha1, has⟩ := Finset.mem_Icc.mp ha
        refine (Finset.card_le_card_of_injOn (t := Comp q (s - a)) (fun c j ↦ c j.succ)
          (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)).trans (ih hq_pos (by omega))
        · obtain ⟨hc_mem, hc0⟩ := Finset.mem_filter.mp hc
          obtain ⟨hc1, hcsum⟩ := mem_comp_iff.mp hc_mem; rw [Fin.sum_univ_succ, hc0] at hcsum
          exact mem_comp_iff.mpr ⟨fun j ↦ hc1 j.succ, by dsimp only; omega⟩
        · ext i; exact Fin.cases ((Finset.mem_filter.mp hc₁).2.trans
            (Finset.mem_filter.mp hc₂).2.symm) (fun j ↦ congrFun heq j) i
      refine (Finset.sum_le_sum hfib).trans ?_
      rw [(Finset.sum_image (f := fun r ↦ Nat.choose r (q - 1)) fun a₁ ha₁ a₂ ha₂ _ ↦ by
        have := Finset.mem_Icc.mp ha₁; have := Finset.mem_Icc.mp ha₂; omega).symm]
      have hhs : ∑ r ∈ Finset.range (s - 1), Nat.choose r (q - 1) = Nat.choose (s - 1) q := by
        simpa [Nat.sub_add_cancel hq_pos] using hockey_stick_sum (s - 1) (q - 1)
      refine (Finset.sum_le_sum_of_subset fun r hr ↦ ?_).trans hhs.le
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
private lemma mul_sum_choose_mul_pow_le_one (r T : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ (r + 1) * ∑ t ∈ Finset.range (T + 1), (Nat.choose (r + t) t : ℝ) * x ^ t ≤ 1 := by
  induction r with
  | zero =>
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
    have hgeom : (1 - x) * ∑ t ∈ Finset.range (T + 1), x ^ t = 1 - x ^ (T + 1) := by
      induction T with
      | zero => simp
      | succ T ihT => rw [Finset.sum_range_succ, mul_add, ihT, pow_succ]; ring
    rw [hgeom]; linarith [pow_nonneg hx0 (T + 1)]
  | succ r ih =>
    let S : ℕ → ℝ := fun k ↦ ∑ t ∈ Finset.range (T + 1), (Nat.choose (k + t) t : ℝ) * x ^ t
    have hrec_eq : S (r + 1) =
        S r + x * ∑ t ∈ Finset.range T, (Nat.choose (r + 1 + t) t : ℝ) * x ^ t := by
      dsimp [S]; rw [Finset.sum_range_succ' _ T, Finset.sum_range_succ' _ T]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      have hsplit : ∑ t ∈ Finset.range T, (Nat.choose (r + 1 + (t + 1)) (t + 1) : ℝ) * x ^ (t + 1) =
          (∑ t ∈ Finset.range T, (Nat.choose (r + (t + 1)) (t + 1) : ℝ) * x ^ (t + 1)) +
            x * ∑ t ∈ Finset.range T, (Nat.choose (r + 1 + t) t : ℝ) * x ^ t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show r + 1 + (t + 1) = (r + 1 + t) + 1 by omega, Nat.choose_succ_succ,
          show r + 1 + t = r + (t + 1) by omega, Nat.cast_add, pow_succ]; ring
      rw [hsplit]; ring
    have hT : ∑ t ∈ Finset.range T, (Nat.choose (r + 1 + t) t : ℝ) * x ^ t ≤ S (r + 1) := by
      change _ ≤ ∑ t ∈ Finset.range (T + 1), (Nat.choose (r + 1 + t) t : ℝ) * x ^ t
      rw [Finset.sum_range_succ]
      linarith [show 0 ≤ (Nat.choose (r + 1 + T) T : ℝ) * x ^ T by positivity]
    have hstep : (1 - x) * S (r + 1) ≤ S r := by
      linarith [hrec_eq, mul_le_mul_of_nonneg_left hT hx0]
    exact (show (1 - x) ^ (r + 2) * S (r + 1) = (1 - x) ^ (r + 1) * ((1 - x) * S (r + 1)) by
      rw [pow_succ]; ring).trans_le
      ((mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) _)).trans ih)
/-- Composition/partition sum domination for $1 \le m$, $m + 2 \le p \le 2m + 3$, and $90 m \le n$,
bounded via $\exp(80 m^2 / n)$. -/
theorem partition_sum_le {n m p : ℕ} (hm : 1 ≤ m) (hp1 : m + 2 ≤ p) (hp2 : p ≤ 2 * m + 3)
    (hn90 : 90 * m ≤ n) :
    ∑ s ∈ Finset.Icc (p - 1) (9 * m), ∑ c ∈ Comp (p - 1) s,
        (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
          (∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ))) ≤
      Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
        (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) / ((n - p + 1).factorial : ℝ)) := by
  let q := p - 1; have hnp : n - q = n - p + 1 := by omega
  change ∑ s ∈ Finset.Icc q (9 * m), ∑ c ∈ Comp q s, gFac (n - s) * (∏ j : Fin q, gFac (c j)) ≤
    Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) * gFac (n - p + 1)
  let x : ℝ := 10 * (m : ℝ) / (n : ℝ); have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp [x]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    linarith [show (90 * m : ℝ) ≤ (n : ℝ) by exact_mod_cast hn90]
  have hs_le : ∀ s ∈ Finset.Icc q (9 * m),
      (∑ c ∈ Comp q s, gFac (n - s) * (∏ j : Fin q, gFac (c j))) ≤
        ((Nat.choose ((q - 1) + (s - q)) (s - q) : ℝ) * x ^ (s - q)) * gFac (n - p + 1) := by
    intro s hs; obtain ⟨hqs, hs9⟩ := Finset.mem_Icc.mp hs
    have hcard : ((Comp q s).card : ℝ) ≤ (Nat.choose ((q - 1) + (s - q)) (s - q) : ℝ) := by
      rw [← (show Nat.choose (s - 1) (q - 1) = Nat.choose ((q - 1) + (s - q)) (s - q) by
        rw [show (q - 1) + (s - q) = s - 1 by omega, show s - q = s - 1 - (q - 1) by omega]
        exact (Nat.choose_symm (by omega : q - 1 ≤ s - 1)).symm)]
      exact_mod_cast card_comp_le (by omega) hqs
    have hc_le : ∀ c ∈ Comp q s,
        gFac (n - s) * (∏ j : Fin q, gFac (c j)) ≤ x ^ (s - q) * gFac (n - p + 1) :=
      fun _ hc ↦ hnp ▸ comp_prod_le hm hqs hs9 hn90 hc
    exact ((Finset.sum_le_sum hc_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (gFac_nonneg _))
  have hsum_nb : ∑ s ∈ Finset.Icc q (9 * m),
        (Nat.choose ((q - 1) + (s - q)) (s - q) : ℝ) * x ^ (s - q) ≤
      Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) := by
    let T := 9 * m - q
    have hreindex : ∑ s ∈ Finset.Icc q (9 * m),
          (Nat.choose ((q - 1) + (s - q)) (s - q) : ℝ) * x ^ (s - q) =
        ∑ t ∈ Finset.range (T + 1), (Nat.choose ((q - 1) + t) t : ℝ) * x ^ t := by
      rw [sum_Icc_eq_sum_range (fun s ↦ (Nat.choose ((q - 1) + (s - q)) (s - q) : ℝ) * x ^ (s - q)),
        show 9 * m + 1 - q = T + 1 by omega]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [Nat.add_sub_cancel_left]
    have hnb := mul_sum_choose_mul_pow_le_one (q - 1) T hx0 (by linarith)
    rw [show q - 1 + 1 = q by omega] at hnb
    have hexp1 : 1 ≤ (1 - x) ^ q * Real.exp ((q : ℝ) * (2 * x)) := by
      rw [Real.exp_nat_mul, ← mul_pow]
      exact one_le_pow₀ ((show 1 ≤ (1 - x) * (1 + 2 * x) by nlinarith).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) (by linarith)))
    refine hreindex.trans_le ((le_of_mul_le_mul_left (hnb.trans hexp1)
      (pow_pos (by linarith) q)).trans (Real.exp_le_exp.mpr ?_))
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : q ≤ 4 * m) :
      (q : ℝ) ≤ 4 * (m : ℝ)) (by positivity)).trans_eq (by dsimp [x]; ring)
  exact ((Finset.sum_le_sum hs_le).trans_eq (Finset.sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right hsum_nb (gFac_nonneg _))
/-- Upper-bound term `cmTerm n m p` for the large bad-colour sum at parameters `(n, m, p)`. -/
noncomputable def cmTerm (n m p : ℕ) : ℝ :=
  (Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ) *
    ((n.factorial : ℝ) / (n : ℝ) ^ (2 * n - 2 * m)) * sec33ConstB ^ p *
    Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) * (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) /
      (((n - p + 1).factorial : ℝ) * ((p - 1).factorial : ℝ)))
/-- Unfolding characterization of `cmTerm`. -/
theorem cmTerm_def (n m p : ℕ) : cmTerm n m p =
    (Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ) *
      ((n.factorial : ℝ) / (n : ℝ) ^ (2 * n - 2 * m)) * sec33ConstB ^ p *
      Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) * (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) /
        (((n - p + 1).factorial : ℝ) * ((p - 1).factorial : ℝ))) := by rfl
private lemma cmTerm_eq_gFac (n m p : ℕ) : cmTerm n m p =
    (Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ) *
      ((n.factorial : ℝ) / (n : ℝ) ^ (2 * n - 2 * m)) * sec33ConstB ^ p *
      Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) * (gFac (n - p + 1) / ((p - 1).factorial : ℝ)) := by
  rw [cmTerm_def, gFac, div_div]
private lemma cmTerm_nonneg (n m p : ℕ) : 0 ≤ cmTerm n m p := by
  rw [cmTerm_def]; have := sec33ConstB_pos.le; positivity
private lemma sec33ConstB_lt_eight : sec33ConstB < 8 := by
  have hexp2_lt : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h1 : sec33ConstB / Real.exp 2 ≤ 1 := by
    linarith [sec33ConstB_div_exp_two_le, show (0 : ℝ) < (10 : ℝ) ^ (-13 : ℤ) by positivity]
  linarith [(div_le_one (Real.exp_pos 2)).mp h1]
private lemma exp_le_one_add_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + 2 * z := by
  have hmul1 : (1 - z) * Real.exp z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 1 - z ≤ Real.exp (-z) by linarith [Real.add_one_le_exp (-z)])
      (Real.exp_pos z).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  exact le_of_mul_le_mul_left (hmul1.trans (by nlinarith)) (by linarith)
/-- Sum over $p \in [m + 2, 2m + 3]$ of `cmTerm n m p` is at most $2 \cdot \mathrm{cmTerm}$ at
$p = m + 2$. -/
theorem sum_cmTerm_p_le {n m : ℕ} (hm : 1 ≤ m) (hn90 : 90 * m ≤ n) :
    ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p ≤ 2 * cmTerm n m (m + 2) := by
  have hstep : ∀ p, m + 2 ≤ p → p ≤ 2 * m + 2 →
      cmTerm n m (p + 1) ≤ (1 / 2 : ℝ) * cmTerm n m p := fun p hp1 hp2 ↦ by
    let P_pre : ℝ := (Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ) *
      ((n.factorial : ℝ) / (n : ℝ) ^ (2 * n - 2 * m)) * Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ))
    let k := n - p; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg_le : ((k + 1 : ℕ) : ℝ) * gFac k ≤ gFac (k + 1) := by
      rw [gFac_succ (by omega : 1 ≤ k), mul_right_comm]
      exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (gFac_nonneg k))
        (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]))
    have hpk : 16 ≤ (p : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 16 ≤ p * (k + 1) by
        nlinarith [show 3 ≤ p by omega, show 6 ≤ k + 1 by omega])
    have hB_g : sec33ConstB * gFac k ≤ (1 / 2 : ℝ) * (p : ℝ) * gFac (k + 1) :=
      (mul_le_mul_of_nonneg_right (sec33ConstB_lt_eight.le.trans
        (show (8 : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) * ((k + 1 : ℕ) : ℝ)) by linarith))
        (gFac_nonneg k)).trans ((mul_le_mul_of_nonneg_left hg_le
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ))).trans_eq' (by ring))
    have hcore : sec33ConstB * (gFac k / ((p - 1 + 1).factorial : ℝ)) ≤
        (1 / 2 : ℝ) * (gFac (k + 1) / ((p - 1).factorial : ℝ)) := by
      rw [Nat.factorial_succ (p - 1), show p - 1 + 1 = p by omega, Nat.cast_mul, mul_div_assoc']
      exact (div_le_div_of_nonneg_right hB_g (by positivity)).trans_eq
        (by field_simp [hp_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))])
    have hsplit : cmTerm n m (p + 1) =
        P_pre * sec33ConstB ^ p * (sec33ConstB * (gFac k / ((p - 1 + 1).factorial : ℝ))) := by
      rw [cmTerm_eq_gFac, show n - (p + 1) + 1 = k by omega,
        show p + 1 - 1 = p - 1 + 1 by omega, pow_succ]; dsimp [P_pre]; ring
    rw [hsplit]; exact (mul_le_mul_of_nonneg_left hcore
      (mul_nonneg (by positivity) (pow_nonneg sec33ConstB_pos.le p))).trans_eq
      (by rw [cmTerm_eq_gFac, show n - p + 1 = k + 1 by omega]; dsimp [P_pre]; ring)
  have hj_le : ∀ j ≤ m + 1, cmTerm n m (m + 2 + j) ≤ (1 / 2 : ℝ) ^ j * cmTerm n m (m + 2) := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      have h1 := (hstep (m + 2 + j) (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
      exact (show cmTerm n m (m + 2 + (j + 1)) = cmTerm n m ((m + 2 + j) + 1) by ring_nf).trans_le
        (h1.trans_eq (by rw [pow_succ]; ring))
  have hgeom : ∑ j ∈ Finset.range (m + 2), (1 / 2 : ℝ) ^ j ≤ 2 := by
    have h := mul_sum_choose_mul_pow_le_one 0 (m + 1) (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one] at h; linarith
  rw [sum_Icc_eq_sum_range (cmTerm n m), show 2 * m + 3 + 1 - (m + 2) = m + 2 by omega]
  exact ((Finset.sum_le_sum fun j hj ↦ hj_le j (by have := Finset.mem_range.mp hj; omega)).trans_eq
    (Finset.sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right hgeom (cmTerm_nonneg n m (m + 2)))
/-- Consecutive-$m$ geometric contraction for `cmTerm n m (m + 2)` when $m \le 10^{-17} n$. -/
theorem cmTerm_m_ratio_le {n m : ℕ} (hm : 1 ≤ m) (hmn : (m : ℝ) ≤ (10 : ℝ) ^ (-17 : ℤ) * (n : ℝ)) :
    cmTerm n (m + 1) (m + 3) ≤ (1 - 5 * (10 : ℝ) ^ (-14 : ℤ)) * cmTerm n m (m + 2) := by
  have hn_big : 1000 * m ≤ n := by
    exact_mod_cast (show (1000 * m : ℝ) ≤ (n : ℝ) by
      nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm,
        show (1000 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ 1 by norm_num])
  let k := n - m - 2; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < ((2 * n - 2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_rel : (Nat.choose n (m + 1) : ℝ) / (Nat.choose (2 * n) (2 * (m + 1)) : ℝ) =
      ((Nat.choose n m : ℝ) / (Nat.choose (2 * n) (2 * m) : ℝ)) *
        (((2 * m + 1 : ℕ) : ℝ) / ((2 * n - 2 * m - 1 : ℕ) : ℝ)) := by
    have hnat : n.choose (m + 1) * (2 * n).choose (2 * m) * (2 * n - 2 * m - 1) * (2 * (m + 1)) *
          (n - m) = n.choose m * (2 * n).choose (2 * (m + 1)) * (2 * m + 1) * (2 * (m + 1)) *
          (n - m) := by
      have hc1 := Nat.choose_succ_right_eq n m
      have hc2 := Nat.choose_succ_right_eq (2 * n) (2 * m)
      have hc3 := Nat.choose_succ_right_eq (2 * n) (2 * m + 1)
      rw [show 2 * n - 2 * m = 2 * (n - m) by omega] at hc2
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        show 2 * n - (2 * m + 1) = 2 * n - 2 * m - 1 by omega] at hc3
      calc n.choose (m + 1) * (2 * n).choose (2 * m) * (2 * n - 2 * m - 1) * (2 * (m + 1)) * (n - m)
          = (n.choose (m + 1) * (m + 1)) * ((2 * n).choose (2 * m) * (2 * (n - m))) *
              (2 * n - 2 * m - 1) := by ring
        _ = n.choose m * ((2 * n).choose (2 * m + 1) * (2 * n - 2 * m - 1)) *
              (2 * m + 1) * (n - m) := by rw [hc1, ← hc2]; ring
        _ = n.choose m * (2 * n).choose (2 * (m + 1)) * (2 * m + 1) * (2 * (m + 1)) *
              (n - m) := by rw [← hc3]; ring
    have hcanc := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * (m + 1))
      (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n - m) hnat)
    have hreal : (Nat.choose n (m + 1) : ℝ) * ((Nat.choose (2 * n) (2 * m) : ℝ) *
          ((2 * n - 2 * m - 1 : ℕ) : ℝ)) = (Nat.choose n m : ℝ) * ((2 * m + 1 : ℕ) : ℝ) *
          (Nat.choose (2 * n) (2 * (m + 1)) : ℝ) := by
      exact_mod_cast (by linarith : n.choose (m + 1) * ((2 * n).choose (2 * m) *
        (2 * n - 2 * m - 1)) = n.choose m * (2 * m + 1) * (2 * n).choose (2 * (m + 1)))
    rwa [div_mul_div_comm, div_eq_div_iff
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * (m + 1) ≤ 2 * n)).ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * m ≤ 2 * n)).ne')
        h2n_pos.ne')]
  have hpow_k : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (2 * k) ≤
      (Real.exp 2)⁻¹ * Real.exp (2 / ((k + 1 : ℕ) : ℝ)) := by
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    have h0 : 0 ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := hsub ▸ by positivity
    rw [hsub]; refine (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) (2 * k)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1; push_cast; field_simp [hk1_pos.ne']; ring
  let R_poly : ℝ := ((2 * m + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 /
    (((2 * n - 2 * m - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
  have hpoly_exp : R_poly ≤ Real.exp (8 * (m : ℝ) / (n : ℝ)) := by
    have hden : ((2 * m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ((2 * n - 2 * m - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      have hmul := Nat.mul_le_mul (by omega : 2 * m + 1 ≤ 2 * (m + 2))
        (by omega : 2 * (k + 1) ≤ 2 * n - 2 * m - 1)
      have hr : ((2 * m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
          ((2 * n - 2 * m - 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
      nlinarith [hk1_pos.le]
    have hstep1 : R_poly ≤ ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      dsimp [R_poly]; rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hden (sq_nonneg (n : ℝ))).trans_eq' (by ring)
    have hle1 : (n : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (4 * (m : ℝ) / (n : ℝ)) := by
      refine (show (n : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + 4 * (m : ℝ) / (n : ℝ) from ?_).trans
        (by linarith [Real.add_one_le_exp (4 * (m : ℝ) / (n : ℝ))])
      rw [div_le_iff₀ hk1_pos, show (1 : ℝ) + 4 * (m : ℝ) / (n : ℝ) =
          ((n : ℝ) + 4 * (m : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne'], div_mul_eq_mul_div,
        le_div_iff₀ hn_pos]
      nlinarith [show (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ) by
          exact_mod_cast (by omega : n ≤ (k + 1) + 2 * m),
        show 4 * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 4 * m ≤ n),
        show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
    exact hstep1.trans ((pow_le_pow_left₀ (by positivity) hle1 2).trans_eq
      (by rw [sq, ← Real.exp_add]; congr 1; ring))
  let E : ℝ := 2 / ((k + 1 : ℕ) : ℝ) + 8 * (m : ℝ) / (n : ℝ) + 80 * (2 * (m : ℝ) + 1) / (n : ℝ)
  have hE_tiny : E ≤ 3 * (10 : ℝ) ^ (-15 : ℤ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 2 / ((k + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hk1_pos hn_pos]
      have hnk : (n : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (k + 1))
      nlinarith
    have h2 : 80 * (2 * (m : ℝ) + 1) / (n : ℝ) ≤ 240 * (m : ℝ) / (n : ℝ) :=
      (div_le_div_iff_of_pos_right hn_pos).mpr (by linarith)
    have hE300 : E ≤ 300 * (m : ℝ) / (n : ℝ) := by
      have : 252 * (m : ℝ) / (n : ℝ) ≤ 300 * (m : ℝ) / (n : ℝ) := by gcongr; norm_num
      dsimp [E]; linarith [show 4 * (m : ℝ) / (n : ℝ) + 8 * (m : ℝ) / (n : ℝ) +
        240 * (m : ℝ) / (n : ℝ) = 252 * (m : ℝ) / (n : ℝ) by ring]
    exact hE300.trans ((div_le_iff₀ hn_pos).mpr (by
      nlinarith [show 300 * (10 : ℝ) ^ (-17 : ℤ) = 3 * (10 : ℝ) ^ (-15 : ℤ) by norm_num]))
  have hB_exp : (sec33ConstB / Real.exp 2) * Real.exp E ≤ 1 - 5 * (10 : ℝ) ^ (-14 : ℤ) := by
    have hexpE : Real.exp E ≤ 1 + 6 * (10 : ℝ) ^ (-15 : ℤ) := (exp_le_one_add_two_mul (z := E)
      (by dsimp [E]; positivity) (by norm_num at hE_tiny ⊢; linarith)).trans (by linarith)
    exact (mul_le_mul sec33ConstB_div_exp_two_le hexpE (Real.exp_pos E).le (by norm_num)).trans
      (by norm_num)
  have hexp_split : Real.exp (80 * ((m + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) =
      Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) * Real.exp (80 * (2 * (m : ℝ) + 1) / (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hcm_eq : cmTerm n (m + 1) (m + 3) =
      (sec33ConstB * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (2 * k)) *
        Real.exp (80 * (2 * (m : ℝ) + 1) / (n : ℝ)) * R_poly) * cmTerm n m (m + 2) := by
    dsimp [R_poly]; rw [cmTerm_def, cmTerm_def, hchoose_rel, hexp_split,
      show (n : ℝ) ^ (2 * n - 2 * m) = (n : ℝ) ^ (2 * n - 2 * (m + 1)) * (n : ℝ) ^ 2 by
        rw [show 2 * n - 2 * m = (2 * n - 2 * (m + 1)) + 2 by omega, pow_add],
      show n - (m + 2) + 1 = k + 1 by omega, show n - (m + 3) + 1 = k by omega,
      show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = (m + 1) + 1 by omega,
      Nat.factorial_succ k, Nat.factorial_succ (m + 1), show 2 * (k + 1) = 2 * k + 2 by ring,
      pow_add ((k + 1 : ℕ) : ℝ), div_pow,
      show sec33ConstB ^ (m + 3) = sec33ConstB ^ (m + 2) * sec33ConstB by rw [← pow_succ]]
    push_cast; field_simp [hn_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)),
      show (m : ℝ) + 1 + 1 ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity, h2n_pos.ne',
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * m ≤ 2 * n)).ne']; ring
  have hB0 : 0 ≤ sec33ConstB := sec33ConstB_pos.le
  have hR0 : 0 ≤ R_poly := by change 0 ≤ _ / _; positivity
  have hprod : sec33ConstB * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (2 * k)) *
        Real.exp (80 * (2 * (m : ℝ) + 1) / (n : ℝ)) * R_poly ≤
      (sec33ConstB / Real.exp 2) * Real.exp E :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_k hB0) (by positivity))
      hpoly_exp hR0 (by positivity)).trans_eq
      (by dsimp [E]; rw [Real.exp_add, Real.exp_add, div_eq_mul_inv]; ring)
  rw [hcm_eq]; exact mul_le_mul_of_nonneg_right (hprod.trans hB_exp) (cmTerm_nonneg n m (m + 2))
/-- Base-case bound $\mathrm{cmTerm}\ n\ 1\ 3 \le 512 / n$ for $n \ge 160$. -/
theorem cmTerm_one_three_le {n : ℕ} (hn : 160 ≤ n) : cmTerm n 1 3 ≤ 512 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn160 : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hch2 : (Nat.choose (2 * n) 2 : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    have hr : (Nat.choose (2 * n) 2 * 2 : ℝ) = ((2 * n * (2 * n - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by simpa using Nat.choose_succ_right_eq (2 * n) 1 :
        Nat.choose (2 * n) 2 * 2 = 2 * n * (2 * n - 1))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hr; push_cast at hr; linarith
  have hfac_split : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    exact_mod_cast (show n.factorial = n * (n - 1) * (n - 2).factorial by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2, mul_assoc])
  have hpow_le : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ (2 * (n - 2)) ≤
      (n : ℝ) ^ (2 * n - 2) := by
    refine (by gcongr <;> exact_mod_cast Nat.sub_le n _ : _ ≤
      (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (2 * (n - 2))).trans_eq ?_
    rw [show 2 * n - 2 = 2 + 2 * (n - 2) by omega, pow_add]; ring
  have hz : 80 * (1 : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
  have hexp_le : Real.exp (80 * (1 : ℝ) ^ 2 / (n : ℝ)) ≤ 2 :=
    (exp_le_one_add_two_mul (by positivity) hz).trans (by linarith)
  have hf3 : sec33ConstB ^ 3 * Real.exp (80 * (1 : ℝ) ^ 2 / (n : ℝ)) / 2 ≤ 512 := by
    have hB3 : sec33ConstB ^ 3 ≤ 512 :=
      (pow_le_pow_left₀ sec33ConstB_pos.le sec33ConstB_lt_eight.le 3).trans_eq (by norm_num)
    linarith [mul_le_mul hB3 hexp_le (by positivity) (by norm_num)]
  have hcm_eq : cmTerm n 1 3 = (1 / (2 * (n : ℝ) - 1)) *
      (((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ (2 * (n - 2))) / (n : ℝ) ^ (2 * n - 2)) *
      (sec33ConstB ^ 3 * Real.exp (80 * (1 : ℝ) ^ 2 / (n : ℝ)) / 2) := by
    rw [cmTerm_def, Nat.cast_one, Nat.choose_one_right n, show 2 * 1 = 2 by rfl, hch2, hfac_split,
      show n - 3 + 1 = n - 2 by omega, show Nat.factorial (3 - 1) = 2 by rfl]
    have hf_ne : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hn_pos.ne', h2n1_pos.ne', hf_ne]
  have hB0 := sec33ConstB_pos.le; rw [hcm_eq]
  exact (mul_le_mul (mul_le_mul (one_div_le_one_div_of_le hn_pos (by linarith))
    ((div_le_one (pow_pos hn_pos _)).mpr hpow_le) (by positivity) (by positivity))
    hf3 (by positivity) (by positivity)).trans_eq (by ring)
private lemma mZero_two_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ (mZero n 2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog_atTop) :
      Filter.Tendsto (fun n : ℕ ↦ 10002 / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hlog_atTop.eventually (Filter.eventually_ge_atTop 1),
      Filter.eventually_ge_atTop 3] with n hlog1 _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos; rw [Real.log_sqrt hlog_pos.le] at h1; linarith
  have hm_le : (mZero n 2 : ℝ) ≤
      5001 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [mZero_def]; have := Real.log_nonneg hlog1
    refine (Nat.floor_le (by positivity)).trans_eq ?_; push_cast; field_simp [hlog_pos.ne']; ring
  exact ((div_le_div_of_nonneg_right hm_le hn_pos.le).trans_eq
    (by field_simp [hn_pos.ne', hlog_pos.ne'] : _ = 5001 * (Real.log (Real.log (n : ℝ)) /
      Real.log (n : ℝ)))).trans ((by gcongr : _ ≤ 5001 * (2 * Real.sqrt (Real.log (n : ℝ)) /
      Real.log (n : ℝ))).trans_eq (by
      rw [← mul_div_assoc, div_eq_div_iff hlog_pos.ne' hsqrt_pos.ne']
      nlinarith [Real.mul_self_sqrt hlog_pos.le]))
/-- Weighted sum of $(4m + 4)^2 \sum_{p = m + 2}^{2m + 3} \mathrm{cmTerm}\ n\ m\ p$ over
$1 \le m \le m_0(n, 2)$ tends to $0$ as $n \to \infty$. -/
theorem sum_mul_cmTerm_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 (mZero n 2),
        (4 * (m : ℝ) + 4) ^ 2 * ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p)
      Filter.atTop (nhds 0) := by
  let γ : ℝ := 1 - 5 * (10 : ℝ) ^ (-14 : ℤ); let δ : ℝ := (10 : ℝ) ^ (-14 : ℤ)
  let ρ : ℝ := 1 - 2 * (10 : ℝ) ^ (-14 : ℤ); let C_poly : ℝ := 64 * (10 : ℝ) ^ (28 : ℤ)
  let C_tot : ℝ := 2 * 512 * C_poly / (2 * (10 : ℝ) ^ (-14 : ℤ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ C_tot / (n : ℝ)) Filter.atTop (nhds 0))
    (Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ cmTerm_nonneg n m p)) ?_
  filter_upwards [mZero_two_div_tendsto_zero.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < (10 : ℝ) ^ (-17 : ℤ))), Filter.eventually_ge_atTop 160] with n hm0_lt hn160
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_step : ∀ k, 1 + k ≤ mZero n 2 →
      cmTerm n (1 + k) (1 + k + 2) ≤ γ ^ k * (512 / (n : ℝ)) := fun k ↦ by
    induction k with
    | zero => intro _; simpa using cmTerm_one_three_le hn160
    | succ k ih =>
      intro hk; have hk_m0 : ((1 + k : ℕ) : ℝ) ≤ (10 : ℝ) ^ (-17 : ℤ) * (n : ℝ) := by
        linarith [show ((1 + k : ℕ) : ℝ) ≤ (mZero n 2 : ℝ) by exact_mod_cast (by omega),
          (div_lt_iff₀ hn_pos).mp hm0_lt]
      have h1 := (cmTerm_m_ratio_le (by omega) hk_m0).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
      exact (show cmTerm n (1 + (k + 1)) (1 + (k + 1) + 2) = cmTerm n ((1 + k) + 1) ((1 + k) + 3)
        by ring_nf).trans_le (h1.trans_eq (by dsimp [γ]; rw [pow_succ]; ring))
  have hpoly_ρ : ∀ k : ℕ, (4 * ((1 + k : ℕ) : ℝ) + 4) ^ 2 * γ ^ k ≤ C_poly * ρ ^ k := fun k ↦ by
    have hsq := Real.pow_div_factorial_le_exp (x := δ * ((k : ℝ) + 2)) (by dsimp [δ]; positivity) 2
    rw [show (2 : ℕ).factorial = 2 by rfl] at hsq
    have hexp2δ : Real.exp (2 * δ) ≤ 2 := (exp_le_one_add_two_mul (z := 2 * δ)
      (by dsimp [δ]; positivity) (by dsimp [δ]; norm_num)).trans (by dsimp [δ]; norm_num)
    have hpoly_le : (4 * ((1 + k : ℕ) : ℝ) + 4) ^ 2 ≤ C_poly * (Real.exp δ) ^ k := by
      rw [show (4 * ((1 + k : ℕ) : ℝ) + 4) ^ 2 = 32 / δ ^ 2 * ((δ * ((k : ℝ) + 2)) ^ 2 / 2) by
        push_cast; dsimp [δ]; norm_num; ring]
      refine (mul_le_mul_of_nonneg_left (by simpa using hsq) (by dsimp [δ]; positivity)).trans ?_
      rw [show Real.exp (δ * ((k : ℝ) + 2)) = Real.exp (2 * δ) * (Real.exp δ) ^ k by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hexp2δ
        (by dsimp [δ]; positivity)).trans_eq (by dsimp [δ, C_poly]; norm_num)) (by positivity)
    have hγe : γ * Real.exp δ ≤ ρ :=
      (mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul (z := δ) (by dsimp [δ]; positivity)
        (by dsimp [δ]; norm_num)) (by dsimp [γ]; norm_num)).trans (by dsimp [γ, δ, ρ]; norm_num)
    exact ((mul_le_mul_of_nonneg_right hpoly_le (pow_nonneg (by dsimp [γ]; norm_num) k)).trans_eq
      (by rw [mul_pow]; ring)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have := Real.exp_pos δ; dsimp [γ]; positivity) hγe k)
      (by dsimp [C_poly]; positivity))
  have hterm : ∀ k ∈ Finset.range (mZero n 2), (4 * ((1 + k : ℕ) : ℝ) + 4) ^ 2 *
        (∑ p ∈ Finset.Icc (1 + k + 2) (2 * (1 + k) + 3), cmTerm n (1 + k) p) ≤
      (2 * 512 * C_poly / (n : ℝ)) * ρ ^ k := fun k hk ↦ by
    have hk_le : 1 + k ≤ mZero n 2 := by have := Finset.mem_range.mp hk; omega
    have hn90 : 90 * (1 + k) ≤ n := by
      have hmr : ((1 + k : ℕ) : ℝ) ≤ (10 : ℝ) ^ (-17 : ℤ) * (n : ℝ) := by
        linarith [show ((1 + k : ℕ) : ℝ) ≤ (mZero n 2 : ℝ) by exact_mod_cast hk_le,
          (div_lt_iff₀ hn_pos).mp hm0_lt]
      exact_mod_cast (show (90 * (1 + k) : ℝ) ≤ (n : ℝ) by
        push_cast at hmr ⊢; nlinarith [show (90 : ℝ) * (10 : ℝ) ^ (-17 : ℤ) ≤ 1 by norm_num])
    exact ((mul_le_mul_of_nonneg_left ((sum_cmTerm_p_le (by omega) hn90).trans
      (mul_le_mul_of_nonneg_left (hm_step k hk_le) (by norm_num))) (by positivity)).trans_eq
      (by ring : _ = (2 * 512 / (n : ℝ)) * ((4 * ((1 + k : ℕ) : ℝ) + 4) ^ 2 * γ ^ k))).trans
      ((mul_le_mul_of_nonneg_left (hpoly_ρ k) (by positivity)).trans_eq (by ring))
  have hsum_ρ : ∑ k ∈ Finset.range (mZero n 2), ρ ^ k ≤ 1 / (2 * (10 : ℝ) ^ (-14 : ℤ)) := by
    have hnb := mul_sum_choose_mul_pow_le_one 0 (mZero n 2) (x := ρ)
      (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num)
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one] at hnb
    rw [show 1 - ρ = 2 * (10 : ℝ) ^ (-14 : ℤ) by dsimp [ρ]; ring] at hnb
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ ↦ pow_nonneg (by dsimp [ρ]; norm_num) _)).trans
      ((le_div_iff₀' (by positivity)).mpr hnb)
  rw [sum_Icc_eq_sum_range
    (fun m ↦ (4 * (m : ℝ) + 4) ^ 2 * ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p),
    Nat.add_sub_cancel]
  exact ((show _ ≤ (2 * 512 * C_poly / (n : ℝ)) * ∑ k ∈ Finset.range (mZero n 2), ρ ^ k by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm).trans
    (mul_le_mul_of_nonneg_left hsum_ρ (by dsimp [C_poly]; positivity))).trans_eq
    (by dsimp [C_tot]; ring)

end Papers.arxiv_2210_01327
