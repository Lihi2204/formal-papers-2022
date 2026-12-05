module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Penson, K. Górska, A. Horzela, G. H.
   E. Duchamp, "Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact
   solution", arXiv:2209.06574, https://arxiv.org/abs/2209.06574, DOI:
   https://doi.org/10.54550/ECA2023V3S2R15. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06574.MomentSolution
public import PaperLib.Analysis.SpecialFunctions.MeijerG.Slater
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution

/-!
# Explicit ${}_3 F_2$ and ${}_4 F_3$ Hypergeometric Forms of $\tilde{W}_M(x)$ ($0 \le M \le 3$)

Explicit generalized hypergeometric representations of the normalized weight functions
$\tilde{W}_M(x) = W_M(x) / A(M, 0)$ for $M = 0, 1, 2, 3$ on $x \in (0, R)$
(Section 3 of Penson, Górska, Horzela, and Duchamp, `arXiv:2209.06574`,
*Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15,
Eqs. `\label{24/06-1}`--`\label{24/06-4}`):

1. **`M = 0`** (`tutteNormWeightHG0`, Eqs. `\label{24/06-1}`): three-term
   combination of ${}_3 F_2(\cdot; x/R)$ functions with fractional powers $x^{-1/2}, x^{-1/4},
   x^{1/4}$.
2. **`M = 1`** (`tutteNormWeightHG1`, Eq. `\label{24/06-2}`): three-term combination of
   ${}_3 F_2(\cdot; x/R)$ functions with fractional powers $x^{1/4}, x^{1/2}, x^{3/4}$.
3. **`M = 2`** (`tutteNormWeightHG2`, Eq. `\label{24/06-3}`): three-term combination of
   ${}_4 F_3(\cdot; x/R)$ functions with fractional powers $x^{1/2}, x^{3/4}, x^{5/4}$.
4. **`M = 3`** (`tutteNormWeightHG3`, Eq. `\label{24/06-4}`): three-term combination of
   ${}_4 F_3(\cdot; x/R)$ functions with fractional powers $x^{5/4}, x^{3/2}, x^{7/4}$.

We prove:
- Absolute convergence (`Summable`) of all twelve generalized hypergeometric series on $(0, R)$
  (`summable_tutteNormWeightHG0`--`summable_tutteNormWeightHG3`).
- Exact Mellin--Barnes residue term-by-term correspondence for $M = 0$
  (`meijerG_tutte_residue_eq_hg0_branch0`--`2`).
- Complete Slater contour-shift expansion `tutteNormWeight_eq_slater_sum` for all $M \in \mathbb{N}$
  on $(0, R)$ via `Real.meijerG_four_zero_eq_sum_generalized`, and exact pointwise identities
  `tutteNormWeight_zero_eq_hg0`--`tutteNormWeight_three_eq_hg3` matching
  Eqs. `\label{24/06-1}`--`\label{24/06-4}` (including parameter-pair cancellation reducing
  ${}_4 F_3$ to ${}_3 F_2$ and pole-zero vanishing of the integer lower-parameter branch).
- Right-hand blow-up $\lim_{x \to 0^+} \tilde{W}_0(x) = \lim_{x \to 0^+} W_0(x) = +\infty$
  (`tendsto_tutteNormWeight_zero_nhdsRight_zero`, `tendsto_tutteWeight_zero_nhdsRight_zero`,
  Abstract line 70 and Fig. 1 caption line 282), everywhere nonnegativity
  `tutteNormWeight_zero_nonneg`, `tutteNormWeight_one_nonneg`, and probability measure instances
  `isProbabilityMeasure_tutteNormWeight_zero`, `isProbabilityMeasure_tutteNormWeight_one`.

## Main declarations

* `Papers.arxiv_2209_06574.tutteNormWeightHG0`,
  `Papers.arxiv_2209_06574.tutteNormWeightHG1`,
  `Papers.arxiv_2209_06574.tutteNormWeightHG2`,
  `Papers.arxiv_2209_06574.tutteNormWeightHG3`.
* `Papers.arxiv_2209_06574.summable_tutteNormWeightHG0`,
  `Papers.arxiv_2209_06574.summable_tutteNormWeightHG1`,
  `Papers.arxiv_2209_06574.summable_tutteNormWeightHG2`,
  `Papers.arxiv_2209_06574.summable_tutteNormWeightHG3`.
* `Papers.arxiv_2209_06574.meijerG_tutte_residue_eq_hg0_branch0`,
  `Papers.arxiv_2209_06574.meijerG_tutte_residue_eq_hg0_branch1`,
  `Papers.arxiv_2209_06574.meijerG_tutte_residue_eq_hg0_branch2`.
* `Papers.arxiv_2209_06574.tutteNormWeight_eq_slater_sum`,
  `Papers.arxiv_2209_06574.tutteNormWeight_zero_eq_hg0`,
  `Papers.arxiv_2209_06574.tutteNormWeight_one_eq_hg1`,
  `Papers.arxiv_2209_06574.tutteNormWeight_two_eq_hg2`,
  `Papers.arxiv_2209_06574.tutteNormWeight_three_eq_hg3`.
* `Papers.arxiv_2209_06574.tendsto_tutteNormWeight_zero_nhdsRight_zero`,
  `Papers.arxiv_2209_06574.tendsto_tutteWeight_zero_nhdsRight_zero`,
  `Papers.arxiv_2209_06574.tutteNormWeight_zero_nonneg`,
  `Papers.arxiv_2209_06574.tutteNormWeight_one_nonneg`,
  `Papers.arxiv_2209_06574.isProbabilityMeasure_tutteNormWeight_zero`,
  `Papers.arxiv_2209_06574.isProbabilityMeasure_tutteNormWeight_one`.

## Source correspondence

* `Tutte-arXiv-cor.tex`:
  - Section 3 (line 250): `tutteNormWeight_eq_slater_sum`.
  - Eqs. `\label{24/06-1}` and `\label{24/06-1a}`: `tutteNormWeightHG0`,
    `summable_tutteNormWeightHG0`, `meijerG_tutte_residue_eq_hg0_branch0`..`2`,
    `tutteNormWeight_zero_eq_hg0`.
  - Eq. `\label{24/06-2}`: `tutteNormWeightHG1`, `summable_tutteNormWeightHG1`,
    `tutteNormWeight_one_eq_hg1`.
  - Eq. `\label{24/06-3}`: `tutteNormWeightHG2`, `summable_tutteNormWeightHG2`,
    `tutteNormWeight_two_eq_hg2`.
  - Eq. `\label{24/06-4}`: `tutteNormWeightHG3`, `summable_tutteNormWeightHG3`,
    `tutteNormWeight_three_eq_hg3`.
  - Abstract (line 70) and Fig. 1 caption (line 282):
    `tendsto_tutteNormWeight_zero_nhdsRight_zero`, `tendsto_tutteWeight_zero_nhdsRight_zero`,
    `tutteNormWeight_zero_nonneg`, `tutteNormWeight_one_nonneg`,
    `isProbabilityMeasure_tutteNormWeight_zero`, `isProbabilityMeasure_tutteNormWeight_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_06574

open Complex Filter Finset Real Set
open scoped Topology Nat

/-! ### 1. Explicit ${}_3 F_2$ and ${}_4 F_3$ Representations for $M = 0, 1, 2, 3$ -/

/-- Explicit three-term ${}_3 F_2$ representation of $\tilde{W}_0(x)$ on $x \in (0, R)$
(Eqs. `\label{24/06-1}` and `\label{24/06-1a}`). -/
noncomputable def tutteNormWeightHG0 (x : ℝ) : ℝ :=
  (2 / (Real.pi * Real.sqrt x)) *
    Hypergeometric.generalized ![-1 / 2, -1 / 6, 1 / 6] ![1 / 4, 3 / 4] (x / tutteRadius) -
  (Real.sqrt 2 / (Real.pi * x ^ ((1 : ℝ) / 4))) *
    Hypergeometric.generalized ![-1 / 4, 1 / 12, 5 / 12] ![1 / 2, 5 / 4] (x / tutteRadius) +
  (Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi)) *
    Hypergeometric.generalized ![1 / 4, 7 / 12, 11 / 12] ![3 / 2, 7 / 4] (x / tutteRadius)

/-- Explicit three-term ${}_3 F_2$ representation of $\tilde{W}_1(x)$ on $x \in (0, R)$
(Eq. `\label{24/06-2}`). -/
noncomputable def tutteNormWeightHG1 (x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / Real.pi) * x ^ ((1 : ℝ) / 4) *
    Hypergeometric.generalized ![-5 / 12, -1 / 12, 1 / 4] ![1 / 2, 3 / 4] (x / tutteRadius) -
  (5 * Real.sqrt x / (2 * Real.pi)) *
    Hypergeometric.generalized ![-1 / 6, 1 / 6, 1 / 2] ![3 / 4, 5 / 4] (x / tutteRadius) +
  (5 * Real.sqrt 2 / (16 * Real.pi)) * x ^ ((3 : ℝ) / 4) *
    Hypergeometric.generalized ![1 / 12, 5 / 12, 3 / 4] ![5 / 4, 3 / 2] (x / tutteRadius)

/-- Explicit three-term ${}_4 F_3$ representation of $\tilde{W}_2(x)$ on $x \in (0, R)$
(Eq. `\label{24/06-3}`). -/
noncomputable def tutteNormWeightHG2 (x : ℝ) : ℝ :=
  -(14 * Real.sqrt x / (5 * Real.pi)) *
    Hypergeometric.generalized ![-5 / 6, -1 / 2, -1 / 6, 3 / 2] ![1 / 4, 1 / 2, 3 / 4]
      (x / tutteRadius) +
  (3 * Real.sqrt 2 / Real.pi) * x ^ ((3 : ℝ) / 4) *
    Hypergeometric.generalized ![-7 / 12, -1 / 4, 1 / 12, 7 / 4] ![1 / 2, 3 / 4, 5 / 4]
      (x / tutteRadius) -
  (35 * Real.sqrt 2 / (32 * Real.pi)) * x ^ ((5 : ℝ) / 4) *
    Hypergeometric.generalized ![-1 / 12, 1 / 4, 7 / 12, 9 / 4] ![5 / 4, 3 / 2, 7 / 4]
      (x / tutteRadius)

/-- Explicit three-term ${}_4 F_3$ representation of $\tilde{W}_3(x)$ on $x \in (0, R)$
(Eq. `\label{24/06-4}`). -/
noncomputable def tutteNormWeightHG3 (x : ℝ) : ℝ :=
  -(4 * Real.sqrt 2 / Real.pi) * x ^ ((5 : ℝ) / 4) *
    Hypergeometric.generalized ![-3 / 4, -5 / 12, -1 / 12, 9 / 4] ![1 / 2, 3 / 4, 5 / 4]
      (x / tutteRadius) +
  (9 / Real.pi) * x ^ ((3 : ℝ) / 2) *
    Hypergeometric.generalized ![-1 / 2, -1 / 6, 1 / 6, 5 / 2] ![3 / 4, 5 / 4, 3 / 2]
      (x / tutteRadius) -
  (21 * Real.sqrt 2 / (8 * Real.pi)) * x ^ ((7 : ℝ) / 4) *
    Hypergeometric.generalized ![-1 / 4, 1 / 12, 5 / 12, 11 / 4] ![5 / 4, 3 / 2, 7 / 4]
      (x / tutteRadius)

/-! ### 2. Convergence on `(0, R)` of All Twelve Hypergeometric Series -/

private lemma nonResonantLower_of_pos {q : ℕ} (b : Fin q → ℝ) (hb : ∀ j : Fin q, 0 < b j) :
    Hypergeometric.NonResonantLower (fun j ↦ (b j : ℂ)) := by
  intro j m h
  have hpos : 0 < b j + (m : ℝ) := by linarith [hb j, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private lemma generalizedCoeff_ofReal_re_eq {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (u : ℝ) (k : ℕ) :
    (Hypergeometric.generalizedCoeff (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))
      (u : ℂ) k).re = Hypergeometric.generalizedCoeff a b u k := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
  have heval_cast : ∀ (x : ℝ),
      (ascPochhammer ℂ k).eval ((x : ℝ) : ℂ) = (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) := by
    intro x
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [ascPochhammer_succ_eval, ih, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast]
  have hup :
      (∏ i : Fin p, (ascPochhammer ℂ k).eval ((a i : ℂ))) =
        (((∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ heval_cast (a i)
  have hlo :
      (∏ j : Fin q, (ascPochhammer ℂ k).eval ((b j : ℂ))) =
        (((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun j _ ↦ heval_cast (b j)
  rw [hup, hlo, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma summable_real_generalized_of_pos_lower {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) (b : Fin q → ℝ) (hb : ∀ j : Fin q, 0 < b j)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b u k) := by
  have huC : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu0]; exact hu1
  have hsumC := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one hpq
    (fun i ↦ (a i : ℂ)) (nonResonantLower_of_pos b hb) huC
  exact (Complex.reCLM.summable hsumC).congr fun k ↦ generalizedCoeff_ofReal_re_eq a b u k

private lemma summable_three_branches {p q : ℕ} (hpq : p ≤ q + 1)
    (a₁ a₂ a₃ : Fin p → ℝ) (b₁ b₂ b₃ : Fin q → ℝ)
    (hb₁ : ∀ j : Fin q, 0 < b₁ j) (hb₂ : ∀ j : Fin q, 0 < b₂ j) (hb₃ : ∀ j : Fin q, 0 < b₃ j)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a₁ b₁ (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a₂ b₂ (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a₃ b₃ (x / tutteRadius) k) := by
  have hu0 : 0 ≤ x / tutteRadius := (div_pos hx.1 tutteRadius_pos).le
  have hu1 : x / tutteRadius < 1 := (div_lt_one tutteRadius_pos).mpr hx.2
  exact ⟨summable_real_generalized_of_pos_lower hpq a₁ b₁ hb₁ hu0 hu1,
    summable_real_generalized_of_pos_lower hpq a₂ b₂ hb₂ hu0 hu1,
    summable_real_generalized_of_pos_lower hpq a₃ b₃ hb₃ hu0 hu1⟩

/-- Convergence on `(0, R)` of all three ${}_3 F_2$ series in `tutteNormWeightHG0`
(Eq. `\label{24/06-1}`). -/
theorem summable_tutteNormWeightHG0 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-1 / 2, -1 / 6, 1 / 6] ![1 / 4, 3 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-1 / 4, 1 / 12, 5 / 12] ![1 / 2, 5 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![1 / 4, 7 / 12, 11 / 12] ![3 / 2, 7 / 4]
        (x / tutteRadius) k) :=
  summable_three_branches (by omega) _ _ _ _ _ _
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) hx

/-- Convergence on `(0, R)` of all three ${}_3 F_2$ series in `tutteNormWeightHG1`
(Eq. `\label{24/06-2}`). -/
theorem summable_tutteNormWeightHG1 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-5 / 12, -1 / 12, 1 / 4] ![1 / 2, 3 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-1 / 6, 1 / 6, 1 / 2] ![3 / 4, 5 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![1 / 12, 5 / 12, 3 / 4] ![5 / 4, 3 / 2]
        (x / tutteRadius) k) :=
  summable_three_branches (by omega) _ _ _ _ _ _
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) hx

/-- Convergence on `(0, R)` of all three ${}_4 F_3$ series in `tutteNormWeightHG2`
(Eq. `\label{24/06-3}`). -/
theorem summable_tutteNormWeightHG2 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-5 / 6, -1 / 2, -1 / 6, 3 / 2] ![1 / 4, 1 / 2, 3 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-7 / 12, -1 / 4, 1 / 12, 7 / 4] ![1 / 2, 3 / 4, 5 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-1 / 12, 1 / 4, 7 / 12, 9 / 4] ![5 / 4, 3 / 2, 7 / 4]
        (x / tutteRadius) k) :=
  summable_three_branches (by omega) _ _ _ _ _ _
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) hx

/-- Convergence on `(0, R)` of all three ${}_4 F_3$ series in `tutteNormWeightHG3`
(Eq. `\label{24/06-4}`). -/
theorem summable_tutteNormWeightHG3 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-3 / 4, -5 / 12, -1 / 12, 9 / 4] ![1 / 2, 3 / 4, 5 / 4]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-1 / 2, -1 / 6, 1 / 6, 5 / 2] ![3 / 4, 5 / 4, 3 / 2]
        (x / tutteRadius) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![-1 / 4, 1 / 12, 5 / 12, 11 / 4] ![5 / 4, 3 / 2, 7 / 4]
        (x / tutteRadius) k) :=
  summable_three_branches (by omega) _ _ _ _ _ _
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) hx

/-! ### 3. Gamma Reflection Helpers and Mellin--Barnes Residue Correspondences -/

private lemma real_Gamma_sub_nat_eq_neg_one_pow_div_ascPochhammer {w : ℝ} (k : ℕ)
    (hw : ∀ m ≤ k, w - (m : ℝ) ≠ 0) (hw1 : ∀ m < k, (1 - w) + (m : ℝ) ≠ 0) :
    Real.Gamma (w - (k : ℝ)) =
      ((-1 : ℝ) ^ k * Real.Gamma w) / (ascPochhammer ℝ k).eval (1 - w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w - ((k + 1 : ℕ) : ℝ) ≠ 0 := hw (k + 1) (le_refl _)
    have hstep : w - (k : ℝ) = (w - ((k + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
    have h1wk : (1 - w) + (k : ℝ) ≠ 0 := hw1 k (Nat.lt_succ_self k)
    have hneg : w - ((k + 1 : ℕ) : ℝ) = -((1 - w) + (k : ℝ)) := by push_cast; ring
    have ih' := ih (fun m hm ↦ hw m (Nat.le_succ_of_le hm))
      (fun m hm ↦ hw1 m (Nat.lt_succ_of_lt hm))
    rw [hstep, Real.Gamma_add_one hwk] at ih'
    rw [ascPochhammer_succ_eval, pow_succ]
    calc Real.Gamma (w - ((k + 1 : ℕ) : ℝ))
        = (w - ((k + 1 : ℕ) : ℝ))⁻¹ *
            ((w - ((k + 1 : ℕ) : ℝ)) * Real.Gamma (w - ((k + 1 : ℕ) : ℝ))) := by
          field_simp [hwk]
      _ = (-((1 - w) + (k : ℝ)))⁻¹ *
            (((-1 : ℝ) ^ k * Real.Gamma w) / (ascPochhammer ℝ k).eval (1 - w)) := by
          rw [ih', hneg]
      _ = ((-1 : ℝ) ^ k * -1 * Real.Gamma w) /
            ((ascPochhammer ℝ k).eval (1 - w) * (1 - w + (k : ℝ))) := by
          field_simp [h1wk]

private lemma inv_real_Gamma_sub_nat_eq_neg_one_pow_mul_ascPochhammer {α : ℝ} (k : ℕ)
    (hα : ∀ m ≤ k, α - (m : ℝ) ≠ 0) :
    (Real.Gamma (α - (k : ℝ)))⁻¹ =
      ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - α)) / Real.Gamma α := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hαk : α - ((k + 1 : ℕ) : ℝ) ≠ 0 := hα (k + 1) (le_refl _)
    have hstep : α - (k : ℝ) = (α - ((k + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
    have hneg : α - ((k + 1 : ℕ) : ℝ) = -((1 - α) + (k : ℝ)) := by push_cast; ring
    have ih' := ih (fun m hm ↦ hα m (Nat.le_succ_of_le hm))
    rw [hstep, Real.Gamma_add_one hαk, mul_inv] at ih'
    rw [ascPochhammer_succ_eval, pow_succ]
    calc (Real.Gamma (α - ((k + 1 : ℕ) : ℝ)))⁻¹
        = (α - ((k + 1 : ℕ) : ℝ)) *
            ((α - ((k + 1 : ℕ) : ℝ))⁻¹ * (Real.Gamma (α - ((k + 1 : ℕ) : ℝ)))⁻¹) := by
          field_simp [hαk]
      _ = -((1 - α) + (k : ℝ)) *
            (((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - α)) / Real.Gamma α) := by
          rw [ih', hneg]
      _ = ((-1 : ℝ) ^ k * -1 * ((ascPochhammer ℝ k).eval (1 - α) * (1 - α + (k : ℝ)))) /
            Real.Gamma α := by ring

private lemma six_neg_one_pow_eq_one (k : ℕ) :
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k *
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
    _ = 1 := by rw [h2]; ring

private lemma gamma_quarter_mul_three_quarters :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
  have href := congrArg Complex.re (Complex.Gamma_mul_Gamma_one_sub (1 / 4 : ℂ))
  have h34 : (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
  have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
  have harg : (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h34, h14, harg, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← Complex.ofReal_sin, Real.sin_pi_div_four, ← Complex.ofReal_div,
    Complex.ofReal_re] at href
  rw [href]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsqrt2]
  rw [Real.sq_sqrt (by norm_num)]

private lemma gamma_seven_twelfths_mul_eleven_twelfths :
    Real.Gamma (7 / 12) * Real.Gamma (11 / 12) =
      2 * Real.pi * (3 : ℝ) ^ (-(1 : ℝ) / 4) * Real.Gamma (3 / 4) / Real.Gamma (1 / 4) := by
  have htrip := real_Gamma_three_mul (1 / 4)
  rw [show 3 * (1 / 4 : ℝ) = 3 / 4 by norm_num,
    show (3 : ℝ) / 4 - 1 / 2 = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) + 1 / 3 = 7 / 12 by norm_num,
    show (1 / 4 : ℝ) + 2 / 3 = 11 / 12 by norm_num] at htrip
  have h2pi_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h3_ne : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [htrip]
  field_simp [h2pi_ne, h3_ne, hG14]
  rw [← Real.rpow_add (by norm_num)]
  norm_num

private lemma gamma_one_twelfth_mul_five_twelfths :
    Real.Gamma (1 / 12) * Real.Gamma (5 / 12) =
      2 * Real.pi * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
  have htrip := real_Gamma_three_mul (1 / 12)
  rw [show 3 * (1 / 12 : ℝ) = 1 / 4 by norm_num,
    show (1 : ℝ) / 4 - 1 / 2 = -(1 / 4 : ℝ) by norm_num,
    show (1 / 12 : ℝ) + 1 / 3 = 5 / 12 by norm_num,
    show (1 / 12 : ℝ) + 2 / 3 = 3 / 4 by norm_num] at htrip
  have h2pi_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h3_ne : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [htrip]
  field_simp [h2pi_ne, h3_ne, hG34]
  rw [← Real.rpow_add (by norm_num)]
  norm_num

private lemma gamma_sub_one_eq {s : ℝ} (hs : s ≠ 0) :
    Real.Gamma s = s⁻¹ * Real.Gamma (s + 1) := by
  rw [Real.Gamma_add_one hs]; field_simp [hs]

private lemma two_rpow_int_add_half (n : ℤ) :
    (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = (2 : ℝ) ^ n * Real.sqrt 2 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_intCast, Real.sqrt_eq_rpow]

private lemma two_rpow_nine_halves : (2 : ℝ) ^ (9 / 2 : ℝ) = 16 * Real.sqrt 2 := by
  rw [show (9 / 2 : ℝ) = ((4 : ℤ) : ℝ) + 1 / 2 by norm_num, two_rpow_int_add_half]; norm_num

private lemma two_rpow_five_halves : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
  rw [show (5 / 2 : ℝ) = ((2 : ℤ) : ℝ) + 1 / 2 by norm_num, two_rpow_int_add_half]; norm_num

private lemma two_rpow_one_half : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by
  rw [show (1 / 2 : ℝ) = ((0 : ℤ) : ℝ) + 1 / 2 by norm_num, two_rpow_int_add_half]; norm_num

private lemma two_rpow_neg_three_halves :
    (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 4 * Real.sqrt 2 := by
  rw [show -(3 / 2 : ℝ) = ((-2 : ℤ) : ℝ) + 1 / 2 by norm_num, two_rpow_int_add_half]; norm_num

private lemma gamma_three_halves : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

private lemma gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]; ring

private lemma gamma_seven_halves : Real.Gamma (7 / 2) = 15 / 8 * Real.sqrt Real.pi := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_halves]; ring

private lemma gamma_five_quarters : Real.Gamma (5 / 4) = 1 / 4 * Real.Gamma (1 / 4) := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seven_quarters : Real.Gamma (7 / 4) = 3 / 4 * Real.Gamma (3 / 4) := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_nine_quarters : Real.Gamma (9 / 4) = 5 / 16 * Real.Gamma (1 / 4) := by
  rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_quarters]; ring

private lemma gamma_eleven_quarters : Real.Gamma (11 / 4) = 21 / 16 * Real.Gamma (3 / 4) := by
  rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_seven_quarters]; ring

private lemma gamma_thirteen_quarters : Real.Gamma (13 / 4) = 45 / 64 * Real.Gamma (1 / 4) := by
  rw [show (13 / 4 : ℝ) = 9 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_nine_quarters]; ring

private lemma gamma_neg_one_quarter : Real.Gamma (-(1 / 4)) = -4 * Real.Gamma (3 / 4) := by
  rw [gamma_sub_one_eq (by norm_num), show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num]; norm_num

private lemma gamma_neg_one_half : Real.Gamma (-(1 / 2)) = -2 * Real.sqrt Real.pi := by
  rw [gamma_sub_one_eq (by norm_num), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq]; norm_num

private lemma gamma_neg_three_quarters :
    Real.Gamma (-(3 / 4)) = -(4 / 3) * Real.Gamma (1 / 4) := by
  rw [gamma_sub_one_eq (by norm_num), show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]; norm_num

private lemma gamma_neg_five_quarters :
    Real.Gamma (-(5 / 4)) = 16 / 5 * Real.Gamma (3 / 4) := by
  rw [gamma_sub_one_eq (by norm_num), show -(5 / 4 : ℝ) + 1 = -(1 / 4) by norm_num,
    gamma_neg_one_quarter]; ring

private lemma gamma_neg_three_halves : Real.Gamma (-(3 / 2)) = 4 / 3 * Real.sqrt Real.pi := by
  rw [gamma_sub_one_eq (by norm_num), show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
    gamma_neg_one_half]; ring

private lemma gamma_neg_seven_quarters :
    Real.Gamma (-(7 / 4)) = 16 / 21 * Real.Gamma (1 / 4) := by
  rw [gamma_sub_one_eq (by norm_num), show -(7 / 4 : ℝ) + 1 = -(3 / 4) by norm_num,
    gamma_neg_three_quarters]; ring

private lemma gamma_three_quarters_eq :
    Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (1 / 4) := by
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [← gamma_quarter_mul_three_quarters, mul_div_cancel_left₀ _ hG14]

private lemma rat_sub_nat_ne_zero {a b : ℕ} (ha0 : 0 < a) (ha : ¬ a ∣ b) (m : ℕ) :
    (b : ℝ) / (a : ℝ) - (m : ℝ) ≠ 0 := by
  intro h
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0.ne'
  have h1 : (b : ℝ) = (a : ℝ) * (m : ℝ) := by
    have hm : (b : ℝ) / (a : ℝ) = (m : ℝ) := sub_eq_zero.mp h
    calc (b : ℝ) = (b : ℝ) / (a : ℝ) * (a : ℝ) := (div_mul_cancel₀ _ ha').symm
      _ = (a : ℝ) * (m : ℝ) := by rw [hm, mul_comm]
  exact ha ⟨m, by exact_mod_cast h1⟩

private lemma hg0_residue_reduce {w₁ w₂ α₁ α₂ α₃ u : ℝ} (k : ℕ)
    (hw₁ : ∀ m ≤ k, w₁ - (m : ℝ) ≠ 0) (hw₁' : ∀ m < k, (1 - w₁) + (m : ℝ) ≠ 0)
    (hw₂ : ∀ m ≤ k, w₂ - (m : ℝ) ≠ 0) (hw₂' : ∀ m < k, (1 - w₂) + (m : ℝ) ≠ 0)
    (hα₁ : ∀ m ≤ k, α₁ - (m : ℝ) ≠ 0) (hα₂ : ∀ m ≤ k, α₂ - (m : ℝ) ≠ 0)
    (hα₃ : ∀ m ≤ k, α₃ - (m : ℝ) ≠ 0)
    (hGα₁ : Real.Gamma α₁ ≠ 0) (hGα₂ : Real.Gamma α₂ ≠ 0) (hGα₃ : Real.Gamma α₃ ≠ 0)
    (hp₁ : (ascPochhammer ℝ k).eval (1 - w₁) ≠ 0)
    (hp₂ : (ascPochhammer ℝ k).eval (1 - w₂) ≠ 0) :
    (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
      ((Real.Gamma (w₁ - (k : ℝ)) * Real.Gamma (w₂ - (k : ℝ))) /
        (Real.Gamma (α₁ - (k : ℝ)) * Real.Gamma (α₂ - (k : ℝ)) *
          Real.Gamma (α₃ - (k : ℝ)))) * u ^ k) =
    (Real.Gamma w₁ * Real.Gamma w₂ / (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃)) *
      (((ascPochhammer ℝ k).eval (1 - α₃) * (ascPochhammer ℝ k).eval (1 - α₂) *
          (ascPochhammer ℝ k).eval (1 - α₁) * u ^ k) /
        ((k.factorial : ℝ) *
          ((ascPochhammer ℝ k).eval (1 - w₂) * (ascPochhammer ℝ k).eval (1 - w₁)))) := by
  have hg1 := real_Gamma_sub_nat_eq_neg_one_pow_div_ascPochhammer (w := w₁) k hw₁ hw₁'
  have hg2 := real_Gamma_sub_nat_eq_neg_one_pow_div_ascPochhammer (w := w₂) k hw₂ hw₂'
  have hi1 := inv_real_Gamma_sub_nat_eq_neg_one_pow_mul_ascPochhammer (α := α₁) k hα₁
  have hi2 := inv_real_Gamma_sub_nat_eq_neg_one_pow_mul_ascPochhammer (α := α₂) k hα₂
  have hi3 := inv_real_Gamma_sub_nat_eq_neg_one_pow_mul_ascPochhammer (α := α₃) k hα₃
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsign6 := six_neg_one_pow_eq_one k
  rw [div_eq_mul_inv (Real.Gamma (w₁ - (k : ℝ)) * Real.Gamma (w₂ - (k : ℝ))), mul_inv, mul_inv,
    hg1, hg2, hi1, hi2, hi3]
  calc ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (((-1 : ℝ) ^ k * Real.Gamma w₁) / (ascPochhammer ℝ k).eval (1 - w₁) *
          (((-1 : ℝ) ^ k * Real.Gamma w₂) / (ascPochhammer ℝ k).eval (1 - w₂)) *
          (((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - α₁)) / Real.Gamma α₁ *
            (((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - α₂)) / Real.Gamma α₂) *
            (((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - α₃)) / Real.Gamma α₃))) * u ^ k
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (-1 : ℝ) ^ k *
          (-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
        (Real.Gamma w₁ * Real.Gamma w₂ / (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃)) *
        (((ascPochhammer ℝ k).eval (1 - α₃) * (ascPochhammer ℝ k).eval (1 - α₂) *
            (ascPochhammer ℝ k).eval (1 - α₁) * u ^ k) /
          ((k.factorial : ℝ) *
            ((ascPochhammer ℝ k).eval (1 - w₂) * (ascPochhammer ℝ k).eval (1 - w₁)))) := by
        field_simp [hGα₁, hGα₂, hGα₃, hfac_ne, hp₁, hp₂]
    _ = _ := by rw [hsign6, one_mul]

private lemma weightConst_zero_div_brownTutte :
    weightConst 0 / (brownTutte 0 0 : ℝ) =
      ((3 : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt 2) / (32 * Real.sqrt Real.pi) := by
  have hb0 : (brownTutte 0 0 : ℝ) = 1 := by
    rw [brownTutte_def]; norm_num [tuttePrefactor_def, Nat.factorial]
  rw [weightConst_def, hb0]
  have h3 : (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * ((0 : ℕ) : ℝ)) = (3 : ℝ) ^ ((1 : ℝ) / 2) := by
    congr 1; ring
  have h2 : (2 : ℝ) ^ (4 * ((0 : ℕ) : ℝ) + (1 : ℝ) / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; congr 1; simp
  have hP : (tuttePrefactor 0 : ℝ) = 6 := by simp [tuttePrefactor_def, Nat.factorial]
  rw [h3, h2, hP]; norm_num; ring

private lemma tutteRadius_rpow_quarter :
    tutteRadius ^ ((1 : ℝ) / 4) = 4 * (3 : ℝ) ^ (-(3 : ℝ) / 4) := by
  rw [tutteRadius_eq, Real.div_rpow (by positivity) (by positivity),
    show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one,
    show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (3 : ℝ) * (1 / 4) = 3 / 4 by ring, div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
  congr 2; ring

private lemma ascPochhammer_eval_pos_ne_zero (k : ℕ) {w : ℝ} (hw : 0 < w) :
    (ascPochhammer ℝ k).eval w ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩; linarith [show (0 : ℝ) ≤ m by positivity]

private lemma hg0_residue_branch_of_const {w₁ w₂ α₁ α₂ α₃ r x pref C : ℝ} (k : ℕ)
    (hw₁ : ∀ m ≤ k, w₁ - (m : ℝ) ≠ 0) (hw₂ : ∀ m ≤ k, w₂ - (m : ℝ) ≠ 0)
    (hw₁' : 0 < 1 - w₁) (hw₂' : 0 < 1 - w₂)
    (hα₁ : ∀ m ≤ k, α₁ - (m : ℝ) ≠ 0) (hα₂ : ∀ m ≤ k, α₂ - (m : ℝ) ≠ 0)
    (hα₃ : ∀ m ≤ k, α₃ - (m : ℝ) ≠ 0)
    (hα₁p : 0 < α₁) (hα₂p : 0 < α₂) (hα₃p : 0 < α₃)
    (hpow : (x / tutteRadius) ^ (r + (k : ℝ)) = pref * (x / tutteRadius) ^ k)
    (hC : (weightConst 0 / (brownTutte 0 0 : ℝ)) * pref *
      (Real.Gamma w₁ * Real.Gamma w₂ / (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃)) = C) :
    (weightConst 0 / (brownTutte 0 0 : ℝ)) *
      (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (Real.Gamma (w₁ - (k : ℝ)) * Real.Gamma (w₂ - (k : ℝ))) /
        (Real.Gamma (α₁ - (k : ℝ)) * Real.Gamma (α₂ - (k : ℝ)) *
          Real.Gamma (α₃ - (k : ℝ))) *
        (x / tutteRadius) ^ (r + (k : ℝ))) =
    C *
      Hypergeometric.generalizedCoeff ![1 - α₃, 1 - α₂, 1 - α₁] ![1 - w₂, 1 - w₁]
        (x / tutteRadius) k := by
  have hred := hg0_residue_reduce (w₁ := w₁) (w₂ := w₂) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    (u := x / tutteRadius) k hw₁
    (fun m _ h ↦ by linarith [show (0 : ℝ) ≤ m by exact Nat.cast_nonneg m]) hw₂
    (fun m _ h ↦ by linarith [show (0 : ℝ) ≤ m by exact Nat.cast_nonneg m])
    hα₁ hα₂ hα₃ (Real.Gamma_pos_of_pos hα₁p).ne' (Real.Gamma_pos_of_pos hα₂p).ne'
    (Real.Gamma_pos_of_pos hα₃p).ne'
    (ascPochhammer_eval_pos_ne_zero k hw₁') (ascPochhammer_eval_pos_ne_zero k hw₂')
  rw [mul_div_assoc, hpow]
  calc (weightConst 0 / (brownTutte 0 0 : ℝ)) *
        (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
          ((Real.Gamma (w₁ - (k : ℝ)) * Real.Gamma (w₂ - (k : ℝ))) /
            (Real.Gamma (α₁ - (k : ℝ)) * Real.Gamma (α₂ - (k : ℝ)) *
              Real.Gamma (α₃ - (k : ℝ)))) *
          (pref * (x / tutteRadius) ^ k))
      = (weightConst 0 / (brownTutte 0 0 : ℝ)) * pref *
          (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((Real.Gamma (w₁ - (k : ℝ)) * Real.Gamma (w₂ - (k : ℝ))) /
              (Real.Gamma (α₁ - (k : ℝ)) * Real.Gamma (α₂ - (k : ℝ)) *
                Real.Gamma (α₃ - (k : ℝ)))) * (x / tutteRadius) ^ k) := by ring
    _ = ((weightConst 0 / (brownTutte 0 0 : ℝ)) * pref *
          (Real.Gamma w₁ * Real.Gamma w₂ / (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃))) *
          (((ascPochhammer ℝ k).eval (1 - α₃) * (ascPochhammer ℝ k).eval (1 - α₂) *
              (ascPochhammer ℝ k).eval (1 - α₁) * (x / tutteRadius) ^ k) /
            ((k.factorial : ℝ) *
              ((ascPochhammer ℝ k).eval (1 - w₂) * (ascPochhammer ℝ k).eval (1 - w₁)))) := by
          rw [hred, ← mul_assoc]
    _ = _ := by
          rw [hC, Hypergeometric.generalizedCoeff_def]
          simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- **Mellin--Barnes residue identity for $M = 0$, first branch** (Eq. `\label{24/06-1}`, term 1):
for every $k \in \mathbb{N}$ and $x > 0$, the $k$-th Mellin--Barnes residue of
$\frac{r_W(0)}{A(0, 0)} G^{4, 0}_{4, 4}\big(\frac{x}{R} \big\vert {0, \Delta(3, 1) \atop
\Delta(4, -2)}\big)$ at $s = \frac{1}{2} - k$ equals
$$\frac{2}{\pi \sqrt{x}} \,
  \mathrm{generalizedCoeff}\big([-1/2, -1/6, 1/6], [1/4, 3/4], x/R, k\big).$$ -/
theorem meijerG_tutte_residue_eq_hg0_branch0 (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (weightConst 0 / (brownTutte 0 0 : ℝ)) *
      (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (Real.Gamma (1 / 4 - (k : ℝ)) * Real.Gamma (3 / 4 - (k : ℝ))) /
        (Real.Gamma (5 / 6 - (k : ℝ)) * Real.Gamma (7 / 6 - (k : ℝ)) *
          Real.Gamma (3 / 2 - (k : ℝ))) *
        (x / tutteRadius) ^ (-(1 : ℝ) / 2 + (k : ℝ))) =
    (2 / (Real.pi * Real.sqrt x)) *
      Hypergeometric.generalizedCoeff ![-1 / 2, -1 / 6, 1 / 6] ![1 / 4, 3 / 4]
        (x / tutteRadius) k := by
  have hGamma_56_76 : Real.Gamma (5 / 6) * Real.Gamma (7 / 6) = Real.pi / 3 := by
    have h76 : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have href := congrArg Complex.re (Complex.Gamma_mul_Gamma_one_sub (1 / 6 : ℂ))
    rw [show (1 : ℂ) - 1 / 6 = ((5 / 6 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl,
      show (Real.pi : ℂ) * ((1 / 6 : ℝ) : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← Complex.ofReal_sin, Real.sin_pi_div_six, ← Complex.ofReal_div, Complex.ofReal_re] at href
    rw [h76]; linarith
  have hpow :
      (x / tutteRadius) ^ (-(1 : ℝ) / 2 + (k : ℝ)) =
      ((Real.sqrt x)⁻¹ * (16 / (3 * Real.sqrt 3))) * (x / tutteRadius) ^ k := by
    rw [Real.rpow_add (div_pos hx tutteRadius_pos), Real.rpow_natCast,
      Real.div_rpow hx.le tutteRadius_pos.le, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hx.le, Real.rpow_neg tutteRadius_pos.le, div_inv_eq_mul, Real.sqrt_eq_rpow,
      tutteRadius_eq, Real.div_rpow (by positivity) (by positivity),
      show (256 : ℝ) = (16 : ℝ) ^ 2 by norm_num, show (27 : ℝ) = (3 : ℝ) ^ 2 * 3 by norm_num]
    simp only [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hmain := hg0_residue_branch_of_const (w₁ := 1 / 4) (w₂ := 3 / 4) (α₁ := 5 / 6)
    (α₂ := 7 / 6) (α₃ := 3 / 2) (r := -(1 : ℝ) / 2) (x := x)
    (pref := (Real.sqrt x)⁻¹ * (16 / (3 * Real.sqrt 3))) (C := 2 / (Real.pi * Real.sqrt x)) k
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 4) (b := 1) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 4) (b := 3) (by omega) (by omega) m)
    (by norm_num) (by norm_num)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 6) (b := 5) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 6) (b := 7) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 2) (b := 3) (by omega) (by omega) m)
    (by norm_num) (by norm_num) (by norm_num) hpow (by
      rw [weightConst_zero_div_brownTutte, ← Real.sqrt_eq_rpow,
        gamma_quarter_mul_three_quarters, hGamma_56_76, gamma_three_halves]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)).ne',
        (Real.sqrt_pos.mpr hx).ne']
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]; ring)
  rwa [show ![1 - 3 / 2, 1 - 7 / 6, 1 - 5 / 6] = (![-1 / 2, -1 / 6, 1 / 6] : Fin 3 → ℝ) by
      ext i; fin_cases i <;> norm_num,
    show ![1 - 3 / 4, 1 - 1 / 4] = (![1 / 4, 3 / 4] : Fin 2 → ℝ) by
      ext i; fin_cases i <;> norm_num] at hmain

/-- **Mellin--Barnes residue identity for $M = 0$, second branch** (Eq. `\label{24/06-1}`, term 2):
for every $k \in \mathbb{N}$ and $x > 0$, the $k$-th Mellin--Barnes residue of
$\frac{r_W(0)}{A(0, 0)} G^{4, 0}_{4, 4}\big(\frac{x}{R} \big\vert {0, \Delta(3, 1) \atop
\Delta(4, -2)}\big)$ at $s = \frac{1}{4} - k$ equals
$$-\frac{\sqrt{2}}{\pi x^{1/4}} \,
  \mathrm{generalizedCoeff}\big([-1/4, 1/12, 5/12], [1/2, 5/4], x/R, k\big).$$ -/
theorem meijerG_tutte_residue_eq_hg0_branch1 (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (weightConst 0 / (brownTutte 0 0 : ℝ)) *
      (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (Real.Gamma (-1 / 4 - (k : ℝ)) * Real.Gamma (1 / 2 - (k : ℝ))) /
        (Real.Gamma (7 / 12 - (k : ℝ)) * Real.Gamma (11 / 12 - (k : ℝ)) *
          Real.Gamma (5 / 4 - (k : ℝ))) *
        (x / tutteRadius) ^ (-(1 : ℝ) / 4 + (k : ℝ))) =
    -(Real.sqrt 2 / (Real.pi * x ^ ((1 : ℝ) / 4))) *
      Hypergeometric.generalizedCoeff ![-1 / 4, 1 / 12, 5 / 12] ![1 / 2, 5 / 4]
        (x / tutteRadius) k := by
  have hpow :
      (x / tutteRadius) ^ (-(1 : ℝ) / 4 + (k : ℝ)) =
      ((x ^ ((1 : ℝ) / 4))⁻¹ * (4 * (3 : ℝ) ^ (-(3 : ℝ) / 4))) * (x / tutteRadius) ^ k := by
    rw [Real.rpow_add (div_pos hx tutteRadius_pos), Real.rpow_natCast,
      Real.div_rpow hx.le tutteRadius_pos.le, show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring,
      Real.rpow_neg hx.le, Real.rpow_neg tutteRadius_pos.le, div_inv_eq_mul,
      tutteRadius_rpow_quarter]
  have h3_prod : (3 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ (-(3 : ℝ) / 4) *
      ((3 : ℝ) ^ (-(1 : ℝ) / 4))⁻¹ = 1 := by
    rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num),
      show (1 : ℝ) / 2 + -(3 : ℝ) / 4 + -(-(1 : ℝ) / 4) = 0 by ring, Real.rpow_zero]
  have hmain := hg0_residue_branch_of_const (w₁ := -1 / 4) (w₂ := 1 / 2) (α₁ := 7 / 12)
    (α₂ := 11 / 12) (α₃ := 5 / 4) (r := -(1 : ℝ) / 4) (x := x)
    (pref := (x ^ ((1 : ℝ) / 4))⁻¹ * (4 * (3 : ℝ) ^ (-(3 : ℝ) / 4)))
    (C := -(Real.sqrt 2 / (Real.pi * x ^ ((1 : ℝ) / 4)))) k
    (fun m _ h ↦ by linarith [show (0 : ℝ) ≤ m by exact Nat.cast_nonneg m])
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 2) (b := 1) (by omega) (by omega) m)
    (by norm_num) (by norm_num)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 12) (b := 7) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 12) (b := 11) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 4) (b := 5) (by omega) (by omega) m)
    (by norm_num) (by norm_num) (by norm_num) hpow (by
      rw [weightConst_zero_div_brownTutte, show (-1 / 4 : ℝ) = -(1 / 4) by ring,
        gamma_neg_one_quarter, Real.Gamma_one_half_eq,
        gamma_seven_twelfths_mul_eleven_twelfths, gamma_five_quarters,
        show -(Real.sqrt 2 / (Real.pi * x ^ ((1 : ℝ) / 4))) =
          -(((3 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ (-(3 : ℝ) / 4) *
            ((3 : ℝ) ^ (-(1 : ℝ) / 4))⁻¹) * (Real.sqrt 2 / (Real.pi * x ^ ((1 : ℝ) / 4)))) by
          rw [h3_prod, one_mul]]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.rpow_pos_of_pos hx _).ne',
        (Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)).ne',
        (Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) _).ne']
      ring)
  rwa [show ![1 - 5 / 4, 1 - 11 / 12, 1 - 7 / 12] = (![-1 / 4, 1 / 12, 5 / 12] : Fin 3 → ℝ) by
      ext i; fin_cases i <;> norm_num,
    show ![1 - 1 / 2, 1 - -1 / 4] = (![1 / 2, 5 / 4] : Fin 2 → ℝ) by
      ext i; fin_cases i <;> norm_num] at hmain

/-- **Mellin--Barnes residue identity for $M = 0$, third branch** (Eq. `\label{24/06-1}`, term 3):
for every $k \in \mathbb{N}$ and $x > 0$, the $k$-th Mellin--Barnes residue of
$\frac{r_W(0)}{A(0, 0)} G^{4, 0}_{4, 4}\big(\frac{x}{R} \big\vert {0, \Delta(3, 1) \atop
\Delta(4, -2)}\big)$ at $s = -\frac{1}{4} - k$ equals
$$\frac{\sqrt{2} x^{1/4}}{32 \pi} \,
  \mathrm{generalizedCoeff}\big([1/4, 7/12, 11/12], [3/2, 7/4], x/R, k\big).$$ -/
theorem meijerG_tutte_residue_eq_hg0_branch2 (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (weightConst 0 / (brownTutte 0 0 : ℝ)) *
      (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (Real.Gamma (-3 / 4 - (k : ℝ)) * Real.Gamma (-1 / 2 - (k : ℝ))) /
        (Real.Gamma (1 / 12 - (k : ℝ)) * Real.Gamma (5 / 12 - (k : ℝ)) *
          Real.Gamma (3 / 4 - (k : ℝ))) *
        (x / tutteRadius) ^ ((1 : ℝ) / 4 + (k : ℝ))) =
    (Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi)) *
      Hypergeometric.generalizedCoeff ![1 / 4, 7 / 12, 11 / 12] ![3 / 2, 7 / 4]
        (x / tutteRadius) k := by
  have hpow :
      (x / tutteRadius) ^ ((1 : ℝ) / 4 + (k : ℝ)) =
      (x ^ ((1 : ℝ) / 4) * (4 * (3 : ℝ) ^ (-(3 : ℝ) / 4))⁻¹) * (x / tutteRadius) ^ k := by
    rw [Real.rpow_add (div_pos hx tutteRadius_pos), Real.rpow_natCast,
      Real.div_rpow hx.le tutteRadius_pos.le, div_eq_mul_inv, tutteRadius_rpow_quarter]
  have h3_prod : (3 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ (-(3 : ℝ) / 4))⁻¹ *
      ((3 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ = 3 := by
    rw [← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      show (1 : ℝ) / 2 + -(-(3 : ℝ) / 4) + -((1 : ℝ) / 4) = 1 by ring, Real.rpow_one]
  have hmain := hg0_residue_branch_of_const (w₁ := -3 / 4) (w₂ := -1 / 2) (α₁ := 1 / 12)
    (α₂ := 5 / 12) (α₃ := 3 / 4) (r := (1 : ℝ) / 4) (x := x)
    (pref := x ^ ((1 : ℝ) / 4) * (4 * (3 : ℝ) ^ (-(3 : ℝ) / 4))⁻¹)
    (C := Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi)) k
    (fun m _ h ↦ by linarith [show (0 : ℝ) ≤ m by exact Nat.cast_nonneg m])
    (fun m _ h ↦ by linarith [show (0 : ℝ) ≤ m by exact Nat.cast_nonneg m])
    (by norm_num) (by norm_num)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 12) (b := 1) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 12) (b := 5) (by omega) (by omega) m)
    (fun m _ ↦ by simpa using rat_sub_nat_ne_zero (a := 4) (b := 3) (by omega) (by omega) m)
    (by norm_num) (by norm_num) (by norm_num) hpow (by
      rw [weightConst_zero_div_brownTutte, show (-3 / 4 : ℝ) = -(3 / 4) by ring,
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, gamma_neg_three_quarters, gamma_neg_one_half,
        gamma_one_twelfth_mul_five_twelfths,
        show Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi) =
          ((3 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ (-(3 : ℝ) / 4))⁻¹ *
            ((3 : ℝ) ^ ((1 : ℝ) / 4))⁻¹) * (Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (96 * Real.pi)) by
          rw [h3_prod]; ring]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)).ne',
        (Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) _).ne']
      ring)
  rwa [show ![1 - 3 / 4, 1 - 5 / 12, 1 - 1 / 12] = (![1 / 4, 7 / 12, 11 / 12] : Fin 3 → ℝ) by
      ext i; fin_cases i <;> norm_num,
    show ![1 - -1 / 2, 1 - -3 / 4] = (![3 / 2, 7 / 4] : Fin 2 → ℝ) by
      ext i; fin_cases i <;> norm_num] at hmain

/-! ### 4. Slater Contour-Shift Expansion and Exact ${}_3 F_2$ / ${}_4 F_3$ Identities -/

private lemma ascPochhammer_eval_ne_zero_of_add_nat_ne_zero {K : Type*} [Field K]
    {b : K} (hb : ∀ k : ℕ, b + (k : K) ≠ 0) (k : ℕ) :
    (ascPochhammer K k).eval b ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩
  exact hb m (by linear_combination hm)

private lemma generalized_cancel_param {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin (p + 1) → K) (b : Fin (q + 1) → K) (z : K)
    (i₀ : Fin (p + 1)) (j₀ : Fin (q + 1)) (ha_eq : a i₀ = b j₀)
    (hb_ne : ∀ k : ℕ, b j₀ + (k : K) ≠ 0) :
    Hypergeometric.generalized a b z =
      Hypergeometric.generalized (a ∘ i₀.succAbove) (b ∘ j₀.succAbove) z := by
  refine tsum_congr fun k ↦ ?_
  have hpoch : (ascPochhammer K k).eval (b j₀) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_nat_ne_zero hb_ne k
  simp only [Hypergeometric.generalizedCoeff_def, Function.comp_apply]
  rw [Fin.prod_univ_succAbove (fun i ↦ (ascPochhammer K k).eval (a i)) i₀,
    Fin.prod_univ_succAbove (fun j ↦ (ascPochhammer K k).eval (b j)) j₀, ha_eq]
  field_simp [hpoch]

private lemma generalized_eq_of_same_prod {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a₁ a₂ : Fin p → K) (b₁ b₂ : Fin q → K) (z : K)
    (ha : ∀ k : ℕ, ∏ i : Fin p, (ascPochhammer K k).eval (a₁ i) =
      ∏ i : Fin p, (ascPochhammer K k).eval (a₂ i))
    (hb : ∀ k : ℕ, ∏ j : Fin q, (ascPochhammer K k).eval (b₁ j) =
      ∏ j : Fin q, (ascPochhammer K k).eval (b₂ j)) :
    Hypergeometric.generalized a₁ b₁ z = Hypergeometric.generalized a₂ b₂ z := by
  refine tsum_congr fun k ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, ha k, hb k]

private lemma tutteLowerParamReal_apply (M : ℕ) (j : Fin 4) :
    tutteLowerParamReal M j = ((M : ℝ) - 1) / 2 + (j.val : ℝ) / 4 := by
  fin_cases j <;> simp [tutteLowerParamReal_def] <;> ring

private lemma tutteLowerParamReal_diff_ne_int (M : ℕ) (j₁ j₂ : Fin 4)
    (hne : j₁ ≠ j₂) (k : ℤ) :
    tutteLowerParamReal M j₁ - tutteLowerParamReal M j₂ ≠ (k : ℝ) := by
  intro heq
  rw [tutteLowerParamReal_apply, tutteLowerParamReal_apply] at heq
  have h4 : ((j₁.val : ℤ) : ℝ) - ((j₂.val : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by
    push_cast; linarith
  have hz : (j₁.val : ℤ) - (j₂.val : ℤ) = 4 * k := by exact_mod_cast h4
  have hne' : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  omega

/-- **General Slater expansion of $\tilde{W}_M(x)$ on $(0, R)$** (Section 3, line 250):
for every $M \in \mathbb{N}$ and $x \in (0, R)$,
$$\tilde{W}_M(x) = \frac{r_W(M)}{A(M, 0)} \sum_{j_0 = 0}^{3}
  \left(\frac{x}{R}\right)^{\beta_{M, j_0}}
  \frac{\prod_{j \ne j_0} \Gamma(\beta_{M, j} - \beta_{M, j_0})}
    {\prod_{i=0}^3 \Gamma(\alpha_{M, i} - \beta_{M, j_0})} \,
  {}_4 F_3\left({1 - \alpha_M + \beta_{M, j_0} \atop 1 - \hat{\beta}_{M, j_0} + \beta_{M, j_0}};
    \frac{x}{R}\right).$$ -/
theorem tutteNormWeight_eq_slater_sum (M : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    tutteNormWeight M x =
      (weightConst M / (brownTutte M 0 : ℝ)) *
        ∑ j₀ : Fin 4,
          (x / tutteRadius) ^ (tutteLowerParamReal M j₀) *
            ((∏ j ∈ Finset.univ.erase j₀,
                Real.Gamma (tutteLowerParamReal M j - tutteLowerParamReal M j₀)) /
              (∏ i : Fin 4,
                Real.Gamma (tutteUpperParamReal M i - tutteLowerParamReal M j₀))) *
            Hypergeometric.generalized
              (fun i : Fin 4 ↦ 1 - tutteUpperParamReal M i + tutteLowerParamReal M j₀)
              (fun j : Fin 3 ↦
                1 - tutteLowerParamReal M (j₀.succAbove j) + tutteLowerParamReal M j₀)
              (x / tutteRadius) := by
  have hu0 : 0 < x / tutteRadius := div_pos hx.1 tutteRadius_pos
  have hu1 : x / tutteRadius < 1 := (div_lt_one tutteRadius_pos).mpr hx.2
  have hsum :
      (∑ j : Fin 4, (tutteLowerParamReal M j - tutteUpperParamReal M j)) < -1 := by
    rw [Fin.sum_univ_four]
    simp only [tutteLowerParamReal_def, tutteUpperParamReal_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  rw [tutteNormWeight_def, tutteWeight_eq_of_mem_Ioo hx,
    Real.meijerG_four_zero_eq_sum_generalized _ _ hu0 hu1
      (tutteLowerParamReal_diff_ne_int M) hsum]
  ring

private noncomputable def slaterBranchSign (j₀ : Fin 4) : ℝ :=
  if j₀ = 0 then 1 else if j₀ = 1 then -4 else if j₀ = 2 then 8 else -(32 / 3 : ℝ)

private lemma prod_erase_Gamma_tutteLowerParamReal (M : ℕ) (j₀ : Fin 4) :
    (∏ j ∈ Finset.univ.erase j₀,
        Real.Gamma (tutteLowerParamReal M j - tutteLowerParamReal M j₀)) =
      slaterBranchSign j₀ * (Real.pi * Real.sqrt Real.pi * Real.sqrt 2) := by
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG12 := Real.Gamma_one_half_eq
  fin_cases j₀ <;> dsimp
  · rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tutteLowerParamReal_apply, Fin.val_one, Fin.val_two, Fin.val_zero, Fin.isValue,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, slaterBranchSign, ↓reduceIte]
    norm_num [hG12]; rw [gamma_three_quarters_eq]; field_simp [hG14]
  · rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tutteLowerParamReal_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, slaterBranchSign]
    norm_num [gamma_neg_one_quarter, hG12]; rw [gamma_three_quarters_eq]; field_simp [hG14]
  · rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tutteLowerParamReal_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, slaterBranchSign]
    norm_num [gamma_neg_one_half, gamma_neg_one_quarter]
    rw [gamma_three_quarters_eq]; field_simp [hG14]; ring
  · rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tutteLowerParamReal_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, slaterBranchSign]
    norm_num [gamma_neg_three_quarters, gamma_neg_one_half, gamma_neg_one_quarter]
    rw [gamma_three_quarters_eq]; field_simp [hG14]; ring

private lemma prod_Gamma_tutteUpperParamReal_sub (M : ℕ) (b₀ : ℝ) :
    (∏ i : Fin 4, Real.Gamma (tutteUpperParamReal M i - b₀)) =
      Real.Gamma (-b₀) *
        (2 * Real.pi * (3 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 1 - 3 * b₀)) *
          Real.Gamma (2 * (M : ℝ) + 1 - 3 * b₀)) := by
  set z : ℝ := (2 * (M : ℝ) + 1) / 3 - b₀
  have htrip := real_Gamma_three_mul z
  have h3z : 3 * z = 2 * (M : ℝ) + 1 - 3 * b₀ := by dsimp [z]; ring
  have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
  have hpow1 : (3 : ℝ) ^ ((1 : ℝ) / 2 - 3 * z) * (3 : ℝ) ^ (3 * z - 1 / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show (1 : ℝ) / 2 - 3 * z + (3 * z - 1 / 2) = 0 by ring,
      Real.rpow_zero]
  have hprod3 : Real.Gamma z * Real.Gamma (z + 1 / 3) * Real.Gamma (z + 2 / 3) =
      2 * Real.pi * (3 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 1 - 3 * b₀)) *
        Real.Gamma (2 * (M : ℝ) + 1 - 3 * b₀) := by
    rw [← h3z, htrip]
    calc Real.Gamma z * Real.Gamma (z + 1 / 3) * Real.Gamma (z + 2 / 3)
        = (2 * Real.pi * (2 * Real.pi)⁻¹) *
            ((3 : ℝ) ^ ((1 : ℝ) / 2 - 3 * z) * (3 : ℝ) ^ (3 * z - 1 / 2)) *
            (Real.Gamma z * Real.Gamma (z + 1 / 3) * Real.Gamma (z + 2 / 3)) := by
          rw [mul_inv_cancel₀ h2pi_ne, hpow1, one_mul, one_mul]
      _ = _ := by ring
  rw [Fin.prod_univ_four]
  simp only [tutteUpperParamReal_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_sub]
  have h2 : (2 * (M : ℝ) + 2) / 3 - b₀ = z + 1 / 3 := by dsimp [z]; ring
  have h3 : (2 * (M : ℝ) + 3) / 3 - b₀ = z + 2 / 3 := by dsimp [z]; ring
  change Real.Gamma (-b₀) * Real.Gamma z * Real.Gamma ((2 * (M : ℝ) + 2) / 3 - b₀) *
      Real.Gamma ((2 * (M : ℝ) + 3) / 3 - b₀) = _
  rw [h2, h3, mul_assoc, mul_assoc, ← mul_assoc (Real.Gamma z), hprod3]

private lemma weightConst_div_brownTutte_zero (M : ℕ) :
    weightConst M / (brownTutte M 0 : ℝ) =
      ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) /
        (192 * Real.sqrt Real.pi) * ((2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 2)) := by
  have hP_ne : (tuttePrefactor M : ℝ) ≠ 0 := by exact_mod_cast (tuttePrefactor_pos M).ne'
  have hb_eq : (brownTutte M 0 : ℝ) =
      (tuttePrefactor M : ℝ) / ((2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 2)) := by
    rw [brownTutte_def]
    have h4n : 4 * 0 + 2 * M + 1 = 2 * M + 1 := by omega
    have h3n : 3 * 0 + 2 * M + 3 = (2 * M + 1) + 2 := by omega
    have hfac2 : ((2 * M + 1 + 2)! : ℝ) =
        (2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 2) * ((2 * M + 1)! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; push_cast; ring
    have hfac1_ne : ((2 * M + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [h4n, h3n, Nat.factorial_zero, Nat.cast_one, one_mul, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast]
    rw [hfac2]; field_simp [hfac1_ne]
  rw [weightConst_def, hb_eq]; field_simp [hP_ne]

private lemma slater_branch_eq_zero_of_nat (M : ℕ) (j₀ : Fin 4) (m : ℕ)
    (hm : tutteLowerParamReal M j₀ = (m : ℝ)) (x f : ℝ) :
    (x / tutteRadius) ^ (tutteLowerParamReal M j₀) *
      ((∏ j ∈ Finset.univ.erase j₀,
          Real.Gamma (tutteLowerParamReal M j - tutteLowerParamReal M j₀)) /
        (∏ i : Fin 4,
          Real.Gamma (tutteUpperParamReal M i - tutteLowerParamReal M j₀))) * f = 0 := by
  have hden :
      (∏ i : Fin 4, Real.Gamma (tutteUpperParamReal M i - tutteLowerParamReal M j₀)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) ?_
    simp only [tutteUpperParamReal_def, Matrix.cons_val_zero, zero_sub, hm,
      Real.Gamma_neg_nat_eq_zero]
  rw [hden, div_zero, mul_zero, zero_mul]

private lemma slater_branch_rewrite (M : ℕ) (j₀ : Fin 4)
    (hG1 : Real.Gamma (-tutteLowerParamReal M j₀) ≠ 0) {x : ℝ} (hx : 0 < x) :
    (weightConst M / (brownTutte M 0 : ℝ)) *
      ((x / tutteRadius) ^ (tutteLowerParamReal M j₀) *
        ((∏ j ∈ Finset.univ.erase j₀,
            Real.Gamma (tutteLowerParamReal M j - tutteLowerParamReal M j₀)) /
          (∏ i : Fin 4,
            Real.Gamma (tutteUpperParamReal M i - tutteLowerParamReal M j₀))) *
        Hypergeometric.generalized
          (fun i : Fin 4 ↦ 1 - tutteUpperParamReal M i + tutteLowerParamReal M j₀)
          (fun j : Fin 3 ↦
            1 - tutteLowerParamReal M (j₀.succAbove j) + tutteLowerParamReal M j₀)
          (x / tutteRadius)) =
      (((2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 2)) / 128 * slaterBranchSign j₀ * Real.sqrt 2 *
          (2 : ℝ) ^ (4 * (M : ℝ) + 1 / 2 - 8 * tutteLowerParamReal M j₀) /
        (Real.Gamma (-tutteLowerParamReal M j₀) *
          Real.Gamma (2 * (M : ℝ) + 1 - 3 * tutteLowerParamReal M j₀))) *
        x ^ (tutteLowerParamReal M j₀) *
        Hypergeometric.generalized
          (fun i : Fin 4 ↦ 1 - tutteUpperParamReal M i + tutteLowerParamReal M j₀)
          (fun j : Fin 3 ↦
            1 - tutteLowerParamReal M (j₀.succAbove j) + tutteLowerParamReal M j₀)
          (x / tutteRadius) := by
  set b₀ := tutteLowerParamReal M j₀
  let c3 : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 2 - (2 * (M : ℝ) + 1 - 3 * b₀))
  let m2 : ℝ := (2 * (M : ℝ) + 3) * (2 * (M : ℝ) + 2)
  set G : ℝ := Hypergeometric.generalized
    (fun i : Fin 4 ↦ 1 - tutteUpperParamReal M i + b₀)
    (fun j : Fin 3 ↦ 1 - tutteLowerParamReal M (j₀.succAbove j) + b₀) (x / tutteRadius)
  have hR_pow :
      (x / tutteRadius) ^ b₀ = x ^ b₀ * ((2 : ℝ) ^ (-8 * b₀) * (3 : ℝ) ^ (3 * b₀)) := by
    rw [Real.div_rpow hx.le tutteRadius_pos.le, div_eq_mul_inv, ← Real.rpow_neg tutteRadius_pos.le,
      tutteRadius_def, Real.div_rpow (by positivity) (by positivity),
      show (4 : ℝ) ^ 4 = (2 : ℝ) ^ (8 : ℝ) by norm_num,
      show (3 : ℝ) ^ 3 = (3 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    congr 1; congr 1 <;> congr 1 <;> ring
  have h3_pow : (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (3 : ℝ) ^ (3 * b₀) / c3 = 3 := by
    rw [← Real.rpow_add (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num),
      show (1 : ℝ) / 2 - 2 * (M : ℝ) + 3 * b₀ +
        -((1 : ℝ) / 2 - (2 * (M : ℝ) + 1 - 3 * b₀)) = 1 by ring, Real.rpow_one]
  have h2_pow :
      (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) * (2 : ℝ) ^ (-8 * b₀) =
        (2 : ℝ) ^ (4 * (M : ℝ) + 1 / 2 - 8 * b₀) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3_ne : c3 ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [weightConst_div_brownTutte_zero, hR_pow, prod_erase_Gamma_tutteLowerParamReal,
    prod_Gamma_tutteUpperParamReal_sub]
  change _ * (_ * G) = _ * G
  have hcoef :
      (((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) /
          (192 * Real.sqrt Real.pi) * m2) *
        (x ^ b₀ * ((2 : ℝ) ^ (-8 * b₀) * (3 : ℝ) ^ (3 * b₀)) *
          ((slaterBranchSign j₀ * (Real.pi * Real.sqrt Real.pi * Real.sqrt 2)) /
            (Real.Gamma (-b₀) * (2 * Real.pi * c3 * Real.Gamma (2 * (M : ℝ) + 1 - 3 * b₀))))) =
      (m2 / 128 * slaterBranchSign j₀ * Real.sqrt 2 * (2 : ℝ) ^ (4 * (M : ℝ) + 1 / 2 - 8 * b₀) /
        (Real.Gamma (-b₀) * Real.Gamma (2 * (M : ℝ) + 1 - 3 * b₀))) * x ^ b₀ := by
    calc _ = (m2 / 384 * slaterBranchSign j₀ * Real.sqrt 2 *
            ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (3 : ℝ) ^ (3 * b₀) / c3) *
            ((2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) * (2 : ℝ) ^ (-8 * b₀)) /
            (Real.Gamma (-b₀) * Real.Gamma (2 * (M : ℝ) + 1 - 3 * b₀))) * x ^ b₀ := by
          field_simp [hpi_ne, hsqrt_pi, h3_ne, hG1]; ring
      _ = _ := by rw [h3_pow, h2_pow]; ring
  dsimp only [m2, c3] at hcoef
  linear_combination G * hcoef

private lemma slater_cancel_to_3F2 (M : ℕ) (j₀ : Fin 4) (j₁ : Fin 3)
    (a' : Fin 3 → ℝ) (b' : Fin 2 → ℝ) (u : ℝ)
    (ha : ∀ k : ℕ, ∏ i : Fin 3, (ascPochhammer ℝ k).eval
        (1 - tutteUpperParamReal M ((0 : Fin 4).succAbove i) + tutteLowerParamReal M j₀) =
      ∏ i : Fin 3, (ascPochhammer ℝ k).eval (a' i))
    (hb : ∀ k : ℕ, ∏ j : Fin 2, (ascPochhammer ℝ k).eval
        (1 - tutteLowerParamReal M (j₀.succAbove (j₁.succAbove j)) +
          tutteLowerParamReal M j₀) =
      ∏ j : Fin 2, (ascPochhammer ℝ k).eval (b' j))
    (heq : 1 - tutteUpperParamReal M 0 + tutteLowerParamReal M j₀ =
      1 - tutteLowerParamReal M (j₀.succAbove j₁) + tutteLowerParamReal M j₀ := by
      simp [tutteUpperParamReal_def, tutteLowerParamReal_def, Fin.succAbove] <;> norm_num)
    (hb_pos : 0 < 1 - tutteLowerParamReal M (j₀.succAbove j₁) + tutteLowerParamReal M j₀ := by
      simp [tutteLowerParamReal_def, Fin.succAbove] <;> norm_num) :
    Hypergeometric.generalized
        (fun i : Fin 4 ↦ 1 - tutteUpperParamReal M i + tutteLowerParamReal M j₀)
        (fun j : Fin 3 ↦ 1 - tutteLowerParamReal M (j₀.succAbove j) + tutteLowerParamReal M j₀)
        u =
      Hypergeometric.generalized a' b' u := by
  rw [generalized_cancel_param _ _ _ 0 j₁ heq
    (fun k h ↦ by linarith [show (0 : ℝ) ≤ k by exact Nat.cast_nonneg k])]
  exact generalized_eq_of_same_prod _ _ _ _ _ ha hb

private lemma slater_perm_4F3 (M : ℕ) (j₀ : Fin 4) (a' : Fin 4 → ℝ) (b' : Fin 3 → ℝ) (u : ℝ)
    (ha : ∀ k : ℕ, ∏ i : Fin 4, (ascPochhammer ℝ k).eval
        (1 - tutteUpperParamReal M i + tutteLowerParamReal M j₀) =
      ∏ i : Fin 4, (ascPochhammer ℝ k).eval (a' i))
    (hb : ∀ k : ℕ, ∏ j : Fin 3, (ascPochhammer ℝ k).eval
        (1 - tutteLowerParamReal M (j₀.succAbove j) + tutteLowerParamReal M j₀) =
      ∏ j : Fin 3, (ascPochhammer ℝ k).eval (b' j)) :
    Hypergeometric.generalized
        (fun i : Fin 4 ↦ 1 - tutteUpperParamReal M i + tutteLowerParamReal M j₀)
        (fun j : Fin 3 ↦ 1 - tutteLowerParamReal M (j₀.succAbove j) + tutteLowerParamReal M j₀)
        u =
      Hypergeometric.generalized a' b' u :=
  generalized_eq_of_same_prod _ _ _ _ _ ha hb

private lemma tutteLowerParamReal_val0 (M : ℕ) :
    tutteLowerParamReal M 0 = ((M : ℝ) - 1) / 2 := by rw [tutteLowerParamReal_apply]; simp

private lemma tutteLowerParamReal_val1 (M : ℕ) :
    tutteLowerParamReal M 1 = ((M : ℝ) - 1) / 2 + 1 / 4 := by
  rw [tutteLowerParamReal_apply]; norm_num

private lemma tutteLowerParamReal_val2 (M : ℕ) :
    tutteLowerParamReal M 2 = ((M : ℝ) - 1) / 2 + 1 / 2 := by
  rw [tutteLowerParamReal_apply]; norm_num

private lemma tutteLowerParamReal_val3 (M : ℕ) :
    tutteLowerParamReal M 3 = ((M : ℝ) - 1) / 2 + 3 / 4 := by
  rw [tutteLowerParamReal_apply]; norm_num

private lemma sum_three_mul_congr_sub_mid {a₁ a₂ a₃ b₁ b₂ b₃ f₁ f₂ f₃ : ℝ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = -b₂) (h₃ : a₃ = b₃) :
    a₁ * f₁ + a₂ * f₂ + a₃ * f₃ = b₁ * f₁ - b₂ * f₂ + b₃ * f₃ := by
  rw [h₁, h₂, h₃]; ring

private lemma sum_three_mul_congr_sub {a₁ a₂ a₃ b₁ b₂ b₃ f₁ f₂ f₃ : ℝ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = -b₃) :
    a₁ * f₁ + a₂ * f₂ + a₃ * f₃ = b₁ * f₁ + b₂ * f₂ - b₃ * f₃ := by
  rw [h₁, h₂, h₃]; ring

private lemma gamma_one_quarter_ne : Real.Gamma (1 / 4) ≠ 0 :=
  (Real.Gamma_pos_of_pos (by norm_num)).ne'

private lemma gamma_three_quarters_ne : Real.Gamma (3 / 4) ≠ 0 :=
  (Real.Gamma_pos_of_pos (by norm_num)).ne'

private lemma sqrt_pi_ne : Real.sqrt Real.pi ≠ 0 :=
  (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma sqrt_two_ne : Real.sqrt 2 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- **Explicit ${}_3 F_2$ representation of $\tilde{W}_0(x)$ on $(0, R)$**
(Eqs. `\label{24/06-1}`):
`tutteNormWeight 0 x = tutteNormWeightHG0 x` for all $x \in (0, R)$. -/
theorem tutteNormWeight_zero_eq_hg0 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    tutteNormWeight 0 x = tutteNormWeightHG0 x := by
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hxq : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx.1 _).ne'
  have hF0 := slater_cancel_to_3F2 0 0 1 ![-1 / 2, -1 / 6, 1 / 6] ![1 / 4, 3 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteUpperParamReal_def,
        tutteLowerParamReal_def]; norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_two, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF1 := slater_cancel_to_3F2 0 1 1 ![-1 / 4, 1 / 12, 5 / 12] ![1 / 2, 5 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteUpperParamReal_def,
        tutteLowerParamReal_def]; norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_two, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF3 := slater_cancel_to_3F2 0 3 2 ![1 / 4, 7 / 12, 11 / 12] ![3 / 2, 7 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteUpperParamReal_def,
        tutteLowerParamReal_def]; norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_two, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hb0 := slater_branch_rewrite 0 0
    (by rw [tutteLowerParamReal_val0]; norm_num [Real.Gamma_one_half_eq, sqrt_pi_ne]) hx.1
  have hb1 := slater_branch_rewrite 0 1
    (by rw [tutteLowerParamReal_val1]; norm_num [gamma_one_quarter_ne]) hx.1
  have hb3 := slater_branch_rewrite 0 3
    (by rw [tutteLowerParamReal_val3]
        norm_num [gamma_neg_one_quarter, gamma_three_quarters_ne]) hx.1
  rw [tutteNormWeight_eq_slater_sum 0 hx, Fin.sum_univ_four, mul_add, mul_add, mul_add,
    hb0, hb1, slater_branch_eq_zero_of_nat 0 2 0 (by rw [tutteLowerParamReal_val2]; norm_num),
    mul_zero, add_zero, hb3, hF0, hF1, hF3]
  simp only [tutteLowerParamReal_val0, tutteLowerParamReal_val1, tutteLowerParamReal_val3,
    slaterBranchSign, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num [Real.Gamma_one_half_eq, gamma_five_halves, gamma_seven_quarters,
    gamma_neg_one_quarter, two_rpow_nine_halves, two_rpow_five_halves, two_rpow_neg_three_halves]
  rw [Real.rpow_neg hx.1.le (1 / 2), ← Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le (1 / 4),
    tutteNormWeightHG0]
  simp only [neg_div]
  refine sum_three_mul_congr_sub_mid ?_ ?_ ?_
  · field_simp [Real.pi_ne_zero, sqrt_pi_ne, hsx]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]; ring
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne, hxq]; ring
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]; ring

/-- **Explicit ${}_3 F_2$ representation of $\tilde{W}_1(x)$ on $(0, R)$**
(Eq. `\label{24/06-2}`):
`tutteNormWeight 1 x = tutteNormWeightHG1 x` for all $x \in (0, R)$. -/
theorem tutteNormWeight_one_eq_hg1 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    tutteNormWeight 1 x = tutteNormWeightHG1 x := by
  have hF1 := slater_cancel_to_3F2 1 1 0 ![-5 / 12, -1 / 12, 1 / 4] ![1 / 2, 3 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteUpperParamReal_def,
        tutteLowerParamReal_def]; norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_two, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF2 := slater_cancel_to_3F2 1 2 0 ![-1 / 6, 1 / 6, 1 / 2] ![3 / 4, 5 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteUpperParamReal_def,
        tutteLowerParamReal_def]; norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_two, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF3 := slater_cancel_to_3F2 1 3 0 ![1 / 12, 5 / 12, 3 / 4] ![5 / 4, 3 / 2]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteUpperParamReal_def,
        tutteLowerParamReal_def]; norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_two, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hb1 := slater_branch_rewrite 1 1
    (by rw [tutteLowerParamReal_val1]
        norm_num [gamma_neg_one_quarter, gamma_three_quarters_ne]) hx.1
  have hb2 := slater_branch_rewrite 1 2
    (by rw [tutteLowerParamReal_val2]; norm_num [gamma_neg_one_half, sqrt_pi_ne]) hx.1
  have hb3 := slater_branch_rewrite 1 3
    (by rw [tutteLowerParamReal_val3]
        norm_num [gamma_neg_three_quarters, gamma_one_quarter_ne]) hx.1
  rw [tutteNormWeight_eq_slater_sum 1 hx, Fin.sum_univ_four, mul_add, mul_add, mul_add,
    slater_branch_eq_zero_of_nat 1 0 0 (by rw [tutteLowerParamReal_val0]; norm_num),
    mul_zero, zero_add, hb1, hb2, hb3, hF1, hF2, hF3]
  simp only [tutteLowerParamReal_val1, tutteLowerParamReal_val2, tutteLowerParamReal_val3,
    slaterBranchSign, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num [gamma_neg_one_quarter, gamma_nine_quarters, gamma_neg_one_half, gamma_three_halves,
    gamma_neg_three_quarters, two_rpow_five_halves, two_rpow_one_half, two_rpow_neg_three_halves]
  rw [← Real.sqrt_eq_rpow, tutteNormWeightHG1]
  simp only [neg_div]
  refine sum_three_mul_congr_sub_mid ?_ ?_ ?_
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]; ring
  · field_simp [Real.pi_ne_zero, sqrt_pi_ne]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]; ring
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]; ring

/-- **Explicit ${}_4 F_3$ representation of $\tilde{W}_2(x)$ on $(0, R)$**
(Eq. `\label{24/06-3}`):
`tutteNormWeight 2 x = tutteNormWeightHG2 x` for all $x \in (0, R)$. -/
theorem tutteNormWeight_two_eq_hg2 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    tutteNormWeight 2 x = tutteNormWeightHG2 x := by
  have hF0 := slater_perm_4F3 2 0 ![-5 / 6, -1 / 2, -1 / 6, 3 / 2] ![1 / 4, 1 / 2, 3 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_four, tutteUpperParamReal_def, tutteLowerParamReal_def]
      norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF1 := slater_perm_4F3 2 1 ![-7 / 12, -1 / 4, 1 / 12, 7 / 4] ![1 / 2, 3 / 4, 5 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_four, tutteUpperParamReal_def, tutteLowerParamReal_def]
      norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF3 := slater_perm_4F3 2 3 ![-1 / 12, 1 / 4, 7 / 12, 9 / 4] ![5 / 4, 3 / 2, 7 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_four, tutteUpperParamReal_def, tutteLowerParamReal_def]
      norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hb0 := slater_branch_rewrite 2 0
    (by rw [tutteLowerParamReal_val0]; norm_num [gamma_neg_one_half, sqrt_pi_ne]) hx.1
  have hb1 := slater_branch_rewrite 2 1
    (by rw [tutteLowerParamReal_val1]
        norm_num [gamma_neg_three_quarters, gamma_one_quarter_ne]) hx.1
  have hb3 := slater_branch_rewrite 2 3
    (by rw [tutteLowerParamReal_val3]
        norm_num [gamma_neg_five_quarters, gamma_three_quarters_ne]) hx.1
  rw [tutteNormWeight_eq_slater_sum 2 hx, Fin.sum_univ_four, mul_add, mul_add, mul_add,
    hb0, hb1, slater_branch_eq_zero_of_nat 2 2 1 (by rw [tutteLowerParamReal_val2]; norm_num),
    mul_zero, add_zero, hb3, hF0, hF1, hF3]
  simp only [tutteLowerParamReal_val0, tutteLowerParamReal_val1, tutteLowerParamReal_val3,
    slaterBranchSign, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num [gamma_neg_one_half, gamma_seven_halves, gamma_neg_three_quarters,
    gamma_eleven_quarters, gamma_neg_five_quarters, gamma_five_quarters, two_rpow_nine_halves,
    two_rpow_five_halves, two_rpow_neg_three_halves]
  rw [← Real.sqrt_eq_rpow, tutteNormWeightHG2]
  simp only [neg_div]
  refine sum_three_mul_congr_sub ?_ ?_ ?_
  · field_simp [Real.pi_ne_zero, sqrt_pi_ne]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]; ring
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]; ring

/-- **Explicit ${}_4 F_3$ representation of $\tilde{W}_3(x)$ on $(0, R)$**
(Eq. `\label{24/06-4}`):
`tutteNormWeight 3 x = tutteNormWeightHG3 x` for all $x \in (0, R)$. -/
theorem tutteNormWeight_three_eq_hg3 {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    tutteNormWeight 3 x = tutteNormWeightHG3 x := by
  have hF1 := slater_perm_4F3 3 1 ![-3 / 4, -5 / 12, -1 / 12, 9 / 4] ![1 / 2, 3 / 4, 5 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_four, tutteUpperParamReal_def, tutteLowerParamReal_def]
      norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF2 := slater_perm_4F3 3 2 ![-1 / 2, -1 / 6, 1 / 6, 5 / 2] ![3 / 4, 5 / 4, 3 / 2]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_four, tutteUpperParamReal_def, tutteLowerParamReal_def]
      norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hF3 := slater_perm_4F3 3 3 ![-1 / 4, 1 / 12, 5 / 12, 11 / 4] ![5 / 4, 3 / 2, 7 / 4]
    (x / tutteRadius)
    (fun k ↦ by
      simp only [Fin.prod_univ_four, tutteUpperParamReal_def, tutteLowerParamReal_def]
      norm_num; ring)
    (fun k ↦ by
      simp only [Fin.prod_univ_three, Fin.succAbove, tutteLowerParamReal_def]; norm_num; ring)
  have hb1 := slater_branch_rewrite 3 1
    (by rw [tutteLowerParamReal_val1]
        norm_num [gamma_neg_five_quarters, gamma_three_quarters_ne]) hx.1
  have hb2 := slater_branch_rewrite 3 2
    (by rw [tutteLowerParamReal_val2]; norm_num [gamma_neg_three_halves, sqrt_pi_ne]) hx.1
  have hb3 := slater_branch_rewrite 3 3
    (by rw [tutteLowerParamReal_val3]
        norm_num [gamma_neg_seven_quarters, gamma_one_quarter_ne]) hx.1
  rw [tutteNormWeight_eq_slater_sum 3 hx, Fin.sum_univ_four, mul_add, mul_add, mul_add,
    slater_branch_eq_zero_of_nat 3 0 1 (by rw [tutteLowerParamReal_val0]; norm_num),
    mul_zero, zero_add, hb1, hb2, hb3, hF1, hF2, hF3]
  simp only [tutteLowerParamReal_val1, tutteLowerParamReal_val2, tutteLowerParamReal_val3,
    slaterBranchSign, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num [gamma_neg_five_quarters, gamma_thirteen_quarters, gamma_neg_three_halves,
    gamma_five_halves, gamma_neg_seven_quarters, gamma_seven_quarters, two_rpow_five_halves,
    two_rpow_one_half, two_rpow_neg_three_halves]
  rw [tutteNormWeightHG3]
  simp only [neg_div]
  refine sum_three_mul_congr_sub ?_ ?_ ?_
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]; ring
  · field_simp [Real.pi_ne_zero, sqrt_pi_ne]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]; ring
  · rw [gamma_three_quarters_eq]
    field_simp [gamma_one_quarter_ne, Real.pi_ne_zero, sqrt_two_ne]; ring

/-! ### 5. Blow-up at $x \to 0^+$ for $M = 0$ and Probability Measure Corollaries -/

private lemma continuousAt_generalized_zero {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) (b : Fin q → ℝ) (hb : ∀ j : Fin q, 0 < b j) :
    ContinuousAt (fun u : ℝ ↦ Hypergeometric.generalized a b u) 0 := by
  let aC : Fin p → ℂ := fun i ↦ (a i : ℂ)
  let bC : Fin q → ℂ := fun j ↦ (b j : ℂ)
  have hbC : Hypergeometric.NonResonantLower bC := nonResonantLower_of_pos b hb
  have hana : AnalyticOnNhd ℂ (Hypergeometric.generalized aC bC) (Metric.ball 0 1) :=
    Hypergeometric.analyticOnNhd_generalized_ball_of_le hpq aC hbC
  have hcontC : ContinuousAt (Hypergeometric.generalized aC bC) ((0 : ℝ) : ℂ) := by
    simpa using (hana 0 (by simp)).continuousAt
  have hcontR : ContinuousAt (fun u : ℝ ↦ (Hypergeometric.generalized aC bC (u : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp (hcontC.comp Complex.continuous_ofReal.continuousAt)
  refine hcontR.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  have huC : ‖(u : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hu
  have hsumC := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one hpq aC hbC huC
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def,
    ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumC]
  exact tsum_congr fun k ↦ generalizedCoeff_ofReal_re_eq a b u k

private lemma tendsto_generalized_div_radius_zero {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) (b : Fin q → ℝ) (hb : ∀ j : Fin q, 0 < b j) :
    Tendsto (fun x : ℝ ↦ Hypergeometric.generalized a b (x / tutteRadius)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ Hypergeometric.generalized a b (x / tutteRadius)) 0 :=
    (continuousAt_generalized_zero hpq a b hb).comp_of_eq
      (continuous_id.div_const tutteRadius).continuousAt (zero_div tutteRadius)
  have hval : Hypergeometric.generalized a b ((0 : ℝ) / tutteRadius) = 1 := by
    rw [zero_div, Hypergeometric.generalized_zero]
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Blow-up of $\tilde{W}_0(x)$ as $x \to 0^+$**
(Abstract line 70 and Fig. 1 caption line 282: "Notice that $\tilde{W}_0(x)$ tends to infinity
at $x = 0$"):
$$\lim_{x \to 0^+} \tilde{W}_0(x) = +\infty.$$ -/
theorem tendsto_tutteNormWeight_zero_nhdsRight_zero :
    Tendsto (tutteNormWeight 0) (𝓝[>] 0) atTop := by
  let F₀ : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized ![-1 / 2, -1 / 6, 1 / 6] ![1 / 4, 3 / 4] (x / tutteRadius)
  let F₁ : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized ![-1 / 4, 1 / 12, 5 / 12] ![1 / 2, 5 / 4] (x / tutteRadius)
  let F₂ : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized ![1 / 4, 7 / 12, 11 / 12] ![3 / 2, 7 / 4] (x / tutteRadius)
  have hF₀ : Tendsto F₀ (𝓝[>] 0) (𝓝 1) :=
    tendsto_generalized_div_radius_zero (by omega) _ _ fun j ↦ by fin_cases j <;> norm_num
  have hF₁ : Tendsto F₁ (𝓝[>] 0) (𝓝 1) :=
    tendsto_generalized_div_radius_zero (by omega) _ _ fun j ↦ by fin_cases j <;> norm_num
  have hF₂ : Tendsto F₂ (𝓝[>] 0) (𝓝 1) :=
    tendsto_generalized_div_radius_zero (by omega) _ _ fun j ↦ by fin_cases j <;> norm_num
  have hx14 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (show ((1 : ℝ) / 4) ≠ 0 by norm_num)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hG : Tendsto (fun x : ℝ ↦ 2 * F₀ x - Real.sqrt 2 * x ^ ((1 : ℝ) / 4) * F₁ x)
      (𝓝[>] 0) (𝓝 2) := by
    have h := (hF₀.const_mul 2).sub ((hx14.const_mul (Real.sqrt 2)).mul hF₁)
    simpa using h
  have hT₃ : Tendsto (fun x : ℝ ↦ (Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi)) * F₂ x)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (((hx14.const_mul (Real.sqrt 2)).div_const (32 * Real.pi)).mul hF₂)
    simpa using h
  have hinv : Tendsto (fun x : ℝ ↦ (Real.pi * Real.sqrt x)⁻¹) (𝓝[>] 0) atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun x : ℝ ↦ Real.pi * Real.sqrt x) 0 :=
        continuousAt_const.mul Real.continuous_sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr hx)
  have hmain : Tendsto
      (fun x : ℝ ↦
        (Real.pi * Real.sqrt x)⁻¹ * (2 * F₀ x - Real.sqrt 2 * x ^ ((1 : ℝ) / 4) * F₁ x) +
          (Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi)) * F₂ x)
      (𝓝[>] 0) atTop :=
    (hinv.atTop_mul_pos (by norm_num) hG).atTop_add hT₃
  have hmem : Set.Ioo (0 : ℝ) tutteRadius ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds tutteRadius_pos))
  refine hmain.congr' (eventually_of_mem hmem fun x hx ↦ ?_)
  rw [tutteNormWeight_zero_eq_hg0 hx, tutteNormWeightHG0]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxq_ne : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx.1 _).ne'
  have hsq : Real.sqrt x = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx.1]; congr 1; norm_num
  rw [hsq]; dsimp only [F₀, F₁, F₂]; field_simp [hpi_ne, hxq_ne]

/-- **Blow-up of $W_0(x)$ as $x \to 0^+$** (Abstract line 70 and Fig. 1 caption line 282):
$$\lim_{x \to 0^+} W_0(x) = +\infty.$$ -/
theorem tendsto_tutteWeight_zero_nhdsRight_zero :
    Tendsto (tutteWeight 0) (𝓝[>] 0) atTop := by
  have hb0 : (brownTutte 0 0 : ℝ) = 1 := by
    rw [brownTutte_def]; norm_num [tuttePrefactor_def, Nat.factorial]
  refine tendsto_tutteNormWeight_zero_nhdsRight_zero.congr fun x ↦ ?_
  rw [tutteNormWeight_def, hb0, div_one]

/-- **Everywhere nonnegativity of $\tilde{W}_0(x)$** (Abstract line 70 and Fig. 1 caption):
$\tilde{W}_0(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem tutteNormWeight_zero_nonneg (x : ℝ) : 0 ≤ tutteNormWeight 0 x := by
  rw [tutteNormWeight_def]
  exact div_nonneg (tutteWeight_zero_nonneg x) (by exact_mod_cast (brownTutte_pos 0 0).le)

/-- **Everywhere nonnegativity of $\tilde{W}_1(x)$** (Abstract line 70 and Fig. 1 caption):
$\tilde{W}_1(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem tutteNormWeight_one_nonneg (x : ℝ) : 0 ≤ tutteNormWeight 1 x := by
  rw [tutteNormWeight_def]
  exact div_nonneg (tutteWeight_one_nonneg x) (by exact_mod_cast (brownTutte_pos 1 0).le)

private lemma isProbabilityMeasure_tutteNormWeight_of_nonneg (M : ℕ)
    (hnn : ∀ x : ℝ, 0 ≤ tutteNormWeight M x) :
    MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume.restrict (Set.Ioo 0 tutteRadius)).withDensity
        fun x ↦ ENNReal.ofReal (tutteNormWeight M x)) := by
  rw [MeasureTheory.isProbabilityMeasure_iff,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.Measure.restrict_univ]
  have hint : MeasureTheory.IntegrableOn (tutteNormWeight M) (Set.Ioo 0 tutteRadius) := by
    have h0 : MeasureTheory.IntegrableOn (tutteWeight M) (Set.Ioo 0 tutteRadius) := by
      simpa only [pow_zero, one_mul] using integrableOn_pow_mul_tutteWeight M 0
    have heq : tutteNormWeight M = fun x ↦ tutteWeight M x / (brownTutte M 0 : ℝ) :=
      funext fun x ↦ by rw [tutteNormWeight_def]
    rw [MeasureTheory.IntegrableOn, heq]
    exact h0.div_const (brownTutte M 0 : ℝ)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall hnn), integral_tutteNormWeight_eq_one M, ENNReal.ofReal_one]

/-- **Probability distribution for $M = 0$** (Abstract line 70 and Fig. 1 caption line 282):
$\tilde{W}_0(x)\,dx$ defines a probability measure on $(0, R)$. -/
theorem isProbabilityMeasure_tutteNormWeight_zero :
    MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume.restrict (Set.Ioo 0 tutteRadius)).withDensity
        fun x ↦ ENNReal.ofReal (tutteNormWeight 0 x)) :=
  isProbabilityMeasure_tutteNormWeight_of_nonneg 0 tutteNormWeight_zero_nonneg

/-- **Probability distribution for $M = 1$** (Abstract line 70 and Fig. 1 caption line 282):
$\tilde{W}_1(x)\,dx$ defines a probability measure on $(0, R)$. -/
theorem isProbabilityMeasure_tutteNormWeight_one :
    MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume.restrict (Set.Ioo 0 tutteRadius)).withDensity
        fun x ↦ ENNReal.ofReal (tutteNormWeight 1 x)) :=
  isProbabilityMeasure_tutteNormWeight_of_nonneg 1 tutteNormWeight_one_nonneg

end Papers.arxiv_2209_06574
