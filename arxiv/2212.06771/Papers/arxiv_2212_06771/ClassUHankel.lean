module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Two
   types of the second Hankel determinant for the class $\mathcal{U}$ and the general class
   $\mathcal{S}$", arXiv:2212.06771, https://arxiv.org/abs/2212.06771. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06771.Defs
public import Papers.arxiv_2212_06771.ClassURepresentation

import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Second Hankel Determinants $H_2(3)(f)$ and $H_2(4)(f)$ for the Class $\mathcal{U}$

This module formalizes Theorems 1 and 2 of Section 2 of `arXiv:2212.06771v1` on second-order
Hankel determinants for functions $f \in \mathcal{U}$:

* `Papers.arxiv_2212_06771.secondHankelDet_three_eq_of_isClassU` and
  `Papers.arxiv_2212_06771.norm_secondHankelDet_three_le_of_isClassU`: exact expansion and
  triangle-inequality upper bound for $H_2(3)(f)$ on $\mathcal{U}$.
* `Papers.arxiv_2212_06771.thm_1a_norm_secondHankelDet_three_le_one` and
  `Papers.arxiv_2212_06771.thm_1a_sharp`: sharp bound $\|H_2(3)(f)\| \le 1$ under $a_2 = 0$,
  proved under standard Lean axioms.
* `Papers.arxiv_2212_06771.thm1bRoot`, `Papers.arxiv_2212_06771.thm1bBound`,
  `Papers.arxiv_2212_06771.thm_1b_norm_secondHankelDet_three_le`, and
  `Papers.arxiv_2212_06771.thm_1b_norm_secondHankelDet_three_le_approx`: general upper bound
  $\|H_2(3)(f)\| \le \mathrm{thm1bBound} \in (1.4846575, 1.48465752)$ for all $f \in \mathcal{U}$,
  using `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht` for $\|a_3\| \le 3$.
* `Papers.arxiv_2212_06771.secondHankelDet_four_eq_of_isClassU_of_a2_zero`,
  `Papers.arxiv_2212_06771.thm_2_norm_secondHankelDet_four_le_one`, and
  `Papers.arxiv_2212_06771.thm_2_sharp`: sharp bound $\|H_2(4)(f)\| \le 1$ under $a_2 = 0$,
  proved under standard Lean axioms, yielding
  `Papers.arxiv_2212_06771.obradovicTuneskiHankelConjecture_three_four` for $n \in \{3, 4\}$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2212.06771v1`):

* Section 2, equation `\eqref{eq-p1-1}`: `secondHankelDet_three_eq_of_isClassU`,
  `norm_secondHankelDet_three_le_of_isClassU`.
* Section 2, Theorem 1(a): `thm_1a_norm_secondHankelDet_three_le_one`,
  `thm_1a_sharp`.
* Section 2, Theorem 1(b): `thm1bRoot`, `thm1bBound`, `thm1bRoot_mem`,
  `thm1bRoot_eq`, `thm1bRoot_unique`, `thm1bBound_bounds`, `thm1bBound_spec`,
  `thm_1b_norm_secondHankelDet_three_le`, `thm_1b_norm_secondHankelDet_three_le_approx`.
* Section 2, Theorem 2 and Conjecture (`n = 3, 4` cases):
  `secondHankelDet_four_eq_of_isClassU_of_a2_zero`, `monotoneOn_thm2_g2`,
  `thm_2_norm_secondHankelDet_four_le_one`, `thm_2_sharp`,
  `obradovicTuneskiHankelConjecture_three_four`.

## Formalization notes

* In `arXiv:2212.06771v1` (`main.tex:275,277`), the display for $a_6$ when $a_2 = 0$ prints $c_6$
  in place of $a_6 = c_4 + 2 c_1 c_2$, and the expansion of $H_2(4)(f) = a_4 a_6 - a_5^2$ prints
  $+ c_1^4$ in place of $- c_1^4$ (arising from $-(c_3 + c_1^2)^2$). The exact algebraic identity
  with $- c_1^4$ is proved in `secondHankelDet_four_eq_of_isClassU_of_a2_zero`; the subsequent
  triangle-inequality step (`main.tex:282`) and Theorem 2 itself remain unaffected.
* In `arXiv:2212.06771v1` (`main.tex:242`), the parenthetical "$h_1(t) < 0$ for small enough
  positive numbers (let say for $t = 0.1$)" refers to $h_1'(t) < 0$; the bound $h_1(t) \le 1$ on
  $[0, 1]$ holds directly via
  $12 - (3 - 2 t^2 + 12 t^3 - t^4) = (1 - t)(9 + 9 t + 11 t^2 - t^3) \ge 0$.
-/

public section

open Set

namespace Papers.arxiv_2212_06771

/-! ### Expansion and bound for $H_2(3)(f)$ (`\eqref{eq-p1-1}` and Theorem 1(a)) -/

/-- Exact expansion of $H_2(3)(f) = a_3 a_5 - a_4^2$ for $f \in \mathcal{U}$ in terms of $a_2$ and
the Schwarz coefficients $c_1, c_2, c_3$ of `classUSchwarz f`. -/
theorem secondHankelDet_three_eq_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) :
    secondHankelDet f 3 =
      (Complex.taylorCoeffZero (classUSchwarz f) 1 + Complex.taylorCoeffZero f 2 ^ 2) *
          Complex.taylorCoeffZero (classUSchwarz f) 3 -
        2 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero (classUSchwarz f) 1 *
          Complex.taylorCoeffZero (classUSchwarz f) 2 +
        Complex.taylorCoeffZero (classUSchwarz f) 1 ^ 3 -
        Complex.taylorCoeffZero (classUSchwarz f) 2 ^ 2 := by
  rw [secondHankelDet_three, taylorCoeffZero_three_eq_of_isClassU hf,
    taylorCoeffZero_four_eq_of_isClassU hf, taylorCoeffZero_five_eq_of_isClassU hf]
  ring

/-- Triangle-inequality upper bound `\eqref{eq-p1-1}` for $\|H_2(3)(f)\|$ when
$f \in \mathcal{U}$. -/
theorem norm_secondHankelDet_three_le_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖secondHankelDet f 3‖ ≤
      ‖Complex.taylorCoeffZero (classUSchwarz f) 1 + Complex.taylorCoeffZero f 2 ^ 2‖ *
          ‖Complex.taylorCoeffZero (classUSchwarz f) 3‖ +
        2 * ‖Complex.taylorCoeffZero f 2‖ * ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖ *
          ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖ +
        ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖ ^ 3 +
        ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖ ^ 2 := by
  rw [secondHankelDet_three_eq_of_isClassU hf]
  set c₁ := Complex.taylorCoeffZero (classUSchwarz f) 1
  set c₂ := Complex.taylorCoeffZero (classUSchwarz f) 2
  set c₃ := Complex.taylorCoeffZero (classUSchwarz f) 3
  set a₂ := Complex.taylorCoeffZero f 2
  have h1 : ‖(c₁ + a₂ ^ 2) * c₃ - 2 * a₂ * c₁ * c₂ + c₁ ^ 3 - c₂ ^ 2‖ ≤
      ‖(c₁ + a₂ ^ 2) * c₃ - 2 * a₂ * c₁ * c₂ + c₁ ^ 3‖ + ‖c₂ ^ 2‖ := norm_sub_le _ _
  have h2 : ‖(c₁ + a₂ ^ 2) * c₃ - 2 * a₂ * c₁ * c₂ + c₁ ^ 3‖ ≤
      ‖(c₁ + a₂ ^ 2) * c₃ - 2 * a₂ * c₁ * c₂‖ + ‖c₁ ^ 3‖ := norm_add_le _ _
  have h3 : ‖(c₁ + a₂ ^ 2) * c₃ - 2 * a₂ * c₁ * c₂‖ ≤
      ‖(c₁ + a₂ ^ 2) * c₃‖ + ‖2 * a₂ * c₁ * c₂‖ := norm_sub_le _ _
  have hmul1 : ‖(c₁ + a₂ ^ 2) * c₃‖ = ‖c₁ + a₂ ^ 2‖ * ‖c₃‖ := norm_mul _ _
  have hmul2 : ‖2 * a₂ * c₁ * c₂‖ = 2 * ‖a₂‖ * ‖c₁‖ * ‖c₂‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have hp3 : ‖c₁ ^ 3‖ = ‖c₁‖ ^ 3 := norm_pow _ _
  have hp2 : ‖c₂ ^ 2‖ = ‖c₂‖ ^ 2 := norm_pow _ _
  linarith

/-- **Theorem 1(a)**: if $f \in \mathcal{U}$ and $a_2 = 0$, then
$\|H_2(3)(f)\| \le 1$. Proved under standard Lean axioms via $h_1(t) \le 1$ on $[0, 1]$. -/
theorem thm_1a_norm_secondHankelDet_three_le_one {f : ℂ → ℂ} (hf : IsClassU f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) : ‖secondHankelDet f 3‖ ≤ 1 := by
  set x := ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖
  set y := ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖
  set z := ‖Complex.taylorCoeffZero (classUSchwarz f) 3‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := norm_classUSchwarz_coeff_one_le hf
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy_bd : y ≤ (1 - x ^ 2) / 2 := norm_classUSchwarz_coeff_two_le hf
  have hz_bd : z ≤ (1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3 := norm_classUSchwarz_coeff_three_le hf
  have hbase : ‖secondHankelDet f 3‖ ≤ x * z + x ^ 3 + y ^ 2 := by
    have h := norm_secondHankelDet_three_le_of_isClassU hf
    rw [ha2] at h
    simpa [x, y, z] using h
  have hxz : x * z ≤ x * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) :=
    mul_le_mul_of_nonneg_left hz_bd hx0
  have h1x : 1 + x ≠ 0 := by linarith
  have hstep1 : x * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) + x ^ 3 + y ^ 2 =
      (x - x ^ 3) / 3 + (3 - x) / (3 * (1 + x)) * y ^ 2 + x ^ 3 := by
    field_simp [h1x]
    ring
  have hcoeff_nonneg : 0 ≤ (3 - x) / (3 * (1 + x)) :=
    div_nonneg (by linarith) (by linarith)
  have hy2_le : y ^ 2 ≤ ((1 - x ^ 2) / 2) ^ 2 := by nlinarith
  have hstep2 : (x - x ^ 3) / 3 + (3 - x) / (3 * (1 + x)) * y ^ 2 + x ^ 3 ≤
      (x - x ^ 3) / 3 + (3 - x) / (3 * (1 + x)) * ((1 - x ^ 2) / 2) ^ 2 + x ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hy2_le hcoeff_nonneg
    linarith
  have hh1 : (x - x ^ 3) / 3 + (3 - x) / (3 * (1 + x)) * ((1 - x ^ 2) / 2) ^ 2 + x ^ 3 =
      (3 - 2 * x ^ 2 + 12 * x ^ 3 - x ^ 4) / 12 := by
    field_simp [h1x]
    ring
  have hfac : 1 - (3 - 2 * x ^ 2 + 12 * x ^ 3 - x ^ 4) / 12 =
      (1 - x) * (9 + 9 * x + 11 * x ^ 2 - x ^ 3) / 12 := by
    ring
  have hpos_fac : 0 ≤ (1 - x) * (9 + 9 * x + 11 * x ^ 2 - x ^ 3) / 12 := by
    have hpoly : 9 + 9 * x + 11 * x ^ 2 - x ^ 3 =
        9 + 9 * x + 10 * x ^ 2 + x ^ 2 * (1 - x) := by ring
    rw [hpoly]
    refine div_nonneg (mul_nonneg (by linarith) ?_) (by norm_num)
    nlinarith [sq_nonneg x]
  linarith

/-- Sharpness of Theorem 1(a): `oddKoebeFun` lies in $\mathcal{U}$, satisfies $a_2 = 0$, and
attains $\|H_2(3)(\mathrm{oddKoebeFun})\| = 1$. -/
theorem thm_1a_sharp :
    IsClassU oddKoebeFun ∧ Complex.taylorCoeffZero oddKoebeFun 2 = 0 ∧
      ‖secondHankelDet oddKoebeFun 3‖ = 1 :=
  ⟨isClassU_oddKoebeFun, taylorCoeffZero_oddKoebeFun_even 1,
    norm_secondHankelDet_oddKoebeFun 3⟩

/-! ### Theorem 1(b): the extremal root $x_0$ and general bound on $\mathcal{U}$ -/

private lemma exists_thm1bRoot :
    ∃ x ∈ Set.Ioo (0.661823 : ℝ) 0.661824, x ^ 3 - 6 * x ^ 2 - x + 3 = 0 := by
  let g : ℝ → ℝ := fun x ↦ -(x ^ 3 - 6 * x ^ 2 - x + 3)
  have hg_cont : ContinuousOn g (Set.Icc (0.661823 : ℝ) 0.661824) := by fun_prop
  have hga : g 0.661823 < 0 := by dsimp [g]; norm_num
  have hgb : 0 < g 0.661824 := by dsimp [g]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0.661823) (g 0.661824) := ⟨hga.le, hgb.le⟩
  obtain ⟨x, hx_mem, hxg⟩ :=
    intermediate_value_Icc (by norm_num : (0.661823 : ℝ) ≤ 0.661824) hg_cont hmem
  have hx_root : x ^ 3 - 6 * x ^ 2 - x + 3 = 0 := by
    dsimp [g] at hxg
    linarith
  have hxa : x ≠ 0.661823 := by
    intro h
    subst h
    dsimp [g] at hga
    linarith
  have hxb : x ≠ 0.661824 := by
    intro h
    subst h
    dsimp [g] at hgb
    linarith
  exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 hxa.symm, lt_of_le_of_ne hx_mem.2 hxb⟩, hx_root⟩

/-- The unique root $x_0 \in [0, 1]$ of $x^3 - 6 x^2 - x + 3 = 0$ maximizing
$\frac{1}{4}(1 + 12 x - 2 x^2 - 8 x^3 + x^4)$. -/
noncomputable def thm1bRoot : ℝ := Classical.choose exists_thm1bRoot

/-- Location of `thm1bRoot` in the open interval $(0.661823, 0.661824)$. -/
theorem thm1bRoot_mem : thm1bRoot ∈ Set.Ioo (0.661823 : ℝ) 0.661824 :=
  (Classical.choose_spec exists_thm1bRoot).1

/-- Polynomial equation satisfied by `thm1bRoot`. -/
theorem thm1bRoot_eq : thm1bRoot ^ 3 - 6 * thm1bRoot ^ 2 - thm1bRoot + 3 = 0 :=
  (Classical.choose_spec exists_thm1bRoot).2

private lemma strictAntiOn_thm1bPoly :
    StrictAntiOn (fun x : ℝ ↦ x ^ 3 - 6 * x ^ 2 - x + 3) (Set.Icc 0 1) := by
  intro y hy x hx hyx
  have hdiff : (x ^ 3 - 6 * x ^ 2 - x + 3) - (y ^ 3 - 6 * y ^ 2 - y + 3) =
      (x - y) * (x ^ 2 + x * y + y ^ 2 - 6 * x - 6 * y - 1) := by ring
  have hfac_neg : x ^ 2 + x * y + y ^ 2 - 6 * x - 6 * y - 1 < 0 := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hmul : (x - y) * (x ^ 2 + x * y + y ^ 2 - 6 * x - 6 * y - 1) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hyx) hfac_neg
  linarith

/-- Uniqueness of `thm1bRoot` as a root of $x^3 - 6 x^2 - x + 3 = 0$ in $[0, 1]$. -/
theorem thm1bRoot_unique {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hroot : x ^ 3 - 6 * x ^ 2 - x + 3 = 0) : x = thm1bRoot := by
  have hx0_mem : thm1bRoot ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [thm1bRoot_mem.1], by linarith [thm1bRoot_mem.2]⟩
  rcases lt_trichotomy x thm1bRoot with hlt | heq | hgt
  · have hstrict := strictAntiOn_thm1bPoly ⟨hx0, hx1⟩ hx0_mem hlt
    linarith [thm1bRoot_eq]
  · exact heq
  · have hstrict := strictAntiOn_thm1bPoly hx0_mem ⟨hx0, hx1⟩ hgt
    linarith [thm1bRoot_eq]

/-- The exact upper bound $\varphi(x_0) = \frac{1}{4}(1 + 12 x_0 - 2 x_0^2 - 8 x_0^3 + x_0^4)$
for Theorem 1(b). -/
noncomputable def thm1bBound : ℝ :=
  (1 + 12 * thm1bRoot - 2 * thm1bRoot ^ 2 - 8 * thm1bRoot ^ 3 + thm1bRoot ^ 4) / 4

/-- Definitional formula for `thm1bBound`. -/
theorem thm1bBound_def :
    thm1bBound =
      (1 + 12 * thm1bRoot - 2 * thm1bRoot ^ 2 - 8 * thm1bRoot ^ 3 + thm1bRoot ^ 4) / 4 := by
  rw [thm1bBound]

private lemma thm1bPhi_sub_eq (x x₀ : ℝ) :
    (1 + 12 * x₀ - 2 * x₀ ^ 2 - 8 * x₀ ^ 3 + x₀ ^ 4) / 4 -
        (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) / 4 =
      (x - x₀) ^ 2 / 4 *
          ((2 + 24 * x₀ - 6 * x₀ ^ 2) + (8 - 4 * x₀) * (x - x₀) - (x - x₀) ^ 2) +
        (x₀ ^ 3 - 6 * x₀ ^ 2 - x₀ + 3) * (x₀ - x) := by
  ring

private lemma thm1bPhi_le_thm1bBound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) / 4 ≤ thm1bBound := by
  rw [thm1bBound_def]
  have hid := thm1bPhi_sub_eq x thm1bRoot
  rw [thm1bRoot_eq, zero_mul, add_zero] at hid
  have hmem := thm1bRoot_mem
  have h0_lo : (0.661823 : ℝ) < thm1bRoot := hmem.1
  have h0_hi : thm1bRoot < 0.661824 := hmem.2
  have hquad0 : 15 ≤ 2 + 24 * thm1bRoot - 6 * thm1bRoot ^ 2 := by nlinarith
  have hdx_lo : -1 ≤ x - thm1bRoot := by linarith
  have hdx_hi : x - thm1bRoot ≤ 1 := by linarith
  have hdx_sq : (x - thm1bRoot) ^ 2 ≤ 1 := by nlinarith
  have hlin : -8 ≤ (8 - 4 * thm1bRoot) * (x - thm1bRoot) := by nlinarith
  have hq : 0 ≤ (2 + 24 * thm1bRoot - 6 * thm1bRoot ^ 2) +
      (8 - 4 * thm1bRoot) * (x - thm1bRoot) - (x - thm1bRoot) ^ 2 := by linarith
  have hnonneg : 0 ≤ (x - thm1bRoot) ^ 2 / 4 *
      ((2 + 24 * thm1bRoot - 6 * thm1bRoot ^ 2) +
        (8 - 4 * thm1bRoot) * (x - thm1bRoot) - (x - thm1bRoot) ^ 2) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hq
  linarith

/-- Numerical enclosure $1.4846575 < \mathrm{thm1bBound} < 1.48465752$. -/
theorem thm1bBound_bounds : (1.4846575 : ℝ) < thm1bBound ∧ thm1bBound < 1.48465752 := by
  have hlo_pt : (1.4846575 : ℝ) <
      (1 + 12 * (0.661823 : ℝ) - 2 * 0.661823 ^ 2 - 8 * 0.661823 ^ 3 + 0.661823 ^ 4) / 4 := by
    norm_num
  have hlo : (1.4846575 : ℝ) < thm1bBound :=
    lt_of_lt_of_le hlo_pt (thm1bPhi_le_thm1bBound (by norm_num) (by norm_num))
  have hid := thm1bPhi_sub_eq 0.661823 thm1bRoot
  rw [← thm1bBound_def, thm1bRoot_eq, zero_mul, add_zero] at hid
  have hmem := thm1bRoot_mem
  have hdx_abs : (0.661823 - thm1bRoot) ^ 2 ≤ (1e-6 : ℝ) ^ 2 := by nlinarith [hmem.1, hmem.2]
  have hquad_hi : (2 + 24 * thm1bRoot - 6 * thm1bRoot ^ 2) +
      (8 - 4 * thm1bRoot) * (0.661823 - thm1bRoot) - (0.661823 - thm1bRoot) ^ 2 ≤ 20 := by
    nlinarith [hmem.1, hmem.2]
  have hdiff_le : thm1bBound -
      (1 + 12 * (0.661823 : ℝ) - 2 * 0.661823 ^ 2 - 8 * 0.661823 ^ 3 + 0.661823 ^ 4) / 4 ≤
      (1e-6 : ℝ) ^ 2 / 4 * 20 := by
    have hdx_nonneg : 0 ≤ (0.661823 - thm1bRoot) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
    have hq_nonneg : 0 ≤ (2 + 24 * thm1bRoot - 6 * thm1bRoot ^ 2) +
        (8 - 4 * thm1bRoot) * (0.661823 - thm1bRoot) - (0.661823 - thm1bRoot) ^ 2 := by
      nlinarith [hmem.1, hmem.2]
    nlinarith
  have hhi_pt :
      (1 + 12 * (0.661823 : ℝ) - 2 * 0.661823 ^ 2 - 8 * 0.661823 ^ 3 + 0.661823 ^ 4) / 4 +
        (1e-6 : ℝ) ^ 2 / 4 * 20 < 1.48465752 := by
    norm_num
  exact ⟨hlo, by linarith⟩

/-- Combined specification of `thm1bRoot` and `thm1bBound`. -/
theorem thm1bBound_spec :
    thm1bRoot ∈ Set.Ioo (0.661823 : ℝ) 0.661824 ∧
      thm1bRoot ^ 3 - 6 * thm1bRoot ^ 2 - thm1bRoot + 3 = 0 ∧
      (1.4846575 : ℝ) < thm1bBound ∧ thm1bBound < 1.48465752 :=
  ⟨thm1bRoot_mem, thm1bRoot_eq, thm1bBound_bounds.1, thm1bBound_bounds.2⟩

/-- **Theorem 1(b)**: for every $f \in \mathcal{U}$,
$\|H_2(3)(f)\| \le \mathrm{thm1bBound}$. Uses
`Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht` to bound $\|a_3\| \le 3$. -/
theorem thm_1b_norm_secondHankelDet_three_le {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖secondHankelDet f 3‖ ≤ thm1bBound := by
  set x := ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖
  set y := ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖
  set z := ‖Complex.taylorCoeffZero (classUSchwarz f) 3‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := norm_classUSchwarz_coeff_one_le hf
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy_bd : y ≤ (1 - x ^ 2) / 2 := norm_classUSchwarz_coeff_two_le hf
  have hz_bd : z ≤ (1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3 := norm_classUSchwarz_coeff_three_le hf
  have ha2_bd : ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := hf.norm_taylorCoeffZero_two_le_two
  have ha3_bd : ‖Complex.taylorCoeffZero (classUSchwarz f) 1 +
      Complex.taylorCoeffZero f 2 ^ 2‖ ≤ 3 := by
    rw [← taylorCoeffZero_three_eq_of_isClassU hf, Complex.taylorCoeffZero_def]
    simpa using Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht
      hf.isSchlicht (n := 3) (by omega)
  have hbase : ‖secondHankelDet f 3‖ ≤ 3 * z + 4 * x * y + x ^ 3 + y ^ 2 := by
    have h0 := norm_secondHankelDet_three_le_of_isClassU hf
    have hz0 : 0 ≤ z := norm_nonneg _
    have ht1 : ‖Complex.taylorCoeffZero (classUSchwarz f) 1 +
        Complex.taylorCoeffZero f 2 ^ 2‖ * z ≤ 3 * z :=
      mul_le_mul_of_nonneg_right ha3_bd hz0
    have ht2 : 2 * ‖Complex.taylorCoeffZero f 2‖ * x * y ≤ 4 * x * y := by
      have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
      nlinarith
    linarith
  have h1x : 1 + x ≠ 0 := by linarith
  have hphi1 : 3 * z + 4 * x * y + x ^ 3 + y ^ 2 ≤
      1 - x ^ 2 + 4 * x / (1 + x) * y ^ 2 - 3 * y ^ 2 + 4 * x * y + x ^ 3 := by
    have h3z : 3 * z ≤ 1 - x ^ 2 - 4 * y ^ 2 / (1 + x) := by linarith
    have halg : 1 - x ^ 2 - 4 * y ^ 2 / (1 + x) + 4 * x * y + x ^ 3 + y ^ 2 =
        1 - x ^ 2 + 4 * x / (1 + x) * y ^ 2 - 3 * y ^ 2 + 4 * x * y + x ^ 3 := by
      field_simp [h1x]
      ring
    linarith
  have hpsi : 1 - x ^ 2 + 4 * x / (1 + x) * y ^ 2 - 3 * y ^ 2 + 4 * x * y + x ^ 3 ≤
      1 + x - 2 * x ^ 2 + x ^ 4 + 4 * x * y - 3 * y ^ 2 := by
    have hcoeff : 0 ≤ 4 * x / (1 + x) := div_nonneg (by linarith) (by linarith)
    have hy2_le : y ^ 2 ≤ ((1 - x ^ 2) / 2) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hy2_le hcoeff
    have halg : 1 - x ^ 2 + 4 * x / (1 + x) * ((1 - x ^ 2) / 2) ^ 2 -
        3 * y ^ 2 + 4 * x * y + x ^ 3 =
        1 + x - 2 * x ^ 2 + x ^ 4 + 4 * x * y - 3 * y ^ 2 := by
      field_simp [h1x]
      ring
    linarith
  rcases le_or_gt (3 * x ^ 2 + 4 * x - 3) 0 with hcase | hcase
  · have hquad : 4 * x * y - 3 * y ^ 2 ≤ 4 * x ^ 2 / 3 := by
      have hid : 4 * x ^ 2 / 3 - (4 * x * y - 3 * y ^ 2) = 3 * (y - 2 * x / 3) ^ 2 := by ring
      linarith [sq_nonneg (y - 2 * x / 3)]
    have hx_bd : x < 0.54 := by nlinarith
    have hx4_bd : x ^ 4 ≤ (0.54 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx_bd.le 4
    have hquad_x : x - 2 / 3 * x ^ 2 ≤ 3 / 8 := by nlinarith [sq_nonneg (x - 3 / 4)]
    have hnum : (1 : ℝ) + 3 / 8 + (0.54 : ℝ) ^ 4 < 1.4846575 := by norm_num
    have hle : 1 + x - 2 * x ^ 2 + x ^ 4 + 4 * x * y - 3 * y ^ 2 ≤
        1 + 3 / 8 + (0.54 : ℝ) ^ 4 := by linarith
    exact (hbase.trans hphi1).trans (hpsi.trans (hle.trans (hnum.trans thm1bBound_bounds.1).le))
  · have hquad : 4 * x * y - 3 * y ^ 2 ≤
        4 * x * ((1 - x ^ 2) / 2) - 3 * ((1 - x ^ 2) / 2) ^ 2 := by
      have hid : 4 * x * ((1 - x ^ 2) / 2) - 3 * ((1 - x ^ 2) / 2) ^ 2 - (4 * x * y - 3 * y ^ 2) =
          ((1 - x ^ 2) / 2 - y) * (4 * x - 3 * ((1 - x ^ 2) / 2 + y)) := by ring
      have hf1 : 0 ≤ (1 - x ^ 2) / 2 - y := by linarith
      have hf2 : 0 ≤ 4 * x - 3 * ((1 - x ^ 2) / 2 + y) := by linarith
      linarith [mul_nonneg hf1 hf2]
    have hphi_eq : 1 + x - 2 * x ^ 2 + x ^ 4 +
        (4 * x * ((1 - x ^ 2) / 2) - 3 * ((1 - x ^ 2) / 2) ^ 2) =
        (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) / 4 := by ring
    have hle : 1 + x - 2 * x ^ 2 + x ^ 4 + 4 * x * y - 3 * y ^ 2 ≤
        (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) / 4 := by linarith
    exact (hbase.trans hphi1).trans (hpsi.trans (hle.trans (thm1bPhi_le_thm1bBound hx0 hx1)))

/-- Numerical corollary of Theorem 1(b): $\|H_2(3)(f)\| \le 1.48465752$ for every
$f \in \mathcal{U}$. -/
theorem thm_1b_norm_secondHankelDet_three_le_approx {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖secondHankelDet f 3‖ ≤ 1.48465752 :=
  (thm_1b_norm_secondHankelDet_three_le hf).trans thm1bBound_bounds.2.le

/-! ### Theorem 2: $H_2(4)(f)$ for $f \in \mathcal{U}$ with $a_2 = 0$ -/

/-- Exact expansion of $H_2(4)(f) = a_4 a_6 - a_5^2$ when $f \in \mathcal{U}$ and $a_2 = 0$:
$H_2(4)(f) = c_2 c_4 + 2 c_1 c_2^2 - c_3^2 - 2 c_1^2 c_3 - c_1^4$ (with $- c_1^4$ from
$-(c_3 + c_1^2)^2$, printed as $+ c_1^4$ in `arXiv:2212.06771v1`, `main.tex:277`). -/
theorem secondHankelDet_four_eq_of_isClassU_of_a2_zero {f : ℂ → ℂ} (hf : IsClassU f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) :
    secondHankelDet f 4 =
      Complex.taylorCoeffZero (classUSchwarz f) 2 *
          Complex.taylorCoeffZero (classUSchwarz f) 4 +
        2 * Complex.taylorCoeffZero (classUSchwarz f) 1 *
          Complex.taylorCoeffZero (classUSchwarz f) 2 ^ 2 -
        Complex.taylorCoeffZero (classUSchwarz f) 3 ^ 2 -
        2 * Complex.taylorCoeffZero (classUSchwarz f) 1 ^ 2 *
          Complex.taylorCoeffZero (classUSchwarz f) 3 -
        Complex.taylorCoeffZero (classUSchwarz f) 1 ^ 4 := by
  rw [secondHankelDet_four, taylorCoeffZero_four_eq_of_isClassU hf,
    taylorCoeffZero_five_eq_of_isClassU hf, taylorCoeffZero_six_eq_of_isClassU hf, ha2]
  ring

/-- Monotonicity of $g_2(t) = \frac{1}{72}(17 t^6 - 12 t^5 + 38 t^4 - 24 t^3 + 17 t^2 + 36 t)$
on $[0, 1]$, proved via positivity of its derivative on $[0, 1]$. -/
theorem monotoneOn_thm2_g2 :
    MonotoneOn
      (fun t : ℝ ↦
        (17 * t ^ 6 - 12 * t ^ 5 + 38 * t ^ 4 - 24 * t ^ 3 + 17 * t ^ 2 + 36 * t) / 72)
      (Set.Icc 0 1) := by
  let g₂ : ℝ → ℝ := fun t ↦
    (17 * t ^ 6 - 12 * t ^ 5 + 38 * t ^ 4 - 24 * t ^ 3 + 17 * t ^ 2 + 36 * t) / 72
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
  have ht0 : 0 ≤ t := ht_icc.1
  have ht1 : t ≤ 1 := ht_icc.2
  have hd : HasDerivAt g₂
      ((102 * t ^ 5 - 60 * t ^ 4 + 152 * t ^ 3 - 72 * t ^ 2 + 34 * t + 36) / 72) t := by
    have d6 := (hasDerivAt_pow 6 t).const_mul (17 : ℝ)
    have d5 := (hasDerivAt_pow 5 t).const_mul (12 : ℝ)
    have d4 := (hasDerivAt_pow 4 t).const_mul (38 : ℝ)
    have d3 := (hasDerivAt_pow 3 t).const_mul (24 : ℝ)
    have d2 := (hasDerivAt_pow 2 t).const_mul (17 : ℝ)
    have d1 := (hasDerivAt_id t).const_mul (36 : ℝ)
    have dnum := ((((d6.sub d5).add d4).sub d3).add d2).add d1
    simpa [g₂] using (dnum.div_const 72).congr_deriv (by ring)
  rw [hd.deriv]
  have hid : 102 * t ^ 5 - 60 * t ^ 4 + 152 * t ^ 3 - 72 * t ^ 2 + 34 * t + 36 =
      102 * t ^ 5 + 96 * t ^ 3 * (1 - t) + 56 * t ^ 3 + 36 * (1 - t ^ 2) ^ 2 + 34 * t := by ring
  rw [hid]
  refine div_nonneg ?_ (by norm_num)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

private lemma quad_le_one_of_bounds {A B C M u : ℝ} (hA : 0 ≤ A) (hu0 : 0 ≤ u) (huM : u ≤ M)
    (hC : C ≤ 1) (hM : A * M ^ 2 + B * M + C ≤ 1) : A * u ^ 2 + B * u + C ≤ 1 := by
  rcases eq_or_lt_of_le (hu0.trans huM) with hM0 | hMpos
  · have hu_zero : u = 0 := by linarith
    rw [hu_zero]
    linarith
  · have hconv : M * (A * u ^ 2 + B * u + C) =
        (M - u) * C + u * (A * M ^ 2 + B * M + C) - A * u * (M - u) * M := by ring
    have hMy : 0 ≤ M - u := sub_nonneg.mpr huM
    have hterm : 0 ≤ A * u * (M - u) * M := by positivity
    have h1 : (M - u) * C ≤ (M - u) * 1 := mul_le_mul_of_nonneg_left hC hMy
    have h2 : u * (A * M ^ 2 + B * M + C) ≤ u * 1 := mul_le_mul_of_nonneg_left hM hu0
    have hlin : M * (A * u ^ 2 + B * u + C) ≤ M * 1 := by linarith
    exact le_of_mul_le_mul_left hlin hMpos

private lemma thm2_real_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy_bd : y ≤ (1 - x ^ 2) / 2) :
    (1 - x ^ 2) / 2 * ((1 - x ^ 2 - 4 * y ^ 2) / 4) + 2 * x * y ^ 2 +
        ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) ^ 2 +
        2 * x ^ 2 * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) + x ^ 4 ≤ 1 := by
  let A : ℝ := 16 / (9 * (1 + x) ^ 2)
  let B : ℝ := 2 * x - (1 - x ^ 2) / 2 - 8 / 9 * (1 - x) - 8 * x ^ 2 / (3 * (1 + x))
  let C : ℝ := 17 / 72 * (1 - x ^ 2) ^ 2 + 2 / 3 * x ^ 2 * (1 - x ^ 2) + x ^ 4
  let M : ℝ := ((1 - x ^ 2) / 2) ^ 2
  have h1x : 1 + x ≠ 0 := by linarith
  have hid_quad :
      (1 - x ^ 2) / 2 * ((1 - x ^ 2 - 4 * y ^ 2) / 4) + 2 * x * y ^ 2 +
          ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) ^ 2 +
          2 * x ^ 2 * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) + x ^ 4 =
        A * (y ^ 2) ^ 2 + B * y ^ 2 + C := by
    dsimp [A, B, C]
    field_simp [h1x]
    ring
  have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
  have huM : y ^ 2 ≤ M := by dsimp [M]; nlinarith
  have hC_eq : C = (41 * x ^ 4 + 14 * x ^ 2 + 17) / 72 := by dsimp [C]; ring
  have hC_le : C ≤ 1 := by
    rw [hC_eq]
    have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
    linarith
  have hM_eq : A * M ^ 2 + B * M + C =
      (17 * x ^ 6 - 12 * x ^ 5 + 38 * x ^ 4 - 24 * x ^ 3 + 17 * x ^ 2 + 36 * x) / 72 := by
    dsimp [A, B, C, M]
    field_simp [h1x]
    ring
  have hM_le : A * M ^ 2 + B * M + C ≤ 1 := by
    rw [hM_eq]
    have hg1 :
        (17 * (1 : ℝ) ^ 6 - 12 * 1 ^ 5 + 38 * 1 ^ 4 - 24 * 1 ^ 3 + 17 * 1 ^ 2 + 36 * 1) / 72 =
          1 := by norm_num
    calc
      (17 * x ^ 6 - 12 * x ^ 5 + 38 * x ^ 4 - 24 * x ^ 3 + 17 * x ^ 2 + 36 * x) / 72
          ≤ (17 * (1 : ℝ) ^ 6 - 12 * 1 ^ 5 + 38 * 1 ^ 4 - 24 * 1 ^ 3 +
              17 * 1 ^ 2 + 36 * 1) / 72 :=
            monotoneOn_thm2_g2 ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
      _ = 1 := hg1
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  rw [hid_quad]
  exact quad_le_one_of_bounds hA_nonneg hu0 huM hC_le hM_le

/-- **Theorem 2**: if $f \in \mathcal{U}$ and $a_2 = 0$, then
$\|H_2(4)(f)\| \le 1$. Proved under standard Lean axioms. -/
theorem thm_2_norm_secondHankelDet_four_le_one {f : ℂ → ℂ} (hf : IsClassU f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) : ‖secondHankelDet f 4‖ ≤ 1 := by
  set c₁ := Complex.taylorCoeffZero (classUSchwarz f) 1
  set c₂ := Complex.taylorCoeffZero (classUSchwarz f) 2
  set c₃ := Complex.taylorCoeffZero (classUSchwarz f) 3
  set c₄ := Complex.taylorCoeffZero (classUSchwarz f) 4
  set x := ‖c₁‖
  set y := ‖c₂‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := norm_classUSchwarz_coeff_one_le hf
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy_bd : y ≤ (1 - x ^ 2) / 2 := norm_classUSchwarz_coeff_two_le hf
  have hc3_bd : ‖c₃‖ ≤ (1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3 :=
    norm_classUSchwarz_coeff_three_le hf
  have hc4_bd : ‖c₄‖ ≤ (1 - x ^ 2 - 4 * y ^ 2) / 4 := norm_classUSchwarz_coeff_four_le hf
  have hbase : ‖secondHankelDet f 4‖ ≤
      y * ‖c₄‖ + 2 * x * y ^ 2 + ‖c₃‖ ^ 2 + 2 * x ^ 2 * ‖c₃‖ + x ^ 4 := by
    rw [secondHankelDet_four_eq_of_isClassU_of_a2_zero hf ha2]
    have h1 : ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2 - c₃ ^ 2 - 2 * c₁ ^ 2 * c₃ - c₁ ^ 4‖ ≤
        ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2 - c₃ ^ 2 - 2 * c₁ ^ 2 * c₃‖ + ‖c₁ ^ 4‖ := norm_sub_le _ _
    have h2 : ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2 - c₃ ^ 2 - 2 * c₁ ^ 2 * c₃‖ ≤
        ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2 - c₃ ^ 2‖ + ‖2 * c₁ ^ 2 * c₃‖ := norm_sub_le _ _
    have h3 : ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2 - c₃ ^ 2‖ ≤
        ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2‖ + ‖c₃ ^ 2‖ := norm_sub_le _ _
    have h4 : ‖c₂ * c₄ + 2 * c₁ * c₂ ^ 2‖ ≤ ‖c₂ * c₄‖ + ‖2 * c₁ * c₂ ^ 2‖ := norm_add_le _ _
    have hn1 : ‖c₂ * c₄‖ = y * ‖c₄‖ := norm_mul _ _
    have hn2 : ‖2 * c₁ * c₂ ^ 2‖ = 2 * x * y ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hn3 : ‖c₃ ^ 2‖ = ‖c₃‖ ^ 2 := norm_pow _ _
    have hn4 : ‖2 * c₁ ^ 2 * c₃‖ = 2 * x ^ 2 * ‖c₃‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hn5 : ‖c₁ ^ 4‖ = x ^ 4 := norm_pow _ _
    linarith
  have hc4_nonneg : 0 ≤ ‖c₄‖ := norm_nonneg _
  have hc3_nonneg : 0 ≤ ‖c₃‖ := norm_nonneg _
  have ht1 : y * ‖c₄‖ ≤ (1 - x ^ 2) / 2 * ((1 - x ^ 2 - 4 * y ^ 2) / 4) := by
    have h_y : y * ‖c₄‖ ≤ (1 - x ^ 2) / 2 * ‖c₄‖ := mul_le_mul_of_nonneg_right hy_bd hc4_nonneg
    have hx2_le : 0 ≤ (1 - x ^ 2) / 2 := by nlinarith
    have h_c4 : (1 - x ^ 2) / 2 * ‖c₄‖ ≤ (1 - x ^ 2) / 2 * ((1 - x ^ 2 - 4 * y ^ 2) / 4) :=
      mul_le_mul_of_nonneg_left hc4_bd hx2_le
    exact h_y.trans h_c4
  have ht3 : ‖c₃‖ ^ 2 ≤ ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) ^ 2 := by nlinarith
  have ht4 : 2 * x ^ 2 * ‖c₃‖ ≤ 2 * x ^ 2 * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) :=
    mul_le_mul_of_nonneg_left hc3_bd (by positivity)
  have hstep : ‖secondHankelDet f 4‖ ≤
      (1 - x ^ 2) / 2 * ((1 - x ^ 2 - 4 * y ^ 2) / 4) + 2 * x * y ^ 2 +
        ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) ^ 2 +
        2 * x ^ 2 * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) + x ^ 4 := by
    linarith
  exact hstep.trans (thm2_real_bound hx0 hx1 hy0 hy_bd)

/-- Sharpness of Theorem 2: `oddKoebeFun` lies in $\mathcal{U}$, satisfies $a_2 = 0$, and
attains $\|H_2(4)(\mathrm{oddKoebeFun})\| = 1$. -/
theorem thm_2_sharp :
    IsClassU oddKoebeFun ∧ Complex.taylorCoeffZero oddKoebeFun 2 = 0 ∧
      ‖secondHankelDet oddKoebeFun 4‖ = 1 :=
  ⟨isClassU_oddKoebeFun, taylorCoeffZero_oddKoebeFun_even 1,
    norm_secondHankelDet_oddKoebeFun 4⟩

/-- Verification of `ObradovicTuneskiHankelConjecture` for $n \in \{3, 4\}$, proved under standard
Lean axioms from Theorems 1(a) and 2. -/
theorem obradovicTuneskiHankelConjecture_three_four {f : ℂ → ℂ} (hf : IsClassU f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n ≤ 4) :
    ‖secondHankelDet f n‖ ≤ 1 := by
  have hn : n = 3 ∨ n = 4 := by omega
  rcases hn with rfl | rfl
  · exact thm_1a_norm_secondHankelDet_three_le_one hf ha2
  · exact thm_2_norm_secondHankelDet_four_le_one hf ha2

end Papers.arxiv_2212_06771
