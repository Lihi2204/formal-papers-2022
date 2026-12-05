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

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.MellinTransform.Strip
public import Papers.arxiv_2209_06574.Combinatorics

import PaperLib.Analysis.SpecialFunctions.GammaMultiplication
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gauss--Legendre Multiplication, Mellin Scaling, and Mellin Analysis of $W_M$

Analytic foundations for Section 2 and Section 3 of Penson, Górska, Horzela, and Duchamp
(`arXiv:2209.06574`, *Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15):

1. **Mellin convolution and power-scaling laws** (Eqs. `\label{16/06-1}`):
   - `hasMellin_mellinMulConv_symm`: Mellin transform and multiplicative symmetry of the
     Mellin convolution $(f \star g)(x) = \int_0^\infty f(x/t) g(t)\,\frac{dt}{t} =
     \int_0^\infty g(x/t) f(t)\,\frac{dt}{t}$.
   - `hasMellin_cpow_mul_comp_rpow`, `mellin_cpow_mul_comp_rpow`: scaling identity
     $\mathcal{M}[x^b f(a x^h); s] = |h|^{-1} a^{-(s + b)/h} \mathcal{M}[f; (s + b)/h]$
     for $a > 0$ and $h \ne 0$.
2. **Gauss--Legendre multiplication formulas** (Eq. `\label{27.10.13-9}`):
   - Quadruplication ($n = 4$) and triplication ($n = 3$) formulas for `Complex.Gamma` and
     `Real.Gamma` proved directly via `Complex.prod_range_Gamma_add_div` and
     `Real.prod_range_Gamma_add_div`.
3. **Gamma-ratio transformation of $A(M, s - 1)$** (Eq. `\label{23/06-1}`):
   - `tildeA_eq_weightConst_mul_meijerGKernel`: algebraic identity equating
     $P(M) \Gamma(4s + 2M - 2) / (\Gamma(s)\Gamma(3s + 2M + 1))$ to
     $r_W(M) R^s \prod_{j=0}^3 \Gamma(\beta_M j + s) / \prod_{j=0}^3 \Gamma(\alpha_M j + s)$.
4. **Meijer G transformation laws** (Eqs. `\label{15/06-13}` and `\label{15/06-13b}`):
   - Argument inversion `meijerG_inv_eq` and power-shift `cpow_mul_meijerG_eq` on
     `MeasureTheory.holomorphicMellinInv c (Complex.meijerGKernel m n α β) z`.
5. **Vertical-strip decay, contour independence, support in $(0, R]$, and Mellin transform of
   $W_M$** (Eqs. `\label{23/06-5}`):
   - Uniform $O(|t|^{-5/2})$ vertical decay on compact strips in
     $\{\mathrm{Re}(s) > \frac{1}{2} - \frac{M}{2}\}$, contour-abscissa invariance
     `holomorphicMellinInv_tutte_eq_of_gt`, continuity `continuousOn_tutteWeight_Ioo`,
     support vanishing `meijerG_tutte_eq_zero_of_one_lt` on $(1, \infty)$, and the Mellin
     transform evaluation `hasMellin_tutteWeight` / `mellin_tutteWeight_eq`.

## Main declarations

* `Papers.arxiv_2209_06574.hasMellin_mellinMulConv_symm`,
  `Papers.arxiv_2209_06574.hasMellin_cpow_mul_comp_rpow`,
  `Papers.arxiv_2209_06574.mellin_cpow_mul_comp_rpow`.
* `Papers.arxiv_2209_06574.complex_Gamma_four_mul`,
  `Papers.arxiv_2209_06574.complex_Gamma_three_mul`,
  `Papers.arxiv_2209_06574.real_Gamma_four_mul`,
  `Papers.arxiv_2209_06574.real_Gamma_three_mul`.
* `Papers.arxiv_2209_06574.tildeA_eq_weightConst_mul_meijerGKernel`.
* `Papers.arxiv_2209_06574.meijerG_inv_eq`,
  `Papers.arxiv_2209_06574.cpow_mul_meijerG_eq`.
* `Papers.arxiv_2209_06574.holomorphicMellinInv_tutte_eq_of_gt`,
  `Papers.arxiv_2209_06574.tutteWeight_eq_holomorphicMellinInv`,
  `Papers.arxiv_2209_06574.continuousOn_tutteWeight_Ioo`,
  `Papers.arxiv_2209_06574.meijerG_tutte_eq_zero_of_one_lt`,
  `Papers.arxiv_2209_06574.hasMellin_tutteWeight`,
  `Papers.arxiv_2209_06574.mellin_tutteWeight_eq`.

## Source correspondence

* `Tutte-arXiv-cor.tex`:
  - Eq. `\label{16/06-1}`: `hasMellin_mellinMulConv_symm`.
  - Eq. `\label{21/06-4}`: `hasMellin_cpow_mul_comp_rpow`, `mellin_cpow_mul_comp_rpow`.
  - Eq. `\label{27.10.13-9}`: `complex_Gamma_four_mul`, `complex_Gamma_three_mul`,
    `real_Gamma_four_mul`, `real_Gamma_three_mul`.
  - Eqs. `\label{15/06-13}`, `\label{15/06-13b}`: `meijerG_inv_eq`, `cpow_mul_meijerG_eq`.
  - Eq. `\label{23/06-1}`: `tildeA_eq_weightConst_mul_meijerGKernel`.
  - Eqs. `\label{23/06-5}`, `\label{28/06-1}`: `holomorphicMellinInv_tutte_eq_of_gt`,
    `tutteWeight_eq_holomorphicMellinInv`, `continuousOn_tutteWeight_Ioo`,
    `meijerG_tutte_eq_zero_of_one_lt`, `hasMellin_tutteWeight`, `mellin_tutteWeight_eq`.

## Formalization Notes

* Eq. `\label{28/06-1}` in `Tutte-arXiv-cor.tex` states the lower convergence bound for the Mellin
  transform of $W_M(x)$ as $\frac{1}{4} - \frac{M}{2} \le s$; the exact pole abscissa is
  $-\min_{1 \le j \le 4} \beta_j = \frac{1}{2} - \frac{M}{2} < \mathrm{Re}(s)$ (which still
  contains every moment index $s = n + 1$ for $n \ge 0$).
-/

public section

namespace Papers.arxiv_2209_06574

open Complex Filter Finset MeasureTheory Real Set
open scoped Topology Nat

/-! ### 1. Mellin Convolution and Power-Scaling -/

/-- **Mellin convolution identity and commutativity** (Eq. `\label{16/06-1}`):
if $f, g : \mathbb{R} \to \mathbb{C}$ have Mellin transforms $f^\star(s)$ and $g^\star(s)$ at $s$,
then their multiplicative convolution $(f \star g)(x) = \int_0^\infty f(x/t) g(t)\,\frac{dt}{t} =
\int_0^\infty g(x/t) f(t)\,\frac{dt}{t}$ has Mellin transform $f^\star(s) g^\star(s)$ at $s$. -/
theorem hasMellin_mellinMulConv_symm {f g : ℝ → ℂ} {s fStar gStar : ℂ}
    (hf : HasMellin f s fStar) (hg : HasMellin g s gStar) :
    HasMellin (mellinMulConv f g) s (fStar * gStar) ∧
      ∀ {x : ℝ}, 0 < x →
        (∫ t : ℝ in Set.Ioi 0, t⁻¹ • (f (x / t) * g t)) =
          ∫ t : ℝ in Set.Ioi 0, t⁻¹ • (g (x / t) * f t) := by
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · have hm := hasMellin_mellinMulConv hf.1 hg.1
    rwa [hf.2, hg.2] at hm
  · rw [← mellinMulConv_eq_integral f g x, ← mellinMulConv_eq_integral g f x]
    exact mellinMulConv_comm f g hx

/-- **Mellin power-scaling law** (Eq. `\label{21/06-4}`): for $a > 0$, $h \ne 0$, and $b, s \in
\mathbb{C}$,
$$\mathcal{M}[x^b f(a x^h); s] = |h|^{-1} a^{-(s + b)/h} \mathcal{M}[f; (s + b)/h].$$ -/
theorem mellin_cpow_mul_comp_rpow (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (h : ℝ) (b s : ℂ) :
    mellin (fun x : ℝ ↦ (x : ℂ) ^ b * f (a * x ^ h)) s =
      ((|h| : ℝ) : ℂ)⁻¹ * (a : ℂ) ^ (-(s + b) / (h : ℂ)) *
        mellin f ((s + b) / (h : ℂ)) := by
  have h1 :
      (fun x : ℝ ↦ (x : ℂ) ^ b * f (a * x ^ h)) =
      fun x : ℝ ↦ (x : ℂ) ^ b • (fun y : ℝ ↦ f (a * y)) (x ^ h) := by
    ext x; simp [smul_eq_mul]
  rw [h1, mellin_cpow_smul, mellin_comp_rpow (fun y : ℝ ↦ f (a * y)) (s + b) h,
    mellin_comp_mul_left f ((s + b) / (h : ℂ)) ha, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv]
  have hneg : -((s + b) / (h : ℂ)) = -(s + b) / (h : ℂ) := by ring
  rw [hneg]
  ring

/-- Convergence and value of the Mellin power-scaling law (Eq. `\label{21/06-4}`): for $a > 0$,
$h \ne 0$, and $b, s \in \mathbb{C}$, if $\mathcal{M}[f]$ converges at $(s + b) / h$, then
$\mathcal{M}[x^b f(a x^h)]$ converges at $s$ with value
$|h|^{-1} a^{-(s + b)/h} \mathcal{M}[f; (s + b)/h]$. -/
theorem hasMellin_cpow_mul_comp_rpow {f : ℝ → ℂ} {a h : ℝ} (ha : 0 < a) (hh : h ≠ 0)
    {b s fStar : ℂ} (hf : HasMellin f ((s + b) / (h : ℂ)) fStar) :
    HasMellin (fun x : ℝ ↦ (x : ℂ) ^ b * f (a * x ^ h)) s
      (((|h| : ℝ) : ℂ)⁻¹ * (a : ℂ) ^ (-(s + b) / (h : ℂ)) * fStar) := by
  have hconv : MellinConvergent (fun x : ℝ ↦ (x : ℂ) ^ b * f (a * x ^ h)) s := by
    have h1 :
        (fun x : ℝ ↦ (x : ℂ) ^ b * f (a * x ^ h)) =
        fun x : ℝ ↦ (x : ℂ) ^ b • (fun y : ℝ ↦ f (a * y)) (x ^ h) := by
      ext x; simp [smul_eq_mul]
    rw [h1, MellinConvergent.cpow_smul,
      MellinConvergent.comp_rpow (f := fun y : ℝ ↦ f (a * y)) hh,
      MellinConvergent.comp_mul_left ha]
    exact hf.1
  refine ⟨hconv, ?_⟩
  rw [mellin_cpow_mul_comp_rpow f ha h b s, hf.2]

/-! ### 2. Gauss--Legendre Multiplication Formulas ($n = 4$ and $n = 3$) -/

/-- **Gauss--Legendre quadruplication formula** ($n = 4$) for `Complex.Gamma`:
$$\Gamma(4 z) = (2\pi)^{-3/2} 4^{4z - 1/2}
\Gamma(z)\Gamma(z + \tfrac{1}{4})\Gamma(z + \tfrac{1}{2})\Gamma(z + \tfrac{3}{4}).$$ -/
theorem complex_Gamma_four_mul (z : ℂ) :
    Complex.Gamma (4 * z) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(3 : ℂ) / 2) * (4 : ℂ) ^ (4 * z - 1 / 2) *
        Complex.Gamma z * Complex.Gamma (z + 1 / 4) *
        Complex.Gamma (z + 1 / 2) * Complex.Gamma (z + 3 / 4) := by
  have h := Complex.prod_range_Gamma_add_div (q := 4) (by decide) z
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one] at h
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  have h24 : (2 : ℂ) / 4 = 1 / 2 := by norm_num
  have hexp1 : ((4 : ℂ) - 1) / 2 = (3 : ℂ) / 2 := by norm_num
  have hexp2 : (1 : ℂ) / 2 - 4 * z = -(4 * z - 1 / 2) := by ring
  rw [h24, hexp1, hexp2, Complex.cpow_neg (4 : ℂ) (4 * z - 1 / 2)] at h
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h4_ne : (4 : ℂ) ≠ 0 := by norm_num
  have hp1 : ((2 * Real.pi : ℝ) : ℂ) ^ ((3 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi_ne)
  have hp2 : (4 : ℂ) ^ (4 * z - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h4_ne)
  have hneg32 : (-(3 : ℂ) / 2) = -((3 : ℂ) / 2) := by ring
  rw [hneg32, Complex.cpow_neg ((2 * Real.pi : ℝ) : ℂ) ((3 : ℂ) / 2)]
  have hprod :
      Complex.Gamma (4 * z) =
        (((2 * Real.pi : ℝ) : ℂ) ^ ((3 : ℂ) / 2))⁻¹ * (4 : ℂ) ^ (4 * z - 1 / 2) *
          (Complex.Gamma z * Complex.Gamma (z + 1 / 4) *
            Complex.Gamma (z + 1 / 2) * Complex.Gamma (z + 3 / 4)) := by
    rw [h, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hp1, hp2]
  rw [hprod]
  ring

/-- **Gauss--Legendre triplication formula** ($n = 3$) for `Complex.Gamma`:
$$\Gamma(3 z) = (2\pi)^{-1} 3^{3z - 1/2}
\Gamma(z)\Gamma(z + \tfrac{1}{3})\Gamma(z + \tfrac{2}{3}).$$ -/
theorem complex_Gamma_three_mul (z : ℂ) :
    Complex.Gamma (3 * z) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (3 : ℂ) ^ (3 * z - 1 / 2) *
        Complex.Gamma z * Complex.Gamma (z + 1 / 3) * Complex.Gamma (z + 2 / 3) := by
  have h := Complex.prod_range_Gamma_add_div (q := 3) (by decide) z
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  have hexp1 : ((3 : ℂ) - 1) / 2 = 1 := by norm_num
  have hexp2 : (1 : ℂ) / 2 - 3 * z = -(3 * z - 1 / 2) := by ring
  rw [hexp1, hexp2, Complex.cpow_one, Complex.cpow_neg (3 : ℂ) (3 * z - 1 / 2)] at h
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have hp3 : (3 : ℂ) ^ (3 * z - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h3_ne)
  have hprod :
      Complex.Gamma (3 * z) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (3 : ℂ) ^ (3 * z - 1 / 2) *
          (Complex.Gamma z * Complex.Gamma (z + 1 / 3) * Complex.Gamma (z + 2 / 3)) := by
    rw [h, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [h2pi_ne, hp3]
  rw [hprod]
  ring

/-- **Gauss--Legendre quadruplication formula** ($n = 4$) for `Real.Gamma`. -/
theorem real_Gamma_four_mul (x : ℝ) :
    Real.Gamma (4 * x) =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (4 : ℝ) ^ (4 * x - 1 / 2) *
        Real.Gamma x * Real.Gamma (x + 1 / 4) *
        Real.Gamma (x + 1 / 2) * Real.Gamma (x + 3 / 4) := by
  have h := Real.prod_range_Gamma_add_div (q := 4) (by decide) x
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one] at h
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  have h24 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  have hexp1 : ((4 : ℝ) - 1) / 2 = (3 : ℝ) / 2 := by norm_num
  have hexp2 : (1 : ℝ) / 2 - 4 * x = -(4 * x - 1 / 2) := by ring
  rw [h24, hexp1, hexp2, Real.rpow_neg (by norm_num)] at h
  have hp1 : (2 * Real.pi) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hp2 : (4 : ℝ) ^ (4 * x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hneg32 : (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) := by ring
  rw [hneg32, Real.rpow_neg (by positivity)]
  have hprod :
      Real.Gamma (4 * x) =
        ((2 * Real.pi) ^ ((3 : ℝ) / 2))⁻¹ * (4 : ℝ) ^ (4 * x - 1 / 2) *
          (Real.Gamma x * Real.Gamma (x + 1 / 4) *
            Real.Gamma (x + 1 / 2) * Real.Gamma (x + 3 / 4)) := by
    rw [h]
    field_simp [hp1, hp2]
  rw [hprod]
  ring

/-- **Gauss--Legendre triplication formula** ($n = 3$) for `Real.Gamma`. -/
theorem real_Gamma_three_mul (x : ℝ) :
    Real.Gamma (3 * x) =
      (2 * Real.pi)⁻¹ * (3 : ℝ) ^ (3 * x - 1 / 2) *
        Real.Gamma x * Real.Gamma (x + 1 / 3) * Real.Gamma (x + 2 / 3) := by
  have h := Real.prod_range_Gamma_add_div (q := 3) (by decide) x
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  have hexp1 : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
  have hexp2 : (1 : ℝ) / 2 - 3 * x = -(3 * x - 1 / 2) := by ring
  rw [hexp1, hexp2, Real.rpow_one, Real.rpow_neg (by norm_num)] at h
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hp3 : (3 : ℝ) ^ (3 * x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hprod :
      Real.Gamma (3 * x) =
        (2 * Real.pi)⁻¹ * (3 : ℝ) ^ (3 * x - 1 / 2) *
          (Real.Gamma x * Real.Gamma (x + 1 / 3) * Real.Gamma (x + 2 / 3)) := by
    rw [h]
    field_simp [h2pi_ne, hp3]
  rw [hprod]
  ring

/-! ### 3. Gamma-Ratio Formula for $\tilde{A}(M, s) = A(M, s - 1)$ -/

/-- Specialization of `Complex.meijerGKernel` to $(m, n, p, q) = (4, 0, 4, 4)$. -/
theorem meijerGKernel_four_zero (α β : Fin 4 → ℂ) (s : ℂ) :
    Complex.meijerGKernel 4 0 α β s =
      (∏ j : Fin 4, Complex.Gamma (β j + s)) / (∏ j : Fin 4, Complex.Gamma (α j + s)) := by
  rw [Complex.meijerGKernel_def]
  have h1 : ∀ j : Fin 4, (if j.val < 4 then Complex.Gamma (β j + s) else
      (Complex.Gamma (1 - β j - s))⁻¹) = Complex.Gamma (β j + s) := fun j ↦
    ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
  have h2 : ∀ j : Fin 4, (if j.val < 0 then Complex.Gamma (1 - α j - s) else
      (Complex.Gamma (α j + s))⁻¹) = (Complex.Gamma (α j + s))⁻¹ := fun j ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero j.val)
  simp_rw [h1, h2, Finset.prod_inv_distrib, ← div_eq_mul_inv]

private lemma tuttePrefactor_const_ratio (M : ℕ) (s : ℂ) :
    ((tuttePrefactor M : ℝ) : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) ^ (-(3 : ℂ) / 2) *
          (4 : ℂ) ^ (4 * s + 2 * (M : ℂ) - 2 - 1 / 2)) /
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (3 : ℂ) ^ (3 * s + 2 * (M : ℂ) + 1 - 1 / 2)) =
      ((weightConst M : ℝ) : ℂ) * ((tutteRadius : ℝ) : ℂ) ^ s := by
  rw [weightConst_def, tutteRadius_def]
  have h2_ne : ((2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have h3_ne : ((3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have h44_eq : (((4 : ℝ) ^ 4 : ℝ) : ℂ) ^ s = ((2 : ℝ) : ℂ) ^ (8 * s) := by
    rw [show ((4 : ℝ) ^ 4 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num,
      ← Complex.cpow_mul_ofReal_nonneg (by norm_num)]
    congr 1
  have h4_cpow : (4 : ℂ) ^ (4 * s + 2 * (M : ℂ) - 2 - 1 / 2) =
      (((4 : ℝ) ^ 4 : ℝ) : ℂ) ^ s * (((2 : ℝ) ^ (4 * (M : ℝ) - 5) : ℝ) : ℂ) := by
    rw [h44_eq]
    conv_lhs => arg 1; rw [show (4 : ℂ) = (((2 : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) by norm_num]
    rw [← Complex.cpow_mul_ofReal_nonneg (by norm_num),
      Complex.ofReal_cpow (by norm_num), ← Complex.cpow_add _ _ h2_ne]
    congr 1; push_cast; ring
  have h33_eq : (((3 : ℝ) ^ 3 : ℝ) : ℂ) ^ s = ((3 : ℝ) : ℂ) ^ (3 * s) := by
    rw [show ((3 : ℝ) ^ 3 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Complex.cpow_mul_ofReal_nonneg (by norm_num)]
    congr 1
  have h3_cpow : (3 : ℂ) ^ (3 * s + 2 * (M : ℂ) + 1 - 1 / 2) =
      (((3 : ℝ) ^ 3 : ℝ) : ℂ) ^ s * (((3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    rw [h33_eq, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow (by norm_num), ← Complex.cpow_add _ _ h3_ne]
    congr 1; push_cast; ring
  have hR_cpow : (((4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 : ℝ) : ℂ) ^ s =
      (((4 : ℝ) ^ 4 : ℝ) : ℂ) ^ s / (((3 : ℝ) ^ 3 : ℝ) : ℂ) ^ s := by
    have ha : (0 : ℝ) < (4 : ℝ) ^ 4 := by positivity
    have hb : (0 : ℝ) < (3 : ℝ) ^ 3 := by positivity
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
      ← Complex.exp_sub, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
      ← Complex.ofReal_log (div_pos ha hb).le, Real.log_div ha.ne' hb.ne', Complex.ofReal_sub]
    congr 1; ring
  rw [h4_cpow, h3_cpow, hR_cpow]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h3pow_ne : (((3 : ℝ) ^ 3 : ℝ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have h3M_ne : (((3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hconst_real :
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) - 5) /
        ((2 * Real.pi)⁻¹ * (3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2)) =
      (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) /
        (192 * Real.sqrt Real.pi) := by
    have hpi_pos := Real.pi_pos
    have h2pi_split : (2 * Real.pi) ^ (-(3 : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.pi ^ (-(3 : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) hpi_pos.le
    have hpi_three_halves : Real.pi ^ (-(3 : ℝ) / 2) * (2 * Real.pi) =
        2 / Real.sqrt Real.pi := by
      calc Real.pi ^ (-(3 : ℝ) / 2) * (2 * Real.pi)
          = 2 * (Real.pi ^ (-(3 : ℝ) / 2) * Real.pi ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * Real.pi ^ (-(3 : ℝ) / 2 + 1) := by rw [← Real.rpow_add hpi_pos]
        _ = 2 * Real.pi ^ (-(1 / 2 : ℝ)) := by congr 2; norm_num
        _ = 2 / Real.pi ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg hpi_pos.le, div_eq_mul_inv]; ring
        _ = 2 / Real.sqrt Real.pi := by rw [← Real.sqrt_eq_rpow]
    have h2_combine : (2 : ℝ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) - 5) * 2 =
        (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) / 64 := by
      calc (2 : ℝ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) - 5) * 2
          = (2 : ℝ) ^ (-(3 : ℝ) / 2 + (4 * (M : ℝ) - 5)) * (2 : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add (by norm_num), Real.rpow_one]
        _ = (2 : ℝ) ^ (-(3 : ℝ) / 2 + (4 * (M : ℝ) - 5) + 1) := by
            rw [← Real.rpow_add (by norm_num)]
        _ = (2 : ℝ) ^ ((4 * (M : ℝ) + (1 : ℝ) / 2) + (-6 : ℝ)) := by congr 1; ring
        _ = (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) * (2 : ℝ) ^ (-6 : ℝ) :=
            Real.rpow_add (by norm_num) _ _
        _ = (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) / 64 := by
            rw [Real.rpow_neg (by norm_num), div_eq_mul_inv]; norm_num; ring
    have h3_combine : ((3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2))⁻¹ =
        (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) / 3 := by
      calc ((3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2))⁻¹
          = (3 : ℝ) ^ (-(2 * (M : ℝ) + 1 / 2)) := (Real.rpow_neg (by norm_num) _).symm
        _ = (3 : ℝ) ^ (((1 : ℝ) / 2 - 2 * (M : ℝ)) + (-1 : ℝ)) := by congr 1; ring
        _ = (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (3 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_add (by norm_num) _ _
        _ = (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) / 3 := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    rw [h2pi_split]
    calc (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.pi ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) - 5) /
          ((2 * Real.pi)⁻¹ * (3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2))
        = ((2 : ℝ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (4 * (M : ℝ) - 5) * 2) *
            (Real.pi ^ (-(3 : ℝ) / 2) * (2 * Real.pi) / 2) *
            ((3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2))⁻¹ := by
          field_simp [hpi_pos.ne']
      _ = ((2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) / 64) *
            ((2 / Real.sqrt Real.pi) / 2) * ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) / 3) := by
          rw [h2_combine, hpi_three_halves, h3_combine]
      _ = (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) /
            (192 * Real.sqrt Real.pi) := by ring
  have hconst_id : ((2 * Real.pi : ℝ) : ℂ) ^ (-(3 : ℂ) / 2) *
      (((2 : ℝ) ^ (4 * (M : ℝ) - 5) : ℝ) : ℂ) /
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((3 : ℝ) ^ (2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ)) =
      ((((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) /
        (192 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    have h2pi_real : ((2 * Real.pi : ℝ) : ℂ) ^ (-(3 : ℂ) / 2) =
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [h2pi_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div]
    exact congrArg (fun r : ℝ ↦ (r : ℂ)) hconst_real
  rw [Complex.ofReal_mul _ (tuttePrefactor M : ℝ), ← hconst_id]
  field_simp [h2pi_ne, h3pow_ne, h3M_ne]

/-- Exact complex Gamma-ratio identity (Eq. `\label{23/06-1}`):
$$P(M) \frac{\Gamma(4s + 2M - 2)}{\Gamma(s)\Gamma(3s + 2M + 1)} =
r_W(M) R^s \frac{\prod_{j=0}^3 \Gamma(\beta_M j + s)}{\prod_{j=0}^3 \Gamma(\alpha_M j + s)}$$
for all $M \in \mathbb{N}$ and $s \in \mathbb{C}$. -/
theorem tildeA_eq_weightConst_mul_meijerGKernel (M : ℕ) (s : ℂ) :
    ((tuttePrefactor M : ℝ) : ℂ) *
        (Complex.Gamma (4 * s + 2 * (M : ℂ) - 2) /
          (Complex.Gamma s * Complex.Gamma (3 * s + 2 * (M : ℂ) + 1))) =
      ((weightConst M : ℝ) : ℂ) * ((tutteRadius : ℝ) : ℂ) ^ s *
        Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M) s := by
  have h4 := complex_Gamma_four_mul (s + ((M : ℂ) - 1) / 2)
  have h3 := complex_Gamma_three_mul (s + (2 * (M : ℂ) + 1) / 3)
  rw [show 4 * (s + ((M : ℂ) - 1) / 2) = 4 * s + 2 * (M : ℂ) - 2 by ring] at h4
  have hb0 : s + ((M : ℂ) - 1) / 2 = tutteLowerParam M 0 + s := by
    simp [tutteLowerParam_def]; ring
  have hb1 : s + ((M : ℂ) - 1) / 2 + 1 / 4 = tutteLowerParam M 1 + s := by
    simp [tutteLowerParam_def]; ring
  have hb2 : s + ((M : ℂ) - 1) / 2 + 1 / 2 = tutteLowerParam M 2 + s := by
    simp [tutteLowerParam_def]; ring
  have hb3 : s + ((M : ℂ) - 1) / 2 + 3 / 4 = tutteLowerParam M 3 + s := by
    simp [tutteLowerParam_def]; ring
  rw [hb3, hb2, hb1, hb0] at h4
  have ha1 : s + (2 * (M : ℂ) + 1) / 3 = tutteUpperParam M 1 + s := by
    simp [tutteUpperParam_def]; ring
  have ha2 : s + (2 * (M : ℂ) + 1) / 3 + 1 / 3 = tutteUpperParam M 2 + s := by
    simp [tutteUpperParam_def]; ring
  have ha3 : s + (2 * (M : ℂ) + 1) / 3 + 2 / 3 = tutteUpperParam M 3 + s := by
    simp [tutteUpperParam_def]; ring
  rw [show 3 * (s + (2 * (M : ℂ) + 1) / 3) = 3 * s + 2 * (M : ℂ) + 1 by ring,
    ha3, ha2, ha1] at h3
  rw [meijerGKernel_four_zero, Fin.prod_univ_four, Fin.prod_univ_four,
    show tutteUpperParam M 0 + s = s by simp [tutteUpperParam_def], h4, h3,
    ← tuttePrefactor_const_ratio M s]
  ring

/-! ### 4. Meijer G Argument Inversion and Power-Shift Identities -/

private lemma arg_ne_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg ≠ Real.pi := by
  rw [ne_eq, Complex.arg_eq_pi_iff]
  intro ⟨hre, him⟩
  rcases Complex.mem_slitPlane_iff.mp hz with hpos | hne
  · linarith
  · exact hne him

/-- **Meijer G argument-inversion identity** (Eq. `\label{15/06-13}`):
$$G^{m, n}_{p, q}\left(c;\; \alpha, \beta;\; z^{-1}\right) =
G^{n, m}_{q, p}\left(-c;\; (1 - \beta_j), (1 - \alpha_i);\; z\right)$$
for $z \in \mathrm{Complex.slitPlane}$. -/
theorem meijerG_inv_eq {p q : ℕ} (c : ℝ) (m n : ℕ) (α : Fin p → ℂ) (β : Fin q → ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    holomorphicMellinInv c (Complex.meijerGKernel m n α β) z⁻¹ =
      holomorphicMellinInv (-c)
        (Complex.meijerGKernel n m (fun j ↦ 1 - β j) (fun i ↦ 1 - α i)) z := by
  simp only [holomorphicMellinInv_apply, Complex.log_inv _ (arg_ne_pi_of_mem_slitPlane hz)]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hexp : -((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * -Complex.log z =
      -(((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.log z := by
    push_cast; ring
  have hker :
      Complex.meijerGKernel m n α β ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
      Complex.meijerGKernel n m (fun j ↦ 1 - β j) (fun i ↦ 1 - α i)
        (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    simp only [Complex.meijerGKernel_def, mul_comm]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> split_ifs <;>
      · congr 1; push_cast; ring
  simp only [smul_eq_mul, hexp, hker]

/-- **Meijer G power-multiplication shift identity** (Eq. `\label{15/06-13b}`):
$$z^{\mu} G^{m, n}_{p, q}\left(c;\; \alpha, \beta;\; z\right) =
G^{m, n}_{p, q}\left(c - \mu;\; (\alpha_i + \mu), (\beta_j + \mu);\; z\right)$$
for $\mu \in \mathbb{R}$ and $z \in \mathrm{Complex.slitPlane}$. -/
theorem cpow_mul_meijerG_eq {p q : ℕ} (c μ : ℝ) (m n : ℕ) (α : Fin p → ℂ) (β : Fin q → ℂ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ (μ : ℂ) * holomorphicMellinInv c (Complex.meijerGKernel m n α β) z =
      holomorphicMellinInv (c - μ)
        (Complex.meijerGKernel m n (fun i ↦ α i + (μ : ℂ)) (fun j ↦ β j + (μ : ℂ))) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  simp only [holomorphicMellinInv_apply, smul_eq_mul, Complex.cpow_def_of_ne_zero hz0]
  rw [← mul_assoc, mul_comm (Complex.exp (Complex.log z * (μ : ℂ))), mul_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hexp : Complex.exp (Complex.log z * (μ : ℂ)) *
      (Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
        Complex.meijerGKernel m n α β ((c : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.exp (-(((c - μ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
        Complex.meijerGKernel m n α β ((c : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hker :
      Complex.meijerGKernel m n α β ((c : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel m n (fun i ↦ α i + (μ : ℂ)) (fun j ↦ β j + (μ : ℂ))
        (((c - μ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    simp only [Complex.meijerGKernel_def]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> split_ifs <;>
      · congr 1; push_cast; ring
  rw [hexp, hker]

/-! ### 5. Vertical Decay, Contour Independence, Support, and Mellin Transform of $W_M$ -/

private lemma tutteUpperParam_im (M : ℕ) (j : Fin 4) : (tutteUpperParam M j).im = 0 := by
  fin_cases j <;> simp [tutteUpperParam_def]

private lemma tutteLowerParam_im (M : ℕ) (j : Fin 4) : (tutteLowerParam M j).im = 0 := by
  fin_cases j <;> simp [tutteLowerParam_def]

private lemma tutteLowerParam_re_ge (M : ℕ) (j : Fin 4) :
    ((M : ℝ) - 1) / 2 ≤ (tutteLowerParam M j).re := by
  fin_cases j <;> simp [tutteLowerParam_def] <;> linarith

private lemma tutteUpperParam_re_nonneg (M : ℕ) (j : Fin 4) :
    0 ≤ (tutteUpperParam M j).re := by
  change 0 ≤ ((tutteUpperParamReal M j : ℂ)).re
  rw [Complex.ofReal_re, tutteUpperParamReal_def]
  fin_cases j
  · exact le_rfl
  all_goals dsimp; positivity

private lemma sum_tutteLower_sub_upper_re (M : ℕ) :
    (∑ j : Fin 4, ((tutteLowerParam M j).re - (tutteUpperParam M j).re)) = -(5 / 2 : ℝ) := by
  rw [Fin.sum_univ_four]
  simp only [tutteLowerParam_def, tutteUpperParam_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_re,
    div_ofNat_re, add_re, sub_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
    sub_zero, one_re]
  ring

private lemma differentiableOn_tutteKernel (M : ℕ) :
    DifferentiableOn ℂ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
      {s : ℂ | (1 : ℝ) / 2 - (M : ℝ) / 2 < s.re} := by
  rw [show Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M) =
      fun w : ℂ ↦ (∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + w)) *
        (∏ j : Fin 4, (Complex.Gamma (tutteUpperParam M j + w))⁻¹) from
    funext fun w ↦ by rw [meijerGKernel_four_zero, div_eq_mul_inv, Finset.prod_inv_distrib]]
  intro s hs
  have hnum_j : ∀ j : Fin 4,
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (tutteLowerParam M j + w)) s := by
    intro j
    refine (Complex.differentiableAt_Gamma _ ?_).comp s (differentiableAt_id.const_add _)
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [add_re, neg_re, natCast_re] at hre
    have hlow := tutteLowerParam_re_ge M j
    have hsre : (1 : ℝ) / 2 - (M : ℝ) / 2 < s.re := hs
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hden_j : ∀ j : Fin 4,
      DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (tutteUpperParam M j + w))⁻¹) s := fun j ↦
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.const_add _)).differentiableAt
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + w)) s := by
    simp_rw [Fin.prod_univ_four]
    exact (((hnum_j 0).mul (hnum_j 1)).mul (hnum_j 2)).mul (hnum_j 3)
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin 4, (Complex.Gamma (tutteUpperParam M j + w))⁻¹) s := by
    simp_rw [Fin.prod_univ_four]
    exact (((hden_j 0).mul (hden_j 1)).mul (hden_j 2)).mul (hden_j 3)
  exact (hnum.mul hden).differentiableWithinAt

private lemma exists_strip_rpow_bound_tutteKernel (M : ℕ) (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ (-(5 / 2 : ℝ)) := by
  have hbound : ∀ j : Fin 4, ∃ Cj : ℝ, 0 < Cj ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
        ‖Complex.Gamma (tutteLowerParam M j + ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          Complex.Gamma (tutteUpperParam M j + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          Cj * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
    intro j
    obtain ⟨_, u₁, _, hu₁, hb₁⟩ := Complex.exists_vertical_strip_Gamma_bounds
      ((tutteLowerParam M j).re + σ₁) ((tutteLowerParam M j).re + σ₂)
    obtain ⟨l₂, _, hl₂, _, hb₂⟩ := Complex.exists_vertical_strip_Gamma_bounds
      ((tutteUpperParam M j).re + σ₁) ((tutteUpperParam M j).re + σ₂)
    refine ⟨u₁ / l₂, div_pos hu₁ hl₂, fun σ hσ_mem t ht ↦ ?_⟩
    have htabs : 0 < |t| := by linarith
    have hlow_eq : tutteLowerParam M j + ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (((tutteLowerParam M j).re + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [tutteLowerParam_im M j]
    have hup_eq : tutteUpperParam M j + ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (((tutteUpperParam M j).re + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [tutteUpperParam_im M j]
    rw [hlow_eq, hup_eq, norm_div]
    have h1 := (hb₁ ((tutteLowerParam M j).re + σ)
      ⟨by linarith [hσ_mem.1], by linarith [hσ_mem.2]⟩ t ht).2
    have h2 := (hb₂ ((tutteUpperParam M j).re + σ)
      ⟨by linarith [hσ_mem.1], by linarith [hσ_mem.2]⟩ t ht).1
    have hexp_pos : 0 < Real.exp (-Real.pi * |t| / 2) := Real.exp_pos _
    have hrpow_pos : 0 < |t| ^ ((tutteUpperParam M j).re + σ - 1 / 2) :=
      Real.rpow_pos_of_pos htabs _
    have hden_pos : 0 < l₂ * |t| ^ ((tutteUpperParam M j).re + σ - 1 / 2) *
        Real.exp (-Real.pi * |t| / 2) := by positivity
    calc ‖Complex.Gamma ((((tutteLowerParam M j).re + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ‖Complex.Gamma ((((tutteUpperParam M j).re + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (u₁ * |t| ^ ((tutteLowerParam M j).re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) /
            (l₂ * |t| ^ ((tutteUpperParam M j).re + σ - 1 / 2) *
              Real.exp (-Real.pi * |t| / 2)) :=
          div_le_div₀ (by positivity) h1 hden_pos h2
      _ = (u₁ / l₂) * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
          have hrsub : |t| ^ ((tutteLowerParam M j).re + σ - 1 / 2) /
              |t| ^ ((tutteUpperParam M j).re + σ - 1 / 2) =
              |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
            rw [← Real.rpow_sub htabs]; congr 1; ring
          calc (u₁ * |t| ^ ((tutteLowerParam M j).re + σ - 1 / 2) *
                Real.exp (-Real.pi * |t| / 2)) /
                (l₂ * |t| ^ ((tutteUpperParam M j).re + σ - 1 / 2) *
                  Real.exp (-Real.pi * |t| / 2))
              = (u₁ / l₂) * (|t| ^ ((tutteLowerParam M j).re + σ - 1 / 2) /
                  |t| ^ ((tutteUpperParam M j).re + σ - 1 / 2)) *
                  (Real.exp (-Real.pi * |t| / 2) / Real.exp (-Real.pi * |t| / 2)) := by ring
            _ = (u₁ / l₂) * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
                rw [hrsub, div_self hexp_pos.ne', mul_one]
  choose Cj hCj_pos hCj using hbound
  refine ⟨∏ j : Fin 4, Cj j, Finset.prod_pos fun j _ ↦ hCj_pos j, fun σ hσ_mem t ht ↦ ?_⟩
  rw [meijerGKernel_four_zero, ← Finset.prod_div_distrib, norm_prod]
  have htabs : 0 < |t| := by linarith
  calc ∏ j : Fin 4, ‖Complex.Gamma (tutteLowerParam M j + ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        Complex.Gamma (tutteUpperParam M j + ((σ : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ∏ j : Fin 4, (Cj j * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re)) := by
        simp only [Fin.prod_univ_four]
        have h0 := hCj 0 σ hσ_mem t ht
        have h1 := hCj 1 σ hσ_mem t ht
        have h2 := hCj 2 σ hσ_mem t ht
        have h3 := hCj 3 σ hσ_mem t ht
        have hp0 := hCj_pos 0
        have hp1 := hCj_pos 1
        have hp2 := hCj_pos 2
        gcongr
    _ = (∏ j : Fin 4, Cj j) *
          ∏ j : Fin 4, |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) :=
        Finset.prod_mul_distrib
    _ = (∏ j : Fin 4, Cj j) *
          |t| ^ (∑ j : Fin 4, ((tutteLowerParam M j).re - (tutteUpperParam M j).re)) := by
        congr 1
        simp only [Fin.prod_univ_four, Fin.sum_univ_four, ← Real.rpow_add htabs]
    _ = (∏ j : Fin 4, Cj j) * |t| ^ (-(5 / 2 : ℝ)) := by
        rw [sum_tutteLower_sub_upper_re]

private lemma verticalIntegrable_tutteKernel (M : ℕ) {c : ℝ}
    (hc : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) :
    Complex.VerticalIntegrable
      (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) c := by
  obtain ⟨C, _, hC⟩ := exists_strip_rpow_bound_tutteKernel M c c
  have hcont : Continuous
      (fun t : ℝ ↦ Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
        ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    refine ContinuousOn.comp_continuous (differentiableOn_tutteKernel M).continuousOn
      (by fun_prop) fun t ↦ ?_
    simpa using hc
  have htail : IntegrableOn (fun t : ℝ ↦ C * |t| ^ (-(5 / 2 : ℝ))) (Set.Iic (-1) ∪ Set.Ici 1) := by
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(5 / 2 : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one).const_mul C
      have h2 : IntegrableOn (fun t : ℝ ↦ C * (-t) ^ (-(5 / 2 : ℝ))) (Set.Iio (-1)) := by
        simpa [Function.comp] using h1.comp_neg
      exact (h2.congr_fun (fun t ht ↦ by rw [abs_of_neg (lt_trans ht (by norm_num))])
        measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
    · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(5 / 2 : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one).const_mul C
      exact (h1.congr_fun (fun t ht ↦ by rw [abs_of_pos (lt_trans zero_lt_one ht)])
        measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm
  unfold Complex.VerticalIntegrable
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine hcont.integrableOn_Icc.union ?_
  have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ Set.Iic (-1) ∪ Set.Ici 1 := by
    intro t ht; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  refine (htail.mono_set hsub).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
  have habs : 1 ≤ |t| := by
    rcases ht with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2.le)
  exact hC c (Set.left_mem_Icc.mpr le_rfl) t habs

private lemma uniform_decay_tutteKernel (M : ℕ) (σ₁ σ₂ : ℝ) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Set.Icc σ₁ σ₂,
      ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  obtain ⟨C, hC_pos, hC⟩ := exists_strip_rpow_bound_tutteKernel M σ₁ σ₂
  intro ε hε
  refine ⟨max 1 ((C / ε) ^ (2 / 5 : ℝ) + 1), fun t ht σ hσ_mem ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have ht_pos : 0 < |t| := by linarith
  have hgt : (C / ε) ^ (2 / 5 : ℝ) < |t| := by
    linarith [(le_max_right (1 : ℝ) ((C / ε) ^ (2 / 5 : ℝ) + 1)).trans ht]
  have hpow_gt : C / ε < |t| ^ (5 / 2 : ℝ) := by
    calc C / ε = ((C / ε) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ < |t| ^ (5 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) hgt (by norm_num)
  have hinv_lt : |t| ^ (-(5 / 2 : ℝ)) ≤ ε / C := by
    rw [Real.rpow_neg ht_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos ht_pos _) (div_pos hε hC_pos),
      inv_div]
    exact hpow_gt.le
  calc ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C * |t| ^ (-(5 / 2 : ℝ)) := hC σ hσ_mem t ht1
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hinv_lt hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Contour-abscissa invariance of `holomorphicMellinInv` for the Brown--Tutte kernel on
$c > \frac{1}{2} - \frac{M}{2}$ and $u > 0$. -/
theorem holomorphicMellinInv_tutte_eq_of_gt (M : ℕ) {c₁ c₂ : ℝ}
    (hc₁ : (1 : ℝ) / 2 - (M : ℝ) / 2 < c₁) (hc₂ : (1 : ℝ) / 2 - (M : ℝ) / 2 < c₂)
    {u : ℝ} (hu : 0 < u) :
    holomorphicMellinInv c₁ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
        (u : ℂ) =
      holomorphicMellinInv c₂
        (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) (u : ℂ) := by
  set a : ℝ := (1 : ℝ) / 2 - (M : ℝ) / 2
  set b : ℝ := max c₁ c₂ + 1
  have h1_mem : c₁ ∈ Set.Ioo a b := ⟨hc₁, by linarith [le_max_left c₁ c₂]⟩
  have h2_mem : c₂ ∈ Set.Ioo a b := ⟨hc₂, by linarith [le_max_right c₁ c₂]⟩
  rw [holomorphicMellinInv_ofReal_eq_mellinInv _ _ hu,
    holomorphicMellinInv_ofReal_eq_mellinInv _ _ hu]
  exact mellinInv_eq_of_differentiableOn_strip h1_mem h2_mem hu
    ((differentiableOn_tutteKernel M).mono fun s hs ↦ hs.1)
    (verticalIntegrable_tutteKernel M hc₁)
    (verticalIntegrable_tutteKernel M hc₂)
    (uniform_decay_tutteKernel M (min c₁ c₂) (max c₁ c₂))

/-- Equivalence between `Real.meijerG` and `holomorphicMellinInv` at any valid abscissa
$c > \frac{1}{2} - \frac{M}{2}$ for $u > 0$. -/
theorem ofReal_meijerG_tutte_eq_holomorphicMellinInv (M : ℕ) {c : ℝ}
    (hc : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) {u : ℝ} (hu : 0 < u) :
    (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) u : ℂ) =
      holomorphicMellinInv c
        (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) (u : ℂ) := by
  have habs : (1 : ℝ) / 2 - (M : ℝ) / 2 <
      Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) := by
    rw [meijerGAbscissa_tutte]; linarith
  rw [Real.ofReal_meijerG_eq_mellinInv hu (meijerGSeparated_tutte M),
    ← holomorphicMellinInv_ofReal_eq_mellinInv _ _ hu]
  exact holomorphicMellinInv_tutte_eq_of_gt M habs hc hu

/-- Complex evaluation of `tutteWeight M x` for $x \in (0, R)$ via `holomorphicMellinInv`
at any abscissa $c > \frac{1}{2} - \frac{M}{2}$. -/
theorem tutteWeight_eq_holomorphicMellinInv (M : ℕ) {c : ℝ}
    (hc : (1 : ℝ) / 2 - (M : ℝ) / 2 < c) {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    (tutteWeight M x : ℂ) =
      ((weightConst M : ℝ) : ℂ) *
        holomorphicMellinInv c
          (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
          ((x / tutteRadius : ℝ) : ℂ) := by
  rw [tutteWeight_eq_of_mem_Ioo hx, Complex.ofReal_mul,
    ofReal_meijerG_tutte_eq_holomorphicMellinInv M hc (div_pos hx.1 tutteRadius_pos)]

/-- Continuity of the weight function `tutteWeight M` on `(0, R)`. -/
theorem continuousOn_tutteWeight_Ioo (M : ℕ) :
    ContinuousOn (tutteWeight M) (Set.Ioo 0 tutteRadius) := by
  have habs : (1 : ℝ) / 2 - (M : ℝ) / 2 <
      Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) := by
    rw [meijerGAbscissa_tutte]; linarith
  have hcont_inv : ContinuousOn
      (fun x : ℝ ↦
        Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius))
      (Set.Ioo 0 tutteRadius) := by
    have hre : ContinuousOn
        (fun x : ℝ ↦
          (mellinInv (Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M))
            (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
            (x / tutteRadius)).re)
        (Set.Ioo 0 tutteRadius) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      refine (continuousOn_mellinInv (verticalIntegrable_tutteKernel M habs)).comp
        (continuous_id.div_const tutteRadius).continuousOn fun x hx ↦ ?_
      exact div_pos hx.1 tutteRadius_pos
    refine hre.congr fun x hx ↦ ?_
    rw [Real.meijerG_of_pos (div_pos hx.1 tutteRadius_pos) (meijerGSeparated_tutte M)]
    rfl
  refine ((continuousOn_const (c := weightConst M)).mul hcont_inv).congr fun x hx ↦ ?_
  exact tutteWeight_eq_of_mem_Ioo hx

private lemma norm_tutteKernel_nat_shift_le (M N₀ k : ℕ) {u : ℝ} (hu : 1 < u)
    (hN₀ : ∀ j : Fin 4,
      |(tutteLowerParam M j).re - (tutteUpperParam M j).re| ≤
        (u ^ (1 / 8 : ℝ) - 1) * ((N₀ + 1 : ℕ) : ℝ)) (t : ℝ) :
    ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
        (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((u ^ (1 / 2 : ℝ)) ^ k) *
        ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
          (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hu8_gt : 1 < u ^ (1 / 8 : ℝ) := Real.one_lt_rpow hu (by norm_num)
  have hu8_nonneg : 0 ≤ u ^ (1 / 8 : ℝ) := by positivity
  have hδ_nonneg : 0 ≤ u ^ (1 / 8 : ℝ) - 1 := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ j : Fin 4,
        ‖Complex.Gamma
            (tutteLowerParam M j + (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I)) /
          Complex.Gamma
            (tutteUpperParam M j + (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (u ^ (1 / 8 : ℝ)) *
          ‖Complex.Gamma
              (tutteLowerParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)) /
            Complex.Gamma
              (tutteUpperParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
      intro j
      have hlow_arg :
          tutteLowerParam M j + (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I) =
          (tutteLowerParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)) + 1 := by
        push_cast; ring
      have hup_arg :
          tutteUpperParam M j + (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I) =
          (tutteUpperParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)) + 1 := by
        push_cast; ring
      have hlow_ne :
          tutteLowerParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [add_re, natCast_re, mul_re, I_re, mul_zero, ofReal_re, ofReal_im, I_im,
          mul_one, sub_self, add_zero, zero_re] at hre
        have hlow := tutteLowerParam_re_ge M j
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hN0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast at hre; linarith
      have hup_ne :
          tutteUpperParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [add_re, natCast_re, mul_re, I_re, mul_zero, ofReal_re, ofReal_im, I_im,
          mul_one, sub_self, add_zero, zero_re] at hre
        have hup := tutteUpperParam_re_nonneg M j
        have hN0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast at hre; linarith
      rw [hlow_arg, hup_arg, Complex.Gamma_add_one _ hlow_ne, Complex.Gamma_add_one _ hup_ne,
        mul_div_mul_comm, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      set A : ℝ := (tutteUpperParam M j).re + ((N₀ + 1 + k : ℕ) : ℝ)
      set B : ℝ := (tutteLowerParam M j).re + ((N₀ + 1 + k : ℕ) : ℝ)
      have hN1_le_A : ((N₀ + 1 : ℕ) : ℝ) ≤ A := by
        dsimp only [A]; push_cast
        linarith [tutteUpperParam_re_nonneg M j, Nat.cast_nonneg (α := ℝ) k]
      have hA_pos : 0 < A := by
        have : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hB_nonneg : 0 ≤ B := by
        dsimp only [B]; push_cast
        linarith [tutteLowerParam_re_ge M j, Nat.cast_nonneg (α := ℝ) M,
          Nat.cast_nonneg (α := ℝ) N₀, Nat.cast_nonneg (α := ℝ) k]
      have hlow_c :
          tutteLowerParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I) =
          (B : ℂ) + (t : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [B, tutteLowerParam_im M j]
      have hup_c :
          tutteUpperParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I) =
          (A : ℂ) + (t : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [A, tutteUpperParam_im M j]
      rw [hlow_c, hup_c, norm_div]
      have hBA : B ≤ (u ^ (1 / 8 : ℝ)) * A := by
        have hdiff : B - A ≤ |(tutteLowerParam M j).re - (tutteUpperParam M j).re| := by
          have : B - A = (tutteLowerParam M j).re - (tutteUpperParam M j).re := by
            dsimp only [A, B]; ring
          rw [this]; exact le_abs_self _
        have h1 : (u ^ (1 / 8 : ℝ) - 1) * ((N₀ + 1 : ℕ) : ℝ) ≤ (u ^ (1 / 8 : ℝ) - 1) * A :=
          mul_le_mul_of_nonneg_left hN1_le_A hδ_nonneg
        linarith [hN₀ j]
      have hB_sq : B ^ 2 ≤ (u ^ (1 / 8 : ℝ)) ^ 2 * A ^ 2 := by
        have hmul_sq : B ^ 2 ≤ ((u ^ (1 / 8 : ℝ)) * A) ^ 2 :=
          pow_le_pow_left₀ hB_nonneg hBA 2
        linarith [show ((u ^ (1 / 8 : ℝ)) * A) ^ 2 = (u ^ (1 / 8 : ℝ)) ^ 2 * A ^ 2 by ring]
      have hu8_sq : 1 ≤ (u ^ (1 / 8 : ℝ)) ^ 2 := by nlinarith
      have hsq : Complex.normSq ((B : ℂ) + (t : ℂ) * Complex.I) ≤
          (u ^ (1 / 8 : ℝ)) ^ 2 * Complex.normSq ((A : ℂ) + (t : ℂ) * Complex.I) := by
        simp only [Complex.normSq_add_mul_I]
        nlinarith [sq_nonneg t]
      have hnorm_le :
          ‖(B : ℂ) + (t : ℂ) * Complex.I‖ ≤
            (u ^ (1 / 8 : ℝ)) * ‖(A : ℂ) + (t : ℂ) * Complex.I‖ := by
        rw [Complex.norm_def, Complex.norm_def, ← Real.sqrt_sq hu8_nonneg,
          ← Real.sqrt_mul (sq_nonneg (u ^ (1 / 8 : ℝ)))]
        exact Real.sqrt_le_sqrt hsq
      have hup_norm_pos : 0 < ‖(A : ℂ) + (t : ℂ) * Complex.I‖ := by
        rw [norm_pos_iff]
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      exact (div_le_iff₀ hup_norm_pos).mpr hnorm_le
    have hprod_u : (∏ _j : Fin 4, u ^ (1 / 8 : ℝ)) = u ^ (1 / 2 : ℝ) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    calc ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
          (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖
        = ∏ j : Fin 4,
            ‖Complex.Gamma
                (tutteLowerParam M j + (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.Gamma
                (tutteUpperParam M j + (((N₀ + 1 + (k + 1) : ℕ) : ℂ) + (t : ℂ) * Complex.I))‖ := by
          rw [meijerGKernel_four_zero, ← Finset.prod_div_distrib, norm_prod]
      _ ≤ ∏ j : Fin 4,
            ((u ^ (1 / 8 : ℝ)) *
              ‖Complex.Gamma
                  (tutteLowerParam M j + (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)) /
                Complex.Gamma
                  (tutteUpperParam M j +
                    (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I))‖) := by
          simp only [Fin.prod_univ_four]
          have h0 := hstep 0
          have h1 := hstep 1
          have h2 := hstep 2
          have h3 := hstep 3
          gcongr
      _ = (u ^ (1 / 2 : ℝ)) *
            ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
              (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [Finset.prod_mul_distrib, hprod_u, meijerGKernel_four_zero, ← Finset.prod_div_distrib,
            norm_prod]
      _ ≤ (u ^ (1 / 2 : ℝ)) *
            (((u ^ (1 / 2 : ℝ)) ^ k) *
              ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
                (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((u ^ (1 / 2 : ℝ)) ^ (k + 1)) *
            ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
              (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [pow_succ', mul_assoc]

/-- Vanishing of `Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) u` for all
`1 < u` (supporting the compact support $(0, R]$ of $W_M$). -/
theorem meijerG_tutte_eq_zero_of_one_lt (M : ℕ) {u : ℝ} (hu : 1 < u) :
    Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) u = 0 := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hu8_gt : 1 < u ^ (1 / 8 : ℝ) := Real.one_lt_rpow hu (by norm_num)
  set δ : ℝ := u ^ (1 / 8 : ℝ) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hu8_gt
  set S : ℝ := ∑ j : Fin 4, |(tutteLowerParam M j).re - (tutteUpperParam M j).re|
  set N₀ : ℕ := ⌈S / δ⌉₊
  have hN₀ : ∀ j : Fin 4,
      |(tutteLowerParam M j).re - (tutteUpperParam M j).re| ≤
        (u ^ (1 / 8 : ℝ) - 1) * ((N₀ + 1 : ℕ) : ℝ) := by
    intro j
    have hj_le : |(tutteLowerParam M j).re - (tutteUpperParam M j).re| ≤ S :=
      Finset.single_le_sum (f := fun i : Fin 4 ↦
        |(tutteLowerParam M i).re - (tutteUpperParam M i).re|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hceil : S / δ ≤ (N₀ : ℝ) := Nat.le_ceil _
    have hS_le : S ≤ δ * (N₀ : ℝ) := mul_comm (N₀ : ℝ) δ ▸ (div_le_iff₀ hδ_pos).mp hceil
    have hN1 : (N₀ : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc |(tutteLowerParam M j).re - (tutteUpperParam M j).re|
        ≤ S := hj_le
      _ ≤ δ * (N₀ : ℝ) := hS_le
      _ ≤ δ * ((N₀ + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN1 hδ_pos.le
  set I₀ : ℝ := (2 * Real.pi)⁻¹ *
    ∫ t : ℝ, ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
      (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖
  have hbound_k : ∀ k : ℕ,
      |Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) u| ≤
        (I₀ * u ^ (-((N₀ + 1 : ℕ) : ℝ))) * (u ^ (-(1 / 2 : ℝ))) ^ k := by
    intro k
    have hck : (1 : ℝ) / 2 - (M : ℝ) / 2 < ((N₀ + 1 + k : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; linarith
    have hc₀ : (1 : ℝ) / 2 - (M : ℝ) / 2 < ((N₀ + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      push_cast; linarith
    have hG_eq :
        Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) u =
        (mellinInv ((N₀ + 1 + k : ℕ) : ℝ)
          (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) u).re := by
      have h1 := ofReal_meijerG_tutte_eq_holomorphicMellinInv M hck hu0
      rw [holomorphicMellinInv_ofReal_eq_mellinInv _ _ hu0] at h1
      exact congrArg Complex.re h1
    rw [hG_eq]
    have hnorm_re : |(mellinInv ((N₀ + 1 + k : ℕ) : ℝ)
        (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) u).re| ≤
        ‖mellinInv ((N₀ + 1 + k : ℕ) : ℝ)
          (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) u‖ :=
      Complex.abs_re_le_norm _
    have hinv_le := norm_mellinInv_le ((N₀ + 1 + k : ℕ) : ℝ)
      (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) hu0
    have hint₀ : Integrable (fun t : ℝ ↦
        ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
          (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
      simpa using (verticalIntegrable_tutteKernel M hc₀).norm
    have hint_k : (∫ t : ℝ,
        ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
          (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
        ((u ^ (1 / 2 : ℝ)) ^ k) * ∫ t : ℝ,
          ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
            (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [← integral_const_mul]
      refine integral_mono ?_ (hint₀.const_mul _) fun t ↦
        norm_tutteKernel_nat_shift_le M N₀ k hu hN₀ t
      simpa using (verticalIntegrable_tutteKernel M hck).norm
    have hrpow_k : u ^ (-((N₀ + 1 + k : ℕ) : ℝ)) =
        u ^ (-((N₀ + 1 : ℕ) : ℝ)) * (u ^ (-1 : ℝ)) ^ k := by
      rw [← Real.rpow_natCast (u ^ (-1 : ℝ)) k, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      congr 1; push_cast; ring
    have hcomb : (u ^ (-1 : ℝ)) ^ k * (u ^ (1 / 2 : ℝ)) ^ k = (u ^ (-(1 / 2 : ℝ))) ^ k := by
      rw [← mul_pow, ← Real.rpow_add hu0]
      congr 2; norm_num
    calc |(mellinInv ((N₀ + 1 + k : ℕ) : ℝ)
          (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) u).re|
        ≤ ‖mellinInv ((N₀ + 1 + k : ℕ) : ℝ)
            (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) u‖ := hnorm_re
      _ ≤ (2 * Real.pi)⁻¹ * u ^ (-((N₀ + 1 + k : ℕ) : ℝ)) *
            ∫ t : ℝ, ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
              (((N₀ + 1 + k : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖ := hinv_le
      _ ≤ (2 * Real.pi)⁻¹ * (u ^ (-((N₀ + 1 : ℕ) : ℝ)) * (u ^ (-1 : ℝ)) ^ k) *
            (((u ^ (1 / 2 : ℝ)) ^ k) * ∫ t : ℝ,
              ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
                (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
          rw [hrpow_k]
          exact mul_le_mul_of_nonneg_left hint_k (by positivity)
      _ = (I₀ * u ^ (-((N₀ + 1 : ℕ) : ℝ))) * (u ^ (-(1 / 2 : ℝ))) ^ k := by
          calc (2 * Real.pi)⁻¹ * (u ^ (-((N₀ + 1 : ℕ) : ℝ)) * (u ^ (-1 : ℝ)) ^ k) *
                (((u ^ (1 / 2 : ℝ)) ^ k) * ∫ t : ℝ,
                  ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
                    (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖)
              = (((2 * Real.pi)⁻¹ * ∫ t : ℝ,
                  ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
                    (((N₀ + 1 : ℕ) : ℂ) + (t : ℂ) * Complex.I)‖) *
                  u ^ (-((N₀ + 1 : ℕ) : ℝ))) *
                  ((u ^ (-1 : ℝ)) ^ k * (u ^ (1 / 2 : ℝ)) ^ k) := by ring
            _ = (I₀ * u ^ (-((N₀ + 1 : ℕ) : ℝ))) * (u ^ (-(1 / 2 : ℝ))) ^ k := by
                rw [hcomb]
  have hr_nonneg : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
  have hr_lt_one : u ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hu (by norm_num)
  have htend : Tendsto (fun k : ℕ ↦ (I₀ * u ^ (-((N₀ + 1 : ℕ) : ℝ))) * (u ^ (-(1 / 2 : ℝ))) ^ k)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul
      (I₀ * u ^ (-((N₀ + 1 : ℕ) : ℝ)))
  have habs_le_zero :
      |Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) u| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound_k
  exact abs_nonpos_iff.mp habs_le_zero

/-- **Mellin transform evaluation of `tutteWeight M`** (Eqs. `\label{23/06-1}`):
for every $M \in \mathbb{N}$ and every $s \in \mathbb{C}$ with
$\frac{1}{2} - \frac{M}{2} < \mathrm{Re}(s)$, `tutteWeight M` is Mellin convergent at `s` with
Mellin transform
$$P(M) \frac{\Gamma(4s + 2M - 2)}{\Gamma(s)\Gamma(3s + 2M + 1)}.$$ -/
theorem hasMellin_tutteWeight (M : ℕ) {s : ℂ} (hs : (1 : ℝ) / 2 - (M : ℝ) / 2 < s.re) :
    HasMellin (fun x : ℝ ↦ (tutteWeight M x : ℂ)) s
      (((tuttePrefactor M : ℝ) : ℂ) *
        (Complex.Gamma (4 * s + 2 * (M : ℂ) - 2) /
          (Complex.Gamma s * Complex.Gamma (3 * s + 2 * (M : ℂ) + 1)))) := by
  have habs : (1 : ℝ) / 2 - (M : ℝ) / 2 <
      Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) := by
    rw [meijerGAbscissa_tutte]; linarith
  set σ₀ : ℝ := Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)
  set a : ℝ := (1 : ℝ) / 2 - (M : ℝ) / 2
  set b : ℝ := max σ₀ s.re + 1
  have h1_mem : σ₀ ∈ Set.Ioo a b := ⟨habs, by linarith [le_max_left σ₀ s.re]⟩
  have hs_lo : a < s.re := hs
  have hs_hi : s.re < b := by dsimp only [b]; linarith [le_max_right σ₀ s.re]
  have hstrip : HasMellin
      (mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))) s
      (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M) s) := by
    refine hasMellin_mellinInv_of_strip h1_mem hs_lo hs_hi
      ((differentiableOn_tutteKernel M).mono fun z hz ↦ hz.1)
      (fun σ hσ ↦ verticalIntegrable_tutteKernel M hσ.1)
      (fun σ₁ σ₂ _ _ ↦ uniform_decay_tutteKernel M σ₁ σ₂)
  have hae : (fun x : ℝ ↦ (tutteWeight M x : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ ↦ ((weightConst M : ℝ) : ℂ) *
        mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
          (tutteRadius⁻¹ * x) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    have hne_R : ∀ᵐ x : ℝ ∂volume, x ≠ tutteRadius := by simp [ae_iff]
    filter_upwards [hne_R] with x hxR hx0
    have hR0 : 0 < tutteRadius := tutteRadius_pos
    rcases lt_trichotomy x tutteRadius with hlt | rfl | hgt
    · have hmem : x ∈ Set.Ioo 0 tutteRadius := ⟨hx0, hlt⟩
      have hu : 0 < tutteRadius⁻¹ * x := mul_pos (inv_pos.mpr hR0) hx0
      rw [tutteWeight_eq_of_mem_Ioo hmem, div_eq_inv_mul x tutteRadius, Complex.ofReal_mul,
        Real.ofReal_meijerG_eq_mellinInv hu (meijerGSeparated_tutte M)]
      rfl
    · exact absurd rfl hxR
    · have hnot : x ∉ Set.Ioo 0 tutteRadius := fun h ↦ not_lt.mpr hgt.le h.2
      have hu1 : 1 < tutteRadius⁻¹ * x := by
        rw [inv_mul_eq_div, one_lt_div hR0]
        exact hgt
      have hu0 : 0 < tutteRadius⁻¹ * x := zero_lt_one.trans hu1
      have hzero :
          mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
            (tutteRadius⁻¹ * x) = 0 := by
        change mellinInv (Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M))
          (Complex.meijerGKernel 4 0 (fun j ↦ ↑(tutteUpperParamReal M j))
            (fun k ↦ ↑(tutteLowerParamReal M k))) (tutteRadius⁻¹ * x) = 0
        rw [← Real.ofReal_meijerG_eq_mellinInv hu0 (meijerGSeparated_tutte M),
          meijerG_tutte_eq_zero_of_one_lt M hu1, Complex.ofReal_zero]
      rw [tutteWeight_eq_zero_of_not_mem_Ioo hnot, Complex.ofReal_zero, hzero, mul_zero]
  have hae_mellin :
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (tutteWeight M x : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
        (((weightConst M : ℝ) : ℂ) *
          mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
            (tutteRadius⁻¹ * x))) :=
    hae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hconv_scaled : MellinConvergent
      (fun x : ℝ ↦ ((weightConst M : ℝ) : ℂ) *
        mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
          (tutteRadius⁻¹ * x)) s :=
    ((MellinConvergent.comp_mul_left (inv_pos.mpr tutteRadius_pos)).mpr hstrip.1).const_smul
      ((weightConst M : ℝ) : ℂ)
  have hconv : MellinConvergent (fun x : ℝ ↦ (tutteWeight M x : ℂ)) s :=
    hconv_scaled.congr hae_mellin.symm
  have hmellin_val : mellin (fun x : ℝ ↦ (tutteWeight M x : ℂ)) s =
      ((tuttePrefactor M : ℝ) : ℂ) *
        (Complex.Gamma (4 * s + 2 * (M : ℂ) - 2) /
          (Complex.Gamma s * Complex.Gamma (3 * s + 2 * (M : ℂ) + 1))) := by
    have hint_eq :
        (∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) • (tutteWeight M x : ℂ)) =
        ∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) •
          (((weightConst M : ℝ) : ℂ) *
            mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
              (tutteRadius⁻¹ * x)) :=
      integral_congr_ae hae_mellin
    change (∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (s - 1) • (tutteWeight M x : ℂ)) = _
    rw [hint_eq]
    change mellin (fun x : ℝ ↦ ((weightConst M : ℝ) : ℂ) •
      mellinInv σ₀ (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M))
        (tutteRadius⁻¹ * x)) s = _
    rw [mellin_const_smul, mellin_comp_mul_left _ s (inv_pos.mpr tutteRadius_pos),
      smul_eq_mul, smul_eq_mul, hstrip.2]
    have hr_inv : (((tutteRadius⁻¹ : ℝ) : ℂ) ^ (-s)) = ((tutteRadius : ℝ) : ℂ) ^ s := by
      have hR0 : 0 < tutteRadius := tutteRadius_pos
      have hR_ne : (tutteRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
      have hRinv_ne : ((tutteRadius⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero hR0.ne')
      rw [Complex.cpow_def_of_ne_zero hRinv_ne, Complex.cpow_def_of_ne_zero hR_ne,
        Complex.ofReal_inv,
        Complex.log_inv _ (arg_ne_pi_of_mem_slitPlane (Complex.ofReal_mem_slitPlane.mpr hR0))]
      congr 1; ring
    rw [hr_inv, ← mul_assoc, tildeA_eq_weightConst_mul_meijerGKernel]
  exact ⟨hconv, hmellin_val⟩

/-- Equality form of `hasMellin_tutteWeight`. -/
theorem mellin_tutteWeight_eq (M : ℕ) {s : ℂ} (hs : (1 : ℝ) / 2 - (M : ℝ) / 2 < s.re) :
    mellin (fun x : ℝ ↦ (tutteWeight M x : ℂ)) s =
      ((tuttePrefactor M : ℝ) : ℂ) *
        (Complex.Gamma (4 * s + 2 * (M : ℂ) - 2) /
          (Complex.Gamma s * Complex.Gamma (3 * s + 2 * (M : ℂ) + 1))) :=
  (hasMellin_tutteWeight M hs).2

end Papers.arxiv_2209_06574
