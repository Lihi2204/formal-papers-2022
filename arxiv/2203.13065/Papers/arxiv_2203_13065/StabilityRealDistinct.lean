module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_13065.IntegralAndTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyers-Ulam Stability Constants for Distinct Same-Sign Real Eigenvalues

The six explicit Hyers-Ulam stability constant formulas in Theorem 3.1 of `arXiv:2203.13065` for
distinct positive eigenvalues ($\lambda_1 > \lambda_2 > 0$) and distinct negative eigenvalues
($0 > \lambda_1 > \lambda_2$).

## Main declarations

- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_pos_between`: Theorem 3.1 for
  $\lambda_1 \ge a \ge \lambda_2 > 0$ ($K = \|A^{-1}\|_\infty$).
- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_pos_lt`: Theorem 3.1 for
  $\lambda_1 > \lambda_2 > a$ with $\lambda_2 > 0$.
- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_pos_gt`: Theorem 3.1 for
  $a > \lambda_1 > \lambda_2 > 0$.
- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_pos`: unified piecewise Theorem 3.1 for
  $\lambda_1 > \lambda_2 > 0$.
- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_neg`: unified piecewise Theorem 3.1 for
  $0 > \lambda_1 > \lambda_2$.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): Theorem `\ref{thm-cases}` (cases
  with distinct positive and distinct negative eigenvalues).
-/

public section

namespace Papers.arxiv_2203_13065

open MeasureTheory Filter Set

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Exponential decay bound $\|e^{-sA}\|_\infty \le C e^{-\lambda_2 s}$ for $s \ge 0$
when $\lambda_1 > \lambda_2 > 0$. -/
private lemma exp_neg_smul_bound_distinct_pos {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (hbc : b * c = (l₁ - a) * (a - l₂)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp ((-s) • !![a, b; c, l₁ + l₂ - a])‖ ≤ C * Real.exp (-l₂ * s) := by
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr h12
  let C : ℝ := (1 / (l₁ - l₂)) *
    max ((|a - l₂| + |l₁ - a|) + |b| * 2) (|c| * 2 + (|l₁ - a| + |a - l₂|)) + 1
  refine ⟨C, by positivity, fun s hs ↦ ?_⟩
  rw [exp_smul_distinct_real h12.ne' hbc (-s), linfty_norm_mat2_eq]
  have he1 : Real.exp (l₁ * -s) ≤ Real.exp (-l₂ * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (l₂ * -s) = Real.exp (-l₂ * s) := by ring_nf
  have h1pos : 0 ≤ Real.exp (l₁ * -s) := Real.exp_nonneg _
  have h2pos : 0 ≤ Real.exp (l₂ * -s) := Real.exp_nonneg _
  have hdiff : |Real.exp (l₁ * -s) - Real.exp (l₂ * -s)| ≤ 2 * Real.exp (-l₂ * s) := by
    calc
      |Real.exp (l₁ * -s) - Real.exp (l₂ * -s)|
        ≤ |Real.exp (l₁ * -s)| + |Real.exp (l₂ * -s)| := abs_sub _ _
      _ = Real.exp (l₁ * -s) + Real.exp (l₂ * -s) := by
          rw [abs_of_nonneg h1pos, abs_of_nonneg h2pos]
      _ ≤ Real.exp (-l₂ * s) + Real.exp (-l₂ * s) := add_le_add he1 he2.le
      _ = 2 * Real.exp (-l₂ * s) := by ring
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsub)]
  rw [← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ (one_div_nonneg.mpr hsub.le)]
  have hr1 : |(a - l₂) * Real.exp (l₁ * -s) + (l₁ - a) * Real.exp (l₂ * -s)| +
      |b| * |Real.exp (l₁ * -s) - Real.exp (l₂ * -s)| ≤
      ((|a - l₂| + |l₁ - a|) + |b| * 2) * Real.exp (-l₂ * s) := by
    have htri : |(a - l₂) * Real.exp (l₁ * -s) + (l₁ - a) * Real.exp (l₂ * -s)| ≤
        |a - l₂| * Real.exp (l₁ * -s) + |l₁ - a| * Real.exp (l₂ * -s) := by
      simpa [abs_mul, abs_of_nonneg h1pos, abs_of_nonneg h2pos] using
        abs_add_le ((a - l₂) * Real.exp (l₁ * -s)) ((l₁ - a) * Real.exp (l₂ * -s))
    nlinarith [abs_nonneg (a - l₂), abs_nonneg (l₁ - a), abs_nonneg b]
  have hr2 : |c| * |Real.exp (l₁ * -s) - Real.exp (l₂ * -s)| +
      |(l₁ - a) * Real.exp (l₁ * -s) + (a - l₂) * Real.exp (l₂ * -s)| ≤
      (|c| * 2 + (|l₁ - a| + |a - l₂|)) * Real.exp (-l₂ * s) := by
    have htri : |(l₁ - a) * Real.exp (l₁ * -s) + (a - l₂) * Real.exp (l₂ * -s)| ≤
        |l₁ - a| * Real.exp (l₁ * -s) + |a - l₂| * Real.exp (l₂ * -s) := by
      simpa [abs_mul, abs_of_nonneg h1pos, abs_of_nonneg h2pos] using
        abs_add_le ((l₁ - a) * Real.exp (l₁ * -s)) ((a - l₂) * Real.exp (l₂ * -s))
    nlinarith [abs_nonneg (a - l₂), abs_nonneg (l₁ - a), abs_nonneg c]
  have hmax : max (|(a - l₂) * Real.exp (l₁ * -s) + (l₁ - a) * Real.exp (l₂ * -s)| +
        |b| * |Real.exp (l₁ * -s) - Real.exp (l₂ * -s)|)
      (|c| * |Real.exp (l₁ * -s) - Real.exp (l₂ * -s)| +
        |(l₁ - a) * Real.exp (l₁ * -s) + (a - l₂) * Real.exp (l₂ * -s)|) ≤
      max ((|a - l₂| + |l₁ - a|) + |b| * 2) (|c| * 2 + (|l₁ - a| + |a - l₂|)) *
        Real.exp (-l₂ * s) :=
    max_le (hr1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
      (hr2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
  have hstep1 := mul_le_mul_of_nonneg_left hmax (one_div_nonneg.mpr hsub.le)
  refine hstep1.trans ?_
  dsimp [C]
  nlinarith [Real.exp_pos (-l₂ * s)]

private lemma distinct_pos_component0_bound {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) (ha1 : a ≤ l₁)
    (hbc : b * c = (l₁ - a) * (a - l₂)) (t : ℝ)
    {q : ℝ → Fin 2 → ℝ} (hq : ∀ s : ℝ, ‖q s‖ ≤ 1) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi t) ∧
      (∫ s in Ioi t, g s) = (l₁ + l₂ + |b| - a) / (l₁ * l₂) ∧
      ∀ s ∈ Ioi t,
        |((NormedSpace.exp ((t - s) • !![a, b; c, l₁ + l₂ - a])).mulVec (q s)) 0| ≤ g s := by
  have h1 : 0 < l₁ := h2.trans h12
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr h12
  let g₀ : ℝ → ℝ := fun s ↦ (1 / (l₁ - l₂)) *
    (((a - l₂) - |b|) * Real.exp (l₁ * (t - s)) + ((l₁ - a) + |b|) * Real.exp (l₂ * (t - s)))
  refine ⟨g₀, ?_, ?_, fun s hs ↦ ?_⟩
  · exact (((integrableOn_exp_sub_Ioi h1 t).const_mul _).add
      ((integrableOn_exp_sub_Ioi h2 t).const_mul _)).const_mul _
  · simp only [g₀, integral_const_mul]
    rw [integral_add ((integrableOn_exp_sub_Ioi h1 t).const_mul _)
      ((integrableOn_exp_sub_Ioi h2 t).const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_sub_Ioi h1 t,
      integral_exp_sub_Ioi h2 t]
    field_simp [hsub.ne', h1.ne', h2.ne']
    ring
  · have hst : t - s < 0 := sub_neg.mpr hs
    have hexp_le : Real.exp (l₁ * (t - s)) ≤ Real.exp (l₂ * (t - s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hle := abs_exp_mulVec_le_kernel (A := !![a, b; c, l₁ + l₂ - a]) hq t s 0
    nth_rw 2 3 [exp_smul_distinct_real h12.ne' hbc (t - s)] at hle
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsub)] at hle
    have hp1 : 0 ≤ (a - l₂) * Real.exp (l₁ * (t - s)) + (l₁ - a) * Real.exp (l₂ * (t - s)) := by
      nlinarith [Real.exp_pos (l₁ * (t - s)), Real.exp_pos (l₂ * (t - s))]
    have hp2 : Real.exp (l₁ * (t - s)) - Real.exp (l₂ * (t - s)) ≤ 0 := sub_nonpos.mpr hexp_le
    rw [abs_of_nonneg hp1, abs_of_nonpos hp2, ← mul_add] at hle
    dsimp [g₀]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hsub.le))
    linarith

private lemma distinct_pos_component1_bound {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) (ha2 : l₂ ≤ a)
    (hbc : b * c = (l₁ - a) * (a - l₂)) (t : ℝ)
    {q : ℝ → Fin 2 → ℝ} (hq : ∀ s : ℝ, ‖q s‖ ≤ 1) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi t) ∧
      (∫ s in Ioi t, g s) = (a + |c|) / (l₁ * l₂) ∧
      ∀ s ∈ Ioi t,
        |((NormedSpace.exp ((t - s) • !![a, b; c, l₁ + l₂ - a])).mulVec (q s)) 1| ≤ g s := by
  have h1 : 0 < l₁ := h2.trans h12
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr h12
  let g₁ : ℝ → ℝ := fun s ↦ (1 / (l₁ - l₂)) *
    ((|c| + (a - l₂)) * Real.exp (l₂ * (t - s)) + ((l₁ - a) - |c|) * Real.exp (l₁ * (t - s)))
  refine ⟨g₁, ?_, ?_, fun s hs ↦ ?_⟩
  · exact (((integrableOn_exp_sub_Ioi h2 t).const_mul _).add
      ((integrableOn_exp_sub_Ioi h1 t).const_mul _)).const_mul _
  · simp only [g₁, integral_const_mul]
    rw [integral_add ((integrableOn_exp_sub_Ioi h2 t).const_mul _)
      ((integrableOn_exp_sub_Ioi h1 t).const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_sub_Ioi h2 t,
      integral_exp_sub_Ioi h1 t]
    field_simp [hsub.ne', h1.ne', h2.ne']
    ring
  · have hst : t - s < 0 := sub_neg.mpr hs
    have hexp_le : Real.exp (l₁ * (t - s)) ≤ Real.exp (l₂ * (t - s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hle := abs_exp_mulVec_le_kernel (A := !![a, b; c, l₁ + l₂ - a]) hq t s 1
    nth_rw 2 3 [exp_smul_distinct_real h12.ne' hbc (t - s)] at hle
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsub)] at hle
    have hp1 : Real.exp (l₁ * (t - s)) - Real.exp (l₂ * (t - s)) ≤ 0 := sub_nonpos.mpr hexp_le
    have hp2 : 0 ≤ (l₁ - a) * Real.exp (l₁ * (t - s)) + (a - l₂) * Real.exp (l₂ * (t - s)) := by
      nlinarith [Real.exp_pos (l₁ * (t - s)), Real.exp_pos (l₂ * (t - s))]
    rw [abs_of_nonpos hp1, abs_of_nonneg hp2, ← mul_add] at hle
    dsimp [g₁]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hsub.le))
    linarith

/-- Theorem 3.1 (distinct positive eigenvalues, middle regime $\lambda_1 \ge a \ge \lambda_2 > 0$):
$\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable on $\mathbb{R}$ with constant
$K = \|A^{-1}\|_\infty$. -/
theorem isHUSWithConstant_distinct_pos_between {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) (ha1 : a ≤ l₁) (ha2 : l₂ ≤ a)
    (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a] ‖(!![a, b; c, l₁ + l₂ - a])⁻¹‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, l₁ + l₂ - a]
  have h1 : 0 < l₁ := h2.trans h12
  have hdet : A.det = l₁ * l₂ := by
    simp only [A, Matrix.det_fin_two_of]; linear_combination -hbc
  have hinv_eq : ‖A⁻¹‖ =
      max ((l₁ + l₂ + |b| - a) / (l₁ * l₂)) ((a + |c|) / (l₁ * l₂)) := by
    rw [linfty_norm_inv_mat2_eq A, hdet]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_pos (mul_pos h1 h2), abs_of_nonneg (by linarith), abs_of_nonneg (h2.le.trans ha2),
      max_div_div_right (mul_pos h1 h2).le]
    congr 2 <;> ring
  rw [hinv_eq]
  obtain ⟨C, hC, hdecay⟩ := exp_neg_smul_bound_distinct_pos h12 hbc
  refine isHUSWithConstant_of_Ioi_bound hC h2 hdecay fun t q hq ↦
    ⟨distinct_pos_component0_bound h12 h2 ha1 hbc t hq,
     distinct_pos_component1_bound h12 h2 ha2 hbc t hq⟩

/-- Theorem 3.1 (distinct positive eigenvalues, lower regime $\lambda_1 > \lambda_2 > a$ with
$\lambda_2 > 0$). -/
theorem isHUSWithConstant_distinct_pos_lt {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) (ha : a < l₂)
    (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      (max ((l₁ + l₂ + |b| - a) / (l₁ * l₂))
        ((a + |c| + 2 * (l₂ - a) * ((l₁ - a) / (l₂ - a)) ^ (-l₂ / (l₁ - l₂))) /
          (l₁ * l₂))) := by
  have h1 : 0 < l₁ := h2.trans h12
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr h12
  have h2a : 0 < l₂ - a := sub_pos.mpr ha
  have h1a : 0 < l₁ - a := sub_pos.mpr (ha.trans h12)
  have hratio : 1 < (l₁ - a) / (l₂ - a) := (one_lt_div h2a).mpr (by linarith)
  have hratio_pos : 0 < (l₁ - a) / (l₂ - a) := zero_lt_one.trans hratio
  obtain ⟨C, hC, hdecay⟩ := exp_neg_smul_bound_distinct_pos h12 hbc
  refine isHUSWithConstant_of_Ioi_bound hC h2 hdecay fun t q hq ↦ by
    refine ⟨distinct_pos_component0_bound h12 h2 (ha.trans h12).le hbc t hq, ?_⟩
    let h : ℝ → ℝ := fun s ↦
      (l₁ - a) * Real.exp (l₁ * (t - s)) + (a - l₂) * Real.exp (l₂ * (t - s))
    let g₁ : ℝ → ℝ := fun s ↦
      (1 / (l₁ - l₂)) * (|c| * (Real.exp (l₂ * (t - s)) - Real.exp (l₁ * (t - s))) + |h s|)
    have hint_h : IntegrableOn h (Ioi t) :=
      ((integrableOn_exp_sub_Ioi h1 t).const_mul _).add
        ((integrableOn_exp_sub_Ioi h2 t).const_mul _)
    refine ⟨g₁, ?_, ?_, fun s hs ↦ ?_⟩
    · exact (((integrableOn_exp_sub_Ioi h2 t).sub (integrableOn_exp_sub_Ioi h1 t)).const_mul
        |c| |>.add hint_h.norm).const_mul _
    · let t₀ : ℝ := t + Real.log ((l₁ - a) / (l₂ - a)) / (l₁ - l₂)
      have ht₀ : t < t₀ := by
        have hlog : 0 < Real.log ((l₁ - a) / (l₂ - a)) := Real.log_pos hratio
        have : 0 < Real.log ((l₁ - a) / (l₂ - a)) / (l₁ - l₂) := div_pos hlog hsub
        linarith
      have hpos : ∀ s ∈ Ioo t t₀, 0 ≤ h s := by
        intro s hs
        have hlt : (l₁ - l₂) * (s - t) < Real.log ((l₁ - a) / (l₂ - a)) := by
          have := (lt_div_iff₀ hsub).mp (sub_lt_iff_lt_add'.mpr hs.2)
          linarith
        have hexp_lt : Real.exp ((l₁ - l₂) * (s - t)) < (l₁ - a) / (l₂ - a) := by
          rw [← Real.exp_log hratio_pos]
          exact Real.exp_lt_exp.mpr hlt
        have hmul : (l₂ - a) * Real.exp ((l₁ - l₂) * (s - t)) < l₁ - a :=
          (mul_comm _ _).trans_lt ((lt_div_iff₀ h2a).mp hexp_lt)
        have hfactor : Real.exp (l₂ * (t - s)) =
            Real.exp (l₁ * (t - s)) * Real.exp ((l₁ - l₂) * (s - t)) := by
          rw [← Real.exp_add]; ring_nf
        dsimp [h]
        rw [hfactor]
        nlinarith [Real.exp_pos (l₁ * (t - s))]
      have hneg : ∀ s ∈ Ioi t₀, h s ≤ 0 := by
        intro s hs
        have hgt : Real.log ((l₁ - a) / (l₂ - a)) < (l₁ - l₂) * (s - t) := by
          have := (div_lt_iff₀ hsub).mp (lt_sub_iff_add_lt'.mpr hs)
          linarith
        have hexp_gt : (l₁ - a) / (l₂ - a) < Real.exp ((l₁ - l₂) * (s - t)) := by
          rw [← Real.exp_log hratio_pos]
          exact Real.exp_lt_exp.mpr hgt
        have hmul : l₁ - a < (l₂ - a) * Real.exp ((l₁ - l₂) * (s - t)) :=
          ((div_lt_iff₀ h2a).mp hexp_gt).trans_eq (mul_comm _ _)
        have hfactor : Real.exp (l₂ * (t - s)) =
            Real.exp (l₁ * (t - s)) * Real.exp ((l₁ - l₂) * (s - t)) := by
          rw [← Real.exp_add]; ring_nf
        dsimp [h]
        rw [hfactor]
        nlinarith [Real.exp_pos (l₁ * (t - s))]
      have habs_int : (∫ s in Ioi t, |h s|) = (∫ s in Ioc t t₀, h s) - (∫ s in Ioi t₀, h s) :=
        integral_abs_Ioi_split ht₀ hint_h hpos hneg
      let F : ℝ → ℝ := fun s ↦
        -((l₁ - a) / l₁) * Real.exp (l₁ * (t - s)) - ((a - l₂) / l₂) * Real.exp (l₂ * (t - s))
      have hF_deriv : ∀ s : ℝ, HasDerivAt F (h s) s := by
        intro s
        have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (l₁ * (t - u)))
            ((-l₁) * Real.exp (l₁ * (t - s))) s := by
          convert (Real.hasDerivAt_exp (l₁ * (t - s))).comp s
            (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul l₁) using 1
          · rfl
          · ring
        have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (l₂ * (t - u)))
            ((-l₂) * Real.exp (l₂ * (t - s))) s := by
          convert (Real.hasDerivAt_exp (l₂ * (t - s))).comp s
            (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul l₂) using 1
          · rfl
          · ring
        convert (hd1.const_mul (-((l₁ - a) / l₁))).sub (hd2.const_mul ((a - l₂) / l₂)) using 1
        dsimp [h]
        field_simp [h1.ne', h2.ne']
        ring
      have hIoc : (∫ s in Ioc t t₀, h s) = F t₀ - F t := by
        rw [← intervalIntegral.integral_of_le ht₀.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.le).mpr
            (hint_h.mono_set Ioc_subset_Ioi_self))
      have hIoi_t₀ : (∫ s in Ioi t₀, h s) =
          ((l₁ - a) / l₁) * Real.exp (l₁ * (t - t₀)) +
            ((a - l₂) / l₂) * Real.exp (l₂ * (t - t₀)) := by
        dsimp [h]
        rw [integral_add ((integrableOn_exp_sub_Ioi h1 t).mono_set (Ioi_subset_Ioi ht₀.le)
            |>.const_mul _)
          ((integrableOn_exp_sub_Ioi h2 t).mono_set (Ioi_subset_Ioi ht₀.le) |>.const_mul _),
          integral_const_mul, integral_const_mul]
        have h1_t₀ : (∫ s in Ioi t₀, Real.exp (l₁ * (t - s))) =
            Real.exp (l₁ * (t - t₀)) / l₁ := by
          have heq : (fun s : ℝ ↦ Real.exp (l₁ * (t - s))) =
              fun s : ℝ ↦ Real.exp (l₁ * (t - t₀)) * Real.exp (l₁ * (t₀ - s)) := by
            funext s; rw [← Real.exp_add]; ring_nf
          rw [heq, integral_const_mul, integral_exp_sub_Ioi h1 t₀]; ring
        have h2_t₀ : (∫ s in Ioi t₀, Real.exp (l₂ * (t - s))) =
            Real.exp (l₂ * (t - t₀)) / l₂ := by
          have heq : (fun s : ℝ ↦ Real.exp (l₂ * (t - s))) =
              fun s : ℝ ↦ Real.exp (l₂ * (t - t₀)) * Real.exp (l₂ * (t₀ - s)) := by
            funext s; rw [← Real.exp_add]; ring_nf
          rw [heq, integral_const_mul, integral_exp_sub_Ioi h2 t₀]; ring
        rw [h1_t₀, h2_t₀]
        ring
      have he1_t₀ : Real.exp (l₁ * (t - t₀)) =
          ((l₁ - a) / (l₂ - a)) ^ (-l₁ / (l₁ - l₂)) := by
        rw [Real.rpow_def_of_pos hratio_pos]
        congr 1
        dsimp [t₀]
        field_simp [hsub.ne']
        ring
      have he2_t₀ : Real.exp (l₂ * (t - t₀)) =
          ((l₁ - a) / (l₂ - a)) ^ (-l₂ / (l₁ - l₂)) := by
        rw [Real.rpow_def_of_pos hratio_pos]
        congr 1
        dsimp [t₀]
        field_simp [hsub.ne']
        ring
      have hpow_rel : ((l₁ - a) / (l₂ - a)) ^ (-l₁ / (l₁ - l₂)) =
          ((l₂ - a) / (l₁ - a)) * ((l₁ - a) / (l₂ - a)) ^ (-l₂ / (l₁ - l₂)) := by
        have hexp_eq : -l₁ / (l₁ - l₂) = (-1 : ℝ) + (-l₂ / (l₁ - l₂)) := by
          field_simp [hsub.ne']; ring
        rw [hexp_eq, Real.rpow_add hratio_pos, Real.rpow_neg_one, inv_div]
      have hint_diff : IntegrableOn
          (fun s : ℝ ↦ |c| * (Real.exp (l₂ * (t - s)) - Real.exp (l₁ * (t - s)))) (Ioi t) :=
        ((integrableOn_exp_sub_Ioi h2 t).sub (integrableOn_exp_sub_Ioi h1 t)).const_mul _
      simp only [g₁, integral_const_mul]
      rw [integral_add hint_diff hint_h.abs, integral_const_mul,
        integral_sub (integrableOn_exp_sub_Ioi h2 t) (integrableOn_exp_sub_Ioi h1 t),
        integral_exp_sub_Ioi h2 t, integral_exp_sub_Ioi h1 t, habs_int, hIoc, hIoi_t₀]
      dsimp [F]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      rw [he1_t₀, he2_t₀, hpow_rel]
      generalize ((l₁ - a) / (l₂ - a)) ^ (-l₂ / (l₁ - l₂)) = P
      field_simp [hsub.ne', h1.ne', h2.ne', h1a.ne', h2a.ne']
      ring
    · have hst : t - s < 0 := sub_neg.mpr hs
      have hexp_le : Real.exp (l₁ * (t - s)) ≤ Real.exp (l₂ * (t - s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hle := abs_exp_mulVec_le_kernel (A := !![a, b; c, l₁ + l₂ - a]) hq t s 1
      nth_rw 2 3 [exp_smul_distinct_real h12.ne' hbc (t - s)] at hle
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsub)] at hle
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), ← mul_add] at hle
      dsimp [g₁, h]
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hsub.le))
      linarith

/-- Theorem 3.1 (distinct positive eigenvalues, upper regime $a > \lambda_1 > \lambda_2 > 0$). -/
theorem isHUSWithConstant_distinct_pos_gt {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) (ha : l₁ < a)
    (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      (max ((l₁ + l₂ + |b| - a +
            2 * (a - l₁) * ((a - l₂) / (a - l₁)) ^ (-l₂ / (l₁ - l₂))) / (l₁ * l₂))
        ((a + |c|) / (l₁ * l₂))) := by
  have h1 : 0 < l₁ := h2.trans h12
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr h12
  have ha1 : 0 < a - l₁ := sub_pos.mpr ha
  have ha2 : 0 < a - l₂ := sub_pos.mpr (h12.trans ha)
  have hratio : 1 < (a - l₂) / (a - l₁) := (one_lt_div ha1).mpr (by linarith)
  have hratio_pos : 0 < (a - l₂) / (a - l₁) := zero_lt_one.trans hratio
  obtain ⟨C, hC, hdecay⟩ := exp_neg_smul_bound_distinct_pos h12 hbc
  refine isHUSWithConstant_of_Ioi_bound hC h2 hdecay fun t q hq ↦ by
    refine ⟨?_, distinct_pos_component1_bound h12 h2 (h12.trans ha).le hbc t hq⟩
    let h : ℝ → ℝ := fun s ↦
      (a - l₂) * Real.exp (l₁ * (t - s)) + (l₁ - a) * Real.exp (l₂ * (t - s))
    let g₀ : ℝ → ℝ := fun s ↦
      (1 / (l₁ - l₂)) * (|h s| + |b| * (Real.exp (l₂ * (t - s)) - Real.exp (l₁ * (t - s))))
    have hint_h : IntegrableOn h (Ioi t) :=
      ((integrableOn_exp_sub_Ioi h1 t).const_mul _).add
        ((integrableOn_exp_sub_Ioi h2 t).const_mul _)
    refine ⟨g₀, ?_, ?_, fun s hs ↦ ?_⟩
    · exact (hint_h.norm.add
        (((integrableOn_exp_sub_Ioi h2 t).sub (integrableOn_exp_sub_Ioi h1 t)).const_mul
          |b|)).const_mul _
    · let t₀ : ℝ := t + Real.log ((a - l₂) / (a - l₁)) / (l₁ - l₂)
      have ht₀ : t < t₀ := by
        have hlog : 0 < Real.log ((a - l₂) / (a - l₁)) := Real.log_pos hratio
        have : 0 < Real.log ((a - l₂) / (a - l₁)) / (l₁ - l₂) := div_pos hlog hsub
        linarith
      have hpos : ∀ s ∈ Ioo t t₀, 0 ≤ h s := by
        intro s hs
        have hlt : (l₁ - l₂) * (s - t) < Real.log ((a - l₂) / (a - l₁)) := by
          have := (lt_div_iff₀ hsub).mp (sub_lt_iff_lt_add'.mpr hs.2)
          linarith
        have hexp_lt : Real.exp ((l₁ - l₂) * (s - t)) < (a - l₂) / (a - l₁) := by
          rw [← Real.exp_log hratio_pos]
          exact Real.exp_lt_exp.mpr hlt
        have hmul : (a - l₁) * Real.exp ((l₁ - l₂) * (s - t)) < a - l₂ :=
          (mul_comm _ _).trans_lt ((lt_div_iff₀ ha1).mp hexp_lt)
        have hfactor : Real.exp (l₂ * (t - s)) =
            Real.exp (l₁ * (t - s)) * Real.exp ((l₁ - l₂) * (s - t)) := by
          rw [← Real.exp_add]; ring_nf
        dsimp [h]
        rw [hfactor]
        nlinarith [Real.exp_pos (l₁ * (t - s))]
      have hneg : ∀ s ∈ Ioi t₀, h s ≤ 0 := by
        intro s hs
        have hgt : Real.log ((a - l₂) / (a - l₁)) < (l₁ - l₂) * (s - t) := by
          have := (div_lt_iff₀ hsub).mp (lt_sub_iff_add_lt'.mpr hs)
          linarith
        have hexp_gt : (a - l₂) / (a - l₁) < Real.exp ((l₁ - l₂) * (s - t)) := by
          rw [← Real.exp_log hratio_pos]
          exact Real.exp_lt_exp.mpr hgt
        have hmul : a - l₂ < (a - l₁) * Real.exp ((l₁ - l₂) * (s - t)) :=
          ((div_lt_iff₀ ha1).mp hexp_gt).trans_eq (mul_comm _ _)
        have hfactor : Real.exp (l₂ * (t - s)) =
            Real.exp (l₁ * (t - s)) * Real.exp ((l₁ - l₂) * (s - t)) := by
          rw [← Real.exp_add]; ring_nf
        dsimp [h]
        rw [hfactor]
        nlinarith [Real.exp_pos (l₁ * (t - s))]
      have habs_int : (∫ s in Ioi t, |h s|) = (∫ s in Ioc t t₀, h s) - (∫ s in Ioi t₀, h s) :=
        integral_abs_Ioi_split ht₀ hint_h hpos hneg
      let F : ℝ → ℝ := fun s ↦
        -((a - l₂) / l₁) * Real.exp (l₁ * (t - s)) - ((l₁ - a) / l₂) * Real.exp (l₂ * (t - s))
      have hF_deriv : ∀ s : ℝ, HasDerivAt F (h s) s := by
        intro s
        have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (l₁ * (t - u)))
            ((-l₁) * Real.exp (l₁ * (t - s))) s := by
          convert (Real.hasDerivAt_exp (l₁ * (t - s))).comp s
            (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul l₁) using 1
          · rfl
          · ring
        have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (l₂ * (t - u)))
            ((-l₂) * Real.exp (l₂ * (t - s))) s := by
          convert (Real.hasDerivAt_exp (l₂ * (t - s))).comp s
            (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul l₂) using 1
          · rfl
          · ring
        convert (hd1.const_mul (-((a - l₂) / l₁))).sub (hd2.const_mul ((l₁ - a) / l₂)) using 1
        dsimp [h]
        field_simp [h1.ne', h2.ne']
        ring
      have hIoc : (∫ s in Ioc t t₀, h s) = F t₀ - F t := by
        rw [← intervalIntegral.integral_of_le ht₀.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.le).mpr
            (hint_h.mono_set Ioc_subset_Ioi_self))
      have hIoi_t₀ : (∫ s in Ioi t₀, h s) =
          ((a - l₂) / l₁) * Real.exp (l₁ * (t - t₀)) +
            ((l₁ - a) / l₂) * Real.exp (l₂ * (t - t₀)) := by
        dsimp [h]
        rw [integral_add ((integrableOn_exp_sub_Ioi h1 t).mono_set (Ioi_subset_Ioi ht₀.le)
            |>.const_mul _)
          ((integrableOn_exp_sub_Ioi h2 t).mono_set (Ioi_subset_Ioi ht₀.le) |>.const_mul _),
          integral_const_mul, integral_const_mul]
        have h1_t₀ : (∫ s in Ioi t₀, Real.exp (l₁ * (t - s))) =
            Real.exp (l₁ * (t - t₀)) / l₁ := by
          have heq : (fun s : ℝ ↦ Real.exp (l₁ * (t - s))) =
              fun s : ℝ ↦ Real.exp (l₁ * (t - t₀)) * Real.exp (l₁ * (t₀ - s)) := by
            funext s; rw [← Real.exp_add]; ring_nf
          rw [heq, integral_const_mul, integral_exp_sub_Ioi h1 t₀]; ring
        have h2_t₀ : (∫ s in Ioi t₀, Real.exp (l₂ * (t - s))) =
            Real.exp (l₂ * (t - t₀)) / l₂ := by
          have heq : (fun s : ℝ ↦ Real.exp (l₂ * (t - s))) =
              fun s : ℝ ↦ Real.exp (l₂ * (t - t₀)) * Real.exp (l₂ * (t₀ - s)) := by
            funext s; rw [← Real.exp_add]; ring_nf
          rw [heq, integral_const_mul, integral_exp_sub_Ioi h2 t₀]; ring
        rw [h1_t₀, h2_t₀]
        ring
      have he1_t₀ : Real.exp (l₁ * (t - t₀)) =
          ((a - l₂) / (a - l₁)) ^ (-l₁ / (l₁ - l₂)) := by
        rw [Real.rpow_def_of_pos hratio_pos]
        congr 1
        dsimp [t₀]
        field_simp [hsub.ne']
        ring
      have he2_t₀ : Real.exp (l₂ * (t - t₀)) =
          ((a - l₂) / (a - l₁)) ^ (-l₂ / (l₁ - l₂)) := by
        rw [Real.rpow_def_of_pos hratio_pos]
        congr 1
        dsimp [t₀]
        field_simp [hsub.ne']
        ring
      have hpow_rel : ((a - l₂) / (a - l₁)) ^ (-l₁ / (l₁ - l₂)) =
          ((a - l₁) / (a - l₂)) * ((a - l₂) / (a - l₁)) ^ (-l₂ / (l₁ - l₂)) := by
        have hexp_eq : -l₁ / (l₁ - l₂) = (-1 : ℝ) + (-l₂ / (l₁ - l₂)) := by
          field_simp [hsub.ne']; ring
        rw [hexp_eq, Real.rpow_add hratio_pos, Real.rpow_neg_one, inv_div]
      have hint_diff : IntegrableOn
          (fun s : ℝ ↦ |b| * (Real.exp (l₂ * (t - s)) - Real.exp (l₁ * (t - s)))) (Ioi t) :=
        ((integrableOn_exp_sub_Ioi h2 t).sub (integrableOn_exp_sub_Ioi h1 t)).const_mul _
      simp only [g₀, integral_const_mul]
      rw [integral_add hint_h.abs hint_diff, integral_const_mul,
        integral_sub (integrableOn_exp_sub_Ioi h2 t) (integrableOn_exp_sub_Ioi h1 t),
        integral_exp_sub_Ioi h2 t, integral_exp_sub_Ioi h1 t, habs_int, hIoc, hIoi_t₀]
      dsimp [F]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      rw [he1_t₀, he2_t₀, hpow_rel]
      generalize ((a - l₂) / (a - l₁)) ^ (-l₂ / (l₁ - l₂)) = P
      field_simp [hsub.ne', h1.ne', h2.ne', ha1.ne', ha2.ne']
      ring
    · have hst : t - s < 0 := sub_neg.mpr hs
      have hexp_le : Real.exp (l₁ * (t - s)) ≤ Real.exp (l₂ * (t - s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hle := abs_exp_mulVec_le_kernel (A := !![a, b; c, l₁ + l₂ - a]) hq t s 0
      nth_rw 2 3 [exp_smul_distinct_real h12.ne' hbc (t - s)] at hle
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsub)] at hle
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), ← mul_add] at hle
      dsimp [g₀, h]
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hsub.le))
      linarith

/-- Theorem 3.1 (distinct positive eigenvalues $\lambda_1 > \lambda_2 > 0$, unified piecewise
formula). -/
theorem isHUSWithConstant_distinct_pos {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      (if l₂ ≤ a ∧ a ≤ l₁ then ‖(!![a, b; c, l₁ + l₂ - a])⁻¹‖
       else if a < l₂ then
         max ((l₁ + l₂ + |b| - a) / (l₁ * l₂))
           ((a + |c| + 2 * (l₂ - a) * ((l₁ - a) / (l₂ - a)) ^ (-l₂ / (l₁ - l₂))) /
             (l₁ * l₂))
       else
         max ((l₁ + l₂ + |b| - a +
               2 * (a - l₁) * ((a - l₂) / (a - l₁)) ^ (-l₂ / (l₁ - l₂))) / (l₁ * l₂))
           ((a + |c|) / (l₁ * l₂))) := by
  split_ifs with hbet hlt
  · exact isHUSWithConstant_distinct_pos_between h12 h2 hbet.2 hbet.1 hbc
  · exact isHUSWithConstant_distinct_pos_lt h12 h2 hlt hbc
  · have hgt : l₁ < a := lt_of_not_ge fun hle ↦ hbet ⟨le_of_not_gt hlt, hle⟩
    exact isHUSWithConstant_distinct_pos_gt h12 h2 hgt hbc

/-- Helper identity expressing $-A$ for distinct eigenvalues $(\lambda_1, \lambda_2)$ in
canonical form with distinct eigenvalues $(-\lambda_2, -\lambda_1)$. -/
private lemma neg_mat_distinct_eq (a b c l₁ l₂ : ℝ) :
    -(!![a, b; c, l₁ + l₂ - a] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-a, -b; -c, (-l₂) + (-l₁) - (-a)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Theorem 3.1 (distinct negative eigenvalues $0 > \lambda_1 > \lambda_2$, unified piecewise
formula, deduced via time-reversal symmetry $A \mapsto -A$). -/
theorem isHUSWithConstant_distinct_neg {a b c l₁ l₂ : ℝ}
    (h1 : l₁ < 0) (h12 : l₂ < l₁) (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      (if l₂ ≤ a ∧ a ≤ l₁ then ‖(!![a, b; c, l₁ + l₂ - a])⁻¹‖
       else if a < l₂ then
         max ((|l₁| + |l₂| + a + |b| +
               2 * (l₁ - a) * ((l₁ - a) / (l₂ - a)) ^ (l₂ / (l₁ - l₂))) / (l₁ * l₂))
           ((|a| + |c|) / (l₁ * l₂))
       else
         max ((|l₁| + |l₂| + a + |b|) / (l₁ * l₂))
           ((-a + |c| +
               2 * (a - l₂) * ((a - l₁) / (a - l₂)) ^ (-l₂ / (l₁ - l₂))) / (l₁ * l₂))) := by
  have hbc' : (-b) * (-c) = ((-l₂) - (-a)) * ((-a) - (-l₁)) := by linear_combination hbc
  have hpos := isHUSWithConstant_distinct_pos (neg_lt_neg h12) (neg_pos.mpr h1) hbc'
  rw [← isHUSWithConstant_neg_iff, neg_mat_distinct_eq]
  have hsub : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr h12.ne'
  have hsub' : -l₂ - -l₁ ≠ 0 := by intro h0; apply hsub; linear_combination h0
  have hinv_neg :
      ‖(-(!![a, b; c, l₁ + l₂ - a] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹‖ =
        ‖(!![a, b; c, l₁ + l₂ - a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ := by
    rw [linfty_norm_inv_mat2_eq, linfty_norm_inv_mat2_eq]
    simp only [Matrix.neg_apply, abs_neg, Matrix.det_neg, Fintype.card_fin,
      even_two, Even.neg_pow, one_pow, one_mul]
  split_ifs with hbet hlt
  · have hbet' : -l₁ ≤ -a ∧ -a ≤ -l₂ := ⟨neg_le_neg hbet.2, neg_le_neg hbet.1⟩
    rw [neg_mat_distinct_eq] at hinv_neg
    simp only [hbet', hinv_neg] at hpos
    exact hpos
  · have hnbet' : ¬(-l₁ ≤ -a ∧ -a ≤ -l₂) :=
      fun h ↦ hbet ⟨neg_le_neg_iff.mp h.2, neg_le_neg_iff.mp h.1⟩
    have hnlt' : ¬(-a < -l₁) := not_lt_of_ge (neg_le_neg (hlt.trans h12).le)
    simp only [hnbet', hnlt', ↓reduceIte] at hpos
    have ha_neg : a < 0 := hlt.trans (h12.trans h1)
    have h2a : 0 < l₂ - a := sub_pos.mpr hlt
    have h1a : 0 < l₁ - a := sub_pos.mpr (hlt.trans h12)
    have hratio_pos : 0 < (l₁ - a) / (l₂ - a) := div_pos h1a h2a
    have hpow : 2 * (-a - -l₂) * ((-a - -l₁) / (-a - -l₂)) ^ (-(-l₁) / (-l₂ - -l₁)) =
        2 * (l₁ - a) * ((l₁ - a) / (l₂ - a)) ^ (l₂ / (l₁ - l₂)) := by
      have harg : (-a - -l₁) / (-a - -l₂) = (l₁ - a) / (l₂ - a) := by ring
      have hexp : -(-l₁) / (-l₂ - -l₁) = 1 + l₂ / (l₁ - l₂) := by
        field_simp [hsub, hsub']; ring
      rw [harg, hexp, Real.rpow_add hratio_pos, Real.rpow_one]
      field_simp [h2a.ne']
      ring
    convert hpos using 2
    · rw [abs_of_neg h1, abs_of_neg (h12.trans h1), abs_neg, hpow]
      ring
    · rw [abs_of_neg ha_neg, abs_neg]
      ring
  · have hgt : l₁ < a := lt_of_not_ge fun hle ↦ hbet ⟨le_of_not_gt hlt, hle⟩
    have hnbet' : ¬(-l₁ ≤ -a ∧ -a ≤ -l₂) :=
      fun h ↦ hbet ⟨neg_le_neg_iff.mp h.2, neg_le_neg_iff.mp h.1⟩
    have hlt' : -a < -l₁ := neg_lt_neg hgt
    simp only [hnbet', hlt', ↓reduceIte] at hpos
    have ha1 : 0 < a - l₁ := sub_pos.mpr hgt
    have ha2 : 0 < a - l₂ := sub_pos.mpr (h12.trans hgt)
    have hratio_pos : 0 < (a - l₁) / (a - l₂) := div_pos ha1 ha2
    have hpow : 2 * (-l₁ - -a) * ((-l₂ - -a) / (-l₁ - -a)) ^ (-(-l₁) / (-l₂ - -l₁)) =
        2 * (a - l₂) * ((a - l₁) / (a - l₂)) ^ (-l₂ / (l₁ - l₂)) := by
      have harg : (-l₂ - -a) / (-l₁ - -a) = (a - l₂) / (a - l₁) := by ring
      have hexp : -(-l₁) / (-l₂ - -l₁) = 1 + l₂ / (l₁ - l₂) := by
        field_simp [hsub, hsub']; ring
      rw [harg, hexp, Real.rpow_add (div_pos ha2 ha1), Real.rpow_one,
        ← inv_div (a - l₁) (a - l₂), Real.inv_rpow hratio_pos.le,
        ← Real.rpow_neg hratio_pos.le, ← neg_div]
      field_simp [ha1.ne', ha2.ne']
      ring
    convert hpos using 2
    · rw [abs_of_neg h1, abs_of_neg (h12.trans h1), abs_neg]
      ring
    · rw [abs_neg, hpow]
      ring

end Papers.arxiv_2203_13065

end
