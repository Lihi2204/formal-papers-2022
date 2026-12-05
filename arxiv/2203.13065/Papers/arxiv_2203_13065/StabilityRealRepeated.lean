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

public import «Papers».arxiv_2203_13065.StabilityRealDistinct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hyers-Ulam Stability Constants for Repeated Nonzero Real Eigenvalues

Proofs of the six explicit Hyers-Ulam stability constant formulas in Theorem 3.1 of
`arXiv:2203.13065` for a repeated positive eigenvalue ($\lambda > 0$) and a repeated negative
eigenvalue ($\lambda < 0$).

## Main declarations

- `Papers.«arxiv-2203.13065».isHUSWithConstant_repeated_pos`: unified piecewise Theorem 3.1 for
  a repeated eigenvalue $\lambda > 0$.
- `Papers.«arxiv-2203.13065».isHUSWithConstant_repeated_neg`: unified piecewise Theorem 3.1 for
  a repeated eigenvalue $\lambda < 0$.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): Theorem `\ref{thm-cases}` (cases
  with a repeated positive or repeated negative eigenvalue).
-/

public section

namespace Papers.arxiv_2203_13065

open MeasureTheory Filter Set

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Exponential decay bound $\|e^{-sA}\|_\infty \le C e^{-(\lambda/2) s}$ for $s \ge 0$
when $A$ has a repeated eigenvalue $\lambda > 0$. -/
private lemma exp_neg_smul_bound_repeated_pos {η b c lam : ℝ}
    (hlam : 0 < lam) (hbc : b * c + η ^ 2 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp ((-s) • !![lam - η, b; c, lam + η])‖ ≤
        C * Real.exp (-(lam / 2) * s) := by
  let M : ℝ := max (|η| + |b|) (|c| + |η|)
  let C : ℝ := 1 + M * (2 / lam) + 1
  refine ⟨C, by positivity, fun s hs ↦ ?_⟩
  rw [exp_smul_repeated_real hbc (-s), linfty_norm_mat2_eq]
  have he : Real.exp (lam * -s) =
      Real.exp (-(lam / 2) * s) * Real.exp (-((lam / 2) * s)) := by
    rw [← Real.exp_add]; ring_nf
  have hlin : s * Real.exp (-((lam / 2) * s)) ≤ 2 / lam := by
    have h1 : (lam / 2) * s + 1 ≤ Real.exp ((lam / 2) * s) := Real.add_one_le_exp _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hlam]
    nlinarith
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos (lam * -s))]
  rw [← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
  have hr1 : |1 - η * -s| + |b * -s| ≤ 1 + M * s := by
    have h1 : |1 - η * -s| ≤ 1 + |η| * s := by
      calc
        |1 - η * -s| = |1 + η * s| := by ring_nf
        _ ≤ |1| + |η * s| := abs_add_le _ _
        _ = 1 + |η| * s := by rw [abs_one, abs_mul, abs_of_nonneg hs]
    have h2 : |b * -s| = |b| * s := by rw [abs_mul, abs_neg, abs_of_nonneg hs]
    have hM : |η| + |b| ≤ M := le_max_left _ _
    nlinarith
  have hr2 : |c * -s| + |1 + η * -s| ≤ 1 + M * s := by
    have h1 : |1 + η * -s| ≤ 1 + |η| * s := by
      calc
        |1 + η * -s| ≤ |1| + |η * -s| := abs_add_le _ _
        _ = 1 + |η| * s := by rw [abs_one, abs_mul, abs_neg, abs_of_nonneg hs]
    have h2 : |c * -s| = |c| * s := by rw [abs_mul, abs_neg, abs_of_nonneg hs]
    have hM : |c| + |η| ≤ M := le_max_right _ _
    nlinarith
  have hmax : max (|1 - η * -s| + |b * -s|) (|c * -s| + |1 + η * -s|) ≤ 1 + M * s :=
    max_le hr1 hr2
  calc
    Real.exp (lam * -s) * max (|1 - η * -s| + |b| * |(-s)|) (|c| * |(-s)| + |1 + η * -s|)
      = Real.exp (lam * -s) * max (|1 - η * -s| + |b * -s|) (|c * -s| + |1 + η * -s|) := by
        rw [abs_mul b (-s), abs_mul c (-s)]
    _ ≤ Real.exp (lam * -s) * (1 + M * s) :=
        mul_le_mul_of_nonneg_left hmax (Real.exp_nonneg _)
    _ = Real.exp (-(lam / 2) * s) *
          (Real.exp (-((lam / 2) * s)) + M * (s * Real.exp (-((lam / 2) * s)))) := by
        rw [he]; ring
    _ ≤ Real.exp (-(lam / 2) * s) * (1 + M * (2 / lam)) := by
        have he1 : Real.exp (-((lam / 2) * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left (|η| + |b|) (|c| + |η|))
        gcongr
    _ ≤ C * Real.exp (-(lam / 2) * s) := by
        dsimp [C]; nlinarith [Real.exp_pos (-(lam / 2) * s)]

/-- Theorem 3.1 (repeated positive eigenvalue $\lambda > 0$, unified piecewise formula). -/
theorem isHUSWithConstant_repeated_pos {η b c lam : ℝ}
    (hlam : 0 < lam) (hbc : b * c + η ^ 2 = 0) :
    IsHUSWithConstant !![lam - η, b; c, lam + η]
      (if η = 0 then ‖(!![lam - η, b; c, lam + η])⁻¹‖
       else if 0 < η then
         max ((lam + η + |b|) / lam ^ 2)
           ((lam + |c| + η * (-1 + 2 * Real.exp (-lam / η))) / lam ^ 2)
       else
         max ((lam + |η| + |c|) / lam ^ 2)
           ((lam + |b| + |η| * (-1 + 2 * Real.exp (-lam / |η|))) / lam ^ 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![lam - η, b; c, lam + η]
  have hdet : A.det = lam ^ 2 := by
    simp only [A, Matrix.det_fin_two_of]; linear_combination -hbc
  obtain ⟨C, hC, hdecay⟩ := exp_neg_smul_bound_repeated_pos hlam hbc
  split_ifs with hη0 hηpos
  · have hinv : ‖A⁻¹‖ = max ((lam + |b|) / lam ^ 2) ((lam + |c|) / lam ^ 2) := by
      rw [linfty_norm_inv_mat2_eq A, hdet]
      dsimp [A]
      rw [hη0]
      simp only [sub_zero, add_zero, abs_of_pos hlam, abs_of_pos (sq_pos_of_pos hlam),
        max_div_div_right (sq_nonneg lam)]
      congr 2; ring
    rw [hinv]
    refine isHUSWithConstant_of_Ioi_bound hC (half_pos hlam) hdecay fun t q hq ↦ ⟨?_, ?_⟩
    · let g₀ : ℝ → ℝ := fun s ↦
        Real.exp (lam * (t - s)) + |b| * ((s - t) * Real.exp (lam * (t - s)))
      refine ⟨g₀, (integrableOn_exp_sub_Ioi hlam t).add
          ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _), ?_, fun s hs ↦ ?_⟩
      · simp only [g₀]
        rw [integral_add (integrableOn_exp_sub_Ioi hlam t)
            ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _),
          integral_const_mul, integral_exp_sub_Ioi hlam t, integral_sub_mul_exp_sub_Ioi hlam t]
        field_simp [hlam.ne']
      · refine (abs_exp_mulVec_le_kernel (A := A) hq t s 0).trans ?_
        rw [exp_smul_repeated_real hbc (t - s), hη0]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos (lam * (t - s))),
          zero_mul, sub_zero, abs_one, abs_of_nonpos (sub_nonpos.mpr hs.le)]
        dsimp [g₀]; linarith
    · let g₁ : ℝ → ℝ := fun s ↦
        |c| * ((s - t) * Real.exp (lam * (t - s))) + Real.exp (lam * (t - s))
      refine ⟨g₁, ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _).add
          (integrableOn_exp_sub_Ioi hlam t), ?_, fun s hs ↦ ?_⟩
      · simp only [g₁]
        rw [integral_add ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _)
            (integrableOn_exp_sub_Ioi hlam t),
          integral_const_mul, integral_sub_mul_exp_sub_Ioi hlam t, integral_exp_sub_Ioi hlam t]
        field_simp [hlam.ne']; ring
      · refine (abs_exp_mulVec_le_kernel (A := A) hq t s 1).trans ?_
        rw [exp_smul_repeated_real hbc (t - s), hη0]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos (lam * (t - s))),
          zero_mul, add_zero, abs_one, abs_of_nonpos (sub_nonpos.mpr hs.le)]
        dsimp [g₁]; linarith
  · refine isHUSWithConstant_of_Ioi_bound hC (half_pos hlam) hdecay fun t q hq ↦ ⟨?_, ?_⟩
    · let g₀ : ℝ → ℝ := fun s ↦
        Real.exp (lam * (t - s)) + (η + |b|) * ((s - t) * Real.exp (lam * (t - s)))
      refine ⟨g₀, (integrableOn_exp_sub_Ioi hlam t).add
          ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _), ?_, fun s hs ↦ ?_⟩
      · simp only [g₀]
        rw [integral_add (integrableOn_exp_sub_Ioi hlam t)
            ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _),
          integral_const_mul, integral_exp_sub_Ioi hlam t, integral_sub_mul_exp_sub_Ioi hlam t]
        field_simp [hlam.ne']; ring
      · have hst : 0 < s - t := sub_pos.mpr hs
        refine (abs_exp_mulVec_le_kernel (A := A) hq t s 0).trans ?_
        rw [exp_smul_repeated_real hbc (t - s)]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos (lam * (t - s)))]
        have hpos1 : 0 ≤ 1 - η * (t - s) := by nlinarith
        rw [abs_of_nonneg hpos1, abs_of_nonpos (sub_nonpos.mpr hs.le)]
        dsimp [g₀]; linarith
    · let h : ℝ → ℝ := fun s ↦ (1 - η * (s - t)) * Real.exp (lam * (t - s))
      let g₁ : ℝ → ℝ := fun s ↦ |c| * ((s - t) * Real.exp (lam * (t - s))) + |h s|
      have hint_h : IntegrableOn h (Ioi t) := by
        have heq : h = fun s : ℝ ↦
            Real.exp (lam * (t - s)) - η * ((s - t) * Real.exp (lam * (t - s))) := by
          funext s; dsimp [h]; ring
        rw [heq]
        exact (integrableOn_exp_sub_Ioi hlam t).sub
          ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _)
      have hint_abs_h : IntegrableOn (fun s ↦ |h s|) (Ioi t) := hint_h.norm
      refine ⟨g₁, ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _).add hint_abs_h,
        ?_, fun s hs ↦ ?_⟩
      · let t₀ : ℝ := t + 1 / η
        have ht₀ : t < t₀ := by have := one_div_pos.mpr hηpos; linarith
        have habs_int : (∫ s in Ioi t, |h s|) = (∫ s in Ioc t t₀, h s) - (∫ s in Ioi t₀, h s) := by
          refine integral_abs_Ioi_split ht₀ hint_h (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · dsimp [h]
            have : η * (s - t) ≤ 1 := by
              have := (lt_div_iff₀ hηpos).mp (sub_lt_iff_lt_add'.mpr hs.2); linarith
            exact mul_nonneg (sub_nonneg.mpr this) (Real.exp_nonneg _)
          · dsimp [h]
            have : 1 ≤ η * (s - t) := by
              have := (div_lt_iff₀ hηpos).mp (lt_sub_iff_add_lt'.mpr hs); linarith
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr this) (Real.exp_nonneg _)
        let F : ℝ → ℝ := fun s ↦
          ((η * (s - t) - 1) / lam + η / lam ^ 2) * Real.exp (lam * (t - s))
        have hF_deriv : ∀ s : ℝ, HasDerivAt F (h s) s := by
          intro s
          have h1 : HasDerivAt (fun u : ℝ ↦ η * (u - t) - 1) η s := by
            convert (((hasDerivAt_id s).sub_const t).const_mul η).sub_const 1 using 1
            · ext x; simp
            · ring
          have hd1 : HasDerivAt (fun u : ℝ ↦ (η * (u - t) - 1) / lam + η / lam ^ 2) (η / lam) s :=
            (h1.div_const lam).add_const (η / lam ^ 2)
          have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * (t - u)))
              ((-lam) * Real.exp (lam * (t - s))) s := by
            convert (Real.hasDerivAt_exp (lam * (t - s))).comp s
              (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul lam) using 1
            · rfl
            · ring
          convert hd1.mul hd2 using 1
          dsimp [h]; field_simp [hlam.ne']; ring
        have hIoc : (∫ s in Ioc t t₀, h s) = F t₀ - F t := by
          rw [← intervalIntegral.integral_of_le ht₀.le]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.le).mpr
              (hint_h.mono_set Ioc_subset_Ioi_self))
        have hIoi_t₀ : (∫ s in Ioi t₀, h s) = -(η / lam ^ 2) * Real.exp (-lam / η) := by
          have heq : h = fun s : ℝ ↦
              Real.exp (-lam / η) * (-η * ((s - t₀) * Real.exp (lam * (t₀ - s)))) := by
            funext s
            dsimp [h, t₀]
            have hexp : Real.exp (lam * (t - s)) =
                Real.exp (-lam / η) * Real.exp (lam * (t + 1 / η - s)) := by
              rw [← Real.exp_add]; congr 1; field_simp [hηpos.ne']; ring
            rw [hexp]
            field_simp [hηpos.ne']
            ring
          rw [heq, integral_const_mul, integral_const_mul, integral_sub_mul_exp_sub_Ioi hlam t₀]
          ring
        have hFt₀ : F t₀ = (η / lam ^ 2) * Real.exp (-lam / η) := by
          dsimp [F, t₀]
          have hexp : lam * (t - (t + 1 / η)) = -lam / η := by field_simp [hηpos.ne']; ring
          rw [hexp]
          field_simp [hηpos.ne', hlam.ne']
          ring
        have hFt : F t = -1 / lam + η / lam ^ 2 := by
          dsimp [F]; simp [sub_self, Real.exp_zero]
        dsimp [g₁]
        rw [integral_add ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _) hint_abs_h,
          integral_const_mul, integral_sub_mul_exp_sub_Ioi hlam t, habs_int,
          hIoc, hFt₀, hFt, hIoi_t₀]
        field_simp [hlam.ne']; ring
      · refine (abs_exp_mulVec_le_kernel (A := A) hq t s 1).trans ?_
        rw [exp_smul_repeated_real hbc (t - s)]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, abs_mul,
          abs_of_pos (Real.exp_pos (lam * (t - s)))]
        rw [abs_of_nonpos (sub_nonpos.mpr hs.le)]
        dsimp [g₁, h]
        have heq : |1 + η * (t - s)| * Real.exp (lam * (t - s)) =
            |(1 - η * (s - t)) * Real.exp (lam * (t - s))| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos (lam * (t - s)))]
          congr 2; ring
        linarith
  · have hηneg : η < 0 := lt_of_le_of_ne (le_of_not_gt hηpos) hη0
    rw [max_comm]
    refine isHUSWithConstant_of_Ioi_bound hC (half_pos hlam) hdecay fun t q hq ↦ ⟨?_, ?_⟩
    · let h : ℝ → ℝ := fun s ↦ (1 - |η| * (s - t)) * Real.exp (lam * (t - s))
      let g₀ : ℝ → ℝ := fun s ↦ |h s| + |b| * ((s - t) * Real.exp (lam * (t - s)))
      have hint_h : IntegrableOn h (Ioi t) := by
        have heq : h = fun s : ℝ ↦
            Real.exp (lam * (t - s)) - |η| * ((s - t) * Real.exp (lam * (t - s))) := by
          funext s; dsimp [h]; ring
        rw [heq]
        exact (integrableOn_exp_sub_Ioi hlam t).sub
          ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _)
      have hint_abs_h : IntegrableOn (fun s ↦ |h s|) (Ioi t) := hint_h.norm
      refine ⟨g₀, hint_abs_h.add ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _),
        ?_, fun s hs ↦ ?_⟩
      · have habs_pos : 0 < |η| := abs_pos.mpr hη0
        let t₀ : ℝ := t + 1 / |η|
        have ht₀ : t < t₀ := by have := one_div_pos.mpr habs_pos; linarith
        have habs_int : (∫ s in Ioi t, |h s|) = (∫ s in Ioc t t₀, h s) - (∫ s in Ioi t₀, h s) := by
          refine integral_abs_Ioi_split ht₀ hint_h (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · dsimp [h]
            have : |η| * (s - t) ≤ 1 := by
              have := (lt_div_iff₀ habs_pos).mp (sub_lt_iff_lt_add'.mpr hs.2); linarith
            exact mul_nonneg (sub_nonneg.mpr this) (Real.exp_nonneg _)
          · dsimp [h]
            have : 1 ≤ |η| * (s - t) := by
              have := (div_lt_iff₀ habs_pos).mp (lt_sub_iff_add_lt'.mpr hs); linarith
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr this) (Real.exp_nonneg _)
        let F : ℝ → ℝ := fun s ↦
          ((|η| * (s - t) - 1) / lam + |η| / lam ^ 2) * Real.exp (lam * (t - s))
        have hF_deriv : ∀ s : ℝ, HasDerivAt F (h s) s := by
          intro s
          have h1 : HasDerivAt (fun u : ℝ ↦ |η| * (u - t) - 1) |η| s := by
            convert (((hasDerivAt_id s).sub_const t).const_mul |η|).sub_const 1 using 1
            · ext x; simp
            · ring
          have hd1 : HasDerivAt (fun u : ℝ ↦ (|η| * (u - t) - 1) / lam + |η| / lam ^ 2)
              (|η| / lam) s :=
            (h1.div_const lam).add_const (|η| / lam ^ 2)
          have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * (t - u)))
              ((-lam) * Real.exp (lam * (t - s))) s := by
            convert (Real.hasDerivAt_exp (lam * (t - s))).comp s
              (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul lam) using 1
            · rfl
            · ring
          convert hd1.mul hd2 using 1
          dsimp [h]; field_simp [hlam.ne']; ring
        have hIoc : (∫ s in Ioc t t₀, h s) = F t₀ - F t := by
          rw [← intervalIntegral.integral_of_le ht₀.le]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.le).mpr
              (hint_h.mono_set Ioc_subset_Ioi_self))
        have hIoi_t₀ : (∫ s in Ioi t₀, h s) = -(|η| / lam ^ 2) * Real.exp (-lam / |η|) := by
          have heq : h = fun s : ℝ ↦
              Real.exp (-lam / |η|) * (-|η| * ((s - t₀) * Real.exp (lam * (t₀ - s)))) := by
            funext s
            dsimp [h, t₀]
            have hexp : Real.exp (lam * (t - s)) =
                Real.exp (-lam / |η|) * Real.exp (lam * (t + 1 / |η| - s)) := by
              rw [← Real.exp_add]; congr 1; field_simp [habs_pos.ne']; ring
            rw [hexp]
            field_simp [habs_pos.ne']
            ring
          rw [heq, integral_const_mul, integral_const_mul, integral_sub_mul_exp_sub_Ioi hlam t₀]
          ring
        have hFt₀ : F t₀ = (|η| / lam ^ 2) * Real.exp (-lam / |η|) := by
          dsimp [F, t₀]
          have hexp : lam * (t - (t + 1 / |η|)) = -lam / |η| := by field_simp [habs_pos.ne']; ring
          rw [hexp]
          field_simp [habs_pos.ne', hlam.ne']
          ring
        have hFt : F t = -1 / lam + |η| / lam ^ 2 := by
          dsimp [F]; simp [sub_self, Real.exp_zero]
        dsimp [g₀]
        rw [integral_add hint_abs_h ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _),
          integral_const_mul, integral_sub_mul_exp_sub_Ioi hlam t, habs_int,
          hIoc, hFt₀, hFt, hIoi_t₀]
        field_simp [hlam.ne']; ring
      · refine (abs_exp_mulVec_le_kernel (A := A) hq t s 0).trans ?_
        rw [exp_smul_repeated_real hbc (t - s)]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, abs_mul,
          abs_of_pos (Real.exp_pos (lam * (t - s)))]
        rw [abs_of_nonpos (sub_nonpos.mpr hs.le)]
        dsimp [g₀, h]
        rw [abs_of_neg hηneg]
        have heq : |1 - η * (t - s)| * Real.exp (lam * (t - s)) =
            |(1 - -η * (s - t)) * Real.exp (lam * (t - s))| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos (lam * (t - s)))]
          congr 2; ring
        linarith
    · let g₁ : ℝ → ℝ := fun s ↦
        (|c| + |η|) * ((s - t) * Real.exp (lam * (t - s))) + Real.exp (lam * (t - s))
      refine ⟨g₁, ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _).add
          (integrableOn_exp_sub_Ioi hlam t), ?_, fun s hs ↦ ?_⟩
      · simp only [g₁]
        rw [integral_add ((integrableOn_sub_mul_exp_sub_Ioi hlam t).const_mul _)
            (integrableOn_exp_sub_Ioi hlam t),
          integral_const_mul, integral_sub_mul_exp_sub_Ioi hlam t, integral_exp_sub_Ioi hlam t]
        field_simp [hlam.ne']; ring
      · have hst : 0 < s - t := sub_pos.mpr hs
        refine (abs_exp_mulVec_le_kernel (A := A) hq t s 1).trans ?_
        rw [exp_smul_repeated_real hbc (t - s)]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos (lam * (t - s)))]
        have hpos2 : 0 ≤ 1 + η * (t - s) := by nlinarith
        rw [abs_of_nonneg hpos2, abs_of_nonpos (sub_nonpos.mpr hs.le)]
        dsimp [g₁]
        rw [abs_of_neg hηneg]
        linarith

private lemma neg_mat_repeated_eq (η b c lam : ℝ) :
    -(!![lam - η, b; c, lam + η] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(-lam) - (-η), -b; -c, (-lam) + (-η)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Theorem 3.1 (repeated negative eigenvalue $\lambda < 0$, unified piecewise formula,
deduced via time-reversal symmetry $A \mapsto -A$). -/
theorem isHUSWithConstant_repeated_neg {η b c lam : ℝ}
    (hlam : lam < 0) (hbc : b * c + η ^ 2 = 0) :
    IsHUSWithConstant !![lam - η, b; c, lam + η]
      (if η = 0 then ‖(!![lam - η, b; c, lam + η])⁻¹‖
       else if 0 < η then
         max ((|lam| + η + |c|) / lam ^ 2)
           ((|lam| + |b| + η * (-1 + 2 * Real.exp (lam / η))) / lam ^ 2)
       else
         max ((|lam| + |η| + |b|) / lam ^ 2)
           ((|lam| + |c| + |η| * (-1 + 2 * Real.exp (-lam / η))) / lam ^ 2)) := by
  have hbc' : (-b) * (-c) + (-η) ^ 2 = 0 := by linear_combination hbc
  have hpos := isHUSWithConstant_repeated_pos (neg_pos.mpr hlam) hbc'
  rw [← isHUSWithConstant_neg_iff, neg_mat_repeated_eq]
  by_cases hη0 : η = 0
  · simp only [hη0, neg_zero, ↓reduceIte] at hpos ⊢
    have hinv_neg : ‖(!![-lam - 0, -b; -c, -lam + 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ =
        ‖(!![lam - 0, b; c, lam + 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ := by
      rw [linfty_norm_inv_mat2_eq, linfty_norm_inv_mat2_eq]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.det_fin_two_of, sub_zero, add_zero, abs_neg]
      congr 2; ring
    rw [hinv_neg] at hpos
    exact hpos
  · have hnegη0 : -η ≠ 0 := neg_ne_zero.mpr hη0
    by_cases hηpos : 0 < η
    · have hnegη_not_pos : ¬ 0 < -η := not_lt.mpr (neg_nonpos.mpr hηpos.le)
      have hnegη_neg : -η < 0 := neg_lt_zero.mpr hηpos
      simp only [hη0, hnegη0, hηpos, hnegη_not_pos, ↓reduceIte] at hpos ⊢
      convert hpos using 2
      · rw [abs_of_neg hlam, abs_of_neg hnegη_neg, neg_neg, abs_neg]; field_simp [hlam.ne']
      · rw [abs_of_neg hlam, abs_of_neg hnegη_neg, neg_neg, abs_neg]
        have hexp : -(-lam) / η = lam / η := by ring
        rw [hexp]; field_simp [hlam.ne', hηpos.ne']
    · have hηneg : η < 0 := lt_of_le_of_ne (le_of_not_gt hηpos) hη0
      have hnegη_pos : 0 < -η := neg_pos.mpr hηneg
      simp only [hη0, hnegη0, hηpos, hnegη_pos, ↓reduceIte] at hpos ⊢
      convert hpos using 2
      · rw [abs_of_neg hlam, abs_of_neg hηneg, abs_neg]; field_simp [hlam.ne']
      · rw [abs_of_neg hlam, abs_of_neg hηneg, abs_neg]
        have hexp : -(-lam) / -η = -lam / η := by ring
        rw [hexp]; field_simp [hlam.ne']

end Papers.arxiv_2203_13065

end
