module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.BilayerStrongEL

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nontrivial C^2 Periodic Minimizer Witness and Strong Euler--Lagrange Sign Counterexample

Explicit Bogomol'nyi-type nontrivial $C^\infty$ moiré-periodic global (hence local) minimizer
of `bilayerTotalEnergy` for Section 2.5 (`Revision.tex:304--310`) of Cazeaux, Clark, Engelke,
Kim, and Luskin, "Relaxation and domain wall structure of bilayer moiré systems"
(`arXiv:2211.12274v2`), under standard Lean axioms.

## Main declarations

* `strong_euler_lagrange_nontrivial_witness`: joint non-vacuity witness satisfying all hypotheses
  of `strong_euler_lagrange_bilayerTotalEnergy` and `eq_neg_of_strong_euler_lagrange` with
  $\mathbf{u}_1 \neq 0$, $\mathbf{u}_2 \neq 0$, nonzero interlayer force, and nonzero Cauchy
  stress divergence.
* `strong_euler_lagrange_printed_sign_counterexample`: explicit $C^2$ periodic local minimizer
  refuting the printed right-hand-side forcing signs of `Revision.tex:306--310`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open MeasureTheory

/-! ### 1. Lattice Matrices and Scalar Bogomol'nyi Functions -/

private def witnessA₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
private def witnessA₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
private theorem witnessA₁_det_ne_zero : witnessA₁.det ≠ 0 := by simp [witnessA₁]
private theorem witnessA₂_det_ne_zero : witnessA₂.det ≠ 0 := by simp [witnessA₂]

private theorem witnessA₁_inv : witnessA₁⁻¹ = (2 : ℝ) • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [witnessA₁, Algebra.smul_mul_assoc, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
private theorem witnessA₁_inv_sub_A₂_inv : witnessA₁⁻¹ - witnessA₂⁻¹ = 1 := by
  rw [witnessA₁_inv, witnessA₂, inv_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
private theorem witness_moireMatrix : moireMatrix witnessA₁ witnessA₂ = 1 := by
  rw [moireMatrix_def, witnessA₁_inv_sub_A₂_inv, inv_one]
private theorem witness_disregistryLin12 (x : Fin 2 → ℝ) :
    disregistryLin12 witnessA₁ witnessA₂ x = -x := by
  rw [disregistryLin12_apply, witnessA₂, Matrix.one_mul, witnessA₁_inv]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private def witnessF (s : ℝ) : ℝ := (5 - 4 * Real.cos (2 * Real.pi * s)) / 3
private def witnessG (s : ℝ) : ℝ := (5 * s - (2 / Real.pi) * Real.sin (2 * Real.pi * s)) / 3
private def witnessg (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    Real.arctan (Real.sin (2 * Real.pi * t) / (2 + Real.cos (2 * Real.pi * t)))
private def witnessw₀ (t : ℝ) : ℝ := t - 2 * witnessg t

private theorem witnessF_periodic (s : ℝ) : witnessF (s + 1) = witnessF s := by
  simp only [witnessF]
  rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.cos_add_two_pi]
private theorem witnessF_neg (s : ℝ) : witnessF (-s) = witnessF s := by
  simp only [witnessF, mul_neg, Real.cos_neg]
private theorem witnessG_add_one (s : ℝ) : witnessG (s + 1) - witnessG s = 5 / 3 := by
  simp only [witnessG]
  rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.sin_add_two_pi]; ring
private theorem hasDerivAt_two_pi_mul (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)

private theorem hasDerivAt_witnessF (s : ℝ) :
    HasDerivAt witnessF (8 * Real.pi / 3 * Real.sin (2 * Real.pi * s)) s :=
  (((hasDerivAt_const s 5).sub (((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
    (hasDerivAt_two_pi_mul s)).const_mul 4)).div_const 3).congr_deriv (by ring)

private theorem hasDerivAt_witnessG (s : ℝ) : HasDerivAt witnessG (witnessF s) s :=
  ((((hasDerivAt_id s).const_mul 5).sub (((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s
    (hasDerivAt_two_pi_mul s)).const_mul (2 / Real.pi))).div_const 3).congr_deriv
      (by rw [witnessF]; field_simp [Real.pi_ne_zero]; ring)

private theorem contDiff_witnessF : ContDiff ℝ 2 witnessF :=
  (((contDiff_const.sub (contDiff_const.mul (contDiff_const.mul contDiff_id).cos)).div_const 3 :
    ContDiff ℝ ⊤ witnessF)).of_le (by norm_num)
private theorem two_add_cos_pos (t : ℝ) : 0 < 2 + Real.cos (2 * Real.pi * t) := by
  linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
private theorem five_add_four_cos_pos (t : ℝ) : 0 < 5 + 4 * Real.cos (2 * Real.pi * t) := by
  linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
private theorem contDiff_witnessg : ContDiff ℝ 2 witnessg :=
  (contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_const.mul contDiff_id).sin.div
    (contDiff_const.add (contDiff_const.mul contDiff_id).cos) fun t ↦
      (two_add_cos_pos t).ne')) : ContDiff ℝ ⊤ witnessg).of_le (by norm_num)
private theorem witnessg_periodic (t : ℝ) : witnessg (t + 1) = witnessg t := by
  simp only [witnessg]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem hasDerivAt_witnessg (t : ℝ) :
    HasDerivAt witnessg
      ((1 + 2 * Real.cos (2 * Real.pi * t)) / (5 + 4 * Real.cos (2 * Real.pi * t))) t := by
  let c := Real.cos (2 * Real.pi * t); let s := Real.sin (2 * Real.pi * t)
  have hs := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t (hasDerivAt_two_pi_mul t)
  have hc := ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t (hasDerivAt_two_pi_mul t)).const_add 2
  refine (((Real.hasDerivAt_arctan (s / (2 + c))).comp t
    (hs.div hc (two_add_cos_pos t).ne')).const_mul (1 / (2 * Real.pi))).congr_deriv ?_
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hden : (1 + (s / (2 + c)) ^ 2) * (2 + c) ^ 2 = 5 + 4 * c := by
    rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (two_add_cos_pos t).ne')]
    linear_combination hsc
  change (1 / (2 * Real.pi)) * ((1 / (1 + (s / (2 + c)) ^ 2)) *
    ((c * (2 * Real.pi) * (2 + c) - s * (-s * (2 * Real.pi))) / (2 + c) ^ 2)) =
    (1 + 2 * c) / (5 + 4 * c)
  rw [show c * (2 * Real.pi) * (2 + c) - s * (-s * (2 * Real.pi)) = 2 * Real.pi * (1 + 2 * c) by
    linear_combination 2 * Real.pi * hsc, div_mul_div_comm, one_mul, hden]
  field_simp [Real.pi_ne_zero, (five_add_four_cos_pos t).ne']

private theorem hasDerivAt_witnessw₀ (t : ℝ) :
    HasDerivAt witnessw₀ (3 / (5 + 4 * Real.cos (2 * Real.pi * t))) t := by
  let c := Real.cos (2 * Real.pi * t)
  refine ((hasDerivAt_id t).sub ((hasDerivAt_witnessg t).const_mul 2)).congr_deriv ?_
  change (1 : ℝ) - 2 * ((1 + 2 * c) / (5 + 4 * c)) = 3 / (5 + 4 * c)
  rw [mul_div_assoc', one_sub_div (five_add_four_cos_pos t).ne']; congr 1; ring

private theorem cos_two_pi_mul_witnessw₀ (t : ℝ) :
    Real.cos (2 * Real.pi * witnessw₀ t) =
      (4 + 5 * Real.cos (2 * Real.pi * t)) / (5 + 4 * Real.cos (2 * Real.pi * t)) := by
  let α := 2 * Real.pi * t; let c := Real.cos α; let s := Real.sin α; let u := s / (2 + c)
  rw [show 2 * Real.pi * witnessw₀ t = α - 2 * Real.arctan u by
    simp only [witnessw₀, witnessg, α, u, s, c]; field_simp [Real.pi_ne_zero],
    Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
  have hsq : (Real.sqrt (1 + u ^ 2)) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have h2c : 2 + c ≠ 0 := two_add_cos_pos t |>.ne'
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hden : (1 + u ^ 2) * (2 + c) ^ 2 = 5 + 4 * c := by
    simp only [u]; rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2c)]
    linear_combination hsc
  change c * (2 * (Real.cos (Real.arctan u)) ^ 2 - 1) +
    s * (2 * Real.sin (Real.arctan u) * Real.cos (Real.arctan u)) = (4 + 5 * c) / (5 + 4 * c)
  rw [Real.cos_arctan u, Real.sin_arctan u, div_pow, one_pow, hsq, mul_assoc 2,
    div_mul_div_comm, mul_one, ← sq, hsq]
  rw [show c * (2 * (1 / (1 + u ^ 2)) - 1) + s * (2 * (u / (1 + u ^ 2))) =
      ((c * (1 - u ^ 2) + 2 * s * u) * (2 + c) ^ 2) / ((1 + u ^ 2) * (2 + c) ^ 2) by
    field_simp [(by positivity : 1 + u ^ 2 ≠ 0), h2c]; ring, hden]
  congr 1; simp only [u]
  have ht1 : (c * (1 - (s / (2 + c)) ^ 2)) * (2 + c) ^ 2 = c * ((2 + c) ^ 2 - s ^ 2) := by
    rw [mul_assoc, sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2c)]
  have ht2 : (2 * s * (s / (2 + c))) * (2 + c) ^ 2 = 2 * s ^ 2 * (2 + c) := by
    rw [sq (2 + c), ← mul_assoc, mul_assoc (2 * s), div_mul_cancel₀ _ h2c]; ring
  rw [add_mul, ht1, ht2]; linear_combination (4 + c) * hsc

private theorem witnessF_witnessw₀ (t : ℝ) :
    witnessF (witnessw₀ t) = 3 / (5 + 4 * Real.cos (2 * Real.pi * t)) := by
  rw [witnessF, cos_two_pi_mul_witnessw₀]; field_simp [(five_add_four_cos_pos t).ne']; ring

/-! ### 2. Potential and Displacement Witnesses -/

private abbrev proj₂ (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private def witnessΦ₁ (y : Fin 2 → ℝ) : ℝ := (witnessF (y 0)) ^ 2
private def witnessΦ₂ (_ : Fin 2 → ℝ) : ℝ := 0
private def witnessu₁ (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![witnessg (x 0), 0]
private def witnessu₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := -witnessu₁

private theorem contDiff_witnessΦ₁ : ContDiff ℝ 1 witnessΦ₁ :=
  ((contDiff_witnessF.comp (proj₂ 0).contDiff).pow 2).of_le (by norm_num)

private theorem contDiff_witnessu₁ : ContDiff ℝ 2 witnessu₁ :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiff_witnessg.comp (proj₂ 0).contDiff; exact contDiff_const]
private theorem isLatticePeriodic_witnessΦ₁ : IsLatticePeriodic witnessA₂ witnessΦ₁ := by
  rw [isLatticePeriodic_iff_int]; intro y n
  simp only [witnessΦ₁, witnessA₂, Matrix.one_mulVec, Pi.add_apply]
  rw [← mul_one ((n 0 : ℤ) : ℝ), Function.Periodic.int_mul witnessF_periodic]
private theorem isLatticePeriodic_witnessu₁ :
    IsLatticePeriodic (moireMatrix witnessA₁ witnessA₂) witnessu₁ := by
  rw [witness_moireMatrix, isLatticePeriodic_iff_int]; intro x n; ext i; fin_cases i
  · simp only [witnessu₁, Matrix.one_mulVec, Pi.add_apply]
    rw [← mul_one ((n 0 : ℤ) : ℝ), Function.Periodic.int_mul witnessg_periodic]
  · simp [witnessu₁]
private theorem isLatticePeriodic_witnessu₂ :
    IsLatticePeriodic (moireMatrix witnessA₁ witnessA₂) witnessu₂ := fun x r hr ↦ by
  simp [witnessu₂, isLatticePeriodic_witnessu₁ x r hr]

private theorem witnessu₁_ne_zero : witnessu₁ ≠ 0 := by
  intro h; have hval := congrFun (congrFun h ![1 / 4, 0]) 0
  simp only [witnessu₁, witnessg, Matrix.cons_val_zero, Pi.zero_apply] at hval
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Real.cos_pi_div_two, add_zero] at hval
  linarith [mul_pos (div_pos one_pos (mul_pos two_pos Real.pi_pos))
    (Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))]

/-! ### 3. Global Energy Lower Bound and Exact Attainment -/

private theorem integrableOn_unitCell_of_continuous_witness {f : (Fin 2 → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn f (unitCell 1) :=
  (hf.continuousOn.integrableOn_compact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℝ)).continuous_of_finiteDimensional)).mono_set
    (fun _ ⟨s, hs, hx⟩ ↦ ⟨s, fun i _ ↦ ⟨(hs i).1, (hs i).2.le⟩, hx.symm⟩)

private theorem jacobianMatrix2D_continuous_of_contDiff1 {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hv : ContDiff ℝ 1 v) (i j : Fin 2) : Continuous fun x ↦ jacobianMatrix2D v x i j := by
  rw [show (fun x ↦ jacobianMatrix2D v x i j) =
    fun x ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1) from funext fun x ↦
      jacobianMatrix2D_apply v x i j]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp
    (((proj₂ i).contDiff.comp hv).continuous_fderiv one_ne_zero)

private theorem intralayerDensity_zero_one_ge_sq (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (jacobianMatrix2D v x 0 0) ^ 2 ≤ intralayerDensity 0 1 v x := by
  rw [intralayerDensity_def, zero_div, zero_mul, zero_add, one_mul, frobInner2D_explicit]
  rw [show linearStrain2D v x 0 0 = jacobianMatrix2D v x 0 0 by
    simp [linearStrain2D_def, symmStrainMat_apply]; ring]
  linarith [sq_nonneg (linearStrain2D v x 0 1), sq_nonneg (linearStrain2D v x 1 0),
    sq_nonneg (linearStrain2D v x 1 1)]

private theorem unitCell_one_eq_box :
    unitCell (1 : Matrix (Fin 2) (Fin 2) ℝ) = Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1 := by
  ext x; simp [unitCell_def, Matrix.one_mulVec]

private theorem hasDerivAt_vec_fst (t x₁ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (![r, x₁] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
  have h := ((hasDerivAt_id t).smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).add_const
    (![0, x₁] : Fin 2 → ℝ)
  simpa only [one_smul] using h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
    ext k; fin_cases k <;> simp)

private theorem integral_bogomolnyi_lower_term {v₁ v₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂)
    (hv₁_per : IsLatticePeriodic 1 v₁) (hv₂_per : IsLatticePeriodic 1 v₂) :
    (∫ x in unitCell 1,
      ((1 / 2 : ℝ) - (1 - (jacobianMatrix2D v₁ x 0 0 - jacobianMatrix2D v₂ x 0 0)) +
        witnessF (x 0 - (v₁ x 0 - v₂ x 0)) *
          (1 - (jacobianMatrix2D v₁ x 0 0 - jacobianMatrix2D v₂ x 0 0)))) = 7 / 6 := by
  let w : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 - (v₁ x 0 - v₂ x 0)
  let d : (Fin 2 → ℝ) → ℝ := fun x ↦ 1 - (jacobianMatrix2D v₁ x 0 0 - jacobianMatrix2D v₂ x 0 0)
  let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ 1 / 2 - d x + witnessF (w x) * d x
  have hd_cont : Continuous d := continuous_const.sub
    ((jacobianMatrix2D_continuous_of_contDiff1 hv₁ 0 0).sub
      (jacobianMatrix2D_continuous_of_contDiff1 hv₂ 0 0))
  have hw_cont : Continuous w := (continuous_apply 0).sub
    (((continuous_apply 0).comp hv₁.continuous).sub ((continuous_apply 0).comp hv₂.continuous))
  have hΦ_cont : Continuous Φ :=
    (continuous_const.sub hd_cont).add ((contDiff_witnessF.continuous.comp hw_cont).mul hd_cont)
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
  let boxProd : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) = boxProd := by
    ext p; simp [e, boxProd, Fin.forall_fin_two]
  have hΦ_prod_swap : IntegrableOn (fun p : ℝ × ℝ ↦ Φ (e p.swap)) boxProd :=
    ((hΦ_cont.comp (continuous_pi fun i ↦ by fin_cases i <;>
      [exact continuous_snd; exact continuous_fst])).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have h1d : ∀ x₁ : ℝ, (∫ t in (0 : ℝ)..1, Φ ![t, x₁]) = 7 / 6 := fun x₁ ↦ by
    let H : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t - w ![t, x₁] + witnessG (w ![t, x₁])
    have hv_deriv : ∀ (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)), ContDiff ℝ 1 v → ∀ t : ℝ,
        HasDerivAt (fun r ↦ v ![r, x₁] 0) (jacobianMatrix2D v ![t, x₁] 0 0) t := fun v hv t ↦ by
      have hcomp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ v y 0)
          (fderiv ℝ (fun y ↦ v y 0) ![t, x₁]) ![t, x₁] :=
        ((proj₂ 0).differentiableAt.comp ![t, x₁]
          ((hv.differentiable one_ne_zero) ![t, x₁])).hasFDerivAt
      rw [jacobianMatrix2D_apply]; exact hcomp.comp_hasDerivAt t (hasDerivAt_vec_fst t x₁)
    have hw_deriv : ∀ t : ℝ, HasDerivAt (fun r ↦ w ![r, x₁]) (d ![t, x₁]) t := fun t ↦
      (hasDerivAt_id t).sub ((hv_deriv v₁ hv₁ t).sub (hv_deriv v₂ hv₂ t))
    have hH_deriv : ∀ t : ℝ, HasDerivAt H (Φ ![t, x₁]) t := fun t ↦ by
      have ht : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
      exact (ht.sub (hw_deriv t)).add (by
        simpa [Function.comp_def] using (hasDerivAt_witnessG (w ![t, x₁])).comp t (hw_deriv t))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ ↦ hH_deriv t) ((hΦ_cont.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_id; exact continuous_const])).intervalIntegrable 0 1)
    have hshift : (![1, x₁] : Fin 2 → ℝ) = ![0, x₁] +
        (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun i ↦ ((![(1 : ℤ), 0] i : ℤ) : ℝ)) := by
      ext i; fin_cases i <;> simp [Matrix.one_mulVec]
    have hv_per : ∀ v : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        IsLatticePeriodic 1 v → v ![1, x₁] 0 = v ![0, x₁] 0 := fun v hv ↦ by
      rw [hshift]; exact congrFun ((isLatticePeriodic_iff_int 1 v).mp hv ![0, x₁] ![1, 0]) 0
    have hw_step : w ![1, x₁] = w ![0, x₁] + 1 := by
      simp only [w, Matrix.cons_val_zero, hv_per v₁ hv₁_per, hv_per v₂ hv₂_per]; ring
    rw [hftc]; dsimp only [H]; rw [hw_step]; linarith [witnessG_add_one (w ![0, x₁])]
  rw [unitCell_one_eq_box]
  change (∫ x in Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1, Φ x) = 7 / 6
  rw [← (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb e.measurableEmbedding Φ
    (Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1), hpre]
  dsimp only [boxProd] at hΦ_prod_swap ⊢; rw [Measure.volume_eq_prod ℝ ℝ] at hΦ_prod_swap ⊢
  rw [← MeasureTheory.setIntegral_prod_swap, MeasureTheory.setIntegral_prod _ hΦ_prod_swap]
  have hinner : ∀ x₁ : ℝ, (∫ t in Set.Ico (0 : ℝ) 1, Φ (e (x₁, t).swap)) = 7 / 6 := fun x₁ ↦ by
    rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      show (fun t : ℝ ↦ Φ (e (x₁, t).swap)) = fun t ↦ Φ ![t, x₁] from by
        ext t; refine congrArg Φ ?_; ext k; fin_cases k <;> simp [e]]
    exact h1d x₁
  simp_rw [hinner]
  rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]

private theorem integrableOn_intralayerDensity_zero_one {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hv : ContDiff ℝ 1 v) : IntegrableOn (intralayerDensity 0 1 v) (unitCell 1) := by
  have hls : ∀ i j : Fin 2, Continuous fun x ↦ linearStrain2D v x i j := fun i j ↦
    (show (fun x ↦ linearStrain2D v x i j) =
      fun x ↦ (1 / 2 : ℝ) * (jacobianMatrix2D v x i j + jacobianMatrix2D v x j i) by
        ext x; simp [linearStrain2D_def, symmStrainMat_apply]) ▸
      continuous_const.mul ((jacobianMatrix2D_continuous_of_contDiff1 hv i j).add
        (jacobianMatrix2D_continuous_of_contDiff1 hv j i))
  have hcongr : intralayerDensity 0 1 v = fun x ↦ (linearStrain2D v x 0 0) ^ 2 +
      (linearStrain2D v x 0 1) ^ 2 + ((linearStrain2D v x 1 0) ^ 2 +
        (linearStrain2D v x 1 1) ^ 2) := by
    ext x; simp [intralayerDensity_def, frobInner2D_explicit]; ring
  exact integrableOn_unitCell_of_continuous_witness (hcongr ▸
    (((hls 0 0).pow 2).add ((hls 0 1).pow 2)).add (((hls 1 0).pow 2).add ((hls 1 1).pow 2)))

private theorem bilayerTotalEnergy_witness_eq_integral
    {v₁ v₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂) :
    bilayerTotalEnergy witnessA₁ witnessA₂ 0 1 0 1 witnessΦ₁ witnessΦ₂ v₁ v₂ =
      ∫ x in unitCell 1, (intralayerDensity 0 1 v₁ x + intralayerDensity 0 1 v₂ x +
        (1 / 2 : ℝ) * (witnessF (x 0 - (v₁ x 0 - v₂ x 0))) ^ 2) := by
  rw [bilayerTotalEnergy_def, witness_moireMatrix, intralayerEnergy_def, intralayerEnergy_def,
    interlayerMisfitEnergy_def, witness_moireMatrix]
  have hint1 := integrableOn_intralayerDensity_zero_one hv₁
  have hint2 := integrableOn_intralayerDensity_zero_one hv₂
  have hint3 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) *
      (witnessΦ₁ (disregistryLin12 witnessA₁ witnessA₂ x + (v₁ - v₂) x) +
        witnessΦ₂ (disregistryLin21 witnessA₁ witnessA₂ x - (v₁ - v₂) x))) (unitCell 1) :=
    integrableOn_unitCell_of_continuous_witness (continuous_const.mul
      ((contDiff_witnessΦ₁.continuous.comp
        ((disregistryLin12 witnessA₁ witnessA₂).continuous_of_finiteDimensional.add
          (hv₁.continuous.sub hv₂.continuous))).add continuous_const))
  have hadd12 := integral_add hint1 hint2; have hadd123 := integral_add (hint1.add hint2) hint3
  simp only [Pi.add_apply] at hadd12 hadd123; rw [← hadd12, ← hadd123]
  refine setIntegral_congr_fun
    (unitCell_one_eq_box ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun x _ ↦ ?_
  simp only [Pi.add_apply, witnessΦ₁, witnessΦ₂, witness_disregistryLin12, Pi.neg_apply,
    Pi.sub_apply, add_zero]
  rw [show -x 0 + (v₁ x 0 - v₂ x 0) = -(x 0 - (v₁ x 0 - v₂ x 0)) by ring, witnessF_neg]

private theorem bilayerTotalEnergy_witness_ge_seven_sixths
    {v₁ v₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂)
    (hv₁_per : IsLatticePeriodic 1 v₁) (hv₂_per : IsLatticePeriodic 1 v₂) :
    7 / 6 ≤ bilayerTotalEnergy witnessA₁ witnessA₂ 0 1 0 1 witnessΦ₁ witnessΦ₂ v₁ v₂ := by
  rw [bilayerTotalEnergy_witness_eq_integral hv₁ hv₂]
  have hw : Continuous fun x ↦ x 0 - (v₁ x 0 - v₂ x 0) := (continuous_apply 0).sub
    (((continuous_apply 0).comp hv₁.continuous).sub ((continuous_apply 0).comp hv₂.continuous))
  have hd : Continuous fun x ↦ 1 - (jacobianMatrix2D v₁ x 0 0 - jacobianMatrix2D v₂ x 0 0) :=
    continuous_const.sub ((jacobianMatrix2D_continuous_of_contDiff1 hv₁ 0 0).sub
      (jacobianMatrix2D_continuous_of_contDiff1 hv₂ 0 0))
  have hL_int : IntegrableOn (fun x ↦ (1 / 2 : ℝ) -
      (1 - (jacobianMatrix2D v₁ x 0 0 - jacobianMatrix2D v₂ x 0 0)) +
      witnessF (x 0 - (v₁ x 0 - v₂ x 0)) *
        (1 - (jacobianMatrix2D v₁ x 0 0 - jacobianMatrix2D v₂ x 0 0))) (unitCell 1) :=
    integrableOn_unitCell_of_continuous_witness
      ((continuous_const.sub hd).add ((contDiff_witnessF.continuous.comp hw).mul hd))
  have hR_int : IntegrableOn (fun x ↦ intralayerDensity 0 1 v₁ x + intralayerDensity 0 1 v₂ x +
      (1 / 2 : ℝ) * (witnessF (x 0 - (v₁ x 0 - v₂ x 0))) ^ 2) (unitCell 1) :=
    ((integrableOn_intralayerDensity_zero_one hv₁).add
      (integrableOn_intralayerDensity_zero_one hv₂)).add
      (integrableOn_unitCell_of_continuous_witness
        (continuous_const.mul ((contDiff_witnessF.continuous.comp hw).pow 2)))
  have hmono := MeasureTheory.setIntegral_mono_on hL_int hR_int
    (unitCell_one_eq_box ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun x _ ↦ ?_
  · rw [integral_bogomolnyi_lower_term hv₁ hv₂ hv₁_per hv₂_per] at hmono; exact hmono
  · set a := jacobianMatrix2D v₁ x 0 0; set b := jacobianMatrix2D v₂ x 0 0
    nlinarith [sq_nonneg (a + b), sq_nonneg (1 - (a - b) - witnessF (x 0 - (v₁ x 0 - v₂ x 0))),
      intralayerDensity_zero_one_ge_sq v₁ x, intralayerDensity_zero_one_ge_sq v₂ x]

private theorem jacobianMatrix2D_witnessu₁ (x : Fin 2 → ℝ) :
    jacobianMatrix2D witnessu₁ x 0 0 =
      (1 + 2 * Real.cos (2 * Real.pi * x 0)) / (5 + 4 * Real.cos (2 * Real.pi * x 0)) ∧
    jacobianMatrix2D witnessu₁ x 0 1 = 0 ∧
    jacobianMatrix2D witnessu₁ x 1 0 = 0 ∧
    jacobianMatrix2D witnessu₁ x 1 1 = 0 := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ witnessu₁ y 0)
      (((1 + 2 * Real.cos (2 * Real.pi * x 0)) / (5 + 4 * Real.cos (2 * Real.pi * x 0))) •
        proj₂ 0) x :=
    ((hasDerivAt_witnessg (x 0)).comp_hasFDerivAt x (proj₂ 0).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h1 : (fun y : Fin 2 → ℝ ↦ witnessu₁ y 1) = 0 := by ext y; simp [witnessu₁]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jacobianMatrix2D_apply, h0.fderiv, h1]

private theorem bilayerTotalEnergy_witness_eq_seven_sixths :
    bilayerTotalEnergy witnessA₁ witnessA₂ 0 1 0 1 witnessΦ₁ witnessΦ₂ witnessu₁ witnessu₂ =
      7 / 6 := by
  have hu₁_C1 : ContDiff ℝ 1 witnessu₁ := contDiff_witnessu₁.of_le (by norm_num)
  have hu₂_C1 : ContDiff ℝ 1 witnessu₂ := hu₁_C1.neg
  rw [bilayerTotalEnergy_witness_eq_integral hu₁_C1 hu₂_C1]
  have hcongr : (fun x ↦ intralayerDensity 0 1 witnessu₁ x + intralayerDensity 0 1 witnessu₂ x +
      (1 / 2 : ℝ) * (witnessF (x 0 - (witnessu₁ x 0 - witnessu₂ x 0))) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) -
        (1 - (jacobianMatrix2D witnessu₁ x 0 0 - jacobianMatrix2D witnessu₂ x 0 0)) +
        witnessF (x 0 - (witnessu₁ x 0 - witnessu₂ x 0)) *
          (1 - (jacobianMatrix2D witnessu₁ x 0 0 - jacobianMatrix2D witnessu₂ x 0 0)) := by
    ext x; obtain ⟨h1_00, h1_01, h1_10, h1_11⟩ := jacobianMatrix2D_witnessu₁ x
    have hi1 : intralayerDensity 0 1 witnessu₁ x = (jacobianMatrix2D witnessu₁ x 0 0) ^ 2 := by
      simp only [intralayerDensity_def, zero_div, zero_mul, zero_add, one_mul,
        frobInner2D_explicit, linearStrain2D_def, symmStrainMat_apply, h1_01, h1_10, h1_11]; ring
    have hi2 : intralayerDensity 0 1 witnessu₂ x = (jacobianMatrix2D witnessu₁ x 0 0) ^ 2 := by
      rw [show witnessu₂ = -witnessu₁ from rfl, intralayerDensity_neg, hi1]
    have h2_00 : jacobianMatrix2D witnessu₂ x 0 0 = -jacobianMatrix2D witnessu₁ x 0 0 := by
      rw [show witnessu₂ = -witnessu₁ from rfl, jacobianMatrix2D_neg]; rfl
    have hw_eq : x 0 - (witnessu₁ x 0 - witnessu₂ x 0) = witnessw₀ (x 0) := by
      simp [witnessu₁, witnessu₂, witnessw₀]; ring
    have hd_eq : 1 - (jacobianMatrix2D witnessu₁ x 0 0 - jacobianMatrix2D witnessu₂ x 0 0) =
        witnessF (witnessw₀ (x 0)) := by
      rw [h2_00, sub_neg_eq_add, h1_00, witnessF_witnessw₀]
      let c := Real.cos (2 * Real.pi * x 0)
      change 1 - ((1 + 2 * c) / (5 + 4 * c) + (1 + 2 * c) / (5 + 4 * c)) = 3 / (5 + 4 * c)
      rw [show (1 + 2 * c) / (5 + 4 * c) + (1 + 2 * c) / (5 + 4 * c) =
        (2 + 4 * c) / (5 + 4 * c) by ring, one_sub_div (five_add_four_cos_pos (x 0)).ne']
      congr 1; ring
    rw [hi1, hi2, hw_eq]; set a := jacobianMatrix2D witnessu₁ x 0 0
    have h1a : 1 - (a - jacobianMatrix2D witnessu₂ x 0 0) = witnessF (witnessw₀ (x 0)) := hd_eq
    rw [h2_00] at h1a ⊢; rw [show a = (1 - witnessF (witnessw₀ (x 0))) / 2 by linarith]; ring
  rw [hcongr]; exact integral_bogomolnyi_lower_term hu₁_C1 hu₂_C1
    (witness_moireMatrix ▸ isLatticePeriodic_witnessu₁)
    (witness_moireMatrix ▸ isLatticePeriodic_witnessu₂)

private theorem witness_isLocalMin :
    ∀ η₁ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₁ →
      IsLatticePeriodic (moireMatrix witnessA₁ witnessA₂) η₁ → ContDiff ℝ 1 η₂ →
      IsLatticePeriodic (moireMatrix witnessA₁ witnessA₂) η₂ →
      IsLocalMin (fun t : ℝ ↦ bilayerTotalEnergy witnessA₁ witnessA₂ 0 1 0 1
        witnessΦ₁ witnessΦ₂ (witnessu₁ + t • η₁) (witnessu₂ + t • η₂)) 0 := by
  intro η₁ η₂ hη₁_C1 hη₁_per hη₂_C1 hη₂_per; rw [witness_moireMatrix] at hη₁_per hη₂_per
  refine Filter.Eventually.of_forall fun t ↦ ?_
  simp only [zero_smul, add_zero, bilayerTotalEnergy_witness_eq_seven_sixths]
  exact bilayerTotalEnergy_witness_ge_seven_sixths
    ((contDiff_witnessu₁.of_le (by norm_num)).add (hη₁_C1.const_smul t))
    (((contDiff_witnessu₁.of_le (by norm_num)).neg).add (hη₂_C1.const_smul t))
    (fun x r hr ↦ by simp only [Pi.add_apply, Pi.smul_apply,
      (witness_moireMatrix ▸ isLatticePeriodic_witnessu₁) x r hr, hη₁_per x r hr])
    (fun x r hr ↦ by simp only [Pi.add_apply, Pi.smul_apply,
      (witness_moireMatrix ▸ isLatticePeriodic_witnessu₂) x r hr, hη₂_per x r hr])

/-! ### 4. Evaluation at `x = ![1 / 4, 0]` and Main Witness Theorems -/

private theorem witness_interlayerForce_at_quarter_ne_zero :
    interlayerForce witnessA₁ witnessA₂ witnessΦ₁ witnessΦ₂ (witnessu₁ - witnessu₂)
      ![1 / 4, 0] 0 ≠ 0 := by
  let x₀ : Fin 2 → ℝ := ![1 / 4, 0]
  let p₀ : Fin 2 → ℝ := disregistryLin12 witnessA₁ witnessA₂ x₀ + (witnessu₁ - witnessu₂) x₀
  have hp₀ : p₀ = ![-witnessw₀ (1 / 4), 0] := by
    dsimp only [p₀]; rw [witness_disregistryLin12]
    ext i; fin_cases i <;> simp [x₀, witnessu₁, witnessu₂, witnessw₀]; ring
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ witnessF (y 0))
      ((8 * Real.pi / 3 * Real.sin (2 * Real.pi * p₀ 0)) • proj₂ 0) p₀ :=
    ((hasDerivAt_witnessF (p₀ 0)).comp_hasFDerivAt p₀ (proj₂ 0).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hΦ₁_fderiv : HasFDerivAt witnessΦ₁ (((2 : ℕ) • witnessF (p₀ 0) ^ (2 - 1)) •
      ((8 * Real.pi / 3 * Real.sin (2 * Real.pi * p₀ 0)) • proj₂ 0)) p₀ :=
    (hp0.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hΦ₂_fderiv : HasFDerivAt witnessΦ₂ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)
      (disregistryLin21 witnessA₁ witnessA₂ x₀ - (witnessu₁ - witnessu₂) x₀) :=
    hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) _
  have hq : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hcos_q : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := hq ▸ Real.cos_pi_div_two
  have hsin_q : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := hq ▸ Real.sin_pi_div_two
  have hFw : witnessF (witnessw₀ (1 / 4)) = 3 / 5 := by rw [witnessF_witnessw₀, hcos_q]; norm_num
  have hsin_w : Real.sin (2 * Real.pi * witnessw₀ (1 / 4)) = 3 / 5 := by
    rw [show 2 * Real.pi * witnessw₀ (1 / 4) = Real.pi / 2 - 2 * Real.arctan (1 / 2) by
      simp only [witnessw₀, witnessg]; rw [hsin_q, hcos_q, add_zero]
      field_simp [Real.pi_ne_zero]; ring,
      Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_arctan,
      div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hval : interlayerForce witnessA₁ witnessA₂ witnessΦ₁ witnessΦ₂ (witnessu₁ - witnessu₂)
      ![1 / 4, 0] 0 = -24 * Real.pi / 25 := by
    rw [interlayerForce_def, hΦ₁_fderiv.fderiv, hΦ₂_fderiv.fderiv, hp₀]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
      nsmul_eq_mul, mul_one, zero_apply, mul_zero, sub_zero, Matrix.cons_val_zero, witnessF_neg,
      mul_neg, Real.sin_neg, hFw, hsin_w]
    norm_num; ring
  rw [hval]; linarith [Real.pi_pos]

private theorem witness_det_sub_ne_zero : (witnessA₁⁻¹ - witnessA₂⁻¹).det ≠ 0 := by
  rw [witnessA₁_inv_sub_A₂_inv, Matrix.det_one]; exact one_ne_zero

private theorem witness_strong_el :
    (∀ (x : Fin 2 → ℝ) (i : Fin 2),
      -stressDiv2D 0 1 witnessu₁ x i =
        -interlayerForce witnessA₁ witnessA₂ witnessΦ₁ witnessΦ₂ (witnessu₁ - witnessu₂) x i) ∧
    (∀ (x : Fin 2 → ℝ) (i : Fin 2),
      -stressDiv2D 0 1 witnessu₂ x i =
        interlayerForce witnessA₁ witnessA₂ witnessΦ₁ witnessΦ₂ (witnessu₁ - witnessu₂) x i) :=
  strong_euler_lagrange_bilayerTotalEnergy witnessA₁ witnessA₂
    witnessA₁_det_ne_zero witnessA₂_det_ne_zero witness_det_sub_ne_zero
    (lam₁ := 0) (mu₁ := 1) (lam₂ := 0) (mu₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    contDiff_witnessΦ₁ contDiff_const isLatticePeriodic_witnessΦ₁ (fun _ _ _ ↦ rfl)
    contDiff_witnessu₁ contDiff_witnessu₁.neg isLatticePeriodic_witnessu₁
    isLatticePeriodic_witnessu₂ witness_isLocalMin

/-- Joint non-vacuity witness satisfying all hypotheses of
`strong_euler_lagrange_bilayerTotalEnergy` and `eq_neg_of_strong_euler_lagrange` with nontrivial
displacements $\mathbf{u}_1 \neq 0$, $\mathbf{u}_2 \neq 0$, nonzero interlayer force, and nonzero
Cauchy stress divergence. -/
theorem strong_euler_lagrange_nontrivial_witness :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
      (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      A₁.det ≠ 0 ∧ A₂.det ≠ 0 ∧ (A₁⁻¹ - A₂⁻¹).det ≠ 0 ∧ (moireMatrix A₁ A₂).det ≠ 0 ∧
      0 < lam + mu ∧ 0 < mu ∧
      ContDiff ℝ 1 Φ₁ ∧ ContDiff ℝ 1 Φ₂ ∧
      IsLatticePeriodic A₂ Φ₁ ∧ IsLatticePeriodic A₁ Φ₂ ∧
      ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧
      IsLatticePeriodic (moireMatrix A₁ A₂) u₁ ∧
      IsLatticePeriodic (moireMatrix A₁ A₂) u₂ ∧
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      (∫ x in unitCell (moireMatrix A₁ A₂), (u₁ x + u₂ x)) = 0 ∧
      (∀ η₁ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₁ →
        IsLatticePeriodic (moireMatrix A₁ A₂) η₁ → ContDiff ℝ 1 η₂ →
        IsLatticePeriodic (moireMatrix A₁ A₂) η₂ →
        IsLocalMin (fun t : ℝ ↦
          bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ (u₁ + t • η₁) (u₂ + t • η₂)) 0) ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2),
        -stressDiv2D lam mu u₁ x i = -interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i) ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2),
        -stressDiv2D lam mu u₂ x i = interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i) ∧
      interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) ![1 / 4, 0] 0 ≠ 0 ∧
      stressDiv2D lam mu u₁ ![1 / 4, 0] 0 ≠ 0 := by
  refine ⟨witnessA₁, witnessA₂, 0, 1, witnessΦ₁, witnessΦ₂, witnessu₁, witnessu₂,
    witnessA₁_det_ne_zero, witnessA₂_det_ne_zero, witness_det_sub_ne_zero,
    det_moireMatrix_ne_zero witness_det_sub_ne_zero,
    by norm_num, by norm_num, contDiff_witnessΦ₁, contDiff_const,
    isLatticePeriodic_witnessΦ₁, (fun _ _ _ ↦ rfl),
    contDiff_witnessu₁, contDiff_witnessu₁.neg,
    isLatticePeriodic_witnessu₁, isLatticePeriodic_witnessu₂,
    witnessu₁_ne_zero, neg_ne_zero.mpr witnessu₁_ne_zero, by simp [witnessu₂], witness_isLocalMin,
    witness_strong_el.1, witness_strong_el.2, witness_interlayerForce_at_quarter_ne_zero,
    fun h0 ↦ witness_interlayerForce_at_quarter_ne_zero (by
      have h1 := witness_strong_el.1 ![1 / 4, 0] 0; linarith)⟩

/-- Explicit $C^2$ moiré-periodic local minimizer counterexample refuting the printed
right-hand-side signs of `Revision.tex:306--310`
($-\mathrm{div}\,\sigma(\mathbf{u}_1) = +\mathbf{F}_{\mathcal{M}}(\mathbf{v})$,
$-\mathrm{div}\,\sigma(\mathbf{u}_2) = -\mathbf{F}_{\mathcal{M}}(\mathbf{v})$)
at $\mathbf{x} = (1/4, 0)$ and $i = 0$. -/
theorem strong_euler_lagrange_printed_sign_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
      (u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      A₁.det ≠ 0 ∧ A₂.det ≠ 0 ∧ (A₁⁻¹ - A₂⁻¹).det ≠ 0 ∧
      ContDiff ℝ 1 Φ₁ ∧ ContDiff ℝ 1 Φ₂ ∧
      IsLatticePeriodic A₂ Φ₁ ∧ IsLatticePeriodic A₁ Φ₂ ∧
      ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧
      IsLatticePeriodic (moireMatrix A₁ A₂) u₁ ∧
      IsLatticePeriodic (moireMatrix A₁ A₂) u₂ ∧
      (∀ η₁ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 η₁ →
        IsLatticePeriodic (moireMatrix A₁ A₂) η₁ → ContDiff ℝ 1 η₂ →
        IsLatticePeriodic (moireMatrix A₁ A₂) η₂ →
        IsLocalMin (fun t : ℝ ↦
          bilayerTotalEnergy A₁ A₂ 0 1 0 1 Φ₁ Φ₂ (u₁ + t • η₁) (u₂ + t • η₂)) 0) ∧
      -stressDiv2D 0 1 u₁ ![1 / 4, 0] 0 =
        -interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) ![1 / 4, 0] 0 ∧
      -stressDiv2D 0 1 u₁ ![1 / 4, 0] 0 ≠
        interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) ![1 / 4, 0] 0 ∧
      -stressDiv2D 0 1 u₂ ![1 / 4, 0] 0 =
        interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) ![1 / 4, 0] 0 ∧
      -stressDiv2D 0 1 u₂ ![1 / 4, 0] 0 ≠
        -interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) ![1 / 4, 0] 0 :=
  ⟨witnessA₁, witnessA₂, witnessΦ₁, witnessΦ₂, witnessu₁, witnessu₂,
    witnessA₁_det_ne_zero, witnessA₂_det_ne_zero, witness_det_sub_ne_zero,
    contDiff_witnessΦ₁, contDiff_const,
    isLatticePeriodic_witnessΦ₁, (fun _ _ _ ↦ rfl),
    contDiff_witnessu₁, contDiff_witnessu₁.neg,
    isLatticePeriodic_witnessu₁, isLatticePeriodic_witnessu₂,
    witness_isLocalMin, witness_strong_el.1 ![1 / 4, 0] 0,
    fun hbad ↦ witness_interlayerForce_at_quarter_ne_zero (by
      have h1 := witness_strong_el.1 ![1 / 4, 0] 0; linarith),
    witness_strong_el.2 ![1 / 4, 0] 0,
    fun hbad ↦ witness_interlayerForce_at_quarter_ne_zero (by
      have h2 := witness_strong_el.2 ![1 / 4, 0] 0; linarith)⟩

end Papers.arxiv_2211_12274

end
