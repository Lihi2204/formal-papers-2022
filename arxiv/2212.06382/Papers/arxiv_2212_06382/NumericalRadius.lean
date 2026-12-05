module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "New
   Orders Among Hilbert Space Operators", arXiv:2212.06382 (v2),
   https://arxiv.org/abs/2212.06382. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.InnerProductSpace.OperatorMean.WeightedGeometricMean
public import Papers.arxiv_2212_06382.Defs

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.OperatorMean.BlockCharacterization
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2212_06382.MixedSchwarz
import Papers.arxiv_2212_06382.TwoOperator
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Section 3: Numerical Radius Inequalities for `arXiv:2212.06382v2`

This module formalizes Section 3 ("Numerical Radius Inequalities") of Mohammad Sababheh and
Hamid Reza Moradi, *"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard
Lean axioms.

## Main declarations

* Real and imaginary part numerical-radius bounds and Yamazaki's characterization:
  `norm_opRealPart_le_numericalRadius`, `norm_opImagPart_le_numericalRadius`,
  `norm_opRealPart_sq_add_opImagPart_sq_le`, `numericalRadius_eq_iSup_norm_opRealPart_exp`.
* Product numerical radius upper bounds:
  `cor_numericalRadius_comp_le`, `cor_numericalRadius_comp_rpow_le`,
  `rem_numericalRadius_comp_sq_le`, `rem_numericalRadius_le_half_norm_modulus_add`.
* Kittaneh's inequalities and explicit refinement:
  `kittaneh_numericalRadius_sum_triple_le`, `kittaneh_numericalRadius_comp_rpow_le`,
  `kittaneh_numericalRadius_comp_sq_le`, `kittaneh_numericalRadius_avg_le`,
  `numericalRadius_comp_rpow_refinement_le`.
* `(α, β)`-normal, general half-norm, and hyponormal lower bounds and Dragomir–Moslehian remark:
  `thm_alphaBetaNormal_numericalRadius_lower`, `one_le_max_sqrt_one_add_inv_sq_sqrt_one_add_sq`,
  `cor_alphaBetaNormal_half_norm_le_numericalRadius`, `half_norm_le_numericalRadius`,
  `cor_hyponormal_norm_div_sqrt_two_le_numericalRadius`, `rem_dragomirMoslehian_corrected`.

## Source correspondence

Corresponds to Section 3 (`main.tex:693-801`, `arXiv:2212.06382v2`) of Sababheh–Moradi:
* Real/imaginary-part numerical-radius norm bounds (`main.tex:693-709`, `\eqref{23}` preliminaries):
  `norm_opRealPart_le_numericalRadius`, `norm_opImagPart_le_numericalRadius`,
  `norm_opRealPart_sq_add_opImagPart_sq_le`.
* Yamazaki's formula (`\cite{yamazaki}`, `main.tex:708-709`):
  `numericalRadius_eq_iSup_norm_opRealPart_exp`.
* Corollary `\label{10}` and `\eqref{12}` (`main.tex:695-711`): `cor_numericalRadius_comp_le`,
  `cor_numericalRadius_comp_rpow_le`.
* Remark `\label{rem_w_product}` (`main.tex:712-723`): `rem_numericalRadius_comp_sq_le`,
  `rem_numericalRadius_le_half_norm_modulus_add`.
* Kittaneh `\eqref{26}`, `\eqref{24}`, `\eqref{25}`, `\eqref{31}`, and refinement of `\eqref{31}`
  by `\eqref{12}` (`main.tex:725-754`): `kittaneh_numericalRadius_sum_triple_le`,
  `kittaneh_numericalRadius_comp_rpow_le`, `kittaneh_numericalRadius_comp_sq_le`,
  `kittaneh_numericalRadius_avg_le`, `numericalRadius_comp_rpow_refinement_le`.
* Theorem `\eqref{22}` (`main.tex:763-786`): `thm_alphaBetaNormal_numericalRadius_lower`
  (proved directly via quadratic forms on `ℜ` and `ℑ`, bypassing the unjustified norm step at
  `main.tex:773-774`).
* Scalar lower bound `1 ≤ max √(1 + β⁻²) √(1 + α²)`, `\eqref{eq_1/2norm}`, and hyponormal
  corollary (`main.tex:788-796`; `\eqref{eq_1/2norm}` at `main.tex:788-791`):
  `one_le_max_sqrt_one_add_inv_sq_sqrt_one_add_sq`,
  `cor_alphaBetaNormal_half_norm_le_numericalRadius` (from `\eqref{22}`),
  `half_norm_le_numericalRadius` (general operators),
  `cor_hyponormal_norm_div_sqrt_two_le_numericalRadius`.
* Corrected Dragomir–Moslehian remark (`main.tex:798-801`): `rem_dragomirMoslehian_corrected`.

## Formalization notes

* `main.tex:773-774` in the proof of `\eqref{22}` applies operator-norm monotonicity to sums with
  non-positive terms `T^2 + (T^*)^2`; `thm_alphaBetaNormal_numericalRadius_lower` bypasses that
  step via quadratic forms on `ℜ` and `ℑ`.
* `main.tex:731, 735` specialize `\eqref{26}` with `T_5 = O` while omitting both `T_4 = O` and
  `T_6 = O` (leaving `T_4 |0|^0 T_4^*` at `t = 1` and `T_6^* |0|^0 T_6` at `t = 0`);
  `kittaneh_numericalRadius_comp_rpow_le` and `kittaneh_numericalRadius_comp_sq_le` set
  `T_4 = T_5 = T_6 = 0` so both endpoint terms vanish cleanly.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexStarModule InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2212_06382

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_clm (c : ℂ) (T : H →L[ℂ] H) : (c • T)† = star c • T† := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma adjoint_one_clm : (1 : H →L[ℂ] H)† = 1 :=
  (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).isSelfAdjoint.adjoint_eq

private lemma modulus_sq_eq (T : H →L[ℂ] H) : T.modulus ^ 2 = T† ∘L T := by
  rw [pow_two]
  exact T.modulus_comp_modulus

private lemma adjoint_modulus_sq_eq (T : H →L[ℂ] H) : (T†).modulus ^ 2 = T ∘L T† := by
  rw [modulus_sq_eq, adjoint_adjoint]

private lemma cfc_rpow_eq_rpow {A : H →L[ℂ] H} (hA : 0 ≤ A) {p : ℝ} (hp : 0 ≤ p) :
    cfc (fun t : ℝ ↦ t ^ p) A = A ^ p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Real.rpow_zero]
    rw [cfc_const 1 A, Algebra.algebraMap_eq_smul_one, one_smul, CFC.rpow_zero A hA]
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici 0) :=
      fun t _ ↦ ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const t p (Or.inr hp))
    rw [cfc_eq_smul_one_add_cfcₙ_sub hA hc, Real.zero_rpow hp0]
    simp only [zero_smul, zero_add, sub_zero]
    lift p to ℝ≥0 using hp
    have hpos' : (0 : ℝ≥0) < p := hpos
    rw [← CFC.nnrpow_eq_rpow hpos', CFC.nnrpow_eq_cfcₙ_real A p hA]

private lemma norm_le_of_neg_le_of_le {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hneg : -B ≤ A) (hle : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  rw [← hA.numericalRadius_eq_opNorm, numericalRadius_le_iff (norm_nonneg B)]
  intro x hx
  have him : (⟪x, A x⟫_ℂ).im = 0 :=
    (isSelfAdjoint_iff_im_eq_zero_on_numericalRange A).mp hA _
      (A.inner_apply_self_mem_numericalRange hx)
  have hnormA : ‖⟪x, A x⟫_ℂ‖ = |(⟪x, A x⟫_ℂ).re| := by
    rw [← Complex.re_add_im ⟪x, A x⟫_ℂ, him, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs]
  have hre_le : (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using ContinuousLinearMap.re_inner_right_le_of_le hle x
  have hneg_le : -(⟪x, B x⟫_ℂ).re ≤ (⟪x, A x⟫_ℂ).re := by
    have h := ContinuousLinearMap.re_inner_right_le_of_le hneg x
    simpa [RCLike.re_to_complex, neg_apply, inner_neg_right, Complex.neg_re] using h
  have habs : |(⟪x, A x⟫_ℂ).re| ≤ (⟪x, B x⟫_ℂ).re := abs_le.mpr ⟨hneg_le, hre_le⟩
  calc
    ‖⟪x, A x⟫_ℂ‖ = |(⟪x, A x⟫_ℂ).re| := hnormA
    _ ≤ (⟪x, B x⟫_ℂ).re := habs
    _ ≤ ‖⟪x, B x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖B x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖B‖ * ‖x‖) := by gcongr; exact B.le_opNorm x
    _ = ‖B‖ := by rw [hx, mul_one, one_mul]

private lemma rpow_continuousOn {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) :=
  fun x _ ↦ ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const x p (Or.inr hp))

private lemma rpow_mul_one_sub_eq {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    x ^ t * x ^ (1 - t) = x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · by_cases ht : t = 0
    · subst ht; simp
    · rw [Real.zero_rpow ht, zero_mul]
  · rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]

private lemma rpow_two_eq_sq {A : H →L[ℂ] H} (hA : 0 ≤ A) : A ^ (2 : ℝ) = A ^ 2 := by
  rw [← CFC.rpow_natCast A 2 hA]
  norm_num

private lemma re_inner_modulus_sq (T : H →L[ℂ] H) (x : H) :
    (⟪x, (T.modulus ^ 2) x⟫_ℂ).re = ‖T x‖ ^ 2 := by
  rw [modulus_sq_eq, comp_apply, adjoint_inner_right, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma re_inner_adjoint_modulus_sq (T : H →L[ℂ] H) (x : H) :
    (⟪x, ((T†).modulus ^ 2) x⟫_ℂ).re = ‖(T†) x‖ ^ 2 := by
  simpa only [adjoint_adjoint] using re_inner_modulus_sq (T†) x

end Helpers

/-! ### Part A: Yamazaki Formula and Product Numerical Radius Upper Bounds -/

section ProductUpperBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Norm bound `\|\mathcal{R}T\| \le \omega(T)`. -/
theorem norm_opRealPart_le_numericalRadius (T : H →L[ℂ] H) :
    ‖(ℜ T : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  rw [← (ℜ T).2.numericalRadius_eq_opNorm, numericalRadius_le_iff
    (T.numericalRadius_nonneg)]
  intro x hx
  have hxnorm : ‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius := by
    simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x
  calc
    ‖⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ‖ = |(⟪x, T x⟫_ℂ).re| := by
      rw [inner_realPart_self, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ T.numericalRadius := hxnorm

/-- Norm bound `\|\mathcal{I}T\| \le \omega(T)`. -/
theorem norm_opImagPart_le_numericalRadius (T : H →L[ℂ] H) :
    ‖(ℑ T : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  rw [← (ℑ T).2.numericalRadius_eq_opNorm, numericalRadius_le_iff
    (T.numericalRadius_nonneg)]
  intro x hx
  have hxnorm : ‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius := by
    simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x
  calc
    ‖⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ‖ = |(⟪x, T x⟫_ℂ).im| := by
      rw [inner_imaginaryPart_self, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ ≤ T.numericalRadius := hxnorm

/-- Combined numerical-radius bound `\|\mathcal{R}T\|^2 + \|\mathcal{I}T\|^2 \le 2\omega(T)^2`. -/
theorem norm_opRealPart_sq_add_opImagPart_sq_le (T : H →L[ℂ] H) :
    ‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2 ≤ 2 * T.numericalRadius ^ 2 := by
  have h1 := norm_opRealPart_le_numericalRadius T
  have h2 := norm_opImagPart_le_numericalRadius T
  nlinarith [norm_nonneg (ℜ T : H →L[ℂ] H), norm_nonneg (ℑ T : H →L[ℂ] H),
    T.numericalRadius_nonneg]

/-- Yamazaki's characterization of the numerical radius via real parts of unitary rotations:
`\omega(T) = \sup_{\theta \in \mathbb{R}} \|\mathcal{R}(e^{i\theta} T)\|`. -/
theorem numericalRadius_eq_iSup_norm_opRealPart_exp (T : H →L[ℂ] H) :
    T.numericalRadius =
      ⨆ θ : ℝ, ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖ := by
  have hle :
      ∀ θ : ℝ, ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
    intro θ
    calc
      ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖
          ≤ (Complex.exp (Complex.I * θ) • T).numericalRadius :=
        norm_opRealPart_le_numericalRadius _
      _ = ‖Complex.exp (Complex.I * θ)‖ * T.numericalRadius :=
        numericalRadius_smul _ T
      _ = T.numericalRadius := by
        have hnorm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm, one_mul]
  have hbdd :
      BddAbove (Set.range fun θ : ℝ ↦ ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖) :=
    ⟨T.numericalRadius, Set.forall_mem_range.mpr hle⟩
  refine le_antisymm ?_ (ciSup_le hle)
  rw [numericalRadius_le_iff (Real.iSup_nonneg fun θ ↦ norm_nonneg _)]
  intro x hx
  set z : ℂ := ⟪x, T x⟫_ℂ
  set θ : ℝ := -z.arg
  have hrot : Complex.exp (Complex.I * (θ : ℂ)) * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp [hz]
    · have hpol : (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) = z :=
        Complex.norm_mul_exp_arg_mul_I z
      calc
        Complex.exp (Complex.I * (θ : ℂ)) * z
            = Complex.exp (-((z.arg : ℂ) * Complex.I)) *
                ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
              rw [hpol]
              simp only [θ, Complex.ofReal_neg]
              ring_nf
        _ = (‖z‖ : ℂ) * (Complex.exp (-((z.arg : ℂ) * Complex.I)) *
              Complex.exp ((z.arg : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre_eq :
      (⟪x, (ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H) x⟫_ℂ).re = ‖z‖ := by
    rw [re_inner_realPart_self, smul_apply, inner_smul_right, hrot, Complex.ofReal_re]
  calc
    ‖z‖ = (⟪x, (ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H) x⟫_ℂ).re := hre_eq.symm
    _ ≤ ‖⟪x, (ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H) x⟫_ℂ‖ :=
        Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖(ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H) x‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖(ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H)‖ * ‖x‖) := by
        gcongr
        exact (ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H).le_opNorm x
    _ = ‖(ℜ (Complex.exp (Complex.I * (θ : ℂ)) • T) : H →L[ℂ] H)‖ := by rw [hx, mul_one, one_mul]
    _ ≤ ⨆ φ : ℝ, ‖(ℜ (Complex.exp (Complex.I * φ) • T) : H →L[ℂ] H)‖ := le_ciSup hbdd θ

/-- Generalized mixed Schwarz geometric-mean numerical radius bound for `S ∘L T`. -/
theorem cor_numericalRadius_comp_le (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    (S ∘L T).numericalRadius ≤ (2⁻¹ : ℝ) *
      ‖opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2) +
        cfc f T.modulus ∘L T.modulus‖ := by
  rw [numericalRadius_eq_iSup_norm_opRealPart_exp]
  refine ciSup_le fun θ ↦ ?_
  set c : ℂ := Complex.exp (Complex.I * θ)
  have hc_norm : ‖c‖ = 1 := by
    simp only [c]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hc_star_mul : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm,
      one_pow, Complex.ofReal_one]
  have hconj (A : H →L[ℂ] H) : (c • S) ∘L A ∘L (c • S)† = S ∘L A ∘L S† := by
    ext x
    simp only [comp_apply, smul_apply, adjoint_smul_clm, map_smul, smul_smul, hc_star_mul, one_smul]
  have hmod : ((c • S)†).modulus ^ 2 = (S†).modulus ^ 2 := by
    rw [adjoint_modulus_sq_eq, adjoint_modulus_sq_eq]
    ext x
    simp only [comp_apply, smul_apply, adjoint_smul_clm, map_smul, smul_smul, hc_star_mul, one_smul]
  have hle := thm_opRealPart_comp_le (c • S) T hf hg hf0 hg0 hfg
  rw [hconj, hmod, smul_comp] at hle
  have hnorm := norm_le_of_neg_le_of_le (ℜ (c • (S ∘L T))).2 hle.1 hle.2
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
  exact hnorm

/-- Specialization of `cor_numericalRadius_comp_le` to `f(x) = x^t`, `g(x) = x^(1-t)`. -/
theorem cor_numericalRadius_comp_rpow_le (S T : H →L[ℂ] H) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (S ∘L T).numericalRadius ≤ (2⁻¹ : ℝ) *
      ‖opGeometricMean (S ∘L ((T†).modulus ^ (2 * (1 - t))) ∘L S†) ((S†).modulus ^ 2) +
        T.modulus ^ (1 + t)‖ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hfg : ∀ x : ℝ, 0 ≤ x → x ^ t * x ^ (1 - t) = x :=
    fun x hx ↦ rpow_mul_one_sub_eq ht0 ht1 hx
  have h := cor_numericalRadius_comp_le S T (rpow_continuousOn ht0) (rpow_continuousOn h1t)
    (fun x hx ↦ Real.rpow_nonneg hx t) (fun x hx ↦ Real.rpow_nonneg hx (1 - t)) hfg
  have hg_sq : cfc (fun x : ℝ ↦ (x ^ (1 - t)) ^ 2) (T†).modulus =
      (T†).modulus ^ (2 * (1 - t)) := by
    have hcongr : cfc (fun x : ℝ ↦ (x ^ (1 - t)) ^ 2) (T†).modulus =
        cfc (fun x : ℝ ↦ x ^ (2 * (1 - t))) (T†).modulus := by
      refine cfc_congr fun x hx ↦ ?_
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (T†).modulus_nonneg hx
      rw [← Real.rpow_natCast (x ^ (1 - t)) 2, ← Real.rpow_mul hx0, mul_comm (1 - t)]
      norm_num
    rw [hcongr, cfc_rpow_eq_rpow (T†).modulus_nonneg (by linarith)]
  have hf_mul : cfc (fun x : ℝ ↦ x ^ t) T.modulus ∘L T.modulus = T.modulus ^ (1 + t) := by
    rw [cfc_rpow_eq_rpow T.modulus_nonneg ht0]
    conv_lhs => rhs; rw [← CFC.rpow_one T.modulus T.modulus_nonneg]
    rw [← rpow_add_of_nonneg T.modulus_nonneg ht0 zero_le_one, add_comm]
  rwa [hg_sq, hf_mul] at h

/-- Kittaneh's squared-modulus numerical radius bound for products. -/
theorem rem_numericalRadius_comp_sq_le (S T : H →L[ℂ] H) :
    (S ∘L T).numericalRadius ≤ (2⁻¹ : ℝ) * ‖(S†).modulus ^ 2 + T.modulus ^ 2‖ := by
  have h := cor_numericalRadius_comp_rpow_le S T zero_le_one le_rfl
  have hexp1 : (2 : ℝ) * (1 - 1) = 0 := by norm_num
  have hexp2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [hexp1, hexp2, CFC.rpow_zero _ (T†).modulus_nonneg, one_def, id_comp,
    ← adjoint_modulus_sq_eq S, opGeometricMean_self (by
      rw [adjoint_modulus_sq_eq]
      exact nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_self_comp_adjoint S)),
    rpow_two_eq_sq T.modulus_nonneg] at h
  exact h

/-- Kittaneh's single-operator numerical radius bound `\omega(T) \le \frac{1}{2}\||T| + |T^*|\|`. -/
theorem rem_numericalRadius_le_half_norm_modulus_add (T : H →L[ℂ] H) :
    T.numericalRadius ≤ (2⁻¹ : ℝ) * ‖T.modulus + (T†).modulus‖ := by
  have h := cor_numericalRadius_comp_rpow_le (1 : H →L[ℂ] H) T le_rfl zero_le_one
  have hL : (1 : H →L[ℂ] H) ∘L T = T := by
    rw [← ContinuousLinearMap.mul_def, one_mul]
  have h1mod : ((1 : H →L[ℂ] H)†).modulus ^ 2 = 1 := by
    rw [adjoint_one_clm, (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).modulus_eq,
      one_pow]
  have hconj :
      (1 : H →L[ℂ] H) ∘L ((T†).modulus ^ (2 * (1 - (0 : ℝ)))) ∘L (1 : H →L[ℂ] H)† =
        (T†).modulus ^ (2 : ℝ) := by
    rw [adjoint_one_clm, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      one_mul, mul_one]
    norm_num
  have hgm : opGeometricMean ((T†).modulus ^ (2 : ℝ)) (1 : H →L[ℂ] H) = (T†).modulus := by
    have hid : cfc id (T†).modulus = (T†).modulus :=
      cfc_id ℝ (T†).modulus (T†).isSelfAdjoint_modulus
    have hsq : (T†).modulus ^ (2 : ℝ) = cfc (fun x : ℝ ↦ x ^ 2) (T†).modulus := by
      rw [rpow_two_eq_sq (T†).modulus_nonneg]
      conv_lhs => rw [← hid]
      exact cfc_sq_eq (T†).isSelfAdjoint_modulus continuousOn_id
    rw [hsq]
    exact (opGeometricMean_cfc_sq_one (T†).modulus_nonneg continuousOn_id fun x hx ↦ hx).trans hid
  have hT1 : T.modulus ^ (1 + (0 : ℝ)) = T.modulus := by
    rw [add_zero, CFC.rpow_one _ T.modulus_nonneg]
  rw [hL, hconj, h1mod, hgm, hT1, add_comm] at h
  exact h

end ProductUpperBounds

/-! ### Part B: Kittaneh's Inequalities and Explicit Refinement -/

section KittanehComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Kittaneh's six-operator numerical radius inequality proved directly from the generalized mixed
Schwarz inequality and Young's inequality. -/
theorem kittaneh_numericalRadius_sum_triple_le (T₁ T₂ T₃ T₄ T₅ T₆ : H →L[ℂ] H) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (T₁ ∘L T₂ ∘L T₃ + T₄ ∘L T₅ ∘L T₆).numericalRadius ≤ (2⁻¹ : ℝ) *
      ‖T₁ ∘L ((T₂†).modulus ^ (2 * (1 - t))) ∘L T₁† + T₃† ∘L (T₂.modulus ^ (2 * t)) ∘L T₃ +
        T₄ ∘L ((T₅†).modulus ^ (2 * (1 - t))) ∘L T₄† +
        T₆† ∘L (T₅.modulus ^ (2 * t)) ∘L T₆‖ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hfg : ∀ u : ℝ, 0 ≤ u → u ^ t * u ^ (1 - t) = u :=
    fun u hu ↦ rpow_mul_one_sub_eq ht0 ht1 hu
  have htriple (A B C : H →L[ℂ] H) (x : H) :
      ‖⟪x, (A ∘L B ∘L C) x⟫_ℂ‖ ≤ (2⁻¹ : ℝ) *
        ((⟪x, (A ∘L ((B†).modulus ^ (2 * (1 - t))) ∘L A†) x⟫_ℂ).re +
          (⟪x, (C† ∘L (B.modulus ^ (2 * t)) ∘L C) x⟫_ℂ).re) := by
    have hinner : ‖⟪x, (A ∘L B ∘L C) x⟫_ℂ‖ = ‖⟪B (C x), (A†) x⟫_ℂ‖ := by
      rw [comp_apply, comp_apply, ← adjoint_inner_left, norm_inner_symm]
    have hms := norm_inner_le_of_generalizedMixedSchwarz B (rpow_continuousOn ht0)
      (rpow_continuousOn h1t) (fun u hu ↦ Real.rpow_nonneg hu t)
      (fun u hu ↦ Real.rpow_nonneg hu (1 - t)) hfg (C x) ((A†) x)
    have hfs : ContinuousOn (fun u : ℝ ↦ u ^ t) (spectrum ℝ B.modulus) :=
      (rpow_continuousOn ht0).mono (spectrum_subset_Ici_of_nonneg B.modulus_nonneg)
    have hgs : ContinuousOn (fun u : ℝ ↦ u ^ (1 - t)) (spectrum ℝ (B†).modulus) :=
      (rpow_continuousOn h1t).mono (spectrum_subset_Ici_of_nonneg (B†).modulus_nonneg)
    have hf_sa : (cfc (fun u : ℝ ↦ u ^ t) B.modulus)† = cfc (fun u : ℝ ↦ u ^ t) B.modulus :=
      IsSelfAdjoint.adjoint_eq (cfc_predicate _ B.modulus)
    have hg_sa :
        (cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus)† =
          cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus :=
      IsSelfAdjoint.adjoint_eq (cfc_predicate _ (B†).modulus)
    have hfsq :
        ‖cfc (fun u : ℝ ↦ u ^ t) B.modulus (C x)‖ ^ 2 =
          (⟪x, (C† ∘L (B.modulus ^ (2 * t)) ∘L C) x⟫_ℂ).re := by
      have hpow : cfc (fun u : ℝ ↦ u ^ t) B.modulus ^ 2 = B.modulus ^ (2 * t) := by
        rw [cfc_sq_eq B.isSelfAdjoint_modulus hfs]
        have hcongr : cfc (fun u : ℝ ↦ (u ^ t) ^ 2) B.modulus =
            cfc (fun u : ℝ ↦ u ^ (2 * t)) B.modulus := by
          refine cfc_congr fun u hu ↦ ?_
          have hu0 : 0 ≤ u := spectrum_nonneg_of_nonneg B.modulus_nonneg hu
          rw [← Real.rpow_natCast (u ^ t) 2, ← Real.rpow_mul hu0, mul_comm t]
          norm_num
        rw [hcongr, cfc_rpow_eq_rpow B.modulus_nonneg (by positivity)]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
        ← adjoint_inner_right (cfc (fun u : ℝ ↦ u ^ t) B.modulus), hf_sa]
      have hcomp : cfc (fun u : ℝ ↦ u ^ t) B.modulus (cfc (fun u : ℝ ↦ u ^ t) B.modulus (C x)) =
          (B.modulus ^ (2 * t)) (C x) := by
        rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_two, hpow]
      rw [hcomp, ← comp_apply (B.modulus ^ (2 * t)), ← adjoint_inner_right C, ← comp_apply (C†)]
    have hgsq :
        ‖cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus ((A†) x)‖ ^ 2 =
          (⟪x, (A ∘L ((B†).modulus ^ (2 * (1 - t))) ∘L A†) x⟫_ℂ).re := by
      have hpow :
          cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus ^ 2 = (B†).modulus ^ (2 * (1 - t)) := by
        rw [cfc_sq_eq (B†).isSelfAdjoint_modulus hgs]
        have hcongr : cfc (fun u : ℝ ↦ (u ^ (1 - t)) ^ 2) (B†).modulus =
            cfc (fun u : ℝ ↦ u ^ (2 * (1 - t))) (B†).modulus := by
          refine cfc_congr fun u hu ↦ ?_
          have hu0 : 0 ≤ u := spectrum_nonneg_of_nonneg (B†).modulus_nonneg hu
          rw [← Real.rpow_natCast (u ^ (1 - t)) 2, ← Real.rpow_mul hu0, mul_comm (1 - t)]
          norm_num
        rw [hcongr, cfc_rpow_eq_rpow (B†).modulus_nonneg (by linarith)]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
        ← adjoint_inner_right (cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus), hg_sa]
      have hcomp :
          cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus
              (cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus ((A†) x)) =
            ((B†).modulus ^ (2 * (1 - t))) ((A†) x) := by
        rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_two, hpow]
      rw [hcomp, ← comp_apply ((B†).modulus ^ (2 * (1 - t))), ← adjoint_inner_right (A†),
        adjoint_adjoint, ← comp_apply A]
    have hyoung :
        ‖cfc (fun u : ℝ ↦ u ^ t) B.modulus (C x)‖ *
            ‖cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus ((A†) x)‖ ≤
          (2⁻¹ : ℝ) *
            ((⟪x, (A ∘L ((B†).modulus ^ (2 * (1 - t))) ∘L A†) x⟫_ℂ).re +
              (⟪x, (C† ∘L (B.modulus ^ (2 * t)) ∘L C) x⟫_ℂ).re) := by
      nlinarith [sq_nonneg (‖cfc (fun u : ℝ ↦ u ^ t) B.modulus (C x)‖ -
        ‖cfc (fun u : ℝ ↦ u ^ (1 - t)) (B†).modulus ((A†) x)‖), hfsq, hgsq]
    rw [hinner]
    exact hms.trans hyoung
  set M := T₁ ∘L ((T₂†).modulus ^ (2 * (1 - t))) ∘L T₁† + T₃† ∘L (T₂.modulus ^ (2 * t)) ∘L T₃ +
    T₄ ∘L ((T₅†).modulus ^ (2 * (1 - t))) ∘L T₄† + T₆† ∘L (T₅.modulus ^ (2 * t)) ∘L T₆
  rw [numericalRadius_le_iff (by positivity)]
  intro x hx
  have h1 := htriple T₁ T₂ T₃ x
  have h2 := htriple T₄ T₅ T₆ x
  have hsum_re :
      (⟪x, (T₁ ∘L ((T₂†).modulus ^ (2 * (1 - t))) ∘L T₁†) x⟫_ℂ).re +
          (⟪x, (T₃† ∘L (T₂.modulus ^ (2 * t)) ∘L T₃) x⟫_ℂ).re +
          ((⟪x, (T₄ ∘L ((T₅†).modulus ^ (2 * (1 - t))) ∘L T₄†) x⟫_ℂ).re +
            (⟪x, (T₆† ∘L (T₅.modulus ^ (2 * t)) ∘L T₆) x⟫_ℂ).re) =
        (⟪x, M x⟫_ℂ).re := by
    simp only [M, add_apply, inner_add_right, Complex.add_re]
    ring
  calc
    ‖⟪x, (T₁ ∘L T₂ ∘L T₃ + T₄ ∘L T₅ ∘L T₆) x⟫_ℂ‖
        = ‖⟪x, (T₁ ∘L T₂ ∘L T₃) x⟫_ℂ + ⟪x, (T₄ ∘L T₅ ∘L T₆) x⟫_ℂ‖ := by
          rw [add_apply, inner_add_right]
    _ ≤ ‖⟪x, (T₁ ∘L T₂ ∘L T₃) x⟫_ℂ‖ + ‖⟪x, (T₄ ∘L T₅ ∘L T₆) x⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (2⁻¹ : ℝ) * (⟪x, M x⟫_ℂ).re := by linarith [h1, h2, hsum_re]
    _ ≤ (2⁻¹ : ℝ) * ‖⟪x, M x⟫_ℂ‖ := by gcongr; exact Complex.re_le_norm _
    _ ≤ (2⁻¹ : ℝ) * (‖x‖ * ‖M x‖) := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ (2⁻¹ : ℝ) * (‖x‖ * (‖M‖ * ‖x‖)) := by gcongr; exact M.le_opNorm x
    _ = (2⁻¹ : ℝ) * ‖M‖ := by rw [hx, mul_one, one_mul]

/-- Kittaneh's product bound `\omega(ST) \le \frac{1}{2}\|S |T^*|^{2(1-t)} S^* + |T|^{2t}\|`. -/
theorem kittaneh_numericalRadius_comp_rpow_le (S T : H →L[ℂ] H) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (S ∘L T).numericalRadius ≤ (2⁻¹ : ℝ) *
      ‖S ∘L ((T†).modulus ^ (2 * (1 - t))) ∘L S† + T.modulus ^ (2 * t)‖ := by
  have h := kittaneh_numericalRadius_sum_triple_le S T 1 0 0 0 ht0 ht1
  rw [adjoint_one_clm] at h
  simpa only [one_def, comp_id, id_comp, zero_comp, comp_zero, add_zero] using h

/-- Kittaneh's squared-modulus product bound `\omega(ST) \le \frac{1}{2}\||S^*|^2 + |T|^2\|`. -/
theorem kittaneh_numericalRadius_comp_sq_le (S T : H →L[ℂ] H) :
    (S ∘L T).numericalRadius ≤ (2⁻¹ : ℝ) * ‖(S†).modulus ^ 2 + T.modulus ^ 2‖ := by
  have h := kittaneh_numericalRadius_sum_triple_le S 1 T 0 0 0 zero_le_one le_rfl
  have h1 : (1 : H →L[ℂ] H).modulus = 1 :=
    (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).modulus_eq
  have h1p0 : (1 : H →L[ℂ] H) ^ (2 * (1 - (1 : ℝ))) = 1 := by
    rw [show (2 * (1 - (1 : ℝ)) : ℝ) = 0 by norm_num]
    exact CFC.rpow_zero _ zero_le_one
  have h1p2 : (1 : H →L[ℂ] H) ^ (2 * (1 : ℝ)) = 1 := by
    rw [show (2 * (1 : ℝ) : ℝ) = 2 by norm_num, rpow_two_eq_sq zero_le_one, one_pow]
  rw [adjoint_one_clm, h1, h1p0, h1p2] at h
  simpa only [one_def, comp_id, id_comp, zero_comp, comp_zero, add_zero,
    ← adjoint_modulus_sq_eq S, ← modulus_sq_eq T] using h

/-- Averaged Kittaneh bound `\omega(ST) \le \frac{1}{4}\|...\| + \frac{1}{4}\|...\|`. -/
theorem kittaneh_numericalRadius_avg_le (S T : H →L[ℂ] H) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (S ∘L T).numericalRadius ≤
      (4⁻¹ : ℝ) * ‖S ∘L ((T†).modulus ^ (2 * (1 - t))) ∘L S† + T.modulus ^ (2 * t)‖ +
        (4⁻¹ : ℝ) * ‖(S†).modulus ^ 2 + T.modulus ^ 2‖ := by
  have h1 := kittaneh_numericalRadius_comp_rpow_le S T ht0 ht1
  have h2 := kittaneh_numericalRadius_comp_sq_le S T
  linarith

/-- Explicit refinement showing the geometric-mean upper bound in `cor_numericalRadius_comp_rpow_le`
is at most the averaged Kittaneh upper bound in `kittaneh_numericalRadius_avg_le`. -/
theorem numericalRadius_comp_rpow_refinement_le (S T : H →L[ℂ] H) {t : ℝ}
    (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    (2⁻¹ : ℝ) *
        ‖opGeometricMean (S ∘L ((T†).modulus ^ (2 * (1 - t))) ∘L S†) ((S†).modulus ^ 2) +
          T.modulus ^ (1 + t)‖ ≤
      (4⁻¹ : ℝ) * ‖S ∘L ((T†).modulus ^ (2 * (1 - t))) ∘L S† + T.modulus ^ (2 * t)‖ +
        (4⁻¹ : ℝ) * ‖(S†).modulus ^ 2 + T.modulus ^ 2‖ := by
  set A₁ := S ∘L ((T†).modulus ^ (2 * (1 - t))) ∘L S†
  set B₁ := (S†).modulus ^ 2
  set A₂ := T.modulus ^ (2 * t)
  set B₂ := T.modulus ^ 2
  have hA₁ : 0 ≤ A₁ := by
    have h := ContinuousLinearMap.conj_le_conj_of_le
      (CFC.rpow_nonneg : 0 ≤ (T†).modulus ^ (2 * (1 - t))) (S†)
    simpa only [comp_zero, zero_comp, adjoint_adjoint] using h
  have hB₁ : 0 ≤ B₁ := by
    rw [show B₁ = (S†).modulus ^ 2 from rfl, adjoint_modulus_sq_eq]
    exact nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_self_comp_adjoint S)
  have hA₂ : 0 ≤ A₂ := CFC.rpow_nonneg
  have hB₂ : 0 ≤ B₂ := by
    rw [show B₂ = T.modulus ^ 2 from rfl, modulus_sq_eq]
    exact nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  have hT_gm : T.modulus ^ (1 + t) = opGeometricMean A₂ B₂ := by
    have hcomm : Commute A₂ (T.modulus ^ (2 : ℝ)) := by
      rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      dsimp [A₂]
      rw [← rpow_add_of_nonneg T.modulus_nonneg (by positivity) zero_le_two,
        ← rpow_add_of_nonneg T.modulus_nonneg zero_le_two (by positivity), add_comm]
    rw [show B₂ = T.modulus ^ (2 : ℝ) from (rpow_two_eq_sq T.modulus_nonneg).symm,
      opGeometricMean_def, weightedGeometricMean_eq_rpow_comp_rpow_of_commute
        ⟨by norm_num, by norm_num⟩ hA₂ CFC.rpow_nonneg hcomm]
    dsimp [A₂]
    rw [CFC.rpow_rpow_of_exponent_nonneg T.modulus (2 * t) (1 - (2⁻¹ : ℝ)) (by positivity)
        (by norm_num) T.modulus_nonneg,
      CFC.rpow_rpow_of_exponent_nonneg T.modulus 2 (2⁻¹ : ℝ) zero_le_two (by norm_num)
        T.modulus_nonneg,
      ← rpow_add_of_nonneg T.modulus_nonneg (by positivity) (by norm_num)]
    congr 1
    ring
  have hgm_add :
      opGeometricMean A₁ B₁ + T.modulus ^ (1 + t) ≤ opGeometricMean (A₁ + A₂) (B₁ + B₂) := by
    rw [hT_gm, opGeometricMean_def, opGeometricMean_def, opGeometricMean_def]
    exact weightedGeometricMean_add_weightedGeometricMean_le ⟨by norm_num, by norm_num⟩
      hA₁ hB₁ hA₂ hB₂
  have hgm_am :
      opGeometricMean (A₁ + A₂) (B₁ + B₂) ≤ weightedArithmeticMean (2⁻¹ : ℝ) (A₁ + A₂) (B₁ + B₂) :=
    opGeometricMean_le_weightedArithmeticMean_half (add_nonneg hA₁ hA₂) (add_nonneg hB₁ hB₂)
  have h_le :
      opGeometricMean A₁ B₁ + T.modulus ^ (1 + t) ≤
        ((2⁻¹ : ℝ) : ℂ) • ((A₁ + A₂) + (B₁ + B₂)) := by
    refine hgm_add.trans (hgm_am.trans_eq ?_)
    rw [weightedArithmeticMean_def]
    have hhalf : (1 - (2⁻¹ : ℝ) : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf, ← smul_add]
    rfl
  have h_nn : 0 ≤ opGeometricMean A₁ B₁ + T.modulus ^ (1 + t) := by
    rw [hT_gm]
    exact add_nonneg (opGeometricMean_nonneg A₁ B₁) (opGeometricMean_nonneg A₂ B₂)
  have hnorm :
      ‖opGeometricMean A₁ B₁ + T.modulus ^ (1 + t)‖ ≤
        (2⁻¹ : ℝ) * (‖A₁ + A₂‖ + ‖B₁ + B₂‖) := by
    calc
      ‖opGeometricMean A₁ B₁ + T.modulus ^ (1 + t)‖
          ≤ ‖((2⁻¹ : ℝ) : ℂ) • ((A₁ + A₂) + (B₁ + B₂))‖ :=
        norm_le_norm_of_nonneg_le h_nn h_le
      _ = (2⁻¹ : ℝ) * ‖(A₁ + A₂) + (B₁ + B₂)‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2⁻¹ : ℝ) * (‖A₁ + A₂‖ + ‖B₁ + B₂‖) := by
        gcongr
        exact norm_add_le _ _
  linarith

end KittanehComparison

/-! ### Part C: `(α, β)`-Normal and Hyponormal Lower Bounds -/

section AlphaBetaNormalLowerBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma re_inner_realPart_sq_add_imaginaryPart_sq (T : H →L[ℂ] H) (x : H) :
    ‖(ℜ T : H →L[ℂ] H) x‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H) x‖ ^ 2 =
      (2⁻¹ : ℝ) * (‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2) := by
  have hlhs :
      (⟪x, ((ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2) x⟫_ℂ).re =
        ‖(ℜ T : H →L[ℂ] H) x‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H) x‖ ^ 2 := by
    rw [add_apply, inner_add_right, Complex.add_re, pow_two, pow_two,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_apply, comp_apply,
      ← adjoint_inner_left (ℜ T : H →L[ℂ] H), (ℜ T).2.adjoint_eq,
      ← adjoint_inner_left (ℑ T : H →L[ℂ] H), (ℑ T).2.adjoint_eq,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
      ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hrhs :
      (⟪x, (((2⁻¹ : ℝ) : ℂ) • (T.modulus ^ 2 + (T†).modulus ^ 2)) x⟫_ℂ).re =
        (2⁻¹ : ℝ) * (‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2) := by
    rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_apply, inner_add_right, Complex.add_re,
      re_inner_modulus_sq, re_inner_adjoint_modulus_sq]
  rw [← hlhs, ← hrhs, realPart_sq_add_imaginaryPart_sq_modulus]

private lemma mul_norm_sq_le_two_mul_realPart_sq_add_imaginaryPart_sq {α : ℝ} {T : H →L[ℂ] H}
    (hlow : ((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2) :
    (1 + α ^ 2) * ‖T‖ ^ 2 ≤ 2 * (‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2) := by
  have hpoint : ∀ x : H,
      (1 + α ^ 2) * ‖T x‖ ^ 2 ≤
        2 * (‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2) * ‖x‖ ^ 2 := by
    intro x
    have hlow_x := ContinuousLinearMap.re_inner_right_le_of_le hlow x
    rw [RCLike.re_to_complex, RCLike.re_to_complex, smul_apply, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_inner_modulus_sq, re_inner_adjoint_modulus_sq] at hlow_x
    have hnorm_sum :
        ‖(ℜ T : H →L[ℂ] H) x‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H) x‖ ^ 2 ≤
          (‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2) * ‖x‖ ^ 2 := by
      have h1 : ‖(ℜ T : H →L[ℂ] H) x‖ ^ 2 ≤ ‖(ℜ T : H →L[ℂ] H)‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((ℜ T : H →L[ℂ] H).le_opNorm x) 2
      have h2 : ‖(ℑ T : H →L[ℂ] H) x‖ ^ 2 ≤ ‖(ℑ T : H →L[ℂ] H)‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((ℑ T : H →L[ℂ] H).le_opNorm x) 2
      linarith
    have hid := re_inner_realPart_sq_add_imaginaryPart_sq T x
    nlinarith
  set M := Real.sqrt (2 * (‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = 2 * (‖(ℜ T : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ T : H →L[ℂ] H)‖ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hscaled : ‖(Real.sqrt (1 + α ^ 2) : ℂ) • T‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : (Real.sqrt (1 + α ^ 2) * ‖T x‖) ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hM_sq]
      exact hpoint x
    exact le_of_sq_le_sq hsq (mul_nonneg hM_nn (norm_nonneg x))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hscaled
  have hsq : (Real.sqrt (1 + α ^ 2) * ‖T‖) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg T)) hscaled 2
  rw [mul_pow, Real.sq_sqrt (by positivity), hM_sq] at hsq
  exact hsq

private lemma sqrt_one_add_sq_half_norm_le_numericalRadius {α : ℝ} {T : H →L[ℂ] H}
    (hlow : ((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2) :
    Real.sqrt (1 + α ^ 2) * (2⁻¹ * ‖T‖) ≤ T.numericalRadius := by
  have hquad := mul_norm_sq_le_two_mul_realPart_sq_add_imaginaryPart_sq hlow
  have hrad := norm_opRealPart_sq_add_opImagPart_sq_le T
  have hsq : (Real.sqrt (1 + α ^ 2) * (2⁻¹ * ‖T‖)) ^ 2 ≤ T.numericalRadius ^ 2 := by
    have h1 : (Real.sqrt (1 + α ^ 2) * (2⁻¹ * ‖T‖)) ^ 2 = 4⁻¹ * ((1 + α ^ 2) * ‖T‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [h1]
    nlinarith
  exact le_of_sq_le_sq hsq T.numericalRadius_nonneg

/-- Numerical radius lower bound for `(α, β)`-normal operators:
`\max\{\sqrt{1 + \beta^{-2}}, \sqrt{1 + \alpha^2}\} \cdot \frac{1}{2}\|T\| \le \omega(T)`. -/
theorem thm_alphaBetaNormal_numericalRadius_lower {α β : ℝ} {T : H →L[ℂ] H}
    (hT : AlphaBetaNormal α β T) :
    max (Real.sqrt (1 + β⁻¹ ^ 2)) (Real.sqrt (1 + α ^ 2)) * (2⁻¹ * ‖T‖) ≤ T.numericalRadius := by
  rw [max_mul_of_nonneg _ _ (by positivity), max_le_iff]
  refine ⟨?_, sqrt_one_add_sq_half_norm_le_numericalRadius hT.lower⟩
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hT.one_le
  have hup_adj : ((β⁻¹ ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2) ≤ ((T†)†).modulus ^ 2 := by
    rw [adjoint_adjoint]
    have hup := ContinuousLinearMap.re_inner_right_le_of_le hT.upper
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    have hsa1 : IsSelfAdjoint (T.modulus ^ 2) := by
      rw [modulus_sq_eq]
      exact (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint
    have hsa2 : IsSelfAdjoint ((T†).modulus ^ 2) := by
      rw [adjoint_modulus_sq_eq]
      exact (ContinuousLinearMap.isPositive_self_comp_adjoint T).isSelfAdjoint
    refine ⟨?_, fun x ↦ ?_⟩
    · change (T.modulus ^ 2 - ((β⁻¹ ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2))† = _
      rw [map_sub, adjoint_smul_clm, Complex.star_def, Complex.conj_ofReal,
        hsa1.adjoint_eq, hsa2.adjoint_eq]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      have hx := hup x
      rw [RCLike.re_to_complex, RCLike.re_to_complex, smul_apply, inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx
      have hdiv :
          β⁻¹ ^ 2 * (⟪x, ((T†).modulus ^ 2) x⟫_ℂ).re ≤ (⟪x, (T.modulus ^ 2) x⟫_ℂ).re := by
        calc
          β⁻¹ ^ 2 * (⟪x, ((T†).modulus ^ 2) x⟫_ℂ).re
              ≤ β⁻¹ ^ 2 * (β ^ 2 * (⟪x, (T.modulus ^ 2) x⟫_ℂ).re) := by gcongr
          _ = (⟪x, (T.modulus ^ 2) x⟫_ℂ).re := by field_simp [hβ.ne']
      have hsym1 : (⟪(T.modulus ^ 2) x, x⟫_ℂ).re = (⟪x, (T.modulus ^ 2) x⟫_ℂ).re := by
        simpa only [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) ((T.modulus ^ 2) x) x
      have hsym2 :
          (⟪((T†).modulus ^ 2) x, x⟫_ℂ).re = (⟪x, ((T†).modulus ^ 2) x⟫_ℂ).re := by
        simpa only [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) (((T†).modulus ^ 2) x) x
      rw [sub_apply, smul_apply, inner_sub_left, RCLike.re_to_complex, Complex.sub_re,
        inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hsym1, hsym2]
      linarith
  have hadj_bound := sqrt_one_add_sq_half_norm_le_numericalRadius hup_adj
  rwa [adjoint.norm_map, numericalRadius_adjoint] at hadj_bound

/-- Scalar lower bound `1 \le \max\{\sqrt{1 + \beta^{-2}}, \sqrt{1 + \alpha^2}\}`. -/
theorem one_le_max_sqrt_one_add_inv_sq_sqrt_one_add_sq {α β : ℝ} :
    1 ≤ max (Real.sqrt (1 + β⁻¹ ^ 2)) (Real.sqrt (1 + α ^ 2)) := by
  refine le_trans ?_ (le_max_right _ _)
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + α ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg α])

/-- Half-norm lower bound `\frac{1}{2}\|T\| \le \omega(T)` (`\eqref{eq_1/2norm}`), derived
specifically from `\eqref{22}` (`thm_alphaBetaNormal_numericalRadius_lower`) for `(α, β)`-normal
operators. -/
theorem cor_alphaBetaNormal_half_norm_le_numericalRadius {α β : ℝ} {T : H →L[ℂ] H}
    (hT : AlphaBetaNormal α β T) :
    2⁻¹ * ‖T‖ ≤ T.numericalRadius := by
  calc
    2⁻¹ * ‖T‖ = 1 * (2⁻¹ * ‖T‖) := (one_mul _).symm
    _ ≤ max (Real.sqrt (1 + β⁻¹ ^ 2)) (Real.sqrt (1 + α ^ 2)) * (2⁻¹ * ‖T‖) := by
      gcongr
      exact one_le_max_sqrt_one_add_inv_sq_sqrt_one_add_sq
    _ ≤ T.numericalRadius := thm_alphaBetaNormal_numericalRadius_lower hT

omit [CompleteSpace H] in
/-- Half-norm lower bound `\frac{1}{2}\|T\| \le \omega(T)` (`\eqref{eq_1/2norm}`) for general
bounded linear operators. -/
theorem half_norm_le_numericalRadius (T : H →L[ℂ] H) :
    2⁻¹ * ‖T‖ ≤ T.numericalRadius := by
  rw [← div_eq_inv_mul]
  exact T.half_opNorm_le_numericalRadius

/-- Hyponormal lower bound `\frac{\|T\|}{\sqrt{2}} \le \omega(T)` when `|T|^2 \le |T^*|^2`. -/
theorem cor_hyponormal_norm_div_sqrt_two_le_numericalRadius {T : H →L[ℂ] H}
    (hT : T.modulus ^ 2 ≤ (T†).modulus ^ 2) :
    ‖T‖ / Real.sqrt 2 ≤ T.numericalRadius := by
  have hlow : ((1 ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2 := by
    simpa only [one_pow, Complex.ofReal_one, one_smul] using hT
  have hbound := sqrt_one_add_sq_half_norm_le_numericalRadius hlow
  have heq : Real.sqrt (1 + (1 : ℝ) ^ 2) * (2⁻¹ * ‖T‖) = ‖T‖ / Real.sqrt 2 := by
    norm_num
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [hsq]
  rwa [heq] at hbound

/-- Corrected Dragomir–Moslehian inequality for `(α, β)`-normal operators:
`(1 + \alpha^2) \|T\|^2 \le \frac{1}{2}(\|T + T^*\|^2 + \|T - T^*\|^2)`. -/
theorem rem_dragomirMoslehian_corrected {α β : ℝ} {T : H →L[ℂ] H}
    (hT : AlphaBetaNormal α β T) :
    (1 + α ^ 2) * ‖T‖ ^ 2 ≤ 2⁻¹ * (‖T + T†‖ ^ 2 + ‖T - T†‖ ^ 2) := by
  have hquad := mul_norm_sq_le_two_mul_realPart_sq_add_imaginaryPart_sq hT.lower
  have hR : ‖(ℜ T : H →L[ℂ] H)‖ = 2⁻¹ * ‖T + T†‖ := by
    rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, norm_smul,
      show ‖(1 / 2 : ℂ)‖ = 2⁻¹ by norm_num]
  have hI : ‖(ℑ T : H →L[ℂ] H)‖ = 2⁻¹ * ‖T - T†‖ := by
    rw [PaperLib.ContinuousLinearMap.imaginaryPart_eq_neg_I_div_two_sub_adjoint, norm_smul,
      show ‖-(Complex.I / 2)‖ = 2⁻¹ by simp]
  rw [hR, hI] at hquad
  nlinarith

end AlphaBetaNormalLowerBounds

end Papers.arxiv_2212_06382

end
