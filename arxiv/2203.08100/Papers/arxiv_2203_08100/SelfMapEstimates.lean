module

public import Papers.arxiv_2203_08100.PointwiseBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Weighted Set Invariance for the Linearized Operator (`arXiv:2203.08100`, Section 3)

Weighted `L^∞` and `C¹` invariance of `X_α × Y_{β, 1} × Y_{β, 2}` under the linearized transport
operator `Φ(v, R̄, S̄) = (u, R, S)` (`\eqref{R-es}`–`\eqref{a2-con}`) from Yuusuke Sugiyama,
*Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case*
(`arXiv:2203.08100`, `main.tex` lines 472–639).

## Main declarations

* `Papers.arxiv_2203_08100.phiRS_in_setY`: weighted `L^∞` and `C¹` bounds `\eqref{R-es}`,
  `\eqref{S-es}`, `\eqref{w-es}`, `\eqref{v-es}`, and `\eqref{rst-es}` showing
  `(phiR, phiS) ∈ Y_{β, 1} × Y_{β, 2}` for sufficiently small `T > 0`.
* `Papers.arxiv_2203_08100.phiU_in_setX`: weighted bounds `\eqref{u-es}` and `\eqref{a2-con}`
  showing `phiU ∈ X_α` for sufficiently small `T > 0`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 490–575 (`\eqref{R-es}`–`\eqref{rst-es}`): `phiRS_in_setY`.
  * Lines 576–639 (`\eqref{u-es}`–`\eqref{a2-con}`): `phiU_in_setX`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

section InvarianceEstimates

private lemma exists_pos_rpow_one_add_le_two {c p : ℝ} (_hc : 0 ≤ c) (hp : 0 ≤ p) :
    ∃ δ > 0, ∀ T ∈ Set.Ioc 0 δ, (1 + c * T) ^ p ≤ 2 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + c * t) ^ p) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hp)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 : ℝ) zero_lt_one
  refine ⟨δ / 2, half_pos hδ, fun T hT ↦ ?_⟩
  have hdist : dist T 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hT.1]; linarith [hT.2]
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  have h0 : (1 + c * (0 : ℝ)) ^ p = 1 := by simp
  linarith [hclose.2]

private lemma charCurve_weight_le_two {T a α A₀ A₁ A₂ p δ : ℝ} {v : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a)
    (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hp : 0 ≤ p)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hT_p : ∀ T' ∈ Set.Ioc 0 δ, (1 + A₁ ^ a * T') ^ p ≤ 2) (hT_δ : T ≤ δ)
    {sign s t : ℝ} (hsign : |sign| ≤ 1) (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    japaneseBracket x ^ p ≤ 2 * japaneseBracket (charCurve T a sign v s t x) ^ p := by
  have hex := abs_charCurve_sub_le ha hA₀ hA₂ hv_cd hv_bnd hv_grad hs ht x (sign := sign)
  have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hA1_pos : 0 < A₁ := lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α)))
    ((hv_bnd t ht x).1.trans (hv_bnd t ht x).2)
  have hdiff : |charCurve T a sign v s t x - x| ≤ A₁ ^ a * T := by
    calc |charCurve T a sign v s t x - x| ≤ |sign| * A₁ ^ a * |t - s| := hex
      _ ≤ 1 * A₁ ^ a * T := mul_le_mul
          (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA1_pos.le a))
          hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA1_pos.le a))
      _ = A₁ ^ a * T := by ring
  have h1 : 1 + |x - charCurve T a sign v s t x| ≤ 1 + A₁ ^ a * T := by
    rw [abs_sub_comm]; linarith
  refine (japaneseBracket_rpow_le_two_mul hp ?_).1
  exact (Real.rpow_le_rpow (by positivity) h1 hp).trans (hT_p T ⟨hT, hT_δ⟩)

/-- **Riemann-component invariance (`\eqref{R-es}`–`\eqref{rst-es}`)** (`main.tex` lines 490–575):
for sufficiently small `T > 0` depending only on `(a, α, β, A₀, A₁, A₂, A₃, A₄, CF)`,
`(phiR, phiS) ∈ Y_{β, 1} × Y_{β, 2}` whenever `(v, Rbar, Sbar) ∈ X_α × Y_{β, 1} × Y_{β, 2}`. -/
theorem phiRS_in_setY {a α β A₀ A₁ A₂ A₃ A₄ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hCF : 0 < CF)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1)) :
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T₁ > 0, ∀ T ∈ Set.Ioc 0 T₁, ∀ {v Rbar Sbar : ℝ × ℝ → ℝ},
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ v →
      InSetY T a α β A₃ A₄ A₅ R₀ Rbar →
      InSetY T a α β A₃ A₄ A₅ S₀ Sbar →
      InSetY T a α β A₃ A₄ A₅ R₀ (phiR T a F R₀ v Rbar Sbar) ∧
      InSetY T a α β A₃ A₄ A₅ S₀ (phiS T a F S₀ v Rbar Sbar) := by
  intro A₅
  have hA₅_pos : 0 < A₅ := chosenA5_pos ha hA₀ hA₁ hA₃ hA₄ hCF
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hγ_nn : 0 ≤ gammaExp a α := gammaExp_nonneg hα
  have hA1a_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg hA₁.le a
  obtain ⟨δ₁, hδ₁, hT_β⟩ := exists_pos_rpow_one_add_le_two hA1a_nn hβ_nn
  obtain ⟨δ₂, hδ₂, hT_γ⟩ := exists_pos_rpow_one_add_le_two hA1a_nn hγ_nn
  let Kr : ℝ := a * A₃ ^ 2 / A₀ + CF * A₃
  let Kx : ℝ := a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + 2 * a * A₃ * A₄ / A₀ +
    (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) + CF * A₄
  have hKr_nn : 0 ≤ Kr := by positivity
  have hKx_nn : 0 ≤ Kx := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T₁ : ℝ := min 1 (min δ₁ (min δ₂ (min (Real.log 2 / (a * A₂ / A₀ + 1))
    (min ((A₃ / 2) / (2 * Kr + 1)) ((A₄ / 2) / (4 * Kx + 1))))))
  refine ⟨T₁, by positivity, fun T hT {v Rbar Sbar} hv hRbar hSbar ↦ ?_⟩
  have hT_pos : 0 < T := hT.1
  have hT_δ₁ : T ≤ δ₁ := hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_δ₂ : T ≤ δ₂ :=
    hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hT_log : a * A₂ / A₀ * T ≤ Real.log 2 := by
    have h1 : T ≤ Real.log 2 / (a * A₂ / A₀ + 1) := hT.2.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have hmul := (le_div_iff₀ (by positivity : 0 < a * A₂ / A₀ + 1)).mp h1
    nlinarith
  have hT_Kr : 2 * Kr * T ≤ A₃ / 2 := by
    have h1 : T ≤ (A₃ / 2) / (2 * Kr + 1) := hT.2.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * Kr + 1)).mp h1
    nlinarith
  have hT_Kx : 4 * Kx * T ≤ A₄ / 2 := by
    have h1 : T ≤ (A₄ / 2) / (4 * Kx + 1) := hT.2.trans
      ((min_le_right 1 _).trans ((min_le_right δ₁ _).trans ((min_le_right δ₂ _).trans
        ((min_le_right (Real.log 2 / (a * A₂ / A₀ + 1)) _).trans
          (min_le_right ((A₃ / 2) / (2 * Kr + 1)) _)))))
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * Kx + 1)).mp h1
    nlinarith
  have hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hv.grad_alpha hA₂.le hαβ ht x
  have hv_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v).mp hv
  have hRbar_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar).mp hRbar
  have hSbar_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar).mp hSbar
  have hlin := phi_solves_linear_transport hT_pos ha hA₀ hA₂.le hv_prop.1 hv_prop.2.2.1 hv_grad
    hRbar_prop.1 hSbar_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin
  rcases hlin with ⟨hR_cd, hS_cd, _, hinit, hpde, hsp_deriv⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hdchar_le {sign : ℝ} (hsign : |sign| ≤ 1) {s t : ℝ} (hs : s ∈ Set.Icc 0 T)
      (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
      |deriv (fun y ↦ charCurve T a sign v s t y) x| ≤ 2 := by
    have hxd := (x_d_lm hT_pos ha hA₀ hA₂.le hv_prop.1 hv_prop.2.2.1 hv_grad hs ht x
      (sign := sign)).2.2.2
    have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hexp : |sign| * a * A₂ / A₀ * |t - s| ≤ Real.log 2 := by
      calc |sign| * a * A₂ / A₀ * |t - s| ≤ 1 * a * A₂ / A₀ * T := by gcongr
        _ = a * A₂ / A₀ * T := by ring
        _ ≤ Real.log 2 := hT_log
    exact hxd.trans ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_log two_pos))
  -- Bounds `|R| ≤ A₃ ⟨x⟩^(-β)` and `|S| ≤ A₃ ⟨x⟩^(-β)` (`\eqref{R-es}`, `\eqref{S-es}`)
  have hR_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |phiR T a F R₀ v Rbar Sbar (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) := by
    intro t ht x
    have hjb_cancel : japaneseBracket x ^ (-β) * japaneseBracket x ^ β = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have h0_le : japaneseBracket x ^ β * |R₀ (charMinus T a v 0 t x)| ≤ A₃ / 2 := by
      have hc := charCurve_weight_le_two hT_pos ha hA₀ hA₂.le hβ_nn hv_prop.1 hv_prop.2.2.1
        hv_grad hT_β hT_δ₁ (sign := -1) (by norm_num) h0_mem ht x
      rw [charMinus_def]
      calc japaneseBracket x ^ β * |R₀ (charCurve T a (-1) v 0 t x)|
          ≤ (2 * japaneseBracket (charCurve T a (-1) v 0 t x) ^ β) *
              |R₀ (charCurve T a (-1) v 0 t x)| := by gcongr
        _ = 2 * (japaneseBracket (charCurve T a (-1) v 0 t x) ^ β *
              |R₀ (charCurve T a (-1) v 0 t x)|) := by ring
        _ ≤ 2 * (A₃ / 4) := by
            gcongr; linarith [hRS₀_bnd (charCurve T a (-1) v 0 t x),
              mul_nonneg (japaneseBracket_rpow_nonneg (charCurve T a (-1) v 0 t x) β)
                (abs_nonneg (S₀ (charCurve T a (-1) v 0 t x)))]
        _ = A₃ / 2 := by ring
    have hint_le : japaneseBracket x ^ β *
        |∫ s in (0 : ℝ)..t, rhsN1L a F v Rbar Sbar (s, charMinus T a v s t x)| ≤ 2 * Kr * T := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖rhsN1L a F v Rbar Sbar (s, charMinus T a v s t x)‖ ≤
            2 * Kr * japaneseBracket x ^ (-β) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two hT_pos ha hA₀ hA₂.le hβ_nn hv_prop.1 hv_prop.2.2.1
          hv_grad hT_β hT_δ₁ (sign := -1) (by norm_num) hs_mem ht x
        rw [charMinus_def]
        have hw := (rhsNL_weighted_bound ha hαβ hA₀ hA₃ hCF hv hRbar hSbar hF_bnd hs_mem
          (charCurve T a (-1) v s t x)).1
        rw [Real.norm_eq_abs]
        have hmul_le : japaneseBracket x ^ β *
            |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)| ≤ 2 * Kr := by
          calc japaneseBracket x ^ β * |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)|
              ≤ (2 * japaneseBracket (charCurve T a (-1) v s t x) ^ β) *
                  |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)| := by gcongr
            _ = 2 * (japaneseBracket (charCurve T a (-1) v s t x) ^ β *
                  |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)|) := by ring
            _ ≤ 2 * Kr := by gcongr
        calc |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)|
            = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
                |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)| := by
              rw [hjb_cancel, one_mul]
          _ = (japaneseBracket x ^ β *
                |rhsN1L a F v Rbar Sbar (s, charCurve T a (-1) v s t x)|) *
                japaneseBracket x ^ (-β) := by ring
          _ ≤ (2 * Kr) * japaneseBracket x ^ (-β) :=
                mul_le_mul_of_nonneg_right hmul_le (japaneseBracket_rpow_nonneg x (-β))
          _ = 2 * Kr * japaneseBracket x ^ (-β) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ β *
              |∫ s in (0 : ℝ)..t, rhsN1L a F v Rbar Sbar (s, charMinus T a v s t x)|
          ≤ japaneseBracket x ^ β * (2 * Kr * japaneseBracket x ^ (-β) * t) :=
            mul_le_mul_of_nonneg_left hint (japaneseBracket_rpow_nonneg x β)
        _ = (2 * Kr * t) * (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) := by ring
        _ = 2 * Kr * t := by rw [hjb_cancel, mul_one]
        _ ≤ 2 * Kr * T := by gcongr; exact ht.2
    have htotal : japaneseBracket x ^ β * |phiR T a F R₀ v Rbar Sbar (t, x)| ≤ A₃ := by
      rw [phiR_def]
      calc japaneseBracket x ^ β *
              |R₀ (charMinus T a v 0 t x) +
                ∫ s in (0 : ℝ)..t, rhsN1L a F v Rbar Sbar (s, charMinus T a v s t x)|
          ≤ japaneseBracket x ^ β *
              (|R₀ (charMinus T a v 0 t x)| +
                |∫ s in (0 : ℝ)..t, rhsN1L a F v Rbar Sbar (s, charMinus T a v s t x)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (japaneseBracket_rpow_nonneg x β)
        _ = japaneseBracket x ^ β * |R₀ (charMinus T a v 0 t x)| +
              japaneseBracket x ^ β *
                |∫ s in (0 : ℝ)..t, rhsN1L a F v Rbar Sbar (s, charMinus T a v s t x)| := by ring
        _ ≤ A₃ / 2 + 2 * Kr * T := add_le_add h0_le hint_le
        _ ≤ A₃ := by linarith
    calc |phiR T a F R₀ v Rbar Sbar (t, x)|
        = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
            |phiR T a F R₀ v Rbar Sbar (t, x)| := by rw [hjb_cancel, one_mul]
      _ = (japaneseBracket x ^ β * |phiR T a F R₀ v Rbar Sbar (t, x)|) *
            japaneseBracket x ^ (-β) := by ring
      _ ≤ A₃ * japaneseBracket x ^ (-β) :=
            mul_le_mul_of_nonneg_right htotal (japaneseBracket_rpow_nonneg x (-β))
  have hS_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |phiS T a F S₀ v Rbar Sbar (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) := by
    intro t ht x
    have hjb_cancel : japaneseBracket x ^ (-β) * japaneseBracket x ^ β = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have h0_le : japaneseBracket x ^ β * |S₀ (charPlus T a v 0 t x)| ≤ A₃ / 2 := by
      have hc := charCurve_weight_le_two hT_pos ha hA₀ hA₂.le hβ_nn hv_prop.1 hv_prop.2.2.1
        hv_grad hT_β hT_δ₁ (sign := 1) (by norm_num) h0_mem ht x
      rw [charPlus_def]
      calc japaneseBracket x ^ β * |S₀ (charCurve T a 1 v 0 t x)|
          ≤ (2 * japaneseBracket (charCurve T a 1 v 0 t x) ^ β) *
              |S₀ (charCurve T a 1 v 0 t x)| := by gcongr
        _ = 2 * (japaneseBracket (charCurve T a 1 v 0 t x) ^ β *
              |S₀ (charCurve T a 1 v 0 t x)|) := by ring
        _ ≤ 2 * (A₃ / 4) := by
            gcongr; linarith [hRS₀_bnd (charCurve T a 1 v 0 t x),
              mul_nonneg (japaneseBracket_rpow_nonneg (charCurve T a 1 v 0 t x) β)
                (abs_nonneg (R₀ (charCurve T a 1 v 0 t x)))]
        _ = A₃ / 2 := by ring
    have hint_le : japaneseBracket x ^ β *
        |∫ s in (0 : ℝ)..t, rhsN2L a F v Rbar Sbar (s, charPlus T a v s t x)| ≤ 2 * Kr * T := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖rhsN2L a F v Rbar Sbar (s, charPlus T a v s t x)‖ ≤
            2 * Kr * japaneseBracket x ^ (-β) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two hT_pos ha hA₀ hA₂.le hβ_nn hv_prop.1 hv_prop.2.2.1
          hv_grad hT_β hT_δ₁ (sign := 1) (by norm_num) hs_mem ht x
        rw [charPlus_def]
        have hw := (rhsNL_weighted_bound ha hαβ hA₀ hA₃ hCF hv hRbar hSbar hF_bnd hs_mem
          (charCurve T a 1 v s t x)).2
        rw [Real.norm_eq_abs]
        have hmul_le : japaneseBracket x ^ β *
            |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)| ≤ 2 * Kr := by
          calc japaneseBracket x ^ β * |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)|
              ≤ (2 * japaneseBracket (charCurve T a 1 v s t x) ^ β) *
                  |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)| := by gcongr
            _ = 2 * (japaneseBracket (charCurve T a 1 v s t x) ^ β *
                  |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)|) := by ring
            _ ≤ 2 * Kr := by gcongr
        calc |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)|
            = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
                |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)| := by rw [hjb_cancel, one_mul]
          _ = (japaneseBracket x ^ β *
                |rhsN2L a F v Rbar Sbar (s, charCurve T a 1 v s t x)|) *
                japaneseBracket x ^ (-β) := by ring
          _ ≤ (2 * Kr) * japaneseBracket x ^ (-β) :=
                mul_le_mul_of_nonneg_right hmul_le (japaneseBracket_rpow_nonneg x (-β))
          _ = 2 * Kr * japaneseBracket x ^ (-β) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ β *
              |∫ s in (0 : ℝ)..t, rhsN2L a F v Rbar Sbar (s, charPlus T a v s t x)|
          ≤ japaneseBracket x ^ β * (2 * Kr * japaneseBracket x ^ (-β) * t) :=
            mul_le_mul_of_nonneg_left hint (japaneseBracket_rpow_nonneg x β)
        _ = (2 * Kr * t) * (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) := by ring
        _ = 2 * Kr * t := by rw [hjb_cancel, mul_one]
        _ ≤ 2 * Kr * T := by gcongr; exact ht.2
    have htotal : japaneseBracket x ^ β * |phiS T a F S₀ v Rbar Sbar (t, x)| ≤ A₃ := by
      rw [phiS_def]
      calc japaneseBracket x ^ β *
              |S₀ (charPlus T a v 0 t x) +
                ∫ s in (0 : ℝ)..t, rhsN2L a F v Rbar Sbar (s, charPlus T a v s t x)|
          ≤ japaneseBracket x ^ β *
              (|S₀ (charPlus T a v 0 t x)| +
                |∫ s in (0 : ℝ)..t, rhsN2L a F v Rbar Sbar (s, charPlus T a v s t x)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (japaneseBracket_rpow_nonneg x β)
        _ = japaneseBracket x ^ β * |S₀ (charPlus T a v 0 t x)| +
              japaneseBracket x ^ β *
                |∫ s in (0 : ℝ)..t, rhsN2L a F v Rbar Sbar (s, charPlus T a v s t x)| := by ring
        _ ≤ A₃ / 2 + 2 * Kr * T := add_le_add h0_le hint_le
        _ ≤ A₃ := by linarith
    calc |phiS T a F S₀ v Rbar Sbar (t, x)|
        = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
            |phiS T a F S₀ v Rbar Sbar (t, x)| := by rw [hjb_cancel, one_mul]
      _ = (japaneseBracket x ^ β * |phiS T a F S₀ v Rbar Sbar (t, x)|) *
            japaneseBracket x ^ (-β) := by ring
      _ ≤ A₃ * japaneseBracket x ^ (-β) :=
            mul_le_mul_of_nonneg_right htotal (japaneseBracket_rpow_nonneg x (-β))
  -- Bounds `|R_x| ≤ A₄ ⟨x⟩^(-γ)` and `|S_x| ≤ A₄ ⟨x⟩^(-γ)` (`\eqref{w-es}`, `\eqref{v-es}`)
  have hRx_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)| ≤
        A₄ * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hjb_cancel :
        japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have h0_le : japaneseBracket x ^ gammaExp a α *
        |deriv R₀ (charMinus T a v 0 t x) * deriv (fun y ↦ charMinus T a v 0 t y) x| ≤ A₄ / 2 := by
      have hc := charCurve_weight_le_two (p := gammaExp a α) hT_pos ha hA₀ hA₂.le hγ_nn hv_prop.1
        hv_prop.2.2.1 hv_grad hT_γ hT_δ₂ (sign := -1) (by norm_num) h0_mem ht x
      have hd := hdchar_le (sign := -1) (by norm_num) h0_mem ht x
      simp only [charMinus_def, abs_mul]
      have hm1 : |deriv R₀ (charCurve T a (-1) v 0 t x)| *
          |deriv (fun y ↦ charCurve T a (-1) v 0 t y) x| ≤
          |deriv R₀ (charCurve T a (-1) v 0 t x)| * 2 :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      calc japaneseBracket x ^ gammaExp a α *
              (|deriv R₀ (charCurve T a (-1) v 0 t x)| *
                |deriv (fun y ↦ charCurve T a (-1) v 0 t y) x|)
          ≤ (2 * japaneseBracket (charCurve T a (-1) v 0 t x) ^ gammaExp a α) *
              (|deriv R₀ (charCurve T a (-1) v 0 t x)| * 2) :=
            mul_le_mul hc hm1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg zero_le_two (japaneseBracket_rpow_nonneg _ _))
        _ = 4 * (japaneseBracket (charCurve T a (-1) v 0 t x) ^ gammaExp a α *
              |deriv R₀ (charCurve T a (-1) v 0 t x)|) := by ring
        _ ≤ 4 * (A₄ / 8) := by
            gcongr; linarith [hRS₀_deriv (charCurve T a (-1) v 0 t x),
              mul_nonneg (japaneseBracket_rpow_nonneg (charCurve T a (-1) v 0 t x) (gammaExp a α))
                (abs_nonneg (deriv S₀ (charCurve T a (-1) v 0 t x)))]
        _ = A₄ / 2 := by ring
    have hint_le : japaneseBracket x ^ gammaExp a α *
        |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
          deriv (fun y ↦ charMinus T a v s t y) x| ≤ 4 * Kx * T := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
            deriv (fun y ↦ charMinus T a v s t y) x‖ ≤
            4 * Kx * japaneseBracket x ^ (-gammaExp a α) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two (p := gammaExp a α) hT_pos ha hA₀ hA₂.le hγ_nn hv_prop.1
          hv_prop.2.2.1 hv_grad hT_γ hT_δ₂ (sign := -1) (by norm_num) hs_mem ht x
        have hd := hdchar_le (sign := -1) (by norm_num) hs_mem ht x
        simp only [charMinus_def]
        have hw := (spaceDeriv_rhsNL_weighted_bound ha hα hαβ haαβ hA₀ hA₂.le hA₃ hA₄ hCF
          hv hRbar hSbar hF_cd hF_bnd hs_mem (charCurve T a (-1) v s t x)).1
        rw [Real.norm_eq_abs, abs_mul]
        have hm2 : |spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| *
            |deriv (fun y ↦ charCurve T a (-1) v s t y) x| ≤
            |spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| * 2 :=
          mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        have hmul_le : japaneseBracket x ^ gammaExp a α *
            (|spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| *
              |deriv (fun y ↦ charCurve T a (-1) v s t y) x|) ≤ 4 * Kx := by
          calc japaneseBracket x ^ gammaExp a α *
                  (|spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| *
                    |deriv (fun y ↦ charCurve T a (-1) v s t y) x|)
              ≤ (2 * japaneseBracket (charCurve T a (-1) v s t x) ^ gammaExp a α) *
                  (|spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| * 2) :=
                mul_le_mul hc hm2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg zero_le_two (japaneseBracket_rpow_nonneg _ _))
            _ = 4 * (japaneseBracket (charCurve T a (-1) v s t x) ^ gammaExp a α *
                  |spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)|) := by ring
            _ ≤ 4 * Kx := by gcongr
        calc |spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| *
                |deriv (fun y ↦ charCurve T a (-1) v s t y) x|
            = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                (|spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| *
                  |deriv (fun y ↦ charCurve T a (-1) v s t y) x|) := by rw [hjb_cancel, one_mul]
          _ = (japaneseBracket x ^ gammaExp a α *
                (|spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charCurve T a (-1) v s t x)| *
                  |deriv (fun y ↦ charCurve T a (-1) v s t y) x|)) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ (4 * Kx) * japaneseBracket x ^ (-gammaExp a α) :=
                mul_le_mul_of_nonneg_right hmul_le (japaneseBracket_rpow_nonneg x (-gammaExp a α))
          _ = 4 * Kx * japaneseBracket x ^ (-gammaExp a α) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ gammaExp a α *
              |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
                deriv (fun y ↦ charMinus T a v s t y) x|
          ≤ japaneseBracket x ^ gammaExp a α * (4 * Kx * japaneseBracket x ^ (-gammaExp a α) * t) :=
            mul_le_mul_of_nonneg_left hint (japaneseBracket_rpow_nonneg x (gammaExp a α))
        _ = (4 * Kx * t) *
              (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) := by ring
        _ = 4 * Kx * t := by rw [hjb_cancel, mul_one]
        _ ≤ 4 * Kx * T := by gcongr; exact ht.2
    have htotal : japaneseBracket x ^ gammaExp a α *
        |spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)| ≤ A₄ := by
      rw [(hsp_deriv t ht x).1]
      calc japaneseBracket x ^ gammaExp a α *
              |deriv R₀ (charMinus T a v 0 t x) * deriv (fun y ↦ charMinus T a v 0 t y) x +
                ∫ s in (0 : ℝ)..t, spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
                  deriv (fun y ↦ charMinus T a v s t y) x|
          ≤ japaneseBracket x ^ gammaExp a α *
              (|deriv R₀ (charMinus T a v 0 t x) * deriv (fun y ↦ charMinus T a v 0 t y) x| +
                |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
                  deriv (fun y ↦ charMinus T a v s t y) x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _)
              (japaneseBracket_rpow_nonneg x (gammaExp a α))
        _ = japaneseBracket x ^ gammaExp a α *
                |deriv R₀ (charMinus T a v 0 t x) * deriv (fun y ↦ charMinus T a v 0 t y) x| +
              japaneseBracket x ^ gammaExp a α *
                |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN1L a F v Rbar Sbar) (s, charMinus T a v s t x) *
                  deriv (fun y ↦ charMinus T a v s t y) x| := by ring
        _ ≤ A₄ / 2 + 4 * Kx * T := add_le_add h0_le hint_le
        _ ≤ A₄ := by linarith
    calc |spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)|
        = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
            |spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)| := by rw [hjb_cancel, one_mul]
      _ = (japaneseBracket x ^ gammaExp a α *
            |spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)|) *
            japaneseBracket x ^ (-gammaExp a α) := by ring
      _ ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right htotal (japaneseBracket_rpow_nonneg x (-gammaExp a α))
  have hSx_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)| ≤
        A₄ * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hjb_cancel :
        japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have h0_le : japaneseBracket x ^ gammaExp a α *
        |deriv S₀ (charPlus T a v 0 t x) * deriv (fun y ↦ charPlus T a v 0 t y) x| ≤ A₄ / 2 := by
      have hc := charCurve_weight_le_two (p := gammaExp a α) hT_pos ha hA₀ hA₂.le hγ_nn hv_prop.1
        hv_prop.2.2.1 hv_grad hT_γ hT_δ₂ (sign := 1) (by norm_num) h0_mem ht x
      have hd := hdchar_le (sign := 1) (by norm_num) h0_mem ht x
      simp only [charPlus_def, abs_mul]
      have hm1 : |deriv S₀ (charCurve T a 1 v 0 t x)| *
          |deriv (fun y ↦ charCurve T a 1 v 0 t y) x| ≤
          |deriv S₀ (charCurve T a 1 v 0 t x)| * 2 :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      calc japaneseBracket x ^ gammaExp a α *
              (|deriv S₀ (charCurve T a 1 v 0 t x)| *
                |deriv (fun y ↦ charCurve T a 1 v 0 t y) x|)
          ≤ (2 * japaneseBracket (charCurve T a 1 v 0 t x) ^ gammaExp a α) *
              (|deriv S₀ (charCurve T a 1 v 0 t x)| * 2) :=
            mul_le_mul hc hm1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg zero_le_two (japaneseBracket_rpow_nonneg _ _))
        _ = 4 * (japaneseBracket (charCurve T a 1 v 0 t x) ^ gammaExp a α *
              |deriv S₀ (charCurve T a 1 v 0 t x)|) := by ring
        _ ≤ 4 * (A₄ / 8) := by
            gcongr; linarith [hRS₀_deriv (charCurve T a 1 v 0 t x),
              mul_nonneg (japaneseBracket_rpow_nonneg (charCurve T a 1 v 0 t x) (gammaExp a α))
                (abs_nonneg (deriv R₀ (charCurve T a 1 v 0 t x)))]
        _ = A₄ / 2 := by ring
    have hint_le : japaneseBracket x ^ gammaExp a α *
        |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
          deriv (fun y ↦ charPlus T a v s t y) x| ≤ 4 * Kx * T := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
            deriv (fun y ↦ charPlus T a v s t y) x‖ ≤
            4 * Kx * japaneseBracket x ^ (-gammaExp a α) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two (p := gammaExp a α) hT_pos ha hA₀ hA₂.le hγ_nn hv_prop.1
          hv_prop.2.2.1 hv_grad hT_γ hT_δ₂ (sign := 1) (by norm_num) hs_mem ht x
        have hd := hdchar_le (sign := 1) (by norm_num) hs_mem ht x
        simp only [charPlus_def]
        have hw := (spaceDeriv_rhsNL_weighted_bound ha hα hαβ haαβ hA₀ hA₂.le hA₃ hA₄ hCF
          hv hRbar hSbar hF_cd hF_bnd hs_mem (charCurve T a 1 v s t x)).2
        rw [Real.norm_eq_abs, abs_mul]
        have hm2 : |spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| *
            |deriv (fun y ↦ charCurve T a 1 v s t y) x| ≤
            |spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| * 2 :=
          mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        have hmul_le : japaneseBracket x ^ gammaExp a α *
            (|spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| *
              |deriv (fun y ↦ charCurve T a 1 v s t y) x|) ≤ 4 * Kx := by
          calc japaneseBracket x ^ gammaExp a α *
                  (|spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| *
                    |deriv (fun y ↦ charCurve T a 1 v s t y) x|)
              ≤ (2 * japaneseBracket (charCurve T a 1 v s t x) ^ gammaExp a α) *
                  (|spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| * 2) :=
                mul_le_mul hc hm2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg zero_le_two (japaneseBracket_rpow_nonneg _ _))
            _ = 4 * (japaneseBracket (charCurve T a 1 v s t x) ^ gammaExp a α *
                  |spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)|) := by ring
            _ ≤ 4 * Kx := by gcongr
        calc |spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| *
                |deriv (fun y ↦ charCurve T a 1 v s t y) x|
            = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                (|spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| *
                  |deriv (fun y ↦ charCurve T a 1 v s t y) x|) := by rw [hjb_cancel, one_mul]
          _ = (japaneseBracket x ^ gammaExp a α *
                (|spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charCurve T a 1 v s t x)| *
                  |deriv (fun y ↦ charCurve T a 1 v s t y) x|)) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ (4 * Kx) * japaneseBracket x ^ (-gammaExp a α) :=
                mul_le_mul_of_nonneg_right hmul_le (japaneseBracket_rpow_nonneg x (-gammaExp a α))
          _ = 4 * Kx * japaneseBracket x ^ (-gammaExp a α) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ gammaExp a α *
              |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
                deriv (fun y ↦ charPlus T a v s t y) x|
          ≤ japaneseBracket x ^ gammaExp a α * (4 * Kx * japaneseBracket x ^ (-gammaExp a α) * t) :=
            mul_le_mul_of_nonneg_left hint (japaneseBracket_rpow_nonneg x (gammaExp a α))
        _ = (4 * Kx * t) *
              (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) := by ring
        _ = 4 * Kx * t := by rw [hjb_cancel, mul_one]
        _ ≤ 4 * Kx * T := by gcongr; exact ht.2
    have htotal : japaneseBracket x ^ gammaExp a α *
        |spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)| ≤ A₄ := by
      rw [(hsp_deriv t ht x).2.1]
      calc japaneseBracket x ^ gammaExp a α *
              |deriv S₀ (charPlus T a v 0 t x) * deriv (fun y ↦ charPlus T a v 0 t y) x +
                ∫ s in (0 : ℝ)..t, spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
                  deriv (fun y ↦ charPlus T a v s t y) x|
          ≤ japaneseBracket x ^ gammaExp a α *
              (|deriv S₀ (charPlus T a v 0 t x) * deriv (fun y ↦ charPlus T a v 0 t y) x| +
                |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
                  deriv (fun y ↦ charPlus T a v s t y) x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _)
              (japaneseBracket_rpow_nonneg x (gammaExp a α))
        _ = japaneseBracket x ^ gammaExp a α *
                |deriv S₀ (charPlus T a v 0 t x) * deriv (fun y ↦ charPlus T a v 0 t y) x| +
              japaneseBracket x ^ gammaExp a α *
                |∫ s in (0 : ℝ)..t, spaceDeriv (rhsN2L a F v Rbar Sbar) (s, charPlus T a v s t x) *
                  deriv (fun y ↦ charPlus T a v s t y) x| := by ring
        _ ≤ A₄ / 2 + 4 * Kx * T := add_le_add h0_le hint_le
        _ ≤ A₄ := by linarith
    calc |spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)|
        = (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
            |spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)| := by rw [hjb_cancel, one_mul]
      _ = (japaneseBracket x ^ gammaExp a α *
            |spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)|) *
            japaneseBracket x ^ (-gammaExp a α) := by ring
      _ ≤ A₄ * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right htotal (japaneseBracket_rpow_nonneg x (-gammaExp a α))
  -- Bounds `|R_t| ≤ A₅ ⟨x⟩^(-γ)` and `|S_t| ≤ A₅ ⟨x⟩^(-γ)` (`\eqref{rst-es}`)
  have hγ_le_β : gammaExp a α ≤ β := (gammaExp_le_left ha hα).trans hαβ
  have hA5_ge : A₁ ^ a * A₄ + Kr ≤ A₅ := by
    dsimp [A₅, Kr]; rw [chosenA5_def]; linarith
  have hRt_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |timeDeriv T (phiR T a F R₀ v Rbar Sbar) (t, x)| ≤
        A₅ * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hRt_eq : timeDeriv T (phiR T a F R₀ v Rbar Sbar) (t, x) =
        v (t, x) ^ a * spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x) +
          rhsN1L a F v Rbar Sbar (t, x) := by linarith [(hpde t ht x).1]
    have hv_pos : 0 < v (t, x) :=
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hv_prop.2.2.1 t ht x).1
    have hva_le : v (t, x) ^ a ≤ A₁ ^ a := Real.rpow_le_rpow hv_pos.le (hv_prop.2.2.1 t ht x).2 ha
    have hw := (rhsNL_weighted_bound ha hαβ hA₀ hA₃ hCF hv hRbar hSbar hF_bnd ht x).1
    have hrhs_le : |rhsN1L a F v Rbar Sbar (t, x)| ≤ Kr * japaneseBracket x ^ (-β) := by
      have hjb_cancel : japaneseBracket x ^ (-β) * japaneseBracket x ^ β = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
      calc |rhsN1L a F v Rbar Sbar (t, x)|
          = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
              |rhsN1L a F v Rbar Sbar (t, x)| := by rw [hjb_cancel, one_mul]
        _ = (japaneseBracket x ^ β * |rhsN1L a F v Rbar Sbar (t, x)|) *
              japaneseBracket x ^ (-β) := by ring
        _ ≤ Kr * japaneseBracket x ^ (-β) :=
              mul_le_mul_of_nonneg_right hw (japaneseBracket_rpow_nonneg x (-β))
    rw [hRt_eq]
    have h1 : |v (t, x) ^ a * spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)| ≤
        A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv_pos a)]
      exact mul_le_mul hva_le (hRx_bnd t ht x) (abs_nonneg _) hA1a_nn
    have h2 : Kr * japaneseBracket x ^ (-β) ≤ Kr * japaneseBracket x ^ (-gammaExp a α) :=
      mul_le_mul_of_nonneg_left (japaneseBracket_rpow_le_of_le x hγ_le_β) hKr_nn
    have h3 : (A₁ ^ a * A₄ + Kr) * japaneseBracket x ^ (-gammaExp a α) ≤
        A₅ * japaneseBracket x ^ (-gammaExp a α) :=
      mul_le_mul_of_nonneg_right hA5_ge (japaneseBracket_rpow_nonneg x (-gammaExp a α))
    calc |v (t, x) ^ a * spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x) +
            rhsN1L a F v Rbar Sbar (t, x)|
        ≤ |v (t, x) ^ a * spaceDeriv (phiR T a F R₀ v Rbar Sbar) (t, x)| +
            |rhsN1L a F v Rbar Sbar (t, x)| := abs_add_le _ _
      _ ≤ A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) +
            Kr * japaneseBracket x ^ (-β) := add_le_add h1 hrhs_le
      _ ≤ A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) +
            Kr * japaneseBracket x ^ (-gammaExp a α) := add_le_add_right h2 _
      _ = (A₁ ^ a * A₄ + Kr) * japaneseBracket x ^ (-gammaExp a α) := by ring
      _ ≤ A₅ * japaneseBracket x ^ (-gammaExp a α) := h3
  have hSt_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |timeDeriv T (phiS T a F S₀ v Rbar Sbar) (t, x)| ≤
        A₅ * japaneseBracket x ^ (-gammaExp a α) := by
    intro t ht x
    have hSt_eq : timeDeriv T (phiS T a F S₀ v Rbar Sbar) (t, x) =
        -v (t, x) ^ a * spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x) +
          rhsN2L a F v Rbar Sbar (t, x) := by linarith [(hpde t ht x).2.1]
    have hv_pos : 0 < v (t, x) :=
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hv_prop.2.2.1 t ht x).1
    have hva_le : v (t, x) ^ a ≤ A₁ ^ a := Real.rpow_le_rpow hv_pos.le (hv_prop.2.2.1 t ht x).2 ha
    have hw := (rhsNL_weighted_bound ha hαβ hA₀ hA₃ hCF hv hRbar hSbar hF_bnd ht x).2
    have hrhs_le : |rhsN2L a F v Rbar Sbar (t, x)| ≤ Kr * japaneseBracket x ^ (-β) := by
      have hjb_cancel : japaneseBracket x ^ (-β) * japaneseBracket x ^ β = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
      calc |rhsN2L a F v Rbar Sbar (t, x)|
          = (japaneseBracket x ^ (-β) * japaneseBracket x ^ β) *
              |rhsN2L a F v Rbar Sbar (t, x)| := by rw [hjb_cancel, one_mul]
        _ = (japaneseBracket x ^ β * |rhsN2L a F v Rbar Sbar (t, x)|) *
              japaneseBracket x ^ (-β) := by ring
        _ ≤ Kr * japaneseBracket x ^ (-β) :=
              mul_le_mul_of_nonneg_right hw (japaneseBracket_rpow_nonneg x (-β))
    rw [hSt_eq]
    have h1 : |-v (t, x) ^ a * spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)| ≤
        A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hv_pos a)]
      exact mul_le_mul hva_le (hSx_bnd t ht x) (abs_nonneg _) hA1a_nn
    have h2 : Kr * japaneseBracket x ^ (-β) ≤ Kr * japaneseBracket x ^ (-gammaExp a α) :=
      mul_le_mul_of_nonneg_left (japaneseBracket_rpow_le_of_le x hγ_le_β) hKr_nn
    have h3 : (A₁ ^ a * A₄ + Kr) * japaneseBracket x ^ (-gammaExp a α) ≤
        A₅ * japaneseBracket x ^ (-gammaExp a α) :=
      mul_le_mul_of_nonneg_right hA5_ge (japaneseBracket_rpow_nonneg x (-gammaExp a α))
    calc |-v (t, x) ^ a * spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x) +
            rhsN2L a F v Rbar Sbar (t, x)|
        ≤ |-v (t, x) ^ a * spaceDeriv (phiS T a F S₀ v Rbar Sbar) (t, x)| +
            |rhsN2L a F v Rbar Sbar (t, x)| := abs_add_le _ _
      _ ≤ A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) +
            Kr * japaneseBracket x ^ (-β) := add_le_add h1 hrhs_le
      _ ≤ A₁ ^ a * (A₄ * japaneseBracket x ^ (-gammaExp a α)) +
            Kr * japaneseBracket x ^ (-gammaExp a α) := add_le_add_right h2 _
      _ = (A₁ ^ a * A₄ + Kr) * japaneseBracket x ^ (-gammaExp a α) := by ring
      _ ≤ A₅ * japaneseBracket x ^ (-gammaExp a α) := h3
  exact ⟨(inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mpr
      ⟨hR_cd, fun x ↦ (hinit x).1, hR_bnd, hRx_bnd, hRt_bnd⟩,
    (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mpr
      ⟨hS_cd, fun x ↦ (hinit x).2.1, hS_bnd, hSx_bnd, hSt_bnd⟩⟩

end InvarianceEstimates

end Papers.arxiv_2203_08100
