module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aika Tsunematsu, Kenta Nakata, Yuta Tanaka,
   Ken-ichi Maruno, "Delay reductions of the two-dimensional Toda lattice equation",
   arXiv:2201.09473 (v1), https://arxiv.org/abs/2201.09473. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09473.GramSoliton2DTL

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Delay Reductions of the Two-Dimensional Toda Lattice Equation and Their $N$-Soliton Solutions

This module formalizes the three integrable delay-differential analogues of the two-dimensional
Toda lattice (2DTL) equation and their $N$-soliton Gram determinant solutions from Section 2 of
Tsunematsu–Nakata–Tanaka–Maruno, *Delay reductions of the two-dimensional Toda lattice equation*
(`arXiv:2201.09473v1`).

## Main declarations

* **Delay Reduction I** (eqs. (8)–(17)):
  - `Papers.arxiv_2201_09473.IsDelay2DToda1V`, `Papers.arxiv_2201_09473.IsDelay2DToda1R`,
    `Papers.arxiv_2201_09473.IsDelay2DToda1U`,
    `Papers.arxiv_2201_09473.IsDelay2DToda1Bilinear`,
    `Papers.arxiv_2201_09473.delayPotential1FromTau`: the nonlinear and Hirota bilinear delay
    2DTL equations obtained from `V_n(x, y) = w(x + h n, y)`.
  - `Papers.arxiv_2201_09473.is2DTodaV_delayShift1_iff`,
    `Papers.arxiv_2201_09473.is2DTodaBilinear_delayShift1_iff`: exact equivalence between
    `(x, y)`-2DTL on shifted fields and Delay Reduction I.
  - `Papers.arxiv_2201_09473.DelayReductionCond1`, `Papers.arxiv_2201_09473.delayGramPhi1`,
    `Papers.arxiv_2201_09473.delayGramMatrix1`, `Papers.arxiv_2201_09473.delayGramTau1`,
    `Papers.arxiv_2201_09473.isDelay2DToda1_gramSoliton`,
    `Papers.arxiv_2201_09473.isDelay2DToda1_gramSoliton_of_orderedWaveNumbers`: dispersion
    constraint `log p_i - log q_i = h (p_i - q_i)` and $N$-soliton Gram determinant solution.
* **Delay Reduction II** (eqs. (23)–(31)):
  - `Papers.arxiv_2201_09473.IsDelay2DToda2V`, `Papers.arxiv_2201_09473.IsDelay2DToda2R`,
    `Papers.arxiv_2201_09473.IsDelay2DToda2U`,
    `Papers.arxiv_2201_09473.IsDelay2DToda2Bilinear`,
    `Papers.arxiv_2201_09473.delayPotential2FromTau`: the Villarroel–Ablowitz wave-coordinate
    delay 2DTL equations obtained from `V_n(t, s) = w(t + h n, s)`.
  - `Papers.arxiv_2201_09473.DelayReductionCond2`, `Papers.arxiv_2201_09473.delayGramPhi2`,
    `Papers.arxiv_2201_09473.delayGramMatrix2`, `Papers.arxiv_2201_09473.delayGramTau2`,
    `Papers.arxiv_2201_09473.isDelay2DToda2_gramSoliton`,
    `Papers.arxiv_2201_09473.isDelay2DToda2_gramSoliton_of_orderedWaveNumbers`: dispersion
    constraint `log p_i - log q_i = (h / 2) (p_i - p_i⁻¹ - q_i + q_i⁻¹)` and $N$-soliton Gram
    determinant solution.
* **Delay Reduction III** (eqs. (32)–(38)):
  - `Papers.arxiv_2201_09473.IsDelay2DToda3V`, `Papers.arxiv_2201_09473.IsDelay2DToda3R`,
    `Papers.arxiv_2201_09473.IsDelay2DToda3U`,
    `Papers.arxiv_2201_09473.IsDelay2DToda3Bilinear`,
    `Papers.arxiv_2201_09473.delayPotential3FromTau`: the two-shift wave-coordinate delay 2DTL
    equations obtained from `V_n(t, s) = w(t + h₁ n, s + h₂ n)`.
  - `Papers.arxiv_2201_09473.DelayReductionCond3`, `Papers.arxiv_2201_09473.delayGramPhi3`,
    `Papers.arxiv_2201_09473.delayGramMatrix3`, `Papers.arxiv_2201_09473.delayGramTau3`,
    `Papers.arxiv_2201_09473.isDelay2DToda3_gramSoliton`,
    `Papers.arxiv_2201_09473.isDelay2DToda3_gramSoliton_of_orderedWaveNumbers`, and the
    specializations at `h₂ = 0` and `h₁ = 0`.

## Source correspondence

* `main.tex` (`arXiv:2201.09473v1`, Section 2, L152–L379):
  - Eqs. (8)–(13),  (L153–L182) -> `IsDelay2DToda1V`, `IsDelay2DToda1R`,
    `IsDelay2DToda1U`, `IsDelay2DToda1Bilinear`, `delayPotential1FromTau`,
    `isDelay2DToda1R_of_V`, `isDelay2DToda1V_of_R`, `isDelay2DToda1R_of_U`,
    `isDelay2DToda1V_and_potential_eq_of_bilinear`, `is2DTodaV_delayShift1_iff`,
    `is2DTodaBilinear_delayShift1_iff`
  - Eqs. (14)–(17),  (L185–L218) -> `DelayReductionCond1`,
    `solitonPhi_mul_solitonPsi_of_delayCond1`, `delayGramPhi1`, `delayGramMatrix1`,
    `delayGramTau1`, `delayGramTau1_eval_shift_eq_gramTau`, `isDelay2DToda1_gramSoliton`,
    `isDelay2DToda1_gramSoliton_of_orderedWaveNumbers`
  - Eqs. (23)–(28),  (L262–L293) -> `IsDelay2DToda2V`, `IsDelay2DToda2R`,
    `IsDelay2DToda2U`, `IsDelay2DToda2Bilinear`, `delayPotential2FromTau`,
    `isDelay2DToda2R_of_V`, `isDelay2DToda2V_of_R`, `isDelay2DToda2R_of_U`,
    `isDelay2DToda2V_and_potential_eq_of_bilinear`, `is2DTodaWaveV_delayShift2_iff`,
    `is2DTodaWaveBilinear_delayShift2_iff`
  - Eqs. (29)–(31),  (L296–L329) -> `DelayReductionCond2`,
    `solitonWavePhi_mul_solitonWavePsi_of_delayCond2`, `delayGramPhi2`, `delayGramMatrix2`,
    `delayGramTau2`, `delayGramTau2_eval_shift_eq_gramWaveTau`, `isDelay2DToda2_gramSoliton`,
    `isDelay2DToda2_gramSoliton_of_orderedWaveNumbers`
  - Eqs. (32)–(38), ,  (L332–L378) ->
    `IsDelay2DToda3V`, `IsDelay2DToda3R`, `IsDelay2DToda3U`, `IsDelay2DToda3Bilinear`,
    `delayPotential3FromTau`, `is2DTodaWaveV_delayShift3_iff`,
    `is2DTodaWaveBilinear_delayShift3_iff`, `DelayReductionCond3`, `delayGramPhi3`,
    `delayGramMatrix3`, `delayGramTau3`, `isDelay2DToda3_gramSoliton`,
    `isDelay2DToda3_gramSoliton_of_orderedWaveNumbers`, `isDelay2DToda3V_h2_zero_iff`,
    `delayReductionCond3_h2_zero_iff`, `isDelay2DToda3V_h1_zero_iff`,
    `delayReductionCond3_h1_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_09473

open Matrix ContDiff
open scoped Matrix

/-! ### 1. Affine-Shift Chain Rules and Logarithmic Ratio Helpers -/

private lemma smooth2D_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b : ℝ) :
    Smooth2D (fun x y ↦ f (x + a) (y + b)) := by
  rw [smooth2D_iff]
  have heq : Function.uncurry (fun x y ↦ f (x + a) (y + b)) =
      (Function.uncurry f) ∘ (fun p : ℝ × ℝ ↦ (p.1 + a, p.2 + b)) := by
    ext ⟨x, y⟩
    rfl
  rw [heq]
  exact (smooth2D_iff f |>.mp hf).comp
    ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))

private lemma partialX_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b x y : ℝ) :
    partialX (fun x' y' ↦ f (x' + a) (y' + b)) x y = partialX f (x + a) (y + b) := by
  rw [partialX_def, partialX_def]
  have h1 : HasDerivAt (fun u ↦ f u (y + b)) (partialX f (x + a) (y + b)) (x + a) :=
    hf.hasDerivAt_x (x + a) (y + b)
  have h2 : HasDerivAt (fun x' : ℝ ↦ x' + a) 1 x := by
    simpa using (hasDerivAt_id x).add_const a
  have hcomp : HasDerivAt (fun x' ↦ f (x' + a) (y + b)) (partialX f (x + a) (y + b) * 1) x :=
    HasDerivAt.comp (h₂ := fun u ↦ f u (y + b)) (h := fun x' : ℝ ↦ x' + a) x h1 h2
  rw [mul_one, partialX_def] at hcomp
  exact hcomp.deriv

private lemma partialY_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b x y : ℝ) :
    partialY (fun x' y' ↦ f (x' + a) (y' + b)) x y = partialY f (x + a) (y + b) := by
  rw [partialY_def, partialY_def]
  have h1 : HasDerivAt (fun v ↦ f (x + a) v) (partialY f (x + a) (y + b)) (y + b) :=
    hf.hasDerivAt_y (x + a) (y + b)
  have h2 : HasDerivAt (fun y' : ℝ ↦ y' + b) 1 y := by
    simpa using (hasDerivAt_id y).add_const b
  have hcomp : HasDerivAt (fun y' ↦ f (x + a) (y' + b)) (partialY f (x + a) (y + b) * 1) y :=
    HasDerivAt.comp (h₂ := fun v ↦ f (x + a) v) (h := fun y' : ℝ ↦ y' + b) y h1 h2
  rw [mul_one, partialY_def] at hcomp
  exact hcomp.deriv

private lemma partialXY_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b x y : ℝ) :
    partialXY (fun x' y' ↦ f (x' + a) (y' + b)) x y = partialXY f (x + a) (y + b) := by
  have hpy : partialY (fun x' y' ↦ f (x' + a) (y' + b)) =
      fun x' y' ↦ partialY f (x' + a) (y' + b) := by
    ext x' y'
    exact partialY_shift hf a b x' y'
  rw [partialXY_def, hpy, partialX_shift hf.partialY a b x y, partialXY_def]

private lemma partialXX_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b x y : ℝ) :
    partialXX (fun x' y' ↦ f (x' + a) (y' + b)) x y = partialXX f (x + a) (y + b) := by
  have hpx : partialX (fun x' y' ↦ f (x' + a) (y' + b)) =
      fun x' y' ↦ partialX f (x' + a) (y' + b) := by
    ext x' y'
    exact partialX_shift hf a b x' y'
  rw [partialXX_def, hpx, partialX_shift hf.partialX a b x y, partialXX_def]

private lemma partialYY_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b x y : ℝ) :
    partialYY (fun x' y' ↦ f (x' + a) (y' + b)) x y = partialYY f (x + a) (y + b) := by
  have hpy : partialY (fun x' y' ↦ f (x' + a) (y' + b)) =
      fun x' y' ↦ partialY f (x' + a) (y' + b) := by
    ext x' y'
    exact partialY_shift hf a b x' y'
  rw [partialYY_def, hpy, partialY_shift hf.partialY a b x y, partialYY_def]

private lemma dAlembertian_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b t s : ℝ) :
    dAlembertian (fun t' s' ↦ f (t' + a) (s' + b)) t s = dAlembertian f (t + a) (s + b) := by
  rw [dAlembertian_def, partialXX_shift hf a b t s, partialYY_shift hf a b t s, dAlembertian_def]

private lemma hirotaD_one_one_self_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b x y : ℝ) :
    hirotaD 1 1 (fun x' y' ↦ f (x' + a) (y' + b)) (fun x' y' ↦ f (x' + a) (y' + b)) x y =
      hirotaD 1 1 f f (x + a) (y + b) := by
  rw [hirotaD_one_one_self (smooth2D_shift hf a b) x y, hirotaD_one_one_self hf (x + a) (y + b),
    partialX_shift hf a b x y, partialY_shift hf a b x y, partialXY_shift hf a b x y]

private lemma hirotaD_two_zero_self_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b t s : ℝ) :
    hirotaD 2 0 (fun t' s' ↦ f (t' + a) (s' + b)) (fun t' s' ↦ f (t' + a) (s' + b)) t s =
      hirotaD 2 0 f f (t + a) (s + b) := by
  rw [hirotaD_two_zero_self (smooth2D_shift hf a b) t s, hirotaD_two_zero_self hf (t + a) (s + b),
    partialX_shift hf a b t s, partialXX_shift hf a b t s]

private lemma hirotaD_zero_two_self_shift {f : ℝ → ℝ → ℝ} (hf : Smooth2D f) (a b t s : ℝ) :
    hirotaD 0 2 (fun t' s' ↦ f (t' + a) (s' + b)) (fun t' s' ↦ f (t' + a) (s' + b)) t s =
      hirotaD 0 2 f f (t + a) (s + b) := by
  rw [hirotaD_zero_two_self (smooth2D_shift hf a b) t s, hirotaD_zero_two_self hf (t + a) (s + b),
    partialY_shift hf a b t s, partialYY_shift hf a b t s]

private lemma partialXY_log_one_add_of_ratio {f w : ℝ → ℝ → ℝ} (hsm : Smooth2D f)
    (hpos : ∀ x y, 0 < f x y) (a b : ℝ)
    (hw_op : ∀ x y, w x y = partialXY (fun x' y' ↦ Real.log (f x' y')) x y)
    (hw_rat : ∀ x y, w x y = f (x + a) (y + b) * f (x - a) (y - b) / (f x y) ^ 2 - 1) :
    (∀ x y, 0 < 1 + w x y) ∧
      ∀ x y, partialXY (fun x' y' ↦ Real.log (1 + w x' y')) x y =
        w (x + a) (y + b) - 2 * w x y + w (x - a) (y - b) := by
  have hne : ∀ x y, f x y ≠ 0 := fun x y ↦ (hpos x y).ne'
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hw_rat x y]
    have h1 : 0 < f (x + a) (y + b) * f (x - a) (y - b) / (f x y) ^ 2 :=
      div_pos (mul_pos (hpos (x + a) (y + b)) (hpos (x - a) (y - b))) (sq_pos_of_pos (hpos x y))
    linarith
  · have hlog_eq : (fun x' y' ↦ Real.log (1 + w x' y')) =
        fun x' y' ↦ Real.log (f (x' + a) (y' + b)) + Real.log (f (x' - a) (y' - b)) -
          2 * Real.log (f x' y') := by
      ext x' y'
      rw [hw_rat x' y']
      have hring : 1 + (f (x' + a) (y' + b) * f (x' - a) (y' - b) / (f x' y') ^ 2 - 1) =
          f (x' + a) (y' + b) * f (x' - a) (y' - b) / (f x' y') ^ 2 := by ring
      rw [hring, Real.log_div (mul_ne_zero (hne (x' + a) (y' + b)) (hne (x' - a) (y' - b)))
        (pow_ne_zero 2 (hne x' y')),
        Real.log_mul (hne (x' + a) (y' + b)) (hne (x' - a) (y' - b)), Real.log_pow]
      push_cast
      ring
    rw [hlog_eq]
    have hlog_sm : Smooth2D (fun u v ↦ Real.log (f u v)) := hsm.log hpos
    have hsl_p : Smooth2D (fun x' y' ↦ Real.log (f (x' + a) (y' + b))) :=
      smooth2D_shift hlog_sm a b
    have hsl_m : Smooth2D (fun x' y' ↦ Real.log (f (x' - a) (y' - b))) := by
      simpa only [sub_eq_add_neg] using smooth2D_shift hlog_sm (-a) (-b)
    have hpy : partialY (fun x' y' ↦
        Real.log (f (x' + a) (y' + b)) + Real.log (f (x' - a) (y' - b)) -
          2 * Real.log (f x' y')) =
        fun x' y' ↦ partialY (fun u v ↦ Real.log (f (u + a) (v + b))) x' y' +
          partialY (fun u v ↦ Real.log (f (u - a) (v - b))) x' y' -
          2 * partialY (fun u v ↦ Real.log (f u v)) x' y' := by
      ext x' y'
      rw [partialY_def]
      exact (((hsl_p.hasDerivAt_y x' y').add (hsl_m.hasDerivAt_y x' y')).sub
        ((hlog_sm.hasDerivAt_y x' y').const_mul 2)).deriv
    rw [partialXY_def, hpy, partialX_def]
    have hdx := ((hsl_p.partialY.hasDerivAt_x x y).add (hsl_m.partialY.hasDerivAt_x x y)).sub
      ((hlog_sm.partialY.hasDerivAt_x x y).const_mul 2)
    have hd : deriv (fun x' ↦
        partialY (fun u v ↦ Real.log (f (u + a) (v + b))) x' y +
          partialY (fun u v ↦ Real.log (f (u - a) (v - b))) x' y -
          2 * partialY (fun u v ↦ Real.log (f u v)) x' y) x = _ := hdx.deriv
    rw [hd]
    have hp_s : partialX (partialY (fun u v ↦ Real.log (f (u + a) (v + b)))) x y =
        partialXY (fun u v ↦ Real.log (f u v)) (x + a) (y + b) := by
      rw [← partialXY_def]
      exact partialXY_shift hlog_sm a b x y
    have hm_s : partialX (partialY (fun u v ↦ Real.log (f (u - a) (v - b)))) x y =
        partialXY (fun u v ↦ Real.log (f u v)) (x - a) (y - b) := by
      rw [← partialXY_def]
      simpa only [sub_eq_add_neg] using partialXY_shift hlog_sm (-a) (-b) x y
    rw [hp_s, hm_s, ← partialXY_def, ← hw_op (x + a) (y + b), ← hw_op (x - a) (y - b), ← hw_op x y]
    linarith

private lemma dAlembertian_log_one_add_of_ratio {f w : ℝ → ℝ → ℝ} (hsm : Smooth2D f)
    (hpos : ∀ t s, 0 < f t s) (a b : ℝ)
    (hw_op : ∀ t s, w t s = dAlembertian (fun t' s' ↦ Real.log (f t' s')) t s)
    (hw_rat : ∀ t s, w t s = f (t + a) (s + b) * f (t - a) (s - b) / (f t s) ^ 2 - 1) :
    (∀ t s, 0 < 1 + w t s) ∧
      ∀ t s, dAlembertian (fun t' s' ↦ Real.log (1 + w t' s')) t s =
        w (t + a) (s + b) - 2 * w t s + w (t - a) (s - b) := by
  have hne : ∀ t s, f t s ≠ 0 := fun t s ↦ (hpos t s).ne'
  refine ⟨fun t s ↦ ?_, fun t s ↦ ?_⟩
  · rw [hw_rat t s]
    have h1 : 0 < f (t + a) (s + b) * f (t - a) (s - b) / (f t s) ^ 2 :=
      div_pos (mul_pos (hpos (t + a) (s + b)) (hpos (t - a) (s - b))) (sq_pos_of_pos (hpos t s))
    linarith
  · have hlog_eq : (fun t' s' ↦ Real.log (1 + w t' s')) =
        fun t' s' ↦ Real.log (f (t' + a) (s' + b)) + Real.log (f (t' - a) (s' - b)) -
          2 * Real.log (f t' s') := by
      ext t' s'
      rw [hw_rat t' s']
      have hring : 1 + (f (t' + a) (s' + b) * f (t' - a) (s' - b) / (f t' s') ^ 2 - 1) =
          f (t' + a) (s' + b) * f (t' - a) (s' - b) / (f t' s') ^ 2 := by ring
      rw [hring, Real.log_div (mul_ne_zero (hne (t' + a) (s' + b)) (hne (t' - a) (s' - b)))
        (pow_ne_zero 2 (hne t' s')),
        Real.log_mul (hne (t' + a) (s' + b)) (hne (t' - a) (s' - b)), Real.log_pow]
      push_cast
      ring
    rw [hlog_eq]
    have hlog_sm : Smooth2D (fun u v ↦ Real.log (f u v)) := hsm.log hpos
    have hsl_p : Smooth2D (fun t' s' ↦ Real.log (f (t' + a) (s' + b))) :=
      smooth2D_shift hlog_sm a b
    have hsl_m : Smooth2D (fun t' s' ↦ Real.log (f (t' - a) (s' - b))) := by
      simpa only [sub_eq_add_neg] using smooth2D_shift hlog_sm (-a) (-b)
    have hpx : partialX (fun t' s' ↦
        Real.log (f (t' + a) (s' + b)) + Real.log (f (t' - a) (s' - b)) -
          2 * Real.log (f t' s')) =
        fun t' s' ↦ partialX (fun u v ↦ Real.log (f (u + a) (v + b))) t' s' +
          partialX (fun u v ↦ Real.log (f (u - a) (v - b))) t' s' -
          2 * partialX (fun u v ↦ Real.log (f u v)) t' s' := by
      ext t' s'
      rw [partialX_def]
      exact (((hsl_p.hasDerivAt_x t' s').add (hsl_m.hasDerivAt_x t' s')).sub
        ((hlog_sm.hasDerivAt_x t' s').const_mul 2)).deriv
    have hpy : partialY (fun t' s' ↦
        Real.log (f (t' + a) (s' + b)) + Real.log (f (t' - a) (s' - b)) -
          2 * Real.log (f t' s')) =
        fun t' s' ↦ partialY (fun u v ↦ Real.log (f (u + a) (v + b))) t' s' +
          partialY (fun u v ↦ Real.log (f (u - a) (v - b))) t' s' -
          2 * partialY (fun u v ↦ Real.log (f u v)) t' s' := by
      ext t' s'
      rw [partialY_def]
      exact (((hsl_p.hasDerivAt_y t' s').add (hsl_m.hasDerivAt_y t' s')).sub
        ((hlog_sm.hasDerivAt_y t' s').const_mul 2)).deriv
    have hpxx : partialXX (fun t' s' ↦
        Real.log (f (t' + a) (s' + b)) + Real.log (f (t' - a) (s' - b)) -
          2 * Real.log (f t' s')) t s =
        partialXX (fun u v ↦ Real.log (f (u + a) (v + b))) t s +
          partialXX (fun u v ↦ Real.log (f (u - a) (v - b))) t s -
          2 * partialXX (fun u v ↦ Real.log (f u v)) t s := by
      rw [partialXX_def, hpx, partialX_def]
      have hdx := ((hsl_p.partialX.hasDerivAt_x t s).add (hsl_m.partialX.hasDerivAt_x t s)).sub
        ((hlog_sm.partialX.hasDerivAt_x t s).const_mul 2)
      have hd : deriv (fun x' ↦
          partialX (fun u v ↦ Real.log (f (u + a) (v + b))) x' s +
            partialX (fun u v ↦ Real.log (f (u - a) (v - b))) x' s -
            2 * partialX (fun u v ↦ Real.log (f u v)) x' s) t = _ := hdx.deriv
      rw [hd, partialXX_def, partialXX_def, partialXX_def]
    have hpyy : partialYY (fun t' s' ↦
        Real.log (f (t' + a) (s' + b)) + Real.log (f (t' - a) (s' - b)) -
          2 * Real.log (f t' s')) t s =
        partialYY (fun u v ↦ Real.log (f (u + a) (v + b))) t s +
          partialYY (fun u v ↦ Real.log (f (u - a) (v - b))) t s -
          2 * partialYY (fun u v ↦ Real.log (f u v)) t s := by
      rw [partialYY_def, hpy, partialY_def]
      have hdy := ((hsl_p.partialY.hasDerivAt_y t s).add (hsl_m.partialY.hasDerivAt_y t s)).sub
        ((hlog_sm.partialY.hasDerivAt_y t s).const_mul 2)
      have hd : deriv (fun y' ↦
          partialY (fun u v ↦ Real.log (f (u + a) (v + b))) t y' +
            partialY (fun u v ↦ Real.log (f (u - a) (v - b))) t y' -
            2 * partialY (fun u v ↦ Real.log (f u v)) t y') s = _ := hdy.deriv
      rw [hd, partialYY_def, partialYY_def, partialYY_def]
    have hdal : dAlembertian (fun t' s' ↦
        Real.log (f (t' + a) (s' + b)) + Real.log (f (t' - a) (s' - b)) -
          2 * Real.log (f t' s')) t s =
        dAlembertian (fun u v ↦ Real.log (f (u + a) (v + b))) t s +
          dAlembertian (fun u v ↦ Real.log (f (u - a) (v - b))) t s -
          2 * dAlembertian (fun u v ↦ Real.log (f u v)) t s := by
      rw [dAlembertian_def, hpxx, hpyy, dAlembertian_def, dAlembertian_def, dAlembertian_def]
      ring
    have hp_s : dAlembertian (fun u v ↦ Real.log (f (u + a) (v + b))) t s =
        dAlembertian (fun u v ↦ Real.log (f u v)) (t + a) (s + b) :=
      dAlembertian_shift hlog_sm a b t s
    have hm_s : dAlembertian (fun u v ↦ Real.log (f (u - a) (v - b))) t s =
        dAlembertian (fun u v ↦ Real.log (f u v)) (t - a) (s - b) := by
      simpa only [sub_eq_add_neg] using dAlembertian_shift hlog_sm (-a) (-b) t s
    rw [hdal, hp_s, hm_s, ← hw_op (t + a) (s + b), ← hw_op (t - a) (s - b), ← hw_op t s]
    linarith

/-! ### 2. Delay Reduction I: `V_n(x, y) = w(x + h n, y)` (Equations (8)–(17)) -/

/-- **Delay 2DTL equation I in `w` form** (eq. (9), ):
`∂²/(∂z ∂y) log(1 + w(z, y)) = w(z + h, y) - 2 w(z, y) + w(z - h, y)` with `1 + w > 0`. -/
def IsDelay2DToda1V (h : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ z y, 0 < 1 + w z y) ∧
    ∀ z y, partialXY (fun z' y' ↦ Real.log (1 + w z' y')) z y =
      w (z + h) y - 2 * w z y + w (z - h) y

theorem isDelay2DToda1V_iff (h : ℝ) (w : ℝ → ℝ → ℝ) :
    IsDelay2DToda1V h w ↔
      (∀ z y, 0 < 1 + w z y) ∧
        ∀ z y, partialXY (fun z' y' ↦ Real.log (1 + w z' y')) z y =
          w (z + h) y - 2 * w z y + w (z - h) y := by rfl

/-- **Delay 2DTL equation I in `r` form** (eq. (10)):
`∂² r(z, y)/(∂z ∂y) = e^{r(z+h, y)} - 2 e^{r(z, y)} + e^{r(z-h, y)}`. -/
def IsDelay2DToda1R (h : ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  ∀ z y, partialXY r z y =
    Real.exp (r (z + h) y) - 2 * Real.exp (r z y) + Real.exp (r (z - h) y)

theorem isDelay2DToda1R_iff (h : ℝ) (r : ℝ → ℝ → ℝ) :
    IsDelay2DToda1R h r ↔
      ∀ z y, partialXY r z y =
        Real.exp (r (z + h) y) - 2 * Real.exp (r z y) + Real.exp (r (z - h) y) := by rfl

/-- **Delay 2DTL equation I in `u` form** (eq. (11)):
`∂² u(z, y)/(∂z ∂y) = e^{u(z-h, y) - u(z, y)} - e^{u(z, y) - u(z+h, y)}`. -/
def IsDelay2DToda1U (h : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ z y, partialXY u z y =
    Real.exp (u (z - h) y - u z y) - Real.exp (u z y - u (z + h) y)

theorem isDelay2DToda1U_iff (h : ℝ) (u : ℝ → ℝ → ℝ) :
    IsDelay2DToda1U h u ↔
      ∀ z y, partialXY u z y =
        Real.exp (u (z - h) y - u z y) - Real.exp (u z y - u (z + h) y) := by rfl

/-- **Hirota bilinear delay 2DTL equation I** (eq. (12)):
`D_z D_y f(z, y) · f(z, y) = 2 (f(z + h, y) f(z - h, y) - f(z, y)²)`. -/
def IsDelay2DToda1Bilinear (h : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ z y, hirotaD 1 1 f f z y = 2 * (f (z + h) y * f (z - h) y - (f z y) ^ 2)

theorem isDelay2DToda1Bilinear_iff (h : ℝ) (f : ℝ → ℝ → ℝ) :
    IsDelay2DToda1Bilinear h f ↔
      ∀ z y, hirotaD 1 1 f f z y =
        2 * (f (z + h) y * f (z - h) y - (f z y) ^ 2) := by rfl

/-- Dependent variable transformation `w(z, y) = ∂²/(∂z ∂y) log f(z, y)` (eq. (13)). -/
noncomputable def delayPotential1FromTau (f : ℝ → ℝ → ℝ) (z y : ℝ) : ℝ :=
  partialXY (fun z' y' ↦ Real.log (f z' y')) z y

theorem delayPotential1FromTau_def (f : ℝ → ℝ → ℝ) (z y : ℝ) :
    delayPotential1FromTau f z y = partialXY (fun z' y' ↦ Real.log (f z' y')) z y := by rfl

/-- Equivalence of eqs. (9) and (10) under `r(z, y) = log(1 + w(z, y))`. -/
theorem isDelay2DToda1R_of_V {h : ℝ} {w : ℝ → ℝ → ℝ} (hw : IsDelay2DToda1V h w) :
    IsDelay2DToda1R h (fun z y ↦ Real.log (1 + w z y)) := by
  intro z y
  rcases hw with ⟨hpos, heq⟩
  rw [heq z y, Real.exp_log (hpos (z + h) y), Real.exp_log (hpos z y),
    Real.exp_log (hpos (z - h) y)]
  ring

/-- Inverse dependent-variable transformation `w(z, y) = e^{r(z, y)} - 1` from eq. (10) to
eq. (9). -/
theorem isDelay2DToda1V_of_R {h : ℝ} {r : ℝ → ℝ → ℝ} (hr : IsDelay2DToda1R h r) :
    IsDelay2DToda1V h (fun z y ↦ Real.exp (r z y) - 1) := by
  refine ⟨fun z y ↦ by linarith [Real.exp_pos (r z y)], fun z y ↦ ?_⟩
  have hlog : (fun z' y' ↦ Real.log (1 + (Real.exp (r z' y') - 1))) = r := by
    ext z' y'
    ring_nf
    exact Real.log_exp (r z' y')
  rw [hlog, hr z y]
  ring

/-- Dependent-variable reduction `r(z, y) = u(z, y) - u(z + h, y)` from eq. (11) to eq. (10). -/
theorem isDelay2DToda1R_of_U {h : ℝ} {u : ℝ → ℝ → ℝ} (hsm : Smooth2D u)
    (hu : IsDelay2DToda1U h u) :
    IsDelay2DToda1R h (fun z y ↦ u z y - u (z + h) y) := by
  intro z y
  have hsh : Smooth2D (fun z' y' ↦ u (z' + h) y') := by
    simpa only [add_zero] using smooth2D_shift hsm h 0
  have hpy : partialY (fun z' y' ↦ u z' y' - u (z' + h) y') =
      fun z' y' ↦ partialY u z' y' - partialY (fun a b ↦ u (a + h) b) z' y' := by
    ext z' y'
    rw [partialY_def]
    exact ((hsm.hasDerivAt_y z' y').sub (hsh.hasDerivAt_y z' y')).deriv
  have hpxy : partialXY (fun z' y' ↦ u z' y' - u (z' + h) y') z y =
      partialXY u z y - partialXY (fun a b ↦ u (a + h) b) z y := by
    rw [partialXY_def, hpy, partialX_def]
    have hdx := (hsm.partialY.hasDerivAt_x z y).sub (hsh.partialY.hasDerivAt_x z y)
    have hd : deriv (fun x' ↦ partialY u x' y - partialY (fun a b ↦ u (a + h) b) x' y) z = _ :=
      hdx.deriv
    rw [hd, partialXY_def, partialXY_def]
  have hpxy_s : partialXY (fun a b ↦ u (a + h) b) z y = partialXY u (z + h) y := by
    simpa only [add_zero] using partialXY_shift hsm h 0 z y
  rw [hpxy, hpxy_s, hu z y, hu (z + h) y, add_sub_cancel_right]
  dsimp only
  rw [sub_add_cancel]
  linarith

/-- **Bilinear-to-nonlinear transformation for Delay Reduction I** (eqs. (12)–(13) → eq. (9)). -/
theorem isDelay2DToda1V_and_potential_eq_of_bilinear {h : ℝ} {f : ℝ → ℝ → ℝ}
    (hsm : Smooth2D f) (hpos : ∀ z y, 0 < f z y) (hbil : IsDelay2DToda1Bilinear h f) :
    (∀ z y, delayPotential1FromTau f z y = f (z + h) y * f (z - h) y / (f z y) ^ 2 - 1) ∧
      IsDelay2DToda1V h (delayPotential1FromTau f) := by
  have hne : ∀ z y, f z y ≠ 0 := fun z y ↦ (hpos z y).ne'
  have hratio : ∀ z y, delayPotential1FromTau f z y =
      f (z + h) y * f (z - h) y / (f z y) ^ 2 - 1 := by
    intro z y
    rw [delayPotential1FromTau_def, partialXY_log_eq_hirotaD hsm hne z y, hbil z y]
    have hf0 : f z y ≠ 0 := hne z y
    field_simp
  refine ⟨hratio, ?_⟩
  rw [isDelay2DToda1V_iff]
  simpa only [← delayPotential1FromTau_def, add_zero, sub_zero] using
    partialXY_log_one_add_of_ratio hsm hpos h 0 (fun _ _ ↦ rfl)
      (fun z y ↦ by
        rw [← delayPotential1FromTau_def]
        simpa only [add_zero, sub_zero] using hratio z y)

/-- **Delay reduction equivalence I** (eq. (8) → eq. (9)): for smooth `w`, the traveling-wave
ansatz `V_n(x, y) = w(x + h n, y)` solves the 2DTL equation (1) iff `w` solves eq. (9). -/
theorem is2DTodaV_delayShift1_iff {h : ℝ} {w : ℝ → ℝ → ℝ} (hsm : Smooth2D w) :
    Is2DTodaV (fun n x y ↦ w (x + h * n) y) ↔ IsDelay2DToda1V h w := by
  rw [is2DTodaV_iff, isDelay2DToda1V_iff]
  constructor
  · rintro ⟨hpos, heq⟩
    refine ⟨fun z y ↦ ?_, fun z y ↦ ?_⟩
    · simpa using hpos 0 z y
    · have h0 := heq 0 z y
      simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at h0
      have hm1 : ((0 - 1 : ℤ) : ℝ) = -1 := by norm_num
      rw [hm1] at h0
      simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h0
  · rintro ⟨hpos, heq⟩
    refine ⟨fun n x y ↦ hpos (x + h * n) y, fun n x y ↦ ?_⟩
    have h1w : Smooth2D (fun z' y' ↦ 1 + w z' y') := by
      rw [smooth2D_iff]
      exact contDiff_const.add ((smooth2D_iff w).mp hsm)
    have hlog_sm : Smooth2D (fun z' y' ↦ Real.log (1 + w z' y')) := h1w.log hpos
    have hshift : partialXY (fun x' y' ↦ Real.log (1 + w (x' + h * n) y')) x y =
        partialXY (fun z' y' ↦ Real.log (1 + w z' y')) (x + h * n) y := by
      simpa only [add_zero] using partialXY_shift hlog_sm (h * n) 0 x y
    rw [hshift, heq (x + h * n) y]
    push_cast
    ring_nf

/-- Equivalence between the Hirota bilinear 2DTL equation (4) on `τ_n(x, y) = f(x + h n, y)` and
the delay bilinear equation (12). -/
theorem is2DTodaBilinear_delayShift1_iff {h : ℝ} {f : ℝ → ℝ → ℝ} (hsm : Smooth2D f) :
    Is2DTodaBilinear (fun n x y ↦ f (x + h * n) y) ↔ IsDelay2DToda1Bilinear h f := by
  rw [is2DTodaBilinear_iff, isDelay2DToda1Bilinear_iff]
  constructor
  · intro hbil z y
    have h0 := hbil 0 z y
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at h0
    have hm1 : ((0 - 1 : ℤ) : ℝ) = -1 := by norm_num
    rw [hm1] at h0
    simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h0
  · intro hbil n x y
    have hshift : hirotaD 1 1 (fun x' y' ↦ f (x' + h * n) y')
        (fun x' y' ↦ f (x' + h * n) y') x y = hirotaD 1 1 f f (x + h * n) y := by
      simpa only [add_zero] using hirotaD_one_one_self_shift hsm (h * n) 0 x y
    rw [hshift, hbil (x + h * n) y]
    push_cast
    ring_nf

/-- **Delay reduction condition I** (eq. (14), ):
`log p_i - log q_i = h (p_i - q_i)` for `i = 1, ..., N`. -/
def DelayReductionCond1 (h : ℝ) {N : ℕ} (P : SolitonParams N) : Prop :=
  ∀ i : Fin N, Real.log (P.p i) - Real.log (P.q i) = h * (P.p i - P.q i)

theorem delayReductionCond1_iff (h : ℝ) {N : ℕ} (P : SolitonParams N) :
    DelayReductionCond1 h P ↔
      ∀ i : Fin N, Real.log (P.p i) - Real.log (P.q i) = h * (P.p i - P.q i) := by rfl

/-- Reduced exponential factor `Φ_j(z, y) = e^{(p_j - q_j) z - (p_j⁻¹ - q_j⁻¹) y + Φ_j^{(0)}}`
in eq. (16), where `Φ_j^{(0)} = ϕ_j^{(0)} + ψ_j^{(0)}`. -/
noncomputable def delayGramPhi1 {N : ℕ} (P : SolitonParams N) (z y : ℝ) (j : Fin N) : ℝ :=
  Real.exp ((P.p j - P.q j) * z - ((P.p j)⁻¹ - (P.q j)⁻¹) * y + P.phi0 j + P.psi0 j)

theorem delayGramPhi1_def {N : ℕ} (P : SolitonParams N) (z y : ℝ) (j : Fin N) :
    delayGramPhi1 P z y j =
      Real.exp ((P.p j - P.q j) * z - ((P.p j)⁻¹ - (P.q j)⁻¹) * y + P.phi0 j + P.psi0 j) := by
  rfl

theorem delayGramPhi1_pos {N : ℕ} (P : SolitonParams N) (z y : ℝ) (j : Fin N) :
    0 < delayGramPhi1 P z y j := Real.exp_pos _

/-- **Soliton phase reduction identity I** (eq. (15), `main.tex` L192–L200): under
`DelayReductionCond1 h P`, setting `z = x + h n` eliminates the discrete lattice index `n` from
`ϕ_j ψ_j = Φ_j(x + h n, y)`. -/
theorem solitonPhi_mul_solitonPsi_of_delayCond1 {h : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond1 h P) (n : ℤ) (x y : ℝ) (j : Fin N) :
    solitonPhi P n x y j * solitonPsi P n x y j = delayGramPhi1 P (x + h * n) y j := by
  rw [solitonPhi_mul_solitonPsi, hcond j, delayGramPhi1_def]
  congr 1
  ring

/-- Reduced Gram matrix `(δ_{ij} + Φ_j(z, y) / (p_i - q_j))_{1 ≤ i, j ≤ N}` in eq. (16). -/
noncomputable def delayGramMatrix1 {N : ℕ} (P : SolitonParams N) (z y : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + delayGramPhi1 P z y j / (P.p i - P.q j)

theorem delayGramMatrix1_def {N : ℕ} (P : SolitonParams N) (z y : ℝ) :
    delayGramMatrix1 P z y =
      Matrix.of fun i j ↦ (if i = j then 1 else 0) + delayGramPhi1 P z y j / (P.p i - P.q j) := by
  rfl

/-- $N$-soliton `f`-function `f(z, y) = det (delayGramMatrix1 P z y)` for Delay Reduction I
(eq. (16)). -/
noncomputable def delayGramTau1 {N : ℕ} (P : SolitonParams N) (z y : ℝ) : ℝ :=
  (delayGramMatrix1 P z y).det

theorem delayGramTau1_def {N : ℕ} (P : SolitonParams N) (z y : ℝ) :
    delayGramTau1 P z y = (delayGramMatrix1 P z y).det := by rfl

/-- At `n = 0`, `delayGramTau1 P z y` coincides identically with `gramTau P 0 z y`. -/
theorem delayGramTau1_eq_gramTau_zero {N : ℕ} (P : SolitonParams N) (z y : ℝ) :
    delayGramTau1 P z y = gramTau P 0 z y := by
  rw [delayGramTau1_def, gramTau_eq_det_gramMatrixCol, delayGramMatrix1_def, gramMatrixCol_def]
  congr 1
  ext i j
  simp only [of_apply, solitonPhi_mul_solitonPsi, delayGramPhi1_def, Int.cast_zero, zero_mul,
    add_zero]

/-- **Gram determinant reduction identity I** (`main.tex` L201–L202): under
`DelayReductionCond1 h P`, `f(x + h n, y) = τ_n(x, y)` for all `n ∈ ℤ` and `x, y ∈ ℝ`. -/
theorem delayGramTau1_eval_shift_eq_gramTau {h : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond1 h P) (n : ℤ) (x y : ℝ) :
    delayGramTau1 P (x + h * n) y = gramTau P n x y := by
  rw [delayGramTau1_def, gramTau_eq_det_gramMatrixCol, delayGramMatrix1_def, gramMatrixCol_def]
  congr 1
  ext i j
  simp only [of_apply, solitonPhi_mul_solitonPsi_of_delayCond1 hcond n x y j]

theorem smooth2D_delayGramTau1 {N : ℕ} (P : SolitonParams N) :
    Smooth2D (delayGramTau1 P) := by
  have heq : delayGramTau1 P = gramTau P 0 := by
    ext z y
    exact delayGramTau1_eq_gramTau_zero P z y
  rw [heq]
  exact smooth2D_gramTau P 0

theorem delayGramTau1_ge_one_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (z y : ℝ) :
    1 ≤ delayGramTau1 P z y := by
  rw [delayGramTau1_eq_gramTau_zero]
  exact gramTau_ge_one_of_orderedWaveNumbers hord 0 z y

theorem delayGramTau1_pos_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (z y : ℝ) :
    0 < delayGramTau1 P z y :=
  lt_of_lt_of_le zero_lt_one (delayGramTau1_ge_one_of_orderedWaveNumbers hord z y)

/-- **Main $N$-soliton solution theorem for Delay Reduction I** (eqs. (12), (16), (9)):
under `DelayReductionCond1 h P` and global positivity of `f(z, y) = delayGramTau1 P z y`, `f`
solves the delay bilinear equation (12), and `w(z, y) = ∂²/(∂z ∂y) log f(z, y)` satisfies both
`w(z, y) = f(z + h, y) f(z - h, y) / f(z, y)² - 1` (eq. (16)) and the delay 2DTL equation (9). -/
theorem isDelay2DToda1_gramSoliton {h : ℝ} {N : ℕ} (P : SolitonParams N)
    (hcond : DelayReductionCond1 h P) (hpos : ∀ z y, 0 < delayGramTau1 P z y) :
    IsDelay2DToda1Bilinear h (delayGramTau1 P) ∧
      (∀ z y, delayPotential1FromTau (delayGramTau1 P) z y =
        delayGramTau1 P (z + h) y * delayGramTau1 P (z - h) y /
          (delayGramTau1 P z y) ^ 2 - 1) ∧
      IsDelay2DToda1V h (delayPotential1FromTau (delayGramTau1 P)) := by
  have hbil0 := is2DTodaBilinear_gramTau P
  rw [is2DTodaBilinear_iff] at hbil0
  have hbil : IsDelay2DToda1Bilinear h (delayGramTau1 P) := by
    intro z y
    have h0 := hbil0 0 z y
    have htau0 : gramTau P 0 = delayGramTau1 P := by
      ext z' y'
      exact (delayGramTau1_eq_gramTau_zero P z' y').symm
    have htaup : gramTau P (0 + 1) z y = delayGramTau1 P (z + h) y := by
      rw [← delayGramTau1_eval_shift_eq_gramTau hcond]
      push_cast
      ring_nf
    have htaum : gramTau P (0 - 1) z y = delayGramTau1 P (z - h) y := by
      rw [← delayGramTau1_eval_shift_eq_gramTau hcond]
      push_cast
      ring_nf
    rw [htau0, htaup, htaum] at h0
    exact h0
  exact ⟨hbil, isDelay2DToda1V_and_potential_eq_of_bilinear
    (smooth2D_delayGramTau1 P) hpos hbil⟩

/-- Unconditional $N$-soliton theorem for Delay Reduction I on `OrderedWaveNumbers` families. -/
theorem isDelay2DToda1_gramSoliton_of_orderedWaveNumbers {h : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond1 h P) (hord : P.OrderedWaveNumbers) :
    IsDelay2DToda1Bilinear h (delayGramTau1 P) ∧
      (∀ z y, delayPotential1FromTau (delayGramTau1 P) z y =
        delayGramTau1 P (z + h) y * delayGramTau1 P (z - h) y /
          (delayGramTau1 P z y) ^ 2 - 1) ∧
      IsDelay2DToda1V h (delayPotential1FromTau (delayGramTau1 P)) :=
  isDelay2DToda1_gramSoliton P hcond (delayGramTau1_pos_of_orderedWaveNumbers hord)

/-! ### 3. Delay Reduction II: `V_n(t, s) = w(t + h n, s)` (Equations (23)–(31)) -/

/-- **Delay 2DTL equation II in `w` form** (eq. (24), , Villarroel–Ablowitz):
`(∂_z² - ∂_s²) log(1 + w(z, s)) = w(z + h, s) - 2 w(z, s) + w(z - h, s)` with `1 + w > 0`. -/
def IsDelay2DToda2V (h : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ z s, 0 < 1 + w z s) ∧
    ∀ z s, dAlembertian (fun z' s' ↦ Real.log (1 + w z' s')) z s =
      w (z + h) s - 2 * w z s + w (z - h) s

theorem isDelay2DToda2V_iff (h : ℝ) (w : ℝ → ℝ → ℝ) :
    IsDelay2DToda2V h w ↔
      (∀ z s, 0 < 1 + w z s) ∧
        ∀ z s, dAlembertian (fun z' s' ↦ Real.log (1 + w z' s')) z s =
          w (z + h) s - 2 * w z s + w (z - h) s := by rfl

/-- **Delay 2DTL equation II in `r` form** (eq. (25)):
`(∂_z² - ∂_s²) r(z, s) = e^{r(z+h, s)} - 2 e^{r(z, s)} + e^{r(z-h, s)}`. -/
def IsDelay2DToda2R (h : ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  ∀ z s, dAlembertian r z s =
    Real.exp (r (z + h) s) - 2 * Real.exp (r z s) + Real.exp (r (z - h) s)

theorem isDelay2DToda2R_iff (h : ℝ) (r : ℝ → ℝ → ℝ) :
    IsDelay2DToda2R h r ↔
      ∀ z s, dAlembertian r z s =
        Real.exp (r (z + h) s) - 2 * Real.exp (r z s) + Real.exp (r (z - h) s) := by rfl

/-- **Delay 2DTL equation II in `u` form** (eq. (26)):
`(∂_z² - ∂_s²) u(z, s) = e^{u(z-h, s) - u(z, s)} - e^{u(z, s) - u(z+h, s)}`. -/
def IsDelay2DToda2U (h : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ z s, dAlembertian u z s =
    Real.exp (u (z - h) s - u z s) - Real.exp (u z s - u (z + h) s)

theorem isDelay2DToda2U_iff (h : ℝ) (u : ℝ → ℝ → ℝ) :
    IsDelay2DToda2U h u ↔
      ∀ z s, dAlembertian u z s =
        Real.exp (u (z - h) s - u z s) - Real.exp (u z s - u (z + h) s) := by rfl

/-- **Hirota bilinear delay 2DTL equation II** (eq. (27)):
`(D_z² - D_s²) f(z, s) · f(z, s) = 2 (f(z + h, s) f(z - h, s) - f(z, s)²)`. -/
def IsDelay2DToda2Bilinear (h : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ z s, hirotaD 2 0 f f z s - hirotaD 0 2 f f z s =
    2 * (f (z + h) s * f (z - h) s - (f z s) ^ 2)

theorem isDelay2DToda2Bilinear_iff (h : ℝ) (f : ℝ → ℝ → ℝ) :
    IsDelay2DToda2Bilinear h f ↔
      ∀ z s, hirotaD 2 0 f f z s - hirotaD 0 2 f f z s =
        2 * (f (z + h) s * f (z - h) s - (f z s) ^ 2) := by rfl

/-- Dependent variable transformation `w(z, s) = (∂_z² - ∂_s²) log f(z, s)` (eq. (28)). -/
noncomputable def delayPotential2FromTau (f : ℝ → ℝ → ℝ) (z s : ℝ) : ℝ :=
  dAlembertian (fun z' s' ↦ Real.log (f z' s')) z s

theorem delayPotential2FromTau_def (f : ℝ → ℝ → ℝ) (z s : ℝ) :
    delayPotential2FromTau f z s =
      dAlembertian (fun z' s' ↦ Real.log (f z' s')) z s := by rfl

/-- Equivalence of eqs. (24) and (25) under `r(z, s) = log(1 + w(z, s))`. -/
theorem isDelay2DToda2R_of_V {h : ℝ} {w : ℝ → ℝ → ℝ} (hw : IsDelay2DToda2V h w) :
    IsDelay2DToda2R h (fun z s ↦ Real.log (1 + w z s)) := by
  intro z s
  rcases hw with ⟨hpos, heq⟩
  rw [heq z s, Real.exp_log (hpos (z + h) s), Real.exp_log (hpos z s),
    Real.exp_log (hpos (z - h) s)]
  ring

/-- Inverse dependent-variable transformation `w(z, s) = e^{r(z, s)} - 1` from eq. (25) to
eq. (24). -/
theorem isDelay2DToda2V_of_R {h : ℝ} {r : ℝ → ℝ → ℝ} (hr : IsDelay2DToda2R h r) :
    IsDelay2DToda2V h (fun z s ↦ Real.exp (r z s) - 1) := by
  refine ⟨fun z s ↦ by linarith [Real.exp_pos (r z s)], fun z s ↦ ?_⟩
  have hlog : (fun z' s' ↦ Real.log (1 + (Real.exp (r z' s') - 1))) = r := by
    ext z' s'
    ring_nf
    exact Real.log_exp (r z' s')
  rw [hlog, hr z s]
  ring

/-- Dependent-variable reduction `r(z, s) = u(z, s) - u(z + h, s)` from eq. (26) to eq. (25). -/
theorem isDelay2DToda2R_of_U {h : ℝ} {u : ℝ → ℝ → ℝ} (hsm : Smooth2D u)
    (hu : IsDelay2DToda2U h u) :
    IsDelay2DToda2R h (fun z s ↦ u z s - u (z + h) s) := by
  intro z s
  have hsh : Smooth2D (fun z' s' ↦ u (z' + h) s') := by
    simpa only [add_zero] using smooth2D_shift hsm h 0
  have hpx : partialX (fun z' s' ↦ u z' s' - u (z' + h) s') =
      fun z' s' ↦ partialX u z' s' - partialX (fun a b ↦ u (a + h) b) z' s' := by
    ext z' s'
    rw [partialX_def]
    exact ((hsm.hasDerivAt_x z' s').sub (hsh.hasDerivAt_x z' s')).deriv
  have hpy : partialY (fun z' s' ↦ u z' s' - u (z' + h) s') =
      fun z' s' ↦ partialY u z' s' - partialY (fun a b ↦ u (a + h) b) z' s' := by
    ext z' s'
    rw [partialY_def]
    exact ((hsm.hasDerivAt_y z' s').sub (hsh.hasDerivAt_y z' s')).deriv
  have hpxx : partialXX (fun z' s' ↦ u z' s' - u (z' + h) s') z s =
      partialX (partialX u) z s - partialX (partialX (fun a b ↦ u (a + h) b)) z s := by
    rw [partialXX_def, hpx, partialX_def]
    exact ((hsm.partialX.hasDerivAt_x z s).sub (hsh.partialX.hasDerivAt_x z s)).deriv
  have hpyy : partialYY (fun z' s' ↦ u z' s' - u (z' + h) s') z s =
      partialY (partialY u) z s - partialY (partialY (fun a b ↦ u (a + h) b)) z s := by
    rw [partialYY_def, hpy, partialY_def]
    exact ((hsm.partialY.hasDerivAt_y z s).sub (hsh.partialY.hasDerivAt_y z s)).deriv
  have hdal_sub : dAlembertian (fun z' s' ↦ u z' s' - u (z' + h) s') z s =
      dAlembertian u z s - dAlembertian (fun a b ↦ u (a + h) b) z s := by
    rw [dAlembertian_def, hpxx, hpyy, dAlembertian_def, dAlembertian_def,
      partialXX_def, partialYY_def, partialXX_def, partialYY_def]
    ring
  have hdal_s : dAlembertian (fun a b ↦ u (a + h) b) z s = dAlembertian u (z + h) s := by
    simpa only [add_zero] using dAlembertian_shift hsm h 0 z s
  rw [hdal_sub, hdal_s, hu z s, hu (z + h) s, add_sub_cancel_right]
  dsimp only
  rw [sub_add_cancel]
  linarith

/-- **Bilinear-to-nonlinear transformation for Delay Reduction II** (eqs. (27)–(28) → eq. (24)). -/
theorem isDelay2DToda2V_and_potential_eq_of_bilinear {h : ℝ} {f : ℝ → ℝ → ℝ}
    (hsm : Smooth2D f) (hpos : ∀ z s, 0 < f z s) (hbil : IsDelay2DToda2Bilinear h f) :
    (∀ z s, delayPotential2FromTau f z s = f (z + h) s * f (z - h) s / (f z s) ^ 2 - 1) ∧
      IsDelay2DToda2V h (delayPotential2FromTau f) := by
  have hne : ∀ z s, f z s ≠ 0 := fun z s ↦ (hpos z s).ne'
  have hratio : ∀ z s, delayPotential2FromTau f z s =
      f (z + h) s * f (z - h) s / (f z s) ^ 2 - 1 := by
    intro z s
    rw [delayPotential2FromTau_def, dAlembertian_log_eq_hirotaD hsm hne z s, hbil z s]
    have hf0 : f z s ≠ 0 := hne z s
    field_simp
  refine ⟨hratio, ?_⟩
  rw [isDelay2DToda2V_iff]
  simpa only [← delayPotential2FromTau_def, add_zero, sub_zero] using
    dAlembertian_log_one_add_of_ratio hsm hpos h 0 (fun _ _ ↦ rfl)
      (fun z s ↦ by
        rw [← delayPotential2FromTau_def]
        simpa only [add_zero, sub_zero] using hratio z s)

/-- **Delay reduction equivalence II** (eq. (23) → eq. (24)): for smooth `w`,
`V_n(t, s) = w(t + h n, s)` solves the `(t, s)`-2DTL equation (19) iff `w` solves eq. (24). -/
theorem is2DTodaWaveV_delayShift2_iff {h : ℝ} {w : ℝ → ℝ → ℝ} (hsm : Smooth2D w) :
    Is2DTodaWaveV (fun n t s ↦ w (t + h * n) s) ↔ IsDelay2DToda2V h w := by
  rw [is2DTodaWaveV_iff, isDelay2DToda2V_iff]
  constructor
  · rintro ⟨hpos, heq⟩
    refine ⟨fun z s ↦ ?_, fun z s ↦ ?_⟩
    · simpa using hpos 0 z s
    · have h0 := heq 0 z s
      simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at h0
      have hm1 : ((0 - 1 : ℤ) : ℝ) = -1 := by norm_num
      rw [hm1] at h0
      simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h0
  · rintro ⟨hpos, heq⟩
    refine ⟨fun n t s ↦ hpos (t + h * n) s, fun n t s ↦ ?_⟩
    have h1w : Smooth2D (fun z' s' ↦ 1 + w z' s') := by
      rw [smooth2D_iff]
      exact contDiff_const.add ((smooth2D_iff w).mp hsm)
    have hlog_sm : Smooth2D (fun z' s' ↦ Real.log (1 + w z' s')) := h1w.log hpos
    have hshift : dAlembertian (fun t' s' ↦ Real.log (1 + w (t' + h * n) s')) t s =
        dAlembertian (fun z' s' ↦ Real.log (1 + w z' s')) (t + h * n) s := by
      simpa only [add_zero] using dAlembertian_shift hlog_sm (h * n) 0 t s
    rw [hshift, heq (t + h * n) s]
    push_cast
    ring_nf

/-- Equivalence between `Is2DTodaWaveBilinear` on `τ_n(t, s) = f(t + h n, s)` and eq. (27). -/
theorem is2DTodaWaveBilinear_delayShift2_iff {h : ℝ} {f : ℝ → ℝ → ℝ} (hsm : Smooth2D f) :
    Is2DTodaWaveBilinear (fun n t s ↦ f (t + h * n) s) ↔ IsDelay2DToda2Bilinear h f := by
  rw [is2DTodaWaveBilinear_iff, isDelay2DToda2Bilinear_iff]
  constructor
  · intro hbil z s
    have h0 := hbil 0 z s
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at h0
    have hm1 : ((0 - 1 : ℤ) : ℝ) = -1 := by norm_num
    rw [hm1] at h0
    simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h0
  · intro hbil n t s
    have hs1 : hirotaD 2 0 (fun t' s' ↦ f (t' + h * n) s') (fun t' s' ↦ f (t' + h * n) s') t s =
        hirotaD 2 0 f f (t + h * n) s := by
      simpa only [add_zero] using hirotaD_two_zero_self_shift hsm (h * n) 0 t s
    have hs2 : hirotaD 0 2 (fun t' s' ↦ f (t' + h * n) s') (fun t' s' ↦ f (t' + h * n) s') t s =
        hirotaD 0 2 f f (t + h * n) s := by
      simpa only [add_zero] using hirotaD_zero_two_self_shift hsm (h * n) 0 t s
    rw [hs1, hs2, hbil (t + h * n) s]
    push_cast
    ring_nf

/-- **Delay reduction condition II** (eq. (29), ):
`log p_i - log q_i = (h / 2) (p_i - p_i⁻¹ - q_i + q_i⁻¹)` for `i = 1, ..., N`. -/
def DelayReductionCond2 (h : ℝ) {N : ℕ} (P : SolitonParams N) : Prop :=
  ∀ i : Fin N,
    Real.log (P.p i) - Real.log (P.q i) =
      (h / 2) * (P.p i - (P.p i)⁻¹ - P.q i + (P.q i)⁻¹)

theorem delayReductionCond2_iff (h : ℝ) {N : ℕ} (P : SolitonParams N) :
    DelayReductionCond2 h P ↔
      ∀ i : Fin N,
        Real.log (P.p i) - Real.log (P.q i) =
          (h / 2) * (P.p i - (P.p i)⁻¹ - P.q i + (P.q i)⁻¹) := by rfl

/-- Reduced exponential factor
`Φ_j(z, s) = exp((p_j - p_j⁻¹ - q_j + q_j⁻¹) z / 2 + (p_j + p_j⁻¹ - q_j - q_j⁻¹) s / 2 + Φ_j^{(0)})`
in eq. (31). -/
noncomputable def delayGramPhi2 {N : ℕ} (P : SolitonParams N) (z s : ℝ) (j : Fin N) : ℝ :=
  Real.exp ((1 / 2) * (P.p j - (P.p j)⁻¹ - P.q j + (P.q j)⁻¹) * z +
    (1 / 2) * (P.p j + (P.p j)⁻¹ - P.q j - (P.q j)⁻¹) * s + P.phi0 j + P.psi0 j)

theorem delayGramPhi2_def {N : ℕ} (P : SolitonParams N) (z s : ℝ) (j : Fin N) :
    delayGramPhi2 P z s j =
      Real.exp ((1 / 2) * (P.p j - (P.p j)⁻¹ - P.q j + (P.q j)⁻¹) * z +
        (1 / 2) * (P.p j + (P.p j)⁻¹ - P.q j - (P.q j)⁻¹) * s + P.phi0 j + P.psi0 j) := by
  rfl

theorem delayGramPhi2_pos {N : ℕ} (P : SolitonParams N) (z s : ℝ) (j : Fin N) :
    0 < delayGramPhi2 P z s j := Real.exp_pos _

/-- **Soliton phase reduction identity II** (eq. (30), `main.tex` L303–L313): under
`DelayReductionCond2 h P`, setting `z = t + h n` gives
`ϕ_j(n, t, s) ψ_j(n, t, s) = Φ_j(t + h n, s)`. -/
theorem solitonWavePhi_mul_solitonWavePsi_of_delayCond2 {h : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond2 h P) (n : ℤ) (t s : ℝ) (j : Fin N) :
    solitonWavePhi P n t s j * solitonWavePsi P n t s j = delayGramPhi2 P (t + h * n) s j := by
  rw [solitonWavePhi_mul_solitonWavePsi, hcond j, delayGramPhi2_def]
  congr 1
  ring

/-- Reduced Gram matrix `(δ_{ij} + Φ_j(z, s) / (p_i - q_j))_{1 ≤ i, j ≤ N}` in eq. (31). -/
noncomputable def delayGramMatrix2 {N : ℕ} (P : SolitonParams N) (z s : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + delayGramPhi2 P z s j / (P.p i - P.q j)

theorem delayGramMatrix2_def {N : ℕ} (P : SolitonParams N) (z s : ℝ) :
    delayGramMatrix2 P z s =
      Matrix.of fun i j ↦ (if i = j then 1 else 0) + delayGramPhi2 P z s j / (P.p i - P.q j) := by
  rfl

/-- $N$-soliton `f`-function `f(z, s) = det (delayGramMatrix2 P z s)` for Delay Reduction II
(eq. (31)). -/
noncomputable def delayGramTau2 {N : ℕ} (P : SolitonParams N) (z s : ℝ) : ℝ :=
  (delayGramMatrix2 P z s).det

theorem delayGramTau2_def {N : ℕ} (P : SolitonParams N) (z s : ℝ) :
    delayGramTau2 P z s = (delayGramMatrix2 P z s).det := by rfl

/-- At `n = 0`, `delayGramTau2 P z s` coincides identically with `gramWaveTau P 0 z s`. -/
theorem delayGramTau2_eq_gramWaveTau_zero {N : ℕ} (P : SolitonParams N) (z s : ℝ) :
    delayGramTau2 P z s = gramWaveTau P 0 z s := by
  rw [delayGramTau2_def, gramWaveTau_eq_pullback, pullbackLightCone_def,
    gramTau_eq_det_gramMatrixCol, delayGramMatrix2_def, gramMatrixCol_def]
  congr 1
  ext i j
  simp only [of_apply, ← solitonWavePhi_eq_pullback, ← solitonWavePsi_eq_pullback,
    solitonWavePhi_mul_solitonWavePsi, delayGramPhi2_def, Int.cast_zero, zero_mul, add_zero]

/-- **Gram determinant reduction identity II** (`main.tex` L315–L316): under
`DelayReductionCond2 h P`, `f(t + h n, s) = τ_n(t, s)` for all `n ∈ ℤ` and `t, s ∈ ℝ`. -/
theorem delayGramTau2_eval_shift_eq_gramWaveTau {h : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond2 h P) (n : ℤ) (t s : ℝ) :
    delayGramTau2 P (t + h * n) s = gramWaveTau P n t s := by
  rw [delayGramTau2_def, gramWaveTau_eq_pullback, pullbackLightCone_def,
    gramTau_eq_det_gramMatrixCol, delayGramMatrix2_def, gramMatrixCol_def]
  congr 1
  ext i j
  simp only [of_apply, ← solitonWavePhi_eq_pullback, ← solitonWavePsi_eq_pullback,
    solitonWavePhi_mul_solitonWavePsi_of_delayCond2 hcond n t s j]

theorem smooth2D_delayGramTau2 {N : ℕ} (P : SolitonParams N) :
    Smooth2D (delayGramTau2 P) := by
  have heq : delayGramTau2 P = gramWaveTau P 0 := by
    ext z s
    exact delayGramTau2_eq_gramWaveTau_zero P z s
  rw [heq]
  exact smooth2D_gramWaveTau P 0

theorem delayGramTau2_ge_one_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (z s : ℝ) :
    1 ≤ delayGramTau2 P z s := by
  rw [delayGramTau2_eq_gramWaveTau_zero, gramWaveTau_eq_pullback, pullbackLightCone_def]
  exact gramTau_ge_one_of_orderedWaveNumbers hord 0 (lightConeX z s) (lightConeY z s)

theorem delayGramTau2_pos_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (z s : ℝ) :
    0 < delayGramTau2 P z s :=
  lt_of_lt_of_le zero_lt_one (delayGramTau2_ge_one_of_orderedWaveNumbers hord z s)

/-- **Main $N$-soliton solution theorem for Delay Reduction II** (eqs. (27), (31), (24)):
under `DelayReductionCond2 h P` and global positivity of `f(z, s) = delayGramTau2 P z s`, `f`
solves the delay bilinear equation (27), and `w(z, s) = (∂_z² - ∂_s²) log f(z, s)` satisfies both
`w(z, s) = f(z + h, s) f(z - h, s) / f(z, s)² - 1` (eq. (31)) and the Villarroel–Ablowitz delay
2DTL equation (24). -/
theorem isDelay2DToda2_gramSoliton {h : ℝ} {N : ℕ} (P : SolitonParams N)
    (hcond : DelayReductionCond2 h P) (hpos : ∀ z s, 0 < delayGramTau2 P z s) :
    IsDelay2DToda2Bilinear h (delayGramTau2 P) ∧
      (∀ z s, delayPotential2FromTau (delayGramTau2 P) z s =
        delayGramTau2 P (z + h) s * delayGramTau2 P (z - h) s /
          (delayGramTau2 P z s) ^ 2 - 1) ∧
      IsDelay2DToda2V h (delayPotential2FromTau (delayGramTau2 P)) := by
  have htau_pos : ∀ n x y, 0 < gramTau P n x y := by
    intro n x y
    have hx : lightConeX (x + y) (x - y) = x := by rw [lightConeX_def]; ring
    have hy : lightConeY (x + y) (x - y) = y := by rw [lightConeY_def]; ring
    have hgw : 0 < gramWaveTau P n (x + y) (x - y) := by
      rw [← delayGramTau2_eval_shift_eq_gramWaveTau hcond]
      exact hpos _ _
    rw [gramWaveTau_eq_pullback, pullbackLightCone_def, hx, hy] at hgw
    exact hgw
  have hwave := (is2DTodaWaveBilinear_gramWaveTau P htau_pos).1
  rw [is2DTodaWaveBilinear_iff] at hwave
  have hbil : IsDelay2DToda2Bilinear h (delayGramTau2 P) := by
    intro z s
    have h0 := hwave 0 z s
    have htau0 : gramWaveTau P 0 = delayGramTau2 P := by
      ext z' s'
      exact (delayGramTau2_eq_gramWaveTau_zero P z' s').symm
    have htaup : gramWaveTau P (0 + 1) z s = delayGramTau2 P (z + h) s := by
      rw [← delayGramTau2_eval_shift_eq_gramWaveTau hcond]
      push_cast
      ring_nf
    have htaum : gramWaveTau P (0 - 1) z s = delayGramTau2 P (z - h) s := by
      rw [← delayGramTau2_eval_shift_eq_gramWaveTau hcond]
      push_cast
      ring_nf
    rw [htau0, htaup, htaum] at h0
    exact h0
  exact ⟨hbil, isDelay2DToda2V_and_potential_eq_of_bilinear
    (smooth2D_delayGramTau2 P) hpos hbil⟩

/-- Unconditional $N$-soliton theorem for Delay Reduction II on `OrderedWaveNumbers` families. -/
theorem isDelay2DToda2_gramSoliton_of_orderedWaveNumbers {h : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond2 h P) (hord : P.OrderedWaveNumbers) :
    IsDelay2DToda2Bilinear h (delayGramTau2 P) ∧
      (∀ z s, delayPotential2FromTau (delayGramTau2 P) z s =
        delayGramTau2 P (z + h) s * delayGramTau2 P (z - h) s /
          (delayGramTau2 P z s) ^ 2 - 1) ∧
      IsDelay2DToda2V h (delayPotential2FromTau (delayGramTau2 P)) :=
  isDelay2DToda2_gramSoliton P hcond (delayGramTau2_pos_of_orderedWaveNumbers hord)

/-! ### 4. Delay Reduction III: `V_n(t, s) = w(t + h₁ n, s + h₂ n)` (Equations (32)–(38)) -/

/-- **Delay 2DTL equation III in `w` form** (eq. (33), ):
`(∂_{z₁}² - ∂_{z₂}²) log(1 + w(z₁, z₂)) = w(z₁ + h₁, z₂ + h₂) - 2 w(z₁, z₂) + w(z₁ - h₁, z₂ - h₂)`
with `1 + w > 0`. -/
def IsDelay2DToda3V (h₁ h₂ : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ z₁ z₂, 0 < 1 + w z₁ z₂) ∧
    ∀ z₁ z₂, dAlembertian (fun z₁' z₂' ↦ Real.log (1 + w z₁' z₂')) z₁ z₂ =
      w (z₁ + h₁) (z₂ + h₂) - 2 * w z₁ z₂ + w (z₁ - h₁) (z₂ - h₂)

theorem isDelay2DToda3V_iff (h₁ h₂ : ℝ) (w : ℝ → ℝ → ℝ) :
    IsDelay2DToda3V h₁ h₂ w ↔
      (∀ z₁ z₂, 0 < 1 + w z₁ z₂) ∧
        ∀ z₁ z₂, dAlembertian (fun z₁' z₂' ↦ Real.log (1 + w z₁' z₂')) z₁ z₂ =
          w (z₁ + h₁) (z₂ + h₂) - 2 * w z₁ z₂ + w (z₁ - h₁) (z₂ - h₂) := by rfl

/-- **Delay 2DTL equation III in `r` form** (eq. (34)):
`(∂_{z₁}² - ∂_{z₂}²) r(z₁, z₂) = e^{r(z₁+h₁, z₂+h₂)} - 2 e^{r(z₁, z₂)} + e^{r(z₁-h₁, z₂-h₂)}`. -/
def IsDelay2DToda3R (h₁ h₂ : ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  ∀ z₁ z₂, dAlembertian r z₁ z₂ =
    Real.exp (r (z₁ + h₁) (z₂ + h₂)) - 2 * Real.exp (r z₁ z₂) +
      Real.exp (r (z₁ - h₁) (z₂ - h₂))

theorem isDelay2DToda3R_iff (h₁ h₂ : ℝ) (r : ℝ → ℝ → ℝ) :
    IsDelay2DToda3R h₁ h₂ r ↔
      ∀ z₁ z₂, dAlembertian r z₁ z₂ =
        Real.exp (r (z₁ + h₁) (z₂ + h₂)) - 2 * Real.exp (r z₁ z₂) +
          Real.exp (r (z₁ - h₁) (z₂ - h₂)) := by rfl

/-- **Delay 2DTL equation III in `u` form** (eq. (35)):
`(∂_{z₁}² - ∂_{z₂}²) u(z₁, z₂) =`
`e^{u(z₁-h₁, z₂-h₂) - u(z₁, z₂)} - e^{u(z₁, z₂) - u(z₁+h₁, z₂+h₂)}`. -/
def IsDelay2DToda3U (h₁ h₂ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ z₁ z₂, dAlembertian u z₁ z₂ =
    Real.exp (u (z₁ - h₁) (z₂ - h₂) - u z₁ z₂) - Real.exp (u z₁ z₂ - u (z₁ + h₁) (z₂ + h₂))

theorem isDelay2DToda3U_iff (h₁ h₂ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsDelay2DToda3U h₁ h₂ u ↔
      ∀ z₁ z₂, dAlembertian u z₁ z₂ =
        Real.exp (u (z₁ - h₁) (z₂ - h₂) - u z₁ z₂) -
          Real.exp (u z₁ z₂ - u (z₁ + h₁) (z₂ + h₂)) := by rfl

/-- **Hirota bilinear delay 2DTL equation III**:
`(D_{z₁}² - D_{z₂}²) f(z₁, z₂) · f(z₁, z₂) =`
`2 (f(z₁ + h₁, z₂ + h₂) f(z₁ - h₁, z₂ - h₂) - f(z₁, z₂)²)`. -/
def IsDelay2DToda3Bilinear (h₁ h₂ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ z₁ z₂, hirotaD 2 0 f f z₁ z₂ - hirotaD 0 2 f f z₁ z₂ =
    2 * (f (z₁ + h₁) (z₂ + h₂) * f (z₁ - h₁) (z₂ - h₂) - (f z₁ z₂) ^ 2)

theorem isDelay2DToda3Bilinear_iff (h₁ h₂ : ℝ) (f : ℝ → ℝ → ℝ) :
    IsDelay2DToda3Bilinear h₁ h₂ f ↔
      ∀ z₁ z₂, hirotaD 2 0 f f z₁ z₂ - hirotaD 0 2 f f z₁ z₂ =
        2 * (f (z₁ + h₁) (z₂ + h₂) * f (z₁ - h₁) (z₂ - h₂) - (f z₁ z₂) ^ 2) := by rfl

/-- Dependent variable transformation `w(z₁, z₂) = (∂_{z₁}² - ∂_{z₂}²) log f(z₁, z₂)`
(eq. (37)). -/
noncomputable def delayPotential3FromTau (f : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  dAlembertian (fun z₁' z₂' ↦ Real.log (f z₁' z₂')) z₁ z₂

theorem delayPotential3FromTau_def (f : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    delayPotential3FromTau f z₁ z₂ =
      dAlembertian (fun z₁' z₂' ↦ Real.log (f z₁' z₂')) z₁ z₂ := by rfl

/-- Equivalence of eqs. (33) and (34) under `r(z₁, z₂) = log(1 + w(z₁, z₂))`. -/
theorem isDelay2DToda3R_of_V {h₁ h₂ : ℝ} {w : ℝ → ℝ → ℝ} (hw : IsDelay2DToda3V h₁ h₂ w) :
    IsDelay2DToda3R h₁ h₂ (fun z₁ z₂ ↦ Real.log (1 + w z₁ z₂)) := by
  intro z₁ z₂
  rcases hw with ⟨hpos, heq⟩
  rw [heq z₁ z₂, Real.exp_log (hpos (z₁ + h₁) (z₂ + h₂)), Real.exp_log (hpos z₁ z₂),
    Real.exp_log (hpos (z₁ - h₁) (z₂ - h₂))]
  ring

/-- Inverse dependent-variable transformation `w(z₁, z₂) = e^{r(z₁, z₂)} - 1` from eq. (34) to
eq. (33). -/
theorem isDelay2DToda3V_of_R {h₁ h₂ : ℝ} {r : ℝ → ℝ → ℝ} (hr : IsDelay2DToda3R h₁ h₂ r) :
    IsDelay2DToda3V h₁ h₂ (fun z₁ z₂ ↦ Real.exp (r z₁ z₂) - 1) := by
  refine ⟨fun z₁ z₂ ↦ by linarith [Real.exp_pos (r z₁ z₂)], fun z₁ z₂ ↦ ?_⟩
  have hlog : (fun z₁' z₂' ↦ Real.log (1 + (Real.exp (r z₁' z₂') - 1))) = r := by
    ext z₁' z₂'
    ring_nf
    exact Real.log_exp (r z₁' z₂')
  rw [hlog, hr z₁ z₂]
  ring

/-- Dependent-variable reduction `r(z₁, z₂) = u(z₁, z₂) - u(z₁ + h₁, z₂ + h₂)` from eq. (35) to
eq. (34). -/
theorem isDelay2DToda3R_of_U {h₁ h₂ : ℝ} {u : ℝ → ℝ → ℝ} (hsm : Smooth2D u)
    (hu : IsDelay2DToda3U h₁ h₂ u) :
    IsDelay2DToda3R h₁ h₂ (fun z₁ z₂ ↦ u z₁ z₂ - u (z₁ + h₁) (z₂ + h₂)) := by
  intro z₁ z₂
  have hsh : Smooth2D (fun z₁' z₂' ↦ u (z₁' + h₁) (z₂' + h₂)) := smooth2D_shift hsm h₁ h₂
  have hpx : partialX (fun z₁' z₂' ↦ u z₁' z₂' - u (z₁' + h₁) (z₂' + h₂)) =
      fun z₁' z₂' ↦ partialX u z₁' z₂' - partialX (fun a b ↦ u (a + h₁) (b + h₂)) z₁' z₂' := by
    ext z₁' z₂'
    rw [partialX_def]
    exact ((hsm.hasDerivAt_x z₁' z₂').sub (hsh.hasDerivAt_x z₁' z₂')).deriv
  have hpy : partialY (fun z₁' z₂' ↦ u z₁' z₂' - u (z₁' + h₁) (z₂' + h₂)) =
      fun z₁' z₂' ↦ partialY u z₁' z₂' - partialY (fun a b ↦ u (a + h₁) (b + h₂)) z₁' z₂' := by
    ext z₁' z₂'
    rw [partialY_def]
    exact ((hsm.hasDerivAt_y z₁' z₂').sub (hsh.hasDerivAt_y z₁' z₂')).deriv
  have hpxx : partialXX (fun z₁' z₂' ↦ u z₁' z₂' - u (z₁' + h₁) (z₂' + h₂)) z₁ z₂ =
      partialX (partialX u) z₁ z₂ - partialX (partialX (fun a b ↦ u (a + h₁) (b + h₂))) z₁ z₂ := by
    rw [partialXX_def, hpx, partialX_def]
    exact ((hsm.partialX.hasDerivAt_x z₁ z₂).sub (hsh.partialX.hasDerivAt_x z₁ z₂)).deriv
  have hpyy : partialYY (fun z₁' z₂' ↦ u z₁' z₂' - u (z₁' + h₁) (z₂' + h₂)) z₁ z₂ =
      partialY (partialY u) z₁ z₂ - partialY (partialY (fun a b ↦ u (a + h₁) (b + h₂))) z₁ z₂ := by
    rw [partialYY_def, hpy, partialY_def]
    exact ((hsm.partialY.hasDerivAt_y z₁ z₂).sub (hsh.partialY.hasDerivAt_y z₁ z₂)).deriv
  have hdal_sub : dAlembertian (fun z₁' z₂' ↦ u z₁' z₂' - u (z₁' + h₁) (z₂' + h₂)) z₁ z₂ =
      dAlembertian u z₁ z₂ - dAlembertian (fun a b ↦ u (a + h₁) (b + h₂)) z₁ z₂ := by
    rw [dAlembertian_def, hpxx, hpyy, dAlembertian_def, dAlembertian_def,
      partialXX_def, partialYY_def, partialXX_def, partialYY_def]
    ring
  rw [hdal_sub, dAlembertian_shift hsm h₁ h₂ z₁ z₂, hu z₁ z₂, hu (z₁ + h₁) (z₂ + h₂),
    add_sub_cancel_right, add_sub_cancel_right]
  dsimp only
  rw [sub_add_cancel, sub_add_cancel]
  linarith

/-- **Bilinear-to-nonlinear transformation for Delay Reduction III**. -/
theorem isDelay2DToda3V_and_potential_eq_of_bilinear {h₁ h₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hsm : Smooth2D f) (hpos : ∀ z₁ z₂, 0 < f z₁ z₂) (hbil : IsDelay2DToda3Bilinear h₁ h₂ f) :
    (∀ z₁ z₂, delayPotential3FromTau f z₁ z₂ =
        f (z₁ + h₁) (z₂ + h₂) * f (z₁ - h₁) (z₂ - h₂) / (f z₁ z₂) ^ 2 - 1) ∧
      IsDelay2DToda3V h₁ h₂ (delayPotential3FromTau f) := by
  have hne : ∀ z₁ z₂, f z₁ z₂ ≠ 0 := fun z₁ z₂ ↦ (hpos z₁ z₂).ne'
  have hratio : ∀ z₁ z₂, delayPotential3FromTau f z₁ z₂ =
      f (z₁ + h₁) (z₂ + h₂) * f (z₁ - h₁) (z₂ - h₂) / (f z₁ z₂) ^ 2 - 1 := by
    intro z₁ z₂
    rw [delayPotential3FromTau_def, dAlembertian_log_eq_hirotaD hsm hne z₁ z₂, hbil z₁ z₂]
    have hf0 : f z₁ z₂ ≠ 0 := hne z₁ z₂
    field_simp
  exact ⟨hratio, dAlembertian_log_one_add_of_ratio hsm hpos h₁ h₂ (fun _ _ ↦ rfl) hratio⟩

/-- **Delay reduction equivalence III** (eq. (32) → eq. (33)): for smooth `w`,
`V_n(t, s) = w(t + h₁ n, s + h₂ n)` solves the `(t, s)`-2DTL equation (19) iff `w` solves
eq. (33). -/
theorem is2DTodaWaveV_delayShift3_iff {h₁ h₂ : ℝ} {w : ℝ → ℝ → ℝ} (hsm : Smooth2D w) :
    Is2DTodaWaveV (fun n t s ↦ w (t + h₁ * n) (s + h₂ * n)) ↔ IsDelay2DToda3V h₁ h₂ w := by
  rw [is2DTodaWaveV_iff, isDelay2DToda3V_iff]
  constructor
  · rintro ⟨hpos, heq⟩
    refine ⟨fun z₁ z₂ ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · simpa using hpos 0 z₁ z₂
    · have h0 := heq 0 z₁ z₂
      simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at h0
      have hm1 : ((0 - 1 : ℤ) : ℝ) = -1 := by norm_num
      rw [hm1] at h0
      simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h0
  · rintro ⟨hpos, heq⟩
    refine ⟨fun n t s ↦ hpos (t + h₁ * n) (s + h₂ * n), fun n t s ↦ ?_⟩
    have h1w : Smooth2D (fun z₁' z₂' ↦ 1 + w z₁' z₂') := by
      rw [smooth2D_iff]
      exact contDiff_const.add ((smooth2D_iff w).mp hsm)
    have hlog_sm : Smooth2D (fun z₁' z₂' ↦ Real.log (1 + w z₁' z₂')) := h1w.log hpos
    rw [dAlembertian_shift hlog_sm (h₁ * n) (h₂ * n) t s, heq (t + h₁ * n) (s + h₂ * n)]
    push_cast
    ring_nf

/-- Equivalence between `Is2DTodaWaveBilinear` on `τ_n(t, s) = f(t + h₁ n, s + h₂ n)` and
`IsDelay2DToda3Bilinear h₁ h₂ f`. -/
theorem is2DTodaWaveBilinear_delayShift3_iff {h₁ h₂ : ℝ} {f : ℝ → ℝ → ℝ} (hsm : Smooth2D f) :
    Is2DTodaWaveBilinear (fun n t s ↦ f (t + h₁ * n) (s + h₂ * n)) ↔
      IsDelay2DToda3Bilinear h₁ h₂ f := by
  rw [is2DTodaWaveBilinear_iff, isDelay2DToda3Bilinear_iff]
  constructor
  · intro hbil z₁ z₂
    have h0 := hbil 0 z₁ z₂
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at h0
    have hm1 : ((0 - 1 : ℤ) : ℝ) = -1 := by norm_num
    rw [hm1] at h0
    simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using h0
  · intro hbil n t s
    rw [hirotaD_two_zero_self_shift hsm (h₁ * n) (h₂ * n) t s,
      hirotaD_zero_two_self_shift hsm (h₁ * n) (h₂ * n) t s, hbil (t + h₁ * n) (s + h₂ * n)]
    push_cast
    ring_nf

/-- **Delay reduction condition III** (eq. (36), ):
`log p_i - log q_i = (h₁ / 2) (p_i - p_i⁻¹ - q_i + q_i⁻¹) + (h₂ / 2) (p_i + p_i⁻¹ - q_i - q_i⁻¹)`
for `i = 1, ..., N`. -/
def DelayReductionCond3 (h₁ h₂ : ℝ) {N : ℕ} (P : SolitonParams N) : Prop :=
  ∀ i : Fin N,
    Real.log (P.p i) - Real.log (P.q i) =
      (h₁ / 2) * (P.p i - (P.p i)⁻¹ - P.q i + (P.q i)⁻¹) +
        (h₂ / 2) * (P.p i + (P.p i)⁻¹ - P.q i - (P.q i)⁻¹)

theorem delayReductionCond3_iff (h₁ h₂ : ℝ) {N : ℕ} (P : SolitonParams N) :
    DelayReductionCond3 h₁ h₂ P ↔
      ∀ i : Fin N,
        Real.log (P.p i) - Real.log (P.q i) =
          (h₁ / 2) * (P.p i - (P.p i)⁻¹ - P.q i + (P.q i)⁻¹) +
            (h₂ / 2) * (P.p i + (P.p i)⁻¹ - P.q i - (P.q i)⁻¹) := by rfl

/-- Reduced exponential factor `Φ_j(z₁, z₂)` in eq. (37). -/
noncomputable def delayGramPhi3 {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) (j : Fin N) : ℝ :=
  Real.exp ((1 / 2) * (P.p j - (P.p j)⁻¹ - P.q j + (P.q j)⁻¹) * z₁ +
    (1 / 2) * (P.p j + (P.p j)⁻¹ - P.q j - (P.q j)⁻¹) * z₂ + P.phi0 j + P.psi0 j)

theorem delayGramPhi3_def {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) (j : Fin N) :
    delayGramPhi3 P z₁ z₂ j =
      Real.exp ((1 / 2) * (P.p j - (P.p j)⁻¹ - P.q j + (P.q j)⁻¹) * z₁ +
        (1 / 2) * (P.p j + (P.p j)⁻¹ - P.q j - (P.q j)⁻¹) * z₂ + P.phi0 j + P.psi0 j) := by
  rfl

theorem delayGramPhi3_eq_delayGramPhi2 {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) (j : Fin N) :
    delayGramPhi3 P z₁ z₂ j = delayGramPhi2 P z₁ z₂ j := by rfl

/-- **Soliton phase reduction identity III**: under `DelayReductionCond3 h₁ h₂ P`, setting
`z₁ = t + h₁ n` and `z₂ = s + h₂ n` gives `ϕ_j(n, t, s) ψ_j(n, t, s) = Φ_j(t + h₁ n, s + h₂ n)`. -/
theorem solitonWavePhi_mul_solitonWavePsi_of_delayCond3 {h₁ h₂ : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond3 h₁ h₂ P) (n : ℤ) (t s : ℝ) (j : Fin N) :
    solitonWavePhi P n t s j * solitonWavePsi P n t s j =
      delayGramPhi3 P (t + h₁ * n) (s + h₂ * n) j := by
  rw [solitonWavePhi_mul_solitonWavePsi, hcond j, delayGramPhi3_def]
  congr 1
  ring

/-- Reduced Gram matrix `(δ_{ij} + Φ_j(z₁, z₂) / (p_i - q_j))_{1 ≤ i, j ≤ N}` in eq. (37). -/
noncomputable def delayGramMatrix3 {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + delayGramPhi3 P z₁ z₂ j / (P.p i - P.q j)

theorem delayGramMatrix3_def {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) :
    delayGramMatrix3 P z₁ z₂ =
      Matrix.of fun i j ↦ (if i = j then 1 else 0) + delayGramPhi3 P z₁ z₂ j / (P.p i - P.q j) := by
  rfl

/-- $N$-soliton `f`-function `f(z₁, z₂) = det (delayGramMatrix3 P z₁ z₂)` for Delay Reduction III
(eq. (37)). -/
noncomputable def delayGramTau3 {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) : ℝ :=
  (delayGramMatrix3 P z₁ z₂).det

theorem delayGramTau3_def {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) :
    delayGramTau3 P z₁ z₂ = (delayGramMatrix3 P z₁ z₂).det := by rfl

theorem delayGramTau3_eq_delayGramTau2 {N : ℕ} (P : SolitonParams N) (z₁ z₂ : ℝ) :
    delayGramTau3 P z₁ z₂ = delayGramTau2 P z₁ z₂ := by rfl

/-- **Gram determinant reduction identity III**: under `DelayReductionCond3 h₁ h₂ P`,
`f(t + h₁ n, s + h₂ n) = τ_n(t, s)` for all `n ∈ ℤ` and `t, s ∈ ℝ`. -/
theorem delayGramTau3_eval_shift_eq_gramWaveTau {h₁ h₂ : ℝ} {N : ℕ} {P : SolitonParams N}
    (hcond : DelayReductionCond3 h₁ h₂ P) (n : ℤ) (t s : ℝ) :
    delayGramTau3 P (t + h₁ * n) (s + h₂ * n) = gramWaveTau P n t s := by
  rw [delayGramTau3_def, gramWaveTau_eq_pullback, pullbackLightCone_def,
    gramTau_eq_det_gramMatrixCol, delayGramMatrix3_def, gramMatrixCol_def]
  congr 1
  ext i j
  simp only [of_apply, ← solitonWavePhi_eq_pullback, ← solitonWavePsi_eq_pullback,
    solitonWavePhi_mul_solitonWavePsi_of_delayCond3 hcond n t s j]

theorem smooth2D_delayGramTau3 {N : ℕ} (P : SolitonParams N) :
    Smooth2D (delayGramTau3 P) :=
  smooth2D_delayGramTau2 P

theorem delayGramTau3_ge_one_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (z₁ z₂ : ℝ) :
    1 ≤ delayGramTau3 P z₁ z₂ :=
  delayGramTau2_ge_one_of_orderedWaveNumbers hord z₁ z₂

theorem delayGramTau3_pos_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (z₁ z₂ : ℝ) :
    0 < delayGramTau3 P z₁ z₂ :=
  delayGramTau2_pos_of_orderedWaveNumbers hord z₁ z₂

/-- **Main $N$-soliton solution theorem for Delay Reduction III** (eqs. (36)–(38), (33)):
under `DelayReductionCond3 h₁ h₂ P` and global positivity of `f(z₁, z₂) = delayGramTau3 P z₁ z₂`,
`f` solves the two-shift delay bilinear equation, and
`w(z₁, z₂) = (∂_{z₁}² - ∂_{z₂}²) log f(z₁, z₂)` satisfies both
`w(z₁, z₂) = f(z₁ + h₁, z₂ + h₂) f(z₁ - h₁, z₂ - h₂) / f(z₁, z₂)² - 1` (eq. (37))
and the delay 2DTL equation (33). -/
theorem isDelay2DToda3_gramSoliton {h₁ h₂ : ℝ} {N : ℕ} (P : SolitonParams N)
    (hcond : DelayReductionCond3 h₁ h₂ P) (hpos : ∀ z₁ z₂, 0 < delayGramTau3 P z₁ z₂) :
    IsDelay2DToda3Bilinear h₁ h₂ (delayGramTau3 P) ∧
      (∀ z₁ z₂, delayPotential3FromTau (delayGramTau3 P) z₁ z₂ =
        delayGramTau3 P (z₁ + h₁) (z₂ + h₂) * delayGramTau3 P (z₁ - h₁) (z₂ - h₂) /
          (delayGramTau3 P z₁ z₂) ^ 2 - 1) ∧
      IsDelay2DToda3V h₁ h₂ (delayPotential3FromTau (delayGramTau3 P)) := by
  have htau_pos : ∀ n x y, 0 < gramTau P n x y := by
    intro n x y
    have hx : lightConeX (x + y) (x - y) = x := by rw [lightConeX_def]; ring
    have hy : lightConeY (x + y) (x - y) = y := by rw [lightConeY_def]; ring
    have hgw : 0 < gramWaveTau P n (x + y) (x - y) := by
      rw [← delayGramTau3_eval_shift_eq_gramWaveTau hcond]
      exact hpos _ _
    rw [gramWaveTau_eq_pullback, pullbackLightCone_def, hx, hy] at hgw
    exact hgw
  have hwave := (is2DTodaWaveBilinear_gramWaveTau P htau_pos).1
  rw [is2DTodaWaveBilinear_iff] at hwave
  have hbil : IsDelay2DToda3Bilinear h₁ h₂ (delayGramTau3 P) := by
    intro z₁ z₂
    have h0 := hwave 0 z₁ z₂
    have htau0 : gramWaveTau P 0 = delayGramTau3 P := by
      ext z₁' z₂'
      exact (delayGramTau2_eq_gramWaveTau_zero P z₁' z₂').symm
    have htaup : gramWaveTau P (0 + 1) z₁ z₂ = delayGramTau3 P (z₁ + h₁) (z₂ + h₂) := by
      rw [← delayGramTau3_eval_shift_eq_gramWaveTau hcond]
      push_cast
      ring_nf
    have htaum : gramWaveTau P (0 - 1) z₁ z₂ = delayGramTau3 P (z₁ - h₁) (z₂ - h₂) := by
      rw [← delayGramTau3_eval_shift_eq_gramWaveTau hcond]
      push_cast
      ring_nf
    rw [htau0, htaup, htaum] at h0
    exact h0
  exact ⟨hbil, isDelay2DToda3V_and_potential_eq_of_bilinear
    (smooth2D_delayGramTau3 P) hpos hbil⟩

/-- Unconditional $N$-soliton theorem for Delay Reduction III on `OrderedWaveNumbers` families. -/
theorem isDelay2DToda3_gramSoliton_of_orderedWaveNumbers {h₁ h₂ : ℝ} {N : ℕ}
    {P : SolitonParams N} (hcond : DelayReductionCond3 h₁ h₂ P) (hord : P.OrderedWaveNumbers) :
    IsDelay2DToda3Bilinear h₁ h₂ (delayGramTau3 P) ∧
      (∀ z₁ z₂, delayPotential3FromTau (delayGramTau3 P) z₁ z₂ =
        delayGramTau3 P (z₁ + h₁) (z₂ + h₂) * delayGramTau3 P (z₁ - h₁) (z₂ - h₂) /
          (delayGramTau3 P z₁ z₂) ^ 2 - 1) ∧
      IsDelay2DToda3V h₁ h₂ (delayPotential3FromTau (delayGramTau3 P)) :=
  isDelay2DToda3_gramSoliton P hcond (delayGramTau3_pos_of_orderedWaveNumbers hord)

/-- **Specialization `h₂ = 0` of Delay Reduction III** (`main.tex` L376–L377): setting `h₂ = 0` in
eq. (33) recovers the Villarroel–Ablowitz delay 2DTL equation (24). -/
theorem isDelay2DToda3V_h2_zero_iff (h : ℝ) (w : ℝ → ℝ → ℝ) :
    IsDelay2DToda3V h 0 w ↔ IsDelay2DToda2V h w := by
  simp only [isDelay2DToda3V_iff, isDelay2DToda2V_iff, add_zero, sub_zero]

/-- Setting `h₂ = 0` in the dispersion condition (36) recovers condition (29). -/
theorem delayReductionCond3_h2_zero_iff (h : ℝ) {N : ℕ} (P : SolitonParams N) :
    DelayReductionCond3 h 0 P ↔ DelayReductionCond2 h P := by
  simp only [delayReductionCond3_iff, delayReductionCond2_iff, zero_div, zero_mul, add_zero]

/-- **Specialization `h₁ = 0` of Delay Reduction III** (`main.tex` L377–L378): setting `h₁ = 0` in
eq. (33) yields the space-delayed 2DTL equation
`(∂_{z₁}² - ∂_{z₂}²) log(1 + w(z₁, z₂)) = w(z₁, z₂ + h) - 2 w(z₁, z₂) + w(z₁, z₂ - h)`. -/
theorem isDelay2DToda3V_h1_zero_iff (h : ℝ) (w : ℝ → ℝ → ℝ) :
    IsDelay2DToda3V 0 h w ↔
      (∀ z₁ z₂, 0 < 1 + w z₁ z₂) ∧
        ∀ z₁ z₂, dAlembertian (fun z₁' z₂' ↦ Real.log (1 + w z₁' z₂')) z₁ z₂ =
          w z₁ (z₂ + h) - 2 * w z₁ z₂ + w z₁ (z₂ - h) := by
  simp only [isDelay2DToda3V_iff, add_zero, sub_zero]

/-- Setting `h₁ = 0` in the dispersion condition (36) specializes to
`log p_i - log q_i = (h / 2) (p_i + p_i⁻¹ - q_i - q_i⁻¹)`. -/
theorem delayReductionCond3_h1_zero (h : ℝ) {N : ℕ} (P : SolitonParams N) :
    DelayReductionCond3 0 h P ↔
      ∀ i : Fin N,
        Real.log (P.p i) - Real.log (P.q i) =
          (h / 2) * (P.p i + (P.p i)⁻¹ - P.q i - (P.q i)⁻¹) := by
  simp only [delayReductionCond3_iff, zero_div, zero_mul, zero_add]

end Papers.arxiv_2201_09473
