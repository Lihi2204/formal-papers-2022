module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/


public import Papers.arxiv_2212_12500.Defs
public import Papers.arxiv_2212_12500.QInterval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein Biquadratic and Box-Certificate Infrastructure (`arxiv-2212.12500`)

Concavity, secant/bilinear bounds, and 2D Bernstein biquadratic box-splitting certificates
(`BoxCert`, `checkBoxCert`, `sawinBiQuadOk`) used to certify Families 1–3 of
`arXiv:2212.12500v2` under standard Lean axioms.

## Main declarations

* `secant_hSelfIndep_half`, `secant_hDep_half`, `phiExp_midpoint_nonpos_local`: concavity
  and secant inequalities on `[0, 1/2]`.
* `BoxCert`, `checkBoxCert`, `checkBoxCert_sound`, `sawinBiQuadOk`, `sawinBiQuadOk_sound`,
  `sawinBiQuadOkRange`, `sawinBiQuadOkRangeSlack`, `sawinBiQuadOkRangeSlack_sound`:
  adaptive 2D subdivision certificates and biquadratic Bernstein soundness.

## Source correspondence

* `main.tex:590-605`: biquadratic box-certificate checks.
-/

public section

namespace Papers.arxiv_2212_12500

section ConcavityAndBernsteinLemmas

lemma concaveOn_hSelfIndep_half :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun y ↦ binEntropy₂ (2 * y - y ^ 2)) := by
  let f' : ℝ → ℝ := fun y ↦
    (2 - 2 * y) * ((Real.log (1 - (2 * y - y ^ 2)) - Real.log (2 * y - y ^ 2)) / Real.log 2)
  let f'' : ℝ → ℝ := fun y ↦
    (-2 * (Real.log (1 - (2 * y - y ^ 2)) - Real.log (2 * y - y ^ 2)) -
      (2 - 2 * y) ^ 2 / ((2 * y - y ^ 2) * (1 - (2 * y - y ^ 2)))) / Real.log 2
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'')
    (convex_Icc 0 (1 / 2)) (binEntropy₂_continuous.comp (by fun_prop)).continuousOn ?_ ?_ ?_
  · intro y hy; rw [interior_Icc] at hy
    have hu : HasDerivAt (fun s : ℝ ↦ 2 * s - s ^ 2) (2 - 2 * y) y := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      exact h1.sub h2
    have hd := (hasDerivAt_binEntropy₂ (by nlinarith [hy.1, hy.2])
      (by nlinarith [hy.1, hy.2])).comp y hu
    exact (hd.congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt
  · intro y hy; rw [interior_Icc] at hy
    have hu_pos : 0 < 2 * y - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h1u_pos : 0 < 1 - (2 * y - y ^ 2) := by nlinarith [hy.1, hy.2]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hd_u : HasDerivAt (fun s : ℝ ↦ 2 * s - s ^ 2) (2 - 2 * y) y := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      exact h1.sub h2
    have hd_l1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - (2 * s - s ^ 2)))
        (-(2 - 2 * y) / (1 - (2 * y - y ^ 2))) y :=
      ((hd_u.const_sub 1).congr_deriv (by ring)).log h1u_pos.ne'
    have hd_q : HasDerivAt
        (fun s : ℝ ↦ (Real.log (1 - (2 * s - s ^ 2)) - Real.log (2 * s - s ^ 2)) / Real.log 2)
        ((-(2 - 2 * y) / (1 - (2 * y - y ^ 2)) - (2 - 2 * y) / (2 * y - y ^ 2)) / Real.log 2) y :=
      (hd_l1.sub (hd_u.log hu_pos.ne')).div_const (Real.log 2)
    have hd_g : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (-2) y := by
      simpa using ((hasDerivAt_id y).const_mul 2).const_sub 2
    refine ((hd_g.mul hd_q).congr_deriv ?_).hasDerivWithinAt
    dsimp [f'']
    have hprod : (2 * y - y ^ 2) * (1 - (2 * y - y ^ 2)) ≠ 0 :=
      mul_ne_zero hu_pos.ne' h1u_pos.ne'
    have hfrac : -(2 - 2 * y) / (1 - (2 * y - y ^ 2)) - (2 - 2 * y) / (2 * y - y ^ 2) =
        -(2 - 2 * y) / ((2 * y - y ^ 2) * (1 - (2 * y - y ^ 2))) := by
      rw [sub_eq_add_neg, ← neg_div, div_add_div _ _ h1u_pos.ne' hu_pos.ne']
      congr 1 <;> ring
    rw [hfrac]; ring
  · intro y hy; rw [interior_Icc] at hy; set u := 2 * y - y ^ 2
    have hu_pos : 0 < u := by dsimp [u]; nlinarith [hy.1, hy.2]
    have h1u_pos : 0 < 1 - u := by dsimp [u]; nlinarith [hy.1, hy.2]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rcases le_or_gt u (1 / 2) with hu2 | hu2
    · have h1 := sub_nonneg.2 (Real.log_le_log hu_pos (by linarith : u ≤ 1 - u))
      have h2 := div_nonneg (sq_nonneg (2 - 2 * y)) (mul_nonneg hu_pos.le h1u_pos.le)
      dsimp [f'']; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2.le
    · have hu_34 : u < 3 / 4 := by
        nlinarith [show 3 / 4 - u = (y - 1 / 2) ^ 2 + (1 / 2 - y) by dsimp [u]; ring,
          sq_nonneg (y - 1 / 2), hy.2]
      have hid4 : (2 - 2 * y) ^ 2 = 4 * (1 - u) := by dsimp [u]; ring
      have hlog_bnd : Real.log u - Real.log (1 - u) < Real.log 3 := by
        rw [← Real.log_div hu_pos.ne' h1u_pos.ne']
        exact Real.log_lt_log (div_pos hu_pos h1u_pos) (by rw [div_lt_iff₀ h1u_pos]; linarith)
      have hlog3 : Real.log 3 < 4 / 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have hp := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)] : (4 / 3 : ℝ) ≤ Real.exp (1 / 3)) 4
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 3 : ℝ) = 4 / 3 by norm_num] at hp
        linarith [show (3 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
      have h4u : (16 / 3 : ℝ) < (2 - 2 * y) ^ 2 / (u * (1 - u)) := by
        rw [hid4, mul_div_mul_right _ _ h1u_pos.ne', lt_div_iff₀ hu_pos]; linarith
      dsimp [f'']; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2.le

lemma secant_hSelfIndep_half {lo hi x : ℝ} (hlo0 : 0 ≤ lo) (hhi2 : hi ≤ 1 / 2)
    (hlox : lo ≤ x) (hxhi : x ≤ hi) (hlolt : lo < hi) :
    (1 - (x - lo) / (hi - lo)) * binEntropy₂ (2 * lo - lo ^ 2) +
      ((x - lo) / (hi - lo)) * binEntropy₂ (2 * hi - hi ^ 2) ≤
      binEntropy₂ (2 * x - x ^ 2) := by
  have hdiff : 0 < hi - lo := sub_pos.2 hlolt
  set t := (x - lo) / (hi - lo)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hlox) hdiff.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hdiff).2 (by linarith))
  have hconc := concaveOn_hSelfIndep_half.2
    ⟨hlo0, (hlox.trans hxhi).trans hhi2⟩ ⟨hlo0.trans (hlox.trans hxhi), hhi2⟩ ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  rwa [show (1 - t) * lo + t * hi = x by dsimp [t]; field_simp [hdiff.ne']; ring] at hconc

lemma secant_hDep_half {lo hi x : ℝ} (hlo0 : 0 ≤ lo) (hhi2 : hi ≤ 1 / 2)
    (hlox : lo ≤ x) (hxhi : x ≤ hi) (hlolt : lo < hi) :
    (1 - (x - lo) / (hi - lo)) * binEntropy₂ (min (2 * lo) (1 / 2)) +
      ((x - lo) / (hi - lo)) * binEntropy₂ (min (2 * hi) (1 / 2)) ≤
      binEntropy₂ (min (2 * x) (1 / 2)) := by
  have hdiff : 0 < hi - lo := sub_pos.2 hlolt
  set t := (x - lo) / (hi - lo)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hlox) hdiff.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hdiff).2 (by linarith))
  have hm1 : min (2 * lo) (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hm2 : min (2 * hi) (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hconc := concave_binEntropy₂.2
    ⟨hm1.1, hm1.2.trans (by norm_num)⟩ ⟨hm2.1, hm2.2.trans (by norm_num)⟩ ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hx_eq : (1 - t) * lo + t * hi = x := by dsimp [t]; field_simp [hdiff.ne']; ring
  exact hconc.trans (binEntropy₂_monoOn
    ⟨add_nonneg (mul_nonneg ht1 hm1.1) (mul_nonneg ht0 hm2.1), by nlinarith [hm1.2, hm2.2]⟩
    ⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
    (le_min (by nlinarith [min_le_left (2 * lo) (1 / 2 : ℝ), min_le_left (2 * hi) (1 / 2 : ℝ)])
      (by nlinarith [min_le_right (2 * lo) (1 / 2 : ℝ), min_le_right (2 * hi) (1 / 2 : ℝ)])))

lemma bilinear_hIndep {x0 x1 y0 y1 x y : ℝ}
    (hx0 : 0 ≤ x0) (hxlt : x0 < x1) (hx1 : x1 ≤ 1 / 2)
    (hy0 : 0 ≤ y0) (hylt : y0 < y1) (hy1 : y1 ≤ 1 / 2)
    (hx_lo : x0 ≤ x) (hx_hi : x ≤ x1) (hy_lo : y0 ≤ y) (hy_hi : y ≤ y1) :
    let u := (x - x0) / (x1 - x0); let v := (y - y0) / (y1 - y0)
    (1 - u) * (1 - v) * binEntropy₂ (sawinIndepArg x0 y0) +
      (1 - u) * v * binEntropy₂ (sawinIndepArg x0 y1) +
      u * (1 - v) * binEntropy₂ (sawinIndepArg x1 y0) +
      u * v * binEntropy₂ (sawinIndepArg x1 y1) ≤ binEntropy₂ (sawinIndepArg x y) := by
  intro u v
  have hdx : 0 < x1 - x0 := sub_pos.2 hxlt; have hdy : 0 < y1 - y0 := sub_pos.2 hylt
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hx_lo) hdx.le
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 ((div_le_one hdx).2 (by linarith))
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.2 hy_lo) hdy.le
  have hv1 : 0 ≤ 1 - v := sub_nonneg.2 ((div_le_one hdy).2 (by linarith))
  have hx_eq : (1 - u) * x0 + u * x1 = x := by dsimp [u]; field_simp [hdx.ne']; ring
  have hy_eq : (1 - v) * y0 + v * y1 = y := by dsimp [v]; field_simp [hdy.ne']; ring
  have hmem : ∀ a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → sawinIndepArg a b ∈ Set.Icc (0 : ℝ) 1 :=
    fun a b ha0 ha1 hb0 hb1 ↦ sawinIndepArg_mem_Icc ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
  have hstep_x : ∀ b, 0 ≤ b → b ≤ 1 →
      (1 - u) * binEntropy₂ (sawinIndepArg x0 b) + u * binEntropy₂ (sawinIndepArg x1 b) ≤
        binEntropy₂ (sawinIndepArg x b) := fun b hb0 hb1 ↦ by
    have hc := concave_binEntropy₂.2 (hmem x0 b hx0 (hxlt.le.trans (by linarith)) hb0 hb1)
      (hmem x1 b (hx0.trans hxlt.le) (by linarith) hb0 hb1) hu1 hu0 (by ring)
    simp only [smul_eq_mul] at hc
    rwa [show (1 - u) * sawinIndepArg x0 b + u * sawinIndepArg x1 b = sawinIndepArg x b by
      simp only [sawinIndepArg_def]; nlinarith] at hc
  have hx_01 : 0 ≤ x ∧ x ≤ 1 := ⟨hx0.trans hx_lo, hx_hi.trans (by linarith)⟩
  have hc_y := concave_binEntropy₂.2 (hmem x y0 hx_01.1 hx_01.2 hy0 (hylt.le.trans (by linarith)))
    (hmem x y1 hx_01.1 hx_01.2 (hy0.trans hylt.le) (by linarith)) hv1 hv0 (by ring)
  simp only [smul_eq_mul] at hc_y
  rw [show (1 - v) * sawinIndepArg x y0 + v * sawinIndepArg x y1 = sawinIndepArg x y by
    simp only [sawinIndepArg_def]; nlinarith] at hc_y
  nlinarith [mul_le_mul_of_nonneg_left (hstep_x y0 hy0 (hylt.le.trans (by linarith))) hv1,
    mul_le_mul_of_nonneg_left (hstep_x y1 (hy0.trans hylt.le) (by linarith)) hv0]

/-- Rational Bernstein-basis quadratic coefficients `(f(0), 2 f(1/2) - (f(0) + f(1))/2, f(1))`. -/
@[expose] def biQuadRow (f0 fh f1 : QVal) : QVal × QVal × QVal :=
  (f0, qSub (qMul qTwo fh) (qDiv (qAdd f0 f1) qTwo), f1)

lemma biQuadRow_real (f0 fh f1 : QVal) :
    (biQuadRow f0 fh f1).1.toReal = f0.toReal ∧
    (biQuadRow f0 fh f1).2.1.toReal = 2 * fh.toReal - (f0.toReal + f1.toReal) / 2 ∧
    (biQuadRow f0 fh f1).2.2.toReal = f1.toReal := by
  refine ⟨rfl, ?_, rfl⟩; dsimp [biQuadRow]
  rw [qSub_toReal, qMul_toReal, qDiv_toReal_of_pos (by rw [qTwo_real]; norm_num),
    qAdd_toReal, qTwo_real]

lemma phiExp_midpoint_nonpos_local {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁_le : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 / 2) :
    binEntropy₂ (sawinIndepArg a₁ a₁) - 2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
      binEntropy₂ (sawinIndepArg a₂ a₂) ≤ 0 := by
  let phi : ℝ → ℝ := fun t ↦ binEntropy₂ (Real.exp t)
  have hconc : ConcaveOn ℝ (Set.Icc (Real.log (1 / 4)) 0) phi := by
    let f' : ℝ → ℝ := fun t ↦
      Real.exp t * (Real.log (1 - Real.exp t) - Real.log (Real.exp t)) / Real.log 2
    let f'' : ℝ → ℝ := fun t ↦
      Real.exp t * (Real.log (1 - Real.exp t) - Real.log (Real.exp t) -
        1 / (1 - Real.exp t)) / Real.log 2
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc _ _)
      ((binEntropy₂_continuous.comp Real.continuous_exp).continuousOn) ?_ ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (((hasDerivAt_binEntropy₂ (Real.exp_pos t).ne'
        (Real.exp_lt_one_iff.2 ht.2).ne).comp t (Real.hasDerivAt_exp t)).congr_deriv
        (by dsimp [f']; ring)).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have hexp : 0 < Real.exp t := Real.exp_pos t
      have h1s : 0 < 1 - Real.exp t := sub_pos.2 (Real.exp_lt_one_iff.2 ht.2)
      have hd1 : HasDerivAt (fun s ↦ Real.log (1 - Real.exp s))
          ((-Real.exp t) / (1 - Real.exp t)) t := by
        simpa using ((Real.hasDerivAt_exp t).const_sub 1).log h1s.ne'
      have hd2 : HasDerivAt (fun s ↦ Real.log (Real.exp s)) 1 t := by
        simpa [div_self hexp.ne'] using (Real.hasDerivAt_exp t).log hexp.ne'
      refine ((((Real.hasDerivAt_exp t).mul (hd1.sub hd2)).div_const (Real.log 2)).congr_deriv
        ?_).hasDerivWithinAt
      dsimp [f'']; field_simp [h1s.ne']; ring
    · intro t ht; rw [interior_Icc] at ht; set x := Real.exp t
      have hx_gt : 1 / 4 < x := by
        have := Real.exp_lt_exp.2 ht.1; rwa [Real.exp_log (by norm_num)] at this
      have h1x : 0 < 1 - x := sub_pos.2 (Real.exp_lt_one_iff.2 ht.2)
      have hlog1 := Real.log_le_log h1x (by linarith : 1 - x ≤ 3 / 4)
      have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hx_gt.le
      have hinv : 4 / 3 ≤ 1 / (1 - x) := by rw [div_le_div_iff₀ (by norm_num) h1x]; linarith
      have hlog34 : Real.log (3 / 4) - Real.log (1 / 4) = Real.log 3 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have hlog3 : Real.log 3 < 4 / 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have hp := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)] : (4 / 3 : ℝ) ≤ Real.exp (1 / 3)) 4
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 3 : ℝ) = 4 / 3 by norm_num] at hp
        linarith [show (3 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
      dsimp [f'']; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos t).le (by linarith)) (Real.log_pos one_lt_two).le
  set u₁ := Real.log (1 - a₁); set u₂ := Real.log (1 - a₂)
  have hlog14 : Real.log (1 / 4 : ℝ) = 2 * Real.log (1 / 2) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]; ring
  have hu₁ : 2 * u₁ ∈ Set.Icc (Real.log (1 / 4)) 0 :=
    ⟨by linarith [Real.log_le_log (by norm_num) (by linarith : 1 / 2 ≤ 1 - a₁)],
     by linarith [Real.log_nonpos (by linarith) (by linarith : 1 - a₁ ≤ 1)]⟩
  have hu₂ : 2 * u₂ ∈ Set.Icc (Real.log (1 / 4)) 0 :=
    ⟨by linarith [Real.log_le_log (by norm_num) (by linarith : 1 / 2 ≤ 1 - a₂)],
     by linarith [Real.log_nonpos (by linarith) (by linarith : 1 - a₂ ≤ 1)]⟩
  have hmid := hconc.2 hu₁ hu₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (2 * u₁) + 1 / 2 * (2 * u₂) = u₁ + u₂ by ring] at hmid
  have he11 : phi (2 * u₁) = binEntropy₂ (sawinIndepArg a₁ a₁) := by
    dsimp [phi, u₁]; rw [sawinIndepArg_eq_one_sub, binEntropy₂_one_sub,
      show 2 * Real.log (1 - a₁) = Real.log (1 - a₁) + Real.log (1 - a₁) by ring,
      Real.exp_add, Real.exp_log (by linarith)]
  have he12 : phi (u₁ + u₂) = binEntropy₂ (sawinIndepArg a₁ a₂) := by
    dsimp [phi, u₁, u₂]; rw [sawinIndepArg_eq_one_sub, binEntropy₂_one_sub,
      Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have he22 : phi (2 * u₂) = binEntropy₂ (sawinIndepArg a₂ a₂) := by
    dsimp [phi, u₂]; rw [sawinIndepArg_eq_one_sub, binEntropy₂_one_sub,
      show 2 * Real.log (1 - a₂) = Real.log (1 - a₂) + Real.log (1 - a₂) by ring,
      Real.exp_add, Real.exp_log (by linarith)]
  linarith

lemma concave_quad_ge_min_local {A B C L R x : ℝ} (hA : A ≤ 0)
    (hLx : L ≤ x) (hxR : x ≤ R) :
    min (A * L ^ 2 + B * L + C) (A * R ^ 2 + B * R + C) ≤ A * x ^ 2 + B * x + C := by
  rcases eq_or_lt_of_le (hLx.trans hxR) with hLR | hLR
  · rw [le_antisymm (hxR.trans hLR.symm.le) hLx]; exact min_le_left _ _
  · set lam := (R - x) / (R - L); have hRL : 0 < R - L := sub_pos.2 hLR
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 hxR) hRL.le
    have hlam1 : 0 ≤ 1 - lam := by
      rw [show 1 - lam = (x - L) / (R - L) by dsimp [lam]; field_simp [hRL.ne']; ring]
      exact div_nonneg (sub_nonneg.2 hLx) hRL.le
    have hid : A * x ^ 2 + B * x + C -
        (lam * (A * L ^ 2 + B * L + C) + (1 - lam) * (A * R ^ 2 + B * R + C)) =
        -A * (x - L) * (R - x) := by dsimp [lam]; field_simp [hRL.ne']; ring
    have hdiff := mul_nonneg (mul_nonneg (neg_nonneg.2 hA) (sub_nonneg.2 hLx)) (sub_nonneg.2 hxR)
    linarith [mul_le_mul_of_nonneg_left (min_le_left (A * L ^ 2 + B * L + C)
      (A * R ^ 2 + B * R + C)) hlam0, mul_le_mul_of_nonneg_left (min_le_right
      (A * L ^ 2 + B * L + C) (A * R ^ 2 + B * R + C)) hlam1]

end ConcavityAndBernsteinLemmas

section BoxCertificatesAndBiQuad

/-- Adaptive 2D box-subdivision certificate tree for certified rectangle checks. -/
inductive BoxCert where
  /-- Trivial leaf discharged by `trivOk`. -/
  | triv
  /-- Verified leaf discharged by `leafOk` at rational `atanh` depth `n`. -/
  | leaf (n : ℕ)
  /-- Split along the `x`-coordinate at `xm`. -/
  | splitX (xm : QVal) (l r : BoxCert)
  /-- Split along the `y`-coordinate at `ym`. -/
  | splitY (ym : QVal) (l r : BoxCert)

/-- Recursive Boolean checker for `BoxCert` subdivision trees. -/
@[expose] def checkBoxCert (leafOk : QVal → QVal → QVal → QVal → ℕ → Bool)
    (trivOk : QVal → QVal → QVal → QVal → Bool) (x0 x1 y0 y1 : QVal) : BoxCert → Bool
  | .triv => qLt x0 x1 && qLt y0 y1 && trivOk x0 x1 y0 y1
  | .leaf n => qLt x0 x1 && qLt y0 y1 && leafOk x0 x1 y0 y1 n
  | .splitX xm l r => qLt x0 xm && qLt xm x1 &&
      checkBoxCert leafOk trivOk x0 xm y0 y1 l && checkBoxCert leafOk trivOk xm x1 y0 y1 r
  | .splitY ym l r => qLt y0 ym && qLt ym y1 &&
      checkBoxCert leafOk trivOk x0 x1 y0 ym l && checkBoxCert leafOk trivOk x0 x1 ym y1 r

lemma checkBoxCert_sound {leafOk : QVal → QVal → QVal → QVal → ℕ → Bool}
    {trivOk : QVal → QVal → QVal → QVal → Bool} (c : BoxCert) {x0 x1 y0 y1 : QVal} {x y : ℝ}
    (hc : checkBoxCert leafOk trivOk x0 x1 y0 y1 c = true)
    (hx0 : x0.toReal ≤ x) (hx1 : x ≤ x1.toReal) (hy0 : y0.toReal ≤ y) (hy1 : y ≤ y1.toReal) :
    ∃ a0 a1 b0 b1 : QVal,
      x0.toReal ≤ a0.toReal ∧ a1.toReal ≤ x1.toReal ∧ a0.toReal < a1.toReal ∧
      y0.toReal ≤ b0.toReal ∧ b1.toReal ≤ y1.toReal ∧ b0.toReal < b1.toReal ∧
      a0.toReal ≤ x ∧ x ≤ a1.toReal ∧ b0.toReal ≤ y ∧ y ≤ b1.toReal ∧
      (trivOk a0 a1 b0 b1 = true ∨ ∃ n, leafOk a0 a1 b0 b1 n = true) := by
  induction c generalizing x0 x1 y0 y1 with
  | triv =>
    dsimp [checkBoxCert] at hc; simp only [Bool.and_eq_true] at hc
    exact ⟨x0, x1, y0, y1, le_rfl, le_rfl, qLt_sound hc.1.1, le_rfl, le_rfl, qLt_sound hc.1.2,
      hx0, hx1, hy0, hy1, Or.inl hc.2⟩
  | leaf n =>
    dsimp [checkBoxCert] at hc; simp only [Bool.and_eq_true] at hc
    exact ⟨x0, x1, y0, y1, le_rfl, le_rfl, qLt_sound hc.1.1, le_rfl, le_rfl, qLt_sound hc.1.2,
      hx0, hx1, hy0, hy1, Or.inr ⟨n, hc.2⟩⟩
  | splitX xm l r ihl ihr =>
    dsimp [checkBoxCert] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨h0m, hm1⟩, hl⟩, hr⟩
    have h0mr := (qLt_sound h0m).le; have hm1r := (qLt_sound hm1).le
    rcases le_total x xm.toReal with hxm | hxm
    · obtain ⟨a0, a1, b0, b1, ha0, ha1, hlt1, hb0, hb1, hlt2, hrst⟩ := ihl hl hx0 hxm hy0 hy1
      exact ⟨a0, a1, b0, b1, ha0, ha1.trans hm1r, hlt1, hb0, hb1, hlt2, hrst⟩
    · obtain ⟨a0, a1, b0, b1, ha0, ha1, hlt1, hb0, hb1, hlt2, hrst⟩ := ihr hr hxm hx1 hy0 hy1
      exact ⟨a0, a1, b0, b1, h0mr.trans ha0, ha1, hlt1, hb0, hb1, hlt2, hrst⟩
  | splitY ym l r ihl ihr =>
    dsimp [checkBoxCert] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨h0m, hm1⟩, hl⟩, hr⟩
    have h0mr := (qLt_sound h0m).le; have hm1r := (qLt_sound hm1).le
    rcases le_total y ym.toReal with hym | hym
    · obtain ⟨a0, a1, b0, b1, ha0, ha1, hlt1, hb0, hb1, hlt2, hrst⟩ := ihl hl hx0 hx1 hy0 hym
      exact ⟨a0, a1, b0, b1, ha0, ha1, hlt1, hb0, hb1.trans hm1r, hlt2, hrst⟩
    · obtain ⟨a0, a1, b0, b1, ha0, ha1, hlt1, hb0, hb1, hlt2, hrst⟩ := ihr hr hx0 hx1 hym hy1
      exact ⟨a0, a1, b0, b1, ha0, ha1, hlt1, h0mr.trans hb0, hb1, hlt2, hrst⟩

lemma bernstein2D_nonneg {b00 b01 b02 b10 b11 b12 b20 b21 b22 u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : 0 ≤ 1 - u) (hv0 : 0 ≤ v) (hv1 : 0 ≤ 1 - v)
    (h00 : 0 ≤ b00) (h01 : 0 ≤ b01) (h02 : 0 ≤ b02) (h10 : 0 ≤ b10) (h11 : 0 ≤ b11)
    (h12 : 0 ≤ b12) (h20 : 0 ≤ b20) (h21 : 0 ≤ b21) (h22 : 0 ≤ b22) :
    0 ≤ (1 - u) ^ 2 * ((1 - v) ^ 2 * b00 + 2 * v * (1 - v) * b01 + v ^ 2 * b02) +
      2 * u * (1 - u) * ((1 - v) ^ 2 * b10 + 2 * v * (1 - v) * b11 + v ^ 2 * b12) +
      u ^ 2 * ((1 - v) ^ 2 * b20 + 2 * v * (1 - v) * b21 + v ^ 2 * b22) := by
  have r0 : 0 ≤ (1 - v) ^ 2 * b00 + 2 * v * (1 - v) * b01 + v ^ 2 * b02 := by positivity
  have r1 : 0 ≤ (1 - v) ^ 2 * b10 + 2 * v * (1 - v) * b11 + v ^ 2 * b12 := by positivity
  have r2 : 0 ≤ (1 - v) ^ 2 * b20 + 2 * v * (1 - v) * b21 + v ^ 2 * b22 := by positivity
  positivity

/-- Rational entropy and tangent corner enclosures extracted for a 2D box `[x0, x1] × [y0, y1]`. -/
structure BoxEnts where
  /-- Lower bound on `h(2 x₀ - x₀²)`. -/
  h110 : QVal
  /-- Lower bound on `h(2 x₁ - x₁²)`. -/
  h111 : QVal
  /-- Lower bound on `h(2 x₀)`. -/
  hd10 : QVal
  /-- Lower bound on `h(2 x₁)`. -/
  hd11 : QVal
  /-- Lower bound on `h(x₀ + y₀ - x₀ y₀)`. -/
  h1200 : QVal
  /-- Lower bound on `h(x₀ + y₁ - x₀ y₁)`. -/
  h1201 : QVal
  /-- Lower bound on `h(x₁ + y₀ - x₁ y₀)`. -/
  h1210 : QVal
  /-- Lower bound on `h(x₁ + y₁ - x₁ y₁)`. -/
  h1211 : QVal
  /-- Lower bound on `h(2 y₀ - y₀²)`. -/
  h220 : QVal
  /-- Lower bound on `h(2 y₁ - y₁²)`. -/
  h221 : QVal
  /-- Lower bound on `h(min(2 y₀, 1/2))` (or `0` when unused). -/
  hd20 : QVal
  /-- Lower bound on `h(min(2 y₁, 1/2))` (or `0` when unused). -/
  hd21 : QVal
  /-- Upper tangent endpoint value at `x₀`. -/
  ua0 : QVal
  /-- Upper tangent endpoint value at `x₁`. -/
  ua1 : QVal
  /-- Upper tangent endpoint value at `y₀`. -/
  va0 : QVal
  /-- Upper tangent endpoint value at `y₁`. -/
  va1 : QVal

/-- Extracts certified `BoxEnts` rational enclosures for `[x0, x1] × [y0, y1]`. -/
@[expose] def extractBoxEnts (useHd2 : Bool) (x0 x1 y0 y1 : QVal) (n : ℕ) : Option BoxEnts := do
  let h11_0 ← qEntLo (qSub (qMul qTwo x0) (qPow x0 2)) n
  let h11_1 ← qEntLo (qSub (qMul qTwo x1) (qPow x1 2)) n
  let hd1_0 ← qEntLo (qMul qTwo x0) n; let hd1_1 ← qEntLo (qMul qTwo x1) n
  let h12_00 ← qEntLo (qSub (qAdd x0 y0) (qMul x0 y0)) n
  let h12_01 ← qEntLo (qSub (qAdd x0 y1) (qMul x0 y1)) n
  let h12_10 ← qEntLo (qSub (qAdd x1 y0) (qMul x1 y0)) n
  let h12_11 ← qEntLo (qSub (qAdd x1 y1) (qMul x1 y1)) n
  let h22_0 ← qEntLo (qSub (qMul qTwo y0) (qPow y0 2)) n
  let h22_1 ← qEntLo (qSub (qMul qTwo y1) (qPow y1 2)) n
  let hd2_0 ← qEntLo (qMin (qMul qTwo y0) qHalf) n
  let hd2_1 ← qEntLo (qMin (qMul qTwo y1) qHalf) n
  let (ua0, ua1) ← qTanUpper x0 x1 n; let (va0, va1) ← qTanUpper y0 y1 n
  some ⟨h11_0, h11_1, hd1_0, hd1_1, h12_00, h12_01, h12_10, h12_11,
    h22_0, h22_1, if useHd2 then hd2_0 else qZero, if useHd2 then hd2_1 else qZero,
    ua0, ua1, va0, va1⟩

lemma extractBoxEnts_sound {useHd2 : Bool} {x0 x1 y0 y1 : QVal} {n : ℕ}
    {be : BoxEnts} (h : extractBoxEnts useHd2 x0 x1 y0 y1 n = some be)
    (hx0_nn : 0 ≤ x0.toReal) (hxlt : x0.toReal < x1.toReal) (hx1_le : x1.toReal ≤ 1 / 4)
    (hy0_nn : 0 ≤ y0.toReal) (hylt : y0.toReal < y1.toReal) (hy1_le : y1.toReal ≤ 1 / 2)
    {x y : ℝ} (hxl : x0.toReal ≤ x) (hxr : x ≤ x1.toReal)
    (hyl : y0.toReal ≤ y) (hyr : y ≤ y1.toReal) :
    let u := (x - x0.toReal) / (x1.toReal - x0.toReal)
    let v := (y - y0.toReal) / (y1.toReal - y0.toReal)
    (1 - u) * be.h110.toReal + u * be.h111.toReal ≤ binEntropy₂ (sawinIndepArg x x) ∧
    (1 - u) * be.hd10.toReal + u * be.hd11.toReal ≤ binEntropy₂ (min (2 * x) (1 / 2)) ∧
    (1 - u) * (1 - v) * be.h1200.toReal + (1 - u) * v * be.h1201.toReal +
      u * (1 - v) * be.h1210.toReal + u * v * be.h1211.toReal ≤
        binEntropy₂ (sawinIndepArg x y) ∧
    (1 - v) * be.h220.toReal + v * be.h221.toReal ≤ binEntropy₂ (sawinIndepArg y y) ∧
    (1 - v) * be.hd20.toReal + v * be.hd21.toReal ≤
      (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0) ∧
    binEntropy₂ x ≤ (1 - u) * be.ua0.toReal + u * be.ua1.toReal ∧
    binEntropy₂ y ≤ (1 - v) * be.va0.toReal + v * be.va1.toReal := by
  dsimp [extractBoxEnts, Bind.bind, Option.bind] at h
  obtain ⟨_, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e6, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e7, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e8, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e9, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e10, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e11, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, e12, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ua0, ua1⟩, e13, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨va0, va1⟩, e14, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have hh11_0 := (qEntLo_sound e1).2; have hh11_1 := (qEntLo_sound e2).2
  have hhd1_0 := (qEntLo_sound e3).2; have hhd1_1 := (qEntLo_sound e4).2
  have hh12_00 := (qEntLo_sound e5).2; have hh12_01 := (qEntLo_sound e6).2
  have hh12_10 := (qEntLo_sound e7).2; have hh12_11 := (qEntLo_sound e8).2
  have hh22_0 := (qEntLo_sound e9).2; have hh22_1 := (qEntLo_sound e10).2
  have hhd2_0 := (qEntLo_sound e11).2; have hhd2_1 := (qEntLo_sound e12).2
  simp only [qSub_toReal, qAdd_toReal, qMul_toReal, qPow_toReal, qTwo_real]
    at hh11_0 hh11_1 hhd1_0 hhd1_1 hh12_00 hh12_01 hh12_10 hh12_11 hh22_0 hh22_1
  simp only [qMin_toReal, qMul_toReal, qTwo_real, qHalf_real] at hhd2_0 hhd2_1
  have hdx : 0 < x1.toReal - x0.toReal := sub_pos.2 hxlt
  have hdy : 0 < y1.toReal - y0.toReal := sub_pos.2 hylt
  set u := (x - x0.toReal) / (x1.toReal - x0.toReal)
  set v := (y - y0.toReal) / (y1.toReal - y0.toReal)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hxl) hdx.le
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 ((div_le_one hdx).2 (by linarith))
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.2 hyl) hdy.le
  have hv1 : 0 ≤ 1 - v := sub_nonneg.2 ((div_le_one hdy).2 (by linarith))
  have hx_eq : (1 - u) * x0.toReal + u * x1.toReal = x := by dsimp [u]; field_simp [hdx.ne']; ring
  have hy_eq : (1 - v) * y0.toReal + v * y1.toReal = y := by dsimp [v]; field_simp [hdy.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sawinIndepArg_def, show x + x - x * x = 2 * x - x ^ 2 by ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left hh11_0 hu1)
      (mul_le_mul_of_nonneg_left hh11_1 hu0)).trans
      (secant_hSelfIndep_half hx0_nn (hx1_le.trans (by norm_num)) hxl hxr hxlt)
  · have hsec := secant_hDep_half hx0_nn (hx1_le.trans (by norm_num)) hxl hxr hxlt
    rw [min_eq_left (by linarith : 2 * x0.toReal ≤ 1 / 2),
      min_eq_left (by linarith : 2 * x1.toReal ≤ 1 / 2)] at hsec
    exact (add_le_add (mul_le_mul_of_nonneg_left hhd1_0 hu1)
      (mul_le_mul_of_nonneg_left hhd1_1 hu0)).trans hsec
  · have hbi := bilinear_hIndep hx0_nn hxlt (hx1_le.trans (by norm_num)) hy0_nn hylt hy1_le
      hxl hxr hyl hyr
    dsimp only at hbi; simp only [sawinIndepArg_def] at hbi ⊢
    nlinarith [mul_le_mul_of_nonneg_left hh12_00 (mul_nonneg hu1 hv1),
      mul_le_mul_of_nonneg_left hh12_01 (mul_nonneg hu1 hv0),
      mul_le_mul_of_nonneg_left hh12_10 (mul_nonneg hu0 hv1),
      mul_le_mul_of_nonneg_left hh12_11 (mul_nonneg hu0 hv0)]
  · rw [sawinIndepArg_def, show y + y - y * y = 2 * y - y ^ 2 by ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left hh22_0 hv1)
      (mul_le_mul_of_nonneg_left hh22_1 hv0)).trans
      (secant_hSelfIndep_half hy0_nn hy1_le hyl hyr hylt)
  · cases useHd2 <;> dsimp only
    · simp [qZero_real]
    · exact (add_le_add (mul_le_mul_of_nonneg_left hhd2_0 hv1)
        (mul_le_mul_of_nonneg_left hhd2_1 hv0)).trans (secant_hDep_half hy0_nn hy1_le hyl hyr hylt)
  · simpa [hx_eq] using
      qTanUpper_sound e13 hx0_nn hxlt (hx1_le.trans (by norm_num)) hu0 (by linarith)
  · simpa [hy_eq] using
      qTanUpper_sound e14 hy0_nn hylt (hy1_le.trans (by norm_num)) hv0 (by linarith)

/-- Rational biquadratic Sawin lower-bound minorant parameterized by mixture interval `[qαLo, qαHi]`
and evaluated at normalized coordinates `(u, v)`. -/
@[expose] def sawinBiQuadEvalRange (qαLo qαHi : QVal) (kMult : ℕ)
    (p1_0 p1_1 p2_0 p2_1 : QVal) (be : BoxEnts) (u v : QVal) : QVal :=
  let u1 := qSub qOne u; let v1 := qSub qOne v
  let p1 := qAdd (qMul v1 p1_0) (qMul v p1_1); let p2 := qAdd (qMul u1 p2_0) (qMul u p2_1)
  let D := qAdd p1 (qMul (qInt kMult) p2)
  let h11 := qAdd (qMul u1 be.h110) (qMul u be.h111)
  let hd1 := qAdd (qMul u1 be.hd10) (qMul u be.hd11)
  let h12 := qAdd (qAdd (qMul (qMul u1 v1) be.h1200) (qMul (qMul u1 v) be.h1201))
    (qAdd (qMul (qMul u v1) be.h1210) (qMul (qMul u v) be.h1211))
  let h22 := qAdd (qMul v1 be.h220) (qMul v be.h221)
  let hd2 := qAdd (qMul v1 be.hd20) (qMul v be.hd21)
  let ha1 := qAdd (qMul u1 be.ua0) (qMul u be.ua1)
  let ha2 := qAdd (qMul v1 be.va0) (qMul v be.va1)
  qSub (qAdd (qMul (qSub qOne qαHi) (qAdd (qMul (qPow p1 2) h11)
      (qAdd (qMul (qMul qTwo (qMul p1 p2)) h12) (qMul (qPow p2 2) h22))))
    (qMul qαLo (qMul D (qAdd (qMul p1 hd1) (qMul p2 hd2)))))
    (qMul D (qAdd (qMul p1 ha1) (qMul p2 ha2)))

/-- Rational biquadratic Sawin lower-bound minorant evaluated at normalized coordinates `(u, v)`.
-/
@[expose] def sawinBiQuadEval (kMult : ℕ) (p1_0 p1_1 p2_0 p2_1 : QVal) (be : BoxEnts)
    (u v : QVal) : QVal :=
  sawinBiQuadEvalRange qα qα kMult p1_0 p1_1 p2_0 p2_1 be u v

/-- Boolean Bernstein-coefficient lower-bound check (`slack ≤ b_ij`) for `sawinBiQuadEvalRange`
on `[x0, x1] × [y0, y1]`. -/
@[expose] def sawinBiQuadOkRangeSlack (qαLo qαHi slack : QVal) (useHd2 : Bool) (kMult : ℕ)
    (p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 : QVal) (n : ℕ) : Bool :=
  match extractBoxEnts useHd2 x0 x1 y0 y1 n with
  | some be =>
    let ev := sawinBiQuadEvalRange qαLo qαHi kMult p1_0 p1_1 p2_0 p2_1 be
    let (r00, r01, r02) := biQuadRow (ev qZero qZero) (ev qZero qHalf) (ev qZero qOne)
    let (r10, r11, r12) := biQuadRow (ev qHalf qZero) (ev qHalf qHalf) (ev qHalf qOne)
    let (r20, r21, r22) := biQuadRow (ev qOne qZero) (ev qOne qHalf) (ev qOne qOne)
    let (b00, b10, b20) := biQuadRow r00 r10 r20
    let (b01, b11, b21) := biQuadRow r01 r11 r21
    let (b02, b12, b22) := biQuadRow r02 r12 r22
    qLe slack b00 && qLe slack b01 && qLe slack b02 && qLe slack b10 && qLe slack b11 &&
      qLe slack b12 && qLe slack b20 && qLe slack b21 && qLe slack b22
  | none => false

/-- Boolean Bernstein-coefficient positivity check for `sawinBiQuadEvalRange` on
`[x0, x1] × [y0, y1]`. -/
@[expose] def sawinBiQuadOkRange (qαLo qαHi : QVal) (useHd2 : Bool) (kMult : ℕ)
    (p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 : QVal) (n : ℕ) : Bool :=
  sawinBiQuadOkRangeSlack qαLo qαHi qZero useHd2 kMult p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 n

/-- Boolean Bernstein-coefficient positivity check for `sawinBiQuadEval` on `[x0, x1] × [y0, y1]`.
-/
@[expose] def sawinBiQuadOk (useHd2 : Bool) (kMult : ℕ)
    (p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 : QVal) (n : ℕ) : Bool :=
  sawinBiQuadOkRange qα qα useHd2 kMult p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 n

lemma biQuad2D_id {u v : ℝ} (f : ℝ → ℝ → ℝ)
    (h1 : ∀ t, (1 - v) ^ 2 * f t 0 + 2 * v * (1 - v) * (2 * f t (1 / 2) - (f t 0 + f t 1) / 2) +
      v ^ 2 * f t 1 = f t v)
    (h2 : (1 - u) ^ 2 * f 0 v + 2 * u * (1 - u) * (2 * f (1 / 2) v - (f 0 v + f 1 v) / 2) +
      u ^ 2 * f 1 v = f u v) :
    let r (a b c : ℝ) := 2 * b - (a + c) / 2
    (1 - u) ^ 2 * ((1 - v) ^ 2 * f 0 0 + 2 * v * (1 - v) * r (f 0 0) (f 0 (1 / 2)) (f 0 1) +
        v ^ 2 * f 0 1) +
      2 * u * (1 - u) * ((1 - v) ^ 2 * r (f 0 0) (f (1 / 2) 0) (f 1 0) +
        2 * v * (1 - v) * r (r (f 0 0) (f 0 (1 / 2)) (f 0 1))
          (r (f (1 / 2) 0) (f (1 / 2) (1 / 2)) (f (1 / 2) 1)) (r (f 1 0) (f 1 (1 / 2)) (f 1 1)) +
        v ^ 2 * r (f 0 1) (f (1 / 2) 1) (f 1 1)) +
      u ^ 2 * ((1 - v) ^ 2 * f 1 0 + 2 * v * (1 - v) * r (f 1 0) (f 1 (1 / 2)) (f 1 1) +
        v ^ 2 * f 1 1) = f u v := by
  dsimp only
  set s0 := (1 - v) ^ 2 * f 0 0 +
    2 * v * (1 - v) * (2 * f 0 (1 / 2) - (f 0 0 + f 0 1) / 2) + v ^ 2 * f 0 1
  set sh := (1 - v) ^ 2 * f (1 / 2) 0 +
    2 * v * (1 - v) * (2 * f (1 / 2) (1 / 2) - (f (1 / 2) 0 + f (1 / 2) 1) / 2) +
    v ^ 2 * f (1 / 2) 1
  set s1 := (1 - v) ^ 2 * f 1 0 +
    2 * v * (1 - v) * (2 * f 1 (1 / 2) - (f 1 0 + f 1 1) / 2) + v ^ 2 * f 1 1
  have hre : (1 - u) ^ 2 * ((1 - v) ^ 2 * f 0 0 +
      2 * v * (1 - v) * (2 * f 0 (1 / 2) - (f 0 0 + f 0 1) / 2) + v ^ 2 * f 0 1) +
    2 * u * (1 - u) * ((1 - v) ^ 2 * (2 * f (1 / 2) 0 - (f 0 0 + f 1 0) / 2) +
      2 * v * (1 - v) * (2 * (2 * f (1 / 2) (1 / 2) - (f (1 / 2) 0 + f (1 / 2) 1) / 2) -
        ((2 * f 0 (1 / 2) - (f 0 0 + f 0 1) / 2) +
          (2 * f 1 (1 / 2) - (f 1 0 + f 1 1) / 2)) / 2) +
      v ^ 2 * (2 * f (1 / 2) 1 - (f 0 1 + f 1 1) / 2)) +
    u ^ 2 * ((1 - v) ^ 2 * f 1 0 +
      2 * v * (1 - v) * (2 * f 1 (1 / 2) - (f 1 0 + f 1 1) / 2) + v ^ 2 * f 1 1) =
    (1 - u) ^ 2 * s0 + 2 * u * (1 - u) * (2 * sh - (s0 + s1) / 2) + u ^ 2 * s1 := by
    dsimp [s0, sh, s1]; ring
  rw [hre, show s0 = f 0 v from h1 0, show sh = f (1 / 2) v from h1 (1 / 2),
    show s1 = f 1 v from h1 1, h2]

private def IsBernQuad1D (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, (1 - t) ^ 2 * f 0 + 2 * t * (1 - t) * (2 * f (1 / 2) - (f 0 + f 1) / 2) +
    t ^ 2 * f 1 = f t

private lemma isBernQuad1D_const (c : ℝ) : IsBernQuad1D (fun _ ↦ c) := fun t ↦ by
  dsimp; ring

private lemma isBernQuad1D_add {f g : ℝ → ℝ} (hf : IsBernQuad1D f) (hg : IsBernQuad1D g) :
    IsBernQuad1D (fun t ↦ f t + g t) := fun t ↦ by
  have h1 := hf t; have h2 := hg t; dsimp at *; linarith

private lemma isBernQuad1D_sub {f g : ℝ → ℝ} (hf : IsBernQuad1D f) (hg : IsBernQuad1D g) :
    IsBernQuad1D (fun t ↦ f t - g t) := fun t ↦ by
  have h1 := hf t; have h2 := hg t; dsimp at *; linarith

private lemma isBernQuad1D_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsBernQuad1D f) :
    IsBernQuad1D (fun t ↦ c * f t) := fun t ↦ by
  have h1 := hf t; dsimp at *; linear_combination c * h1

private lemma isBernQuad1D_lin (a0 a1 : ℝ) :
    IsBernQuad1D (fun t ↦ (1 - t) * a0 + t * a1) := fun t ↦ by
  dsimp; ring

private lemma isBernQuad1D_lin_mul (a0 a1 b0 b1 : ℝ) :
    IsBernQuad1D (fun t ↦ ((1 - t) * a0 + t * a1) * ((1 - t) * b0 + t * b1)) := fun t ↦ by
  dsimp; ring

private lemma isBernQuad1D_lin_sq (a0 a1 : ℝ) :
    IsBernQuad1D (fun t ↦ ((1 - t) * a0 + t * a1) ^ 2) := fun t ↦ by
  dsimp; ring

private lemma biQuad_sub_const (f00 f0h f01 fh0 fhh fh1 f10 f1h f11 u v s : ℝ) :
    (1 - u) ^ 2 * ((1 - v) ^ 2 * (f00 - s) +
        2 * v * (1 - v) * (2 * f0h - (f00 + f01) / 2 - s) + v ^ 2 * (f01 - s)) +
      2 * u * (1 - u) * ((1 - v) ^ 2 * (2 * fh0 - (f00 + f10) / 2 - s) +
        2 * v * (1 - v) * (2 * (2 * fhh - (fh0 + fh1) / 2) -
          (2 * f0h - (f00 + f01) / 2 + (2 * f1h - (f10 + f11) / 2)) / 2 - s) +
        v ^ 2 * (2 * fh1 - (f01 + f11) / 2 - s)) +
      u ^ 2 * ((1 - v) ^ 2 * (f10 - s) +
        2 * v * (1 - v) * (2 * f1h - (f10 + f11) / 2 - s) + v ^ 2 * (f11 - s)) =
    (1 - u) ^ 2 * ((1 - v) ^ 2 * f00 +
        2 * v * (1 - v) * (2 * f0h - (f00 + f01) / 2) + v ^ 2 * f01) +
      2 * u * (1 - u) * ((1 - v) ^ 2 * (2 * fh0 - (f00 + f10) / 2) +
        2 * v * (1 - v) * (2 * (2 * fhh - (fh0 + fh1) / 2) -
          (2 * f0h - (f00 + f01) / 2 + (2 * f1h - (f10 + f11) / 2)) / 2) +
        v ^ 2 * (2 * fh1 - (f01 + f11) / 2)) +
      u ^ 2 * ((1 - v) ^ 2 * f10 +
        2 * v * (1 - v) * (2 * f1h - (f10 + f11) / 2) + v ^ 2 * f11) - s := by
  have hrow (a b c t : ℝ) :
      (1 - t) ^ 2 * (a - s) + 2 * t * (1 - t) * (b - s) + t ^ 2 * (c - s) =
        ((1 - t) ^ 2 * a + 2 * t * (1 - t) * b + t ^ 2 * c) - s := by ring
  rw [hrow, hrow, hrow, hrow]

lemma sawinBiQuadOkRangeSlack_sound {qαLo qαHi slack : QVal} {useHd2 : Bool} {kMult : ℕ}
    {p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 : QVal} {n : ℕ}
    (hc : sawinBiQuadOkRangeSlack qαLo qαHi slack useHd2 kMult p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 n =
      true)
    (hx0_nn : 0 ≤ x0.toReal) (hxlt : x0.toReal < x1.toReal) (hx1_le : x1.toReal ≤ 1 / 4)
    (hy0_nn : 0 ≤ y0.toReal) (hylt : y0.toReal < y1.toReal) (hy1_le : y1.toReal ≤ 1 / 2)
    {x y : ℝ} (hxl : x0.toReal ≤ x) (hxr : x ≤ x1.toReal)
    (hyl : y0.toReal ≤ y) (hyr : y ≤ y1.toReal)
    (hp1_nn : 0 ≤ (1 - (y - y0.toReal) / (y1.toReal - y0.toReal)) * p1_0.toReal +
      ((y - y0.toReal) / (y1.toReal - y0.toReal)) * p1_1.toReal)
    (hp2_nn : 0 ≤ (1 - (x - x0.toReal) / (x1.toReal - x0.toReal)) * p2_0.toReal +
      ((x - x0.toReal) / (x1.toReal - x0.toReal)) * p2_1.toReal)
    (hαLo0 : 0 ≤ qαLo.toReal) (hαHi1 : qαHi.toReal ≤ 1)
    {α : ℝ} (hαLo : qαLo.toReal ≤ α) (hαHi : α ≤ qαHi.toReal) :
    let u := (x - x0.toReal) / (x1.toReal - x0.toReal)
    let v := (y - y0.toReal) / (y1.toReal - y0.toReal)
    let p1 := (1 - v) * p1_0.toReal + v * p1_1.toReal
    let p2 := (1 - u) * p2_0.toReal + u * p2_1.toReal
    let D := p1 + (kMult : ℝ) * p2
    slack.toReal ≤ (1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg x x) +
        2 * p1 * p2 * binEntropy₂ (sawinIndepArg x y) +
        p2 ^ 2 * binEntropy₂ (sawinIndepArg y y)) +
      α * D * (p1 * binEntropy₂ (min (2 * x) (1 / 2)) +
        p2 * (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0)) -
      D * (p1 * binEntropy₂ x + p2 * binEntropy₂ y) := by
  dsimp [sawinBiQuadOkRangeSlack] at hc
  match hex : extractBoxEnts useHd2 x0 x1 y0 y1 n with
  | some be =>
    rw [hex] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hb00, hb01⟩, hb02⟩, hb10⟩, hb11⟩, hb12⟩, hb20⟩, hb21⟩, hb22⟩
    have hdx : 0 < x1.toReal - x0.toReal := sub_pos.2 hxlt
    have hdy : 0 < y1.toReal - y0.toReal := sub_pos.2 hylt
    set u := (x - x0.toReal) / (x1.toReal - x0.toReal)
    set v := (y - y0.toReal) / (y1.toReal - y0.toReal)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hxl) hdx.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.2 ((div_le_one hdx).2 (by linarith))
    have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.2 hyl) hdy.le
    have hv1 : 0 ≤ 1 - v := sub_nonneg.2 ((div_le_one hdy).2 (by linarith))
    let ev := sawinBiQuadEvalRange qαLo qαHi kMult p1_0 p1_1 p2_0 p2_1 be
    let P : ℝ → ℝ → ℝ := fun ur vr ↦
      let p1 := (1 - vr) * p1_0.toReal + vr * p1_1.toReal
      let p2 := (1 - ur) * p2_0.toReal + ur * p2_1.toReal; let D := p1 + (kMult : ℝ) * p2
      let hh11 := (1 - ur) * be.h110.toReal + ur * be.h111.toReal
      let hhd1 := (1 - ur) * be.hd10.toReal + ur * be.hd11.toReal
      let hh12 := ((1 - ur) * (1 - vr) * be.h1200.toReal + (1 - ur) * vr * be.h1201.toReal) +
        (ur * (1 - vr) * be.h1210.toReal + ur * vr * be.h1211.toReal)
      let hh22 := (1 - vr) * be.h220.toReal + vr * be.h221.toReal
      let hhd2 := (1 - vr) * be.hd20.toReal + vr * be.hd21.toReal
      let hha1 := (1 - ur) * be.ua0.toReal + ur * be.ua1.toReal
      let hha2 := (1 - vr) * be.va0.toReal + vr * be.va1.toReal
      (1 - qαHi.toReal) * (p1 ^ 2 * hh11 + (2 * (p1 * p2) * hh12 + p2 ^ 2 * hh22)) +
        qαLo.toReal * (D * (p1 * hhd1 + p2 * hhd2)) - D * (p1 * hha1 + p2 * hha2)
    have hev : ∀ uq vq : QVal, (ev uq vq).toReal = P uq.toReal vq.toReal := fun uq vq ↦ by
      dsimp [ev, sawinBiQuadEvalRange, P]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        qInt_toReal, Int.cast_natCast]
    have hP_v : ∀ tr, (1 - v) ^ 2 * P tr 0 +
        2 * v * (1 - v) * (2 * P tr (1 / 2) - (P tr 0 + P tr 1) / 2) +
        v ^ 2 * P tr 1 = P tr v := fun tr ↦ by
      let p2 := (1 - tr) * p2_0.toReal + tr * p2_1.toReal
      let hh11 := (1 - tr) * be.h110.toReal + tr * be.h111.toReal
      let hhd1 := (1 - tr) * be.hd10.toReal + tr * be.hd11.toReal
      let hha1 := (1 - tr) * be.ua0.toReal + tr * be.ua1.toReal
      let hh12_0 := (1 - tr) * be.h1200.toReal + tr * be.h1210.toReal
      let hh12_1 := (1 - tr) * be.h1201.toReal + tr * be.h1211.toReal
      let Q : ℝ → ℝ := fun vr ↦
        let p1 := (1 - vr) * p1_0.toReal + vr * p1_1.toReal
        let D := (1 - vr) * (p1_0.toReal + (kMult : ℝ) * p2) +
          vr * (p1_1.toReal + (kMult : ℝ) * p2)
        (1 - qαHi.toReal) * (hh11 * p1 ^ 2 +
          (2 * p2 * (p1 * ((1 - vr) * hh12_0 + vr * hh12_1)) +
            p2 ^ 2 * ((1 - vr) * be.h220.toReal + vr * be.h221.toReal))) +
          qαLo.toReal * (D * ((1 - vr) * (p1_0.toReal * hhd1 + p2 * be.hd20.toReal) +
            vr * (p1_1.toReal * hhd1 + p2 * be.hd21.toReal))) -
          D * ((1 - vr) * (p1_0.toReal * hha1 + p2 * be.va0.toReal) +
            vr * (p1_1.toReal * hha1 + p2 * be.va1.toReal))
      have hQ : IsBernQuad1D Q :=
        isBernQuad1D_sub
          (isBernQuad1D_add
            (isBernQuad1D_const_mul (1 - qαHi.toReal)
              (isBernQuad1D_add
                (isBernQuad1D_const_mul hh11 (isBernQuad1D_lin_sq p1_0.toReal p1_1.toReal))
                (isBernQuad1D_add
                  (isBernQuad1D_const_mul (2 * p2)
                    (isBernQuad1D_lin_mul p1_0.toReal p1_1.toReal hh12_0 hh12_1))
                  (isBernQuad1D_const_mul (p2 ^ 2)
                    (isBernQuad1D_lin be.h220.toReal be.h221.toReal)))))
            (isBernQuad1D_const_mul qαLo.toReal
              (isBernQuad1D_lin_mul (p1_0.toReal + (kMult : ℝ) * p2)
                (p1_1.toReal + (kMult : ℝ) * p2) (p1_0.toReal * hhd1 + p2 * be.hd20.toReal)
                (p1_1.toReal * hhd1 + p2 * be.hd21.toReal))))
          (isBernQuad1D_lin_mul (p1_0.toReal + (kMult : ℝ) * p2)
            (p1_1.toReal + (kMult : ℝ) * p2) (p1_0.toReal * hha1 + p2 * be.va0.toReal)
            (p1_1.toReal * hha1 + p2 * be.va1.toReal))
      have hPQ : ∀ vr, P tr vr = Q vr := fun vr ↦ by
        have hD : (1 - vr) * p1_0.toReal + vr * p1_1.toReal + (kMult : ℝ) * p2 =
            (1 - vr) * (p1_0.toReal + (kMult : ℝ) * p2) +
              vr * (p1_1.toReal + (kMult : ℝ) * p2) := by ring
        have h12 : ((1 - tr) * (1 - vr) * be.h1200.toReal + (1 - tr) * vr * be.h1201.toReal) +
            (tr * (1 - vr) * be.h1210.toReal + tr * vr * be.h1211.toReal) =
            (1 - vr) * hh12_0 + vr * hh12_1 := by dsimp [hh12_0, hh12_1]; ring
        have hd : ((1 - vr) * p1_0.toReal + vr * p1_1.toReal) * hhd1 +
            p2 * ((1 - vr) * be.hd20.toReal + vr * be.hd21.toReal) =
            (1 - vr) * (p1_0.toReal * hhd1 + p2 * be.hd20.toReal) +
              vr * (p1_1.toReal * hhd1 + p2 * be.hd21.toReal) := by ring
        have ha : ((1 - vr) * p1_0.toReal + vr * p1_1.toReal) * hha1 +
            p2 * ((1 - vr) * be.va0.toReal + vr * be.va1.toReal) =
            (1 - vr) * (p1_0.toReal * hha1 + p2 * be.va0.toReal) +
              vr * (p1_1.toReal * hha1 + p2 * be.va1.toReal) := by ring
        dsimp [P, Q]
        change (1 - qαHi.toReal) * (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) ^ 2 * hh11 +
            (2 * (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) * p2) *
              (((1 - tr) * (1 - vr) * be.h1200.toReal + (1 - tr) * vr * be.h1201.toReal) +
                (tr * (1 - vr) * be.h1210.toReal + tr * vr * be.h1211.toReal)) +
              p2 ^ 2 * ((1 - vr) * be.h220.toReal + vr * be.h221.toReal))) +
            qαLo.toReal * (((1 - vr) * p1_0.toReal + vr * p1_1.toReal + (kMult : ℝ) * p2) *
              (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) * hhd1 +
                p2 * ((1 - vr) * be.hd20.toReal + vr * be.hd21.toReal))) -
            ((1 - vr) * p1_0.toReal + vr * p1_1.toReal + (kMult : ℝ) * p2) *
              (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) * hha1 +
                p2 * ((1 - vr) * be.va0.toReal + vr * be.va1.toReal)) = _
        rw [hD, h12, hd, ha, mul_comm (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) ^ 2) hh11,
          show 2 * (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) * p2) *
              ((1 - vr) * hh12_0 + vr * hh12_1) =
            2 * p2 * (((1 - vr) * p1_0.toReal + vr * p1_1.toReal) *
              ((1 - vr) * hh12_0 + vr * hh12_1)) by ring]
      simp_rw [hPQ]; exact hQ v
    have hP_u : (1 - u) ^ 2 * P 0 v +
        2 * u * (1 - u) * (2 * P (1 / 2) v - (P 0 v + P 1 v) / 2) +
        u ^ 2 * P 1 v = P u v := by
      let p1 := (1 - v) * p1_0.toReal + v * p1_1.toReal
      let hh22 := (1 - v) * be.h220.toReal + v * be.h221.toReal
      let hhd2 := (1 - v) * be.hd20.toReal + v * be.hd21.toReal
      let hha2 := (1 - v) * be.va0.toReal + v * be.va1.toReal
      let hh12_0 := (1 - v) * be.h1200.toReal + v * be.h1201.toReal
      let hh12_1 := (1 - v) * be.h1210.toReal + v * be.h1211.toReal
      let R : ℝ → ℝ := fun ur ↦
        let p2 := (1 - ur) * p2_0.toReal + ur * p2_1.toReal
        let D := (1 - ur) * (p1 + (kMult : ℝ) * p2_0.toReal) +
          ur * (p1 + (kMult : ℝ) * p2_1.toReal)
        (1 - qαHi.toReal) *
          (p1 ^ 2 * ((1 - ur) * be.h110.toReal + ur * be.h111.toReal) +
            (2 * p1 * (p2 * ((1 - ur) * hh12_0 + ur * hh12_1)) +
              hh22 * p2 ^ 2)) +
          qαLo.toReal * (D * ((1 - ur) * (p1 * be.hd10.toReal + p2_0.toReal * hhd2) +
            ur * (p1 * be.hd11.toReal + p2_1.toReal * hhd2))) -
          D * ((1 - ur) * (p1 * be.ua0.toReal + p2_0.toReal * hha2) +
            ur * (p1 * be.ua1.toReal + p2_1.toReal * hha2))
      have hR : IsBernQuad1D R :=
        isBernQuad1D_sub
          (isBernQuad1D_add
            (isBernQuad1D_const_mul (1 - qαHi.toReal)
              (isBernQuad1D_add
                (isBernQuad1D_const_mul (p1 ^ 2)
                  (isBernQuad1D_lin be.h110.toReal be.h111.toReal))
                (isBernQuad1D_add
                  (isBernQuad1D_const_mul (2 * p1)
                    (isBernQuad1D_lin_mul p2_0.toReal p2_1.toReal hh12_0 hh12_1))
                  (isBernQuad1D_const_mul hh22
                    (isBernQuad1D_lin_sq p2_0.toReal p2_1.toReal)))))
            (isBernQuad1D_const_mul qαLo.toReal
              (isBernQuad1D_lin_mul (p1 + (kMult : ℝ) * p2_0.toReal)
                (p1 + (kMult : ℝ) * p2_1.toReal) (p1 * be.hd10.toReal + p2_0.toReal * hhd2)
                (p1 * be.hd11.toReal + p2_1.toReal * hhd2))))
          (isBernQuad1D_lin_mul (p1 + (kMult : ℝ) * p2_0.toReal)
            (p1 + (kMult : ℝ) * p2_1.toReal) (p1 * be.ua0.toReal + p2_0.toReal * hha2)
            (p1 * be.ua1.toReal + p2_1.toReal * hha2))
      have hPR : ∀ ur, P ur v = R ur := fun ur ↦ by
        have hD : p1 + (kMult : ℝ) * ((1 - ur) * p2_0.toReal + ur * p2_1.toReal) =
            (1 - ur) * (p1 + (kMult : ℝ) * p2_0.toReal) +
              ur * (p1 + (kMult : ℝ) * p2_1.toReal) := by ring
        have h12 : ((1 - ur) * (1 - v) * be.h1200.toReal + (1 - ur) * v * be.h1201.toReal) +
            (ur * (1 - v) * be.h1210.toReal + ur * v * be.h1211.toReal) =
            (1 - ur) * hh12_0 + ur * hh12_1 := by dsimp [hh12_0, hh12_1]; ring
        have hd : p1 * ((1 - ur) * be.hd10.toReal + ur * be.hd11.toReal) +
            ((1 - ur) * p2_0.toReal + ur * p2_1.toReal) * hhd2 =
            (1 - ur) * (p1 * be.hd10.toReal + p2_0.toReal * hhd2) +
              ur * (p1 * be.hd11.toReal + p2_1.toReal * hhd2) := by ring
        have ha : p1 * ((1 - ur) * be.ua0.toReal + ur * be.ua1.toReal) +
            ((1 - ur) * p2_0.toReal + ur * p2_1.toReal) * hha2 =
            (1 - ur) * (p1 * be.ua0.toReal + p2_0.toReal * hha2) +
              ur * (p1 * be.ua1.toReal + p2_1.toReal * hha2) := by ring
        dsimp [P, R]
        change (1 - qαHi.toReal) * (p1 ^ 2 * ((1 - ur) * be.h110.toReal + ur * be.h111.toReal) +
            (2 * (p1 * ((1 - ur) * p2_0.toReal + ur * p2_1.toReal)) *
              (((1 - ur) * (1 - v) * be.h1200.toReal + (1 - ur) * v * be.h1201.toReal) +
                (ur * (1 - v) * be.h1210.toReal + ur * v * be.h1211.toReal)) +
              ((1 - ur) * p2_0.toReal + ur * p2_1.toReal) ^ 2 * hh22)) +
            qαLo.toReal * ((p1 + (kMult : ℝ) * ((1 - ur) * p2_0.toReal + ur * p2_1.toReal)) *
              (p1 * ((1 - ur) * be.hd10.toReal + ur * be.hd11.toReal) +
                ((1 - ur) * p2_0.toReal + ur * p2_1.toReal) * hhd2)) -
            (p1 + (kMult : ℝ) * ((1 - ur) * p2_0.toReal + ur * p2_1.toReal)) *
              (p1 * ((1 - ur) * be.ua0.toReal + ur * be.ua1.toReal) +
                ((1 - ur) * p2_0.toReal + ur * p2_1.toReal) * hha2) = _
        rw [hD, h12, hd, ha,
          mul_comm (((1 - ur) * p2_0.toReal + ur * p2_1.toReal) ^ 2) hh22,
          show 2 * (p1 * ((1 - ur) * p2_0.toReal + ur * p2_1.toReal)) *
              ((1 - ur) * hh12_0 + ur * hh12_1) =
            2 * p1 * (((1 - ur) * p2_0.toReal + ur * p2_1.toReal) *
              ((1 - ur) * hh12_0 + ur * hh12_1)) by ring]
      simp_rw [hPR]; exact hR u
    have hle : ∀ {q : QVal}, qLe slack q = true → 0 ≤ q.toReal - slack.toReal := fun hq ↦
      sub_nonneg.2 (qLe_sound hq)
    let r0 := biQuadRow (ev qZero qZero) (ev qZero qHalf) (ev qZero qOne)
    let r1 := biQuadRow (ev qHalf qZero) (ev qHalf qHalf) (ev qHalf qOne)
    let r2 := biQuadRow (ev qOne qZero) (ev qOne qHalf) (ev qOne qOne)
    let b0 := biQuadRow r0.1 r1.1 r2.1
    let b1 := biQuadRow r0.2.1 r1.2.1 r2.2.1
    let b2 := biQuadRow r0.2.2 r1.2.2 r2.2.2
    change qLe slack b0.1 = true at hb00; change qLe slack b1.1 = true at hb01
    change qLe slack b2.1 = true at hb02; change qLe slack b0.2.1 = true at hb10
    change qLe slack b1.2.1 = true at hb11; change qLe slack b2.2.1 = true at hb12
    change qLe slack b0.2.2 = true at hb20; change qLe slack b1.2.2 = true at hb21
    change qLe slack b2.2.2 = true at hb22
    have hP_nn : slack.toReal ≤ P u v := by
      have hbn := bernstein2D_nonneg hu0 hu1 hv0 hv1 (hle hb00) (hle hb01) (hle hb02)
        (hle hb10) (hle hb11) (hle hb12) (hle hb20) (hle hb21) (hle hb22)
      simp only [b0, b1, b2, r0, r1, r2, biQuadRow_real, hev, qZero_real, qHalf_real, qOne_real]
        at hbn
      rw [biQuad_sub_const (P 0 0) (P 0 (1 / 2)) (P 0 1) (P (1 / 2) 0) (P (1 / 2) (1 / 2))
        (P (1 / 2) 1) (P 1 0) (P 1 (1 / 2)) (P 1 1) u v slack.toReal,
        biQuad2D_id P hP_v hP_u] at hbn
      exact sub_nonneg.1 hbn
    obtain ⟨h11_le, hd1_le, h12_le, h22_le, hd2_le, ha1_le, ha2_le⟩ :=
      extractBoxEnts_sound hex hx0_nn hxlt hx1_le hy0_nn hylt hy1_le hxl hxr hyl hyr
    set p1 := (1 - v) * p1_0.toReal + v * p1_1.toReal
    set p2 := (1 - u) * p2_0.toReal + u * p2_1.toReal; set D := p1 + (kMult : ℝ) * p2
    have hD_nn : 0 ≤ D := add_nonneg hp1_nn (mul_nonneg (Nat.cast_nonneg _) hp2_nn)
    have h1mα : 0 ≤ 1 - qαHi.toReal := sub_nonneg.2 hαHi1
    have tind := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h11_le (sq_nonneg p1))
      (mul_le_mul_of_nonneg_left h12_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hp1_nn hp2_nn))))
      (mul_le_mul_of_nonneg_left h22_le (sq_nonneg p2))) h1mα
    have tdep := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hd1_le hp1_nn)
      (mul_le_mul_of_nonneg_left hd2_le hp2_nn)) (mul_nonneg hαLo0 hD_nn)
    have ta := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha1_le hp1_nn)
      (mul_le_mul_of_nonneg_left ha2_le hp2_nn)) hD_nn
    have hStep1 : slack.toReal ≤
        (1 - qαHi.toReal) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg x x) +
          2 * (p1 * p2) * binEntropy₂ (sawinIndepArg x y) +
          p2 ^ 2 * binEntropy₂ (sawinIndepArg y y)) +
        qαLo.toReal * (D * (p1 * binEntropy₂ (min (2 * x) (1 / 2)) +
          p2 * (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0))) -
        D * (p1 * binEntropy₂ x + p2 * binEntropy₂ y) := by
      have hP' : slack.toReal ≤
          (1 - qαHi.toReal) * (p1 ^ 2 * ((1 - u) * be.h110.toReal + u * be.h111.toReal) +
            (2 * (p1 * p2) *
              (((1 - u) * (1 - v) * be.h1200.toReal + (1 - u) * v * be.h1201.toReal) +
                (u * (1 - v) * be.h1210.toReal + u * v * be.h1211.toReal)) +
            p2 ^ 2 * ((1 - v) * be.h220.toReal + v * be.h221.toReal))) +
          qαLo.toReal * (D * (p1 * ((1 - u) * be.hd10.toReal + u * be.hd11.toReal) +
            p2 * ((1 - v) * be.hd20.toReal + v * be.hd21.toReal))) -
          D * (p1 * ((1 - u) * be.ua0.toReal + u * be.ua1.toReal) +
            p2 * ((1 - v) * be.va0.toReal + v * be.va1.toReal)) := by
        dsimp only [P] at hP_nn; dsimp only [p1, p2, D]; exact hP_nn
      have htind' :
          (1 - qαHi.toReal) * (p1 ^ 2 * ((1 - u) * be.h110.toReal + u * be.h111.toReal) +
            (2 * (p1 * p2) *
              (((1 - u) * (1 - v) * be.h1200.toReal + (1 - u) * v * be.h1201.toReal) +
                (u * (1 - v) * be.h1210.toReal + u * v * be.h1211.toReal)) +
            p2 ^ 2 * ((1 - v) * be.h220.toReal + v * be.h221.toReal))) ≤
          (1 - qαHi.toReal) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg x x) +
            2 * (p1 * p2) * binEntropy₂ (sawinIndepArg x y) +
            p2 ^ 2 * binEntropy₂ (sawinIndepArg y y)) := by
        simpa only [add_assoc] using tind
      have htdep' :
          qαLo.toReal * (D * (p1 * ((1 - u) * be.hd10.toReal + u * be.hd11.toReal) +
            p2 * ((1 - v) * be.hd20.toReal + v * be.hd21.toReal))) ≤
          qαLo.toReal * (D * (p1 * binEntropy₂ (min (2 * x) (1 / 2)) +
            p2 * (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0))) := by
        simpa only [mul_assoc] using tdep
      exact hP'.trans (sub_le_sub (add_le_add htind' htdep') ta)
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hx0_nn.trans hxl, hxr.trans (hx1_le.trans (by norm_num))⟩
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hy0_nn.trans hyl, hyr.trans (hy1_le.trans (by norm_num))⟩
    have hInd_nn : 0 ≤ p1 ^ 2 * binEntropy₂ (sawinIndepArg x x) +
        2 * (p1 * p2) * binEntropy₂ (sawinIndepArg x y) +
        p2 ^ 2 * binEntropy₂ (sawinIndepArg y y) := by
      have h1 := binEntropy₂_nonneg (sawinIndepArg_mem_Icc hx_mem hx_mem).1
        (sawinIndepArg_mem_Icc hx_mem hx_mem).2
      have h2 := binEntropy₂_nonneg (sawinIndepArg_mem_Icc hx_mem hy_mem).1
        (sawinIndepArg_mem_Icc hx_mem hy_mem).2
      have h3 := binEntropy₂_nonneg (sawinIndepArg_mem_Icc hy_mem hy_mem).1
        (sawinIndepArg_mem_Icc hy_mem hy_mem).2
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg p1) h1)
        (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hp1_nn hp2_nn)) h2))
        (mul_nonneg (sq_nonneg p2) h3)
    have hDep_nn : 0 ≤ D * (p1 * binEntropy₂ (min (2 * x) (1 / 2)) +
        p2 * (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0)) := by
      have h1 : 0 ≤ binEntropy₂ (min (2 * x) (1 / 2)) :=
        binEntropy₂_nonneg (le_min (by linarith [hx_mem.1]) (by norm_num))
          ((min_le_right _ _).trans (by norm_num))
      have h2 : 0 ≤ (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0) := by
        split_ifs
        · exact binEntropy₂_nonneg (le_min (by linarith [hy_mem.1]) (by norm_num))
            ((min_le_right _ _).trans (by norm_num))
        · exact le_rfl
      exact mul_nonneg hD_nn (add_nonneg (mul_nonneg hp1_nn h1) (mul_nonneg hp2_nn h2))
    have hInd_mono := mul_le_mul_of_nonneg_right (sub_le_sub_left hαHi 1) hInd_nn
    have hDep_mono := mul_le_mul_of_nonneg_right hαLo hDep_nn
    have hStep2 := sub_le_sub_right (add_le_add hInd_mono hDep_mono)
      (D * (p1 * binEntropy₂ x + p2 * binEntropy₂ y))
    simpa only [mul_assoc] using hStep1.trans hStep2
  | none => rw [hex] at hc; simp at hc

lemma sawinBiQuadOk_sound {useHd2 : Bool} {kMult : ℕ}
    {p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 : QVal} {n : ℕ}
    (hc : sawinBiQuadOk useHd2 kMult p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 n = true)
    (hx0_nn : 0 ≤ x0.toReal) (hxlt : x0.toReal < x1.toReal) (hx1_le : x1.toReal ≤ 1 / 4)
    (hy0_nn : 0 ≤ y0.toReal) (hylt : y0.toReal < y1.toReal) (hy1_le : y1.toReal ≤ 1 / 2)
    {x y : ℝ} (hxl : x0.toReal ≤ x) (hxr : x ≤ x1.toReal)
    (hyl : y0.toReal ≤ y) (hyr : y ≤ y1.toReal)
    (hp1_nn : 0 ≤ (1 - (y - y0.toReal) / (y1.toReal - y0.toReal)) * p1_0.toReal +
      ((y - y0.toReal) / (y1.toReal - y0.toReal)) * p1_1.toReal)
    (hp2_nn : 0 ≤ (1 - (x - x0.toReal) / (x1.toReal - x0.toReal)) * p2_0.toReal +
      ((x - x0.toReal) / (x1.toReal - x0.toReal)) * p2_1.toReal) :
    let u := (x - x0.toReal) / (x1.toReal - x0.toReal)
    let v := (y - y0.toReal) / (y1.toReal - y0.toReal)
    let p1 := (1 - v) * p1_0.toReal + v * p1_1.toReal
    let p2 := (1 - u) * p2_0.toReal + u * p2_1.toReal
    let D := p1 + (kMult : ℝ) * p2
    0 ≤ (1 - (alpha₀ : ℝ)) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg x x) +
        2 * p1 * p2 * binEntropy₂ (sawinIndepArg x y) +
        p2 ^ 2 * binEntropy₂ (sawinIndepArg y y)) +
      (alpha₀ : ℝ) * D * (p1 * binEntropy₂ (min (2 * x) (1 / 2)) +
        p2 * (if useHd2 then binEntropy₂ (min (2 * y) (1 / 2)) else 0)) -
      D * (p1 * binEntropy₂ x + p2 * binEntropy₂ y) := by
  change sawinBiQuadOkRangeSlack qα qα qZero useHd2 kMult p1_0 p1_1 p2_0 p2_1 x0 x1 y0 y1 n =
    true at hc
  have h := sawinBiQuadOkRangeSlack_sound (slack := qZero) (α := (alpha₀ : ℝ)) hc hx0_nn hxlt
    hx1_le hy0_nn hylt hy1_le hxl hxr hyl hyr hp1_nn hp2_nn
    (by simpa [qα_real] using alpha₀_pos.le) (by simpa [qα_real] using alpha₀_lt_one.le)
    qα_real.le qα_real.ge
  rwa [qZero_real] at h

end BoxCertificatesAndBiQuad

end Papers.arxiv_2212_12500
