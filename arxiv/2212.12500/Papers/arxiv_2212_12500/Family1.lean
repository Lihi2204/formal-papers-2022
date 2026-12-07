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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_12500.BoxCert
import Papers.arxiv_2212_12500.QInterval

/-!
# Certified Verification of Family 1 (`arxiv-2212.12500`)

Analytic small-argument, Bernstein partition, and Taylor-convexity verification of Family 1
(`p₁ = 0 ∨ p₂ = 0`, two-point atomic distributions) at `(α₀, c₀)` and over the certified
near-optimal parameter box containing `(alphaOpt b₂, cOfRoot b₂)` under standard Lean axioms.

## Main declarations

* `family1_nonneg`: nonnegativity of `threePointSawinGap` at `(alpha₀, c₀)` on all feasible
  two-point boundary distributions `(b, a)`.
* `family1_nonneg_of_zero_slope`: uniform nonnegativity of `threePointSawinGap` for any `(α, c)`
  in `[0.0356068, 0.0356072] × [0.3823455, 0.38234554]` with an interior zero-value/zero-slope
  point `u₀ ∈ [0.617, 0.75]` (in particular `(alphaOpt b₂, cOfRoot b₂)` at `u₀ = 1 - b₂`).

## Source correspondence

* `main.tex:598-605`: `family1_nonneg`, `family1_nonneg_of_zero_slope`.
-/

public section

namespace Papers.arxiv_2212_12500

section Family1Verification

private lemma binEntropy₂_quarter_ge_four_fifths : (4 / 5 : ℝ) ≤ binEntropy₂ (1 / 4) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h35 : 5 * Real.log 3 < 8 * Real.log 2 := by
    have hlt : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using hlt
  have hbin : binEntropy₂ (1 / 4 : ℝ) = (2 * Real.log 2 - 3 / 4 * Real.log 3) / Real.log 2 := by
    rw [binEntropy₂_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num, Real.log_zpow,
      show (1 - 2 ^ (-2 : ℤ) : ℝ) = 3 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp [hlog2.ne']; ring
  rw [hbin, le_div_iff₀ hlog2]; linarith

private lemma f1Deriv_bound {b : ℝ} (hb0 : 0 < b) (hbc : b ≤ (c₀ : ℝ)) :
    binEntropy₂ b ≤ 2 * (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) * binEntropy₂ (2 * b - b ^ 2) +
      2 * (alpha₀ : ℝ) * binEntropy₂ (min (2 * b) (1 / 2)) := by
  rcases le_or_gt b (38 / 100) with hb38 | hb38
  · have hle_u : b ≤ 2 * b - b ^ 2 := by nlinarith [hbc]
    have hbin_le : binEntropy₂ b ≤ binEntropy₂ (2 * b - b ^ 2) := by
      rcases le_or_gt (2 * b - b ^ 2) (1 / 2) with hu2 | hu2
      · exact binEntropy₂_monoOn ⟨hb0.le, by linarith⟩ ⟨by nlinarith, by linarith⟩ hle_u
      · rw [← binEntropy₂_one_sub b]
        exact binEntropy₂_antiOn ⟨by linarith, by nlinarith⟩ ⟨by linarith, by linarith⟩
          (by nlinarith)
    have h2_nn : 0 ≤ 2 * (alpha₀ : ℝ) * binEntropy₂ (min (2 * b) (1 / 2)) :=
      mul_nonneg (by rw [alpha₀_eq]; norm_num) (binEntropy₂_nonneg
        (le_min (by linarith) (by norm_num)) ((min_le_right _ _).trans (by norm_num)))
    have hcof : 1 ≤ 2 * (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) := by
      rw [alpha₀_eq, c₀_eq]; norm_num
    nlinarith [binEntropy₂_nonneg hb0.le (by linarith)]
  · have h2_val : binEntropy₂ (min (2 * b) (1 / 2)) = 1 := by
      rw [min_eq_right (by linarith), show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv]
    have hb39 : b ≤ 39 / 100 := by linarith [show (c₀ : ℝ) ≤ 39 / 100 by rw [c₀_eq]; norm_num]
    have h1u_ge : 1 / 4 ≤ 1 - (2 * b - b ^ 2) := by nlinarith
    have hbin_ge : (4 / 5 : ℝ) ≤ binEntropy₂ (2 * b - b ^ 2) := by
      rw [← binEntropy₂_one_sub (2 * b - b ^ 2)]
      exact binEntropy₂_quarter_ge_four_fifths.trans (binEntropy₂_monoOn
        (by norm_num) ⟨by linarith, by nlinarith [show 1 - (2 * b - b ^ 2) = (1 - b) ^ 2 by ring]⟩
        h1u_ge)
    have h1_le : binEntropy₂ b ≤ 1 := binEntropy₂_le_one b
    rw [h2_val]
    nlinarith [show 1 ≤ 2 * (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) * (4 / 5) + 2 * (alpha₀ : ℝ) by
      rw [alpha₀_eq, c₀_eq]; norm_num, show 0 ≤ 2 * (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) by
      rw [alpha₀_eq, c₀_eq]; norm_num]

private def f1BernEval (lo hi y10 y11 y20 u0 u1 t : QVal) : QVal :=
  let t1 := qSub qOne t; let b := qAdd (qMul t1 lo) (qMul t hi)
  let c1 := qMul (qSub qOne qα) (qPow (qSub qOne qc₀) 2); let c3 := qSub qOne qc₀
  qSub (qAdd (qMul c1 (qAdd (qMul t1 y10) (qMul t y11)))
      (qMul qα (qMul (qSub qOne b) (qMul (qAdd (qSub qOne (qMul qTwo qc₀)) b) y20))))
    (qMul c3 (qMul (qSub qOne b) (qAdd (qMul t1 u0) (qMul t u1))))

private def f1BernCheck (lo hi : QVal) (n : ℕ) : Bool :=
  let s1lo := qSub (qMul qTwo lo) (qPow lo 2); let s1hi := qSub (qMul qTwo hi) (qPow hi 2)
  match qEntLo s1lo n, qEntLo s1hi n, qEntLo (qMin (qMul qTwo lo) qHalf) n,
      qTanUpper lo hi n with
  | some y10, some y11, some y20, some (u0, u1) =>
    let ev := f1BernEval lo hi y10 y11 y20 u0 u1
    let (b0, b1, b2) := biQuadRow (ev qZero) (ev qHalf) (ev qOne)
    qLe qZero lo && qLt lo hi && qLe hi qQuarter &&
      qLe qZero b0 && qLe qZero b1 && qLe qZero b2
  | _, _, _, _ => false

private lemma f1BernCheck_sound {lo hi : QVal} {n : ℕ}
    (hc : f1BernCheck lo hi n = true) {b : ℝ} (hblo : lo.toReal ≤ b)
    (hbhi : b ≤ hi.toReal) :
    0 ≤ (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - (c₀ : ℝ)) * (1 - b) * binEntropy₂ b := by
  dsimp [f1BernCheck] at hc
  match h1 : qEntLo (qSub (qMul qTwo lo) (qPow lo 2)) n,
      h2 : qEntLo (qSub (qMul qTwo hi) (qPow hi 2)) n,
      h3 : qEntLo (qMin (qMul qTwo lo) qHalf) n, h4 : qTanUpper lo hi n with
  | some y10, some y11, some y20, some (u0, u1) =>
    rw [h1, h2, h3, h4] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨h0loq, hltq⟩, hhi4q⟩, hb0q⟩, hb1q⟩, hb2q⟩
    have h0lo : 0 ≤ lo.toReal := by simpa [qZero_real] using qLe_sound h0loq
    have hlt : lo.toReal < hi.toReal := qLt_sound hltq
    have hhi4 : hi.toReal ≤ 1 / 4 := by simpa [qQuarter_real] using qLe_sound hhi4q
    have hy10_le := (qEntLo_sound h1).2; have hy11_le := (qEntLo_sound h2).2
    have hy20_le := (qEntLo_sound h3).2
    simp only [qSub_toReal, qMul_toReal, qPow_toReal, qMin_toReal, qTwo_real, qHalf_real]
      at hy10_le hy11_le hy20_le
    set t := (b - lo.toReal) / (hi.toReal - lo.toReal)
    have hdiff_pos : 0 < hi.toReal - lo.toReal := sub_pos.2 hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hblo) hdiff_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hdiff_pos).2 (by linarith))
    have hb_eq : (1 - t) * lo.toReal + t * hi.toReal = b := by
      dsimp [t]; field_simp [hdiff_pos.ne']; ring
    let ev := f1BernEval lo hi y10 y11 y20 u0 u1
    let P : ℝ → ℝ := fun tr ↦
      let br := (1 - tr) * lo.toReal + tr * hi.toReal
      (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * ((1 - tr) * y10.toReal + tr * y11.toReal) +
        (alpha₀ : ℝ) * (1 - br) * (1 - 2 * (c₀ : ℝ) + br) * y20.toReal -
        (1 - (c₀ : ℝ)) * (1 - br) * ((1 - tr) * u0.toReal + tr * u1.toReal)
    have hev : ∀ tq : QVal, (ev tq).toReal = P tq.toReal := fun tq ↦ by
      dsimp [ev, f1BernEval, P]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        qα_real, qc₀_real]; ring
    have hb0r : 0 ≤ (ev qZero).toReal := by
      have hr := qLe_sound hb0q; rwa [qZero_real, (biQuadRow_real _ _ _).1] at hr
    have hb1r : 0 ≤ 2 * (ev qHalf).toReal - ((ev qZero).toReal + (ev qOne).toReal) / 2 := by
      have hr := qLe_sound hb1q; rw [qZero_real] at hr; linarith [(biQuadRow_real (ev qZero)
        (ev qHalf) (ev qOne)).2.1]
    have hb2r : 0 ≤ (ev qOne).toReal := by
      have hr := qLe_sound hb2q; rwa [qZero_real, (biQuadRow_real _ _ _).2.2] at hr
    have hP_bern : P t = (1 - t) ^ 2 * (ev qZero).toReal +
        2 * t * (1 - t) * (2 * (ev qHalf).toReal - ((ev qZero).toReal + (ev qOne).toReal) / 2) +
        t ^ 2 * (ev qOne).toReal := by
      rw [hev qZero, hev qHalf, hev qOne, qZero_real, qHalf_real, qOne_real]; dsimp [P]; ring
    have hP_nn : 0 ≤ P t := by rw [hP_bern]; positivity
    have hsec : (1 - t) * y10.toReal + t * y11.toReal ≤ binEntropy₂ (2 * b - b ^ 2) :=
      (add_le_add (mul_le_mul_of_nonneg_left hy10_le ht1)
        (mul_le_mul_of_nonneg_left hy11_le ht0)).trans
        (secant_hSelfIndep_half h0lo (hhi4.trans (by norm_num)) hblo hbhi hlt)
    have hy2_mono : y20.toReal ≤ binEntropy₂ (min (2 * b) (1 / 2)) :=
      hy20_le.trans (binEntropy₂_monoOn
        (⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩)
        (⟨le_min (by linarith [h0lo.trans hblo]) (by norm_num),
          (min_le_right _ _).trans (by norm_num)⟩) (min_le_min (by linarith) le_rfl))
    have htang : binEntropy₂ b ≤ (1 - t) * u0.toReal + t * u1.toReal := by
      simpa [hb_eq] using qTanUpper_sound h4 h0lo hlt (hhi4.trans (by norm_num)) ht0 (by linarith)
    have h1mb : 0 ≤ 1 - b := by linarith [hbhi.trans hhi4]
    have h2_nn : 0 ≤ (1 - b) * (1 - 2 * (c₀ : ℝ) + b) :=
      mul_nonneg h1mb (by nlinarith [c₀_lt_half, h0lo.trans hblo])
    have h1mc : 0 ≤ 1 - (c₀ : ℝ) := sub_nonneg.2 (c₀_lt_half.le.trans (by norm_num))
    have h1mα : 0 ≤ 1 - (alpha₀ : ℝ) := sub_nonneg.2 alpha₀_lt_one.le
    dsimp [P] at hP_nn; rw [hb_eq] at hP_nn
    have t1 := mul_le_mul_of_nonneg_left hsec (mul_nonneg h1mα (sq_nonneg (1 - (c₀ : ℝ))))
    have t2 := mul_le_mul_of_nonneg_left hy2_mono (mul_nonneg alpha₀_pos.le h2_nn)
    have t3 := mul_le_mul_of_nonneg_left htang (mul_nonneg h1mc h1mb)
    linarith [hP_nn, t1, t2, t3]
  | some _, some _, some _, none => rw [h1, h2, h3, h4] at hc; simp at hc
  | some _, some _, none, _ => rw [h1, h2, h3] at hc; simp at hc
  | some _, none, _, _ => rw [h1, h2] at hc; simp at hc
  | none, _, _, _ => rw [h1] at hc; simp at hc

private lemma f1AllBern_check_ok :
    checkPartition (fun lo hi ↦ f1BernCheck lo hi 4)
      [qCent, qf 1 50, qf 1 40, qf 1 25, qf 1 20, qf 3 50, qf 2 25, qf 1 10, qf 3 25, qf 1 8,
       qf 7 50, qf 3 20, qf 4 25, qf 7 40, qf 9 50, qf 1 5, qf 21 100, qf 9 40, qf 6 25, qQuarter]
      = true := by decide

private lemma f1_quarter_nonneg {b : ℝ} (hb0 : 1 / 100 ≤ b) (hb4 : b ≤ 1 / 4) :
    0 ≤ (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - (c₀ : ℝ)) * (1 - b) * binEntropy₂ b := by
  obtain ⟨_, _, hc, hblo, hbhi⟩ := checkPartition_sound (x := b)
    [qf 1 40, qf 1 25, qf 1 20, qf 3 50, qf 2 25, qf 1 10, qf 3 25, qf 1 8, qf 7 50, qf 3 20,
      qf 4 25, qf 7 40, qf 9 50, qf 1 5, qf 21 100, qf 9 40, qf 6 25, qQuarter] qCent (qf 1 50)
    f1AllBern_check_ok (by simpa [qCent_real] using hb0) (fun last hl ↦ by
      simp only [List.getLast?_cons, List.getLast?_nil, Option.mem_def, Option.some.injEq] at hl
      subst hl; simpa [qQuarter_real] using hb4)
  exact f1BernCheck_sound hc hblo hbhi

private def kSecondDerivCheck (ul uh : QVal) (n : ℕ) : Bool :=
  let c1 := qMul (qSub qOne qα) (qPow (qSub qOne qc₀) 2); let c3 := qSub qOne qc₀
  let oneMinusU2hi := qSub qOne (qPow uh 2); let oneMinusUlo := qSub qOne ul
  match qLogBounds oneMinusU2hi n, qLogBounds uh n, qLogBounds oneMinusUlo n with
  | some (l1u2, _), some (_, uh_u), some (_, ul_u) =>
    let num := qAdd (qMul (qMul qTwo c1) l1u2)
      (qAdd (qMul (qSub (qMul (qInt 4) c1) (qMul qTwo c3)) (qNeg uh_u))
        (qAdd (qMul (qMul qTwo c3) (qNeg ul_u))
          (qAdd (qNeg (qDiv (qMul (qInt 4) c1) oneMinusU2hi)) (qDiv c3 oneMinusUlo))))
    qLe ul uh && qLt uh qOne && qLe (qf 1 10) (qSub (qDiv num qLog2Hi) (qMul qTwo qα))
  | _, _, _ => false

private lemma kSecondDerivCheck_sound {ul uh : QVal} {n : ℕ}
    (hc : kSecondDerivCheck ul uh n = true) {u : ℝ}
    (hu_pos : 0 < u) (hulo : ul.toReal ≤ u) (huhi : u ≤ uh.toReal) :
    (1 / 10 : ℝ) ≤
      ((1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 *
          (2 * Real.log (1 - u ^ 2) - 4 * Real.log u - 4 / (1 - u ^ 2)) -
        (1 - (c₀ : ℝ)) * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u))) / Real.log 2 -
        2 * (alpha₀ : ℝ) := by
  dsimp [kSecondDerivCheck] at hc
  match h1 : qLogBounds (qSub qOne (qPow uh 2)) n, h2 : qLogBounds uh n,
      h3 : qLogBounds (qSub qOne ul) n with
  | some (l1u2, _), some (_, uh_u), some (_, ul_u) =>
    rw [h1, h2, h3] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨_, hltq⟩, hchk⟩
    have huh_lt1 : uh.toReal < 1 := by simpa [qOne_real] using qLt_sound hltq
    obtain ⟨_, ho2_pos, hl1u2_le, _⟩ := qLogBounds_sound h1
    obtain ⟨_, _, _, huh_ge⟩ := qLogBounds_sound h2
    obtain ⟨_, ho1_pos, _, hul_ge⟩ := qLogBounds_sound h3
    rw [qSub_toReal, qPow_toReal, qOne_real] at ho2_pos hl1u2_le
    rw [qSub_toReal, qOne_real] at ho1_pos hul_ge
    have hu_lt1 : u < 1 := huhi.trans_lt huh_lt1
    have hlog1u2 : l1u2.toReal ≤ Real.log (1 - u ^ 2) :=
      hl1u2_le.trans (Real.log_le_log ho2_pos (by nlinarith [hu_pos]))
    have hlog_u : -uh_u.toReal ≤ -Real.log u := by linarith [Real.log_le_log hu_pos huhi]
    have hlog_1u : -ul_u.toReal ≤ -Real.log (1 - u) := by
      linarith [Real.log_le_log (sub_pos.2 hu_lt1) (by linarith : 1 - u ≤ 1 - ul.toReal)]
    set c1 := qMul (qSub qOne qα) (qPow (qSub qOne qc₀) 2); set c3 := qSub qOne qc₀
    have hc1_r : c1.toReal = (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 := by
      simp [c1, qMul_toReal, qSub_toReal, qPow_toReal, qOne_real, qα_real, qc₀_real]
    have hc3_r : c3.toReal = 1 - (c₀ : ℝ) := by simp [c3, qSub_toReal, qOne_real, qc₀_real]
    have hc1_nn : 0 ≤ 4 * c1.toReal := by rw [hc1_r, alpha₀_eq, c₀_eq]; norm_num
    have hc3_nn : 0 ≤ c3.toReal := by rw [hc3_r, c₀_eq]; norm_num
    have hinv_u2 : -(4 * c1.toReal / (1 - uh.toReal ^ 2)) ≤ -(4 * c1.toReal / (1 - u ^ 2)) := by
      linarith [div_le_div_of_nonneg_left hc1_nn ho2_pos
        (by nlinarith [hu_pos] : 1 - uh.toReal ^ 2 ≤ 1 - u ^ 2)]
    have hinv_1u : c3.toReal / (1 - ul.toReal) ≤ c3.toReal / (1 - u) :=
      div_le_div_of_nonneg_left hc3_nn (sub_pos.2 hu_lt1) (by linarith)
    set num := qAdd (qMul (qMul qTwo c1) l1u2)
      (qAdd (qMul (qSub (qMul (qInt 4) c1) (qMul qTwo c3)) (qNeg uh_u))
        (qAdd (qMul (qMul qTwo c3) (qNeg ul_u))
          (qAdd (qNeg (qDiv (qMul (qInt 4) c1) (qSub qOne (qPow uh 2))))
            (qDiv c3 (qSub qOne ul)))))
    have hqr := qLe_sound hchk
    have hlog2_pos : 0 < qLog2Hi.toReal := (Real.log_pos one_lt_two).trans_le log_two_bounds.2
    rw [qSub_toReal, qDiv_toReal_of_pos hlog2_pos, qMul_toReal, qTwo_real, qα_real,
      show (qf 1 10).toReal = 1 / 10 by norm_num [qf_toReal]] at hqr
    have hnum_r : num.toReal = 2 * c1.toReal * l1u2.toReal +
        (4 * c1.toReal - 2 * c3.toReal) * (-uh_u.toReal) +
        2 * c3.toReal * (-ul_u.toReal) - 4 * c1.toReal / (1 - uh.toReal ^ 2) +
        c3.toReal / (1 - ul.toReal) := by
      dsimp [num]
      rw [qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal, qNeg_toReal,
        qDiv_toReal_of_pos (by rw [qSub_toReal, qPow_toReal, qOne_real]; exact ho2_pos),
        qDiv_toReal_of_pos (by rw [qSub_toReal, qOne_real]; exact ho1_pos)]
      simp only [qMul_toReal, qSub_toReal, qNeg_toReal, qPow_toReal, qOne_real, qTwo_real,
        qInt_toReal, Int.cast_ofNat]; ring
    have hnum_pos : 0 < num.toReal :=
      (div_pos_iff_of_pos_right hlog2_pos).1 (by linarith [alpha₀_pos])
    have hm1 := mul_le_mul_of_nonneg_left hlog1u2
      (by rw [hc1_r, alpha₀_eq, c₀_eq]; norm_num : 0 ≤ 2 * c1.toReal)
    have hm2 := mul_le_mul_of_nonneg_left hlog_u
      (by rw [hc1_r, hc3_r, alpha₀_eq, c₀_eq]; norm_num : 0 ≤ 4 * c1.toReal - 2 * c3.toReal)
    have hm3 := mul_le_mul_of_nonneg_left hlog_1u
      (by rw [hc3_r, c₀_eq]; norm_num : 0 ≤ 2 * c3.toReal)
    have hnum_le : num.toReal ≤ c1.toReal * (2 * Real.log (1 - u ^ 2) - 4 * Real.log u -
        4 / (1 - u ^ 2)) - c3.toReal * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u)) := by
      have hid : c1.toReal * (2 * Real.log (1 - u ^ 2) - 4 * Real.log u - 4 / (1 - u ^ 2)) -
          c3.toReal * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u)) =
          2 * c1.toReal * Real.log (1 - u ^ 2) + (4 * c1.toReal - 2 * c3.toReal) * (-Real.log u) +
          2 * c3.toReal * (-Real.log (1 - u)) - 4 * c1.toReal / (1 - u ^ 2) +
          c3.toReal / (1 - u) := by ring
      rw [hnum_r, hid]; linarith [hm1, hm2, hm3, hinv_u2, hinv_1u]
    have hdiv_le :=
      div_le_div_of_nonneg_left hnum_pos.le (Real.log_pos one_lt_two) log_two_bounds.2
    have hdiv_rhs := div_le_div_of_nonneg_right hnum_le (Real.log_pos one_lt_two).le
    rw [hc1_r, hc3_r] at hdiv_rhs; linarith
  | some _, some _, none => rw [h1, h2, h3] at hc; simp at hc
  | some _, none, _ => rw [h1, h2] at hc; simp at hc
  | none, _, _ => rw [h1] at hc; simp at hc

private lemma kSecondDerivAllOk :
    checkPartition (fun ul uh ↦ kSecondDerivCheck ul uh 3)
      [qf 617 1000, qf 5 8, qf 635 1000, qf 645 1000, qf 655 1000, qf 665 1000, qf 675 1000,
       qf 685 1000, qf 695 1000, qf 705 1000, qf 715 1000, qf 725 1000, qf 735 1000, qf 745 1000,
       qf 3 4] = true := by decide

private lemma kSecondDeriv_ge {u : ℝ} (hu0 : 617 / 1000 ≤ u) (hu1 : u ≤ 3 / 4) :
    (1 / 10 : ℝ) ≤
      ((1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 *
          (2 * Real.log (1 - u ^ 2) - 4 * Real.log u - 4 / (1 - u ^ 2)) -
        (1 - (c₀ : ℝ)) * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u))) / Real.log 2 -
        2 * (alpha₀ : ℝ) := by
  obtain ⟨_, _, hc, hulo, huhi⟩ := checkPartition_sound (x := u)
    [qf 635 1000, qf 645 1000, qf 655 1000, qf 665 1000, qf 675 1000, qf 685 1000,
      qf 695 1000, qf 705 1000, qf 715 1000, qf 725 1000, qf 735 1000, qf 745 1000, qf 3 4]
    (qf 617 1000) (qf 5 8) kSecondDerivAllOk (by norm_num [qf_toReal]; linarith)
    (fun last hl ↦ by
      simp only [List.getLast?_cons, List.getLast?_nil, Option.mem_def, Option.some.injEq] at hl
      subst hl; norm_num [qf_toReal]; linarith)
  exact kSecondDerivCheck_sound hc (by linarith) hulo huhi

private def kTaylorCheck : Bool :=
  let u0 : QVal := qf 13411 20000; let u0sq := qPow u0 2
  let c1 := qMul (qSub qOne qα) (qPow (qSub qOne qc₀) 2); let c3 := qSub qOne qc₀
  match qEntBounds u0sq 9, qEntBounds u0 9, qDerivBounds u0sq 9, qDerivBounds u0 9 with
  | some (h1lo, _), some (h0lo, h0hi), some (d1lo, d1hi), some (d0lo, d0hi) =>
    let kLo := qSub (qAdd (qMul c1 h1lo) (qMul qα (qMul u0 (qSub (qSub qTwo
      (qMul qTwo qc₀)) u0)))) (qMul c3 (qMul u0 h0hi))
    let linP := qSub (qMul qTwo (qSub qOne qc₀)) (qMul qTwo u0)
    let kpLo := qSub (qAdd (qMul (qMul qTwo (qMul c1 u0)) d1lo) (qMul qα linP))
      (qMul c3 (qAdd h0hi (qMul u0 d0hi)))
    let kpHi := qSub (qAdd (qMul (qMul qTwo (qMul c1 u0)) d1hi) (qMul qα linP))
      (qMul c3 (qAdd h0lo (qMul u0 d0lo)))
    qLe (qMul (qInt 5) (qPow (qMax (qNeg kpLo) kpHi) 2)) kLo
  | _, _, _, _ => false

private lemma kTaylorCheck_sound :
    let u0 : ℝ := 13411 / 20000
    let C1 : ℝ := (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2
    let C2 : ℝ := (alpha₀ : ℝ); let C3 : ℝ := 1 - (c₀ : ℝ)
    0 ≤ (C1 * binEntropy₂ (u0 ^ 2) + C2 * (u0 * (2 - 2 * (c₀ : ℝ) - u0)) -
        C3 * (u0 * binEntropy₂ u0)) -
      5 * (C1 * (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        C2 * (2 - 2 * (c₀ : ℝ) - 2 * u0) -
        C3 * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2))) ^ 2 := by
  intro u0 C1 C2 C3
  have hdec : kTaylorCheck = true := by decide
  dsimp [kTaylorCheck] at hdec
  set q0 : QVal := qf 13411 20000; set q0sq := qPow q0 2
  set c1 := qMul (qSub qOne qα) (qPow (qSub qOne qc₀) 2); set c3 := qSub qOne qc₀
  have hq0_r : q0.toReal = u0 := by norm_num [q0, u0, qf_toReal]
  have hq0sq_r : q0sq.toReal = u0 ^ 2 := by dsimp [q0sq]; rw [qPow_toReal, hq0_r]
  match he1 : qEntBounds q0sq 9, he0 : qEntBounds q0 9,
      hd1 : qDerivBounds q0sq 9, hd0 : qDerivBounds q0 9 with
  | some (h1lo, _), some (h0lo, h0hi), some (d1lo, d1hi), some (d0lo, d0hi) =>
    rw [he1, he0, hd1, hd0] at hdec
    have hh1lo_le := (qEntBounds_sound he1).2.1
    obtain ⟨_, hh0lo_le, hh0hi_ge⟩ := qEntBounds_sound he0
    obtain ⟨_, _, hd1lo_le, hd1hi_ge⟩ := qDerivBounds_sound hd1
    obtain ⟨_, _, hd0lo_le, hd0hi_ge⟩ := qDerivBounds_sound hd0
    rw [hq0sq_r] at hh1lo_le hd1lo_le hd1hi_ge
    rw [hq0_r] at hh0lo_le hh0hi_ge hd0lo_le hd0hi_ge
    set kLo := qSub (qAdd (qMul c1 h1lo) (qMul qα (qMul q0 (qSub (qSub qTwo
      (qMul qTwo qc₀)) q0)))) (qMul c3 (qMul q0 h0hi))
    set linP := qSub (qMul qTwo (qSub qOne qc₀)) (qMul qTwo q0)
    set kpLo := qSub (qAdd (qMul (qMul qTwo (qMul c1 q0)) d1lo) (qMul qα linP))
      (qMul c3 (qAdd h0hi (qMul q0 d0hi)))
    set kpHi := qSub (qAdd (qMul (qMul qTwo (qMul c1 q0)) d1hi) (qMul qα linP))
      (qMul c3 (qAdd h0lo (qMul q0 d0lo)))
    have hqr := qLe_sound hdec
    rw [qMul_toReal, qPow_toReal, qMax_toReal, qNeg_toReal, qInt_toReal, Int.cast_ofNat] at hqr
    have hc1_nn : 0 ≤ C1 := by dsimp [C1]; rw [alpha₀_eq, c₀_eq]; norm_num
    have hc3_nn : 0 ≤ C3 := by dsimp [C3]; rw [c₀_eq]; norm_num
    have hu0_nn : 0 ≤ u0 := by dsimp [u0]; norm_num
    have h2c1u0 : 0 ≤ 2 * C1 * u0 := by positivity
    have hkLo_r : kLo.toReal = C1 * h1lo.toReal + C2 * (u0 * (2 - 2 * (c₀ : ℝ) - u0)) -
        C3 * (u0 * h0hi.toReal) := by
      dsimp [kLo, c1, c3, C1, C2, C3]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        qα_real, qc₀_real, hq0_r]
    have hkpLo_r : kpLo.toReal = 2 * C1 * u0 * d1lo.toReal +
        C2 * (2 - 2 * (c₀ : ℝ) - 2 * u0) - C3 * (h0hi.toReal + u0 * d0hi.toReal) := by
      dsimp [kpLo, linP, c1, c3, C1, C2, C3]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        qα_real, qc₀_real, hq0_r]; ring
    have hkpHi_r : kpHi.toReal = 2 * C1 * u0 * d1hi.toReal +
        C2 * (2 - 2 * (c₀ : ℝ) - 2 * u0) - C3 * (h0lo.toReal + u0 * d0lo.toReal) := by
      dsimp [kpHi, linP, c1, c3, C1, C2, C3]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real,
        qα_real, qc₀_real, hq0_r]; ring
    set k0 := C1 * binEntropy₂ (u0 ^ 2) + C2 * (u0 * (2 - 2 * (c₀ : ℝ) - u0)) -
      C3 * (u0 * binEntropy₂ u0)
    set kp0 := 2 * C1 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2) +
      C2 * (2 - 2 * (c₀ : ℝ) - 2 * u0) -
      C3 * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2))
    have hkLo_le : kLo.toReal ≤ k0 := by
      have h1a := mul_le_mul_of_nonneg_left hh1lo_le hc1_nn
      have h1b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh0hi_ge hu0_nn) hc3_nn
      rw [hkLo_r]; dsimp [k0]; linarith
    have hkpLo_le : kpLo.toReal ≤ kp0 := by
      have h2a := mul_le_mul_of_nonneg_left hd1lo_le h2c1u0
      have h2b := mul_le_mul_of_nonneg_left
        (add_le_add hh0hi_ge (mul_le_mul_of_nonneg_left hd0hi_ge hu0_nn)) hc3_nn
      rw [hkpLo_r]; dsimp [kp0]; linarith
    have hkpHi_ge : kp0 ≤ kpHi.toReal := by
      have h3a := mul_le_mul_of_nonneg_left hd1hi_ge h2c1u0
      have h3b := mul_le_mul_of_nonneg_left
        (add_le_add hh0lo_le (mul_le_mul_of_nonneg_left hd0lo_le hu0_nn)) hc3_nn
      rw [hkpHi_r]; dsimp [kp0]; linarith
    have hkp_abs : |kp0| ≤ max (-kpLo.toReal) kpHi.toReal :=
      abs_le.2 ⟨by linarith [le_max_left (-kpLo.toReal) kpHi.toReal],
        by linarith [le_max_right (-kpLo.toReal) kpHi.toReal]⟩
    have hkp_sq : kp0 ^ 2 ≤ (max (-kpLo.toReal) kpHi.toReal) ^ 2 := by
      have hm2 := mul_self_le_mul_self (abs_nonneg kp0) hkp_abs
      rwa [← sq, sq_abs kp0, ← sq] at hm2
    have hkp0_eq : C1 * (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        C2 * (2 - 2 * (c₀ : ℝ) - 2 * u0) - C3 * (binEntropy₂ u0 +
        u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2)) = kp0 := by dsimp [kp0]; ring
    change 0 ≤ k0 - 5 * _ ^ 2; rw [hkp0_eq]; linarith [hqr, hkp_sq, hkLo_le]
  | some _, some _, some _, none => rw [he1, he0, hd1, hd0] at hdec; simp at hdec
  | some _, some _, none, _ => rw [he1, he0, hd1] at hdec; simp at hdec
  | some _, none, _, _ => rw [he1, he0] at hdec; simp at hdec
  | none, _, _, _ => rw [he1] at hdec; simp at hdec

private lemma k_quarter_c0_nonneg {b : ℝ} (hb4 : 1 / 4 ≤ b) (hbc : b ≤ (c₀ : ℝ)) :
    0 ≤ (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - (c₀ : ℝ)) * (1 - b) * binEntropy₂ b := by
  rw [min_eq_right (by linarith), show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv,
    mul_one]
  set u := 1 - b
  have hu0 : 617 / 1000 ≤ u := by
    have : (c₀ : ℝ) ≤ 383 / 1000 := by rw [c₀_eq]; norm_num
    dsimp [u]; linarith
  have hu1 : u ≤ 3 / 4 := by dsimp [u]; linarith
  rw [show 2 * b - b ^ 2 = 1 - u ^ 2 by dsimp [u]; ring, binEntropy₂_one_sub,
    show (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) =
      (alpha₀ : ℝ) * (u * (2 - 2 * (c₀ : ℝ) - u)) by dsimp [u]; ring,
    show binEntropy₂ b = binEntropy₂ u by
      rw [show b = 1 - u by dsimp [u]; ring, binEntropy₂_one_sub],
    mul_assoc (1 - (c₀ : ℝ)) u (binEntropy₂ u)]
  set C1 : ℝ := (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2
  set C2 : ℝ := (alpha₀ : ℝ); set C3 : ℝ := 1 - (c₀ : ℝ)
  let k : ℝ → ℝ := fun t ↦ C1 * binEntropy₂ (t ^ 2) + C2 * (t * (2 - 2 * (c₀ : ℝ) - t)) -
    C3 * (t * binEntropy₂ t)
  let kp : ℝ → ℝ := fun t ↦
    C1 * (2 * t * ((Real.log (1 - t ^ 2) - Real.log (t ^ 2)) / Real.log 2)) +
      C2 * (2 - 2 * (c₀ : ℝ) - 2 * t) -
      C3 * (binEntropy₂ t + t * ((Real.log (1 - t) - Real.log t) / Real.log 2))
  let kpp : ℝ → ℝ := fun t ↦
    (C1 * (2 * Real.log (1 - t ^ 2) - 4 * Real.log t - 4 / (1 - t ^ 2)) -
      C3 * (2 * Real.log (1 - t) - 2 * Real.log t - 1 / (1 - t))) / Real.log 2 - 2 * C2
  have hk_deriv : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt k (kp t) t := fun t ht ↦ by
    have ht1 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
    have ht2 : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2]
    have hb1 : HasDerivAt (fun s : ℝ ↦ binEntropy₂ (s ^ 2))
        (((Real.log (1 - t ^ 2) - Real.log (t ^ 2)) / Real.log 2) * (2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) t (hasDerivAt_binEntropy₂ ht1 ht2) hsq
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (2 - 2 * (c₀ : ℝ) - s)) (2 - 2 * (c₀ : ℝ) - 2 * t) t :=
      ((hasDerivAt_id t).mul ((hasDerivAt_const t (2 - 2 * (c₀ : ℝ))).sub
        (hasDerivAt_id t))).congr_deriv (by simp; ring)
    have hb2 : HasDerivAt (fun s : ℝ ↦ s * binEntropy₂ s)
        (binEntropy₂ t + t * ((Real.log (1 - t) - Real.log t) / Real.log 2)) t :=
      ((hasDerivAt_id t).mul
        (hasDerivAt_binEntropy₂ (by linarith [ht.1]) (by linarith [ht.2]))).congr_deriv
        (by simp)
    exact (((hb1.const_mul C1).add (h2.const_mul C2)).sub (hb2.const_mul C3)).congr_deriv
      (by dsimp [kp]; ring)
  have hkp_deriv : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt kp (kpp t) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s ^ 2)) (-2 * t / (1 - t ^ 2)) t :=
      ((hsq.const_sub 1).congr_deriv (by ring)).log h1t2_pos.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2)) (2 * t / t ^ 2) t :=
      hsq.log (sq_pos_of_pos ht_pos).ne'
    have h3 : HasDerivAt (fun s : ℝ ↦
        2 * s * ((Real.log (1 - s ^ 2) - Real.log (s ^ 2)) / Real.log 2))
        ((2 * Real.log (1 - t ^ 2) - 4 * Real.log t - 4 / (1 - t ^ 2)) / Real.log 2) t := by
      refine (((hasDerivAt_id t).const_mul 2).mul
        ((h1.sub h2).div_const (Real.log 2))).congr_deriv ?_
      change 2 * 1 * ((Real.log (1 - t ^ 2) - Real.log (t ^ 2)) / Real.log 2) +
          2 * t * ((-2 * t / (1 - t ^ 2) - 2 * t / t ^ 2) / Real.log 2) =
        (2 * Real.log (1 - t ^ 2) - 4 * Real.log t - 4 / (1 - t ^ 2)) / Real.log 2
      rw [Real.log_pow t 2]; field_simp [ht_pos.ne', h1t2_pos.ne', hlog2_ne]; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ 2 - 2 * (c₀ : ℝ) - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub (2 - 2 * (c₀ : ℝ))
    have h5 := ((hasDerivAt_id t).const_sub 1).log h1t_pos.ne'
    have h6 : HasDerivAt (fun s : ℝ ↦ Real.log s) (1 / t) t := by
      simpa [one_div] using (hasDerivAt_id t).log ht_pos.ne'
    have h7 : HasDerivAt (fun s : ℝ ↦
        binEntropy₂ s + s * ((Real.log (1 - s) - Real.log s) / Real.log 2))
        ((2 * Real.log (1 - t) - 2 * Real.log t - 1 / (1 - t)) / Real.log 2) t := by
      refine ((hasDerivAt_binEntropy₂ ht_pos.ne' (by linarith [ht.2])).add
        ((hasDerivAt_id t).mul ((h5.sub h6).div_const (Real.log 2)))).congr_deriv ?_
      change (Real.log (1 - t) - Real.log t) / Real.log 2 +
          (1 * ((Real.log (1 - t) - Real.log t) / Real.log 2) +
            t * ((-1 / (1 - t) - 1 / t) / Real.log 2)) =
        (2 * Real.log (1 - t) - 2 * Real.log t - 1 / (1 - t)) / Real.log 2
      field_simp [ht_pos.ne', h1t_pos.ne', hlog2_ne]; ring
    exact (((h3.const_mul C1).add (h4.const_mul C2)).sub (h7.const_mul C3)).congr_deriv
      (by dsimp [kpp]; ring)
  set u0 : ℝ := 13411 / 20000
  have hu0_mem : u0 ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4) := by dsimp [u0]; norm_num
  let psi : ℝ → ℝ := fun t ↦ k t - k u0 - kp u0 * (t - u0) - (1 / 20 : ℝ) * (t - u0) ^ 2
  let psi' : ℝ → ℝ := fun t ↦ kp t - kp u0 - (1 / 10 : ℝ) * (t - u0)
  have hpsi_deriv :
      ∀ t ∈ Set.Ioo (617 / 1000 : ℝ) (3 / 4), HasDerivAt psi (psi' t) t := fun t ht ↦ by
    have h1 := hk_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : HasDerivAt (fun s : ℝ ↦ kp u0 * (s - u0)) (kp u0) t := by
      simpa using ((hasDerivAt_id t).sub_const u0).const_mul (kp u0)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 20 : ℝ) * (s - u0) ^ 2)
        ((1 / 10 : ℝ) * (t - u0)) t :=
      ((((hasDerivAt_id t).sub_const u0).pow 2).const_mul (1 / 20 : ℝ)).congr_deriv
        (by simp; ring)
    exact ((h1.sub_const (k u0)).sub h2).sub h3
  have hpsi'_deriv : ∀ t ∈ Set.Ioo (617 / 1000 : ℝ) (3 / 4), HasDerivAt psi' (kpp t - 1 / 10) t :=
      fun t ht ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (s - u0)) (1 / 10 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const u0).const_mul (1 / 10 : ℝ)
    exact ((hkp_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub_const (kp u0)).sub h2
  have hkp_cont : ContinuousOn kp (Set.Icc (617 / 1000 : ℝ) (3 / 4)) := fun t ht ↦
    (hkp_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hpsi_cont : ContinuousOn psi (Set.Icc (617 / 1000 : ℝ) (3 / 4)) := by
    have hk_cont : ContinuousOn k (Set.Icc (617 / 1000 : ℝ) (3 / 4)) := fun t ht ↦
      (hk_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    exact ((hk_cont.sub continuousOn_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have hpsi'_mono : MonotoneOn psi' (Set.Icc (617 / 1000 : ℝ) (3 / 4)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((hkp_cont.sub continuousOn_const).sub
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hpsi'_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; have hge := kSecondDeriv_ge ht.1.le ht.2.le
        dsimp [kpp, C1, C2, C3]; linarith)
  have hpsi_nn : 0 ≤ psi u := by
    have hpsi_u0 : psi u0 = 0 := by dsimp [psi]; ring
    have hpsi'_u0 : psi' u0 = 0 := by dsimp [psi']; ring
    rcases le_total u u0 with hle | hge
    · have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (617 / 1000 : ℝ) u0)
        (hpsi_cont.mono (Set.Icc_subset_Icc_right hu0_mem.2))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hpsi_deriv t ⟨ht.1, ht.2.trans_le hu0_mem.2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          linarith [hpsi'_mono ⟨ht.1.le, ht.2.le.trans hu0_mem.2⟩ hu0_mem ht.2.le, hpsi'_u0])
      linarith [hanti ⟨hu0, hle⟩ ⟨hu0_mem.1, le_rfl⟩ hle, hpsi_u0]
    · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 (3 / 4 : ℝ))
        (hpsi_cont.mono (Set.Icc_subset_Icc_left hu0_mem.1))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hpsi_deriv t ⟨hu0_mem.1.trans_lt ht.1, ht.2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          linarith [hpsi'_mono hu0_mem ⟨hu0_mem.1.trans ht.1.le, ht.2.le⟩ ht.1.le, hpsi'_u0])
      linarith [hmono ⟨le_rfl, hu0_mem.2⟩ ⟨hge, hu1⟩ hge, hpsi_u0]
  have hk_lb : k u0 - 5 * (kp u0) ^ 2 ≤ k u := by
    have hsq : 0 ≤ (1 / 20 : ℝ) * (u - u0 + 10 * kp u0) ^ 2 := by positivity
    dsimp [psi] at hpsi_nn; linarith
  exact (kTaylorCheck_sound : 0 ≤ k u0 - 5 * (kp u0) ^ 2).trans hk_lb

/-- **Family 1** (`p₁ = 0 ∨ p₂ = 0`, two-point boundary family): `threePointSawinGap` at
`(α₀, c₀)` is nonnegative on all feasible `(b, a)` with `a + (1 - a) * b ≤ c₀`. -/
theorem family1_nonneg :
    ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ (c₀ : ℝ) →
      0 ≤ (1 - (alpha₀ : ℝ)) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        (alpha₀ : ℝ) * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b := by
  intro b a hb0 hb2 ha0 ha2 hexp
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp [binEntropy₂_zero]
  rcases le_or_gt (c₀ : ℝ) b with hcb | hbc
  · have ha_zero : a = 0 := by nlinarith [mul_nonneg ha0 (by linarith : 0 ≤ 1 - b)]
    subst ha_zero; have hbc_eq : b = (c₀ : ℝ) := by linarith
    subst hbc_eq
    have hk := k_quarter_c0_nonneg (by rw [c₀_eq]; norm_num) le_rfl
    have h1mc_pos : 0 < 1 - (c₀ : ℝ) := sub_pos.2 (c₀_lt_half.trans (by norm_num))
    simpa using nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - (c₀ : ℝ)) ^ 2 *
      ((1 - (alpha₀ : ℝ)) * binEntropy₂ (2 * (c₀ : ℝ) - (c₀ : ℝ) ^ 2) +
        (alpha₀ : ℝ) * binEntropy₂ (min (2 * (c₀ : ℝ)) (1 / 2)) - binEntropy₂ (c₀ : ℝ)))
      (sq_pos_of_pos h1mc_pos)
  have h1b_pos : 0 < 1 - b := by linarith [hbc.trans c₀_lt_half]
  set aMax : ℝ := ((c₀ : ℝ) - b) / (1 - b)
  have ha_le : a ≤ aMax := by dsimp [aMax]; rw [le_div_iff₀ h1b_pos]; linarith
  have h1m_aMax : 1 - aMax = (1 - (c₀ : ℝ)) / (1 - b) := by
    dsimp [aMax]; field_simp [h1b_pos.ne']; ring
  have h1m_2aMax : 1 - 2 * aMax = (1 - 2 * (c₀ : ℝ) + b) / (1 - b) := by
    dsimp [aMax]; field_simp [h1b_pos.ne']; ring
  set d := aMax - a
  have hdiff_id :
      ((1 - (alpha₀ : ℝ)) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
          (alpha₀ : ℝ) * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
          (1 - a) * binEntropy₂ b) -
        ((1 - (alpha₀ : ℝ)) * (1 - aMax) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
          (alpha₀ : ℝ) * (1 - 2 * aMax) * binEntropy₂ (min (2 * b) (1 / 2)) -
          (1 - aMax) * binEntropy₂ b) =
      (1 - (alpha₀ : ℝ)) * d ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        d * (2 * (1 - (alpha₀ : ℝ)) * (1 - aMax) * binEntropy₂ (2 * b - b ^ 2) +
          2 * (alpha₀ : ℝ) * binEntropy₂ (min (2 * b) (1 / 2)) - binEntropy₂ b) := by
    rw [show 1 - a = (1 - aMax) + d by dsimp [d]; ring,
      show 1 - 2 * a = (1 - 2 * aMax) + 2 * d by dsimp [d]; ring]; ring
  have h1m_aMax_ge : 1 - (c₀ : ℝ) ≤ 1 - aMax := by
    rw [h1m_aMax, le_div_iff₀ h1b_pos]
    nlinarith [hb_pos, sub_nonneg.2 (c₀_lt_half.le.trans (by norm_num) : (c₀ : ℝ) ≤ 1)]
  have hbin1_nn := binEntropy₂_nonneg (by nlinarith : 0 ≤ 2 * b - b ^ 2) (by nlinarith)
  have hderiv_ge : 0 ≤ 2 * (1 - (alpha₀ : ℝ)) * (1 - aMax) * binEntropy₂ (2 * b - b ^ 2) +
      2 * (alpha₀ : ℝ) * binEntropy₂ (min (2 * b) (1 / 2)) - binEntropy₂ b := by
    have hfd := f1Deriv_bound hb_pos hbc.le
    have h1mα : 0 ≤ 1 - (alpha₀ : ℝ) := sub_nonneg.2 alpha₀_lt_one.le
    nlinarith [mul_le_mul_of_nonneg_right h1m_aMax_ge hbin1_nn]
  have hsq_nn : 0 ≤ (1 - (alpha₀ : ℝ)) * d ^ 2 * binEntropy₂ (2 * b - b ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 alpha₀_lt_one.le) (sq_nonneg d)) hbin1_nn
  have hmax_nn : 0 ≤ (1 - (alpha₀ : ℝ)) * (1 - aMax) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      (alpha₀ : ℝ) * (1 - 2 * aMax) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - aMax) * binEntropy₂ b := by
    suffices hnum_nn : 0 ≤ (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - (c₀ : ℝ)) * (1 - b) * binEntropy₂ b by
      have hsc : (1 - b) ^ 2 * ((1 - (alpha₀ : ℝ)) * (1 - aMax) ^ 2 *
            binEntropy₂ (2 * b - b ^ 2) + (alpha₀ : ℝ) * (1 - 2 * aMax) *
            binEntropy₂ (min (2 * b) (1 / 2)) - (1 - aMax) * binEntropy₂ b) =
          (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
            (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
            (1 - (c₀ : ℝ)) * (1 - b) * binEntropy₂ b := by
        rw [h1m_aMax, h1m_2aMax]; field_simp [h1b_pos.ne']
      rw [← hsc] at hnum_nn; exact nonneg_of_mul_nonneg_right hnum_nn (sq_pos_of_pos h1b_pos)
    rcases le_or_gt b (1 / 100) with hb_small | hb_ge1
    · have h1 := binEntropy₂_self_indep_ge_172_100 hb_pos.le hb_small
      have h2_nn : 0 ≤ (alpha₀ : ℝ) * (1 - b) * (1 - 2 * (c₀ : ℝ) + b) *
          binEntropy₂ (min (2 * b) (1 / 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg alpha₀_pos.le h1b_pos.le) (by linarith [c₀_lt_half]))
          (binEntropy₂_nonneg (le_min (by linarith) (by norm_num))
            ((min_le_right _ _).trans (by norm_num)))
      have hcoef : (1 - (c₀ : ℝ)) * (1 - b) ≤
          (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * (172 / 100) := by
        have hcmp : 1 - (c₀ : ℝ) ≤ (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2 * (172 / 100) := by
          rw [alpha₀_eq, c₀_eq]; norm_num
        nlinarith [show 0 ≤ 1 - (c₀ : ℝ) by rw [c₀_eq]; norm_num]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by rw [alpha₀_eq, c₀_eq]; norm_num :
          0 ≤ (1 - (alpha₀ : ℝ)) * (1 - (c₀ : ℝ)) ^ 2),
        mul_le_mul_of_nonneg_right hcoef (binEntropy₂_nonneg hb_pos.le (hb2.trans (by norm_num)))]
    rcases le_or_gt b (1 / 4) with hb4 | hb4
    · exact f1_quarter_nonneg hb_ge1.le hb4
    · exact k_quarter_c0_nonneg hb4.le hbc.le
  linarith [add_nonneg hsq_nn (mul_nonneg (sub_nonneg.2 ha_le) hderiv_ge)]

end Family1Verification

section Family1RangeVerification

private def qαLoOpt : QVal := qf 356068 10000000
private def qαHiOpt : QVal := qf 356072 10000000
private def qcLoOpt : QVal := qf 3823455 10000000
private def qcHiOpt : QVal := qf 38234554 100000000

private lemma qαLoOpt_real : qαLoOpt.toReal = 356068 / 10000000 := by
  norm_num [qαLoOpt, qf_toReal]

private lemma qαHiOpt_real : qαHiOpt.toReal = 356072 / 10000000 := by
  norm_num [qαHiOpt, qf_toReal]

private lemma qcLoOpt_real : qcLoOpt.toReal = 3823455 / 10000000 := by
  norm_num [qcLoOpt, qf_toReal]

private lemma qcHiOpt_real : qcHiOpt.toReal = 38234554 / 100000000 := by
  norm_num [qcHiOpt, qf_toReal]

private lemma f1Deriv_bound_of_range {α c b : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (hb0 : 0 < b) (hbc : b ≤ c) :
    binEntropy₂ b ≤ 2 * (1 - α) * (1 - c) * binEntropy₂ (2 * b - b ^ 2) +
      2 * α * binEntropy₂ (min (2 * b) (1 / 2)) := by
  rcases le_or_gt b (38 / 100) with hb38 | hb38
  · have hle_u : b ≤ 2 * b - b ^ 2 := by nlinarith [hbc, hc.2]
    have hbin_le : binEntropy₂ b ≤ binEntropy₂ (2 * b - b ^ 2) := by
      rcases le_or_gt (2 * b - b ^ 2) (1 / 2) with hu2 | hu2
      · exact binEntropy₂_monoOn ⟨hb0.le, by linarith⟩ ⟨by nlinarith, by linarith⟩ hle_u
      · rw [← binEntropy₂_one_sub b]
        exact binEntropy₂_antiOn ⟨by linarith, by nlinarith⟩ ⟨by linarith, by linarith⟩
          (by nlinarith)
    have h2_nn : 0 ≤ 2 * α * binEntropy₂ (min (2 * b) (1 / 2)) :=
      mul_nonneg (by linarith [hα.1]) (binEntropy₂_nonneg
        (le_min (by linarith) (by norm_num)) ((min_le_right _ _).trans (by norm_num)))
    have hcof : 1 ≤ 2 * (1 - α) * (1 - c) := by nlinarith [hα.2, hc.2]
    nlinarith [binEntropy₂_nonneg hb0.le (by linarith)]
  · have h2_val : binEntropy₂ (min (2 * b) (1 / 2)) = 1 := by
      rw [min_eq_right (by linarith), show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv]
    have hb39 : b ≤ 39 / 100 := by linarith [hc.2]
    have h1u_ge : 1 / 4 ≤ 1 - (2 * b - b ^ 2) := by nlinarith
    have hbin_ge : (4 / 5 : ℝ) ≤ binEntropy₂ (2 * b - b ^ 2) := by
      rw [← binEntropy₂_one_sub (2 * b - b ^ 2)]
      exact binEntropy₂_quarter_ge_four_fifths.trans (binEntropy₂_monoOn
        (by norm_num) ⟨by linarith, by nlinarith [show 1 - (2 * b - b ^ 2) = (1 - b) ^ 2 by ring]⟩
        h1u_ge)
    have h1_le : binEntropy₂ b ≤ 1 := binEntropy₂_le_one b
    rw [h2_val]
    have hcomb : 1 ≤ 2 * (1 - α) * (1 - c) * (4 / 5) + 2 * α := by
      nlinarith [hα.1, hα.2, hc.1, hc.2]
    have hcof_nn : 0 ≤ 2 * (1 - α) * (1 - c) := by nlinarith [hα.2, hc.2]
    nlinarith

private def f1BernEvalRange (lo hi y10 y11 y20 u0 u1 t : QVal) : QVal :=
  let t1 := qSub qOne t; let b := qAdd (qMul t1 lo) (qMul t hi)
  let c1Lo := qMul (qSub qOne qαHiOpt) (qPow (qSub qOne qcHiOpt) 2)
  let c3Hi := qSub qOne qcLoOpt
  qSub (qAdd (qMul c1Lo (qAdd (qMul t1 y10) (qMul t y11)))
      (qMul qαLoOpt (qMul (qSub qOne b) (qMul (qAdd (qSub qOne (qMul qTwo qcHiOpt)) b) y20))))
    (qMul c3Hi (qMul (qSub qOne b) (qAdd (qMul t1 u0) (qMul t u1))))

private def f1BernCheckRange (lo hi : QVal) (n : ℕ) : Bool :=
  let s1lo := qSub (qMul qTwo lo) (qPow lo 2); let s1hi := qSub (qMul qTwo hi) (qPow hi 2)
  match qEntLo s1lo n, qEntLo s1hi n, qEntLo (qMin (qMul qTwo lo) qHalf) n,
      qTanUpper lo hi n with
  | some y10, some y11, some y20, some (u0, u1) =>
    let ev := f1BernEvalRange lo hi y10 y11 y20 u0 u1
    let (b0, b1, b2) := biQuadRow (ev qZero) (ev qHalf) (ev qOne)
    qLe qZero lo && qLt lo hi && qLe hi qQuarter &&
      qLe qZero b0 && qLe qZero b1 && qLe qZero b2
  | _, _, _, _ => false

private lemma f1BernCheckRange_sound {lo hi : QVal} {n : ℕ}
    (hc : f1BernCheckRange lo hi n = true) {b α c : ℝ}
    (hblo : lo.toReal ≤ b) (hbhi : b ≤ hi.toReal)
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000)) :
    0 ≤ (1 - α) * (1 - c) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      α * (1 - b) * (1 - 2 * c + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - c) * (1 - b) * binEntropy₂ b := by
  dsimp [f1BernCheckRange] at hc
  match h1 : qEntLo (qSub (qMul qTwo lo) (qPow lo 2)) n,
      h2 : qEntLo (qSub (qMul qTwo hi) (qPow hi 2)) n,
      h3 : qEntLo (qMin (qMul qTwo lo) qHalf) n, h4 : qTanUpper lo hi n with
  | some y10, some y11, some y20, some (u0, u1) =>
    rw [h1, h2, h3, h4] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨h0loq, hltq⟩, hhi4q⟩, hb0q⟩, hb1q⟩, hb2q⟩
    have h0lo : 0 ≤ lo.toReal := by simpa [qZero_real] using qLe_sound h0loq
    have hlt : lo.toReal < hi.toReal := qLt_sound hltq
    have hhi4 : hi.toReal ≤ 1 / 4 := by simpa [qQuarter_real] using qLe_sound hhi4q
    obtain ⟨hy10_nn, hy10_le⟩ := qEntLo_sound h1
    obtain ⟨hy11_nn, hy11_le⟩ := qEntLo_sound h2
    obtain ⟨hy20_nn, hy20_le⟩ := qEntLo_sound h3
    simp only [qSub_toReal, qMul_toReal, qPow_toReal, qMin_toReal, qTwo_real, qHalf_real]
      at hy10_le hy11_le hy20_le
    set t := (b - lo.toReal) / (hi.toReal - lo.toReal)
    have hdiff_pos : 0 < hi.toReal - lo.toReal := sub_pos.2 hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hblo) hdiff_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hdiff_pos).2 (by linarith))
    have hb_eq : (1 - t) * lo.toReal + t * hi.toReal = b := by
      dsimp [t]; field_simp [hdiff_pos.ne']; ring
    let ev := f1BernEvalRange lo hi y10 y11 y20 u0 u1
    let P : ℝ → ℝ := fun tr ↦
      let br := (1 - tr) * lo.toReal + tr * hi.toReal
      (1 - qαHiOpt.toReal) * (1 - qcHiOpt.toReal) ^ 2 * ((1 - tr) * y10.toReal + tr * y11.toReal) +
        qαLoOpt.toReal * (1 - br) * (1 - 2 * qcHiOpt.toReal + br) * y20.toReal -
        (1 - qcLoOpt.toReal) * (1 - br) * ((1 - tr) * u0.toReal + tr * u1.toReal)
    have hev : ∀ tq : QVal, (ev tq).toReal = P tq.toReal := fun tq ↦ by
      dsimp [ev, f1BernEvalRange, P]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qPow_toReal, qOne_real, qTwo_real]
      ring
    have hb0r : 0 ≤ (ev qZero).toReal := by
      have hr := qLe_sound hb0q; rwa [qZero_real, (biQuadRow_real _ _ _).1] at hr
    have hb1r : 0 ≤ 2 * (ev qHalf).toReal - ((ev qZero).toReal + (ev qOne).toReal) / 2 := by
      have hr := qLe_sound hb1q; rw [qZero_real] at hr
      linarith [(biQuadRow_real (ev qZero) (ev qHalf) (ev qOne)).2.1]
    have hb2r : 0 ≤ (ev qOne).toReal := by
      have hr := qLe_sound hb2q; rwa [qZero_real, (biQuadRow_real _ _ _).2.2] at hr
    have hP_bern : P t = (1 - t) ^ 2 * (ev qZero).toReal +
        2 * t * (1 - t) * (2 * (ev qHalf).toReal - ((ev qZero).toReal + (ev qOne).toReal) / 2) +
        t ^ 2 * (ev qOne).toReal := by
      rw [hev qZero, hev qHalf, hev qOne, qZero_real, qHalf_real, qOne_real]; dsimp [P]; ring
    have hP_nn : 0 ≤ P t := by rw [hP_bern]; positivity
    have hsec : (1 - t) * y10.toReal + t * y11.toReal ≤ binEntropy₂ (2 * b - b ^ 2) :=
      (add_le_add (mul_le_mul_of_nonneg_left hy10_le ht1)
        (mul_le_mul_of_nonneg_left hy11_le ht0)).trans
        (secant_hSelfIndep_half h0lo (hhi4.trans (by norm_num)) hblo hbhi hlt)
    have hy2_mono : y20.toReal ≤ binEntropy₂ (min (2 * b) (1 / 2)) :=
      hy20_le.trans (binEntropy₂_monoOn
        (⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩)
        (⟨le_min (by linarith [h0lo.trans hblo]) (by norm_num),
          (min_le_right _ _).trans (by norm_num)⟩) (min_le_min (by linarith) le_rfl))
    have htang : binEntropy₂ b ≤ (1 - t) * u0.toReal + t * u1.toReal := by
      simpa [hb_eq] using qTanUpper_sound h4 h0lo hlt (hhi4.trans (by norm_num)) ht0 (by linarith)
    have h1mb : 0 ≤ 1 - b := by linarith [hbhi.trans hhi4]
    have h1mc_lo : 0 ≤ 1 - qcHiOpt.toReal := by rw [qcHiOpt_real]; norm_num
    have h1mc : 0 ≤ 1 - c := by linarith [hc_mem.2]
    have h1mα : 0 ≤ 1 - α := by linarith [hα.2]
    have h1mα_hi : 0 ≤ 1 - qαHiOpt.toReal := by rw [qαHiOpt_real]; norm_num
    have hc1_le : (1 - qαHiOpt.toReal) * (1 - qcHiOpt.toReal) ^ 2 ≤ (1 - α) * (1 - c) ^ 2 := by
      rw [qαHiOpt_real, qcHiOpt_real]
      have h2 : (1 - (38234554 / 100000000 : ℝ)) ^ 2 ≤ (1 - c) ^ 2 := by
        nlinarith only [hc_mem.2]
      have h3 : 1 - (356072 / 10000000 : ℝ) ≤ 1 - α := by linarith only [hα.2]
      exact mul_le_mul h3 h2 (by positivity) (by linarith only [hα.2])
    have hα_lo : qαLoOpt.toReal ≤ α := by rw [qαLoOpt_real]; exact hα.1
    have hdep_le : 0 ≤ (1 - b) * (1 - 2 * qcHiOpt.toReal + b) := by
      rw [qcHiOpt_real]; exact mul_nonneg h1mb (by linarith only [h0lo, hblo])
    have h2_le : qαLoOpt.toReal * (1 - b) * (1 - 2 * qcHiOpt.toReal + b) ≤
        α * (1 - b) * (1 - 2 * c + b) := by
      have hmid : (1 - b) * (1 - 2 * qcHiOpt.toReal + b) ≤ (1 - b) * (1 - 2 * c + b) :=
        mul_le_mul_of_nonneg_left (by rw [qcHiOpt_real]; linarith only [hc_mem.2]) h1mb
      simpa only [mul_assoc] using mul_le_mul hα_lo hmid hdep_le (by linarith only [hα.1])
    have hc3_le : 1 - c ≤ 1 - qcLoOpt.toReal := by rw [qcLoOpt_real]; linarith [hc_mem.1]
    have hy_sec_nn : 0 ≤ (1 - t) * y10.toReal + t * y11.toReal :=
      add_nonneg (mul_nonneg ht1 hy10_nn) (mul_nonneg ht0 hy11_nn)
    have hbin_b_nn : 0 ≤ binEntropy₂ b :=
      binEntropy₂_nonneg (h0lo.trans hblo) (hbhi.trans (hhi4.trans (by norm_num)))
    dsimp [P] at hP_nn; rw [hb_eq] at hP_nn
    have t1a := mul_le_mul_of_nonneg_right hc1_le hy_sec_nn
    have t1b := mul_le_mul_of_nonneg_left hsec (mul_nonneg h1mα (sq_nonneg (1 - c)))
    have t2a := mul_le_mul_of_nonneg_right h2_le hy20_nn
    have h1m2cb : 0 ≤ 1 - 2 * c + b := by linarith only [hc_mem.2, h0lo, hblo]
    have h2_nn : 0 ≤ α * (1 - b) * (1 - 2 * c + b) :=
      mul_nonneg (mul_nonneg (by linarith only [hα.1]) h1mb) h1m2cb
    have t2b := mul_le_mul_of_nonneg_left hy2_mono h2_nn
    have t3a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc3_le h1mb) hbin_b_nn
    have h1mcLo : 0 ≤ 1 - qcLoOpt.toReal := by rw [qcLoOpt_real]; norm_num
    have t3b := mul_le_mul_of_nonneg_left htang (mul_nonneg h1mcLo h1mb)
    linarith only [hP_nn, t1a, t1b, t2a, t2b, t3a, t3b]
  | some _, some _, some _, none => rw [h1, h2, h3, h4] at hc; simp at hc
  | some _, some _, none, _ => rw [h1, h2, h3] at hc; simp at hc
  | some _, none, _, _ => rw [h1, h2] at hc; simp at hc
  | none, _, _, _ => rw [h1] at hc; simp at hc

private lemma f1AllBernRange_check_ok :
    checkPartition (fun lo hi ↦ f1BernCheckRange lo hi 4)
      [qCent, qf 1 50, qf 1 40, qf 1 25, qf 1 20, qf 3 50, qf 2 25, qf 1 10, qf 3 25, qf 1 8,
       qf 7 50, qf 3 20, qf 4 25, qf 7 40, qf 9 50, qf 1 5, qf 21 100, qf 9 40, qf 6 25, qQuarter]
      = true := by decide

private lemma f1_quarter_range_nonneg {b α c : ℝ}
    (hb0 : 1 / 100 ≤ b) (hb4 : b ≤ 1 / 4)
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000)) :
    0 ≤ (1 - α) * (1 - c) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      α * (1 - b) * (1 - 2 * c + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - c) * (1 - b) * binEntropy₂ b := by
  obtain ⟨_, _, hc, hblo, hbhi⟩ := checkPartition_sound (x := b)
    [qf 1 40, qf 1 25, qf 1 20, qf 3 50, qf 2 25, qf 1 10, qf 3 25, qf 1 8, qf 7 50, qf 3 20,
      qf 4 25, qf 7 40, qf 9 50, qf 1 5, qf 21 100, qf 9 40, qf 6 25, qQuarter] qCent (qf 1 50)
    f1AllBernRange_check_ok (by simpa [qCent_real] using hb0) (fun last hl ↦ by
      simp only [List.getLast?_cons, List.getLast?_nil, Option.mem_def, Option.some.injEq] at hl
      subst hl; simpa [qQuarter_real] using hb4)
  exact f1BernCheckRange_sound hc hblo hbhi hα hc_mem

private def kSecondDerivCheckRange (ul uh : QVal) (n : ℕ) : Bool :=
  let c1Lo := qMul (qSub qOne qαHiOpt) (qPow (qSub qOne qcHiOpt) 2)
  let c1Hi := qMul (qSub qOne qαLoOpt) (qPow (qSub qOne qcLoOpt) 2)
  let c3Lo := qSub qOne qcHiOpt; let c3Hi := qSub qOne qcLoOpt
  let oneMinusU2hi := qSub qOne (qPow uh 2); let oneMinusUlo := qSub qOne ul
  match qLogBounds oneMinusU2hi n, qLogBounds uh n, qLogBounds oneMinusUlo n with
  | some (l1u2, _), some (_, uh_u), some (_, ul_u) =>
    let num := qAdd (qMul (qMul qTwo c1Hi) l1u2)
      (qAdd (qMul (qSub (qMul (qInt 4) c1Lo) (qMul qTwo c3Hi)) (qNeg uh_u))
        (qAdd (qMul (qMul qTwo c3Lo) (qNeg ul_u))
          (qAdd (qNeg (qDiv (qMul (qInt 4) c1Hi) oneMinusU2hi)) (qDiv c3Lo oneMinusUlo))))
    qLe ul uh && qLt uh qOne && qLe l1u2 qZero && qLe uh_u qZero && qLe ul_u qZero &&
      qLe qZero (qSub (qMul (qInt 4) c1Lo) (qMul qTwo c3Hi)) &&
      qLe (qf 1 10) (qSub (qDiv num qLog2Hi) (qMul qTwo qαHiOpt))
  | _, _, _ => false

private lemma kSecondDerivCheckRange_sound {ul uh : QVal} {n : ℕ}
    (hc : kSecondDerivCheckRange ul uh n = true) {u α c : ℝ}
    (hu_pos : 0 < u) (hulo : ul.toReal ≤ u) (huhi : u ≤ uh.toReal)
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000)) :
    (1 / 10 : ℝ) ≤
      ((1 - α) * (1 - c) ^ 2 *
          (2 * Real.log (1 - u ^ 2) - 4 * Real.log u - 4 / (1 - u ^ 2)) -
        (1 - c) * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u))) / Real.log 2 -
        2 * α := by
  dsimp [kSecondDerivCheckRange] at hc
  match h1 : qLogBounds (qSub qOne (qPow uh 2)) n, h2 : qLogBounds uh n,
      h3 : qLogBounds (qSub qOne ul) n with
  | some (l1u2, _), some (_, uh_u), some (_, ul_u) =>
    rw [h1, h2, h3] at hc; simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨_, hltq⟩, hl1u2_neg⟩, huh_neg⟩, hul_neg⟩, hc1c3_nn⟩, hchk⟩
    have huh_lt1 : uh.toReal < 1 := by simpa [qOne_real] using qLt_sound hltq
    obtain ⟨_, ho2_pos, hl1u2_le, _⟩ := qLogBounds_sound h1
    obtain ⟨_, _, _, huh_ge⟩ := qLogBounds_sound h2
    obtain ⟨_, ho1_pos, _, hul_ge⟩ := qLogBounds_sound h3
    rw [qSub_toReal, qPow_toReal, qOne_real] at ho2_pos hl1u2_le
    rw [qSub_toReal, qOne_real] at ho1_pos hul_ge
    have hu_lt1 : u < 1 := huhi.trans_lt huh_lt1
    have hlog1u2 : l1u2.toReal ≤ Real.log (1 - u ^ 2) :=
      hl1u2_le.trans (Real.log_le_log ho2_pos (by nlinarith [hu_pos]))
    have hlog_u : -uh_u.toReal ≤ -Real.log u := by linarith [Real.log_le_log hu_pos huhi]
    have hlog_1u : -ul_u.toReal ≤ -Real.log (1 - u) := by
      linarith [Real.log_le_log (sub_pos.2 hu_lt1) (by linarith : 1 - u ≤ 1 - ul.toReal)]
    set c1Lo := qMul (qSub qOne qαHiOpt) (qPow (qSub qOne qcHiOpt) 2)
    set c1Hi := qMul (qSub qOne qαLoOpt) (qPow (qSub qOne qcLoOpt) 2)
    set c3Lo := qSub qOne qcHiOpt; set c3Hi := qSub qOne qcLoOpt
    set C1 := (1 - α) * (1 - c) ^ 2; set C3 := 1 - c
    have hc1_bnd : c1Lo.toReal ≤ C1 ∧ C1 ≤ c1Hi.toReal := by
      simp only [c1Lo, c1Hi, qMul_toReal, qSub_toReal, qPow_toReal, qOne_real, qαLoOpt_real,
        qαHiOpt_real, qcLoOpt_real, qcHiOpt_real]
      dsimp [C1]; constructor <;> nlinarith [hα.1, hα.2, hc_mem.1, hc_mem.2]
    have hc3_bnd : c3Lo.toReal ≤ C3 ∧ C3 ≤ c3Hi.toReal := by
      simp only [c3Lo, c3Hi, qSub_toReal, qOne_real, qcLoOpt_real, qcHiOpt_real]
      dsimp [C3]; constructor <;> linarith [hc_mem.1, hc_mem.2]
    have hc1Lo_nn : 0 ≤ c1Lo.toReal := by
      simp [c1Lo, qMul_toReal, qSub_toReal, qPow_toReal, qOne_real, qαHiOpt_real, qcHiOpt_real]
      norm_num
    have hc1Hi_nn : 0 ≤ 4 * c1Hi.toReal := by linarith [hc1_bnd.1, hc1_bnd.2]
    have hc3Lo_nn : 0 ≤ c3Lo.toReal := by
      simp [c3Lo, qSub_toReal, qOne_real, qcHiOpt_real]; norm_num
    have hl1u2_n : l1u2.toReal ≤ 0 := by simpa [qZero_real] using qLe_sound hl1u2_neg
    have huh_n : 0 ≤ -uh_u.toReal := by
      have := qLe_sound huh_neg; rw [qZero_real] at this; linarith
    have hul_n : 0 ≤ -ul_u.toReal := by
      have := qLe_sound hul_neg; rw [qZero_real] at this; linarith
    have h4c12c3_nn : 0 ≤ 4 * c1Lo.toReal - 2 * c3Hi.toReal := by
      have hr := qLe_sound hc1c3_nn
      simpa [qZero_real, qSub_toReal, qMul_toReal, qInt_toReal, qTwo_real] using hr
    have hinv_u2 : -(4 * c1Hi.toReal / (1 - uh.toReal ^ 2)) ≤ -(4 * C1 / (1 - u ^ 2)) := by
      have h1 : 4 * C1 / (1 - u ^ 2) ≤ 4 * c1Hi.toReal / (1 - u ^ 2) :=
        div_le_div_of_nonneg_right (by linarith [hc1_bnd.2]) (by nlinarith [hu_pos, hu_lt1])
      have h2 : 4 * c1Hi.toReal / (1 - u ^ 2) ≤ 4 * c1Hi.toReal / (1 - uh.toReal ^ 2) :=
        div_le_div_of_nonneg_left hc1Hi_nn ho2_pos (by nlinarith [hu_pos])
      linarith
    have hinv_1u : c3Lo.toReal / (1 - ul.toReal) ≤ C3 / (1 - u) := by
      have h1 : c3Lo.toReal / (1 - ul.toReal) ≤ c3Lo.toReal / (1 - u) :=
        div_le_div_of_nonneg_left hc3Lo_nn (sub_pos.2 hu_lt1) (by linarith)
      have h2 : c3Lo.toReal / (1 - u) ≤ C3 / (1 - u) :=
        div_le_div_of_nonneg_right hc3_bnd.1 (sub_pos.2 hu_lt1).le
      linarith
    set num := qAdd (qMul (qMul qTwo c1Hi) l1u2)
      (qAdd (qMul (qSub (qMul (qInt 4) c1Lo) (qMul qTwo c3Hi)) (qNeg uh_u))
        (qAdd (qMul (qMul qTwo c3Lo) (qNeg ul_u))
          (qAdd (qNeg (qDiv (qMul (qInt 4) c1Hi) (qSub qOne (qPow uh 2))))
            (qDiv c3Lo (qSub qOne ul)))))
    have hqr := qLe_sound hchk
    have hlog2_pos : 0 < qLog2Hi.toReal := (Real.log_pos one_lt_two).trans_le log_two_bounds.2
    rw [qSub_toReal, qDiv_toReal_of_pos hlog2_pos, qMul_toReal, qTwo_real, qαHiOpt_real,
      show (qf 1 10).toReal = 1 / 10 by norm_num [qf_toReal]] at hqr
    have hnum_r : num.toReal = 2 * c1Hi.toReal * l1u2.toReal +
        (4 * c1Lo.toReal - 2 * c3Hi.toReal) * (-uh_u.toReal) +
        2 * c3Lo.toReal * (-ul_u.toReal) - 4 * c1Hi.toReal / (1 - uh.toReal ^ 2) +
        c3Lo.toReal / (1 - ul.toReal) := by
      dsimp [num]
      rw [qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal, qNeg_toReal,
        qDiv_toReal_of_pos (by rw [qSub_toReal, qPow_toReal, qOne_real]; exact ho2_pos),
        qDiv_toReal_of_pos (by rw [qSub_toReal, qOne_real]; exact ho1_pos)]
      simp only [qMul_toReal, qSub_toReal, qNeg_toReal, qPow_toReal, qOne_real, qTwo_real,
        qInt_toReal, Int.cast_ofNat]; ring
    have hnum_pos : 0 < num.toReal :=
      (div_pos_iff_of_pos_right hlog2_pos).1 (by norm_num at hqr; linarith)
    have hm1 : 2 * c1Hi.toReal * l1u2.toReal ≤ 2 * C1 * Real.log (1 - u ^ 2) := by
      have h1 : 2 * c1Hi.toReal * l1u2.toReal ≤ 2 * C1 * l1u2.toReal :=
        mul_le_mul_of_nonpos_right (by linarith [hc1_bnd.2]) hl1u2_n
      have h2 : 2 * C1 * l1u2.toReal ≤ 2 * C1 * Real.log (1 - u ^ 2) :=
        mul_le_mul_of_nonneg_left hlog1u2 (by linarith [hc1Lo_nn, hc1_bnd.1])
      linarith
    have hm2 : (4 * c1Lo.toReal - 2 * c3Hi.toReal) * (-uh_u.toReal) ≤
        (4 * C1 - 2 * C3) * (-Real.log u) := by
      have h1 : (4 * c1Lo.toReal - 2 * c3Hi.toReal) * (-uh_u.toReal) ≤
          (4 * C1 - 2 * C3) * (-uh_u.toReal) :=
        mul_le_mul_of_nonneg_right (by linarith [hc1_bnd.1, hc3_bnd.2]) huh_n
      have h2 : (4 * C1 - 2 * C3) * (-uh_u.toReal) ≤ (4 * C1 - 2 * C3) * (-Real.log u) :=
        mul_le_mul_of_nonneg_left hlog_u (by linarith [hc1_bnd.1, hc3_bnd.2])
      linarith
    have hm3 : 2 * c3Lo.toReal * (-ul_u.toReal) ≤ 2 * C3 * (-Real.log (1 - u)) := by
      have h1 : 2 * c3Lo.toReal * (-ul_u.toReal) ≤ 2 * C3 * (-ul_u.toReal) :=
        mul_le_mul_of_nonneg_right (by linarith [hc3_bnd.1]) hul_n
      have h2 : 2 * C3 * (-ul_u.toReal) ≤ 2 * C3 * (-Real.log (1 - u)) :=
        mul_le_mul_of_nonneg_left hlog_1u (by linarith [hc3Lo_nn, hc3_bnd.1])
      linarith
    have hnum_le : num.toReal ≤ C1 * (2 * Real.log (1 - u ^ 2) - 4 * Real.log u -
        4 / (1 - u ^ 2)) - C3 * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u)) := by
      have hid : C1 * (2 * Real.log (1 - u ^ 2) - 4 * Real.log u - 4 / (1 - u ^ 2)) -
          C3 * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u)) =
          2 * C1 * Real.log (1 - u ^ 2) + (4 * C1 - 2 * C3) * (-Real.log u) +
          2 * C3 * (-Real.log (1 - u)) - 4 * C1 / (1 - u ^ 2) + C3 / (1 - u) := by ring
      rw [hnum_r, hid]; linarith [hm1, hm2, hm3, hinv_u2, hinv_1u]
    have hdiv_le :=
      div_le_div_of_nonneg_left hnum_pos.le (Real.log_pos one_lt_two) log_two_bounds.2
    have hdiv_rhs := div_le_div_of_nonneg_right hnum_le (Real.log_pos one_lt_two).le
    dsimp [C1, C3] at hdiv_rhs
    linarith [hα.2]
  | some _, some _, none => rw [h1, h2, h3] at hc; simp at hc
  | some _, none, _ => rw [h1, h2] at hc; simp at hc
  | none, _, _ => rw [h1] at hc; simp at hc

private lemma kSecondDerivRangeAllOk :
    checkPartition (fun ul uh ↦ kSecondDerivCheckRange ul uh 3)
      [qf 617 1000, qf 5 8, qf 635 1000, qf 645 1000, qf 655 1000, qf 665 1000, qf 675 1000,
       qf 685 1000, qf 695 1000, qf 705 1000, qf 715 1000, qf 725 1000, qf 735 1000, qf 745 1000,
       qf 3 4] = true := by decide

private lemma kSecondDerivRange_ge {u α c : ℝ} (hu0 : 617 / 1000 ≤ u) (hu1 : u ≤ 3 / 4)
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000)) :
    (1 / 10 : ℝ) ≤
      ((1 - α) * (1 - c) ^ 2 *
          (2 * Real.log (1 - u ^ 2) - 4 * Real.log u - 4 / (1 - u ^ 2)) -
        (1 - c) * (2 * Real.log (1 - u) - 2 * Real.log u - 1 / (1 - u))) / Real.log 2 -
        2 * α := by
  obtain ⟨_, _, hc, hulo, huhi⟩ := checkPartition_sound (x := u)
    [qf 635 1000, qf 645 1000, qf 655 1000, qf 665 1000, qf 675 1000, qf 685 1000,
      qf 695 1000, qf 705 1000, qf 715 1000, qf 725 1000, qf 735 1000, qf 745 1000, qf 3 4]
    (qf 617 1000) (qf 5 8) kSecondDerivRangeAllOk (by norm_num [qf_toReal]; linarith)
    (fun last hl ↦ by
      simp only [List.getLast?_cons, List.getLast?_nil, Option.mem_def, Option.some.injEq] at hl
      subst hl; norm_num [qf_toReal]; linarith)
  exact kSecondDerivCheckRange_sound hc (by linarith) hulo huhi hα hc_mem

private lemma k_quarter_range_nonneg_of_zero_slope {b α c u0 : ℝ}
    (hb4 : 1 / 4 ≤ b) (hbc : b ≤ c)
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (hu0_mem : u0 ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4))
    (hk0 : (1 - α) * (1 - c) ^ 2 * binEntropy₂ (u0 ^ 2) + α * (u0 * (2 - 2 * c - u0)) -
      (1 - c) * (u0 * binEntropy₂ u0) = 0)
    (hk1 : (1 - α) * (1 - c) ^ 2 *
        (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        α * (2 - 2 * c - 2 * u0) -
        (1 - c) * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2)) = 0) :
    0 ≤ (1 - α) * (1 - c) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      α * (1 - b) * (1 - 2 * c + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
      (1 - c) * (1 - b) * binEntropy₂ b := by
  rw [min_eq_right (by linarith), show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv,
    mul_one]
  set u := 1 - b
  have hu0 : 617 / 1000 ≤ u := by dsimp [u]; linarith [hc_mem.2]
  have hu1 : u ≤ 3 / 4 := by dsimp [u]; linarith
  rw [show 2 * b - b ^ 2 = 1 - u ^ 2 by dsimp [u]; ring, binEntropy₂_one_sub,
    show α * (1 - b) * (1 - 2 * c + b) = α * (u * (2 - 2 * c - u)) by dsimp [u]; ring,
    show binEntropy₂ b = binEntropy₂ u by
      rw [show b = 1 - u by dsimp [u]; ring, binEntropy₂_one_sub],
    mul_assoc (1 - c) u (binEntropy₂ u)]
  set C1 : ℝ := (1 - α) * (1 - c) ^ 2; set C2 : ℝ := α; set C3 : ℝ := 1 - c
  let k : ℝ → ℝ := fun t ↦ C1 * binEntropy₂ (t ^ 2) + C2 * (t * (2 - 2 * c - t)) -
    C3 * (t * binEntropy₂ t)
  let kp : ℝ → ℝ := fun t ↦
    C1 * (2 * t * ((Real.log (1 - t ^ 2) - Real.log (t ^ 2)) / Real.log 2)) +
      C2 * (2 - 2 * c - 2 * t) -
      C3 * (binEntropy₂ t + t * ((Real.log (1 - t) - Real.log t) / Real.log 2))
  let kpp : ℝ → ℝ := fun t ↦
    (C1 * (2 * Real.log (1 - t ^ 2) - 4 * Real.log t - 4 / (1 - t ^ 2)) -
      C3 * (2 * Real.log (1 - t) - 2 * Real.log t - 1 / (1 - t))) / Real.log 2 - 2 * C2
  have hk_deriv : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt k (kp t) t := fun t ht ↦ by
    have ht1 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
    have ht2 : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2]
    have hb1 : HasDerivAt (fun s : ℝ ↦ binEntropy₂ (s ^ 2))
        (((Real.log (1 - t ^ 2) - Real.log (t ^ 2)) / Real.log 2) * (2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) t (hasDerivAt_binEntropy₂ ht1 ht2) hsq
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (2 - 2 * c - s)) (2 - 2 * c - 2 * t) t :=
      ((hasDerivAt_id t).mul ((hasDerivAt_const t (2 - 2 * c)).sub
        (hasDerivAt_id t))).congr_deriv (by simp; ring)
    have hb2 : HasDerivAt (fun s : ℝ ↦ s * binEntropy₂ s)
        (binEntropy₂ t + t * ((Real.log (1 - t) - Real.log t) / Real.log 2)) t :=
      ((hasDerivAt_id t).mul
        (hasDerivAt_binEntropy₂ (by linarith [ht.1]) (by linarith [ht.2]))).congr_deriv
        (by simp)
    exact (((hb1.const_mul C1).add (h2.const_mul C2)).sub (hb2.const_mul C3)).congr_deriv
      (by dsimp [kp]; ring)
  have hkp_deriv : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt kp (kpp t) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s ^ 2)) (-2 * t / (1 - t ^ 2)) t :=
      ((hsq.const_sub 1).congr_deriv (by ring)).log h1t2_pos.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2)) (2 * t / t ^ 2) t :=
      hsq.log (sq_pos_of_pos ht_pos).ne'
    have h3 : HasDerivAt (fun s : ℝ ↦
        2 * s * ((Real.log (1 - s ^ 2) - Real.log (s ^ 2)) / Real.log 2))
        ((2 * Real.log (1 - t ^ 2) - 4 * Real.log t - 4 / (1 - t ^ 2)) / Real.log 2) t := by
      refine (((hasDerivAt_id t).const_mul 2).mul
        ((h1.sub h2).div_const (Real.log 2))).congr_deriv ?_
      change 2 * 1 * ((Real.log (1 - t ^ 2) - Real.log (t ^ 2)) / Real.log 2) +
          2 * t * ((-2 * t / (1 - t ^ 2) - 2 * t / t ^ 2) / Real.log 2) =
        (2 * Real.log (1 - t ^ 2) - 4 * Real.log t - 4 / (1 - t ^ 2)) / Real.log 2
      rw [Real.log_pow t 2]; field_simp [ht_pos.ne', h1t2_pos.ne', hlog2_ne]; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ 2 - 2 * c - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub (2 - 2 * c)
    have h5 := ((hasDerivAt_id t).const_sub 1).log h1t_pos.ne'
    have h6 : HasDerivAt (fun s : ℝ ↦ Real.log s) (1 / t) t := by
      simpa [one_div] using (hasDerivAt_id t).log ht_pos.ne'
    have h7 : HasDerivAt (fun s : ℝ ↦
        binEntropy₂ s + s * ((Real.log (1 - s) - Real.log s) / Real.log 2))
        ((2 * Real.log (1 - t) - 2 * Real.log t - 1 / (1 - t)) / Real.log 2) t := by
      refine ((hasDerivAt_binEntropy₂ ht_pos.ne' (by linarith [ht.2])).add
        ((hasDerivAt_id t).mul ((h5.sub h6).div_const (Real.log 2)))).congr_deriv ?_
      change (Real.log (1 - t) - Real.log t) / Real.log 2 +
          (1 * ((Real.log (1 - t) - Real.log t) / Real.log 2) +
            t * ((-1 / (1 - t) - 1 / t) / Real.log 2)) =
        (2 * Real.log (1 - t) - 2 * Real.log t - 1 / (1 - t)) / Real.log 2
      field_simp [ht_pos.ne', h1t_pos.ne', hlog2_ne]; ring
    exact (((h3.const_mul C1).add (h4.const_mul C2)).sub (h7.const_mul C3)).congr_deriv
      (by dsimp [kpp]; ring)
  let psi : ℝ → ℝ := fun t ↦ k t - k u0 - kp u0 * (t - u0) - (1 / 20 : ℝ) * (t - u0) ^ 2
  let psi' : ℝ → ℝ := fun t ↦ kp t - kp u0 - (1 / 10 : ℝ) * (t - u0)
  have hpsi_deriv :
      ∀ t ∈ Set.Ioo (617 / 1000 : ℝ) (3 / 4), HasDerivAt psi (psi' t) t := fun t ht ↦ by
    have h1 := hk_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : HasDerivAt (fun s : ℝ ↦ kp u0 * (s - u0)) (kp u0) t := by
      simpa using ((hasDerivAt_id t).sub_const u0).const_mul (kp u0)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 20 : ℝ) * (s - u0) ^ 2)
        ((1 / 10 : ℝ) * (t - u0)) t :=
      ((((hasDerivAt_id t).sub_const u0).pow 2).const_mul (1 / 20 : ℝ)).congr_deriv (by simp; ring)
    exact ((h1.sub_const (k u0)).sub h2).sub h3
  have hpsi'_deriv : ∀ t ∈ Set.Ioo (617 / 1000 : ℝ) (3 / 4), HasDerivAt psi' (kpp t - 1 / 10) t :=
      fun t ht ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (s - u0)) (1 / 10 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const u0).const_mul (1 / 10 : ℝ)
    exact ((hkp_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub_const (kp u0)).sub h2
  have hkp_cont : ContinuousOn kp (Set.Icc (617 / 1000 : ℝ) (3 / 4)) := fun t ht ↦
    (hkp_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hpsi_cont : ContinuousOn psi (Set.Icc (617 / 1000 : ℝ) (3 / 4)) := by
    have hk_cont : ContinuousOn k (Set.Icc (617 / 1000 : ℝ) (3 / 4)) := fun t ht ↦
      (hk_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
    exact ((hk_cont.sub continuousOn_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have hpsi'_mono : MonotoneOn psi' (Set.Icc (617 / 1000 : ℝ) (3 / 4)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((hkp_cont.sub continuousOn_const).sub
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hpsi'_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; have hge := kSecondDerivRange_ge ht.1.le ht.2.le hα hc_mem
        dsimp [kpp, C1, C2, C3]; linarith)
  have hpsi_nn : 0 ≤ psi u := by
    have hpsi_u0 : psi u0 = 0 := by dsimp [psi]; ring
    have hpsi'_u0 : psi' u0 = 0 := by dsimp [psi']; ring
    rcases le_total u u0 with hle | hge
    · have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (617 / 1000 : ℝ) u0)
        (hpsi_cont.mono (Set.Icc_subset_Icc_right hu0_mem.2))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hpsi_deriv t ⟨ht.1, ht.2.trans_le hu0_mem.2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          linarith [hpsi'_mono ⟨ht.1.le, ht.2.le.trans hu0_mem.2⟩ hu0_mem ht.2.le, hpsi'_u0])
      linarith [hanti ⟨hu0, hle⟩ ⟨hu0_mem.1, le_rfl⟩ hle, hpsi_u0]
    · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 (3 / 4 : ℝ))
        (hpsi_cont.mono (Set.Icc_subset_Icc_left hu0_mem.1))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hpsi_deriv t ⟨hu0_mem.1.trans_lt ht.1, ht.2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          linarith [hpsi'_mono hu0_mem ⟨hu0_mem.1.trans ht.1.le, ht.2.le⟩ ht.1.le, hpsi'_u0])
      linarith [hmono ⟨le_rfl, hu0_mem.2⟩ ⟨hge, hu1⟩ hge, hpsi_u0]
  have hk_u0 : k u0 = 0 := hk0
  have hkp_u0 : kp u0 = 0 := hk1
  dsimp only [psi] at hpsi_nn
  rw [hk_u0, hkp_u0] at hpsi_nn
  simp only [sub_zero, zero_mul] at hpsi_nn
  have hsq : 0 ≤ (1 / 20 : ℝ) * (u - u0) ^ 2 := by positivity
  change 0 ≤ k u
  linarith only [hpsi_nn, hsq]

/-- Uniform **Family 1** (`p₁ = 0 ∨ p₂ = 0`) verification for any `(α, c)` in the certified box
`[0.0356068, 0.0356072] × [0.3823455, 0.38234554]` possessing a zero-value/zero-slope point
`u₀ ∈ [0.617, 0.75]` (in particular `(alphaOpt b₂, cOfRoot b₂)` with `u₀ = 1 - b₂`). -/
theorem family1_nonneg_of_zero_slope {α c u0 : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (hu0_mem : u0 ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4))
    (hk0 : (1 - α) * (1 - c) ^ 2 * binEntropy₂ (u0 ^ 2) + α * (u0 * (2 - 2 * c - u0)) -
      (1 - c) * (u0 * binEntropy₂ u0) = 0)
    (hk1 : (1 - α) * (1 - c) ^ 2 *
        (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        α * (2 - 2 * c - 2 * u0) -
        (1 - c) * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2)) = 0) :
    ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ c →
      0 ≤ (1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b := by
  intro b a hb0 hb2 ha0 ha2 hexp
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp [binEntropy₂_zero]
  rcases le_or_gt c b with hcb | hbc
  · have ha_zero : a = 0 := by nlinarith only [ha0, hb2, hexp, hcb]
    rw [ha_zero] at hexp
    have hbc_eq : b = c := by linarith only [hexp, hcb]
    rw [ha_zero, hbc_eq]
    have hk := k_quarter_range_nonneg_of_zero_slope (by linarith only [hc_mem.1]) le_rfl hα hc_mem
      hu0_mem hk0 hk1
    have h1mc_pos : 0 < 1 - c := by linarith only [hc_mem.2]
    rw [show (1 - α) * (1 - c) ^ 2 * binEntropy₂ (2 * c - c ^ 2) +
          α * (1 - c) * (1 - 2 * c + c) * binEntropy₂ (min (2 * c) (1 / 2)) -
          (1 - c) * (1 - c) * binEntropy₂ c =
        (1 - c) ^ 2 * ((1 - α) * binEntropy₂ (2 * c - c ^ 2) +
          α * binEntropy₂ (min (2 * c) (1 / 2)) - binEntropy₂ c) by ring] at hk
    simpa only [sub_zero, one_pow, one_mul, mul_one, mul_zero] using
      nonneg_of_mul_nonneg_right hk (sq_pos_of_pos h1mc_pos)
  have h1b_pos : 0 < 1 - b := by linarith [hc_mem.2]
  set aMax : ℝ := (c - b) / (1 - b)
  have ha_le : a ≤ aMax := by dsimp [aMax]; rw [le_div_iff₀ h1b_pos]; linarith
  have h1m_aMax : 1 - aMax = (1 - c) / (1 - b) := by
    dsimp [aMax]; field_simp [h1b_pos.ne']; ring
  have h1m_2aMax : 1 - 2 * aMax = (1 - 2 * c + b) / (1 - b) := by
    dsimp [aMax]; field_simp [h1b_pos.ne']; ring
  set d := aMax - a
  have hdiff_id :
      ((1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
          α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) - (1 - a) * binEntropy₂ b) -
        ((1 - α) * (1 - aMax) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
          α * (1 - 2 * aMax) * binEntropy₂ (min (2 * b) (1 / 2)) -
          (1 - aMax) * binEntropy₂ b) =
      (1 - α) * d ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        d * (2 * (1 - α) * (1 - aMax) * binEntropy₂ (2 * b - b ^ 2) +
          2 * α * binEntropy₂ (min (2 * b) (1 / 2)) - binEntropy₂ b) := by
    rw [show 1 - a = (1 - aMax) + d by dsimp [d]; ring,
      show 1 - 2 * a = (1 - 2 * aMax) + 2 * d by dsimp [d]; ring]; ring
  have h1m_aMax_ge : 1 - c ≤ 1 - aMax := by
    rw [h1m_aMax, le_div_iff₀ h1b_pos]
    nlinarith [hb_pos, hc_mem.2]
  have hbin1_nn := binEntropy₂_nonneg (by nlinarith : 0 ≤ 2 * b - b ^ 2) (by nlinarith)
  have hderiv_ge : 0 ≤ 2 * (1 - α) * (1 - aMax) * binEntropy₂ (2 * b - b ^ 2) +
      2 * α * binEntropy₂ (min (2 * b) (1 / 2)) - binEntropy₂ b := by
    have hfd := f1Deriv_bound_of_range hα hc_mem hb_pos hbc.le
    have h1mα : 0 ≤ 1 - α := by linarith [hα.2]
    nlinarith [mul_le_mul_of_nonneg_right h1m_aMax_ge hbin1_nn]
  have hsq_nn : 0 ≤ (1 - α) * d ^ 2 * binEntropy₂ (2 * b - b ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith [hα.2]) (sq_nonneg d)) hbin1_nn
  have hmax_nn : 0 ≤ (1 - α) * (1 - aMax) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
      α * (1 - 2 * aMax) * binEntropy₂ (min (2 * b) (1 / 2)) - (1 - aMax) * binEntropy₂ b := by
    suffices hnum_nn : 0 ≤ (1 - α) * (1 - c) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - b) * (1 - 2 * c + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - c) * (1 - b) * binEntropy₂ b by
      have hsc : (1 - b) ^ 2 * ((1 - α) * (1 - aMax) ^ 2 *
            binEntropy₂ (2 * b - b ^ 2) + α * (1 - 2 * aMax) *
            binEntropy₂ (min (2 * b) (1 / 2)) - (1 - aMax) * binEntropy₂ b) =
          (1 - α) * (1 - c) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
            α * (1 - b) * (1 - 2 * c + b) * binEntropy₂ (min (2 * b) (1 / 2)) -
            (1 - c) * (1 - b) * binEntropy₂ b := by
        rw [h1m_aMax, h1m_2aMax]; field_simp [h1b_pos.ne']
      rw [← hsc] at hnum_nn; exact nonneg_of_mul_nonneg_right hnum_nn (sq_pos_of_pos h1b_pos)
    rcases le_or_gt b (1 / 100) with hb_small | hb_ge1
    · have h1 := binEntropy₂_self_indep_ge_172_100 hb_pos.le hb_small
      have h2_nn : 0 ≤ α * (1 - b) * (1 - 2 * c + b) * binEntropy₂ (min (2 * b) (1 / 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hα.1]) h1b_pos.le)
          (by linarith only [hc_mem.2, hb_pos]))
          (binEntropy₂_nonneg (le_min (by linarith only [hb_pos]) (by norm_num))
            ((min_le_right _ _).trans (by norm_num)))
      have hcoef : (1 - c) * (1 - b) ≤ (1 - α) * (1 - c) ^ 2 * (172 / 100) := by
        have hcmp : 1 - c ≤ (1 - α) * (1 - c) ^ 2 * (172 / 100) := by
          nlinarith only [hα.2, hc_mem.2]
        nlinarith only [hb_pos, hcmp, show 0 ≤ 1 - c by linarith only [hc_mem.2]]
      have hc1_nn : 0 ≤ (1 - α) * (1 - c) ^ 2 :=
        mul_nonneg (by linarith only [hα.2]) (sq_nonneg (1 - c))
      have ht1 := mul_le_mul_of_nonneg_left h1 hc1_nn
      have ht2 := mul_le_mul_of_nonneg_right hcoef
        (binEntropy₂_nonneg hb_pos.le (hb2.trans (by norm_num)))
      nlinarith only [ht1, ht2, h2_nn]
    rcases le_or_gt b (1 / 4) with hb4 | hb4
    · exact f1_quarter_range_nonneg hb_ge1.le hb4 hα hc_mem
    · exact k_quarter_range_nonneg_of_zero_slope hb4.le hbc.le hα hc_mem hu0_mem hk0 hk1
  linarith only [hdiff_id, hsq_nn, mul_nonneg (sub_nonneg.2 ha_le) hderiv_ge, hmax_nn]

end Family1RangeVerification

end Papers.arxiv_2212_12500
