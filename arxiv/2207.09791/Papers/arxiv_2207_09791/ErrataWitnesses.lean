/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinTransmission
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_09791.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexample Witnesses for Source Statement Discrepancies in Gander–Zhang (2022)

Compiling, `sorry`-free counterexamples on canonical real, complex, and planar domain carriers
for all five statement discrepancies in `paper.tex`
(`arXiv:2207.09791v1`), formalized under standard Lean axioms and documented in
`README.md#formalization-notes`.

## Main declarations

* Discrepancy 1: `erratum1_optRho_true_coeff`, `erratum1_optRho_ne_of_ne_one`,
  `erratum1_optRho_counterexample`.
* Discrepancy 2: `erratum2_overlap_sign_of_nonempty`, `erratum2_overlap_sign_counterexample`.
* Discrepancy 3: `helmholtzTaylor_norm_eq`, `erratum3_tendsto_two`,
  `erratum3_taylorRhoHelmholtz_counterexample`.
* Discrepancy 4: `erratum4_reflection_denom_ne_of_pos`, `erratum4_reflection_denom_counterexample`.
* Discrepancy 5: `erratum5_despres_sign_counterexample`.

## Source correspondence & Source discrepancies

Read against `paper.tex` (`arXiv:2207.09791v1`):
1. `paper.tex` lines 1121–1139: prints `2 (2/C)^(2/3)` instead of
   `4 (C/2)^(1/3)` (disproved for all `C > 0, C ≠ 1`).
2. `paper.tex` lines 1040, 1199–1205, `mapleTaylorEta.txt` lines 31, 88:
   writes `L := X_2^l - X_1^r < 0` instead of `X_1^r - X_2^l > 0` on overlapping subdomains.
3. `paper.tex` lines 1284–1300, 1452–1525: writes `1 - (8 - 4 ln 2 - 4 ln L) L + O(L^2)`,
whereas the
   leading `L ln(1/L)` contraction coefficient is `2` rather than `4` for every `ω : ℝ`.
4. `paper.tex` line 2169: prints `(√η - √(ξ^2 + η)) / (√η - √(ξ^2 + η))` (`= 1`) instead of `+`.
5. `paper.tex` lines 4216–4220: writes `(-Δ + ω^2) u = f` instead of `(-Δ - ω^2) u = f`.
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Filter Set Topology

/-! ### 1. Erratum 1: Optimized Screened-Laplace Convergence Factor Exponent -/

/-- For every `C > 0`, `C_k = (C / 2)^(1/3)` and `C_p = (1 / 2) * (C / 2)^(2/3)` satisfy both
equioscillation equations and yield leading coefficient `C / C_p = 4 * (C / 2)^(1/3)`. -/
theorem erratum1_optRho_true_coeff {C : ℝ} (hC : 0 < C) :
    let Ck : ℝ := (C / 2) ^ (1 / 3 : ℝ)
    let Cp : ℝ := (1 / 2 : ℝ) * (C / 2) ^ (2 / 3 : ℝ)
    2 * (2 * Cp - Ck ^ 2) / Ck ^ 2 = 0 ∧ C / Cp = 2 * (Ck ^ 2 + 2 * Cp) / Ck ∧
    C / Cp = 4 * (C / 2) ^ (1 / 3 : ℝ) := by
  intro Ck Cp
  have hC2 : 0 < C / 2 := half_pos hC
  have hCk_sq : Ck ^ 2 = (C / 2) ^ (2 / 3 : ℝ) := by
    dsimp only [Ck]; rw [← Real.rpow_natCast, ← Real.rpow_mul hC2.le]; norm_num
  have hprod : (C / 2) ^ (1 / 3 : ℝ) * (C / 2) ^ (2 / 3 : ℝ) = C / 2 := by
    rw [← Real.rpow_add hC2]; norm_num
  have htrue : C / Cp = 4 * (C / 2) ^ (1 / 3 : ℝ) := by
    rw [div_eq_iff (show 0 < Cp by dsimp only [Cp]; positivity).ne']
    dsimp only [Cp]; linear_combination -2 * hprod
  exact ⟨by rw [show 2 * Cp - Ck ^ 2 = 0 by rw [hCk_sq]; dsimp only [Cp]; ring, mul_zero, zero_div],
    by rw [htrue, show 2 * (Ck ^ 2 + 2 * Cp) = 4 * Ck ^ 2 by rw [hCk_sq]; dsimp only [Cp]; ring,
      sq, ← mul_assoc, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hC2 _).ne'], htrue⟩

/-- The true coefficient `4 * (C / 2)^(1/3)` differs from `2 * (2 / C)^(2/3)` for all
`C > 0` with `C ≠ 1`. -/
theorem erratum1_optRho_ne_of_ne_one {C : ℝ} (hC : 0 < C) (hC1 : C ≠ 1) :
    4 * (C / 2) ^ (1 / 3 : ℝ) ≠ 2 * (2 / C) ^ (2 / 3 : ℝ) := fun heq ↦ by
  have hC2 : 0 < C / 2 := half_pos hC
  have hmul := congrArg (· * (C / 2) ^ (2 / 3 : ℝ)) heq
  rw [mul_assoc, ← Real.rpow_add hC2, mul_assoc, ← Real.mul_rpow (div_pos two_pos hC).le hC2.le,
    show (2 / C) * (C / 2) = 1 by field_simp [hC.ne'], Real.one_rpow, mul_one] at hmul
  norm_num at hmul; exact hC1 (by linarith)

/-- Concrete counterexamples at `C = 2` (`4 ≠ 2`) and `C = 16` (`8 ≠ 1/2`). -/
theorem erratum1_optRho_counterexample :
    (let C : ℝ := 2; let Ck : ℝ := 1; let Cp : ℝ := 1 / 2
      2 * (2 * Cp - Ck ^ 2) / Ck ^ 2 = 0 ∧ C / Cp = 2 * (Ck ^ 2 + 2 * Cp) / Ck ∧
      C / Cp = 4 ∧ 2 * (2 / C) ^ (2 / 3 : ℝ) = 2 ∧ C / Cp ≠ 2 * (2 / C) ^ (2 / 3 : ℝ)) ∧
    (let C : ℝ := 16; let Ck : ℝ := 2; let Cp : ℝ := 2
      2 * (2 * Cp - Ck ^ 2) / Ck ^ 2 = 0 ∧ C / Cp = 2 * (Ck ^ 2 + 2 * Cp) / Ck ∧
      C / Cp = 8 ∧ 2 * (2 / C) ^ (2 / 3 : ℝ) = 1 / 2 ∧ C / Cp ≠ 2 * (2 / C) ^ (2 / 3 : ℝ)) := by
  have h18 : ((2 : ℝ) / 16) ^ (2 / 3 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) / 16 = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by rw [h18]; norm_num, by rw [h18]; norm_num⟩⟩


/-! ### 2. Statement Discrepancy 2: Reversed Overlap Sign on Overlapping Subdomains -/

/-- Whenever `leftSubdomain X1r Y` and `rightSubdomain X2l X Y` overlap, the printed difference
`X2l - X1r` is strictly negative, admits no real square root, differs from the true overlap width
`X1r - X2l > 0`, and reverses exponential mode decay into growth for every `s > 0`. -/
theorem erratum2_overlap_sign_of_nonempty {X1r X2l X Y : ℝ}
    (hov : (leftSubdomain X1r Y ∩ rightSubdomain X2l X Y).Nonempty) :
    X2l - X1r < 0 ∧ 0 < X1r - X2l ∧ X2l - X1r ≠ X1r - X2l ∧
    (¬ ∃ r : ℝ, r ^ 2 = X2l - X1r) ∧
    (∀ s > 0, Real.exp (-2 * (X1r - X2l) * s) < 1 ∧ 1 < Real.exp (-2 * (X2l - X1r) * s)) := by
  obtain ⟨p, hp1, hp2⟩ := hov
  have hlt : X2l < X1r := lt_trans hp2.1.1 hp1.1.2
  have hneg : X2l - X1r < 0 := sub_neg.mpr hlt
  have hpos : 0 < X1r - X2l := sub_pos.mpr hlt
  refine ⟨hneg, hpos, by linarith, fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r], fun s hs ↦ ?_⟩
  exact ⟨Real.exp_lt_one_iff.mpr (by nlinarith), Real.one_lt_exp_iff.mpr (by nlinarith)⟩

/-- Concrete overlap-sign counterexamples on the overlapping decompositions `(0, 51/100) × (0, 1)`
with `(49/100, 1) × (0, 1)` and `(0, 1/3 + 1/50) × (0, 1)` with `(1/3, 1) × (0, 1)` from
`mapleTaylorEta.txt`. -/
theorem erratum2_overlap_sign_counterexample :
    ((leftSubdomain (51 / 100) 1 ∩ rightSubdomain (49 / 100) 1 1).Nonempty ∧
      (49 / 100 - 51 / 100 : ℝ) = -(1 / 50) ∧ (51 / 100 - 49 / 100 : ℝ) = 1 / 50 ∧
      (¬ ∃ r : ℝ, r ^ 2 = (49 / 100 - 51 / 100 : ℝ)) ∧
      Real.exp (-2 * (51 / 100 - 49 / 100 : ℝ) * 1) < 1 ∧
      1 < Real.exp (-2 * (49 / 100 - 51 / 100 : ℝ) * 1)) ∧
    ((leftSubdomain (1 / 3 + 1 / 50) 1 ∩ rightSubdomain (1 / 3) 1 1).Nonempty ∧
      (1 / 3 - (1 / 3 + 1 / 50) : ℝ) < 0 ∧
      (¬ ∃ r : ℝ, r ^ 2 = (1 / 3 - (1 / 3 + 1 / 50) : ℝ))) := by
  have hov1 : (leftSubdomain (51 / 100) 1 ∩ rightSubdomain (49 / 100) 1 1).Nonempty :=
    ⟨(1 / 2, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hov2 : (leftSubdomain (1 / 3 + 1 / 50) 1 ∩ rightSubdomain (1 / 3) 1 1).Nonempty :=
    ⟨(1 / 3 + 1 / 100, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have h1 := erratum2_overlap_sign_of_nonempty hov1
  have h2 := erratum2_overlap_sign_of_nonempty hov2
  exact ⟨⟨hov1, by norm_num, by norm_num, h1.2.2.2.1, (h1.2.2.2.2 1 one_pos).1,
    (h1.2.2.2.2 1 one_pos).2⟩, ⟨hov2, h2.1, h2.2.2.2.1⟩⟩

/-! ### 3. Erratum 3: Helmholtz Taylor-0 Small-Overlap Asymptotic -/

/-- Exact modulus formula for the symmetric two-subdomain Helmholtz convergence factor `ρ_1 * ρ_2`
with outer Robin and Taylor-0 parameters `I * ω`, overlap `L`, and `μ = I * s`. -/
theorem helmholtzTaylor_norm_eq (s ω L : ℝ) :
    ‖ODE.robinOscillatoryRho1 (Complex.I * (s : ℂ)) (Complex.I * (ω : ℂ))
        (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) *
      ODE.robinOscillatoryRho2 (Complex.I * (s : ℂ)) (Complex.I * (ω : ℂ))
        (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 - L) / 2)‖ =
      (s ^ 2 + ω ^ 2) ^ 2 * Real.sinh (s * (1 - L) / 2) ^ 2 /
        ((s ^ 2 + ω ^ 2) ^ 2 * Real.sinh (s * (1 + L) / 2) ^ 2 + 4 * s ^ 2 * ω ^ 2) := by
  set a : ℝ := s * (1 - L) / 2; set b : ℝ := s * (1 + L) / 2
  set numC : ℂ := ((-((s ^ 2 + ω ^ 2) * Real.sinh a) : ℝ) : ℂ) * Complex.I
  set denC : ℂ := ((-2 * s * ω * Real.cosh b : ℝ) : ℂ) +
    (((s ^ 2 - ω ^ 2) * Real.sinh b : ℝ) : ℂ) * Complex.I
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have harg (x : ℝ) : Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hρ1 : ODE.robinOscillatoryRho1 (Complex.I * (s : ℂ)) (Complex.I * (ω : ℂ))
      (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) = numC / denC := by
    rw [ODE.robinOscillatoryRho1_def, harg, harg,
      show s * ((1 + L) / 2 - 1) = -a by dsimp only [a]; ring,
      show s * ((1 + L) / 2) = b by dsimp only [b]; ring]
    simp only [Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      Real.sinh_neg, sub_self, mul_zero, sub_zero]
    congr 1 <;> (dsimp only [numC, denC]; simp only [Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat])
    · linear_combination ((s : ℂ) ^ 2 + (ω : ℂ) ^ 2) * (Real.sinh a : ℂ) * Complex.I * hI2
    · linear_combination ((-(s : ℂ) ^ 2 + (ω : ℂ) ^ 2) * (Real.sinh b : ℂ) * Complex.I +
        2 * (s : ℂ) * (ω : ℂ) * (Real.cosh b : ℂ)) * hI2
  have hρ2 : ODE.robinOscillatoryRho2 (Complex.I * (s : ℂ)) (Complex.I * (ω : ℂ))
      (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 - L) / 2) = numC / denC := by
    rw [ODE.robinOscillatoryRho2_def, harg, harg,
      show s * ((1 - L) / 2) = a by dsimp only [a]; ring,
      show s * ((1 - L) / 2 - 1) = -b by dsimp only [b]; ring, ← neg_div_neg_eq numC denC]
    simp only [Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      Real.sinh_neg, Real.cosh_neg, sub_self, mul_zero, add_zero]
    congr 1 <;> (dsimp only [numC, denC]; simp only [Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat])
    · linear_combination -((s : ℂ) ^ 2 + (ω : ℂ) ^ 2) * (Real.sinh a : ℂ) * Complex.I * hI2
    · linear_combination (((s : ℂ) ^ 2 - (ω : ℂ) ^ 2) * (Real.sinh b : ℂ) * Complex.I -
        2 * (s : ℂ) * (ω : ℂ) * (Real.cosh b : ℂ)) * hI2
  rw [hρ1, hρ2, norm_mul, norm_div, ← sq, div_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  dsimp only [numC, denC]
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
    Complex.normSq_add_mul_I]
  congr 1; · ring
  · linear_combination (4 * s ^ 2 * ω ^ 2) * Real.cosh_sq' b

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma sinh_cosh_exp_factors (x : ℝ) :
    Real.sinh x = Real.exp x * (1 - Real.exp (-(2 * x))) / 2 ∧
    Real.cosh x = Real.exp x * (1 + Real.exp (-(2 * x))) / 2 :=
  ⟨by rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]; congr 3; ring,
   by rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]; congr 3; ring⟩

private noncomputable abbrev helmholtzModeNorm (s ω L : ℝ) : ℝ :=
  ‖ODE.robinOscillatoryRho1 (Complex.I * (s : ℂ)) (Complex.I * (ω : ℂ))
      (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) *
    ODE.robinOscillatoryRho2 (Complex.I * (s : ℂ)) (Complex.I * (ω : ℂ))
      (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 - L) / 2)‖

private lemma helmholtzTaylor_mode_bounds (ω : ℝ) {L : ℝ} (hL0 : 0 < L) (hL4 : L ≤ 1 / 4) :
    1 - 2 * L * Real.log (1 / L) - 8 * L ≤ helmholtzModeNorm (Real.log (1 / L)) ω L ∧
    helmholtzModeNorm (Real.log (1 / L)) ω L ≤ Real.exp (-2 * L * Real.log (1 / L)) := by
  set s : ℝ := Real.log (1 / L); set a : ℝ := s * (1 - L) / 2; set b : ℝ := s * (1 + L) / 2
  have hs : 0 < s := Real.log_pos ((one_lt_div hL0).mpr (by linarith))
  have ha : 0 < a := by dsimp only [a]; nlinarith
  have hb : 0 < b := by dsimp only [b]; nlinarith
  have hsw : 0 < (s ^ 2 + ω ^ 2) ^ 2 := by positivity
  have hshb : 0 < Real.sinh b := sinh_pos_of_pos hb
  have hexp_ab : Real.exp a / Real.exp b = Real.exp (-s * L) := by
    rw [← Real.exp_sub]; congr 1; dsimp only [a, b]; ring
  dsimp only [helmholtzModeNorm]; rw [helmholtzTaylor_norm_eq]
  constructor
  · have hstep1 : (Real.sinh a / Real.cosh b) ^ 2 ≤ (s ^ 2 + ω ^ 2) ^ 2 * Real.sinh a ^ 2 /
        ((s ^ 2 + ω ^ 2) ^ 2 * Real.sinh b ^ 2 + 4 * s ^ 2 * ω ^ 2) := by
      rw [div_pow, ← mul_div_mul_left (Real.sinh a ^ 2) (Real.cosh b ^ 2) hsw.ne']
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [show Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 by linarith [Real.cosh_sq' b]]
      nlinarith [sq_nonneg (s ^ 2 - ω ^ 2)]
    have hexp_s (t : ℝ) : Real.exp (-s + t) = L * Real.exp t := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (one_div_pos.mpr hL0), one_div, inv_inv]
    have hLs_lt1 : L * s < 1 := by
      have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hL0)) hL0.le
      rw [mul_sub, mul_one_div_cancel hL0.ne', mul_one] at hm; linarith
    have hea : Real.exp (-(2 * a)) ≤ 3 * L := by
      rw [show -(2 * a) = -s + L * s by dsimp only [a]; ring, hexp_s]
      nlinarith [(Real.exp_le_exp.mpr hLs_lt1.le).trans Real.exp_one_lt_three.le]
    have heb : Real.exp (-(2 * b)) ≤ L := by
      rw [show -(2 * b) = -s + -(L * s) by dsimp only [b]; ring, hexp_s]
      nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -(L * s) ≤ 0)]
    have hq_ge : 1 - 4 * L ≤ (1 - Real.exp (-(2 * a))) / (1 + Real.exp (-(2 * b))) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hprod_ge : 1 - (s + 4) * L ≤ Real.sinh a / Real.cosh b := by
      rw [(sinh_cosh_exp_factors a).1, (sinh_cosh_exp_factors b).2,
        div_div_div_cancel_right₀ two_ne_zero, mul_div_mul_comm, hexp_ab]
      have hstep : (1 - s * L) * (1 - 4 * L) ≤
          Real.exp (-s * L) * ((1 - Real.exp (-(2 * a))) / (1 + Real.exp (-(2 * b)))) := by
        by_cases h1s : 0 ≤ 1 - s * L
        · exact mul_le_mul (by linarith [Real.add_one_le_exp (-s * L)]) hq_ge (by linarith)
            (Real.exp_pos _).le
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1s) (by linarith)).trans
            (mul_nonneg (Real.exp_pos _).le (by linarith))
      nlinarith [mul_nonneg (mul_nonneg hs.le hL0.le) hL0.le]
    have hnonneg : 0 ≤ Real.sinh a / Real.cosh b :=
      div_nonneg (sinh_pos_of_pos ha).le (Real.cosh_pos b).le
    refine (?_ : 1 - 2 * L * s - 8 * L ≤ (Real.sinh a / Real.cosh b) ^ 2).trans hstep1
    by_cases hu : 0 ≤ 1 - (s + 4) * L <;> nlinarith [sq_nonneg ((s + 4) * L),
      sq_nonneg (Real.sinh a / Real.cosh b)]
  · have hstep1 : (s ^ 2 + ω ^ 2) ^ 2 * Real.sinh a ^ 2 /
        ((s ^ 2 + ω ^ 2) ^ 2 * Real.sinh b ^ 2 + 4 * s ^ 2 * ω ^ 2) ≤
        (Real.sinh a / Real.sinh b) ^ 2 := by
      rw [div_pow, ← mul_div_mul_left (Real.sinh a ^ 2) (Real.sinh b ^ 2) hsw.ne']
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [sq_nonneg (2 * s * ω)])
    have hratio : Real.sinh a / Real.sinh b ≤ Real.exp (-s * L) := by
      rw [(sinh_cosh_exp_factors a).1, (sinh_cosh_exp_factors b).1,
        div_div_div_cancel_right₀ two_ne_zero, mul_div_mul_comm, hexp_ab]
      have hfrac : (1 - Real.exp (-(2 * a))) / (1 - Real.exp (-(2 * b))) ≤ 1 := by
        rw [div_le_one (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))]
        linarith [Real.exp_le_exp.mpr (show -(2 * b) ≤ -(2 * a) by dsimp only [a, b]; nlinarith)]
      exact (mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le).trans_eq (mul_one _)
    refine hstep1.trans <|
      (pow_le_pow_left₀ (div_nonneg (sinh_pos_of_pos ha).le hshb.le) hratio 2).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring

/-- Along `s(L) = log (1 / L)`, `(1 - ‖ρ‖) / (L * log (1 / L)) → 2` as `L → 0⁺` for every `ω : ℝ`
(half the printed coefficient `4`). -/
theorem erratum3_tendsto_two (ω : ℝ) :
    Tendsto (fun L : ℝ ↦
        (1 - ‖ODE.robinOscillatoryRho1 (Complex.I * (Real.log (1 / L) : ℂ)) (Complex.I * (ω : ℂ))
              (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) *
            ODE.robinOscillatoryRho2 (Complex.I * (Real.log (1 / L) : ℂ)) (Complex.I * (ω : ℂ))
              (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 - L) / 2)‖) /
          (L * Real.log (1 / L))) (𝓝[>] 0) (𝓝 2) := by
  have hlog : Tendsto (fun L : ℝ ↦ Real.log (1 / L)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_inv_nhdsGT_zero : Tendsto (·⁻¹ : ℝ → ℝ) (𝓝[>] 0) atTop).congr
        fun L ↦ (one_div L).symm)
  have hLlog : Tendsto (fun L : ℝ ↦ L * Real.log (1 / L)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).neg.congr
      fun L ↦ by rw [Real.rpow_one, one_div, Real.log_inv]; ring
  have hlo : Tendsto (fun L : ℝ ↦ 2 / (1 + 2 * (L * Real.log (1 / L)))) (𝓝[>] 0) (𝓝 2) := by
    have h : Tendsto (fun L : ℝ ↦ 2 / (1 + 2 * (L * Real.log (1 / L)))) (𝓝[>] 0)
        (𝓝 (2 / (1 + 2 * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (hLlog.const_mul 2)) (by norm_num)
    simpa only [mul_zero, add_zero, div_one] using h
  have hhi : Tendsto (fun L : ℝ ↦ 2 + 8 / Real.log (1 / L)) (𝓝[>] 0) (𝓝 2) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with L ⟨hL0, hL4⟩
  · have hs : 0 < Real.log (1 / L) := Real.log_pos ((one_lt_div hL0).mpr (by linarith))
    have hpos1 : 0 < 1 + 2 * (L * Real.log (1 / L)) := by positivity
    have hub := (helmholtzTaylor_mode_bounds ω hL0 hL4.le).2
    have hexp_inv : Real.exp (-2 * L * Real.log (1 / L)) ≤ (1 + 2 * (L * Real.log (1 / L)))⁻¹ := by
      rw [show -2 * L * Real.log (1 / L) = -(2 * (L * Real.log (1 / L))) by ring, Real.exp_neg]
      exact inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp (2 * (L * Real.log (1 / L)))])
    have heq : 1 - (1 + 2 * (L * Real.log (1 / L)))⁻¹ =
        2 / (1 + 2 * (L * Real.log (1 / L))) * (L * Real.log (1 / L)) := by
      rw [inv_eq_one_div, one_sub_div hpos1.ne']; ring
    rw [le_div_iff₀ (mul_pos hL0 hs)]; linarith
  · have hs : 0 < Real.log (1 / L) := Real.log_pos ((one_lt_div hL0).mpr (by linarith))
    have hlb := (helmholtzTaylor_mode_bounds ω hL0 hL4.le).1
    rw [div_le_iff₀ (mul_pos hL0 hs), show (2 + 8 / Real.log (1 / L)) * (L * Real.log (1 / L)) =
      2 * L * Real.log (1 / L) + 8 * L by field_simp [hs.ne']]; linarith

/-- Refutation of `max_k |ρ(k, ω, L)| = 1 - (8 - 4 ln 2 - 4 ln L) L + O(L^2)`: for every `ω : ℝ`,
no `C : ℝ`, `δ > 0`, and upper bound `M : ℝ → ℝ` on the evanescent-mode factor `‖ρ(k, ω, L)‖`
(`k > |ω|`) can satisfy `|M L - (1 - (8 - 4 ln 2 - 4 ln L) L)| ≤ C * L^2` on `(0, δ)`. -/
theorem erratum3_taylorRhoHelmholtz_counterexample (ω : ℝ) :
    ¬ ∃ (C δ : ℝ) (M : ℝ → ℝ), 0 < δ ∧
      ∀ L ∈ Ioo (0 : ℝ) δ,
        (∀ k : ℝ, |ω| < k →
          ‖ODE.robinOscillatoryRho1 (Complex.I * (Real.sqrt (k ^ 2 - ω ^ 2) : ℂ))
              (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 + L) / 2) *
            ODE.robinOscillatoryRho2 (Complex.I * (Real.sqrt (k ^ 2 - ω ^ 2) : ℂ))
              (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) (Complex.I * (ω : ℂ)) ((1 - L) / 2)‖ ≤
            M L) ∧
        |M L - (1 - (8 - 4 * Real.log 2 - 4 * Real.log L) * L)| ≤ C * L ^ 2 := by
  rintro ⟨C, δ, M, hδ, hM⟩
  set L : ℝ := min (1 / 16) (min (δ / 2) (1 / (max C 0 + 1)))
  have hmax : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  have hL0 : 0 < L := lt_min (by norm_num) (lt_min (half_pos hδ) (one_div_pos.mpr hmax))
  have hL16 : L ≤ 1 / 16 := min_le_left _ _
  have ⟨hM_ge, hM_err⟩ := hM L
    ⟨hL0, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ)⟩
  set s : ℝ := Real.log (1 / L); set k : ℝ := Real.sqrt (ω ^ 2 + s ^ 2)
  have hs : 0 < s := Real.log_pos ((one_lt_div hL0).mpr (by linarith))
  have hρ_le_M := hM_ge k (by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by nlinarith))
  rw [show Real.sqrt (k ^ 2 - ω ^ 2) = s by
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq hs.le]] at hρ_le_M
  have hlb := (helmholtzTaylor_mode_bounds ω hL0 (by linarith)).1
  have hlog_inv : -Real.log L = s := by dsimp only [s]; rw [one_div, Real.log_inv]
  have hM_le : M L ≤ 1 - (8 - 4 * Real.log 2 + 4 * s) * L + C * L ^ 2 := by
    have h1 := (le_abs_self _).trans hM_err
    rw [show 8 - 4 * Real.log 2 - 4 * Real.log L = 8 - 4 * Real.log 2 + 4 * s by linarith] at h1
    linarith
  have hineq_div : 2 * s - 4 * Real.log 2 ≤ C * L :=
    (mul_le_mul_iff_left₀ hL0).mp (show (2 * s - 4 * Real.log 2) * L ≤ (C * L) * L by linarith)
  have hlog_ge : 4 * Real.log 2 ≤ s := by
    have h := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ 4 ≤ 1 / L by rw [le_div_iff₀ hL0]; linarith)
    rw [Real.log_pow] at h; norm_num at h; linarith
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hl : 1 < Real.log ((2 : ℝ) ^ 2) := by
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num))
    rw [Real.log_pow] at hl; norm_num at hl; linarith
  have hCL_lt1 : C * L < 1 :=
    ((mul_le_mul_of_nonneg_right (le_max_left C 0) hL0.le).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (le_max_right C 0))).trans_lt <| by
        rw [show max C 0 * (1 / (max C 0 + 1)) = max C 0 / (max C 0 + 1) by ring]
        exact (div_lt_one hmax).mpr (by linarith)
  linarith

/-! ### 4. Erratum 4: Reflection Coefficient Denominator Sign -/

/-- For every `η > 0` and `ξ ≠ 0`, the printed reflection fraction with `-` in the denominator
equals `1`, whereas the right-hand side is negative; restoring `+` yields the exact identity. -/
theorem erratum4_reflection_denom_ne_of_pos {η ξ : ℝ} (hη : 0 < η) (hξ : ξ ≠ 0) :
    (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) / (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) = 1 ∧
    (1 - Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) / (1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) < 0 ∧
    (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) / (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) ≠
      (1 - Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) / (1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) ∧
    (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) / (Real.sqrt η + Real.sqrt (ξ ^ 2 + η)) =
      (1 - Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) / (1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) := by
  have hsq_lt : Real.sqrt η < Real.sqrt (ξ ^ 2 + η) :=
    Real.sqrt_lt_sqrt hη.le (lt_add_of_pos_left η (sq_pos_of_ne_zero hξ))
  have hsqη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hratio : 1 < Real.sqrt (ξ ^ 2 + η) / Real.sqrt η := (one_lt_div hsqη).mpr hsq_lt
  have hlhs : (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) / (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) = 1 :=
    div_self (sub_ne_zero.mpr hsq_lt.ne)
  have hrhs : (1 - Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) /
      (1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  refine ⟨hlhs, hrhs, by linarith, ?_⟩
  have hden1 : Real.sqrt η + Real.sqrt (ξ ^ 2 + η) ≠ 0 := by positivity
  have hden2 : 1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η ≠ 0 := by linarith
  field_simp [hsqη.ne', hden1, hden2]

/-- Concrete reflection-coefficient counterexample at `η = 1`, `ξ = 1`. -/
theorem erratum4_reflection_denom_counterexample :
    (Real.sqrt 1 - Real.sqrt (1 ^ 2 + 1)) / (Real.sqrt 1 - Real.sqrt (1 ^ 2 + 1)) = 1 ∧
    (1 - Real.sqrt (1 ^ 2 + 1) / Real.sqrt 1) / (1 + Real.sqrt (1 ^ 2 + 1) / Real.sqrt 1) < 0 ∧
    (Real.sqrt 1 - Real.sqrt (1 ^ 2 + 1)) / (Real.sqrt 1 - Real.sqrt (1 ^ 2 + 1)) ≠
      (1 - Real.sqrt (1 ^ 2 + 1) / Real.sqrt 1) / (1 + Real.sqrt (1 ^ 2 + 1) / Real.sqrt 1) :=
  let h := erratum4_reflection_denom_ne_of_pos (η := 1) (ξ := 1) one_pos one_ne_zero
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ### 5. Erratum 5: Time-Harmonic Wave Operator Sign -/

/-- For every `ω ≠ 0` and `p : ℝ × ℝ`, with coordinate Laplacian
`Δ f q := ∂_{xx} f q + ∂_{yy} f q`, the plane wave `u(x, y) = exp (I * ω * x)` solves the
homogeneous Helmholtz equation `(-Δ - ω^2) u = 0` and the outgoing Després condition
`(-∂_x + I * ω) u = 0`, yet `(-Δ + ω^2) u p = 2 * ω^2 * u p ≠ 0`; conversely the diffusive mode
`v(x, y) = exp (ω * x)` solves `(-Δ + ω^2) v = 0`, yet `(-Δ - ω^2) v p = -2 * ω^2 * v p ≠ 0`. -/
theorem erratum5_despres_sign_counterexample {ω : ℝ} (hω : ω ≠ 0) (p : ℝ × ℝ) :
    let u : ℝ × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (ω : ℂ) * (q.1 : ℂ))
    let v : ℝ × ℝ → ℝ := fun q ↦ Real.exp (ω * q.1)
    let Δu : ℂ := deriv (fun x ↦ deriv (fun t ↦ u (t, p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun t ↦ u (p.1, t)) y) p.2
    let Δv : ℝ := deriv (fun x ↦ deriv (fun t ↦ v (t, p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun t ↦ v (p.1, t)) y) p.2
    (-Δu - (ω : ℂ) ^ 2 * u p = 0) ∧
    (-deriv (fun x ↦ u (x, p.2)) p.1 + Complex.I * (ω : ℂ) * u p = 0) ∧
    (-Δu + (ω : ℂ) ^ 2 * u p = 2 * (ω : ℂ) ^ 2 * u p) ∧
    (-Δu + (ω : ℂ) ^ 2 * u p ≠ 0) ∧ (-Δv + ω ^ 2 * v p = 0) ∧
    (-Δv - ω ^ 2 * v p = -2 * ω ^ 2 * v p) ∧
    (-Δv - ω ^ 2 * v p ≠ 0) := by
  intro u v Δu Δv
  have hdu : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ u (t, p.2))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (ω : ℂ) * (t : ℂ)) (Complex.I * (ω : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (ω : ℂ))
    simpa [u, Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_exp (Complex.I * (ω : ℂ) * (x : ℂ))).comp x hlin
  have hlapu : Δu = -(ω : ℂ) ^ 2 * u p := by
    dsimp only [Δu]
    rw [show deriv (fun y ↦ deriv (fun t ↦ u (p.1, t)) y) p.2 = 0 by simp [u], add_zero,
      show (fun x ↦ deriv (fun t ↦ u (t, p.2)) x) =
        fun x ↦ (Complex.I * (ω : ℂ)) * u (x, p.2) from funext fun x ↦ (hdu x).deriv,
      ((hdu p.1).const_mul (Complex.I * (ω : ℂ))).deriv]
    dsimp only [u]
    linear_combination (ω : ℂ) ^ 2 * Complex.exp (Complex.I * (ω : ℂ) * (p.1 : ℂ)) * Complex.I_sq
  have hdv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ v (t, p.2)) (ω * Real.exp (ω * x)) x := fun x ↦ by
    simpa [v, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
  have hlapv : Δv = ω ^ 2 * v p := by
    dsimp only [Δv]
    rw [show deriv (fun y ↦ deriv (fun t ↦ v (p.1, t)) y) p.2 = 0 by simp [v], add_zero,
      show (fun x ↦ deriv (fun t ↦ v (t, p.2)) x) =
        fun x ↦ ω * v (x, p.2) from funext fun x ↦ (hdv x).deriv, ((hdv p.1).const_mul ω).deriv]
    dsimp only [v]; ring
  exact ⟨by rw [hlapu]; ring, by rw [(hdu p.1).deriv]; dsimp only [u]; ring, by rw [hlapu]; ring,
    by rw [hlapu, show -(-(ω : ℂ) ^ 2 * u p) + (ω : ℂ) ^ 2 * u p = 2 * (ω : ℂ) ^ 2 * u p by ring]
       exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω)))
         (Complex.exp_ne_zero _),
    by rw [hlapv]; ring, by rw [hlapv]; ring,
    by rw [hlapv, show -(ω ^ 2 * v p) - ω ^ 2 * v p = -2 * ω ^ 2 * v p by ring]
       exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)) (Real.exp_ne_zero _)⟩

end Papers.arxiv_2207_09791
