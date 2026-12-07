module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v2), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2212_06372.LogBounds
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

/-!
# Continued-Fraction Convergents and Inhomogeneous Shift Enclosures

This module certifies continued-fraction convergents, irrationality, and residual bounds for
`Papers.arxiv_2212_06372.tauBalancing` together with `2 ^ 240`-scaled computable enclosures
for the inhomogeneous logarithmic shifts `Papers.arxiv_2212_06372.fAlphaLog` and
`Papers.arxiv_2212_06372.gTwoLog` used in the Baker--Davenport reduction for the Diophantine
equation $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
from the dyadic logarithmic enclosures in `Papers.arxiv_2212_06372.LogBounds` and Legendre's
continued-fraction criterion.

## Main declarations

* `Papers.arxiv_2212_06372.tauBalancing`, `Papers.arxiv_2212_06372.irrational_tauBalancing`,
  `Papers.arxiv_2212_06372.tauBalancing_gt`, `Papers.arxiv_2212_06372.tauBalancing_lt`:
  the irrational ratio `Real.log (3 + Real.sqrt 8) / Real.log 2` and its rational bounds.
* `Papers.arxiv_2212_06372.tauConvP8`, `Papers.arxiv_2212_06372.tauConvQ8`,
  `Papers.arxiv_2212_06372.tauConvP13`, `Papers.arxiv_2212_06372.tauConvQ13`,
  `Papers.arxiv_2212_06372.tauConvP126`, `Papers.arxiv_2212_06372.tauConvQ126`,
  `Papers.arxiv_2212_06372.tauConvP128`, `Papers.arxiv_2212_06372.tauConvQ128`,
  `Papers.arxiv_2212_06372.coprime_tauConv8`, `Papers.arxiv_2212_06372.coprime_tauConv13`,
  `Papers.arxiv_2212_06372.coprime_tauConv126`,
  `Papers.arxiv_2212_06372.coprime_tauConv128`,
  `Papers.arxiv_2212_06372.exists_convs_tauBalancing_8`,
  `Papers.arxiv_2212_06372.exists_convs_tauBalancing_13`,
  `Papers.arxiv_2212_06372.exists_convs_tauBalancing_126`,
  `Papers.arxiv_2212_06372.exists_convs_tauBalancing_128`,
  `Papers.arxiv_2212_06372.abs_tauBalancing_mul_2749_sub_lt`,
  `Papers.arxiv_2212_06372.abs_tauBalancing_mul_1908095_sub_lt`,
  `Papers.arxiv_2212_06372.abs_tauBalancing_mul_q126_sub_lt`,
  `Papers.arxiv_2212_06372.abs_tauBalancing_mul_q128_sub_lt`: continued-fraction convergents of
  `Papers.arxiv_2212_06372.tauBalancing` certified via Legendre's criterion together with sharp
  residual bounds.
* `Papers.arxiv_2212_06372.muScale`, `Papers.arxiv_2212_06372.fAlphaLog`,
  `Papers.arxiv_2212_06372.fAlphaLogLower`, `Papers.arxiv_2212_06372.fAlphaLogUpper`,
  `Papers.arxiv_2212_06372.fAlphaLog_mem_Icc`,
  `Papers.arxiv_2212_06372.fAlphaLogUpper_sub_lower_le`, `Papers.arxiv_2212_06372.gTwoLog`,
  `Papers.arxiv_2212_06372.gTwoLogLower`, `Papers.arxiv_2212_06372.gTwoLogUpper`,
  `Papers.arxiv_2212_06372.gTwoLog_mem_Icc`,
  `Papers.arxiv_2212_06372.gTwoLogUpper_sub_lower_le`: `2 ^ 240`-scaled computable enclosures for
  `Real.log (1 + (3 + Real.sqrt 8) ^ dn) / Real.log 2` and
  `Real.log (4 * Real.sqrt 2 * (2 ^ d + 1)) / Real.log 2`.

## Source correspondence

* `arXiv:2212.06372v2`, Section 3.2 (continued-fraction convergents of $\tau = \log \alpha / \log 2$
  and inhomogeneous shifts $\mu$ in Steps 1--7).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_06372

/-- The logarithmic growth ratio `Real.log (3 + Real.sqrt 8) / Real.log 2` of the balancing
sequence relative to powers of `2`. -/
noncomputable def tauBalancing : ℝ := Real.log (3 + Real.sqrt 8) / Real.log 2

/-- Definitional equation for `Papers.arxiv_2212_06372.tauBalancing`. -/
theorem tauBalancing_def : tauBalancing = Real.log (3 + Real.sqrt 8) / Real.log 2 := by rfl

private lemma tau460_mem_Icc :
    (tauL460 : ℝ) ≤ (scale460 : ℝ) * tauBalancing ∧
      (scale460 : ℝ) * tauBalancing ≤ (tauU460 : ℝ) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2L_pos : 0 < logTwoL460 := by decide
  have hl2U_pos : 0 < logTwoU460 := by decide
  have hlaL_pos : (0 : ℝ) ≤ (logAlphaL460 : ℝ) := by exact_mod_cast (by decide : 0 ≤ logAlphaL460)
  obtain ⟨hl2L, hl2U⟩ := logs460_mem_Icc.1
  obtain ⟨hlaL, hlaU⟩ := logAlpha460_mem_Icc
  rw [tauBalancing_def]
  constructor
  · have hl2U_R : (0 : ℝ) < (logTwoU460 : ℝ) := Int.cast_pos.mpr hl2U_pos
    refine (cast_ediv_le_div (a := logAlphaL460 * scale460) hl2U_pos).trans ?_
    rw [div_le_iff₀ hl2U_R, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hl2_pos]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl2U hlaL_pos, mul_le_mul_of_nonneg_right hlaL hl2U_R.le]
  · have hl2L_R : (0 : ℝ) < (logTwoL460 : ℝ) := Int.cast_pos.mpr hl2L_pos
    refine le_trans ?_ (div_le_cast_cdiv (a := logAlphaU460 * scale460) hl2L_pos)
    rw [le_div_iff₀ hl2L_R, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hl2_pos]
    push_cast
    have hla0 : (0 : ℝ) ≤ logAlphaU460 := le_trans (le_trans hlaL_pos hlaL) hlaU
    nlinarith [mul_le_mul_of_nonneg_right hlaU hl2L_R.le, mul_le_mul_of_nonneg_left hl2L hla0]

/-- Lower rational bound `2.543106 < Papers.arxiv_2212_06372.tauBalancing`. -/
theorem tauBalancing_gt : (2543106 : ℝ) / 1000000 < tauBalancing :=
  gt_div_of_scaled (a := 2543106) (b := 1000000) (by decide) (by decide)
    tau460_mem_Icc.1 (by decide)

/-- Upper rational bound `Papers.arxiv_2212_06372.tauBalancing < 2.543107`. -/
theorem tauBalancing_lt : tauBalancing < (2543107 : ℝ) / 1000000 :=
  lt_div_of_scaled (a := 2543107) (b := 1000000) (by decide) (by decide)
    tau460_mem_Icc.2 (by decide)

private lemma alpha_pow_add_beta_pow_int (n : ℕ) :
    ((2 * (alphaPowPair n).1 : ℤ) : ℝ) = (3 + Real.sqrt 8) ^ n + (3 - Real.sqrt 8) ^ n := by
  induction n with
  | zero => simp [alphaPowPair_zero]; norm_num
  | succ n ih =>
    have hconj : (3 - Real.sqrt 8) ^ n =
        ((alphaPowPair n).1 : ℝ) - ((alphaPowPair n).2 : ℝ) * Real.sqrt 2 := by
      have hab := (alphaPowPair_spec n).2.2; push_cast at ih; linarith
    have hstep : (3 - Real.sqrt 8) ^ (n + 1) =
        ((3 * (alphaPowPair n).1 + 4 * (alphaPowPair n).2 : ℤ) : ℝ) -
          ((2 * (alphaPowPair n).1 + 3 * (alphaPowPair n).2 : ℤ) : ℝ) * Real.sqrt 2 := by
      rw [pow_succ, hconj, sqrt_eight_eq]; push_cast
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      ring_nf; rw [hsq]; ring
    have hab1 := (alphaPowPair_spec (n + 1)).2.2
    simp only [alphaPowPair_succ] at hab1 ⊢
    push_cast at hab1 hstep ⊢; linarith

/-- The logarithmic ratio `tauBalancing = Real.log (3 + Real.sqrt 8) / Real.log 2` is
irrational. -/
theorem irrational_tauBalancing : Irrational tauBalancing := by
  intro ⟨q, hq⟩
  have hq_rat_pos : 0 < q := Rat.cast_pos.mp (hq.symm ▸ lt_trans (by norm_num) tauBalancing_gt)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_rat_pos
  set m : ℕ := q.num.toNat
  set n : ℕ := q.den
  have hm_pos : 0 < m := Int.pos_iff_toNat_pos.mp hnum_pos
  have hn_pos : 0 < n := q.den_pos
  have hqm : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
  have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hlog_eq : Real.log ((3 + Real.sqrt 8) ^ n) = Real.log ((2 : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow]
    have h1 : (m : ℝ) / (n : ℝ) = Real.log (3 + Real.sqrt 8) / Real.log 2 := by
      rw [← hqm, hq, tauBalancing_def]
    field_simp at h1; linarith
  have hpow_eq : (3 + Real.sqrt 8) ^ n = (2 : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  have hbeta_eq : (3 - Real.sqrt 8) ^ n = ((2 : ℝ) ^ m)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← hpow_eq, ← mul_pow, alpha_mul_beta, one_pow])
  have hint := alpha_pow_add_beta_pow_int n
  rw [hpow_eq, hbeta_eq] at hint; push_cast at hint
  set z : ℤ := 2 * (alphaPowPair n).1 - (2 : ℤ) ^ m
  have hz : (z : ℝ) = ((2 : ℝ) ^ m)⁻¹ := by push_cast [z]; linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by rw [hz]; positivity
  have hz_lt : (z : ℝ) < 1 := by
    rw [hz]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hm_pos.ne')
  have hz0 : 0 < z := Int.cast_pos.mp hz_pos
  have hz1 : z < 1 := by exact_mod_cast hz_lt
  omega

/-- Numerator `6991` of the 8th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvP8 : ℤ := 6991

/-- Denominator `2749` of the 8th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvQ8 : ℕ := 2749

/-- Numerator `4852489` of the 13th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvP13 : ℤ := 4852489

/-- Denominator `1908095` of the 13th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvQ13 : ℕ := 1908095

/-- Numerator of the 126th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvP126 : ℤ :=
  348325749555807122301250339123075903385576420643965938933577225

/-- Denominator of the 126th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvQ126 : ℕ :=
  136968599227879838585673027855131225826828054857473889497532739

/-- Numerator of the 128th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvP128 : ℤ :=
  20468012430476818428976215929964115127716583439589118510771989952

/-- Denominator of the 128th continued-fraction convergent of `tauBalancing`. -/
@[expose] def tauConvQ128 : ℕ :=
  8048428791601817657511514647930237333106873582516008565887915669

/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvP8`. -/
theorem tauConvP8_def : tauConvP8 = 6991 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvQ8`. -/
theorem tauConvQ8_def : tauConvQ8 = 2749 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvP13`. -/
theorem tauConvP13_def : tauConvP13 = 4852489 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvQ13`. -/
theorem tauConvQ13_def : tauConvQ13 = 1908095 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvP126`. -/
theorem tauConvP126_def :
    tauConvP126 = 348325749555807122301250339123075903385576420643965938933577225 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvQ126`. -/
theorem tauConvQ126_def :
    tauConvQ126 = 136968599227879838585673027855131225826828054857473889497532739 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvP128`. -/
theorem tauConvP128_def :
    tauConvP128 = 20468012430476818428976215929964115127716583439589118510771989952 := rfl
/-- Definitional equation for `Papers.arxiv_2212_06372.tauConvQ128`. -/
theorem tauConvQ128_def :
    tauConvQ128 = 8048428791601817657511514647930237333106873582516008565887915669 := rfl

/-- Coprimality of `(tauConvP8, tauConvQ8)`. -/
theorem coprime_tauConv8 : Nat.Coprime tauConvP8.natAbs tauConvQ8 := by decide
/-- Coprimality of `(tauConvP13, tauConvQ13)`. -/
theorem coprime_tauConv13 : Nat.Coprime tauConvP13.natAbs tauConvQ13 := by decide
/-- Coprimality of `(tauConvP126, tauConvQ126)`. -/
theorem coprime_tauConv126 : Nat.Coprime tauConvP126.natAbs tauConvQ126 := by decide
/-- Coprimality of `(tauConvP128, tauConvQ128)`. -/
theorem coprime_tauConv128 : Nat.Coprime tauConvP128.natAbs tauConvQ128 := by decide

private lemma abs_tauBalancing_mul_sub_le {p : ℤ} {q : ℕ} {B : ℤ}
    (hL : -B < tauL460 * (q : ℤ) - p * scale460)
    (hU : tauU460 * (q : ℤ) - p * scale460 < B) :
    |tauBalancing * (q : ℝ) - (p : ℝ)| < (B : ℝ) / (scale460 : ℝ) := by
  have hS : (0 : ℝ) < (scale460 : ℝ) := by exact_mod_cast (by decide : 0 < scale460)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  obtain ⟨htL, htU⟩ := tau460_mem_Icc
  have hLR : -(B : ℝ) < (tauL460 : ℝ) * (q : ℝ) - (p : ℝ) * (scale460 : ℝ) := by exact_mod_cast hL
  have hUR : (tauU460 : ℝ) * (q : ℝ) - (p : ℝ) * (scale460 : ℝ) < (B : ℝ) := by exact_mod_cast hU
  rw [abs_lt, ← neg_div, lt_div_iff₀ hS, div_lt_iff₀ hS]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right htL hq0],
    by linarith [mul_le_mul_of_nonneg_right htU hq0]⟩

private lemma exists_convs_tauBalancing_of_legendre {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q)
    (hL : -scale460 < 2 * (q : ℤ) * (tauL460 * (q : ℤ) - p * scale460))
    (hU : 2 * (q : ℤ) * (tauU460 * (q : ℤ) - p * scale460) < scale460) :
    ∃ n : ℕ, (GenContFract.of tauBalancing).convs n = (p : ℚ) / (q : ℚ) := by
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hdenZ : (r.den : ℤ) = (q : ℤ) := by
    simpa [r] using Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hq) (by simpa using hcop)
  have hden : r.den = q := Int.ofNat.inj hdenZ
  have hS : (0 : ℝ) < (scale460 : ℝ) := by exact_mod_cast (by decide : 0 < scale460)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨htL, htU⟩ := tau460_mem_Icc
  have hLR : -(scale460 : ℝ) <
      2 * (q : ℝ) * ((tauL460 : ℝ) * (q : ℝ) - (p : ℝ) * (scale460 : ℝ)) := by exact_mod_cast hL
  have hUR :
      2 * (q : ℝ) * ((tauU460 : ℝ) * (q : ℝ) - (p : ℝ) * (scale460 : ℝ)) < (scale460 : ℝ) := by
    exact_mod_cast hU
  have hmidL := mul_le_mul_of_nonneg_right htL hqR.le
  have hmidU := mul_le_mul_of_nonneg_right htU hqR.le
  have habs_q : 2 * (q : ℝ) * |tauBalancing * (q : ℝ) - (p : ℝ)| < 1 := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ)), ← abs_mul, abs_lt]
    exact ⟨by nlinarith, by nlinarith⟩
  have habs_rat : |tauBalancing - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [hden, show (r : ℝ) = (p : ℝ) / (q : ℝ) by simp [r],
      show tauBalancing - (p : ℝ) / (q : ℝ) = (tauBalancing * (q : ℝ) - (p : ℝ)) / (q : ℝ) by
        field_simp,
      abs_div, abs_of_pos hqR, div_lt_div_iff₀ hqR (by positivity)]
    nlinarith
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat habs_rat
  exact ⟨n, by simpa [r] using hn⟩

/-- Certification that `6991 / 2749` is a continued-fraction convergent of `tauBalancing`. -/
theorem exists_convs_tauBalancing_8 :
    ∃ n : ℕ, (GenContFract.of tauBalancing).convs n = (tauConvP8 : ℚ) / (tauConvQ8 : ℚ) :=
  exists_convs_tauBalancing_of_legendre (by decide) coprime_tauConv8 (by decide) (by decide)

/-- Certification that `4852489 / 1908095` is a continued-fraction convergent of
`tauBalancing`. -/
theorem exists_convs_tauBalancing_13 :
    ∃ n : ℕ, (GenContFract.of tauBalancing).convs n = (tauConvP13 : ℚ) / (tauConvQ13 : ℚ) :=
  exists_convs_tauBalancing_of_legendre (by decide) coprime_tauConv13 (by decide) (by decide)

/-- Certification that `tauConvP126 / tauConvQ126` is a continued-fraction convergent of
`tauBalancing`. -/
theorem exists_convs_tauBalancing_126 :
    ∃ n : ℕ, (GenContFract.of tauBalancing).convs n = (tauConvP126 : ℚ) / (tauConvQ126 : ℚ) :=
  exists_convs_tauBalancing_of_legendre (by decide) coprime_tauConv126 (by decide) (by decide)

/-- Certification that `tauConvP128 / tauConvQ128` is a continued-fraction convergent of
`tauBalancing`. -/
theorem exists_convs_tauBalancing_128 :
    ∃ n : ℕ, (GenContFract.of tauBalancing).convs n = (tauConvP128 : ℚ) / (tauConvQ128 : ℚ) :=
  exists_convs_tauBalancing_of_legendre (by decide) coprime_tauConv128 (by decide) (by decide)

private lemma abs_tauBalancing_mul_sub_lt_rat {p a b : ℤ} {q : ℕ} (hb : 0 < b)
    (hL : -((a * scale460) / b) < tauL460 * (q : ℤ) - p * scale460)
    (hU : tauU460 * (q : ℤ) - p * scale460 < (a * scale460) / b) :
    |tauBalancing * (q : ℝ) - (p : ℝ)| < (a : ℝ) / (b : ℝ) := by
  have hS : (0 : ℝ) < (scale460 : ℝ) := by exact_mod_cast (by decide : 0 < scale460)
  have hB := cast_ediv_le_div (a := a * scale460) hb
  refine (abs_tauBalancing_mul_sub_le hL hU).trans_le ?_
  rw [div_le_iff₀ hS, div_mul_eq_mul_div, le_div_iff₀ (Int.cast_pos.mpr hb)]
  rw [le_div_iff₀ (Int.cast_pos.mpr hb)] at hB
  push_cast at hB; linarith

/-- Sharp rational residual bound `|tauBalancing * 2749 - 6991| < 61 / 1000000`. -/
theorem abs_tauBalancing_mul_2749_sub_lt :
    |tauBalancing * 2749 - 6991| < 61 / 1000000 := by
  simpa using abs_tauBalancing_mul_sub_lt_rat (p := 6991) (q := 2749) (a := 61) (b := 1000000)
    (by decide) (by decide) (by decide)

/-- Sharp rational residual bound `|tauBalancing * 1908095 - 4852489| < 6 / 100000000`. -/
theorem abs_tauBalancing_mul_1908095_sub_lt :
    |tauBalancing * 1908095 - 4852489| < 6 / 100000000 := by
  simpa using abs_tauBalancing_mul_sub_lt_rat (p := 4852489) (q := 1908095) (a := 6)
    (b := 100000000) (by decide) (by decide) (by decide)

private lemma abs_tauBalancing_mul_sub_lt_scaled {p a b : ℤ} {q : ℕ} (hb : 0 < b)
    (hL : -((a * scale460) / (b * (79 * (10 : ℤ) ^ 58))) < tauL460 * (q : ℤ) - p * scale460)
    (hU : tauU460 * (q : ℤ) - p * scale460 < (a * scale460) / (b * (79 * (10 : ℤ) ^ 58))) :
    (79 : ℝ) * 10 ^ 58 * |tauBalancing * (q : ℝ) - (p : ℝ)| < (a : ℝ) / (b : ℝ) := by
  have hM : (0 : ℤ) < 79 * (10 : ℤ) ^ 58 := by decide
  have hMR : ((79 * (10 : ℤ) ^ 58 : ℤ) : ℝ) = (79 : ℝ) * 10 ^ 58 := by push_cast; norm_num
  have h := abs_tauBalancing_mul_sub_lt_rat (p := p) (q := q) (a := a)
    (b := b * (79 * (10 : ℤ) ^ 58)) (mul_pos hb hM) hL hU
  have hpos : (0 : ℝ) < (79 : ℝ) * 10 ^ 58 := by positivity
  calc (79 : ℝ) * 10 ^ 58 * |tauBalancing * (q : ℝ) - (p : ℝ)|
      < (79 : ℝ) * 10 ^ 58 * ((a : ℝ) / ((b * (79 * (10 : ℤ) ^ 58) : ℤ) : ℝ)) :=
        mul_lt_mul_of_pos_left h hpos
    _ = (a : ℝ) / (b : ℝ) := by
        rw [Int.cast_mul, hMR]
        have hb0 : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
        field_simp

/-- Sharp scaled residual bound
`79 * 10 ^ 58 * |tauBalancing * tauConvQ126 - tauConvP126| < 3 / 10000`. -/
theorem abs_tauBalancing_mul_q126_sub_lt :
    (79 : ℝ) * 10 ^ 58 * |tauBalancing * (tauConvQ126 : ℝ) - (tauConvP126 : ℝ)| < 3 / 10000 := by
  simpa using abs_tauBalancing_mul_sub_lt_scaled (p := tauConvP126) (q := tauConvQ126)
    (a := 3) (b := 10000) (by decide) (by decide) (by decide)

/-- Sharp scaled residual bound
`79 * 10 ^ 58 * |tauBalancing * tauConvQ128 - tauConvP128| < 5 / 100000`. -/
theorem abs_tauBalancing_mul_q128_sub_lt :
    (79 : ℝ) * 10 ^ 58 * |tauBalancing * (tauConvQ128 : ℝ) - (tauConvP128 : ℝ)| < 5 / 100000 := by
  simpa using abs_tauBalancing_mul_sub_lt_scaled (p := tauConvP128) (q := tauConvQ128)
    (a := 5) (b := 100000) (by decide) (by decide) (by decide)

/-! ### `2 ^ 240`-scaled computable enclosures for `fAlphaLog` and `gTwoLog` -/

/-- Dyadic scale `2 ^ 240` for inhomogeneous Baker--Davenport shift enclosures. -/
@[expose] def muScale : ℤ := (2 : ℤ) ^ 120 * (2 : ℤ) ^ 120

/-- Definitional equation for `Papers.arxiv_2212_06372.muScale`. -/
theorem muScale_def : muScale = (2 : ℤ) ^ 120 * (2 : ℤ) ^ 120 := rfl

/-- Logarithmic family `Real.log (1 + (3 + Real.sqrt 8) ^ dn) / Real.log 2` entering the
Baker--Davenport inhomogeneous terms for balancing-index gaps `dn = n₁ - n₂`. -/
noncomputable def fAlphaLog (dn : ℕ) : ℝ :=
  Real.log (1 + (3 + Real.sqrt 8) ^ dn) / Real.log 2

/-- Definitional equation for `Papers.arxiv_2212_06372.fAlphaLog`. -/
theorem fAlphaLog_def (dn : ℕ) :
    fAlphaLog dn = Real.log (1 + (3 + Real.sqrt 8) ^ dn) / Real.log 2 := by rfl

/-- Value `fAlphaLog 0 = 1`. -/
@[scoped simp]
theorem fAlphaLog_zero : fAlphaLog 0 = 1 := by
  rw [fAlphaLog_def, pow_zero, one_add_one_eq_two, div_self (Real.log_pos (by norm_num)).ne']

/-- Logarithmic family `Real.log (4 * Real.sqrt 2 * (2 ^ d + 1)) / Real.log 2` entering the
Baker--Davenport inhomogeneous terms for two-power exponent gaps `d = a₁ - a₂`. -/
noncomputable def gTwoLog (d : ℕ) : ℝ :=
  Real.log (4 * Real.sqrt 2 * (2 ^ d + 1)) / Real.log 2

/-- Definitional equation for `Papers.arxiv_2212_06372.gTwoLog`. -/
theorem gTwoLog_def (d : ℕ) :
    gTwoLog d = Real.log (4 * Real.sqrt 2 * (2 ^ d + 1)) / Real.log 2 := by rfl

/-- Value `gTwoLog 0 = 7 / 2`. -/
@[scoped simp]
theorem gTwoLog_zero : gTwoLog 0 = 7 / 2 := by
  rw [gTwoLog_def, pow_zero,
    show (4 * Real.sqrt 2 * (1 + 1) : ℝ) = (4 * Real.sqrt 2) * 2 by ring,
    Real.log_mul (by positivity) (by positivity), log_four_mul_sqrt_two_eq]
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp; ring

/-- Computable `muScale`-scaled lower bound on `fAlphaLog dn`. -/
@[expose] def fAlphaLogLower (dn : ℕ) : ℤ :=
  match dn with
  | 0 => muScale
  | 1 => (3 * muScale + (logAlphaL256 * muScale) / logTwoU256) / 2
  | 2 => muScale + ((logThreeL256 + logAlphaL256) * muScale) / logTwoU256
  | 3 => (3 * muScale + ((2 * logFiveL256 + 3 * logAlphaL256) * muScale) / logTwoU256) / 2
  | 4 => muScale + ((logSeventeenL256 + 2 * logAlphaL256) * muScale) / logTwoU256
  | dn =>
    let ab := alphaPowPair dn
    let pU := (2 * ab.1 + 1) * scale256 + 2 * ab.2 * sqrtTwoU256
    let N := max 1 (50 / dn + 2)
    let remL := artanhLower scale256 pU scale256 N
    (((dn : ℤ) * logAlphaL256 + remL) * muScale) / logTwoU256

/-- Computable `muScale`-scaled upper bound on `fAlphaLog dn`. -/
@[expose] def fAlphaLogUpper (dn : ℕ) : ℤ :=
  match dn with
  | 0 => muScale
  | 1 => cdiv (3 * muScale + cdiv (logAlphaU256 * muScale) logTwoL256) 2
  | 2 => muScale + cdiv ((logThreeU256 + logAlphaU256) * muScale) logTwoL256
  | 3 => cdiv (3 * muScale + cdiv ((2 * logFiveU256 + 3 * logAlphaU256) * muScale)
      logTwoL256) 2
  | 4 => muScale + cdiv ((logSeventeenU256 + 2 * logAlphaU256) * muScale) logTwoL256
  | dn =>
    let ab := alphaPowPair dn
    let pL := (2 * ab.1 + 1) * scale256 + 2 * ab.2 * sqrtTwoL256
    let N := max 1 (50 / dn + 2)
    let remU := artanhUpper scale256 pL scale256 N
    cdiv (((dn : ℤ) * logAlphaU256 + remU) * muScale) logTwoL256

/-- Computable `muScale`-scaled lower bound on `gTwoLog d`. -/
@[expose] def gTwoLogLower (d : ℕ) : ℤ :=
  let halfMu := muScale / 2
  match d with
  | 0 => 7 * halfMu
  | 1 => 5 * halfMu + (logThreeL256 * muScale) / logTwoU256
  | 2 => 5 * halfMu + (logFiveL256 * muScale) / logTwoU256
  | 3 => 5 * halfMu + (2 * logThreeL256 * muScale) / logTwoU256
  | 4 => 5 * halfMu + (logSeventeenL256 * muScale) / logTwoU256
  | d =>
    let m : ℤ := (2 : ℤ) ^ (d + 1) + 1
    let N := max 1 (245 / (2 * d) + 2)
    let remL := artanhLower scale256 m 1 N
    (5 + 2 * (d : ℤ)) * halfMu + (remL * muScale) / logTwoU256

/-- Computable `muScale`-scaled upper bound on `gTwoLog d`. -/
@[expose] def gTwoLogUpper (d : ℕ) : ℤ :=
  let halfMu := muScale / 2
  match d with
  | 0 => 7 * halfMu
  | 1 => 5 * halfMu + cdiv (logThreeU256 * muScale) logTwoL256
  | 2 => 5 * halfMu + cdiv (logFiveU256 * muScale) logTwoL256
  | 3 => 5 * halfMu + cdiv (2 * logThreeU256 * muScale) logTwoL256
  | 4 => 5 * halfMu + cdiv (logSeventeenU256 * muScale) logTwoL256
  | d =>
    let m : ℤ := (2 : ℤ) ^ (d + 1) + 1
    let N := max 1 (245 / (2 * d) + 2)
    let remU := artanhUpper scale256 m 1 N
    (5 + 2 * (d : ℤ)) * halfMu + cdiv (remU * muScale) logTwoL256

private lemma ratio_log2_enclosure (x : ℝ) {xL xU : ℤ} (hx0 : 0 ≤ xL)
    (hxL : (xL : ℝ) ≤ (scale256 : ℝ) * x) (hxU : (scale256 : ℝ) * x ≤ (xU : ℝ)) :
    (((xL * muScale) / logTwoU256 : ℤ) : ℝ) ≤ (muScale : ℝ) * (x / Real.log 2) ∧
      (muScale : ℝ) * (x / Real.log 2) ≤ (cdiv (xU * muScale) logTwoL256 : ℝ) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2L_pos : 0 < logTwoL256 := by decide
  have hl2U_pos : 0 < logTwoU256 := by decide
  have hl2L_R : (0 : ℝ) < (logTwoL256 : ℝ) := Int.cast_pos.mpr hl2L_pos
  have hl2U_R : (0 : ℝ) < (logTwoU256 : ℝ) := Int.cast_pos.mpr hl2U_pos
  have hmu : (0 : ℝ) < (muScale : ℝ) := by exact_mod_cast (by decide : 0 < muScale)
  have hS : (0 : ℝ) < (scale256 : ℝ) := by exact_mod_cast (by decide : 0 < scale256)
  have hx0R : (0 : ℝ) ≤ (xL : ℝ) := by exact_mod_cast hx0
  obtain ⟨hl2L, hl2U⟩ := logTwo256_mem_Icc
  have hxU0 : (0 : ℝ) ≤ (xU : ℝ) := le_trans (le_trans hx0R hxL) hxU
  constructor
  · refine (cast_ediv_le_div hl2U_pos).trans ?_
    rw [div_le_iff₀ hl2U_R, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hl2_pos]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hl2U hx0R
    have h2 := mul_le_mul_of_nonneg_right hxL hl2U_R.le
    have h3 : (scale256 : ℝ) * ((xL : ℝ) * Real.log 2) ≤
        (scale256 : ℝ) * (x * (logTwoU256 : ℝ)) := by linarith
    have h4 := le_of_mul_le_mul_left h3 hS
    nlinarith
  · refine le_trans ?_ (div_le_cast_cdiv hl2L_pos)
    rw [le_div_iff₀ hl2L_R, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hl2_pos]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hxU hl2L_R.le
    have h2 := mul_le_mul_of_nonneg_left hl2L hxU0
    have h3 : (scale256 : ℝ) * (x * (logTwoL256 : ℝ)) ≤
        (scale256 : ℝ) * ((xU : ℝ) * Real.log 2) := by linarith
    have h4 := le_of_mul_le_mul_left h3 hS
    nlinarith

private lemma fAlphaLog_identities :
    (2 * fAlphaLog 1 = 3 + Real.log (3 + Real.sqrt 8) / Real.log 2) ∧
      (fAlphaLog 2 = 1 + (Real.log 3 + Real.log (3 + Real.sqrt 8)) / Real.log 2) ∧
      (2 * fAlphaLog 3 = 3 + (2 * Real.log 5 + 3 * Real.log (3 + Real.sqrt 8)) / Real.log 2) ∧
      (fAlphaLog 4 = 1 + (Real.log 17 + 2 * Real.log (3 + Real.sqrt 8)) / Real.log 2) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fAlphaLog_def, pow_one]
    have hlog := congrArg Real.log (show (1 + (3 + Real.sqrt 8)) ^ 2 =
        (2 : ℝ) ^ 3 * (3 + Real.sqrt 8) by rw [sqrt_eight_eq]; ring_nf; rw [hsq2]; ring)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog; field_simp; linarith
  · rw [fAlphaLog_def, show 1 + (3 + Real.sqrt 8) ^ 2 = 2 * 3 * (3 + Real.sqrt 8) by
      rw [sqrt_eight_eq]; ring_nf; rw [hsq2]; ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    field_simp; ring
  · rw [fAlphaLog_def]
    have hab3 := (alphaPowPair_spec 3).2.2
    simp only [alphaPowPair_succ, alphaPowPair_zero] at hab3
    push_cast at hab3
    have hlog := congrArg Real.log (show (1 + (3 + Real.sqrt 8) ^ 3) ^ 2 =
        (2 : ℝ) ^ 3 * (5 : ℝ) ^ 2 * (3 + Real.sqrt 8) ^ 3 by
      rw [← hab3]; ring_nf; rw [hsq2]; ring)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    push_cast at hlog; field_simp; linarith
  · rw [fAlphaLog_def]
    have hab4 := (alphaPowPair_spec 4).2.2; have hab2 := (alphaPowPair_spec 2).2.2
    simp only [alphaPowPair_succ, alphaPowPair_zero] at hab4 hab2
    push_cast at hab4 hab2
    rw [show 1 + (3 + Real.sqrt 8) ^ 4 = 2 * 17 * (3 + Real.sqrt 8) ^ 2 by
      rw [← hab4, ← hab2]; ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; field_simp; ring

/-- Certified `muScale`-scaled enclosure of `fAlphaLog dn` for every `dn : ℕ`. -/
theorem fAlphaLog_mem_Icc (dn : ℕ) :
    (fAlphaLogLower dn : ℝ) / (muScale : ℝ) ≤ fAlphaLog dn ∧
      fAlphaLog dn ≤ (fAlphaLogUpper dn : ℝ) / (muScale : ℝ) := by
  have hmu : (0 : ℝ) < (muScale : ℝ) := by exact_mod_cast (by decide : 0 < muScale)
  rw [div_le_iff₀ hmu, le_div_iff₀ hmu]
  obtain ⟨h1, h2, h3, h4⟩ := fAlphaLog_identities
  obtain ⟨_, hl3, hl5, hl17⟩ := logs256_mem_Icc
  have hla := logAlpha256_mem_Icc
  match dn with
  | 0 => simp [fAlphaLogLower, fAlphaLogUpper]
  | 1 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log (3 + Real.sqrt 8))
      (by decide : 0 ≤ logAlphaL256) hla.1 hla.2
    simp only [fAlphaLogLower, fAlphaLogUpper]
    have hdL := cast_ediv_le_div (a := 3 * muScale + (logAlphaL256 * muScale) / logTwoU256)
      (by decide : (0 : ℤ) < 2)
    have hdU := div_le_cast_cdiv
      (a := 3 * muScale + cdiv (logAlphaU256 * muScale) logTwoL256) (by decide : (0 : ℤ) < 2)
    push_cast at hdL hdU
    have hf1 : 2 * (fAlphaLog 1 * (muScale : ℝ)) =
        3 * (muScale : ℝ) + (muScale : ℝ) * (Real.log (3 + Real.sqrt 8) / Real.log 2) := by
      calc 2 * (fAlphaLog 1 * (muScale : ℝ))
          = (2 * fAlphaLog 1) * (muScale : ℝ) := by ring
        _ = (3 + Real.log (3 + Real.sqrt 8) / Real.log 2) * (muScale : ℝ) := by rw [h1]
        _ = 3 * (muScale : ℝ) + (muScale : ℝ) * (Real.log (3 + Real.sqrt 8) / Real.log 2) := by
            ring
    exact ⟨by linarith, by linarith⟩
  | 2 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log 3 + Real.log (3 + Real.sqrt 8))
      (xL := logThreeL256 + logAlphaL256) (xU := logThreeU256 + logAlphaU256) (by decide)
      (by push_cast; linarith [hl3.1, hla.1]) (by push_cast; linarith [hl3.2, hla.2])
    simp only [fAlphaLogLower, fAlphaLogUpper, Int.cast_add]; rw [h2]
    exact ⟨by linarith, by linarith⟩
  | 3 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (2 * Real.log 5 + 3 * Real.log (3 + Real.sqrt 8))
      (xL := 2 * logFiveL256 + 3 * logAlphaL256) (xU := 2 * logFiveU256 + 3 * logAlphaU256)
      (by decide) (by push_cast; linarith [hl5.1, hla.1]) (by push_cast; linarith [hl5.2, hla.2])
    simp only [fAlphaLogLower, fAlphaLogUpper]
    have hdL := cast_ediv_le_div
      (a := 3 * muScale + ((2 * logFiveL256 + 3 * logAlphaL256) * muScale) / logTwoU256)
      (by decide : (0 : ℤ) < 2)
    have hdU := div_le_cast_cdiv
      (a := 3 * muScale + cdiv ((2 * logFiveU256 + 3 * logAlphaU256) * muScale) logTwoL256)
      (by decide : (0 : ℤ) < 2)
    push_cast at hdL hdU
    have hf3 : 2 * (fAlphaLog 3 * (muScale : ℝ)) = 3 * (muScale : ℝ) +
        (muScale : ℝ) * ((2 * Real.log 5 + 3 * Real.log (3 + Real.sqrt 8)) / Real.log 2) := by
      calc 2 * (fAlphaLog 3 * (muScale : ℝ))
          = (2 * fAlphaLog 3) * (muScale : ℝ) := by ring
        _ = (3 + (2 * Real.log 5 + 3 * Real.log (3 + Real.sqrt 8)) / Real.log 2) *
            (muScale : ℝ) := by rw [h3]
        _ = 3 * (muScale : ℝ) +
            (muScale : ℝ) * ((2 * Real.log 5 + 3 * Real.log (3 + Real.sqrt 8)) / Real.log 2) := by
            ring
    exact ⟨by linarith, by linarith⟩
  | 4 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log 17 + 2 * Real.log (3 + Real.sqrt 8))
      (xL := logSeventeenL256 + 2 * logAlphaL256) (xU := logSeventeenU256 + 2 * logAlphaU256)
      (by decide) (by push_cast; linarith [hl17.1, hla.1]) (by push_cast; linarith [hl17.2, hla.2])
    simp only [fAlphaLogLower, fAlphaLogUpper, Int.cast_add]; rw [h4]
    exact ⟨by linarith, by linarith⟩
  | k + 5 =>
    simp only [fAlphaLogLower, fAlphaLogUpper, fAlphaLog_def]
    let dn' := k + 5
    have hS : 0 < scale256 := by decide
    have hSR : (0 : ℝ) < (scale256 : ℝ) := Int.cast_pos.mpr hS
    let N := max 1 (50 / dn' + 2)
    have hb := log_one_add_beta_pow_mem_Icc hS hS sqrtTwo256_mem_Icc
      (by decide : 0 ≤ sqrtTwoL256) dn' N
    dsimp only at hb
    rw [div_le_iff₀ hSR, le_div_iff₀ hSR, mul_comm (Real.log _) (scale256 : ℝ)] at hb
    obtain ⟨ha_spec, hb_spec, _⟩ := alphaPowPair_spec dn'
    let pU := (2 * (alphaPowPair dn').1 + 1) * scale256 + 2 * (alphaPowPair dn').2 * sqrtTwoU256
    let pL := (2 * (alphaPowPair dn').1 + 1) * scale256 + 2 * (alphaPowPair dn').2 * sqrtTwoL256
    have hpU_pos : 0 < pU := by
      have : 0 ≤ 2 * (alphaPowPair dn').2 * sqrtTwoU256 :=
        mul_nonneg (by omega) (by decide : 0 ≤ sqrtTwoU256)
      nlinarith
    have hx0 : 0 ≤ (dn' : ℤ) * logAlphaL256 + artanhLower scale256 pU scale256 N :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg dn') (by decide : 0 ≤ logAlphaL256))
        (artanhLower_nonneg hS.le hpU_pos hS N)
    have hbeta_pos : 0 < 3 - Real.sqrt 8 := by
      have : 0 < 3 + Real.sqrt 8 := by positivity
      nlinarith [alpha_mul_beta]
    have hsplit : Real.log (1 + (3 + Real.sqrt 8) ^ dn') =
        (dn' : ℝ) * Real.log (3 + Real.sqrt 8) + Real.log (1 + (3 - Real.sqrt 8) ^ dn') := by
      rw [show 1 + (3 + Real.sqrt 8) ^ dn' =
          (3 + Real.sqrt 8) ^ dn' * (1 + (3 - Real.sqrt 8) ^ dn') by
        rw [mul_add, mul_one, ← mul_pow, alpha_mul_beta, one_pow, add_comm],
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hdn_nonneg : (0 : ℝ) ≤ (dn' : ℝ) := Nat.cast_nonneg dn'
    have hdnL := mul_le_mul_of_nonneg_left hla.1 hdn_nonneg
    have hdnU := mul_le_mul_of_nonneg_left hla.2 hdn_nonneg
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log (1 + (3 + Real.sqrt 8) ^ dn'))
      (xL := (dn' : ℤ) * logAlphaL256 + artanhLower scale256 pU scale256 N)
      (xU := (dn' : ℤ) * logAlphaU256 + artanhUpper scale256 pL scale256 N) hx0
      (by rw [hsplit]; push_cast; linarith [hb.1])
      (by rw [hsplit]; push_cast; linarith [hb.2])
    exact ⟨by linarith, by linarith⟩

/-- Width bound `fAlphaLogUpper dn - fAlphaLogLower dn ≤ 16` for `dn ≤ 100`. -/
theorem fAlphaLogUpper_sub_lower_le {dn : ℕ} (hdn : dn ≤ 100) :
    fAlphaLogUpper dn - fAlphaLogLower dn ≤ 16 := by
  have hcert : checkTree (fun k ↦ decide (fAlphaLogUpper k - fAlphaLogLower k ≤ 16))
      7 0 101 = true := by decide
  exact of_decide_eq_true (of_checkTree_true hcert (by decide) (Nat.zero_le dn) (by omega))

/-- Certified `muScale`-scaled enclosure of `gTwoLog d` for every `d : ℕ`. -/
theorem gTwoLog_mem_Icc (d : ℕ) :
    (gTwoLogLower d : ℝ) / (muScale : ℝ) ≤ gTwoLog d ∧
      gTwoLog d ≤ (gTwoLogUpper d : ℝ) / (muScale : ℝ) := by
  have hmu : (0 : ℝ) < (muScale : ℝ) := by exact_mod_cast (by decide : 0 < muScale)
  have hhalf : ((muScale / 2 : ℤ) : ℝ) = (muScale : ℝ) / 2 := by
    have hR : 2 * ((muScale / 2 : ℤ) : ℝ) = (muScale : ℝ) := by
      exact_mod_cast (by decide : 2 * (muScale / 2) = muScale)
    linarith
  have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hg_base : ∀ n : ℕ, gTwoLog n = 5 / 2 + Real.log ((2 : ℝ) ^ n + 1) / Real.log 2 := fun n ↦ by
    rw [gTwoLog_def, Real.log_mul (by positivity) (by positivity), log_four_mul_sqrt_two_eq]
    field_simp
  rw [div_le_iff₀ hmu, le_div_iff₀ hmu]
  obtain ⟨_, hl3, hl5, hl17⟩ := logs256_mem_Icc
  match d with
  | 0 =>
    simp only [gTwoLogLower, gTwoLogUpper, gTwoLog_zero, Int.cast_mul, Int.cast_ofNat, hhalf]
    exact ⟨by linarith, by linarith⟩
  | 1 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log 3) (by decide : 0 ≤ logThreeL256)
      hl3.1 hl3.2
    simp only [gTwoLogLower, gTwoLogUpper, hg_base 1,
      show Real.log ((2 : ℝ) ^ 1 + 1) = Real.log 3 by norm_num, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, hhalf]
    exact ⟨by linarith, by linarith⟩
  | 2 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log 5) (by decide : 0 ≤ logFiveL256)
      hl5.1 hl5.2
    simp only [gTwoLogLower, gTwoLogUpper, hg_base 2,
      show Real.log ((2 : ℝ) ^ 2 + 1) = Real.log 5 by norm_num, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, hhalf]
    exact ⟨by linarith, by linarith⟩
  | 3 =>
    have hd3 : Real.log ((2 : ℝ) ^ 3 + 1) = 2 * Real.log 3 := by
      rw [show ((2 : ℝ) ^ 3 + 1) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (2 * Real.log 3) (xL := 2 * logThreeL256)
      (xU := 2 * logThreeU256) (by decide) (by push_cast; linarith [hl3.1])
      (by push_cast; linarith [hl3.2])
    simp only [gTwoLogLower, gTwoLogUpper, hg_base 3, hd3, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, hhalf]
    exact ⟨by linarith, by linarith⟩
  | 4 =>
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure (Real.log 17) (by decide : 0 ≤ logSeventeenL256)
      hl17.1 hl17.2
    simp only [gTwoLogLower, gTwoLogUpper, hg_base 4,
      show Real.log ((2 : ℝ) ^ 4 + 1) = Real.log 17 by norm_num, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, hhalf]
    exact ⟨by linarith, by linarith⟩
  | k + 5 =>
    simp only [gTwoLogLower, gTwoLogUpper]
    let d' := k + 5
    let m : ℤ := (2 : ℤ) ^ (d' + 1) + 1
    let N := max 1 (245 / (2 * d') + 2)
    have hS : 0 < scale256 := by decide
    have hSR : (0 : ℝ) < (scale256 : ℝ) := Int.cast_pos.mpr hS
    have hm_gt1 : (1 : ℤ) < m := by
      change (1 : ℤ) < (2 : ℤ) ^ (d' + 1) + 1
      linarith [one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := d' + 1)]
    have hb := artanh_rat_mem_Icc hS (by decide : (0 : ℤ) < 1) hm_gt1 N
    rw [div_le_iff₀ hSR, le_div_iff₀ hSR, mul_comm (Real.log _) (scale256 : ℝ)] at hb
    have hremL_0 : 0 ≤ artanhLower scale256 m 1 N :=
      artanhLower_nonneg hS.le (lt_trans (by decide) hm_gt1) (by decide) N
    obtain ⟨hrL, hrU⟩ := ratio_log2_enclosure
      (Real.log (((m : ℝ) + ((1 : ℤ) : ℝ)) / ((m : ℝ) - ((1 : ℤ) : ℝ)))) hremL_0 hb.1 hb.2
    have hsplit : gTwoLog d' = (5 + 2 * (d' : ℝ)) / 2 +
        Real.log (((m : ℝ) + ((1 : ℤ) : ℝ)) / ((m : ℝ) - ((1 : ℤ) : ℝ))) / Real.log 2 := by
      rw [hg_base d']
      have hmR : (m : ℝ) = 2 * (2 : ℝ) ^ d' + 1 := by
        change (((2 : ℤ) ^ (d' + 1) + 1 : ℤ) : ℝ) = _; push_cast; rw [pow_succ]; ring
      have hrat : (2 : ℝ) ^ d' + 1 =
          (2 : ℝ) ^ d' * (((m : ℝ) + ((1 : ℤ) : ℝ)) / ((m : ℝ) - ((1 : ℤ) : ℝ))) := by
        rw [show (m : ℝ) - ((1 : ℤ) : ℝ) = 2 * (2 : ℝ) ^ d' by rw [hmR]; push_cast; ring,
          show (m : ℝ) + ((1 : ℤ) : ℝ) = 2 * ((2 : ℝ) ^ d' + 1) by rw [hmR]; push_cast; ring]
        have h2d_ne : (2 : ℝ) ^ d' ≠ 0 := by positivity
        field_simp
      have hfrac_pos : 0 < ((m : ℝ) + ((1 : ℤ) : ℝ)) / ((m : ℝ) - ((1 : ℤ) : ℝ)) :=
        div_pos (by exact_mod_cast (by linarith : 0 < m + 1))
          (by exact_mod_cast sub_pos.mpr hm_gt1)
      rw [hrat, Real.log_mul (by positivity) hfrac_pos.ne', Real.log_pow]
      field_simp; ring
    have hlin : (5 + 2 * (d' : ℝ)) / 2 * (muScale : ℝ) =
        (((5 + 2 * ((k + 5 : ℕ) : ℤ)) * (muScale / 2) : ℤ) : ℝ) := by
      rw [Int.cast_mul, hhalf]
      change (5 + 2 * ((k + 5 : ℕ) : ℝ)) / 2 * (muScale : ℝ) = _; push_cast; ring
    rw [show gTwoLog (k + 5) = _ from hsplit, add_mul ((5 + 2 * (d' : ℝ)) / 2), hlin,
      mul_comm (Real.log _ / Real.log 2) (muScale : ℝ)]
    exact ⟨(Int.cast_add _ _).trans_le (add_le_add_right hrL _),
      (add_le_add_right hrU _).trans_eq (Int.cast_add _ _).symm⟩

/-- Width bound `gTwoLogUpper d - gTwoLogLower d ≤ 4` for `d ≤ 225`. -/
theorem gTwoLogUpper_sub_lower_le {d : ℕ} (hd : d ≤ 225) :
    gTwoLogUpper d - gTwoLogLower d ≤ 4 := by
  have hcert : checkTree (fun k ↦ decide (gTwoLogUpper k - gTwoLogLower k ≤ 4))
      8 0 226 = true := by decide
  exact of_decide_eq_true (of_checkTree_true hcert (by decide) (Nat.zero_le d) (by omega))

end Papers.arxiv_2212_06372
