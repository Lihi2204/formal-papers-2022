module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Roth's Theorem implies a Weakened Version of the ABC Conjecture
   for Special Cases", arXiv:2208.14354 (v1), https://arxiv.org/abs/2208.14354. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14354.BombieriVanDerPoorten
import PaperLib.NumberTheory.Diophantine.ExplicitAbc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Theorems: `√[3]{2}` Hit Criterion, General `WNEABC`, and Table 1 Witnesses

Main results of Section 3 and the Table 1 / Reyssat records of Section 2 of Sibbertsen,
Müller, Lampert, and Taktikos (`arXiv:2208.14354v1`), proved under standard Lean axioms.

## Main declarations

* `cubeRootTwo_isSecondQualityAbcHit_of_partQuot_gt_six`, `cubeRootTwo_partQuot_nine`,
  `cubeRootTwo_hit_at_eight`: second-quality ABC hit criterion `b_{n+1} > 6` for `2 ^ (1 / 3)`
  and verification of the hit at `n = 8` (`b₉ = 8`).
* `cubeRootTwo_wneabc_zero_of_bounded_partQuot`, `cubeRootTwo_wneabc`: `ε = 0` bound under
  bounded partial quotients and unconditional `WNEABCForRoot 3 2`.
* `two_le_of_not_pow`, `wneabcForRoot_of_irrational`, `maintheorem`,
  `maintheorem_resultingTriple`: general `WNEABC` theorem for resulting equations of `k ^ (1 / s)`
  and its triple-product consequence.
* `reyssat_printed_eq_false`, `reyssat_true_eq`, `reyssat_isAbcHit`, `reyssat_convergent_three`,
  `bonse_printed_eq_false`, `bonse_true_eq`, `deWeger_true_eq`: Table 1 equations, Reyssat's
  `5`-th root convergent, and printed-equation verification checks.

## Source correspondence

* `main.tex:230-231, 250-256`: Reyssat's hit from `109 ^ (1 / 5)` and
  Table 1 ABC equations (Reyssat, Bonse, De Weger).
* `main.tex:273-275, 460-462`: general `WNEABC` theorem for `k ^ (1 / s)`.
* `main.tex:340-377`: second-quality ABC hit criterion `b_{n+1} > 6` for `2 ^ (1 / 3)`.
* `main.tex:381-458`: `WNEABC` proof for `2 ^ (1 / 3)`.

## Formalization notes

* `main.tex:230, 251`: Prints `2 + 23^5 = 9^5 * 109`; the true Reyssat identity is
  `2 + 9^5 * 109 = 23^5` (`reyssat_printed_eq_false`, `reyssat_true_eq`).
* `main.tex:252`: Omits the final prime factor `* 85813163` in Bonse's equation
  (`bonse_printed_eq_false`, `bonse_true_eq`).
* `main.tex:345`: Assumes `d_n > 0` while writing `p_n^3` in the numerator of the second quality;
  the criterion `b_{n+1} > 6 → IsSecondQualityAbcHit 3 2 n` holds for both signs of `d_n`.
-/

public section

namespace Papers.arxiv_2208_14354

open Filter GenContFract

/-! ### Helper Lemmas for Continued Fractions and Resulting Equations -/

private theorem rootVal_bounds_of_pow {s k : ℕ} (hs : 1 ≤ s) {lo hi : ℚ}
    (hlo_pos : (0 : ℚ) < lo) (hhi_pos : (0 : ℚ) < hi)
    (hlo : lo ^ s < (k : ℚ)) (hhi : (k : ℚ) < hi ^ s) :
    (lo : ℝ) < rootVal s k ∧ rootVal s k < (hi : ℝ) := by
  have hk_pos : 0 < k := by
    have hq : (0 : ℚ) < (k : ℚ) := lt_trans (pow_pos hlo_pos s) hlo
    exact_mod_cast hq
  have hα_pos : 0 < rootVal s k := by rw [rootVal_def]; positivity
  have hαs : (rootVal s k) ^ s = (k : ℝ) := rootVal_pow_self hs
  have hloR : ((lo : ℝ)) ^ s < (k : ℝ) := by exact_mod_cast hlo
  have hhiR : (k : ℝ) < ((hi : ℝ)) ^ s := by exact_mod_cast hhi
  have hhi_posR : (0 : ℝ) < (hi : ℝ) := by exact_mod_cast hhi_pos
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [pow_le_pow_left₀ hα_pos.le hle s]
  · by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ hhi_posR.le hge s]

private theorem stream_zero_of_bounds {ξ : ℝ} {lo hi : ℚ} {b : ℤ}
    (hlo : (lo : ℝ) < ξ) (hhi : ξ < (hi : ℝ))
    (hb_lo : (b : ℚ) ≤ lo) (hb_hi : hi ≤ (b : ℚ) + 1) :
    IntFractPair.stream ξ 0 = some ⟨b, ξ - b⟩ ∧
      ((lo - b : ℚ) : ℝ) < ξ - b ∧ ξ - b < ((hi - b : ℚ) : ℝ) := by
  have hblo : (b : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hb_lo
  have hbhi : (hi : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hb_hi
  have hfl : ⌊ξ⌋ = b := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hstream : IntFractPair.stream ξ 0 = some ⟨b, ξ - b⟩ := by
    rw [IntFractPair.stream_zero, IntFractPair.of, Int.fract, hfl]
  refine ⟨hstream, ?_, ?_⟩ <;> · push_cast; linarith

private theorem stream_succ_of_bounds {ξ : ℝ} {n : ℕ} {b : ℤ} {fr : ℝ} {lo hi : ℚ}
    (hstream : IntFractPair.stream ξ n = some ⟨b, fr⟩)
    (hlo_pos : (0 : ℚ) < lo) (hlo : (lo : ℝ) < fr) (hhi : fr < (hi : ℝ))
    {b' : ℤ} (hb_lo : (b' : ℚ) ≤ hi⁻¹) (hb_hi : lo⁻¹ ≤ (b' : ℚ) + 1) :
    IntFractPair.stream ξ (n + 1) = some ⟨b', fr⁻¹ - b'⟩ ∧
      ((hi⁻¹ - b' : ℚ) : ℝ) < fr⁻¹ - b' ∧ fr⁻¹ - b' < ((lo⁻¹ - b' : ℚ) : ℝ) := by
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo_pos
  have hfr_pos : 0 < fr := hloR.trans hlo
  have hhi_inv : (hi : ℝ)⁻¹ < fr⁻¹ := inv_strictAnti₀ hfr_pos hhi
  have hlo_inv : fr⁻¹ < (lo : ℝ)⁻¹ := inv_strictAnti₀ hloR hlo
  have hblo : (b' : ℝ) ≤ (hi : ℝ)⁻¹ := by exact_mod_cast hb_lo
  have hbhi : (lo : ℝ)⁻¹ ≤ (b' : ℝ) + 1 := by exact_mod_cast hb_hi
  have hfl : ⌊fr⁻¹⌋ = b' := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hnext : IntFractPair.stream ξ (n + 1) = some ⟨b', fr⁻¹ - b'⟩ := by
    rw [IntFractPair.stream_succ_of_some hstream hfr_pos.ne', IntFractPair.of, Int.fract, hfl]
  refine ⟨hnext, ?_, ?_⟩ <;> · push_cast; linarith

private theorem convNum_zero_of_stream {ξ : ℝ} {b : ℤ} {fr : ℝ}
    (h0 : IntFractPair.stream ξ 0 = some ⟨b, fr⟩) : convNum ξ 0 = b := by
  have hof : IntFractPair.of ξ = ⟨b, fr⟩ := by
    rw [IntFractPair.stream_zero] at h0
    exact Option.some.inj h0
  have hfl : ⌊ξ⌋ = b := by
    change (IntFractPair.of ξ).b = b
    rw [hof]
  have hR : (convNum ξ 0 : ℝ) = (b : ℝ) := by
    rw [convNum_def, Real.num_convergent, zeroth_num_eq_h, of_h_eq_floor, hfl]
  exact_mod_cast hR

private theorem convDen_zero_eq (ξ : ℝ) : convDen ξ 0 = 1 := by
  have hR : (convDen ξ 0 : ℝ) = 1 := by
    rw [convDen_def, Real.den_convergent, zeroth_den_eq_one]
  exact_mod_cast hR

private theorem convNum_one_of_stream {ξ : ℝ} {b : ℤ} {fr : ℝ}
    (h1 : IntFractPair.stream ξ 1 = some ⟨b, fr⟩) :
    convNum ξ 1 = b * convNum ξ 0 + 1 := by
  have hs0 : (GenContFract.of ξ).s.get? 0 = some ⟨1, (b : ℝ)⟩ := by
    simpa using get?_of_eq_some_of_succ_get?_intFractPair_stream h1
  have hR : (convNum ξ 1 : ℝ) = (b : ℝ) * (convNum ξ 0 : ℝ) + 1 := by
    rw [convNum_def, Real.num_convergent, first_num_eq hs0, convNum_def, Real.num_convergent,
      zeroth_num_eq_h]
  exact_mod_cast hR

private theorem convDen_one_of_stream {ξ : ℝ} {b : ℕ} {fr : ℝ}
    (h1 : IntFractPair.stream ξ 1 = some ⟨(b : ℤ), fr⟩) : convDen ξ 1 = b := by
  have hs0 : (GenContFract.of ξ).s.get? 0 = some ⟨1, ((b : ℤ) : ℝ)⟩ := by
    simpa using get?_of_eq_some_of_succ_get?_intFractPair_stream h1
  have hR : (convDen ξ 1 : ℝ) = (b : ℝ) := by
    rw [convDen_def, Real.den_convergent, first_den_eq hs0, Int.cast_natCast]
  exact_mod_cast hR

private theorem convNum_succ_succ_of_stream {ξ : ℝ} {m : ℕ} {b : ℤ} {fr : ℝ}
    (hm : IntFractPair.stream ξ (m + 2) = some ⟨b, fr⟩) :
    convNum ξ (m + 2) = b * convNum ξ (m + 1) + convNum ξ m := by
  have hs : (GenContFract.of ξ).s.get? (m + 1) = some ⟨1, (b : ℝ)⟩ := by
    simpa using get?_of_eq_some_of_succ_get?_intFractPair_stream hm
  have hr := nums_recurrence (g := GenContFract.of ξ) hs rfl rfl
  dsimp only at hr
  rw [← Real.num_convergent, ← Real.num_convergent, ← Real.num_convergent,
    ← convNum_def, ← convNum_def, ← convNum_def, one_mul] at hr
  exact_mod_cast hr

private theorem convDen_succ_succ_of_stream {ξ : ℝ} {m : ℕ} {b : ℕ} {fr : ℝ}
    (hm : IntFractPair.stream ξ (m + 2) = some ⟨(b : ℤ), fr⟩) :
    convDen ξ (m + 2) = b * convDen ξ (m + 1) + convDen ξ m := by
  have hs : (GenContFract.of ξ).s.get? (m + 1) = some ⟨1, ((b : ℤ) : ℝ)⟩ := by
    simpa using get?_of_eq_some_of_succ_get?_intFractPair_stream hm
  have hr := dens_recurrence (g := GenContFract.of ξ) hs rfl rfl
  dsimp only at hr
  rw [← Real.den_convergent, ← Real.den_convergent, ← Real.den_convergent,
    ← convDen_def, ← convDen_def, ← convDen_def, one_mul, Int.cast_natCast] at hr
  exact_mod_cast hr

private theorem partQuot_of_stream {ξ : ℝ} {n : ℕ} {b : ℕ} {fr : ℝ}
    (hn : IntFractPair.stream ξ n = some ⟨(b : ℤ), fr⟩) : partQuot ξ n = b := by
  rw [partQuot_def, hn]
  simp only [Option.map_some, Option.getD_some, Int.toNat_natCast]

private theorem convNum_natAbs_eq {s k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((convNum (rootVal s k) n).natAbs : ℝ) = (convNum (rootVal s k) n : ℝ) := by
  have hp1 : (1 : ℤ) ≤ convNum (rootVal s k) n :=
    one_le_convNum_of_one_le (one_le_rootVal hk) n
  have hZ : ((convNum (rootVal s k) n).natAbs : ℤ) = convNum (rootVal s k) n :=
    Int.natAbs_of_nonneg (by omega)
  rw [← Int.cast_natCast, hZ]

private theorem resultingBaseProd_cast_eq {s k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (resultingBaseProd s k n : ℝ) =
      (k : ℝ) * (convNum (rootVal s k) n : ℝ) * (convDen (rootVal s k) n : ℝ) *
        |(discriminantTerm s k n : ℝ)| := by
  have hd_abs : ((discriminantTerm s k n).natAbs : ℝ) = |(discriminantTerm s k n : ℝ)| := by
    rcases le_or_gt 0 (discriminantTerm s k n) with hd | hd
    · have hZ : ((discriminantTerm s k n).natAbs : ℤ) = discriminantTerm s k n :=
        Int.natAbs_of_nonneg hd
      rw [← Int.cast_natCast, hZ, abs_of_nonneg (by exact_mod_cast hd)]
    · have hZ : ((discriminantTerm s k n).natAbs : ℤ) = -discriminantTerm s k n := by omega
      rw [← Int.cast_natCast, hZ, Int.cast_neg, abs_of_neg (by exact_mod_cast hd)]
  rw [resultingBaseProd_def]
  push_cast
  rw [hd_abs, convNum_natAbs_eq (by omega) n]
  ring

private theorem resultingSum_le_mul_convNum_pow {s k : ℕ} (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) :
    (resultingSum s k n : ℝ) ≤ (k : ℝ) * (convNum (rootVal s k) n : ℝ) ^ s := by
  have hle : (convDen (rootVal s k) n : ℝ) ≤ (convNum (rootVal s k) n : ℝ) := by
    exact_mod_cast convDen_le_convNum_of_one_le hirr (one_le_rootVal (by omega)) n
  have hp1 : (1 : ℤ) ≤ convNum (rootVal s k) n :=
    one_le_convNum_of_one_le (one_le_rootVal (by omega)) n
  have hq0 : (0 : ℝ) ≤ (convDen (rootVal s k) n : ℝ) := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (convNum (rootVal s k) n : ℝ) := by exact_mod_cast (by omega :
    0 ≤ convNum (rootVal s k) n)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  rw [resultingSum_def]
  split_ifs
  · push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hle s) (by positivity)
  · push_cast
    rw [convNum_natAbs_eq (by omega) n]
    exact le_mul_of_one_le_left (pow_nonneg hp0 s) hk1

/-! ### `√[3]{2}` ABC Hit Criterion (`main.tex:340-377`) -/

/-- Any convergent of `2 ^ (1 / 3)` with next partial quotient `b_{n+1} > 6` yields an ABC hit
with respect to the second quality. -/
theorem cubeRootTwo_isSecondQualityAbcHit_of_partQuot_gt_six {n : ℕ}
    (hb : 6 < partQuot (rootVal 3 2) (n + 1)) : IsSecondQualityAbcHit 3 2 n := by
  have hirr := cubeRootTwo_irrational
  have hq_pos : (0 : ℝ) < (convDen (rootVal 3 2) n : ℝ) := by
    exact_mod_cast convDen_pos (rootVal 3 2) n
  have hp1 : (1 : ℤ) ≤ convNum (rootVal 3 2) n :=
    one_le_convNum_of_one_le (one_le_rootVal (by decide)) n
  have hp_pos : (0 : ℝ) < (convNum (rootVal 3 2) n : ℝ) := by exact_mod_cast (by omega :
    0 < convNum (rootVal 3 2) n)
  have hd_ne : discriminantTerm 3 2 n ≠ 0 := discriminantTerm_ne_zero (by decide) hirr n
  have hd_pos : 0 < |(discriminantTerm 3 2 n : ℝ)| := abs_pos.mpr (by exact_mod_cast hd_ne)
  have hbR : (6 : ℝ) < (partQuot (rootVal 3 2) (n + 1) : ℝ) := by exact_mod_cast hb
  have hlt := hbR.trans_le (cubeRootTwo_partQuot_le n)
  rw [lt_div_iff₀ (mul_pos hq_pos hd_pos)] at hlt
  have hbase_lt_cube : (resultingBaseProd 3 2 n : ℝ) < (convNum (rootVal 3 2) n : ℝ) ^ 3 := by
    have hbase := resultingBaseProd_cast_eq (s := 3) (k := 2) (by decide) n
    rw [Nat.cast_ofNat] at hbase
    nlinarith
  have hcube_le_sum : (convNum (rootVal 3 2) n : ℝ) ^ 3 ≤ (resultingSum 3 2 n : ℝ) := by
    rw [resultingSum_def]
    split_ifs with hpos
    · have hlt_d : (convNum (rootVal 3 2) n : ℝ) ^ 3 <
          2 * (convDen (rootVal 3 2) n : ℝ) ^ 3 := by
        rw [discriminantTerm_def] at hpos
        have hposR : (0 : ℝ) <
            (2 : ℤ) * (convDen (rootVal 3 2) n : ℤ) ^ 3 - (convNum (rootVal 3 2) n) ^ 3 := by
          exact_mod_cast hpos
        push_cast at hposR
        linarith
      push_cast
      exact hlt_d.le
    · push_cast
      rw [convNum_natAbs_eq (by decide) n]
  have hbase_lt_sum : (resultingBaseProd 3 2 n : ℝ) < (resultingSum 3 2 n : ℝ) :=
    hbase_lt_cube.trans_le hcube_le_sum
  have hbase2 : 2 ≤ resultingBaseProd 3 2 n :=
    two_le_resultingBaseProd (by decide) (by decide) hirr n
  have hbase_pos : (0 : ℝ) < (resultingBaseProd 3 2 n : ℝ) := by exact_mod_cast (by omega :
    0 < resultingBaseProd 3 2 n)
  have hlog_base_pos : 0 < Real.log (resultingBaseProd 3 2 n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < resultingBaseProd 3 2 n))
  rw [isSecondQualityAbcHit_iff, secondQuality_def, one_lt_div hlog_base_pos]
  exact Real.log_lt_log hbase_pos hbase_lt_sum

private theorem cubeRootTwo_fine_bounds :
    ((6064 / 4813 : ℚ) : ℝ) < rootVal 3 2 ∧ rootVal 3 2 < ((5429 / 4309 : ℚ) : ℝ) :=
  rootVal_bounds_of_pow (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The `9`-th partial quotient of `2 ^ (1 / 3)` equals `8`. -/
theorem cubeRootTwo_partQuot_nine : partQuot (rootVal 3 2) 9 = 8 := by
  obtain ⟨hlo, hhi⟩ := cubeRootTwo_fine_bounds
  obtain ⟨h0, hlo0, hhi0⟩ :=
    stream_zero_of_bounds hlo hhi (b := 1) (by norm_num) (by norm_num)
  obtain ⟨h1, hlo1, hhi1⟩ :=
    stream_succ_of_bounds h0 (by norm_num) hlo0 hhi0 (b' := 3) (by norm_num) (by norm_num)
  obtain ⟨h2, hlo2, hhi2⟩ :=
    stream_succ_of_bounds h1 (by norm_num) hlo1 hhi1 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h3, hlo3, hhi3⟩ :=
    stream_succ_of_bounds h2 (by norm_num) hlo2 hhi2 (b' := 5) (by norm_num) (by norm_num)
  obtain ⟨h4, hlo4, hhi4⟩ :=
    stream_succ_of_bounds h3 (by norm_num) hlo3 hhi3 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h5, hlo5, hhi5⟩ :=
    stream_succ_of_bounds h4 (by norm_num) hlo4 hhi4 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h6, hlo6, hhi6⟩ :=
    stream_succ_of_bounds h5 (by norm_num) hlo5 hhi5 (b' := 4) (by norm_num) (by norm_num)
  obtain ⟨h7, hlo7, hhi7⟩ :=
    stream_succ_of_bounds h6 (by norm_num) hlo6 hhi6 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h8, hlo8, hhi8⟩ :=
    stream_succ_of_bounds h7 (by norm_num) hlo7 hhi7 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h9, _, _⟩ :=
    stream_succ_of_bounds h8 (by norm_num) hlo8 hhi8 (b' := 8) (by norm_num) (by norm_num)
  exact partQuot_of_stream h9

/-- The `8`-th convergent of `2 ^ (1 / 3)` yields a second-quality ABC hit. -/
theorem cubeRootTwo_hit_at_eight : IsSecondQualityAbcHit 3 2 8 :=
  cubeRootTwo_isSecondQualityAbcHit_of_partQuot_gt_six
    (by rw [cubeRootTwo_partQuot_nine]; decide)

/-! ### `√[3]{2}` WNEABC (`main.tex:381-458`, ) -/

/-- Under the hypothetical assumption that the partial quotients of `2 ^ (1 / 3)` are bounded,
`WNEABC` holds for all resulting equations of `2 ^ (1 / 3)` already at `ε = 0`. -/
theorem cubeRootTwo_wneabc_zero_of_bounded_partQuot
    (hb : ∃ K : ℕ, ∀ n : ℕ, partQuot (rootVal 3 2) (n + 1) ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, (resultingSum 3 2 n : ℝ) < L * (resultingBaseProd 3 2 n : ℝ) := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨((K : ℝ) + 2) / 3, by positivity, fun n ↦ ?_⟩
  have hirr := cubeRootTwo_irrational
  have hq_pos : (0 : ℝ) < (convDen (rootVal 3 2) n : ℝ) := by
    exact_mod_cast convDen_pos (rootVal 3 2) n
  have hp1 : (1 : ℤ) ≤ convNum (rootVal 3 2) n :=
    one_le_convNum_of_one_le (one_le_rootVal (by decide)) n
  have hp_pos : (0 : ℝ) < (convNum (rootVal 3 2) n : ℝ) := by exact_mod_cast (by omega :
    0 < convNum (rootVal 3 2) n)
  have hd_ne : discriminantTerm 3 2 n ≠ 0 := discriminantTerm_ne_zero (by decide) hirr n
  have hd_pos : 0 < |(discriminantTerm 3 2 n : ℝ)| := abs_pos.mpr (by exact_mod_cast hd_ne)
  have hK_le : (partQuot (rootVal 3 2) (n + 1) : ℝ) + 2 ≤ (K : ℝ) + 2 := by
    have hKn : (partQuot (rootVal 3 2) (n + 1) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK n
    linarith
  have hlt := (cubeRootTwo_three_mul_sq_div_lt_add_two n).trans_le hK_le
  rw [div_lt_iff₀ (mul_pos hq_pos hd_pos)] at hlt
  have hmul : 6 * (convNum (rootVal 3 2) n : ℝ) ^ 3 <
      ((K : ℝ) + 2) * (resultingBaseProd 3 2 n : ℝ) := by
    have hbase := resultingBaseProd_cast_eq (s := 3) (k := 2) (by decide) n
    rw [Nat.cast_ofNat] at hbase
    have h1 := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * (convNum (rootVal 3 2) n : ℝ))
    calc 6 * (convNum (rootVal 3 2) n : ℝ) ^ 3
      _ = 3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 * (2 * (convNum (rootVal 3 2) n : ℝ)) := by ring
      _ < ((K : ℝ) + 2) * ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) *
          (2 * (convNum (rootVal 3 2) n : ℝ)) := h1
      _ = ((K : ℝ) + 2) * (resultingBaseProd 3 2 n : ℝ) := by rw [hbase]; ring
  have hsum := resultingSum_le_mul_convNum_pow (s := 3) (k := 2) (by decide) hirr n
  rw [Nat.cast_ofNat] at hsum
  calc (resultingSum 3 2 n : ℝ) ≤ 2 * (convNum (rootVal 3 2) n : ℝ) ^ 3 := hsum
    _ = (1 / 3 : ℝ) * (6 * (convNum (rootVal 3 2) n : ℝ) ^ 3) := by ring
    _ < (1 / 3 : ℝ) * (((K : ℝ) + 2) * (resultingBaseProd 3 2 n : ℝ)) := by gcongr
    _ = ((K : ℝ) + 2) / 3 * (resultingBaseProd 3 2 n : ℝ) := by ring

private theorem cubeRootTwo_sq_div_add_two_ge (n : ℕ) :
    (1 / 5 : ℝ) ≤
      (convNum (rootVal 3 2) n : ℝ) ^ 2 / ((partQuot (rootVal 3 2) (n + 1) : ℝ) + 2) := by
  have hirr := cubeRootTwo_irrational
  have hq1 : (1 : ℝ) ≤ (convDen (rootVal 3 2) n : ℝ) := by
    exact_mod_cast convDen_pos (rootVal 3 2) n
  have hp1 : (1 : ℤ) ≤ convNum (rootVal 3 2) n :=
    one_le_convNum_of_one_le (one_le_rootVal (by decide)) n
  have hp_ge : (1 : ℝ) ≤ (convNum (rootVal 3 2) n : ℝ) := by exact_mod_cast hp1
  have hd_ne : discriminantTerm 3 2 n ≠ 0 := discriminantTerm_ne_zero (by decide) hirr n
  have hd1 : (1 : ℝ) ≤ |(discriminantTerm 3 2 n : ℝ)| := by
    have : (1 : ℤ) ≤ |(discriminantTerm 3 2 n)| := Int.one_le_abs hd_ne
    exact_mod_cast this
  have hqd : (1 : ℝ) ≤ (convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)| :=
    one_le_mul_of_one_le_of_one_le hq1 hd1
  have hb_le : (partQuot (rootVal 3 2) (n + 1) : ℝ) ≤ 3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 := by
    refine (cubeRootTwo_partQuot_le n).trans ?_
    exact div_le_self (by positivity) hqd
  have hp2 : (1 : ℝ) ≤ (convNum (rootVal 3 2) n : ℝ) ^ 2 := one_le_pow₀ hp_ge
  have hden_le : (partQuot (rootVal 3 2) (n + 1) : ℝ) + 2 ≤
      5 * (convNum (rootVal 3 2) n : ℝ) ^ 2 := by linarith
  have hb_pos : 0 < (partQuot (rootVal 3 2) (n + 1) : ℝ) + 2 := by positivity
  rw [le_div_iff₀ hb_pos]
  linarith

/-- `WNEABC` holds for all resulting equations of `2 ^ (1 / 3)`. -/
theorem cubeRootTwo_wneabc : WNEABCForRoot 3 2 := by
  rw [wneabcForRoot_iff]
  intro ε hε
  have hirr := cubeRootTwo_irrational
  have halg := cubeRootTwo_isAlgebraic
  obtain ⟨K₀, hK₀, hroth⟩ :=
    roth_ratio_add_two_bounded_below halg hirr (one_le_rootVal (s := 3) (k := 2) (by decide)) hε
  set c : ℝ := (6 : ℝ) ^ (1 + ε) * K₀ * (1 / 5 : ℝ) ^ ε
  have hc_pos : 0 < c := by positivity
  refine ⟨2 / c, by positivity, (wneabcForRootAt_iff 3 2 ε (2 / c)).mpr fun n ↦ ?_⟩
  have hq_posR : (0 : ℝ) < (convDen (rootVal 3 2) n : ℝ) := by
    exact_mod_cast convDen_pos (rootVal 3 2) n
  have hp1 : (1 : ℤ) ≤ convNum (rootVal 3 2) n :=
    one_le_convNum_of_one_le (one_le_rootVal (by decide)) n
  have hp_posR : (0 : ℝ) < (convNum (rootVal 3 2) n : ℝ) := by
    exact_mod_cast (by omega : 0 < convNum (rootVal 3 2) n)
  have hd_ne : discriminantTerm 3 2 n ≠ 0 := discriminantTerm_ne_zero (by decide) hirr n
  have hd_posR : 0 < |(discriminantTerm 3 2 n : ℝ)| := abs_pos.mpr (by exact_mod_cast hd_ne)
  set p : ℝ := (convNum (rootVal 3 2) n : ℝ)
  set q : ℝ := (convDen (rootVal 3 2) n : ℝ)
  set d : ℝ := (discriminantTerm 3 2 n : ℝ)
  set b₁ : ℝ := (partQuot (rootVal 3 2) (n + 1) : ℝ)
  have hq_pos : 0 < q := hq_posR
  have hp_pos : 0 < p := hp_posR
  have hd_pos : 0 < |d| := hd_posR
  have hb_pos : 0 < b₁ + 2 := by positivity
  have h3p := cubeRootTwo_three_mul_sq_div_lt_add_two n
  change 3 * p ^ 2 / (q * |d|) < b₁ + 2 at h3p
  have hqd_gt : 3 * p ^ 2 / (b₁ + 2) < q * |d| := by
    rw [div_lt_iff₀ hb_pos]
    rw [div_lt_iff₀ (mul_pos hq_pos hd_pos)] at h3p
    linarith
  have hbase_eq : (resultingBaseProd 3 2 n : ℝ) = 2 * p * (q * |d|) := by
    have h := resultingBaseProd_cast_eq (s := 3) (k := 2) (by decide) n
    rw [Nat.cast_ofNat] at h
    dsimp only [p, q, d]
    linarith
  have hbase_gt : 6 * p ^ 3 / (b₁ + 2) < (resultingBaseProd 3 2 n : ℝ) := by
    rw [hbase_eq]
    have hmul := mul_lt_mul_of_pos_left hqd_gt (by positivity : 0 < 2 * p)
    calc 6 * p ^ 3 / (b₁ + 2) = 2 * p * (3 * p ^ 2 / (b₁ + 2)) := by ring
      _ < 2 * p * (q * |d|) := hmul
  have hrpow_lt : (6 * p ^ 3 / (b₁ + 2)) ^ (1 + ε) <
      (resultingBaseProd 3 2 n : ℝ) ^ (1 + ε) :=
    Real.rpow_lt_rpow (by positivity) hbase_gt (by linarith)
  have hfac : (6 * p ^ 3 / (b₁ + 2)) ^ (1 + ε) =
      (6 : ℝ) ^ (1 + ε) * p ^ 3 * (p ^ ε / (b₁ + 2)) * (p ^ 2 / (b₁ + 2)) ^ ε := by
    have hsplit1 : 6 * p ^ 3 / (b₁ + 2) = 6 * (p ^ 3 / (b₁ + 2)) := by ring
    have hsplit2 : p ^ 3 / (b₁ + 2) = p * (p ^ 2 / (b₁ + 2)) := by ring
    rw [hsplit1, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_add (by positivity : 0 < p ^ 3 / (b₁ + 2)) 1 ε, Real.rpow_one,
      hsplit2, Real.mul_rpow hp_pos.le (by positivity)]
    ring
  have hr1 : K₀ ≤ p ^ ε / (b₁ + 2) := hroth n
  have hr2 : (1 / 5 : ℝ) ^ ε ≤ (p ^ 2 / (b₁ + 2)) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (cubeRootTwo_sq_div_add_two_ge n) hε.le
  have hc_le : c * p ^ 3 ≤ (6 * p ^ 3 / (b₁ + 2)) ^ (1 + ε) := by
    rw [hfac]
    have hmul1 : K₀ * (1 / 5 : ℝ) ^ ε ≤ (p ^ ε / (b₁ + 2)) * (p ^ 2 / (b₁ + 2)) ^ ε :=
      mul_le_mul hr1 hr2 (by positivity) (by positivity)
    calc c * p ^ 3 = ((6 : ℝ) ^ (1 + ε) * p ^ 3) * (K₀ * (1 / 5 : ℝ) ^ ε) := by
          dsimp only [c]; ring
      _ ≤ ((6 : ℝ) ^ (1 + ε) * p ^ 3) * ((p ^ ε / (b₁ + 2)) * (p ^ 2 / (b₁ + 2)) ^ ε) :=
          mul_le_mul_of_nonneg_left hmul1 (by positivity)
      _ = (6 : ℝ) ^ (1 + ε) * p ^ 3 * (p ^ ε / (b₁ + 2)) * (p ^ 2 / (b₁ + 2)) ^ ε := by ring
  have hsum := resultingSum_le_mul_convNum_pow (s := 3) (k := 2) (by decide) hirr n
  rw [Nat.cast_ofNat] at hsum
  have hlt_main : 2 * p ^ 3 < (2 / c) * (resultingBaseProd 3 2 n : ℝ) ^ (1 + ε) := by
    calc 2 * p ^ 3 = (2 / c) * (c * p ^ 3) := by field_simp [hc_pos.ne']
      _ < (2 / c) * (resultingBaseProd 3 2 n : ℝ) ^ (1 + ε) :=
          mul_lt_mul_of_pos_left (hc_le.trans_lt hrpow_lt) (by positivity)
  exact hsum.trans_lt hlt_main

/-! ### General `maintheorem` (`main.tex:273-275, 460-462`) -/

/-- If `2 ≤ s` and `k` is not an `s`-th power of a natural number, then `2 ≤ k`. -/
theorem two_le_of_not_pow {s k : ℕ} (hs : 2 ≤ s) (hnot : ¬ ∃ m : ℕ, m ^ s = k) : 2 ≤ k := by
  by_contra! hk
  interval_cases k
  · exact hnot ⟨0, Nat.zero_pow (by omega)⟩
  · exact hnot ⟨1, one_pow s⟩

/-- `WNEABC` holds for all resulting equations of `k ^ (1 / s)` whenever `2 ≤ s`, `2 ≤ k`, and
`k ^ (1 / s)` is irrational. -/
theorem wneabcForRoot_of_irrational {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) : WNEABCForRoot s k := by
  rw [wneabcForRoot_iff]
  intro ε hε
  have hs1 : 1 ≤ s := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨C, hC, hbv⟩ := bombieri_van_der_poorten_rootVal_bound hs hk hirr
  set δ : ℝ := (s : ℝ) * ε / (1 + ε)
  have hδ : 0 < δ := by positivity
  obtain ⟨K₀, hK₀, hroth⟩ :=
    roth_ratio_bounded_below (rootVal_isAlgebraic hs1) hirr (one_le_rootVal hk1) hδ
  set A : ℝ := (s : ℝ) * (k : ℝ) / (3 + C)
  have hA : 0 < A := by positivity
  set c : ℝ := (A * K₀) ^ (1 + ε)
  have hc : 0 < c := by positivity
  refine ⟨(k : ℝ) / c, by positivity, (wneabcForRootAt_iff s k ε ((k : ℝ) / c)).mpr fun n ↦ ?_⟩
  have hq1R : (1 : ℝ) ≤ (convDen (rootVal s k) n : ℝ) := by
    exact_mod_cast convDen_pos (rootVal s k) n
  have hp1 : (1 : ℤ) ≤ convNum (rootVal s k) n :=
    one_le_convNum_of_one_le (one_le_rootVal hk1) n
  have hp_posR : (0 : ℝ) < (convNum (rootVal s k) n : ℝ) := by
    exact_mod_cast (by omega : 0 < convNum (rootVal s k) n)
  have hd_ne : discriminantTerm s k n ≠ 0 := discriminantTerm_ne_zero hs1 hirr n
  have hd_posR : 0 < |(discriminantTerm s k n : ℝ)| := abs_pos.mpr (by exact_mod_cast hd_ne)
  have hb1R : (1 : ℝ) ≤ (partQuot (rootVal s k) (n + 1) : ℝ) := by
    exact_mod_cast partQuot_succ_pos hirr n
  have hprevR : (prevConvDen (rootVal s k) n : ℝ) ≤ (convDen (rootVal s k) n : ℝ) := by
    exact_mod_cast prevConvDen_le_convDen (rootVal s k) n
  set p : ℝ := (convNum (rootVal s k) n : ℝ)
  set q : ℝ := (convDen (rootVal s k) n : ℝ)
  set q' : ℝ := (prevConvDen (rootVal s k) n : ℝ)
  set d : ℝ := (discriminantTerm s k n : ℝ)
  set α₁ : ℝ := completeQuot (rootVal s k) (n + 1)
  set b₁ : ℝ := (partQuot (rootVal s k) (n + 1) : ℝ)
  have hq1 : 1 ≤ q := hq1R
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := hp_posR
  have hd_pos : 0 < |d| := hd_posR
  have hb1 : 1 ≤ b₁ := hb1R
  have hb_pos : 0 < b₁ := by linarith
  have hcq_lt : α₁ < b₁ + 1 := completeQuot_succ_lt_partQuot_succ_add_one hirr n
  have hq'q : q' / q ≤ 1 := (div_le_one hq_pos).mpr hprevR
  have hCq : C / q ^ 2 ≤ C := div_le_self hC.le (one_le_pow₀ hq1)
  have hbv_n : (s : ℝ) * p ^ (s - 1) / (q * |d|) ≤ α₁ + q' / q + C / q ^ 2 := by
    have h1 := (abs_sub_le_iff.mp (hbv n)).2
    dsimp only [p, q, q', d, α₁]
    linarith
  have hupper : (s : ℝ) * p ^ (s - 1) / (q * |d|) < (3 + C) * b₁ := by
    calc (s : ℝ) * p ^ (s - 1) / (q * |d|)
      _ ≤ α₁ + q' / q + C / q ^ 2 := hbv_n
      _ < (b₁ + 1) + 1 + C := by linarith
      _ ≤ (b₁ + b₁) + b₁ + C * b₁ := by
          gcongr
          exact le_mul_of_one_le_right hC.le hb1
      _ = (3 + C) * b₁ := by ring
  have hqd_gt : ((s : ℝ) / (3 + C)) * (p ^ (s - 1) / b₁) < q * |d| := by
    rw [div_lt_iff₀ (mul_pos hq_pos hd_pos)] at hupper
    have hdiv_eq : ((s : ℝ) / (3 + C)) * (p ^ (s - 1) / b₁) =
        ((s : ℝ) * p ^ (s - 1)) / ((3 + C) * b₁) := by field_simp
    rw [hdiv_eq, div_lt_iff₀ (by positivity)]
    linarith
  have hp_pow_eq : p * p ^ (s - 1) = p ^ s := by
    rw [← pow_succ']
    congr 1
    omega
  have hbase_gt : A * (p ^ s / b₁) < (resultingBaseProd s k n : ℝ) := by
    have hbase := resultingBaseProd_cast_eq (s := s) hk n
    have hmul := mul_lt_mul_of_pos_left hqd_gt (by positivity : 0 < (k : ℝ) * p)
    calc A * (p ^ s / b₁)
      _ = (k : ℝ) * (p * p ^ (s - 1)) * ((s : ℝ) / (3 + C)) / b₁ := by
          rw [hp_pow_eq]; dsimp only [A]; ring
      _ = (k : ℝ) * p * (((s : ℝ) / (3 + C)) * (p ^ (s - 1) / b₁)) := by ring
      _ < (k : ℝ) * p * (q * |d|) := hmul
      _ = (resultingBaseProd s k n : ℝ) := by
          dsimp only [p, q, d]; rw [hbase]; ring
  have hrpow_lt : (A * (p ^ s / b₁)) ^ (1 + ε) < (resultingBaseProd s k n : ℝ) ^ (1 + ε) :=
    Real.rpow_lt_rpow (by positivity) hbase_gt (by linarith)
  have hpow_id : (p ^ s / b₁) ^ (1 + ε) = p ^ s * (p ^ δ / b₁) ^ (1 + ε) := by
    have h1ε : (1 + ε : ℝ) ≠ 0 := by linarith
    have hδ_mul : δ * (1 + ε) = (s : ℝ) * ε := by
      dsimp only [δ]; field_simp [h1ε]
    calc (p ^ s / b₁) ^ (1 + ε)
      _ = (p ^ (s : ℝ)) ^ (1 + ε) / b₁ ^ (1 + ε) := by
          rw [Real.div_rpow (by positivity) hb_pos.le, Real.rpow_natCast]
      _ = p ^ ((s : ℝ) * (1 + ε)) / b₁ ^ (1 + ε) := by
          rw [← Real.rpow_mul hp_pos.le]
      _ = (p ^ (s : ℝ) * p ^ ((s : ℝ) * ε)) / b₁ ^ (1 + ε) := by
          rw [← Real.rpow_add hp_pos, show (s : ℝ) + (s : ℝ) * ε = (s : ℝ) * (1 + ε) by ring]
      _ = p ^ s * ((p ^ δ) ^ (1 + ε) / b₁ ^ (1 + ε)) := by
          rw [← Real.rpow_mul hp_pos.le, hδ_mul, Real.rpow_natCast]; ring
      _ = p ^ s * (p ^ δ / b₁) ^ (1 + ε) := by
          rw [← Real.div_rpow (by positivity) hb_pos.le]
  have hr_le : K₀ ^ (1 + ε) ≤ (p ^ δ / b₁) ^ (1 + ε) :=
    Real.rpow_le_rpow hK₀.le (hroth n) (by linarith)
  have hc_le : c * p ^ s ≤ (A * (p ^ s / b₁)) ^ (1 + ε) := by
    rw [Real.mul_rpow hA.le (by positivity), hpow_id]
    calc c * p ^ s = A ^ (1 + ε) * (p ^ s * K₀ ^ (1 + ε)) := by
          dsimp only [c]; rw [Real.mul_rpow hA.le hK₀.le]; ring
      _ ≤ A ^ (1 + ε) * (p ^ s * (p ^ δ / b₁) ^ (1 + ε)) := by gcongr
  have hsum := resultingSum_le_mul_convNum_pow hk hirr n
  have hlt_main : (k : ℝ) * p ^ s < ((k : ℝ) / c) * (resultingBaseProd s k n : ℝ) ^ (1 + ε) := by
    calc (k : ℝ) * p ^ s = ((k : ℝ) / c) * (c * p ^ s) := by field_simp [hc.ne']
      _ < ((k : ℝ) / c) * (resultingBaseProd s k n : ℝ) ^ (1 + ε) :=
          mul_lt_mul_of_pos_left (hc_le.trans_lt hrpow_lt) (by positivity)
  exact hsum.trans_lt hlt_main

/-- Main theorem: `WNEABC` holds for all resulting equations of `k ^ (1 / s)` whenever `2 ≤ s`
and `k` is not an `s`-th power of a natural number. -/
theorem maintheorem {s k : ℕ} (hs : 2 ≤ s) (hnot : ¬ ∃ m : ℕ, m ^ s = k) :
    WNEABCForRoot s k :=
  wneabcForRoot_of_irrational hs (two_le_of_not_pow hs hnot)
    ((rootVal_irrational_iff (by omega)).mpr hnot)

/-- Triple-product formulation of the main theorem: for `2 ≤ s` and `k` not an `s`-th power, every
`ε > 0` admits `K > 0` bounding `(resultingTriple s k n).2.2` by
`K * (|a_n| * |b_n| * |c_n|) ^ (1 + ε)` for all `n`. -/
theorem maintheorem_resultingTriple {s k : ℕ} (hs : 2 ≤ s) (hnot : ¬ ∃ m : ℕ, m ^ s = k) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      ((resultingTriple s k n).2.2 : ℝ) <
        K * (((resultingTriple s k n).1.natAbs * (resultingTriple s k n).2.1.natAbs *
          (resultingTriple s k n).2.2.natAbs : ℕ) : ℝ) ^ (1 + ε) := by
  have hk : 2 ≤ k := two_le_of_not_pow hs hnot
  intro ε hε
  obtain ⟨K, hK, hbd⟩ := ((wneabcForRoot_iff s k).mp (maintheorem hs hnot)) ε hε
  have hbd' := (wneabcForRootAt_iff s k ε K).mp hbd
  refine ⟨K, hK, fun n ↦ ?_⟩
  have hsum_eq : ((resultingTriple s k n).2.2 : ℝ) = (resultingSum s k n : ℝ) := by
    rw [resultingTriple_def, resultingSum_def]
    split_ifs <;> push_cast
    · rfl
    · rw [convNum_natAbs_eq (by omega) n]
  have hprod_le : resultingBaseProd s k n ≤
      (resultingTriple s k n).1.natAbs * (resultingTriple s k n).2.1.natAbs *
        (resultingTriple s k n).2.2.natAbs := by
    have hp_le : (convNum (rootVal s k) n).natAbs ≤ (convNum (rootVal s k) n).natAbs ^ s :=
      Nat.le_self_pow (by omega) _
    have hq_le : convDen (rootVal s k) n ≤ convDen (rootVal s k) n ^ s :=
      Nat.le_self_pow (by omega) _
    have htriple_prod : (resultingTriple s k n).1.natAbs * (resultingTriple s k n).2.1.natAbs *
          (resultingTriple s k n).2.2.natAbs =
        (discriminantTerm s k n).natAbs * (convNum (rootVal s k) n).natAbs ^ s *
          (k * convDen (rootVal s k) n ^ s) := by
      rw [resultingTriple_def]
      split_ifs
      · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      · simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
    rw [htriple_prod, resultingBaseProd_def]
    calc (discriminantTerm s k n).natAbs * convDen (rootVal s k) n * k *
          (convNum (rootVal s k) n).natAbs
      _ = (discriminantTerm s k n).natAbs * (convNum (rootVal s k) n).natAbs *
          (k * convDen (rootVal s k) n) := by ring
      _ ≤ (discriminantTerm s k n).natAbs * (convNum (rootVal s k) n).natAbs ^ s *
          (k * convDen (rootVal s k) n ^ s) := by gcongr
  have hprod_rpow : (resultingBaseProd s k n : ℝ) ^ (1 + ε) ≤
      (((resultingTriple s k n).1.natAbs * (resultingTriple s k n).2.1.natAbs *
        (resultingTriple s k n).2.2.natAbs : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod_le) (by linarith)
  calc ((resultingTriple s k n).2.2 : ℝ) = (resultingSum s k n : ℝ) := hsum_eq
    _ < K * (resultingBaseProd s k n : ℝ) ^ (1 + ε) := hbd' n
    _ ≤ K * (((resultingTriple s k n).1.natAbs * (resultingTriple s k n).2.1.natAbs *
          (resultingTriple s k n).2.2.natAbs : ℕ) : ℝ) ^ (1 + ε) := by gcongr

/-! ### Table 1 Equations, Reyssat Convergent, and Discrepancy Witnesses (`main.tex:230-256`) -/

/-- The printed equation `2 + 23 ^ 5 = 9 ^ 5 * 109` in the paper is false. -/
theorem reyssat_printed_eq_false : 2 + 23 ^ 5 ≠ 9 ^ 5 * 109 := by norm_num

/-- The true Reyssat identity `2 + 9 ^ 5 * 109 = 23 ^ 5`. -/
theorem reyssat_true_eq : 2 + 9 ^ 5 * 109 = 23 ^ 5 := by norm_num

/-- Reyssat's triple `(2, 3 ^ 10 * 109, 23 ^ 5)` is an ABC hit. -/
theorem reyssat_isAbcHit : IsAbcHit 2 (3 ^ 10 * 109) (23 ^ 5) := by
  obtain ⟨ha, hb, hcop, heq, _, hrad⟩ := PaperLib.NumberTheory.reyssat_triple_spec
  have hpair : ({2, 3 ^ 10 * 109, 23 ^ 5} : Set ℕ).Pairwise Nat.Coprime := by
    have h2c : Nat.Coprime 2 (23 ^ 5) := heq ▸ Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime (3 ^ 10 * 109) (23 ^ 5) :=
      heq ▸ Nat.coprime_add_self_right.mpr hcop.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hcop
    · exact h2c
    · exact hcop.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact h2c.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  rw [isAbcHit_iff, rad_def, hrad]
  refine ⟨ha, hb, by positivity, hpair, heq, ?_⟩
  norm_num

private theorem reyssat_root_bounds :
    ((1787864 / 699599 : ℚ) : ℝ) < rootVal 5 109 ∧
      rootVal 5 109 < ((1787887 / 699608 : ℚ) : ℝ) :=
  rootVal_bounds_of_pow (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The `3`-rd convergent of `109 ^ (1 / 5)` is `23 / 9` with discriminant term `-2` and next
partial quotient `b₄ = 77733`. -/
theorem reyssat_convergent_three :
    convNum (rootVal 5 109) 3 = 23 ∧ convDen (rootVal 5 109) 3 = 9 ∧
      discriminantTerm 5 109 3 = -2 ∧ partQuot (rootVal 5 109) 4 = 77733 := by
  obtain ⟨hlo, hhi⟩ := reyssat_root_bounds
  obtain ⟨h0, hlo0, hhi0⟩ :=
    stream_zero_of_bounds hlo hhi (b := 2) (by norm_num) (by norm_num)
  obtain ⟨h1, hlo1, hhi1⟩ :=
    stream_succ_of_bounds h0 (by norm_num) hlo0 hhi0 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h2, hlo2, hhi2⟩ :=
    stream_succ_of_bounds h1 (by norm_num) hlo1 hhi1 (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨h3, hlo3, hhi3⟩ :=
    stream_succ_of_bounds h2 (by norm_num) hlo2 hhi2 (b' := 4) (by norm_num) (by norm_num)
  obtain ⟨h4, _, _⟩ :=
    stream_succ_of_bounds h3 (by norm_num) hlo3 hhi3 (b' := 77733) (by norm_num) (by norm_num)
  have hp0 : convNum (rootVal 5 109) 0 = 2 := convNum_zero_of_stream h0
  have hq0 : convDen (rootVal 5 109) 0 = 1 := convDen_zero_eq (rootVal 5 109)
  have hp1 : convNum (rootVal 5 109) 1 = 3 := by rw [convNum_one_of_stream h1, hp0]; norm_num
  have hq1 : convDen (rootVal 5 109) 1 = 1 := convDen_one_of_stream (b := 1) h1
  have hp2 : convNum (rootVal 5 109) 2 = 5 := by
    rw [convNum_succ_succ_of_stream h2, hp1, hp0]; norm_num
  have hq2 : convDen (rootVal 5 109) 2 = 2 := by
    rw [convDen_succ_succ_of_stream (b := 1) h2, hq1, hq0]
  have hp3 : convNum (rootVal 5 109) 3 = 23 := by
    rw [convNum_succ_succ_of_stream h3, hp2, hp1]; norm_num
  have hq3 : convDen (rootVal 5 109) 3 = 9 := by
    rw [convDen_succ_succ_of_stream (b := 4) h3, hq2, hq1]
  have hd3 : discriminantTerm 5 109 3 = -2 := by
    rw [discriminantTerm_def, hp3, hq3]; norm_num
  exact ⟨hp3, hq3, hd3, partQuot_of_stream (b := 77733) h4⟩

/-- The printed equation for Bonse's triple omits the prime factor `85813163` and is false. -/
theorem bonse_printed_eq_false :
    5 ^ 56 * 245983 ≠ 2 ^ 15 * 3 ^ 77 * 11 * 173 + 2543 ^ 4 * 182587 * 2802983 := by
  norm_num

/-- The true Bonse ABC equation, restoring the omitted prime factor `85813163`. -/
theorem bonse_true_eq :
    5 ^ 56 * 245983 = 2 ^ 15 * 3 ^ 77 * 11 * 173 + 2543 ^ 4 * 182587 * 2802983 * 85813163 := by
  norm_num

/-- De Weger's ABC equation `5 ^ 4 * 7 = 2 * 3 ^ 7 + 1`. -/
theorem deWeger_true_eq : 5 ^ 4 * 7 = 2 * 3 ^ 7 + 1 := by norm_num

end Papers.arxiv_2208_14354

end
