module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.AdamsDavisonBeatty

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Adams–Davison Continued Fraction Convergence and Admissibility (`(\ref{SRCF})`)

Completes the proof of the Adams–Davison continued fraction theorem (`(\ref{SRCF})`) for every
irrational `α > 0` and integer `|b| ≥ 2`, proves exact admissibility criteria for `IsSRCFBase`,
`IsSRCF`, `IsRCF`, and `IsNICF` on the sign-normalized sequence `(adSignA α b, adNatB α b)`, and
deduces the unconditional `srcfVal` representation even when `c₁ = 1` and `b ≤ -2`.

## Main declarations

- `Papers.arxiv_2202_10738.floor_mul_inv_fract_inv_eq_div`: exact rational floor approximation
  `⌊k * (Int.fract α⁻¹)⁻¹⌋ = ⌊k * q_n / p̃_n⌋`.
- `Papers.arxiv_2202_10738.tendsto_adamsDavison_convs`: convergence of
  `(srcfGCF (adHead α * b) (adSignA α b) (adNatB α b)).convs` to `adamsDavisonSeries α b`.
- `Papers.arxiv_2202_10738.isSRCFBase_adSignA_adNatB_iff`,
  `Papers.arxiv_2202_10738.isSRCFBase_adSignA_adNatB_of_two_le`,
  `Papers.arxiv_2202_10738.adamsDavisonSeries_eq_srcfVal`: admissibility and direct `srcfVal`
  identity.
- `Papers.arxiv_2202_10738.isSRCF_adSignA_adNatB_shift`,
  `Papers.arxiv_2202_10738.tail_nicf_adSignA_adNatB_shift`,
  `Papers.arxiv_2202_10738.isNICF_adSignA_adNatB_shift_three`,
  `Papers.arxiv_2202_10738.isRCF_and_isNICF_adSignA_adNatB_shift_of_two_le`,
  `Papers.arxiv_2202_10738.adamsDavisonSeries_eq_add_div_srcfVal`: unconditional shifted SRCF,
  NICF, RCF, and `srcfVal` representations.

## Source correspondence

- `main.tex`, Section 7 Example 3 (`main.tex:1746-1774`).

## Formalization Notes

None for `(\ref{SRCF})`. When `c₁ = c₂ = c₃ = 1` and `b = -2` (such as for `(1 + √5) / 2`), the
sign-normalized tail satisfies `b₃ + a₄ = 2 - 1 = 1 < 2`, so the unconditional `IsNICF` tail starts
at index `3` (`isNICF_adSignA_adNatB_shift_three`) and `IsSRCFBase` starts at index `1`
(`adamsDavisonSeries_eq_add_div_srcfVal`).
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped Topology

private lemma cfNumSeq_shift_adDigit_eq_adDen (α : ℝ) (m : ℕ) :
    GenContFract.cfNumSeq (fun i ↦ adDigit α (i + 1)) m = adDen α (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · rw [GenContFract.cfNumSeq_one, adDen_add_two, adDen_one, adDen_zero]; ring
    · rw [GenContFract.cfNumSeq_add_two, ih (k + 1) (by omega), ih k (by omega)]
      exact (adDen_add_two α (k + 1)).symm

/-- Exact floor equality `⌊k * (Int.fract α⁻¹)⁻¹⌋ = k * adDen α n / adFracNum α n` for all
`1 ≤ n` and `1 ≤ k < adFracNum α n`. -/
theorem floor_mul_inv_fract_inv_eq_div {α : ℝ} (hα : Irrational α) {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < adFracNum α n) :
    Int.floor ((k : ℝ) * (Int.fract α⁻¹)⁻¹) = ((k * adDen α n / adFracNum α n : ℕ) : ℤ) := by
  let θ : ℝ := Int.fract α⁻¹
  have ha_pos : ∀ j, 1 ≤ j → 1 ≤ adDigit α j := fun _ hj ↦ one_le_adDigit_of_pos hα hj
  have ha_dig : ∀ j, 1 ≤ j → 1 ≤ GenContFract.cfDigit (Int.fract α⁻¹) j :=
    fun j hj ↦ adDigit_def α ▸ ha_pos j hj
  have ha'_pos : ∀ j, 1 ≤ j → 1 ≤ adDigit α (j + 1) := fun j _ ↦ one_le_adDigit_succ hα j
  have hθ_inv_eq : θ⁻¹ = GenContFract.infEvalInt (adDigit α 1 : ℤ) (fun i ↦ adDigit α (i + 1)) := by
    have hsh := GenContFract.infEvalInt_eq_add_inv 0 ha_pos
    have hcf : θ = GenContFract.infEvalInt 0 (adDigit α) := by
      rw [adDigit_def]
      exact GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ha_dig
    rw [← hcf, Int.cast_zero, zero_add] at hsh; rw [hsh, inv_inv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfin_eq : GenContFract.finEvalInt (adDigit α 1 : ℤ) (fun i ↦ adDigit α (i + 1)) m =
      (adDen α (m + 1) : ℝ) / (adFracNum α (m + 1) : ℝ) := by
    rw [GenContFract.finEvalInt_eq_div _ fun j _ _ ↦ one_le_adDigit_succ hα j,
      GenContFract.cfNumSeqInt_natCast (fun i ↦ adDigit α (i + 1)) m,
      cfNumSeq_shift_adDigit_eq_adDen, ← adFracNum_succ_eq_cfDenSeq, Int.cast_natCast]
  have herr := GenContFract.abs_infEvalInt_sub_finEvalInt_lt (adDigit α 1 : ℤ) ha'_pos m
  rw [← hθ_inv_eq, hfin_eq, ← adFracNum_succ_eq_cfDenSeq, ← adFracNum_succ_eq_cfDenSeq] at herr
  have hcop : Nat.Coprime (adFracNum α (m + 1)) (adDen α (m + 1)) := by
    have hcast0 : GenContFract.cfNumSeqInt 0 (adDigit α) (m + 1) = (adFracNum α (m + 1) : ℤ) := by
      rw [adFracNum_def, ← GenContFract.cfNumSeqInt_natCast (adDigit α) (m + 1), adDigit_zero,
        Nat.cast_zero]
    have hcopI := GenContFract.isCoprime_cfNumSeqInt_cfDenSeq 0 (adDigit α) (m + 1)
    rw [hcast0, ← adDen_def] at hcopI
    simpa [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hcopI
  set qN := adDen α (m + 1); set pN := adFracNum α (m + 1)
  have hp_pos : (0 : ℝ) < (pN : ℝ) := Nat.cast_pos.mpr (one_le_adFracNum hα (by omega))
  have hp1_pos : (0 : ℝ) < (adFracNum α (m + 2) : ℝ) :=
    Nat.cast_pos.mpr (one_le_adFracNum hα (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_lt : (k : ℝ) < (pN : ℝ) := by exact_mod_cast hk2
  set d := k * qN / pN; set r := k * qN % pN
  have hdiv : pN * d + r = k * qN := Nat.div_add_mod (k * qN) pN
  have hr_lt : r < pN := Nat.mod_lt _ (one_le_adFracNum hα (by omega))
  have hdiv_real : (k : ℝ) * qN / pN = (d : ℝ) + (r : ℝ) / pN := by
    have hdivR : (pN : ℝ) * d + r = (k : ℝ) * qN := by exact_mod_cast hdiv
    field_simp [hp_pos.ne']; linarith
  have hgap : (k : ℝ) * |θ⁻¹ - (qN : ℝ) / pN| < 1 / pN := by
    have hmono : pN ≤ adFracNum α (m + 2) := by
      dsimp only [pN]; rw [adFracNum_succ_eq_cfDenSeq, adFracNum_succ_eq_cfDenSeq]
      exact GenContFract.cfDenSeq_mono (fun j _ _ ↦ one_le_adDigit_succ hα j) (by omega)
    calc (k : ℝ) * |θ⁻¹ - (qN : ℝ) / pN|
        < (k : ℝ) * (1 / ((pN : ℝ) * adFracNum α (m + 2))) := mul_lt_mul_of_pos_left herr hk_pos
      _ < (pN : ℝ) * (1 / ((pN : ℝ) * adFracNum α (m + 2))) :=
          mul_lt_mul_of_pos_right hk_lt (div_pos one_pos (mul_pos hp_pos hp1_pos))
      _ = 1 / adFracNum α (m + 2) := by field_simp [hp_pos.ne', hp1_pos.ne']
      _ ≤ 1 / pN := one_div_le_one_div_of_le hp_pos (by exact_mod_cast hmono)
  change Int.floor ((k : ℝ) * θ⁻¹) = ((d : ℕ) : ℤ)
  rw [Int.floor_eq_iff]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hlt := GenContFract.finEvalInt_even_lt_infEvalInt (adDigit α 1 : ℤ) ha'_pos j
    rw [← hθ_inv_eq, hfin_eq] at hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) / pN := div_nonneg (Nat.cast_nonneg _) hp_pos.le
    have hr1_le : ((r : ℝ) + 1) / pN ≤ 1 :=
      (div_le_one hp_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hr_lt)
    rw [add_div] at hr1_le
    have hle : (d : ℝ) < (k : ℝ) * θ⁻¹ := by
      have : (k : ℝ) * qN / pN < (k : ℝ) * θ⁻¹ := by
        rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlt hk_pos
      linarith
    refine ⟨hle.le, ?_⟩
    have : (k : ℝ) * θ⁻¹ = (k : ℝ) * qN / pN + (k : ℝ) * (θ⁻¹ - (qN : ℝ) / pN) := by ring
    push_cast; linarith
  · have hlt := GenContFract.infEvalInt_lt_finEvalInt_odd (adDigit α 1 : ℤ) ha'_pos j
    rw [← hθ_inv_eq, hfin_eq] at hlt
    rw [abs_of_neg (sub_neg.mpr hlt)] at hgap
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      rw [hr0, add_zero] at hdiv
      exact absurd (Nat.le_of_dvd hk1 (hcop.dvd_of_dvd_mul_right ⟨d, hdiv.symm⟩)) (not_le_of_gt hk2)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr_ne
    have hrm1_nn : 0 ≤ ((r : ℝ) - 1) / pN := div_nonneg (by linarith) hp_pos.le
    rw [sub_div] at hrm1_nn
    have hr_lt1 : (r : ℝ) / pN < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hr_lt)
    refine ⟨?_, ?_⟩
    · have : (k : ℝ) * ((qN : ℝ) / pN - θ⁻¹) < 1 / pN := by simpa [neg_sub] using hgap
      have hsub_eq : (k : ℝ) * qN / pN - (k : ℝ) * θ⁻¹ = (k : ℝ) * ((qN : ℝ) / pN - θ⁻¹) := by
        ring
      push_cast; linarith
    · have : (k : ℝ) * θ⁻¹ < (k : ℝ) * qN / pN := by
        rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlt hk_pos
      push_cast; linarith

/-- **Adams–Davison Theorem (`(\ref{SRCF})`)**: for irrational `α > 0` and integer `|b| ≥ 2`, the
convergents of `srcfGCF (adHead α * b) (adSignA α b) (adNatB α b)` converge to
`adamsDavisonSeries α b`. -/
theorem tendsto_adamsDavison_convs {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) :
    Tendsto (srcfGCF (adHead α * b) (adSignA α b) (adNatB α b)).convs atTop
      (𝓝 (adamsDavisonSeries α b)) := by
  let x : ℝ := (b : ℝ)⁻¹; let θ : ℝ := Int.fract α⁻¹
  have hb0 : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hx0 : x ≠ 0 := inv_ne_zero hb0
  have hx1 : |x| < 1 := by
    have hb2 : (2 : ℝ) ≤ |(b : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast (hb : 2 ≤ b.natAbs)
    rw [abs_inv]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hθ_irr : Irrational θ := hα.inv.sub_intCast ⌊α⁻¹⌋
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦
    hθ_irr ⟨0, by simpa only [Rat.cast_zero] using h0⟩
  have hθ_lt1 : θ < 1 := Int.fract_lt_one _
  have hθ_inv_gt1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ_pos).mpr hθ_lt1
  have hsum_tail :
      Summable fun k : ℕ ↦ x ^ ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1) := by
    have hsum0 : Summable fun k : ℕ ↦ ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹))⁻¹ :=
      summable_adamsDavison_term (inv_pos.mpr hθ_pos) hb
    have hcongr : (fun k : ℕ ↦ x ^ ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1)) =
        fun k ↦ (b : ℝ) * ((b : ℝ) ^ Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹))⁻¹ := by
      ext k
      have h1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * θ⁻¹ := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hfl1 : (1 : ℤ) ≤ Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹) :=
        Int.le_floor.mpr (by exact_mod_cast h1_le)
      have hfl_eq : ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat : ℤ) =
          Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹) := Int.toNat_of_nonneg (by omega)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le'
        (by omega : 1 ≤ (Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat)
      conv_rhs => rw [← hfl_eq, zpow_natCast]
      rw [hm, Nat.add_sub_cancel, pow_succ']; dsimp only [x]
      rw [inv_eq_one_div, div_pow, one_pow, inv_eq_one_div]; field_simp [hb0]
    rw [hcongr]; exact hsum0.mul_left _
  have h_repr : ∀ᶠ n : ℕ in atTop,
      (srcfGCF (adHead α * b) (adSignA α b) (adNatB α b)).convs n =
        ((adHead α * b : ℤ) : ℝ) + ((1 - x) / (1 - x ^ adDen α n)) *
          ((∑ j ∈ range (adFracNum α n - 1),
              x ^ ((Int.floor (((j + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1)) +
            x ^ (adDen α n - if Odd n then 1 else 2)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : 1 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have hq_ge2 : 2 ≤ adDen α (k + 2) := two_le_adDen_add_two hα k
    have hD_eq : (signedDen α b (k + 2) : ℝ) = ((b : ℝ) ^ adDen α (k + 2) - 1) / ((b : ℝ) - 1) :=
      eq_div_of_mul_eq (by exact_mod_cast (by omega : b - 1 ≠ 0))
        (by exact_mod_cast signedDen_mul_sub_one α b (k + 2))
    have hN_eq : (signedNum α b (k + 2) : ℝ) =
        ∑ j ∈ Ico 1 (adFracNum α (k + 2)),
          (b : ℝ) ^ (adDen α (k + 2) - j * adDen α (k + 2) / adFracNum α (k + 2)) +
          if Odd (k + 2) then (1 : ℝ) else (b : ℝ) := by
      rw [signedNum_eq_adPolyNum hα hb hn1, adPolyNum_def]; push_cast; split_ifs <;> rfl
    have hIco : ∑ j ∈ Ico 1 (adFracNum α (k + 2)),
          (b : ℝ) ^ (adDen α (k + 2) - j * adDen α (k + 2) / adFracNum α (k + 2)) =
        (b : ℝ) ^ (adDen α (k + 2) - 1) *
          ∑ j ∈ range (adFracNum α (k + 2) - 1),
            x ^ ((Int.floor (((j + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1) := by
      rw [sum_Ico_eq_sum_range, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : 1 + j < adFracNum α (k + 2) := by have := mem_range.mp hj; omega
      have hfl := floor_mul_inv_fract_inv_eq_div hα hn1 (by omega : 1 ≤ 1 + j) hj_lt
      have hfl_nn : 0 ≤ Int.floor (((1 + j : ℕ) : ℝ) * θ⁻¹) :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (1 + j)) (inv_pos.mpr hθ_pos).le)
      have htoNat : (Int.floor (((j + 1 : ℕ) : ℝ) * θ⁻¹)).toNat =
          (1 + j) * adDen α (k + 2) / adFracNum α (k + 2) := by
        have hz : ((Int.floor (((1 + j : ℕ) : ℝ) * θ⁻¹)).toNat : ℤ) =
            ((1 + j) * adDen α (k + 2) / adFracNum α (k + 2) : ℕ) := by
          rw [Int.toNat_of_nonneg hfl_nn]; exact hfl
        rw [Nat.add_comm j 1]; exact_mod_cast hz
      have hdiv_ge1 : 1 ≤ (1 + j) * adDen α (k + 2) / adFracNum α (k + 2) := by
        rw [← htoNat]
        have h1_le : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * θ⁻¹ := by
          have hk1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          nlinarith
        have hfl1 : (1 : ℤ) ≤ Int.floor (((j + 1 : ℕ) : ℝ) * θ⁻¹) :=
          Int.le_floor.mpr (by exact_mod_cast h1_le)
        omega
      have hdiv_le : (1 + j) * adDen α (k + 2) / adFracNum α (k + 2) ≤ adDen α (k + 2) :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hj_lt.le)
      rw [htoNat]
      set e := (1 + j) * adDen α (k + 2) / adFracNum α (k + 2)
      have hexp : adDen α (k + 2) - 1 = (adDen α (k + 2) - e) + (e - 1) := by omega
      rw [hexp, pow_add, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb0), mul_one]
    have hxq : 1 - x ^ adDen α (k + 2) ≠ 0 := by
      have : |x ^ adDen α (k + 2)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx1 (by omega)
      linarith [(abs_lt.mp this).2]
    have htail_term : (b : ℝ) ^ (adDen α (k + 2) - 1) *
          x ^ (adDen α (k + 2) - if Odd (k + 2) then 1 else 2) =
        if Odd (k + 2) then (1 : ℝ) else (b : ℝ) := by
      split_ifs
      · rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb0)]
      · have hexp : adDen α (k + 2) - 1 = (adDen α (k + 2) - 2) + 1 := by omega
        rw [hexp, pow_add, pow_one, mul_right_comm, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb0),
          one_mul]
    rw [srcfGCF_adamsDavison_convs hα hb (k + 2), hD_eq, hN_eq, hIco, ← htail_term, ← mul_add]
    have hb_eq : (b : ℝ) - 1 = (b : ℝ) * (1 - x) := by dsimp only [x]; field_simp [hb0]
    have hpow_eq : (b : ℝ) ^ adDen α (k + 2) - 1 =
        (b : ℝ) ^ adDen α (k + 2) * (1 - x ^ adDen α (k + 2)) := by
      dsimp only [x]; rw [inv_pow]; field_simp [hb0]
    have hq_split : (b : ℝ) ^ adDen α (k + 2) = (b : ℝ) ^ (adDen α (k + 2) - 1) * (b : ℝ) := by
      nth_rw 1 [← Nat.sub_add_cancel (one_le_adDen hα (k + 2))]; rw [pow_add, pow_one]
    congr 1; rw [hb_eq, hpow_eq, hq_split]
    have hbn_ne : (b : ℝ) ^ (adDen α (k + 2) - 1) ≠ 0 := pow_ne_zero _ hb0
    have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr (by linarith [(abs_lt.mp hx1).2])
    field_simp [hb0, hbn_ne, h1x_ne, hxq]
  have hden_tend : Tendsto (fun n : ℕ ↦ adDen α n) atTop atTop :=
    tendsto_atTop_mono (le_adDen hα) tendsto_id
  have hfactor : Tendsto (fun n : ℕ ↦ (1 - x) / (1 - x ^ adDen α n)) atTop (𝓝 (1 - x)) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - x ^ adDen α n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx1).comp hden_tend)
    simpa using ((hden.inv₀ one_ne_zero).const_mul (1 - x)).congr fun n ↦ (div_eq_mul_inv _ _).symm
  have hp_tend : Tendsto (fun n : ℕ ↦ adFracNum α n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have := le_adFracNum_succ hα k; omega⟩
  have hrem_tend : Tendsto (fun n : ℕ ↦ adDen α n - if Odd n then 1 else 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hden_tend (M + 2)
      exact ⟨N, fun n hn ↦ by have := hN n hn; split_ifs <;> omega⟩
  have hfull : Tendsto (fun n : ℕ ↦
      ((adHead α * b : ℤ) : ℝ) + ((1 - x) / (1 - x ^ adDen α n)) *
        ((∑ j ∈ range (adFracNum α n - 1),
            x ^ ((Int.floor (((j + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1)) +
          x ^ (adDen α n - if Odd n then 1 else 2))) atTop
      (𝓝 (((adHead α * b : ℤ) : ℝ) + (1 - x) *
        ((∑' k : ℕ, x ^ ((Int.floor (((k + 1 : ℕ) : ℝ) * θ⁻¹)).toNat - 1)) + 0))) :=
    tendsto_const_nhds.add (hfactor.mul ((hsum_tail.hasSum.tendsto_sum_nat.comp hp_tend).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx1).comp hrem_tend)))
  rw [add_zero, ← adamsDavisonSeries_eq_add_tsum_fract hα_pos hα hb] at hfull
  exact hfull.congr' (h_repr.mono fun _ h ↦ h.symm)

/-! ### SRCF admissibility and `srcfVal` representations of `adamsDavisonSeries` -/

/-- Exact criterion for `IsSRCFBase (adSignA α b) (adNatB α b)`: holds iff
`adNatB α b 0 ≠ 1 ∨ adSignA α b 1 = 1`. -/
theorem isSRCFBase_adSignA_adNatB_iff {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) :
    IsSRCFBase (adSignA α b) (adNatB α b) ↔ adNatB α b 0 ≠ 1 ∨ adSignA α b 1 = 1 := by
  rw [isSRCFBase_def]
  refine ⟨fun h ↦ ?_, fun h0 k ↦ ?_⟩
  · obtain ⟨_, _, hadd⟩ := h 0; simp only [Nat.zero_add] at hadd
    rcases (h 1).1 with ha1 | ha1
    · left; omega
    · right; exact ha1
  · have hb_pos : 1 ≤ adNatB α b k := by
      rw [adNatB_def]; exact Int.natAbs_pos.mpr (adCoeff_ne_zero hα hb k)
    refine ⟨adSignA_pm α b k, hb_pos, ?_⟩
    have ha_ge : -1 ≤ adSignA α b (k + 1) := by rcases adSignA_pm α b (k + 1) with h | h <;> omega
    cases k with
    | zero => rcases h0 with hne | ha1 <;> [omega; (rw [Nat.zero_add, ha1]; omega)]
    | succ m =>
      have h2 := two_le_natAbs_adCoeff_succ hα hb m
      rw [adNatB_def]
      omega

/-- `IsSRCFBase (adSignA α b) (adNatB α b)` holds whenever `2 ≤ b` or `2 ≤ adDigit α 1`. -/
theorem isSRCFBase_adSignA_adNatB_of_two_le {α : ℝ} (hα : Irrational α) {b : ℤ}
    (hb : 1 < b.natAbs) (hcond : 2 ≤ b ∨ 2 ≤ adDigit α 1) :
    IsSRCFBase (adSignA α b) (adNatB α b) := by
  rw [isSRCFBase_adSignA_adNatB_iff hα hb]
  rcases hcond with hb2 | hc2
  · right
    have hpos1 := adCoeff_pos_of_pos hα hb2 0
    have hpos2 := adCoeff_pos_of_pos hα hb2 1
    rw [adSignA_def, adSignSeq_succ, adSignSeq_succ]; simp [hpos1.le, hpos2.le]
  · by_cases hbc : b = -2 ∧ adDigit α 1 = 2
    · right; rcases hbc with ⟨rfl, hc⟩
      have h0 : adCoeff α (-2) 0 = -1 := by rw [adCoeff_zero, adDen_one, hc]; decide
      have h1 : adCoeff α (-2) 1 < 0 := by
        rw [adCoeff_succ, adDen_zero, adDen_one, hc, pow_one]
        have hsum_pos : 0 < ∑ j ∈ range (adDigit α 2), ((-2 : ℤ)) ^ (j * 2) :=
          sum_pos (fun j _ ↦ by rw [mul_comm, pow_mul]; exact pow_pos (by decide) j)
            ⟨0, mem_range.mpr (one_le_adDigit_succ hα 1)⟩
        linarith
      rw [adSignA_def, adSignSeq_succ, adSignSeq_succ]
      simp [show ¬ 0 ≤ adCoeff α (-2) 0 by omega, show ¬ 0 ≤ adCoeff α (-2) 1 by omega]
    · left; rw [adNatB_def, adCoeff_zero, adDen_one]; intro heq1
      have hgeom : (∑ j ∈ range (adDigit α 1), b ^ j) * (b - 1) = b ^ adDigit α 1 - 1 :=
        geom_sum_mul b (adDigit α 1)
      have habs_geom : (b ^ adDigit α 1 - 1).natAbs = (b - 1).natAbs := by
        rw [← hgeom, Int.natAbs_mul, heq1, one_mul]
      have hpow_ge : b.natAbs ^ adDigit α 1 - 1 ≤ (b ^ adDigit α 1 - 1).natAbs := by
        have h := Int.natAbs_add_le (b ^ adDigit α 1 - 1) 1
        simp only [sub_add_cancel, Int.natAbs_pow, Int.natAbs_one] at h; omega
      have hbm1_le : (b - 1).natAbs ≤ b.natAbs + 1 := by
        simpa [Int.natAbs_one] using Int.natAbs_sub_le b 1
      rcases Nat.eq_or_lt_of_le hc2 with hc_eq2 | hc_ge3
      · rw [← hc_eq2, sum_range_succ, sum_range_one] at heq1
        simp only [pow_zero, pow_one] at heq1; exact hbc ⟨by omega, hc_eq2.symm⟩
      · rcases Nat.eq_or_lt_of_le hb with hb_eq2 | hb_ge3
        · have hge8 : 8 ≤ b.natAbs ^ adDigit α 1 := by
            rw [← hb_eq2]
            exact (show 8 = 2 ^ 3 by decide).le.trans (Nat.pow_le_pow_right (by decide) hc_ge3)
          omega
        · have hpow3 : b.natAbs ^ 3 ≤ b.natAbs ^ adDigit α 1 :=
            Nat.pow_le_pow_right (by omega) hc_ge3
          have hge_mul : b.natAbs * 9 ≤ b.natAbs * (b.natAbs * b.natAbs) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hb_ge3 hb_ge3)
          have hcube : b.natAbs ^ 3 = b.natAbs * (b.natAbs * b.natAbs) := by ring
          omega

/-- When `IsSRCFBase (adSignA α b) (adNatB α b)` holds, `adamsDavisonSeries α b` equals
`srcfVal (adHead α * b) (adSignA α b) (adNatB α b)`. -/
theorem adamsDavisonSeries_eq_srcfVal {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) (hbase : IsSRCFBase (adSignA α b) (adNatB α b)) :
    adamsDavisonSeries α b = srcfVal (adHead α * b) (adSignA α b) (adNatB α b) :=
  tendsto_nhds_unique (tendsto_adamsDavison_convs hα_pos hα hb)
    (tendsto_srcfGCF_convs (adHead α * b) hbase)

/-- Unconditional `IsSRCF` admissibility of the `1`-shifted Adams–Davison sequence. -/
theorem isSRCF_adSignA_adNatB_shift {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) :
    IsSRCF (fun k ↦ adSignA α b (k + 1)) (fun k ↦ adNatB α b (k + 1)) := by
  rw [isSRCF_def, isSRCFBase_def]
  refine ⟨fun k ↦ ?_, fun N ↦ ⟨max N 2, le_max_left _ _, ?_⟩⟩
  · have hb2 : 2 ≤ adNatB α b (k + 1) := by
      rw [adNatB_def]; exact two_le_natAbs_adCoeff_succ hα hb k
    have ha' : -1 ≤ adSignA α b (k + 2) := by rcases adSignA_pm α b (k + 2) with h | h <;> omega
    rw [show k + 1 + 1 = k + 2 from rfl]
    exact ⟨adSignA_pm α b (k + 1), by omega, by omega⟩
  · have hb4 : 4 ≤ adNatB α b (max N 2 + 1) := by
      rw [show max N 2 + 1 = (max N 2 - 2) + 3 by omega, adNatB_def]
      exact four_le_natAbs_adCoeff_ge_three hα hb _
    have ha' : -1 ≤ adSignA α b (max N 2 + 2) := by
      rcases adSignA_pm α b (max N 2 + 2) with h | h <;> omega
    rw [show max N 2 + 1 + 1 = max N 2 + 2 from rfl]; omega

/-- From index `k ≥ 2` onward (`b_4, b_5, …`), the `1`-shifted Adams–Davison sequence satisfies
the NICF tail bounds `2 ≤ b_k` and `2 ≤ b_k + a_{k+1}`. -/
theorem tail_nicf_adSignA_adNatB_shift {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) :
    ∀ k ≥ 2, 2 ≤ adNatB α b (k + 1) ∧
      (2 : ℤ) ≤ (adNatB α b (k + 1) : ℤ) + adSignA α b (k + 2) := by
  intro k hk
  have hb4 : 4 ≤ adNatB α b (k + 1) := by
    rw [show k + 1 = (k - 2) + 3 by omega, adNatB_def]
    exact four_le_natAbs_adCoeff_ge_three hα hb _
  have ha' : -1 ≤ adSignA α b (k + 2) := by rcases adSignA_pm α b (k + 2) with h | h <;> omega
  exact ⟨by omega, by omega⟩

/-- The `3`-shifted Adams–Davison continued fraction (starting at `b_4`) unconditionally satisfies
`IsNICF`. -/
theorem isNICF_adSignA_adNatB_shift_three {α : ℝ} (hα : Irrational α) {b : ℤ}
    (hb : 1 < b.natAbs) :
    IsNICF (fun k ↦ adSignA α b (k + 3)) (fun k ↦ adNatB α b (k + 3)) := by
  rw [isNICF_def]
  refine ⟨?_, fun k ↦ ?_⟩
  · simpa only [Nat.add_assoc] using (isSRCF_adSignA_adNatB_shift hα hb).base.shift 2
  · simpa only [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 3 + 1 by omega] using
      tail_nicf_adSignA_adNatB_shift hα hb (k + 2) (by omega)

/-- When `2 ≤ b`, the `1`-shifted Adams–Davison continued fraction satisfies `IsRCF` and `IsNICF`.
-/
theorem isRCF_and_isNICF_adSignA_adNatB_shift_of_two_le {α : ℝ} (hα : Irrational α) {b : ℤ}
    (hb : 2 ≤ b) :
    IsRCF (fun k ↦ adSignA α b (k + 1)) (fun k ↦ adNatB α b (k + 1)) ∧
      IsNICF (fun k ↦ adSignA α b (k + 1)) (fun k ↦ adNatB α b (k + 1)) := by
  have hb_abs : 1 < b.natAbs := by omega
  have ha1 : ∀ k : ℕ, adSignA α b (k + 1) = 1 := fun k ↦ by
    have h1 := adCoeff_pos_of_pos hα hb k
    have h2 := adCoeff_pos_of_pos hα hb (k + 1)
    rw [adSignA_def, adSignSeq_succ, adSignSeq_succ]; simp [h1.le, h2.le]
  have hb2 : ∀ k : ℕ, 2 ≤ adNatB α b (k + 1) := fun k ↦ by
    rw [adNatB_def]; exact two_le_natAbs_adCoeff_succ hα hb_abs k
  have hrcf : IsRCF (fun k ↦ adSignA α b (k + 1)) (fun k ↦ adNatB α b (k + 1)) :=
    (isRCF_def _ _).mpr ⟨ha1, fun k ↦ (by decide : 1 ≤ 2).trans (hb2 k)⟩
  have hnicf : IsNICF (fun k ↦ adSignA α b (k + 1)) (fun k ↦ adNatB α b (k + 1)) :=
    (isNICF_def _ _).mpr ⟨hrcf.isSRCF.base, fun k ↦ by
      have hbk := hb2 k
      exact ⟨hbk, by rw [show k + 1 + 1 = (k + 1) + 1 from rfl, ha1 (k + 1)]; omega⟩⟩
  exact ⟨hrcf, hnicf⟩

/-- Unconditional `srcfVal` representation of `adamsDavisonSeries α b` (including `c₁ = 1`,
`b ≤ -2`). -/
theorem adamsDavisonSeries_eq_add_div_srcfVal {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) :
    adamsDavisonSeries α b =
      ((adHead α * b : ℤ) : ℝ) +
        (adSignA α b 0 : ℝ) /
          srcfVal (adNatB α b 0 : ℤ) (fun k ↦ adSignA α b (k + 1))
            (fun k ↦ adNatB α b (k + 1)) := by
  have hsrcf := isSRCF_adSignA_adNatB_shift hα hb
  have hne0 : srcfVal (adNatB α b 0 : ℤ) (fun k ↦ adSignA α b (k + 1))
      (fun k ↦ adNatB α b (k + 1)) ≠ 0 := (irrational_srcfVal _ hsrcf).ne_zero
  have ht_lhs := (tendsto_adamsDavison_convs hα_pos hα hb).comp (tendsto_add_atTop_nat 1)
  have ht_rhs : Tendsto (fun n : ℕ ↦ ((adHead α * b : ℤ) : ℝ) +
      (adSignA α b 0 : ℝ) / (srcfGCF (adNatB α b 0 : ℤ) (fun k ↦ adSignA α b (k + 1))
        (fun k ↦ adNatB α b (k + 1))).convs n) atTop
      (𝓝 (((adHead α * b : ℤ) : ℝ) + (adSignA α b 0 : ℝ) /
        srcfVal (adNatB α b 0 : ℤ) (fun k ↦ adSignA α b (k + 1))
          (fun k ↦ adNatB α b (k + 1)))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div (tendsto_srcfGCF_convs (adNatB α b 0 : ℤ) hsrcf.base) hne0)
  refine tendsto_nhds_unique ht_lhs (ht_rhs.congr fun n ↦ ?_)
  exact (srcfGCF_convs_eq_add_inv_tail (adHead α * b) (adSignA α b) (adNatB α b) n
    (srcfDen_adSignA_adNatB_ne_zero hα hb (n + 1)) (srcfDen_ne_zero hsrcf.base n)).symm

end Papers.arxiv_2202_10738
