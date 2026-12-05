module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Operator.Basic
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-Norms and the Grothendieck `ℓ_∞ → ℓ_1` Operator Norm

Formalizes Section 2.1 of Bhattiprolu, Lee, and Tulsiani,
*"Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck Problem"*
(LIPIcs ITCS 2022, `doi:10.4230/LIPIcs.ITCS.2022.22`).

## Main definitions

* `Papers.lipics_itcs_2022_22.dualExp`: the Hölder conjugate exponent `p*` on `[1, ∞]`.
* `Papers.lipics_itcs_2022_22.ellPNorm`: counting `ℓ_p` norm on `ι → ℝ` via `WithLp p (ι → ℝ)`.
* `Papers.lipics_itcs_2022_22.expLPNorm`: expectation `L_p` norm on `ι → ℝ`.
* `Papers.lipics_itcs_2022_22.opNormPQ`: the matrix operator norm `‖A‖_{ℓ_p → ℓ_q}`
  (Definition 2.2).
* `Papers.lipics_itcs_2022_22.grothendieckNorm`: the `ℓ_∞ → ℓ_1` Grothendieck norm.
* `Papers.lipics_itcs_2022_22.GapGrothendieck`: the gap promise problem for approximating the
  Grothendieck norm of rational matrices (`Cslib.RowTable ℚ`).

## Main results

* `Papers.lipics_itcs_2022_22.ellPNorm_eq_sSup_dotProduct`: Observation 2.1 (duality of `ℓ_p`
  norms).
* `Papers.lipics_itcs_2022_22.opNormPQ_eq_sSup_div`: Definition 2.2 ratio characterization.
* `Papers.lipics_itcs_2022_22.grothendieckNorm_eq_sSup_pmOne`,
  `Papers.lipics_itcs_2022_22.grothendieckNorm_eq_sup'_bool`,
  `Papers.lipics_itcs_2022_22.grothendieckNorm_transpose`: Fact 2.3 (hypercube bilinear
  formulation and transpose invariance).
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Matrix Real Cslib.BitString
open scoped BigOperators ENNReal NNReal

section PNorms

variable {ι : Type*} [Fintype ι]

/-- The counting `ℓ_p` norm of a real vector `s : ι → ℝ`, realized via Mathlib's `WithLp`. -/
noncomputable def ellPNorm (p : ℝ≥0∞) (s : ι → ℝ) : ℝ :=
  ‖WithLp.toLp p s‖

/-- The expectation `L_p` norm of a real vector `s : ι → ℝ`, using `Cslib.lpNorm` for finite `p`
and the `ℓ_∞` norm for `p = ∞`. -/
noncomputable def expLPNorm (p : ℝ≥0∞) (s : ι → ℝ) : ℝ :=
  if p = ⊤ then ‖WithLp.toLp ⊤ s‖ else Cslib.lpNorm p.toReal s

/-- The dual (Hölder conjugate) exponent `p*` on `[1, ∞]`, with `1* = ∞`, `∞* = 1`, and
`p* = p / (p - 1)` for `1 < p < ∞`. -/
noncomputable def dualExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 1 then ⊤
  else if p = ⊤ then 1
  else ENNReal.ofReal (p.toReal / (p.toReal - 1))

/-- The dual exponent of `1` is `∞`. -/
@[simp]
theorem dualExp_one : dualExp 1 = ⊤ := by
  simp [dualExp]

/-- The dual exponent of `∞` is `1`. -/
@[simp]
theorem dualExp_top : dualExp ⊤ = 1 := by
  simp [dualExp]

/-- For `p ≥ 1`, its dual exponent satisfies `1 ≤ p*`. -/
theorem one_le_dualExp {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ dualExp p := by
  by_cases h1 : p = 1
  · simp [h1]
  · by_cases htop : p = ⊤
    · simp [htop]
    · simp only [dualExp, h1, htop, ↓reduceIte]
      have hgt : 1 < p.toReal := by
        have hlt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hp (Ne.symm h1)
        simpa using ENNReal.toReal_strict_mono htop hlt
      have hge : (1 : ℝ) ≤ p.toReal / (p.toReal - 1) := by
        rw [one_le_div (by linarith)]
        linarith
      simpa using ENNReal.ofReal_le_ofReal hge

/-- Counting `ℓ_p` norm is nonnegative. -/
theorem ellPNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ι → ℝ) : 0 ≤ ellPNorm p s :=
  norm_nonneg _

/-- Counting `ℓ_p` norm of the zero vector is `0`. -/
@[simp]
theorem ellPNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : ellPNorm p (0 : ι → ℝ) = 0 := by
  simp [ellPNorm]

/-- Counting `ℓ_1` norm equals the sum of absolute values. -/
theorem ellPNorm_one (s : ι → ℝ) : ellPNorm 1 s = ∑ i, |s i| := by
  rw [ellPNorm, PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp

/-- Counting `ℓ_2` norm equals the square root of the sum of squares. -/
theorem ellPNorm_two (s : ι → ℝ) : ellPNorm 2 s = √(∑ i, s i ^ 2) := by
  rw [ellPNorm, PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp [Real.sqrt_eq_rpow]

/-- Cube of the counting `ℓ_3` norm equals the sum of cubed absolute values. -/
theorem ellPNorm_three_pow_three (s : ι → ℝ) : ellPNorm 3 s ^ 3 = ∑ i, |s i| ^ 3 := by
  rw [ellPNorm, PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, one_div]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sum_nonneg fun _ _ => by positivity)]
  norm_num

/-- Counting `ℓ_∞` norm equals the `Pi` sup norm. -/
theorem ellPNorm_top (s : ι → ℝ) : ellPNorm ⊤ s = ‖s‖ := by
  simp [ellPNorm]

/-- Scaling relation `‖s‖_{ℓ_p} = ‖s‖_{L_p} · |ι|^(1/p)` for finite `p ∈ [1, ∞)`. -/
theorem ellPNorm_eq_expLPNorm_mul_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (htop : p ≠ ⊤) (s : ι → ℝ) :
    ellPNorm p s = expLPNorm p s * (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
  have hp_ge : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    simpa using ENNReal.toReal_mono htop h1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge
  rw [ellPNorm, PiLp.norm_eq_sum hp_pos, expLPNorm, ite_eq_right htop, Cslib.lpNorm]
  simp only [Real.norm_eq_abs, one_div]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp [Real.zero_rpow (inv_ne_zero hp_pos.ne')]
  · rw [Fintype.expect_eq_sum_div_card,
      Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
    have hpow_ne : ((Fintype.card ι : ℝ) ^ p.toReal⁻¹) ≠ 0 := by positivity
    field_simp

private theorem dotProduct_le_ellPNorm_mul_dual (p : ℝ≥0∞) [Fact (1 ≤ p)] (t s : ι → ℝ) :
    dotProduct t s ≤ ellPNorm (dualExp p) t * ellPNorm p s := by
  by_cases h1 : p = 1
  · subst h1
    rw [dualExp_one, ellPNorm_top, ellPNorm_one, mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc t i * s i ≤ |t i * s i| := le_abs_self _
      _ = |t i| * |s i| := abs_mul _ _
      _ ≤ ‖t‖ * |s i| := mul_le_mul_of_nonneg_right (norm_le_pi_norm t i) (abs_nonneg _)
  · by_cases htop : p = ⊤
    · subst htop
      rw [dualExp_top, ellPNorm_one, ellPNorm_top, sum_mul]
      refine sum_le_sum fun i _ => ?_
      calc t i * s i ≤ |t i * s i| := le_abs_self _
        _ = |t i| * |s i| := abs_mul _ _
        _ ≤ |t i| * ‖s‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm s i) (abs_nonneg _)
    · have hp_gt : 1 < p.toReal := by
        have hlt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne Fact.out (Ne.symm h1)
        simpa using ENNReal.toReal_strict_mono htop hlt
      have hq_pos : 0 < p.toReal / (p.toReal - 1) := div_pos (by linarith) (by linarith)
      have hdual : (dualExp p).toReal = p.toReal / (p.toReal - 1) := by
        simp [dualExp, h1, htop, ENNReal.toReal_ofReal hq_pos.le]
      have hconj : Real.HolderConjugate (dualExp p).toReal p.toReal := by
        rw [Real.holderConjugate_iff, hdual]
        refine ⟨by rw [one_lt_div (by linarith)]; linarith, ?_⟩
        field_simp
        ring
      have hholder := Real.inner_le_Lp_mul_Lq (univ : Finset ι) (fun i => |t i|) (fun i => |s i|)
        hconj
      simp only [abs_abs] at hholder
      have hsum : dotProduct t s ≤ ∑ i, |t i| * |s i| :=
        sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_mul _ _)
      refine hsum.trans (hholder.trans_eq ?_)
      rw [ellPNorm, ellPNorm, PiLp.norm_eq_sum (by linarith [hconj.lt]),
        PiLp.norm_eq_sum (by linarith)]
      simp only [Real.norm_eq_abs]

/-- **Observation 2.1**: For any `p ∈ [1, ∞]` and vector `s : ι → ℝ` on a nonempty finite index
set `ι`, `‖s‖_{ℓ_p} = sup_{‖t‖_{ℓ_{p*}} = 1} ⟨t, s⟩_c`. -/
theorem ellPNorm_eq_sSup_dotProduct [Nonempty ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ι → ℝ) :
    ellPNorm p s =
      sSup { r : ℝ | ∃ t : ι → ℝ, ellPNorm (dualExp p) t = 1 ∧ r = dotProduct t s } := by
  classical
  set S : Set ℝ := { r : ℝ | ∃ t : ι → ℝ, ellPNorm (dualExp p) t = 1 ∧ r = dotProduct t s }
  have hbdd : BddAbove S := ⟨ellPNorm p s, by
    rintro r ⟨t, ht, rfl⟩
    calc dotProduct t s ≤ ellPNorm (dualExp p) t * ellPNorm p s :=
          dotProduct_le_ellPNorm_mul_dual p t s
      _ = ellPNorm p s := by rw [ht, one_mul]⟩
  have hmem : ellPNorm p s ∈ S := by
    by_cases h1 : p = 1
    · subst h1
      let t : ι → ℝ := fun i => if 0 ≤ s i then 1 else -1
      refine ⟨t, ?_, ?_⟩
      · rw [dualExp_one, ellPNorm_top]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          dsimp only [t]; split_ifs <;> simp) ?_
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have h1' : ‖t i₀‖ = 1 := by dsimp only [t]; split_ifs <;> simp
        exact h1'.symm.trans_le (norm_le_pi_norm t i₀)
      · rw [ellPNorm_one]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [t]
        split_ifs with hs
        · rw [one_mul, abs_of_nonneg hs]
        · rw [neg_one_mul, abs_of_neg (not_le.1 hs)]
    · by_cases htop : p = ⊤
      · subst htop
        obtain ⟨i₀, _, hi₀⟩ := exists_max_image (univ : Finset ι) (fun i => |s i|) univ_nonempty
        let σ : ℝ := if 0 ≤ s i₀ then 1 else -1
        let t : ι → ℝ := Pi.single i₀ σ
        have hσabs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> simp
        refine ⟨t, ?_, ?_⟩
        · rw [dualExp_top, ellPNorm_one]
          simp only [t, Pi.single_apply, apply_ite abs, abs_zero, sum_ite_eq', mem_univ,
            ↓reduceIte, hσabs]
        · have hnorm : ‖s‖ = |s i₀| := by
            refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm s i₀)
            exact hi₀ i (mem_univ i)
          rw [ellPNorm_top, hnorm, dotProduct]
          simp only [t, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
          dsimp only [σ]
          split_ifs with hs
          · rw [one_mul, abs_of_nonneg hs]
          · rw [neg_one_mul, abs_of_neg (not_le.1 hs)]
      · have hp_gt : 1 < p.toReal := by
          have hlt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne Fact.out (Ne.symm h1)
          simpa using ENNReal.toReal_strict_mono htop hlt
        have hq_pos : 0 < p.toReal / (p.toReal - 1) := div_pos (by linarith) (by linarith)
        have hdual : (dualExp p).toReal = p.toReal / (p.toReal - 1) := by
          simp [dualExp, h1, htop, ENNReal.toReal_ofReal hq_pos.le]
        have hdual_pos : 0 < (dualExp p).toReal := by linarith
        by_cases hs0 : ellPNorm p s = 0
        · obtain ⟨i₀⟩ := ‹Nonempty ι›
          have hs_eq : s = 0 := by
            have h0 : WithLp.toLp p s = 0 := norm_eq_zero.1 hs0
            exact funext fun i => congrFun (congrArg WithLp.ofLp h0) i
          refine ⟨Pi.single i₀ (1 : ℝ), ?_, ?_⟩
          · rw [ellPNorm, PiLp.norm_eq_sum hdual_pos]
            have hterm (x : ι) : ‖(Pi.single i₀ (1 : ℝ) : ι → ℝ) x‖ ^ (dualExp p).toReal =
                if x = i₀ then 1 else 0 := by
              by_cases hx : x = i₀
              · subst hx; simp
              · simp [hx, Real.zero_rpow hdual_pos.ne']
            simp_rw [hterm]
            simp
          · simp [hs_eq]
        · set c := ellPNorm p s
          have hc : 0 < c := lt_of_le_of_ne (ellPNorm_nonneg p s) (Ne.symm hs0)
          let t : ι → ℝ := fun i => (if 0 ≤ s i then 1 else -1) * (|s i| / c) ^ (p.toReal - 1)
          have hsum_s : ∑ i, |s i| ^ p.toReal = c ^ p.toReal := by
            have hcdef : c = (∑ i, |s i| ^ p.toReal) ^ (1 / p.toReal) := by
              rw [show c = ellPNorm p s from rfl, ellPNorm, PiLp.norm_eq_sum (by linarith)]
              simp [Real.norm_eq_abs]
            rw [hcdef, ← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel (by linarith), Real.rpow_one]
          have ht_abs (i : ι) : |t i| = (|s i| / c) ^ (p.toReal - 1) := by
            dsimp only [t]
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc.le) _)]
            split_ifs <;> simp
          refine ⟨t, ?_, ?_⟩
          · rw [ellPNorm, PiLp.norm_eq_sum hdual_pos]
            simp only [Real.norm_eq_abs, ht_abs, hdual]
            have hpow (i : ι) : ((|s i| / c) ^ (p.toReal - 1)) ^ (p.toReal / (p.toReal - 1)) =
                (|s i| / c) ^ p.toReal := by
              rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hc.le),
                mul_div_cancel₀ _ (by linarith)]
            simp_rw [hpow, Real.div_rpow (abs_nonneg _) hc.le, ← sum_div, hsum_s,
              div_self (Real.rpow_pos_of_pos hc _).ne', Real.one_rpow]
          · have hterm (i : ι) : t i * s i = |s i| ^ p.toReal / c ^ (p.toReal - 1) := by
              dsimp only [t]
              have hsgn : (if 0 ≤ s i then (1 : ℝ) else -1) * s i = |s i| := by
                split_ifs with h
                · rw [one_mul, abs_of_nonneg h]
                · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
              calc (if 0 ≤ s i then (1 : ℝ) else -1) * (|s i| / c) ^ (p.toReal - 1) * s i
                  = ((if 0 ≤ s i then (1 : ℝ) else -1) * s i) *
                      ((|s i| ^ (p.toReal - 1)) / c ^ (p.toReal - 1)) := by
                    rw [Real.div_rpow (abs_nonneg _) hc.le]; ring
                _ = |s i| * |s i| ^ (p.toReal - 1) / c ^ (p.toReal - 1) := by rw [hsgn]; ring
                _ = |s i| ^ p.toReal / c ^ (p.toReal - 1) := by
                    rcases eq_or_lt_of_le (abs_nonneg (s i)) with h0 | hpos
                    · rw [← h0, zero_mul, Real.zero_rpow (by linarith), zero_div]
                    · rw [← Real.rpow_one_add' hpos.le (by linarith), add_sub_cancel]
            rw [dotProduct]
            simp_rw [hterm, ← sum_div, hsum_s, ← Real.rpow_sub hc, sub_sub_cancel, Real.rpow_one]
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨ellPNorm p s, hmem⟩ ?_)
  rintro r ⟨t, ht, rfl⟩
  calc dotProduct t s ≤ ellPNorm (dualExp p) t * ellPNorm p s :=
        dotProduct_le_ellPNorm_mul_dual p t s
    _ = ellPNorm p s := by rw [ht, one_mul]

end PNorms

section OperatorNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Definition 2.2**: For `p, q ∈ [1, ∞]` and a matrix `A : Matrix m n ℝ`, the operator norm
`‖A‖_{ℓ_p → ℓ_q}` of `A : ℓ_p^n → ℓ_q^m`. -/
noncomputable def opNormPQ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : Matrix m n ℝ) : ℝ :=
  ‖(Matrix.toLpLin p q A).toContinuousLinearMap‖

/-- The operator norm is nonnegative. -/
theorem opNormPQ_nonneg (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : Matrix m n ℝ) :
    0 ≤ opNormPQ p q A :=
  norm_nonneg _

/-- Operator norm inequality `‖A s‖_{ℓ_q} ≤ ‖A‖_{ℓ_p → ℓ_q} · ‖s‖_{ℓ_p}`. -/
theorem ellPNorm_mulVec_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (A : Matrix m n ℝ)
    (s : n → ℝ) : ellPNorm q (A *ᵥ s) ≤ opNormPQ p q A * ellPNorm p s := by
  simpa [ellPNorm, opNormPQ, Matrix.toLpLin_apply] using
    (Matrix.toLpLin p q A).toContinuousLinearMap.le_opNorm (WithLp.toLp p s)

/-- Upper bound criterion for `opNormPQ`. -/
theorem opNormPQ_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : Matrix m n ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ s : n → ℝ, ellPNorm q (A *ᵥ s) ≤ C * ellPNorm p s) :
    opNormPQ p q A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => by
    simpa [ellPNorm, Matrix.toLpLin_apply] using h (WithLp.ofLp x)

/-- **Definition 2.2 (ratio form)**: On a nonempty domain `n`, `‖A‖_{ℓ_p → ℓ_q}` equals
`sup_{s ≠ 0} ‖A s‖_{ℓ_q} / ‖s‖_{ℓ_p}`. -/
theorem opNormPQ_eq_sSup_div [Nonempty n] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : Matrix m n ℝ) :
    opNormPQ p q A =
      sSup { r : ℝ | ∃ s : n → ℝ, s ≠ 0 ∧ r = ellPNorm q (A *ᵥ s) / ellPNorm p s } := by
  set S : Set ℝ := { r : ℝ | ∃ s : n → ℝ, s ≠ 0 ∧ r = ellPNorm q (A *ᵥ s) / ellPNorm p s }
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let e0 : n → ℝ := Pi.single j₀ (1 : ℝ)
  have he0 : e0 ≠ 0 := fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e0] using congrFun h j₀)
  have hmem0 : ellPNorm q (A *ᵥ e0) / ellPNorm p e0 ∈ S := ⟨e0, he0, rfl⟩
  have hle_op : ∀ r ∈ S, r ≤ opNormPQ p q A := by
    rintro r ⟨s, hs, rfl⟩
    have hpos : 0 < ellPNorm p s := by
      rw [ellPNorm, norm_pos_iff]
      intro h0
      exact hs (funext fun j => congrFun (congrArg WithLp.ofLp h0) j)
    exact (div_le_iff₀ hpos).2 (ellPNorm_mulVec_le p q A s)
  have hbdd : BddAbove S := ⟨opNormPQ p q A, hle_op⟩
  refine le_antisymm ?_ (csSup_le ⟨_, hmem0⟩ hle_op)
  refine opNormPQ_le p q (le_trans (div_nonneg (ellPNorm_nonneg _ _) (ellPNorm_nonneg _ _))
    (le_csSup hbdd hmem0)) fun s => ?_
  by_cases hs : s = 0
  · subst hs; simp [ellPNorm]
  · have hpos : 0 < ellPNorm p s := by
      rw [ellPNorm, norm_pos_iff]
      intro h0
      exact hs (funext fun j => congrFun (congrArg WithLp.ofLp h0) j)
    exact (div_le_iff₀ hpos).1 (le_csSup hbdd ⟨s, hs, rfl⟩)

/-- The **Grothendieck norm** `‖A‖_{ℓ_∞ → ℓ_1}` of a real matrix `A : Matrix m n ℝ`. -/
noncomputable def grothendieckNorm (A : Matrix m n ℝ) : ℝ :=
  opNormPQ ⊤ 1 A

/-- Hypercube bilinear value of `A` evaluated at Boolean sign vectors `(s, t)`. -/
def hypercubeBilinear (A : Matrix m n ℝ) (s : n → Bool) (t : m → Bool) : ℝ :=
  dotProduct (fun i => signVal (t i)) (A *ᵥ fun j => signVal (s j))

/-- Sign vectors have `ℓ_∞` norm at most `1`. -/
private theorem ellPNorm_top_sign_le_one {α : Type*} [Fintype α] {s : α → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : ellPNorm ⊤ s ≤ 1 := by
  rw [ellPNorm_top]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rcases hs i with h | h <;> simp [h]

/-- **Fact 2.3 (hypercube form)**: For any real `m × n` matrix `A`,
`‖A‖_{ℓ_∞ → ℓ_1} = sup_{s ∈ {±1}^n, t ∈ {±1}^m} ⟨t, A s⟩_c`. -/
theorem grothendieckNorm_eq_sSup_pmOne (A : Matrix m n ℝ) :
    grothendieckNorm A =
      sSup { r : ℝ | ∃ (s : n → ℝ) (t : m → ℝ),
        (∀ j, s j = 1 ∨ s j = -1) ∧ (∀ i, t i = 1 ∨ t i = -1) ∧ r = dotProduct t (A *ᵥ s) } := by
  classical
  set S : Set ℝ := { r : ℝ | ∃ (s : n → ℝ) (t : m → ℝ),
    (∀ j, s j = 1 ∨ s j = -1) ∧ (∀ i, t i = 1 ∨ t i = -1) ∧ r = dotProduct t (A *ᵥ s) }
  have hne : S.Nonempty :=
    ⟨dotProduct (fun _ => 1) (A *ᵥ fun _ => 1), fun _ => 1, fun _ => 1,
      fun _ => Or.inl rfl, fun _ => Or.inl rfl, rfl⟩
  have hle_gn : ∀ r ∈ S, r ≤ grothendieckNorm A := by
    rintro r ⟨s, t, hs, ht, rfl⟩
    have hdual : dotProduct t (A *ᵥ s) ≤ ellPNorm ⊤ t * ellPNorm 1 (A *ᵥ s) := by
      simpa [dualExp_one] using dotProduct_le_ellPNorm_mul_dual 1 t (A *ᵥ s)
    calc dotProduct t (A *ᵥ s)
        ≤ ellPNorm ⊤ t * ellPNorm 1 (A *ᵥ s) := hdual
      _ ≤ 1 * ellPNorm 1 (A *ᵥ s) :=
          mul_le_mul_of_nonneg_right (ellPNorm_top_sign_le_one ht) (ellPNorm_nonneg _ _)
      _ = ellPNorm 1 (A *ᵥ s) := one_mul _
      _ ≤ grothendieckNorm A * ellPNorm ⊤ s := ellPNorm_mulVec_le ⊤ 1 A s
      _ ≤ grothendieckNorm A * 1 :=
          mul_le_mul_of_nonneg_left (ellPNorm_top_sign_le_one hs) (opNormPQ_nonneg _ _ _)
      _ = grothendieckNorm A := mul_one _
  have hbdd : BddAbove S := ⟨grothendieckNorm A, hle_gn⟩
  have hS_nonneg : 0 ≤ sSup S := by
    have hneg : dotProduct (fun _ => (-1 : ℝ)) (A *ᵥ fun _ => 1) =
        -dotProduct (fun _ => (1 : ℝ)) (A *ᵥ fun _ => 1) := by
      simp [dotProduct]
    rcases le_total (0 : ℝ) (dotProduct (fun _ => (1 : ℝ)) (A *ᵥ fun _ => 1)) with h | h
    · exact h.trans (le_csSup hbdd ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl,
        fun _ => Or.inl rfl, rfl⟩)
    · have h' : 0 ≤ dotProduct (fun _ => (-1 : ℝ)) (A *ᵥ fun _ => 1) := by linarith
      exact h'.trans (le_csSup hbdd ⟨fun _ => 1, fun _ => -1, fun _ => Or.inl rfl,
        fun _ => Or.inr rfl, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne hle_gn)
  refine opNormPQ_le ⊤ 1 hS_nonneg fun s => ?_
  by_cases hs0 : ellPNorm ⊤ s = 0
  · have hsz : s = 0 := by
      rw [ellPNorm_top] at hs0
      exact norm_eq_zero.1 hs0
    simp [hsz]
  · set c := ellPNorm ⊤ s
    have hc : 0 < c := lt_of_le_of_ne (ellPNorm_nonneg ⊤ s) (Ne.symm hs0)
    let u : n → ℝ := fun j => s j / c
    have hu (j : n) : |u j| ≤ 1 := by
      dsimp only [u]
      rw [abs_div, abs_of_pos hc, div_le_one hc]
      have hj : ‖s j‖ ≤ ‖s‖ := norm_le_pi_norm s j
      simpa only [Real.norm_eq_abs, ← ellPNorm_top] using hj
    let t : m → ℝ := fun i => if 0 ≤ (A *ᵥ u) i then 1 else -1
    let s' : n → ℝ := fun j => if 0 ≤ (Aᵀ *ᵥ t) j then 1 else -1
    have h1 : ellPNorm 1 (A *ᵥ u) = dotProduct t (A *ᵥ u) := by
      rw [ellPNorm_one, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [t]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
    have h2 : dotProduct t (A *ᵥ u) ≤ dotProduct t (A *ᵥ s') := by
      rw [dotProduct_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct, dotProduct]
      refine sum_le_sum fun j _ => ?_
      dsimp only [s']
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu j)) h
      · have hneg : (Aᵀ *ᵥ t) j < 0 := not_le.1 h
        have hlo : -1 ≤ u j := (abs_le.1 (hu j)).1
        nlinarith
    have hscale : ellPNorm 1 (A *ᵥ s) = c * ellPNorm 1 (A *ᵥ u) := by
      have hAu : A *ᵥ s = c • (A *ᵥ u) := by
        ext i
        simp only [u, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        field_simp
      rw [hAu, ellPNorm_one, ellPNorm_one, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [abs_mul, abs_of_pos hc]
    rw [hscale, h1, mul_comm]
    refine mul_le_mul_of_nonneg_right (h2.trans (le_csSup hbdd ?_)) hc.le
    exact ⟨s', t, fun j => by dsimp only [s']; split_ifs <;> simp,
      fun i => by dsimp only [t]; split_ifs <;> simp, rfl⟩

/-- **Fact 2.3 (finite maximum over Boolean functions)**: `‖A‖_{ℓ_∞ → ℓ_1}` is attained as the
maximum of `hypercubeBilinear A s t` over `(n → Bool) × (m → Bool)`. -/
theorem grothendieckNorm_eq_sup'_bool [DecidableEq m] (A : Matrix m n ℝ) :
    grothendieckNorm A =
      (univ : Finset ((n → Bool) × (m → Bool))).sup' univ_nonempty
        (fun p => hypercubeBilinear A p.1 p.2) := by
  classical
  rw [grothendieckNorm_eq_sSup_pmOne]
  set S : Set ℝ := { r : ℝ | ∃ (s : n → ℝ) (t : m → ℝ),
    (∀ j, s j = 1 ∨ s j = -1) ∧ (∀ i, t i = 1 ∨ t i = -1) ∧ r = dotProduct t (A *ᵥ s) }
  set M := (univ : Finset ((n → Bool) × (m → Bool))).sup' univ_nonempty
    (fun p => hypercubeBilinear A p.1 p.2)
  have hmem_of_bool (p : (n → Bool) × (m → Bool)) : hypercubeBilinear A p.1 p.2 ∈ S :=
    ⟨fun j => signVal (p.1 j), fun i => signVal (p.2 i),
      fun j => by cases hp : p.1 j <;> simp [hp, signVal],
      fun i => by cases hp : p.2 i <;> simp [hp, signVal], rfl⟩
  have hle_M : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨s, t, hs, ht, rfl⟩
    let sb : n → Bool := fun j => decide (s j = -1)
    let tb : m → Bool := fun i => decide (t i = -1)
    have hsb : (fun j => signVal (sb j)) = s := funext fun j => by
      rcases hs j with h | h
      · simp [sb, h, signVal]
        norm_num
      · simp [sb, h, signVal]
    have htb : (fun i => signVal (tb i)) = t := funext fun i => by
      rcases ht i with h | h
      · simp [tb, h, signVal]
        norm_num
      · simp [tb, h, signVal]
    have heq : dotProduct t (A *ᵥ s) = hypercubeBilinear A sb tb := by
      rw [hypercubeBilinear, hsb, htb]
    rw [heq]
    exact le_sup' (fun p : (n → Bool) × (m → Bool) => hypercubeBilinear A p.1 p.2)
      (mem_univ (sb, tb))
  refine le_antisymm (csSup_le ⟨_, hmem_of_bool (fun _ => false, fun _ => false)⟩ hle_M) ?_
  exact sup'_le _ _ fun p _ => le_csSup ⟨M, hle_M⟩ (hmem_of_bool p)

/-- **Fact 2.3 (transpose invariance)**: `‖Aᵀ‖_{ℓ_∞ → ℓ_1} = ‖A‖_{ℓ_∞ → ℓ_1}`. -/
theorem grothendieckNorm_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    grothendieckNorm Aᵀ = grothendieckNorm A := by
  rw [grothendieckNorm_eq_sSup_pmOne, grothendieckNorm_eq_sSup_pmOne]
  congr 1
  ext r
  constructor <;> rintro ⟨s, t, hs, ht, rfl⟩
  · refine ⟨t, s, ht, hs, ?_⟩
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose, dotProduct_comm]
  · refine ⟨t, s, ht, hs, ?_⟩
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Grothendieck norm of a `Cslib.RowTable ℚ`, computed on its real-cast matrix. -/
noncomputable def ratTableGrothendieckNorm (T : Cslib.RowTable ℚ) : ℝ :=
  grothendieckNorm (T.toMatrix.map (Rat.cast : ℚ → ℝ))

/-- `ratTableGrothendieckNorm T` equals `grothendieckNorm` of its real-cast matrix. -/
theorem ratTableGrothendieckNorm_eq (T : Cslib.RowTable ℚ) :
    ratTableGrothendieckNorm T = grothendieckNorm (T.toMatrix.map (Rat.cast : ℚ → ℝ)) := by rfl

/-- The gap promise problem for approximating the Grothendieck norm `‖·‖_{ℓ_∞ → ℓ_1}` on rational
matrices `T : Cslib.RowTable ℚ` with completeness threshold `c T` and soundness threshold `s T`. -/
noncomputable def GapGrothendieck (c s : Cslib.RowTable ℚ → ℝ) :
    Cslib.Complexity.PromiseProblem (Cslib.RowTable ℚ) :=
  Cslib.Complexity.PromiseProblem.gapMax ratTableGrothendieckNorm c s

/-- Membership in the yes-instances of `GapGrothendieck`. -/
theorem mem_yes_gapGrothendieck {c s : Cslib.RowTable ℚ → ℝ} {T : Cslib.RowTable ℚ} :
    T ∈ (GapGrothendieck c s).yes ↔ c T ≤ ratTableGrothendieckNorm T := by
  unfold GapGrothendieck
  exact Cslib.Complexity.PromiseProblem.mem_yes_gapMax

/-- Membership in the no-instances of `GapGrothendieck`. -/
theorem mem_no_gapGrothendieck {c s : Cslib.RowTable ℚ → ℝ} {T : Cslib.RowTable ℚ} :
    T ∈ (GapGrothendieck c s).no ↔ ratTableGrothendieckNorm T ≤ s T ∧ s T < c T := by
  unfold GapGrothendieck
  exact Cslib.Complexity.PromiseProblem.mem_no_gapMax

/-- The ratio-`γ` gap promise problem for approximating the Grothendieck norm on rational
matrices: instances are pairs `(T, θ)` where `T` is a rational matrix and `θ > 0` is a rational
threshold separating `‖T‖_{ℓ_∞ → ℓ_1} ≥ γ · θ` (yes-instances) from `‖T‖_{ℓ_∞ → ℓ_1} ≤ θ`
(no-instances). -/
noncomputable def GapGrothendieckRatio (γ : ℝ) :
    Cslib.Complexity.PromiseProblem (Cslib.RowTable ℚ × ℚ) :=
  (Cslib.Complexity.PromiseProblem.gapMax
    (fun p : Cslib.RowTable ℚ × ℚ => ratTableGrothendieckNorm p.1)
    (fun p => γ * (p.2 : ℝ))
    (fun p => (p.2 : ℝ))).restrict { p | 0 < p.2 }

/-- Membership in the yes-instances of `GapGrothendieckRatio`. -/
theorem mem_yes_gapGrothendieckRatio {γ : ℝ} {p : Cslib.RowTable ℚ × ℚ} :
    p ∈ (GapGrothendieckRatio γ).yes ↔ γ * (p.2 : ℝ) ≤ ratTableGrothendieckNorm p.1 ∧ 0 < p.2 := by
  unfold GapGrothendieckRatio
  rw [Cslib.Complexity.PromiseProblem.yes_restrict]
  exact and_congr_left fun _ => Cslib.Complexity.PromiseProblem.mem_yes_gapMax

/-- Membership in the no-instances of `GapGrothendieckRatio`. -/
theorem mem_no_gapGrothendieckRatio {γ : ℝ} {p : Cslib.RowTable ℚ × ℚ} :
    p ∈ (GapGrothendieckRatio γ).no ↔
      (ratTableGrothendieckNorm p.1 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < γ * (p.2 : ℝ)) ∧ 0 < p.2 := by
  unfold GapGrothendieckRatio
  rw [Cslib.Complexity.PromiseProblem.no_restrict]
  exact and_congr_left fun _ => Cslib.Complexity.PromiseProblem.mem_no_gapMax

end OperatorNorm

end Papers.lipics_itcs_2022_22
