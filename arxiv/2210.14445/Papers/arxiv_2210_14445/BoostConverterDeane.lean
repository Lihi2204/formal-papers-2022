module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14445.BoostConverterIntervals
public import Papers.arxiv_2210_14445.CubicLRR

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deane's Boost Converter Parameters, Regime Certification, and Criticality Crossing

This module completes Section 5 (`\ref{sec:powerConverters}`) of Fatoyinbo and Simpson
(`arXiv:2210.14445v1`) for Deane's boost converter circuit parameters
(`\eqref{eq:powerConverterParameters}`, lines 932–1024):

1. **Subset `(vii)` & uniform interval certification on `R ∈ [16, 20]`**:
   `zetaThreeDiscriminant_neg_on_deane_box` and `deane_interval_uniform_properties` prove uniformly
   across `R ∈ [16, 20]` that `0 < grazingSystemDet P`, the grazing `RR`-cycle is genuinely
   period-2, `det Dg_R < 0 < det Dg_L`, `sin(ω T) ≠ 0`, `(δ_L, δ_R)` lies in subset `(vii)`,
   `leftPieceMatrix τ_L δ_L` lies in the red fixed-point strip, and all hypotheses of
   `criticality_flip_bcnf` hold.
2. **Transversality & second-iterate normal-form conjugacy**: `transversalityCoeff_boostShifted`
   establishes `c = grazingSystemDet P`, and `deane_twenty_normalForm_conjugacy` instantiates the
   sign-reversing normal-form conjugacy (`\eqref{eq:secondIterate}` → `\eqref{eq:bcnf}`) at
   `R = 20`.
3. **Nominal evaluation (`R = 20`) & codimension-2 criticality crossing (`R ∈ (16.86, 16.87)`)**:
   `deane_twenty_certified`, `deane_twenty_unique_fixedPt_neg_mu`,
   `deane_eighteen_criticality_pos`, `deane_sixteen_criticality_neg`,
   `exists_criticality_crossing_boost`, and `deane_criticality_flip_uniform`.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 5, `\eqref{eq:powerConverterParameters}` and lines 932–1024.
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Filter Matrix Real Topology Asymptotics

/-! ### 1. Discriminant Enclosure and Uniform Properties on `R ∈ [16, 20]` -/

/-- On the box `0 ≤ δ_L ≤ 4/25`, `-13/50 ≤ δ_R ≤ -1/10`, the Appendix A cubic discriminant
`zetaThreeDiscriminant δ_L δ_R` is strictly negative, placing `(δ_L, δ_R)` inside subset
`(vii)` whenever `γ_3(δ_L) < δ_R`. -/
theorem zetaThreeDiscriminant_neg_on_deane_box {δL δR : ℝ}
    (hL0 : 0 ≤ δL) (hL1 : δL ≤ 4 / 25) (hR0 : -13 / 50 ≤ δR) (hR1 : δR ≤ -1 / 10) :
    zetaThreeDiscriminant δL δR < 0 := by
  let u : ℝ := 4 / 25 - δL
  let s : ℝ := -1 / 10 - δR
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 4 / 25 := by dsimp only [u]; linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 4 / 25 := by dsimp only [s]; linarith
  have hdL : δL = 4 / 25 - u := by dsimp only [u]; ring
  have hdR : δR = -(1 / 10 + s) := by dsimp only [s]; ring
  let posPart : ℝ :=
    (104676003 / 156250000) * s ^ 2 + (4430059 / 78125) * (u * s ^ 3) +
    (26834 / 3125) * (u * s ^ 6) + (229117 / 6250) * (u ^ 2 * s ^ 3) +
    (191497 / 2500) * (u ^ 2 * s ^ 4) + (10269 / 2500000) * u ^ 3 +
    (2267 / 15625) * (u ^ 3 * s) + (9461 / 5000) * (u ^ 3 * s ^ 2) +
    (1344 / 125) * (u ^ 3 * s ^ 3) + (1099 / 50) * (u ^ 3 * s ^ 4) +
    u ^ 4 * s ^ 5 + 5 * (u ^ 4 * s ^ 6)
  let negPart : ℝ :=
    (210037888497 / 3906250000) * s + (102009423 / 3906250) * s ^ 3 +
    (51317813 / 1562500) * s ^ 4 + (3509129 / 390625) * s ^ 5 +
    (306239 / 78125) * s ^ 6 + (6558628091 / 1562500000) * u +
    (3851134109 / 78125000) * (u * s) + (209582709 / 3125000) * (u * s ^ 2) +
    (1495201 / 31250) * (u * s ^ 4) + (337186 / 15625) * (u * s ^ 5) +
    (34916533 / 125000000) * u ^ 2 + (33677697 / 6250000) * (u ^ 2 * s) +
    (5775547 / 250000) * (u ^ 2 * s ^ 2) + (32609 / 625) * (u ^ 2 * s ^ 5) +
    (1489 / 125) * (u ^ 2 * s ^ 6) + (176 / 25) * (u ^ 3 * s ^ 5) +
    (186 / 5) * (u ^ 3 * s ^ 6) + (63 / 200000) * u ^ 4 +
    (127 / 10000) * (u ^ 4 * s) + (77 / 400) * (u ^ 4 * s ^ 2) +
    (13 / 10) * (u ^ 4 * s ^ 3) + (13 / 4) * (u ^ 4 * s ^ 4)
  have hid : zetaThreeDiscriminant δL δR =
      -31764468423 / 78125000000 + posPart - negPart := by
    rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def, hdL, hdR]
    dsimp only [posPart, negPart]
    ring
  have hneg_nn : 0 ≤ negPart := by dsimp only [negPart]; positivity
  have hs2 : s ^ 2 ≤ (4 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
  have hs3 : s ^ 3 ≤ (4 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
  have hs4 : s ^ 4 ≤ (4 / 25 : ℝ) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
  have hs5 : s ^ 5 ≤ (4 / 25 : ℝ) ^ 5 := pow_le_pow_left₀ hs0 hs1 5
  have hs6 : s ^ 6 ≤ (4 / 25 : ℝ) ^ 6 := pow_le_pow_left₀ hs0 hs1 6
  have hu2 : u ^ 2 ≤ (4 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
  have hu3 : u ^ 3 ≤ (4 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
  have hu4 : u ^ 4 ≤ (4 / 25 : ℝ) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
  have hus3 : u * s ^ 3 ≤ (4 / 25) * (4 / 25) ^ 3 :=
    mul_le_mul hu1 hs3 (pow_nonneg hs0 3) (by norm_num)
  have hus6 : u * s ^ 6 ≤ (4 / 25) * (4 / 25) ^ 6 :=
    mul_le_mul hu1 hs6 (pow_nonneg hs0 6) (by norm_num)
  have hu2s3 : u ^ 2 * s ^ 3 ≤ (4 / 25) ^ 2 * (4 / 25) ^ 3 :=
    mul_le_mul hu2 hs3 (pow_nonneg hs0 3) (by norm_num)
  have hu2s4 : u ^ 2 * s ^ 4 ≤ (4 / 25) ^ 2 * (4 / 25) ^ 4 :=
    mul_le_mul hu2 hs4 (pow_nonneg hs0 4) (by norm_num)
  have hu3s1 : u ^ 3 * s ≤ (4 / 25) ^ 3 * (4 / 25) :=
    mul_le_mul hu3 hs1 hs0 (by norm_num)
  have hu3s2 : u ^ 3 * s ^ 2 ≤ (4 / 25) ^ 3 * (4 / 25) ^ 2 :=
    mul_le_mul hu3 hs2 (pow_nonneg hs0 2) (by norm_num)
  have hu3s3 : u ^ 3 * s ^ 3 ≤ (4 / 25) ^ 3 * (4 / 25) ^ 3 :=
    mul_le_mul hu3 hs3 (pow_nonneg hs0 3) (by norm_num)
  have hu3s4 : u ^ 3 * s ^ 4 ≤ (4 / 25) ^ 3 * (4 / 25) ^ 4 :=
    mul_le_mul hu3 hs4 (pow_nonneg hs0 4) (by norm_num)
  have hu4s5 : u ^ 4 * s ^ 5 ≤ (4 / 25) ^ 4 * (4 / 25) ^ 5 :=
    mul_le_mul hu4 hs5 (pow_nonneg hs0 5) (by norm_num)
  have hu4s6 : u ^ 4 * s ^ 6 ≤ (4 / 25) ^ 4 * (4 / 25) ^ 6 :=
    mul_le_mul hu4 hs6 (pow_nonneg hs0 6) (by norm_num)
  have hpos_ub : -31764468423 / 78125000000 + posPart < 0 := by
    dsimp only [posPart]
    linarith only [hs2, hus3, hus6, hu2s3, hu2s4, hu3, hu3s1, hu3s2, hu3s3, hu3s4, hu4s5, hu4s6]
  linarith only [hid, hneg_nn, hpos_ub]

private lemma gammaThreeCurve_lt_of_mul_sq_lt {δL δR : ℝ}
    (hδL : 0 < δL) (hδR : δR < 0) (hmul : δL * δR ^ 2 < 1) :
    gammaThreeCurve δL < δR := by
  rw [gammaThreeCurve_def]
  have hs0 : 0 < Real.sqrt δL := Real.sqrt_pos.mpr hδL
  have hsq_lt : (-δR) ^ 2 < (1 / Real.sqrt δL) ^ 2 := by
    have h1 : δR ^ 2 < 1 / δL := (lt_div_iff₀ hδL).mpr (by linarith)
    have h2 : (1 / Real.sqrt δL) ^ 2 = 1 / δL := by rw [div_pow, one_pow, Real.sq_sqrt hδL.le]
    nlinarith
  have hneg : -δR < 1 / Real.sqrt δL := by
    have hpos : 0 < 1 / Real.sqrt δL := one_div_pos.mpr hs0
    nlinarith
  linarith [show -1 / Real.sqrt δL = -(1 / Real.sqrt δL) by ring]

private lemma deane_box_algebraic_post
    {τL δL τR δR τL_lo τL_hi δL_lo δL_hi τR_lo τR_hi δR_lo δR_hi : ℝ}
    (hτL : τL_lo ≤ τL ∧ τL ≤ τL_hi) (hδL : δL_lo ≤ δL ∧ δL ≤ δL_hi)
    (hτR : τR_lo ≤ τR ∧ τR ≤ τR_hi) (hδR : δR_lo ≤ δR ∧ δR ≤ δR_hi)
    (hτL_hi : τL_hi < 0) (hδL_lo : 0 < δL_lo) (hδL_hi : δL_hi ≤ 4 / 25)
    (hδR_lo : -13 / 50 ≤ δR_lo) (hδR_hi : δR_hi ≤ -1 / 10)
    (h1L : 0 < 1 + δL_lo + τL_lo) (h2L : τL_hi < δL_lo + 1)
    (hR_neg : 1 + δR_hi + τR_hi < 0) (htr_pos : 0 < τL_hi * τR_hi - δL_hi - δR_hi) :
    (τL < 0 ∧ 0 < δL ∧ δL ≤ 4 / 25 ∧ -13 / 50 ≤ δR ∧ δR ≤ -1 / 10) ∧
    (-δL - 1 < τL ∧ τL < δL + 1) ∧
    (-1 < δL * δR ∧ δL * δR < 1 ∧ -(1 + δL * δR) < τL * τR - δL - δR) ∧
    (0 < 1 + δL + τL ∧ 1 + δR + τR < 0) := by
  have hτL_neg : τL < 0 := lt_of_le_of_lt hτL.2 hτL_hi
  have hδL_pos : 0 < δL := lt_of_lt_of_le hδL_lo hδL.1
  have hδL_ub : δL ≤ 4 / 25 := le_trans hδL.2 hδL_hi
  have hδR_lb : -13 / 50 ≤ δR := le_trans hδR_lo hδR.1
  have hδR_ub : δR ≤ -1 / 10 := le_trans hδR.2 hδR_hi
  have hposL : 0 < 1 + δL + τL := by linarith only [h1L, hδL.1, hτL.1]
  have h2L' : τL < δL + 1 := by linarith only [h2L, hδL.1, hτL.2]
  have hnegR : 1 + δR + τR < 0 := by linarith only [hR_neg, hδR.2, hτR.2]
  have hτR_neg : τR < 0 := by linarith only [hnegR, hδR_lb]
  have hneg_prod : (-δR) * δL ≤ (13 / 50) * (4 / 25) :=
    mul_le_mul (by linarith only [hδR_lb]) hδL_ub hδL_pos.le (by norm_num)
  have hdet_gt : -1 < δL * δR := by linarith only [hneg_prod]
  have hdet_lt : δL * δR < 1 := by
    have hneg : δL * δR < 0 := mul_neg_of_pos_of_neg hδL_pos (by linarith only [hδR_ub])
    linarith only [hneg]
  have hτR_hi_neg : τR_hi < 0 := by linarith only [hR_neg, hδR_lo, hδR.1, hδR.2]
  have hprod : (-τL_hi) * (-τR_hi) ≤ (-τL) * (-τR) :=
    mul_le_mul (by linarith only [hτL.2]) (by linarith only [hτR.2])
      (by linarith only [hτR_hi_neg]) (by linarith only [hτL_neg])
  have hprod' : τL_hi * τR_hi ≤ τL * τR := by
    simpa only [neg_mul, mul_neg, neg_neg] using hprod
  have htr' : 0 < τL * τR - δL - δR := by linarith only [htr_pos, hprod', hδL.2, hδR.2]
  have hlow : -(1 + δL * δR) < τL * τR - δL - δR := by linarith only [hdet_gt, htr']
  exact ⟨⟨hτL_neg, hδL_pos, hδL_ub, hδR_lb, hδR_ub⟩,
    ⟨by linarith only [hposL], h2L'⟩, ⟨hdet_gt, hdet_lt, hlow⟩, ⟨hposL, hnegR⟩⟩

private abbrev deaneBoxProp (R : ℝ) (hR : 15 ≤ R) : Prop :=
  let P := deaneParamsAt R hR
  let Iref := grazingIref P; let v0 := grazingV0 P
  let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
  let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
  0 < grazingSystemDet P ∧ (0 ≤ v0 ∧ v0 ≤ 30) ∧
  P.VI < Real.exp (-P.T / (P.R * P.C)) * v0 ∧ Real.sin (boostFreq P * P.T) ≠ 0 ∧
  (τL < 0 ∧ 0 < δL ∧ δL ≤ 4 / 25 ∧ -13 / 50 ≤ δR ∧ δR ≤ -1 / 10) ∧
  (-δL - 1 < τL ∧ τL < δL + 1) ∧
  (-1 < δL * δR ∧ δL * δR < 1 ∧ -(1 + δL * δR) < τL * τR - δL - δR) ∧
  (0 < 1 + δL + τL ∧ 1 + δR + τR < 0)

private abbrev deaneBoxConds (r0 r1 e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ) : Prop :=
  let u0 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
    (1 / (2 * r0 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
  let u1 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
    (1 / (2 * r1 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
  let k_lo := 1 / (2 * r1 * (3 / 250000))
  let k_hi := 1 / (2 * r0 * (3 / 250000))
  let c1_lo := e1_lo * (cw_lo + k_lo * sw_lo)
  let c1_hi := e1_hi * (cw_hi + k_hi * sw_hi)
  let c2_lo := e1_lo * 1000 * sw_lo
  let c2_hi := e1_hi * 1000 * sw_hi
  let d1_lo := e1_lo * (250000 / 3) * sw_lo
  let d1_hi := e1_hi * (250000 / 3) * sw_hi
  let d2_lo := e1_hi * (k_lo * sw_lo - cw_hi)
  let d2_hi := e1_lo * (k_hi * sw_hi - cw_lo)
  let Δ_lo := (1 - c1_hi) * (d2_lo * e2_hi + 1) + c2_lo * d1_lo * e2_lo
  let Δ_hi := (1 - c1_lo) * (d2_hi * e2_lo + 1) + c2_hi * d1_hi * e2_hi
  let mB1_lo := (1 - c1_hi) * (10 / r1) + c2_lo * 10 + 1
  let mB1_hi := (1 - c1_lo) * (10 / r0) + c2_hi * 10 + 1
  let mB2_lo := -d1_hi * (10 / r0) + d2_lo * 10 + 10
  let mB2_hi := -d1_lo * (10 / r1) + d2_hi * 10 + 10
  let numI_lo := mB1_lo * (d2_lo * e2_hi + 1) - c2_hi * e2_hi * mB2_hi
  let numI_hi := mB1_hi * (d2_hi * e2_lo + 1) - c2_lo * e2_lo * mB2_lo
  let numV_lo := (1 - c1_hi) * mB2_lo + mB1_lo * d1_lo
  let numV_hi := (1 - c1_lo) * mB2_hi + mB1_hi * d1_hi
  let b11_lo := 1 - (e2_hi * (numV_hi / Δ_lo)) / 10
  let b11_hi := 1 - (e2_lo * (numV_lo / Δ_hi)) / 10
  let b21_lo := (25 / 3) * (numI_lo / Δ_hi)
  let b21_hi := (25 / 3) * (numI_hi / Δ_lo)
  let τL_lo := c1_lo * b11_hi ^ 2 - c2_hi * (b21_hi * (b11_hi + 1)) - d2_hi * e2_lo
  let τL_hi := c1_hi * b11_lo ^ 2 - c2_lo * (b21_lo * (b11_lo + 1)) - d2_lo * e2_hi
  let δL_lo := e2_lo ^ 2 * b11_hi ^ 2
  let δL_hi := e2_hi ^ 2 * b11_lo ^ 2
  let τR_hi := b11_hi * c1_lo - c2_lo * b21_lo - d2_lo * e2_hi
  let δR_lo := b11_lo * e2_hi ^ 2
  let δR_hi := b11_hi * e2_lo ^ 2
  0 ≤ e1_lo ∧ 0 ≤ e2_lo ∧ 0 ≤ cw_lo ∧ 0 < sw_lo ∧
  e1_lo ≤ expTaylor7 (1 / (2 * r0 * (3 / 250000)) * (1 / 10000)) ∧
  expTaylor7 (1 / (2 * r1 * (3 / 250000)) * (1 / 10000)) +
    (1 / (2 * r1 * (3 / 250000)) * (1 / 10000)) ^ 8 / 40320 ≤ e1_hi ∧
  e2_lo ≤ expTaylor7 ((1 / 10000) / (r0 * (3 / 250000))) ∧
  expTaylor7 ((1 / 10000) / (r1 * (3 / 250000))) +
    ((1 / 10000) / (r1 * (3 / 250000))) ^ 8 / 40320 ≤ e2_hi ∧
  cw_lo ≤ 1 - u1 / 2 + u0 ^ 2 / 24 - u1 ^ 3 / 720 + u0 ^ 4 / 40320 - u1 ^ 5 / 3628800 ∧
  1 - u0 / 2 + u1 ^ 2 / 24 - u0 ^ 3 / 720 + u1 ^ 4 / 40320 ≤ cw_hi ∧
  sw_lo ≤ (1 / 10000 : ℝ) * (1 - u1 / 6 + u0 ^ 2 / 120 - u1 ^ 3 / 5040 + u0 ^ 4 / 362880 -
    u1 ^ 5 / 39916800) ∧
  (1 / 10000 : ℝ) * (1 - u0 / 6 + u1 ^ 2 / 120 - u0 ^ 3 / 5040 + u1 ^ 4 / 362880) ≤ sw_hi ∧
  c1_hi ≤ 1 ∧ k_hi * sw_hi ≤ cw_lo ∧ -1 ≤ d2_lo * e2_hi ∧ 0 < Δ_lo ∧ 0 ≤ mB2_lo ∧
  0 ≤ numI_lo ∧ b11_hi ≤ 0 ∧ 0 ≤ b11_lo + 1 ∧
  0 ≤ numV_lo / Δ_hi ∧ numV_hi / Δ_lo ≤ 30 ∧
  10 < e2_lo * (numV_lo / Δ_hi) ∧
  τL_hi < 0 ∧ 0 < δL_lo ∧ δL_hi ≤ 4 / 25 ∧
  -13 / 50 ≤ δR_lo ∧ δR_hi ≤ -1 / 10 ∧
  0 < 1 + δL_lo + τL_lo ∧ τL_hi < δL_lo + 1 ∧
  1 + δR_hi + τR_hi < 0 ∧ 0 < τL_hi * τR_hi - δL_hi - δR_hi

private lemma deane_interval_box_summary {r0 r1 R : ℝ} (hr0 : 15 ≤ r0)
    (hR_box : r0 ≤ R ∧ R ≤ r1)
    {e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ}
    (hconds : deaneBoxConds r0 r1 e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi) :
    deaneBoxProp R (by linarith [hr0, hR_box.1]) := by
  let P := deaneParamsAt R (by linarith [hr0, hR_box.1])
  let Iref := grazingIref P; let v0 := grazingV0 P
  let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
  let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
  dsimp only [deaneBoxProp]
  dsimp only [deaneBoxConds] at hconds
  rcases hconds with ⟨he1_nn, he2_nn, hcw_nn, hsw_pos, he1_l, he1_u, he2_l, he2_u,
    hcw_l, hcw_u, hsw_l, hsw_u, hc1_1, hksw_cw, hd2e2, hΔ_pos, hmB2_nn, hnumI_nn,
    hb11_neg, hb11_p1, hv_nn, hv_ub, hev_gt, hτL_hi, hδL_lo, hδL_hi, hδR_lo, hδR_hi,
    h1L, h2L, hR_neg, htr_pos⟩
  have hcert := deane_interval_box_certified hr0 hR_box he1_nn he2_nn hcw_nn hsw_pos.le
    he1_l he1_u he2_l he2_u hcw_l hcw_u hsw_l hsw_u hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn
    hnumI_nn hb11_neg hb11_p1
  rcases hcert with ⟨hΔ, _, hv0, hτL, hδL, hτR, hδR, he2, hsw⟩
  have hΔ_pos' : 0 < grazingSystemDet P := lt_of_lt_of_le hΔ_pos hΔ.1
  have hv0_b : 0 ≤ v0 ∧ v0 ≤ 30 := ⟨le_trans hv_nn hv0.1, le_trans hv0.2 hv_ub⟩
  have hev_b : P.VI < Real.exp (-P.T / (P.R * P.C)) * v0 := by
    have hPVI : P.VI = 10 := deaneParamsAt_VI R _
    have hmul : 10 < Real.exp (-P.T / (P.R * P.C)) * v0 :=
      lt_of_lt_of_le hev_gt (mul_le_mul he2.1 hv0.1 hv_nn (Real.exp_pos _).le)
    rwa [hPVI]
  have hsin_ne : Real.sin (boostFreq P * P.T) ≠ 0 := by
    intro h0
    have hle : sw_lo ≤ 0 := by
      have := hsw.1
      rw [h0, zero_div] at this
      exact this
    linarith only [hsw_pos, hle]
  exact ⟨hΔ_pos', hv0_b, hev_b, hsin_ne,
    deane_box_algebraic_post hτL hδL hτR hδR hτL_hi hδL_lo hδL_hi hδR_lo hδR_hi h1L h2L hR_neg
      htr_pos⟩

private lemma deane_box_16_17 {R : ℝ} (hR : R ∈ Set.Icc (16 : ℝ) 17) :
    deaneBoxProp R (by linarith [hR.1]) :=
  deane_interval_box_summary (r0 := 16) (r1 := 17) (by norm_num) hR
    (e1_lo := 77073 / 100000) (e1_hi := 195657 / 250000)
    (e2_lo := 23761 / 40000) (e2_hi := 612507 / 1000000)
    (cw_lo := 637153 / 1000000) (cw_hi := 320771 / 500000)
    (sw_lo := 175183 / 2000000000) (sw_hi := 877309 / 10000000000)
    (by delta deaneBoxConds; simp -zeta only [expTaylor7_def]
        repeat' apply And.intro <;> norm_num)

private lemma deane_box_17_18 {R : ℝ} (hR : R ∈ Set.Icc (17 : ℝ) 18) :
    deaneBoxProp R (by linarith [hR.1]) :=
  deane_interval_box_summary (r0 := 17) (r1 := 18) (by norm_num) hR
    (e1_lo := 782627 / 1000000) (e1_hi := 396679 / 500000)
    (e2_lo := 306253 / 500000) (e2_hi := 78677 / 125000)
    (cw_lo := 634389 / 1000000) (cw_hi := 638071 / 1000000)
    (sw_lo := 874931 / 10000000000) (sw_hi := 8761 / 100000000)
    (by delta deaneBoxConds; simp -zeta only [expTaylor7_def]
        repeat' apply And.intro <;> norm_num)

private lemma deane_box_18_19 {R : ℝ} (hR : R ∈ Set.Icc (18 : ℝ) 19) :
    deaneBoxProp R (by linarith [hR.1]) :=
  deane_interval_box_summary (r0 := 18) (r1 := 19) (by norm_num) hR
    (e1_lo := 793357 / 1000000) (e1_hi := 803083 / 1000000)
    (e2_lo := 125883 / 200000) (e2_hi := 644941 / 1000000)
    (cw_lo := 632049 / 1000000) (cw_hi := 19849 / 31250)
    (sw_lo := 437049 / 5000000000) (sw_hi := 54693 / 625000000)
    (by delta deaneBoxConds; simp -zeta only [expTaylor7_def]
        repeat' apply And.intro <;> norm_num)

private lemma deane_box_19_20 {R : ℝ} (hR : R ∈ Set.Icc (19 : ℝ) 20) :
    deaneBoxProp R (by linarith [hR.1]) :=
  deane_interval_box_summary (r0 := 19) (r1 := 20) (by norm_num) hR
    (e1_lo := 401541 / 500000) (e1_hi := 811937 / 1000000)
    (e2_lo := 32247 / 50000) (e2_hi := 659241 / 1000000)
    (cw_lo := 630051 / 1000000) (cw_hi := 158179 / 250000)
    (sw_lo := 436693 / 5000000000) (sw_hi := 109279 / 1250000000)
    (by delta deaneBoxConds; simp -zeta only [expTaylor7_def]
        repeat' apply And.intro <;> norm_num)

/-- Uniform verification of grazing-orbit periodicity, non-invertibility, subset `(vii)`
membership, left-piece red-strip stability, and `criticality_flip_bcnf` admissibility hypotheses
throughout Deane's resistance range `R ∈ [16, 20]` (Section 5, lines 948–979). -/
theorem deane_interval_uniform_properties {R : ℝ} (hR : R ∈ Set.Icc (16 : ℝ) 20) :
    let P := deaneParamsAt R (by linarith [hR.1])
    let Iref := grazingIref P; let v0 := grazingV0 P
    let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
    let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
    0 < grazingSystemDet P ∧
    boostThreshold P Iref < Iref ∧
    boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0) ∧
    Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
    ¬ Function.IsFixedPt (boostStroboscopicMap P Iref) (boostThreshold P Iref, v0) ∧
    (0 ≤ v0 ∧ v0 ≤ 30) ∧
    P.VI < Real.exp (-P.T / (P.R * P.C)) * v0 ∧
    Matrix.det (boostRightJacobianAtThreshold P Iref v0) < 0 ∧
    0 < Matrix.det (boostLeftJacobian P) ∧
    Real.sin (boostFreq P * P.T) ≠ 0 ∧
    (τL < 0 ∧ 0 < δL ∧ δL < 1 ∧ -1 < δR ∧ δR < 0) ∧
    inQ4Subset .vii (δL, δR) ∧
    (-δL - 1 < τL ∧ τL < δL + 1) ∧
    IsSchurMatrix2 (leftPieceMatrix τL δL) ∧
    (-1 < δL * δR ∧ δL * δR < 1 ∧ -(1 + δL * δR) < τL * τR - δL - δR) ∧
    (0 < 1 + δL + τL ∧ 1 + δR + τR < 0) := by
  intro P Iref v0 τL δL τR δR
  have hraw : deaneBoxProp R (by linarith [hR.1]) := by
    by_cases h17 : R ≤ 17
    · exact deane_box_16_17 ⟨hR.1, h17⟩
    · by_cases h18 : R ≤ 18
      · exact deane_box_17_18 ⟨le_of_not_ge h17, h18⟩
      · by_cases h19 : R ≤ 19
        · exact deane_box_18_19 ⟨le_of_not_ge h18, h19⟩
        · exact deane_box_19_20 ⟨le_of_not_ge h19, hR.2⟩
  rcases hraw with ⟨hΔ, hv0, hev, hsin, ⟨hτL_neg, hδL0, hδL_ub, hδR_lb, hδR_ub⟩,
    hstrip, hcrit_pre, hadm⟩
  have hcyc := grazing_cycle_isPeriodicPt P hΔ.ne'
  have hdetR : Matrix.det (boostRightJacobianAtThreshold P Iref v0) < 0 :=
    det_boostRightJacobianAtThreshold_neg P Iref v0 hev
  have hdetL : 0 < Matrix.det (boostLeftJacobian P) := det_boostLeftJacobian_pos P
  have hδL1 : δL < 1 := lt_of_le_of_lt hδL_ub (by norm_num)
  have hδR1 : -1 < δR := lt_of_lt_of_le (by norm_num) hδR_lb
  have hδR0 : δR < 0 := lt_of_le_of_lt hδR_ub (by norm_num)
  have hmul_sq : δL * δR ^ 2 < 1 := by
    have hsq : δR ^ 2 ≤ (13 / 50 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hγ3 : gammaThreeCurve δL < δR := gammaThreeCurve_lt_of_mul_sq_lt hδL0 hδR0 hmul_sq
  have hζ : zetaThreeDiscriminant δL δR < 0 :=
    zetaThreeDiscriminant_neg_on_deane_box hδL0.le hδL_ub hδR_lb hδR_ub
  have hviii : inQ4Subset .vii (δL, δR) :=
    (inQ4Subset_vii_iff (δL, δR)).mpr ⟨hδL0, hδL1, hγ3, hδR0, hζ⟩
  have hschurL : IsSchurMatrix2 (leftPieceMatrix τL δL) := by
    rw [isSchurMatrix2_iff_trace_det, det_leftPieceMatrix, trace_leftPieceMatrix, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hδL0], hδL1⟩, ⟨by linarith [hstrip.1], by linarith [hstrip.2]⟩⟩
  exact ⟨hΔ, hcyc.1, hcyc.2.1, hcyc.2.2.2.2.1, hcyc.2.2.2.2.2, hv0, hev, hdetR, hdetL, hsin,
    ⟨hτL_neg, hδL0, hδL1, hδR1, hδR0⟩, hviii, hstrip, hschurL, hcrit_pre, hadm⟩

/-! ### 2. Transversality Identity and Second-Iterate Normal-Form Conjugacy -/

private lemma hasDerivAt_const_add_affine (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

/-- Exact identity `c = grazingSystemDet P` for the transversality coefficient (`\eqref{eq:xi}`)
of the sign-reversing shifted second-iterate boost map at `(I_ref, v_0)`. -/
theorem transversalityCoeff_boostShifted (P : BoostConverter) (Iref v0 : ℝ) :
    transversalityCoeff
      (piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
        (boostShiftedRightPiece P Iref v0)) = grazingSystemDet P := by
  let p := piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
    (boostShiftedRightPiece P Iref v0)
  let FL : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ boostShiftedLeftPiece P Iref v0 q.1 q.2
  have hdiffL : DifferentiableAt ℝ FL (0, (0, 0)) :=
    (contDiff_boostShiftedLeftPiece P Iref v0).contDiffAt.differentiableAt (by norm_num)
  let φ : ℝ → ℝ × ℝ := fun t ↦ boostShiftedLeftPiece P Iref v0 0 (0, t)
  let γ1 : ℝ → ℝ × (ℝ × ℝ) := fun t ↦ (0, (0, t))
  have hγ1 : HasFDerivAt γ1
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
    (hasFDerivAt_const (0 : ℝ) 0).prodMk
      ((hasFDerivAt_const (0 : ℝ) 0).prodMk (hasFDerivAt_id 0))
  have hd1a_raw := (hdiffL.hasFDerivAt.comp (0 : ℝ) hγ1).hasDerivAt
  have hd1a : HasDerivAt φ (fderiv ℝ FL (0, (0, 0)) (0, (0, 1))) 0 := by
    have hcomp : FL ∘ γ1 = φ := rfl
    rw [hcomp] at hd1a_raw
    exact hd1a_raw.congr_deriv (by simp)
  let ψ : ℝ → ℝ × ℝ := fun η ↦ boostShiftedLeftPiece P Iref v0 η (0, 0)
  let γ2 : ℝ → ℝ × (ℝ × ℝ) := fun η ↦ (η, (0, 0))
  have hγ2 : HasFDerivAt γ2
      ((ContinuousLinearMap.id ℝ ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) 0 :=
    (hasFDerivAt_id 0).prodMk ((hasFDerivAt_const (0 : ℝ) 0).prodMk (hasFDerivAt_const (0 : ℝ) 0))
  have hd2a_raw := (hdiffL.hasFDerivAt.comp (0 : ℝ) hγ2).hasDerivAt
  have hd2a : HasDerivAt ψ (fderiv ℝ FL (0, (0, 0)) (1, (0, 0))) 0 := by
    have hcomp : FL ∘ γ2 = ψ := rfl
    rw [hcomp] at hd2a_raw
    exact hd2a_raw.congr_deriv (by simp)
  let k := boostDamping P
  let ω := boostFreq P
  let e1 := Real.exp (-k * P.T)
  let e2 := Real.exp (-P.T / (P.R * P.C))
  let cw := Real.cos (ω * P.T)
  let sw := Real.sin (ω * P.T) / ω
  let c1 := e1 * (cw + k * sw)
  let c2 := e1 * (1 / P.L) * sw
  let d1 := e1 * (1 / P.C) * sw
  let d2 := e1 * (k * sw - cw)
  have hφ_eq : φ = fun t : ℝ ↦
      ((-c2 * e2) * t + (boostThreshold P Iref -
        (c1 * (Iref - P.VI / P.R) + c2 * (P.VI - e2 * v0) + P.VI / P.R)),
       (-d2 * e2) * t + (v0 -
        (d1 * (Iref - P.VI / P.R) + d2 * (P.VI - e2 * v0) + P.VI))) := by
    ext t
    · dsimp only [φ]
      rw [boostShiftedLeftPiece_def]
      have hz : boostGrazingShift P Iref v0 0 (0, t) = (boostThreshold P Iref, v0 - t) := by
        simp [boostGrazingShift_def]
      have hgz : boostMapRight P (Iref + 0) (boostThreshold P Iref) (v0 - t) =
          (Iref, e2 * (v0 - t)) := by
        rw [add_zero, boostMapRight_at_threshold, boostMapLeft_at_threshold]
      have htsw0 : boostSwitchTime P Iref Iref = 0 := by
        rw [boostSwitchTime_def]; ring
      dsimp only
      rw [hz, hgz, boostGrazingShift_def, add_zero, boostMapRight_def]
      dsimp only
      rw [htsw0, sub_zero, mul_zero, Real.exp_zero, one_mul]
      have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
      have hL : P.L ≠ 0 := P.hL.ne'
      dsimp only [c1, c2, sw, cw, e1, e2, k, ω]
      field_simp; ring
    · dsimp only [φ]
      rw [boostShiftedLeftPiece_def]
      have hz : boostGrazingShift P Iref v0 0 (0, t) = (boostThreshold P Iref, v0 - t) := by
        simp [boostGrazingShift_def]
      have hgz : boostMapRight P (Iref + 0) (boostThreshold P Iref) (v0 - t) =
          (Iref, e2 * (v0 - t)) := by
        rw [add_zero, boostMapRight_at_threshold, boostMapLeft_at_threshold]
      have htsw0 : boostSwitchTime P Iref Iref = 0 := by
        rw [boostSwitchTime_def]; ring
      dsimp only
      rw [hz, hgz, boostGrazingShift_def, add_zero, boostMapRight_def]
      dsimp only
      rw [htsw0, sub_zero, mul_zero, Real.exp_zero, one_mul]
      have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
      have hC : P.C ≠ 0 := P.hC.ne'
      dsimp only [d1, d2, sw, cw, e1, e2, k, ω]
      field_simp; ring
  have hd1b : HasDerivAt φ (-c2 * e2, -d2 * e2) 0 := by
    rw [hφ_eq]
    exact (hasDerivAt_const_add_affine (-c2 * e2) _ 0).prodMk
      (hasDerivAt_const_add_affine (-d2 * e2) _ 0)
  have heq_a : fderiv ℝ FL (0, (0, 0)) (0, (0, 1)) = (-c2 * e2, -d2 * e2) := hd1a.unique hd1b
  have ha12_eq : p.a12 = -c2 * e2 := by
    have h1 := congrArg Prod.fst heq_a
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; exact h1
  have ha22_eq : p.a22 = -d2 * e2 := by
    have h2 := congrArg Prod.snd heq_a
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; exact h2
  have hψ_eq : ψ = fun η : ℝ ↦
      ((1 - c1) * η + (boostThreshold P Iref -
        (c1 * (Iref - P.VI / P.R) + c2 * (P.VI - e2 * v0) + P.VI / P.R)),
       (-d1) * η + (v0 - (d1 * (Iref - P.VI / P.R) + d2 * (P.VI - e2 * v0) + P.VI))) := by
    ext η
    · dsimp only [ψ]
      rw [boostShiftedLeftPiece_def]
      have hz : boostGrazingShift P Iref v0 η (0, 0) = (boostThreshold P (Iref + η), v0) := by
        simp [boostGrazingShift_def]
      have hgz : boostMapRight P (Iref + η) (boostThreshold P (Iref + η)) v0 =
          (Iref + η, e2 * v0) := by
        rw [boostMapRight_at_threshold, boostMapLeft_at_threshold]
      have htsw0 : boostSwitchTime P (Iref + η) (Iref + η) = 0 := by
        rw [boostSwitchTime_def]; ring
      dsimp only
      rw [hz, hgz, boostGrazingShift_def, boostMapRight_def]
      dsimp only
      rw [htsw0, sub_zero, mul_zero, Real.exp_zero, one_mul]
      simp only [boostThreshold_def]
      have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
      have hL : P.L ≠ 0 := P.hL.ne'
      dsimp only [c1, c2, sw, cw, e1, e2, k, ω]
      field_simp; ring
    · dsimp only [ψ]
      rw [boostShiftedLeftPiece_def]
      have hz : boostGrazingShift P Iref v0 η (0, 0) = (boostThreshold P (Iref + η), v0) := by
        simp [boostGrazingShift_def]
      have hgz : boostMapRight P (Iref + η) (boostThreshold P (Iref + η)) v0 =
          (Iref + η, e2 * v0) := by
        rw [boostMapRight_at_threshold, boostMapLeft_at_threshold]
      have htsw0 : boostSwitchTime P (Iref + η) (Iref + η) = 0 := by
        rw [boostSwitchTime_def]; ring
      dsimp only
      rw [hz, hgz, boostGrazingShift_def, boostMapRight_def]
      dsimp only
      rw [htsw0, sub_zero, mul_zero, Real.exp_zero, one_mul]
      have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
      have hC : P.C ≠ 0 := P.hC.ne'
      dsimp only [d1, d2, sw, cw, e1, e2, k, ω]
      field_simp; ring
  have hd2b : HasDerivAt ψ (1 - c1, -d1) 0 := by
    rw [hψ_eq]
    exact (hasDerivAt_const_add_affine (1 - c1) _ 0).prodMk
      (hasDerivAt_const_add_affine (-d1) _ 0)
  have heq_b : fderiv ℝ FL (0, (0, 0)) (1, (0, 0)) = (1 - c1, -d1) := hd2a.unique hd2b
  have hb1 : p.b1 = 1 - c1 := by
    have h1 := congrArg Prod.fst heq_b
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; exact h1
  have hb2 : p.b2 = -d1 := by
    have h2 := congrArg Prod.snd heq_b
    dsimp only [p]; rw [piecewiseC2LinearPart_def]; exact h2
  rw [transversalityCoeff_def]
  change (1 - p.a22) * p.b1 + p.a12 * p.b2 = grazingSystemDet P
  rw [ha12_eq, ha22_eq, hb1, hb2, grazingSystemDet_def]
  dsimp only [c1, c2, d1, d2, sw, cw, e1, e2, k, ω]
  ring

/-- **Deane Nominal Second-Iterate Conjugacy (`R = 20`)**: Along Deane's grazing `RR`-cycle at
`R = 20`, composing `boostGrazingShift` with `normalizingCoordChangeEquiv` conjugates the second
iterate `(boostStroboscopicMap P (I_ref + η))^[2]` directly to `bcnfMap` up to `O(‖q‖^2)` both
with `μ = grazingSystemDet P * η` (`c = grazingSystemDet P > 0`) and in the normalized parameter
`μ` (`η = μ / grazingSystemDet P`). -/
theorem deane_twenty_normalForm_conjugacy :
    let P := deaneParamsAt 20 (by norm_num)
    let Iref := grazingIref P
    let v0 := grazingV0 P
    let p := piecewiseC2LinearPart (boostShiftedLeftPiece P Iref v0)
      (boostShiftedRightPiece P Iref v0)
    ∃ hsin : Real.sin (boostFreq P * P.T) ≠ 0,
      0 < transversalityCoeff p ∧
      transversalityCoeff p = grazingSystemDet P ∧
      (fun q : ℝ × (ℝ × ℝ) ↦
        normalizingCoordChange p q.1
          (boostGrazingShift P Iref v0 q.1
            ((boostStroboscopicMap P (Iref + q.1))^[2]
              (boostGrazingShift P Iref v0 q.1
                ((normalizingCoordChangeEquiv p
                  (boostShifted_a12_ne_zero P Iref v0 hsin) q.1).symm q.2)))) -
          bcnfMap (tauLBoost P Iref v0) (deltaLBoost P Iref v0)
            (tauRBoost P Iref v0) (deltaRBoost P Iref v0)
            (grazingSystemDet P * q.1) q.2)
        =O[𝓝 (0, (0, 0))] (fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2) ∧
      (fun q : ℝ × (ℝ × ℝ) ↦
        let η := q.1 / transversalityCoeff p
        normalizingCoordChange p η
          (boostGrazingShift P Iref v0 η
            ((boostStroboscopicMap P (Iref + η))^[2]
              (boostGrazingShift P Iref v0 η
                ((normalizingCoordChangeEquiv p
                  (boostShifted_a12_ne_zero P Iref v0 hsin) η).symm q.2)))) -
          bcnfMap (tauLBoost P Iref v0) (deltaLBoost P Iref v0)
            (tauRBoost P Iref v0) (deltaRBoost P Iref v0) q.1 q.2)
        =O[𝓝 (0, (0, 0))] (fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2) := by
  intro P Iref v0 p
  have hunif := deane_interval_uniform_properties (R := 20) (by norm_num)
  rcases hunif with ⟨hΔ, _, hgraz, _, _, _, _, _, _, hsin, _, _, _, _, _, _⟩
  refine ⟨hsin, ?_, transversalityCoeff_boostShifted P Iref v0, ?_, ?_⟩
  · rw [transversalityCoeff_boostShifted P Iref v0]; exact hΔ
  · have hconj := normalizingCoordChange_conj_boostStroboscopic_iterate_two P Iref v0 hgraz hsin
    simpa only [p, transversalityCoeff_boostShifted P Iref v0] using hconj
  · have htrans : transversalityCoeff p ≠ 0 := by
      rw [transversalityCoeff_boostShifted P Iref v0]; exact hΔ.ne'
    have hha12 := boostShifted_a12_ne_zero P Iref v0 hsin
    have hconj := normalizingCoordChange_conj_bcnf_of_transverse hha12 htrans
      (isGeneralBCBMap_boostSecondIterate P Iref v0 hgraz)
    have hlin := boostShiftedLinearPart_eq P Iref v0
    dsimp only [p] at hconj hlin
    rw [hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2.1] at hconj
    let S : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q ↦
      let η := q.1 / transversalityCoeff p
      (η, boostGrazingShift P Iref v0 η
        ((normalizingCoordChangeEquiv p hha12 η).symm q.2))
    have hS_cont : Continuous S := by
      simp only [S, boostGrazingShift_def, normalizingCoordChangeEquiv_symm_apply,
        normalizingCoordChangeInv_def, boostThreshold_def]
      fun_prop
    have hS_zero : S (0, (0, 0)) = (0, (boostThreshold P Iref, v0)) := by
      simp [S, boostGrazingShift_def, normalizingCoordChangeInv_def]
    have hten : Filter.Tendsto S (𝓝 (0, (0, 0))) (𝓝 (0, (boostThreshold P Iref, v0))) := by
      have h := hS_cont.tendsto (0, (0, 0))
      rwa [hS_zero] at h
    have hev_it := hten.eventually
      (eventuallyEq_iterate_two_boostStroboscopicMap_boostSecondIterate P Iref v0)
    refine hconj.congr' (hev_it.mono fun q hq ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [S, p] at hq ⊢
    rw [hq]

/-! ### 3. Nominal Evaluation (`R = 20`) and Codimension-2 Crossing (`R ∈ [16, 20]`) -/

private lemma deane_twenty_box {τL δL τR δR : ℝ}
    (hτL : τL ∈ Set.Ioo (-273 / 1000 : ℝ) (-272 / 1000))
    (hδL : δL ∈ Set.Ioo (113 / 1000 : ℝ) (114 / 1000))
    (hτR : τR ∈ Set.Ioo (-1500 / 1000 : ℝ) (-1499 / 1000))
    (hδR : δR ∈ Set.Ioo (-223 / 1000 : ℝ) (-222 / 1000)) :
    ((δL, δR) ∈ fourthQuadrant) ∧
    IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
    0 < (1 + δL) * (1 + δR) - τL * τR := by
  have hcrit : 0 < (1 + δL) * (1 + δR) - τL * τR := by
    nlinarith [hδL.1, hδL.2, hδR.1, hδR.2, hτL.1, hτL.2, hτR.1, hτR.2]
  have hschur : IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) := by
    rw [lrCycleMatrix_isSchur_iff (by linarith [hτL.2])
      (by nlinarith [hδL.1, hδL.2, hδR.1, hδR.2])
      (by nlinarith [hδL.1, hδL.2, hδR.1, hδR.2])
      (by nlinarith [hτL.1, hτL.2, hτR.1, hτR.2, hδL.1, hδL.2, hδR.1, hδR.2])]
    rw [div_lt_iff_of_neg (by linarith [hτL.2])]
    nlinarith [hτL.1, hτL.2, hτR.1, hτR.2, hδL.1, hδL.2, hδR.1, hδR.2]
  exact ⟨mem_fourthQuadrant_iff.mpr ⟨by linarith [hδL.1], by linarith [hδR.2]⟩,
    hschur, hcrit⟩

private abbrev deanePointConds
    (R e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ) : Prop :=
  let u := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
    (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
  let k := 1 / (2 * R * (3 / 250000))
  let c1_lo := e1_lo * (cw_lo + k * sw_lo)
  let c1_hi := e1_hi * (cw_hi + k * sw_hi)
  let c2_lo := e1_lo * 1000 * sw_lo
  let c2_hi := e1_hi * 1000 * sw_hi
  let d1_lo := e1_lo * (250000 / 3) * sw_lo
  let d1_hi := e1_hi * (250000 / 3) * sw_hi
  let d2_lo := e1_hi * (k * sw_lo - cw_hi)
  let d2_hi := e1_lo * (k * sw_hi - cw_lo)
  let Δ_lo := (1 - c1_hi) * (d2_lo * e2_hi + 1) + c2_lo * d1_lo * e2_lo
  let Δ_hi := (1 - c1_lo) * (d2_hi * e2_lo + 1) + c2_hi * d1_hi * e2_hi
  let mB1_lo := (1 - c1_hi) * (10 / R) + c2_lo * 10 + 1
  let mB1_hi := (1 - c1_lo) * (10 / R) + c2_hi * 10 + 1
  let mB2_lo := -d1_hi * (10 / R) + d2_lo * 10 + 10
  let mB2_hi := -d1_lo * (10 / R) + d2_hi * 10 + 10
  let numI_lo := mB1_lo * (d2_lo * e2_hi + 1) - c2_hi * e2_hi * mB2_hi
  let numV_lo := (1 - c1_hi) * mB2_lo + mB1_lo * d1_lo
  let numV_hi := (1 - c1_lo) * mB2_hi + mB1_hi * d1_hi
  let b11_lo := 1 - (e2_hi * (numV_hi / Δ_lo)) / 10
  let b11_hi := 1 - (e2_lo * (numV_lo / Δ_hi)) / 10
  0 ≤ e1_lo ∧ 0 ≤ e2_lo ∧ 0 ≤ cw_lo ∧ 0 ≤ sw_lo ∧
  e1_lo ≤ expTaylor7 (1 / (2 * R * (3 / 250000)) * (1 / 10000)) ∧
  expTaylor7 (1 / (2 * R * (3 / 250000)) * (1 / 10000)) +
    (1 / (2 * R * (3 / 250000)) * (1 / 10000)) ^ 8 / 40320 ≤ e1_hi ∧
  e2_lo ≤ expTaylor7 ((1 / 10000) / (R * (3 / 250000))) ∧
  expTaylor7 ((1 / 10000) / (R * (3 / 250000))) +
    ((1 / 10000) / (R * (3 / 250000))) ^ 8 / 40320 ≤ e2_hi ∧
  cw_lo ≤ cosTaylor5 u - u ^ 5 / 3628800 ∧
  cosTaylor5 u ≤ cw_hi ∧
  sw_lo ≤ (1 / 10000 : ℝ) * (sinDivTaylor5 u - u ^ 5 / 39916800) ∧
  (1 / 10000 : ℝ) * sinDivTaylor5 u ≤ sw_hi ∧
  c1_hi ≤ 1 ∧ k * sw_hi ≤ cw_lo ∧ -1 ≤ d2_lo * e2_hi ∧ 0 < Δ_lo ∧ 0 ≤ mB2_lo ∧
  0 ≤ numI_lo ∧ b11_hi ≤ 0 ∧ 0 ≤ b11_lo + 1

private lemma deane_point_certified_of_conds (R : ℝ) (hR : 15 ≤ R)
    {e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ}
    (hconds : deanePointConds R e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi) :
    let P := deaneParamsAt R hR
    let k := 1 / (2 * R * (3 / 250000))
    let c1_lo := e1_lo * (cw_lo + k * sw_lo)
    let c1_hi := e1_hi * (cw_hi + k * sw_hi)
    let c2_lo := e1_lo * 1000 * sw_lo
    let c2_hi := e1_hi * 1000 * sw_hi
    let d1_lo := e1_lo * (250000 / 3) * sw_lo
    let d1_hi := e1_hi * (250000 / 3) * sw_hi
    let d2_lo := e1_hi * (k * sw_lo - cw_hi)
    let d2_hi := e1_lo * (k * sw_hi - cw_lo)
    let Δ_lo := (1 - c1_hi) * (d2_lo * e2_hi + 1) + c2_lo * d1_lo * e2_lo
    let Δ_hi := (1 - c1_lo) * (d2_hi * e2_lo + 1) + c2_hi * d1_hi * e2_hi
    let mB1_lo := (1 - c1_hi) * (10 / R) + c2_lo * 10 + 1
    let mB1_hi := (1 - c1_lo) * (10 / R) + c2_hi * 10 + 1
    let mB2_lo := -d1_hi * (10 / R) + d2_lo * 10 + 10
    let mB2_hi := -d1_lo * (10 / R) + d2_hi * 10 + 10
    let numI_lo := mB1_lo * (d2_lo * e2_hi + 1) - c2_hi * e2_hi * mB2_hi
    let numI_hi := mB1_hi * (d2_hi * e2_lo + 1) - c2_lo * e2_lo * mB2_lo
    let numV_lo := (1 - c1_hi) * mB2_lo + mB1_lo * d1_lo
    let numV_hi := (1 - c1_lo) * mB2_hi + mB1_hi * d1_hi
    let b11_lo := 1 - (e2_hi * (numV_hi / Δ_lo)) / 10
    let b11_hi := 1 - (e2_lo * (numV_lo / Δ_hi)) / 10
    let b21_lo := (25 / 3) * (numI_lo / Δ_hi)
    let b21_hi := (25 / 3) * (numI_hi / Δ_lo)
    (Δ_lo ≤ grazingSystemDet P ∧ grazingSystemDet P ≤ Δ_hi) ∧
    (numI_lo / Δ_hi ≤ grazingIref P ∧ grazingIref P ≤ numI_hi / Δ_lo) ∧
    (numV_lo / Δ_hi ≤ grazingV0 P ∧ grazingV0 P ≤ numV_hi / Δ_lo) ∧
    (c1_lo * b11_hi ^ 2 - c2_hi * (b21_hi * (b11_hi + 1)) - d2_hi * e2_lo ≤
        tauLBoost P (grazingIref P) (grazingV0 P) ∧
      tauLBoost P (grazingIref P) (grazingV0 P) ≤
        c1_hi * b11_lo ^ 2 - c2_lo * (b21_lo * (b11_lo + 1)) - d2_lo * e2_hi) ∧
    (e2_lo ^ 2 * b11_hi ^ 2 ≤ deltaLBoost P (grazingIref P) (grazingV0 P) ∧
      deltaLBoost P (grazingIref P) (grazingV0 P) ≤ e2_hi ^ 2 * b11_lo ^ 2) ∧
    (b11_lo * c1_hi - c2_hi * b21_hi - d2_hi * e2_lo ≤
        tauRBoost P (grazingIref P) (grazingV0 P) ∧
      tauRBoost P (grazingIref P) (grazingV0 P) ≤
        b11_hi * c1_lo - c2_lo * b21_lo - d2_lo * e2_hi) ∧
    (b11_lo * e2_hi ^ 2 ≤ deltaRBoost P (grazingIref P) (grazingV0 P) ∧
      deltaRBoost P (grazingIref P) (grazingV0 P) ≤ b11_hi * e2_lo ^ 2) ∧
    (e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi) ∧
    (sw_lo ≤ Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤ sw_hi) := by
  dsimp only [deanePointConds] at hconds
  rcases hconds with ⟨he1_nn, he2_nn, hcw_nn, hsw_nn, he1_l, he1_u, he2_l, he2_u,
    hcw_l, hcw_u, hsw_l, hsw_u, hc1_1, hksw_cw, hd2e2, hΔ_pos, hmB2_nn, hnumI_nn,
    hb11_neg, hb11_p1⟩
  exact deane_point_certified R hR he1_nn he2_nn hcw_nn hsw_nn he1_l he1_u he2_l he2_u
    hcw_l hcw_u hsw_l hsw_u hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn hnumI_nn hb11_neg hb11_p1

/-- Certified numerical verification at Deane's nominal load resistance `R = 20`
(`\eqref{eq:powerConverterParameters}`, Section 5, lines 936–959):
`I_ref^* ∈ (2.3721, 2.3722)`, `v_0^* ∈ (22.925, 22.926)`,
`τ_L ∈ (-0.273, -0.272)`, `δ_L ∈ (0.113, 0.114)`,
`τ_R ∈ (-1.500, -1.499)`, `δ_R ∈ (-0.223, -0.222)`,
`(δ_L, δ_R) ∈ subset (vii)` of `Q_4`, red-strip stability `IsSchurMatrix2 (A_L)`, non-invertibility
`det Dg_R < 0 < det Dg_L`, genuine period-2 grazing orbit, Schur stability of `A_R A_L`, and
supercritical admissible Schur-stable `LR`-cycles for all `μ > 0`. -/
theorem deane_twenty_certified :
    let P := deaneParamsAt 20 (by norm_num)
    let Iref := grazingIref P; let v0 := grazingV0 P
    let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
    let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
    grazingSystemDet P ≠ 0 ∧
    Iref ∈ Set.Ioo (23721 / 10000 : ℝ) (23722 / 10000) ∧
    v0 ∈ Set.Ioo (22925 / 1000 : ℝ) (22926 / 1000) ∧
    τL ∈ Set.Ioo (-273 / 1000 : ℝ) (-272 / 1000) ∧
    δL ∈ Set.Ioo (113 / 1000 : ℝ) (114 / 1000) ∧
    τR ∈ Set.Ioo (-1500 / 1000 : ℝ) (-1499 / 1000) ∧
    δR ∈ Set.Ioo (-223 / 1000 : ℝ) (-222 / 1000) ∧
    (δL, δR) ∈ fourthQuadrant ∧
    IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
    0 < (1 + δL) * (1 + δR) - τL * τR ∧
    boostThreshold P Iref < Iref ∧
    Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
    ¬ Function.IsFixedPt (boostStroboscopicMap P Iref) (boostThreshold P Iref, v0) ∧
    P.VI < Real.exp (-P.T / (P.R * P.C)) * v0 ∧
    Matrix.det (boostRightJacobianAtThreshold P Iref v0) < 0 ∧
    0 < Matrix.det (boostLeftJacobian P) ∧
    Real.sin (boostFreq P * P.T) ≠ 0 ∧
    inQ4Subset .vii (δL, δR) ∧
    (-δL - 1 < τL ∧ τL < δL + 1) ∧
    IsSchurMatrix2 (leftPieceMatrix τL δL) ∧
    (0 < 1 + δL + τL ∧ 1 + δR + τR < 0) ∧
    (∀ μ : ℝ, 0 < μ → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
      bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
      bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) := by
  intro P Iref v0 τL δL τR δR
  have hcert := deane_point_certified_of_conds 20 (by norm_num)
    (e1_lo := 8119363 / 10000000) (e1_hi := 2029841 / 2500000)
    (e2_lo := 3296203 / 5000000) (e2_hi := 6592407 / 10000000)
    (cw_lo := 787949 / 1250000) (cw_hi := 3151797 / 5000000)
    (sw_lo := 109181 / 1250000000) (sw_hi := 4367241 / 50000000000)
    (by delta deanePointConds
        simp -zeta only
          [expTaylor7_def, cosTaylor5_def, sinDivTaylor5_def]
        repeat' apply And.intro <;> norm_num)
  rcases hcert with ⟨hΔ, hI, hv, hτL, hδL, hτR, hδR, _, _⟩
  have hI_mem : Iref ∈ Set.Ioo (23721 / 10000 : ℝ) (23722 / 10000) :=
    ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hv_mem : v0 ∈ Set.Ioo (22925 / 1000 : ℝ) (22926 / 1000) :=
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hτL_mem : τL ∈ Set.Ioo (-273 / 1000 : ℝ) (-272 / 1000) :=
    ⟨by linarith [hτL.1], by linarith [hτL.2]⟩
  have hδL_mem : δL ∈ Set.Ioo (113 / 1000 : ℝ) (114 / 1000) :=
    ⟨by linarith [hδL.1], by linarith [hδL.2]⟩
  have hτR_mem : τR ∈ Set.Ioo (-1500 / 1000 : ℝ) (-1499 / 1000) :=
    ⟨by linarith [hτR.1], by linarith [hτR.2]⟩
  have hδR_mem : δR ∈ Set.Ioo (-223 / 1000 : ℝ) (-222 / 1000) :=
    ⟨by linarith [hδR.1], by linarith [hδR.2]⟩
  have hbox := deane_twenty_box hτL_mem hδL_mem hτR_mem hδR_mem
  have hunif := deane_interval_uniform_properties (R := 20) (by norm_num)
  rcases hunif with ⟨_, hth, _, hper, hnfix, _, hev, hdetR, hdetL, hsin,
    ⟨hτL_neg, _, _, _, _⟩, hviii, hstrip, hschurL, ⟨hdet1, hdet2, hlow⟩, ⟨hposL, hnegR⟩⟩
  have hflip := criticality_flip_bcnf hτL_neg hdet1 hdet2 hlow hposL hnegR
  have hsup : (1 + δL) * (1 + δR) / τL < τR := by
    rw [div_lt_iff_of_neg hτL_neg, mul_comm]; linarith only [hbox.2.2]
  have hcyc := (hflip.2.1 hsup).2
  exact ⟨(lt_of_lt_of_le (by norm_num) hΔ.1).ne', hI_mem, hv_mem, hτL_mem, hδL_mem,
    hτR_mem, hδR_mem, hbox.1, hbox.2.1, hbox.2.2, hth, hper, hnfix, hev, hdetR, hdetL, hsin,
    hviii, hstrip, hschurL, ⟨hposL, hnegR⟩, hcyc⟩

/-- At `R = 20` for `μ < 0`, the BCNF exhibits a unique admissible Schur-stable left fixed point
(Section 5, lines 948–952) and admits no strictly admissible `LRR`-cycle (`x_0 < 0 < x_1, x_2`). -/
theorem deane_twenty_unique_fixedPt_neg_mu {μ : ℝ} (hμ : μ < 0) :
    let P := deaneParamsAt 20 (by norm_num)
    let Iref := grazingIref P; let v0 := grazingV0 P
    let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
    let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
    let z₀ : ℝ × ℝ := (μ / (1 - τL + δL), -δL * μ / (1 - τL + δL))
    (z₀.1 < 0 ∧ isAdmissibleSchurFixedPt τL δL τR δR μ z₀ ∧
      ∀ z : ℝ × ℝ, isAdmissibleSchurFixedPt τL δL τR δR μ z → z = z₀) ∧
    (¬ ∃ z₀ z₁ z₂ : ℝ × ℝ, z₀.1 < 0 ∧ 0 < z₁.1 ∧ 0 < z₂.1 ∧
      bcnfMap τL δL τR δR μ z₀ = z₁ ∧ bcnfMap τL δL τR δR μ z₁ = z₂ ∧
      bcnfMap τL δL τR δR μ z₂ = z₀) := by
  intro P Iref v0 τL δL τR δR z₀
  have hunif := deane_interval_uniform_properties (R := 20) (by norm_num)
  rcases hunif with ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, hδL1, _, _⟩, hviii, hstrip, _, _, _⟩
  have hq := inQ4Subset_subset_fourthQuadrant .vii hviii
  refine ⟨unique_admissibleSchurFixedPt_neg_mu hq hμ hδL1 hstrip.1 hstrip.2, ?_⟩
  rintro ⟨z0, z1, z2, hz0, hz1, hz2, h01, h12, h20⟩
  rw [bcnfMap_of_nonpos τL δL τR δR μ (le_of_lt hz0), Prod.ext_iff] at h01
  rw [bcnfMap_of_pos τL δL τR δR μ hz1, Prod.ext_iff] at h12
  rw [bcnfMap_of_pos τL δL τR δR μ hz2, Prod.ext_iff] at h20
  rcases deane_twenty_certified with ⟨_, _, _, hτL, hδL, hτR, hδR, _⟩
  let D : ℝ := 1 - (τL * (τR ^ 2 - δR) - τR * (δL + δR)) + δL * δR ^ 2
  let d₁ : ℝ := τL * (1 + τR) + δL * (τR + δR) + (1 - δR)
  have he1 : z1.1 - τL * z0.1 + δR * z2.1 - μ = 0 := by linarith [h01.1, h20.2]
  have he2 : z2.1 - τR * z1.1 + δL * z0.1 - μ = 0 := by linarith [h12.1, h01.2]
  have he0 : z0.1 - τR * z2.1 + δR * z1.1 - μ = 0 := by linarith [h20.1, h12.2]
  have hlin : D * z1.1 - μ * d₁ =
      (1 + δL * τR) * (z1.1 - τL * z0.1 + δR * z2.1 - μ) +
      (τL * τR - δR) * (z2.1 - τR * z1.1 + δL * z0.1 - μ) +
      (τL + δL * δR) * (z0.1 - τR * z2.1 + δR * z1.1 - μ) := by
    dsimp only [D, d₁]; ring
  have hDz : D * z1.1 = μ * d₁ := by
    rw [he1, he2, he0, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hlin
    exact sub_eq_zero.mp hlin
  have hτR2 : 0 < τR ^ 2 - δR := by nlinarith [hτR.2, hδR.2]
  have hD : 0 < D := by
    dsimp only [D]
    have hmul1 : τL * (τR ^ 2 - δR) < 0 := mul_neg_of_neg_of_pos (by linarith [hτL.2]) hτR2
    have hmul2 : 0 < τR * (δL + δR) :=
      mul_pos_of_neg_of_neg (by linarith [hτR.2]) (by linarith [hδL.2, hδR.2])
    have hmul3 : 0 ≤ δL * δR ^ 2 := mul_nonneg (by linarith [hδL.1]) (sq_nonneg δR)
    linarith
  have hd₁ : 0 < d₁ := by
    dsimp only [d₁]
    nlinarith [hτL.1, hτL.2, hδL.1, hδL.2, hτR.1, hτR.2, hδR.1, hδR.2]
  have hpos : 0 < D * z1.1 := mul_pos hD hz1
  have hneg : μ * d₁ < 0 := mul_neg_of_neg_of_pos hμ hd₁
  linarith

/-- Certified positive criticality `(1 + δ_L)(1 + δ_R) - τ_L τ_R > 0`, subset `(vii)` and
red-strip membership, Schur stability of `A_R A_L`, and supercritical admissible `LR`-cycles for
all `μ > 0` at `R = 18`. -/
theorem deane_eighteen_criticality_pos :
    let P := deaneParamsAt 18 (by norm_num)
    let Iref := grazingIref P; let v0 := grazingV0 P
    let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
    let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
    grazingSystemDet P ≠ 0 ∧
    0 < (1 + δL) * (1 + δR) - τL * τR ∧
    inQ4Subset .vii (δL, δR) ∧
    (δL, δR) ∈ fourthQuadrant ∧
    IsSchurMatrix2 (leftPieceMatrix τL δL) ∧
    IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
    (∀ μ : ℝ, 0 < μ → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
      bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
      bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) := by
  intro P Iref v0 τL δL τR δR
  have hcert := deane_point_certified_of_conds 18 (by norm_num)
    (e1_lo := 7933573 / 10000000) (e1_hi := 3966787 / 5000000)
    (e2_lo := 3147079 / 5000000) (e2_hi := 78677 / 125000)
    (cw_lo := 1269619 / 2000000) (cw_hi := 6348097 / 10000000)
    (sw_lo := 4375077 / 50000000000) (sw_hi := 1750031 / 20000000000)
    (by delta deanePointConds
        simp -zeta only
          [expTaylor7_def, cosTaylor5_def, sinDivTaylor5_def]
        repeat' apply And.intro <;> norm_num)
  rcases hcert with ⟨hΔ, _, _, hτL, hδL, hτR, hδR, _, _⟩
  have hcrit : 0 < (1 + δL) * (1 + δR) - τL * τR := by
    nlinarith [hτL.1, hτL.2, hδL.1, hδL.2, hτR.1, hτR.2, hδR.1, hδR.2]
  have hunif := deane_interval_uniform_properties (R := 18) (by norm_num)
  rcases hunif with ⟨_, _, _, _, _, _, _, _, _, _, ⟨hτL_neg, _, _, _, _⟩, hviii, _, hschurL,
    ⟨hdet1, hdet2, hlow⟩, ⟨hposL, hnegR⟩⟩
  have hflip := criticality_flip_bcnf hτL_neg hdet1 hdet2 hlow hposL hnegR
  have hsup : (1 + δL) * (1 + δR) / τL < τR := by
    rw [div_lt_iff_of_neg hτL_neg, mul_comm]; linarith only [hcrit]
  have hsup_res := hflip.2.1 hsup
  exact ⟨(lt_of_lt_of_le (by norm_num) hΔ.1).ne', hcrit, hviii,
    inQ4Subset_subset_fourthQuadrant .vii hviii, hschurL, hsup_res.1, hsup_res.2⟩

/-- Certified negative criticality `(1 + δ_L)(1 + δ_R) - τ_L τ_R < 0` at `R = 16`, proving that
beyond the codimension-2 crossing `A_R A_L` loses Schur stability and an unstable admissible
`LR`-cycle exists for every `μ < 0` (`\S 5`, lines 967–975). -/
theorem deane_sixteen_criticality_neg :
    let P := deaneParamsAt 16 (by norm_num)
    let Iref := grazingIref P; let v0 := grazingV0 P
    let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
    let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
    grazingSystemDet P ≠ 0 ∧
    (1 + δL) * (1 + δR) - τL * τR < 0 ∧
    inQ4Subset .vii (δL, δR) ∧
    (δL, δR) ∈ fourthQuadrant ∧
    IsSchurMatrix2 (leftPieceMatrix τL δL) ∧
    ¬ IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
    (∀ μ : ℝ, μ < 0 → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
      bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
      bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) := by
  intro P Iref v0 τL δL τR δR
  have hcert := deane_point_certified_of_conds 16 (by norm_num)
    (e1_lo := 7707303 / 10000000) (e1_hi := 963413 / 1250000)
    (e2_lo := 5940251 / 10000000) (e2_hi := 2970127 / 5000000)
    (cw_lo := 1602611 / 2500000) (cw_hi := 3205223 / 5000000)
    (sw_lo := 8772093 / 100000000000) (sw_hi := 4386047 / 50000000000)
    (by delta deanePointConds
        simp -zeta only
          [expTaylor7_def, cosTaylor5_def, sinDivTaylor5_def]
        repeat' apply And.intro <;> norm_num)
  rcases hcert with ⟨hΔ, _, _, hτL, hδL, hτR, hδR, _, _⟩
  have hcrit : (1 + δL) * (1 + δR) - τL * τR < 0 := by
    nlinarith [hτL.1, hτL.2, hδL.1, hδL.2, hτR.1, hτR.2, hδR.1, hδR.2]
  have hunif := deane_interval_uniform_properties (R := 16) (by norm_num)
  rcases hunif with ⟨_, _, _, _, _, _, _, _, _, _, ⟨hτL_neg, _, _, _, _⟩, hviii, _, hschurL,
    ⟨hdet1, hdet2, hlow⟩, ⟨hposL, hnegR⟩⟩
  have hflip := criticality_flip_bcnf hτL_neg hdet1 hdet2 hlow hposL hnegR
  have hsub : τR < (1 + δL) * (1 + δR) / τL := by
    rw [lt_div_iff_of_neg hτL_neg, mul_comm]; linarith only [hcrit]
  have hsub_res := hflip.2.2 hsub
  exact ⟨(lt_of_lt_of_le (by norm_num) hΔ.1).ne', hcrit, hviii,
    inQ4Subset_subset_fourthQuadrant .vii hviii, hschurL, hsub_res.1, hsub_res.2⟩

private noncomputable def deaneParamsClamped (R : ℝ) : BoostConverter :=
  deaneParamsAt (max 15 R) (le_max_left 15 R)

private lemma deaneParamsClamped_eq {R : ℝ} (hR : 15 ≤ R) :
    deaneParamsClamped R = deaneParamsAt R hR := by
  dsimp only [deaneParamsClamped]
  congr 1
  exact max_eq_right hR

/-- Uniform codimension-two criticality flip across all `R ∈ [16, 20]` for Deane's boost
converter: along the grazing `RR`-cycle, `(δ_L, δ_R) ∈ subset (vii)`, `A_L` lies in the red strip,
`det Dg_R < 0 < det Dg_L`, `c = grazingSystemDet P > 0`, and `criticality_flip_bcnf` characterizes
supercritical (`μ > 0`) vs subcritical (`μ < 0`) `LR`-cycle creation. -/
theorem deane_criticality_flip_uniform {R : ℝ} (hR : R ∈ Set.Icc (16 : ℝ) 20) :
    let P := deaneParamsAt R (by linarith [hR.1])
    let Iref := grazingIref P; let v0 := grazingV0 P
    let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
    let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
    0 < grazingSystemDet P ∧
    Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
    Matrix.det (boostRightJacobianAtThreshold P Iref v0) < 0 ∧
    0 < Matrix.det (boostLeftJacobian P) ∧
    inQ4Subset .vii (δL, δR) ∧
    IsSchurMatrix2 (leftPieceMatrix τL δL) ∧
    Real.sin (boostFreq P * P.T) ≠ 0 ∧
    0 < transversalityCoeff (piecewiseC2LinearPart
      (boostShiftedLeftPiece P Iref v0) (boostShiftedRightPiece P Iref v0)) ∧
    (((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 ↔
      τR = (1 + δL) * (1 + δR) / τL) ∧
    ((1 + δL) * (1 + δR) / τL < τR →
      IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
      ∀ μ : ℝ, 0 < μ → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
        bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
        bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) ∧
    (τR < (1 + δL) * (1 + δR) / τL →
      ¬ IsSchurMatrix2 (rightPieceMatrix τR δR * leftPieceMatrix τL δL) ∧
      ∀ μ : ℝ, μ < 0 → ∃ xL xR : ℝ, xL < 0 ∧ 0 < xR ∧
        bcnfMap τL δL τR δR μ (xL, -δR * xR) = (xR, -δL * xL) ∧
        bcnfMap τL δL τR δR μ (xR, -δL * xL) = (xL, -δR * xR)) := by
  intro P Iref v0 τL δL τR δR
  have hunif := deane_interval_uniform_properties hR
  rcases hunif with ⟨hΔ, _, _, hper, _, _, _, hdetR, hdetL, hsin, ⟨hτL_neg, _, _, _, _⟩,
    hviii, _, hschurL, ⟨hdet1, hdet2, hlow⟩, ⟨hposL, hnegR⟩⟩
  have hflip := criticality_flip_bcnf hτL_neg hdet1 hdet2 hlow hposL hnegR
  have htrans : 0 < transversalityCoeff (piecewiseC2LinearPart
      (boostShiftedLeftPiece P Iref v0) (boostShiftedRightPiece P Iref v0)) := by
    rw [transversalityCoeff_boostShifted P Iref v0]; exact hΔ
  exact ⟨hΔ, hper, hdetR, hdetL, hviii, hschurL, hsin, htrans, hflip.1, hflip.2.1, hflip.2.2⟩

private lemma deane_1686_criticality_neg :
    let P := deaneParamsAt (1686 / 100) (by norm_num)
    let Iref := grazingIref P; let v0 := grazingV0 P
    (1 + deltaLBoost P Iref v0) * (1 + deltaRBoost P Iref v0) -
      tauLBoost P Iref v0 * tauRBoost P Iref v0 < 0 := by
  intro P Iref v0
  have hcert := deane_point_certified_of_conds (1686 / 100) (by norm_num)
    (e1_lo := 3905183 / 5000000) (e1_hi := 7810367 / 10000000)
    (e2_lo := 6100181 / 10000000) (e2_hi := 3050091 / 5000000)
    (cw_lo := 6380891 / 10000000) (cw_hi := 6380893 / 10000000)
    (sw_lo := 8761697 / 100000000000) (sw_hi := 4380849 / 50000000000)
    (by delta deanePointConds
        simp -zeta only
          [expTaylor7_def, cosTaylor5_def, sinDivTaylor5_def]
        repeat' apply And.intro <;> norm_num)
  rcases hcert with ⟨_, _, _, hτL, hδL, hτR, hδR, _, _⟩
  have hτL_ub : tauLBoost P Iref v0 ≤ -5497 / 10000 :=
    calc tauLBoost P Iref v0 ≤ _ := hτL.2
      _ ≤ -5497 / 10000 := by norm_num
  have hδL_lb : 0 ≤ deltaLBoost P Iref v0 :=
    calc (0 : ℝ) ≤ _ := by norm_num
      _ ≤ deltaLBoost P Iref v0 := hδL.1
  have hδL_ub : deltaLBoost P Iref v0 ≤ 6981 / 100000 :=
    calc deltaLBoost P Iref v0 ≤ _ := hδL.2
      _ ≤ 6981 / 100000 := by norm_num
  have hτR_ub : tauRBoost P Iref v0 ≤ -16331 / 10000 :=
    calc tauRBoost P Iref v0 ≤ _ := hτR.2
      _ ≤ -16331 / 10000 := by norm_num
  have hδR_ub : deltaRBoost P Iref v0 ≤ -1611 / 10000 :=
    calc deltaRBoost P Iref v0 ≤ _ := hδR.2
      _ ≤ -1611 / 10000 := by norm_num
  have h1 : (1 + deltaLBoost P Iref v0) * (1 + deltaRBoost P Iref v0) ≤
      (1 + 6981 / 100000) * (1 + -1611 / 10000) := by
    nlinarith [hδL_lb, hδL_ub, hδR_ub]
  have h2 : (5497 / 10000 : ℝ) * (16331 / 10000) ≤
      (-tauLBoost P Iref v0) * (-tauRBoost P Iref v0) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h2' : (5497 / 10000 : ℝ) * (16331 / 10000) ≤
      tauLBoost P Iref v0 * tauRBoost P Iref v0 := by
    simpa only [neg_mul, mul_neg, neg_neg] using h2
  linarith

private lemma deane_1687_criticality_pos :
    let P := deaneParamsAt (1687 / 100) (by norm_num)
    let Iref := grazingIref P; let v0 := grazingV0 P
    0 < (1 + deltaLBoost P Iref v0) * (1 + deltaRBoost P Iref v0) -
      tauLBoost P Iref v0 * tauRBoost P Iref v0 := by
  intro P Iref v0
  have hcert := deane_point_certified_of_conds (1687 / 100) (by norm_num)
    (e1_lo := 781151 / 1000000) (e1_hi := 7811511 / 10000000)
    (e2_lo := 381373 / 625000) (e2_hi := 610197 / 1000000)
    (cw_lo := 3190287 / 5000000) (cw_hi := 255223 / 400000)
    (sw_lo := 1752317 / 20000000000) (sw_hi := 4380793 / 50000000000)
    (by delta deanePointConds
        simp -zeta only
          [expTaylor7_def, cosTaylor5_def, sinDivTaylor5_def]
        repeat' apply And.intro <;> norm_num)
  rcases hcert with ⟨_, _, _, hτL, hδL, hτR, hδR, _, _⟩
  nlinarith [hτL.1, hτL.2, hδL.1, hδL.2, hτR.1, hτR.2, hδR.1, hδR.2]

/-- Existence of a codimension-2 criticality crossing `R_* ∈ (16.86, 16.87) ⊂ (16, 20)` for
Deane's boost converter (`\eqref{eq:powerConverterParameters}`, Section 5, lines 960–979), where the
`LR`-cycle matrix `A_R A_L` along the genuine period-2 grazing `RR`-cycle attains eigenvalue `+1`
(`τ_R = (1 + δ_L)(1 + δ_R) / τ_L`), with `(δ_L, δ_R) ∈ subset (vii) ⊂ Q_4`, `τ_L < 0`,
`IsSchurMatrix2 (A_L)`, `det Dg_R < 0 < det Dg_L`, and `sin(ω T) ≠ 0`. -/
theorem exists_criticality_crossing_boost :
    ∃ R_star, ∃ hR : R_star ∈ Set.Ioo (1686 / 100 : ℝ) (1687 / 100),
      let P := deaneParamsAt R_star (by linarith [hR.1])
      let Iref := grazingIref P; let v0 := grazingV0 P
      let τL := tauLBoost P Iref v0; let δL := deltaLBoost P Iref v0
      let τR := tauRBoost P Iref v0; let δR := deltaRBoost P Iref v0
      R_star ∈ Set.Ioo (16 : ℝ) 20 ∧
      grazingSystemDet P ≠ 0 ∧
      ((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot 1 ∧
      boostThreshold P Iref < Iref ∧
      Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
      ¬ Function.IsFixedPt (boostStroboscopicMap P Iref) (boostThreshold P Iref, v0) ∧
      Matrix.det (boostRightJacobianAtThreshold P Iref v0) < 0 ∧
      0 < Matrix.det (boostLeftJacobian P) ∧
      Real.sin (boostFreq P * P.T) ≠ 0 ∧
      (δL, δR) ∈ fourthQuadrant ∧
      τL < 0 ∧
      inQ4Subset .vii (δL, δR) ∧
      IsSchurMatrix2 (leftPieceMatrix τL δL) ∧
      τR = (1 + δL) * (1 + δR) / τL := by
  let critFun : ℝ → ℝ := fun R ↦
    let P := deaneParamsClamped R
    let Iref := grazingIref P
    let v0 := grazingV0 P
    (1 + deltaLBoost P Iref v0) * (1 + deltaRBoost P Iref v0) -
      tauLBoost P Iref v0 * tauRBoost P Iref v0
  let kF : ℝ → ℝ := fun R ↦ boostDamping (deaneParamsClamped R)
  let ωF : ℝ → ℝ := fun R ↦ boostFreq (deaneParamsClamped R)
  let e1F : ℝ → ℝ := fun R ↦ Real.exp (-kF R * (deaneParamsClamped R).T)
  let e2F : ℝ → ℝ := fun R ↦
    Real.exp (-(deaneParamsClamped R).T / ((deaneParamsClamped R).R * (deaneParamsClamped R).C))
  let cwF : ℝ → ℝ := fun R ↦ Real.cos (ωF R * (deaneParamsClamped R).T)
  let swF : ℝ → ℝ := fun R ↦ Real.sin (ωF R * (deaneParamsClamped R).T) / ωF R
  have hR_cont : Continuous (fun R : ℝ ↦ (deaneParamsClamped R).R) := by
    have : (fun R : ℝ ↦ (deaneParamsClamped R).R) = fun R ↦ max 15 R := by
      ext R; exact deaneParamsAt_R (max 15 R) (le_max_left 15 R)
    rw [this]; exact continuous_const.max continuous_id
  have hk_cont : Continuous kF := by
    have : kF = fun R ↦ 1 / (2 * (deaneParamsClamped R).R * (3 / 250000)) := by
      ext R; dsimp only [kF]; rw [boostDamping_def]; simp [deaneParamsClamped]
    rw [this]
    refine continuous_const.div ((continuous_const.mul hR_cont).mul continuous_const) fun R ↦ ?_
    have : 0 < (deaneParamsClamped R).R := (deaneParamsClamped R).hR; positivity
  have hω_cont : Continuous ωF := by
    have : ωF = fun R ↦
        Real.sqrt (1 / ((1 / 1000 : ℝ) * (3 / 250000)) - kF R ^ 2) := by
      ext R; dsimp only [ωF, kF]; rw [boostFreq_def]; simp [deaneParamsClamped]
    rw [this]
    exact Real.continuous_sqrt.comp (continuous_const.sub (hk_cont.pow 2))
  have he1_cont : Continuous e1F := by
    have : e1F = fun R ↦ Real.exp (-kF R * (1 / 10000)) := by
      ext R; dsimp only [e1F, kF]; simp [deaneParamsClamped]
    rw [this]
    exact Real.continuous_exp.comp (hk_cont.neg.mul continuous_const)
  have he2_cont : Continuous e2F := by
    have : e2F = fun R ↦ Real.exp (-(1 / 10000) / ((deaneParamsClamped R).R * (3 / 250000))) := by
      ext R; dsimp only [e2F]; simp [deaneParamsClamped]
    rw [this]
    refine Real.continuous_exp.comp (continuous_const.div (hR_cont.mul continuous_const) fun R ↦ ?_)
    have : 0 < (deaneParamsClamped R).R := (deaneParamsClamped R).hR; positivity
  have hcw_cont : Continuous cwF := by
    have : cwF = fun R ↦ Real.cos (ωF R * (1 / 10000)) := by
      ext R; dsimp only [cwF, ωF]; simp [deaneParamsClamped]
    rw [this]
    exact Real.continuous_cos.comp (hω_cont.mul continuous_const)
  have hsw_cont : Continuous swF := by
    have : swF = fun R ↦ Real.sin (ωF R * (1 / 10000)) / ωF R := by
      ext R; dsimp only [swF, ωF]; simp [deaneParamsClamped]
    rw [this]
    exact (Real.continuous_sin.comp (hω_cont.mul continuous_const)).div hω_cont
      (fun R ↦ (boostFreq_pos (deaneParamsClamped R)).ne')
  have hc1_cont : Continuous (fun R : ℝ ↦ e1F R * (cwF R + kF R * swF R)) :=
    he1_cont.mul (hcw_cont.add (hk_cont.mul hsw_cont))
  have hc2_cont : Continuous (fun R : ℝ ↦ e1F R * (1 / (1 / 1000 : ℝ)) * swF R) :=
    (he1_cont.mul continuous_const).mul hsw_cont
  have hd1_cont : Continuous (fun R : ℝ ↦ e1F R * (1 / (3 / 250000 : ℝ)) * swF R) :=
    (he1_cont.mul continuous_const).mul hsw_cont
  have hd2_cont : Continuous (fun R : ℝ ↦ e1F R * (kF R * swF R - cwF R)) :=
    he1_cont.mul ((hk_cont.mul hsw_cont).sub hcw_cont)
  have hΔ_eq : (fun R : ℝ ↦ grazingSystemDet (deaneParamsClamped R)) = fun R ↦
      let c1 := e1F R * (cwF R + kF R * swF R)
      let c2 := e1F R * (1 / (1 / 1000 : ℝ)) * swF R
      let d1 := e1F R * (1 / (3 / 250000 : ℝ)) * swF R
      let d2 := e1F R * (kF R * swF R - cwF R)
      (1 - c1) * (d2 * e2F R + 1) + c2 * d1 * e2F R := by
    ext R
    rw [grazingSystemDet_def]
    dsimp only [e1F, e2F, cwF, swF, kF, ωF, deaneParamsClamped]
    rw [deaneParamsAt_L _ _, deaneParamsAt_C _ _]
  have hΔ_cont : Continuous (fun R : ℝ ↦ grazingSystemDet (deaneParamsClamped R)) := by
    rw [hΔ_eq]
    exact ((continuous_const.sub hc1_cont).mul
      ((hd2_cont.mul he2_cont).add continuous_const)).add ((hc2_cont.mul hd1_cont).mul he2_cont)
  have hΔ_ne : ∀ R ∈ Set.Icc (16 : ℝ) 20, grazingSystemDet (deaneParamsClamped R) ≠ 0 := by
    intro R hR
    rw [deaneParamsClamped_eq (by linarith [hR.1])]
    exact (deane_interval_uniform_properties hR).1.ne'
  have hI_eq : (fun R : ℝ ↦ grazingIref (deaneParamsClamped R)) = fun R ↦
      let c1 := e1F R * (cwF R + kF R * swF R)
      let c2 := e1F R * (1 / (1 / 1000 : ℝ)) * swF R
      let d1 := e1F R * (1 / (3 / 250000 : ℝ)) * swF R
      let d2 := e1F R * (kF R * swF R - cwF R)
      let B1 := (c1 - 1) * (10 / (deaneParamsClamped R).R) - c2 * 10 -
        10 * (1 / 10000 : ℝ) / (1 / 1000)
      let B2 := d1 * (10 / (deaneParamsClamped R).R) - d2 * 10 - 10
      (-B1 * (d2 * e2F R + 1) + c2 * e2F R * B2) / grazingSystemDet (deaneParamsClamped R) := by
    ext R
    rw [grazingIref_def]
    dsimp only [e1F, e2F, cwF, swF, kF, ωF, deaneParamsClamped]
    rw [deaneParamsAt_L _ _, deaneParamsAt_C _ _, deaneParamsAt_T _ _, deaneParamsAt_VI _ _]
  have hB1_cont : Continuous (fun R : ℝ ↦
      (e1F R * (cwF R + kF R * swF R) - 1) * (10 / (deaneParamsClamped R).R) -
        (e1F R * (1 / (1 / 1000 : ℝ)) * swF R) * 10 - 10 * (1 / 10000 : ℝ) / (1 / 1000)) :=
    (((hc1_cont.sub continuous_const).mul
      (continuous_const.div hR_cont fun R ↦ (deaneParamsClamped R).hR.ne')).sub
      (hc2_cont.mul continuous_const)).sub continuous_const
  have hB2_cont : Continuous (fun R : ℝ ↦
      (e1F R * (1 / (3 / 250000 : ℝ)) * swF R) * (10 / (deaneParamsClamped R).R) -
        (e1F R * (kF R * swF R - cwF R)) * 10 - 10) :=
    ((hd1_cont.mul
      (continuous_const.div hR_cont fun R ↦ (deaneParamsClamped R).hR.ne')).sub
      (hd2_cont.mul continuous_const)).sub continuous_const
  have hI_cont : ContinuousOn (fun R : ℝ ↦ grazingIref (deaneParamsClamped R)) (Set.Icc 16 20) := by
    rw [hI_eq]
    refine ContinuousOn.div (Continuous.continuousOn ?_) hΔ_cont.continuousOn hΔ_ne
    exact ((hB1_cont.neg.mul ((hd2_cont.mul he2_cont).add continuous_const)).add
      ((hc2_cont.mul he2_cont).mul hB2_cont))
  have hv_eq : (fun R : ℝ ↦ grazingV0 (deaneParamsClamped R)) = fun R ↦
      let c1 := e1F R * (cwF R + kF R * swF R)
      let c2 := e1F R * (1 / (1 / 1000 : ℝ)) * swF R
      let d1 := e1F R * (1 / (3 / 250000 : ℝ)) * swF R
      let d2 := e1F R * (kF R * swF R - cwF R)
      let B1 := (c1 - 1) * (10 / (deaneParamsClamped R).R) - c2 * 10 -
        10 * (1 / 10000 : ℝ) / (1 / 1000)
      let B2 := d1 * (10 / (deaneParamsClamped R).R) - d2 * 10 - 10
      ((c1 - 1) * B2 - B1 * d1) / grazingSystemDet (deaneParamsClamped R) := by
    ext R
    rw [grazingV0_def]
    dsimp only [e1F, cwF, swF, kF, ωF, deaneParamsClamped]
    rw [deaneParamsAt_L _ _, deaneParamsAt_C _ _, deaneParamsAt_T _ _, deaneParamsAt_VI _ _]
  have hv_cont : ContinuousOn (fun R : ℝ ↦ grazingV0 (deaneParamsClamped R)) (Set.Icc 16 20) := by
    rw [hv_eq]
    refine ContinuousOn.div (Continuous.continuousOn ?_) hΔ_cont.continuousOn hΔ_ne
    exact (((hc1_cont.sub continuous_const).mul hB2_cont).sub (hB1_cont.mul hd1_cont))
  have hcrit_cont : ContinuousOn critFun (Set.Icc 16 20) := by
    let b11F : ℝ → ℝ := fun R ↦ 1 - e2F R * grazingV0 (deaneParamsClamped R) / 10
    let b21F : ℝ → ℝ := fun R ↦ (25 / 3 : ℝ) * grazingIref (deaneParamsClamped R)
    let τLF : ℝ → ℝ := fun R ↦ e1F R * (cwF R + kF R * swF R) * b11F R ^ 2 -
      e1F R * 1000 * swF R * (b21F R * (b11F R + 1)) - e1F R * (kF R * swF R - cwF R) * e2F R
    let δLF : ℝ → ℝ := fun R ↦ (b11F R * e2F R) ^ 2
    let τRF : ℝ → ℝ := fun R ↦ e1F R * (cwF R + kF R * swF R) * b11F R -
      e1F R * 1000 * swF R * b21F R - e1F R * (kF R * swF R - cwF R) * e2F R
    let δRF : ℝ → ℝ := fun R ↦ b11F R * e2F R ^ 2
    have h_eq : ∀ R ∈ Set.Icc (16 : ℝ) 20, critFun R =
        (1 + δLF R) * (1 + δRF R) - τLF R * τRF R := by
      intro R _
      dsimp only [critFun, τLF, δLF, τRF, δRF, b11F, b21F, e1F, e2F, cwF, swF, kF, ωF]
      rw [deltaLBoost_eq, deltaRBoost_eq, tauLBoost_eq, tauRBoost_eq]
      set P := deaneParamsClamped R
      have hPL : P.L = 1 / 1000 := deaneParamsAt_L _ _
      have hPC : P.C = 3 / 250000 := deaneParamsAt_C _ _
      have hPVI : P.VI = 10 := deaneParamsAt_VI _ _
      rw [hPL, hPC, hPVI]
      ring
    refine ContinuousOn.congr ?_ h_eq
    have hb11_cont : ContinuousOn b11F (Set.Icc 16 20) :=
      continuousOn_const.sub ((he2_cont.continuousOn.mul hv_cont).div_const 10)
    have hb21_cont : ContinuousOn b21F (Set.Icc 16 20) := continuousOn_const.mul hI_cont
    have hc2_cont' : ContinuousOn (fun R ↦ e1F R * 1000 * swF R) (Set.Icc 16 20) :=
      (he1_cont.continuousOn.mul continuousOn_const).mul hsw_cont.continuousOn
    have hd2e2_cont :
        ContinuousOn (fun R ↦ e1F R * (kF R * swF R - cwF R) * e2F R) (Set.Icc 16 20) :=
      hd2_cont.continuousOn.mul he2_cont.continuousOn
    have hτL_cont : ContinuousOn τLF (Set.Icc 16 20) :=
      ((hc1_cont.continuousOn.mul (hb11_cont.pow 2)).sub
        (hc2_cont'.mul (hb21_cont.mul (hb11_cont.add continuousOn_const)))).sub hd2e2_cont
    have hδL_cont : ContinuousOn δLF (Set.Icc 16 20) :=
      (hb11_cont.mul he2_cont.continuousOn).pow 2
    have hτR_cont : ContinuousOn τRF (Set.Icc 16 20) :=
      ((hc1_cont.continuousOn.mul hb11_cont).sub (hc2_cont'.mul hb21_cont)).sub hd2e2_cont
    have hδR_cont : ContinuousOn δRF (Set.Icc 16 20) :=
      hb11_cont.mul (he2_cont.continuousOn.pow 2)
    exact ((continuousOn_const.add hδL_cont).mul (continuousOn_const.add hδR_cont)).sub
      (hτL_cont.mul hτR_cont)
  have h1686 : critFun (1686 / 100) < 0 := by
    dsimp only [critFun]
    rw [deaneParamsClamped_eq (by norm_num)]
    exact deane_1686_criticality_neg
  have h1687 : 0 < critFun (1687 / 100) := by
    dsimp only [critFun]
    rw [deaneParamsClamped_eq (by norm_num)]
    exact deane_1687_criticality_pos
  have hcrit_sub : ContinuousOn critFun (Set.Icc (1686 / 100 : ℝ) (1687 / 100)) :=
    hcrit_cont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨R_star, hR_mem, hR_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1686 / 100 : ℝ) ≤ 1687 / 100) hcrit_sub
      ⟨le_of_lt h1686, le_of_lt h1687⟩
  have hR_ne1686 : R_star ≠ 1686 / 100 := fun h ↦ by rw [h] at hR_zero; linarith
  have hR_ne1687 : R_star ≠ 1687 / 100 := fun h ↦ by rw [h] at hR_zero; linarith
  have hR_mem20 : R_star ∈ Set.Icc (16 : ℝ) 20 :=
    ⟨by linarith [hR_mem.1], by linarith [hR_mem.2]⟩
  have hR_oo20 : R_star ∈ Set.Ioo (16 : ℝ) 20 :=
    ⟨by linarith [hR_mem.1], by linarith [hR_mem.2]⟩
  refine ⟨R_star,
    ⟨lt_of_le_of_ne hR_mem.1 (Ne.symm hR_ne1686), lt_of_le_of_ne hR_mem.2 hR_ne1687⟩, ?_⟩
  intro P Iref v0 τL δL τR δR
  have hunif := deane_interval_uniform_properties hR_mem20
  rcases hunif with ⟨hΔ, hth, _, hper, hnfix, _, _, hdetR, hdetL, hsin,
    ⟨hτL_neg, _, _, _, _⟩, hviii, _, hschurL, _, _⟩
  have hcrit_star : (1 + δL) * (1 + δR) - τL * τR = 0 := by
    have := hR_zero
    dsimp only [critFun] at this
    rwa [deaneParamsClamped_eq (by linarith [hR_mem.1])] at this
  have hτR_eq : τR = (1 + δL) * (1 + δR) / τL := by
    rw [eq_div_iff hτL_neg.ne]; linarith
  have heig : ((rightPieceMatrix τR δR * leftPieceMatrix τL δL).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot 1 :=
    (lrCycle_eigenvalue_one_iff hτL_neg.ne).mpr hτR_eq
  exact ⟨hR_oo20, hΔ.ne', heig, hth, hper, hnfix, hdetR, hdetL, hsin,
    inQ4Subset_subset_fourthQuadrant .vii hviii, hτL_neg, hviii, hschurL, hτR_eq⟩

end Papers.arxiv_2210_14445
