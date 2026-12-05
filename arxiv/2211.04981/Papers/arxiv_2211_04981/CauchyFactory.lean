module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2211_04981.LinearFactory
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Cauchy-Kernel Bernoulli Factory and Geometric-Series Power Simulators

This module constructs a `{1, i, -1, -i}`-valued unbiased coin simulator `cauchyUnitFactory`
with complex expectation `cauchyScale δ R / (ζ - p)` for any `ζ ∈ ℂ` at distance at least `δ`
from `p ∈ [0, 1]`, together with independent power products `repeatUnit4` and exponential
trial-count tails for geometric series mixtures (`mix_geom_hasExpTail`).

## Main definitions

* `Papers.arxiv_2211_04981.CauchyFactory.unit4Val`: fourth roots of unity `1, i, -1, -i`.
* `Papers.arxiv_2211_04981.CauchyFactory.cauchyScale`: uniform scaling constant `c₀(δ, R) > 0`.
* `Papers.arxiv_2211_04981.CauchyFactory.cauchyUnitFactory`: `{1, i, -1, -i}`-valued unbiased
  simulator of `cauchyScale δ R / (ζ - p)`.
* `Papers.arxiv_2211_04981.CauchyFactory.repeatUnit4`: `m`-fold independent product in `Fin 4`.
* `Papers.arxiv_2211_04981.CauchyFactory.geomPMF`: geometric distribution on `ℕ`.

## Main results

* `cauchyUnitFactory_hasExpTail`, `cauchyUnitFactory_expectation`
* `repeatUnit4_expectation`, `mix_geom_hasExpTail`
-/

public section

open scoped ENNReal unitInterval BigOperators
open Filter Topology Finset

namespace Papers.arxiv_2211_04981

namespace CauchyFactory

open LinearFactory

/-! ### Cauchy-kernel unbiased simulator (`{1, i, -1, -i}`-valued) -/

/-- Fourth roots of unity `1, i, -1, -i` indexed by `Fin 4`. -/
@[expose] noncomputable def unit4Val (z : Fin 4) : ℂ := Complex.I ^ (z : ℕ)

theorem unit4Val_add (z₁ z₂ : Fin 4) : unit4Val (z₁ + z₂) = unit4Val z₁ * unit4Val z₂ := by
  fin_cases z₁ <;> fin_cases z₂ <;> simp [unit4Val, pow_succ, pow_zero]

/-- Denominator normalization constant `M₁(R)` depending only on the contour bound `R`. -/
noncomputable def cauchyM1 (R : ℝ) : ℝ := 2 * ((R + 1) ^ 2 + R ^ 2 + 1)

/-- Numerator normalization constant `M₂(R)` depending only on the contour bound `R`. -/
noncomputable def cauchyM2 (R : ℝ) : ℝ := R + 2

/-- Margin constant `ε₁(δ, R) ∈ (0, 1/4]` for the Cauchy denominator factory. -/
noncomputable def cauchyEps1 (δ R : ℝ) : ℝ := min (1 / 4) (δ ^ 2 / cauchyM1 R)

/-- Uniform scaling constant `c₀(δ, R) > 0` in `E[Z] = c₀ / (ζ - p)`. -/
noncomputable def cauchyScale (δ R : ℝ) : ℝ :=
  cauchyEps1 δ R * cauchyM1 R / (4 * cauchyM2 R)

theorem cauchyM1_pos {R : ℝ} (hR : 0 ≤ R) : 0 < cauchyM1 R := by
  dsimp [cauchyM1]; positivity

theorem cauchyM2_pos {R : ℝ} (hR : 0 ≤ R) : 0 < cauchyM2 R := by
  dsimp [cauchyM2]; linarith

theorem cauchyEps1_pos {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) : 0 < cauchyEps1 δ R :=
  lt_min (by norm_num) (div_pos (sq_pos_of_pos hδ) (cauchyM1_pos hR))

theorem cauchyEps1_lt_half {δ R : ℝ} : cauchyEps1 δ R < 1 / 2 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

theorem cauchyScale_pos {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) : 0 < cauchyScale δ R :=
  div_pos (mul_pos (cauchyEps1_pos hδ hR) (cauchyM1_pos hR))
    (mul_pos (by norm_num) (cauchyM2_pos hR))

private theorem eqTwoFlips_generates {A : CoinAlgorithm Bool} {c : PMF Bool} {q : I}
    (hnone : Tendsto (fun n ↦ (A.bind fun b₁ ↦ A.map fun b₂ ↦ (b₁ == b₂)).run c n none)
      atTop (𝓝 0))
    (hA : A.Generates c (Cslib.Probability.PMF.coin q)) :
    (A.bind fun b₁ ↦ A.map fun b₂ ↦ (b₁ == b₂)).Generates c
      (Cslib.Probability.PMF.coin ⟨1 / 2 + 2 * ((q : ℝ) - 1 / 2) ^ 2, by nlinarith,
        by nlinarith [q.2.1, q.2.2]⟩) := by
  have hbind := CoinAlgorithm.bind_generates hnone hA
    (qB := fun b₁ ↦ (Cslib.Probability.PMF.coin q).map fun b₂ ↦ (b₁ == b₂))
    (fun b₁ ↦ CoinAlgorithm.map_generates (fun b₂ ↦ (b₁ == b₂)) hA)
  have hpmf : (Cslib.Probability.PMF.coin q).bind
      (fun b₁ ↦ (Cslib.Probability.PMF.coin q).map fun b₂ ↦ (b₁ == b₂)) =
      Cslib.Probability.PMF.coin ⟨1 / 2 + 2 * ((q : ℝ) - 1 / 2) ^ 2, by nlinarith,
        by nlinarith [q.2.1, q.2.2]⟩ := by
    ext b
    cases b with
    | true =>
      simp only [PMF.bind_apply, PMF.map_apply, tsum_bool, beq_true, beq_false,
        Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte, zero_add, add_zero, Cslib.Probability.PMF.coin_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr q.2.2), ← ENNReal.ofReal_mul q.2.1,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr q.2.2) (sub_nonneg.mpr q.2.2))
          (mul_nonneg q.2.1 q.2.1)]
      congr 1; ring
    | false =>
      simp only [PMF.bind_apply, PMF.map_apply, tsum_bool, beq_true, beq_false,
        Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, zero_add, add_zero, Cslib.Probability.PMF.coin_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr q.2.2), ← ENNReal.ofReal_mul q.2.1,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr q.2.2) q.2.1)
          (mul_nonneg q.2.1 (sub_nonneg.mpr q.2.2))]
      congr 1; ring
  rwa [hpmf] at hbind

private theorem halfMix_generates {A B : CoinAlgorithm Bool} {c : PMF Bool} {qA qB : I}
    (hnone : Tendsto (fun n ↦ (A.bind fun b ↦ if b then B else
        CoinAlgorithm.constBool ⟨1 / 2, by norm_num, by norm_num⟩).run c n none) atTop (𝓝 0))
    (hA : A.Generates c (Cslib.Probability.PMF.coin qA))
    (hB : B.Generates c (Cslib.Probability.PMF.coin qB)) :
    (A.bind fun b ↦ if b then B else
        CoinAlgorithm.constBool ⟨1 / 2, by norm_num, by norm_num⟩).Generates c
      (Cslib.Probability.PMF.coin ⟨1 / 2 + (qA : ℝ) * ((qB : ℝ) - 1 / 2),
        by nlinarith [qA.2.1, qA.2.2, qB.2.1, qB.2.2],
        by nlinarith [qA.2.1, qA.2.2, qB.2.1, qB.2.2]⟩) := by
  have hbind : (A.bind fun b ↦ if b then B else
      CoinAlgorithm.constBool ⟨1 / 2, by norm_num, by norm_num⟩).Generates c
      ((Cslib.Probability.PMF.coin qA).bind fun b ↦ if b then Cslib.Probability.PMF.coin qB else
        Cslib.Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩) :=
    CoinAlgorithm.bind_generates hnone hA fun b ↦ by
      cases b with
      | false => exact CoinAlgorithm.constBool_generates ⟨1 / 2, by norm_num, by norm_num⟩ c
      | true => exact hB
  have hpmf : (Cslib.Probability.PMF.coin qA).bind
      (fun b ↦ if b then Cslib.Probability.PMF.coin qB else
        Cslib.Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩) =
      Cslib.Probability.PMF.coin ⟨1 / 2 + (qA : ℝ) * ((qB : ℝ) - 1 / 2),
        by nlinarith [qA.2.1, qA.2.2, qB.2.1, qB.2.2],
        by nlinarith [qA.2.1, qA.2.2, qB.2.1, qB.2.2]⟩ := by
    ext b
    cases b with
    | true =>
      simp only [PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true,
        Cslib.Probability.PMF.coin_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr qA.2.2), ← ENNReal.ofReal_mul qA.2.1,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr qA.2.2) (by norm_num))
          (mul_nonneg qA.2.1 qB.2.1)]
      congr 1; ring
    | false =>
      simp only [PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true,
        Cslib.Probability.PMF.coin_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr qA.2.2), ← ENNReal.ofReal_mul qA.2.1,
        ← ENNReal.ofReal_add (by nlinarith [qA.2.2])
          (mul_nonneg qA.2.1 (sub_nonneg.mpr qB.2.2))]
      congr 1; ring
  rwa [hpmf] at hbind

private noncomputable def cauchyGAlpha {R : ℝ} (hR : 0 ≤ R) (ζ : ℂ) (hre : |ζ.re| ≤ R) : I :=
  let L : ℝ := R + 1
  have hL : 0 < L := by dsimp [L]; linarith
  ⟨1 / 2 + (1 - ζ.re) / (2 * L), by
    have := le_abs_self ζ.re
    have h1 : -(1 / 2 : ℝ) ≤ (1 - ζ.re) / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [L]; linarith
    linarith, by
    have := neg_abs_le ζ.re
    have h1 : (1 - ζ.re) / (2 * L) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; dsimp [L]; linarith
    linarith⟩

private noncomputable def cauchyGBeta {R : ℝ} (hR : 0 ≤ R) (ζ : ℂ) (hre : |ζ.re| ≤ R) : I :=
  let L : ℝ := R + 1
  have hL : 0 < L := by dsimp [L]; linarith
  ⟨1 / 2 + (-ζ.re) / (2 * L), by
    have := le_abs_self ζ.re
    have h1 : -(1 / 2 : ℝ) ≤ (-ζ.re) / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [L]; linarith
    linarith, by
    have := neg_abs_le ζ.re
    have h1 : (-ζ.re) / (2 * L) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; dsimp [L]; linarith
    linarith⟩

private noncomputable def cauchyInvDenom {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (ζ : ℂ)
    (hre : |ζ.re| ≤ R) : CoinAlgorithm Bool :=
  let L : ℝ := R + 1
  let g := oneFlipAffine (cauchyGAlpha hR ζ hre) (cauchyGBeta hR ζ hre)
  let sq := g.bind fun b₁ ↦ g.map fun b₂ ↦ (b₁ == b₂)
  let aff := affineFactory (2 * L ^ 2 / cauchyM1 R) ((ζ.im ^ 2 - L ^ 2) / cauchyM1 R)
    (cauchyEps1_pos hδ hR) cauchyEps1_lt_half
  let denom := CoinAlgorithm.compose aff sq
  CoinAlgorithm.compose
    (invFactory (cauchyEps1_pos hδ hR) (lt_trans cauchyEps1_lt_half (by norm_num))) denom

private theorem cauchyInvDenom_val_mem {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) {ζ : ℂ} {p : I}
    (hp : δ ^ 2 ≤ (ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) :
    0 ≤ cauchyEps1 δ R * cauchyM1 R / (2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2)) ∧
      cauchyEps1 δ R * cauchyM1 R / (2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2)) ≤ 1 := by
  have hden : 0 < 2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) := by nlinarith [sq_pos_of_pos hδ]
  refine ⟨div_nonneg (mul_nonneg (cauchyEps1_pos hδ hR).le (cauchyM1_pos hR).le) hden.le, ?_⟩
  rw [div_le_one hden]
  have h1 : cauchyEps1 δ R ≤ δ ^ 2 / cauchyM1 R := min_le_right _ _
  have h2 : cauchyEps1 δ R * cauchyM1 R ≤ δ ^ 2 := (le_div_iff₀ (cauchyM1_pos hR)).mp h1
  nlinarith [sq_pos_of_pos hδ]

private theorem cauchyInvDenom_spec {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (ζ : ℂ)
    (hre : |ζ.re| ≤ R) (him : |ζ.im| ≤ R) :
    ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I) (hp : δ ^ 2 ≤ (ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2),
        (cauchyInvDenom hδ hR ζ hre).HasExpTail (Cslib.Probability.PMF.coin p) K ρ ∧
        (cauchyInvDenom hδ hR ζ hre).Generates (Cslib.Probability.PMF.coin p)
          (Cslib.Probability.PMF.coin
            ⟨cauchyEps1 δ R * cauchyM1 R / (2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2)),
              (cauchyInvDenom_val_mem hδ hR hp).1,
              (cauchyInvDenom_val_mem hδ hR hp).2⟩) := by
  let L : ℝ := R + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hM1 : 0 < cauchyM1 R := cauchyM1_pos hR
  obtain ⟨Ka, hKa, ρa, hρa0, hρa1, ha⟩ :=
    affineFactory_hasExpTail (2 * L ^ 2 / cauchyM1 R) ((ζ.im ^ 2 - L ^ 2) / cauchyM1 R)
      (cauchyEps1_pos hδ hR) cauchyEps1_lt_half
  obtain ⟨Ki, hKi, ρi, hρi0, hρi1, hi⟩ :=
    invFactory_hasExpTail (cauchyEps1_pos hδ hR) (lt_trans cauchyEps1_lt_half (by norm_num))
  have hsq_C : (1 : ℝ) ≤ (2 + 2) / Real.sqrt (1 / 2) := by
    have hsq1 : Real.sqrt (1 / 2) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
    rw [one_le_div (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hsq_ρ0 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ρ1 : Real.sqrt (1 / 2) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨Kd, hKd, ρd, hρd0, hρd1, hcd⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hKa hρa0 hρa1 hsq_C hsq_ρ0 hsq_ρ1
  obtain ⟨K, hK, ρ, hρ0, hρ1, hco⟩ :=
    CoinAlgorithm.compose_hasExpTail_constants hKi hρi0 hρi1 hKd hρd0 hρd1
  refine ⟨K, hK, ρ, hρ0, hρ1, fun p hp ↦ ?_⟩
  let g := oneFlipAffine (cauchyGAlpha hR ζ hre) (cauchyGBeta hR ζ hre)
  let sq := g.bind fun b₁ ↦ g.map fun b₂ ↦ (b₁ == b₂)
  have hsq_tail : sq.HasExpTail (Cslib.Probability.PMF.coin p)
      ((2 + 2) / Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) :=
    CoinAlgorithm.bind_hasExpTail (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (oneFlipAffine_hasExpTail _ _ _)
      (fun _ ↦ CoinAlgorithm.map_hasExpTail _ (oneFlipAffine_hasExpTail _ _ _))
  have hsq_none := CoinAlgorithm.tendsto_run_none_of_hasExpTail hsq_ρ0.le hsq_ρ1 hsq_tail
  have hsq_gen_raw := eqTwoFlips_generates hsq_none (oneFlipAffine_generates _ _ p)
  have hpa_le : |ζ.re - (p : ℝ)| ≤ L := by
    rw [abs_le]; have := abs_le.mp hre; dsimp [L]; constructor <;> linarith [p.2.1, p.2.2]
  have hpa_sq : (ζ.re - (p : ℝ)) ^ 2 ≤ L ^ 2 := by
    have h1 : |ζ.re - (p : ℝ)| ≤ |L| := by rw [abs_of_nonneg hL.le]; exact hpa_le
    exact sq_le_sq.mpr h1
  set qsq : I := ⟨1 / 2 + (ζ.re - (p : ℝ)) ^ 2 / (2 * L ^ 2), by positivity, by
    have : (ζ.re - (p : ℝ)) ^ 2 / (2 * L ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith⟩
  have hsq_Ieq : (⟨1 / 2 + 2 * (((p : ℝ) * (cauchyGAlpha hR ζ hre : ℝ) +
      (1 - (p : ℝ)) * (cauchyGBeta hR ζ hre : ℝ)) - 1 / 2) ^ 2,
      by nlinarith, by
        have h1 : 0 ≤ (p : ℝ) * (cauchyGAlpha hR ζ hre : ℝ) +
            (1 - (p : ℝ)) * (cauchyGBeta hR ζ hre : ℝ) :=
          add_nonneg (mul_nonneg p.2.1 (cauchyGAlpha hR ζ hre).2.1)
            (mul_nonneg (sub_nonneg.mpr p.2.2) (cauchyGBeta hR ζ hre).2.1)
        have h2 : (p : ℝ) * (cauchyGAlpha hR ζ hre : ℝ) +
            (1 - (p : ℝ)) * (cauchyGBeta hR ζ hre : ℝ) ≤ 1 := by
          nlinarith [p.2.1, p.2.2, (cauchyGAlpha hR ζ hre).2.1, (cauchyGAlpha hR ζ hre).2.2,
            (cauchyGBeta hR ζ hre).2.1, (cauchyGBeta hR ζ hre).2.2]
        nlinarith⟩ : I) = qsq := by
    ext; dsimp [qsq, cauchyGAlpha, cauchyGBeta, L]; field_simp [hL.ne']; ring
  have hsq_gen : sq.Generates (Cslib.Probability.PMF.coin p) (Cslib.Probability.PMF.coin qsq) := by
    rwa [hsq_Ieq] at hsq_gen_raw
  have haff_val : 2 * L ^ 2 / cauchyM1 R * (qsq : ℝ) + (ζ.im ^ 2 - L ^ 2) / cauchyM1 R =
      ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) / cauchyM1 R := by
    dsimp [qsq]; field_simp [hL.ne', hM1.ne']; ring
  have haff0 : cauchyEps1 δ R ≤
      2 * L ^ 2 / cauchyM1 R * (qsq : ℝ) + (ζ.im ^ 2 - L ^ 2) / cauchyM1 R := by
    rw [haff_val]
    exact le_trans (min_le_right _ _) (div_le_div_of_nonneg_right hp hM1.le)
  have him_sq : ζ.im ^ 2 ≤ R ^ 2 := by
    have h1 : |ζ.im| ≤ |R| := by rw [abs_of_nonneg hR]; exact him
    exact sq_le_sq.mpr h1
  have haff1 : 2 * L ^ 2 / cauchyM1 R * (qsq : ℝ) + (ζ.im ^ 2 - L ^ 2) / cauchyM1 R ≤
      1 - cauchyEps1 δ R := by
    rw [haff_val]
    have hlt_half : ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) / cauchyM1 R ≤ 1 / 2 := by
      rw [div_le_iff₀ hM1]; dsimp [cauchyM1, L] at *; linarith
    have hε_le : cauchyEps1 δ R ≤ 1 / 4 := min_le_left _ _
    linarith
  let aff := affineFactory (2 * L ^ 2 / cauchyM1 R) ((ζ.im ^ 2 - L ^ 2) / cauchyM1 R)
    (cauchyEps1_pos hδ hR) cauchyEps1_lt_half
  let denom := CoinAlgorithm.compose aff sq
  have hdenom_tail : denom.HasExpTail (Cslib.Probability.PMF.coin p) Kd ρd :=
    hcd _ _ _ _ hsq_gen (ha qsq haff0 haff1) hsq_tail
  have hdenom_none := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρd0.le hρd1 hdenom_tail
  have hdenom_gen_raw := CoinAlgorithm.compose_generates hdenom_none hsq_gen
    (affineFactory_generates _ _ (cauchyEps1_pos hδ hR) cauchyEps1_lt_half qsq haff0 haff1)
  set rval : I := ⟨((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) / cauchyM1 R, by positivity, by
    rw [div_le_one hM1]; dsimp [cauchyM1, L] at *; linarith⟩
  have hr_Ieq : (⟨2 * L ^ 2 / cauchyM1 R * (qsq : ℝ) + (ζ.im ^ 2 - L ^ 2) / cauchyM1 R,
      by linarith [cauchyEps1_pos hδ hR], by linarith [cauchyEps1_pos hδ hR]⟩ : I) = rval := by
    ext; exact haff_val
  have hdenom_gen : denom.Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin rval) := by
    rwa [hr_Ieq] at hdenom_gen_raw
  have hr_ge : cauchyEps1 δ R ≤ (rval : ℝ) := by dsimp [rval]; rw [← haff_val]; exact haff0
  have htail : (cauchyInvDenom hδ hR ζ hre).HasExpTail (Cslib.Probability.PMF.coin p) K ρ :=
    hco _ _ _ _ hdenom_gen (hi rval hr_ge) hdenom_tail
  refine ⟨htail, ?_⟩
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 htail
  have hgen := CoinAlgorithm.compose_generates hnone hdenom_gen
    (invFactory_generates (cauchyEps1_pos hδ hR) (lt_trans cauchyEps1_lt_half (by norm_num))
      rval hr_ge)
  have hfin_Ieq : (⟨cauchyEps1 δ R / (2 * (rval : ℝ)),
      div_nonneg (cauchyEps1_pos hδ hR).le (by linarith [cauchyEps1_pos hδ hR]),
      (div_le_one (by linarith [cauchyEps1_pos hδ hR])).mpr
        (by linarith [cauchyEps1_pos hδ hR])⟩ : I) =
      ⟨cauchyEps1 δ R * cauchyM1 R / (2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2)),
        (cauchyInvDenom_val_mem hδ hR hp).1,
        (cauchyInvDenom_val_mem hδ hR hp).2⟩ := by
    ext; dsimp [rval]
    have hd_ne : ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) ≠ 0 := by nlinarith [sq_pos_of_pos hδ]
    field_simp [hM1.ne', hd_ne]
  simpa [cauchyInvDenom, denom, aff, sq, g, L, hfin_Ieq] using hgen

private noncomputable def cauchyURe {R : ℝ} (hR : 0 ≤ R) (ζ : ℂ) (hre : |ζ.re| ≤ R) :
    CoinAlgorithm Bool :=
  let M2 := cauchyM2 R
  have hM2 : 0 < M2 := cauchyM2_pos hR
  oneFlipAffine
    ⟨1 / 2 + (ζ.re - 1) / (2 * M2), by
      have := neg_abs_le ζ.re
      have h1 : -(1 / 2 : ℝ) ≤ (ζ.re - 1) / (2 * M2) := by
        rw [le_div_iff₀ (by positivity)]; dsimp [M2, cauchyM2]; linarith
      linarith, by
      have := le_abs_self ζ.re
      have h1 : (ζ.re - 1) / (2 * M2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; dsimp [M2, cauchyM2]; linarith
      linarith⟩
    ⟨1 / 2 + ζ.re / (2 * M2), by
      have := neg_abs_le ζ.re
      have h1 : -(1 / 2 : ℝ) ≤ ζ.re / (2 * M2) := by
        rw [le_div_iff₀ (by positivity)]; dsimp [M2, cauchyM2]; linarith
      linarith, by
      have := le_abs_self ζ.re
      have h1 : ζ.re / (2 * M2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; dsimp [M2, cauchyM2]; linarith
      linarith⟩

private noncomputable def cauchyUIm {R : ℝ} (hR : 0 ≤ R) (ζ : ℂ) (him : |ζ.im| ≤ R) :
    CoinAlgorithm Bool :=
  let M2 := cauchyM2 R
  have hM2 : 0 < M2 := cauchyM2_pos hR
  CoinAlgorithm.constBool
    ⟨1 / 2 + (-ζ.im) / (2 * M2), by
      have := le_abs_self ζ.im
      have h1 : -(1 / 2 : ℝ) ≤ (-ζ.im) / (2 * M2) := by
        rw [le_div_iff₀ (by positivity)]; dsimp [M2, cauchyM2]; linarith
      linarith, by
      have := neg_abs_le ζ.im
      have h1 : (-ζ.im) / (2 * M2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; dsimp [M2, cauchyM2]; linarith
      linarith⟩

/-- `{1, i, -1, -i}`-valued unbiased simulator of `cauchyScale δ R / (ζ - p)`. -/
noncomputable def cauchyUnitFactory {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (ζ : ℂ)
    (hre : |ζ.re| ≤ R) (him : |ζ.im| ≤ R) : CoinAlgorithm (Fin 4) :=
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let invD := cauchyInvDenom hδ hR ζ hre
  let reCoin := invD.bind fun b ↦ if b then cauchyURe hR ζ hre else CoinAlgorithm.constBool half
  let imCoin := invD.bind fun b ↦ if b then cauchyUIm hR ζ him else CoinAlgorithm.constBool half
  CoinAlgorithm.mix (Cslib.Probability.PMF.coin half) fun b ↦
    if b then reCoin.map fun t ↦ if t then (0 : Fin 4) else 2
    else imCoin.map fun t ↦ if t then (1 : Fin 4) else 3

/-- Uniform exponential trial-count tail for `cauchyUnitFactory`. -/
theorem cauchyUnitFactory_hasExpTail {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (ζ : ℂ)
    (hre : |ζ.re| ≤ R) (him : |ζ.im| ≤ R) :
    ∃ K ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p : I, δ ^ 2 ≤ (ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2 →
        (cauchyUnitFactory hδ hR ζ hre him).HasExpTail (Cslib.Probability.PMF.coin p) K ρ := by
  obtain ⟨Kd, hKd, ρd, hρd0, hρd1, hd⟩ := cauchyInvDenom_spec hδ hR ζ hre him
  set ρm := max ρd (1 / 2)
  have hρm0 : 0 < ρm := lt_max_of_lt_left hρd0
  have hρm1 : ρm < 1 := max_lt hρd1 (by norm_num)
  set C' := (Kd + 2) / Real.sqrt ρm
  have hC' : 1 ≤ C' := by
    have hsq1 : Real.sqrt ρm ≤ 1 := by rw [Real.sqrt_le_one]; exact hρm1.le
    rw [one_le_div (Real.sqrt_pos.mpr hρm0)]; linarith
  refine ⟨C', hC', Real.sqrt ρm, Real.sqrt_pos.mpr hρm0,
    by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρm0.le hρm1, fun p hp ↦ ?_⟩
  have hd_tail : (cauchyInvDenom hδ hR ζ hre).HasExpTail (Cslib.Probability.PMF.coin p) Kd ρm :=
    CoinAlgorithm.hasExpTail_mono le_rfl hρd0.le (le_max_left _ _) (by linarith) (hd p hp).1
  refine mix_hasExpTail fun b ↦ ?_
  cases b with
  | true =>
    refine CoinAlgorithm.map_hasExpTail _ (CoinAlgorithm.bind_hasExpTail (by linarith)
      (by norm_num) hρm0 hρm1 hd_tail fun t ↦ ?_)
    cases t
    · exact CoinAlgorithm.constBool_hasExpTail _ _
    · exact CoinAlgorithm.hasExpTail_mono le_rfl (by norm_num) (le_max_right _ _) (by norm_num)
        (oneFlipAffine_hasExpTail _ _ _)
  | false =>
    refine CoinAlgorithm.map_hasExpTail _ (CoinAlgorithm.bind_hasExpTail (by linarith)
      (by norm_num) hρm0 hρm1 hd_tail fun t ↦ ?_)
    cases t <;> exact CoinAlgorithm.constBool_hasExpTail _ _

/-- Exact unbiased complex expectation of `cauchyUnitFactory`:
`E[unit4Val Z] = cauchyScale δ R / (ζ - p)`. -/
theorem cauchyUnitFactory_expectation {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (ζ : ℂ)
    (hre : |ζ.re| ≤ R) (him : |ζ.im| ≤ R) (p : I)
    (hp : δ ^ 2 ≤ (ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) :
    ∑ z : Fin 4,
      (((cauchyUnitFactory hδ hR ζ hre him).outputProb
        (Cslib.Probability.PMF.coin p) z).toReal : ℂ) * unit4Val z =
      (cauchyScale δ R : ℂ) / (ζ - (p : ℂ)) := by
  obtain ⟨Kd, hKd, ρd, hρd0, hρd1, hd⟩ := cauchyInvDenom_spec hδ hR ζ hre him
  obtain ⟨hd_tail, hd_gen⟩ := hd p hp
  set ρm := max ρd (1 / 2)
  have hρm0 : 0 < ρm := lt_max_of_lt_left hρd0
  have hρm1 : ρm < 1 := max_lt hρd1 (by norm_num)
  have hsq_ρ0 : 0 < Real.sqrt ρm := Real.sqrt_pos.mpr hρm0
  have hsq_ρ1 : Real.sqrt ρm < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρm0.le hρm1
  have hM2 : 0 < cauchyM2 R := cauchyM2_pos hR
  have hd_tail' : (cauchyInvDenom hδ hR ζ hre).HasExpTail (Cslib.Probability.PMF.coin p) Kd ρm :=
    CoinAlgorithm.hasExpTail_mono le_rfl hρd0.le (le_max_left _ _) (by linarith) hd_tail
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let reCoin := (cauchyInvDenom hδ hR ζ hre).bind fun b ↦
    if b then cauchyURe hR ζ hre else CoinAlgorithm.constBool half
  let imCoin := (cauchyInvDenom hδ hR ζ hre).bind fun b ↦
    if b then cauchyUIm hR ζ him else CoinAlgorithm.constBool half
  have hre_none : Tendsto (fun n ↦ reCoin.run (Cslib.Probability.PMF.coin p) n none) atTop (𝓝 0) :=
    CoinAlgorithm.tendsto_run_none_of_hasExpTail hsq_ρ0.le hsq_ρ1
      (CoinAlgorithm.bind_hasExpTail (C₁ := Kd) (C₂ := 2) (by linarith) (by norm_num)
        hρm0 hρm1 hd_tail' fun t ↦ by
        cases t
        · exact CoinAlgorithm.constBool_hasExpTail _ _
        · exact CoinAlgorithm.hasExpTail_mono le_rfl (by norm_num) (le_max_right _ _)
            (by norm_num) (oneFlipAffine_hasExpTail _ _ _))
  have him_none : Tendsto (fun n ↦ imCoin.run (Cslib.Probability.PMF.coin p) n none) atTop (𝓝 0) :=
    CoinAlgorithm.tendsto_run_none_of_hasExpTail hsq_ρ0.le hsq_ρ1
      (CoinAlgorithm.bind_hasExpTail (C₁ := Kd) (C₂ := 2) (by linarith) (by norm_num)
        hρm0 hρm1 hd_tail' fun t ↦ by
        cases t <;> exact CoinAlgorithm.constBool_hasExpTail _ _)
  have huRe_gen : (cauchyURe hR ζ hre).Generates (Cslib.Probability.PMF.coin p) _ :=
    oneFlipAffine_generates _ _ p
  have huIm_gen : (cauchyUIm hR ζ him).Generates (Cslib.Probability.PMF.coin p) _ :=
    CoinAlgorithm.constBool_generates _ (Cslib.Probability.PMF.coin p)
  have hre_gen := halfMix_generates hre_none hd_gen huRe_gen
  have him_gen := halfMix_generates him_none hd_gen huIm_gen
  have hinv_mem := cauchyInvDenom_val_mem hδ hR hp
  have h2M2_pos : 0 < 2 * cauchyM2 R := by linarith
  have huRe_val_le : |((p : ℝ) * (1 / 2 + (ζ.re - 1) / (2 * cauchyM2 R)) +
      (1 - (p : ℝ)) * (1 / 2 + ζ.re / (2 * cauchyM2 R))) - 1 / 2| ≤ 1 / 2 := by
    have h1 : ((p : ℝ) * (1 / 2 + (ζ.re - 1) / (2 * cauchyM2 R)) +
        (1 - (p : ℝ)) * (1 / 2 + ζ.re / (2 * cauchyM2 R))) - 1 / 2 =
        (ζ.re - (p : ℝ)) / (2 * cauchyM2 R) := by field_simp [hM2.ne']; ring
    rw [h1, abs_div, abs_of_pos h2M2_pos, div_le_iff₀ h2M2_pos]
    have := abs_le.mp hre
    have : |ζ.re - (p : ℝ)| ≤ cauchyM2 R := by
      rw [abs_le]; dsimp [cauchyM2]; constructor <;> linarith [p.2.1, p.2.2]
    linarith
  have huIm_val_le : |(1 / 2 + (-ζ.im) / (2 * cauchyM2 R)) - 1 / 2| ≤ 1 / 2 := by
    rw [show (1 / 2 + (-ζ.im) / (2 * cauchyM2 R)) - 1 / 2 = (-ζ.im) / (2 * cauchyM2 R) by ring,
      abs_div, abs_neg, abs_of_pos h2M2_pos, div_le_iff₀ h2M2_pos]
    dsimp [cauchyM2]; linarith
  set qRe : I := ⟨1 / 2 +
    (cauchyEps1 δ R * cauchyM1 R / (2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2))) *
      (((p : ℝ) * (1 / 2 + (ζ.re - 1) / (2 * cauchyM2 R)) +
        (1 - (p : ℝ)) * (1 / 2 + ζ.re / (2 * cauchyM2 R))) - 1 / 2),
    by have := abs_le.mp huRe_val_le; nlinarith [hinv_mem.1, hinv_mem.2],
    by have := abs_le.mp huRe_val_le; nlinarith [hinv_mem.1, hinv_mem.2]⟩
  set qIm : I := ⟨1 / 2 +
    (cauchyEps1 δ R * cauchyM1 R / (2 * ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2))) *
      ((1 / 2 + (-ζ.im) / (2 * cauchyM2 R)) - 1 / 2),
    by have := abs_le.mp huIm_val_le; nlinarith [hinv_mem.1, hinv_mem.2],
    by have := abs_le.mp huIm_val_le; nlinarith [hinv_mem.1, hinv_mem.2]⟩
  have hmix_gen : (cauchyUnitFactory hδ hR ζ hre him).Generates (Cslib.Probability.PMF.coin p)
      ((Cslib.Probability.PMF.coin half).bind fun b ↦
        if b then (Cslib.Probability.PMF.coin qRe).map fun t ↦ if t then (0 : Fin 4) else 2
        else (Cslib.Probability.PMF.coin qIm).map fun t ↦ if t then (1 : Fin 4) else 3) :=
    mix_generates fun b ↦ by
      cases b with
      | true => simpa [reCoin] using CoinAlgorithm.map_generates _ hre_gen
      | false => simpa [imCoin] using CoinAlgorithm.map_generates _ him_gen
  have hprob : ∀ z : Fin 4,
      ((cauchyUnitFactory hδ hR ζ hre him).outputProb (Cslib.Probability.PMF.coin p) z).toReal =
        match z with
        | ⟨0, _⟩ => (1 / 2 : ℝ) * (qRe : ℝ)
        | ⟨1, _⟩ => (1 / 2 : ℝ) * (qIm : ℝ)
        | ⟨2, _⟩ => (1 / 2 : ℝ) * (1 - (qRe : ℝ))
        | ⟨3, _⟩ => (1 / 2 : ℝ) * (1 - (qIm : ℝ)) := by
    intro z
    rw [hmix_gen z, PMF.bind_apply, tsum_bool]
    fin_cases z <;>
      simp [PMF.map_apply, Cslib.Probability.PMF.coin_apply, half, ENNReal.toReal_ofReal,
        qRe.2.1, sub_nonneg.mpr qRe.2.2, qIm.2.1, sub_nonneg.mpr qIm.2.2] <;>
      norm_num
  rw [Fin.sum_univ_four]
  simp only [hprob, unit4Val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    pow_zero, pow_one, Complex.I_sq]
  have hI3 : Complex.I ^ (3 : ℕ) = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one]; ring
  rw [show ((3 : Fin 4) : ℕ) = 3 by rfl, hI3]
  have hden_ne : ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2) ≠ 0 := by nlinarith [sq_pos_of_pos hδ]
  have hqRe_eq : 1 / 2 * (qRe : ℝ) - 1 / 2 * (1 - (qRe : ℝ)) =
      cauchyScale δ R * ((ζ.re - (p : ℝ)) / ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2)) := by
    dsimp [qRe, cauchyScale]; field_simp [hM2.ne', hden_ne]; ring
  have hqIm_eq : 1 / 2 * (qIm : ℝ) - 1 / 2 * (1 - (qIm : ℝ)) =
      cauchyScale δ R * ((-ζ.im) / ((ζ.re - (p : ℝ)) ^ 2 + ζ.im ^ 2)) := by
    dsimp [qIm, cauchyScale]; field_simp [hM2.ne', hden_ne]; ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, mul_one, mul_neg, add_zero, sub_self,
      neg_zero]
    rw [show (1 / 2 : ℝ) * (qRe : ℝ) + -(1 / 2 * (1 - (qRe : ℝ))) =
        1 / 2 * (qRe : ℝ) - 1 / 2 * (1 - (qRe : ℝ)) by ring, hqRe_eq,
      div_eq_mul_inv (cauchyScale δ R : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, zero_add, mul_one, mul_neg, add_zero,
      neg_zero]
    rw [show (1 / 2 : ℝ) * (qIm : ℝ) + -(1 / 2 * (1 - (qIm : ℝ))) =
        1 / 2 * (qIm : ℝ) - 1 / 2 * (1 - (qIm : ℝ)) by ring, hqIm_eq,
      div_eq_mul_inv (cauchyScale δ R : ℂ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring

/-! ### Independent powers in `Fin 4` and geometric-mixture MGF tail -/

/-- Run `m` independent copies of a `Fin 4`-valued coin algorithm and add outputs modulo 4
(corresponding to multiplying fourth roots of unity `unit4Val`). -/
noncomputable def repeatUnit4 (A : CoinAlgorithm (Fin 4)) : ℕ → CoinAlgorithm (Fin 4)
  | 0 => CoinAlgorithm.ofPMF (PMF.pure 0)
  | m + 1 => (repeatUnit4 A m).bind fun z₁ ↦ A.map fun z₂ ↦ z₁ + z₂

theorem totalMgf_repeatUnit4_le (A : CoinAlgorithm (Fin 4)) (c : PMF Bool) (r : ℝ≥0∞) :
    ∀ m : ℕ, (repeatUnit4 A m).totalMgf c r ≤ (A.totalMgf c r) ^ m
  | 0 => by rw [repeatUnit4, pow_zero]; exact CoinAlgorithm.totalMgf_ofPMF_le _ _ _
  | m + 1 => by
    rw [repeatUnit4, pow_succ]
    refine le_trans (CoinAlgorithm.totalMgf_bind_le _ _ c r (A.totalMgf c r)
      (fun z₁ ↦ by rw [CoinAlgorithm.totalMgf_map_eq])) ?_
    exact mul_le_mul_left (totalMgf_repeatUnit4_le A c r m) _

theorem repeatUnit4_tendsto_none {A : CoinAlgorithm (Fin 4)} {c : PMF Bool}
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0)) :
    ∀ m : ℕ, Tendsto (fun n ↦ (repeatUnit4 A m).run c n none) atTop (𝓝 0)
  | 0 => by
    have : (fun n ↦ (repeatUnit4 A 0).run c n none) = fun _ ↦ 0 := by
      ext n; simp [repeatUnit4, CoinAlgorithm.run_ofPMF]
    rw [this]; exact tendsto_const_nhds
  | m + 1 => by
    have ih := repeatUnit4_tendsto_none hnone m
    have hle : ∀ n : ℕ, (repeatUnit4 A (m + 1)).run c n none ≤
        (repeatUnit4 A m).run c (n / 2) none + A.run c (n / 2) none := by
      intro n
      have h1 := (repeatUnit4 A (m + 1)).antitone_run_none c (show n / 2 + n / 2 ≤ n by omega)
      have h2 := CoinAlgorithm.run_bind_none_le (repeatUnit4 A m)
        (fun z₁ ↦ A.map fun z₂ ↦ z₁ + z₂) c (n / 2) (n / 2)
      refine le_trans (le_trans h1 h2) (add_le_add le_rfl ?_)
      have hmap : ∀ z₁ : Fin 4, (A.map fun z₂ ↦ z₁ + z₂).run c (n / 2) none =
          A.run c (n / 2) none := fun z₁ ↦ CoinAlgorithm.run_map_none _ A c (n / 2)
      simp_rw [hmap, ENNReal.tsum_mul_right]
      calc
        (∑' a : Fin 4, (repeatUnit4 A m).run c (n / 2) (some a)) * A.run c (n / 2) none
            ≤ 1 * A.run c (n / 2) none := mul_le_mul_left
              (le_trans le_add_self ((repeatUnit4 A m).run_none_add_tsum_some c (n / 2)).le) _
        _ = A.run c (n / 2) none := one_mul _
    have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hsum : Tendsto (fun n ↦ (repeatUnit4 A m).run c (n / 2) none + A.run c (n / 2) none)
        atTop (𝓝 0) := by
      simpa using (ih.comp hhalf).add (hnone.comp hhalf)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) hle

/-- Exact complex expectation of `repeatUnit4 A m`: raises `E[unit4Val Z]` to the `m`-th power. -/
theorem repeatUnit4_expectation {A : CoinAlgorithm (Fin 4)} {c : PMF Bool}
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0)) :
    ∀ m : ℕ,
      ∑ z : Fin 4, (((repeatUnit4 A m).outputProb c z).toReal : ℂ) * unit4Val z =
        (∑ z : Fin 4, ((A.outputProb c z).toReal : ℂ) * unit4Val z) ^ m
  | 0 => by
    have hgen : (repeatUnit4 A 0).Generates c (PMF.pure 0) :=
      CoinAlgorithm.ofPMF_generates (PMF.pure 0) c
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [hgen 0]; simp [PMF.pure_apply, unit4Val]
    · intro z _ hz; rw [hgen z]; simp [PMF.pure_apply, hz]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  | m + 1 => by
    have hA_sum : ∑' z : Fin 4, A.outputProb c z = 1 :=
      CoinAlgorithm.tsum_outputProb_eq_one_of_tendsto_none hnone
    have hm_sum : ∑' z : Fin 4, (repeatUnit4 A m).outputProb c z = 1 :=
      CoinAlgorithm.tsum_outputProb_eq_one_of_tendsto_none (repeatUnit4_tendsto_none hnone m)
    let qA : PMF (Fin 4) := ⟨fun z ↦ A.outputProb c z, by
      rw [← hA_sum]; exact CompleteLattice.summable.hasSum⟩
    let qm : PMF (Fin 4) := ⟨fun z ↦ (repeatUnit4 A m).outputProb c z, by
      rw [← hm_sum]; exact CompleteLattice.summable.hasSum⟩
    have hgen_m : (repeatUnit4 A m).Generates c qm := fun _ ↦ rfl
    have hgen_A : A.Generates c qA := fun _ ↦ rfl
    have hgen_succ := CoinAlgorithm.bind_generates (repeatUnit4_tendsto_none hnone (m + 1)) hgen_m
      (fun z₁ ↦ CoinAlgorithm.map_generates (fun z₂ ↦ z₁ + z₂) hgen_A)
    have hprob : ∀ z : Fin 4, ((repeatUnit4 A (m + 1)).outputProb c z).toReal =
        ∑ z₁ : Fin 4, ∑ z₂ : Fin 4,
          if z₁ + z₂ = z then (qm z₁).toReal * (qA z₂).toReal else 0 := by
      intro z
      dsimp only [repeatUnit4]
      rw [hgen_succ z, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine sum_congr rfl fun z₁ _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_mul,
        ENNReal.toReal_sum (fun b _ ↦ by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
        mul_sum]
      refine sum_congr rfl fun z₂ _ ↦ ?_
      by_cases h : z = z₁ + z₂
      · simp [h]
      · have h' : z₁ + z₂ ≠ z := fun he ↦ h he.symm
        simp [h, h']
    calc
      ∑ z : Fin 4, (((repeatUnit4 A (m + 1)).outputProb c z).toReal : ℂ) * unit4Val z
          = ∑ z : Fin 4, ∑ z₁ : Fin 4, ∑ z₂ : Fin 4,
              (if z₁ + z₂ = z then
                ((qm z₁).toReal : ℂ) * ((qA z₂).toReal : ℂ) * unit4Val z else 0) := by
            refine sum_congr rfl fun z _ ↦ ?_
            rw [hprob z, Complex.ofReal_sum, sum_mul]
            refine sum_congr rfl fun z₁ _ ↦ ?_
            rw [Complex.ofReal_sum, sum_mul]
            refine sum_congr rfl fun z₂ _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ z₁ : Fin 4, ∑ z₂ : Fin 4, ∑ z : Fin 4,
            (if z₁ + z₂ = z then
              ((qm z₁).toReal : ℂ) * ((qA z₂).toReal : ℂ) * unit4Val z else 0) := by
            rw [sum_comm]
            refine sum_congr rfl fun z₁ _ ↦ sum_comm
      _ = ∑ z₁ : Fin 4, ∑ z₂ : Fin 4,
            ((qm z₁).toReal : ℂ) * unit4Val z₁ * (((qA z₂).toReal : ℂ) * unit4Val z₂) := by
            refine sum_congr rfl fun z₁ _ ↦ sum_congr rfl fun z₂ _ ↦ ?_
            rw [sum_ite_eq Finset.univ (z₁ + z₂)]
            simp only [mem_univ, ↓reduceIte, unit4Val_add]
            ring
      _ = (∑ z₁ : Fin 4, ((qm z₁).toReal : ℂ) * unit4Val z₁) *
            (∑ z₂ : Fin 4, ((qA z₂).toReal : ℂ) * unit4Val z₂) := by
            rw [sum_mul]
            refine sum_congr rfl fun z₁ _ ↦ (mul_sum _ _ _).symm
      _ = (∑ z : Fin 4, ((A.outputProb c z).toReal : ℂ) * unit4Val z) ^ (m + 1) := by
            rw [pow_succ, ← repeatUnit4_expectation hnone m]; rfl

/-- Geometric distribution `P(K = k) = q * (1 - q) ^ k` on `ℕ`. -/
@[expose] noncomputable def geomPMF (q : I) (hq0 : 0 < (q : ℝ)) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ k), by
    have hsum : ∑' k : ℕ, ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ k) = 1 := by
      calc
        ∑' k : ℕ, ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ k)
            = ∑' k : ℕ, ENNReal.ofReal (q : ℝ) * (ENNReal.ofReal (1 - (q : ℝ))) ^ k := by
              refine tsum_congr fun k ↦ ?_
              rw [ENNReal.ofReal_mul q.2.1, ENNReal.ofReal_pow (sub_nonneg.mpr q.2.2)]
        _ = ENNReal.ofReal (q : ℝ) * (1 - ENNReal.ofReal (1 - (q : ℝ)))⁻¹ := by
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        _ = ENNReal.ofReal (q : ℝ) * (ENNReal.ofReal (q : ℝ))⁻¹ := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr q.2.2),
                show (1 : ℝ) - (1 - (q : ℝ)) = (q : ℝ) by ring]
        _ = 1 := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [← hsum]; exact CompleteLattice.summable.hasSum⟩

theorem geomPMF_apply (q : I) (hq0 : 0 < (q : ℝ)) (k : ℕ) :
    geomPMF q hq0 k = ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ k) := rfl

private theorem ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑ k ∈ range m, f k) + ∑' k : ℕ, f (k + m) = ∑' k : ℕ, f k := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_nat (f := fun k ↦ f (k + m)), ENNReal.add_iSup]
    refine iSup_le fun n ↦ ?_
    have hadd : (∑ k ∈ range m, f k) + ∑ k ∈ range n, f (k + m) = ∑ k ∈ range (m + n), f k := by
      rw [sum_range_add]
      congr 1; exact sum_congr rfl fun k _ ↦ by rw [add_comm]
    rw [hadd]
    exact sum_le_tsum _
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hle : ∑ k ∈ range N, f k ≤ ∑ k ∈ range (m + N), f k :=
      sum_le_sum_of_subset (range_mono (Nat.le_add_left N m))
    refine le_trans hle ?_
    rw [sum_range_add]
    refine add_le_add le_rfl ?_
    calc
      ∑ k ∈ range N, f (m + k) = ∑ k ∈ range N, f (k + m) :=
        sum_congr rfl fun k _ ↦ by rw [add_comm]
      _ ≤ ∑' k : ℕ, f (k + m) := sum_le_tsum _

/-- Uniform exponential trial-count tail for geometric mixtures of `(k + 1)`-fold independent runs
of `Fin 4`-valued coin algorithms followed by zero-flip randomized post-processing. -/
theorem mix_geom_hasExpTail {q : I} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {C₁ ρ₁ : ℝ} (hC₁ : 1 ≤ C₁) (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ C ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (A : CoinAlgorithm (Fin 4)) (F : ℕ → Fin 4 → PMF Bool) (c : PMF Bool),
        A.HasExpTail c C₁ ρ₁ →
          (CoinAlgorithm.mix (geomPMF q hq0) fun k ↦
            (repeatUnit4 A (k + 1)).bind fun z ↦ CoinAlgorithm.ofPMF (F k z)).HasExpTail c C ρ := by
  set r : ℝ := (1 + ρ₁⁻¹) / 2
  have hρ₁_inv : 1 < ρ₁⁻¹ := (one_lt_inv₀ hρ₁0).mpr hρ₁1
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
  have hrρ₁ : r * ρ₁ < 1 := by
    have : r * ρ₁ = (ρ₁ + 1) / 2 := by dsimp [r]; field_simp [hρ₁0.ne']
    rw [this]; linarith
  set M : ℝ := 1 + (r - 1) * C₁ / (1 - r * ρ₁)
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    have : 0 ≤ (r - 1) * C₁ / (1 - r * ρ₁) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  obtain ⟨L0, hL0⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr_gt) (M + 1)).exists
  set L : ℕ := L0 + 1
  have hL_pos : 0 < L := Nat.succ_pos L0
  have hML : M ≤ r ^ L :=
    le_trans (by linarith : M ≤ r ^ L0) (pow_le_pow_right₀ hr_gt.le (Nat.le_succ L0))
  set a : ℝ := max (1 - (q : ℝ)) r⁻¹
  have ha_pos : 0 < a := lt_max_of_lt_left (by linarith)
  have ha_lt : a < 1 := max_lt (by linarith) (inv_lt_one_of_one_lt₀ hr_gt)
  set d : ℕ := 2 * L
  have hd_pos : (0 : ℝ) < d := by positivity
  set ρ : ℝ := 1 - (1 - a) / d
  have hρ_lt : ρ < 1 := by
    dsimp [ρ]; have : 0 < (1 - a) / d := div_pos (sub_pos.mpr ha_lt) hd_pos; linarith
  have hρ_ge_a : a ≤ ρ := by
    dsimp [ρ]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ 2 * L by omega)
    have : (1 - a) / d ≤ 1 - a := div_le_self (sub_nonneg.mpr ha_lt.le) hd1
    linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ha_pos hρ_ge_a
  have ha_le_ρd : a ≤ ρ ^ d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ 2 * L by omega)
    have h1 : (1 - a) / d ≤ 1 :=
      le_trans (div_le_self (sub_nonneg.mpr ha_lt.le) hd1) (by linarith)
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((1 - a) / d)) d
    have hsimp : 1 + (d : ℝ) * -((1 - a) / d) = a := by field_simp [hd_pos.ne']; ring
    rw [hsimp] at hbern
    simpa [ρ, sub_eq_add_neg] using hbern
  set C : ℝ := 2 / ρ ^ d
  have hC_ge : 1 ≤ C := by
    dsimp [C]
    rw [one_le_div (pow_pos hρ_pos d)]
    exact le_trans (pow_le_one₀ hρ_pos.le hρ_lt.le) (by norm_num)
  refine ⟨C, hC_ge, ρ, hρ_pos, hρ_lt, fun A F c hA n ↦ ?_⟩
  have hA_none := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ₁0.le hρ₁1 hA
  have hA_mgf : A.totalMgf c (ENNReal.ofReal r) ≤ ENNReal.ofReal M :=
    CoinAlgorithm.totalMgf_le_of_hasExpTail (by linarith) hρ₁0.le hr_gt.le hrρ₁ hA
  set B : ℕ → CoinAlgorithm Bool := fun k ↦
    (repeatUnit4 A (k + 1)).bind fun z ↦ CoinAlgorithm.ofPMF (F k z)
  have hB_none : ∀ k : ℕ, Tendsto (fun j ↦ (B k).run c j none) atTop (𝓝 0) := by
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (repeatUnit4_tendsto_none hA_none (k + 1)) (fun _ ↦ bot_le) (fun j ↦ ?_)
    have h1 := CoinAlgorithm.run_bind_none_le (repeatUnit4 A (k + 1))
      (fun z ↦ CoinAlgorithm.ofPMF (F k z)) c j 0
    have h0 : ∀ z : Fin 4, (CoinAlgorithm.ofPMF (F k z)).run c 0 none = 0 := fun z ↦ by
      simp [CoinAlgorithm.run_ofPMF]
    simpa [B, h0] using h1
  set m : ℕ := n / d
  have hnd : n ≤ d * m + d := by
    have hdiv := Nat.div_add_mod n d
    have hmod : n % d < d := Nat.mod_lt n (by dsimp [d]; omega)
    dsimp only [m]; omega
  rw [CoinAlgorithm.run_mix, PMF.bind_apply,
    ← ennreal_sum_add_tsum_nat_add (fun k ↦ geomPMF q hq0 k * (B k).run c n none) m]
  have hhead : ∑ k ∈ range m, geomPMF q hq0 k * (B k).run c n none ≤
      ENNReal.ofReal ((r⁻¹) ^ m) := by
    have hr_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr_gt.le
    have hterm : ∀ k ∈ range m, (B k).run c n none ≤ ENNReal.ofReal ((r⁻¹) ^ m) := by
      intro k hk
      have hk1 : k + 1 ≤ m := Nat.succ_le_of_lt (mem_range.mp hk)
      have hmarkov := CoinAlgorithm.pow_mul_run_none_le_totalMgf hr_ge ENNReal.ofReal_ne_top
        (hB_none k) n
      have hmgf_k : (B k).totalMgf c (ENNReal.ofReal r) ≤ ENNReal.ofReal (M ^ m) := by
        calc
          (B k).totalMgf c (ENNReal.ofReal r)
              ≤ (repeatUnit4 A (k + 1)).totalMgf c (ENNReal.ofReal r) * 1 :=
                CoinAlgorithm.totalMgf_bind_le _ _ c (ENNReal.ofReal r) 1
                  (fun z ↦ CoinAlgorithm.totalMgf_ofPMF_le _ _ _)
          _ = (repeatUnit4 A (k + 1)).totalMgf c (ENNReal.ofReal r) := mul_one _
          _ ≤ (A.totalMgf c (ENNReal.ofReal r)) ^ (k + 1) :=
                totalMgf_repeatUnit4_le A c (ENNReal.ofReal r) (k + 1)
          _ ≤ (ENNReal.ofReal M) ^ (k + 1) := pow_le_pow_left' hA_mgf (k + 1)
          _ = ENNReal.ofReal (M ^ (k + 1)) := (ENNReal.ofReal_pow (by linarith) (k + 1)).symm
          _ ≤ ENNReal.ofReal (M ^ m) :=
                ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hM_ge hk1)
      have hprod := le_trans hmarkov hmgf_k
      have hrpow_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
      have hne0 : (ENNReal.ofReal r) ^ (n + 1) ≠ 0 := by
        rw [← ENNReal.ofReal_pow hr_pos.le]; exact (ENNReal.ofReal_pos.mpr hrpow_pos).ne'
      have hnetop : (ENNReal.ofReal r) ^ (n + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)] at hprod
      refine le_trans hprod ?_
      rw [← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_div_of_pos hrpow_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have hMm : M ^ m ≤ r ^ (L * m) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hML m
      have hLm_le : L * m + m ≤ n + 1 := by
        have h1 : d * m ≤ n := Nat.mul_div_le n d
        have h2 : m ≤ L * m := Nat.le_mul_of_pos_left m hL_pos
        have h3 : d * m = L * m + L * m := by dsimp [d]; ring
        omega
      calc
        M ^ m / r ^ (n + 1) ≤ r ^ (L * m) / r ^ (n + 1) :=
          div_le_div_of_nonneg_right hMm hrpow_pos.le
        _ ≤ (r⁻¹) ^ m := by
          rw [div_le_iff₀ hrpow_pos, inv_pow, mul_comm (r ^ m)⁻¹, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hr_pos m), ← pow_add]
          exact pow_le_pow_right₀ hr_gt.le hLm_le
    calc
      ∑ k ∈ range m, geomPMF q hq0 k * (B k).run c n none
          ≤ ∑ k ∈ range m, geomPMF q hq0 k * ENNReal.ofReal ((r⁻¹) ^ m) :=
            sum_le_sum fun k hk ↦ mul_le_mul_right (hterm k hk) _
      _ = (∑ k ∈ range m, geomPMF q hq0 k) * ENNReal.ofReal ((r⁻¹) ^ m) := (sum_mul _ _ _).symm
      _ ≤ 1 * ENNReal.ofReal ((r⁻¹) ^ m) := by
            gcongr
            exact le_trans (sum_le_tsum _) (geomPMF q hq0).tsum_coe.le
      _ = ENNReal.ofReal ((r⁻¹) ^ m) := one_mul _
  have htail : ∑' k : ℕ, geomPMF q hq0 (k + m) * (B (k + m)).run c n none ≤
      ENNReal.ofReal ((1 - (q : ℝ)) ^ m) := by
    calc
      ∑' k : ℕ, geomPMF q hq0 (k + m) * (B (k + m)).run c n none
          ≤ ∑' k : ℕ, geomPMF q hq0 (k + m) * 1 :=
            tsum_le_tsum fun k ↦ mul_le_mul_right (PMF.coe_le_one _ _) _
      _ = ∑' k : ℕ, ENNReal.ofReal ((1 - (q : ℝ)) ^ m) * geomPMF q hq0 k := by
            refine tsum_congr fun k ↦ ?_
            rw [mul_one, geomPMF_apply, geomPMF_apply,
              ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr q.2.2) m)]
            congr 1; rw [pow_add]; ring
      _ = ENNReal.ofReal ((1 - (q : ℝ)) ^ m) * ∑' k : ℕ, geomPMF q hq0 k := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((1 - (q : ℝ)) ^ m) := by rw [(geomPMF q hq0).tsum_coe, mul_one]
  calc
    (∑ k ∈ range m, geomPMF q hq0 k * (B k).run c n none) +
        ∑' k : ℕ, geomPMF q hq0 (k + m) * (B (k + m)).run c n none
        ≤ ENNReal.ofReal ((r⁻¹) ^ m) + ENNReal.ofReal ((1 - (q : ℝ)) ^ m) := add_le_add hhead htail
    _ = ENNReal.ofReal ((r⁻¹) ^ m + (1 - (q : ℝ)) ^ m) :=
          (ENNReal.ofReal_add (by positivity) (pow_nonneg (sub_nonneg.mpr q.2.2) m)).symm
    _ ≤ ENNReal.ofReal (C * ρ ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (r⁻¹) ^ m ≤ a ^ m :=
            pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) (le_max_right _ _) m
          have h2 : (1 - (q : ℝ)) ^ m ≤ a ^ m :=
            pow_le_pow_left₀ (sub_nonneg.mpr q.2.2) (le_max_left _ _) m
          have ha_m : a ^ m ≤ ρ ^ (d * m) := by
            rw [pow_mul]; exact pow_le_pow_left₀ ha_pos.le ha_le_ρd m
          have hρ_dm : ρ ^ (d * m) ≤ ρ ^ n / ρ ^ d := by
            have hpow := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hnd
            rw [pow_add] at hpow
            exact (le_div_iff₀ (pow_pos hρ_pos d)).mpr hpow
          calc
            (r⁻¹) ^ m + (1 - (q : ℝ)) ^ m ≤ 2 * a ^ m := by linarith
            _ ≤ 2 * (ρ ^ n / ρ ^ d) := mul_le_mul_of_nonneg_left (le_trans ha_m hρ_dm) (by norm_num)
            _ = C * ρ ^ n := by dsimp [C]; ring

end CauchyFactory

end Papers.arxiv_2211_04981
