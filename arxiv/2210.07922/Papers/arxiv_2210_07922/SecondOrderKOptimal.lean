module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haosheng Jiang, Jiali Chen, and Chongqi
   Zhang (listed in arXiv metadata as Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang), "Constructing
   K-optimal designs for different Scheffe models", arXiv:2210.07922v1 (template.tex),
   https://arxiv.org/abs/2210.07922. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated, adapted, and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2210_07922.FirstOrderKOptimal
public import Papers.arxiv_2210_07922.SecondOrderBlock

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# $K$-Optimal Designs for Second-Order Scheffé Mixture Models

Formalization of the remaining results of Section 3 (, , Table 1, and
) of Haosheng Jiang, Jiali Chen, and Chongqi Zhang, *Constructing $K$-optimal designs
for different Scheffé models* (`arXiv:2210.07922v1`, `template.tex`,
lines 369–508): exact optimal condition number, global minimization over symmetric
$\{q, 2\}$-lattice weights, pointwise Rayleigh-quotient certificate and uniqueness on the
$\{q, 2\}$-lattice (and on the full simplex for $q = 1, 2$), monotonicity and $1/2$-asymptotics of
total vertex and edge-midpoint weights (Table 1), and the three-component equilateral triangle
example.

## Main declarations

* `scheffe2Disc_opt`, `l2CondNumber_scheffe2InfoBlockMatrix_opt`,
  `l2CondNumber_scheffe2InfoBlockMatrix_opt_eq`.
* `l2CondNumber_scheffe2Opt_le_symmDesign`.
* `rayleigh_diff_scheffe2OptimalDesign`, `rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le`,
  `scheffe2LatticeSymmDesign`, `scheffe2LatticeOptimalDesign`,
  `isLocallyKOptimal_scheffe2LatticeOptimalDesign`, `isLocallyKOptimal_scheffe2Lattice_iff`,
  `isLocallyKOptimal_scheffe2OptimalDesign_one`, `isLocallyKOptimal_scheffe2OptimalDesign_two`,
  `isLocallyKOptimal_scheffe2_two_iff`.
* `scheffe2TotalVertexWeight`, `scheffe2TotalMidpointWeight`,
  `scheffe2TotalVertexWeight_strictAnti`, `scheffe2TotalMidpointWeight_strictMono`,
  `tendsto_scheffe2TotalVertexWeight`, `tendsto_scheffe2TotalMidpointWeight`,
  `Scheffe2Table1Row`, `scheffe2Table1_values`.
* `scheffe2OptimalDesign_three_weights`,
  `isLocallyKOptimal_scheffe2OptimalDesign_three_on_lattice`.

## Source correspondence

-  (`template.tex` lines 423–446): `scheffe2Disc_opt`,
  `l2CondNumber_scheffe2InfoBlockMatrix_opt`, `l2CondNumber_scheffe2InfoBlockMatrix_opt_eq`,
  `l2CondNumber_scheffe2Opt_le_symmDesign`.
- ,  (`template.tex` lines 371–451):
  `rayleigh_diff_scheffe2OptimalDesign`, `rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le`,
  `scheffe2LatticeOptimalDesign`, `isLocallyKOptimal_scheffe2LatticeOptimalDesign`,
  `isLocallyKOptimal_scheffe2Lattice_iff`, `isLocallyKOptimal_scheffe2OptimalDesign_one`,
  `isLocallyKOptimal_scheffe2OptimalDesign_two`, `isLocallyKOptimal_scheffe2_two_iff`.
- Table 1 (`template.tex` lines 453–485): `scheffe2TotalVertexWeight`,
  `scheffe2TotalMidpointWeight`, `scheffe2TotalVertexWeight_strictAnti`,
  `scheffe2TotalMidpointWeight_strictMono`, `tendsto_scheffe2TotalVertexWeight`,
  `tendsto_scheffe2TotalMidpointWeight`, `Scheffe2Table1Row`, `scheffe2Table1_values`.
-  (`template.tex` lines 487–507): `scheffe2OptimalDesign_three_weights`,
  `isLocallyKOptimal_scheffe2OptimalDesign_three_on_lattice`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix
open ProbabilityTheory

namespace Papers.arxiv_2210_07922

/-! ### 1. Exact Optimal Condition Number of `scheffe2InfoBlockMatrix` -/

section OptimalCondNumber

private lemma optR2_mul_den {q : ℕ} (hq : 2 ≤ q) :
    scheffe2OptR2 q * ((q : ℝ) * (16 * (q : ℝ) - 15)) = 16 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [scheffe2OptR2_def]; exact div_mul_cancel₀ _ (mul_ne_zero (by linarith) (by linarith))

private lemma opt_sub_eq {q : ℕ} (hq : 2 ≤ q) :
    8 - (q : ℝ) / 2 * scheffe2OptR2 q = 128 * ((q : ℝ) - 1) / (16 * (q : ℝ) - 15) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [eq_div_iff (by linarith)]; linear_combination -(1 / 2 : ℝ) * optR2_mul_den hq

private lemma opt_add_eq {q : ℕ} (hq : 2 ≤ q) :
    8 + (q : ℝ) / 2 * scheffe2OptR2 q = 16 * (8 * (q : ℝ) - 7) / (16 * (q : ℝ) - 15) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [eq_div_iff (by linarith)]; linear_combination (1 / 2 : ℝ) * optR2_mul_den hq

private lemma opt_sub_pos {q : ℕ} (hq : 2 ≤ q) : 0 < 8 - (q : ℝ) / 2 * scheffe2OptR2 q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [opt_sub_eq hq]; exact div_pos (by linarith) (by linarith)

private lemma opt_add_pos {q : ℕ} (hq : 2 ≤ q) : 0 < 8 + (q : ℝ) / 2 * scheffe2OptR2 q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [opt_add_eq hq]; exact div_pos (by linarith) (by linarith)

/-- Exact discriminant `scheffe2Disc q (scheffe2OptR2 q)` at the optimal edge-midpoint weight
for `q ≥ 2`. -/
theorem scheffe2Disc_opt {q : ℕ} (hq : 2 ≤ q) :
    scheffe2Disc q (scheffe2OptR2 q) =
      2048 * ((q : ℝ) - 1) * (8 * (q : ℝ) - 7) / (16 * (q : ℝ) - 15) ^ 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden1 : 16 * (q : ℝ) - 15 ≠ 0 := by linarith
  have hden : (16 * (q : ℝ) - 15) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hr2 := optR2_mul_den hq
  rw [scheffe2Disc_eq, show 8 - (q : ℝ) * scheffe2OptR2 q / 2 =
      8 - (q : ℝ) / 2 * scheffe2OptR2 q by ring, opt_sub_eq hq, div_pow, eq_div_iff hden,
    add_mul, div_mul_cancel₀ _ hden]
  calc
    (128 * ((q : ℝ) - 1)) ^ 2 +
        8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * scheffe2OptR2 q ^ 2 * (16 * (q : ℝ) - 15) ^ 2
      = (128 * ((q : ℝ) - 1)) ^ 2 +
          8 * ((q : ℝ) - 1) * (scheffe2OptR2 q * ((q : ℝ) * (16 * (q : ℝ) - 15))) ^ 2 := by ring
    _ = 2048 * ((q : ℝ) - 1) * (8 * (q : ℝ) - 7) := by rw [hr2]; ring

private lemma sqrt_scheffe2Disc_opt_sq {q : ℕ} (hq : 2 ≤ q) :
    Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) ^ 2 =
      (8 - (q : ℝ) / 2 * scheffe2OptR2 q) * (8 + (q : ℝ) / 2 * scheffe2OptR2 q) := by
  rw [Real.sq_sqrt (scheffe2Disc_pos hq _).le, scheffe2Disc_opt hq, opt_sub_eq hq, opt_add_eq hq,
    div_mul_div_comm, ← sq]
  ring

private lemma sqrt_scheffe2Disc_opt_sub_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) - (8 - (q : ℝ) / 2 * scheffe2OptR2 q) := by
  have ha := opt_sub_pos hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let _ : NeZero q := ⟨by omega⟩
  have hab : 8 - (q : ℝ) / 2 * scheffe2OptR2 q < 8 + (q : ℝ) / 2 * scheffe2OptR2 q := by
    have : 0 < (q : ℝ) * scheffe2OptR2 q := mul_pos (by linarith) (scheffe2OptR2_pos q)
    linarith
  have hlt : (8 - (q : ℝ) / 2 * scheffe2OptR2 q) ^ 2 <
      Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) ^ 2 := by
    rw [sqrt_scheffe2Disc_opt_sq hq]; nlinarith
  have hD := Real.sqrt_pos.mpr (scheffe2Disc_pos hq (scheffe2OptR2 q))
  nlinarith

/-- Optimal condition number of `scheffe2InfoBlockMatrix q (scheffe2OptR1 q) (scheffe2OptR2 q)`
in terms of `D = √(scheffe2Disc q (scheffe2OptR2 q))` and `a = 8 - (q / 2) * scheffe2OptR2 q`
(`q ≥ 2`). -/
theorem l2CondNumber_scheffe2InfoBlockMatrix_opt {q : ℕ} (hq : 2 ≤ q) :
    (scheffe2InfoBlockMatrix q (scheffe2OptR1 q) (scheffe2OptR2 q)).l2CondNumber =
      (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + (8 - (q : ℝ) / 2 * scheffe2OptR2 q)) /
        (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) - (8 - (q : ℝ) / 2 * scheffe2OptR2 q)) := by
  let _ : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set D := Real.sqrt (scheffe2Disc q (scheffe2OptR2 q))
  set a := 8 - (q : ℝ) / 2 * scheffe2OptR2 q
  set b := 8 + (q : ℝ) / 2 * scheffe2OptR2 q
  have hb : 0 < b := opt_add_pos hq
  have hsub : 0 < D - a := sqrt_scheffe2Disc_opt_sub_pos hq
  have hD2 : D ^ 2 = a * b := sqrt_scheffe2Disc_opt_sq hq
  have hbD : 0 < b - D := by
    have ha := opt_sub_pos hq
    have hD : 0 < D := Real.sqrt_pos.mpr (scheffe2Disc_pos hq _)
    nlinarith
  rw [l2CondNumber_scheffe2InfoBlockMatrix hq (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
      (scheffe2OptR1_R2_sum_eq_one q), scheffe2LambdaMax_def, scheffe2LambdaMin_def,
    show (D + (q : ℝ) / 2 * scheffe2OptR2 q + 8) / (16 * (q : ℝ)) = (D + b) / (16 * (q : ℝ)) by
      dsimp only [b]; ring,
    show (-D + (q : ℝ) / 2 * scheffe2OptR2 q + 8) / (16 * (q : ℝ)) = (b - D) / (16 * (q : ℝ)) by
      dsimp only [b]; ring,
    div_div_div_cancel_right₀ (by positivity : (16 * (q : ℝ)) ≠ 0),
    div_eq_div_iff hbD.ne' hsub.ne']
  calc
    (D + b) * (D - a) = (D + a) * (b - D) + 2 * (D ^ 2 - a * b) := by ring
    _ = (D + a) * (b - D) := by rw [hD2]; ring

/-- Closed-form radical expression `(√(8 q - 7) + √(8(q - 1))) / (√(8 q - 7) - √(8(q - 1)))`
for the optimal second-order Scheffé condition number (`q ≥ 2`). -/
theorem l2CondNumber_scheffe2InfoBlockMatrix_opt_eq {q : ℕ} (hq : 2 ≤ q) :
    (scheffe2InfoBlockMatrix q (scheffe2OptR1 q) (scheffe2OptR2 q)).l2CondNumber =
      (Real.sqrt (8 * (q : ℝ) - 7) + Real.sqrt (8 * ((q : ℝ) - 1))) /
        (Real.sqrt (8 * (q : ℝ) - 7) - Real.sqrt (8 * ((q : ℝ) - 1))) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < 16 * (q : ℝ) - 15 := by linarith
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have h8q7 : 0 < 8 * (q : ℝ) - 7 := by linarith
  set c : ℝ := 16 * Real.sqrt (8 * ((q : ℝ) - 1)) / (16 * (q : ℝ) - 15)
  have hc : 0 < c := by positivity
  have hD : Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) = c * Real.sqrt (8 * (q : ℝ) - 7) := by
    rw [scheffe2Disc_opt hq, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le,
      show 2048 * ((q : ℝ) - 1) * (8 * (q : ℝ) - 7) =
        16 ^ 2 * ((8 * ((q : ℝ) - 1)) * (8 * (q : ℝ) - 7)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16),
      Real.sqrt_mul (by positivity)]
    dsimp only [c]; ring
  have ha : 8 - (q : ℝ) / 2 * scheffe2OptR2 q = c * Real.sqrt (8 * ((q : ℝ) - 1)) := by
    dsimp only [c]
    rw [opt_sub_eq hq,
      show 128 * ((q : ℝ) - 1) = (16 * Real.sqrt (8 * ((q : ℝ) - 1))) *
        Real.sqrt (8 * ((q : ℝ) - 1)) by
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring]
    ring
  rw [l2CondNumber_scheffe2InfoBlockMatrix_opt hq, hD, ha, ← mul_add, ← mul_sub,
    mul_div_mul_left _ _ hc.ne']

end OptimalCondNumber

/-! ### 2. Global Minimization over Symmetric $\{q, 2\}$-Lattice Weights -/

section SymmetricWeightOptimization

private lemma add_sq_sub_scheffe2Disc (q : ℕ) (r₂ : ℝ) :
    (8 + (q : ℝ) / 2 * r₂) ^ 2 - scheffe2Disc q r₂ =
      8 * (q : ℝ) * r₂ * (2 - (q : ℝ) * ((q : ℝ) - 1) * r₂) := by
  rw [scheffe2Disc_def]; ring

private lemma symm_sos_identity {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    1 / (8 * (q : ℝ) - 7) -
        8 * (q : ℝ) * r₂ * (2 - (q : ℝ) * ((q : ℝ) - 1) * r₂) / (8 + (q : ℝ) / 2 * r₂) ^ 2 =
      (8 - (q : ℝ) * (16 * (q : ℝ) - 15) / 2 * r₂) ^ 2 /
        ((8 * (q : ℝ) - 7) * (8 + (q : ℝ) / 2 * r₂) ^ 2) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 8 * (q : ℝ) - 7 ≠ 0 := by linarith
  have h2 : (8 + (q : ℝ) / 2 * r₂) ^ 2 ≠ 0 := by positivity
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  ring

/-- Global minimization of `l2CondNumber` over all strictly positive symmetric `{q, 2}`-lattice
weights `(r₁, r₂)` (`q ≥ 2`): `scheffe2OptimalDesign q` uniquely attains the minimum condition
number among all `scheffe2SymmDesign q r₁ r₂` with `r₁ > 0`, `r₂ > 0`. -/
theorem l2CondNumber_scheffe2Opt_le_symmDesign {q : ℕ} [NeZero q] (hq : 2 ≤ q) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (scheffe2OptimalDesign q)).l2CondNumber ≤
      (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (scheffe2SymmDesign q r₁ r₂ hr₁.le hr₂.le hsum)).l2CondNumber ∧
    ((infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (scheffe2OptimalDesign q)).l2CondNumber =
      (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (scheffe2SymmDesign q r₁ r₂ hr₁.le hr₂.le hsum)).l2CondNumber ↔
      r₁ = scheffe2OptR1 q ∧ r₂ = scheffe2OptR2 q) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h8q7 : 0 < 8 * (q : ℝ) - 7 := by linarith
  have h16q15 : 0 < 16 * (q : ℝ) - 15 := by linarith
  rw [scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign, infoMatrix_scheffe2SymmDesign,
    l2CondNumber_scheffe2InfoBlockMatrix hq (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
      (scheffe2OptR1_R2_sum_eq_one q),
    l2CondNumber_scheffe2InfoBlockMatrix hq hr₁ hr₂ hsum]
  have hrem_pos : 0 < 2 - (q : ℝ) * ((q : ℝ) - 1) * r₂ := by
    rw [card_pairIdx_cast] at hsum; nlinarith
  have hcond_ratio (s₂ : ℝ) (hs₂ : 0 < s₂) (hrem : 0 < 2 - (q : ℝ) * ((q : ℝ) - 1) * s₂) :
      let B := 8 + (q : ℝ) / 2 * s₂
      let D := Real.sqrt (scheffe2Disc q s₂)
      0 < B ∧ 0 < D ∧ D < B ∧
        scheffe2LambdaMax q s₂ / scheffe2LambdaMin q s₂ = (1 + D / B) / (1 - D / B) := by
    intro B D
    have hB : 0 < B := by dsimp only [B]; positivity
    have hD : 0 < D := Real.sqrt_pos.mpr (scheffe2Disc_pos hq s₂)
    have hdiff : B ^ 2 - D ^ 2 = 8 * (q : ℝ) * s₂ * (2 - (q : ℝ) * ((q : ℝ) - 1) * s₂) := by
      dsimp only [B, D]; rw [Real.sq_sqrt (scheffe2Disc_pos hq s₂).le, add_sq_sub_scheffe2Disc]
    have hdiff_pos : 0 < B ^ 2 - D ^ 2 := by rw [hdiff]; positivity
    have hDB : D < B := by nlinarith
    have h1 : 1 + D / B = (D + (q : ℝ) / 2 * s₂ + 8) / B := by
      dsimp only [B]; rw [one_add_div hB.ne']; ring
    have h2 : 1 - D / B = (-D + (q : ℝ) / 2 * s₂ + 8) / B := by
      dsimp only [B]; rw [one_sub_div hB.ne']; ring
    refine ⟨hB, hD, hDB, ?_⟩
    rw [scheffe2LambdaMax_def, scheffe2LambdaMin_def,
      div_div_div_cancel_right₀ (by positivity : (16 * (q : ℝ)) ≠ 0), h1, h2,
      div_div_div_cancel_right₀ hB.ne']
  have hrem_opt : 0 < 2 - (q : ℝ) * ((q : ℝ) - 1) * scheffe2OptR2 q := by
    have hsum_opt := scheffe2OptR1_R2_sum_eq_one q
    rw [card_pairIdx_cast] at hsum_opt; have := scheffe2OptR1_pos q; nlinarith
  obtain ⟨hB, hD, hDB, hrat⟩ := hcond_ratio r₂ hr₂ hrem_pos
  obtain ⟨hB0, hD0, hDB0, hrat0⟩ := hcond_ratio (scheffe2OptR2 q) (scheffe2OptR2_pos q) hrem_opt
  set B := 8 + (q : ℝ) / 2 * r₂; set D := Real.sqrt (scheffe2Disc q r₂)
  set B₀ := 8 + (q : ℝ) / 2 * scheffe2OptR2 q
  set D₀ := Real.sqrt (scheffe2Disc q (scheffe2OptR2 q))
  set t := D / B; set t₀ := D₀ / B₀
  have ht_nn : 0 ≤ t := by positivity
  have ht0_nn : 0 ≤ t₀ := by positivity
  have ht_lt : t < 1 := (div_lt_one hB).mpr hDB
  have ht0_lt : t₀ < 1 := (div_lt_one hB0).mpr hDB0
  have h1t_form (s₂ Bs Ds : ℝ) (hBs : 0 < Bs) (hDs : Ds ^ 2 = scheffe2Disc q s₂)
      (hBs_def : Bs = 8 + (q : ℝ) / 2 * s₂) :
      1 - (Ds / Bs) ^ 2 = 8 * (q : ℝ) * s₂ * (2 - (q : ℝ) * ((q : ℝ) - 1) * s₂) / Bs ^ 2 := by
    rw [div_pow, one_sub_div (sq_pos_of_pos hBs).ne', hDs, hBs_def, add_sq_sub_scheffe2Disc]
  have h1t : 1 - t ^ 2 = 8 * (q : ℝ) * r₂ * (2 - (q : ℝ) * ((q : ℝ) - 1) * r₂) / B ^ 2 :=
    h1t_form r₂ B D hB (Real.sq_sqrt (scheffe2Disc_pos hq r₂).le) rfl
  have h1t0 : 1 - t₀ ^ 2 = 1 / (8 * (q : ℝ) - 7) := by
    have h1t0' := h1t_form (scheffe2OptR2 q) B₀ D₀ hB0
      (Real.sq_sqrt (scheffe2Disc_pos hq _).le) rfl
    dsimp only [B₀] at h1t0'
    have hsos0 := symm_sos_identity hq (scheffe2OptR2_pos q).le
    have hzero : 8 - (q : ℝ) * (16 * (q : ℝ) - 15) / 2 * scheffe2OptR2 q = 0 := by
      linear_combination -(1 / 2 : ℝ) * optR2_mul_den hq
    have hrhs0 : (8 - (q : ℝ) * (16 * (q : ℝ) - 15) / 2 * scheffe2OptR2 q) ^ 2 /
        ((8 * (q : ℝ) - 7) * (8 + (q : ℝ) / 2 * scheffe2OptR2 q) ^ 2) = 0 := by rw [hzero]; ring
    linarith
  have hsos : t ^ 2 - t₀ ^ 2 =
      (8 - (q : ℝ) * (16 * (q : ℝ) - 15) / 2 * r₂) ^ 2 / ((8 * (q : ℝ) - 7) * B ^ 2) := by
    have h := symm_sos_identity hq hr₂.le; dsimp only [B] at h ⊢; linarith
  have ht_le : t₀ ≤ t := by
    have : 0 ≤ t ^ 2 - t₀ ^ 2 := by rw [hsos]; positivity
    nlinarith
  have hdiff_cond : (1 + t) / (1 - t) - (1 + t₀) / (1 - t₀) =
      2 * (t - t₀) / ((1 - t) * (1 - t₀)) := by
    rw [div_sub_div _ _ (sub_pos.mpr ht_lt).ne' (sub_pos.mpr ht0_lt).ne']; congr 1; ring
  have hden_pos : 0 < (1 - t) * (1 - t₀) := mul_pos (sub_pos.mpr ht_lt) (sub_pos.mpr ht0_lt)
  rw [hrat0, hrat]
  refine ⟨by
    have : 0 ≤ 2 * (t - t₀) / ((1 - t) * (1 - t₀)) := div_nonneg (by linarith) hden_pos.le
    linarith, ⟨fun heq ↦ ?_, fun ⟨hr1_eq, hr2_eq⟩ ↦ by subst hr1_eq hr2_eq; rfl⟩⟩
  have htt0 : t = t₀ := by
    have hnum0 : 2 * (t - t₀) / ((1 - t) * (1 - t₀)) = 0 := by linarith
    have := (div_eq_zero_iff.mp hnum0).resolve_right hden_pos.ne'; linarith
  have hr2_num0 : 8 - (q : ℝ) * (16 * (q : ℝ) - 15) / 2 * r₂ = 0 := by
    have hsq0 : (8 - (q : ℝ) * (16 * (q : ℝ) - 15) / 2 * r₂) ^ 2 /
        ((8 * (q : ℝ) - 7) * B ^ 2) = 0 := by rw [← hsos, htt0, sub_self]
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq0).resolve_right
      (mul_pos h8q7 (sq_pos_of_pos hB)).ne')
  have hr2_eq : r₂ = scheffe2OptR2 q := by
    rw [scheffe2OptR2_def, eq_div_iff (mul_pos hq0 h16q15).ne']; linarith
  refine ⟨?_, hr2_eq⟩
  have hsum_opt := scheffe2OptR1_R2_sum_eq_one q
  rw [hr2_eq] at hsum; exact mul_left_cancel₀ hq0.ne' (by linarith)

end SymmetricWeightOptimization

/-! ### 3. Pointwise Rayleigh Certificate, $\{q, 2\}$-Lattice $K$-Optimality, and Uniqueness -/

section RayleighAndLatticeOptimality

/-- Pointwise Rayleigh difference identity at `scheffe2OptimalDesign q` (`q ≥ 2`): for every
`x : ↥(stdSimplexSet q)`, `⟪u_max, f₂(x)⟫² - (L / μ) ⟪u_min, f₂(x)⟫²` factors through
`scheffe2CrossSum q x.1 * (1 - 4 * scheffe2CrossSum q x.1)`. -/
theorem rayleigh_diff_scheffe2OptimalDesign {q : ℕ} (hq : 2 ≤ q) (x : ↥(stdSimplexSet q)) :
    let a := 8 - (q : ℝ) / 2 * scheffe2OptR2 q
    let b := 8 + (q : ℝ) / 2 * scheffe2OptR2 q
    let D := Real.sqrt (scheffe2Disc q (scheffe2OptR2 q))
    let L := scheffe2LambdaMax q (scheffe2OptR2 q)
    let μ := scheffe2LambdaMin q (scheffe2OptR2 q)
    ⟪scheffe2UMax q (scheffe2OptR2 q), WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 -
        (L / μ) * ⟪scheffe2UMin q (scheffe2OptR2 q), WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 =
      (8 * (b - a) / ((q : ℝ) * (D - a))) *
        scheffe2CrossSum q x.1 * (1 - 4 * scheffe2CrossSum q x.1) := by
  intro a b D L μ
  let _ : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr2 : 0 < scheffe2OptR2 q := scheffe2OptR2_pos q
  have hD : 0 < D := Real.sqrt_pos.mpr (scheffe2Disc_pos hq _)
  have ha : 0 < a := opt_sub_pos hq
  have hb : 0 < b := opt_add_pos hq
  have hsub : 0 < D - a := sqrt_scheffe2Disc_opt_sub_pos hq
  have hadd : 0 < D + a := by positivity
  have hD2 : D ^ 2 = a * b := sqrt_scheffe2Disc_opt_sq hq
  have hba : b - a = (q : ℝ) * scheffe2OptR2 q := by dsimp only [a, b]; ring
  have hLμ : L / μ = (D + a) / (D - a) := by
    rw [← l2CondNumber_scheffe2InfoBlockMatrix hq (scheffe2OptR1_pos q) hr2
      (scheffe2OptR1_R2_sum_eq_one q)]
    exact l2CondNumber_scheffe2InfoBlockMatrix_opt hq
  rw [inner_scheffe2UMax_sq hq hr2 x, inner_scheffe2UMin_sq hq hr2 x, hLμ]
  set s := scheffe2CrossSum q x.1
  have hnum1 : Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 -
      (q : ℝ) / 2 * scheffe2OptR2 q + 4 * (q : ℝ) * scheffe2OptR2 q * s =
      D + a + 4 * (b - a) * s := by
    rw [show 4 * (q : ℝ) * scheffe2OptR2 q * s = 4 * ((q : ℝ) * scheffe2OptR2 q) * s by ring,
      ← hba]; dsimp only [D, a]; ring
  have hnum2 : -Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 -
      (q : ℝ) / 2 * scheffe2OptR2 q + 4 * (q : ℝ) * scheffe2OptR2 q * s =
      -D + a + 4 * (b - a) * s := by
    rw [show 4 * (q : ℝ) * scheffe2OptR2 q * s = 4 * ((q : ℝ) * scheffe2OptR2 q) * s by ring,
      ← hba]; dsimp only [D, a]; ring
  have hden1 : Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 -
      (q : ℝ) / 2 * scheffe2OptR2 q = D + a := by dsimp only [D, a]; ring
  have hden2 : Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) -
      (8 - (q : ℝ) / 2 * scheffe2OptR2 q) = D - a := by dsimp only [D, a]
  rw [hnum1, hnum2, hden1, hden2]
  have hd1 : 2 * (q : ℝ) * D * (D + a) ≠ 0 := by positivity
  have hd2 : (D - a) * (2 * (q : ℝ) * D * (D - a)) ≠ 0 := by positivity
  have hd3 : (q : ℝ) * (D - a) ≠ 0 := by positivity
  rw [div_mul_div_comm, div_sub_div _ _ hd1 hd2, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  have h1 : a * (b - a) = (D + a) * (D - a) := by linear_combination -hD2
  calc
    ((D + a + 4 * (b - a) * s) ^ 2 * ((D - a) * (2 * (q : ℝ) * D * (D - a))) -
        2 * (q : ℝ) * D * (D + a) * ((D + a) * (-D + a + 4 * (b - a) * s) ^ 2)) *
        ((q : ℝ) * (D - a))
      = 32 * (q : ℝ) ^ 2 * D ^ 2 * (D - a) * (b - a) * s *
          ((D ^ 2 - a * b) + a * (b - a) * (1 - 4 * s)) := by ring
    _ = 32 * (q : ℝ) ^ 2 * D ^ 2 * (D - a) * (b - a) * s *
          ((D + a) * (D - a) * (1 - 4 * s)) := by rw [hD2, sub_self, zero_add, h1]
    _ = 8 * (b - a) * s * (1 - 4 * s) *
          (2 * (q : ℝ) * D * (D + a) * ((D - a) * (2 * (q : ℝ) * D * (D - a)))) := by ring

/-- Pointwise Rayleigh inequality for any simplex point `x` with `scheffe2CrossSum q x.1 ≤ 1 / 4`
(`q ≥ 2`), with equality iff `scheffe2CrossSum q x.1 = 0 ∨ scheffe2CrossSum q x.1 = 1 / 4`. -/
theorem rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le {q : ℕ} (hq : 2 ≤ q)
    {x : ↥(stdSimplexSet q)} (hx : scheffe2CrossSum q x.1 ≤ 1 / 4) :
    (scheffe2LambdaMax q (scheffe2OptR2 q) / scheffe2LambdaMin q (scheffe2OptR2 q)) *
        ⟪scheffe2UMin q (scheffe2OptR2 q), WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 ≤
      ⟪scheffe2UMax q (scheffe2OptR2 q), WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 ∧
    ((scheffe2LambdaMax q (scheffe2OptR2 q) / scheffe2LambdaMin q (scheffe2OptR2 q)) *
        ⟪scheffe2UMin q (scheffe2OptR2 q), WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 =
      ⟪scheffe2UMax q (scheffe2OptR2 q), WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 ↔
      scheffe2CrossSum q x.1 = 0 ∨ scheffe2CrossSum q x.1 = 1 / 4) := by
  let _ : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hba : 0 < (8 + (q : ℝ) / 2 * scheffe2OptR2 q) - (8 - (q : ℝ) / 2 * scheffe2OptR2 q) := by
    have : 0 < (q : ℝ) * scheffe2OptR2 q := mul_pos hq0 (scheffe2OptR2_pos q)
    linarith
  have hsub : 0 < Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) -
      (8 - (q : ℝ) / 2 * scheffe2OptR2 q) := sqrt_scheffe2Disc_opt_sub_pos hq
  set c := 8 * ((8 + (q : ℝ) / 2 * scheffe2OptR2 q) - (8 - (q : ℝ) / 2 * scheffe2OptR2 q)) /
    ((q : ℝ) * (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) - (8 - (q : ℝ) / 2 * scheffe2OptR2 q)))
  have hc : 0 < c := by dsimp only [c]; positivity
  set s := scheffe2CrossSum q x.1
  have hs0 : 0 ≤ s := scheffe2CrossSum_nonneg (stdSimplexSet_coe_nonneg x)
  have hs1 : 0 ≤ 1 - 4 * s := by linarith
  have hdiff := rayleigh_diff_scheffe2OptimalDesign hq x
  dsimp only at hdiff
  refine ⟨?_, ⟨fun heq ↦ ?_, fun h01 ↦ ?_⟩⟩
  · have : 0 ≤ c * s * (1 - 4 * s) := by positivity
    dsimp only [c, s] at this; linarith
  · have hprod0 : c * s * (1 - 4 * s) = 0 := by dsimp only [c, s]; linarith
    rcases mul_eq_zero.mp hprod0 with hcs | h14
    · exact Or.inl ((mul_eq_zero.mp hcs).resolve_left hc.ne')
    · exact Or.inr (by linarith)
  · dsimp only [s] at h01
    rcases h01 with hs_eq | hs_eq <;> rw [hs_eq] at hdiff <;> linarith

/-- Symmetric discrete design on the `{q, 2}`-lattice `↥(scheffe2Lattice q)` assigning weight `r₁`
to each pure-component vertex and weight `r₂` to each edge midpoint. -/
@[expose] noncomputable def scheffe2LatticeSymmDesign (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    DiscreteDesign ↥(scheffe2Lattice q) :=
  DiscreteDesign.finsetComb Finset.univ (Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂))
    (fun idx ↦ DiscreteDesign.dirac (scheffe2LatticeEquiv q idx))
    (fun idx _ ↦ by rcases idx with i | p <;> simp [hr₁, hr₂])
    (by rw [Fintype.sum_sum_type]; simpa [Finset.sum_const, nsmul_eq_mul] using hsum)

theorem scheffe2LatticeSymmDesign_def (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    scheffe2LatticeSymmDesign q r₁ r₂ hr₁ hr₂ hsum =
      DiscreteDesign.finsetComb Finset.univ (Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂))
        (fun idx ↦ DiscreteDesign.dirac (scheffe2LatticeEquiv q idx))
        (fun idx _ ↦ by rcases idx with i | p <;> simp [hr₁, hr₂])
        (by rw [Fintype.sum_sum_type]; simpa [Finset.sum_const, nsmul_eq_mul] using hsum) := rfl

@[simp, grind =] theorem scheffe2LatticeSymmDesign_apply (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1)
    (x : ↥(scheffe2Lattice q)) :
    scheffe2LatticeSymmDesign q r₁ r₂ hr₁ hr₂ hsum x =
      Sum.elim (fun _ : Fin q ↦ r₁) (fun _ : PairIdx q ↦ r₂) ((scheffe2LatticeEquiv q).symm x) := by
  rw [scheffe2LatticeSymmDesign_def, DiscreteDesign.finsetComb_apply,
    Finset.sum_eq_single ((scheffe2LatticeEquiv q).symm x)]
  · simp
  · intro idx _ hne
    rw [DiscreteDesign.dirac_apply_ne
      (fun h ↦ hne ((scheffe2LatticeEquiv q).symm_apply_eq.mpr h.symm).symm), mul_zero]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

/-- Pushing `scheffe2LatticeSymmDesign` forward along `Subtype.val` recovers
`scheffe2SymmDesign`. -/
theorem scheffe2LatticeSymmDesign_map_val (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    (scheffe2LatticeSymmDesign q r₁ r₂ hr₁ hr₂ hsum).map Subtype.val =
      scheffe2SymmDesign q r₁ r₂ hr₁ hr₂ hsum := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [DiscreteDesign.map_apply, scheffe2SymmDesign_apply,
    Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ by
      have hz0 : scheffe2LatticeSymmDesign q r₁ r₂ hr₁ hr₂ hsum z = 0 := by
        simpa [DiscreteDesign.mem_support_iff] using hz
      split_ifs <;> simp [hz0]]
  by_cases hx : x ∈ scheffe2Lattice q
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp only [↓reduceIte, scheffe2LatticeSymmDesign_apply]
      rcases hx with ⟨i, rfl⟩ | ⟨p, rfl⟩
      · have heq : (⟨simplexVertex q i, Or.inl ⟨i, rfl⟩⟩ : ↥(scheffe2Lattice q)) =
            scheffe2LatticeEquiv q (Sum.inl i) := rfl
        simp [heq]
      · have heq : (⟨simplexMidpoint q p, Or.inr ⟨p, rfl⟩⟩ : ↥(scheffe2Lattice q)) =
            scheffe2LatticeEquiv q (Sum.inr p) := rfl
        have hne : ∀ i : Fin q, ¬ simplexVertex q i = simplexMidpoint q p :=
          fun i hi ↦ simplexVertex_ne_simplexMidpoint q i p hi
        simp [heq, hne]
    · intro z _ hne; have : z.1 ≠ x := fun h ↦ hne (Subtype.ext h); simp [this]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · simp only [show x ∉ Set.range (simplexVertex q) from fun h ↦ hx (Or.inl h),
      show x ∉ Set.range (simplexMidpoint q) from fun h ↦ hx (Or.inr h), ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by
      have : z.1 ≠ x := fun h ↦ hx (h ▸ z.2); simp [this]

/-- Exact Fisher information matrix of `scheffe2LatticeSymmDesign`. -/
theorem infoMatrix_scheffe2LatticeSymmDesign (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    infoMatrix (fun x : ↥(scheffe2Lattice q) ↦ scheffe2Map q x.1.1)
        (scheffe2LatticeSymmDesign q r₁ r₂ hr₁ hr₂ hsum) =
      scheffe2InfoBlockMatrix q r₁ r₂ := by
  have hcomp : (fun x : ↥(scheffe2Lattice q) ↦ scheffe2Map q x.1.1) =
      (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1) ∘ Subtype.val := rfl
  rw [hcomp, ← infoMatrix_map, scheffe2LatticeSymmDesign_map_val, infoMatrix_scheffe2SymmDesign]

/-- Canonical $K$-optimal design on the `{q, 2}`-lattice `↥(scheffe2Lattice q)` (`q ≥ 1`). -/
@[expose] noncomputable def scheffe2LatticeOptimalDesign (q : ℕ) [NeZero q] :
    DiscreteDesign ↥(scheffe2Lattice q) :=
  scheffe2LatticeSymmDesign q (scheffe2OptR1 q) (scheffe2OptR2 q)
    (scheffe2OptR1_pos q).le (scheffe2OptR2_pos q).le (scheffe2OptR1_R2_sum_eq_one q)

theorem scheffe2LatticeOptimalDesign_def (q : ℕ) [NeZero q] :
    scheffe2LatticeOptimalDesign q =
      scheffe2LatticeSymmDesign q (scheffe2OptR1 q) (scheffe2OptR2 q)
        (scheffe2OptR1_pos q).le (scheffe2OptR2_pos q).le (scheffe2OptR1_R2_sum_eq_one q) := rfl
@[simp, grind =] theorem scheffe2LatticeOptimalDesign_apply (q : ℕ) [NeZero q]
    (x : ↥(scheffe2Lattice q)) :
    scheffe2LatticeOptimalDesign q x =
      Sum.elim (fun _ : Fin q ↦ scheffe2OptR1 q) (fun _ : PairIdx q ↦ scheffe2OptR2 q)
        ((scheffe2LatticeEquiv q).symm x) := scheffe2LatticeSymmDesign_apply q _ _ _ _ _ x
theorem scheffe2LatticeOptimalDesign_map_val (q : ℕ) [NeZero q] :
    (scheffe2LatticeOptimalDesign q).map Subtype.val = scheffe2OptimalDesign q :=
  scheffe2LatticeSymmDesign_map_val q _ _ _ _ _
theorem infoMatrix_scheffe2LatticeOptimalDesign (q : ℕ) [NeZero q] :
    infoMatrix (fun x : ↥(scheffe2Lattice q) ↦ scheffe2Map q x.1.1)
        (scheffe2LatticeOptimalDesign q) =
      scheffe2InfoBlockMatrix q (scheffe2OptR1 q) (scheffe2OptR2 q) :=
  infoMatrix_scheffe2LatticeSymmDesign q _ _ _ _ _

private lemma scheffe2CrossSum_le_quarter_of_mem_scheffe2Lattice {q : ℕ}
    {x : ↥(stdSimplexSet q)} (hx : x ∈ scheffe2Lattice q) : scheffe2CrossSum q x.1 ≤ 1 / 4 := by
  rcases hx with ⟨i, rfl⟩ | ⟨p, rfl⟩
  · rw [scheffe2CrossSum_simplexVertex]; norm_num
  · rw [scheffe2CrossSum_simplexMidpoint]

/-- **Second-order Scheffé $K$-optimality on the `{q, 2}`-lattice**: for every `q ≥ 1`,
`scheffe2LatticeOptimalDesign q` is locally $K$-optimal on `↥(scheffe2Lattice q)`. -/
theorem isLocallyKOptimal_scheffe2LatticeOptimalDesign (q : ℕ) [NeZero q] :
    IsLocallyKOptimal (fun x : ↥(scheffe2Lattice q) ↦ scheffe2Map q x.1.1)
      (scheffe2LatticeOptimalDesign q) := by
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos q)) with rfl | hq2
  · refine (isLocallyKOptimal_iff _ _).mpr ⟨?_, fun ξ hξ ↦ ?_⟩
    · rw [infoMatrix_scheffe2LatticeOptimalDesign,
        show scheffe2OptR1 1 = 1 by rw [scheffe2OptR1_def]; norm_num, scheffe2InfoBlockMatrix_one]
      exact Matrix.PosDef.one
    · rw [infoMatrix_scheffe2LatticeOptimalDesign,
        show scheffe2OptR1 1 = 1 by rw [scheffe2OptR1_def]; norm_num,
        l2CondNumber_scheffe2InfoBlockMatrix_one]
      exact Matrix.one_le_l2CondNumber hξ.isUnit
  · have hq : 2 ≤ q := hq2
    refine isLocallyKOptimal_of_rayleigh
      (μ := scheffe2LambdaMin q (scheffe2OptR2 q)) (L := scheffe2LambdaMax q (scheffe2OptR2 q))
      (u_max := scheffe2UMax q (scheffe2OptR2 q)) (u_min := scheffe2UMin q (scheffe2OptR2 q))
      ?_ ?_ (scheffe2UMax_norm hq (scheffe2OptR2_pos q))
      (scheffe2UMin_norm hq (scheffe2OptR2_pos q)) fun x ↦
        (rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le hq
          (scheffe2CrossSum_le_quarter_of_mem_scheffe2Lattice x.2)).1
    · rw [infoMatrix_scheffe2LatticeOptimalDesign]
      exact scheffe2InfoBlockMatrix_posDef hq (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
        (scheffe2OptR1_R2_sum_eq_one q)
    · rw [infoMatrix_scheffe2LatticeOptimalDesign]
      exact l2CondNumber_scheffe2InfoBlockMatrix hq (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
        (scheffe2OptR1_R2_sum_eq_one q)

private def pairPerm {q : ℕ} (σ : Equiv.Perm (Fin q)) (p : PairIdx q) : PairIdx q :=
  if h : σ p.1.1 < σ p.1.2 then ⟨(σ p.1.1, σ p.1.2), h⟩
  else ⟨(σ p.1.2, σ p.1.1), lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne p.2.ne')⟩

private lemma pairPerm_mem_iff {q : ℕ} (σ : Equiv.Perm (Fin q)) (p : PairIdx q) (k : Fin q) :
    (k = (pairPerm σ p).1.1 ∨ k = (pairPerm σ p).1.2) ↔ (k = σ p.1.1 ∨ k = σ p.1.2) := by
  dsimp only [pairPerm]; split_ifs <;> simp [or_comm]

private lemma pairPerm_inv_self {q : ℕ} (σ : Equiv.Perm (Fin q)) (p : PairIdx q) :
    pairPerm σ⁻¹ (pairPerm σ p) = p := by
  have h1 : (pairPerm σ⁻¹ (pairPerm σ p)).1.1 = p.1.1 ∨
      (pairPerm σ⁻¹ (pairPerm σ p)).1.1 = p.1.2 := by
    rcases (pairPerm_mem_iff σ⁻¹ (pairPerm σ p) (pairPerm σ⁻¹ (pairPerm σ p)).1.1).mp
      (Or.inl rfl) with h | h <;> rw [h]
    · rcases (pairPerm_mem_iff σ p (pairPerm σ p).1.1).mp (Or.inl rfl) with h' | h' <;> simp [h']
    · rcases (pairPerm_mem_iff σ p (pairPerm σ p).1.2).mp (Or.inr rfl) with h' | h' <;> simp [h']
  have h2 : (pairPerm σ⁻¹ (pairPerm σ p)).1.2 = p.1.1 ∨
      (pairPerm σ⁻¹ (pairPerm σ p)).1.2 = p.1.2 := by
    rcases (pairPerm_mem_iff σ⁻¹ (pairPerm σ p) (pairPerm σ⁻¹ (pairPerm σ p)).1.2).mp
      (Or.inr rfl) with h | h <;> rw [h]
    · rcases (pairPerm_mem_iff σ p (pairPerm σ p).1.1).mp (Or.inl rfl) with h' | h' <;> simp [h']
    · rcases (pairPerm_mem_iff σ p (pairPerm σ p).1.2).mp (Or.inr rfl) with h' | h' <;> simp [h']
  have hlt1 := (pairPerm σ⁻¹ (pairPerm σ p)).2; have hlt2 := p.2
  exact Subtype.ext (Prod.ext
    (h1.elim id fun _ ↦ h2.elim (fun _ ↦ by omega) (fun _ ↦ by omega))
    (h2.elim (fun _ ↦ h1.elim (fun _ ↦ by omega) (fun _ ↦ by omega)) id))

private def scheffe2Perm {q : ℕ} (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Scheffe2Idx q) where
  toFun := Sum.map ⇑σ (pairPerm σ)
  invFun := Sum.map ⇑σ⁻¹ (pairPerm σ⁻¹)
  left_inv idx := by rcases idx with i | p <;> simp [pairPerm_inv_self]
  right_inv idx := by rcases idx with i | p <;> [simp; simpa using pairPerm_inv_self σ⁻¹ p]

private lemma scheffe2Map_permSimplex {q : ℕ} (σ : Equiv.Perm (Fin q)) (x : ↥(stdSimplexSet q)) :
    scheffe2Map q (permSimplex σ x).1 =
      Equiv.Perm.permMatrix ℝ (scheffe2Perm σ) *ᵥ scheffe2Map q x.1 := by
  rw [Matrix.permMatrix_mulVec]; ext (i | p)
  · rfl
  · simp only [Function.comp_apply, scheffe2Perm, Equiv.coe_fn_mk, Sum.map_inr,
      scheffe2Map_inr, permSimplex_apply]
    dsimp only [pairPerm]; split_ifs <;> simp [mul_comm]

private lemma permSimplex_simplexMidpoint {q : ℕ} (σ : Equiv.Perm (Fin q)) (p : PairIdx q) :
    permSimplex σ (simplexMidpoint q p) = simplexMidpoint q (pairPerm σ⁻¹ p) := by
  ext k
  simp only [permSimplex_apply, simplexMidpoint_apply, pairPerm_mem_iff]
  have hiff : (σ k = p.1.1 ∨ σ k = p.1.2) ↔ (k = σ⁻¹ p.1.1 ∨ k = σ⁻¹ p.1.2) := by
    simp [Equiv.eq_symm_apply]
  by_cases h : k = σ⁻¹ p.1.1 ∨ k = σ⁻¹ p.1.2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim)]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim),
      ite_eq_right_iff.mpr (fun hy ↦ (h (hiff.mp hy)).elim)]

private lemma exists_perm_pair {q : ℕ} (p₁ p₂ : PairIdx q) :
    ∃ σ : Equiv.Perm (Fin q), pairPerm σ p₁ = p₂ := by
  let σ₁ : Equiv.Perm (Fin q) := Equiv.swap p₁.1.1 p₂.1.1
  let σ : Equiv.Perm (Fin q) := Equiv.swap (σ₁ p₁.1.2) p₂.1.2 * σ₁
  have hne1 : σ₁ p₁.1.2 ≠ p₂.1.1 := by
    rw [show p₂.1.1 = σ₁ p₁.1.1 by simp [σ₁]]; exact σ₁.injective.ne p₁.2.ne'
  have hσ1 : σ p₁.1.1 = p₂.1.1 := by
    simp only [σ, σ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hne1.symm p₂.2.ne
  have hσ2 : σ p₁.1.2 = p₂.1.2 := by simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  refine ⟨σ, Subtype.ext ?_⟩; dsimp only [pairPerm]; split_ifs with hlt
  · exact Prod.ext hσ1 hσ2
  · exact absurd (by rw [hσ1, hσ2]; exact p₂.2) hlt

private noncomputable def permLattice {q : ℕ} (σ : Equiv.Perm (Fin q))
    (x : ↥(scheffe2Lattice q)) : ↥(scheffe2Lattice q) :=
  ⟨permSimplex σ x.1, by
    rcases x.2 with ⟨i, hi⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨σ.symm i, by rw [← hi, permSimplex_simplexVertex]⟩
    · exact Or.inr ⟨pairPerm σ⁻¹ p, by rw [← hp, permSimplex_simplexMidpoint]⟩⟩

private lemma symmAverage_permLattice_permInvariant {q : ℕ}
    (ξ : DiscreteDesign ↥(scheffe2Lattice q)) (τ : Equiv.Perm (Fin q))
    (x : ↥(scheffe2Lattice q)) :
    (ξ.symmAverage permLattice) (permLattice τ x) = (ξ.symmAverage permLattice) x := by
  classical
  have hid (z : ↥(scheffe2Lattice q)) : permLattice (1 : Equiv.Perm (Fin q)) z = z :=
    Subtype.ext (permSimplex_id z.1)
  have hmul (α β : Equiv.Perm (Fin q)) (z : ↥(scheffe2Lattice q)) :
      permLattice (α * β) z = permLattice β (permLattice α z) :=
    Subtype.ext (permSimplex_mul α β z.1)
  have hiff (σ : Equiv.Perm (Fin q)) (y : ↥(scheffe2Lattice q)) :
      permLattice σ y = permLattice τ x ↔ permLattice (σ * τ⁻¹) y = x :=
    ⟨fun h ↦ by simpa [← hmul, hid] using congrArg (permLattice τ⁻¹) h,
     fun h ↦ by simpa [← hmul, hid] using congrArg (permLattice τ) h⟩
  have hmap (σ : Equiv.Perm (Fin q)) :
      ξ.map (permLattice σ) (permLattice τ x) = ξ.map (permLattice (σ * τ⁻¹)) x := by
    rw [DiscreteDesign.map_apply, DiscreteDesign.map_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact (h2 ((hiff σ y).mp h1)).elim | exact (h1 ((hiff σ y).mpr h2)).elim
  rw [DiscreteDesign.symmAverage_apply, DiscreteDesign.symmAverage_apply]
  congr 1; simp_rw [hmap]; exact Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun _ ↦ rfl

private lemma sum_pairIdx_eq {q : ℕ} (g : Fin q → Fin q → ℝ) :
    (∑ p : PairIdx q, g p.1.1 p.1.2) =
      ∑ a : Fin q, ∑ b : Fin q, if a < b then g a b else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2)
    (fun p : Fin q × Fin q ↦ by simp) (fun p : Fin q × Fin q ↦ g p.1 p.2),
    Finset.sum_filter, Fintype.sum_prod_type]

private lemma sum_pairIdx_mem_eq (q : ℕ) (i : Fin q) :
    (∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
  rw [sum_pairIdx_eq (fun a b ↦ if i = a ∨ i = b then (1 : ℝ) else 0)]
  have hsplit : ∀ a b : Fin q, (if a < b then (if i = a ∨ i = b then (1 : ℝ) else 0) else 0) =
      (if a < b ∧ a = i then (1 : ℝ) else 0) + (if a < b ∧ b = i then (1 : ℝ) else 0) :=
    fun a b ↦ by
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, true_and]; by_cases hia : a = i <;> by_cases hib : b = i
        · exact absurd (hia.trans hib.symm) hab.ne
        · simp [hia, hib, Ne.symm hib]
        · simp [hia, hib, Ne.symm hia]
        · simp [hia, hib, Ne.symm hia, Ne.symm hib]
      · simp [hab]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show (∑ a : Fin q, ∑ b : Fin q, if a < b ∧ a = i then (1 : ℝ) else 0) =
      ∑ b : Fin q, if i < b then (1 : ℝ) else 0 from
      by rw [Finset.sum_eq_single i] <;> simp +contextual,
    show (∑ a : Fin q, ∑ b : Fin q, if a < b ∧ b = i then (1 : ℝ) else 0) =
      ∑ a : Fin q, if a < i then (1 : ℝ) else 0 from
      by rw [Finset.sum_comm, Finset.sum_eq_single i] <;> simp +contextual,
    ← Finset.sum_add_distrib,
    show (∑ a : Fin q, ((if i < a then (1 : ℝ) else 0) + (if a < i then 1 else 0))) =
      ∑ a : Fin q, if a ≠ i then (1 : ℝ) else 0 from Finset.sum_congr rfl fun a _ ↦ by
        rcases lt_trichotomy a i with h | rfl | h
        · simp [h, h.ne, h.not_gt]
        · simp
        · simp [h, h.ne', h.not_gt],
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)), Nat.cast_one]

private lemma not_posDef_scheffe2InfoBlockMatrix_of_r2_zero {q : ℕ} (hq : 2 ≤ q) (r₁ : ℝ) :
    ¬ (scheffe2InfoBlockMatrix q r₁ 0).PosDef := by
  intro hpos
  let p₀ : PairIdx q := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  let v : Scheffe2Idx q → ℝ := Pi.single (Sum.inr p₀) 1
  have hv : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 (Sum.inr p₀); simp [v] at h
  have hmv : scheffe2InfoBlockMatrix q r₁ 0 *ᵥ v = 0 := by
    ext (i | p) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v]
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hv
  rw [hmv, dotProduct_zero] at hquad; exact lt_irrefl 0 hquad

private lemma not_posDef_scheffe2InfoBlockMatrix_of_r1_zero {q : ℕ} (hq : 2 ≤ q) (r₂ : ℝ) :
    ¬ (scheffe2InfoBlockMatrix q 0 r₂).PosDef := by
  intro hpos
  let x : Fin q → ℝ :=
    fun i ↦ (if i = ⟨0, by omega⟩ then (1 : ℝ) else 0) + (if i = ⟨1, by omega⟩ then -1 else 0)
  let v : Scheffe2Idx q → ℝ := Sum.elim x (fun p ↦ -2 * (x p.1.1 + x p.1.2))
  have hv : v ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 (Sum.inl ⟨0, by omega⟩); simp [v, x, Fin.ext_iff] at h
  have hx_sum : ∑ i : Fin q, x i = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  have hmv : scheffe2InfoBlockMatrix q 0 r₂ *ᵥ v = 0 := by
    ext (i | p)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr,
        scheffe2InfoBlockMatrix_inl_inl, scheffe2InfoBlockMatrix_inl_inr, Pi.zero_apply]
      have h1 : (∑ j : Fin q, ((0 + (((q : ℝ) - 2) / 4) * r₂) *
          (if i = j then 1 else 0) + r₂ / 4) * x j) = (((q : ℝ) - 2) / 4) * r₂ * x i := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, add_zero]
        rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
      have h2 : (∑ p : PairIdx q, (if i = p.1.1 ∨ i = p.1.2 then r₂ / 8 else 0) *
          (-2 * (x p.1.1 + x p.1.2))) = -(((q : ℝ) - 2) / 4) * r₂ * x i := by
        have hs1 : (∑ p : PairIdx q, (if i = p.1.1 ∨ i = p.1.2 then r₂ / 8 else 0) *
            (-2 * (x p.1.1 + x p.1.2))) = -(r₂ / 4) *
            ∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then x p.1.1 + x p.1.2 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
        have hs2 : (∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then x p.1.1 + x p.1.2 else 0) =
            ((q : ℝ) - 2) * x i := by
          have hs_eq : (∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then x p.1.1 + x p.1.2 else 0) =
              ∑ p : PairIdx q, ((if i = p.1.1 ∨ i = p.1.2 then x i else 0) +
                (if i = p.1.1 then x p.1.2 else 0) + (if i = p.1.2 then x p.1.1 else 0)) :=
            Finset.sum_congr rfl fun p _ ↦ by
              rcases eq_or_ne i p.1.1 with h1 | h1 <;> rcases eq_or_ne i p.1.2 with h2 | h2
              · exact absurd (h1.symm.trans h2) p.2.ne
              · simp [h1, p.2.ne]
              · simp [h2, p.2.ne']; ring
              · simp [h1, h2]
          have hxi : (∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then x i else 0) =
              ((q : ℝ) - 1) * x i := by
            have h := congrArg (· * x i) (sum_pairIdx_mem_eq q i)
            rw [Finset.sum_mul] at h; simpa only [ite_mul, one_mul, zero_mul] using h
          have hxother : (∑ p : PairIdx q, ((if i = p.1.1 then x p.1.2 else 0) +
              (if i = p.1.2 then x p.1.1 else 0))) = -x i := by
            rw [sum_pairIdx_eq (fun a b ↦ (if i = a then x b else 0) + (if i = b then x a else 0))]
            have hsplit_ab : ∀ a b : Fin q,
                (if a < b then (if i = a then x b else 0) + (if i = b then x a else 0) else 0) =
                (if a = i ∧ i < b then x b else 0) + (if b = i ∧ a < i then x a else 0) :=
              fun a b ↦ by
                by_cases hlt : a < b
                · simp only [hlt, ↓reduceIte]
                  rcases eq_or_ne a i with ha | ha <;> rcases eq_or_ne b i with hb | hb
                  · exact absurd (ha.trans hb.symm) hlt.ne
                  · simp [ha, hb, hb.symm, ha ▸ hlt]
                  · simp [ha, ha.symm, hb, hb ▸ hlt]
                  · simp [ha, ha.symm, hb, hb.symm]
                · simp only [hlt, ↓reduceIte]
                  rw [ite_eq_right_iff.mpr (fun (h : a = i ∧ i < b) ↦ (hlt (h.1 ▸ h.2)).elim),
                    ite_eq_right_iff.mpr (fun (h : b = i ∧ a < i) ↦ (hlt (h.1 ▸ h.2)).elim),
                    add_zero]
            simp_rw [hsplit_ab, Finset.sum_add_distrib]
            rw [show (∑ a : Fin q, ∑ b : Fin q, if a = i ∧ i < b then x b else 0) =
                ∑ b : Fin q, if i < b then x b else 0 from
                by rw [Finset.sum_eq_single i] <;> simp +contextual,
              show (∑ a : Fin q, ∑ b : Fin q, if b = i ∧ a < i then x a else 0) =
                ∑ a : Fin q, if a < i then x a else 0 from
                by rw [Finset.sum_comm, Finset.sum_eq_single i] <;> simp +contextual,
              ← Finset.sum_add_distrib,
              show (∑ a : Fin q, ((if i < a then x a else 0) + (if a < i then x a else 0))) =
                ∑ a : Fin q, if a ≠ i then x a else 0 from Finset.sum_congr rfl fun a _ ↦ by
                  rcases lt_trichotomy a i with h | rfl | h
                  · simp [h, h.ne, h.not_gt]
                  · simp
                  · simp [h, h.ne', h.not_gt]]
            have hall := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
            rw [hx_sum, ← Finset.filter_ne', Finset.sum_filter] at hall; linarith
          simp_rw [add_assoc] at hs_eq
          rw [hs_eq, Finset.sum_add_distrib, hxi, hxother]; ring
        rw [hs1, hs2]; ring
      rw [h1, h2]; ring
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr,
        scheffe2InfoBlockMatrix_inr_inl, scheffe2InfoBlockMatrix_inr_inr, Pi.zero_apply]
      have h1 : (∑ k : Fin q, (if k = p.1.1 ∨ k = p.1.2 then r₂ / 8 else 0) * x k) =
          r₂ / 8 * (x p.1.1 + x p.1.2) := by
        have hite : ∀ k : Fin q, (if k = p.1.1 ∨ k = p.1.2 then r₂ / 8 else 0) * x k =
            (if k = p.1.1 then r₂ / 8 * x k else 0) + (if k = p.1.2 then r₂ / 8 * x k else 0) :=
          fun k ↦ by by_cases h1 : k = p.1.1 <;> by_cases h2 : k = p.1.2 <;>
            simp [h1, h2, p.2.ne, p.2.ne']
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      have h2 : (∑ p' : PairIdx q, (if p = p' then r₂ / 16 else 0) *
          (-2 * (x p'.1.1 + x p'.1.2))) = -(r₂ / 8) * (x p.1.1 + x p.1.2) := by
        rw [Finset.sum_eq_single p] <;> simp +contextual [eq_comm]; ring
      rw [h1, h2]; ring
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hv
  rw [hmv, dotProduct_zero] at hquad; exact lt_irrefl 0 hquad

private lemma toEuclideanLin_eq_smul_of_rayleigh_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {L : ℝ}
    (hmax : ∀ w : EuclideanSpace ℝ ι, ⟪w, A.toEuclideanLin w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    {u : EuclideanSpace ℝ ι} (hu_eq : ⟪u, A.toEuclideanLin u⟫_ℝ = L * ‖u‖ ^ 2) :
    A.toEuclideanLin u = L • u := by
  set r : EuclideanSpace ℝ ι := A.toEuclideanLin u - L • u
  have hsymm : ∀ a b : EuclideanSpace ℝ ι,
      ⟪a, A.toEuclideanLin b⟫_ℝ = ⟪b, A.toEuclideanLin a⟫_ℝ := fun a b ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA a b).symm.trans (real_inner_comm _ _)
  have hquad : ∀ t : ℝ, 2 * t * ‖r‖ ^ 2 ≤ t ^ 2 * (L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ) := by
    intro t
    have h := hmax (u + t • r)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hsymm r u,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      hu_eq] at h
    simp only [starRingEnd_apply, star_trivial] at h
    have hr_inner : ⟪u, A.toEuclideanLin r⟫_ℝ - L * ⟪u, r⟫_ℝ = ‖r‖ ^ 2 := by
      rw [hsymm u r, real_inner_comm r, ← inner_smul_right, ← inner_sub_right,
        real_inner_self_eq_norm_sq]
    linarith [h, show 2 * t * (⟪u, A.toEuclideanLin r⟫_ℝ - L * ⟪u, r⟫_ℝ) = 2 * t * ‖r‖ ^ 2 by
      rw [hr_inner]]
  have hr0 : ‖r‖ = 0 := by
    by_contra hne
    have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg r) (Ne.symm hne))
    set C : ℝ := |L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ| + 1
    have hC : 0 < C := by positivity
    set t : ℝ := ‖r‖ ^ 2 / C
    have ht : 0 < t := div_pos hr2 hC
    have h1 := hquad t
    have h2 : t * (L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ) ≤ ‖r‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left
        (by dsimp only [C]; linarith [le_abs_self (L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ)])
        ht.le).trans_eq (div_mul_cancel₀ _ hC.ne')
    have h3 : t ^ 2 * (L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ) ≤ t * ‖r‖ ^ 2 := by
      have : t ^ 2 * (L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ) =
          t * (t * (L * ‖r‖ ^ 2 - ⟪r, A.toEuclideanLin r⟫_ℝ)) := by ring
      nlinarith
    have h4 : t * (2 * ‖r‖ ^ 2) ≤ t * ‖r‖ ^ 2 := by linarith [h1.trans h3]
    linarith [(mul_le_mul_iff_of_pos_left ht).mp h4]
  exact sub_eq_zero.mp (norm_eq_zero.mp hr0)

private lemma scheffe2UMax_permMatrix {q : ℕ} (σ : Equiv.Perm (Fin q)) (r₂ : ℝ) :
    Equiv.Perm.permMatrix ℝ (scheffe2Perm σ) *ᵥ (scheffe2UMax q r₂).ofLp =
      (scheffe2UMax q r₂).ofLp := by
  rw [Matrix.permMatrix_mulVec]; ext (i | p) <;> simp [scheffe2Perm]

private lemma scheffe2UMin_permMatrix {q : ℕ} (σ : Equiv.Perm (Fin q)) (r₂ : ℝ) :
    Equiv.Perm.permMatrix ℝ (scheffe2Perm σ) *ᵥ (scheffe2UMin q r₂).ofLp =
      (scheffe2UMin q r₂).ofLp := by
  rw [Matrix.permMatrix_mulVec]; ext (i | p) <;> simp [scheffe2Perm]

private lemma inner_eq_of_symmAverage_of_permMatrix {q : ℕ}
    {f : ↥(scheffe2Lattice q) → Scheffe2Idx q → ℝ}
    {Q : Equiv.Perm (Fin q) → Matrix (Scheffe2Idx q) (Scheffe2Idx q) ℝ}
    (hf_perm : ∀ σ x, f (permLattice σ x) = Q σ *ᵥ f x)
    (ξ : DiscreteDesign ↥(scheffe2Lattice q)) (u : EuclideanSpace ℝ (Scheffe2Idx q))
    (hu_inv : ∀ σ : Equiv.Perm (Fin q), (Q σ)ᵀ *ᵥ u.ofLp = u.ofLp) :
    ⟪u, (infoMatrix f ξ).toEuclideanLin u⟫_ℝ =
      ⟪u, (infoMatrix f (ξ.symmAverage permLattice)).toEuclideanLin u⟫_ℝ := by
  have hσ : ∀ σ : Equiv.Perm (Fin q),
      ⟪u, (infoMatrix f (ξ.map (permLattice σ))).toEuclideanLin u⟫_ℝ =
        ⟪u, (infoMatrix f ξ).toEuclideanLin u⟫_ℝ := fun σ ↦ by
    rw [infoMatrix_map_of_mulVec ξ (hf_perm σ)]
    have hdot : ∀ A : Matrix (Scheffe2Idx q) (Scheffe2Idx q) ℝ,
        ⟪u, A.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := fun A ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot, hdot, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hu_inv σ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu_inv σ]
  rw [infoMatrix_symmAverage, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    map_sum, LinearMap.sum_apply, inner_sum]
  simp_rw [hσ]
  have hcard : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- **Uniqueness of the second-order Scheffé $K$-optimal design on the `{q, 2}`-lattice**:
for every `q ≥ 1`, a discrete design `ξ` on `↥(scheffe2Lattice q)` is locally $K$-optimal if and
only if `ξ = scheffe2LatticeOptimalDesign q`. -/
theorem isLocallyKOptimal_scheffe2Lattice_iff (q : ℕ) [NeZero q]
    (ξ : DiscreteDesign ↥(scheffe2Lattice q)) :
    IsLocallyKOptimal (fun x : ↥(scheffe2Lattice q) ↦ scheffe2Map q x.1.1) ξ ↔
      ξ = scheffe2LatticeOptimalDesign q := by
  refine ⟨fun hopt ↦ ?_, fun h ↦ h ▸ isLocallyKOptimal_scheffe2LatticeOptimalDesign q⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos q)) with rfl | hq2
  · have hsub : Subsingleton ↥(scheffe2Lattice 1) := ⟨fun a b ↦
      (scheffe2LatticeEquiv 1).symm.injective <| by
        rcases (scheffe2LatticeEquiv 1).symm a with i | p <;>
          rcases (scheffe2LatticeEquiv 1).symm b with j | p' <;> first
          | exact congrArg Sum.inl (Subsingleton.elim i j) | exact absurd p'.2 (by omega)
          | exact absurd p.2 (by omega)⟩
    refine DFunLike.ext _ _ fun x ↦ ?_
    have huniq (η : DiscreteDesign ↥(scheffe2Lattice 1)) : η x = 1 := by
      have hs : η.support = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by obtain ⟨y, hy⟩ := η.support_nonempty; rwa [Subsingleton.elim x y],
         fun y _ ↦ Subsingleton.elim y x⟩
      have h1 := η.sum_support_eq_one; rwa [hs, Finset.sum_singleton] at h1
    rw [huniq ξ, huniq (scheffe2LatticeOptimalDesign 1)]
  · have hq : 2 ≤ q := hq2
    let f : ↥(scheffe2Lattice q) → Scheffe2Idx q → ℝ := fun x ↦ scheffe2Map q x.1.1
    let Q : Equiv.Perm (Fin q) → Matrix (Scheffe2Idx q) (Scheffe2Idx q) ℝ :=
      fun σ ↦ Equiv.Perm.permMatrix ℝ (scheffe2Perm σ)
    have hQ : ∀ σ : Equiv.Perm (Fin q), Q σ ∈ Matrix.unitaryGroup (Scheffe2Idx q) ℝ := fun σ ↦ by
      dsimp only [Q]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    have hf_perm : ∀ σ x, f (permLattice σ x) = Q σ *ᵥ f x :=
      fun σ x ↦ scheffe2Map_permSimplex σ x.1
    obtain ⟨hopt_avg, hcond_avg⟩ := hopt.symmAverage hQ hf_perm
    set ξ_avg := ξ.symmAverage permLattice
    have hinv := symmAverage_permLattice_permInvariant ξ
    let i₀ : Fin q := ⟨0, by omega⟩
    let p₀ : PairIdx q := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
    set r₁ : ℝ := ξ_avg (scheffe2LatticeEquiv q (Sum.inl i₀))
    set r₂ : ℝ := ξ_avg (scheffe2LatticeEquiv q (Sum.inr p₀))
    have hconst₁ : ∀ i : Fin q, ξ_avg (scheffe2LatticeEquiv q (Sum.inl i)) = r₁ := fun i ↦ by
      have hact : permLattice (Equiv.swap i i₀) (scheffe2LatticeEquiv q (Sum.inl i₀)) =
          scheffe2LatticeEquiv q (Sum.inl i) :=
        Subtype.ext (Subtype.ext (funext fun j ↦ by simp [permLattice]))
      rw [← hact, hinv]
    have hconst₂ : ∀ p : PairIdx q, ξ_avg (scheffe2LatticeEquiv q (Sum.inr p)) = r₂ := fun p ↦ by
      obtain ⟨σ, hσ⟩ := exists_perm_pair p₀ p
      have hact : permLattice σ (scheffe2LatticeEquiv q (Sum.inr p)) =
          scheffe2LatticeEquiv q (Sum.inr p₀) := by
        refine Subtype.ext ?_
        change permSimplex σ (simplexMidpoint q p) = simplexMidpoint q p₀
        rw [permSimplex_simplexMidpoint, ← hσ, pairPerm_inv_self]
      exact (hinv σ _).symm.trans (congrArg ξ_avg hact)
    have hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1 := by
      have htot := ξ_avg.sum_support_eq_one
      rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ by
            simpa [DiscreteDesign.mem_support_iff] using hx),
        ← Fintype.sum_equiv (scheffe2LatticeEquiv q)
          (fun idx ↦ ξ_avg (scheffe2LatticeEquiv q idx))
          (fun z ↦ ξ_avg z) (fun _ ↦ rfl), Fintype.sum_sum_type] at htot
      simp_rw [hconst₁, hconst₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at htot
      exact htot
    have hr₁_nn : 0 ≤ r₁ := ξ_avg.apply_nonneg _
    have hr₂_nn : 0 ≤ r₂ := ξ_avg.apply_nonneg _
    have havg_eq : ξ_avg = scheffe2LatticeSymmDesign q r₁ r₂ hr₁_nn hr₂_nn hsum := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [scheffe2LatticeSymmDesign_apply]
      obtain ⟨idx, rfl⟩ := (scheffe2LatticeEquiv q).surjective x
      rw [Equiv.symm_apply_apply]
      rcases idx with i | p
      · exact hconst₁ i
      · exact hconst₂ p
    have hpos_block : (scheffe2InfoBlockMatrix q r₁ r₂).PosDef := by
      rw [← infoMatrix_scheffe2LatticeSymmDesign q r₁ r₂ hr₁_nn hr₂_nn hsum, ← havg_eq]
      exact hopt_avg.1
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_nn fun h0 ↦
      not_posDef_scheffe2InfoBlockMatrix_of_r1_zero hq r₂ (h0 ▸ hpos_block)
    have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_nn fun h0 ↦
      not_posDef_scheffe2InfoBlockMatrix_of_r2_zero hq r₁ (h0 ▸ hpos_block)
    have hcond_opt_le := (l2CondNumber_scheffe2Opt_le_symmDesign hq hr₁_pos hr₂_pos hsum).1
    have hcond_symm_le : (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
        (scheffe2SymmDesign q r₁ r₂ hr₁_pos.le hr₂_pos.le hsum)).l2CondNumber ≤
        (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
          (scheffe2OptimalDesign q)).l2CondNumber := by
      rw [infoMatrix_scheffe2SymmDesign, ← infoMatrix_scheffe2LatticeSymmDesign q r₁ r₂ hr₁_pos.le
            hr₂_pos.le hsum, ← havg_eq, scheffe2OptimalDesign_def,
          infoMatrix_scheffe2SymmDesign, ← infoMatrix_scheffe2LatticeOptimalDesign]
      exact hopt_avg.2 (scheffe2LatticeOptimalDesign q)
        (isLocallyKOptimal_scheffe2LatticeOptimalDesign q).1
    obtain ⟨hr1_eq, hr2_eq⟩ := (l2CondNumber_scheffe2Opt_le_symmDesign hq hr₁_pos hr₂_pos hsum).2.mp
      (le_antisymm hcond_opt_le hcond_symm_le)
    have havg_opt : ξ_avg = scheffe2LatticeOptimalDesign q := by
      rw [havg_eq]; simp only [hr1_eq, hr2_eq]; rfl
    set M := infoMatrix f ξ
    set L := scheffe2LambdaMax q (scheffe2OptR2 q)
    set μ := scheffe2LambdaMin q (scheffe2OptR2 q)
    have hM_cond : M.l2CondNumber = L / μ := by
      rw [← hcond_avg, havg_opt, infoMatrix_scheffe2LatticeOptimalDesign]
      exact l2CondNumber_scheffe2InfoBlockMatrix hq (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
        (scheffe2OptR1_R2_sum_eq_one q)
    set u_max := scheffe2UMax q (scheffe2OptR2 q)
    set u_min := scheffe2UMin q (scheffe2OptR2 q)
    have hu_max_L : ⟪u_max, M.toEuclideanLin u_max⟫_ℝ = L := by
      rw [inner_eq_of_symmAverage_of_permMatrix hf_perm ξ u_max fun σ ↦ by
            dsimp only [Q]; rw [Matrix.transpose_permMatrix]
            exact scheffe2UMax_permMatrix σ⁻¹ (scheffe2OptR2 q)]
      change ⟪u_max, (infoMatrix f ξ_avg).toEuclideanLin u_max⟫_ℝ = L
      rw [havg_opt, infoMatrix_scheffe2LatticeOptimalDesign]
      exact inner_toEuclideanLin_scheffe2UMax hq (scheffe2OptR2_pos q)
        (scheffe2OptR1_R2_sum_eq_one q)
    have hu_min_μ : ⟪u_min, M.toEuclideanLin u_min⟫_ℝ = μ := by
      rw [inner_eq_of_symmAverage_of_permMatrix hf_perm ξ u_min fun σ ↦ by
            dsimp only [Q]; rw [Matrix.transpose_permMatrix]
            exact scheffe2UMin_permMatrix σ⁻¹ (scheffe2OptR2 q)]
      change ⟪u_min, (infoMatrix f ξ_avg).toEuclideanLin u_min⟫_ℝ = μ
      rw [havg_opt, infoMatrix_scheffe2LatticeOptimalDesign]
      exact inner_toEuclideanLin_scheffe2UMin hq (scheffe2OptR2_pos q)
        (scheffe2OptR1_R2_sum_eq_one q)
    let _ : Nonempty (Scheffe2Idx q) := ⟨Sum.inl i₀⟩
    have hM_pos : M.PosDef := hopt.1
    have hM_herm : M.IsHermitian := hM_pos.isHermitian
    have hL_le : L ≤ hM_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      have h := (hM_herm.rayleigh_sandwich_toEuclideanLin u_max).2
      rwa [hu_max_L, scheffe2UMax_norm hq (scheffe2OptR2_pos q), one_pow, mul_one] at h
    have hμ_ge : hM_herm.eigenvalues₀
        ⟨Fintype.card (Scheffe2Idx q) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ μ := by
      have h := (hM_herm.rayleigh_sandwich_toEuclideanLin u_min).1
      rwa [hu_min_μ, scheffe2UMin_norm hq (scheffe2OptR2_pos q), one_pow, mul_one] at h
    have hμ_pos : 0 < μ :=
      scheffe2LambdaMin_pos hq (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
        (scheffe2OptR1_R2_sum_eq_one q)
    have hmin_pos : 0 < hM_herm.eigenvalues₀
        ⟨Fintype.card (Scheffe2Idx q) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      rw [← hM_herm.eigenvalues_apply_equivOfCardEq]; exact hM_pos.eigenvalues_pos _
    have hratio_eq := hM_cond
    rw [l2CondNumber_eq_eigenvalues₀_div hM_pos] at hratio_eq
    have hL_eq : hM_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = L := by
      have h1 : hM_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * μ =
          L * hM_herm.eigenvalues₀
            ⟨Fintype.card (Scheffe2Idx q) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
        (div_eq_div_iff hmin_pos.ne' hμ_pos.ne').mp hratio_eq
      have hmax_pos : 0 < hM_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
        lt_of_lt_of_le hmin_pos (hM_herm.eigenvalues₀_antitone (Fin.zero_le _))
      have hL_pos : 0 < L := by
        have : hM_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * μ > 0 := mul_pos hmax_pos hμ_pos
        nlinarith
      nlinarith
    have heig_vec : M.toEuclideanLin u_max = L • u_max :=
      toEuclideanLin_eq_smul_of_rayleigh_max hM_herm
        (fun w ↦ hL_eq ▸ (hM_herm.rayleigh_sandwich_toEuclideanLin w).2)
        (by rw [hu_max_L, scheffe2UMax_norm hq (scheffe2OptR2_pos q), one_pow, mul_one])
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hD_pos : 0 < Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) :=
      Real.sqrt_pos.mpr (scheffe2Disc_pos hq _)
    have hadd_pos : 0 < Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
        8 - (q : ℝ) / 2 * scheffe2OptR2 q := by linarith [opt_sub_pos hq]
    let v_max : Scheffe2Idx q → ℝ := Sum.elim
      (fun _ : Fin q ↦
        Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q)
      (fun _ : PairIdx q ↦ 4 * (q : ℝ) * scheffe2OptR2 q)
    have hmv_max : M *ᵥ v_max = L • v_max := by
      have hsc : 0 < Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) *
          (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q)) := by
        positivity
      have hvec : (WithLp.toLp 2 (M *ᵥ v_max) : EuclideanSpace ℝ (Scheffe2Idx q)) =
          WithLp.toLp 2 (L • v_max) := by
        have h1 : (WithLp.toLp 2 (M *ᵥ v_max) : EuclideanSpace ℝ (Scheffe2Idx q)) =
            M.toEuclideanLin (WithLp.toLp 2 v_max) := by
          ext idx; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        have hu_def : WithLp.toLp 2 v_max =
            Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) *
              (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
                8 - (q : ℝ) / 2 * scheffe2OptR2 q)) • u_max := by
          dsimp only [u_max]; rw [scheffe2UMax_def, smul_smul, mul_inv_cancel₀ hsc.ne', one_smul]
        rw [h1, hu_def, map_smul, heig_vec, smul_comm, ← hu_def]; rfl
      exact congrArg WithLp.ofLp hvec
    have hM_sum : M = ∑ idx : Scheffe2Idx q,
        ξ (scheffe2LatticeEquiv q idx) • elemInfoMatrix (f (scheffe2LatticeEquiv q idx)) := by
      dsimp only [M]; rw [infoMatrix_eq_sum_of_support_subset f ξ (Finset.subset_univ _)]
      exact (Fintype.sum_equiv (scheffe2LatticeEquiv q)
        (fun idx ↦ ξ (scheffe2LatticeEquiv q idx) • elemInfoMatrix (f (scheffe2LatticeEquiv q idx)))
        (fun z ↦ ξ z • elemInfoMatrix (f z)) (fun _ ↦ rfl)).symm
    have hdot_v : ∀ idx : Scheffe2Idx q, f (scheffe2LatticeEquiv q idx) ⬝ᵥ v_max =
        Sum.elim
          (fun _ : Fin q ↦ Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
            8 - (q : ℝ) / 2 * scheffe2OptR2 q)
          (fun _ : PairIdx q ↦ Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
            8 + (q : ℝ) / 2 * scheffe2OptR2 q) idx := fun idx ↦ by
      rcases idx with i | p
      · simp only [f, v_max, scheffe2LatticeEquiv_apply_coe, scheffe2Point_inl,
          scheffe2Map_simplexVertex, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
      · simp only [f, v_max, scheffe2LatticeEquiv_apply_coe, scheffe2Point_inr,
          dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, scheffe2Map_inl,
          scheffe2Map_inr, ← Finset.sum_mul, stdSimplexSet_coe_sum, one_mul,
          ← scheffe2CrossSum_def, scheffe2CrossSum_simplexMidpoint]
        ring
    have hr2_eq_all :
        ∀ p : PairIdx q, ξ (scheffe2LatticeEquiv q (Sum.inr p)) = scheffe2OptR2 q := by
      intro p
      have hp_eq := congrFun hmv_max (Sum.inr p)
      rw [hM_sum, Matrix.sum_mulVec, Finset.sum_apply] at hp_eq
      simp_rw [Matrix.smul_mulVec, elemInfoMatrix_mulVec, hdot_v, Pi.smul_apply,
        smul_eq_mul] at hp_eq
      rw [Fintype.sum_sum_type] at hp_eq
      simp only [Sum.elim_inl, Sum.elim_inr] at hp_eq
      have hv0 : (∑ i : Fin q, ξ (scheffe2LatticeEquiv q (Sum.inl i)) *
          ((Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q) *
            f (scheffe2LatticeEquiv q (Sum.inl i)) (Sum.inr p))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          dsimp only [f, scheffe2LatticeEquiv_apply_coe, scheffe2Point_inl]
          rw [scheffe2Map_simplexVertex]; simp
      rw [hv0, zero_add, Finset.sum_eq_single p] at hp_eq
      · simp only [f, scheffe2LatticeEquiv_apply_coe, scheffe2Point_inr,
          scheffe2Map_simplexMidpoint_inr, ↓reduceIte, v_max, Sum.elim_inr,
          L, scheffe2LambdaMax_def] at hp_eq
        have hbD : 0 < Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
            8 + (q : ℝ) / 2 * scheffe2OptR2 q := by linarith [opt_add_pos hq]
        have h16q : (16 * (q : ℝ)) ≠ 0 := by positivity
        have hp_mul := congrArg (· * (16 * (q : ℝ))) hp_eq
        have hrhs : (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
            (q : ℝ) / 2 * scheffe2OptR2 q + 8) / (16 * (q : ℝ)) *
            (4 * (q : ℝ) * scheffe2OptR2 q) * (16 * (q : ℝ)) =
            (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
              (q : ℝ) / 2 * scheffe2OptR2 q + 8) * (4 * (q : ℝ) * scheffe2OptR2 q) := by
          rw [mul_right_comm, div_mul_cancel₀ _ h16q]
        rw [hrhs] at hp_mul
        have hmul : ξ (scheffe2LatticeEquiv q (Sum.inr p)) *
            (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 + (q : ℝ) / 2 * scheffe2OptR2 q) =
            scheffe2OptR2 q *
              (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
                8 + (q : ℝ) / 2 * scheffe2OptR2 q) := by
          refine mul_left_cancel₀ (by positivity : (4 * (q : ℝ)) ≠ 0) ?_; linarith
        exact mul_right_cancel₀ hbD.ne' hmul
      · intro p' _ hne'
        dsimp only [f, scheffe2LatticeEquiv_apply_coe, scheffe2Point_inr]
        rw [scheffe2Map_simplexMidpoint_inr,
          ite_eq_right_iff.mpr (fun h ↦ (hne' h.symm).elim)]; ring
      · intro hi; exact (hi (Finset.mem_univ p)).elim
    have hr1_eq_all : ∀ i : Fin q, ξ (scheffe2LatticeEquiv q (Sum.inl i)) = scheffe2OptR1 q := by
      intro i
      have hi_eq := congrFun hmv_max (Sum.inl i)
      rw [hM_sum, Matrix.sum_mulVec, Finset.sum_apply] at hi_eq
      simp_rw [Matrix.smul_mulVec, elemInfoMatrix_mulVec, hdot_v, Pi.smul_apply,
        smul_eq_mul] at hi_eq
      rw [Fintype.sum_sum_type] at hi_eq
      simp only [Sum.elim_inl, Sum.elim_inr] at hi_eq
      have hv_sum : (∑ j : Fin q, ξ (scheffe2LatticeEquiv q (Sum.inl j)) *
          ((Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q) *
            f (scheffe2LatticeEquiv q (Sum.inl j)) (Sum.inl i))) =
          ξ (scheffe2LatticeEquiv q (Sum.inl i)) *
            (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q) := by
        rw [Finset.sum_eq_single i] <;> simp +contextual [f, eq_comm]
      have hm_sum : (∑ p : PairIdx q, ξ (scheffe2LatticeEquiv q (Sum.inr p)) *
          ((Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 + (q : ℝ) / 2 * scheffe2OptR2 q) *
            f (scheffe2LatticeEquiv q (Sum.inr p)) (Sum.inl i))) =
          ((q : ℝ) - 1) / 2 * scheffe2OptR2 q *
            (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 + (q : ℝ) / 2 * scheffe2OptR2 q) := by
        simp_rw [hr2_eq_all]
        have hstep : (∑ p : PairIdx q, f (scheffe2LatticeEquiv q (Sum.inr p)) (Sum.inl i)) =
            ((q : ℝ) - 1) / 2 := by
          simp only [f, scheffe2LatticeEquiv_apply_coe, scheffe2Point_inr, scheffe2Map_inl,
            simplexMidpoint_apply]
          have h1 : (∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then (1 / 2 : ℝ) else 0) =
              (1 / 2 : ℝ) * ∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
          rw [h1, sum_pairIdx_mem_eq q i]; ring
        have hsum_p : (∑ p : PairIdx q, scheffe2OptR2 q *
            ((Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 + (q : ℝ) / 2 * scheffe2OptR2 q) *
              f (scheffe2LatticeEquiv q (Sum.inr p)) (Sum.inl i))) =
            scheffe2OptR2 q *
              (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 + (q : ℝ) / 2 * scheffe2OptR2 q) *
              ∑ p : PairIdx q, f (scheffe2LatticeEquiv q (Sum.inr p)) (Sum.inl i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hsum_p, hstep]; ring
      rw [hv_sum, hm_sum] at hi_eq
      simp only [v_max, Sum.elim_inl, L, scheffe2LambdaMax_def] at hi_eq
      have hr1_sum := scheffe2OptR1_R2_sum_eq_one q
      rw [card_pairIdx_cast] at hr1_sum
      have hr2_def := optR2_mul_den hq
      have hD2 : Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) ^ 2 =
          (8 - (q : ℝ) / 2 * scheffe2OptR2 q) * (8 + (q : ℝ) / 2 * scheffe2OptR2 q) :=
        sqrt_scheffe2Disc_opt_sq hq
      have h16q : (16 * (q : ℝ)) ≠ 0 := by positivity
      have hi_mul := congrArg (· * (16 * (q : ℝ))) hi_eq
      have hrhs : (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
          (q : ℝ) / 2 * scheffe2OptR2 q + 8) / (16 * (q : ℝ)) *
          (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q) *
          (16 * (q : ℝ)) =
          (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + (q : ℝ) / 2 * scheffe2OptR2 q + 8) *
            (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q) := by
        rw [mul_right_comm, div_mul_cancel₀ _ h16q]
      rw [hrhs] at hi_mul
      have hmul : 16 * (q : ℝ) * (ξ (scheffe2LatticeEquiv q (Sum.inl i)) *
          (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q)) =
          16 * (q : ℝ) * (scheffe2OptR1 q *
            (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) +
              8 - (q : ℝ) / 2 * scheffe2OptR2 q)) := by
        linear_combination hi_mul -
          16 * (Real.sqrt (scheffe2Disc q (scheffe2OptR2 q)) + 8 - (q : ℝ) / 2 * scheffe2OptR2 q) *
            hr1_sum - (1 / 2 : ℝ) * (q : ℝ) * scheffe2OptR2 q * hr2_def + hD2
      exact mul_right_cancel₀ hadd_pos.ne' (mul_left_cancel₀ h16q hmul)
    refine DFunLike.ext _ _ fun x ↦ ?_
    obtain ⟨idx, rfl⟩ := (scheffe2LatticeEquiv q).surjective x
    rw [scheffe2LatticeOptimalDesign_apply, Equiv.symm_apply_apply]
    rcases idx with i | p
    · exact hr1_eq_all i
    · exact hr2_eq_all p

/-- Global second-order Scheffé $K$-optimality on `↥(stdSimplexSet 1)`. -/
theorem isLocallyKOptimal_scheffe2OptimalDesign_one :
    IsLocallyKOptimal (fun x : ↥(stdSimplexSet 1) ↦ scheffe2Map 1 x.1)
      (scheffe2OptimalDesign 1) := by
  refine (isLocallyKOptimal_iff _ _).mpr ⟨?_, fun ξ hξ ↦ ?_⟩
  · rw [scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign,
      show scheffe2OptR1 1 = 1 by rw [scheffe2OptR1_def]; norm_num, scheffe2InfoBlockMatrix_one]
    exact Matrix.PosDef.one
  · rw [scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign,
      show scheffe2OptR1 1 = 1 by rw [scheffe2OptR1_def]; norm_num,
      l2CondNumber_scheffe2InfoBlockMatrix_one]
    exact Matrix.one_le_l2CondNumber hξ.isUnit

private lemma mem_scheffe2Lattice_two_iff {x : ↥(stdSimplexSet 2)} :
    x ∈ scheffe2Lattice 2 ↔ scheffe2CrossSum 2 x.1 = 0 ∨ scheffe2CrossSum 2 x.1 = 1 / 4 := by
  refine ⟨fun hx ↦ ?_, fun h01 ↦ ?_⟩
  · rcases hx with ⟨i, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl (scheffe2CrossSum_simplexVertex 2 i)
    · exact Or.inr (scheffe2CrossSum_simplexMidpoint 2 p)
  · have hsum : x.1 0 + x.1 1 = 1 := by
      have h := stdSimplexSet_coe_sum x; rwa [Fin.sum_univ_two] at h
    have hcs : scheffe2CrossSum 2 x.1 = x.1 0 * x.1 1 := by
      rw [scheffe2CrossSum_def]
      have hp0 : ∀ p : PairIdx 2, p = ⟨(0, 1), zero_lt_one⟩ := fun p ↦ by
        have hlt := p.2; have h1 := p.1.1.isLt; have h2 := p.1.2.isLt
        refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp <;> omega
      rw [Finset.sum_eq_single ⟨(0, 1), zero_lt_one⟩ (fun p _ hp ↦ (hp (hp0 p)).elim) (by simp)]
    rcases h01 with h0 | h14
    · rw [hcs] at h0
      rcases mul_eq_zero.mp h0 with hx0 | hx1
      · exact Or.inl ⟨1, Subtype.ext (funext fun j ↦ by
          fin_cases j <;> simp [hx0, show x.1 1 = 1 by linarith])⟩
      · exact Or.inl ⟨0, Subtype.ext (funext fun j ↦ by
          fin_cases j <;> simp [hx1, show x.1 0 = 1 by linarith])⟩
    · rw [hcs] at h14
      have heq : x.1 0 = x.1 1 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : (x.1 0 - x.1 1) ^ 2 = 0))
      exact Or.inr ⟨⟨(0, 1), zero_lt_one⟩, Subtype.ext (funext fun j ↦ by
        fin_cases j <;> simp <;> linarith)⟩

private lemma infoMatrix_scheffe2OptimalDesign_two_props :
    (infoMatrix (fun x : ↥(stdSimplexSet 2) ↦ scheffe2Map 2 x.1)
      (scheffe2OptimalDesign 2)).PosDef ∧
    (infoMatrix (fun x : ↥(stdSimplexSet 2) ↦ scheffe2Map 2 x.1)
      (scheffe2OptimalDesign 2)).l2CondNumber =
      scheffe2LambdaMax 2 (scheffe2OptR2 2) / scheffe2LambdaMin 2 (scheffe2OptR2 2) := by
  rw [scheffe2OptimalDesign_def, infoMatrix_scheffe2SymmDesign]
  exact ⟨scheffe2InfoBlockMatrix_posDef (by decide) (scheffe2OptR1_pos 2) (scheffe2OptR2_pos 2)
      (scheffe2OptR1_R2_sum_eq_one 2),
    l2CondNumber_scheffe2InfoBlockMatrix (by decide) (scheffe2OptR1_pos 2)
      (scheffe2OptR2_pos 2) (scheffe2OptR1_R2_sum_eq_one 2)⟩

/-- Global second-order Scheffé $K$-optimality on the full segment `↥(stdSimplexSet 2)`. -/
theorem isLocallyKOptimal_scheffe2OptimalDesign_two :
    IsLocallyKOptimal (fun x : ↥(stdSimplexSet 2) ↦ scheffe2Map 2 x.1)
      (scheffe2OptimalDesign 2) :=
  isLocallyKOptimal_of_rayleigh
    infoMatrix_scheffe2OptimalDesign_two_props.1 infoMatrix_scheffe2OptimalDesign_two_props.2
    (scheffe2UMax_norm (by decide) (scheffe2OptR2_pos 2))
    (scheffe2UMin_norm (by decide) (scheffe2OptR2_pos 2)) fun x ↦
      (rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le (by decide)
        (scheffe2CrossSum_two_le x.2)).1

/-- Uniqueness of the second-order Scheffé $K$-optimal design on `↥(stdSimplexSet 2)`: a discrete
design `ξ` on `↥(stdSimplexSet 2)` is locally $K$-optimal if and only if
`ξ = scheffe2OptimalDesign 2`. -/
theorem isLocallyKOptimal_scheffe2_two_iff (ξ : DiscreteDesign ↥(stdSimplexSet 2)) :
    IsLocallyKOptimal (fun x : ↥(stdSimplexSet 2) ↦ scheffe2Map 2 x.1) ξ ↔
      ξ = scheffe2OptimalDesign 2 := by
  classical
  refine ⟨fun hopt ↦ ?_, fun h ↦ h ▸ isLocallyKOptimal_scheffe2OptimalDesign_two⟩
  obtain ⟨hpos_star, hcond_star⟩ := infoMatrix_scheffe2OptimalDesign_two_props
  have hsupp : (ξ.support : Set ↥(stdSimplexSet 2)) ⊆ scheffe2Lattice 2 :=
    support_subset_of_isLocallyKOptimal_of_rayleigh hpos_star hcond_star
      (scheffe2UMax_norm (by decide) (scheffe2OptR2_pos 2))
      (scheffe2UMin_norm (by decide) (scheffe2OptR2_pos 2))
      (fun x ↦ (rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le (by decide)
        (scheffe2CrossSum_two_le x.2)).1)
      (fun x hx_not ↦ lt_of_le_of_ne
        (rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le (by decide)
          (scheffe2CrossSum_two_le x.2)).1
        (mt (rayleigh_bound_scheffe2OptimalDesign_of_crossSum_le (by decide)
          (scheffe2CrossSum_two_le x.2)).2.mp (mt mem_scheffe2Lattice_two_iff.mpr hx_not)))
      hopt
  have hsum_lat : ∑ z : ↥(scheffe2Lattice 2), ξ z.1 = 1 := by
    rw [← Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
    refine (Finset.sum_subset
      (fun x hx ↦ Finset.mem_image.mpr ⟨⟨x, hsupp hx⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ hx ↦ by simpa [DiscreteDesign.mem_support_iff] using hx)).symm.trans
      ξ.sum_support_eq_one
  let ξ_lat : DiscreteDesign ↥(scheffe2Lattice 2) :=
    DiscreteDesign.finsetComb Finset.univ (fun z : ↥(scheffe2Lattice 2) ↦ ξ z.1)
      (fun z ↦ DiscreteDesign.dirac z) (fun z _ ↦ ξ.apply_nonneg z.1) hsum_lat
  have hmap : ξ_lat.map Subtype.val = ξ := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [DiscreteDesign.map_apply, Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ by
      have hz0 : ξ_lat z = 0 := by simpa [DiscreteDesign.mem_support_iff] using hz
      split_ifs <;> simp [hz0]]
    by_cases hx : x ∈ scheffe2Lattice 2
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [ξ_lat, DiscreteDesign.finsetComb_apply]
      · intro z _ hne
        split_ifs with h
        · exact absurd (Subtype.ext h) hne
        · rfl
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · have hx0 : ξ x = 0 := by by_contra hne; exact hx (hsupp (ξ.mem_support_iff.mpr hne))
      rw [hx0]; exact Finset.sum_eq_zero fun z _ ↦ by
        split_ifs with h
        · exact absurd (h ▸ z.2) hx
        · rfl
  have hopt_lat : IsLocallyKOptimal (fun z : ↥(scheffe2Lattice 2) ↦ scheffe2Map 2 z.1.1) ξ_lat := by
    have hcomp : (fun z : ↥(scheffe2Lattice 2) ↦ scheffe2Map 2 z.1.1) =
        (fun x : ↥(stdSimplexSet 2) ↦ scheffe2Map 2 x.1) ∘ Subtype.val := rfl
    refine ⟨by rw [hcomp, ← infoMatrix_map, hmap]; exact hopt.1, fun η hη ↦ ?_⟩
    have hle := hopt.2 (η.map Subtype.val) (by rw [infoMatrix_map]; exact hη)
    rw [infoMatrix_map] at hle; rwa [hcomp, ← infoMatrix_map, hmap]
  have hlat_eq := (isLocallyKOptimal_scheffe2Lattice_iff 2 ξ_lat).mp hopt_lat
  rw [← hmap, hlat_eq, scheffe2LatticeOptimalDesign_map_val]

end RayleighAndLatticeOptimality

/-! ### 4. Total Vertex and Edge-Midpoint Weights, Monotonicity, Asymptotics, and Table 1 -/

section TotalWeightsAndTable1

/-- Total optimal design weight `q * scheffe2OptR1 q` assigned to the `q` pure-component
vertices. -/
@[expose] noncomputable def scheffe2TotalVertexWeight (q : ℕ) : ℝ := (q : ℝ) * scheffe2OptR1 q

theorem scheffe2TotalVertexWeight_def (q : ℕ) :
    scheffe2TotalVertexWeight q = (q : ℝ) * scheffe2OptR1 q := rfl

/-- Total optimal design weight `C(q, 2) * scheffe2OptR2 q` assigned to the `C(q, 2)` edge
midpoints. -/
@[expose] noncomputable def scheffe2TotalMidpointWeight (q : ℕ) : ℝ :=
  (Fintype.card (PairIdx q) : ℝ) * scheffe2OptR2 q

theorem scheffe2TotalMidpointWeight_def (q : ℕ) :
    scheffe2TotalMidpointWeight q = (Fintype.card (PairIdx q) : ℝ) * scheffe2OptR2 q := rfl

/-- Rational formula `(8 q - 7) / (16 q - 15)` for `scheffe2TotalVertexWeight q` (`q ≥ 1`). -/
theorem scheffe2TotalVertexWeight_eq {q : ℕ} (hq : 1 ≤ q) :
    scheffe2TotalVertexWeight q = (8 * (q : ℝ) - 7) / (16 * (q : ℝ) - 15) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [scheffe2TotalVertexWeight_def, scheffe2OptR1_def, mul_div_assoc', mul_div_mul_left _ _ hq0]

/-- Rational formula `8 (q - 1) / (16 q - 15)` for `scheffe2TotalMidpointWeight q` (`q ≥ 1`). -/
theorem scheffe2TotalMidpointWeight_eq {q : ℕ} (hq : 1 ≤ q) :
    scheffe2TotalMidpointWeight q = 8 * ((q : ℝ) - 1) / (16 * (q : ℝ) - 15) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [scheffe2TotalMidpointWeight_def, scheffe2OptR2_def, card_pairIdx_cast,
    show (q : ℝ) * ((q : ℝ) - 1) / 2 * (16 / ((q : ℝ) * (16 * (q : ℝ) - 15))) =
      ((q : ℝ) * (8 * ((q : ℝ) - 1))) / ((q : ℝ) * (16 * (q : ℝ) - 15)) by ring,
    mul_div_mul_left _ _ hq0]

/-- For `q ≥ 1`, `scheffe2TotalVertexWeight q + scheffe2TotalMidpointWeight q = 1`. -/
theorem scheffe2TotalVertexWeight_add_scheffe2TotalMidpointWeight {q : ℕ} (hq : 1 ≤ q) :
    scheffe2TotalVertexWeight q + scheffe2TotalMidpointWeight q = 1 :=
  let _ : NeZero q := ⟨by omega⟩; scheffe2OptR1_R2_sum_eq_one q

/-- `scheffe2TotalVertexWeight` is strictly decreasing on `{q : ℕ | 1 ≤ q}`. -/
theorem scheffe2TotalVertexWeight_strictAnti {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hlt : q₁ < q₂) :
    scheffe2TotalVertexWeight q₂ < scheffe2TotalVertexWeight q₁ := by
  have hq₂ : 1 ≤ q₂ := by omega
  have h1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have h12 : (q₁ : ℝ) < q₂ := by exact_mod_cast hlt
  have hd1 : 0 < 16 * (q₁ : ℝ) - 15 := by linarith
  have hd2 : 0 < 16 * (q₂ : ℝ) - 15 := by linarith
  rw [scheffe2TotalVertexWeight_eq hq₁, scheffe2TotalVertexWeight_eq hq₂, div_lt_div_iff₀ hd2 hd1]
  nlinarith

/-- `scheffe2TotalMidpointWeight` is strictly increasing on `{q : ℕ | 1 ≤ q}`. -/
theorem scheffe2TotalMidpointWeight_strictMono {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hlt : q₁ < q₂) :
    scheffe2TotalMidpointWeight q₁ < scheffe2TotalMidpointWeight q₂ := by
  have h1 := scheffe2TotalVertexWeight_add_scheffe2TotalMidpointWeight hq₁
  have h2 := scheffe2TotalVertexWeight_add_scheffe2TotalMidpointWeight (by omega : 1 ≤ q₂)
  linarith [scheffe2TotalVertexWeight_strictAnti hq₁ hlt]

/-- As `q → ∞`, the total optimal vertex weight converges to `1 / 2`. -/
theorem tendsto_scheffe2TotalVertexWeight :
    Filter.Tendsto scheffe2TotalVertexWeight Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 1 (Nat.ceil (1 / (32 * ε) + 2)), fun q hq ↦ ?_⟩
  have hq1 : 1 ≤ q := le_trans (le_max_left _ _) hq
  have hceil : 1 / (32 * ε) + 2 ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hq)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hd : 0 < 16 * (q : ℝ) - 15 := by linarith
  have hdiff : (8 * (q : ℝ) - 7) / (16 * (q : ℝ) - 15) - 1 / 2 =
      1 / (2 * (16 * (q : ℝ) - 15)) := by
    rw [div_sub_div _ _ hd.ne' two_ne_zero,
      div_eq_div_iff (mul_ne_zero hd.ne' two_ne_zero) (by positivity)]; ring
  rw [scheffe2TotalVertexWeight_eq hq1, Real.dist_eq, hdiff, abs_of_pos (by positivity),
    div_lt_iff₀ (by positivity)]
  have hsub : 1 / (32 * ε) < (q : ℝ) - 1 := by linarith
  have hmul := (div_lt_iff₀ (by positivity : 0 < 32 * ε)).mp hsub
  linarith [show 2 * (16 * (q : ℝ) - 15) * ε = ((q : ℝ) - 1) * (32 * ε) + 2 * ε by ring, hε]

/-- As `q → ∞`, the total optimal edge-midpoint weight converges to `1 / 2`. -/
theorem tendsto_scheffe2TotalMidpointWeight :
    Filter.Tendsto scheffe2TotalMidpointWeight Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_scheffe2TotalVertexWeight ε hε
  refine ⟨max 1 N, fun q hq ↦ ?_⟩
  have hsum :=
    scheffe2TotalVertexWeight_add_scheffe2TotalMidpointWeight (le_trans (le_max_left _ _) hq)
  rw [Real.dist_eq, show scheffe2TotalMidpointWeight q - 1 / 2 =
    -(scheffe2TotalVertexWeight q - 1 / 2) by linarith, abs_neg, ← Real.dist_eq]
  exact hN q (le_trans (le_max_right _ _) hq)

/-- Exact rational row summary for Table 1 (`template.tex`, lines 464–484) at component
count `q`. -/
def Scheffe2Table1Row (q : ℕ) (r₁ r₂ tot₁ tot₂ : ℝ) (n₂ totN : ℕ) : Prop :=
  scheffe2OptR1 q = r₁ ∧ scheffe2OptR2 q = r₂ ∧
    scheffe2TotalVertexWeight q = tot₁ ∧ scheffe2TotalMidpointWeight q = tot₂ ∧
    Fintype.card (PairIdx q) = n₂ ∧ Fintype.card (Scheffe2Idx q) = totN

theorem scheffe2Table1Row_def (q : ℕ) (r₁ r₂ tot₁ tot₂ : ℝ) (n₂ totN : ℕ) :
    Scheffe2Table1Row q r₁ r₂ tot₁ tot₂ n₂ totN ↔
      scheffe2OptR1 q = r₁ ∧ scheffe2OptR2 q = r₂ ∧
        scheffe2TotalVertexWeight q = tot₁ ∧ scheffe2TotalMidpointWeight q = tot₂ ∧
        Fintype.card (PairIdx q) = n₂ ∧ Fintype.card (Scheffe2Idx q) = totN := Iff.rfl

private lemma scheffe2Table1Row_of_eq {q : ℕ} (hq : 1 ≤ q) {r₁ r₂ tot₁ tot₂ : ℝ} {n₂ totN : ℕ}
    (hr₁ : (8 * (q : ℝ) - 7) / ((q : ℝ) * (16 * (q : ℝ) - 15)) = r₁)
    (hr₂ : 16 / ((q : ℝ) * (16 * (q : ℝ) - 15)) = r₂)
    (ht₁ : (8 * (q : ℝ) - 7) / (16 * (q : ℝ) - 15) = tot₁)
    (ht₂ : 8 * ((q : ℝ) - 1) / (16 * (q : ℝ) - 15) = tot₂)
    (hn₂ : q * (q - 1) / 2 = n₂) (htot : q * (q + 1) / 2 = totN) :
    Scheffe2Table1Row q r₁ r₂ tot₁ tot₂ n₂ totN := by
  rw [scheffe2Table1Row_def, scheffe2OptR1_def, scheffe2OptR2_def,
    scheffe2TotalVertexWeight_eq hq, scheffe2TotalMidpointWeight_eq hq,
    card_pairIdx, card_scheffe2Idx]
  exact ⟨hr₁, hr₂, ht₁, ht₂, hn₂, htot⟩

/-- Exact rational entries of Table 1 (`template.tex`, lines 464–484) for `q = 3, …, 10`. -/
theorem scheffe2Table1_values :
    Scheffe2Table1Row 3 (17 / 99) (16 / 99) (17 / 33) (16 / 33) 3 6 ∧
    Scheffe2Table1Row 4 (25 / 196) (4 / 49) (25 / 49) (24 / 49) 6 10 ∧
    Scheffe2Table1Row 5 (33 / 325) (16 / 325) (33 / 65) (32 / 65) 10 15 ∧
    Scheffe2Table1Row 6 (41 / 486) (8 / 243) (41 / 81) (40 / 81) 15 21 ∧
    Scheffe2Table1Row 7 (7 / 97) (16 / 679) (49 / 97) (48 / 97) 21 28 ∧
    Scheffe2Table1Row 8 (57 / 904) (2 / 113) (57 / 113) (56 / 113) 28 36 ∧
    Scheffe2Table1Row 9 (65 / 1161) (16 / 1161) (65 / 129) (64 / 129) 36 45 ∧
    Scheffe2Table1Row 10 (73 / 1450) (8 / 725) (73 / 145) (72 / 145) 45 55 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (apply scheffe2Table1Row_of_eq <;> first | decide | norm_num)

end TotalWeightsAndTable1

/-! ### 5. Three-Component Equilateral Triangle Example (`q = 3`) -/

section TriangleExample

/-- Explicit support coordinates and weights for `scheffe2OptimalDesign 3` on the equilateral
triangle `↥(stdSimplexSet 3)`: the vertices `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` receive weight
`17 / 99`, and the edge midpoints `(1/2, 1/2, 0)`, `(1/2, 0, 1/2)`, `(0, 1/2, 1/2)` receive weight
`16 / 99`. -/
theorem scheffe2OptimalDesign_three_weights :
    (simplexVertex 3 0).1 = ![(1 : ℝ), 0, 0] ∧ (simplexVertex 3 1).1 = ![(0 : ℝ), 1, 0] ∧
      (simplexVertex 3 2).1 = ![(0 : ℝ), 0, 1] ∧
      (simplexMidpoint 3 ⟨(0, 1), by decide⟩).1 = ![(1 / 2 : ℝ), 1 / 2, 0] ∧
      (simplexMidpoint 3 ⟨(0, 2), by decide⟩).1 = ![(1 / 2 : ℝ), 0, 1 / 2] ∧
      (simplexMidpoint 3 ⟨(1, 2), by decide⟩).1 = ![(0 : ℝ), 1 / 2, 1 / 2] ∧
      (∀ i : Fin 3, scheffe2OptimalDesign 3 (simplexVertex 3 i) = 17 / 99) ∧
      (∀ p : PairIdx 3, scheffe2OptimalDesign 3 (simplexMidpoint 3 p) = 16 / 99) ∧
      ((scheffe2OptimalDesign 3).support : Set ↥(stdSimplexSet 3)) = scheffe2Lattice 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ ?_, fun p ↦ ?_, scheffe2OptimalDesign_support 3⟩ <;>
    try (ext j; fin_cases j <;> simp)
  · rw [scheffe2OptimalDesign_apply_simplexVertex, scheffe2OptR1_def]; norm_num
  · rw [scheffe2OptimalDesign_apply_simplexMidpoint, scheffe2OptR2_def]; norm_num

/-- For the three-component second-order Scheffé model on `↥(scheffe2Lattice 3)`,
`scheffe2LatticeOptimalDesign 3` has optimal condition number `(√17 + 4) / (√17 - 4)` and is the
unique locally $K$-optimal design on the `{3, 2}`-lattice. -/
theorem isLocallyKOptimal_scheffe2OptimalDesign_three_on_lattice :
    (infoMatrix (fun x : ↥(scheffe2Lattice 3) ↦ scheffe2Map 3 x.1.1)
        (scheffe2LatticeOptimalDesign 3)).l2CondNumber =
        (Real.sqrt 17 + 4) / (Real.sqrt 17 - 4) ∧
      IsLocallyKOptimal (fun x : ↥(scheffe2Lattice 3) ↦ scheffe2Map 3 x.1.1)
        (scheffe2LatticeOptimalDesign 3) ∧
      ∀ ξ : DiscreteDesign ↥(scheffe2Lattice 3),
        IsLocallyKOptimal (fun x : ↥(scheffe2Lattice 3) ↦ scheffe2Map 3 x.1.1) ξ ↔
          ξ = scheffe2LatticeOptimalDesign 3 := by
  refine ⟨?_, isLocallyKOptimal_scheffe2LatticeOptimalDesign 3,
    isLocallyKOptimal_scheffe2Lattice_iff 3⟩
  rw [infoMatrix_scheffe2LatticeOptimalDesign,
    l2CondNumber_scheffe2InfoBlockMatrix_opt_eq (by decide),
    show (8 * ((3 : ℕ) : ℝ) - 7) = 17 by norm_num,
    show (8 * (((3 : ℕ) : ℝ) - 1)) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

end TriangleExample

end Papers.arxiv_2210_07922
