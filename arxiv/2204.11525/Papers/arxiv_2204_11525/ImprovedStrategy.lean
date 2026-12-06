module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11525.TsaknakisSpirakis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Improved Strategy-Construction Phase and `(1/3 + δ)`-Nash Guarantee

This module formalizes all lemmas and the full case analysis of Section 4 of
*A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games*
(`arXiv:2204.11525`, `main.tex:369–723`).

## Main results

* `lemma_rwz_bound`, `corollary_vvar_rvar_bounds`: Lemma `lem:rwz-bound` (`main.tex:437–447`)
  and Corollary `cor:vvar-rvar-bounds` (`main.tex:449–455`).
* `lemma_stationary_bounds`, `lemma_stationary_hatm_1`, `lemma_stationary_hatm2`:
  Subsection 4.1 regret bounds (`main.tex:462–489`).
* `lemma_case4_1_payoffs`, `lemma_case4_1_approx_nash`: Subsection 4.2 Case 4.1 lemmas
  (`main.tex:495–524`).
* `lemma_regrets_w_yHat`, `lemma_bound_w_mix_yHat_z`, `lemma_4_2_approx`, `lemma_4_2`:
  Subsection 4.3 Case 4.2 lemmas (`main.tex:530–723`), proved both for exact `δ`-stationary
  points (`ρ = 0`) and `ρ`-approximate dual best responses (`ρ ≤ 1/12`).
* `improved_strategy_construction_approx`, `improved_strategy_construction_exact`:
  full Cases 1–5 correctness of the Improved Strategy-construction Phase (`main.tex:379–427`),
  deriving Case 5 by player-swap symmetry (`StationaryDualData.swap`).
* `nonvacuity_stationaryDualData`: unconditional non-degenerate witness showing the hypotheses
  of the main theorems are jointly inhabited on a nontrivial normalized bimatrix game.
* `counterexample_TS_lambda_mu_bound_game`: genuine `2 × 2` normalized-game counterexample to
  the literal Lemma `lem:TS-lambda-mu-bound` (`main.tex:323–326`) without `λ > 0, μ > 0`.
-/

public section

open Finset Matrix Cslib.GameTheory

namespace Papers.arxiv_2204_11525

section Case4Basic

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

omit [Nonempty N] in
/-- In Case 4, `t_r ≥ 0` because `ŵ` is a best response against `ŷ` (`main.tex:390–391`). -/
theorem tRow_nonneg {G : BimatrixGame M N} {w wHat : M → ℝ} {y_s z : N → ℝ}
    (hw : IsMixedStrategy w) (hwHat : G.IsBestResponse₁ wHat (yHat y_s z)) :
    0 ≤ tRow G w wHat y_s z := by
  rw [tRow_eq, isBestResponse₁_payoff₁_eq_maxRowPayoff hwHat]
  linarith [payoff₁_le_maxRowPayoff G hw (yHat y_s z)]

omit [Nonempty N] in
/-- Lower bound `v_r ≥ -ρ` whenever `w` is a `ρ`-approximate best response against `y_s`
(in particular `v_r ≥ 0` for `ρ = 0`). -/
theorem neg_le_vRow {G : BimatrixGame M N} {w wHat : M → ℝ} {y_s : N → ℝ} {ρ : ℝ}
    (hw_br : rowRegret G w y_s ≤ ρ) (hwHat : IsMixedStrategy wHat) :
    -ρ ≤ vRow G w wHat y_s := by
  rw [vRow_eq]
  rw [rowRegret_eq] at hw_br
  linarith [payoff₁_le_maxRowPayoff G hwHat y_s]

omit [Nonempty M] [Nonempty N] in
/-- **Lemma `lem:rwz-bound` (`main.tex:437–447`)**:
`R(ŵ, z) ≥ λ + v_r + 2 * t_r`. -/
theorem lemma_rwz_bound {G : BimatrixGame M N} (hG : IsNormalized G)
    {x_s w wHat : M → ℝ} {y_s z : N → ℝ}
    (hx_s : IsMixedStrategy x_s) (hy_s : IsMixedStrategy y_s)
    (hw : IsMixedStrategy w) (hz : IsMixedStrategy z) :
    lambdaParam G x_s w z + vRow G w wHat y_s + 2 * tRow G w wHat y_s z ≤
      G.payoff₁ wHat z := by
  obtain ⟨-, -, hlamR, -⟩ := fact_lambda_mu_bounds hG hx_s hy_s hw hz
  have h1 : G.payoff₁ wHat (yHat y_s z) = (1 / 2) * G.payoff₁ wHat y_s +
      (1 / 2) * G.payoff₁ wHat z := by
    rw [yHat_eq, payoff₁_mix_right]; ring
  have h2 : G.payoff₁ w (yHat y_s z) = (1 / 2) * G.payoff₁ w y_s +
      (1 / 2) * G.payoff₁ w z := by
    rw [yHat_eq, payoff₁_mix_right]; ring
  rw [tRow_eq, vRow_eq, h1, h2]
  linarith

omit [Nonempty M] [Nonempty N] in
/-- **Corollary `cor:vvar-rvar-bounds` (`main.tex:449–455`)**:
`v_r ≤ 1 - λ - 2 * t_r`, equivalently `t_r ≤ (1 - λ - v_r) / 2`. -/
theorem corollary_vvar_rvar_bounds {G : BimatrixGame M N} (hG : IsNormalized G)
    {x_s w wHat : M → ℝ} {y_s z : N → ℝ}
    (hx_s : IsMixedStrategy x_s) (hy_s : IsMixedStrategy y_s)
    (hw : IsMixedStrategy w) (hz : IsMixedStrategy z) (hwHat : IsMixedStrategy wHat) :
    vRow G w wHat y_s ≤ 1 - lambdaParam G x_s w z - 2 * tRow G w wHat y_s z ∧
      tRow G w wHat y_s z ≤ (1 - lambdaParam G x_s w z - vRow G w wHat y_s) / 2 := by
  have hrwz := lemma_rwz_bound hG (wHat := wHat) hx_s hy_s hw hz
  have hle1 := payoff₁_le_one hG hwHat hz
  exact ⟨by linarith, by linarith⟩

end Case4Basic

section StationaryBounds

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

/-- **Lemma `lem:stationary_bounds` (`main.tex:462–468`)**:
`g(x_s, y_s) ≤ min {P * λ, (1 - P) * μ, P * v_r + (1 - P) * μ̂} + δ`. -/
theorem lemma_stationary_bounds {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ} (hwHat : IsMixedStrategy wHat) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let vr := vRow G D.w wHat D.y_s
    let mh := muHat G wHat D.y_s D.z
    maxRegret G D.x_s D.y_s ≤
      min (min (D.P * lam) ((1 - D.P) * mu)) (D.P * vr + (1 - D.P) * mh) + δ := by
  intro lam mu vr mh
  have h12 := maxRegret_le_min_mul_add D
  have h3 : maxRegret G D.x_s D.y_s ≤ D.P * vr + (1 - D.P) * mh + δ := by
    have hb := D.bound wHat D.y_s hwHat D.hy_s
    dsimp only [vr, mh]
    rw [vRow_eq, muHat_eq]
    linarith
  rw [← min_add_add_right]
  exact le_min h12 h3

/-- **Lemma `lem:stationary_hatm_1` (`main.tex:471–479`)**:
For any `StationaryDualData G δ ρ` with `λ > 1/2` and `μ̂ ≥ v_r`,
`g(x_s, y_s) ≤ (μ̂ * λ) / (λ + μ̂ - v_r) + δ`. -/
theorem lemma_stationary_hatm_1 {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hlam : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hge : vRow G D.w wHat D.y_s ≤ muHat G wHat D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let vr := vRow G D.w wHat D.y_s
    let mh := muHat G wHat D.y_s D.z
    maxRegret G D.x_s D.y_s ≤ (mh * lam) / (lam + mh - vr) + δ := by
  intro lam vr mh
  have htr : 0 ≤ tRow G D.w wHat D.y_s D.z := tRow_nonneg D.hw hwHat
  have hcor := (corollary_vvar_rvar_bounds hG D.hx_s D.hy_s D.hw D.hz hwHat.isMixedStrategy).1
  have : vr < lam := by linarith
  have hden : 0 < lam + mh - vr := by linarith
  have hsb := lemma_stationary_bounds D hwHat.isMixedStrategy
  have hb1 : maxRegret G D.x_s D.y_s ≤ D.P * lam + δ := by
    linarith [min_le_left (min (D.P * lam) ((1 - D.P) * muParam G D.w D.y_s D.z))
      (D.P * vr + (1 - D.P) * mh), min_le_left (D.P * lam) ((1 - D.P) * muParam G D.w D.y_s D.z)]
  have hb3 : maxRegret G D.x_s D.y_s ≤ D.P * vr + (1 - D.P) * mh + δ := by
    linarith [min_le_right (min (D.P * lam) ((1 - D.P) * muParam G D.w D.y_s D.z))
      (D.P * vr + (1 - D.P) * mh)]
  let P' : ℝ := mh / (lam + mh - vr)
  rcases le_total D.P P' with hP | hP
  · have hmul : D.P * lam ≤ P' * lam := mul_le_mul_of_nonneg_right hP (by linarith)
    have heq : P' * lam = (mh * lam) / (lam + mh - vr) := by dsimp only [P']; ring
    linarith
  · have h1 : D.P * vr + (1 - D.P) * mh ≤ P' * vr + (1 - P') * mh := by
      have : (P' * vr + (1 - P') * mh) - (D.P * vr + (1 - D.P) * mh) =
          (D.P - P') * (mh - vr) := by ring
      have hnn : 0 ≤ (D.P - P') * (mh - vr) := mul_nonneg (by linarith) (by linarith)
      linarith
    have heq : P' * vr + (1 - P') * mh = (mh * lam) / (lam + mh - vr) := by
      dsimp only [P']; field_simp [hden.ne']; ring
    linarith

/-- **Lemma `lem:stationary_hatm2` (`main.tex:481–489`)**:
For any `StationaryDualData G δ ρ` with `λ > 1/2`, `μ > 2/3`, and `μ̂ < v_r`,
`g(x_s, y_s) ≤ (v_r * μ) / (μ - μ̂ + v_r) + δ`. -/
theorem lemma_stationary_hatm2 {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hlam : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hmu : 2 / 3 < muParam G D.w D.y_s D.z)
    (hlt : muHat G wHat D.y_s D.z < vRow G D.w wHat D.y_s) :
    let mu := muParam G D.w D.y_s D.z
    let vr := vRow G D.w wHat D.y_s
    let mh := muHat G wHat D.y_s D.z
    maxRegret G D.x_s D.y_s ≤ (vr * mu) / (mu - mh + vr) + δ := by
  intro mu vr mh
  have htr : 0 ≤ tRow G D.w wHat D.y_s D.z := tRow_nonneg D.hw hwHat
  have hcor := (corollary_vvar_rvar_bounds hG D.hx_s D.hy_s D.hw D.hz hwHat.isMixedStrategy).1
  have : vr < mu := by linarith
  have hden : 0 < mu - mh + vr := by linarith
  have hsb := lemma_stationary_bounds D hwHat.isMixedStrategy
  have hb2 : maxRegret G D.x_s D.y_s ≤ (1 - D.P) * mu + δ := by
    have hm1 := min_le_left (min (D.P * lambdaParam G D.x_s D.w D.z) ((1 - D.P) * mu))
      (D.P * vr + (1 - D.P) * mh)
    have hm2 := min_le_right (D.P * lambdaParam G D.x_s D.w D.z) ((1 - D.P) * mu)
    linarith
  have hb3 : maxRegret G D.x_s D.y_s ≤ D.P * vr + (1 - D.P) * mh + δ := by
    linarith [min_le_right (min (D.P * lambdaParam G D.x_s D.w D.z) ((1 - D.P) * mu))
      (D.P * vr + (1 - D.P) * mh)]
  let P' : ℝ := (mu - mh) / (mu - mh + vr)
  rcases le_total D.P P' with hP | hP
  · have h1 : D.P * vr + (1 - D.P) * mh ≤ P' * vr + (1 - P') * mh := by
      have : (P' * vr + (1 - P') * mh) - (D.P * vr + (1 - D.P) * mh) =
          (P' - D.P) * (vr - mh) := by ring
      have hnn : 0 ≤ (P' - D.P) * (vr - mh) := mul_nonneg (by linarith) (by linarith)
      linarith
    have heq : P' * vr + (1 - P') * mh = (vr * mu) / (mu - mh + vr) := by
      dsimp only [P']; field_simp [hden.ne']; ring
    linarith
  · have hmul : (1 - D.P) * mu ≤ (1 - P') * mu :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have heq : (1 - P') * mu = (vr * mu) / (mu - mh + vr) := by
      dsimp only [P']; field_simp [hden.ne']; ring
    linarith

end StationaryBounds

section Case4_1

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

/-- **Lemma 9 (Case 4.1 payoff bound, `main.tex:495–517`)**:
If `λ < μ`, `v_r + t_r ≥ (μ - λ) / 2`, and `μ̂ ≥ μ - v_r - t_r`, then
`p = (2(v_r + t_r) - (μ - λ)) / (2(v_r + t_r)) ∈ [0, 1]` and at `(p w + (1 - p) ŵ, z)`
both players obtain payoff at least `(λ + μ) / 2`. -/
theorem lemma_case4_1_payoffs {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hlam_lt_mu : lambdaParam G D.x_s D.w D.z < muParam G D.w D.y_s D.z)
    (hvt : (muParam G D.w D.y_s D.z - lambdaParam G D.x_s D.w D.z) / 2 ≤
      vRow G D.w wHat D.y_s + tRow G D.w wHat D.y_s D.z)
    (hmh : muParam G D.w D.y_s D.z - vRow G D.w wHat D.y_s - tRow G D.w wHat D.y_s D.z ≤
      muHat G wHat D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let vr := vRow G D.w wHat D.y_s
    let tr := tRow G D.w wHat D.y_s D.z
    let p := pCase41 lam mu vr tr
    0 ≤ p ∧ p ≤ 1 ∧
      (lam + mu) / 2 ≤ G.payoff₁ (mix p D.w wHat) D.z ∧
      (lam + mu) / 2 ≤ G.payoff₂ (mix p D.w wHat) D.z := by
  intro lam mu vr tr p
  have hden : 0 < 2 * (vr + tr) := by linarith
  have hp0 : 0 ≤ p := by dsimp only [p]; rw [pCase41_eq]; exact div_nonneg (by linarith) hden.le
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [pCase41_eq]; exact (div_le_one hden).2 (by linarith)
  have h1p : 1 - p = (mu - lam) / (2 * (vr + tr)) := by
    dsimp only [p]; rw [pCase41_eq, eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']; ring
  have h1p_mul : (1 - p) * (vr + tr) = (mu - lam) / 2 := by
    have hvrt : vr + tr ≠ 0 := by linarith
    rw [h1p, div_mul_eq_mul_div, mul_div_mul_right _ _ hvrt]
  have htr : 0 ≤ tr := tRow_nonneg D.hw hwHat
  obtain ⟨-, -, hlamR, hmuC⟩ := fact_lambda_mu_bounds hG D.hx_s D.hy_s D.hw D.hz
  have hrwz := lemma_rwz_bound hG (wHat := wHat) D.hx_s D.hy_s D.hw D.hz
  have hmh_le : muHat G wHat D.y_s D.z ≤ G.payoff₂ wHat D.z := by
    rw [muHat_eq]
    linarith [payoff₂_nonneg hG hwHat.isMixedStrategy D.hy_s]
  refine ⟨hp0, hp1, ?_, ?_⟩
  · rw [payoff₁_mix_left]
    have : 0 ≤ 1 - p := by linarith
    have hstep1 : p * lam + (1 - p) * (lam + vr + tr) ≤
        p * G.payoff₁ D.w D.z + (1 - p) * G.payoff₁ wHat D.z := by
      nlinarith
    have : p * lam + (1 - p) * (lam + vr + tr) = (lam + mu) / 2 := by
      linarith
    linarith
  · rw [payoff₂_mix_left]
    have : 0 ≤ 1 - p := by linarith
    have hstep1 : p * mu + (1 - p) * (mu - vr - tr) ≤
        p * G.payoff₂ D.w D.z + (1 - p) * G.payoff₂ wHat D.z := by
      nlinarith
    have : p * mu + (1 - p) * (mu - vr - tr) = (lam + mu) / 2 := by
      linarith
    linarith

/-- **Lemma 10 (Case 4.1 equilibrium guarantee, `main.tex:519–524`)**:
If `p ∈ [0, 1]` yields payoff at least `(λ + μ) / 2` for both players at `(p w + (1 - p) ŵ, z)`
(with `λ > 0, μ > 0`), then either `(x_s, y_s)` is a `(1/3 + δ)`-NE or `(p w + (1 - p) ŵ, z)`
is a `1/3`-NE. -/
theorem lemma_case4_1_approx_nash {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ} (hwHat : IsMixedStrategy wHat)
    (hlam : 0 < lambdaParam G D.x_s D.w D.z) (hmu : 0 < muParam G D.w D.y_s D.z)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hR : (lambdaParam G D.x_s D.w D.z + muParam G D.w D.y_s D.z) / 2 ≤
      G.payoff₁ (mix p D.w wHat) D.z)
    (hC : (lambdaParam G D.x_s D.w D.z + muParam G D.w D.y_s D.z) / 2 ≤
      G.payoff₂ (mix p D.w wHat) D.z) :
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G (1 / 3) (mix p D.w wHat) D.z := by
  let lam := lambdaParam G D.x_s D.w D.z
  let mu := muParam G D.w D.y_s D.z
  rcases le_or_gt (lam + mu) (4 / 3) with hle | hgt
  · left
    obtain ⟨h1, h2, h3⟩ := lemma_TS_lambda_mu_bound D hlam hmu
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
  · right
    have hmix : IsMixedStrategy (mix p D.w wHat) := isMixedStrategy_mix hp0 hp1 D.hw hwHat
    refine isApproxNash_iff.2 ⟨hmix, D.hz, ?_⟩
    rw [maxRegret_eq]
    refine max_le ?_ ?_
    · linarith [rowRegret_le_one_sub_payoff₁ hG (mix p D.w wHat) D.hz]
    · linarith [colRegret_le_one_sub_payoff₂ hG hmix D.z]

end Case4_1

section Case4_2

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

/-- **Lemma 11 (`regrets of strategy profile`, `main.tex:530–538`)**:
At `(w, ŷ)`, the row player's regret equals `t_r` and the column player's regret is at most
`1 - μ / 2`. -/
theorem lemma_regrets_w_yHat {G : BimatrixGame M N} (hG : IsNormalized G)
    {w wHat : M → ℝ} {y_s z : N → ℝ}
    (hy_s : IsMixedStrategy y_s) (hw : IsMixedStrategy w) (_hz : IsMixedStrategy z)
    (hwHat : G.IsBestResponse₁ wHat (yHat y_s z)) :
    rowRegret G w (yHat y_s z) = tRow G w wHat y_s z ∧
      colRegret G w (yHat y_s z) ≤ 1 - muParam G w y_s z / 2 := by
  refine ⟨?_, ?_⟩
  · rw [rowRegret_eq, tRow_eq, isBestResponse₁_payoff₁_eq_maxRowPayoff hwHat]
  · have hpay : G.payoff₂ w (yHat y_s z) = (1 / 2) * G.payoff₂ w y_s +
        (1 / 2) * G.payoff₂ w z := by
      rw [yHat_eq, payoff₂_mix_right]; ring
    have hnn : 0 ≤ G.payoff₂ w y_s := payoff₂_nonneg hG hw hy_s
    have hmu : muParam G w y_s z ≤ G.payoff₂ w z := by
      rw [muParam_eq]; linarith
    have hreg := colRegret_le_one_sub_payoff₂ hG hw (yHat y_s z)
    linarith

/-- **Lemma 12 (`bound at (wbf,(1-p)y'+pz)`, `main.tex:541–569`)**:
With `q = (1 - μ/2 - t_r) / (1 + μ/2 - λ - t_r)`, under `λ > 1/2`, `λ < μ`, and
`0 ≤ ρ ≤ 1/12` (`v_r ≥ -ρ`), `q ∈ (0, 1)` and both players' regrets at
`(w, (1 - q) ŷ + q z)` are bounded by
`q * (1 - λ) + (1 - q) * t_r = (1 - μ/2 - t_r - λ + μ * λ / 2 + μ * t_r) / (1 + μ/2 - λ - t_r)`. -/
theorem lemma_bound_w_mix_yHat_z {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (hlam : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_lt_mu : lambdaParam G D.x_s D.w D.z < muParam G D.w D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let tr := tRow G D.w wHat D.y_s D.z
    let q := qCase42 lam mu tr
    1 / 5 < 1 + mu / 2 - lam - tr ∧
      0 ≤ q ∧ q ≤ 1 ∧
      maxRegret G D.w (mix (1 - q) (yHat D.y_s D.z) D.z) ≤ q * (1 - lam) + (1 - q) * tr ∧
      q * (1 - lam) + (1 - q) * tr =
        (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) / (1 + mu / 2 - lam - tr) := by
  intro lam mu tr q
  obtain ⟨-, hmu1, hlamR, hmuC⟩ := fact_lambda_mu_bounds hG D.hx_s D.hy_s D.hw D.hz
  have hvr_ge : -ρ ≤ vRow G D.w wHat D.y_s := neg_le_vRow D.hw_br hwHat.isMixedStrategy
  have htr_le := (corollary_vvar_rvar_bounds hG D.hx_s D.hy_s D.hw D.hz hwHat.isMixedStrategy).2
  have : tr ≤ (1 - lam + ρ) / 2 := by linarith
  have : 1 / 5 < 1 - mu / 2 - tr := by linarith
  have hden_pos : 1 / 5 < 1 + mu / 2 - lam - tr := by linarith
  have hden0 : 0 < 1 + mu / 2 - lam - tr := by linarith
  have hq0 : 0 ≤ q := by dsimp only [q]; rw [qCase42_eq]; exact div_nonneg (by linarith) hden0.le
  have hq1 : q ≤ 1 := by dsimp only [q]; rw [qCase42_eq]; exact (div_le_one hden0).2 (by linarith)
  have h1q : 1 - q = (mu - lam) / (1 + mu / 2 - lam - tr) := by
    dsimp only [q]
    rw [qCase42_eq, eq_div_iff hden0.ne', sub_mul, div_mul_cancel₀ _ hden0.ne']
    ring
  have hrow_eq : q * (1 - lam) + (1 - q) * tr =
      (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) / (1 + mu / 2 - lam - tr) := by
    rw [h1q]; dsimp only [q]; rw [qCase42_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    congr 1; ring
  have hcol_eq : (1 - q) * (1 - mu / 2) + q * (1 - mu) =
      (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) / (1 + mu / 2 - lam - tr) := by
    rw [h1q]; dsimp only [q]; rw [qCase42_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    congr 1; ring
  obtain ⟨hreg_r, hreg_c⟩ := lemma_regrets_w_yHat hG D.hy_s D.hw D.hz hwHat
  refine ⟨hden_pos, hq0, hq1, ?_, hrow_eq⟩
  rw [maxRegret_eq]
  refine max_le ?_ ?_
  · have hmix := rowRegret_mix_right_le G (sub_nonneg.2 hq1) (by linarith) D.w (yHat D.y_s D.z) D.z
    rw [sub_sub_cancel, hreg_r] at hmix
    have hrz : rowRegret G D.w D.z ≤ 1 - lam := by
      linarith [rowRegret_le_one_sub_payoff₁ hG D.w D.hz, hlamR]
    nlinarith
  · have hmix := colRegret_mix_right G (1 - q) D.w (yHat D.y_s D.z) D.z
    rw [sub_sub_cancel] at hmix
    have hcz : colRegret G D.w D.z ≤ 1 - mu := by
      linarith [colRegret_le_one_sub_payoff₂ hG D.hw D.z, hmuC]
    have : 0 ≤ 1 - q := by linarith
    have hcol_ub : colRegret G D.w (mix (1 - q) (yHat D.y_s D.z) D.z) ≤
        (1 - q) * (1 - mu / 2) + q * (1 - mu) := by nlinarith
    linarith

/-- Column mixed strategy used in Lemma `lem:4.2` (`(1 - q) ŷ + q z`). -/
private noncomputable def case42ColMix {δ ρ : ℝ} (G : BimatrixGame M N)
    (D : StationaryDualData G δ ρ) (wHat : M → ℝ) : N → ℝ :=
  let lam := lambdaParam G D.x_s D.w D.z
  let mu := muParam G D.w D.y_s D.z
  let tr := tRow G D.w wHat D.y_s D.z
  mix (1 - qCase42 lam mu tr) (yHat D.y_s D.z) D.z

/-- Common reduction for Subcases 4.2(i)–(iii): either `(x_s, y_s)` is already a `(1/3 + δ)`-NE,
or `λ + μ < 3 λ μ`, `1/5 < 1 + μ/2 - λ - t_r`, and bounding the rational regret expression yields
`IsApproxNash G ε D.w (case42ColMix G D wHat)`. -/
private lemma case42_or_stationary {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ ε : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z)
    (hbound :
      1 / 3 + δ < maxRegret G D.x_s D.y_s →
      1 / 5 < 1 + muParam G D.w D.y_s D.z / 2 - lambdaParam G D.x_s D.w D.z -
        tRow G D.w wHat D.y_s D.z →
      lambdaParam G D.x_s D.w D.z + muParam G D.w D.y_s D.z <
        3 * (lambdaParam G D.x_s D.w D.z * muParam G D.w D.y_s D.z) →
      (1 - muParam G D.w D.y_s D.z / 2 - tRow G D.w wHat D.y_s D.z -
          lambdaParam G D.x_s D.w D.z +
          muParam G D.w D.y_s D.z * lambdaParam G D.x_s D.w D.z / 2 +
          muParam G D.w D.y_s D.z * tRow G D.w wHat D.y_s D.z) /
        (1 + muParam G D.w D.y_s D.z / 2 - lambdaParam G D.x_s D.w D.z -
          tRow G D.w wHat D.y_s D.z) ≤ ε) :
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G ε D.w (case42ColMix G D wHat) := by
  have hlam_lt_mu : lambdaParam G D.x_s D.w D.z < muParam G D.w D.y_s D.z := by linarith
  obtain ⟨hden_gt, hq0, hq1, hreg_le, hreg_eq⟩ :=
    lemma_bound_w_mix_yHat_z hG D hwHat hρ0 hρ1 hlam_lo hlam_lt_mu
  by_cases hstat : maxRegret G D.x_s D.y_s ≤ 1 / 3 + δ
  · exact .inl (isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, hstat⟩)
  · right
    push Not at hstat
    obtain ⟨h1, h2, -⟩ := lemma_TS_lambda_mu_bound D (by linarith) (by linarith)
    have hlm : 1 / 3 < (lambdaParam G D.x_s D.w D.z * muParam G D.w D.y_s D.z) /
        (lambdaParam G D.x_s D.w D.z + muParam G D.w D.y_s D.z) := by linarith
    have hlm' : lambdaParam G D.x_s D.w D.z + muParam G D.w D.y_s D.z <
        3 * (lambdaParam G D.x_s D.w D.z * muParam G D.w D.y_s D.z) := by
      have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith)).1 hlm
      linarith
    have hb := hbound hstat hden_gt hlm'
    have hmix_y : IsMixedStrategy (case42ColMix G D wHat) :=
      isMixedStrategy_mix (by linarith) (by linarith) (isMixedStrategy_yHat D.hy_s D.hz) D.hz
    refine isApproxNash_iff.2 ⟨D.hw, hmix_y, ?_⟩
    dsimp only [case42ColMix]
    linarith

/-- **Subcase 4.2(i)** (`main.tex:589–617`) generalized to `ρ ∈ [0, 1/12]`. -/
private theorem subcase_4_2_i {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z)
    (hsub : vRow G D.w wHat D.y_s + tRow G D.w wHat D.y_s D.z <
      (muParam G D.w D.y_s D.z - lambdaParam G D.x_s D.w D.z) / 2) :
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G (1 / 3 + 2 * ρ) D.w (case42ColMix G D wHat) := by
  refine case42_or_stationary hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo fun _ hden_gt hlm' => ?_
  set lam := lambdaParam G D.x_s D.w D.z
  set mu := muParam G D.w D.y_s D.z
  set tr := tRow G D.w wHat D.y_s D.z
  obtain ⟨-, hmu1, -, -⟩ := fact_lambda_mu_bounds hG D.hx_s D.hy_s D.hw D.hz
  have hden0 : 0 < 1 + mu / 2 - lam - tr := by linarith [hden_gt]
  have h3m1 : 0 < 3 * mu - 1 := by linarith
  have hlam_gt : mu / (3 * mu - 1) < lam := (div_lt_iff₀ h3m1).2 (by linarith)
  have hvr_ge : -ρ ≤ vRow G D.w wHat D.y_s := neg_le_vRow D.hw_br hwHat.isMixedStrategy
  have htr_lt : tr < (mu - lam) / 2 + ρ := by linarith
  have hnum_bound :
      (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) -
        (1 / 3) * (1 + mu / 2 - lam - tr) ≤ (1 / 3) * ρ := by
    have hlin : (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) -
        (1 / 3) * (1 + mu / 2 - lam - tr) =
        lam * mu / 2 - 2 * mu / 3 - 2 * lam / 3 + (mu - 2 / 3) * tr + 2 / 3 := by ring
    rw [hlin]
    have hstep1 : (mu - 2 / 3) * tr ≤ (mu - 2 / 3) * ((mu - lam) / 2 + ρ) :=
      mul_le_mul_of_nonneg_left htr_lt.le (by linarith)
    have : lam * mu / 2 - 2 * mu / 3 - 2 * lam / 3 +
        (mu - 2 / 3) * ((mu - lam) / 2) + 2 / 3 =
        mu ^ 2 / 2 - mu - lam / 3 + 2 / 3 := by ring
    have hstep3 : mu ^ 2 / 2 - mu - (mu / (3 * mu - 1)) / 3 + 2 / 3 =
        ((3 * mu - 2) ^ 2 * (mu - 1)) / (6 * (3 * mu - 1)) := by
      have h6 : 6 * (3 * mu - 1) ≠ 0 := by linarith
      have h3 : 3 * mu - 1 ≠ 0 := h3m1.ne'
      rw [eq_div_iff h6]
      have hterm : (mu / (3 * mu - 1)) / 3 * (6 * (3 * mu - 1)) = 2 * mu := by
        calc (mu / (3 * mu - 1)) / 3 * (6 * (3 * mu - 1))
            = 2 * (mu / (3 * mu - 1) * (3 * mu - 1)) := by ring
          _ = 2 * mu := by rw [div_mul_cancel₀ _ h3]
      calc (mu ^ 2 / 2 - mu - mu / (3 * mu - 1) / 3 + 2 / 3) * (6 * (3 * mu - 1))
          = (mu ^ 2 / 2 - mu + 2 / 3) * (6 * (3 * mu - 1)) -
              (mu / (3 * mu - 1)) / 3 * (6 * (3 * mu - 1)) := by ring
        _ = (mu ^ 2 / 2 - mu + 2 / 3) * (6 * (3 * mu - 1)) - 2 * mu := by rw [hterm]
        _ = (3 * mu - 2) ^ 2 * (mu - 1) := by ring
    have hstep4 : ((3 * mu - 2) ^ 2 * (mu - 1)) / (6 * (3 * mu - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
        (by linarith)
    have hstep5 : (mu - 2 / 3) * ρ ≤ (1 / 3) * ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hρ0
    linarith
  have hdiv : (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) /
      (1 + mu / 2 - lam - tr) - 1 / 3 ≤ 2 * ρ := by
    have hrew : (1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) /
        (1 + mu / 2 - lam - tr) - 1 / 3 =
        ((1 - mu / 2 - tr - lam + mu * lam / 2 + mu * tr) -
          (1 / 3) * (1 + mu / 2 - lam - tr)) / (1 + mu / 2 - lam - tr) := by
      rw [sub_div, mul_div_cancel_right₀ _ hden0.ne']
    rw [hrew, div_le_iff₀ hden0]
    nlinarith
  linarith

/-- **Subcase 4.2(ii)** (`main.tex:621–695`): works for any `ρ ∈ [0, 1/12]` with ZERO `ρ` loss. -/
private theorem subcase_4_2_ii {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z)
    (hmh_lt : muHat G wHat D.y_s D.z <
      muParam G D.w D.y_s D.z - vRow G D.w wHat D.y_s - tRow G D.w wHat D.y_s D.z)
    (hmh_ge : vRow G D.w wHat D.y_s ≤ muHat G wHat D.y_s D.z) :
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G (1 / 3) D.w (case42ColMix G D wHat) := by
  set lam := lambdaParam G D.x_s D.w D.z
  set mu := muParam G D.w D.y_s D.z
  set tr := tRow G D.w wHat D.y_s D.z
  obtain ⟨-, hmu1, -, -⟩ := fact_lambda_mu_bounds hG D.hx_s D.hy_s D.hw D.hz
  have htr0 : 0 ≤ tr := tRow_nonneg D.hw hwHat
  let vr := vRow G D.w wHat D.y_s
  let mh := muHat G wHat D.y_s D.z
  -- Handle `mh < 0` (only possible when `ρ > 0`): stationary point is already a `δ`-NE.
  by_cases hmh0 : mh < 0
  · left
    have hsb := lemma_stationary_bounds D hwHat.isMixedStrategy
    have hb3 : maxRegret G D.x_s D.y_s ≤ D.P * vr + (1 - D.P) * mh + δ := by
      linarith [min_le_right (min (D.P * lam) ((1 - D.P) * mu)) (D.P * vr + (1 - D.P) * mh)]
    have hneg : D.P * vr + (1 - D.P) * mh ≤ 0 := by nlinarith [D.hP0, D.hP1]
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
  push Not at hmh0
  have hcor := (corollary_vvar_rvar_bounds hG D.hx_s D.hy_s D.hw D.hz hwHat.isMixedStrategy).1
  have : vr < lam := by linarith
  have hbound1 : maxRegret G D.x_s D.y_s ≤ (mh * lam) / (lam + mh - vr) + δ :=
    lemma_stationary_hatm_1 hG D hwHat hlam_lo hmh_ge
  -- Monotonicity of `u ↦ (u * lam) / (lam + u - vr)` for `u ≥ vr`
  have hmono_mh : ∀ u : ℝ, mh ≤ u →
      (mh * lam) / (lam + mh - vr) ≤ (u * lam) / (lam + u - vr) := by
    intro u hu
    have hd1 : 0 < lam + mh - vr := by linarith
    have hd2 : 0 < lam + u - vr := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    have : u * lam * (lam + mh - vr) - mh * lam * (lam + u - vr) =
        (u - mh) * (lam * (lam - vr)) := by ring
    have hnn : 0 ≤ (u - mh) * (lam * (lam - vr)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  -- Case `mu - lam < tr`
  by_cases htr_gt : mu - lam < tr
  · left
    have hu : mh ≤ lam - vr := by linarith
    have hstep := hmono_mh (lam - vr) hu
    have hval : ((lam - vr) * lam) / (lam + (lam - vr) - vr) = lam / 2 := by
      have hne : lam + (lam - vr) - vr ≠ 0 := by linarith
      rw [div_eq_div_iff hne (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hval] at hstep
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
  push Not at htr_gt
  -- Case `tr ≤ mu - lam`
  have hstep_mh : (mh * lam) / (lam + mh - vr) ≤
      ((mu - vr - tr) * lam) / (lam + mu - tr - 2 * vr) := by
    have h := hmono_mh (mu - vr - tr) hmh_lt.le
    have heq : lam + (mu - vr - tr) - vr = lam + mu - tr - 2 * vr := by ring
    rwa [heq] at h
  have : vr ≤ 1 - lam - tr := by linarith
  have hd_vr : 0 < lam + mu - tr - 2 * vr := by linarith
  have hd_ub : 0 < 3 * lam + mu + tr - 2 := by linarith
  have hstep_vr : ((mu - vr - tr) * lam) / (lam + mu - tr - 2 * vr) ≤
      (lam * (lam + mu - 1)) / (3 * lam + mu + tr - 2) := by
    rw [div_le_div_iff₀ hd_vr hd_ub]
    have : lam * (lam + mu - 1) * (lam + mu - tr - 2 * vr) -
        (mu - vr - tr) * lam * (3 * lam + mu + tr - 2) =
        lam * (1 - lam - tr - vr) * (mu - lam - tr) := by ring
    have hnn : 0 ≤ lam * (1 - lam - tr - vr) * (mu - lam - tr) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  refine case42_or_stationary hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo fun hstat hden_gt hlm' => ?_
  have hden0 : 0 < 1 + mu / 2 - lam - tr := by linarith [hden_gt]
  by_contra hbad
  push Not at hbad
  -- Inequality (eq:aux1): `mu > lam / (3 * lam - 1)`
  have h3l1 : 0 < 3 * lam - 1 := by linarith
  have hmu_gt : lam / (3 * lam - 1) < mu := (div_lt_iff₀ h3l1).2 (by linarith)
  -- Inequality (eq:r_bound): `tr < 3 * lam * (lam + mu - 1) - mu - 3 * lam + 2`
  have hsecond : 1 / 3 < (lam * (lam + mu - 1)) / (3 * lam + mu + tr - 2) := by linarith
  have htr_bound : tr < 3 * lam * (lam + mu - 1) - mu - 3 * lam + 2 := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd_ub).1 hsecond
    linarith
  -- Inequality (eq:aux3)
  have haux3 : 0 < lam * mu / 2 - 2 * mu / 3 - 2 * lam / 3 + (mu - 2 / 3) * tr + 2 / 3 := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden0).1 hbad
    linarith
  -- Substitute upper bound on `tr` to obtain quadratic (eq:aux4) in `mu`
  have hquad_pos :
      0 < (3 * lam - 1) * mu ^ 2 + (3 * lam ^ 2 - 15 * lam / 2 + 2) * mu -
        2 * lam ^ 2 + 10 * lam / 3 - 2 / 3 := by
    have hmul : (mu - 2 / 3) * tr <
        (mu - 2 / 3) * (3 * lam * (lam + mu - 1) - mu - 3 * lam + 2) :=
      mul_lt_mul_of_pos_left htr_bound (by linarith)
    linarith
  -- Convexity in `mu` on `[lam / (3 * lam - 1), 1]`
  let f : ℝ → ℝ := fun m =>
    (3 * lam - 1) * m ^ 2 + (3 * lam ^ 2 - 15 * lam / 2 + 2) * m -
      2 * lam ^ 2 + 10 * lam / 3 - 2 / 3
  let m₀ : ℝ := lam / (3 * lam - 1)
  have : m₀ < 1 := (div_lt_one h3l1).2 (by linarith)
  have hf_m₀ : f m₀ ≤ 0 := by
    have heq : f m₀ = -((2 * lam - 1) * (3 * lam - 2) ^ 2) / (6 * (3 * lam - 1)) := by
      have h6 : 6 * (3 * lam - 1) ≠ 0 := by linarith
      have h3 : 3 * lam - 1 ≠ 0 := h3l1.ne'
      dsimp only [f, m₀]
      rw [eq_div_iff h6]
      field_simp [h3]
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (mul_nonneg (by linarith) (sq_nonneg _))) (by linarith)
  have hf_1 : f 1 ≤ 0 := by
    have heq : f 1 = (lam - 1 / 2) * (lam - 2 / 3) := by dsimp only [f]; ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  -- Every convex quadratic `a m^2 + b m + c` with `a > 0` is `≤ max (f m₀) (f 1)` on `[m₀, 1]`
  have hconv : f mu ≤ ((1 - mu) * f m₀ + (mu - m₀) * f 1) / (1 - m₀) := by
    have h1m₀ : 0 < 1 - m₀ := by linarith
    rw [le_div_iff₀ h1m₀]
    have : (1 - mu) * f m₀ + (mu - m₀) * f 1 - f mu * (1 - m₀) =
        (3 * lam - 1) * (1 - m₀) * (mu - m₀) * (1 - mu) := by
      dsimp only [f]; ring
    have hnn : 0 ≤ (3 * lam - 1) * (1 - m₀) * (mu - m₀) * (1 - mu) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg h3l1.le h1m₀.le) ?_) ?_ <;> linarith
    linarith
  have hrhs_le : ((1 - mu) * f m₀ + (mu - m₀) * f 1) / (1 - m₀) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have h1 : (1 - mu) * f m₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hf_m₀
    have h2 : (mu - m₀) * f 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hf_1
    linarith
  have hf_mu_pos : 0 < f mu := hquad_pos
  linarith

/-- **Subcase 4.2(iii)** (`main.tex:698–723`): works for any `ρ ∈ [0, 1/12]` with ZERO `ρ` loss. -/
private theorem subcase_4_2_iii {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z)
    (hmh_lt_vr : muHat G wHat D.y_s D.z < vRow G D.w wHat D.y_s) :
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G (1 / 3) D.w (case42ColMix G D wHat) := by
  set lam := lambdaParam G D.x_s D.w D.z
  set mu := muParam G D.w D.y_s D.z
  set tr := tRow G D.w wHat D.y_s D.z
  let vr := vRow G D.w wHat D.y_s
  let mh := muHat G wHat D.y_s D.z
  -- Handle `vr ≤ 0` (only possible when `ρ > 0`): stationary point is already a `δ`-NE.
  by_cases hvr0 : vr ≤ 0
  · left
    have hsb := lemma_stationary_bounds D hwHat.isMixedStrategy
    have hb3 : maxRegret G D.x_s D.y_s ≤ D.P * vr + (1 - D.P) * mh + δ := by
      linarith [min_le_right (min (D.P * lam) ((1 - D.P) * mu)) (D.P * vr + (1 - D.P) * mh)]
    have hneg : D.P * vr + (1 - D.P) * mh ≤ 0 := by nlinarith [D.hP0, D.hP1]
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
  push Not at hvr0
  -- If `vr ≤ 1 / 3`, Lemma `lem:stationary_hatm2` gives `g(x_s, y_s) ≤ 1 / 3 + δ`.
  by_cases hvr_le : vr ≤ 1 / 3
  · left
    have hbound2 := lemma_stationary_hatm2 hG D hwHat hlam_lo hmu_lo hmh_lt_vr
    have hden : 0 < mu - mh + vr := by linarith
    have hfrac : (vr * mu) / (mu - mh + vr) ≤ vr := by
      rw [div_le_iff₀ hden]
      nlinarith
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
  push Not at hvr_le
  -- Now `vr > 1 / 3`.
  have hcor := (corollary_vvar_rvar_bounds hG D.hx_s D.hy_s D.hw D.hz hwHat.isMixedStrategy).2
  have htr_lt : tr < 1 / 3 - lam / 2 := by linarith
  refine case42_or_stationary hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo fun _ hden_gt hlm' => ?_
  have hden0 : 0 < 1 + mu / 2 - lam - tr := by linarith [hden_gt]
  by_contra hbad
  push Not at hbad
  have h3l1 : 0 < 3 * lam - 1 := by linarith
  have hmu_gt : lam / (3 * lam - 1) < mu := (div_lt_iff₀ h3l1).2 (by linarith)
  have haux23 : 0 < lam * mu / 2 - 2 * mu / 3 - 2 * lam / 3 + (mu - 2 / 3) * tr + 2 / 3 := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden0).1 hbad
    linarith
  have hstep1 : (mu - 2 / 3) * tr < (mu - 2 / 3) * (1 / 3 - lam / 2) :=
    mul_lt_mul_of_pos_left htr_lt (by linarith)
  have : 0 < -mu / 3 - lam / 3 + 4 / 9 := by linarith
  have hstep3 : -(lam / (3 * lam - 1)) / 3 - lam / 3 + 4 / 9 =
      -((3 * lam - 2) ^ 2) / (9 * (3 * lam - 1)) := by
    have h9 : 9 * (3 * lam - 1) ≠ 0 := by linarith
    have h3 : 3 * lam - 1 ≠ 0 := h3l1.ne'
    rw [eq_div_iff h9]
    have hterm : (lam / (3 * lam - 1)) / 3 * (9 * (3 * lam - 1)) = 3 * lam := by
      calc (lam / (3 * lam - 1)) / 3 * (9 * (3 * lam - 1))
          = 3 * (lam / (3 * lam - 1) * (3 * lam - 1)) := by ring
        _ = 3 * lam := by rw [div_mul_cancel₀ _ h3]
    calc (-(lam / (3 * lam - 1)) / 3 - lam / 3 + 4 / 9) * (9 * (3 * lam - 1))
        = (-lam / 3 + 4 / 9) * (9 * (3 * lam - 1)) -
            (lam / (3 * lam - 1)) / 3 * (9 * (3 * lam - 1)) := by ring
      _ = (-lam / 3 + 4 / 9) * (9 * (3 * lam - 1)) - 3 * lam := by rw [hterm]
      _ = -(3 * lam - 2) ^ 2 := by ring
  have hstep4 : -((3 * lam - 2) ^ 2) / (9 * (3 * lam - 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by linarith)
  linarith

/-- Generalized **Lemma `lem:4.2`** (`main.tex:574–723`) for `ρ`-approximate dual best responses
(`0 ≤ ρ ≤ 1/12`): under Case 4.2, either `(x_s, y_s)` is a `(1/3 + δ)`-NE or
`(w, (1 - q) ŷ + q z)` is a `(1/3 + 2 * ρ)`-NE. -/
theorem lemma_4_2_approx {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z)
    (hcase42 : vRow G D.w wHat D.y_s + tRow G D.w wHat D.y_s D.z <
        (muParam G D.w D.y_s D.z - lambdaParam G D.x_s D.w D.z) / 2 ∨
      muHat G wHat D.y_s D.z <
        muParam G D.w D.y_s D.z - vRow G D.w wHat D.y_s - tRow G D.w wHat D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let tr := tRow G D.w wHat D.y_s D.z
    let q := qCase42 lam mu tr
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G (1 / 3 + 2 * ρ) D.w (mix (1 - q) (yHat D.y_s D.z) D.z) := by
  rcases hcase42 with h1 | h2
  · exact subcase_4_2_i hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo h1
  · rcases le_or_gt (vRow G D.w wHat D.y_s) (muHat G wHat D.y_s D.z) with hge | hlt
    · exact (subcase_4_2_ii hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo h2 hge).imp_right
        fun h => h.mono (by linarith)
    · exact (subcase_4_2_iii hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo hlt).imp_right
        fun h => h.mono (by linarith)

/-- **Lemma `lem:4.2` (`main.tex:574–723`)**: Under the assumptions of Case 4.2 for an exact
`δ`-stationary point (`ρ = 0`), either `(x_s, y_s)` is a `(1/3 + δ)`-NE or
`(w, (1 - q) ŷ + q z)` with `q = (1 - μ/2 - t_r) / (1 + μ/2 - λ - t_r)` is a `1/3`-NE. -/
theorem lemma_4_2 {G : BimatrixGame M N} (hG : IsNormalized G) {δ : ℝ}
    (D : StationaryDualData G δ 0) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z)
    (hcase42 : vRow G D.w wHat D.y_s + tRow G D.w wHat D.y_s D.z <
        (muParam G D.w D.y_s D.z - lambdaParam G D.x_s D.w D.z) / 2 ∨
      muHat G wHat D.y_s D.z <
        muParam G D.w D.y_s D.z - vRow G D.w wHat D.y_s - tRow G D.w wHat D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let tr := tRow G D.w wHat D.y_s D.z
    let q := qCase42 lam mu tr
    IsApproxNash G (1 / 3 + δ) D.x_s D.y_s ∨
      IsApproxNash G (1 / 3) D.w (mix (1 - q) (yHat D.y_s D.z) D.z) := by
  simpa only [mul_zero, add_zero] using
    lemma_4_2_approx hG D hwHat le_rfl (by norm_num) hlam_lo hlam_hi hmu_lo hcase42

end Case4_2

section ImprovedConstruction

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

/-- Select the profile with smaller maximum regret among `(x₁, y₁)` and `(x₂, y₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def betterProfile (G : BimatrixGame M N) (x₁ : M → ℝ) (y₁ : N → ℝ)
    (x₂ : M → ℝ) (y₂ : N → ℝ) : (M → ℝ) × (N → ℝ) := by
  classical
  exact if maxRegret G x₁ y₁ ≤ maxRegret G x₂ y₂ then (x₁, y₁) else (x₂, y₂)

/-- `betterProfile` is an `ε`-NE whenever at least one of its two candidate profiles is. -/
theorem isApproxNash_betterProfile {G : BimatrixGame M N} {ε : ℝ}
    {x₁ x₂ : M → ℝ} {y₁ y₂ : N → ℝ}
    (hx₁ : IsMixedStrategy x₁) (hy₁ : IsMixedStrategy y₁)
    (hx₂ : IsMixedStrategy x₂) (hy₂ : IsMixedStrategy y₂)
    (h : IsApproxNash G ε x₁ y₁ ∨ IsApproxNash G ε x₂ y₂) :
    IsApproxNash G ε (betterProfile G x₁ y₁ x₂ y₂).1 (betterProfile G x₁ y₁ x₂ y₂).2 := by
  classical
  rw [betterProfile]
  split_ifs with hle
  · rcases h with h1 | h2
    · exact h1
    · exact isApproxNash_iff.2 ⟨hx₁, hy₁, hle.trans (isApproxNash_iff.1 h2).2.2⟩
  · push Not at hle
    rcases h with h1 | h2
    · exact isApproxNash_iff.2 ⟨hx₂, hy₂, hle.le.trans (isApproxNash_iff.1 h1).2.2⟩
    · exact h2

/-- Case 4 of the Improved Strategy-construction Phase (`main.tex:387–398`), given any best
response `wHat` against `ŷ`. -/
@[nolint defsWithUnderscore]
noncomputable def improvedCase4 (G : BimatrixGame M N) (x_s w wHat : M → ℝ) (y_s z : N → ℝ) :
    (M → ℝ) × (N → ℝ) := by
  classical
  let lam := lambdaParam G x_s w z
  let mu := muParam G w y_s z
  let vr := vRow G w wHat y_s
  let tr := tRow G w wHat y_s z
  let mh := muHat G wHat y_s z
  exact if (mu - lam) / 2 ≤ vr + tr ∧ mu - vr - tr ≤ mh then
    let p := pCase41 lam mu vr tr
    betterProfile G (mix p w wHat) z x_s y_s
  else
    let q := qCase42 lam mu tr
    betterProfile G w (mix (1 - q) (yHat y_s z) z) x_s y_s

/-- Correctness of Case 4 (`main.tex:387–398`) for any `StationaryDualData G δ ρ` with
`0 ≤ δ` and `0 ≤ ρ ≤ 1/12`. -/
theorem improvedCase4_approx_nash {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z) :
    let out := improvedCase4 G D.x_s D.w wHat D.y_s D.z
    IsApproxNash G (1 / 3 + max δ (2 * ρ)) out.1 out.2 := by
  classical
  dsimp only [improvedCase4]
  set lam := lambdaParam G D.x_s D.w D.z
  set mu := muParam G D.w D.y_s D.z
  set vr := vRow G D.w wHat D.y_s
  set tr := tRow G D.w wHat D.y_s D.z
  set mh := muHat G wHat D.y_s D.z
  have hlam_lt_mu : lam < mu := by linarith
  split_ifs with h41
  · obtain ⟨hp0, hp1, hR, hC⟩ := lemma_case4_1_payoffs hG D hwHat hlam_lt_mu h41.1 h41.2
    have hres := lemma_case4_1_approx_nash hG D hwHat.isMixedStrategy
      (by linarith) (by linarith) hp0 hp1 hR hC
    refine isApproxNash_betterProfile
      (isMixedStrategy_mix hp0 hp1 D.hw hwHat.isMixedStrategy) D.hz D.hx_s D.hy_s ?_
    rcases hres with hstat | hcand
    · exact .inr (hstat.mono (by linarith [le_max_left δ (2 * ρ)]))
    · exact .inl (hcand.mono (by linarith [le_max_left δ (2 * ρ)]))
  · have h42 : vr + tr < (mu - lam) / 2 ∨ mh < mu - vr - tr := by
      by_contra h
      push Not at h
      exact h41 h
    obtain ⟨-, hq0, hq1, -, -⟩ :=
      lemma_bound_w_mix_yHat_z hG D hwHat hρ0 hρ1 hlam_lo hlam_lt_mu
    have hres := lemma_4_2_approx hG D hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo h42
    refine isApproxNash_betterProfile D.hw
      (isMixedStrategy_mix (by linarith) (by linarith) (isMixedStrategy_yHat D.hy_s D.hz) D.hz)
      D.hx_s D.hy_s ?_
    rcases hres with hstat | hcand
    · exact .inr (hstat.mono (by linarith [le_max_left δ (2 * ρ)]))
    · exact .inl (hcand.mono (by linarith [le_max_right δ (2 * ρ)]))

/-- Complete Improved Strategy-construction Phase (`main.tex:379–414`), parameterized by
best-response witnesses `wHat` against `ŷ` (for Case 4) and `zHat` against `x̂` (for Case 5). -/
@[nolint defsWithUnderscore]
noncomputable def improvedStrategyConstruction (G : BimatrixGame M N)
    (x_s w wHat : M → ℝ) (y_s z zHat : N → ℝ) : (M → ℝ) × (N → ℝ) := by
  classical
  let lam := lambdaParam G x_s w z
  let mu := muParam G w y_s z
  exact if min lam mu ≤ 1 / 2 then (x_s, y_s)
    else if 2 / 3 ≤ min lam mu then (w, z)
    else if max lam mu ≤ 2 / 3 then (x_s, y_s)
    else if lam ≤ 2 / 3 then improvedCase4 G x_s w wHat y_s z
    else
      let sw := improvedCase4 G.swap y_s z zHat x_s w
      (sw.2, sw.1)

/-- **Correctness of the Improved Strategy-construction Phase (general `ρ ≤ 1/12`)**:
For any normalized bimatrix game `G`, any `StationaryDualData G δ ρ` with `0 ≤ δ`,
`0 ≤ ρ ≤ 1/12`, and any best responses `wHat` against `ŷ` and `zHat` against `x̂`,
`improvedStrategyConstruction` outputs a `(1/3 + max δ (2 * ρ))`-Nash equilibrium
(`main.tex:379–427`). -/
theorem improved_strategy_construction_approx {G : BimatrixGame M N} (hG : IsNormalized G)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (D : StationaryDualData G δ ρ) {wHat : M → ℝ} {zHat : N → ℝ}
    (hwHat : G.IsBestResponse₁ wHat (yHat D.y_s D.z))
    (hzHat : G.IsBestResponse₂ zHat (xHat D.x_s D.w)) :
    let out := improvedStrategyConstruction G D.x_s D.w wHat D.y_s D.z zHat
    IsApproxNash G (1 / 3 + max δ (2 * ρ)) out.1 out.2 := by
  classical
  dsimp only [improvedStrategyConstruction]
  set lam := lambdaParam G D.x_s D.w D.z
  set mu := muParam G D.w D.y_s D.z
  obtain ⟨h1, h2, h3⟩ := lemma_TS_good_cases hG hδ D
  split_ifs with c1 c2 c3 c4
  · exact (h1 c1).mono (by linarith [le_max_left δ (2 * ρ)])
  · exact (h2 c2).mono (by linarith [le_max_left δ (2 * ρ)])
  · push Not at c1
    exact (h3 ⟨c1, c3⟩).mono (by linarith [le_max_left δ (2 * ρ)])
  · push Not at c1 c2 c3
    have hlam_lo : 1 / 2 < lam := lt_of_lt_of_le c1 (min_le_left _ _)
    have hmu_lo : 2 / 3 < mu := by
      rcases max_cases lam mu with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · linarith
      · linarith
    exact improvedCase4_approx_nash hG hδ hρ0 hρ1 D hwHat hlam_lo c4 hmu_lo
  · push Not at c1 c2 c3 c4
    -- Case 5: symmetric to Case 4 via `D.swap`
    have hmu_lo : 1 / 2 < mu := lt_of_lt_of_le c1 (min_le_right _ _)
    have hmu_hi : mu ≤ 2 / 3 := by
      rcases min_cases lam mu with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · linarith
      · linarith
    have hwHat_swap : G.swap.IsBestResponse₁ zHat (yHat D.swap.y_s D.swap.z) := by
      simpa only [StationaryDualData.swap_y_s, StationaryDualData.swap_z, yHat_eq, xHat_eq,
        BimatrixGame.isBestResponse₁_swap] using hzHat
    have hswap := improvedCase4_approx_nash hG.swap hδ hρ0 hρ1 D.swap hwHat_swap
      (by simpa [StationaryDualData.swap_x_s, StationaryDualData.swap_w, StationaryDualData.swap_z]
        using hmu_lo)
      (by simpa [StationaryDualData.swap_x_s, StationaryDualData.swap_w, StationaryDualData.swap_z]
        using hmu_hi)
      (by simpa [StationaryDualData.swap_w, StationaryDualData.swap_y_s, StationaryDualData.swap_z]
        using c4)
    simp only [StationaryDualData.swap_x_s, StationaryDualData.swap_y_s,
      StationaryDualData.swap_w, StationaryDualData.swap_z] at hswap
    exact isApproxNash_swap.1 hswap

/-- **Exact-stationary Specialization (`ρ = 0`, `main.tex:379–427`)**:
From any exact `δ`-stationary point `(x_s, y_s)` (`δ ≥ 0`) and optimal dual solution
`(p, q, a, b)` of `Dual(x_s, y_s)`, the Improved Strategy-construction Phase produces a
`(1/3 + δ)`-Nash equilibrium. -/
theorem improved_strategy_construction_exact {G : BimatrixGame M N} (hG : IsNormalized G)
    {δ : ℝ} (hδ : 0 ≤ δ) {x_s : M → ℝ} {y_s : N → ℝ}
    {p : M → ℝ} {q : N → ℝ} {a b : ℝ}
    (hstat : IsDeltaStationary G δ x_s y_s)
    (hD : IsDualOptimal G x_s y_s p q a b) :
    ∃ x y, IsApproxNash G (1 / 3 + δ) x y := by
  let D := StationaryDualData.ofDualOptimal hstat hD
  obtain ⟨wHat, hwHat⟩ := exists_isBestResponse₁ G (yHat D.y_s D.z)
  obtain ⟨zHat, hzHat⟩ := exists_isBestResponse₂ G (xHat D.x_s D.w)
  let out := improvedStrategyConstruction G D.x_s D.w wHat D.y_s D.z zHat
  have h := improved_strategy_construction_approx hG hδ le_rfl (by norm_num) D hwHat hzHat
  rw [mul_zero, max_eq_left hδ] at h
  exact ⟨out.1, out.2, h⟩

/-- Unconditional joint non-vacuity witness on the `2 × 2` Matching Pennies game
(`R = I₂`, `C = J₂ - I₂`, unique mixed Nash equilibrium `(1/2, 1/2)`): proves that
`IsNormalized G`, `IsDeltaStationary G δ x_s y_s`, `IsDualOptimal G x_s y_s p q a b`,
and `StationaryDualData G δ 0` are jointly inhabited on a non-degenerate game with
nontrivial mixed strategies. -/
theorem nonvacuity_stationaryDualData :
    ∃ (G : BimatrixGame (Fin 2) (Fin 2)) (D : StationaryDualData G (1 / 10) 0),
      IsNormalized G ∧ D.x_s 0 = 1 / 2 ∧ D.y_s 0 = 1 / 2 := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 0 else 1
  let G : BimatrixGame (Fin 2) (Fin 2) := ⟨R, C⟩
  let u : Fin 2 → ℝ := fun _ => 1 / 2
  have hu : IsMixedStrategy u := isMixedStrategy_iff.2
    ⟨fun _ => by norm_num, by simp [u]⟩
  have hG : IsNormalized G := by
    refine isNormalized_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩
    · by_cases h : i = j <;> simp [G, R, h]
    · by_cases h : i = j <;> simp [G, C, h]
  have hRu : ∀ i : Fin 2, (G.A *ᵥ u) i = 1 / 2 := fun i => by
    match i with
    | ⟨0, _⟩ => simp [G, R, u, mulVec, dotProduct]
    | ⟨1, _⟩ => simp [G, R, u, mulVec, dotProduct]
  have hCu : ∀ j : Fin 2, (u ᵥ* G.B) j = 1 / 2 := fun j => by
    match j with
    | ⟨0, _⟩ => simp [G, C, u, vecMul, dotProduct]
    | ⟨1, _⟩ => simp [G, C, u, vecMul, dotProduct]
  have hpay1 : G.payoff₁ u u = 1 / 2 := by
    rw [G.payoff₁_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, hRu, u]
    norm_num
  have hpay2 : G.payoff₂ u u = 1 / 2 := by
    rw [G.payoff₂_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, hCu, u]
    norm_num
  have hmaxR : maxRowPayoff G u = 1 / 2 := le_antisymm
    (maxRowPayoff_le_iff.2 fun i => (hRu i).le)
    (by simpa only [hRu 0] using mulVec_A_le_maxRowPayoff G u 0)
  have hmaxC : maxColPayoff G u = 1 / 2 := le_antisymm
    (maxColPayoff_le_iff.2 fun j => (hCu j).le)
    (by simpa only [hCu 0] using vecMul_B_le_maxColPayoff G u 0)
  have hregR : rowRegret G u u = 0 := by rw [rowRegret_eq, hmaxR, hpay1, sub_self]
  have hregC : colRegret G u u = 0 := by rw [colRegret_eq, hmaxC, hpay2, sub_self]
  have hg : maxRegret G u u = 0 := by rw [maxRegret_eq, hregR, hregC, max_self]
  have hpay1_all : ∀ x' : Fin 2 → ℝ, IsMixedStrategy x' → G.payoff₁ x' u = 1 / 2 := fun x' hx' => by
    rw [G.payoff₁_eq_dotProduct]
    calc x' ⬝ᵥ (G.A *ᵥ u) = ∑ i, x' i * (1 / 2) := sum_congr rfl fun i _ => by rw [hRu i]
      _ = 1 / 2 := by rw [← sum_mul, hx'.sum_eq_one, one_mul]
  have hpay2_all : ∀ y' : Fin 2 → ℝ, IsMixedStrategy y' → G.payoff₂ u y' = 1 / 2 := fun y' hy' => by
    rw [G.payoff₂_eq_dotProduct]
    calc y' ⬝ᵥ (u ᵥ* G.B) = ∑ j, y' j * (1 / 2) := sum_congr rfl fun j _ => by rw [hCu j]
      _ = 1 / 2 := by rw [← sum_mul, hy'.sum_eq_one, one_mul]
  let D : StationaryDualData G (1 / 10) 0 :=
    { x_s := u, y_s := u, w := u, z := u, P := 1 / 2,
      hx_s := hu, hy_s := hu, hw := hu, hz := hu,
      hP0 := by norm_num, hP1 := by norm_num,
      hw_br := by rw [hregR],
      hz_br := by rw [hregC],
      bound := fun x' y' hx' hy' => by
        rw [hg, hpay1_all x' hx', hpay2_all y' hy', hpay1, hpay2]
        have h1 : G.payoff₁ u y' = 1 / 2 := by
          rw [G.payoff₁_eq_dotProduct]
          simp [G, R, u, mulVec, dotProduct, Fin.sum_univ_two]
          have hys := hy'.sum_eq_one; simp [Fin.sum_univ_two] at hys; linarith
        have h2 : G.payoff₂ x' u = 1 / 2 := by
          rw [G.payoff₂_eq_dotProduct]
          simp [G, C, u, vecMul, dotProduct, Fin.sum_univ_two]
          have hxs := hx'.sum_eq_one; simp [Fin.sum_univ_two] at hxs; linarith
        rw [h1, h2]; norm_num }
  exact ⟨G, D, hG, rfl, rfl⟩

/-- Genuine-game counterexample to the literal statement of Lemma `lem:TS-lambda-mu-bound`
(`main.tex:323–326`) without positivity `0 < λ` and `0 < μ`: on a normalized `2 × 2` game with
equalized regrets, a `δ`-stationary profile `(x_s, y_s)` (`δ = 1/5 < 1/3`) and any optimal dual
solution `(p, q, a, b)` satisfy `λ = -1/10`, `μ = 1/5` (`λ + μ > 0`), yet both
`min {P λ, (1 - P) μ} + δ ≤ λ μ / (λ + μ) + δ` and `g(x_s, y_s) ≤ λ μ / (λ + μ) + δ` fail. -/
theorem counterexample_TS_lambda_mu_bound_game :
    ∃ (G : BimatrixGame (Fin 2) (Fin 2)) (x_s y_s p q : Fin 2 → ℝ) (a b δ : ℝ),
      IsNormalized G ∧ 0 < δ ∧ δ < 1 / 3 ∧
      rowRegret G x_s y_s = colRegret G x_s y_s ∧
      IsDeltaStationary G δ x_s y_s ∧ IsDualOptimal G x_s y_s p q a b ∧
      let w := dualRowStrategy G y_s p
      let z := dualColStrategy G x_s q
      let lam := lambdaParam G x_s w z
      let mu := muParam G w y_s z
      0 < lam + mu ∧
      (lam * mu) / (lam + mu) + δ < min ((∑ i, p i) * lam) ((1 - ∑ i, p i) * mu) + δ ∧
      (lam * mu) / (lam + mu) + δ < maxRegret G x_s y_s := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![4 / 5, 1 / 5]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1 / 5], ![0, 0]]
  let G : BimatrixGame (Fin 2) (Fin 2) := ⟨R, C⟩
  let x_s : Fin 2 → ℝ := fun _ => 1 / 2
  let y_s : Fin 2 → ℝ := Pi.single (0 : Fin 2) 1
  have hx_s : IsMixedStrategy x_s :=
    isMixedStrategy_iff.2 ⟨fun _ => by norm_num, by simp [x_s]⟩
  have hy_s : IsMixedStrategy y_s := isMixedStrategy_single 0
  have hG : IsNormalized G := isNormalized_iff.2 ⟨fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ => simp [G, R]
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [G, R]; norm_num, fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [G, C]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [G, C]; norm_num⟩
  have hAy0 : (G.A *ᵥ y_s) 0 = 1 := by simp [G, R, y_s, mulVec, dotProduct, Fin.sum_univ_two]
  have hAy1 : (G.A *ᵥ y_s) 1 = 4 / 5 := by simp [G, R, y_s, mulVec, dotProduct, Fin.sum_univ_two]
  have hxB0 : (x_s ᵥ* G.B) 0 = 0 := by simp [G, C, x_s, vecMul, dotProduct, Fin.sum_univ_two]
  have hxB1 : (x_s ᵥ* G.B) 1 = 1 / 10 := by
    simp [G, C, x_s, vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hmaxR : maxRowPayoff G y_s = 1 := le_antisymm
    (maxRowPayoff_le_iff.2 (Fin.forall_fin_two.2 ⟨hAy0.le, by linarith [hAy1]⟩))
    (by linarith [mulVec_A_le_maxRowPayoff G y_s 0])
  have hmaxC : maxColPayoff G x_s = 1 / 10 := le_antisymm
    (maxColPayoff_le_iff.2 (Fin.forall_fin_two.2 ⟨by linarith [hxB0], hxB1.le⟩))
    (by linarith [vecMul_B_le_maxColPayoff G x_s 1])
  have hrr : rowRegret G x_s y_s = 1 / 10 := by
    rw [rowRegret_eq, hmaxR]
    simp [G, R, x_s, y_s, BimatrixGame.payoff₁_eq_dotProduct, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hcr : colRegret G x_s y_s = 1 / 10 := by
    rw [colRegret_eq, hmaxC]
    simp [G, C, x_s, y_s, BimatrixGame.payoff₂_eq_dotProduct, vecMul, dotProduct, Fin.sum_univ_two]
  have hstat : IsDeltaStationary G (1 / 5) x_s y_s := by
    refine isDeltaStationary_iff.2 ⟨hx_s, hy_s, fun x' y' γ hP => ?_⟩
    obtain ⟨hx', hy', -, hJ⟩ := primalFeasibleOn_iff.1 (primalFeasible_iff.1 hP)
    have hc1 := hJ 1 (isPureBestResponse₂_iff_eq_maxColPayoff.2 (by rw [hmaxC, hxB1]))
    have hval : (x' ᵥ* G.B) 1 - G.payoff₂ x' y_s - G.payoff₂ x_s y' + G.payoff₂ x_s y_s =
        (1 / 5) * x' 0 - (1 / 10) * y' 1 := by
      simp [G, C, x_s, y_s, BimatrixGame.payoff₂_eq_dotProduct, vecMul, dotProduct,
        Fin.sum_univ_two]; ring
    have := hx'.nonneg 0; have := hy'.nonneg 0
    have := by simpa [Fin.sum_univ_two] using hy'.sum_eq_one
    rw [maxRegret_eq, hrr, hcr, max_self]; linarith
  obtain ⟨-, -, -, p, q, a, b, -, hDopt, -⟩ := exists_primal_dual_optimal G x_s y_s
  obtain ⟨hp0, hq0, hpI, hqJ, hpq, -, -⟩ :=
    dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hDopt).1)
  let w := dualRowStrategy G y_s p; let z := dualColStrategy G x_s q
  have hw_m := isMixedStrategy_dualRowStrategy G y_s hp0
  have hz_m := isMixedStrategy_dualColStrategy G x_s hq0
  have hw_c : w 0 = 1 ∧ w 1 = 0 := by
    have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw_m.sum_eq_one
    have hp := isBestResponse₁_payoff₁_eq_maxRowPayoff
      (isBestResponse₁_dualRowStrategy G y_s hp0 hpI)
    rw [hmaxR, G.payoff₁_eq_dotProduct, dotProduct, Fin.sum_univ_two, hAy0, hAy1] at hp
    have := hw_m.nonneg 0; have := hw_m.nonneg 1; exact ⟨by linarith, by linarith⟩
  have hz_c : z 0 = 0 ∧ z 1 = 1 := by
    have hsum : z 0 + z 1 = 1 := by simpa [Fin.sum_univ_two] using hz_m.sum_eq_one
    have hp := isBestResponse₂_payoff₂_eq_maxColPayoff
      (isBestResponse₂_dualColStrategy G x_s hq0 hqJ)
    rw [hmaxC, G.payoff₂_eq_dotProduct, dotProduct, Fin.sum_univ_two, hxB0, hxB1] at hp
    have := hz_m.nonneg 0; have := hz_m.nonneg 1; exact ⟨by linarith, by linarith⟩
  have hlam : lambdaParam G x_s w z = -1 / 10 := by
    simp [lambdaParam_eq, G, R, x_s, BimatrixGame.payoff₁_eq_dotProduct, mulVec, dotProduct,
      Fin.sum_univ_two, hw_c.1, hw_c.2, hz_c.1, hz_c.2]; norm_num
  have hmu : muParam G w y_s z = 1 / 5 := by
    simp [muParam_eq, G, C, y_s, BimatrixGame.payoff₂_eq_dotProduct, vecMul, dotProduct,
      Fin.sum_univ_two, hw_c.1, hw_c.2, hz_c.1, hz_c.2]
  have hP0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp0 i
  have hP1 : ∑ i, p i ≤ 1 := by linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) => hq0 j]
  refine ⟨G, x_s, y_s, p, q, a, b, 1 / 5, hG, by norm_num, by norm_num,
    by rw [hrr, hcr], hstat, hDopt, by rw [hlam, hmu]; norm_num, ?_, ?_⟩
  · rw [hlam, hmu]
    have hmin : (-1 / 10 : ℝ) ≤ min ((∑ i, p i) * (-1 / 10)) ((1 - ∑ i, p i) * (1 / 5)) :=
      le_min (by nlinarith) (by nlinarith)
    linarith [hmin, show ((-1 / 10 : ℝ) * (1 / 5)) / (-1 / 10 + 1 / 5) = -1 / 5 by norm_num]
  · rw [hlam, hmu, maxRegret_eq, hrr, hcr, max_self]; norm_num

end ImprovedConstruction

end Papers.arxiv_2204_11525
