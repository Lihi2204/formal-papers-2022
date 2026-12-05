module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.BernsteinCertificates
public import Papers.arxiv_2203_05017.ResponsePhysicality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical-Tangency Regime Exclusion and Lower-Lobe Root-Count Certificates

This module provides bivariate homogeneous Bernstein positivity and convex-dip root-counting
certificates for Subsection 4.1.1 (, lines 333–342) of Jan Kyzioł and Andrzej
Okniński, *Asymmetric Duffing oscillator: jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`).

## Main declarations

* `Papers.arxiv_2203_05017.jctRows`, `Papers.arxiv_2203_05017.dJctRows`,
  `Papers.arxiv_2203_05017.nJctRows`, `Papers.arxiv_2203_05017.ndJctRows`,
  `Papers.arxiv_2203_05017.ddJctRows`:
  scaled `(c, t)` coefficient matrices for the jump polynomial and its `c`-derivatives.
* `Papers.arxiv_2203_05017.lEval2D_jctRows`, `Papers.arxiv_2203_05017.lEval2D_nJctRows`,
  `Papers.arxiv_2203_05017.lEval2D_ndJctRows`:
  exact evaluation identities connecting `jctRows`, `nJctRows`, and `ndJctRows` to `jumpFn`.
* `Papers.arxiv_2203_05017.lowBand_upperLobe_no_jump`:
  strict positivity `0 < jumpFn A₀` on the upper lobe `F₀ ≤ 10 γ A₀³ ∧ γ A₀³ ≤ F₀` for all
  `F₀ ∈ (0, 92074 / 1000000]`.
* `Papers.arxiv_2203_05017.highBand_lowerLobe_no_jump`:
  strict positivity `0 < jumpFn A₀` on the lower lobe `0 ≤ A₀ ∧ 10 γ A₀³ ≤ F₀` for all
  `F₀ ∈ [73852 / 100000, 653208 / 100000]`.
* `Papers.arxiv_2203_05017.lowerLobe_at_most_two_jumps`:
  at most two roots of `jumpFn` in the lower lobe `0 < A₀ ∧ 10 γ A₀³ < F₀` for all
  `F₀ ∈ (0, 73850 / 100000]`.
* `Papers.arxiv_2203_05017.upperLobe_at_most_two_jumps`:
  at most two roots of `jumpFn` in the upper lobe `F₀ < 10 γ A₀³ ∧ γ A₀³ < F₀` for all
  `F₀ ∈ [92074 / 1000000, 653210 / 100000]`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.1.1,
  , lines 333–341).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Scaled `(c, t)` Coefficient Matrices and Evaluation Identities -/

/-- Exact integer `(c, t)` coefficient matrix (`6 × 22`) representing
`(2 * 10^30 / 3382903097289) * jumpFn (c * s) ... / s^11` with `t = s^2`. -/
@[expose] def jctRows : List (List ℤ) :=
  [
    [0, 0, 0, 0, 0, 20000000000, 0, 0, 80000000000, 0, 0, 80000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 261000000, 0, 0, -2610000000, 0, 0, -783000000, 0, 0, 8352000000, 0, 0, -5220000000,
     0, 0, 0, 0, 0, 0],
    [0, 0, -8174520000, 0, 0, 188013960000, 0, 0, -1332446760000, 0, 0, 2951001720000, 0, 0,
     -2615846400000, 0, 0, 817452000000, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [53338743, 0, 0, -1013436117, 0, 0, 3520357038, 0, 0, 21655529658, 0, 0, -103423822677, 0, 0,
     159216147855, 0, 0, -106677486000, 0, 0, 26669371500]
  ]

/-- First `c`-derivative matrix (`6 × 21`) of `jctRows`. -/
@[expose] def dJctRows : List (List ℤ) := jctRows.map lDeriv1

/-- Negated `(c, t)` coefficient matrix (`6 × 22`) of `jctRows`. -/
@[expose] def nJctRows : List (List ℤ) := jctRows.map (lScale (-1))

/-- Negated first `c`-derivative matrix (`6 × 21`) of `jctRows`. -/
@[expose] def ndJctRows : List (List ℤ) := dJctRows.map (lScale (-1))

/-- Second `c`-derivative matrix (`6 × 20`) of `jctRows`. -/
@[expose] def ddJctRows : List (List ℤ) := dJctRows.map lDeriv1

/-- Definitional expansion of `Papers.arxiv_2203_05017.dJctRows`. -/
lemma dJctRows_def : dJctRows = jctRows.map lDeriv1 := by rfl

/-- Definitional expansion of `Papers.arxiv_2203_05017.nJctRows`. -/
lemma nJctRows_def : nJctRows = jctRows.map (lScale (-1)) := by rfl

/-- Definitional expansion of `Papers.arxiv_2203_05017.ndJctRows`. -/
lemma ndJctRows_def : ndJctRows = dJctRows.map (lScale (-1)) := by rfl

/-- Definitional expansion of `Papers.arxiv_2203_05017.ddJctRows`. -/
lemma ddJctRows_def : ddJctRows = dJctRows.map lDeriv1 := by rfl

/-- Nonemptiness of `Papers.arxiv_2203_05017.jctRows`. -/
lemma jctRows_nonempty : jctRows ≠ [] := by decide

/-- Uniform row length `22` of `Papers.arxiv_2203_05017.jctRows`. -/
lemma jctRows_row_len : jctRows.all (·.length == 22) = true := by decide

/-- Nonemptiness of `Papers.arxiv_2203_05017.dJctRows`. -/
lemma dJctRows_nonempty : dJctRows ≠ [] := by decide

/-- Uniform row length `21` of `Papers.arxiv_2203_05017.dJctRows`. -/
lemma dJctRows_row_len : dJctRows.all (·.length == 21) = true := by decide

/-- Nonemptiness of `Papers.arxiv_2203_05017.ndJctRows`. -/
lemma ndJctRows_nonempty : ndJctRows ≠ [] := by decide

/-- Uniform row length `21` of `Papers.arxiv_2203_05017.ndJctRows`. -/
lemma ndJctRows_row_len : ndJctRows.all (·.length == 21) = true := by decide

/-- Nonemptiness of `Papers.arxiv_2203_05017.ddJctRows`. -/
lemma ddJctRows_nonempty : ddJctRows ≠ [] := by decide

/-- Uniform row length `20` of `Papers.arxiv_2203_05017.ddJctRows`. -/
lemma ddJctRows_row_len : ddJctRows.all (·.length == 20) = true := by decide

/-- Uniform row length `22` of `Papers.arxiv_2203_05017.nJctRows`. -/
lemma nJctRows_row_len : nJctRows.all (·.length == 22) = true := by decide

/-- Exact scaling identity connecting `lEval2D jctRows c (s^2)` to `jumpFn (c * s)` at
`F₀ = benchmarkGamma * s^3`. -/
lemma lEval2D_jctRows (c s : ℝ) :
    s ^ 11 * lEval2D jctRows c (s ^ 2) =
      (2 * 10 ^ 30 / 3382903097289 : ℝ) *
        jumpFn (c * s) benchmarkGamma benchmarkZeta benchmarkF (benchmarkGamma * s ^ 3) := by
  simp only [jctRows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  rw [jumpFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  ring

/-- Negation identity for `nJctRows`. -/
lemma lEval2D_nJctRows (c t : ℝ) : lEval2D nJctRows c t = -lEval2D jctRows c t := by
  rw [nJctRows_def, lEval2D_map_lScale]
  ring

/-- Negation identity for `ndJctRows`. -/
lemma lEval2D_ndJctRows (c t : ℝ) : lEval2D ndJctRows c t = -lEval2D dJctRows c t := by
  rw [ndJctRows_def, lEval2D_map_lScale]
  ring

/-- First-argument `HasDerivAt` identity for `jctRows` in terms of `dJctRows`. -/
lemma lEval2D_hasDerivAt_jctRows (c t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ lEval2D jctRows z t) (lEval2D dJctRows c t) c := by
  rw [dJctRows_def]
  exact lEval2D_hasDerivAt_lDeriv1 jctRows c t

/-- First-argument `HasDerivAt` identity for `dJctRows` in terms of `ddJctRows`. -/
lemma lEval2D_hasDerivAt_dJctRows (c t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ lEval2D dJctRows z t) (lEval2D ddJctRows c t) c := by
  rw [ddJctRows_def]
  exact lEval2D_hasDerivAt_lDeriv1 dJctRows c t

/-- Strict positivity of `jumpFn` at the benchmark boundary curves `10 γ A₀³ = F₀` and
`γ A₀³ = F₀` for `A₀ > 0` and `F₀ > 0`. -/
lemma benchmark_jumpFn_pos_of_cube_eq {A₀ F₀ : ℝ} (hA0 : 0 < A₀) (hF0 : 0 < F₀)
    (hcub : 10 * benchmarkGamma * A₀ ^ 3 = F₀ ∨ benchmarkGamma * A₀ ^ 3 = F₀) :
    0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF2 : 0 < benchmarkF ^ 4 := by rw [benchmarkF_def]; norm_num
  have hid : 8 * benchmarkZeta ^ 2 * (benchmarkGamma * A₀ ^ 3 - F₀) ^ 4 *
        (10 * benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 * (5 * benchmarkGamma * A₀ ^ 3 + F₀) +
      6 * benchmarkF ^ 2 * benchmarkGamma * A₀ ^ 2 * (benchmarkGamma * A₀ ^ 3 - F₀) ^ 3 *
        (10 * benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 -
      24 * benchmarkF ^ 2 * benchmarkGamma * benchmarkZeta ^ 2 * A₀ ^ 3 *
        (benchmarkGamma * A₀ ^ 3 - F₀) ^ 2 * (10 * benchmarkGamma * A₀ ^ 3 - F₀) *
        (2 * benchmarkGamma * A₀ ^ 3 + F₀) = 0 := by
    rcases hcub with h10 | h1 <;>
      [rw [show 10 * benchmarkGamma * A₀ ^ 3 - F₀ = 0 by linarith];
       rw [show benchmarkGamma * A₀ ^ 3 - F₀ = 0 by linarith]] <;> ring
  rw [jumpFn_eq_factored, hid, zero_add]
  positivity

/-! ### 2. Upper-Lobe Exclusion (`low`) and Lower-Lobe Exclusion (`high`) -/

private lemma jct_pos_box {qx px rx qy py ry : ℤ} (hqx : 0 < qx) (hpx : px < rx)
    (hqy : 0 < qy) (hpy : py < ry)
    (hcert : let res := lHomShift2DFast qx px rx qy py ry jctRows
      (res.length == jctRows.length &&
        res.all (fun xs ↦ xs.length == 22 && xs.all (· > 0))) = true) :
    ∀ c ∈ Set.Icc ((px : ℝ) / qx) ((rx : ℝ) / qx),
      ∀ t ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy), 0 < lEval2D jctRows c t :=
  lEval2D_pos_Icc hqx hpx hqy hpy jctRows_nonempty jctRows_row_len hcert

/-- For `F₀ ∈ (0, 92074 / 1000000]`, the benchmark jump polynomial is strictly positive across the
entire upper-lobe region `F₀ ≤ 10 * benchmarkGamma * A₀ ^ 3` and `benchmarkGamma * A₀ ^ 3 ≤ F₀`. -/
theorem lowBand_upperLobe_no_jump {A₀ F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Ioc (0 : ℝ) (92074 / 1000000))
    (hlo : F₀ ≤ 10 * benchmarkGamma * A₀ ^ 3) (hhi : benchmarkGamma * A₀ ^ 3 ≤ F₀) :
    0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  set s := Real.signedCbrt (F₀ / benchmarkGamma)
  have hs_pos : 0 < s := Real.signedCbrt_pos_iff.mpr (div_pos hF0.1 hγ)
  have hs_cube : benchmarkGamma * s ^ 3 = F₀ := by
    rw [show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    field_simp [hγ.ne']
  have hs2_mem : s ^ 2 ∈ Set.Icc (0 : ℝ) (557041 / 500000) := by
    refine ⟨sq_nonneg s, ?_⟩
    have hs6 : (s ^ 2) ^ 3 = (F₀ / benchmarkGamma) ^ 2 := by
      rw [show (s ^ 2) ^ 3 = (s ^ 3) ^ 2 by ring,
        show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    have hpow : (s ^ 2) ^ 3 < (557041 / 500000 : ℝ) ^ 3 := by
      rw [hs6, benchmarkGamma_def]
      nlinarith [hF0.1, hF0.2]
    by_contra! hlt
    exact absurd hpow (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hlt.le 3))
  set c := A₀ / s
  have hc_pos : 0 < c := by
    have h1 : 0 < benchmarkGamma * A₀ ^ 3 := by linarith [hF0.1]
    have hA03 : 0 < A₀ ^ 3 := (mul_pos_iff_of_pos_left hγ).mp h1
    have hA0 : 0 < A₀ := by
      by_contra! hle
      exact absurd (Odd.pow_nonpos (by decide : Odd 3) hle) (not_le_of_gt hA03)
    exact div_pos hA0 hs_pos
  have hcs : c * s = A₀ := div_mul_cancel₀ A₀ hs_pos.ne'
  have hc_mem : c ∈ Set.Icc (116 / 250 : ℝ) 1 := by
    have hlo' : 1 ≤ 10 * c ^ 3 := by
      have hmul : benchmarkGamma * s ^ 3 ≤ benchmarkGamma * s ^ 3 * (10 * c ^ 3) := by
        calc
          benchmarkGamma * s ^ 3 = F₀ := hs_cube
          _ ≤ 10 * benchmarkGamma * A₀ ^ 3 := hlo
          _ = benchmarkGamma * s ^ 3 * (10 * c ^ 3) := by rw [← hcs]; ring
      exact (le_mul_iff_one_le_right (by positivity)).mp hmul
    have hhi' : c ^ 3 ≤ 1 := by
      have hmul : benchmarkGamma * s ^ 3 * c ^ 3 ≤ benchmarkGamma * s ^ 3 * 1 := by
        calc
          benchmarkGamma * s ^ 3 * c ^ 3 = benchmarkGamma * A₀ ^ 3 := by rw [← hcs]; ring
          _ ≤ F₀ := hhi
          _ = benchmarkGamma * s ^ 3 * 1 := by rw [hs_cube, mul_one]
      exact le_of_mul_le_mul_left hmul (by positivity)
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have : 10 * c ^ 3 < 10 * (116 / 250 : ℝ) ^ 3 := by
        have := pow_lt_pow_left₀ hlt hc_pos.le (by norm_num : 3 ≠ 0)
        linarith
      linarith [show 10 * (116 / 250 : ℝ) ^ 3 < 1 by norm_num]
    · by_contra! hlt
      have : (1 : ℝ) ^ 3 < c ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 3 ≠ 0)
      linarith
  have hjct_pos : 0 < lEval2D jctRows c (s ^ 2) := by
    by_cases h1 : c ≤ 165 / 250
    · exact jct_pos_box (qx := 250) (px := 116) (rx := 165) (qy := 500000) (py := 0)
        (ry := 557041) (by decide) (by decide) (by decide) (by decide) (by decide) c
        ⟨by linarith [hc_mem.1], by linarith⟩ (s ^ 2)
        ⟨by linarith [hs2_mem.1], by linarith [hs2_mem.2]⟩
    · by_cases h2 : c ≤ 669 / 1000
      · exact jct_pos_box (qx := 1000) (px := 660) (rx := 669) (qy := 500000) (py := 0)
          (ry := 557041) (by decide) (by decide) (by decide) (by decide) (by decide) c
          ⟨by linarith, by linarith⟩ (s ^ 2)
          ⟨by linarith [hs2_mem.1], by linarith [hs2_mem.2]⟩
      · exact jct_pos_box (qx := 1000) (px := 669) (rx := 1000) (qy := 500000) (py := 0)
          (ry := 557041) (by decide) (by decide) (by decide) (by decide) (by decide) c
          ⟨by linarith, by linarith [hc_mem.2]⟩ (s ^ 2)
          ⟨by linarith [hs2_mem.1], by linarith [hs2_mem.2]⟩
  have hid := lEval2D_jctRows c s
  rw [hcs, hs_cube] at hid
  have hs11 : 0 < s ^ 11 := pow_pos hs_pos 11
  have hmul : 0 < s ^ 11 * lEval2D jctRows c (s ^ 2) := mul_pos hs11 hjct_pos
  rw [hid] at hmul
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hmul

/-- For `F₀ ∈ [73852 / 100000, 653208 / 100000]`, the benchmark jump polynomial is strictly
positive across the entire lower-lobe region `0 ≤ A₀` and `10 * benchmarkGamma * A₀ ^ 3 ≤ F₀`. -/
theorem highBand_lowerLobe_no_jump {A₀ F₀ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (73852 / 100000 : ℝ) (653208 / 100000))
    (hA0 : 0 ≤ A₀) (hhi : 10 * benchmarkGamma * A₀ ^ 3 ≤ F₀) :
    0 < jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith [hF0.1]
  set s := Real.signedCbrt (F₀ / benchmarkGamma)
  have hs_pos : 0 < s := Real.signedCbrt_pos_iff.mpr (div_pos hF0_pos hγ)
  have hs_cube : benchmarkGamma * s ^ 3 = F₀ := by
    rw [show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    field_simp [hγ.ne']
  have hs2_mem : s ^ 2 ∈ Set.Icc (446409 / 100000 : ℝ) (1909237 / 100000) := by
    have hs6 : (s ^ 2) ^ 3 = (F₀ / benchmarkGamma) ^ 2 := by
      rw [show (s ^ 2) ^ 3 = (s ^ 3) ^ 2 by ring,
        show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    have hpow : (446409 / 100000 : ℝ) ^ 3 < (s ^ 2) ^ 3 ∧
        (s ^ 2) ^ 3 < (1909237 / 100000 : ℝ) ^ 3 := by
      rw [hs6, benchmarkGamma_def]
      constructor <;> nlinarith [hF0.1, hF0.2]
    constructor <;> by_contra! h <;>
      [exact absurd hpow.1 (not_lt_of_ge (pow_le_pow_left₀ (sq_nonneg s) h.le 3));
       exact absurd hpow.2 (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) h.le 3))]
  set c := A₀ / s
  have hc_nn : 0 ≤ c := div_nonneg hA0 hs_pos.le
  have hcs : c * s = A₀ := div_mul_cancel₀ A₀ hs_pos.ne'
  have hc_mem : c ∈ Set.Icc (0 : ℝ) (2321 / 5000) := by
    refine ⟨hc_nn, ?_⟩
    have h10 : 10 * c ^ 3 ≤ 1 := by
      have hmul : benchmarkGamma * s ^ 3 * (10 * c ^ 3) ≤ benchmarkGamma * s ^ 3 * 1 := by
        calc
          benchmarkGamma * s ^ 3 * (10 * c ^ 3) = 10 * benchmarkGamma * A₀ ^ 3 := by
            rw [← hcs]; ring
          _ ≤ F₀ := hhi
          _ = benchmarkGamma * s ^ 3 * 1 := by rw [hs_cube, mul_one]
      exact le_of_mul_le_mul_left hmul (by positivity)
    by_contra! hlt
    have hpow : (2321 / 5000 : ℝ) ^ 3 < c ^ 3 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (1 : ℝ) < 10 * (2321 / 5000 : ℝ) ^ 3 by norm_num]
  have hjct_pos : 0 < lEval2D jctRows c (s ^ 2) := by
    by_cases h1 : c ≤ 21 / 50
    · exact jct_pos_box (qx := 50) (px := 0) (rx := 21) (qy := 100000) (py := 446409)
        (ry := 1909237) (by decide) (by decide) (by decide) (by decide) (by decide) c
        ⟨by linarith [hc_mem.1], by linarith⟩ (s ^ 2) hs2_mem
    · by_cases h2 : c ≤ 211 / 500
      · exact jct_pos_box (qx := 500) (px := 210) (rx := 211) (qy := 100000) (py := 446409)
          (ry := 1909237) (by decide) (by decide) (by decide) (by decide) (by decide) c
          ⟨by linarith, by linarith⟩ (s ^ 2) hs2_mem
      · by_cases h3 : c ≤ 23 / 50
        · exact jct_pos_box (qx := 500) (px := 211) (rx := 230) (qy := 100000) (py := 446409)
            (ry := 1909237) (by decide) (by decide) (by decide) (by decide) (by decide) c
            ⟨by linarith, by linarith⟩ (s ^ 2) hs2_mem
        · exact jct_pos_box (qx := 5000) (px := 2300) (rx := 2321) (qy := 100000) (py := 446409)
            (ry := 1909237) (by decide) (by decide) (by decide) (by decide) (by decide) c
            ⟨by linarith, by linarith [hc_mem.2]⟩ (s ^ 2) hs2_mem
  have hid := lEval2D_jctRows c s
  rw [hcs, hs_cube] at hid
  have hs11 : 0 < s ^ 11 := pow_pos hs_pos 11
  have hmul : 0 < s ^ 11 * lEval2D jctRows c (s ^ 2) := mul_pos hs11 hjct_pos
  rw [hid] at hmul
  exact (mul_pos_iff_of_pos_left (by norm_num)).mp hmul

/-! ### 3. Lower-Lobe Convex-Dip Root-Count Certificates (`F₀ ≤ 73850 / 100000`) -/

private def jkwRows : List (List ℤ) :=
  [
    [20000000000000000000000000, 0, -18792000000000000000000000, 46980000000000000000000, 0,
     22071204000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -29754000000000000000000000, 0, 33842512800000000000000000, -36785340000000000000000,
     0, 6912701092800000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 8092774800000000000000000, 0, -18779504635440000000000000,
     -864087636600000000000, 0, 541264495566240000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 3897995338440000000000000, 0, 3256608048323544000000000,
     721685994088320000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1457655356809638000000000, 0, -226032053348461824000000,
     -35317508335697160000, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 175704603970093371000000, 0,
     5530721805370175256000, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9217869675616958760000, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180439798900201967727]
  ]

private def nGlowRows : List (List ℤ) :=
  [
    [16000000000000000000000, -60000000000000000000, 0, -46980000000000000000, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 38000000000000000000000, 0, -72036000000000000000000, 93960000000000000000, 0,
     -23542617600000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -20671200000000000000000, 0, 63957444480000000000000, 3310680600000000000, 0,
     -2534657067360000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -14934848040000000000000, 0, -15250186688616000000000,
     -3686773916160000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7446515232744000000000, 0, 1347147188964864000000,
     225526873152600000, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1121996193934185000000, 0, -40026509447123448000, 0,
     0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70635016671394320000, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1613127193232967783]
  ]

private def ddJkwRows : List (List ℤ) :=
  [
    [-800000000000000000000, 6000000000000000000, 0, 9396000000000000000, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0],
    [0, -3800000000000000000000, 0, 14407200000000000000000, -23490000000000000000, 0,
     8239916160000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5167800000000000000000, 0, -22385105568000000000000, -1324272240000000000, 0,
     1267328533680000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 5973939216000000000000, 0, 7625093344308000000000, 2027725653888000000,
     0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4095583378009200000000, 0, -875645672827161600000,
     -157868811206820000, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 785397335753929500000, 0, 32021207557698758400, 0, 0,
     0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60039764170685172000, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1613127193232967783]
  ]

private def GkuRows : List (List ℤ) :=
  [
    [0, 0, -3132000000, 11745000, 0, 9196335],
    [-95000000000, 0, 180090000000, -234900000, 0, 58856544],
    [660000000000, 0, -2042064000000, -105705000, 0, 80927748],
    [6090000000000, 0, 6218586000000, 1503360000, 0, 0],
    [-38780000000000, 0, -7015680000000, -1174500000, 0, 0],
    [74625000000000, 0, 2662200000000, 0, 0, 0],
    [-60000000000000, 0, 0, 0, 0, 0],
    [17500000000000, 0, 0, 0, 0, 0]
  ]

private lemma lEval2D_jkwRows (k F₀ : ℝ) :
    F₀ ^ 7 * lEval2D jkwRows k (F₀ ^ 2) =
      4 * 10 ^ 27 * jumpFn (k * F₀) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  simp only [jkwRows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil]
  rw [jumpFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  ring

private lemma jkwRows_deriv1 :
    jkwRows.map lDeriv1 = nGlowRows.map (fun r ↦ 0 :: lScale (-2349) r) := by
  decide

private lemma lEval2D_jkwRows_deriv1 (k w : ℝ) :
    lEval2D (jkwRows.map lDeriv1) k w = -2349 * k * lEval2D nGlowRows k w := by
  rw [jkwRows_deriv1]
  have heq : nGlowRows.map (fun r ↦ 0 :: lScale (-2349) r) =
      (nGlowRows.map (lScale (-2349))).map (0 :: ·) := by rfl
  rw [heq, lEval2D_map_cons_zero, lEval2D_map_lScale]
  ring

private lemma jkwRows_deriv2 :
    (jkwRows.map lDeriv1).map lDeriv1 = ddJkwRows.map (lScale (20 * 2349)) := by
  decide

private lemma lEval2D_jkwRows_deriv2 (k w : ℝ) :
    lEval2D ((jkwRows.map lDeriv1).map lDeriv1) k w = 46980 * lEval2D ddJkwRows k w := by
  rw [jkwRows_deriv2, lEval2D_map_lScale]
  norm_num

private lemma lEval2D_GkuRows (k w : ℝ) :
    12 * 10 ^ 15 * lEval2D GkuRows k (benchmarkGamma * k ^ 3 * w) =
      k * lEval2D (jkwRows.map lDeriv1) k w := by
  rw [lEval2D_jkwRows_deriv1]
  simp only [GkuRows, nGlowRows, lEval2D_cons, lEval2D_nil, lEval_cons, lEval_nil,
    benchmarkGamma_def]
  ring

private lemma jkw_pos_of_ge_ten {F₀ k : ℝ} (hF0 : 0 < F₀) (hk : 10 ≤ k)
    (hu_lt : 10 * benchmarkGamma * k ^ 3 * F₀ ^ 2 < 1) :
    0 < jumpFn (k * F₀) benchmarkGamma benchmarkZeta benchmarkF F₀ := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hk_pos : 0 < k := by linarith
  have hk3 : (1000 : ℝ) ≤ k ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hk 3
    norm_num at h
    exact h
  set u := benchmarkGamma * k ^ 3 * F₀ ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_10 : 10 * u < 1 := by simp only [u]; linarith
  have h1u : 0 ≤ 1 - u := by linarith
  have h10u : 0 ≤ 1 - 10 * u := by linarith
  have hcore : 0 < 3 * benchmarkF ^ 2 * benchmarkGamma * k ^ 3 * (2 * u + 1) ^ 2 -
      2 * (1 - u) ^ 3 * (1 - 10 * u) ^ 2 := by
    have h2u : (1 : ℝ) ≤ (2 * u + 1) ^ 2 := by nlinarith
    have hleft : 2349 / 1000 ≤ 3 * benchmarkF ^ 2 * benchmarkGamma * k ^ 3 * (2 * u + 1) ^ 2 := by
      rw [benchmarkF_def, benchmarkGamma_def]
      have h3 : (2349 / 1000 : ℝ) ≤ 3 * (1 / 10 : ℝ) ^ 2 * (783 / 10000) * k ^ 3 := by linarith
      nlinarith
    have hright : 2 * (1 - u) ^ 3 * (1 - 10 * u) ^ 2 ≤ 2 := by
      have h1 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ h1u (by linarith)
      have h2 : (1 - 10 * u) ^ 2 ≤ 1 := pow_le_one₀ h10u (by linarith)
      have h4 : (1 - u) ^ 3 * (1 - 10 * u) ^ 2 ≤ 1 := by
        simpa only [one_mul] using mul_le_mul h1 h2 (by positivity) (by norm_num)
      linarith
    linarith
  have hid : jumpFn (k * F₀) benchmarkGamma benchmarkZeta benchmarkF F₀ =
      8 * benchmarkZeta ^ 2 * F₀ ^ 7 * (1 - u) ^ 4 * (1 - 10 * u) ^ 2 * (5 * u + 1) +
      24 * benchmarkF ^ 2 * benchmarkGamma * benchmarkZeta ^ 2 * k ^ 3 * F₀ ^ 7 *
        (1 - u) ^ 2 * (1 - 10 * u) * (2 * u + 1) +
      3 * benchmarkF ^ 2 * benchmarkGamma * k ^ 2 * F₀ ^ 7 *
        (3 * benchmarkF ^ 2 * benchmarkGamma * k ^ 3 * (2 * u + 1) ^ 2 -
          2 * (1 - u) ^ 3 * (1 - 10 * u) ^ 2) := by
    rw [jumpFn_eq_factored]
    simp only [u]
    ring
  have ht1 : 0 ≤ 8 * benchmarkZeta ^ 2 * F₀ ^ 7 * (1 - u) ^ 4 * (1 - 10 * u) ^ 2 *
      (5 * u + 1) := by positivity
  have ht3 : 0 ≤ 24 * benchmarkF ^ 2 * benchmarkGamma * benchmarkZeta ^ 2 * k ^ 3 * F₀ ^ 7 *
      (1 - u) ^ 2 * (1 - 10 * u) * (2 * u + 1) := by positivity
  have ht24 : 0 < 3 * benchmarkF ^ 2 * benchmarkGamma * k ^ 2 * F₀ ^ 7 *
      (3 * benchmarkF ^ 2 * benchmarkGamma * k ^ 3 * (2 * u + 1) ^ 2 -
        2 * (1 - u) ^ 3 * (1 - 10 * u) ^ 2) := by
    have hF2 : 0 < benchmarkF ^ 2 := by rw [benchmarkF_def]; norm_num
    positivity
  linarith

private lemma lowerLobe_dip_band {F₀ r₁ r₂ r₃ : ℝ}
    (hF0_pos : 0 < F₀) (hr₁ : 0 < r₁) (hr₃ : 10 * benchmarkGamma * r₃ ^ 3 < F₀)
    (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₃ : jumpFn r₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    {w0 w1 ka kb ktop ulo : ℝ} (hw : F₀ ^ 2 ∈ Set.Icc w0 w1)
    (hw0 : 0 ≤ w0) (hka : 0 < ka) (hkb : ka < kb) (hktop : kb < ktop)
    (hulo : ulo ≤ benchmarkGamma * kb ^ 3 * w0)
    (htop : (w0 = 0 ∧ ktop = 10) ∨ (0 < w0 ∧ 1 ≤ 10 * benchmarkGamma * ktop ^ 3 * w0))
    (hng : ∀ k ∈ Set.Icc (0 : ℝ) ka, ∀ w ∈ Set.Icc w0 w1, 0 < lEval2D nGlowRows k w)
    (hdd : ∀ k ∈ Set.Icc ka kb, ∀ w ∈ Set.Icc w0 w1, 0 < lEval2D ddJkwRows k w)
    (hgku : ∀ k ∈ Set.Icc kb ktop, ∀ u ∈ Set.Icc ulo (1 / 10), 0 < lEval2D GkuRows k u) :
    False := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  set w := F₀ ^ 2
  set k₁ := r₁ / F₀
  set k₂ := r₂ / F₀
  set k₃ := r₃ / F₀
  have hk₁ : 0 < k₁ := div_pos hr₁ hF0_pos
  have hk₁₂ : k₁ < k₂ := div_lt_div_of_pos_right hord.1 hF0_pos
  have hk₂₃ : k₂ < k₃ := div_lt_div_of_pos_right hord.2 hF0_pos
  have hk₃ : 0 < k₃ := hk₁.trans (hk₁₂.trans hk₂₃)
  have hf_root : ∀ r k : ℝ, k = r / F₀ → jumpFn r benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 →
      lEval2D jkwRows k w = 0 := by
    intro r k hk hz
    have hid := lEval2D_jkwRows k F₀
    have hkF : k * F₀ = r := by rw [hk, div_mul_cancel₀ _ hF0_pos.ne']
    rw [hkF, hz, mul_zero] at hid
    dsimp only [w]
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 7 hF0_pos.ne')
  have hf₁ : lEval2D jkwRows k₁ w = 0 := hf_root r₁ k₁ rfl hz₁
  have hf₂ : lEval2D jkwRows k₂ w = 0 := hf_root r₂ k₂ rfl hz₂
  have hf₃ : lEval2D jkwRows k₃ w = 0 := hf_root r₃ k₃ rfl hz₃
  have hu3 : 10 * benchmarkGamma * k₃ ^ 3 * w < 1 := by
    have heq : 10 * benchmarkGamma * k₃ ^ 3 * w * F₀ = 10 * benchmarkGamma * r₃ ^ 3 := by
      simp only [k₃, w]; field_simp [hF0_pos.ne']
    nlinarith [hF0_pos]
  have hk₃_top : k₃ < ktop := by
    rcases htop with ⟨-, rfl⟩ | ⟨hw0_pos, htop_bd⟩
    · by_contra! hle
      have hpos := jkw_pos_of_ge_ten hF0_pos hle hu3
      rw [show k₃ * F₀ = r₃ from div_mul_cancel₀ _ hF0_pos.ne', hz₃] at hpos
      linarith
    · have hktop_pos : 0 < ktop := hka.trans (hkb.trans hktop)
      have hw_pos : 0 < w := pow_pos hF0_pos 2
      have h1 : 1 ≤ 10 * benchmarkGamma * ktop ^ 3 * w := by
        have : 0 ≤ 10 * benchmarkGamma * ktop ^ 3 := by positivity
        nlinarith [hw.1]
      have hmul : 10 * benchmarkGamma * w * k₃ ^ 3 < 10 * benchmarkGamma * w * ktop ^ 3 := by
        linarith [show 10 * benchmarkGamma * w * k₃ ^ 3 = 10 * benchmarkGamma * k₃ ^ 3 * w by ring,
          show 10 * benchmarkGamma * w * ktop ^ 3 = 10 * benchmarkGamma * ktop ^ 3 * w by ring]
      have hpow : k₃ ^ 3 < ktop ^ 3 := (mul_lt_mul_iff_right₀ (by positivity)).mp hmul
      by_contra! hle
      exact absurd hpow (not_lt_of_ge (pow_le_pow_left₀ hktop_pos.le hle 3))
  have hf_diff : Differentiable ℝ (fun k ↦ lEval2D jkwRows k w) :=
    fun k ↦ (lEval2D_hasDerivAt_lDeriv1 jkwRows k w).differentiableAt
  have hd_eq : (deriv fun k ↦ lEval2D jkwRows k w) = fun k ↦ lEval2D (jkwRows.map lDeriv1) k w :=
    funext fun k ↦ (lEval2D_hasDerivAt_lDeriv1 jkwRows k w).deriv
  have hdf_cont : Continuous (deriv fun k ↦ lEval2D jkwRows k w) := by
    rw [hd_eq]; exact continuous_lEval2D_fst _ w
  have hdec : ∀ k ∈ Set.Ioo 0 ka, deriv (fun z ↦ lEval2D jkwRows z w) k < 0 := by
    intro k hk
    rw [hd_eq]; dsimp only; rw [lEval2D_jkwRows_deriv1]
    have hpos := hng k ⟨hk.1.le, hk.2.le⟩ w hw
    nlinarith [hk.1]
  have hcvx : ∀ k ∈ Set.Ioo ka kb, 0 < deriv (deriv fun z ↦ lEval2D jkwRows z w) k := by
    intro k hk
    rw [hd_eq, (lEval2D_hasDerivAt_lDeriv1 (jkwRows.map lDeriv1) k w).deriv,
      lEval2D_jkwRows_deriv2]
    have hpos := hdd k ⟨hk.1.le, hk.2.le⟩ w hw
    linarith
  have hinc : ∀ k ∈ Set.Ioo kb (max kb k₃), 0 < deriv (fun z ↦ lEval2D jkwRows z w) k := by
    intro k hk
    have hk_pos : 0 < k := hka.trans (hkb.trans hk.1)
    have hk_lt_k3 : k < k₃ := (lt_max_iff.mp hk.2).resolve_left (not_lt_of_gt hk.1)
    have hk_top : k < ktop := hk_lt_k3.trans hk₃_top
    set u := benchmarkGamma * k ^ 3 * w
    have hu_lo : ulo ≤ u := by
      have hkb_pos : 0 < kb := hka.trans hkb
      have hpow : kb ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ hkb_pos.le hk.1.le 3
      have hmul : kb ^ 3 * w0 ≤ k ^ 3 * w := mul_le_mul hpow hw.1 hw0 (pow_nonneg hk_pos.le 3)
      have := mul_le_mul_of_nonneg_left hmul hγ.le
      linarith
    have hu_hi : u ≤ 1 / 10 := by
      have hw_nn : 0 ≤ w := sq_nonneg F₀
      have hpow : k ^ 3 ≤ k₃ ^ 3 := pow_le_pow_left₀ hk_pos.le hk_lt_k3.le 3
      have : benchmarkGamma * k ^ 3 * w ≤ benchmarkGamma * k₃ ^ 3 * w := by
        nlinarith [mul_nonneg hγ.le hw_nn]
      linarith
    have hpos := hgku k ⟨hk.1.le, hk_top.le⟩ u ⟨hu_lo, hu_hi⟩
    have hid := lEval2D_GkuRows k w
    rw [← (lEval2D_hasDerivAt_lDeriv1 jkwRows k w).deriv] at hid
    have hmul_pos : 0 < k * deriv (fun z ↦ lEval2D jkwRows z w) k := by linarith
    exact (mul_pos_iff_of_pos_left hk_pos).mp hmul_pos
  exact at_most_two_roots_of_convex_dip hf_diff hdf_cont hdec hcvx hinc
    ⟨hk₁.le, (hk₁₂.trans hk₂₃).le.trans (le_max_right kb k₃)⟩ ⟨hk₃.le, le_max_right kb k₃⟩
    ⟨hk₁₂, hk₂₃⟩ hf₁ hf₂ hf₃

private def boxCert2D (qx px rx qy py ry : ℤ) (ncol : ℕ) (xss : List (List ℤ)) : Bool :=
  let res := lHomShift2DFast qx px rx qy py ry xss
  res.length == xss.length && res.all (fun xs ↦ xs.length == ncol && xs.all (· > 0))

private def lowerBandCertBool (qw w0 w1 qka ka1 qkb kb0 kb1 qkt kt0 kt1 qu u0 u1 : ℤ) : Bool :=
  0 < qw && w0 < w1 && 0 ≤ w0 && 0 < qka && 0 < ka1 && 0 < qkb && kb0 < kb1 &&
    0 < qkt && kt0 < kt1 && 0 < qu && u0 < u1 &&
    ka1 * qkb == kb0 * qka && kb1 * qkt == kt0 * qkb && 10 * u1 == qu &&
    10000 * u0 * qkb ^ 3 * qw ≤ 783 * kb1 ^ 3 * w0 * qu &&
    ((w0 == 0 && kt1 == 10 * qkt) ||
      (0 < w0 && 1000 * qkt ^ 3 * qw ≤ 783 * kt1 ^ 3 * w0)) &&
    boxCert2D qka 0 ka1 qw w0 w1 20 nGlowRows &&
    boxCert2D qkb kb0 kb1 qw w0 w1 20 ddJkwRows &&
    boxCert2D qkt kt0 kt1 qu u0 u1 6 GkuRows

private lemma lowerLobe_dip_band_cert {F₀ r₁ r₂ r₃ : ℝ}
    (hF0_pos : 0 < F₀) (hr₁ : 0 < r₁) (hr₃ : 10 * benchmarkGamma * r₃ ^ 3 < F₀)
    (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₃ : jumpFn r₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    {qw w0 w1 qka ka1 qkb kb0 kb1 qkt kt0 kt1 qu u0 u1 : ℤ}
    (hcert : lowerBandCertBool qw w0 w1 qka ka1 qkb kb0 kb1 qkt kt0 kt1 qu u0 u1 = true)
    (hw : F₀ ^ 2 ∈ Set.Icc ((w0 : ℝ) / qw) ((w1 : ℝ) / qw)) :
    False := by
  dsimp only [lowerBandCertBool] at hcert
  repeat rw [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqw, hw01⟩, hw0_nn⟩, hqka⟩, hka_pos⟩, hqkb⟩,
    hkb01⟩, hqkt⟩, hkt01⟩, hqu⟩, hu01⟩, hka_eqZ⟩, hkb_eqZ⟩, hu1_eqZ⟩, huloZ⟩, htopZ⟩,
    hc1⟩, hc2⟩, hc3⟩
  simp only [decide_eq_true_eq] at hqw hw01 hw0_nn hqka hka_pos hqkb hkb01 hqkt hkt01
  simp only [decide_eq_true_eq] at hqu hu01 huloZ
  simp only [beq_iff_eq] at hka_eqZ hkb_eqZ hu1_eqZ
  have hqwR : (0 : ℝ) < qw := Int.cast_pos.mpr hqw
  have hqkaR : (0 : ℝ) < qka := Int.cast_pos.mpr hqka
  have hqkbR : (0 : ℝ) < qkb := Int.cast_pos.mpr hqkb
  have hqktR : (0 : ℝ) < qkt := Int.cast_pos.mpr hqkt
  have hquR : (0 : ℝ) < qu := Int.cast_pos.mpr hqu
  have hka_posR : 0 < (ka1 : ℝ) / qka := div_pos (Int.cast_pos.mpr hka_pos) hqkaR
  have hkb_ltR : (kb0 : ℝ) / qkb < (kb1 : ℝ) / qkb :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hkb01) hqkbR
  have hkt_ltR : (kt0 : ℝ) / qkt < (kt1 : ℝ) / qkt :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hkt01) hqktR
  have hw0_nnR : 0 ≤ (w0 : ℝ) / qw := div_nonneg (by exact_mod_cast hw0_nn) hqwR.le
  have hka_eq : (kb0 : ℝ) / qkb = (ka1 : ℝ) / qka := by
    have hZ : (ka1 : ℝ) * qkb = kb0 * qka := by exact_mod_cast hka_eqZ
    field_simp [hqkaR.ne', hqkbR.ne']; linarith
  have hkb_eq : (kt0 : ℝ) / qkt = (kb1 : ℝ) / qkb := by
    have hZ : (kb1 : ℝ) * qkt = kt0 * qkb := by exact_mod_cast hkb_eqZ
    field_simp [hqkbR.ne', hqktR.ne']; linarith
  have hu1_eq : (u1 : ℝ) / qu = 1 / 10 := by
    have hZ : (10 : ℝ) * u1 = qu := by exact_mod_cast hu1_eqZ
    field_simp [hquR.ne']; linarith
  have hulo : (u0 : ℝ) / qu ≤ benchmarkGamma * ((kb1 : ℝ) / qkb) ^ 3 * ((w0 : ℝ) / qw) := by
    have hZ : (10000 : ℝ) * u0 * qkb ^ 3 * qw ≤ 783 * kb1 ^ 3 * w0 * qu := by
      exact_mod_cast huloZ
    rw [benchmarkGamma_def]
    have hd : (0 : ℝ) < 10000 * qu * qkb ^ 3 * qw := by positivity
    rw [← sub_nonneg]
    have hid : 783 / 10000 * ((kb1 : ℝ) / qkb) ^ 3 * ((w0 : ℝ) / qw) - (u0 : ℝ) / qu =
        (783 * (kb1 : ℝ) ^ 3 * w0 * qu - 10000 * u0 * qkb ^ 3 * qw) /
          (10000 * qu * qkb ^ 3 * qw) := by
      field_simp [hquR.ne', hqkbR.ne', hqwR.ne']
    rw [hid]; exact div_nonneg (by linarith) hd.le
  have htop : ((w0 : ℝ) / qw = 0 ∧ (kt1 : ℝ) / qkt = 10) ∨
      (0 < (w0 : ℝ) / qw ∧
        1 ≤ 10 * benchmarkGamma * ((kt1 : ℝ) / qkt) ^ 3 * ((w0 : ℝ) / qw)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htopZ
    rcases htopZ with ⟨rfl, hkt⟩ | ⟨hw0_pos, hbd⟩
    · refine Or.inl ⟨by simp, ?_⟩
      have hZ : (kt1 : ℝ) = 10 * qkt := by exact_mod_cast hkt
      field_simp [hqktR.ne']; linarith
    · refine Or.inr ⟨div_pos (Int.cast_pos.mpr hw0_pos) hqwR, ?_⟩
      have hZ : (1000 : ℝ) * qkt ^ 3 * qw ≤ 783 * kt1 ^ 3 * w0 := by exact_mod_cast hbd
      rw [benchmarkGamma_def]
      have hd : (0 : ℝ) < 1000 * qkt ^ 3 * qw := by positivity
      rw [← sub_nonneg]
      have hid : 10 * (783 / 10000 : ℝ) * ((kt1 : ℝ) / qkt) ^ 3 * ((w0 : ℝ) / qw) - 1 =
          (783 * (kt1 : ℝ) ^ 3 * w0 - 1000 * qkt ^ 3 * qw) / (1000 * qkt ^ 3 * qw) := by
        field_simp [hqktR.ne', hqwR.ne']; ring
      rw [hid]; exact div_nonneg (by linarith) hd.le
  have hng := lEval2D_pos_Icc (nx := 19) (xss := nGlowRows)
    hqka hka_pos hqw hw01 (by decide) (by decide) (by dsimp only [boxCert2D] at hc1; exact hc1)
  have hdd := lEval2D_pos_Icc (nx := 19) (xss := ddJkwRows)
    hqkb hkb01 hqw hw01 (by decide) (by decide) (by dsimp only [boxCert2D] at hc2; exact hc2)
  have hgku := lEval2D_pos_Icc (nx := 5) (xss := GkuRows)
    hqkt hkt01 hqu hu01 (by decide) (by decide) (by dsimp only [boxCert2D] at hc3; exact hc3)
  simp only [Int.cast_zero, zero_div] at hng
  rw [← hka_eq] at hka_posR hng
  rw [hkb_eq] at hkt_ltR hgku
  rw [hu1_eq] at hgku
  exact lowerLobe_dip_band hF0_pos hr₁ hr₃ hord hz₁ hz₂ hz₃ hw hw0_nnR hka_posR hkb_ltR hkt_ltR
    hulo htop hng hdd hgku

private lemma lowerCert0 :
    lowerBandCertBool 783 0 1 20 99 20 99 199 20 199 200 10 0 1 = true := by decide

private lemma lowerCert1 :
    lowerBandCertBool 156600 200 783 5 18 20 72 129 100 645 1001 2500 67 250 = true := by decide

private lemma lowerCert2 :
    lowerBandCertBool 400 2 5 5 14 5 14 21 25 105 159 1000 29 100 = true := by decide

private lemma lowerCert3 :
    lowerBandCertBool 80 1 2 10 23 20 46 65 100 325 469 2000 67 200 = true := by decide

private lemma lowerCert4 :
    lowerBandCertBool 40 1 2 10 19 20 38 51 100 255 373 2500 81 250 = true := by decide

private lemma lowerCert5 :
    lowerBandCertBool 220 11 20 20 33 20 33 42 50 105 148 5000 181 500 = true := by decide

private lemma lowerCert6 :
    lowerBandCertBool 220 20 33 20 29 20 29 36 100 180 243 2000 83 200 = true := by decide

private lemma lowerCert7 :
    lowerBandCertBool 100 15 23 10 13 20 26 31 100 155 206 10000 437 1000 = true := by decide

private lemma lowerCert8 :
    lowerBandCertBool 100 23 33 4 5 20 25 28 100 140 179 5000 247 500 = true := by decide

private lemma lowerCert9 :
    lowerBandCertBool 100 33 43 5 6 10 12 13 100 130 159 10000 567 1000 = true := by decide

private lemma lowerCert10 :
    lowerBandCertBool 100 43 50 5 6 20 24 25 20 25 29 10000 657 1000 = true := by decide

private lemma lowerCert11 :
    lowerBandCertBool 1000000 500000 545383 5 6 20 24 25 100 125 138 2500 191 250 = true := by
  decide

/-- For `F₀ ∈ (0, 73850 / 100000]`, the benchmark jump polynomial admits at most two roots in the
lower lobe `0 < A₀` and `10 * benchmarkGamma * A₀ ^ 3 < F₀`. -/
theorem lowerLobe_at_most_two_jumps {F₀ r₁ r₂ r₃ : ℝ}
    (hF0 : F₀ ∈ Set.Ioc (0 : ℝ) (73850 / 100000))
    (hr₁ : 0 < r₁) (hr₃ : 10 * benchmarkGamma * r₃ ^ 3 < F₀) (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₃ : jumpFn r₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) :
    False := by
  set w := F₀ ^ 2
  have hw_pos : 0 < w := pow_pos hF0.1 2
  have hw_ub : w ≤ 545383 / 1000000 := by
    have hsq : F₀ ^ 2 ≤ (73850 / 100000 : ℝ) ^ 2 := by nlinarith [hF0.1, hF0.2]
    linarith [show (73850 / 100000 : ℝ) ^ 2 ≤ 545383 / 1000000 by norm_num]
  have hb : ∀ {qw w0 w1 qka ka1 qkb kb0 kb1 qkt kt0 kt1 qu u0 u1 : ℤ},
      lowerBandCertBool qw w0 w1 qka ka1 qkb kb0 kb1 qkt kt0 kt1 qu u0 u1 = true →
      w ∈ Set.Icc ((w0 : ℝ) / qw) ((w1 : ℝ) / qw) → False :=
    fun hcert hw ↦ lowerLobe_dip_band_cert hF0.1 hr₁ hr₃ hord hz₁ hz₂ hz₃ hcert hw
  by_cases h0 : w ≤ 1 / 783
  · exact hb lowerCert0 ⟨by linarith, by linarith⟩
  · by_cases h1 : w ≤ 1 / 200
    · exact hb lowerCert1 ⟨by linarith, by linarith⟩
    · by_cases h2 : w ≤ 1 / 80
      · exact hb lowerCert2 ⟨by linarith, by linarith⟩
      · by_cases h3 : w ≤ 1 / 40
        · exact hb lowerCert3 ⟨by linarith, by linarith⟩
        · by_cases h4 : w ≤ 1 / 20
          · exact hb lowerCert4 ⟨by linarith, by linarith⟩
          · by_cases h5 : w ≤ 1 / 11
            · exact hb lowerCert5 ⟨by linarith, by linarith⟩
            · by_cases h6 : w ≤ 3 / 20
              · exact hb lowerCert6 ⟨by linarith, by linarith⟩
              · by_cases h7 : w ≤ 23 / 100
                · exact hb lowerCert7 ⟨by linarith, by linarith⟩
                · by_cases h8 : w ≤ 33 / 100
                  · exact hb lowerCert8 ⟨by linarith, by linarith⟩
                  · by_cases h9 : w ≤ 43 / 100
                    · exact hb lowerCert9 ⟨by linarith, by linarith⟩
                    · by_cases h10 : w ≤ 1 / 2
                      · exact hb lowerCert10 ⟨by linarith, by linarith⟩
                      · exact hb lowerCert11 ⟨by linarith, by linarith⟩

/-! ### 4. Upper-Lobe Convex-Dip Root-Count Certificates (`92074/10^6 ≤ F₀ ≤ 653210/10^5`) -/

private lemma upperLobe_dip_band {F₀ r₁ r₂ r₃ : ℝ}
    (hF0_pos : 0 < F₀) (hr₁_lo : F₀ < 10 * benchmarkGamma * r₁ ^ 3)
    (hr₃_hi : benchmarkGamma * r₃ ^ 3 < F₀) (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₃ : jumpFn r₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    {t0 t1 c0 ca cb : ℝ}
    (ht : (Real.signedCbrt (F₀ / benchmarkGamma)) ^ 2 ∈ Set.Icc t0 t1)
    (hc0 : 58 / 125 < c0) (hca : c0 < ca) (hcb : ca < cb) (hcb1 : cb < 1)
    (hjct : ∀ c ∈ Set.Icc (58 / 125 : ℝ) c0, ∀ t ∈ Set.Icc t0 t1, 0 < lEval2D jctRows c t)
    (hnd : ∀ c ∈ Set.Icc c0 ca, ∀ t ∈ Set.Icc t0 t1, 0 < lEval2D ndJctRows c t)
    (hdd : ∀ c ∈ Set.Icc ca cb, ∀ t ∈ Set.Icc t0 t1, 0 < lEval2D ddJctRows c t)
    (hd : ∀ c ∈ Set.Icc cb 1, ∀ t ∈ Set.Icc t0 t1, 0 < lEval2D dJctRows c t) :
    False := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  set s := Real.signedCbrt (F₀ / benchmarkGamma)
  have hs_pos : 0 < s := Real.signedCbrt_pos_iff.mpr (div_pos hF0_pos hγ)
  have hs_cube : benchmarkGamma * s ^ 3 = F₀ := by
    rw [show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    field_simp [hγ.ne']
  set t := s ^ 2
  set c₁ := r₁ / s
  set c₂ := r₂ / s
  set c₃ := r₃ / s
  have hc₁₂ : c₁ < c₂ := div_lt_div_of_pos_right hord.1 hs_pos
  have hc₂₃ : c₂ < c₃ := div_lt_div_of_pos_right hord.2 hs_pos
  have hr₁_pos : 0 < r₁ := by
    have h1 : 0 < benchmarkGamma * r₁ ^ 3 := by linarith
    have hr3 : 0 < r₁ ^ 3 := (mul_pos_iff_of_pos_left hγ).mp h1
    by_contra! hle
    exact absurd (Odd.pow_nonpos (by decide : Odd 3) hle) (not_le_of_gt hr3)
  have hc₁_pos : 0 < c₁ := div_pos hr₁_pos hs_pos
  have hc₁_lo : 58 / 125 < c₁ := by
    have h10 : 1 < 10 * c₁ ^ 3 := by
      have hmul : benchmarkGamma * s ^ 3 < benchmarkGamma * s ^ 3 * (10 * c₁ ^ 3) := by
        calc
          benchmarkGamma * s ^ 3 = F₀ := hs_cube
          _ < 10 * benchmarkGamma * r₁ ^ 3 := hr₁_lo
          _ = benchmarkGamma * s ^ 3 * (10 * c₁ ^ 3) := by
            rw [show r₁ = c₁ * s from (div_mul_cancel₀ r₁ hs_pos.ne').symm]
            ring
      exact (lt_mul_iff_one_lt_right (by positivity)).mp hmul
    by_contra! hle
    have hpow := pow_le_pow_left₀ hc₁_pos.le hle 3
    linarith [show (10 : ℝ) * (58 / 125) ^ 3 < 1 by norm_num]
  have hc₃_hi : c₃ < 1 := by
    have h1 : c₃ ^ 3 < 1 := by
      have hmul : benchmarkGamma * s ^ 3 * c₃ ^ 3 < benchmarkGamma * s ^ 3 * 1 := by
        calc
          benchmarkGamma * s ^ 3 * c₃ ^ 3 = benchmarkGamma * r₃ ^ 3 := by
            rw [show r₃ = c₃ * s from (div_mul_cancel₀ r₃ hs_pos.ne').symm]
            ring
          _ < F₀ := hr₃_hi
          _ = benchmarkGamma * s ^ 3 * 1 := by rw [hs_cube, mul_one]
      exact (mul_lt_mul_iff_right₀ (by positivity : 0 < benchmarkGamma * s ^ 3)).mp hmul
    by_contra! hge
    have hpow : (1 : ℝ) ^ 3 ≤ c₃ ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  have hjct_root : ∀ r c : ℝ, c = r / s →
      jumpFn r benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 → lEval2D jctRows c t = 0 := by
    intro r c hc hz
    have hid := lEval2D_jctRows c s
    have hcs : c * s = r := by rw [hc, div_mul_cancel₀ _ hs_pos.ne']
    rw [hcs, hs_cube, hz, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 11 hs_pos.ne')
  have hf₁ : lEval2D jctRows c₁ t = 0 := hjct_root r₁ c₁ rfl hz₁
  have hf₂ : lEval2D jctRows c₂ t = 0 := hjct_root r₂ c₂ rfl hz₂
  have hf₃ : lEval2D jctRows c₃ t = 0 := hjct_root r₃ c₃ rfl hz₃
  have hc₁_gt : c0 < c₁ := by
    by_contra! hle
    have hpos := hjct c₁ ⟨hc₁_lo.le, hle⟩ t ht
    linarith
  have hf_diff : Differentiable ℝ (fun c ↦ lEval2D jctRows c t) :=
    fun c ↦ (lEval2D_hasDerivAt_jctRows c t).differentiableAt
  have hd_eq : (deriv fun c ↦ lEval2D jctRows c t) = fun c ↦ lEval2D dJctRows c t :=
    funext fun c ↦ (lEval2D_hasDerivAt_jctRows c t).deriv
  have hdf_cont : Continuous (deriv fun c ↦ lEval2D jctRows c t) := by
    rw [hd_eq]; exact continuous_lEval2D_fst dJctRows t
  have hdec : ∀ c ∈ Set.Ioo c0 ca, deriv (fun z ↦ lEval2D jctRows z t) c < 0 := by
    intro c hc
    rw [hd_eq]; dsimp only
    have hpos := hnd c ⟨hc.1.le, hc.2.le⟩ t ht
    rw [lEval2D_ndJctRows] at hpos
    linarith
  have hcvx : ∀ c ∈ Set.Ioo ca cb, 0 < deriv (deriv fun z ↦ lEval2D jctRows z t) c := by
    intro c hc
    rw [hd_eq, (lEval2D_hasDerivAt_dJctRows c t).deriv]
    exact hdd c ⟨hc.1.le, hc.2.le⟩ t ht
  have hinc : ∀ c ∈ Set.Ioo cb 1, 0 < deriv (fun z ↦ lEval2D jctRows z t) c := by
    intro c hc
    rw [hd_eq]
    exact hd c ⟨hc.1.le, hc.2.le⟩ t ht
  exact at_most_two_roots_of_convex_dip hf_diff hdf_cont hdec hcvx hinc
    ⟨hc₁_gt.le, (hc₁₂.trans hc₂₃).le.trans hc₃_hi.le⟩
    ⟨hc₁_gt.le.trans (hc₁₂.trans hc₂₃).le, hc₃_hi.le⟩ ⟨hc₁₂, hc₂₃⟩ hf₁ hf₂ hf₃

private def upperSegsPos2D (qt t0 t1 aNum aDen bNum bDen : ℤ) :
    List (ℤ × ℤ × ℤ) → Bool
  | [] => false
  | [(q, p, r)] =>
    0 < q && p < r && aNum * q == p * aDen && r * bDen == bNum * q &&
      boxCert2D q p r qt t0 t1 22 jctRows
  | (q, p, r) :: s :: ss =>
    0 < q && p < r && aNum * q == p * aDen &&
      boxCert2D q p r qt t0 t1 22 jctRows &&
      upperSegsPos2D qt t0 t1 r q bNum bDen (s :: ss)

private lemma upperSegsPos2D_pos {qt t0 t1 aNum aDen bNum bDen : ℤ}
    {segs : List (ℤ × ℤ × ℤ)} (hqt : 0 < qt) (ht01 : t0 < t1)
    (haDen : 0 < aDen) (hbDen : 0 < bDen)
    (hcert : upperSegsPos2D qt t0 t1 aNum aDen bNum bDen segs = true) :
    ∀ c ∈ Set.Icc ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen),
      ∀ t ∈ Set.Icc ((t0 : ℝ) / qt) ((t1 : ℝ) / qt), 0 < lEval2D jctRows c t := by
  induction segs generalizing aNum aDen with
  | nil => simp [upperSegsPos2D] at hcert
  | cons seg rest ih =>
    rcases seg with ⟨q, p, r⟩
    cases rest with
    | nil =>
      dsimp only [upperSegsPos2D] at hcert
      repeat rw [Bool.and_eq_true] at hcert
      rcases hcert with ⟨⟨⟨⟨hq, hpr⟩, haEq⟩, hbEq⟩, hbox⟩
      simp only [decide_eq_true_eq] at hq hpr
      simp only [beq_iff_eq] at haEq hbEq
      have hqR : (0 : ℝ) < q := Int.cast_pos.mpr hq
      have haDenR : (0 : ℝ) < aDen := Int.cast_pos.mpr haDen
      have hbDenR : (0 : ℝ) < bDen := Int.cast_pos.mpr hbDen
      have ha_eq : (aNum : ℝ) / aDen = (p : ℝ) / q := by
        have hZ : (aNum : ℝ) * q = p * aDen := by exact_mod_cast haEq
        field_simp [haDenR.ne', hqR.ne']; linarith
      have hb_eq : (bNum : ℝ) / bDen = (r : ℝ) / q := by
        have hZ : (r : ℝ) * bDen = bNum * q := by exact_mod_cast hbEq
        field_simp [hbDenR.ne', hqR.ne']; linarith
      intro c hc t ht
      rw [ha_eq, hb_eq] at hc
      exact lEval2D_pos_Icc (nx := 21) (xss := jctRows)
        hq hpr hqt ht01 jctRows_nonempty jctRows_row_len
        (by dsimp only [boxCert2D] at hbox; exact hbox) c hc t ht
    | cons s ss =>
      dsimp only [upperSegsPos2D] at hcert
      repeat rw [Bool.and_eq_true] at hcert
      rcases hcert with ⟨⟨⟨⟨hq, hpr⟩, haEq⟩, hbox⟩, hrest⟩
      simp only [decide_eq_true_eq] at hq hpr
      simp only [beq_iff_eq] at haEq
      have hqR : (0 : ℝ) < q := Int.cast_pos.mpr hq
      have haDenR : (0 : ℝ) < aDen := Int.cast_pos.mpr haDen
      have ha_eq : (aNum : ℝ) / aDen = (p : ℝ) / q := by
        have hZ : (aNum : ℝ) * q = p * aDen := by exact_mod_cast haEq
        field_simp [haDenR.ne', hqR.ne']; linarith
      have hbox_pos := lEval2D_pos_Icc (nx := 21) (xss := jctRows)
        hq hpr hqt ht01 jctRows_nonempty jctRows_row_len
        (by dsimp only [boxCert2D] at hbox; exact hbox)
      have hrest_pos := ih hq hrest
      intro c hc t ht
      rcases le_or_gt c ((r : ℝ) / q) with hle | hgt
      · exact hbox_pos c ⟨by rw [← ha_eq]; exact hc.1, hle⟩ t ht
      · exact hrest_pos c ⟨hgt.le, hc.2⟩ t ht

private def upperBandCertBool (qt t0 t1 q01 p01 r01 q12 p12 r12 qc2 pc2 : ℤ)
    (segs : List (ℤ × ℤ × ℤ)) : Bool :=
  0 < qt && t0 < t1 && 0 < q01 && p01 < r01 && 0 < q12 && p12 < r12 &&
    0 < qc2 && pc2 < qc2 && 58 * q01 < 125 * p01 &&
    r01 * q12 == p12 * q01 && r12 * qc2 == pc2 * q12 &&
    upperSegsPos2D qt t0 t1 58 125 p01 q01 segs &&
    boxCert2D q01 p01 r01 qt t0 t1 21 ndJctRows &&
    boxCert2D q12 p12 r12 qt t0 t1 20 ddJctRows &&
    boxCert2D qc2 pc2 qc2 qt t0 t1 21 dJctRows

private lemma upperLobe_dip_band_cert {F₀ r₁ r₂ r₃ : ℝ}
    (hF0_pos : 0 < F₀) (hr₁_lo : F₀ < 10 * benchmarkGamma * r₁ ^ 3)
    (hr₃_hi : benchmarkGamma * r₃ ^ 3 < F₀) (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₃ : jumpFn r₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    {qt t0 t1 q01 p01 r01 q12 p12 r12 qc2 pc2 : ℤ} {segs : List (ℤ × ℤ × ℤ)}
    (hcert : upperBandCertBool qt t0 t1 q01 p01 r01 q12 p12 r12 qc2 pc2 segs = true)
    (ht : (Real.signedCbrt (F₀ / benchmarkGamma)) ^ 2 ∈
      Set.Icc ((t0 : ℝ) / qt) ((t1 : ℝ) / qt)) :
    False := by
  dsimp only [upperBandCertBool] at hcert
  repeat rw [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqt, ht01⟩, hq01⟩, h01⟩, hq12⟩, h12⟩, hqc2⟩, hcb1⟩,
    hc0⟩, hcaEqZ⟩, hcbEqZ⟩, hsegs⟩, hndBox⟩, hddBox⟩, hdBox⟩
  simp only [decide_eq_true_eq] at hqt ht01 hq01 h01 hq12 h12 hqc2 hcb1 hc0
  simp only [beq_iff_eq] at hcaEqZ hcbEqZ
  have hq01R : (0 : ℝ) < q01 := Int.cast_pos.mpr hq01
  have hq12R : (0 : ℝ) < q12 := Int.cast_pos.mpr hq12
  have hqc2R : (0 : ℝ) < qc2 := Int.cast_pos.mpr hqc2
  have hc0R : (58 / 125 : ℝ) < (p01 : ℝ) / q01 := by
    have hZ : (58 : ℝ) * q01 < 125 * p01 := by exact_mod_cast hc0
    rw [div_lt_div_iff₀ (by norm_num) hq01R]
    linarith
  have hcaR : (p01 : ℝ) / q01 < (r01 : ℝ) / q01 :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr h01) hq01R
  have hcbR : (p12 : ℝ) / q12 < (r12 : ℝ) / q12 :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr h12) hq12R
  have hcb1R : (pc2 : ℝ) / qc2 < 1 := (div_lt_one hqc2R).mpr (Int.cast_lt.mpr hcb1)
  have hca_eq : (r01 : ℝ) / q01 = (p12 : ℝ) / q12 := by
    have hZ : (r01 : ℝ) * q12 = p12 * q01 := by exact_mod_cast hcaEqZ
    field_simp [hq01R.ne', hq12R.ne']; linarith
  have hcb_eq : (r12 : ℝ) / q12 = (pc2 : ℝ) / qc2 := by
    have hZ : (r12 : ℝ) * qc2 = pc2 * q12 := by exact_mod_cast hcbEqZ
    field_simp [hq12R.ne', hqc2R.ne']; linarith
  have hjct := upperSegsPos2D_pos hqt ht01 (by norm_num) hq01 hsegs
  simp only [Int.cast_ofNat] at hjct
  have hnd := lEval2D_pos_Icc (nx := 20) (xss := ndJctRows)
    hq01 h01 hqt ht01 ndJctRows_nonempty ndJctRows_row_len
    (by dsimp only [boxCert2D] at hndBox; exact hndBox)
  have hdd := lEval2D_pos_Icc (nx := 19) (xss := ddJctRows)
    hq12 h12 hqt ht01 ddJctRows_nonempty ddJctRows_row_len
    (by dsimp only [boxCert2D] at hddBox; exact hddBox)
  have hd := lEval2D_pos_Icc (nx := 20) (xss := dJctRows)
    hqc2 hcb1 hqt ht01 dJctRows_nonempty dJctRows_row_len
    (by dsimp only [boxCert2D] at hdBox; exact hdBox)
  simp only [div_self hqc2R.ne'] at hd
  rw [← hca_eq] at hcbR hdd
  rw [← hcb_eq] at hcb1R hd
  exact upperLobe_dip_band hF0_pos hr₁_lo hr₃_hi hord hz₁ hz₂ hz₃ ht hc0R hcaR hcbR hcb1R
    hjct hnd hdd hd

private lemma upperCert0 : upperBandCertBool 500 557 682 250 137 166 500 332 411 500 411
    [(250, 116, 137)] = true := by decide

private lemma upperCert1 : upperBandCertBool 250 341 466 250 127 175 20 14 17 20 17
    [(250, 116, 127)] = true := by decide

private lemma upperCert2 : upperBandCertBool 125 233 358 500 243 363 500 363 421 500 421
    [(500, 232, 243)] = true := by decide

private lemma upperCert3 : upperBandCertBool 125 358 608 250 119 187 250 187 213 250 213
    [(250, 116, 119)] = true := by decide

private lemma upperCert4 : upperBandCertBool 500 2432 2557 500 244 383 500 383 432 125 108
    [(125, 58, 61)] = true := by decide

private lemma upperCert5 : upperBandCertBool 1000 5114 5239 100 50 77 500 385 433 500 433
    [(250, 116, 125)] = true := by decide

private lemma upperCert6 : upperBandCertBool 1000 5239 5364 500 257 387 500 387 434 250 217
    [(500, 232, 257)] = true := by decide

private lemma upperCert7 : upperBandCertBool 1000 5364 5489 125 66 97 500 388 435 100 87
    [(125, 58, 66)] = true := by decide

private lemma upperCert8 : upperBandCertBool 1000 5489 5614 250 136 195 100 78 87 100 87
    [(125, 58, 68)] = true := by decide

private lemma upperCert9 : upperBandCertBool 500 2807 2932 1000 569 786 500 393 437 500 437
    [(1000, 464, 569)] = true := by decide

private lemma upperCert10 : upperBandCertBool 500 2932 3057 500 302 397 500 397 439 500 439
    [(250, 116, 151)] = true := by decide

private lemma upperCert11 : upperBandCertBool 500 3057 3182 250 159 200 500 400 441 500 441
    [(250, 116, 159)] = true := by decide

private lemma upperCert12 : upperBandCertBool 250 1591 1716 500 339 406 500 406 445 100 89
    [(500, 232, 339)] = true := by decide

private lemma upperCert13 : upperBandCertBool 125 858 983 500 369 417 500 417 452 125 113
    [(500, 232, 369)] = true := by decide

private lemma upperCert14 : upperBandCertBool 125 983 1233 250 199 216 500 432 469 500 469
    [(500, 232, 315), (500, 315, 398)] = true := by decide

private lemma upperCert15 : upperBandCertBool 125 1233 1483 500 408 443 500 443 479 500 479
    [(125, 58, 69), (125, 69, 80), (125, 80, 102)] = true := by decide

private lemma upperCert16 : upperBandCertBool 125 1483 1733 500 413 449 500 449 483 500 483
    [(500, 232, 243), (500, 243, 254), (500, 254, 277), (500, 277, 322),
     (500, 322, 413)] = true := by decide

private lemma upperCert17 : upperBandCertBool 125 1733 1983 500 415 452 500 452 487 500 487
    [(250, 116, 119), (250, 119, 122), (500, 244, 255), (500, 255, 278), (250, 139, 162),
     (500, 324, 415)] = true := by decide

private lemma upperCert18 : upperBandCertBool 250 3966 4775 500 418 455 500 455 491 500 491
    [(500, 232, 235), (500, 235, 238), (250, 119, 122), (500, 244, 255), (500, 255, 278),
     (500, 278, 325), (500, 325, 418)] = true := by decide

/-- For `F₀ ∈ [92074 / 1000000, 653210 / 100000]`, the benchmark jump polynomial admits at most two
roots in the upper lobe `F₀ < 10 * benchmarkGamma * A₀ ^ 3` and
`benchmarkGamma * A₀ ^ 3 < F₀`. -/
theorem upperLobe_at_most_two_jumps {F₀ r₁ r₂ r₃ : ℝ}
    (hF0 : F₀ ∈ Set.Icc (92074 / 1000000 : ℝ) (653210 / 100000))
    (hr₁_lo : F₀ < 10 * benchmarkGamma * r₁ ^ 3)
    (hr₃_hi : benchmarkGamma * r₃ ^ 3 < F₀) (hord : r₁ < r₂ ∧ r₂ < r₃)
    (hz₁ : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₂ : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0)
    (hz₃ : jumpFn r₃ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0) :
    False := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF0_pos : 0 < F₀ := by linarith [hF0.1]
  set s := Real.signedCbrt (F₀ / benchmarkGamma)
  set t := s ^ 2
  have ht_lo : 557 / 500 ≤ t := by
    have hs6 : t ^ 3 = (F₀ / benchmarkGamma) ^ 2 := by
      rw [show t ^ 3 = (s ^ 3) ^ 2 by simp only [t]; ring,
        show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    have hpow : (557 / 500 : ℝ) ^ 3 < t ^ 3 := by
      rw [hs6, benchmarkGamma_def]
      nlinarith [hF0.1]
    by_contra! hlt
    exact absurd hpow (not_lt_of_ge (pow_le_pow_left₀ (sq_nonneg s) hlt.le 3))
  have ht_hi : t ≤ 191 / 10 := by
    have hs6 : t ^ 3 = (F₀ / benchmarkGamma) ^ 2 := by
      rw [show t ^ 3 = (s ^ 3) ^ 2 by simp only [t]; ring,
        show s = Real.signedCbrt (F₀ / benchmarkGamma) from rfl, Real.signedCbrt_pow_three]
    have hpow : t ^ 3 < (191 / 10 : ℝ) ^ 3 := by
      rw [hs6, benchmarkGamma_def]
      nlinarith [hF0.1, hF0.2]
    by_contra! hlt
    exact absurd hpow (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hlt.le 3))
  have hb : ∀ {qt t0 t1 q01 p01 r01 q12 p12 r12 qc2 pc2 : ℤ} {segs : List (ℤ × ℤ × ℤ)},
      upperBandCertBool qt t0 t1 q01 p01 r01 q12 p12 r12 qc2 pc2 segs = true →
      t ∈ Set.Icc ((t0 : ℝ) / qt) ((t1 : ℝ) / qt) → False :=
    fun hcert ht ↦ upperLobe_dip_band_cert hF0_pos hr₁_lo hr₃_hi hord hz₁ hz₂ hz₃ hcert ht
  by_cases h0 : t ≤ 341 / 250
  · exact hb upperCert0 ⟨by linarith, by linarith⟩
  · by_cases h1 : t ≤ 233 / 125
    · exact hb upperCert1 ⟨by linarith, by linarith⟩
    · by_cases h2 : t ≤ 358 / 125
      · exact hb upperCert2 ⟨by linarith, by linarith⟩
      · by_cases h3 : t ≤ 608 / 125
        · exact hb upperCert3 ⟨by linarith, by linarith⟩
        · by_cases h4 : t ≤ 2557 / 500
          · exact hb upperCert4 ⟨by linarith, by linarith⟩
          · by_cases h5 : t ≤ 5239 / 1000
            · exact hb upperCert5 ⟨by linarith, by linarith⟩
            · by_cases h6 : t ≤ 5364 / 1000
              · exact hb upperCert6 ⟨by linarith, by linarith⟩
              · by_cases h7 : t ≤ 5489 / 1000
                · exact hb upperCert7 ⟨by linarith, by linarith⟩
                · by_cases h8 : t ≤ 2807 / 500
                  · exact hb upperCert8 ⟨by linarith, by linarith⟩
                  · by_cases h9 : t ≤ 2932 / 500
                    · exact hb upperCert9 ⟨by linarith, by linarith⟩
                    · by_cases h10 : t ≤ 3057 / 500
                      · exact hb upperCert10 ⟨by linarith, by linarith⟩
                      · by_cases h11 : t ≤ 1591 / 250
                        · exact hb upperCert11 ⟨by linarith, by linarith⟩
                        · by_cases h12 : t ≤ 858 / 125
                          · exact hb upperCert12 ⟨by linarith, by linarith⟩
                          · by_cases h13 : t ≤ 983 / 125
                            · exact hb upperCert13 ⟨by linarith, by linarith⟩
                            · by_cases h14 : t ≤ 1233 / 125
                              · exact hb upperCert14 ⟨by linarith, by linarith⟩
                              · by_cases h15 : t ≤ 1483 / 125
                                · exact hb upperCert15 ⟨by linarith, by linarith⟩
                                · by_cases h16 : t ≤ 1733 / 125
                                  · exact hb upperCert16 ⟨by linarith, by linarith⟩
                                  · by_cases h17 : t ≤ 1983 / 125
                                    · exact hb upperCert17 ⟨by linarith, by linarith⟩
                                    · exact hb upperCert18 ⟨by linarith, by linarith⟩

end Papers.arxiv_2203_05017
