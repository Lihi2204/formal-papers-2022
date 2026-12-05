module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.LowerBoundZeroScaling

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Weighted-Norm Iterate Bounds for Zero-Mass Initial Velocity

Proves `zero_iterate_bounds`, establishing uniform `3 * zeroN * ε ^ (min p q)` bounds in
`normThree` and `normFour` on all four Huygens-subtracted Picard iterates
`(zeroUSeq, zeroWSeq, zeroUxSeq, zeroWxSeq)` under the Section 5 lifespan condition
`T + R ≤ (zeroK0 A B p q R C f g)⁻¹ * ε ^ (-α)`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.zero_iterate_bounds`: uniform `3 N ε^{min(p,q)}` bounds for every
  Picard iterate `j : ℕ`.

## Source correspondence

- Section 5 (`Proof of Theorem \ref{thm:lower-bound_zero}`, equations (5.7)–(5.16),
  lines 1366–1688) in `MST_arXiv3.tex` (`arXiv:2205.07198v3`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

private lemma zero_iterate_step_UWUx {A B p q R C ε T M N μ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hC : 0 < C)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε0 : 0 < ε) (hT : 0 < T)
    (hεp_le : ε ^ p ≤ ε ^ μ) (hεq_le : ε ^ q ≤ ε ^ μ)
    (hm0_ge : 2 ^ p * A * (2 * R) * M ^ p + 2 ^ q * B * (2 * R) * M ^ q ≤ N)
    (hsm_p : (2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1)) *
      (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1)
    (hsm_q : (2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1)) *
      (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1)) ≤ 1)
    {Uj Wj u0 u0t : ℝ × ℝ → ℝ}
    (hUc : Continuous Uj) (hWc : Continuous Wj)
    (hUs : InLightConeOn R T Uj) (hWs : InLightConeOn R T Wj)
    (hu0_c : Continuous u0) (hu0t_c : Continuous u0t)
    (hu0_ext : InExteriorConeOn R T u0) (hu0t_ext : InExteriorConeOn R T u0t)
    (ihU : normThree R T Uj ≤ 3 * N * ε ^ μ) (ihW : normFour R T Wj ≤ 3 * N * ε ^ μ)
    (hu0_ns : normSupOn T u0 ≤ ε * M) (hu0t_ns : normSupOn T u0t ≤ ε * M)
    (hCz :
      normThree R T (fun r ↦ duhamelOp (fun z ↦ |Wj z| ^ p) r.1 r.2) ≤
        C * (normFour R T Wj) ^ p * (T + R) ^ p ∧
      normThree R T (fun r ↦ duhamelOp (fun z ↦ |Uj z| ^ q) r.1 r.2) ≤
        C * (normThree R T Uj) ^ q * (T + R) ^ (q + 1) ∧
      normFour R T (fun r ↦ duhamelDt (fun z ↦ |Wj z| ^ p) r.1 r.2) ≤
        C * (normFour R T Wj) ^ p * (T + R) ^ p ∧
      normFour R T (fun r ↦ duhamelDt (fun z ↦ |Uj z| ^ q) r.1 r.2) ≤
        C * (normThree R T Uj) ^ q * (T + R) ^ (q + 1)) :
    let src : ℝ × ℝ → ℝ := fun z ↦ A * |Wj z + u0t z| ^ p + B * |Uj z + u0 z| ^ q
    normThree R T (fun r ↦ duhamelOp src r.1 r.2) ≤ 3 * N * ε ^ μ ∧
    normFour R T (fun r ↦ duhamelDt src r.1 r.2) ≤ 3 * N * ε ^ μ ∧
    normThree R T (fun r ↦ duhamelDx src r.1 r.2) ≤ 3 * N * ε ^ μ := by
  intro src
  have hNpos : 0 < N := by linarith
  have hm0_u0t := prop_apriori_linear_m0 (p := p) (q := q) (by linarith) (by linarith)
    hR hT hu0t_c.continuousOn hu0t_ext
  have hm0_u0 := prop_apriori_linear_m0 (p := p) (q := q) (by linarith) (by linarith)
    hR hT hu0_c.continuousOn hu0_ext
  have hpow_p :
      (3 * N * ε ^ μ) ^ p = 3 ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1)) * (N * ε ^ μ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)]
    have hNp : N ^ p = N ^ (p - 1) * N := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hεp' : ε ^ (μ * p) = ε ^ (μ * (p - 1)) * ε ^ μ := by
      rw [← Real.rpow_add hε0]; congr 1; ring
    rw [hNp, hεp']; ring
  have hpow_q :
      (3 * N * ε ^ μ) ^ q = 3 ^ q * N ^ (q - 1) * ε ^ (μ * (q - 1)) * (N * ε ^ μ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)]
    have hNq : N ^ q = N ^ (q - 1) * N := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hεq' : ε ^ (μ * q) = ε ^ (μ * (q - 1)) * ε ^ μ := by
      rw [← Real.rpow_add hε0]; congr 1; ring
    rw [hNq, hεq']; ring
  have hWp_bound : C * (normFour R T Wj) ^ p * (T + R) ^ p ≤
      C * (3 * N * ε ^ μ) ^ p * (T + R) ^ p :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (normFour_nonneg R T Wj) ihW (by linarith))
        (le_of_lt hC)) (by positivity)
  have hUq_bound : C * (normThree R T Uj) ^ q * (T + R) ^ (q + 1) ≤
      C * (3 * N * ε ^ μ) ^ q * (T + R) ^ (q + 1) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (normThree_nonneg R T Uj) ihU (by linarith))
        (le_of_lt hC)) (by positivity)
  have hterm_Wp : (A * 2 ^ p) * (C * (3 * N * ε ^ μ) ^ p * (T + R) ^ p) ≤ N * ε ^ μ := by
    rw [hpow_p]
    calc (A * 2 ^ p) * (C * (3 ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1)) * (N * ε ^ μ)) *
            (T + R) ^ p)
        = ((2 ^ p * A * C * (3 : ℝ) ^ p * N ^ (p - 1)) *
            (ε ^ (μ * (p - 1)) * (T + R) ^ p)) * (N * ε ^ μ) := by ring
      _ ≤ 1 * (N * ε ^ μ) := mul_le_mul_of_nonneg_right hsm_p (by positivity)
      _ = N * ε ^ μ := one_mul _
  have hterm_Uq :
      (B * 2 ^ q) * (C * (3 * N * ε ^ μ) ^ q * (T + R) ^ (q + 1)) ≤ N * ε ^ μ := by
    rw [hpow_q]
    calc (B * 2 ^ q) * (C * (3 ^ q * N ^ (q - 1) * ε ^ (μ * (q - 1)) * (N * ε ^ μ)) *
            (T + R) ^ (q + 1))
        = ((2 ^ q * B * C * (3 : ℝ) ^ q * N ^ (q - 1)) *
            (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1))) * (N * ε ^ μ) := by ring
      _ ≤ 1 * (N * ε ^ μ) := mul_le_mul_of_nonneg_right hsm_q (by positivity)
      _ = N * ε ^ μ := one_mul _
  have hterm_m0 : (A * 2 ^ p) * ((2 * R) * (normSupOn T u0t) ^ p) +
      (B * 2 ^ q) * ((2 * R) * (normSupOn T u0) ^ q) ≤ N * ε ^ μ := by
    have h1 : (normSupOn T u0t) ^ p ≤ (ε * M) ^ p :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0t) hu0t_ns (by linarith)
    have h2 : (normSupOn T u0) ^ q ≤ (ε * M) ^ q :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0) hu0_ns (by linarith)
    rw [Real.mul_rpow (le_of_lt hε0) (by linarith)] at h1 h2
    calc (A * 2 ^ p) * ((2 * R) * (normSupOn T u0t) ^ p) +
            (B * 2 ^ q) * ((2 * R) * (normSupOn T u0) ^ q)
        ≤ (2 ^ p * A * (2 * R) * M ^ p) * ε ^ p + (2 ^ q * B * (2 * R) * M ^ q) * ε ^ q := by
          have ha := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * R))
            (by positivity : 0 ≤ A * 2 ^ p)
          have hb := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * R))
            (by positivity : 0 ≤ B * 2 ^ q)
          linarith only [ha, hb]
      _ ≤ (2 ^ p * A * (2 * R) * M ^ p) * ε ^ μ +
            (2 ^ q * B * (2 * R) * M ^ q) * ε ^ μ := by gcongr
      _ = (2 ^ p * A * (2 * R) * M ^ p + 2 ^ q * B * (2 * R) * M ^ q) * ε ^ μ := by ring
      _ ≤ N * ε ^ μ := mul_le_mul_of_nonneg_right hm0_ge (by positivity)
  have hsrc_c : Continuous src :=
    (continuous_const.mul ((hWc.add hu0t_c).abs.rpow_const fun _ ↦ Or.inr (by linarith))).add
      (continuous_const.mul ((hUc.add hu0_c).abs.rpow_const fun _ ↦ Or.inr (by linarith)))
  set g₁ : ℝ × ℝ → ℝ := fun z ↦ (A * 2 ^ p) * |Wj z| ^ p
  set g₂ : ℝ × ℝ → ℝ := fun z ↦ (A * 2 ^ p) * |u0t z| ^ p
  set g₃ : ℝ × ℝ → ℝ := fun z ↦ (B * 2 ^ q) * |Uj z| ^ q
  set g₄ : ℝ × ℝ → ℝ := fun z ↦ (B * 2 ^ q) * |u0 z| ^ q
  have hg₁_c : Continuous g₁ :=
    continuous_const.mul (hWc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hg₂_c : Continuous g₂ :=
    continuous_const.mul (hu0t_c.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hg₃_c : Continuous g₃ :=
    continuous_const.mul (hUc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hg₄_c : Continuous g₄ :=
    continuous_const.mul (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hu0_s := inExteriorConeOn_to_inLightConeOn hu0_ext
  have hu0t_s := inExteriorConeOn_to_inLightConeOn hu0t_ext
  have hs₁ : InLightConeOn R T g₁ :=
    zero_inLightConeOn_smul' _ (zero_inLightConeOn_abs_rpow (by linarith) hWs)
  have hs₂ : InLightConeOn R T g₂ :=
    zero_inLightConeOn_smul' _ (zero_inLightConeOn_abs_rpow (by linarith) hu0t_s)
  have hs₃ : InLightConeOn R T g₃ :=
    zero_inLightConeOn_smul' _ (zero_inLightConeOn_abs_rpow (by linarith) hUs)
  have hs₄ : InLightConeOn R T g₄ :=
    zero_inLightConeOn_smul' _ (zero_inLightConeOn_abs_rpow (by linarith) hu0_s)
  have hsrc_le : ∀ x t, t ∈ Icc (0 : ℝ) T →
      |src (x, t)| ≤ g₁ (x, t) + g₂ (x, t) + g₃ (x, t) + g₄ (x, t) := fun x t _ ↦ by
    have hp_a := zero_abs_add_rpow_le (x := Wj (x, t)) (y := u0t (x, t)) (by linarith : 0 ≤ p)
    have hq_a := zero_abs_add_rpow_le (x := Uj (x, t)) (y := u0 (x, t)) (by linarith : 0 ≤ q)
    have hnn_src : 0 ≤ src (x, t) := by dsimp only [src]; positivity
    rw [abs_of_nonneg hnn_src]
    dsimp only [src, g₁, g₂, g₃, g₄]
    have hpa := mul_le_mul_of_nonneg_left hp_a (le_of_lt hA)
    have hqb := mul_le_mul_of_nonneg_left hq_a (le_of_lt hB)
    linarith only [hpa, hqb]
  have hU_succ : normThree R T (fun r ↦ duhamelOp src r.1 r.2) ≤ 3 * N * ε ^ μ := by
    have h4 := zero_normThree_duhamelOp_le_sum4 (by linarith) (le_of_lt hT) hsrc_c
      hg₁_c hg₂_c hg₃_c hg₄_c hs₁ hs₂ hs₃ hs₄ (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) hsrc_le
    have hb1 : normThree R T (fun r ↦ duhamelOp g₁ r.1 r.2) ≤
        (A * 2 ^ p) * (C * (3 * N * ε ^ μ) ^ p * (T + R) ^ p) :=
      le_trans (zero_normThree_duhamelOp_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ A * 2 ^ p) (hWc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hWs))
        (mul_le_mul_of_nonneg_left (le_trans hCz.1 hWp_bound) (by positivity))
    have hb2 : normThree R T (fun r ↦ duhamelOp g₂ r.1 r.2) ≤
        (A * 2 ^ p) * ((2 * R) * (normSupOn T u0t) ^ p) :=
      le_trans (zero_normThree_duhamelOp_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ A * 2 ^ p) (hu0t_c.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hu0t_s))
        (mul_le_mul_of_nonneg_left hm0_u0t.1 (by positivity))
    have hb3 : normThree R T (fun r ↦ duhamelOp g₃ r.1 r.2) ≤
        (B * 2 ^ q) * (C * (3 * N * ε ^ μ) ^ q * (T + R) ^ (q + 1)) :=
      le_trans (zero_normThree_duhamelOp_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ B * 2 ^ q) (hUc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hUs))
        (mul_le_mul_of_nonneg_left (le_trans hCz.2.1 hUq_bound) (by positivity))
    have hb4 : normThree R T (fun r ↦ duhamelOp g₄ r.1 r.2) ≤
        (B * 2 ^ q) * ((2 * R) * (normSupOn T u0) ^ q) :=
      le_trans (zero_normThree_duhamelOp_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ B * 2 ^ q) (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hu0_s))
        (mul_le_mul_of_nonneg_left hm0_u0.2.1 (by positivity))
    linarith only [h4, hb1, hb2, hb3, hb4, hterm_Wp, hterm_Uq, hterm_m0]
  have hdt_src_le : normFour R T (fun r ↦ duhamelDt src r.1 r.2) ≤ 3 * N * ε ^ μ := by
    have h4 := zero_normFour_duhamelDt_le_sum4 (by linarith) (le_of_lt hT) zero_le_one hsrc_c
      hg₁_c hg₂_c hg₃_c hg₄_c hs₁ hs₂ hs₃ hs₄ (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      fun x t ht ↦ by rw [one_mul]; exact hsrc_le x t ht
    rw [one_mul] at h4
    have hb1 : normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2) ≤
        (A * 2 ^ p) * (C * (3 * N * ε ^ μ) ^ p * (T + R) ^ p) :=
      le_trans (zero_normFour_duhamelDt_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ A * 2 ^ p) (hWc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hWs))
        (mul_le_mul_of_nonneg_left (le_trans hCz.2.2.1 hWp_bound) (by positivity))
    have hm0_u0t_dt : normFour R T (fun r ↦ duhamelDt (fun z ↦ |u0t z| ^ p) r.1 r.2) ≤
        (2 * R) * (normSupOn T u0t) ^ p :=
      le_trans hm0_u0t.2.2.1
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (normSupOn_nonneg T u0t) p))
    have hm0_u0_dt : normFour R T (fun r ↦ duhamelDt (fun z ↦ |u0 z| ^ q) r.1 r.2) ≤
        (2 * R) * (normSupOn T u0) ^ q :=
      le_trans hm0_u0.2.2.2.1
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (normSupOn_nonneg T u0) q))
    have hb2 : normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2) ≤
        (A * 2 ^ p) * ((2 * R) * (normSupOn T u0t) ^ p) :=
      le_trans (zero_normFour_duhamelDt_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ A * 2 ^ p) (hu0t_c.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hu0t_s))
        (mul_le_mul_of_nonneg_left hm0_u0t_dt (by positivity))
    have hb3 : normFour R T (fun r ↦ duhamelDt g₃ r.1 r.2) ≤
        (B * 2 ^ q) * (C * (3 * N * ε ^ μ) ^ q * (T + R) ^ (q + 1)) :=
      le_trans (zero_normFour_duhamelDt_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ B * 2 ^ q) (hUc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hUs))
        (mul_le_mul_of_nonneg_left (le_trans hCz.2.2.2 hUq_bound) (by positivity))
    have hb4 : normFour R T (fun r ↦ duhamelDt g₄ r.1 r.2) ≤
        (B * 2 ^ q) * ((2 * R) * (normSupOn T u0) ^ q) :=
      le_trans (zero_normFour_duhamelDt_smul_le (by linarith) (le_of_lt hT)
        (by positivity : 0 ≤ B * 2 ^ q) (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (zero_inLightConeOn_abs_rpow (by linarith) hu0_s))
        (mul_le_mul_of_nonneg_left hm0_u0_dt (by positivity))
    linarith only [h4, hb1, hb2, hb3, hb4, hterm_Wp, hterm_Uq, hterm_m0]
  have hUx_succ : normThree R T (fun r ↦ duhamelDx src r.1 r.2) ≤ 3 * N * ε ^ μ := by
    have hsrc_s : InLightConeOn R T src := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [src]
      rw [inLightConeOn_iff.mp hWs x t ht hgt, inLightConeOn_iff.mp hu0t_s x t ht hgt,
        inLightConeOn_iff.mp hUs x t ht hgt, inLightConeOn_iff.mp hu0_s x t ht hgt,
        add_zero]
      simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
    have hdx := zero_normThree_duhamelDx_le (R := R) (T := T) (by linarith) (le_of_lt hT)
      hsrc_c hsrc_s
    have hcon : (fun r : ℝ × ℝ ↦ duhamelDt (fun z ↦ |src z|) r.1 r.2) =
        fun r ↦ duhamelDt src r.1 r.2 := by
      ext r; congr 1; funext z; exact abs_of_nonneg (by dsimp only [src]; positivity)
    rw [hcon] at hdx
    have h34 := normThree_le_normFour hR (le_of_lt hT) (continuous_duhamelDt hsrc_c).continuousOn
      (duhamelDt_inLightConeOn hsrc_s)
    exact le_trans hdx (le_trans h34 hdt_src_le)
  exact ⟨hU_succ, hdt_src_le, hUx_succ⟩

private lemma zero_iterate_step_Wx {A B p q R ε T M N μ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε0 : 0 < ε) (hT : 0 < T)
    (hεp_le : ε ^ p ≤ ε ^ μ) (hεq_le : ε ^ q ≤ ε ^ μ)
    (hdx_ge : A * p * (2 : ℝ) ^ (p - 1) * R * M ^ p +
      B * q * (2 : ℝ) ^ (q - 1) * R * M ^ q ≤ N)
    (hsm_wx1 : 3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p *
      N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1)
    (hsm_wx5 : 3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q *
      N ^ (q - 1)) * (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1)) ≤ 1)
    (hsm_1p : 3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) *
      (ε ^ (p - 1) * (T + R)) ≤ 1)
    (hsm_1q : 3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) *
      (ε ^ (q - 1) * (T + R)) ≤ 1)
    (hsm_pm1 : 3 * (A * p * (2 : ℝ) ^ (p - 1) * (R * (2 : ℝ) ^ (p - 1)) * M *
      (3 : ℝ) ^ (p - 1) * N ^ (p - 2)) * (ε ^ (μ * (p - 2) + 1) * (T + R) ^ (p - 1)) ≤ 1)
    (hsm_qm1 : 3 * (B * q * (2 : ℝ) ^ (q - 1) * (R * (2 : ℝ) ^ (q - 1)) * M *
      (3 : ℝ) ^ (q - 1) * N ^ (q - 2)) * (ε ^ (μ * (q - 2) + 1) * (T + R) ^ (q - 1)) ≤ 1)
    {Uj Wj Uxj Wxj u0 u0t u0x u0tx : ℝ × ℝ → ℝ}
    (hUc : Continuous Uj) (hWc : Continuous Wj) (hUxc : Continuous Uxj) (hWxc : Continuous Wxj)
    (hUs : InLightConeOn R T Uj) (hWs : InLightConeOn R T Wj)
    (hUxs : InLightConeOn R T Uxj) (hWxs : InLightConeOn R T Wxj)
    (hu0_c : Continuous u0) (hu0t_c : Continuous u0t)
    (hu0x_c : Continuous u0x) (hu0tx_c : Continuous u0tx)
    (hu0_ext : InExteriorConeOn R T u0) (hu0t_ext : InExteriorConeOn R T u0t)
    (hu0x_ext : InExteriorConeOn R T u0x) (hu0tx_ext : InExteriorConeOn R T u0tx)
    (ihU : normThree R T Uj ≤ 3 * N * ε ^ μ) (ihW : normFour R T Wj ≤ 3 * N * ε ^ μ)
    (ihUx : normThree R T Uxj ≤ 3 * N * ε ^ μ) (ihWx : normFour R T Wxj ≤ 3 * N * ε ^ μ)
    (hu0_ns : normSupOn T u0 ≤ ε * M) (hu0t_ns : normSupOn T u0t ≤ ε * M)
    (hu0x_ns : normSupOn T u0x ≤ ε * M) (hu0tx_ns : normSupOn T u0tx ≤ ε * M)
    (hu0_pt : ∀ x t, t ∈ Icc (0 : ℝ) T → |u0 (x, t)| ≤ ε * M)
    (hu0t_pt : ∀ x t, t ∈ Icc (0 : ℝ) T → |u0t (x, t)| ≤ ε * M) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦
      A * p * signedPow p (Wj z + u0t z) * (Wxj z + u0tx z) +
        B * q * signedPow q (Uj z + u0 z) * (Uxj z + u0x z)) r.1 r.2) ≤ 3 * N * ε ^ μ := by
  have hNpos : 0 < N := by linarith
  have hpow_p :
      (3 * N * ε ^ μ) ^ p = 3 ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1)) * (N * ε ^ μ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)]
    have hNp : N ^ p = N ^ (p - 1) * N := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hεp' : ε ^ (μ * p) = ε ^ (μ * (p - 1)) * ε ^ μ := by
      rw [← Real.rpow_add hε0]; congr 1; ring
    rw [hNp, hεp']; ring
  have hpow_q :
      (3 * N * ε ^ μ) ^ q = 3 ^ q * N ^ (q - 1) * ε ^ (μ * (q - 1)) * (N * ε ^ μ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)]
    have hNq : N ^ q = N ^ (q - 1) * N := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hεq' : ε ^ (μ * q) = ε ^ (μ * (q - 1)) * ε ^ μ := by
      rw [← Real.rpow_add hε0]; congr 1; ring
    rw [hNq, hεq']; ring
  set srcX : ℝ × ℝ → ℝ := fun z ↦
    A * p * signedPow p (Wj z + u0t z) * (Wxj z + u0tx z) +
      B * q * signedPow q (Uj z + u0 z) * (Uxj z + u0x z)
  have hsrcX_c : Continuous srcX :=
    ((continuous_const.mul ((continuous_signedPow hp).comp (hWc.add hu0t_c))).mul
      (hWxc.add hu0tx_c)).add
    ((continuous_const.mul ((continuous_signedPow hq).comp (hUc.add hu0_c))).mul
      (hUxc.add hu0x_c))
  set cp : ℝ := A * p * (2 : ℝ) ^ (p - 1)
  set cq : ℝ := B * q * (2 : ℝ) ^ (q - 1)
  set p₁ : ℝ × ℝ → ℝ := fun z ↦ |Wj z| ^ (p - 1) * |Wxj z|
  set p₂ : ℝ × ℝ → ℝ := fun z ↦ |u0tx z| * |Wj z| ^ (p - 1)
  set p₃ : ℝ × ℝ → ℝ := fun z ↦ |u0t z| ^ (p - 1) * |Wxj z|
  set p₄ : ℝ × ℝ → ℝ := fun z ↦ (ε * M) ^ (p - 1) * |u0tx z|
  set q₁ : ℝ × ℝ → ℝ := fun z ↦ |Uj z| ^ (q - 1) * |Uxj z|
  set q₂ : ℝ × ℝ → ℝ := fun z ↦ |u0x z| * |Uj z| ^ (q - 1)
  set q₃ : ℝ × ℝ → ℝ := fun z ↦ |u0 z| ^ (q - 1) * |Uxj z|
  set q₄ : ℝ × ℝ → ℝ := fun z ↦ (ε * M) ^ (q - 1) * |u0x z|
  have hp_ext := zero_normFour_duhamelDt_ext_rpow1_le (b := p - 1) hR hT (by linarith)
    (by positivity) hu0tx_c hu0tx_ext hu0t_pt hu0tx_ns
  have hq_ext := zero_normFour_duhamelDt_ext_rpow1_le (b := q - 1) hR hT (by linarith)
    (by positivity) hu0x_c hu0x_ext hu0_pt hu0x_ns
  have hp1_c : Continuous p₁ := (hWc.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hWxc.abs
  have hp2_c : Continuous p₂ :=
    hu0tx_c.abs.mul (hWc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hp3_c : Continuous p₃ :=
    (hu0t_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hWxc.abs
  have hp4_c : Continuous p₄ := continuous_const.mul hu0tx_c.abs
  have hq1_c : Continuous q₁ := (hUc.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hUxc.abs
  have hq2_c : Continuous q₂ :=
    hu0x_c.abs.mul (hUc.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hq3_c : Continuous q₃ :=
    (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hUxc.abs
  have hq4_c : Continuous q₄ := continuous_const.mul hu0x_c.abs
  have hp1_s : InLightConeOn R T p₁ := zero_inLightConeOn_abs_mul hWxs
  have hp2_s : InLightConeOn R T p₂ :=
    zero_inLightConeOn_mul_abs (inExteriorConeOn_to_inLightConeOn hu0tx_ext)
  have hp3_s : InLightConeOn R T p₃ := zero_inLightConeOn_abs_mul hWxs
  have hp4_s : InLightConeOn R T p₄ :=
    zero_inLightConeOn_smul' _ (abs_inLightConeOn (inExteriorConeOn_to_inLightConeOn hu0tx_ext))
  have hq1_s : InLightConeOn R T q₁ := zero_inLightConeOn_abs_mul hUxs
  have hq2_s : InLightConeOn R T q₂ :=
    zero_inLightConeOn_mul_abs (inExteriorConeOn_to_inLightConeOn hu0x_ext)
  have hq3_s : InLightConeOn R T q₃ := zero_inLightConeOn_abs_mul hUxs
  have hq4_s : InLightConeOn R T q₄ :=
    zero_inLightConeOn_smul' _ (abs_inLightConeOn (inExteriorConeOn_to_inLightConeOn hu0x_ext))
  set vp : ℝ × ℝ → ℝ := fun z ↦ cp * (p₁ z + p₂ z + p₃ z + p₄ z)
  set vq : ℝ × ℝ → ℝ := fun z ↦ cq * (q₁ z + q₂ z + q₃ z + q₄ z)
  have hvp_c : Continuous vp :=
    continuous_const.mul (((hp1_c.add hp2_c).add hp3_c).add hp4_c)
  have hvq_c : Continuous vq :=
    continuous_const.mul (((hq1_c.add hq2_c).add hq3_c).add hq4_c)
  have hvp_s : InLightConeOn R T vp := zero_inLightConeOn_smul' _
    (zero_inLightConeOn_add' (zero_inLightConeOn_add' (zero_inLightConeOn_add' hp1_s hp2_s)
      hp3_s) hp4_s)
  have hvq_s : InLightConeOn R T vq := zero_inLightConeOn_smul' _
    (zero_inLightConeOn_add' (zero_inLightConeOn_add' (zero_inLightConeOn_add' hq1_s hq2_s)
      hq3_s) hq4_s)
  have hsrcX_le : ∀ x t, t ∈ Icc (0 : ℝ) T → |srcX (x, t)| ≤ vp (x, t) + vq (x, t) := by
    intro x t ht
    have hp_sp : |signedPow p (Wj (x, t) + u0t (x, t))| ≤
        (2 : ℝ) ^ (p - 1) * (|Wj (x, t)| ^ (p - 1) + |u0t (x, t)| ^ (p - 1)) := by
      rw [abs_signedPow]
      exact zero_abs_add_rpow_le (by linarith)
    have hq_sp : |signedPow q (Uj (x, t) + u0 (x, t))| ≤
        (2 : ℝ) ^ (q - 1) * (|Uj (x, t)| ^ (q - 1) + |u0 (x, t)| ^ (q - 1)) := by
      rw [abs_signedPow]
      exact zero_abs_add_rpow_le (by linarith)
    have hp_w := abs_add_le (Wxj (x, t)) (u0tx (x, t))
    have hq_u := abs_add_le (Uxj (x, t)) (u0x (x, t))
    have hp4_le := hp_ext.2 (x, t) ht
    have hq4_le := hq_ext.2 (x, t) ht
    have htri := abs_add_le (A * p * signedPow p (Wj (x, t) + u0t (x, t)) *
      (Wxj (x, t) + u0tx (x, t)))
      (B * q * signedPow q (Uj (x, t) + u0 (x, t)) * (Uxj (x, t) + u0x (x, t)))
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A * p)] at htri
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < B * q)] at htri
    have hp_prod :
        A * p * (|signedPow p (Wj (x, t) + u0t (x, t))| * |Wxj (x, t) + u0tx (x, t)|) ≤
          vp (x, t) := by
      have h1 := mul_le_mul hp_sp hp_w (abs_nonneg _) (by positivity)
      have hexp : (|Wj (x, t)| ^ (p - 1) + |u0t (x, t)| ^ (p - 1)) *
          (|Wxj (x, t)| + |u0tx (x, t)|) =
          p₁ (x, t) + p₂ (x, t) + p₃ (x, t) + |u0t (x, t)| ^ (p - 1) * |u0tx (x, t)| := by
        dsimp only [p₁, p₂, p₃]; ring
      have h2 : (2 : ℝ) ^ (p - 1) * (|Wj (x, t)| ^ (p - 1) + |u0t (x, t)| ^ (p - 1)) *
          (|Wxj (x, t)| + |u0tx (x, t)|) ≤
          (2 : ℝ) ^ (p - 1) * (p₁ (x, t) + p₂ (x, t) + p₃ (x, t) + p₄ (x, t)) := by
        rw [mul_assoc ((2 : ℝ) ^ (p - 1)), hexp]
        dsimp only [p₄] at hp4_le ⊢
        exact mul_le_mul_of_nonneg_left (by linarith only [hp4_le]) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ A * p)
      dsimp only [vp, cp]
      linarith only [h3]
    have hq_prod :
        B * q * (|signedPow q (Uj (x, t) + u0 (x, t))| * |Uxj (x, t) + u0x (x, t)|) ≤
          vq (x, t) := by
      have h1 := mul_le_mul hq_sp hq_u (abs_nonneg _) (by positivity)
      have hexp : (|Uj (x, t)| ^ (q - 1) + |u0 (x, t)| ^ (q - 1)) *
          (|Uxj (x, t)| + |u0x (x, t)|) =
          q₁ (x, t) + q₂ (x, t) + q₃ (x, t) + |u0 (x, t)| ^ (q - 1) * |u0x (x, t)| := by
        dsimp only [q₁, q₂, q₃]; ring
      have h2 : (2 : ℝ) ^ (q - 1) * (|Uj (x, t)| ^ (q - 1) + |u0 (x, t)| ^ (q - 1)) *
          (|Uxj (x, t)| + |u0x (x, t)|) ≤
          (2 : ℝ) ^ (q - 1) * (q₁ (x, t) + q₂ (x, t) + q₃ (x, t) + q₄ (x, t)) := by
        rw [mul_assoc ((2 : ℝ) ^ (q - 1)), hexp]
        dsimp only [q₄] at hq4_le ⊢
        exact mul_le_mul_of_nonneg_left (by linarith only [hq4_le]) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ B * q)
      dsimp only [vq, cq]
      linarith only [h3]
    dsimp only [srcX]
    linarith only [htri, hp_prod, hq_prod]
  have hsplit := zero_normFour_duhamelDt_le_add (by linarith) (le_of_lt hT) hsrcX_c
    hvp_c hvq_c hvp_s hvq_s hsrcX_le
  have hvp4 := zero_normFour_duhamelDt_le_sum4 (c := cp) (by linarith) (le_of_lt hT)
    (by positivity) hvp_c hp1_c hp2_c hp3_c hp4_c hp1_s hp2_s hp3_s hp4_s
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
    fun x t _ ↦ by rw [abs_of_nonneg (by dsimp only [vp]; positivity)]
  have hvq4 := zero_normFour_duhamelDt_le_sum4 (c := cq) (by linarith) (le_of_lt hT)
    (by positivity) hvq_c hq1_c hq2_c hq3_c hq4_c hq1_s hq2_s hq3_s hq4_s
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
    fun x t _ ↦ by rw [abs_of_nonneg (by dsimp only [vq]; positivity)]
  have hpair := prop_apriori_zero_pair hp hq hR hT hUc.continuousOn hUs hUxc.continuousOn hUxs
    hWc.continuousOn hWs hWxc.continuousOn hWxs
  have h_p1 :
      cp * normFour R T (fun r ↦ duhamelDt p₁ r.1 r.2) ≤ (1 / 3 : ℝ) * (N * ε ^ μ) := by
    have hWj_nn := normFour_nonneg R T Wj
    have hWxj_nn := normFour_nonneg R T Wxj
    have h0 := hpair.2.2.1
    have h2 : (3 * N * ε ^ μ) ^ (p - 1) * (3 * N * ε ^ μ) = (3 * N * ε ^ μ) ^ p := by
      conv_rhs =>
        rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    have h3 : normFour R T (fun r ↦ duhamelDt p₁ r.1 r.2) ≤
        (1 + R * 2 ^ p) * (3 ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1)) * (N * ε ^ μ)) *
          (T + R) ^ p := by
      calc normFour R T (fun r ↦ duhamelDt p₁ r.1 r.2)
          ≤ (1 + R * 2 ^ p) * (normFour R T Wj) ^ (p - 1) * normFour R T Wxj *
              (T + R) ^ p := h0
        _ ≤ (1 + R * 2 ^ p) * (3 * N * ε ^ μ) ^ (p - 1) * (3 * N * ε ^ μ) *
              (T + R) ^ p := by gcongr
        _ = (1 + R * 2 ^ p) * ((3 * N * ε ^ μ) ^ (p - 1) * (3 * N * ε ^ μ)) *
              (T + R) ^ p := by ring
        _ = _ := by rw [h2, hpow_p]
    calc cp * normFour R T (fun r ↦ duhamelDt p₁ r.1 r.2)
        ≤ cp * ((1 + R * 2 ^ p) * (3 ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1)) * (N * ε ^ μ)) *
            (T + R) ^ p) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 / 3 : ℝ) * (3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p *
            N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p)) * (N * ε ^ μ) := by
          dsimp only [cp]; ring
      _ ≤ (1 / 3 : ℝ) * 1 * (N * ε ^ μ) := by gcongr
      _ = (1 / 3 : ℝ) * (N * ε ^ μ) := by ring
  have h_p2 :
      cp * normFour R T (fun r ↦ duhamelDt p₂ r.1 r.2) ≤ (1 / 3 : ℝ) * (N * ε ^ μ) := by
    have h0 := zero_normFour_duhamelDt_ext1_le (b := p - 1) hR hT (by linarith)
      hu0tx_c.continuousOn hu0tx_ext hWc.continuousOn hWs
    have h1 : (normFour R T Wj) ^ (p - 1) ≤ (3 * N * ε ^ μ) ^ (p - 1) :=
      Real.rpow_le_rpow (normFour_nonneg R T Wj) ihW (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
    have hNp : N ^ (p - 1) = N ^ (p - 2) * N := by
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hεp' : ε * ε ^ (μ * (p - 1)) = ε ^ (μ * (p - 2) + 1) * ε ^ μ := by
      conv_lhs => lhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]; congr 1; ring
    have hW_nn := Real.rpow_nonneg (normFour_nonneg R T Wj) (p - 1)
    have h2 := le_trans h0 (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hu0tx_ns (by positivity)) h1
        hW_nn (by positivity)) (by positivity))
    calc cp * normFour R T (fun r ↦ duhamelDt p₂ r.1 r.2)
        ≤ cp * (R * (2 : ℝ) ^ (p - 1) * (ε * M) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * (T + R) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = cp * (R * (2 : ℝ) ^ (p - 1) * M * (3 : ℝ) ^ (p - 1) * (N ^ (p - 2) * N) *
            (ε * ε ^ (μ * (p - 1))) * (T + R) ^ (p - 1)) := by rw [hNp]; ring
      _ = (1 / 3 : ℝ) * (3 * (A * p * (2 : ℝ) ^ (p - 1) * (R * (2 : ℝ) ^ (p - 1)) * M *
            (3 : ℝ) ^ (p - 1) * N ^ (p - 2)) *
            (ε ^ (μ * (p - 2) + 1) * (T + R) ^ (p - 1))) * (N * ε ^ μ) := by
          rw [hεp']; dsimp only [cp]; ring
      _ ≤ (1 / 3 : ℝ) * 1 * (N * ε ^ μ) := by gcongr
      _ = (1 / 3 : ℝ) * (N * ε ^ μ) := by ring
  have h_p3 :
      cp * normFour R T (fun r ↦ duhamelDt p₃ r.1 r.2) ≤ (1 / 3 : ℝ) * (N * ε ^ μ) := by
    have h0 := (prop_apriori_linear_m1 hp hq hR hT hUxc.continuousOn hUxs
      hWxc.continuousOn hWxs hu0t_c.continuousOn hu0t_ext).2.2.1
    have h1 : (normSupOn T u0t) ^ (p - 1) ≤ (ε * M) ^ (p - 1) :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0t) hu0t_ns (by linarith)
    rw [Real.mul_rpow (le_of_lt hε0) (by linarith)] at h1
    have h2 := le_trans h0 (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) ihWx
        (normFour_nonneg R T Wxj) (by positivity)) (by positivity))
    calc cp * normFour R T (fun r ↦ duhamelDt p₃ r.1 r.2)
        ≤ cp * (2 * R * (ε ^ (p - 1) * M ^ (p - 1)) * (3 * N * ε ^ μ) * (T + R)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 3 : ℝ) * (3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) *
            (ε ^ (p - 1) * (T + R))) * (N * ε ^ μ) := by dsimp only [cp]; ring
      _ ≤ (1 / 3 : ℝ) * 1 * (N * ε ^ μ) := by gcongr
      _ = (1 / 3 : ℝ) * (N * ε ^ μ) := by ring
  have h_q1 :
      cq * normFour R T (fun r ↦ duhamelDt q₁ r.1 r.2) ≤ (1 / 3 : ℝ) * (N * ε ^ μ) := by
    have hUj_nn := normThree_nonneg R T Uj
    have hUxj_nn := normThree_nonneg R T Uxj
    have h0 := hpair.2.2.2.1
    have h2 : (3 * N * ε ^ μ) ^ (q - 1) * (3 * N * ε ^ μ) = (3 * N * ε ^ μ) ^ q := by
      conv_rhs =>
        rw [show q = (q - 1) + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    have h3 : normFour R T (fun r ↦ duhamelDt q₁ r.1 r.2) ≤
        (2 : ℝ) ^ q * (3 ^ q * N ^ (q - 1) * ε ^ (μ * (q - 1)) * (N * ε ^ μ)) *
          (T + R) ^ (q + 1) := by
      calc normFour R T (fun r ↦ duhamelDt q₁ r.1 r.2)
          ≤ (2 : ℝ) ^ q * (normThree R T Uj) ^ (q - 1) * normThree R T Uxj *
              (T + R) ^ (q + 1) := h0
        _ ≤ (2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (3 * N * ε ^ μ) *
              (T + R) ^ (q + 1) := by gcongr
        _ = (2 : ℝ) ^ q * ((3 * N * ε ^ μ) ^ (q - 1) * (3 * N * ε ^ μ)) *
              (T + R) ^ (q + 1) := by ring
        _ = _ := by rw [h2, hpow_q]
    calc cq * normFour R T (fun r ↦ duhamelDt q₁ r.1 r.2)
        ≤ cq * ((2 : ℝ) ^ q * (3 ^ q * N ^ (q - 1) * ε ^ (μ * (q - 1)) * (N * ε ^ μ)) *
            (T + R) ^ (q + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 / 3 : ℝ) * (3 * (B * q * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ q *
            N ^ (q - 1)) * (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1))) * (N * ε ^ μ) := by
          dsimp only [cq]; ring
      _ ≤ (1 / 3 : ℝ) * 1 * (N * ε ^ μ) := by gcongr
      _ = (1 / 3 : ℝ) * (N * ε ^ μ) := by ring
  have h_q2 :
      cq * normFour R T (fun r ↦ duhamelDt q₂ r.1 r.2) ≤ (1 / 3 : ℝ) * (N * ε ^ μ) := by
    have h0 := zero_normFour_duhamelDt_ext1_three_le (b := q - 1) hR hT (by linarith)
      hu0x_c.continuousOn hu0x_ext hUc.continuousOn hUs
    have h1 : (normThree R T Uj) ^ (q - 1) ≤ (3 * N * ε ^ μ) ^ (q - 1) :=
      Real.rpow_le_rpow (normThree_nonneg R T Uj) ihU (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
    have hNq : N ^ (q - 1) = N ^ (q - 2) * N := by
      conv_lhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hεq' : ε * ε ^ (μ * (q - 1)) = ε ^ (μ * (q - 2) + 1) * ε ^ μ := by
      conv_lhs => lhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]; congr 1; ring
    have hU_nn := Real.rpow_nonneg (normThree_nonneg R T Uj) (q - 1)
    have h2 := le_trans h0 (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hu0x_ns (by positivity)) h1
        hU_nn (by positivity)) (by positivity))
    calc cq * normFour R T (fun r ↦ duhamelDt q₂ r.1 r.2)
        ≤ cq * (R * (2 : ℝ) ^ (q - 1) * (ε * M) *
            ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) * (T + R) ^ (q - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = cq * (R * (2 : ℝ) ^ (q - 1) * M * (3 : ℝ) ^ (q - 1) * (N ^ (q - 2) * N) *
            (ε * ε ^ (μ * (q - 1))) * (T + R) ^ (q - 1)) := by rw [hNq]; ring
      _ = (1 / 3 : ℝ) * (3 * (B * q * (2 : ℝ) ^ (q - 1) * (R * (2 : ℝ) ^ (q - 1)) * M *
            (3 : ℝ) ^ (q - 1) * N ^ (q - 2)) *
            (ε ^ (μ * (q - 2) + 1) * (T + R) ^ (q - 1))) * (N * ε ^ μ) := by
          rw [hεq']; dsimp only [cq]; ring
      _ ≤ (1 / 3 : ℝ) * 1 * (N * ε ^ μ) := by gcongr
      _ = (1 / 3 : ℝ) * (N * ε ^ μ) := by ring
  have h_q3 :
      cq * normFour R T (fun r ↦ duhamelDt q₃ r.1 r.2) ≤ (1 / 3 : ℝ) * (N * ε ^ μ) := by
    have h0 := (prop_apriori_linear_m1 hp hq hR hT hUxc.continuousOn hUxs
      hWxc.continuousOn hWxs hu0_c.continuousOn hu0_ext).2.2.2.1
    have h1 : (normSupOn T u0) ^ (q - 1) ≤ (ε * M) ^ (q - 1) :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0) hu0_ns (by linarith)
    rw [Real.mul_rpow (le_of_lt hε0) (by linarith)] at h1
    have h2 := le_trans h0 (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) ihUx
        (normThree_nonneg R T Uxj) (by positivity)) (by positivity))
    calc cq * normFour R T (fun r ↦ duhamelDt q₃ r.1 r.2)
        ≤ cq * (2 * R * (ε ^ (q - 1) * M ^ (q - 1)) * (3 * N * ε ^ μ) * (T + R)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 3 : ℝ) * (3 * (B * q * (2 : ℝ) ^ (q - 1) * (2 * R) * M ^ (q - 1) * 3) *
            (ε ^ (q - 1) * (T + R))) * (N * ε ^ μ) := by dsimp only [cq]; ring
      _ ≤ (1 / 3 : ℝ) * 1 * (N * ε ^ μ) := by gcongr
      _ = (1 / 3 : ℝ) * (N * ε ^ μ) := by ring
  have h_pq4 : cp * normFour R T (fun r ↦ duhamelDt p₄ r.1 r.2) +
      cq * normFour R T (fun r ↦ duhamelDt q₄ r.1 r.2) ≤ N * ε ^ μ := by
    have h4p : normFour R T (fun r ↦ duhamelDt p₄ r.1 r.2) ≤ R * (ε ^ p * M ^ p) := by
      refine le_trans hp_ext.1 (le_of_eq ?_)
      rw [show (p - 1 : ℝ) + 1 = p by ring, Real.mul_rpow (le_of_lt hε0) (by linarith)]
    have h4q : normFour R T (fun r ↦ duhamelDt q₄ r.1 r.2) ≤ R * (ε ^ q * M ^ q) := by
      refine le_trans hq_ext.1 (le_of_eq ?_)
      rw [show (q - 1 : ℝ) + 1 = q by ring, Real.mul_rpow (le_of_lt hε0) (by linarith)]
    calc cp * normFour R T (fun r ↦ duhamelDt p₄ r.1 r.2) +
            cq * normFour R T (fun r ↦ duhamelDt q₄ r.1 r.2)
        ≤ cp * (R * (ε ^ p * M ^ p)) + cq * (R * (ε ^ q * M ^ q)) :=
          add_le_add (mul_le_mul_of_nonneg_left h4p (by positivity))
            (mul_le_mul_of_nonneg_left h4q (by positivity))
      _ = (A * p * (2 : ℝ) ^ (p - 1) * R * M ^ p) * ε ^ p +
            (B * q * (2 : ℝ) ^ (q - 1) * R * M ^ q) * ε ^ q := by dsimp only [cp, cq]; ring
      _ ≤ (A * p * (2 : ℝ) ^ (p - 1) * R * M ^ p) * ε ^ μ +
            (B * q * (2 : ℝ) ^ (q - 1) * R * M ^ q) * ε ^ μ := by gcongr
      _ = (A * p * (2 : ℝ) ^ (p - 1) * R * M ^ p +
            B * q * (2 : ℝ) ^ (q - 1) * R * M ^ q) * ε ^ μ := by ring
      _ ≤ N * ε ^ μ := mul_le_mul_of_nonneg_right hdx_ge (by positivity)
  linarith only [hsplit, hvp4, hvq4, h_p1, h_p2, h_p3, h_q1, h_q2, h_q3, h_pq4]

/-- Uniform Section 5 weighted-norm bounds `‖U_j‖₃, ‖W_j‖₄, ‖(U_j)_x‖₃, ‖(W_j)_x‖₄ ≤ 3 N ε^μ`
for all `j : ℕ`, where `μ = min p q` and `N = zeroN A B p q R f g`. -/
theorem zero_iterate_bounds {A B p q R C ε T : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0)
    (hC : 0 < C)
    (hC_bd : ∀ {T₀ : ℝ}, 0 < T₀ → ∀ {U W : ℝ × ℝ → ℝ},
      ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T₀) → InLightConeOn R T₀ U →
      ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T₀) → InLightConeOn R T₀ W →
      normThree R T₀ (fun r ↦ duhamelOp (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T₀ W) ^ p * (T₀ + R) ^ p ∧
      normThree R T₀ (fun r ↦ duhamelOp (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T₀ U) ^ q * (T₀ + R) ^ (q + 1) ∧
      normFour R T₀ (fun r ↦ duhamelDt (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T₀ W) ^ p * (T₀ + R) ^ p ∧
      normFour R T₀ (fun r ↦ duhamelDt (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T₀ U) ^ q * (T₀ + R) ^ (q + 1))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 < T)
    (hTR_bd : T + R ≤ (zeroK0 A B p q R C f g)⁻¹ *
      ε ^ (-(if p ≤ (q + 1) / 2 then p - 1
             else if p ≤ q then p * (q - 1) / (q + 1)
             else q * (q - 1) / (q + 1)))) :
    ∀ j : ℕ,
      normThree R T (zeroUSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normFour R T (zeroWSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normThree R T (zeroUxSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normFour R T (zeroWxSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) := by
  set M := zeroDataBound R f g
  set N := zeroN A B p q R f g
  set μ := min p q
  have hM : 1 ≤ M := one_le_zeroDataBound (by linarith) f g
  have hN : 1 ≤ N := one_le_zeroN A B p q R f g
  have hεp_le : ε ^ p ≤ ε ^ μ := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_left p q)
  have hεq_le : ε ^ q ≤ ε ^ μ := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_right p q)
  obtain ⟨hsm_p, hsm_wx1, _, hsm_q, hsm_wx5, _, hsm_1p, _, hsm_1q, _, hsm_pm1, hsm_qm1⟩ :=
    zero_scaled_smallness (f := f) (g := g) hA hB hp hq hR hC hε0 hε1 hT hTR_bd
  let u0 : ℝ × ℝ → ℝ := fun r ↦ ε * freeWave f g r.1 r.2
  let u0t : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDt f g r.1 r.2
  let u0x : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDx f g r.1 r.2
  let u0tx : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDtx f g r.1 r.2
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hu0_c : Continuous u0 :=
    continuous_const.mul (continuous_freeWave hf.continuous hg.continuous)
  have hu0t_c : Continuous u0t :=
    continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous)
  have hu0x_c : Continuous u0x :=
    continuous_const.mul (continuous_freeWaveDx hf1 hg.continuous)
  have hu0tx_c : Continuous u0tx :=
    continuous_const.mul (continuous_freeWaveDtx hf hg)
  have hu0_ext : InExteriorConeOn R T u0 :=
    zero_inExteriorConeOn_smul ε
      (zero_freeWave_inExteriorConeOn (by linarith) hf hg hsupp hg_zero)
  have hu0t_ext : InExteriorConeOn R T u0t :=
    zero_inExteriorConeOn_smul ε (zero_freeWaveDt_inExteriorConeOn hf hg hsupp)
  have hu0x_ext : InExteriorConeOn R T u0x :=
    zero_inExteriorConeOn_smul ε (zero_freeWaveDx_inExteriorConeOn hf hg hsupp)
  have hu0tx_ext : InExteriorConeOn R T u0tx :=
    zero_inExteriorConeOn_smul ε (zero_freeWaveDtx_inExteriorConeOn hf hg hsupp)
  have hu0_ns : normSupOn T u0 ≤ ε * M := by
    simpa only [u0, abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWave_le (by linarith) hf hg hsupp)
  have hu0t_ns : normSupOn T u0t ≤ ε * M := by
    simpa only [u0t, abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWaveDt_le (by linarith) hf hg hsupp)
  have hu0x_ns : normSupOn T u0x ≤ ε * M := by
    simpa only [u0x, abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWaveDx_le (by linarith) hf hg hsupp)
  have hu0tx_ns : normSupOn T u0tx ≤ ε * M := by
    simpa only [u0tx, abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWaveDtx_le (by linarith) hf hg hsupp)
  have hu0_pt : ∀ x t, t ∈ Icc (0 : ℝ) T → |u0 (x, t)| ≤ ε * M := fun x t _ ↦ by
    dsimp only [u0]; rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left (zero_abs_freeWave_le (by linarith) hf hg hsupp x t)
      (le_of_lt hε0)
  have hu0t_pt : ∀ x t, t ∈ Icc (0 : ℝ) T → |u0t (x, t)| ≤ ε * M := fun x t _ ↦ by
    dsimp only [u0t]; rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left (zero_abs_freeWaveDt_le (by linarith) hf hg hsupp x t)
      (le_of_lt hε0)
  have hB3N_nn : 0 ≤ 3 * N * ε ^ μ := by positivity
  intro j
  induction j with
  | zero =>
    have hz3 : ∀ s : ℝ × ℝ → ℝ, (∀ r, s r = 0) → normThree R T s ≤ 3 * N * ε ^ μ :=
      fun s hs ↦ normThree_le_of_forall (le_of_lt hT) fun x t _ ↦ by
        rw [hs (x, t), abs_zero, mul_zero]; exact hB3N_nn
    have hz4 : ∀ s : ℝ × ℝ → ℝ, (∀ r, s r = 0) → normFour R T s ≤ 3 * N * ε ^ μ :=
      fun s hs ↦ normFour_le_of_forall (le_of_lt hT) fun x t _ ↦ by
        rw [hs (x, t), abs_zero, mul_zero]; exact hB3N_nn
    exact ⟨hz3 _ (zeroUSeq_zero A B p q f g ε), hz4 _ (zeroWSeq_zero A B p q f g ε),
      hz3 _ (zeroUxSeq_zero A B p q f g ε), hz4 _ (zeroWxSeq_zero A B p q f g ε)⟩
  | succ j ih =>
    rcases ih with ⟨ihU, ihW, ihUx, ihWx⟩
    obtain ⟨hUc, hWc, hUxc, hWxc⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
    obtain ⟨hUs, hWs, hUxs, hWxs⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
    have hCz := hC_bd hT hUc.continuousOn hUs hWc.continuousOn hWs
    obtain ⟨hU_s, hW_s, hUx_s⟩ := zero_iterate_step_UWUx hA hB hp hq hR hC hM hN hε0 hT
      hεp_le hεq_le (zeroN_m0_ge A B p q R f g) hsm_p hsm_q
      hUc hWc hUs hWs hu0_c hu0t_c hu0_ext hu0t_ext ihU ihW hu0_ns hu0t_ns hCz
    have hWx_s := zero_iterate_step_Wx hA hB hp hq hR hM hN hε0 hT
      hεp_le hεq_le (zeroN_dx_ge A B p q R f g) hsm_wx1 hsm_wx5 hsm_1p hsm_1q hsm_pm1 hsm_qm1
      hUc hWc hUxc hWxc hUs hWs hUxs hWxs hu0_c hu0t_c hu0x_c hu0tx_c
      hu0_ext hu0t_ext hu0x_ext hu0tx_ext ihU ihW ihUx ihWx
      hu0_ns hu0t_ns hu0x_ns hu0tx_ns hu0_pt hu0t_pt
    have hU_eq : zeroUSeq A B p q f g ε (j + 1) = fun r ↦
        duhamelOp (fun z ↦ A * |zeroWSeq A B p q f g ε j z + u0t z| ^ p +
          B * |zeroUSeq A B p q f g ε j z + u0 z| ^ q) r.1 r.2 := by
      ext r; exact zeroUSeq_succ A B p q f g ε j r
    have hW_eq : zeroWSeq A B p q f g ε (j + 1) = fun r ↦
        duhamelDt (fun z ↦ A * |zeroWSeq A B p q f g ε j z + u0t z| ^ p +
          B * |zeroUSeq A B p q f g ε j z + u0 z| ^ q) r.1 r.2 := by
      ext r; exact zeroWSeq_succ A B p q f g ε j r
    have hUx_eq : zeroUxSeq A B p q f g ε (j + 1) = fun r ↦
        duhamelDx (fun z ↦ A * |zeroWSeq A B p q f g ε j z + u0t z| ^ p +
          B * |zeroUSeq A B p q f g ε j z + u0 z| ^ q) r.1 r.2 := by
      ext r; exact zeroUxSeq_succ A B p q f g ε j r
    have hWx_eq : zeroWxSeq A B p q f g ε (j + 1) = fun r ↦
        duhamelDt (fun z ↦
          A * p * signedPow p (zeroWSeq A B p q f g ε j z + u0t z) *
              (zeroWxSeq A B p q f g ε j z + u0tx z) +
            B * q * signedPow q (zeroUSeq A B p q f g ε j z + u0 z) *
              (zeroUxSeq A B p q f g ε j z + u0x z)) r.1 r.2 := by
      ext r; exact zeroWxSeq_succ A B p q f g ε j r
    rw [hU_eq, hW_eq, hUx_eq, hWx_eq]
    exact ⟨hU_s, hW_s, hUx_s, hWx_s⟩

end

end Papers.arxiv_2205_07198
