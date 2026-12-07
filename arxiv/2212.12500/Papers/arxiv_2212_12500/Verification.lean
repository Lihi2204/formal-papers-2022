module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12500.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundary Reduction for Three-Point Sawin Gap (`arxiv-2212.12500`)

Analytic concavity reduction for the 4-parameter three-point Sawin entropy gap across distributions
supported on `{a₁, a₂, 1}` with `0 ≤ a₁ ≤ 1 / 4` and `a₁ ≤ a₂ ≤ 1 / 2` for general `(α, c)` with
`α ≤ 1` and `c < 1 / 2` (in particular `(α₀, c₀)` and `(alphaOpt b₂, cOfRoot b₂)`), reducing
general feasibility to three boundary/crease families (`p₁ = 0 ∨ p₂ = 0`, `p₃ = 0`, and
`p₁ = 1 - 2 * p₃ ∧ p₂ = p₃`) under standard Lean axioms.

## Main declarations

* `threePointSawinGap_nonneg_of_families_gen`, `threePointSawinGap_nonneg_of_families`: exact
  analytic concavity reduction from general 4-parameter 3-point distributions on `{a₁, a₂, 1}` to
  the three boundary/crease families.

## Source correspondence

* `main.tex:590-605`: `threePointSawinGap_nonneg_of_families_gen`,
  `threePointSawinGap_nonneg_of_families`.
-/

public section

namespace Papers.arxiv_2212_12500

section AnalyticBoundaryReduction

private lemma concave_quad_ge_min {A B C L R x : ℝ} (hA : A ≤ 0) (hLx : L ≤ x) (hxR : x ≤ R) :
    min (A * L ^ 2 + B * L + C) (A * R ^ 2 + B * R + C) ≤ A * x ^ 2 + B * x + C := by
  rcases eq_or_lt_of_le (hLx.trans hxR) with hLR | hLR
  · have hxL : x = L := le_antisymm (hxR.trans hLR.symm.le) hLx
    rw [hxL]
    exact min_le_left _ _
  · set lam := (R - x) / (R - L)
    have hRL : 0 < R - L := sub_pos.2 hLR
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 hxR) hRL.le
    have hlam1 : 0 ≤ 1 - lam := by
      have : 1 - lam = (x - L) / (R - L) := by dsimp [lam]; field_simp [hRL.ne']; ring
      rw [this]
      exact div_nonneg (sub_nonneg.2 hLx) hRL.le
    have hid : A * x ^ 2 + B * x + C -
        (lam * (A * L ^ 2 + B * L + C) + (1 - lam) * (A * R ^ 2 + B * R + C)) =
        -A * (x - L) * (R - x) := by
      dsimp [lam]
      field_simp [hRL.ne']
      ring
    have hdiff : 0 ≤ -A * (x - L) * (R - x) :=
      mul_nonneg (mul_nonneg (neg_nonneg.2 hA) (sub_nonneg.2 hLx)) (sub_nonneg.2 hxR)
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left (A * L ^ 2 + B * L + C)
      (A * R ^ 2 + B * R + C)) hlam0
    have hm2 := mul_le_mul_of_nonneg_left (min_le_right (A * L ^ 2 + B * L + C)
      (A * R ^ 2 + B * R + C)) hlam1
    linarith

private lemma quad_ge_min_of_slope_nonpos {A B C L R x : ℝ}
    (h : A ≤ 0 ∨ 2 * A * R + B ≤ 0) (hLx : L ≤ x) (hxR : x ≤ R) :
    min (A * L ^ 2 + B * L + C) (A * R ^ 2 + B * R + C) ≤ A * x ^ 2 + B * x + C := by
  rcases le_or_gt A 0 with hA | hA
  · exact concave_quad_ge_min hA hLx hxR
  · have hslope : 2 * A * R + B ≤ 0 := h.resolve_left hA.not_ge
    have hxR_le : A * R ^ 2 + B * R + C ≤ A * x ^ 2 + B * x + C := by
      have hid : (A * x ^ 2 + B * x + C) - (A * R ^ 2 + B * R + C) =
          (R - x) * (-(A * (x + R) + B)) := by ring
      have h1 : A * (x + R) + B ≤ 2 * A * R + B := by nlinarith
      have h2 : 0 ≤ -(A * (x + R) + B) := by linarith
      nlinarith [sub_nonneg.2 hxR]
    exact (min_le_right _ _).trans hxR_le

private lemma log_three_lt_four_thirds : Real.log 3 < 4 / 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
    linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
  have hpow : (4 / 3 : ℝ) ^ 4 ≤ (Real.exp (1 / 3)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have hexp : (Real.exp (1 / 3)) ^ 4 = Real.exp (4 / 3) := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [show (3 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]

private noncomputable def phiExp (t : ℝ) : ℝ := binEntropy₂ (Real.exp t)

private lemma concaveOn_phiExp : ConcaveOn ℝ (Set.Icc (Real.log (1 / 4)) 0) phiExp := by
  let f' : ℝ → ℝ := fun t ↦
    Real.exp t * (Real.log (1 - Real.exp t) - Real.log (Real.exp t)) / Real.log 2
  let f'' : ℝ → ℝ := fun t ↦
    Real.exp t * (Real.log (1 - Real.exp t) - Real.log (Real.exp t) -
      1 / (1 - Real.exp t)) / Real.log 2
  have hcont : ContinuousOn phiExp (Set.Icc (Real.log (1 / 4)) 0) :=
    (binEntropy₂_continuous.comp Real.continuous_exp).continuousOn
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'')
    (convex_Icc _ _) hcont ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_lt1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht.2
    have hd := (hasDerivAt_binEntropy₂ hexp_pos.ne' hexp_lt1.ne).comp t (Real.hasDerivAt_exp t)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp [f']
    ring
  · intro t ht
    rw [interior_Icc] at ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_lt1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht.2
    have h1sub : 0 < 1 - Real.exp t := sub_pos.2 hexp_lt1
    have hd_log1 : HasDerivAt (fun s ↦ Real.log (1 - Real.exp s))
        ((-Real.exp t) / (1 - Real.exp t)) t := by
      have hsub : HasDerivAt (fun s ↦ 1 - Real.exp s) (-Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_sub 1
      exact hsub.log h1sub.ne'
    have hd_log2 : HasDerivAt (fun s ↦ Real.log (Real.exp s)) 1 t := by
      have h := (Real.hasDerivAt_exp t).log hexp_pos.ne'
      simpa [div_self hexp_pos.ne'] using h
    have hd_diff := hd_log1.sub hd_log2
    have hd_prod := (Real.hasDerivAt_exp t).mul hd_diff
    have hd_div := hd_prod.div_const (Real.log 2)
    refine (hd_div.congr_deriv ?_).hasDerivWithinAt
    dsimp [f'']
    field_simp [h1sub.ne']
    ring
  · intro t ht
    rw [interior_Icc] at ht
    set x := Real.exp t
    have hx_gt : 1 / 4 < x := by
      have := Real.exp_lt_exp.2 ht.1
      rwa [Real.exp_log (by norm_num)] at this
    have hx_lt : x < 1 := Real.exp_lt_one_iff.2 ht.2
    have h1x : 0 < 1 - x := sub_pos.2 hx_lt
    have hlog1 : Real.log (1 - x) ≤ Real.log (3 / 4) :=
      Real.log_le_log h1x (by linarith)
    have hlog2 : Real.log (1 / 4) ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx_gt.le
    have hinv : 4 / 3 ≤ 1 / (1 - x) := by
      rw [div_le_div_iff₀ (by norm_num) h1x]
      linarith
    have hlog34 : Real.log (3 / 4) - Real.log (1 / 4) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hneg : Real.log (1 - x) - Real.log x - 1 / (1 - x) < 0 := by
      linarith [log_three_lt_four_thirds]
    dsimp [f'']
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hneg.le)
      (Real.log_pos one_lt_two).le

private noncomputable def psiExp (t : ℝ) : ℝ := binEntropy₂ (Real.exp t) / Real.exp t

private lemma concaveOn_psiExp : ConcaveOn ℝ (Set.Icc (Real.log (1 / 4)) 0) psiExp := by
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 - Real.exp t) / Real.exp t / Real.log 2
  let g'' : ℝ → ℝ := fun t ↦
    (-Real.exp t / (1 - Real.exp t) - Real.log (1 - Real.exp t)) / Real.exp t / Real.log 2
  have hcont : ContinuousOn psiExp (Set.Icc (Real.log (1 / 4)) 0) :=
    ((binEntropy₂_continuous.comp Real.continuous_exp).div Real.continuous_exp
      fun t ↦ (Real.exp_pos t).ne').continuousOn
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := g') (f'' := g'')
    (convex_Icc _ _) hcont ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    set x := Real.exp t
    have hx_pos : 0 < x := Real.exp_pos t
    have hx_lt1 : x < 1 := Real.exp_lt_one_iff.2 ht.2
    have h1x : 0 < 1 - x := sub_pos.2 hx_lt1
    have hd_num := (hasDerivAt_binEntropy₂ hx_pos.ne' hx_lt1.ne).comp t (Real.hasDerivAt_exp t)
    have hd_quot := hd_num.div (Real.hasDerivAt_exp t) hx_pos.ne'
    refine (hd_quot.congr_deriv ?_).hasDerivWithinAt
    have hbin : binEntropy₂ x =
        -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 := by
      rw [binEntropy₂_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        Real.negMulLog_def]
      ring
    dsimp [g', x] at hbin ⊢
    rw [hbin]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hx_pos.ne', hlog2_ne]
    ring
  · intro t ht
    rw [interior_Icc] at ht
    have hx_pos : 0 < Real.exp t := Real.exp_pos t
    have hx_lt1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht.2
    have h1x : 0 < 1 - Real.exp t := sub_pos.2 hx_lt1
    have hd_log1 : HasDerivAt (fun s ↦ Real.log (1 - Real.exp s))
        ((-Real.exp t) / (1 - Real.exp t)) t := by
      have hsub : HasDerivAt (fun s ↦ 1 - Real.exp s) (-Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_sub 1
      exact hsub.log h1x.ne'
    have hd_quot := (hd_log1.div (Real.hasDerivAt_exp t) hx_pos.ne').div_const (Real.log 2)
    refine (hd_quot.congr_deriv ?_).hasDerivWithinAt
    dsimp [g'']
    field_simp [hx_pos.ne', h1x.ne']
  · intro t ht
    rw [interior_Icc] at ht
    set x := Real.exp t
    have hx_pos : 0 < x := Real.exp_pos t
    have hx_lt1 : x < 1 := Real.exp_lt_one_iff.2 ht.2
    have h1x : 0 < 1 - x := sub_pos.2 hx_lt1
    have hlog_ge := Real.one_sub_inv_le_log_of_pos h1x
    have hrew : 1 - (1 - x)⁻¹ = -x / (1 - x) := by
      field_simp [h1x.ne']
      ring
    have hnum : -x / (1 - x) - Real.log (1 - x) ≤ 0 := by linarith
    dsimp [g'']
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hnum hx_pos.le)
      (Real.log_pos one_lt_two).le

private lemma phiExp_midpoint_nonpos {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁_le : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 / 2) :
    binEntropy₂ (sawinIndepArg a₁ a₁) - 2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
      binEntropy₂ (sawinIndepArg a₂ a₂) ≤ 0 := by
  have hx₁ : 1 / 2 ≤ 1 - a₁ := by linarith
  have hx₁_le1 : 1 - a₁ ≤ 1 := by linarith
  have hx₂ : 1 / 2 ≤ 1 - a₂ := by linarith
  have hx₂_le1 : 1 - a₂ ≤ 1 := by linarith
  set u₁ := Real.log (1 - a₁)
  set u₂ := Real.log (1 - a₂)
  have hu₁_mem : 2 * u₁ ∈ Set.Icc (Real.log (1 / 4)) 0 := by
    refine ⟨?_, ?_⟩
    · have h1 : Real.log (1 / 2) ≤ u₁ := Real.log_le_log (by norm_num) hx₁
      have h2 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    · have h1 : u₁ ≤ 0 := Real.log_nonpos (by linarith) hx₁_le1
      linarith
  have hu₂_mem : 2 * u₂ ∈ Set.Icc (Real.log (1 / 4)) 0 := by
    refine ⟨?_, ?_⟩
    · have h1 : Real.log (1 / 2) ≤ u₂ := Real.log_le_log (by norm_num) hx₂
      have h2 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    · have h1 : u₂ ≤ 0 := Real.log_nonpos (by linarith) hx₂_le1
      linarith
  have hmid := concaveOn_phiExp.2 hu₁_mem hu₂_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have harg : (1 / 2 : ℝ) * (2 * u₁) + (1 / 2) * (2 * u₂) = u₁ + u₂ := by ring
  rw [harg] at hmid
  have he11 : phiExp (2 * u₁) = binEntropy₂ (sawinIndepArg a₁ a₁) := by
    dsimp [phiExp, u₁]
    rw [sawinIndepArg_eq_one_sub, binEntropy₂_one_sub]
    congr 1
    rw [show 2 * Real.log (1 - a₁) = Real.log (1 - a₁) + Real.log (1 - a₁) by ring,
      Real.exp_add, Real.exp_log (by linarith)]
  have he12 : phiExp (u₁ + u₂) = binEntropy₂ (sawinIndepArg a₁ a₂) := by
    dsimp [phiExp, u₁, u₂]
    rw [sawinIndepArg_eq_one_sub, binEntropy₂_one_sub]
    congr 1
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have he22 : phiExp (2 * u₂) = binEntropy₂ (sawinIndepArg a₂ a₂) := by
    dsimp [phiExp, u₂]
    rw [sawinIndepArg_eq_one_sub, binEntropy₂_one_sub]
    congr 1
    rw [show 2 * Real.log (1 - a₂) = Real.log (1 - a₂) + Real.log (1 - a₂) by ring,
      Real.exp_add, Real.exp_log (by linarith)]
  linarith

private lemma psiExp_midpoint_nonpos {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁_le : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 / 2) :
    (1 - a₂) ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) -
      2 * (1 - a₁) * (1 - a₂) * binEntropy₂ (sawinIndepArg a₁ a₂) +
      (1 - a₁) ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂) ≤ 0 := by
  have hx₁ : 1 / 2 ≤ 1 - a₁ := by linarith
  have hx₁_le1 : 1 - a₁ ≤ 1 := by linarith
  have hx₂ : 1 / 2 ≤ 1 - a₂ := by linarith
  have hx₂_le1 : 1 - a₂ ≤ 1 := by linarith
  set u₁ := Real.log (1 - a₁)
  set u₂ := Real.log (1 - a₂)
  have hu₁_mem : 2 * u₁ ∈ Set.Icc (Real.log (1 / 4)) 0 := by
    refine ⟨?_, ?_⟩
    · have h1 : Real.log (1 / 2) ≤ u₁ := Real.log_le_log (by norm_num) hx₁
      have h2 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    · linarith [Real.log_nonpos (by linarith) hx₁_le1]
  have hu₂_mem : 2 * u₂ ∈ Set.Icc (Real.log (1 / 4)) 0 := by
    refine ⟨?_, ?_⟩
    · have h1 : Real.log (1 / 2) ≤ u₂ := Real.log_le_log (by norm_num) hx₂
      have h2 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    · linarith [Real.log_nonpos (by linarith) hx₂_le1]
  have hmid := concaveOn_psiExp.2 hu₁_mem hu₂_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have harg : (1 / 2 : ℝ) * (2 * u₁) + (1 / 2) * (2 * u₂) = u₁ + u₂ := by ring
  rw [harg] at hmid
  have he1 : Real.exp (2 * u₁) = (1 - a₁) ^ 2 := by
    dsimp [u₁]
    rw [show 2 * Real.log (1 - a₁) = Real.log (1 - a₁) + Real.log (1 - a₁) by ring,
      Real.exp_add, Real.exp_log (by linarith), sq]
  have he12 : Real.exp (u₁ + u₂) = (1 - a₁) * (1 - a₂) := by
    dsimp [u₁, u₂]
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have he2 : Real.exp (2 * u₂) = (1 - a₂) ^ 2 := by
    dsimp [u₂]
    rw [show 2 * Real.log (1 - a₂) = Real.log (1 - a₂) + Real.log (1 - a₂) by ring,
      Real.exp_add, Real.exp_log (by linarith), sq]
  have hp1 : psiExp (2 * u₁) = binEntropy₂ (sawinIndepArg a₁ a₁) / (1 - a₁) ^ 2 := by
    dsimp [psiExp]; rw [he1, sawinIndepArg_eq_one_sub, binEntropy₂_one_sub, sq]
  have hp12 : psiExp (u₁ + u₂) =
      binEntropy₂ (sawinIndepArg a₁ a₂) / ((1 - a₁) * (1 - a₂)) := by
    dsimp [psiExp]; rw [he12, sawinIndepArg_eq_one_sub, binEntropy₂_one_sub]
  have hp2 : psiExp (2 * u₂) = binEntropy₂ (sawinIndepArg a₂ a₂) / (1 - a₂) ^ 2 := by
    dsimp [psiExp]; rw [he2, sawinIndepArg_eq_one_sub, binEntropy₂_one_sub, sq]
  rw [hp1, hp12, hp2] at hmid
  have hpos : 0 < (1 - a₁) ^ 2 * (1 - a₂) ^ 2 := by positivity
  have hdiff : psiExp (2 * u₁) - 2 * psiExp (u₁ + u₂) + psiExp (2 * u₂) ≤ 0 := by
    rw [hp1, hp12, hp2]; linarith
  have hmul := mul_nonpos_of_nonneg_of_nonpos hpos.le hdiff
  rw [hp1, hp12, hp2] at hmul
  have hx1_ne : 1 - a₁ ≠ 0 := by linarith
  have hx2_ne : 1 - a₂ ≠ 0 := by linarith
  have hident : (1 - a₁) ^ 2 * (1 - a₂) ^ 2 *
      (binEntropy₂ (sawinIndepArg a₁ a₁) / (1 - a₁) ^ 2 -
        2 * (binEntropy₂ (sawinIndepArg a₁ a₂) / ((1 - a₁) * (1 - a₂))) +
        binEntropy₂ (sawinIndepArg a₂ a₂) / (1 - a₂) ^ 2) =
      (1 - a₂) ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) -
        2 * (1 - a₁) * (1 - a₂) * binEntropy₂ (sawinIndepArg a₁ a₂) +
        (1 - a₁) ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂) := by
    field_simp [hx1_ne, hx2_ne]
  linarith

private lemma threePoint_family1_p1_zero {α c : ℝ} (hc_half : c < 1 / 2)
    (hF1 : ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ c →
      0 ≤ (1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b)
    {a₁ a₂ p₂ p₃ : ℝ} (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ 1 / 2)
    (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hsum : 0 + p₂ + p₃ = 1)
    (hexp : 0 * a₁ + p₂ * a₂ + p₃ ≤ c) :
    0 ≤ threePointSawinGap α a₁ a₂ 0 p₂ p₃ := by
  have hp₂_eq : p₂ = 1 - p₃ := by linarith
  have hp₃_le : p₃ ≤ 1 / 2 := by nlinarith [hc_half]
  have hd1 : min (0 : ℝ) (1 - 2 * p₃) = 0 := min_eq_left (by linarith)
  have hd2 : max (0 : ℝ) (1 - 2 * p₃ - 0) = 1 - 2 * p₃ := by
    rw [sub_zero]
    exact max_eq_right (by linarith)
  have hind : sawinIndepArg a₂ a₂ = 2 * a₂ - a₂ ^ 2 := by rw [sawinIndepArg_def]; ring
  have hf1 := hF1 a₂ p₃ ha₂0 ha₂ hp₃ hp₃_le (by nlinarith)
  rw [threePointSawinGap_def]
  dsimp only
  rw [hd1, hd2, hind, hp₂_eq]
  linarith

private lemma threePoint_family1_p2_zero {α c : ℝ} (hc_half : c < 1 / 2)
    (hF1 : ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ c →
      0 ≤ (1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b)
    {a₁ a₂ p₁ p₃ : ℝ} (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ 1 / 2)
    (hp₁ : 0 ≤ p₁) (hp₃ : 0 ≤ p₃) (hsum : p₁ + 0 + p₃ = 1)
    (hexp : p₁ * a₁ + 0 * a₂ + p₃ ≤ c) :
    0 ≤ threePointSawinGap α a₁ a₂ p₁ 0 p₃ := by
  have hp₁_eq : p₁ = 1 - p₃ := by linarith
  have hp₃_le : p₃ ≤ 1 / 2 := by nlinarith [hc_half]
  have hd1 : min p₁ (1 - 2 * p₃) = 1 - 2 * p₃ := min_eq_right (by linarith)
  have hd2 : max (0 : ℝ) (1 - 2 * p₃ - p₁) = 0 := max_eq_left (by linarith)
  have hind : sawinIndepArg a₁ a₁ = 2 * a₁ - a₁ ^ 2 := by rw [sawinIndepArg_def]; ring
  have hf1 := hF1 a₁ p₃ ha₁0 ha₁ hp₃ hp₃_le (by nlinarith)
  rw [threePointSawinGap_def]
  dsimp only
  rw [hd1, hd2, hind, hp₁_eq]
  linear_combination hf1

private lemma threePoint_eq_atoms {α c : ℝ} (hc_half : c < 1 / 2)
    (hF1 : ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ c →
      0 ≤ (1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b)
    {b p₁ p₂ p₃ : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hsum : p₁ + p₂ + p₃ = 1)
    (hexp : p₁ * b + p₂ * b + p₃ ≤ c) :
    0 ≤ threePointSawinGap α b b p₁ p₂ p₃ := by
  have hp₃_le : p₃ ≤ 1 / 2 := by nlinarith [hc_half]
  have hd_sum : min p₁ (1 - 2 * p₃) + max 0 (1 - 2 * p₃ - p₁) = 1 - 2 * p₃ := by
    rcases le_total p₁ (1 - 2 * p₃) with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonneg.2 hle)]; ring
    · rw [min_eq_right hge, max_eq_left (sub_nonpos.2 hge)]; ring
  have hind : sawinIndepArg b b = 2 * b - b ^ 2 := by rw [sawinIndepArg_def]; ring
  have hf1 := hF1 b p₃ hb0 hb hp₃ hp₃_le (by nlinarith)
  rw [threePointSawinGap_def]
  dsimp only
  have hrew : (1 - α) * (p₁ ^ 2 * binEntropy₂ (sawinIndepArg b b) +
        2 * p₁ * p₂ * binEntropy₂ (sawinIndepArg b b) +
        p₂ ^ 2 * binEntropy₂ (sawinIndepArg b b)) +
      α * (min p₁ (1 - 2 * p₃) * binEntropy₂ (min (2 * b) (1 / 2)) +
        max 0 (1 - 2 * p₃ - p₁) * binEntropy₂ (min (2 * b) (1 / 2))) -
      (p₁ * binEntropy₂ b + p₂ * binEntropy₂ b) =
      (1 - α) * (p₁ + p₂) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (min p₁ (1 - 2 * p₃) + max 0 (1 - 2 * p₃ - p₁)) *
          binEntropy₂ (min (2 * b) (1 / 2)) -
        (p₁ + p₂) * binEntropy₂ b := by
    rw [hind]; ring
  rw [hrew, hd_sum, show p₁ + p₂ = 1 - p₃ by linarith]
  exact hf1

private lemma threePoint_step_B_exp_eq {α c : ℝ} (hα₁ : α ≤ 1) (hc_half : c < 1 / 2)
    (hF1 : ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ c →
      0 ≤ (1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b)
    (hF2 : ∀ a₁ a₂ p₁ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₁ → p₁ ≤ 1 → p₁ * a₁ + (1 - p₁) * a₂ ≤ c →
      0 ≤ threePointSawinGap α a₁ a₂ p₁ (1 - p₁) 0)
    (hF3 : ∀ a₁ a₂ p₃ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₃ → p₃ ≤ 1 / 2 → (1 - 2 * p₃) * a₁ + p₃ * a₂ + p₃ ≤ c →
      0 ≤ threePointSawinGap α a₁ a₂ (1 - 2 * p₃) p₃ p₃)
    {a₁ a₂ p₁ p₂ p₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁4 : a₁ ≤ 1 / 4) (hlt : a₁ < a₂) (ha₂ : a₂ ≤ 1 / 2)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hsum : p₁ + p₂ + p₃ = 1)
    (hexp : p₁ * a₁ + p₂ * a₂ + p₃ = c) :
    0 ≤ threePointSawinGap α a₁ a₂ p₁ p₂ p₃ := by
  set Δ := a₂ - a₁
  have hΔ : 0 < Δ := sub_pos.2 hlt
  set α₁ := (a₂ - c) / Δ
  set β₁ := (1 - a₂) / Δ
  set α₂ := (c - a₁) / Δ
  set β₂ := -(1 - a₁) / Δ
  have hβ₁ : 0 < β₁ := div_pos (by linarith) hΔ
  have hβ₂ : β₂ < 0 := by
    dsimp [β₂]; exact div_neg_of_neg_of_pos (by linarith) hΔ
  let P₁ : ℝ → ℝ := fun s ↦ α₁ + β₁ * s
  let P₂ : ℝ → ℝ := fun s ↦ α₂ + β₂ * s
  let G : ℝ → ℝ := fun s ↦ threePointSawinGap α a₁ a₂ (P₁ s) (P₂ s) s
  have hP_sum : ∀ s, P₁ s + P₂ s + s = 1 := fun s ↦ by
    dsimp [P₁, P₂, α₁, β₁, α₂, β₂, Δ]; field_simp [hΔ.ne']; ring
  have hP_exp : ∀ s, P₁ s * a₁ + P₂ s * a₂ + s = c := fun s ↦ by
    dsimp [P₁, P₂, α₁, β₁, α₂, β₂, Δ]; field_simp [hΔ.ne']; ring
  have hp₁_eq : p₁ = P₁ p₃ := by
    have : p₁ * Δ = (a₂ - c) + (1 - a₂) * p₃ := by
      dsimp [Δ]; nlinarith [hsum, hexp]
    dsimp [P₁, α₁, β₁]; field_simp [hΔ.ne']; linarith
  have hp₂_eq : p₂ = P₂ p₃ := by linarith [hsum, hP_sum p₃, hp₁_eq]
  set L := max (0 : ℝ) (-α₁ / β₁)
  set R := α₂ / (-β₂)
  have hp₃_L : L ≤ p₃ := by
    refine max_le hp₃ ?_
    rw [div_le_iff₀ hβ₁]
    linarith [hp₁, hp₁_eq]
  have hp₃_R : p₃ ≤ R := by
    rw [le_div_iff₀ (neg_pos.2 hβ₂)]
    have : 0 ≤ α₂ + β₂ * p₃ := by linarith [hp₂, hp₂_eq]
    linarith
  have hfeas : ∀ s, L ≤ s → s ≤ R → 0 ≤ s ∧ 0 ≤ P₁ s ∧ 0 ≤ P₂ s := by
    intro s hsL hsR
    refine ⟨(le_max_left _ _).trans hsL, ?_, ?_⟩
    · have h1 : -α₁ / β₁ ≤ s := (le_max_right _ _).trans hsL
      rw [div_le_iff₀ hβ₁] at h1
      dsimp [P₁]; linarith
    · rw [le_div_iff₀ (neg_pos.2 hβ₂)] at hsR
      dsimp [P₂]; linarith
  have hGL : 0 ≤ G L := by
    obtain ⟨hL0, hLP1, hLP2⟩ := hfeas L le_rfl (hp₃_L.trans hp₃_R)
    rcases le_total 0 (-α₁ / β₁) with hle | hge
    · have hL_eq : L = -α₁ / β₁ := max_eq_right hle
      have hP1z : P₁ L = 0 := by dsimp [P₁]; rw [hL_eq]; field_simp [hβ₁.ne']; ring
      have hexpL := hP_exp L
      rw [hP1z] at hexpL
      dsimp [G]
      rw [hP1z]
      exact threePoint_family1_p1_zero hc_half hF1 (ha₁.trans hlt.le) ha₂ hLP2 hL0
        (by linarith [hP_sum L, hP1z]) hexpL.le
    · have hL_eq : L = 0 := max_eq_left hge
      have hP2_eq : P₂ 0 = 1 - P₁ 0 := by linarith [hP_sum 0]
      have hexp0 := hP_exp 0
      rw [hP2_eq] at hexp0
      dsimp [G]
      rw [hL_eq, hP2_eq]
      exact hF2 a₁ a₂ (P₁ 0) ha₁ ha₁4 hlt.le ha₂ (by simpa [hL_eq] using hLP1)
        (by linarith [show 0 ≤ P₂ 0 by simpa [hL_eq] using hLP2])
        (by linarith [hexp0])
  have hGR : 0 ≤ G R := by
    obtain ⟨hR0, hRP1, _⟩ := hfeas R (hp₃_L.trans hp₃_R) le_rfl
    have hP2z : P₂ R = 0 := by
      dsimp [P₂, R]
      have hne : β₂ ≠ 0 := hβ₂.ne
      rw [div_neg, mul_neg, mul_div_cancel₀ _ hne, add_neg_cancel]
    have hexpR := hP_exp R
    rw [hP2z] at hexpR
    dsimp [G]
    rw [hP2z]
    exact threePoint_family1_p2_zero hc_half hF1 ha₁ (ha₁4.trans (by norm_num)) hRP1 hR0
      (by linarith [hP_sum R, hP2z]) hexpR.le
  set sCr := (1 - α₁) / (2 + β₁)
  have h2β₁ : 0 < 2 + β₁ := by linarith
  have hcr_iff : ∀ s, P₁ s ≤ 1 - 2 * s ↔ s ≤ sCr := fun s ↦ by
    dsimp [P₁, sCr]
    rw [le_div_iff₀ h2β₁]
    constructor <;> intro h <;> linarith
  have hG_cr : L ≤ sCr → sCr ≤ R → 0 ≤ G sCr := by
    intro h1 h2
    obtain ⟨h0, _, _⟩ := hfeas sCr h1 h2
    have hP1c : P₁ sCr = 1 - 2 * sCr := by
      dsimp [P₁, sCr]; field_simp [h2β₁.ne']; ring
    have hP2c : P₂ sCr = sCr := by linarith [hP_sum sCr, hP1c]
    have hexpc := hP_exp sCr
    rw [hP1c, hP2c] at hexpc
    have hsCr_half : sCr ≤ 1 / 2 := by
      have : 0 ≤ 1 - 2 * sCr := by linarith [(hfeas sCr h1 h2).2.1]
      linarith
    dsimp [G]
    rw [hP1c, hP2c]
    exact hF3 a₁ a₂ sCr ha₁ ha₁4 hlt.le ha₂ h0 hsCr_half hexpc.le
  set H₁₁ := binEntropy₂ (sawinIndepArg a₁ a₁)
  set H₁₂ := binEntropy₂ (sawinIndepArg a₁ a₂)
  set H₂₂ := binEntropy₂ (sawinIndepArg a₂ a₂)
  set HD₁ := binEntropy₂ (min (2 * a₁) (1 / 2))
  set HD₂ := binEntropy₂ (min (2 * a₂) (1 / 2))
  set HA₁ := binEntropy₂ a₁
  set HA₂ := binEntropy₂ a₂
  set A_B := (1 - α) * (β₁ ^ 2 * H₁₁ + 2 * β₁ * β₂ * H₁₂ + β₂ ^ 2 * H₂₂)
  have hAB_nonpos : A_B ≤ 0 := by
    have hpsi := psiExp_midpoint_nonpos ha₁ hlt.le ha₂
    have hα : 0 ≤ 1 - α := sub_nonneg.2 hα₁
    have hid : β₁ ^ 2 * H₁₁ + 2 * β₁ * β₂ * H₁₂ + β₂ ^ 2 * H₂₂ =
        ((1 - a₂) ^ 2 * H₁₁ - 2 * (1 - a₁) * (1 - a₂) * H₁₂ + (1 - a₁) ^ 2 * H₂₂) / Δ ^ 2 := by
      dsimp [β₁, β₂]
      field_simp [hΔ.ne']
      ring
    dsimp [A_B]
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hα (div_nonpos_of_nonpos_of_nonneg hpsi (sq_nonneg Δ))
  rw [hp₁_eq, hp₂_eq]
  change 0 ≤ G p₃
  rcases le_total p₃ sCr with hle_cr | hge_cr
  · set R' := min R sCr
    have hp₃_R' : p₃ ≤ R' := le_min hp₃_R hle_cr
    let B_lo := (1 - α) * (2 * α₁ * β₁ * H₁₁ + 2 * (α₁ * β₂ + α₂ * β₁) * H₁₂ +
        2 * α₂ * β₂ * H₂₂) + α * (β₁ * HD₁ - (2 + β₁) * HD₂) -
        (β₁ * HA₁ + β₂ * HA₂)
    let C_lo := (1 - α) * (α₁ ^ 2 * H₁₁ + 2 * α₁ * α₂ * H₁₂ + α₂ ^ 2 * H₂₂) +
        α * (α₁ * HD₁ + (1 - α₁) * HD₂) - (α₁ * HA₁ + α₂ * HA₂)
    have hG_eq : ∀ s, s ≤ sCr → G s = A_B * s ^ 2 + B_lo * s + C_lo := by
      intro s hs
      have hcr : P₁ s ≤ 1 - 2 * s := (hcr_iff s).2 hs
      dsimp [G]
      rw [threePointSawinGap_def]
      dsimp only
      rw [min_eq_left hcr, max_eq_right (sub_nonneg.2 hcr)]
      dsimp [P₁, P₂, A_B, B_lo, C_lo, H₁₁, H₁₂, H₂₂, HD₁, HD₂, HA₁, HA₂]
      ring
    have hmin := concave_quad_ge_min hAB_nonpos hp₃_L hp₃_R' (B := B_lo) (C := C_lo)
    rw [← hG_eq p₃ hle_cr, ← hG_eq L (hp₃_L.trans hle_cr),
      ← hG_eq R' (min_le_right _ _)] at hmin
    have hGR' : 0 ≤ G R' := by
      rcases le_total R sCr with hR | hs
      · simpa [R', min_eq_left hR] using hGR
      · simpa [R', min_eq_right hs] using hG_cr (hp₃_L.trans hle_cr) hs
    exact (le_min hGL hGR').trans hmin
  · set L' := max L sCr
    have hp₃_L' : L' ≤ p₃ := max_le hp₃_L hge_cr
    let B_hi := (1 - α) * (2 * α₁ * β₁ * H₁₁ + 2 * (α₁ * β₂ + α₂ * β₁) * H₁₂ +
        2 * α₂ * β₂ * H₂₂) - 2 * α * HD₁ - (β₁ * HA₁ + β₂ * HA₂)
    let C_hi := (1 - α) * (α₁ ^ 2 * H₁₁ + 2 * α₁ * α₂ * H₁₂ + α₂ ^ 2 * H₂₂) +
        α * HD₁ - (α₁ * HA₁ + α₂ * HA₂)
    have hG_eq : ∀ s, sCr ≤ s → G s = A_B * s ^ 2 + B_hi * s + C_hi := by
      intro s hs
      have hcr : 1 - 2 * s ≤ P₁ s := by
        dsimp [P₁, sCr] at hs ⊢
        rw [div_le_iff₀ h2β₁] at hs
        linarith
      dsimp [G]
      rw [threePointSawinGap_def]
      dsimp only
      rw [min_eq_right hcr, max_eq_left (sub_nonpos.2 hcr)]
      dsimp [P₁, P₂, A_B, B_hi, C_hi, H₁₁, H₁₂, H₂₂, HD₁, HA₁, HA₂]
      ring
    have hmin := concave_quad_ge_min hAB_nonpos hp₃_L' hp₃_R (B := B_hi) (C := C_hi)
    rw [← hG_eq p₃ hge_cr, ← hG_eq L' (le_max_right _ _),
      ← hG_eq R (hge_cr.trans hp₃_R)] at hmin
    have hGL' : 0 ≤ G L' := by
      rcases le_total L sCr with hL | hs
      · simpa [L', max_eq_right hL] using hG_cr hL (hge_cr.trans hp₃_R)
      · simpa [L', max_eq_left hs] using hGL
    exact (le_min hGL' hGR).trans hmin

/-- **General analytic boundary reduction** (`subsec:ver_support3`): nonnegativity of
`threePointSawinGap` at any `(α, c)` with `α ≤ 1` and `c < 1 / 2` across all 3-point distributions
on `{a₁, a₂, 1}` with `0 ≤ a₁ ≤ 1 / 4` and `a₁ ≤ a₂ ≤ 1 / 2` reduces analytically to the three
boundary/crease families: Family 1 (`p₁ = 0 ∨ p₂ = 0`), Family 2 (`p₃ = 0`), and Family 3
(`p₁ = 1 - 2 * p₃, p₂ = p₃`). -/
theorem threePointSawinGap_nonneg_of_families_gen {α c : ℝ} (hα₁ : α ≤ 1) (hc_half : c < 1 / 2)
    (hF1 : ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ c →
      0 ≤ (1 - α) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b)
    (hF2 : ∀ a₁ a₂ p₁ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₁ → p₁ ≤ 1 → p₁ * a₁ + (1 - p₁) * a₂ ≤ c →
      0 ≤ threePointSawinGap α a₁ a₂ p₁ (1 - p₁) 0)
    (hF3 : ∀ a₁ a₂ p₃ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₃ → p₃ ≤ 1 / 2 → (1 - 2 * p₃) * a₁ + p₃ * a₂ + p₃ ≤ c →
      0 ≤ threePointSawinGap α a₁ a₂ (1 - 2 * p₃) p₃ p₃)
    {a₁ a₂ p₁ p₂ p₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁4 : a₁ ≤ 1 / 4) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 / 2)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hsum : p₁ + p₂ + p₃ = 1) (hexp : p₁ * a₁ + p₂ * a₂ + p₃ ≤ c) :
    0 ≤ threePointSawinGap α a₁ a₂ p₁ p₂ p₃ := by
  rcases eq_or_lt_of_le ha₁₂ with rfl | hlt
  · exact threePoint_eq_atoms hc_half hF1 ha₁ ha₂ hp₁ hp₂ hp₃ hsum hexp
  set Δ := a₂ - a₁
  have hΔ : 0 < Δ := sub_pos.2 hlt
  have hp₃_half : p₃ ≤ 1 / 2 := by nlinarith [hc_half]
  set p₁Min := ((1 - p₃) * a₂ + p₃ - c) / Δ
  set L := max (0 : ℝ) p₁Min
  set R := 1 - p₃
  have hp₁_L : L ≤ p₁ := by
    refine max_le hp₁ ?_
    dsimp [p₁Min, Δ]
    rw [div_le_iff₀ hΔ]
    nlinarith [hsum, hexp]
  have hp₁_R : p₁ ≤ R := by linarith
  let F : ℝ → ℝ := fun x ↦ threePointSawinGap α a₁ a₂ x (1 - p₃ - x) p₃
  have hFL : 0 ≤ F L := by
    rcases le_total 0 p₁Min with hle | hge
    · have hL_eq : L = p₁Min := max_eq_right hle
      have hLP2 : 0 ≤ 1 - p₃ - L := by linarith [hp₁_L, hp₁_R]
      have hexpL : L * a₁ + (1 - p₃ - L) * a₂ + p₃ = c := by
        rw [hL_eq]; dsimp [p₁Min, Δ]; field_simp [hΔ.ne']; ring
      exact threePoint_step_B_exp_eq hα₁ hc_half hF1 hF2 hF3 ha₁ ha₁4 hlt ha₂
        (hL_eq.symm ▸ hle) hLP2 hp₃ (by ring) hexpL
    · have hL_eq : L = 0 := max_eq_left hge
      have hexp0 : 0 * a₁ + (1 - p₃ - 0) * a₂ + p₃ ≤ c := by
        dsimp [p₁Min, Δ] at hge
        rw [div_le_iff₀ hΔ] at hge
        linarith
      dsimp [F]
      rw [hL_eq]
      exact threePoint_family1_p1_zero hc_half hF1 (ha₁.trans hlt.le) ha₂ (by linarith) hp₃
        (by ring) hexp0
  have hFR : 0 ≤ F R := by
    have hexpR : R * a₁ + 0 * a₂ + p₃ ≤ c := by
      have : p₁Min ≤ R := (le_max_right _ _).trans (hp₁_L.trans hp₁_R)
      dsimp [p₁Min, R, Δ] at this ⊢
      rw [div_le_iff₀ hΔ] at this
      nlinarith
    dsimp [F]
    rw [show 1 - p₃ - R = 0 by dsimp [R]; ring]
    exact threePoint_family1_p2_zero hc_half hF1 ha₁ (ha₁4.trans (by norm_num))
      (by dsimp [R]; linarith) hp₃ (by dsimp [R]; ring) hexpR
  set xCr := 1 - 2 * p₃
  have hxCr_0 : 0 ≤ xCr := by dsimp [xCr]; linarith
  have hxCr_R : xCr ≤ R := by dsimp [xCr, R]; linarith
  have hF_cr : L ≤ xCr → 0 ≤ F xCr := by
    intro hLcr
    have hpmin : p₁Min ≤ xCr := (le_max_right _ _).trans hLcr
    have hexp_cr : (1 - 2 * p₃) * a₁ + p₃ * a₂ + p₃ ≤ c := by
      dsimp [p₁Min, xCr, Δ] at hpmin
      rw [div_le_iff₀ hΔ] at hpmin
      nlinarith
    dsimp [F, xCr]
    rw [show 1 - p₃ - (1 - 2 * p₃) = p₃ by ring]
    exact hF3 a₁ a₂ p₃ ha₁ ha₁4 hlt.le ha₂ hp₃ hp₃_half hexp_cr
  set H₁₁ := binEntropy₂ (sawinIndepArg a₁ a₁)
  set H₁₂ := binEntropy₂ (sawinIndepArg a₁ a₂)
  set H₂₂ := binEntropy₂ (sawinIndepArg a₂ a₂)
  set HD₁ := binEntropy₂ (min (2 * a₁) (1 / 2))
  set HD₂ := binEntropy₂ (min (2 * a₂) (1 / 2))
  set HA₁ := binEntropy₂ a₁
  set HA₂ := binEntropy₂ a₂
  set A_A := (1 - α) * (H₁₁ - 2 * H₁₂ + H₂₂)
  have hAA_nonpos : A_A ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hα₁)
      (phiExp_midpoint_nonpos ha₁ hlt.le ha₂)
  rw [show p₂ = 1 - p₃ - p₁ by linarith]
  change 0 ≤ F p₁
  rcases le_total p₁ xCr with hle_cr | hge_cr
  · let B_lo := (1 - α) * (2 * (1 - p₃) * (H₁₂ - H₂₂)) +
        α * (HD₁ - HD₂) - (HA₁ - HA₂)
    let C_lo := (1 - α) * ((1 - p₃) ^ 2 * H₂₂) +
        α * (xCr * HD₂) - (1 - p₃) * HA₂
    have hF_eq : ∀ x, x ≤ xCr → F x = A_A * x ^ 2 + B_lo * x + C_lo := by
      intro x hx
      dsimp [F]
      rw [threePointSawinGap_def]
      dsimp only
      rw [min_eq_left hx, max_eq_right (sub_nonneg.2 hx)]
      dsimp [A_A, B_lo, C_lo, xCr, H₁₁, H₁₂, H₂₂, HD₁, HD₂, HA₁, HA₂]
      ring
    have hmin := concave_quad_ge_min hAA_nonpos hp₁_L hle_cr (B := B_lo) (C := C_lo)
    rw [← hF_eq p₁ hle_cr, ← hF_eq L (hp₁_L.trans hle_cr), ← hF_eq xCr le_rfl] at hmin
    exact (le_min hFL (hF_cr (hp₁_L.trans hle_cr))).trans hmin
  · set L' := max L xCr
    have hp₁_L' : L' ≤ p₁ := max_le hp₁_L hge_cr
    let B_hi := (1 - α) * (2 * (1 - p₃) * (H₁₂ - H₂₂)) - (HA₁ - HA₂)
    let C_hi := (1 - α) * ((1 - p₃) ^ 2 * H₂₂) +
        α * (xCr * HD₁) - (1 - p₃) * HA₂
    have hF_eq : ∀ x, xCr ≤ x → F x = A_A * x ^ 2 + B_hi * x + C_hi := by
      intro x hx
      dsimp [F]
      rw [threePointSawinGap_def]
      dsimp only
      rw [min_eq_right hx, max_eq_left (sub_nonpos.2 hx)]
      dsimp [A_A, B_hi, C_hi, xCr, H₁₁, H₁₂, H₂₂, HD₁, HA₁, HA₂]
      ring
    have hmin := concave_quad_ge_min hAA_nonpos hp₁_L' hp₁_R (B := B_hi) (C := C_hi)
    rw [← hF_eq p₁ hge_cr, ← hF_eq L' (le_max_right _ _), ← hF_eq R hxCr_R] at hmin
    have hFL' : 0 ≤ F L' := by
      rcases le_total L xCr with hL | hx
      · simpa [L', max_eq_right hL] using hF_cr hL
      · simpa [L', max_eq_left hx] using hFL
    exact (le_min hFL' hFR).trans hmin

/-- **Analytic boundary reduction** (`subsec:ver_support3`): nonnegativity of `threePointSawinGap`
at `(α₀, c₀)` across all 3-point distributions on `{a₁, a₂, 1}` with `0 ≤ a₁ ≤ 1 / 4` and
`a₁ ≤ a₂ ≤ 1 / 2` reduces analytically to the three boundary/crease families. -/
theorem threePointSawinGap_nonneg_of_families
    (hF1 : ∀ b a : ℝ, 0 ≤ b → b ≤ 1 / 2 → 0 ≤ a → a ≤ 1 / 2 → a + (1 - a) * b ≤ (c₀ : ℝ) →
      0 ≤ (1 - (alpha₀ : ℝ)) * (1 - a) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        (alpha₀ : ℝ) * (1 - 2 * a) * binEntropy₂ (min (2 * b) (1 / 2)) -
        (1 - a) * binEntropy₂ b)
    (hF2 : ∀ a₁ a₂ p₁ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₁ → p₁ ≤ 1 → p₁ * a₁ + (1 - p₁) * a₂ ≤ (c₀ : ℝ) →
      0 ≤ threePointSawinGap (alpha₀ : ℝ) a₁ a₂ p₁ (1 - p₁) 0)
    (hF3 : ∀ a₁ a₂ p₃ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₃ → p₃ ≤ 1 / 2 → (1 - 2 * p₃) * a₁ + p₃ * a₂ + p₃ ≤ (c₀ : ℝ) →
      0 ≤ threePointSawinGap (alpha₀ : ℝ) a₁ a₂ (1 - 2 * p₃) p₃ p₃)
    {a₁ a₂ p₁ p₂ p₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁4 : a₁ ≤ 1 / 4) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1 / 2)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hsum : p₁ + p₂ + p₃ = 1) (hexp : p₁ * a₁ + p₂ * a₂ + p₃ ≤ (c₀ : ℝ)) :
    0 ≤ threePointSawinGap (alpha₀ : ℝ) a₁ a₂ p₁ p₂ p₃ :=
  threePointSawinGap_nonneg_of_families_gen alpha₀_lt_one.le c₀_lt_half hF1 hF2 hF3
    ha₁ ha₁4 ha₁₂ ha₂ hp₁ hp₂ hp₃ hsum hexp

end AnalyticBoundaryReduction

end Papers.arxiv_2212_12500
