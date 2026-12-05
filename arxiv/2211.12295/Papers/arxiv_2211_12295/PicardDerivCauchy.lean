module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.PicardDerivBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Geometric Cauchy Convergence of Picard Spatial Derivatives (`arXiv:2211.12295v2`, Section 3)

This module proves the inductive difference estimate
`weightedNorm R a T (∂_x U_{n+1} - ∂_x U_n) ≤ (n + 1) * ρ^n * B₁ * ε^p` for `1 < p` with
`ρ = max 2⁻¹ (2 ^ (-(p - 1)))`, establishing uniform geometric Cauchy convergence of the spatial
derivatives of the Picard sequence.

## Main results

* `Papers.arxiv_2211_12295.deriv_picardSeq_bound_and_cauchy`: combined uniform weighted bounds
  and `(n + 1) * (max 2⁻¹ (2 ^ (-(p - 1)))) ^ n` difference decay for `∂_x U_n` (`1 < p`).

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 3
  (`The convergence of the sequence {(U_j)_x}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### 1. Inductive spatial-derivative difference bounds (`p ≥ 2` and `1 < p ≤ 2`) -/

section SpatialDerivCauchy

private lemma jBracket_diff_terms_le {p a b R eps T : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (heps : 0 ≤ eps) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let U1 := picardSeq p a b eps f g (n + 1)
    let U0 := picardSeq p a b eps f g n
    let V1 := fun y s ↦ U1 y s + eps * freeWaveDt f g y s
    let V0 := fun y s ↦ U0 y s + eps * freeWaveDt f g y s
    let Gp : ℝ → ℝ → ℝ := fun y s ↦ p * 2 ^ (p - 1) *
      (|U1 y s| ^ (p - 1) * |U1 y s - U0 y s| + |U0 y s| ^ (p - 1) * |U1 y s - U0 y s| +
        2 * eps ^ (p - 1) * |freeWaveDt f g y s| ^ (p - 1) * |U1 y s - U0 y s|)
    |duhamelDtOp (a + 1) b (fun y s ↦ |V1 y s| ^ p * (y / jBracket y) *
        ((s + jBracket y) / jBracket (s + jBracket y))) x t -
      duhamelDtOp (a + 1) b (fun y s ↦ |V0 y s| ^ p * (y / jBracket y) *
        ((s + jBracket y) / jBracket (s + jBracket y))) x t| ≤ duhamelDtOp a b Gp x t ∧
    |duhamelDtOp a (b + 1) (fun y s ↦ |V1 y s| ^ p * (y / jBracket y) *
        ((s - jBracket y) / jBracket (s - jBracket y))) x t -
      duhamelDtOp a (b + 1) (fun y s ↦ |V0 y s| ^ p * (y / jBracket y) *
        ((s - jBracket y) / jBracket (s - jBracket y))) x t| ≤ duhamelDtOp a b Gp x t ∧
    duhamelDtOp a b Gp x t =
      p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |U1 y s| ^ (p - 1) * |U1 y s - U0 y s|) x t +
      p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |U1 y s - U0 y s|) x t +
      (2 * p * 2 ^ (p - 1) * eps ^ (p - 1)) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |U1 y s - U0 y s|) x t := by
  have hp0 : 0 < p := by linarith
  have hp_sub1 : 0 < p - 1 := by linarith
  let U1 := picardSeq p a b eps f g (n + 1)
  let U0 := picardSeq p a b eps f g n
  let dU := fun y s ↦ U1 y s - U0 y s
  let V1 := fun y s ↦ U1 y s + eps * freeWaveDt f g y s
  let V0 := fun y s ↦ U0 y s + eps * freeWaveDt f g y s
  let Gp : ℝ → ℝ → ℝ := fun y s ↦ p * 2 ^ (p - 1) *
    (|U1 y s| ^ (p - 1) * |dU y s| + |U0 y s| ^ (p - 1) * |dU y s| +
      2 * eps ^ (p - 1) * |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
  have hU1_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
    hp hT.le hf.of_succ hg.continuous hf_supp hg_supp (n + 1)).1
  have hU0_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
    hp hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
  have hdU_cont : ContinuousOn (Function.uncurry dU) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU1_cont.sub hU0_cont
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hV1p_cont : ContinuousOn (Function.uncurry fun y s ↦ |V1 y s| ^ p)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
      (hU1_cont.add (hfw_cont.const_mul eps)) (fun _ _ ↦ Set.mem_univ _)
  have hV0p_cont : ContinuousOn (Function.uncurry fun y s ↦ |V0 y s| ^ p)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
      (hU0_cont.add (hfw_cont.const_mul eps)) (fun _ _ ↦ Set.mem_univ _)
  have hA : ContinuousOn (Function.uncurry fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
      hU1_cont (fun _ _ ↦ Set.mem_univ _)).mul
      (continuous_abs.continuousOn.comp hdU_cont (fun _ _ ↦ Set.mem_univ _))
  have hB : ContinuousOn (Function.uncurry fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
      hU0_cont (fun _ _ ↦ Set.mem_univ _)).mul
      (continuous_abs.continuousOn.comp hdU_cont (fun _ _ ↦ Set.mem_univ _))
  have hC : ContinuousOn (Function.uncurry fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
      hfw_cont (fun _ _ ↦ Set.mem_univ _)).mul
      (continuous_abs.continuousOn.comp hdU_cont (fun _ _ ↦ Set.mem_univ _))
  have hGp_cont : ContinuousOn (Function.uncurry Gp) (Set.univ ×ˢ Set.Icc 0 T) :=
    ((hA.add hB).add (((hfw_cont.abs.rpow_const (p := p - 1) fun _ _ ↦
      Or.inr hp_sub1.le).const_mul (2 * eps ^ (p - 1))).mul hdU_cont.abs)).const_mul
      (p * 2 ^ (p - 1))
  have hsub : Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T := by
    intro q hq
    rw [Set.uIcc_of_le ht.1] at hq
    exact ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans ht.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have hjb : Continuous (fun q : ℝ × ℝ ↦
        (q.1 / jBracket q.1) * ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) :=
      (continuous_fst.div ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)
        (fun _ ↦ jBracket_ne_zero _)).mul
        ((continuous_snd.add
          ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)).div
          ((contDiff_jBracket (n := 0)).continuous.comp
            (continuous_snd.add ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)))
          (fun _ ↦ jBracket_ne_zero _))
    have hf1 : ContinuousOn (Function.uncurry fun y s ↦
        |V1 y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : Function.uncurry (fun y s ↦
          |V1 y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))) =
          fun q : ℝ × ℝ ↦ |V1 q.1 q.2| ^ p *
            ((q.1 / jBracket q.1) * ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) := by
        ext ⟨y, s⟩; simp only [Function.uncurry_apply_pair]; ring
      rw [heq]; exact hV1p_cont.mul hjb.continuousOn
    have hf0 : ContinuousOn (Function.uncurry fun y s ↦
        |V0 y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : Function.uncurry (fun y s ↦
          |V0 y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))) =
          fun q : ℝ × ℝ ↦ |V0 q.1 q.2| ^ p *
            ((q.1 / jBracket q.1) * ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) := by
        ext ⟨y, s⟩; simp only [Function.uncurry_apply_pair]; ring
      rw [heq]; exact hV0p_cont.mul hjb.continuousOn
    refine (abs_duhamelDtOp_sub_le ht hf1 hf0 hGp_cont fun y s _ ↦ ?_).trans
      (duhamelDtOp_a_add_one_le ht hGp_cont fun y s _ ↦ by dsimp only [Gp]; positivity)
    have hfac : |V1 y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)) -
        |V0 y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)) =
        (|V1 y s| ^ p - |V0 y s| ^ p) *
          ((y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))) := by ring
    rw [hfac, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_jBracket_factors_le_one y s).1).trans
      (abs_rpow_shift_sub_le hp heps (U1 y s) (U0 y s) (freeWaveDt f g y s))
  · have hjb : Continuous (fun q : ℝ × ℝ ↦
        (q.1 / jBracket q.1) * ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) :=
      (continuous_fst.div ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)
        (fun _ ↦ jBracket_ne_zero _)).mul
        ((continuous_snd.sub
          ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)).div
          ((contDiff_jBracket (n := 0)).continuous.comp
            (continuous_snd.sub ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)))
          (fun _ ↦ jBracket_ne_zero _))
    have hf1 : ContinuousOn (Function.uncurry fun y s ↦
        |V1 y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : Function.uncurry (fun y s ↦
          |V1 y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))) =
          fun q : ℝ × ℝ ↦ |V1 q.1 q.2| ^ p *
            ((q.1 / jBracket q.1) * ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) := by
        ext ⟨y, s⟩; simp only [Function.uncurry_apply_pair]; ring
      rw [heq]; exact hV1p_cont.mul hjb.continuousOn
    have hf0 : ContinuousOn (Function.uncurry fun y s ↦
        |V0 y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : Function.uncurry (fun y s ↦
          |V0 y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))) =
          fun q : ℝ × ℝ ↦ |V0 q.1 q.2| ^ p *
            ((q.1 / jBracket q.1) * ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) := by
        ext ⟨y, s⟩; simp only [Function.uncurry_apply_pair]; ring
      rw [heq]; exact hV0p_cont.mul hjb.continuousOn
    refine (abs_duhamelDtOp_sub_le ht hf1 hf0 hGp_cont fun y s _ ↦ ?_).trans
      (duhamelDtOp_b_add_one_le ht hGp_cont fun y s _ ↦ by dsimp only [Gp]; positivity)
    have hfac : |V1 y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)) -
        |V0 y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)) =
        (|V1 y s| ^ p - |V0 y s| ^ p) *
          ((y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))) := by ring
    rw [hfac, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_jBracket_factors_le_one y s).2).trans
      (abs_rpow_shift_sub_le hp heps (U1 y s) (U0 y s) (freeWaveDt f g y s))
  · have hGp_eq : Gp = (p * 2 ^ (p - 1)) • (fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|) +
        (p * 2 ^ (p - 1)) • (fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|) +
        (2 * p * 2 ^ (p - 1) * eps ^ (p - 1)) •
          (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dU y s|) := by
      ext y s; simp only [Gp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have mkS (c : ℝ) {F : ℝ → ℝ → ℝ}
        (hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T)) :
        ContinuousOn (Function.uncurry (c • F)) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) :=
      (hF.const_smul c).mono hsub
    have hc1 := mkS (p * 2 ^ (p - 1)) hA
    have hc2 := mkS (p * 2 ^ (p - 1)) hB
    have hc3 := mkS (2 * p * 2 ^ (p - 1) * eps ^ (p - 1)) hC
    have hc12 : ContinuousOn (Function.uncurry
        ((p * 2 ^ (p - 1)) • (fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|) +
          (p * 2 ^ (p - 1)) • (fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|)))
        (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) := hc1.add hc2
    change duhamelDtOp a b Gp x t = _
    rw [hGp_eq, duhamelDtOp_add hc12 hc3, duhamelDtOp_add hc1 hc2,
      duhamelDtOp_smul, duhamelDtOp_smul, duhamelDtOp_smul]

private lemma weightedNorm_le_sum7 {R a T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    {F Z1 Z2 Z3 Z4 Z5 Z6 Z7 : ℝ → ℝ → ℝ} {e1 e2 e3 e4 e5 e6 e7 : ℝ}
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3) (he4 : 0 ≤ e4)
    (he5 : 0 ≤ e5) (he6 : 0 ≤ e6) (he7 : 0 ≤ e7)
    (hc1 : ContinuousOn (Function.uncurry Z1) (Set.univ ×ˢ Set.Icc 0 T))
    (hs1 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z1 y s = 0)
    (hc2 : ContinuousOn (Function.uncurry Z2) (Set.univ ×ˢ Set.Icc 0 T))
    (hs2 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z2 y s = 0)
    (hc3 : ContinuousOn (Function.uncurry Z3) (Set.univ ×ˢ Set.Icc 0 T))
    (hs3 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z3 y s = 0)
    (hc4 : ContinuousOn (Function.uncurry Z4) (Set.univ ×ˢ Set.Icc 0 T))
    (hs4 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z4 y s = 0)
    (hc5 : ContinuousOn (Function.uncurry Z5) (Set.univ ×ˢ Set.Icc 0 T))
    (hs5 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z5 y s = 0)
    (hc6 : ContinuousOn (Function.uncurry Z6) (Set.univ ×ˢ Set.Icc 0 T))
    (hs6 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z6 y s = 0)
    (hc7 : ContinuousOn (Function.uncurry Z7) (Set.univ ×ˢ Set.Icc 0 T))
    (hs7 : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z7 y s = 0)
    (hmaj : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |F x t| ≤ e1 * Z1 x t + e2 * Z2 x t + e3 * Z3 x t + e4 * Z4 x t +
        e5 * Z5 x t + e6 * Z6 x t + e7 * Z7 x t) :
    weightedNorm R a T F ≤
      e1 * weightedNorm R a T Z1 + e2 * weightedNorm R a T Z2 +
        e3 * weightedNorm R a T Z3 + e4 * weightedNorm R a T Z4 +
        e5 * weightedNorm R a T Z5 + e6 * weightedNorm R a T Z6 +
        e7 * weightedNorm R a T Z7 := by
  have hb1 := bddAbove_weightedNorm_set (a := a) hR hT hc1 hs1
  have hb2 := bddAbove_weightedNorm_set (a := a) hR hT hc2 hs2
  have hb3 := bddAbove_weightedNorm_set (a := a) hR hT hc3 hs3
  have hb4 := bddAbove_weightedNorm_set (a := a) hR hT hc4 hs4
  have hb5 := bddAbove_weightedNorm_set (a := a) hR hT hc5 hs5
  have hb6 := bddAbove_weightedNorm_set (a := a) hR hT hc6 hs6
  have hb7 := bddAbove_weightedNorm_set (a := a) hR hT hc7 hs7
  refine weightedNorm_le (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg he1 (weightedNorm_nonneg R a T Z1)) (mul_nonneg he2 (weightedNorm_nonneg R a T Z2)))
    (mul_nonneg he3 (weightedNorm_nonneg R a T Z3)))
      (mul_nonneg he4 (weightedNorm_nonneg R a T Z4)))
    (mul_nonneg he5 (weightedNorm_nonneg R a T Z5)))
      (mul_nonneg he6 (weightedNorm_nonneg R a T Z6)))
    (mul_nonneg he7 (weightedNorm_nonneg R a T Z7))) fun x t ht ↦ ?_
  have hw := charNormWeight_pos hR a x ht.1
  rw [abs_mul, abs_of_pos hw]
  calc
    charNormWeight R a x t * |F x t|
      ≤ charNormWeight R a x t *
          (e1 * Z1 x t + e2 * Z2 x t + e3 * Z3 x t + e4 * Z4 x t +
            e5 * Z5 x t + e6 * Z6 x t + e7 * Z7 x t) :=
        mul_le_mul_of_nonneg_left (hmaj x t ht) hw.le
    _ = e1 * (charNormWeight R a x t * Z1 x t) + e2 * (charNormWeight R a x t * Z2 x t) +
          e3 * (charNormWeight R a x t * Z3 x t) + e4 * (charNormWeight R a x t * Z4 x t) +
          e5 * (charNormWeight R a x t * Z5 x t) + e6 * (charNormWeight R a x t * Z6 x t) +
          e7 * (charNormWeight R a x t * Z7 x t) := by ring
    _ ≤ e1 * |charNormWeight R a x t * Z1 x t| + e2 * |charNormWeight R a x t * Z2 x t| +
          e3 * |charNormWeight R a x t * Z3 x t| + e4 * |charNormWeight R a x t * Z4 x t| +
          e5 * |charNormWeight R a x t * Z5 x t| + e6 * |charNormWeight R a x t * Z6 x t| +
          e7 * |charNormWeight R a x t * Z7 x t| :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (le_abs_self _) he1)
          (mul_le_mul_of_nonneg_left (le_abs_self _) he2))
          (mul_le_mul_of_nonneg_left (le_abs_self _) he3))
          (mul_le_mul_of_nonneg_left (le_abs_self _) he4))
          (mul_le_mul_of_nonneg_left (le_abs_self _) he5))
          (mul_le_mul_of_nonneg_left (le_abs_self _) he6))
          (mul_le_mul_of_nonneg_left (le_abs_self _) he7)
    _ ≤ e1 * weightedNorm R a T Z1 + e2 * weightedNorm R a T Z2 +
          e3 * weightedNorm R a T Z3 + e4 * weightedNorm R a T Z4 +
          e5 * weightedNorm R a T Z5 + e6 * weightedNorm R a T Z6 +
          e7 * weightedNorm R a T Z7 :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb1 x ht) he1)
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb2 x ht) he2))
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb3 x ht) he3))
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb4 x ht) he4))
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb5 x ht) he5))
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb6 x ht) he6))
          (mul_le_mul_of_nonneg_left (abs_mul_charNormWeight_le_weightedNorm hb7 x ht) he7)

private lemma deriv_picardSeq_diff_pointwise_bound {p a b R eps T : ℝ} {f g : ℝ → ℝ}
    (hp : 2 ≤ p) (heps : 0 ≤ eps) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |deriv (fun z ↦ picardSeq p a b eps f g (n + 2) z t) x -
      deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x| ≤
      (p * (p - 1) + (|1 + a| + |1 + b|) * p) * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      (p * (p - 1) + (|1 + a| + |1 + b|) * p) * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      2 * p * (p - 1) * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦
          |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z s) y| ^ (p - 1) *
            |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      (2 * p * (p - 1) + 2 * (|1 + a| + |1 + b|) * p) * 2 ^ (p - 1) * eps ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      2 * p * (p - 1) * 2 ^ (p - 1) * eps ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z s) y -
            deriv (fun z ↦ picardSeq p a b eps f g n z s) y|) x t +
      p * 2 ^ (p - 1) * eps ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z s) y -
            deriv (fun z ↦ picardSeq p a b eps f g n z s) y|) x t := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := (by linarith); have hp_sub1 : 0 < p - 1 := (by linarith)
  let K_ab : ℝ := |1 + a| + |1 + b|
  let Uxn : ℕ → ℝ → ℝ → ℝ := fun m y s ↦ deriv (fun z ↦ picardSeq p a b eps f g m z s) y
  let U1 : ℝ → ℝ → ℝ := picardSeq p a b eps f g (n + 1)
  let U0 : ℝ → ℝ → ℝ := picardSeq p a b eps f g n
  let dU : ℝ → ℝ → ℝ := fun y s ↦ U1 y s - U0 y s
  let dUx : ℝ → ℝ → ℝ := fun y s ↦ Uxn (n + 1) y s - Uxn n y s
  have hU1_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
    hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp (n + 1)).1
  have hU0_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
    hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
  have hdreg := deriv_picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  have hdU_cont : ContinuousOn (Function.uncurry dU) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU1_cont.sub hU0_cont
  have hdUx_cont : ContinuousOn (Function.uncurry dUx) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg (n + 1)).1.sub (hdreg n).1
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hfwdx_cont := continuousOn_freeWaveDtx_strip (T := T) hf hg
  let Z1 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|)
  let Z2 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|)
  let Z3 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |Uxn (n + 1) y s| ^ (p - 1) * |dU y s|)
  let Z4 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
  let Z5 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| ^ (p - 1) * |dU y s|)
  let Z6 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |dUx y s|)
  let Z7 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dUx y s|)
  rw [deriv_picardSeq_succ hp1 hT hf hg hf_supp hg_supp (n + 1) x ht,
    deriv_picardSeq_succ hp1 hT hf hg hf_supp hg_supp n x ht]
  let V1 : ℝ → ℝ → ℝ := fun y s ↦ U1 y s + eps * freeWaveDt f g y s
  let V0 : ℝ → ℝ → ℝ := fun y s ↦ U0 y s + eps * freeWaveDt f g y s
  let Vx1 : ℝ → ℝ → ℝ := fun y s ↦ Uxn (n + 1) y s + eps * freeWaveDtx f g y s
  let Vx0 : ℝ → ℝ → ℝ := fun y s ↦ Uxn n y s + eps * freeWaveDtx f g y s
  have hV1_cont : ContinuousOn (Function.uncurry V1) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU1_cont.add (hfw_cont.const_mul eps)
  have hV0_cont : ContinuousOn (Function.uncurry V0) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU0_cont.add (hfw_cont.const_mul eps)
  have hVx1_cont : ContinuousOn (Function.uncurry Vx1) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg (n + 1)).1.add (hfwdx_cont.const_mul eps)
  have hVx0_cont : ContinuousOn (Function.uncurry Vx0) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg n).1.add (hfwdx_cont.const_mul eps)
  let Gp : ℝ → ℝ → ℝ := fun y s ↦
    p * 2 ^ (p - 1) *
      (|U1 y s| ^ (p - 1) * |dU y s| + |U0 y s| ^ (p - 1) * |dU y s| +
        2 * eps ^ (p - 1) * |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
  obtain ⟨h_term2, h_term3, hGp_val⟩ :=
    jBracket_diff_terms_le (a := a) (b := b) hp1 heps hT hf hg hf_supp hg_supp n x ht
  let F1 := fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|
  let F2 := fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|
  let F3 := fun y s ↦ |Uxn (n + 1) y s| ^ (p - 1) * |dU y s|
  let F4 := fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dU y s|
  let F5 := fun y s ↦ |freeWaveDtx f g y s| ^ (p - 1) * |dU y s|
  let F6 := fun y s ↦ |U0 y s| ^ (p - 1) * |dUx y s|
  let F7 := fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dUx y s|
  have mkFc {A B : ℝ → ℝ → ℝ} (hA : ContinuousOn (Function.uncurry A) (Set.univ ×ˢ Set.Icc 0 T))
      (hB : ContinuousOn (Function.uncurry B) (Set.univ ×ˢ Set.Icc 0 T)) :
      ContinuousOn (Function.uncurry fun y s ↦ |A y s| ^ (p - 1) * |B y s|)
        (Set.univ ×ˢ Set.Icc 0 T) :=
    (hA.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le).mul hB.abs
  have hF1 := mkFc hU1_cont hdU_cont; have hF2 := mkFc hU0_cont hdU_cont
  have hF3 := mkFc (hdreg (n + 1)).1 hdU_cont; have hF4 := mkFc hfw_cont hdU_cont
  have hF5 := mkFc hfwdx_cont hdU_cont; have hF6 := mkFc hU0_cont hdUx_cont
  have hF7 := mkFc hfw_cont hdUx_cont
  let c1 := (p - 1) * 2 ^ (p - 1); let c3 := 2 * (p - 1) * 2 ^ (p - 1)
  let c4 := 2 * (p - 1) * 2 ^ (p - 1) * eps ^ (p - 1)
  let c6 := (2 : ℝ) ^ (p - 1); let c7 := (2 : ℝ) ^ (p - 1) * eps ^ (p - 1)
  let G1 : ℝ → ℝ → ℝ :=
    c1 • F1 + c1 • F2 + c3 • F3 + c4 • F4 + c4 • F5 + c6 • F6 + c7 • F7
  have hG1_cont : ContinuousOn (Function.uncurry G1) (Set.univ ×ˢ Set.Icc 0 T) :=
    ((((((hF1.const_smul c1).add (hF2.const_smul c1)).add (hF3.const_smul c3)).add
      (hF4.const_smul c4)).add (hF5.const_smul c4)).add (hF6.const_smul c6)).add
      (hF7.const_smul c7)
  have hsub : Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T := by
    intro q hq; rw [Set.uIcc_of_le ht.1] at hq
    exact ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans ht.2⟩⟩
  have hG1_val : duhamelDtOp a b G1 x t =
      c1 * Z1 x t + c1 * Z2 x t + c3 * Z3 x t + c4 * Z4 x t +
        c4 * Z5 x t + c6 * Z6 x t + c7 * Z7 x t := by
    have mkS (c : ℝ) {F : ℝ → ℝ → ℝ}
        (hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T)) :
        ContinuousOn (Function.uncurry (c • F)) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) :=
      (hF.const_smul c).mono hsub
    have hadd {u v : ℝ → ℝ → ℝ}
        (hu : ContinuousOn (Function.uncurry u) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t))
        (hv : ContinuousOn (Function.uncurry v) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t)) :
        ContinuousOn (Function.uncurry (u + v)) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) :=
      hu.add hv
    have k1 := mkS c1 hF1; have k2 := mkS c1 hF2; have k3 := mkS c3 hF3
    have k4 := mkS c4 hF4; have k5 := mkS c4 hF5; have k6 := mkS c6 hF6
    have k7 := mkS c7 hF7
    simp only [G1]
    rw [duhamelDtOp_add (hadd (hadd (hadd (hadd (hadd k1 k2) k3) k4) k5) k6) k7,
      duhamelDtOp_add (hadd (hadd (hadd (hadd k1 k2) k3) k4) k5) k6,
      duhamelDtOp_add (hadd (hadd (hadd k1 k2) k3) k4) k5,
      duhamelDtOp_add (hadd (hadd k1 k2) k3) k4, duhamelDtOp_add (hadd k1 k2) k3,
      duhamelDtOp_add k1 k2, duhamelDtOp_smul, duhamelDtOp_smul, duhamelDtOp_smul,
      duhamelDtOp_smul, duhamelDtOp_smul, duhamelDtOp_smul, duhamelDtOp_smul]
  have h_term1 :
      |duhamelDtOp a b (fun y s ↦ |V1 y s| ^ (p - 2) * V1 y s * Vx1 y s) x t -
        duhamelDtOp a b (fun y s ↦ |V0 y s| ^ (p - 2) * V0 y s * Vx0 y s) x t| ≤
        duhamelDtOp a b G1 x t := by
    have hf1 : ContinuousOn (Function.uncurry fun y s ↦ |V1 y s| ^ (p - 2) * V1 y s * Vx1 y s)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2))).continuousOn.comp
        hV1_cont (fun _ _ ↦ Set.mem_univ _)).mul hV1_cont).mul hVx1_cont
    have hf0 : ContinuousOn (Function.uncurry fun y s ↦ |V0 y s| ^ (p - 2) * V0 y s * Vx0 y s)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2))).continuousOn.comp
        hV0_cont (fun _ _ ↦ Set.mem_univ _)).mul hV0_cont).mul hVx0_cont
    refine abs_duhamelDtOp_sub_le ht hf1 hf0 hG1_cont fun y s _ ↦ ?_
    simp only [G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, F1, F2, F3, F4, F5, F6, F7,
      c1, c3, c4, c6, c7]
    exact (abs_signed_rpow_prod_shift_sub_le hp heps (U1 y s) (U0 y s)
      (Uxn (n + 1) y s) (Uxn n y s) (freeWaveDt f g y s) (freeWaveDtx f g y s)).trans_eq
      (by ring)
  have hrearr3 (A1 A0 B1' B0' C1' C0' : ℝ) :
      (p * A1 - (1 + a) * B1' + (1 + b) * C1') - (p * A0 - (1 + a) * B0' + (1 + b) * C0') =
        p * (A1 - A0) - (1 + a) * (B1' - B0') + (1 + b) * (C1' - C0') := by ring
  rw [hrearr3]
  calc
    |p * (duhamelDtOp a b _ x t - duhamelDtOp a b _ x t) -
        (1 + a) * (duhamelDtOp (a + 1) b _ x t - duhamelDtOp (a + 1) b _ x t) +
        (1 + b) * (duhamelDtOp a (b + 1) _ x t - duhamelDtOp a (b + 1) _ x t)|
      ≤ |p * (duhamelDtOp a b _ x t - duhamelDtOp a b _ x t)| +
          |(1 + a) * (duhamelDtOp (a + 1) b _ x t - duhamelDtOp (a + 1) b _ x t)| +
          |(1 + b) * (duhamelDtOp a (b + 1) _ x t - duhamelDtOp a (b + 1) _ x t)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = p * |duhamelDtOp a b _ x t - duhamelDtOp a b _ x t| +
          |1 + a| * |duhamelDtOp (a + 1) b _ x t - duhamelDtOp (a + 1) b _ x t| +
          |1 + b| * |duhamelDtOp a (b + 1) _ x t - duhamelDtOp a (b + 1) _ x t| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0]
    _ ≤ p * duhamelDtOp a b G1 x t + K_ab * duhamelDtOp a b Gp x t :=
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h_term1 hp0.le)
            (mul_le_mul_of_nonneg_left h_term2 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h_term3 (abs_nonneg _))).trans_eq (by dsimp only [K_ab]; ring)
    _ = (p * (p - 1) + K_ab * p) * 2 ^ (p - 1) * Z1 x t +
          (p * (p - 1) + K_ab * p) * 2 ^ (p - 1) * Z2 x t +
          2 * p * (p - 1) * 2 ^ (p - 1) * Z3 x t +
          (2 * p * (p - 1) + 2 * K_ab * p) * 2 ^ (p - 1) * eps ^ (p - 1) * Z4 x t +
          2 * p * (p - 1) * 2 ^ (p - 1) * eps ^ (p - 1) * Z5 x t +
          p * 2 ^ (p - 1) * Z6 x t +
          p * 2 ^ (p - 1) * eps ^ (p - 1) * Z7 x t := by
        rw [hG1_val, hGp_val]; ring

private lemma deriv_picardSeq_bound_and_cauchy_ge_two {p a b R Mf₁ Mf₂ Mg₀ Mg₁ : ℝ}
    (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hMf₁ : 0 ≤ Mf₁) (hMf₂ : 0 ≤ Mf₂) (hMg₀ : 0 ≤ Mg₀) (hMg₁ : 0 ≤ Mg₁) :
    ∃ M_sm B₀ B₁ : ℝ, 0 < M_sm ∧ 0 < B₀ ∧ 0 < B₁ ∧
      ∀ {eps T : ℝ}, 0 ≤ eps → 0 < T →
        M_sm * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 →
        M_sm * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 2 f → ContDiff ℝ 1 g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf₁) → (∀ z : ℝ, |deriv (deriv f) z| ≤ Mf₂) →
          (∀ z : ℝ, |g z| ≤ Mg₀) → (∀ z : ℝ, |deriv g z| ≤ Mg₁) →
          (∀ n : ℕ, weightedNorm R a T (picardSeq p a b eps f g n) ≤ B₀ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x) ≤ B₁ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              ((fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x) -
                (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x)) ≤
              ((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
  have hp1 : 1 < p := (by linarith); have hp0 : 0 < p := (by linarith)
  have hp_sub1 : 0 < p - 1 := by linarith
  obtain ⟨M_sm_b, B₀, B₁, hM_sm_b, hB₀, hB₁, hbnd⟩ :=
    deriv_picardSeq_weighted_bound (p := p) (a := a) (b := b) hp1 hR hMf₁ hMf₂ hMg₀ hMg₁
  obtain ⟨C₁, hC₁, _⟩ := weightedNorm_duhamelDtOp_rpow_le (a := a) (b := b) hp1 hR
  obtain ⟨C₂, hC₂, hlem2⟩ := weightedNorm_duhamelDtOp_mixed_le (a := a) (b := b) hp1 hR
  obtain ⟨C₃, hC₃, hmul⟩ := weightedNorm_duhamelDtOp_rpow_mul_le (a := a) (b := b) hp1 hR
  let C : ℝ := max (max C₁ C₂) C₃
  have hC : 0 < C := lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  let M_init : ℝ := Mf₁ + Mf₂ + Mg₀ + Mg₁ + 1
  have hM_init : 0 < M_init := by positivity
  let K_ab : ℝ := |1 + a| + |1 + b|
  have hK_ab : 0 ≤ K_ab := by positivity
  let K_lip : ℝ := p * 2 ^ (p - 1)
  have hK_lip : 0 < K_lip := by positivity
  let C_diff : ℝ :=
    p * (p - 1) * 2 ^ (p - 1) * C * (2 * B₀ ^ (p - 1) + 2 * B₁ ^ (p - 1)) * B₀ +
      K_ab * K_lip * C * (2 * B₀ ^ (p - 1)) * B₀ +
      (4 * p * (p - 1) * 2 ^ (p - 1) + 2 * K_ab * K_lip) * C * M_init ^ (p - 1) * B₀
  have hC_diff : 0 < C_diff := by positivity
  let M_sm2 : ℝ := 4 * p * 2 ^ (p - 1) * C * B₀ ^ (p - 1)
  let M_sm3 : ℝ := 4 * p * 2 ^ (p - 1) * C * M_init ^ (p - 1)
  let M_sm4 : ℝ := 4 * C_diff / B₁
  let M_sm : ℝ := max M_sm_b (max (max M_sm2 M_sm3) M_sm4)
  have hM_sm : 0 < M_sm := lt_of_lt_of_le hM_sm_b (le_max_left _ _)
  refine ⟨M_sm, B₀, B₁, hM_sm, hB₀, hB₁, fun {eps T} heps hT hsm_E hsm_D {f g}
    hf hg hf_supp hg_supp hMf₁_le hMf₂_le hMg₀_le hMg₁_le ↦ ?_⟩
  have hsmb_E : M_sm_b * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps _))
      (lifespanWeightE_pos hp1 hR hT.le).le).trans hsm_E
  have hsmb_D : M_sm_b * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps _))
      (lifespanWeightD_pos hR hT.le).le).trans hsm_D
  obtain ⟨hU_bnd, hU_diff, hUx_bnd⟩ := hbnd heps hT hsmb_E hsmb_D hf hg hf_supp hg_supp
    hMf₁_le hMf₂_le hMg₀_le hMg₁_le
  have hreg := picardSeq_contDiffOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  have hdreg := deriv_picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  let Uxn : ℕ → ℝ → ℝ → ℝ := fun n x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hfwdx_cont := continuousOn_freeWaveDtx_strip (T := T) hf hg
  have hfw_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |freeWaveDt f g y s| ≤ M_init := fun y s _ ↦
    (abs_freeWaveDt_le_of_bounds hMf₁_le hMg₀_le y s).trans (by dsimp [M_init]; linarith)
  have hfwdx_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |freeWaveDtx f g y s| ≤ M_init := fun y s _ ↦
    (abs_freeWaveDtx_le_of_bounds hMf₂_le hMg₁_le y s).trans (by dsimp [M_init]; linarith)
  have hE_pos : 0 < lifespanWeightE p a b R T := lifespanWeightE_pos hp1 hR hT.le
  have hD_pos : 0 < lifespanWeightD a R T := lifespanWeightD_pos hR hT.le
  have hC_ge2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge3 : C₃ ≤ C := le_max_right _ _
  have hepsp_nn : 0 ≤ eps ^ p := Real.rpow_nonneg heps p
  have hepsp1_nn : 0 ≤ eps ^ (p - 1) := Real.rpow_nonneg heps _
  have hUx_diff : ∀ n : ℕ,
      weightedNorm R a T (Uxn (n + 1) - Uxn n) ≤
        ((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p) := by
    intro n
    induction n with
    | zero =>
      have hsub0 : Uxn 1 - Uxn 0 = Uxn 1 := by
        ext x t
        simp [Uxn, picardSeq_zero]
      rw [hsub0]
      simpa using hUx_bnd 1
    | succ n ih =>
      let U1 : ℝ → ℝ → ℝ := picardSeq p a b eps f g (n + 1)
      let U0 : ℝ → ℝ → ℝ := picardSeq p a b eps f g n
      let dU : ℝ → ℝ → ℝ := fun y s ↦ U1 y s - U0 y s
      let dUx : ℝ → ℝ → ℝ := fun y s ↦ Uxn (n + 1) y s - Uxn n y s
      have hU1_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
        hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp (n + 1)).1
      have hU0_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
        hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
      have hdU_cont : ContinuousOn (Function.uncurry dU) (Set.univ ×ˢ Set.Icc 0 T) :=
        hU1_cont.sub hU0_cont
      have hdUx_cont : ContinuousOn (Function.uncurry dUx) (Set.univ ×ˢ Set.Icc 0 T) :=
        (hdreg (n + 1)).1.sub (hdreg n).1
      have hdU_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → dU y s = 0 := fun y s hs hy ↦ by
        simp only [dU, U1, U0, (hreg (n + 1)).2 y s hs hy, (hreg n).2 y s hs hy, sub_self]
      have hdUx_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → dUx y s = 0 := fun y s hs hy ↦ by
        dsimp only [dUx, Uxn]
        rw [(hdreg (n + 1)).2 y s hs hy, (hdreg n).2 y s hs hy, sub_self]
      let Z1 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|)
      let Z2 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|)
      let Z3 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |Uxn (n + 1) y s| ^ (p - 1) * |dU y s|)
      let Z4 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
      let Z5 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| ^ (p - 1) * |dU y s|)
      let Z6 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |dUx y s|)
      let Z7 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dUx y s|)
      have mkZp (A B : ℝ → ℝ → ℝ) (hA : ContinuousOn (Function.uncurry A) (Set.univ ×ˢ Set.Icc 0 T))
          (hB : ContinuousOn (Function.uncurry B) (Set.univ ×ˢ Set.Icc 0 T)) :
          ContinuousOn (Function.uncurry (duhamelDtOp a b fun y s ↦ |A y s| ^ (p - 1) * |B y s|))
            (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          ((hA.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le).mul hB.abs)
      have mkZs (A B : ℝ → ℝ → ℝ) (hBs : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → B y s = 0) :
          ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| →
            duhamelDtOp a b (fun y s ↦ |A y s| ^ (p - 1) * |B y s|) y s = 0 :=
        fun _ _ hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [hBs z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, mul_zero]
      have hZ1_cont := mkZp U1 dU hU1_cont hdU_cont; have hZ1_supp := mkZs U1 dU hdU_supp
      have hZ2_cont := mkZp U0 dU hU0_cont hdU_cont; have hZ2_supp := mkZs U0 dU hdU_supp
      have hZ3_cont := mkZp (Uxn (n + 1)) dU (hdreg (n + 1)).1 hdU_cont
      have hZ3_supp := mkZs (Uxn (n + 1)) dU hdU_supp
      have hZ4_cont := mkZp (freeWaveDt f g) dU hfw_cont hdU_cont
      have hZ4_supp := mkZs (freeWaveDt f g) dU hdU_supp
      have hZ5_cont := mkZp (freeWaveDtx f g) dU hfwdx_cont hdU_cont
      have hZ5_supp := mkZs (freeWaveDtx f g) dU hdU_supp
      have hZ6_cont := mkZp U0 dUx hU0_cont hdUx_cont; have hZ6_supp := mkZs U0 dUx hdUx_supp
      have hZ7_cont := mkZp (freeWaveDt f g) dUx hfw_cont hdUx_cont
      have hZ7_supp := mkZs (freeWaveDt f g) dUx hdUx_supp
      have hdU_eq : dU = picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n := rfl
      have hdUx_eq : dUx = Uxn (n + 1) - Uxn n := rfl
      have hZ1_le : weightedNorm R a T Z1 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
            ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) := by
        have h1 := hmul hT.le hU1_cont (hreg (n + 1)).2 hdU_cont hdU_supp
        have h2 : weightedNorm R a T U1 ^ (p - 1) ≤ (B₀ * eps ^ p) ^ (p - 1) :=
          Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd (n + 1)) hp_sub1.le
        have h3 : weightedNorm R a T dU ≤ (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := by
          rw [hdU_eq]; exact hU_diff n
        exact h1.trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le) h2
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          h3 (weightedNorm_nonneg R a T _) (by positivity))
      have hZ2_le : weightedNorm R a T Z2 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
            ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) := by
        have h1 := hmul hT.le hU0_cont (hreg n).2 hdU_cont hdU_supp
        have h2 : weightedNorm R a T U0 ^ (p - 1) ≤ (B₀ * eps ^ p) ^ (p - 1) :=
          Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd n) hp_sub1.le
        have h3 : weightedNorm R a T dU ≤ (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := by
          rw [hdU_eq]; exact hU_diff n
        exact h1.trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le) h2
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          h3 (weightedNorm_nonneg R a T _) (by positivity))
      have hZ3_le : weightedNorm R a T Z3 ≤
          C * lifespanWeightE p a b R T * (B₁ * eps ^ p) ^ (p - 1) *
            ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) := by
        have h1 := hmul hT.le (hdreg (n + 1)).1 (hdreg (n + 1)).2 hdU_cont hdU_supp
        have h2 : weightedNorm R a T (Uxn (n + 1)) ^ (p - 1) ≤ (B₁ * eps ^ p) ^ (p - 1) :=
          Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hUx_bnd (n + 1)) hp_sub1.le
        have h3 : weightedNorm R a T dU ≤ (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := by
          rw [hdU_eq]; exact hU_diff n
        exact h1.trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le) h2
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          h3 (weightedNorm_nonneg R a T _) (by positivity))
      have hZ4_le : weightedNorm R a T Z4 ≤
          C * M_init ^ (p - 1) * lifespanWeightD a R T * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) := by
        have h1 := hlem2 hT.le hM_init.le hfw_cont
          (fun y s hs hnot ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfw_le hdU_cont hdU_supp 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        have h3 : weightedNorm R a T dU ≤ (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := by
          rw [hdU_eq]; exact hU_diff n
        calc
          weightedNorm R a T Z4
            ≤ C₂ * M_init ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T dU) := h1
          _ = (C₂ * M_init ^ (p - 1) * lifespanWeightD a R T) * weightedNorm R a T dU := by ring
          _ ≤ (C * M_init ^ (p - 1) * lifespanWeightD a R T) *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hM_init.le _)) hD_pos.le)
                h3 (weightedNorm_nonneg R a T _) (by positivity)
      have hZ5_le : weightedNorm R a T Z5 ≤
          C * M_init ^ (p - 1) * lifespanWeightD a R T * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) := by
        have h1 := hlem2 hT.le hM_init.le hfwdx_cont
          (fun y s hs hnot ↦ freeWaveDtx_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfwdx_le hdU_cont hdU_supp 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        have h3 : weightedNorm R a T dU ≤ (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := by
          rw [hdU_eq]; exact hU_diff n
        calc
          weightedNorm R a T Z5
            ≤ C₂ * M_init ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T dU) := h1
          _ = (C₂ * M_init ^ (p - 1) * lifespanWeightD a R T) * weightedNorm R a T dU := by ring
          _ ≤ (C * M_init ^ (p - 1) * lifespanWeightD a R T) *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hM_init.le _)) hD_pos.le)
                h3 (weightedNorm_nonneg R a T _) (by positivity)
      have hZ6_le : weightedNorm R a T Z6 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
            (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
        have h1 := hmul hT.le hU0_cont (hreg n).2 hdUx_cont hdUx_supp
        have h2 : weightedNorm R a T U0 ^ (p - 1) ≤ (B₀ * eps ^ p) ^ (p - 1) :=
          Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd n) hp_sub1.le
        have h3 : weightedNorm R a T dUx ≤ ((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p) := by
          rw [hdUx_eq]; exact ih
        exact h1.trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le) h2
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          h3 (weightedNorm_nonneg R a T _) (by positivity))
      have hZ7_le : weightedNorm R a T Z7 ≤
          C * M_init ^ (p - 1) * lifespanWeightD a R T *
            (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
        have h1 := hlem2 hT.le hM_init.le hfw_cont
          (fun y s hs hnot ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfw_le hdUx_cont hdUx_supp 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        have h3 : weightedNorm R a T dUx ≤ ((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p) := by
          rw [hdUx_eq]; exact ih
        calc
          weightedNorm R a T Z7
            ≤ C₂ * M_init ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T dUx) := h1
          _ = (C₂ * M_init ^ (p - 1) * lifespanWeightD a R T) * weightedNorm R a T dUx := by ring
          _ ≤ (C * M_init ^ (p - 1) * lifespanWeightD a R T) *
                (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hM_init.le _)) hD_pos.le)
                h3 (weightedNorm_nonneg R a T _) (by positivity)
      let e1 : ℝ := (p * (p - 1) + K_ab * p) * 2 ^ (p - 1)
      let e2 : ℝ := (p * (p - 1) + K_ab * p) * 2 ^ (p - 1)
      let e3 : ℝ := 2 * p * (p - 1) * 2 ^ (p - 1)
      let e4 : ℝ := (2 * p * (p - 1) + 2 * K_ab * p) * 2 ^ (p - 1) * eps ^ (p - 1)
      let e5 : ℝ := 2 * p * (p - 1) * 2 ^ (p - 1) * eps ^ (p - 1)
      let e6 : ℝ := p * 2 ^ (p - 1)
      let e7 : ℝ := p * 2 ^ (p - 1) * eps ^ (p - 1)
      have he1_nn : 0 ≤ e1 := (by positivity); have he2_nn : 0 ≤ e2 := (by positivity)
      have he3_nn : 0 ≤ e3 := (by positivity); have he6_nn : 0 ≤ e6 := (by positivity)
      have he4_nn : 0 ≤ e4 := mul_nonneg (by positivity) hepsp1_nn
      have he5_nn : 0 ≤ e5 := mul_nonneg (by positivity) hepsp1_nn
      have he7_nn : 0 ≤ e7 := mul_nonneg (by positivity) hepsp1_nn
      have hnorm_sum :
          weightedNorm R a T (Uxn (n + 2) - Uxn (n + 1)) ≤
            e1 * weightedNorm R a T Z1 + e2 * weightedNorm R a T Z2 +
              e3 * weightedNorm R a T Z3 + e4 * weightedNorm R a T Z4 +
              e5 * weightedNorm R a T Z5 + e6 * weightedNorm R a T Z6 +
              e7 * weightedNorm R a T Z7 :=
        weightedNorm_le_sum7 hR hT.le he1_nn he2_nn he3_nn he4_nn he5_nn he6_nn he7_nn
          hZ1_cont hZ1_supp hZ2_cont hZ2_supp hZ3_cont hZ3_supp hZ4_cont hZ4_supp
          hZ5_cont hZ5_supp hZ6_cont hZ6_supp hZ7_cont hZ7_supp fun x t ht ↦
            deriv_picardSeq_diff_pointwise_bound hp heps hT hf hg hf_supp hg_supp n x ht
      have hpow_B0_sub : (B₀ * eps ^ p) ^ (p - 1) = B₀ ^ (p - 1) * eps ^ (p * (p - 1)) := by
        rw [Real.mul_rpow hB₀.le hepsp_nn, ← Real.rpow_mul heps]
      have hpow_B1_sub : (B₁ * eps ^ p) ^ (p - 1) = B₁ ^ (p - 1) * eps ^ (p * (p - 1)) := by
        rw [Real.mul_rpow hB₁.le hepsp_nn, ← Real.rpow_mul heps]
      have hsm2_use : M_sm2 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
          (Real.rpow_nonneg heps _)) hE_pos.le).trans hsm_E
      have hsm3_use : M_sm3 * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
          (Real.rpow_nonneg heps _)) hD_pos.le).trans hsm_D
      have hsm4_use : M_sm4 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg heps _)) hE_pos.le).trans hsm_E
      have hsm4_D_use : M_sm4 * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg heps _)) hD_pos.le).trans hsm_D
      have hE_terms :
          e1 * weightedNorm R a T Z1 + e2 * weightedNorm R a T Z2 + e3 * weightedNorm R a T Z3 ≤
            4⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) := by
        have h123 :
            e1 * weightedNorm R a T Z1 + e2 * weightedNorm R a T Z2 + e3 * weightedNorm R a T Z3 ≤
              e1 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) +
              e2 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) +
              e3 * (C * lifespanWeightE p a b R T * (B₁ * eps ^ p) ^ (p - 1) *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hZ1_le he1_nn)
              (mul_le_mul_of_nonneg_left hZ2_le he2_nn))
            (mul_le_mul_of_nonneg_left hZ3_le he3_nn)
        have hcoeff_le :
            (2 * (p * (p - 1) + K_ab * p) * 2 ^ (p - 1) * C * B₀ ^ (p - 1) +
              2 * p * (p - 1) * 2 ^ (p - 1) * C * B₁ ^ (p - 1)) * B₀ ≤ C_diff := by
          dsimp only [C_diff, K_lip]
          linarith [show 0 ≤ K_ab * (p * 2 ^ (p - 1)) * C * (2 * B₀ ^ (p - 1)) * B₀ by positivity,
            show 0 ≤ (4 * p * (p - 1) * 2 ^ (p - 1) +
              2 * K_ab * (p * 2 ^ (p - 1))) * C * M_init ^ (p - 1) * B₀ by positivity]
        have hfact :
            e1 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
              ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) +
            e2 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
              ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) +
            e3 * (C * lifespanWeightE p a b R T * (B₁ * eps ^ p) ^ (p - 1) *
              ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) =
            ((2 * (p * (p - 1) + K_ab * p) * 2 ^ (p - 1) * C * B₀ ^ (p - 1) +
              2 * p * (p - 1) * 2 ^ (p - 1) * C * B₁ ^ (p - 1)) * B₀) *
              (eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
              ((2⁻¹ : ℝ) ^ n * eps ^ p) := by
          dsimp only [e1, e2, e3]
          rw [hpow_B0_sub, hpow_B1_sub]
          ring
        calc
          e1 * weightedNorm R a T Z1 + e2 * weightedNorm R a T Z2 + e3 * weightedNorm R a T Z3
            ≤ ((2 * (p * (p - 1) + K_ab * p) * 2 ^ (p - 1) * C * B₀ ^ (p - 1) +
                2 * p * (p - 1) * 2 ^ (p - 1) * C * B₁ ^ (p - 1)) * B₀) *
                (eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                ((2⁻¹ : ℝ) ^ n * eps ^ p) := h123.trans_eq hfact
          _ ≤ C_diff * (eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                ((2⁻¹ : ℝ) ^ n * eps ^ p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) (by positivity)
          _ = 4⁻¹ * (M_sm4 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) := by
              dsimp only [M_sm4]
              field_simp [hB₁.ne']
          _ ≤ 4⁻¹ * 1 * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm4_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) := by ring
      have hD_terms :
          e4 * weightedNorm R a T Z4 + e5 * weightedNorm R a T Z5 ≤
            4⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) := by
        have h45 :
            e4 * weightedNorm R a T Z4 + e5 * weightedNorm R a T Z5 ≤
              e4 * (C * M_init ^ (p - 1) * lifespanWeightD a R T *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) +
              e5 * (C * M_init ^ (p - 1) * lifespanWeightD a R T *
                ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) :=
          add_le_add (mul_le_mul_of_nonneg_left hZ4_le he4_nn)
            (mul_le_mul_of_nonneg_left hZ5_le he5_nn)
        have hcoeff_le :
            (4 * p * (p - 1) * 2 ^ (p - 1) + 2 * K_ab * K_lip) * C * M_init ^ (p - 1) * B₀ ≤
              C_diff := by
          dsimp only [C_diff]
          linarith [show 0 ≤ p * (p - 1) * 2 ^ (p - 1) * C *
            (2 * B₀ ^ (p - 1) + 2 * B₁ ^ (p - 1)) * B₀ +
            K_ab * K_lip * C * (2 * B₀ ^ (p - 1)) * B₀ by positivity]
        have hfact :
            e4 * (C * M_init ^ (p - 1) * lifespanWeightD a R T *
              ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) +
            e5 * (C * M_init ^ (p - 1) * lifespanWeightD a R T *
              ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) =
            ((4 * p * (p - 1) * 2 ^ (p - 1) + 2 * K_ab * K_lip) * C * M_init ^ (p - 1) * B₀) *
              (eps ^ (p - 1) * lifespanWeightD a R T) *
              ((2⁻¹ : ℝ) ^ n * eps ^ p) := by
          dsimp only [e4, e5, K_lip]
          ring
        calc
          e4 * weightedNorm R a T Z4 + e5 * weightedNorm R a T Z5
            ≤ ((4 * p * (p - 1) * 2 ^ (p - 1) + 2 * K_ab * K_lip) * C * M_init ^ (p - 1) * B₀) *
                (eps ^ (p - 1) * lifespanWeightD a R T) *
                ((2⁻¹ : ℝ) ^ n * eps ^ p) := h45.trans_eq hfact
          _ ≤ C_diff * (eps ^ (p - 1) * lifespanWeightD a R T) *
                ((2⁻¹ : ℝ) ^ n * eps ^ p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) (by positivity)
          _ = 4⁻¹ * (M_sm4 * eps ^ (p - 1) * lifespanWeightD a R T) *
                ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) := by
              dsimp only [M_sm4]
              field_simp [hB₁.ne']
          _ ≤ 4⁻¹ * 1 * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm4_D_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) := by ring
      have h6_term :
          e6 * weightedNorm R a T Z6 ≤
            4⁻¹ * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
        calc
          e6 * weightedNorm R a T Z6
            ≤ e6 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
                (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p))) :=
              mul_le_mul_of_nonneg_left hZ6_le he6_nn
          _ = 4⁻¹ * (M_sm2 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
              dsimp only [e6, M_sm2]
              rw [hpow_B0_sub]
              ring
          _ ≤ 4⁻¹ * 1 * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm2_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by ring
      have h7_term :
          e7 * weightedNorm R a T Z7 ≤
            4⁻¹ * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
        calc
          e7 * weightedNorm R a T Z7
            ≤ e7 * (C * M_init ^ (p - 1) * lifespanWeightD a R T *
                (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p))) :=
              mul_le_mul_of_nonneg_left hZ7_le he7_nn
          _ = 4⁻¹ * (M_sm3 * eps ^ (p - 1) * lifespanWeightD a R T) *
                (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by
              dsimp only [e7, M_sm3]
              ring
          _ ≤ 4⁻¹ * 1 * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm3_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) := by ring
      have hstep_comb :
          4⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) +
            4⁻¹ * ((2⁻¹ : ℝ) ^ n * (B₁ * eps ^ p)) +
            4⁻¹ * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) +
            4⁻¹ * (((n + 1 : ℝ) * (2⁻¹ : ℝ) ^ n) * (B₁ * eps ^ p)) =
            (((n + 1 : ℕ) + 1 : ℝ) * (2⁻¹ : ℝ) ^ (n + 1)) * (B₁ * eps ^ p) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ']
        ring
      linarith
  exact ⟨hU_bnd, hUx_bnd, hUx_diff⟩

private lemma abs_signed_rpow_prod_shift_sub_le_of_lt_two {p eps : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (heps : 0 ≤ eps) (U1 U0 Ux1 Ux0 w0 wx0 : ℝ) :
    |(|U1 + eps * w0| ^ (p - 2) * (U1 + eps * w0) * (Ux1 + eps * wx0) -
        |U0 + eps * w0| ^ (p - 2) * (U0 + eps * w0) * (Ux0 + eps * wx0))| ≤
      2 * |U1 - U0| ^ (p - 1) * |Ux1| + 2 * eps * |wx0| * |U1 - U0| ^ (p - 1) +
        2 ^ (p - 1) * (|U0| ^ (p - 1) * |Ux1 - Ux0| +
          eps ^ (p - 1) * |w0| ^ (p - 1) * |Ux1 - Ux0|) := by
  have hp_sub1 : 0 < p - 1 := by linarith
  let V1 : ℝ := U1 + eps * w0
  let V0 : ℝ := U0 + eps * w0
  let Vx1 : ℝ := Ux1 + eps * wx0
  let Vx0 : ℝ := Ux0 + eps * wx0
  have hsplit : |V1| ^ (p - 2) * V1 * Vx1 - |V0| ^ (p - 2) * V0 * Vx0 =
      (|V1| ^ (p - 2) * V1 - |V0| ^ (p - 2) * V0) * Vx1 +
        (|V0| ^ (p - 2) * V0) * (Vx1 - Vx0) := by ring
  have htri : |(|V1| ^ (p - 2) * V1 * Vx1 - |V0| ^ (p - 2) * V0 * Vx0)| ≤
      |(|V1| ^ (p - 2) * V1 - |V0| ^ (p - 2) * V0)| * |Vx1| +
        |V0| ^ (p - 1) * |Vx1 - Vx0| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_add_one' (abs_nonneg _) (by linarith), show p - 2 + 1 = p - 1 from by ring]
  have hpow_diff := abs_rpow_sub_two_mul_sub_le_of_lt_two hp1 hp2 V1 V0
  rw [show V1 - V0 = U1 - U0 from by dsimp only [V1, V0]; ring] at hpow_diff
  have hVx1_le : |Vx1| ≤ |Ux1| + eps * |wx0| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg heps])
  have hterm1 : |(|V1| ^ (p - 2) * V1 - |V0| ^ (p - 2) * V0)| * |Vx1| ≤
      2 * |U1 - U0| ^ (p - 1) * |Ux1| + 2 * eps * |wx0| * |U1 - U0| ^ (p - 1) :=
    (mul_le_mul hpow_diff hVx1_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hV0_p := abs_add_rpow_le hp_sub1.le U0 (eps * w0)
  rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hV0_p
  have hterm2 : |V0| ^ (p - 1) * |Vx1 - Vx0| ≤
      2 ^ (p - 1) * (|U0| ^ (p - 1) * |Ux1 - Ux0| +
        eps ^ (p - 1) * |w0| ^ (p - 1) * |Ux1 - Ux0|) := by
    rw [show Vx1 - Vx0 = Ux1 - Ux0 from by dsimp only [Vx1, Vx0]; ring]
    refine (mul_le_mul_of_nonneg_right hV0_p (abs_nonneg _)).trans_eq ?_
    ring
  exact htri.trans (add_le_add hterm1 hterm2)

private lemma deriv_picardSeq_diff_pointwise_bound_lt_two {p a b R eps T : ℝ} {f g : ℝ → ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (heps : 0 ≤ eps) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |deriv (fun z ↦ picardSeq p a b eps f g (n + 2) z t) x -
      deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x| ≤
      (|1 + a| + |1 + b|) * p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g (n + 1) y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      (|1 + a| + |1 + b|) * p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      2 * p * duhamelDtOp a b (fun y s ↦
        |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z s) y|) x t +
      2 * (|1 + a| + |1 + b|) * p * 2 ^ (p - 1) * eps ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) *
          |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s|) x t +
      2 * p * eps * duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| *
        |picardSeq p a b eps f g (n + 1) y s - picardSeq p a b eps f g n y s| ^ (p - 1)) x t +
      p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z s) y -
            deriv (fun z ↦ picardSeq p a b eps f g n z s) y|) x t +
      p * 2 ^ (p - 1) * eps ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z s) y -
            deriv (fun z ↦ picardSeq p a b eps f g n z s) y|) x t := by
  have hp0 : 0 < p := by linarith
  have hp_sub1 : 0 < p - 1 := by linarith
  let K_ab : ℝ := |1 + a| + |1 + b|
  let Uxn : ℕ → ℝ → ℝ → ℝ := fun m y s ↦ deriv (fun z ↦ picardSeq p a b eps f g m z s) y
  let U1 := picardSeq p a b eps f g (n + 1)
  let U0 := picardSeq p a b eps f g n
  let dU := fun y s ↦ U1 y s - U0 y s
  let dUx := fun y s ↦ Uxn (n + 1) y s - Uxn n y s
  have hU1_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
    hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp (n + 1)).1
  have hU0_cont := (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
    hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
  have hdreg := deriv_picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  have hdU_cont : ContinuousOn (Function.uncurry dU) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU1_cont.sub hU0_cont
  have hdUx_cont : ContinuousOn (Function.uncurry dUx) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg (n + 1)).1.sub (hdreg n).1
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hfwdx_cont := continuousOn_freeWaveDtx_strip (T := T) hf hg
  rw [deriv_picardSeq_succ hp1 hT hf hg hf_supp hg_supp (n + 1) x ht,
    deriv_picardSeq_succ hp1 hT hf hg hf_supp hg_supp n x ht]
  let V1 := fun y s ↦ U1 y s + eps * freeWaveDt f g y s
  let V0 := fun y s ↦ U0 y s + eps * freeWaveDt f g y s
  let Vx1 := fun y s ↦ Uxn (n + 1) y s + eps * freeWaveDtx f g y s
  let Vx0 := fun y s ↦ Uxn n y s + eps * freeWaveDtx f g y s
  have hV1_cont : ContinuousOn (Function.uncurry V1) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU1_cont.add (hfw_cont.const_mul eps)
  have hV0_cont : ContinuousOn (Function.uncurry V0) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU0_cont.add (hfw_cont.const_mul eps)
  have hVx1_cont : ContinuousOn (Function.uncurry Vx1) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg (n + 1)).1.add (hfwdx_cont.const_mul eps)
  have hVx0_cont : ContinuousOn (Function.uncurry Vx0) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg n).1.add (hfwdx_cont.const_mul eps)
  let Gp : ℝ → ℝ → ℝ := fun y s ↦ p * 2 ^ (p - 1) *
    (|U1 y s| ^ (p - 1) * |dU y s| + |U0 y s| ^ (p - 1) * |dU y s| +
      2 * eps ^ (p - 1) * |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
  obtain ⟨h_term2, h_term3, hGp_val⟩ :=
    jBracket_diff_terms_le (a := a) (b := b) hp1 heps hT hf hg hf_supp hg_supp n x ht
  let F3' := fun y s ↦ |dU y s| ^ (p - 1) * |Uxn (n + 1) y s|
  let F5' := fun y s ↦ |freeWaveDtx f g y s| * |dU y s| ^ (p - 1)
  let F6 := fun y s ↦ |U0 y s| ^ (p - 1) * |dUx y s|
  let F7 := fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dUx y s|
  have hF3' : ContinuousOn (Function.uncurry F3') (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdU_cont.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le).mul (hdreg (n + 1)).1.abs
  have hF5' : ContinuousOn (Function.uncurry F5') (Set.univ ×ˢ Set.Icc 0 T) :=
    hfwdx_cont.abs.mul (hdU_cont.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le)
  have hF6 : ContinuousOn (Function.uncurry F6) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hU0_cont.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le).mul hdUx_cont.abs
  have hF7 : ContinuousOn (Function.uncurry F7) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hfw_cont.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le).mul hdUx_cont.abs
  let G1 : ℝ → ℝ → ℝ := (2 : ℝ) • F3' + (2 * eps) • F5' +
    ((2 : ℝ) ^ (p - 1)) • F6 + ((2 : ℝ) ^ (p - 1) * eps ^ (p - 1)) • F7
  have hG1_cont : ContinuousOn (Function.uncurry G1) (Set.univ ×ˢ Set.Icc 0 T) :=
    (((hF3'.const_smul (2 : ℝ)).add (hF5'.const_smul (2 * eps))).add
      (hF6.const_smul ((2 : ℝ) ^ (p - 1)))).add
      (hF7.const_smul ((2 : ℝ) ^ (p - 1) * eps ^ (p - 1)))
  have hsub : Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T := by
    intro q hq; rw [Set.uIcc_of_le ht.1] at hq
    exact ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans ht.2⟩⟩
  have hG1_val : duhamelDtOp a b G1 x t =
      2 * duhamelDtOp a b F3' x t + 2 * eps * duhamelDtOp a b F5' x t +
        2 ^ (p - 1) * duhamelDtOp a b F6 x t +
        (2 ^ (p - 1) * eps ^ (p - 1)) * duhamelDtOp a b F7 x t := by
    have mkS (c : ℝ) {F : ℝ → ℝ → ℝ}
        (hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T)) :
        ContinuousOn (Function.uncurry (c • F)) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) :=
      (hF.const_smul c).mono hsub
    have hadd {u v : ℝ → ℝ → ℝ}
        (hu : ContinuousOn (Function.uncurry u) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t))
        (hv : ContinuousOn (Function.uncurry v) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t)) :
        ContinuousOn (Function.uncurry (u + v)) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) :=
      hu.add hv
    have hc1 := mkS 2 hF3'; have hc2 := mkS (2 * eps) hF5'
    have hc3 := mkS ((2 : ℝ) ^ (p - 1)) hF6
    have hc4 := mkS ((2 : ℝ) ^ (p - 1) * eps ^ (p - 1)) hF7
    simp only [G1]
    rw [duhamelDtOp_add (hadd (hadd hc1 hc2) hc3) hc4, duhamelDtOp_add (hadd hc1 hc2) hc3,
      duhamelDtOp_add hc1 hc2, duhamelDtOp_smul, duhamelDtOp_smul, duhamelDtOp_smul,
      duhamelDtOp_smul]
  have h_term1 :
      |duhamelDtOp a b (fun y s ↦ |V1 y s| ^ (p - 2) * V1 y s * Vx1 y s) x t -
        duhamelDtOp a b (fun y s ↦ |V0 y s| ^ (p - 2) * V0 y s * Vx0 y s) x t| ≤
        duhamelDtOp a b G1 x t := by
    have hcont_pow : Continuous (fun u : ℝ ↦ |u| ^ (p - 2) * u) := by
      have heq : (fun u : ℝ ↦ |u| ^ (p - 2) * u) = fun u ↦ p⁻¹ * (p * (|u| ^ (p - 2) * u)) :=
        funext fun u ↦ (inv_mul_cancel_left₀ hp0.ne' _).symm
      rw [heq]; exact continuous_const.mul (continuous_deriv_abs_rpow_of_one_lt hp1)
    have hf1 := (hcont_pow.continuousOn.comp hV1_cont (fun _ _ ↦ Set.mem_univ _)).mul hVx1_cont
    have hf0 := (hcont_pow.continuousOn.comp hV0_cont (fun _ _ ↦ Set.mem_univ _)).mul hVx0_cont
    refine abs_duhamelDtOp_sub_le ht hf1 hf0 hG1_cont fun y s _ ↦ ?_
    simp only [G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, F3', F5', F6, F7]
    exact (abs_signed_rpow_prod_shift_sub_le_of_lt_two hp1 hp2 heps (U1 y s) (U0 y s)
      (Uxn (n + 1) y s) (Uxn n y s) (freeWaveDt f g y s) (freeWaveDtx f g y s)).trans_eq (by ring)
  have hrearr3 (A1 A0 B1' B0' C1' C0' : ℝ) :
      (p * A1 - (1 + a) * B1' + (1 + b) * C1') - (p * A0 - (1 + a) * B0' + (1 + b) * C0') =
        p * (A1 - A0) - (1 + a) * (B1' - B0') + (1 + b) * (C1' - C0') := by ring
  rw [hrearr3]
  calc
    |p * (duhamelDtOp a b _ x t - duhamelDtOp a b _ x t) -
        (1 + a) * (duhamelDtOp (a + 1) b _ x t - duhamelDtOp (a + 1) b _ x t) +
        (1 + b) * (duhamelDtOp a (b + 1) _ x t - duhamelDtOp a (b + 1) _ x t)|
      ≤ |p * (duhamelDtOp a b _ x t - duhamelDtOp a b _ x t)| +
          |(1 + a) * (duhamelDtOp (a + 1) b _ x t - duhamelDtOp (a + 1) b _ x t)| +
          |(1 + b) * (duhamelDtOp a (b + 1) _ x t - duhamelDtOp a (b + 1) _ x t)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = p * |duhamelDtOp a b _ x t - duhamelDtOp a b _ x t| +
          |1 + a| * |duhamelDtOp (a + 1) b _ x t - duhamelDtOp (a + 1) b _ x t| +
          |1 + b| * |duhamelDtOp a (b + 1) _ x t - duhamelDtOp a (b + 1) _ x t| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0]
    _ ≤ p * duhamelDtOp a b G1 x t + K_ab * duhamelDtOp a b Gp x t :=
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h_term1 hp0.le)
          (mul_le_mul_of_nonneg_left h_term2 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h_term3 (abs_nonneg _))).trans_eq (by dsimp only [K_ab]; ring)
    _ = _ := by
        rw [hG1_val, hGp_val]; dsimp only [K_ab, F3', F5', F6, F7, dU, dUx, U1, U0, Uxn]; ring

private lemma deriv_picardSeq_bound_and_cauchy_lt_two {p a b R Mf₁ Mf₂ Mg₀ Mg₁ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hR : 1 ≤ R)
    (hMf₁ : 0 ≤ Mf₁) (hMf₂ : 0 ≤ Mf₂) (hMg₀ : 0 ≤ Mg₀) (hMg₁ : 0 ≤ Mg₁) :
    ∃ M_sm B₀ B₁ : ℝ, 0 < M_sm ∧ 0 < B₀ ∧ 0 < B₁ ∧
      ∀ {eps T : ℝ}, 0 ≤ eps → 0 < T →
        M_sm * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 →
        M_sm * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 2 f → ContDiff ℝ 1 g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf₁) → (∀ z : ℝ, |deriv (deriv f) z| ≤ Mf₂) →
          (∀ z : ℝ, |g z| ≤ Mg₀) → (∀ z : ℝ, |deriv g z| ≤ Mg₁) →
          (∀ n : ℕ, weightedNorm R a T (picardSeq p a b eps f g n) ≤ B₀ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x) ≤ B₁ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              ((fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x) -
                (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x)) ≤
              ((n + 1 : ℝ) * (max (2⁻¹ : ℝ) (2 ^ (-(p - 1)))) ^ n) * (B₁ * eps ^ p)) := by
  have hp0 : 0 < p := (by linarith); have hp_sub1 : 0 < p - 1 := (by linarith)
  let ρ : ℝ := max (2⁻¹ : ℝ) (2 ^ (-(p - 1)))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h_half_le_ρ : (2⁻¹ : ℝ) ≤ ρ := le_max_left _ _
  have h_rpow_le_ρ : (2⁻¹ : ℝ) ^ (p - 1) ≤ ρ := by
    rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    exact le_max_right _ _
  have h_half_n_le_ρn : ∀ n : ℕ, (2⁻¹ : ℝ) ^ n ≤ ρ ^ n :=
    fun n ↦ pow_le_pow_left₀ (by norm_num) h_half_le_ρ n
  have h_half_n_rpow_le_ρn : ∀ n : ℕ, ((2⁻¹ : ℝ) ^ n) ^ (p - 1) ≤ ρ ^ n := fun n ↦ by
    rw [← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h_rpow_le_ρ n
  obtain ⟨M_sm_b, B₀, B₁, hM_sm_b, hB₀, hB₁, hbnd⟩ :=
    deriv_picardSeq_weighted_bound (p := p) (a := a) (b := b) hp1 hR hMf₁ hMf₂ hMg₀ hMg₁
  obtain ⟨C₂, hC₂, hlem2⟩ := weightedNorm_duhamelDtOp_mixed_le (a := a) (b := b) hp1 hR
  obtain ⟨C₃, hC₃, hmul⟩ := weightedNorm_duhamelDtOp_rpow_mul_le (a := a) (b := b) hp1 hR
  obtain ⟨C₄, hC₄, hstrip⟩ := weightedNorm_duhamelDtOp_strip_mul_rpow_le (a := a) (b := b) hp1 hR
  let C : ℝ := max (max C₂ C₃) C₄
  have hC : 0 < C := lt_of_lt_of_le hC₂ ((le_max_left _ _).trans (le_max_left _ _))
  let M_init : ℝ := Mf₁ + Mf₂ + Mg₀ + Mg₁ + 1
  have hM_init : 0 < M_init := by positivity
  let K_ab : ℝ := |1 + a| + |1 + b|
  let M_sm12 : ℝ := 16 * K_ab * p * 2 ^ (p - 1) * C * B₀ ^ (p - 1) * B₀ / B₁
  let M_sm3' : ℝ := 16 * p * C * B₀ ^ (p - 1)
  let M_sm4' : ℝ := 16 * K_ab * p * 2 ^ (p - 1) * C * M_init ^ (p - 1) * B₀ / B₁
  let M_sm5' : ℝ := (16 * p * C * M_init * B₀ ^ (p - 1) / B₁) ^ (1 / (p - 1))
  let M_sm6' : ℝ := 4 * p * 2 ^ (p - 1) * C * B₀ ^ (p - 1)
  let M_sm7' : ℝ := 4 * p * 2 ^ (p - 1) * C * M_init ^ (p - 1)
  let M_sm : ℝ := max M_sm_b (max (max M_sm12 M_sm3') (max (max M_sm4' M_sm5') (max M_sm6' M_sm7')))
  have hM_sm : 0 < M_sm := lt_of_lt_of_le hM_sm_b (le_max_left _ _)
  refine ⟨M_sm, B₀, B₁, hM_sm, hB₀, hB₁, fun {eps T} heps hT hsm_E hsm_D {f g}
    hf hg hf_supp hg_supp hMf₁_le hMf₂_le hMg₀_le hMg₁_le ↦ ?_⟩
  have hE_pos : 0 < lifespanWeightE p a b R T := lifespanWeightE_pos hp1 hR hT.le
  have hD_pos : 0 < lifespanWeightD a R T := lifespanWeightD_pos hR hT.le
  have hsmE_le : ∀ {m : ℝ}, m ≤ M_sm →
      m * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 := fun hm ↦
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg heps _))
      hE_pos.le).trans hsm_E
  have hsmD_le : ∀ {m : ℝ}, m ≤ M_sm → m * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 := fun hm ↦
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg heps _))
      hD_pos.le).trans hsm_D
  obtain ⟨hU_bnd, hU_diff, hUx_bnd⟩ := hbnd heps hT (hsmE_le (le_max_left _ _))
    (hsmD_le (le_max_left _ _)) hf hg hf_supp hg_supp hMf₁_le hMf₂_le hMg₀_le hMg₁_le
  have hreg := picardSeq_contDiffOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  have hdreg := deriv_picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  let Uxn : ℕ → ℝ → ℝ → ℝ := fun n x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hfwdx_cont := continuousOn_freeWaveDtx_strip (T := T) hf hg
  have hfw_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |freeWaveDt f g y s| ≤ M_init := fun y s _ ↦
    (abs_freeWaveDt_le_of_bounds hMf₁_le hMg₀_le y s).trans (by dsimp [M_init]; linarith)
  have hfwdx_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |freeWaveDtx f g y s| ≤ M_init := fun y s _ ↦
    (abs_freeWaveDtx_le_of_bounds hMf₂_le hMg₁_le y s).trans (by dsimp [M_init]; linarith)
  have hC_ge2 : C₂ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge3 : C₃ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge4 : C₄ ≤ C := le_max_right _ _
  have hepsp_nn : 0 ≤ eps ^ p := Real.rpow_nonneg heps p
  have hepsp1_nn : 0 ≤ eps ^ (p - 1) := Real.rpow_nonneg heps _
  have hUx_diff : ∀ n : ℕ,
      weightedNorm R a T (Uxn (n + 1) - Uxn n) ≤ ((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p) := by
    intro n
    induction n with
    | zero =>
      have hsub0 : Uxn 1 - Uxn 0 = Uxn 1 := by ext x t; simp [Uxn, picardSeq_zero]
      rw [hsub0]; simpa using hUx_bnd 1
    | succ n ih =>
      let U1 := picardSeq p a b eps f g (n + 1)
      let U0 := picardSeq p a b eps f g n
      let dU := fun y s ↦ U1 y s - U0 y s
      let dUx := fun y s ↦ Uxn (n + 1) y s - Uxn n y s
      have hU1_cont := (hreg (n + 1)).1.continuousOn; have hU0_cont := (hreg n).1.continuousOn
      have hdU_cont : ContinuousOn (Function.uncurry dU) (Set.univ ×ˢ Set.Icc 0 T) :=
        hU1_cont.sub hU0_cont
      have hdUx_cont : ContinuousOn (Function.uncurry dUx) (Set.univ ×ˢ Set.Icc 0 T) :=
        (hdreg (n + 1)).1.sub (hdreg n).1
      have hdU_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → dU y s = 0 := fun y s hs hy ↦ by
        simp only [dU, U1, U0, (hreg (n + 1)).2 y s hs hy, (hreg n).2 y s hs hy, sub_self]
      have hdUx_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → dUx y s = 0 := fun y s hs hy ↦ by
        dsimp only [dUx, Uxn]; rw [(hdreg (n + 1)).2 y s hs hy, (hdreg n).2 y s hs hy, sub_self]
      let Z1 := duhamelDtOp a b (fun y s ↦ |U1 y s| ^ (p - 1) * |dU y s|)
      let Z2 := duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |dU y s|)
      let Z3' := duhamelDtOp a b (fun y s ↦ |dU y s| ^ (p - 1) * |Uxn (n + 1) y s|)
      let Z4 := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dU y s|)
      let Z5' := duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| * |dU y s| ^ (p - 1))
      let Z6 := duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - 1) * |dUx y s|)
      let Z7 := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |dUx y s|)
      have mkZp (A B : ℝ → ℝ → ℝ) (hA : ContinuousOn (Function.uncurry A) (Set.univ ×ˢ Set.Icc 0 T))
          (hB : ContinuousOn (Function.uncurry B) (Set.univ ×ˢ Set.Icc 0 T)) :
          ContinuousOn (Function.uncurry (duhamelDtOp a b fun y s ↦ |A y s| ^ (p - 1) * |B y s|))
            (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          ((hA.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le).mul hB.abs)
      have mkZs (A B : ℝ → ℝ → ℝ) (hBs : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → B y s = 0) :
          ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| →
            duhamelDtOp a b (fun y s ↦ |A y s| ^ (p - 1) * |B y s|) y s = 0 :=
        fun _ _ hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [hBs z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, mul_zero]
      have hZ5'_cont : ContinuousOn (Function.uncurry Z5') (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          (hfwdx_cont.abs.mul (hdU_cont.abs.rpow_const (p := p - 1) fun _ _ ↦ Or.inr hp_sub1.le))
      have hZ5'_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → Z5' y s = 0 :=
        fun _ _ hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [hdU_supp z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, Real.zero_rpow hp_sub1.ne',
            mul_zero]
      have hdU_le : weightedNorm R a T dU ≤ (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p) := hU_diff n
      have hdUx_le : weightedNorm R a T dUx ≤ ((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p) := ih
      have hZ1_le : weightedNorm R a T Z1 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) * (ρ ^ n * (B₀ * eps ^ p)) :=
        (hmul hT.le hU1_cont (hreg (n + 1)).2 hdU_cont hdU_supp).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le)
            (Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd (n + 1)) hp_sub1.le)
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          (hdU_le.trans (mul_le_mul_of_nonneg_right (h_half_n_le_ρn n) (by positivity)))
          (weightedNorm_nonneg R a T _) (by positivity))
      have hZ2_le : weightedNorm R a T Z2 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) * (ρ ^ n * (B₀ * eps ^ p)) :=
        (hmul hT.le hU0_cont (hreg n).2 hdU_cont hdU_supp).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le)
            (Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd n) hp_sub1.le)
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          (hdU_le.trans (mul_le_mul_of_nonneg_right (h_half_n_le_ρn n) (by positivity)))
          (weightedNorm_nonneg R a T _) (by positivity))
      have hZ3'_le : weightedNorm R a T Z3' ≤
          C * lifespanWeightE p a b R T * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) ^ (p - 1) *
            (B₁ * eps ^ p) :=
        (hmul hT.le hdU_cont hdU_supp (hdreg (n + 1)).1 (hdreg (n + 1)).2).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le)
            (Real.rpow_le_rpow (weightedNorm_nonneg R a T _) hdU_le hp_sub1.le)
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          (hUx_bnd (n + 1)) (weightedNorm_nonneg R a T _) (by positivity))
      have hZ4_le : weightedNorm R a T Z4 ≤
          C * M_init ^ (p - 1) * lifespanWeightD a R T * (ρ ^ n * (B₀ * eps ^ p)) := by
        have h1 := hlem2 hT.le hM_init.le hfw_cont
          (fun y s hs hnot ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfw_le hdU_cont hdU_supp 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        exact (h1.trans_eq (by ring)).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge2
            (Real.rpow_nonneg hM_init.le _)) hD_pos.le)
          (hdU_le.trans (mul_le_mul_of_nonneg_right (h_half_n_le_ρn n) (by positivity)))
          (weightedNorm_nonneg R a T _) (by positivity))
      have hZ5'_le : weightedNorm R a T Z5' ≤
          C * M_init * (lifespanWeightD a R T * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) ^ (p - 1) := by
        have h1 := hstrip hT.le hM_init.le hfwdx_cont
          (fun y s hs hnot ↦ freeWaveDtx_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfwdx_le hdU_cont hdU_supp
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge4 hM_init.le)
          (Real.rpow_le_rpow (mul_nonneg hD_pos.le (weightedNorm_nonneg R a T _))
            (mul_le_mul_of_nonneg_left hdU_le hD_pos.le) hp_sub1.le)
          (Real.rpow_nonneg (mul_nonneg hD_pos.le (weightedNorm_nonneg R a T _)) _)
          (mul_nonneg hC.le hM_init.le))
      have hZ6_le : weightedNorm R a T Z6 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
            (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) :=
        (hmul hT.le hU0_cont (hreg n).2 hdUx_cont hdUx_supp).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le)
            (Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd n) hp_sub1.le)
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          hdUx_le (weightedNorm_nonneg R a T _) (by positivity))
      have hZ7_le : weightedNorm R a T Z7 ≤
          C * M_init ^ (p - 1) * lifespanWeightD a R T *
            (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) := by
        have h1 := hlem2 hT.le hM_init.le hfw_cont
          (fun y s hs hnot ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfw_le hdUx_cont hdUx_supp 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        exact (h1.trans_eq (by ring)).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge2
            (Real.rpow_nonneg hM_init.le _)) hD_pos.le)
          hdUx_le (weightedNorm_nonneg R a T _) (by positivity))
      let e1' := K_ab * p * 2 ^ (p - 1); let e2' := K_ab * p * 2 ^ (p - 1)
      let e3' := 2 * p; let e4' := 2 * K_ab * p * 2 ^ (p - 1) * eps ^ (p - 1)
      let e5' := 2 * p * eps; let e6' := p * 2 ^ (p - 1)
      let e7' := p * 2 ^ (p - 1) * eps ^ (p - 1)
      have he1'_nn : 0 ≤ e1' := by positivity
      have he2'_nn : 0 ≤ e2' := by positivity
      have he3'_nn : 0 ≤ e3' := by positivity
      have he4'_nn : 0 ≤ e4' := mul_nonneg (by positivity) hepsp1_nn
      have he5'_nn : 0 ≤ e5' := mul_nonneg (by positivity) heps
      have he6'_nn : 0 ≤ e6' := by positivity
      have he7'_nn : 0 ≤ e7' := mul_nonneg (by positivity) hepsp1_nn
      have hnorm_sum :
          weightedNorm R a T (Uxn (n + 2) - Uxn (n + 1)) ≤
            e1' * weightedNorm R a T Z1 + e2' * weightedNorm R a T Z2 +
              e3' * weightedNorm R a T Z3' + e4' * weightedNorm R a T Z4 +
              e5' * weightedNorm R a T Z5' + e6' * weightedNorm R a T Z6 +
              e7' * weightedNorm R a T Z7 :=
        weightedNorm_le_sum7 hR hT.le he1'_nn he2'_nn he3'_nn he4'_nn he5'_nn he6'_nn he7'_nn
          (mkZp _ _ hU1_cont hdU_cont) (mkZs _ _ hdU_supp)
          (mkZp _ _ hU0_cont hdU_cont) (mkZs _ _ hdU_supp)
          (mkZp _ _ hdU_cont (hdreg (n + 1)).1) (mkZs _ _ (hdreg (n + 1)).2)
          (mkZp _ _ hfw_cont hdU_cont) (mkZs _ _ hdU_supp)
          hZ5'_cont hZ5'_supp
          (mkZp _ _ hU0_cont hdUx_cont) (mkZs _ _ hdUx_supp)
          (mkZp _ _ hfw_cont hdUx_cont) (mkZs _ _ hdUx_supp)
          fun x t ht ↦ deriv_picardSeq_diff_pointwise_bound_lt_two hp1 hp2 heps hT hf hg
            hf_supp hg_supp n x ht
      have hpow_B0_sub : (B₀ * eps ^ p) ^ (p - 1) = B₀ ^ (p - 1) * eps ^ (p * (p - 1)) := by
        rw [Real.mul_rpow hB₀.le hepsp_nn, ← Real.rpow_mul heps]
      have hsm12_use :=
        hsmE_le (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      have hsm3'_use :=
        hsmE_le (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      have hsm4'_use := hsmD_le ((((le_max_left _ _).trans (le_max_left _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))
      have hsm5'_use := hsmD_le ((((le_max_right _ _).trans (le_max_left _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))
      have hsm6'_use := hsmE_le ((((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))
      have hsm7'_use := hsmD_le ((((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _))
      have ht12 : e1' * weightedNorm R a T Z1 + e2' * weightedNorm R a T Z2 ≤
          8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) := by
        calc e1' * weightedNorm R a T Z1 + e2' * weightedNorm R a T Z2
            ≤ e1' * (C * lifespanWeightE p a b R T *
                (B₀ * eps ^ p) ^ (p - 1) * (ρ ^ n * (B₀ * eps ^ p))) +
              e2' * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
                (ρ ^ n * (B₀ * eps ^ p))) :=
              add_le_add (mul_le_mul_of_nonneg_left hZ1_le he1'_nn)
                (mul_le_mul_of_nonneg_left hZ2_le he2'_nn)
          _ = 8⁻¹ * (M_sm12 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                (ρ ^ n * (B₁ * eps ^ p)) := by
              dsimp only [e1', e2', M_sm12]; rw [hpow_B0_sub]; field_simp [hB₁.ne']; ring
          _ ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm12_use (by norm_num))
                (by positivity)).trans_eq (by ring)
      have ht3' : e3' * weightedNorm R a T Z3' ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) := by
        have hrp : ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) ^ (p - 1) ≤
            ρ ^ n * (B₀ ^ (p - 1) * eps ^ (p * (p - 1))) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hpow_B0_sub]
          exact mul_le_mul_of_nonneg_right (h_half_n_rpow_le_ρn n) (by positivity)
        calc e3' * weightedNorm R a T Z3'
            ≤ e3' * (C * lifespanWeightE p a b R T *
                (ρ ^ n * (B₀ ^ (p - 1) * eps ^ (p * (p - 1)))) * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_left
                (hZ3'_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp
                  (by positivity)) (by positivity))) he3'_nn
          _ = 8⁻¹ * (M_sm3' * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                (ρ ^ n * (B₁ * eps ^ p)) := by dsimp only [e3', M_sm3']; ring
          _ ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm3'_use (by norm_num))
                (by positivity)).trans_eq (by ring)
      have ht4' : e4' * weightedNorm R a T Z4 ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) := by
        calc e4' * weightedNorm R a T Z4
            ≤ e4' * (C * M_init ^ (p - 1) * lifespanWeightD a R T * (ρ ^ n * (B₀ * eps ^ p))) :=
              mul_le_mul_of_nonneg_left hZ4_le he4'_nn
          _ = 8⁻¹ * (M_sm4' * eps ^ (p - 1) * lifespanWeightD a R T) *
                (ρ ^ n * (B₁ * eps ^ p)) := by
              dsimp only [e4', M_sm4']; field_simp [hB₁.ne']; ring
          _ ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm4'_use (by norm_num))
                (by positivity)).trans_eq (by ring)
      have ht5' : e5' * weightedNorm R a T Z5' ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) := by
        rcases heps.eq_or_lt with rfl | heps_pos
        · simp only [e5', mul_zero, zero_mul, Real.zero_rpow hp0.ne', le_refl]
        · have hsm5_pow :
              M_sm5' ^ (p - 1) * (eps ^ (p - 1) * lifespanWeightD a R T) ^ (p - 1) ≤ 1 := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_one (by positivity) (by linarith [hsm5'_use]) hp_sub1.le
          have hM5p : M_sm5' ^ (p - 1) = 16 * p * C * M_init * B₀ ^ (p - 1) / B₁ := by
            dsimp only [M_sm5']
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_sub1.ne', Real.rpow_one]
          rw [hM5p] at hsm5_pow
          have hrpow_Z5 : (lifespanWeightD a R T * ((2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p))) ^ (p - 1) ≤
              lifespanWeightD a R T ^ (p - 1) * ρ ^ n * B₀ ^ (p - 1) * (eps ^ p) ^ (p - 1) := by
            rw [Real.mul_rpow hD_pos.le (by positivity),
              Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hB₀.le hepsp_nn,
              ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (h_half_n_rpow_le_ρn n)
                (Real.rpow_nonneg hD_pos.le (p - 1)))
              (Real.rpow_nonneg hB₀.le (p - 1)))
              (Real.rpow_nonneg hepsp_nn (p - 1))
          have heps_id : eps * (eps ^ p) ^ (p - 1) = (eps ^ (p - 1)) ^ (p - 1) * eps ^ p := by
            calc eps * (eps ^ p) ^ (p - 1)
                = eps ^ (1 : ℝ) * eps ^ (p * (p - 1)) := by
                  rw [Real.rpow_one, ← Real.rpow_mul heps_pos.le]
              _ = eps ^ (1 + p * (p - 1)) := (Real.rpow_add heps_pos _ _).symm
              _ = eps ^ ((p - 1) * (p - 1) + p) := by congr 1; ring
              _ = eps ^ ((p - 1) * (p - 1)) * eps ^ p := Real.rpow_add heps_pos _ _
              _ = (eps ^ (p - 1)) ^ (p - 1) * eps ^ p := by rw [← Real.rpow_mul heps_pos.le]
          calc e5' * weightedNorm R a T Z5'
              ≤ (2 * p * eps) * (C * M_init * (lifespanWeightD a R T ^ (p - 1) * ρ ^ n *
                  B₀ ^ (p - 1) * (eps ^ p) ^ (p - 1))) :=
                mul_le_mul_of_nonneg_left
                  (hZ5'_le.trans (mul_le_mul_of_nonneg_left hrpow_Z5 (by positivity))) he5'_nn
            _ = 2 * p * C * M_init * B₀ ^ (p - 1) * ρ ^ n *
                  (lifespanWeightD a R T ^ (p - 1) * (eps * (eps ^ p) ^ (p - 1))) := by ring
            _ = 2 * p * C * M_init * B₀ ^ (p - 1) * ρ ^ n *
                  ((eps ^ (p - 1) * lifespanWeightD a R T) ^ (p - 1) * eps ^ p) := by
                rw [heps_id, Real.mul_rpow hepsp1_nn hD_pos.le]; ring
            _ = 8⁻¹ * ((16 * p * C * M_init * B₀ ^ (p - 1) / B₁) *
                  (eps ^ (p - 1) * lifespanWeightD a R T) ^ (p - 1)) *
                  (ρ ^ n * (B₁ * eps ^ p)) := by field_simp [hB₁.ne']; ring
            _ ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) :=
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm5_pow (by norm_num))
                  (by positivity)).trans_eq (by ring)
      have ht6' : e6' * weightedNorm R a T Z6 ≤
          4⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) := by
        calc e6' * weightedNorm R a T Z6
            ≤ e6' * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
                (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p))) :=
              mul_le_mul_of_nonneg_left hZ6_le he6'_nn
          _ = 4⁻¹ * (M_sm6' * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) := by
              dsimp only [e6', M_sm6']; rw [hpow_B0_sub]; ring
          _ ≤ 4⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm6'_use (by norm_num))
                (by positivity)).trans_eq (by ring)
      have ht7' : e7' * weightedNorm R a T Z7 ≤
          4⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) := by
        calc e7' * weightedNorm R a T Z7
            ≤ e7' * (C * M_init ^ (p - 1) * lifespanWeightD a R T *
                (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p))) :=
              mul_le_mul_of_nonneg_left hZ7_le he7'_nn
          _ = 4⁻¹ * (M_sm7' * eps ^ (p - 1) * lifespanWeightD a R T) *
                (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) := by dsimp only [e7', M_sm7']; ring
          _ ≤ 4⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm7'_use (by norm_num))
                (by positivity)).trans_eq (by ring)
      have h_half_step : (2⁻¹ : ℝ) * ρ ^ n ≤ ρ ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right h_half_le_ρ (pow_nonneg hρ_pos.le n)
      calc weightedNorm R a T (Uxn (n + 2) - Uxn (n + 1))
          ≤ 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) + 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) +
              8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) + 8⁻¹ * (ρ ^ n * (B₁ * eps ^ p)) +
              4⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) +
              4⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) := by linarith
        _ = ((n + 1 : ℝ) + 1) * ((2⁻¹ : ℝ) * ρ ^ n) * (B₁ * eps ^ p) := by ring
        _ ≤ (((n + 1 : ℕ) + 1 : ℝ) * ρ ^ (n + 1)) * (B₁ * eps ^ p) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_half_step (by positivity)) (by positivity)
  exact ⟨hU_bnd, hUx_bnd, hUx_diff⟩

/-- Uniform weighted `L^∞` bounds and `(n + 1) * ρ^n` geometric difference bounds for the
spatial derivatives `∂_x U_n` of the Picard iterates when `1 < p`, where
`ρ = max 2⁻¹ (2 ^ (-(p - 1)))`. -/
theorem deriv_picardSeq_bound_and_cauchy {p a b R Mf₁ Mf₂ Mg₀ Mg₁ : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R)
    (hMf₁ : 0 ≤ Mf₁) (hMf₂ : 0 ≤ Mf₂) (hMg₀ : 0 ≤ Mg₀) (hMg₁ : 0 ≤ Mg₁) :
    ∃ M_sm B₀ B₁ : ℝ, 0 < M_sm ∧ 0 < B₀ ∧ 0 < B₁ ∧
      ∀ {eps T : ℝ}, 0 ≤ eps → 0 < T →
        M_sm * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 →
        M_sm * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 2 f → ContDiff ℝ 1 g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf₁) → (∀ z : ℝ, |deriv (deriv f) z| ≤ Mf₂) →
          (∀ z : ℝ, |g z| ≤ Mg₀) → (∀ z : ℝ, |deriv g z| ≤ Mg₁) →
          (∀ n : ℕ, weightedNorm R a T (picardSeq p a b eps f g n) ≤ B₀ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x) ≤ B₁ * eps ^ p) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              ((fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x) -
                (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x)) ≤
              ((n + 1 : ℝ) * (max (2⁻¹ : ℝ) (2 ^ (-(p - 1)))) ^ n) * (B₁ * eps ^ p)) := by
  by_cases hp2 : 2 ≤ p
  · obtain ⟨M_sm, B₀, B₁, hM_sm, hB₀, hB₁, hb⟩ :=
      deriv_picardSeq_bound_and_cauchy_ge_two hp2 hR hMf₁ hMf₂ hMg₀ hMg₁
    refine ⟨M_sm, B₀, B₁, hM_sm, hB₀, hB₁,
      fun {eps T} heps hT hE hD {f g} hf hg hf_s hg_s h1 h2 h3 h4 ↦ ?_⟩
    obtain ⟨hU, hUx, hdiff⟩ := hb heps hT hE hD hf hg hf_s hg_s h1 h2 h3 h4
    refine ⟨hU, hUx, fun n ↦ (hdiff n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) n) (by positivity)
  · exact deriv_picardSeq_bound_and_cauchy_lt_two hp (le_of_not_ge hp2) hR hMf₁ hMf₂ hMg₀ hMg₁

end SpatialDerivCauchy

end Papers.arxiv_2211_12295

end
