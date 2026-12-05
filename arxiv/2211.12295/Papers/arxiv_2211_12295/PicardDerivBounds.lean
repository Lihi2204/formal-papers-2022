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

public import Papers.arxiv_2211_12295.PicardDerivEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Weighted Spatial Derivative Bounds for Picard Iterates (`arXiv:2211.12295`, Section 3)

This module establishes pointwise difference bounds for shifted powers and proves that the spatial
derivatives `∂_x U_n` of the Picard iterates remain uniformly bounded in `weightedNorm R a T` by
`B₁ * ε^p` when `1 < p` and the lifespan smallness conditions hold.

## Main results

* `Papers.arxiv_2211_12295.deriv_picardSeq_weighted_bound`: uniform weighted `L^∞` bound
  `weightedNorm R a T (∂_x U_n) ≤ B₁ * ε^p` for all `n : ℕ`.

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

/-! ### 1. Pointwise shifted-power and Duhamel difference bounds -/

section AuxDerivBounds
theorem rpow_sub_one_mul_le_rpow_add {p A B : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (p - 1) * B ≤ A ^ p + B ^ p := by
  have hp1 : 0 ≤ p - 1 := by linarith
  rcases le_total A B with hAB | hBA
  · have h1 : A ^ (p - 1) ≤ B ^ (p - 1) := Real.rpow_le_rpow hA hAB hp1
    have h2 : B ^ (p - 1) * B = B ^ p := by
      rw [← Real.rpow_add_one' hB (by linarith)]
      congr 1; ring
    calc
      A ^ (p - 1) * B ≤ B ^ (p - 1) * B := mul_le_mul_of_nonneg_right h1 hB
      _ = B ^ p := h2
      _ ≤ A ^ p + B ^ p := le_add_of_nonneg_left (Real.rpow_nonneg hA _)
  · have h1 : A ^ (p - 1) * B ≤ A ^ (p - 1) * A :=
      mul_le_mul_of_nonneg_left hBA (Real.rpow_nonneg hA _)
    have h2 : A ^ (p - 1) * A = A ^ p := by
      rw [← Real.rpow_add_one' hA (by linarith)]
      congr 1; ring
    calc
      A ^ (p - 1) * B ≤ A ^ (p - 1) * A := h1
      _ = A ^ p := h2
      _ ≤ A ^ p + B ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hB _)

theorem abs_jBracket_factors_le_one (y s : ℝ) :
    |(y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))| ≤ 1 ∧
      |(y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))| ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    calc
      |y / jBracket y| * |(s + jBracket y) / jBracket (s + jBracket y)|
        ≤ 1 * 1 := mul_le_mul (abs_div_jBracket_le_one y) (abs_div_jBracket_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  · rw [abs_mul]
    calc
      |y / jBracket y| * |(s - jBracket y) / jBracket (s - jBracket y)|
        ≤ 1 * 1 := mul_le_mul (abs_div_jBracket_le_one y) (abs_div_jBracket_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1

theorem continuousOn_freeWaveDt_strip {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    ContinuousOn (Function.uncurry (freeWaveDt f g)) (Set.univ ×ˢ Set.Icc 0 T) := by
  have heq : Function.uncurry (freeWaveDt f g) =
      fun q : ℝ × ℝ ↦ 2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) +
        g (q.1 + q.2) + g (q.1 - q.2)) := by
    ext ⟨x, t⟩
    exact freeWaveDt_def f g x t
  rw [heq]
  exact (continuous_const.mul
    ((((hf.continuous_deriv_one.comp (continuous_fst.add continuous_snd)).sub
      (hf.continuous_deriv_one.comp (continuous_fst.sub continuous_snd))).add
      (hg.comp (continuous_fst.add continuous_snd))).add
      (hg.comp (continuous_fst.sub continuous_snd)))).continuousOn

theorem abs_freeWaveDt_le_of_bounds {Mf₁ Mg₀ : ℝ} {f g : ℝ → ℝ}
    (hMf₁ : ∀ z : ℝ, |deriv f z| ≤ Mf₁) (hMg₀ : ∀ z : ℝ, |g z| ≤ Mg₀) (x t : ℝ) :
    |freeWaveDt f g x t| ≤ Mf₁ + Mg₀ := by
  rw [freeWaveDt_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h1 : |deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)| ≤ 2 * (Mf₁ + Mg₀) := by
    calc
      |deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)|
        ≤ |deriv f (x + t) - deriv f (x - t) + g (x + t)| + |g (x - t)| := abs_add_le _ _
      _ ≤ |deriv f (x + t) - deriv f (x - t)| + |g (x + t)| + |g (x - t)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|deriv f (x + t)| + |deriv f (x - t)|) + |g (x + t)| + |g (x - t)| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ (Mf₁ + Mf₁) + Mg₀ + Mg₀ :=
          add_le_add (add_le_add (add_le_add (hMf₁ _) (hMf₁ _)) (hMg₀ _)) (hMg₀ _)
      _ = 2 * (Mf₁ + Mg₀) := by ring
  linarith

theorem abs_rpow_shift_sub_le {p eps : ℝ} (hp : 1 < p) (heps : 0 ≤ eps)
    (U1 U0 w0 : ℝ) :
    |(|U1 + eps * w0| ^ p - |U0 + eps * w0| ^ p)| ≤
      p * 2 ^ (p - 1) *
        (|U1| ^ (p - 1) * |U1 - U0| + |U0| ^ (p - 1) * |U1 - U0| +
          2 * eps ^ (p - 1) * |w0| ^ (p - 1) * |U1 - U0|) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hp_sub1 : 0 ≤ p - 1 := by linarith
  have hmvt := abs_rpow_sub_rpow_le (by linarith : 1 < p) (U1 + eps * w0) (U0 + eps * w0)
  have hdiff : (U1 + eps * w0) - (U0 + eps * w0) = U1 - U0 := by ring
  rw [hdiff] at hmvt
  have hV1 := abs_add_rpow_le hp_sub1 U1 (eps * w0)
  rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hV1
  have hV0 := abs_add_rpow_le hp_sub1 U0 (eps * w0)
  rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hV0
  have hsum : p * (|U1 + eps * w0| ^ (p - 1) + |U0 + eps * w0| ^ (p - 1)) * |U1 - U0| ≤
      p * (2 ^ (p - 1) * |U1| ^ (p - 1) + 2 ^ (p - 1) * eps ^ (p - 1) * |w0| ^ (p - 1) +
        (2 ^ (p - 1) * |U0| ^ (p - 1) + 2 ^ (p - 1) * eps ^ (p - 1) * |w0| ^ (p - 1))) *
        |U1 - U0| :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hp0) (abs_nonneg _)
  exact hmvt.trans (hsum.trans_eq (by ring))

theorem abs_signed_rpow_prod_shift_sub_le {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 ≤ eps)
    (U1 U0 Ux1 Ux0 w0 wx0 : ℝ) :
    |(|U1 + eps * w0| ^ (p - 2) * (U1 + eps * w0) * (Ux1 + eps * wx0) -
        |U0 + eps * w0| ^ (p - 2) * (U0 + eps * w0) * (Ux0 + eps * wx0))| ≤
      (p - 1) * 2 ^ (p - 1) *
        (|U1| ^ (p - 1) * |U1 - U0| + |U0| ^ (p - 1) * |U1 - U0| +
          2 * |Ux1| ^ (p - 1) * |U1 - U0| +
          2 * eps ^ (p - 1) * |w0| ^ (p - 1) * |U1 - U0| +
          2 * eps ^ (p - 1) * |wx0| ^ (p - 1) * |U1 - U0|) +
      2 ^ (p - 1) *
        (|U0| ^ (p - 1) * |Ux1 - Ux0| + eps ^ (p - 1) * |w0| ^ (p - 1) * |Ux1 - Ux0|) := by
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
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hpow0 : |V0| ^ (p - 2) * |V0| = |V0| ^ (p - 1) := by
      rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith)]
      congr 1; ring
    rw [hpow0]
  have hmvt := abs_rpow_sub_two_mul_sub_le hp V1 V0
  have hVdiff : V1 - V0 = U1 - U0 := by dsimp only [V1, V0]; ring
  have hVxdiff : Vx1 - Vx0 = Ux1 - Ux0 := by dsimp only [Vx1, Vx0]; ring
  rw [hVdiff] at hmvt
  rw [hVxdiff] at htri
  have hy1 := rpow_sub_two_mul_le_rpow_sub_one_add hp (abs_nonneg V1) (abs_nonneg Vx1)
  have hy0 := rpow_sub_two_mul_le_rpow_sub_one_add hp (abs_nonneg V0) (abs_nonneg Vx1)
  have hterm1 : |(|V1| ^ (p - 2) * V1 - |V0| ^ (p - 2) * V0)| * |Vx1| ≤
      (p - 1) * (|V1| ^ (p - 1) + |V0| ^ (p - 1) + 2 * |Vx1| ^ (p - 1)) * |U1 - U0| := by
    calc
      |(|V1| ^ (p - 2) * V1 - |V0| ^ (p - 2) * V0)| * |Vx1|
        ≤ ((p - 1) * (|V1| ^ (p - 2) + |V0| ^ (p - 2)) * |U1 - U0|) * |Vx1| :=
          mul_le_mul_of_nonneg_right hmvt (abs_nonneg _)
      _ = (p - 1) * (|V1| ^ (p - 2) * |Vx1| + |V0| ^ (p - 2) * |Vx1|) * |U1 - U0| := by ring
      _ ≤ (p - 1) * ((|V1| ^ (p - 1) + |Vx1| ^ (p - 1)) +
            (|V0| ^ (p - 1) + |Vx1| ^ (p - 1))) * |U1 - U0| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hy1 hy0) hp_sub1.le) (abs_nonneg _)
      _ = (p - 1) * (|V1| ^ (p - 1) + |V0| ^ (p - 1) + 2 * |Vx1| ^ (p - 1)) * |U1 - U0| := by
          ring
  have hV1_p := abs_add_rpow_le hp_sub1.le U1 (eps * w0)
  rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hV1_p
  have hV0_p := abs_add_rpow_le hp_sub1.le U0 (eps * w0)
  rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hV0_p
  have hVx1_p := abs_add_rpow_le hp_sub1.le Ux1 (eps * wx0)
  rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hVx1_p
  have h1_final :
      (p - 1) * (|V1| ^ (p - 1) + |V0| ^ (p - 1) + 2 * |Vx1| ^ (p - 1)) * |U1 - U0| ≤
      (p - 1) * 2 ^ (p - 1) *
        (|U1| ^ (p - 1) * |U1 - U0| + |U0| ^ (p - 1) * |U1 - U0| +
          2 * |Ux1| ^ (p - 1) * |U1 - U0| +
          2 * eps ^ (p - 1) * |w0| ^ (p - 1) * |U1 - U0| +
          2 * eps ^ (p - 1) * |wx0| ^ (p - 1) * |U1 - U0|) := by
    have hinner : |V1| ^ (p - 1) + |V0| ^ (p - 1) + 2 * |Vx1| ^ (p - 1) ≤
        2 ^ (p - 1) * (|U1| ^ (p - 1) + |U0| ^ (p - 1) + 2 * |Ux1| ^ (p - 1) +
          2 * eps ^ (p - 1) * |w0| ^ (p - 1) + 2 * eps ^ (p - 1) * |wx0| ^ (p - 1)) := by
      dsimp only [V1, V0, Vx1]
      linarith
    calc
      (p - 1) * (|V1| ^ (p - 1) + |V0| ^ (p - 1) + 2 * |Vx1| ^ (p - 1)) * |U1 - U0|
        ≤ (p - 1) * (2 ^ (p - 1) * (|U1| ^ (p - 1) + |U0| ^ (p - 1) + 2 * |Ux1| ^ (p - 1) +
            2 * eps ^ (p - 1) * |w0| ^ (p - 1) + 2 * eps ^ (p - 1) * |wx0| ^ (p - 1))) *
            |U1 - U0| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner hp_sub1.le) (abs_nonneg _)
      _ = _ := by ring
  have h2_final : |V0| ^ (p - 1) * |Ux1 - Ux0| ≤
      2 ^ (p - 1) *
        (|U0| ^ (p - 1) * |Ux1 - Ux0| + eps ^ (p - 1) * |w0| ^ (p - 1) * |Ux1 - Ux0|) := by
    calc
      |V0| ^ (p - 1) * |Ux1 - Ux0|
        ≤ (2 ^ (p - 1) * |U0| ^ (p - 1) + 2 ^ (p - 1) * eps ^ (p - 1) * |w0| ^ (p - 1)) *
            |Ux1 - Ux0| := mul_le_mul_of_nonneg_right (by dsimp only [V0]; linarith) (abs_nonneg _)
      _ = _ := by ring
  exact htri.trans (add_le_add (hterm1.trans h1_final) h2_final)

theorem abs_duhamelDtOp_sub_le {a b x t T : ℝ} (ht : t ∈ Set.Icc 0 T)
    {f₁ f₀ g : ℝ → ℝ → ℝ}
    (hf₁ : ContinuousOn (Function.uncurry f₁) (Set.univ ×ˢ Set.Icc 0 T))
    (hf₀ : ContinuousOn (Function.uncurry f₀) (Set.univ ×ˢ Set.Icc 0 T))
    (hg : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc 0 T))
    (hdom : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |f₁ y s - f₀ y s| ≤ g y s) :
    |duhamelDtOp a b f₁ x t - duhamelDtOp a b f₀ x t| ≤ duhamelDtOp a b g x t := by
  have hk : ContinuousOn (Function.uncurry (charKernel a b)) (Set.univ ×ˢ Set.Icc 0 T) :=
    (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have hmaps_p : Set.MapsTo (fun s ↦ (x + t - s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hmaps_m : Set.MapsTo (fun s ↦ (x - t + s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hp1 : IntervalIntegrable (fun s ↦ f₁ (x + t - s) s * charKernel a b (x + t - s) s)
      volume 0 t :=
    ((hf₁.mul hk).comp ((continuous_const.sub continuous_id).prodMk
      continuous_id).continuousOn hmaps_p).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hp0 : IntervalIntegrable (fun s ↦ f₀ (x + t - s) s * charKernel a b (x + t - s) s)
      volume 0 t :=
    ((hf₀.mul hk).comp ((continuous_const.sub continuous_id).prodMk
      continuous_id).continuousOn hmaps_p).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hm1 : IntervalIntegrable (fun s ↦ f₁ (x - t + s) s * charKernel a b (x - t + s) s)
      volume 0 t :=
    ((hf₁.mul hk).comp ((continuous_const.add continuous_id).prodMk
      continuous_id).continuousOn hmaps_m).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hm0 : IntervalIntegrable (fun s ↦ f₀ (x - t + s) s * charKernel a b (x - t + s) s)
      volume 0 t :=
    ((hf₀.mul hk).comp ((continuous_const.add continuous_id).prodMk
      continuous_id).continuousOn hmaps_m).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hsub_eq : duhamelDtOp a b f₁ x t - duhamelDtOp a b f₀ x t =
      duhamelDtOp a b (fun y s ↦ f₁ y s - f₀ y s) x t := by
    rw [duhamelDtOp_def, duhamelDtOp_def, duhamelDtOp_def]
    have hrearr (A B C D : ℝ) : (2⁻¹ * A + 2⁻¹ * B) - (2⁻¹ * C + 2⁻¹ * D) =
        2⁻¹ * (A - C) + 2⁻¹ * (B - D) := by ring
    rw [hrearr, ← intervalIntegral.integral_sub hp1 hp0, ← intervalIntegral.integral_sub hm1 hm0]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    · congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
  have hsub_cont : ContinuousOn (Function.uncurry fun y s ↦ f₁ y s - f₀ y s)
      (Set.univ ×ˢ Set.Icc 0 T) := hf₁.sub hf₀
  have hbox : Set.Icc (x - t) (x + t) ×ˢ Set.Icc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T :=
    fun _ hq ↦ ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans ht.2⟩⟩
  rw [hsub_eq]
  exact (abs_duhamelDtOp_le ht.1 (fun y s ↦ f₁ y s - f₀ y s)).trans
    (duhamelDtOp_mono ht.1 (hsub_cont.abs.mono hbox) (hg.mono hbox) fun y _ s hs ↦
      hdom y s ⟨hs.1, hs.2.trans ht.2⟩)

end AuxDerivBounds

/-! ### 2. Uniform weighted bound on spatial derivatives (`1 < p`) -/

section SpatialDerivBound

private lemma deriv_picardSeq_succ_pointwise_bound {p a b R eps T : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (heps : 0 ≤ eps) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x| ≤
      (p * 2 ^ (p - 1) + (|1 + a| + |1 + b|) * 2 ^ p) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p) x t +
      (p * 2 ^ (p - 1) + (|1 + a| + |1 + b|)) * 2 ^ p * eps ^ p *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ p) x t +
      2 * p * 2 ^ (p - 1) * eps ^ p *
        duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| ^ p) x t +
      p * 2 ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g n z s) y|) x t +
      p * 2 ^ (p - 1) * eps ^ (p - 1) *
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) *
          |deriv (fun z ↦ picardSeq p a b eps f g n z s) y|) x t := by
  have hp1 : 1 < p := hp
  have hp0 : 0 < p := by linarith
  have hp_sub1 : 0 < p - 1 := by linarith
  have h2p1_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  have hepsp_nn : 0 ≤ eps ^ p := Real.rpow_nonneg heps p
  let K_ab : ℝ := |1 + a| + |1 + b|
  have hK_ab : 0 ≤ K_ab := by positivity
  let Uxn : ℕ → ℝ → ℝ → ℝ := fun m y s ↦ deriv (fun z ↦ picardSeq p a b eps f g m z s) y
  have hdreg := deriv_picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hfwdx_cont := continuousOn_freeWaveDtx_strip (T := T) hf hg
  let W1 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p)
  let W2 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ p)
  let W3 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| ^ p)
  let W4 : ℝ → ℝ → ℝ :=
    duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|)
  let W5 : ℝ → ℝ → ℝ :=
    duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|)
  rw [deriv_picardSeq_succ hp1 hT hf hg hf_supp hg_supp n x ht]
  let V : ℝ → ℝ → ℝ :=
    fun y s ↦ picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s
  let Vx : ℝ → ℝ → ℝ := fun y s ↦ Uxn n y s + eps * freeWaveDtx f g y s
  have hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Icc 0 T) :=
    (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous
      hf_supp hg_supp n).1.add
      (continuousOn_const.mul hfw_cont)
  have hVx_cont : ContinuousOn (Function.uncurry Vx) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hdreg n).1.add (continuousOn_const.mul hfwdx_cont)
  have hVp_cont : ContinuousOn (Function.uncurry fun y s ↦ |V y s| ^ p)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hV_cont
      (fun _ _ ↦ Set.mem_univ _)
  have hbox : Set.Icc (x - t) (x + t) ×ˢ Set.Icc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T :=
    fun _ hq ↦ ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans ht.2⟩⟩
  have h1_bound :
      |duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 2) * V y s * Vx y s) x t| ≤
        duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|) x t := by
    have hc_a : ContinuousOn (Function.uncurry fun y s ↦ |V y s| ^ (p - 2) * V y s * Vx y s)
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : (fun u : ℝ ↦ |u| ^ (p - 2) * u) =
          fun u : ℝ ↦ p⁻¹ * (p * (|u| ^ (p - 2) * u)) := by
        ext u; rw [inv_mul_cancel_left₀ hp0.ne']
      have hcont_pow : Continuous (fun u : ℝ ↦ |u| ^ (p - 2) * u) := by
        rw [heq]; exact continuous_const.mul (continuous_deriv_abs_rpow_of_one_lt hp)
      exact (hcont_pow.continuousOn.comp hV_cont (fun _ _ ↦ Set.mem_univ _)).mul hVx_cont
    have hc_b : ContinuousOn (Function.uncurry fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
        hV_cont (fun _ _ ↦ Set.mem_univ _)).mul
        (continuous_abs.continuousOn.comp hVx_cont (fun _ _ ↦ Set.mem_univ _))
    refine (abs_duhamelDtOp_le ht.1 (fun y s ↦ |V y s| ^ (p - 2) * V y s * Vx y s)).trans
      (duhamelDtOp_mono ht.1 (hc_a.abs.mono hbox) (hc_b.mono hbox) fun y _ s _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hpow : |V y s| ^ (p - 2) * |V y s| = |V y s| ^ (p - 1) := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 2 + 1 ≠ 0)]
    rw [hpow]
  have h2_bound :
      |duhamelDtOp (a + 1) b
        (fun y s ↦ |V y s| ^ p * (y / jBracket y) *
          ((s + jBracket y) / jBracket (s + jBracket y))) x t| ≤
        duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t := by
    have hjb_cont : Continuous (fun q : ℝ × ℝ ↦
        (q.1 / jBracket q.1) * ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) :=
      (continuous_fst.div ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)
        (fun _ ↦ jBracket_ne_zero _)).mul
        ((continuous_snd.add
          ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)).div
          ((contDiff_jBracket (n := 0)).continuous.comp
            (continuous_snd.add
              ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)))
          (fun _ ↦ jBracket_ne_zero _))
    have hc_a : ContinuousOn (Function.uncurry fun y s ↦
        |V y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : Function.uncurry (fun y s ↦
          |V y s| ^ p * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))) =
          fun q : ℝ × ℝ ↦ |V q.1 q.2| ^ p *
            ((q.1 / jBracket q.1) *
              ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) := by
        ext ⟨y, s⟩
        simp only [Function.uncurry_apply_pair]
        ring
      rw [heq]
      exact hVp_cont.mul hjb_cont.continuousOn
    calc
      |duhamelDtOp (a + 1) b _ x t|
        ≤ duhamelDtOp (a + 1) b
            (fun y s ↦ |(|V y s| ^ p * (y / jBracket y) *
              ((s + jBracket y) / jBracket (s + jBracket y)))|) x t :=
          abs_duhamelDtOp_le ht.1
            (fun y s ↦ |V y s| ^ p * (y / jBracket y) *
              ((s + jBracket y) / jBracket (s + jBracket y)))
      _ ≤ duhamelDtOp (a + 1) b (fun y s ↦ |V y s| ^ p) x t :=
          duhamelDtOp_mono ht.1 (hc_a.abs.mono hbox) (hVp_cont.mono hbox) fun y _ s _ ↦ by
            have hfac := (abs_jBracket_factors_le_one y s).1
            have heq_mul : |V y s| ^ p * (y / jBracket y) *
                ((s + jBracket y) / jBracket (s + jBracket y)) =
                |V y s| ^ p * ((y / jBracket y) *
                  ((s + jBracket y) / jBracket (s + jBracket y))) := by ring
            rw [heq_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) hfac
      _ ≤ duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t :=
          duhamelDtOp_a_add_one_le ht hVp_cont fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h3_bound :
      |duhamelDtOp a (b + 1)
        (fun y s ↦ |V y s| ^ p * (y / jBracket y) *
          ((s - jBracket y) / jBracket (s - jBracket y))) x t| ≤
        duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t := by
    have hjb_cont : Continuous (fun q : ℝ × ℝ ↦
        (q.1 / jBracket q.1) * ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) :=
      (continuous_fst.div ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)
        (fun _ ↦ jBracket_ne_zero _)).mul
        ((continuous_snd.sub
          ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)).div
          ((contDiff_jBracket (n := 0)).continuous.comp
            (continuous_snd.sub
              ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)))
          (fun _ ↦ jBracket_ne_zero _))
    have hc_a : ContinuousOn (Function.uncurry fun y s ↦
        |V y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have heq : Function.uncurry (fun y s ↦
          |V y s| ^ p * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))) =
          fun q : ℝ × ℝ ↦ |V q.1 q.2| ^ p *
            ((q.1 / jBracket q.1) *
              ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) := by
        ext ⟨y, s⟩
        simp only [Function.uncurry_apply_pair]
        ring
      rw [heq]
      exact hVp_cont.mul hjb_cont.continuousOn
    calc
      |duhamelDtOp a (b + 1) _ x t|
        ≤ duhamelDtOp a (b + 1)
            (fun y s ↦ |(|V y s| ^ p * (y / jBracket y) *
              ((s - jBracket y) / jBracket (s - jBracket y)))|) x t :=
          abs_duhamelDtOp_le ht.1
            (fun y s ↦ |V y s| ^ p * (y / jBracket y) *
              ((s - jBracket y) / jBracket (s - jBracket y)))
      _ ≤ duhamelDtOp a (b + 1) (fun y s ↦ |V y s| ^ p) x t :=
          duhamelDtOp_mono ht.1 (hc_a.abs.mono hbox) (hVp_cont.mono hbox) fun y _ s _ ↦ by
            have hfac := (abs_jBracket_factors_le_one y s).2
            have heq_mul : |V y s| ^ p * (y / jBracket y) *
                ((s - jBracket y) / jBracket (s - jBracket y)) =
                |V y s| ^ p * ((y / jBracket y) *
                  ((s - jBracket y) / jBracket (s - jBracket y))) := by ring
            rw [heq_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) hfac
      _ ≤ duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t :=
          duhamelDtOp_b_add_one_le ht hVp_cont fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hVp_dom : duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t ≤
      2 ^ p * W1 x t + (2 ^ p * eps ^ p) * W2 x t := by
    have hc_rhs : ContinuousOn (Function.uncurry fun y s ↦
        2 ^ p * |picardSeq p a b eps f g n y s| ^ p +
          (2 ^ p * eps ^ p) * |freeWaveDt f g y s| ^ p) (Set.univ ×ˢ Set.Icc 0 T) :=
      (continuousOn_const.mul ((continuous_abs.rpow_const
        (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
        (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous
          hf_supp hg_supp n).1
        (fun _ _ ↦ Set.mem_univ _))).add
        (continuousOn_const.mul ((continuous_abs.rpow_const
          (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfw_cont
          (fun _ _ ↦ Set.mem_univ _)))
    have hm : duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t ≤
        duhamelDtOp a b (fun y s ↦
          2 ^ p * |picardSeq p a b eps f g n y s| ^ p +
            (2 ^ p * eps ^ p) * |freeWaveDt f g y s| ^ p) x t := by
      refine duhamelDtOp_mono ht.1 (hVp_cont.mono hbox) (hc_rhs.mono hbox) fun y _ s _ ↦ ?_
      dsimp only [V]
      have h1 := abs_add_rpow_le hp0.le
        (picardSeq p a b eps f g n y s) (eps * freeWaveDt f g y s)
      rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at h1
      linarith
    have hsub : Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t ⊆ Set.univ ×ˢ Set.Icc 0 T := by
      intro q hq
      exact ⟨Set.mem_univ _,
        ⟨(Set.mem_uIcc.mp hq.2).elim (fun h ↦ h.1) (fun h ↦ by linarith [ht.1]),
         (Set.mem_uIcc.mp hq.2).elim (fun h ↦ h.2.trans ht.2) (fun h ↦ by linarith [ht.1])⟩⟩
    have hc_a1 : ContinuousOn
        (Function.uncurry (((2 : ℝ) ^ p) • fun y s ↦ |picardSeq p a b eps f g n y s| ^ p))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul ((continuous_abs.rpow_const
        (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
        (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous
          hf_supp hg_supp n).1
        (fun _ _ ↦ Set.mem_univ _))
    have hc_b1 : ContinuousOn
        (Function.uncurry ((2 ^ p * eps ^ p) • fun y s ↦ |freeWaveDt f g y s| ^ p))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul ((continuous_abs.rpow_const
        (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfw_cont (fun _ _ ↦ Set.mem_univ _))
    have hlin : duhamelDtOp a b
        (((2 : ℝ) ^ p) • (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p) +
          (2 ^ p * eps ^ p) • (fun y s ↦ |freeWaveDt f g y s| ^ p)) x t =
        2 ^ p * W1 x t + (2 ^ p * eps ^ p) * W2 x t := by
      rw [duhamelDtOp_add (hc_a1.mono hsub) (hc_b1.mono hsub),
        duhamelDtOp_smul, duhamelDtOp_smul]
    exact hm.trans_eq hlin
  have hVprod_dom : duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|) x t ≤
      2 ^ (p - 1) * W4 x t + 2 ^ (p - 1) * W1 x t + (2 ^ (p - 1) * eps ^ p) * W3 x t +
        (2 ^ (p - 1) * eps ^ (p - 1)) * W5 x t + (2 ^ (p - 1) * eps ^ p) * W2 x t +
        (2 ^ (p - 1) * eps ^ p) * W3 x t := by
    have hc_lhs : ContinuousOn (Function.uncurry fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
        hV_cont (fun _ _ ↦ Set.mem_univ _)).mul
        (continuous_abs.continuousOn.comp hVx_cont (fun _ _ ↦ Set.mem_univ _))
    have hA : ContinuousOn (Function.uncurry fun y s ↦
        2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul
        (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
          (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
            hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (fun _ _ ↦ Set.mem_univ _)).mul
          (continuous_abs.continuousOn.comp (hdreg n).1 (fun _ _ ↦ Set.mem_univ _)))
    have hB : ContinuousOn (Function.uncurry fun y s ↦
        2 ^ (p - 1) * |picardSeq p a b eps f g n y s| ^ p)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
          (picardSeq_continuousOn_and_supp (a := a) (b := b) (eps := eps)
            hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (fun _ _ ↦ Set.mem_univ _))
    have hC_t : ContinuousOn (Function.uncurry fun y s ↦
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
          hfwdx_cont (fun _ _ ↦ Set.mem_univ _))
    have hD : ContinuousOn (Function.uncurry fun y s ↦
        (2 ^ (p - 1) * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul
        (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
          hfw_cont (fun _ _ ↦ Set.mem_univ _)).mul
          (continuous_abs.continuousOn.comp (hdreg n).1 (fun _ _ ↦ Set.mem_univ _)))
    have hE : ContinuousOn (Function.uncurry fun y s ↦
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDt f g y s| ^ p)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      continuousOn_const.mul
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
          hfw_cont (fun _ _ ↦ Set.mem_univ _))
    have hc_rhs : ContinuousOn (Function.uncurry fun y s ↦
        2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|) +
        2 ^ (p - 1) * |picardSeq p a b eps f g n y s| ^ p +
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p +
        (2 ^ (p - 1) * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|) +
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDt f g y s| ^ p +
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p) (Set.univ ×ˢ Set.Icc 0 T) :=
      ((((hA.add hB).add hC_t).add hD).add hE).add hC_t
    have hm : duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|) x t ≤
        duhamelDtOp a b (fun y s ↦
          2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|) +
          2 ^ (p - 1) * |picardSeq p a b eps f g n y s| ^ p +
          (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p +
          (2 ^ (p - 1) * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|) +
          (2 ^ (p - 1) * eps ^ p) * |freeWaveDt f g y s| ^ p +
          (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p) x t := by
      refine duhamelDtOp_mono ht.1 (hc_lhs.mono hbox) (hc_rhs.mono hbox) fun y _ s _ ↦ ?_
      have hVp1 := abs_add_rpow_le hp_sub1.le
        (picardSeq p a b eps f g n y s) (eps * freeWaveDt f g y s)
      rw [abs_mul, abs_of_nonneg heps, Real.mul_rpow heps (abs_nonneg _)] at hVp1
      have hVx1 : |Vx y s| ≤ |Uxn n y s| + eps * |freeWaveDtx f g y s| := by
        dsimp only [Vx]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg heps])
      have hy1 := rpow_sub_one_mul_le_rpow_add hp1.le
        (abs_nonneg (picardSeq p a b eps f g n y s))
        (mul_nonneg heps (abs_nonneg (freeWaveDtx f g y s)))
      rw [Real.mul_rpow heps (abs_nonneg _)] at hy1
      have hy2 := rpow_sub_one_mul_le_rpow_add hp1.le
        (abs_nonneg (freeWaveDt f g y s))
        (abs_nonneg (freeWaveDtx f g y s))
      have hVp1' : |V y s| ^ (p - 1) ≤
          2 ^ (p - 1) * |picardSeq p a b eps f g n y s| ^ (p - 1) +
            2 ^ (p - 1) * eps ^ (p - 1) * |freeWaveDt f g y s| ^ (p - 1) := by
        dsimp only [V]
        linarith
      have hepsp_eq : eps ^ (p - 1) * eps = eps ^ p := by
        rcases heps.eq_or_lt with rfl | heps_pos
        · simp [hp_sub1.ne', hp0.ne']
        · rw [← Real.rpow_add_one heps_pos.ne', sub_add_cancel]
      have hprod_le : |V y s| ^ (p - 1) * |Vx y s| ≤
          2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|) +
          2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) *
            (eps * |freeWaveDtx f g y s|)) +
          (2 ^ (p - 1) * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|) +
          (2 ^ (p - 1) * eps ^ p) * (|freeWaveDt f g y s| ^ (p - 1) * |freeWaveDtx f g y s|) := by
        refine (mul_le_mul hVp1' hVx1 (abs_nonneg _) (by positivity)).trans_eq ?_
        calc
          (2 ^ (p - 1) * |picardSeq p a b eps f g n y s| ^ (p - 1) +
              2 ^ (p - 1) * eps ^ (p - 1) * |freeWaveDt f g y s| ^ (p - 1)) *
            (|Uxn n y s| + eps * |freeWaveDtx f g y s|)
            = 2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|) +
              2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) *
                (eps * |freeWaveDtx f g y s|)) +
              (2 ^ (p - 1) * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|) +
              2 ^ (p - 1) * (eps ^ (p - 1) * eps) *
                (|freeWaveDt f g y s| ^ (p - 1) * |freeWaveDtx f g y s|) := by ring
          _ = _ := by rw [hepsp_eq]
      have hterm2 := mul_le_mul_of_nonneg_left hy1 h2p1_nn
      have hterm4 := mul_le_mul_of_nonneg_left hy2 (mul_nonneg h2p1_nn hepsp_nn)
      linarith
    have hlin : duhamelDtOp a b (fun y s ↦
        2 ^ (p - 1) * (|picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|) +
        2 ^ (p - 1) * |picardSeq p a b eps f g n y s| ^ p +
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p +
        (2 ^ (p - 1) * eps ^ (p - 1)) * (|freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|) +
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDt f g y s| ^ p +
        (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g y s| ^ p) x t =
        2 ^ (p - 1) * W4 x t + 2 ^ (p - 1) * W1 x t + (2 ^ (p - 1) * eps ^ p) * W3 x t +
        (2 ^ (p - 1) * eps ^ (p - 1)) * W5 x t + (2 ^ (p - 1) * eps ^ p) * W2 x t +
        (2 ^ (p - 1) * eps ^ p) * W3 x t := by
      rw [duhamelDtOp_def]
      have hk_cont : ContinuousOn (Function.uncurry (charKernel a b)) (Set.univ ×ˢ Set.Icc 0 T) :=
        (contDiff_charKernel a b (n := 0)).continuous.continuousOn
      have h_int_lin : ∀ γ : ℝ → ℝ, ContinuousOn γ (Set.Icc 0 t) →
          (∫ s in (0 : ℝ)..t,
            (2 ^ (p - 1) * (|picardSeq p a b eps f g n (γ s) s| ^ (p - 1) * |Uxn n (γ s) s|) +
            2 ^ (p - 1) * |picardSeq p a b eps f g n (γ s) s| ^ p +
            (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g (γ s) s| ^ p +
            (2 ^ (p - 1) * eps ^ (p - 1)) *
              (|freeWaveDt f g (γ s) s| ^ (p - 1) * |Uxn n (γ s) s|) +
            (2 ^ (p - 1) * eps ^ p) * |freeWaveDt f g (γ s) s| ^ p +
            (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g (γ s) s| ^ p) *
            charKernel a b (γ s) s) =
          2 ^ (p - 1) * (∫ s in (0 : ℝ)..t,
            (|picardSeq p a b eps f g n (γ s) s| ^ (p - 1) * |Uxn n (γ s) s|) *
            charKernel a b (γ s) s) +
          2 ^ (p - 1) * (∫ s in (0 : ℝ)..t,
            |picardSeq p a b eps f g n (γ s) s| ^ p * charKernel a b (γ s) s) +
          (2 ^ (p - 1) * eps ^ p) * (∫ s in (0 : ℝ)..t,
            |freeWaveDtx f g (γ s) s| ^ p * charKernel a b (γ s) s) +
          (2 ^ (p - 1) * eps ^ (p - 1)) * (∫ s in (0 : ℝ)..t,
            (|freeWaveDt f g (γ s) s| ^ (p - 1) * |Uxn n (γ s) s|) *
            charKernel a b (γ s) s) +
          (2 ^ (p - 1) * eps ^ p) * (∫ s in (0 : ℝ)..t,
            |freeWaveDt f g (γ s) s| ^ p * charKernel a b (γ s) s) +
          (2 ^ (p - 1) * eps ^ p) * (∫ s in (0 : ℝ)..t,
            |freeWaveDtx f g (γ s) s| ^ p * charKernel a b (γ s) s) := by
        intro γ hγ
        have hmaps : Set.MapsTo (fun s ↦ (γ s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
          fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
        have hiA := ((hA.mul hk_cont).comp (hγ.prodMk continuousOn_id)
          hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
        have hiB := ((hB.mul hk_cont).comp (hγ.prodMk continuousOn_id)
          hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
        have hiC := ((hC_t.mul hk_cont).comp (hγ.prodMk continuousOn_id)
          hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
        have hiD := ((hD.mul hk_cont).comp (hγ.prodMk continuousOn_id)
          hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
        have hiE := ((hE.mul hk_cont).comp (hγ.prodMk continuousOn_id)
          hmaps).intervalIntegrable_of_Icc (μ := volume) ht.1
        simp only [Function.comp_def, id_eq, Pi.mul_apply, Function.uncurry_apply_pair, mul_assoc]
          at hiA hiB hiC hiD hiE
        have hsplit_fn : (fun s ↦
            (2 ^ (p - 1) * (|picardSeq p a b eps f g n (γ s) s| ^ (p - 1) * |Uxn n (γ s) s|) +
            2 ^ (p - 1) * |picardSeq p a b eps f g n (γ s) s| ^ p +
            (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g (γ s) s| ^ p +
            (2 ^ (p - 1) * eps ^ (p - 1)) *
              (|freeWaveDt f g (γ s) s| ^ (p - 1) * |Uxn n (γ s) s|) +
            (2 ^ (p - 1) * eps ^ p) * |freeWaveDt f g (γ s) s| ^ p +
            (2 ^ (p - 1) * eps ^ p) * |freeWaveDtx f g (γ s) s| ^ p) *
            charKernel a b (γ s) s) =
          fun s ↦
            2 ^ (p - 1) *
              (|picardSeq p a b eps f g n (γ s) s| ^ (p - 1) *
                (|Uxn n (γ s) s| * charKernel a b (γ s) s)) +
            2 ^ (p - 1) *
              (|picardSeq p a b eps f g n (γ s) s| ^ p * charKernel a b (γ s) s) +
            2 ^ (p - 1) *
              (eps ^ p * (|freeWaveDtx f g (γ s) s| ^ p * charKernel a b (γ s) s)) +
            2 ^ (p - 1) *
              (eps ^ (p - 1) *
                (|freeWaveDt f g (γ s) s| ^ (p - 1) *
                  (|Uxn n (γ s) s| * charKernel a b (γ s) s))) +
            2 ^ (p - 1) *
              (eps ^ p * (|freeWaveDt f g (γ s) s| ^ p * charKernel a b (γ s) s)) +
            2 ^ (p - 1) *
              (eps ^ p * (|freeWaveDtx f g (γ s) s| ^ p * charKernel a b (γ s) s)) := by
          ext s
          ring
        rw [hsplit_fn,
          intervalIntegral.integral_add ((((hiA.add hiB).add hiC).add hiD).add hiE) hiC,
          intervalIntegral.integral_add (((hiA.add hiB).add hiC).add hiD) hiE,
          intervalIntegral.integral_add ((hiA.add hiB).add hiC) hiD,
          intervalIntegral.integral_add (hiA.add hiB) hiC,
          intervalIntegral.integral_add hiA hiB]
        simp only [intervalIntegral.integral_const_mul, mul_assoc]
      rw [h_int_lin (fun s ↦ x + t - s) (continuousOn_const.sub continuousOn_id),
        h_int_lin (fun s ↦ x - t + s) (continuousOn_const.add continuousOn_id)]
      dsimp only [W1, W2, W3, W4, W5]
      rw [duhamelDtOp_def, duhamelDtOp_def, duhamelDtOp_def, duhamelDtOp_def,
        duhamelDtOp_def]
      ring
    exact hm.trans_eq hlin
  have htri :
      |p * duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 2) * V y s * Vx y s) x t -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y s ↦ |V y s| ^ p * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y s ↦ |V y s| ^ p * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t| ≤
        p * duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|) x t +
          K_ab * duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t := by
    calc
      |p * duhamelDtOp a b _ x t - (1 + a) * duhamelDtOp (a + 1) b _ x t +
          (1 + b) * duhamelDtOp a (b + 1) _ x t|
        ≤ |p * duhamelDtOp a b _ x t - (1 + a) * duhamelDtOp (a + 1) b _ x t| +
            |(1 + b) * duhamelDtOp a (b + 1) _ x t| := abs_add_le _ _
      _ ≤ |p * duhamelDtOp a b _ x t| + |(1 + a) * duhamelDtOp (a + 1) b _ x t| +
            |(1 + b) * duhamelDtOp a (b + 1) _ x t| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = p * |duhamelDtOp a b _ x t| + |1 + a| * |duhamelDtOp (a + 1) b _ x t| +
            |1 + b| * |duhamelDtOp a (b + 1) _ x t| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0]
      _ ≤ p * duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|) x t +
            |1 + a| * duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t +
            |1 + b| * duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left h1_bound hp0.le)
              (mul_le_mul_of_nonneg_left h2_bound (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left h3_bound (abs_nonneg _))
      _ = p * duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 1) * |Vx y s|) x t +
            K_ab * duhamelDtOp a b (fun y s ↦ |V y s| ^ p) x t := by
          dsimp only [K_ab]; ring
  have hW2_nn : 0 ≤ W2 x t := duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity
  have hW3_nn : 0 ≤ W3 x t := duhamelDtOp_nonneg ht.1 fun _ _ _ _ ↦ by positivity
  have h2p_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
  have hcomb :
      p * (2 ^ (p - 1) * W4 x t + 2 ^ (p - 1) * W1 x t + (2 ^ (p - 1) * eps ^ p) * W3 x t +
        (2 ^ (p - 1) * eps ^ (p - 1)) * W5 x t + (2 ^ (p - 1) * eps ^ p) * W2 x t +
        (2 ^ (p - 1) * eps ^ p) * W3 x t) +
        K_ab * (2 ^ p * W1 x t + (2 ^ p * eps ^ p) * W2 x t) ≤
        (p * 2 ^ (p - 1) + K_ab * 2 ^ p) * W1 x t +
          (p * 2 ^ (p - 1) + K_ab) * 2 ^ p * eps ^ p * W2 x t +
          2 * p * 2 ^ (p - 1) * eps ^ p * W3 x t +
          p * 2 ^ (p - 1) * W4 x t +
          p * 2 ^ (p - 1) * eps ^ (p - 1) * W5 x t := by
    have hdiff_eq :
        ((p * 2 ^ (p - 1) + K_ab * 2 ^ p) * W1 x t +
          (p * 2 ^ (p - 1) + K_ab) * 2 ^ p * eps ^ p * W2 x t +
          2 * p * 2 ^ (p - 1) * eps ^ p * W3 x t +
          p * 2 ^ (p - 1) * W4 x t +
          p * 2 ^ (p - 1) * eps ^ (p - 1) * W5 x t) -
        (p * (2 ^ (p - 1) * W4 x t + 2 ^ (p - 1) * W1 x t + (2 ^ (p - 1) * eps ^ p) * W3 x t +
          (2 ^ (p - 1) * eps ^ (p - 1)) * W5 x t + (2 ^ (p - 1) * eps ^ p) * W2 x t +
          (2 ^ (p - 1) * eps ^ p) * W3 x t) +
          K_ab * (2 ^ p * W1 x t + (2 ^ p * eps ^ p) * W2 x t)) =
        p * 2 ^ (p - 1) * ((2 : ℝ) ^ p - 1) * eps ^ p * W2 x t := by ring
    have hterm2_nn : 0 ≤ p * 2 ^ (p - 1) * ((2 : ℝ) ^ p - 1) * eps ^ p * W2 x t :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp0.le h2p1_nn) (sub_nonneg.mpr h2p_ge1))
        hepsp_nn) hW2_nn
    linarith
  exact htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hVprod_dom hp0.le)
    (mul_le_mul_of_nonneg_left hVp_dom hK_ab)).trans hcomb)

/-- Uniform weighted `L^∞` bound `weightedNorm R a T (∂_x U_n) ≤ B₁ * ε^p` for all Picard
iterates when `1 < p`. -/
theorem deriv_picardSeq_weighted_bound {p a b R Mf₁ Mf₂ Mg₀ Mg₁ : ℝ}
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
            weightedNorm R a T (picardSeq p a b eps f g (n + 1) - picardSeq p a b eps f g n) ≤
              (2⁻¹ : ℝ) ^ n * (B₀ * eps ^ p)) ∧
          (∀ n : ℕ,
            weightedNorm R a T
              (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x) ≤ B₁ * eps ^ p) := by
  have hp1 : 1 < p := hp
  have hp0 : 0 < p := by linarith
  have hp_sub1 : 0 < p - 1 := by linarith
  obtain ⟨M_sm0, B₀, hM_sm0, hB₀, hpic0⟩ :=
    picardSeq_bound_and_contraction (p := p) (a := a) (b := b) hp1 hR hMf₁ hMg₀
  obtain ⟨C₁, hC₁, hlem1⟩ := weightedNorm_duhamelDtOp_rpow_le (a := a) (b := b) hp1 hR
  obtain ⟨C₂, hC₂, hlem2⟩ := weightedNorm_duhamelDtOp_mixed_le (a := a) (b := b) hp1 hR
  obtain ⟨C₃, hC₃, hmul⟩ := weightedNorm_duhamelDtOp_rpow_mul_le (a := a) (b := b) hp1 hR
  let C : ℝ := max (max C₁ C₂) C₃
  have hC : 0 < C := lt_of_lt_of_le hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  let M_init : ℝ := Mf₁ + Mf₂ + Mg₀ + Mg₁ + 1
  have hM_init : 0 < M_init := by positivity
  let K_ab : ℝ := |1 + a| + |1 + b|
  have hK_ab : 0 ≤ K_ab := by positivity
  let A_const : ℝ :=
    2 * p * 2 ^ (p - 1) * C * M_init ^ p +
      (p * 2 ^ (p - 1) + K_ab) * 2 ^ p * C * M_init ^ p
  have hA_const : 0 < A_const := by positivity
  let B₁ : ℝ := 4 * A_const + 1
  have hB₁ : 0 < B₁ := by positivity
  let K_lip : ℝ := p * 2 ^ (p - 1)
  have hK_lip : 0 < K_lip := by positivity
  let C_diff : ℝ :=
    p * (p - 1) * 2 ^ (p - 1) * C * (2 * B₀ ^ (p - 1) + 2 * B₁ ^ (p - 1)) * B₀ +
      K_ab * K_lip * C * (2 * B₀ ^ (p - 1)) * B₀ +
      (4 * p * (p - 1) * 2 ^ (p - 1) + 2 * K_ab * K_lip) * C * M_init ^ (p - 1) * B₀
  have hC_diff : 0 < C_diff := by positivity
  let M_sm1 : ℝ :=
    4 * (p * 2 ^ (p - 1) + K_ab * 2 ^ p) * C * B₀ ^ p / B₁
  let M_sm2 : ℝ := 4 * p * 2 ^ (p - 1) * C * B₀ ^ (p - 1)
  let M_sm3 : ℝ := 4 * p * 2 ^ (p - 1) * C * M_init ^ (p - 1)
  let M_sm4 : ℝ := 4 * C_diff / B₁
  let M_sm : ℝ := max M_sm0 (max (max M_sm1 M_sm2) (max M_sm3 M_sm4))
  have hM_sm : 0 < M_sm := lt_of_lt_of_le hM_sm0 (le_max_left _ _)
  refine ⟨M_sm, B₀, B₁, hM_sm, hB₀, hB₁, fun {eps T} heps hT hsm_E hsm_D {f g}
    hf hg hf_supp hg_supp hMf₁_le hMf₂_le hMg₀_le hMg₁_le ↦ ?_⟩
  have hsm0_E : M_sm0 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps _))
      (lifespanWeightE_pos hp1 hR hT.le).le).trans hsm_E
  have hsm0_D : M_sm0 * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps _))
      (lifespanWeightD_pos hR hT.le).le).trans hsm_D
  obtain ⟨hU_bnd, hU_diff⟩ := hpic0 heps hT.le hsm0_E hsm0_D hf.of_succ hg.continuous
    hf_supp hg_supp hMf₁_le hMg₀_le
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
  have hC_ge1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge3 : C₃ ≤ C := le_max_right _ _
  have hepsp_nn : 0 ≤ eps ^ p := Real.rpow_nonneg heps p
  have hepsp1_nn : 0 ≤ eps ^ (p - 1) := Real.rpow_nonneg heps _
  have hUx_bnd : ∀ n : ℕ, weightedNorm R a T (Uxn n) ≤ B₁ * eps ^ p := by
    intro n
    induction n with
    | zero =>
      have h0 : Uxn 0 = (0 : ℝ → ℝ → ℝ) := by
        ext x t
        simp [Uxn, picardSeq_zero]
      rw [h0, weightedNorm_zero]
      exact mul_nonneg hB₁.le hepsp_nn
    | succ n ih =>
      let W1 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ p)
      let W2 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ p)
      let W3 : ℝ → ℝ → ℝ := duhamelDtOp a b (fun y s ↦ |freeWaveDtx f g y s| ^ p)
      let W4 : ℝ → ℝ → ℝ :=
        duhamelDtOp a b (fun y s ↦ |picardSeq p a b eps f g n y s| ^ (p - 1) * |Uxn n y s|)
      let W5 : ℝ → ℝ → ℝ :=
        duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - 1) * |Uxn n y s|)
      have hW1_cont : ContinuousOn (Function.uncurry W1) (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
          (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (fun _ _ ↦ Set.mem_univ _))
      have hW1_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → W1 y s = 0 :=
        fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [(hreg n).2 z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, Real.zero_rpow hp0.ne']
      have hW2_cont : ContinuousOn (Function.uncurry W2) (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfw_cont
            (fun _ _ ↦ Set.mem_univ _))
      have hW2_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → W2 y s = 0 :=
        fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          have hnot : ¬ (max 0 (r - R) ≤ |z| ∧ |z| ≤ r + R) := fun h ↦ by linarith [h.2]
          rw [freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hr.1 hnot,
            abs_zero, Real.zero_rpow hp0.ne']
      have hW3_cont : ContinuousOn (Function.uncurry W3) (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          ((continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp hfwdx_cont
            (fun _ _ ↦ Set.mem_univ _))
      have hW3_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → W3 y s = 0 :=
        fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          have hnot : ¬ (max 0 (r - R) ≤ |z| ∧ |z| ≤ r + R) := fun h ↦ by linarith [h.2]
          rw [freeWaveDtx_eq_zero_of_notMem_strip hf_supp hg_supp hr.1 hnot,
            abs_zero, Real.zero_rpow hp0.ne']
      have hW4_cont : ContinuousOn (Function.uncurry W4) (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp
            (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
            (fun _ _ ↦ Set.mem_univ _)).mul
            (continuous_abs.continuousOn.comp (hdreg n).1 (fun _ _ ↦ Set.mem_univ _)))
      have hW4_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → W4 y s = 0 :=
        fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          rw [(hreg n).2 z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero,
            Real.zero_rpow hp_sub1.ne', zero_mul]
      have hW5_cont : ContinuousOn (Function.uncurry W5) (Set.univ ×ˢ Set.Icc 0 T) :=
        continuousOn_duhamelDtOp hT.le
          (((continuous_abs.rpow_const (fun _ ↦ Or.inr hp_sub1.le)).continuousOn.comp hfw_cont
            (fun _ _ ↦ Set.mem_univ _)).mul
            (continuous_abs.continuousOn.comp (hdreg n).1 (fun _ _ ↦ Set.mem_univ _)))
      have hW5_supp : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → W5 y s = 0 :=
        fun y s hs hy ↦ duhamelDtOp_eq_zero_of_cone_support hs.1 hy fun z r hr hz ↦ by
          dsimp only [Uxn]
          rw [(hdreg n).2 z r ⟨hr.1, hr.2.trans hs.2⟩ hz, abs_zero, mul_zero]
      have hW1_le : weightedNorm R a T W1 ≤ C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ p := by
        have h1 := hlem1 hT.le
          (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (hreg n).2
        have h2 : weightedNorm R a T (picardSeq p a b eps f g n) ^ p ≤ (B₀ * eps ^ p) ^ p :=
          Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd n) hp0.le
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge1 hE_pos.le) h2
          (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
      have hW2_le : weightedNorm R a T W2 ≤ C * M_init ^ p := by
        have h1 := hlem2 hT.le hM_init.le hfw_cont
          (fun y s hs hnot ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfw_le
          (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (hreg n).2 0 zero_le_one
        simp only [Nat.cast_zero, sub_zero, Real.rpow_zero, pow_zero, mul_one] at h1
        dsimp only [W2]
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hM_init.le p))
      have hW3_le : weightedNorm R a T W3 ≤ C * M_init ^ p := by
        have h1 := hlem2 hT.le hM_init.le hfwdx_cont
          (fun y s hs hnot ↦ freeWaveDtx_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfwdx_le
          (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (hreg n).2 0 zero_le_one
        simp only [Nat.cast_zero, sub_zero, Real.rpow_zero, pow_zero, mul_one] at h1
        dsimp only [W3]
        exact h1.trans (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hM_init.le p))
      have hW4_le : weightedNorm R a T W4 ≤
          C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
            weightedNorm R a T (Uxn n) := by
        have h1 := hmul hT.le
          (picardSeq_continuousOn_and_supp hp1 hT.le hf.of_succ hg.continuous hf_supp hg_supp n).1
          (hreg n).2 (hdreg n).1 (hdreg n).2
        have h2 : weightedNorm R a T (picardSeq p a b eps f g n) ^ (p - 1) ≤
            (B₀ * eps ^ p) ^ (p - 1) :=
          Real.rpow_le_rpow (weightedNorm_nonneg R a T _) (hU_bnd n) hp_sub1.le
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge3 hE_pos.le) h2
            (Real.rpow_nonneg (weightedNorm_nonneg R a T _) _) (by positivity))
          (weightedNorm_nonneg R a T _))
      have hW5_le : weightedNorm R a T W5 ≤
          C * M_init ^ (p - 1) * lifespanWeightD a R T * weightedNorm R a T (Uxn n) := by
        have h1 := hlem2 hT.le hM_init.le hfw_cont
          (fun y s hs hnot ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp hs.1 hnot)
          hfw_le (hdreg n).1 (hdreg n).2 1 le_rfl
        simp only [Nat.cast_one, Real.rpow_one, pow_one] at h1
        have h2 : C₂ * M_init ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T (Uxn n)) ≤
            C * M_init ^ (p - 1) * lifespanWeightD a R T * weightedNorm R a T (Uxn n) := by
          have : C₂ * M_init ^ (p - 1) * (lifespanWeightD a R T * weightedNorm R a T (Uxn n)) =
              (C₂ * M_init ^ (p - 1) * lifespanWeightD a R T) *
                weightedNorm R a T (Uxn n) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge2 (Real.rpow_nonneg hM_init.le _)) hD_pos.le)
            (weightedNorm_nonneg R a T _)
        dsimp only [W5, Uxn]
        exact h1.trans h2
      let c1 : ℝ := (p * 2 ^ (p - 1) + K_ab * 2 ^ p)
      let c2 : ℝ := (p * 2 ^ (p - 1) + K_ab) * 2 ^ p * eps ^ p
      let c3 : ℝ := 2 * p * 2 ^ (p - 1) * eps ^ p
      let c4 : ℝ := p * 2 ^ (p - 1)
      let c5 : ℝ := p * 2 ^ (p - 1) * eps ^ (p - 1)
      have hc1_nn : 0 ≤ c1 := by positivity
      have hc2_nn : 0 ≤ c2 := mul_nonneg (by positivity) hepsp_nn
      have hc3_nn : 0 ≤ c3 := mul_nonneg (by positivity) hepsp_nn
      have hc4_nn : 0 ≤ c4 := by positivity
      have hc5_nn : 0 ≤ c5 := mul_nonneg (by positivity) hepsp1_nn
      have hpoint_maj : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
          |Uxn (n + 1) x t| ≤
            c1 * W1 x t + c2 * W2 x t + c3 * W3 x t + c4 * W4 x t + c5 * W5 x t :=
        fun x t ht ↦ deriv_picardSeq_succ_pointwise_bound hp heps hT hf hg hf_supp hg_supp n x ht
      have hbdd1 := bddAbove_weightedNorm_set (a := a) hR hT.le hW1_cont hW1_supp
      have hbdd2 := bddAbove_weightedNorm_set (a := a) hR hT.le hW2_cont hW2_supp
      have hbdd3 := bddAbove_weightedNorm_set (a := a) hR hT.le hW3_cont hW3_supp
      have hbdd4 := bddAbove_weightedNorm_set (a := a) hR hT.le hW4_cont hW4_supp
      have hbdd5 := bddAbove_weightedNorm_set (a := a) hR hT.le hW5_cont hW5_supp
      have hnorm_sum :
          weightedNorm R a T (Uxn (n + 1)) ≤
            c1 * weightedNorm R a T W1 + c2 * weightedNorm R a T W2 +
              c3 * weightedNorm R a T W3 + c4 * weightedNorm R a T W4 +
              c5 * weightedNorm R a T W5 := by
        refine weightedNorm_le
          (add_nonneg
            (add_nonneg
              (add_nonneg (add_nonneg (mul_nonneg hc1_nn (weightedNorm_nonneg R a T W1))
                (mul_nonneg hc2_nn (weightedNorm_nonneg R a T W2)))
                (mul_nonneg hc3_nn (weightedNorm_nonneg R a T W3)))
              (mul_nonneg hc4_nn (weightedNorm_nonneg R a T W4)))
            (mul_nonneg hc5_nn (weightedNorm_nonneg R a T W5))) fun x t ht ↦ ?_
        have hw_pos : 0 < charNormWeight R a x t := charNormWeight_pos hR a x ht.1
        rw [abs_mul, abs_of_pos hw_pos]
        calc
          charNormWeight R a x t * |Uxn (n + 1) x t|
            ≤ charNormWeight R a x t *
                (c1 * W1 x t + c2 * W2 x t + c3 * W3 x t + c4 * W4 x t + c5 * W5 x t) :=
              mul_le_mul_of_nonneg_left (hpoint_maj x t ht) hw_pos.le
          _ = c1 * (charNormWeight R a x t * W1 x t) + c2 * (charNormWeight R a x t * W2 x t) +
                c3 * (charNormWeight R a x t * W3 x t) + c4 * (charNormWeight R a x t * W4 x t) +
                c5 * (charNormWeight R a x t * W5 x t) := by ring
          _ ≤ c1 * |charNormWeight R a x t * W1 x t| + c2 * |charNormWeight R a x t * W2 x t| +
                c3 * |charNormWeight R a x t * W3 x t| + c4 * |charNormWeight R a x t * W4 x t| +
                c5 * |charNormWeight R a x t * W5 x t| :=
              add_le_add (add_le_add (add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left (le_abs_self _) hc1_nn)
                (mul_le_mul_of_nonneg_left (le_abs_self _) hc2_nn))
                (mul_le_mul_of_nonneg_left (le_abs_self _) hc3_nn))
                (mul_le_mul_of_nonneg_left (le_abs_self _) hc4_nn))
                (mul_le_mul_of_nonneg_left (le_abs_self _) hc5_nn)
          _ ≤ c1 * weightedNorm R a T W1 + c2 * weightedNorm R a T W2 +
                c3 * weightedNorm R a T W3 + c4 * weightedNorm R a T W4 +
                c5 * weightedNorm R a T W5 :=
              add_le_add (add_le_add (add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left
                  (abs_mul_charNormWeight_le_weightedNorm hbdd1 x ht) hc1_nn)
                (mul_le_mul_of_nonneg_left
                  (abs_mul_charNormWeight_le_weightedNorm hbdd2 x ht) hc2_nn))
                (mul_le_mul_of_nonneg_left
                  (abs_mul_charNormWeight_le_weightedNorm hbdd3 x ht) hc3_nn))
                (mul_le_mul_of_nonneg_left
                  (abs_mul_charNormWeight_le_weightedNorm hbdd4 x ht) hc4_nn))
                (mul_le_mul_of_nonneg_left
                  (abs_mul_charNormWeight_le_weightedNorm hbdd5 x ht) hc5_nn)
      have hpow_B0 : (B₀ * eps ^ p) ^ p = B₀ ^ p * (eps ^ (p * (p - 1)) * eps ^ p) := by
        rw [Real.mul_rpow hB₀.le hepsp_nn, ← Real.rpow_mul heps]
        have he_eq : eps ^ (p * p) = eps ^ (p * (p - 1)) * eps ^ p := by
          rcases heps.eq_or_lt with rfl | heps_pos
          · simp [hp0.ne', (mul_pos hp0 hp_sub1).ne']
          · rw [← Real.rpow_add heps_pos]
            congr 1; ring
        rw [he_eq]
      have hpow_B0_sub : (B₀ * eps ^ p) ^ (p - 1) = B₀ ^ (p - 1) * eps ^ (p * (p - 1)) := by
        rw [Real.mul_rpow hB₀.le hepsp_nn, ← Real.rpow_mul heps]
      have hsm1_use : M_sm1 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 := by
        have hle : M_sm1 ≤ M_sm :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg heps _)) hE_pos.le).trans hsm_E
      have hsm2_use : M_sm2 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 := by
        have hle : M_sm2 ≤ M_sm :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg heps _)) hE_pos.le).trans hsm_E
      have hsm3_use : M_sm3 * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 := by
        have hle : M_sm3 ≤ M_sm :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg heps _)) hD_pos.le).trans hsm_D
      have ht1 : c1 * weightedNorm R a T W1 ≤ 4⁻¹ * (B₁ * eps ^ p) := by
        calc
          c1 * weightedNorm R a T W1
            ≤ c1 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ p) :=
              mul_le_mul_of_nonneg_left hW1_le hc1_nn
          _ = 4⁻¹ * (M_sm1 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                (B₁ * eps ^ p) := by
              dsimp only [c1, M_sm1]
              rw [hpow_B0]
              field_simp [hB₁.ne']
          _ ≤ 4⁻¹ * 1 * (B₁ * eps ^ p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm1_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * (B₁ * eps ^ p) := by ring
      have ht23 : c2 * weightedNorm R a T W2 + c3 * weightedNorm R a T W3 ≤ A_const * eps ^ p := by
        calc
          c2 * weightedNorm R a T W2 + c3 * weightedNorm R a T W3
            ≤ c2 * (C * M_init ^ p) + c3 * (C * M_init ^ p) :=
              add_le_add (mul_le_mul_of_nonneg_left hW2_le hc2_nn)
                (mul_le_mul_of_nonneg_left hW3_le hc3_nn)
          _ = A_const * eps ^ p := by
              dsimp only [c2, c3, A_const]
              ring
      have ht4 : c4 * weightedNorm R a T W4 ≤ 4⁻¹ * (B₁ * eps ^ p) := by
        calc
          c4 * weightedNorm R a T W4
            ≤ c4 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) *
                weightedNorm R a T (Uxn n)) :=
              mul_le_mul_of_nonneg_left hW4_le hc4_nn
          _ ≤ c4 * (C * lifespanWeightE p a b R T * (B₀ * eps ^ p) ^ (p - 1) * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ih (by positivity)) hc4_nn
          _ = 4⁻¹ * (M_sm2 * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T) *
                (B₁ * eps ^ p) := by
              dsimp only [c4, M_sm2]
              rw [hpow_B0_sub]
              ring
          _ ≤ 4⁻¹ * 1 * (B₁ * eps ^ p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm2_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * (B₁ * eps ^ p) := by ring
      have ht5 : c5 * weightedNorm R a T W5 ≤ 4⁻¹ * (B₁ * eps ^ p) := by
        calc
          c5 * weightedNorm R a T W5
            ≤ c5 * (C * M_init ^ (p - 1) * lifespanWeightD a R T * weightedNorm R a T (Uxn n)) :=
              mul_le_mul_of_nonneg_left hW5_le hc5_nn
          _ ≤ c5 * (C * M_init ^ (p - 1) * lifespanWeightD a R T * (B₁ * eps ^ p)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ih (by positivity)) hc5_nn
          _ = 4⁻¹ * (M_sm3 * eps ^ (p - 1) * lifespanWeightD a R T) * (B₁ * eps ^ p) := by
              dsimp only [c5, M_sm3]
              ring
          _ ≤ 4⁻¹ * 1 * (B₁ * eps ^ p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsm3_use (by norm_num)) (by positivity)
          _ = 4⁻¹ * (B₁ * eps ^ p) := by ring
      have hA_le : A_const * eps ^ p ≤ 4⁻¹ * (B₁ * eps ^ p) := by
        have hB1_quarter : A_const ≤ 4⁻¹ * B₁ := by dsimp only [B₁]; linarith
        calc
          A_const * eps ^ p ≤ (4⁻¹ * B₁) * eps ^ p :=
            mul_le_mul_of_nonneg_right hB1_quarter hepsp_nn
          _ = 4⁻¹ * (B₁ * eps ^ p) := by ring
      linarith
  exact ⟨hU_bnd, hU_diff, hUx_bnd⟩

end SpatialDerivBound

end Papers.arxiv_2211_12295

end
