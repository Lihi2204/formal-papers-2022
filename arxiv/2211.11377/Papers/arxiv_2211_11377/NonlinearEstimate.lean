/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LiZhouBlowup
public import PaperLib.MeasureTheory.Function.OrliczNorm
public import Papers.arxiv_2211_11377.OrliczProfile
public import Papers.arxiv_2211_11377.TestFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Orlicz-Space Nonlinear Estimate for the Damped Compressible Euler Functional

Formalization of Subsection 5.2 (the nonlinear lower bound relating the weighted integral
`∫ Υ_γ(f) ψ dx` to `⟨t⟩^{-(n-1)/2} Υ_γ(∫ f ψ dx)` via Orlicz–Hölder duality, together with the
unified reduction for `γ > 2` and the pressure-remainder comparison) from Ning-An Lai and
Nico Michele Schiavone, *Lifespan estimates for the compressible Euler equations with damping via
Orlicz spaces techniques* (`arXiv:2211.11377v1`,
`20221121_LaiSchiavone.tex`, lines 1953–2143).

## Main declarations

* `Papers.arxiv_2211_11377.effectiveUpsilon`, `effectiveUpsilon_def`, `effectiveUpsilon_zero`,
  `effectiveUpsilon_neg`, `effectiveUpsilon_abs`, `effectiveUpsilon_nonneg`,
  `strictMonoOn_effectiveUpsilon`, `isTwoPowerGrowth_effectiveUpsilon`,
  `effectiveUpsilon_supermultiplicative`, `effectiveUpsilon_le_const_mul_orliczUpsilon`,
  `effectiveUpsilon_le_const_mul_eulerPressureRem`.
* `Papers.arxiv_2211_11377.integral_orliczUpsilon_yzTestPsi_ge`.
* `Papers.arxiv_2211_11377.integral_effectiveUpsilon_yzTestPsi_ge`,
  `Papers.arxiv_2211_11377.integral_eulerPressureRem_yzTestPsi_ge`.

## Source correspondence

* Lines `1953–1967`: `effectiveUpsilon`, `effectiveUpsilon_le_const_mul_orliczUpsilon`,
  `effectiveUpsilon_le_const_mul_eulerPressureRem`.
* `\label{est:nonlin0}`–`\label{est:nonlin2}` (`1968–2120`):
  `integral_orliczUpsilon_yzTestPsi_ge`.
* Unified `γ > 1` and pressure-remainder versions (`1953–1977`):
  `integral_effectiveUpsilon_yzTestPsi_ge`, `integral_eulerPressureRem_yzTestPsi_ge`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_11377

/-! ### 1. Effective Orlicz profile `effectiveUpsilon` covering all `γ > 1` -/

section EffectiveUpsilon

/-- The effective Orlicz profile `Υ_{min(γ, 2)}(p)`, matching `orliczUpsilon γ` for `1 < γ ≤ 2`
and reducing to the quadratic profile `orliczUpsilon 2` for `γ > 2`. -/
def effectiveUpsilon (γ p : ℝ) : ℝ := orliczUpsilon (min γ 2) p

/-- Definitional unfolding of `effectiveUpsilon`. -/
theorem effectiveUpsilon_def (γ p : ℝ) : effectiveUpsilon γ p = orliczUpsilon (min γ 2) p := rfl

/-- Zero value of `effectiveUpsilon`. -/
@[simp, grind =]
theorem effectiveUpsilon_zero (γ : ℝ) : effectiveUpsilon γ 0 = 0 := by simp [effectiveUpsilon_def]

/-- Evenness of `effectiveUpsilon`. -/
@[simp, grind =]
theorem effectiveUpsilon_neg (γ p : ℝ) : effectiveUpsilon γ (-p) = effectiveUpsilon γ p := by
  simp [effectiveUpsilon_def]

/-- Absolute-value invariance of `effectiveUpsilon`. -/
@[simp, grind =]
theorem effectiveUpsilon_abs (γ p : ℝ) : effectiveUpsilon γ |p| = effectiveUpsilon γ p := by
  simp [effectiveUpsilon_def]

/-- Nonnegativity of `effectiveUpsilon γ p` for `γ > 1`. -/
theorem effectiveUpsilon_nonneg {γ : ℝ} (hγ : 1 < γ) (p : ℝ) : 0 ≤ effectiveUpsilon γ p :=
  orliczUpsilon_nonneg (lt_min hγ one_lt_two) p

/-- Strict monotonicity of `effectiveUpsilon γ` on `[0, ∞)` for `γ > 1`. -/
theorem strictMonoOn_effectiveUpsilon {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn (effectiveUpsilon γ) (Ici 0) :=
  strictMonoOn_orliczUpsilon (lt_min hγ one_lt_two)

/-- `effectiveUpsilon γ` satisfies the two-power superlinear growth condition
`ODE.IsTwoPowerGrowth (effectiveUpsilon γ) 1 (min γ 2 - 1)` for every `γ > 1`. -/
theorem isTwoPowerGrowth_effectiveUpsilon {γ : ℝ} (hγ : 1 < γ) :
    ODE.IsTwoPowerGrowth (effectiveUpsilon γ) 1 (min γ 2 - 1) :=
  isTwoPowerGrowth_orliczUpsilon (lt_min hγ one_lt_two)

/-- Supermultiplicativity of `effectiveUpsilon γ` for every `γ > 1`. -/
theorem effectiveUpsilon_supermultiplicative {γ : ℝ} (hγ : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ,
      c * (effectiveUpsilon γ p * effectiveUpsilon γ q) ≤ effectiveUpsilon γ (p * q) :=
  orliczUpsilon_supermultiplicative (lt_min hγ one_lt_two) (min_le_right _ _)

/-- Comparison `effectiveUpsilon γ p ≲ orliczUpsilon γ p` valid for all `γ > 1` and `p : ℝ`. -/
theorem effectiveUpsilon_le_const_mul_orliczUpsilon {γ : ℝ} (hγ : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, c * effectiveUpsilon γ p ≤ orliczUpsilon γ p := by
  obtain ⟨c₁, _, hc₁, _, happrox⟩ := orliczUpsilon_approx hγ
  rcases le_or_gt γ 2 with hγ2 | hγ2
  · refine ⟨1, one_pos, fun p ↦ ?_⟩
    rw [effectiveUpsilon_def, min_eq_left hγ2, one_mul]
  · refine ⟨2 * c₁, by positivity, fun p ↦ ?_⟩
    have h2 : effectiveUpsilon γ p = |p| ^ 2 / 2 := by
      rw [effectiveUpsilon_def, min_eq_right hγ2.le, orliczUpsilon_def, Real.rpow_two]
      ring
    rw [h2]
    have hp := (happrox p).1
    split_ifs at hp with hle
    · linarith
    · push Not at hle
      have hpow : |p| ^ 2 ≤ |p| ^ γ := by
        rw [← Real.rpow_natCast |p| 2]
        exact Real.rpow_le_rpow_of_exponent_le hle.le (by exact_mod_cast hγ2.le)
      calc
        2 * c₁ * (|p| ^ 2 / 2) = c₁ * |p| ^ 2 := by ring
        _ ≤ c₁ * |p| ^ γ := mul_le_mul_of_nonneg_left hpow hc₁.le
        _ ≤ orliczUpsilon γ p := hp

/-- Comparison `effectiveUpsilon γ (ρ - 1) ≲ eulerPressureRem γ (ρ - 1)` for all `γ > 1` and
`ρ ≥ 0`. -/
theorem effectiveUpsilon_le_const_mul_eulerPressureRem {γ : ℝ} (hγ : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      c * effectiveUpsilon γ (ρ - 1) ≤ eulerPressureRem γ (ρ - 1) := by
  obtain ⟨c₁, hc₁, h₁⟩ := effectiveUpsilon_le_const_mul_orliczUpsilon hγ
  obtain ⟨c₂, _, hc₂, _, h₂⟩ := eulerPressureRem_approx_orliczUpsilon hγ
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun ρ hρ ↦ ?_⟩
  calc
    c₂ * c₁ * effectiveUpsilon γ (ρ - 1)
        = c₂ * (c₁ * effectiveUpsilon γ (ρ - 1)) := mul_assoc _ _ _
    _ ≤ c₂ * orliczUpsilon γ (ρ - 1) := mul_le_mul_of_nonneg_left (h₁ (ρ - 1)) hc₂.le
    _ ≤ eulerPressureRem γ (ρ - 1) := (h₂ ρ hρ).1

end EffectiveUpsilon

/-! ### 2. Core Orlicz-space nonlinear estimate for `1 < γ ≤ 2` -/

section CoreNonlinearEstimate

private lemma continuous_yzTestPsi_slice (n : ℕ) (t : ℝ) : Continuous (yzTestPsi n t) :=
  (contDiff_yzTestPsi n).continuous.comp (continuous_const.prodMk continuous_id)

private lemma japaneseBracket_rpow_le_one {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4) ≤ 1 := by
  have hn1 : (0 : ℝ) ≤ (n - 1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hn)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)

private lemma integrable_of_continuous_vanish {n : ℕ} (r : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) (hsupp : ∀ x, r < ‖x‖ → g x = 0) :
    Integrable g volume := by
  refine hg.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt; exact hx (hsupp x hgt)

private lemma exists_memOrlicz_and_luxemburgNorm_le {n : ℕ} {γ κ₀ : ℝ}
    (hγ : 1 < γ) (hκ₀ : 0 < κ₀) :
    ∃ c > 0, ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (kv : ℝ), 0 < kv →
      AEStronglyMeasurable v volume →
      Integrable (fun x ↦ orliczUpsilon γ (‖v x‖ / kv)) volume →
      ∫ x, orliczUpsilon γ (‖v x‖ / kv) ∂volume ≤ κ₀ →
      MemOrlicz (toYoungFunction (orliczUpsilon γ)) v volume ∧
      luxemburgNorm (orliczUpsilon γ) v volume ≤ c * kv := by
  have hint0 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦
      orliczUpsilon γ (‖(0 : ℝ)‖ / (1 : ℝ))) volume := by simp
  have hmod0 : ∫ _ : EuclideanSpace ℝ (Fin n),
      orliczUpsilon γ (‖(0 : ℝ)‖ / (1 : ℝ)) ∂volume ≤ κ₀ := by simpa using hκ₀.le
  obtain ⟨c, hc, hmain, _⟩ := memOrlicz_and_luxemburgNorm_le_of_integral_orliczUpsilon_le
    (α := EuclideanSpace ℝ (Fin n)) (E := ℝ) (μ := volume) hγ one_pos hκ₀
    (u := fun _ ↦ (0 : ℝ)) aestronglyMeasurable_const hint0 hmod0
  exact ⟨c, hc, hmain⟩

private lemma yzTestPsi_factor_bound {n : ℕ} (hn : 0 < n) {γ R : ℝ}
    (hγ1 : 1 < γ) (hR : 0 < R) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R + t →
      yzTestPsi n t x ≤
        C₁ * (yzTestPsi n t x) ^ (1 - (2 / γ) / 2) *
          nFunctionInv (orliczUpsilon γ) ((yzTestPsi n t x) ^ (2 / γ)) := by
  set α : ℝ := 2 / γ; have hα_pos : 0 < α := div_pos two_pos (zero_lt_one.trans hγ1)
  obtain ⟨Cψ, hCψ, hpsi_bd⟩ := yzTestPsi_le_japaneseBracket hn hR
  set Bα : ℝ := Cψ ^ α; have hBα : 0 < Bα := Real.rpow_pos_of_pos hCψ α
  obtain ⟨_, c₂, _, hc₂, hinv_c⟩ := nFunctionInv_nComplement_orliczUpsilon_approx_Icc hγ1 hBα
  have hΦ := isNFunction_orliczUpsilon hγ1
  refine ⟨c₂, hc₂, fun t ht x hx ↦ ?_⟩
  set ψ : ℝ := yzTestPsi n t x; have hψ_pos : 0 < ψ := yzTestPsi_pos hn t x
  have hψ_le : ψ ≤ Cψ :=
    (hpsi_bd t ht x hx).trans (mul_le_of_le_one_right hCψ.le (japaneseBracket_rpow_le_one hn t))
  have hψα_mem : ψ ^ α ∈ Icc (0 : ℝ) Bα :=
    ⟨(Real.rpow_pos_of_pos hψ_pos α).le, Real.rpow_le_rpow hψ_pos.le hψ_le hα_pos.le⟩
  have hkr := (hΦ.nFunctionInv_mul_nComplement_bounds hψα_mem.1).1
  have hcompl_le : nFunctionInv (MeasureTheory.nComplement (orliczUpsilon γ)) (ψ ^ α) ≤
      c₂ * ψ ^ (α / 2) :=
    (hinv_c (ψ ^ α) hψα_mem).2.trans_eq (by rw [← Real.rpow_mul hψ_pos.le]; congr 2; ring)
  calc
    ψ = ψ ^ (1 - α) * ψ ^ α := by
      rw [← Real.rpow_add hψ_pos, show (1 - α) + α = 1 by ring, Real.rpow_one]
    _ ≤ ψ ^ (1 - α) *
          (nFunctionInv (orliczUpsilon γ) (ψ ^ α) *
            nFunctionInv (MeasureTheory.nComplement (orliczUpsilon γ)) (ψ ^ α)) :=
      mul_le_mul_of_nonneg_left hkr (Real.rpow_pos_of_pos hψ_pos _).le
    _ = (ψ ^ (1 - α) * nFunctionInv (MeasureTheory.nComplement (orliczUpsilon γ)) (ψ ^ α)) *
          nFunctionInv (orliczUpsilon γ) (ψ ^ α) := by ring
    _ ≤ (ψ ^ (1 - α) * (c₂ * ψ ^ (α / 2))) * nFunctionInv (orliczUpsilon γ) (ψ ^ α) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcompl_le (Real.rpow_pos_of_pos hψ_pos _).le)
        (hΦ.nFunctionInv_nonneg _)
    _ = c₂ * ψ ^ (1 - α / 2) * nFunctionInv (orliczUpsilon γ) (ψ ^ α) := by
      rw [show ψ ^ (1 - α) * (c₂ * ψ ^ (α / 2)) = c₂ * (ψ ^ (1 - α) * ψ ^ (α / 2)) by ring,
        ← Real.rpow_add hψ_pos, show (1 - α) + α / 2 = 1 - α / 2 by ring]

private lemma yzTestPsi_dual_luxemburgNorm_bound {n : ℕ} (hn : 0 < n) {γ R : ℝ}
    (hγ1 : 1 < γ) (hR : 0 < R) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ t : ℝ, 0 ≤ t →
      let Bt := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t)
      let gt := Bt.indicator (fun x ↦ (yzTestPsi n t x) ^ (1 - (2 / γ) / 2))
      MemOrlicz (toYoungFunction (MeasureTheory.nComplement (orliczUpsilon γ))) gt volume ∧
      luxemburgNorm (MeasureTheory.nComplement (orliczUpsilon γ)) gt volume ≤
        Cg * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * ((2 / γ) / 2)) := by
  set α : ℝ := 2 / γ; set γ' : ℝ := γ / (γ - 1)
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hα_lt : α < 2 := (div_lt_iff₀ hγ0).mpr (by linarith)
  have h2α_pos : 0 < 2 - α := sub_pos.mpr hα_lt; have h1α2_pos : 0 < 1 - α / 2 := by linarith
  have hγ' : 1 < γ' := (one_lt_div (sub_pos.mpr hγ1)).mpr (by linarith)
  have hcompl_eq : MeasureTheory.nComplement (orliczUpsilon γ) = orliczUpsilon γ' :=
    funext (orliczUpsilon_nComplement hγ1)
  obtain ⟨Cψ, hCψ, hpsi_bd⟩ := yzTestPsi_le_japaneseBracket hn hR
  obtain ⟨_, a₂, _, ha₂, hball_bd⟩ := integral_ball_yzTestPsi_rpow_approx hn hR h2α_pos
  set Bg : ℝ := Cψ ^ (1 - α / 2); have hBg : 0 < Bg := Real.rpow_pos_of_pos hCψ _
  obtain ⟨_, cu₂, _, hcu₂, hu_approx⟩ := orliczUpsilon_approx_Icc (B := Bg) hγ'
  obtain ⟨Cg, hCg, hlux⟩ := exists_memOrlicz_and_luxemburgNorm_le (n := n) hγ' (mul_pos hcu₂ ha₂)
  refine ⟨Cg, hCg, fun t ht ↦ ?_⟩
  dsimp only; rw [hcompl_eq]
  set Bt := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t)
  set gt : EuclideanSpace ℝ (Fin n) → ℝ :=
    Bt.indicator (fun x ↦ (yzTestPsi n t x) ^ (1 - α / 2))
  set st : ℝ := (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (α / 2))
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hst_pos : 0 < st := Real.rpow_pos_of_pos h1t2 _
  have hcont_pow : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (yzTestPsi n t x) ^ (1 - α / 2)) :=
    (continuous_yzTestPsi_slice n t).rpow_const fun x ↦ Or.inl (yzTestPsi_pos hn t x).ne'
  have hgt_asm : AEStronglyMeasurable gt volume :=
    (hcont_pow.measurable.indicator measurableSet_closedBall).aestronglyMeasurable
  have hmod_eq : (fun x ↦ orliczUpsilon γ' (‖gt x‖ / st)) =
      Bt.indicator (fun x ↦ orliczUpsilon γ' ((yzTestPsi n t x) ^ (1 - α / 2) / st)) := by
    ext x; by_cases hx : x ∈ Bt
    · simp only [gt, Set.indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_pos_of_pos (yzTestPsi_pos hn t x) _).le]
    · simp [gt, hx]
  have hmod_int_on :
      IntegrableOn (fun x ↦ orliczUpsilon γ' ((yzTestPsi n t x) ^ (1 - α / 2) / st)) Bt volume :=
    ((isNFunction_orliczUpsilon hγ').continuous.comp
      (hcont_pow.div_const st)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (R + t))
  have hmod_int : Integrable (fun x ↦ orliczUpsilon γ' (‖gt x‖ / st)) volume :=
    hmod_eq ▸ hmod_int_on.integrable_indicator measurableSet_closedBall
  have hmod_le : ∫ x, orliczUpsilon γ' (‖gt x‖ / st) ∂volume ≤ cu₂ * a₂ := by
    rw [hmod_eq, MeasureTheory.integral_indicator measurableSet_closedBall]
    have hrhs_int_on : IntegrableOn (fun x ↦ (cu₂ / st ^ 2) * (yzTestPsi n t x) ^ (2 - α))
        Bt volume :=
      (continuous_const.mul ((continuous_yzTestPsi_slice n t).rpow_const fun x ↦
        Or.inl (yzTestPsi_pos hn t x).ne')).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (R + t))
    have hpt : ∀ x ∈ Bt, orliczUpsilon γ' ((yzTestPsi n t x) ^ (1 - α / 2) / st) ≤
        (cu₂ / st ^ 2) * (yzTestPsi n t x) ^ (2 - α) := fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx
      set ψ : ℝ := yzTestPsi n t x; have hψ_pos : 0 < ψ := yzTestPsi_pos hn t x
      have hratio_le : |ψ ^ (1 - α / 2) / st| ≤ Bg := by
        rw [abs_of_nonneg (div_nonneg (Real.rpow_pos_of_pos hψ_pos _).le hst_pos.le)]
        have hpow : ψ ^ (1 - α / 2) ≤
            Bg * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4 * (1 - α / 2)) :=
          (Real.rpow_le_rpow hψ_pos.le (hpsi_bd t ht x hx) h1α2_pos.le).trans_eq <| by
            rw [Real.mul_rpow hCψ.le (Real.rpow_pos_of_pos h1t2 _).le, ← Real.rpow_mul h1t2.le]
        have hdiv : (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4 * (1 - α / 2)) / st =
            (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4) := by
          dsimp [st]; rw [← Real.rpow_sub h1t2]; congr 1; ring
        calc
          ψ ^ (1 - α / 2) / st
              ≤ Bg * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4 * (1 - α / 2)) / st :=
            div_le_div_of_nonneg_right hpow hst_pos.le
          _ = Bg * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4) := by rw [mul_div_assoc, hdiv]
          _ ≤ Bg := mul_le_of_le_one_right hBg.le (japaneseBracket_rpow_le_one hn t)
      refine (hu_approx _ hratio_le).2.trans_eq ?_
      rw [sq_abs, div_pow, ← Real.rpow_natCast (ψ ^ (1 - α / 2)) 2, ← Real.rpow_mul hψ_pos.le,
        show (1 - α / 2) * (2 : ℕ) = 2 - α by push_cast; ring]; ring
    have hst_sq : st ^ 2 = (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - (2 - α))) := by
      dsimp [st]; rw [← Real.rpow_natCast ((1 + t ^ 2) ^ _) 2, ← Real.rpow_mul h1t2.le]
      congr 1; push_cast; ring
    calc
      ∫ x in Bt, orliczUpsilon γ' ((yzTestPsi n t x) ^ (1 - α / 2) / st)
          ≤ ∫ x in Bt, (cu₂ / st ^ 2) * (yzTestPsi n t x) ^ (2 - α) :=
        setIntegral_mono_on hmod_int_on hrhs_int_on measurableSet_closedBall hpt
      _ = (cu₂ / st ^ 2) * ∫ x in Bt, (yzTestPsi n t x) ^ (2 - α) := integral_const_mul _ _
      _ ≤ (cu₂ / st ^ 2) * (a₂ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (2 - (2 - α)))) :=
        mul_le_mul_of_nonneg_left (hball_bd t ht).2 (by positivity)
      _ = cu₂ * a₂ := by rw [hst_sq]; field_simp [(Real.rpow_pos_of_pos h1t2 _).ne']
  exact hlux gt st hst_pos hgt_asm hmod_int hmod_le

private lemma orliczXi_weight_bound {n : ℕ} (hn : 0 < n) {γ R : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hR : 0 < R) :
    ∃ Cξ : ℝ, 0 < Cξ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R + t →
      orliczXi γ ((1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * ((2 / γ) / 2)) *
          nFunctionInv (orliczUpsilon γ) ((yzTestPsi n t x) ^ (2 / γ))) ≤
        Cξ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * yzTestPsi n t x := by
  set α : ℝ := 2 / γ; have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hα_pos : 0 < α := div_pos two_pos hγ0
  obtain ⟨Cψ, hCψ, hpsi_bd⟩ := yzTestPsi_le_japaneseBracket hn hR
  set Bα : ℝ := Cψ ^ α; have hBα : 0 < Bα := Real.rpow_pos_of_pos hCψ α
  obtain ⟨_, cinv, _, hcinv, hinv_bd⟩ := nFunctionInv_orliczUpsilon_approx_Icc hγ1 hBα
  obtain ⟨_, cxi, _, hcxi, hxi_bd⟩ := orliczXi_approx hγ1
  set MΨ : ℝ := max 1 (cinv * Cψ ^ (α / 2)); have hMΨ1 : 1 ≤ MΨ := le_max_left _ _
  have hMΨ_pos : 0 < MΨ := zero_lt_one.trans_le hMΨ1
  set Cξ : ℝ := cxi * MΨ ^ (2 - γ) * cinv ^ γ; have hΦ := isNFunction_orliczUpsilon hγ1
  refine ⟨Cξ, by positivity, fun t ht x hx ↦ ?_⟩
  set ψ : ℝ := yzTestPsi n t x; set st : ℝ := (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (α / 2))
  set Ψx : ℝ := st * nFunctionInv (orliczUpsilon γ) (ψ ^ α)
  have hψ_pos : 0 < ψ := yzTestPsi_pos hn t x; have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hst_pos : 0 < st := Real.rpow_pos_of_pos h1t2 _
  have hΨ_nn : 0 ≤ Ψx := mul_nonneg hst_pos.le (hΦ.nFunctionInv_nonneg _)
  have hψα_mem : ψ ^ α ∈ Icc (0 : ℝ) Bα :=
    ⟨(Real.rpow_pos_of_pos hψ_pos α).le, Real.rpow_le_rpow hψ_pos.le
      ((hpsi_bd t ht x hx).trans (mul_le_of_le_one_right hCψ.le
        (japaneseBracket_rpow_le_one hn t))) hα_pos.le⟩
  have hinv_le : nFunctionInv (orliczUpsilon γ) (ψ ^ α) ≤ cinv * ψ ^ (α / 2) :=
    (hinv_bd (ψ ^ α) hψα_mem).2.trans_eq (by rw [← Real.rpow_mul hψ_pos.le]; congr 2; ring)
  have hΨ_le_pow : Ψx ≤ cinv * st * ψ ^ (α / 2) :=
    (mul_le_mul_of_nonneg_left hinv_le hst_pos.le).trans_eq (by ring)
  have hΨ_le_M : Ψx ≤ MΨ := by
    have hpow : ψ ^ (α / 2) ≤ Cψ ^ (α / 2) * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4 * (α / 2)) :=
      (Real.rpow_le_rpow hψ_pos.le (hpsi_bd t ht x hx) (by positivity)).trans_eq <| by
        rw [Real.mul_rpow hCψ.le (Real.rpow_pos_of_pos h1t2 _).le, ← Real.rpow_mul h1t2.le]
    have hstψ : st * ψ ^ (α / 2) ≤ Cψ ^ (α / 2) :=
      (mul_le_mul_of_nonneg_left hpow hst_pos.le).trans_eq <| by
        rw [show st * (Cψ ^ (α / 2) * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4 * (α / 2))) =
          Cψ ^ (α / 2) * (st * (1 + t ^ 2) ^ (-(n - 1 : ℝ) / 4 * (α / 2))) by ring]
        dsimp [st]; rw [← Real.rpow_add h1t2,
          show (n - 1 : ℝ) / 4 * (α / 2) + -(n - 1 : ℝ) / 4 * (α / 2) = 0 by ring,
          Real.rpow_zero, mul_one]
    exact (by linarith [hΨ_le_pow] : Ψx ≤ cinv * (st * ψ ^ (α / 2))).trans
      ((mul_le_mul_of_nonneg_left hstψ hcinv.le).trans (le_max_right _ _))
  have hxi_le_rpow : orliczXi γ Ψx ≤ cxi * MΨ ^ (2 - γ) * Ψx ^ γ := by
    have hxi := (hxi_bd Ψx).2; rw [abs_of_nonneg hΨ_nn] at hxi
    refine hxi.trans ?_; split_ifs with h1
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.rpow_nonneg hΨ_nn _) (Real.one_le_rpow hMΨ1 (by linarith)))
        hcxi.le
    · push Not at h1; have hΨ_pos : 0 < Ψx := zero_lt_one.trans h1
      have hsq : Ψx ^ (2 : ℕ) = Ψx ^ (2 - γ) * Ψx ^ γ := by
        rw [← Real.rpow_natCast Ψx 2, ← Real.rpow_add hΨ_pos]; congr 1; push_cast; ring
      rw [hsq, mul_assoc]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΨ_pos.le hΨ_le_M (by linarith))
          (Real.rpow_nonneg hΨ_nn _)) hcxi.le
  have hΨγ : Ψx ^ γ ≤ cinv ^ γ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * ψ :=
    (Real.rpow_le_rpow hΨ_nn hΨ_le_pow hγ0.le).trans_eq <| by
      rw [Real.mul_rpow (mul_nonneg hcinv.le hst_pos.le) (Real.rpow_pos_of_pos hψ_pos _).le,
        Real.mul_rpow hcinv.le hst_pos.le, ← Real.rpow_mul hψ_pos.le,
        show α / 2 * γ = 1 by dsimp [α]; field_simp [hγ0.ne'], Real.rpow_one]
      dsimp [st]; rw [← Real.rpow_mul h1t2.le,
        show (n - 1 : ℝ) / 4 * (α / 2) * γ = (n - 1 : ℝ) / 4 by dsimp [α]; field_simp [hγ0.ne']]
  calc
    orliczXi γ Ψx ≤ cxi * MΨ ^ (2 - γ) * Ψx ^ γ := hxi_le_rpow
    _ ≤ cxi * MΨ ^ (2 - γ) * (cinv ^ γ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * ψ) :=
      mul_le_mul_of_nonneg_left hΨγ (by positivity)
    _ = Cξ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * ψ := by dsimp [Cξ]; ring

/-- Core Orlicz-space nonlinear lower bound for `1 < γ ≤ 2`, `n ≥ 1`, and `R > 0`:
for every `t ≥ 0` and every continuous compactly supported function `f` vanishing for
`‖x‖ > R + t`,
`c * (1 + t ^ 2) ^ (-((n - 1) / 4)) * Υ_γ(∫ f ψ) ≤ ∫ Υ_γ(f) ψ`. -/
theorem integral_orliczUpsilon_yzTestPsi_ge {n : ℕ} (hn : 0 < n) {γ R : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous f → (∀ x, R + t < ‖x‖ → f x = 0) →
      c * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
          orliczUpsilon γ (∫ x : EuclideanSpace ℝ (Fin n), f x * yzTestPsi n t x) ≤
        ∫ x : EuclideanSpace ℝ (Fin n), orliczUpsilon γ (f x) * yzTestPsi n t x := by
  set α : ℝ := 2 / γ; have hΦ := isNFunction_orliczUpsilon hγ1
  obtain ⟨C₁, hC₁, hfactor⟩ := yzTestPsi_factor_bound hn hγ1 hR
  obtain ⟨Cg, hCg, hdual⟩ := yzTestPsi_dual_luxemburgNorm_bound hn hγ1 hR
  obtain ⟨Cξ, hCξ, hxi_wt⟩ := orliczXi_weight_bound hn hγ1 hγ2 hR
  obtain ⟨dmix, hdmix, hmix⟩ := orliczUpsilon_mixed_submultiplicative hγ1 hγ2
  obtain ⟨dxi, hdxi, hxsub⟩ := orliczXi_submultiplicative hγ1 hγ2
  set Cmod : ℝ := dmix * dxi * Cξ; have hCmod : 0 < Cmod := by positivity
  obtain ⟨clux, hclux, hlux⟩ := exists_memOrlicz_and_luxemburgNorm_le (n := n) hγ1 hCmod
  set Cstar : ℝ := 2 * C₁ * clux * Cg; have hCstar : 0 < Cstar := by positivity
  have hxi_Cstar_pos : 0 < orliczXi γ Cstar := by
    simp only [orliczXi_def, hCstar.ne', ↓reduceIte]
    exact inv_pos.mpr (orliczUpsilon_pos hγ1 (inv_ne_zero hCstar.ne'))
  set c : ℝ := (dmix * orliczXi γ Cstar)⁻¹
  refine ⟨c, by positivity, fun t ht f hf hsupp ↦ ?_⟩
  set Jt : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), orliczUpsilon γ (f x) * yzTestPsi n t x
  have hpsi_cont : Continuous (yzTestPsi n t) := continuous_yzTestPsi_slice n t
  have hJ_int : Integrable (fun x ↦ orliczUpsilon γ (f x) * yzTestPsi n t x) volume :=
    integrable_of_continuous_vanish (R + t) ((hΦ.continuous.comp hf).mul hpsi_cont)
      fun x hx ↦ by simp [hsupp x hx]
  have hJ_nn : 0 ≤ Jt := integral_nonneg fun x ↦
    mul_nonneg (orliczUpsilon_nonneg hγ1 _) (yzTestPsi_pos hn t x).le
  rcases hJ_nn.eq_or_lt with hJ0 | hJ_pos
  · have hae : (fun x ↦ orliczUpsilon γ (f x) * yzTestPsi n t x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x ↦ mul_nonneg (orliczUpsilon_nonneg hγ1 _) (yzTestPsi_pos hn t x).le) hJ_int).mp
        hJ0.symm
    have hfae : (fun x ↦ f x * yzTestPsi n t x) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      simp [hΦ.eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_right (yzTestPsi_pos hn t x).ne')]
    rw [integral_eq_zero_of_ae hfae, orliczUpsilon_zero, mul_zero, ← hJ0]
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  set st : ℝ := (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4 * (α / 2))
  have hst_pos : 0 < st := Real.rpow_pos_of_pos h1t2 _
  set At : ℝ := (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * Jt
  have hAt_pos : 0 < At := mul_pos (Real.rpow_pos_of_pos h1t2 _) hJ_pos
  set k : ℝ := nFunctionInv (orliczUpsilon γ) At
  have hk_pos : 0 < k := by
    simpa [nFunctionInv_zero] using
      hΦ.strictMonoOn_nFunctionInv Set.self_mem_Ici hAt_pos.le hAt_pos
  have hup_k : orliczUpsilon γ k = At := hΦ.apply_nFunctionInv hAt_pos.le
  have hxi_kinv : orliczXi γ k⁻¹ = At⁻¹ := by
    simp only [orliczXi_def, inv_ne_zero hk_pos.ne', ↓reduceIte, inv_inv, hup_k]
  set Bt := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + t)
  set gt : EuclideanSpace ℝ (Fin n) → ℝ :=
    Bt.indicator (fun x ↦ (yzTestPsi n t x) ^ (1 - α / 2))
  set Ψt : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ st * nFunctionInv (orliczUpsilon γ) ((yzTestPsi n t x) ^ α)
  set ht_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ |f x| * nFunctionInv (orliczUpsilon γ) ((yzTestPsi n t x) ^ α)
  set Ft : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |f x| * Ψt x
  have hFt_cont : Continuous Ft := hf.abs.mul <| continuous_const.mul <|
    hΦ.continuous_nFunctionInv.comp <| hpsi_cont.rpow_const fun x ↦
      Or.inl (yzTestPsi_pos hn t x).ne'
  have hFt_mod_int : Integrable (fun x ↦ orliczUpsilon γ (‖Ft x‖ / k)) volume :=
    integrable_of_continuous_vanish (R + t) (hΦ.continuous.comp (hFt_cont.norm.div_const k))
      fun x hx ↦ by simp [Ft, hsupp x hx]
  have hFt_pt : ∀ x, orliczUpsilon γ (‖Ft x‖ / k) ≤
      (Cmod * Jt⁻¹) * (orliczUpsilon γ (f x) * yzTestPsi n t x) := fun x ↦ by
    by_cases hx : ‖x‖ ≤ R + t
    · have hΨ_nn : 0 ≤ Ψt x := mul_nonneg hst_pos.le (hΦ.nFunctionInv_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hΨ_nn), div_eq_mul_inv, mul_assoc]
      have h1 := hmix |f x| (Ψt x * k⁻¹); rw [orliczUpsilon_abs] at h1
      have h2 := hxsub (Ψt x) k⁻¹; rw [hxi_kinv] at h2
      have hAt_cancel : (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * At⁻¹ = Jt⁻¹ := by
        dsimp [At]; field_simp [(Real.rpow_pos_of_pos h1t2 _).ne', hJ_pos.ne']
      calc
        orliczUpsilon γ (|f x| * (Ψt x * k⁻¹))
            ≤ dmix * (orliczUpsilon γ (f x) * orliczXi γ (Ψt x * k⁻¹)) := h1
        _ ≤ dmix * (orliczUpsilon γ (f x) * (dxi * (orliczXi γ (Ψt x) * At⁻¹))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (orliczUpsilon_nonneg hγ1 _)) hdmix.le
        _ ≤ dmix * (orliczUpsilon γ (f x) *
              (dxi * (Cξ * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * yzTestPsi n t x * At⁻¹))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hxi_wt t ht x hx) (inv_pos.mpr hAt_pos).le) hdxi.le)
              (orliczUpsilon_nonneg hγ1 _)) hdmix.le
        _ = Cmod * ((1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) * At⁻¹) *
              (orliczUpsilon γ (f x) * yzTestPsi n t x) := by dsimp [Cmod]; ring
        _ = (Cmod * Jt⁻¹) * (orliczUpsilon γ (f x) * yzTestPsi n t x) := by rw [hAt_cancel]
    · push Not at hx; simp [Ft, hsupp x hx]
  have hFt_mod_le : ∫ x, orliczUpsilon γ (‖Ft x‖ / k) ∂volume ≤ Cmod := by
    calc
      ∫ x, orliczUpsilon γ (‖Ft x‖ / k) ∂volume
          ≤ ∫ x, (Cmod * Jt⁻¹) * (orliczUpsilon γ (f x) * yzTestPsi n t x) ∂volume :=
        integral_mono hFt_mod_int (hJ_int.const_mul _) hFt_pt
      _ = (Cmod * Jt⁻¹) * Jt := integral_const_mul _ _
      _ = Cmod := by field_simp [hJ_pos.ne']
  obtain ⟨hFt_mem, hFt_lux⟩ :=
    hlux Ft k hk_pos hFt_cont.aestronglyMeasurable hFt_mod_int hFt_mod_le
  obtain ⟨hgt_mem, hgt_lux⟩ := hdual t ht
  have hht_eq : ht_fn = st⁻¹ • Ft := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, ht_fn, Ft, Ψt]; field_simp [hst_pos.ne']
  have hht_mem : MemOrlicz (toYoungFunction (orliczUpsilon γ)) ht_fn volume :=
    hht_eq ▸ hFt_mem.const_smul hΦ.isYoungFunction st⁻¹
  have hht_lux : luxemburgNorm (orliczUpsilon γ) ht_fn volume ≤ clux * k * st⁻¹ := by
    rw [hht_eq, luxemburgNorm_const_smul hΦ st⁻¹ Ft volume,
      Real.norm_of_nonneg (inv_pos.mpr hst_pos).le]
    exact (mul_le_mul_of_nonneg_left hFt_lux (inv_pos.mpr hst_pos).le).trans_eq (by ring)
  have hht_nn : ∀ x, 0 ≤ ht_fn x := fun x ↦
    mul_nonneg (abs_nonneg (f x)) (hΦ.nFunctionInv_nonneg _)
  have hprod_int : Integrable (fun x ↦ ‖ht_fn x‖ * ‖gt x‖) volume := by
    have heq : (fun x ↦ ‖ht_fn x‖ * ‖gt x‖) =
        Bt.indicator (fun x ↦ ht_fn x * (yzTestPsi n t x) ^ (1 - α / 2)) := by
      ext x; by_cases hx : x ∈ Bt
      · simp only [gt, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hht_nn x),
          abs_of_nonneg (Real.rpow_pos_of_pos (yzTestPsi_pos hn t x) _).le]
      · simp [gt, hx]
    have hcont_in : Continuous (fun x ↦ ht_fn x * (yzTestPsi n t x) ^ (1 - α / 2)) :=
      (hf.abs.mul (hΦ.continuous_nFunctionInv.comp
        (hpsi_cont.rpow_const fun x ↦ Or.inl (yzTestPsi_pos hn t x).ne'))).mul
        (hpsi_cont.rpow_const fun x ↦ Or.inl (yzTestPsi_pos hn t x).ne')
    exact heq ▸ (hcont_in.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (R + t))).integrable_indicator measurableSet_closedBall
  have hfpsi_int : Integrable (fun x ↦ |f x| * yzTestPsi n t x) volume :=
    integrable_of_continuous_vanish (R + t) (hf.abs.mul hpsi_cont) fun x hx ↦ by simp [hsupp x hx]
  have hF_abs_le : |∫ x, f x * yzTestPsi n t x| ≤ Cstar * k := by
    have hpt_fac : ∀ x, |f x| * yzTestPsi n t x ≤ C₁ * (‖ht_fn x‖ * ‖gt x‖) := fun x ↦ by
      by_cases hx : ‖x‖ ≤ R + t
      · have hmem : x ∈ Bt := mem_closedBall_zero_iff.mpr hx
        simp only [gt, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (hht_nn x),
          abs_of_nonneg (Real.rpow_pos_of_pos (yzTestPsi_pos hn t x) _).le]
        exact (mul_le_mul_of_nonneg_left (hfactor t ht x hx) (abs_nonneg _)).trans_eq
          (by dsimp [ht_fn]; ring)
      · push Not at hx; simp [hsupp x hx, ht_fn]
    have h1 : |∫ x, f x * yzTestPsi n t x| ≤ ∫ x, |f x| * yzTestPsi n t x :=
      (abs_integral_le_integral_abs (f := fun x ↦ f x * yzTestPsi n t x)).trans_eq <|
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [abs_mul, abs_of_pos (yzTestPsi_pos hn t x)])
    calc
      |∫ x, f x * yzTestPsi n t x| ≤ ∫ x, |f x| * yzTestPsi n t x := h1
      _ ≤ ∫ x, C₁ * (‖ht_fn x‖ * ‖gt x‖) :=
        integral_mono hfpsi_int (hprod_int.const_mul C₁) hpt_fac
      _ = C₁ * ∫ x, ‖ht_fn x‖ * ‖gt x‖ := integral_const_mul _ _
      _ ≤ C₁ * (2 * luxemburgNorm (orliczUpsilon γ) ht_fn volume *
            luxemburgNorm (MeasureTheory.nComplement (orliczUpsilon γ)) gt volume) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_mul_le_two_mul_luxemburgNorm hΦ hht_mem hgt_mem) hC₁.le
      _ ≤ C₁ * (2 * (clux * k * st⁻¹) * (Cg * st)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hht_lux zero_le_two) hgt_lux
            (luxemburgNorm_nonneg _ _ _) (by positivity)) hC₁.le
      _ = Cstar * k := by dsimp [Cstar]; field_simp [hst_pos.ne']
  set Fval : ℝ := ∫ x, f x * yzTestPsi n t x
  have hup_div : orliczUpsilon γ (|Fval| / Cstar) ≤ At :=
    hup_k ▸ (strictMonoOn_orliczUpsilon hγ1).monotoneOn
      (div_nonneg (abs_nonneg _) hCstar.le) hk_pos.le
      ((div_le_iff₀ hCstar).mpr (by linarith [hF_abs_le]))
  have hup_F : orliczUpsilon γ Fval ≤ dmix * orliczXi γ Cstar * At := by
    have hmul := hmix (|Fval| / Cstar) Cstar
    rw [div_mul_cancel₀ _ hCstar.ne', orliczUpsilon_abs] at hmul
    exact hmul.trans <| (by ring : dmix * (orliczUpsilon γ (|Fval| / Cstar) * orliczXi γ Cstar) =
      dmix * orliczXi γ Cstar * orliczUpsilon γ (|Fval| / Cstar)) ▸
      mul_le_mul_of_nonneg_left hup_div (by positivity)
  have hpow_cancel :
      (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add h1t2, neg_add_cancel, Real.rpow_zero]
  calc
    c * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * orliczUpsilon γ Fval
        ≤ c * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (dmix * orliczXi γ Cstar * At) :=
      mul_le_mul_of_nonneg_left hup_F (by positivity)
    _ = (c * (dmix * orliczXi γ Cstar)) *
          ((1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * (1 + t ^ 2) ^ ((n - 1 : ℝ) / 4)) * Jt := by
      dsimp [At]; ring
    _ = Jt := by
      rw [hpow_cancel, mul_one]; dsimp [c]
      rw [inv_mul_cancel₀ (mul_pos hdmix hxi_Cstar_pos).ne', one_mul]

end CoreNonlinearEstimate

/-! ### 3. Unified nonlinear estimates for all `γ > 1` -/

section UnifiedNonlinearEstimate

/-- Unified Orlicz-space nonlinear lower bound for every `γ > 1` (covering both `1 < γ ≤ 2` and
`γ > 2`):
`c * (1 + t ^ 2) ^ (-((n - 1) / 4)) * effectiveUpsilon γ (∫ f ψ) ≤ ∫ Υ_γ(f) ψ`. -/
theorem integral_effectiveUpsilon_yzTestPsi_ge {n : ℕ} (hn : 0 < n) {γ R : ℝ}
    (hγ : 1 < γ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous f → (∀ x, R + t < ‖x‖ → f x = 0) →
      c * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
          effectiveUpsilon γ (∫ x : EuclideanSpace ℝ (Fin n), f x * yzTestPsi n t x) ≤
        ∫ x : EuclideanSpace ℝ (Fin n), orliczUpsilon γ (f x) * yzTestPsi n t x := by
  have hγ_eff : 1 < min γ 2 := lt_min hγ one_lt_two
  obtain ⟨c₁, hc₁, hcore⟩ := integral_orliczUpsilon_yzTestPsi_ge hn hγ_eff (min_le_right _ _) hR
  obtain ⟨c₂, hc₂, hcmp⟩ := effectiveUpsilon_le_const_mul_orliczUpsilon hγ
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun t ht f hf hsupp ↦ ?_⟩
  have hpsi_cont : Continuous (yzTestPsi n t) := continuous_yzTestPsi_slice n t
  have hint_eff : Integrable (fun x ↦ effectiveUpsilon γ (f x) * yzTestPsi n t x) volume :=
    integrable_of_continuous_vanish (R + t)
      (((isNFunction_orliczUpsilon hγ_eff).continuous.comp hf).mul hpsi_cont) fun x hx ↦ by
        simp [hsupp x hx]
  have hint_up : Integrable (fun x ↦ orliczUpsilon γ (f x) * yzTestPsi n t x) volume :=
    integrable_of_continuous_vanish (R + t)
      (((isNFunction_orliczUpsilon hγ).continuous.comp hf).mul hpsi_cont) fun x hx ↦ by
        simp [hsupp x hx]
  calc
    c₂ * c₁ * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
          effectiveUpsilon γ (∫ x, f x * yzTestPsi n t x)
        = c₂ * (c₁ * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
            orliczUpsilon (min γ 2) (∫ x, f x * yzTestPsi n t x)) := by
          rw [effectiveUpsilon_def]; ring
    _ ≤ c₂ * ∫ x, orliczUpsilon (min γ 2) (f x) * yzTestPsi n t x :=
      mul_le_mul_of_nonneg_left (hcore t ht f hf hsupp) hc₂.le
    _ = ∫ x, c₂ * (effectiveUpsilon γ (f x) * yzTestPsi n t x) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, orliczUpsilon γ (f x) * yzTestPsi n t x :=
      integral_mono (hint_eff.const_mul c₂) hint_up fun x ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcmp (f x)) (yzTestPsi_pos hn t x).le

/-- Pressure-remainder nonlinear lower bound for all `γ > 1`, `n ≥ 1`, and `R > 0`:
for every `t ≥ 0` and every nonnegative continuous density `ρ` equal to `1` outside the ball of
radius `R + t`,
`c * (1 + t ^ 2) ^ (-((n - 1) / 4)) * effectiveUpsilon γ (∫ (ρ - 1) ψ) ≤ ∫ R(ρ - 1) ψ`. -/
theorem integral_eulerPressureRem_yzTestPsi_ge {n : ℕ} (hn : 0 < n) {γ R : ℝ}
    (hγ : 1 < γ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous ρ → (∀ x, 0 ≤ ρ x) → (∀ x, R + t < ‖x‖ → ρ x = 1) →
      c * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
          effectiveUpsilon γ (∫ x : EuclideanSpace ℝ (Fin n), (ρ x - 1) * yzTestPsi n t x) ≤
        ∫ x : EuclideanSpace ℝ (Fin n), eulerPressureRem γ (ρ x - 1) * yzTestPsi n t x := by
  obtain ⟨c₁, hc₁, heff⟩ := integral_effectiveUpsilon_yzTestPsi_ge hn hγ hR
  obtain ⟨c₂, _, hc₂, _, hrem⟩ := eulerPressureRem_approx_orliczUpsilon hγ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, fun t ht ρ hρ_cont hρ_nn hρ_supp ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ x - 1
  have hf_cont : Continuous f := hρ_cont.sub continuous_const
  have hf_supp : ∀ x, R + t < ‖x‖ → f x = 0 := fun x hx ↦ by simp [f, hρ_supp x hx]
  have hpsi_cont : Continuous (yzTestPsi n t) := continuous_yzTestPsi_slice n t
  have hint_up : Integrable (fun x ↦ orliczUpsilon γ (f x) * yzTestPsi n t x) volume :=
    integrable_of_continuous_vanish (R + t)
      (((isNFunction_orliczUpsilon hγ).continuous.comp hf_cont).mul hpsi_cont) fun x hx ↦ by
        simp [hf_supp x hx]
  have hrem_cont : Continuous (fun x ↦ eulerPressureRem γ (ρ x - 1)) := by
    rw [show (fun x ↦ eulerPressureRem γ (ρ x - 1)) = fun x ↦ ((ρ x) ^ γ - 1) / γ - (ρ x - 1) by
      ext x; rw [eulerPressureRem_def, sub_add_cancel]]
    exact (((hρ_cont.rpow_const fun _ ↦ Or.inr hγ0.le).sub continuous_const).div_const γ).sub
      hf_cont
  have hint_rem : Integrable (fun x ↦ eulerPressureRem γ (ρ x - 1) * yzTestPsi n t x) volume :=
    integrable_of_continuous_vanish (R + t) (hrem_cont.mul hpsi_cont) fun x hx ↦ by
      simp [hρ_supp x hx]
  calc
    c₂ * c₁ * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
          effectiveUpsilon γ (∫ x, (ρ x - 1) * yzTestPsi n t x)
        = c₂ * (c₁ * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) *
            effectiveUpsilon γ (∫ x, f x * yzTestPsi n t x)) := by ring
    _ ≤ c₂ * ∫ x, orliczUpsilon γ (f x) * yzTestPsi n t x :=
      mul_le_mul_of_nonneg_left (heff t ht f hf_cont hf_supp) hc₂.le
    _ = ∫ x, c₂ * (orliczUpsilon γ (f x) * yzTestPsi n t x) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, eulerPressureRem γ (ρ x - 1) * yzTestPsi n t x :=
      integral_mono (hint_up.const_mul c₂) hint_rem fun x ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrem (ρ x) (hρ_nn x)).1 (yzTestPsi_pos hn t x).le

end UnifiedNonlinearEstimate

end Papers.arxiv_2211_11377

end
