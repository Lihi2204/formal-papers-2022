module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Nasir, Khadija Al Hasani, "Analysis
   of a new type of fractional linear multistep method of order two with improved stability",
   arXiv:2201.09103 (v1), https://arxiv.org/abs/2201.09103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2201_09103.StabilityRegion

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analytical Mittag-Leffler Test Solution and Wedge Stability Criteria

Formalizes the analytical linear test problem ${}^C D_t^\beta y(t) = \lambda y(t)$, $y(0) = y_0$,
its Mittag-Leffler exact solution $y(t) = y_0 E_\beta(\lambda t^\beta)$, its sectorial asymptotic
stability on $\Sigma_\beta = \{\lambda \in \mathbb{C} \setminus \{0\} : |\arg(\lambda)| > \beta
\pi / 2\}$, and Definition 2 ($A(\alpha)$-stability, $A$-stability, and unconditional stability)
together with the supplementary-angle wedge counterexample from Section 5 of H. M. Nasir and
Khadija Al Hasani, *Analysis of a new type of fractional linear multistep method of order two
with improved stability*, `arXiv:2201.09103v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_09103.analyticalTestSol`,
  `Papers.arxiv_2201_09103.analyticalTestSolReal`,
  `Papers.arxiv_2201_09103.analyticalStableRegion`,
  `Papers.arxiv_2201_09103.caputoDerivAt_analyticalTestSolReal`,
  `Papers.arxiv_2201_09103.tendsto_analyticalTestSol_zero_of_mem_analyticalStableRegion`,
  `Papers.arxiv_2201_09103.tendsto_norm_analyticalTestSolReal_atTop_of_pos`:
  analytical Mittag-Leffler test solution, exact Caputo FIVP verification on $(0, \infty)$,
  sectorial decay on $\Sigma_\beta$, and growth for $\lambda > 0$.
- `Papers.arxiv_2201_09103.stabilityWedge`,
  `Papers.arxiv_2201_09103.IsAAlphaStable`,
  `Papers.arxiv_2201_09103.IsAStable`,
  `Papers.arxiv_2201_09103.IsUnconditionallyStable`,
  `Papers.arxiv_2201_09103.stabilityWedge_pi_div_two`,
  `Papers.arxiv_2201_09103.isAAlphaStable_pi_div_two_iff`,
  `Papers.arxiv_2201_09103.analyticalStableRegion_eq_stabilityWedge`,
  `Papers.arxiv_2201_09103.isAStable_iff_isAAlphaStable`,
  `Papers.arxiv_2201_09103.isAStable_iff_isAAlphaStable_pi_div_two`,
  `Papers.arxiv_2201_09103.IsAStable.isAAlphaStable_pi_div_two`,
  `Papers.arxiv_2201_09103.IsAAlphaStable.isUnconditionallyStable`,
  `Papers.arxiv_2201_09103.IsAStable.isUnconditionallyStable`,
  `Papers.arxiv_2201_09103.IsUnconditionallyStable.isAStable`,
  `Papers.arxiv_2201_09103.errata_def2_wedge_ne`:
  wedge stability criteria, basic implications, and counterexample to the supplementary-angle
  wedge display in Definition 2.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  Section 5 (Definition 2, lines 644–688).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2201_09103

/-! ### 1. Analytical Test Problem, Mittag-Leffler Solution, and Sectorial Decay -/

section AnalyticalStability

/-- Analytical Mittag-Leffler test solution `y(t) = y₀ * E_β(λ t^β)` for `t ≥ 0`. -/
noncomputable def analyticalTestSol (β : ℝ) (lam y₀ : ℂ) (t : ℝ) : ℂ :=
  y₀ * Complex.mittagLeffler β 1 (lam * (t : ℂ) ^ (β : ℂ))

lemma analyticalTestSol_def (β : ℝ) (lam y₀ : ℂ) (t : ℝ) :
    analyticalTestSol β lam y₀ t =
      y₀ * Complex.mittagLeffler β 1 (lam * (t : ℂ) ^ (β : ℂ)) := by rfl

/-- Real-valued analytical test solution `y(t) = y₀ * E_β(λ t^β)` on `ℝ`. -/
noncomputable def analyticalTestSolReal (β lam y₀ t : ℝ) : ℝ :=
  y₀ * (Complex.mittagLeffler β 1 (lam * (t : ℂ) ^ (β : ℂ))).re

lemma analyticalTestSolReal_def (β lam y₀ t : ℝ) :
    analyticalTestSolReal β lam y₀ t =
      y₀ * (Complex.mittagLeffler β 1 (lam * (t : ℂ) ^ (β : ℂ))).re := by rfl

/-- At $t = 0$ with $\beta > 0$, the analytical test solution recovers the initial value $y_0$. -/
@[simp, grind =]
theorem analyticalTestSol_zero {β : ℝ} (hβ : 0 < β) (lam y₀ : ℂ) :
    analyticalTestSol β lam y₀ 0 = y₀ := by
  rw [analyticalTestSol_def, Complex.ofReal_zero,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ.ne'), mul_zero,
    Complex.mittagLeffler_zero, Complex.Gamma_one, inv_one, mul_one]

/-- At $t = 0$ with $\beta > 0$, `analyticalTestSolReal β lam y₀ 0 = y₀`. -/
@[simp, grind =]
theorem analyticalTestSolReal_zero {β : ℝ} (hβ : 0 < β) (lam y₀ : ℝ) :
    analyticalTestSolReal β lam y₀ 0 = y₀ := by
  rw [analyticalTestSolReal_def, Complex.ofReal_zero,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ.ne'), mul_zero,
    Complex.mittagLeffler_zero, Complex.Gamma_one, inv_one, Complex.one_re, mul_one]

/-- On $(0, \infty)$ for real $\lambda$ and $0 < \beta \le 1$, `analyticalTestSolReal β lam y₀`
satisfies the Caputo fractional differential equation `{}^C D_{0^+}^\beta y(t) = \lambda y(t)`. -/
theorem caputoDerivAt_analyticalTestSolReal {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (lam y₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDerivAt β 0 (analyticalTestSolReal β lam y₀) t =
      lam * analyticalTestSolReal β lam y₀ t := by
  have heq : EqOn (analyticalTestSolReal β lam y₀)
      (fun s ↦ y₀ * Real.mittagLeffler β 1 (lam * s ^ β)) (Set.Ioi 0) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    rw [analyticalTestSolReal_def, ← Complex.ofReal_cpow hs0.le]
    have hmul : ((lam : ℂ) * ((s ^ β : ℝ) : ℂ)) = ((lam * s ^ β : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul]
    rfl
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
  · rw [caputoDerivAt_one]
    have hev : analyticalTestSolReal 1 lam y₀ =ᶠ[𝓝 t]
        fun s ↦ y₀ * Real.exp (lam * s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs0 : (0 : ℝ) < s := hs
      rw [heq hs0]
      simp [Real.rpow_one, Real.mittagLeffler_one_one]
    have hderiv : deriv (analyticalTestSolReal 1 lam y₀) t =
        y₀ * (lam * Real.exp (lam * t)) := by
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ ↦ y₀ * Real.exp (lam * s))
          (y₀ * (lam * Real.exp (lam * t))) t := by
        simpa [mul_assoc, mul_comm lam] using
          ((hasDerivAt_id t).const_mul lam).exp.const_mul y₀
      exact hd.deriv
    rw [hderiv, heq ht]
    simp [Real.rpow_one, Real.mittagLeffler_one_one]
    ring
  · have hcongr : caputoDerivAt β 0 (analyticalTestSolReal β lam y₀) t =
        caputoDerivAt β 0 (fun s ↦ y₀ * Real.mittagLeffler β 1 (lam * s ^ β)) t :=
      caputoDerivAt_congr (T := t + 1) ⟨ht, by linarith⟩
        (heq.mono fun s hs ↦ hs.1)
    rw [hcongr, caputoDerivAt_eq_caputoDeriv hβ₀ hβ_lt, MeasureTheory.caputoDeriv_def]
    have hterm_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        deriv (fun u : ℝ ↦ y₀ * Real.mittagLeffler β 1 (lam * u ^ β)) s =
          y₀ * (lam * s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β)) := by
      intro s hs
      have hd := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hβ₀ lam hs.1).const_mul y₀
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.deriv
      simp [Real.mittagLefflerOne_def]
    have hpull_eq : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
          (deriv (fun u : ℝ ↦ y₀ * Real.mittagLeffler β 1 (lam * u ^ β))) t =
        y₀ * (lam * MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
          (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β)) t) := by
      rw [MeasureTheory.riemannLiouvilleIntegral_congr hterm_deriv]
      have hsm : (fun s : ℝ ↦ y₀ * (lam * s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β))) =
          (y₀ * lam) • (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β)) := by
        ext s; simp [smul_eq_mul]; ring
      rw [hsm, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]; ring
    rw [hpull_eq]
    have hrl_ml : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
          (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β)) t =
        Real.mittagLeffler β 1 (lam * t ^ β) := by
      let F : ℕ → ℝ → ℝ := fun k s ↦
        ((lam ^ k / Real.Gamma (β * k + β)) * s ^ (β * k + β - 1))
      have hsum_s : ∀ s ∈ Set.Ioo (0 : ℝ) t,
          HasSum (fun k : ℕ ↦ F k s)
            (s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β)) := by
        intro s hs
        have hml_s := Real.hasSum_mittagLeffler hβ₀ β (lam * s ^ β)
        refine (hml_s.mul_left (s ^ (β - 1))).congr_fun fun k ↦ ?_
        dsimp [F]
        rw [mul_pow, ← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs.1.le,
          show s ^ (β - 1) * (lam ^ k * s ^ (β * (k : ℝ)) / Real.Gamma (β * (k : ℝ) + β)) =
            (lam ^ k / Real.Gamma (β * (k : ℝ) + β)) *
              (s ^ (β - 1) * s ^ (β * (k : ℝ))) by ring,
          ← Real.rpow_add hs.1, show β - 1 + β * (k : ℝ) = β * (k : ℝ) + β - 1 by ring]
      have hterm_int : ∀ k : ℕ,
          IntegrableOn (fun s : ℝ ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s)
            (Set.Ioo 0 t) := by
        intro k
        have hint_pow : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0
            (fun s : ℝ ↦ (s - 0) ^ (β * k + β - 1)) t :=
          MeasureTheory.riemannLiouvilleIntegrable_sub_rpow (sub_pos.mpr hβ_lt)
            (by linarith [mul_nonneg hβ₀.le (Nat.cast_nonneg (α := ℝ) k)]) 0 t
        rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint_pow
        have hint_mul : IntegrableOn (fun s : ℝ ↦ (lam ^ k / Real.Gamma (β * k + β)) *
            (((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (s - 0) ^ (β * k + β - 1)))
            (Set.Ioo 0 t) := hint_pow.const_mul (lam ^ k / Real.Gamma (β * k + β))
        refine hint_mul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
        dsimp [F]
        simp only [sub_zero]
        ring
      have hsum_int : Summable (fun k : ℕ ↦
          ∫ s in Set.Ioo (0 : ℝ) t,
            ‖((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s‖) := by
        have hdom_ser : Summable (fun k : ℕ ↦
            (|lam| ^ k / Real.Gamma (β * k + 1)) * t ^ (β * k)) := by
          have hml_sum := (Real.hasSum_mittagLeffler hβ₀ 1 (|lam| * t ^ β)).summable
          refine hml_sum.congr fun k ↦ ?_
          rw [mul_pow, ← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht.le]
          ring
        refine hdom_ser.congr fun k ↦ ?_
        have heval : (∫ s in Set.Ioo (0 : ℝ) t,
              ‖((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s‖) =
            (|lam| ^ k / Real.Gamma (β * k + β)) *
              MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
                (fun s : ℝ ↦ (s - 0) ^ (β * k + β - 1)) t := by
          have hcongr_norm : Set.EqOn
              (fun s : ℝ ↦ ‖((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s‖)
              (fun s : ℝ ↦ (|lam| ^ k / Real.Gamma (β * k + β)) *
                (((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (s - 0) ^ (β * k + β - 1)))
              (Set.Ioo 0 t) := by
            intro s hs
            have hts_pos : 0 < t - s := sub_pos.mpr hs.2
            have hs_pos : 0 < s := hs.1
            have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ_lt)
            have hGβk : 0 < Real.Gamma (β * k + β) := Real.Gamma_pos_of_pos (by positivity)
            dsimp [F]
            change |((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
              ((lam ^ k / Real.Gamma (β * k + β)) * s ^ (β * k + β - 1))| = _
            rw [abs_mul, abs_mul, abs_div, abs_div, abs_pow,
              abs_of_pos (Real.rpow_pos_of_pos hts_pos _), abs_of_pos hG1β,
              abs_of_pos hGβk, abs_of_pos (Real.rpow_pos_of_pos hs_pos _), sub_zero]
            ring
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr_norm, integral_const_mul,
            MeasureTheory.riemannLiouvilleIntegral_def]
          rfl
        rw [heval, MeasureTheory.riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hβ_lt)
          (by linarith [mul_nonneg hβ₀.le (Nat.cast_nonneg (α := ℝ) k)]) ht]
        simp only [sub_zero]
        have hGβk : Real.Gamma (β * k + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        rw [show (β * k + β - 1) + 1 = β * k + β by ring,
          show (1 - β) + (β * k + β - 1) + 1 = β * k + 1 by ring,
          show (1 - β) + (β * k + β - 1) = β * k by ring]
        field_simp [hGβk]
      have hhas_int := hasSum_integral_of_summable_integral_norm
        (μ := volume.restrict (Set.Ioo 0 t)) hterm_int hsum_int
      have hlhs : (∫ s in Set.Ioo (0 : ℝ) t,
            ∑' k : ℕ, ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s) =
          MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
            (fun s : ℝ ↦ s ^ (β - 1) * Real.mittagLeffler β β (lam * s ^ β)) t := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hts := (hsum_s s hs).mul_left ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β))
        rw [hts.tsum_eq, smul_eq_mul]
      have hrhs : HasSum (fun k : ℕ ↦
            ∫ s in Set.Ioo (0 : ℝ) t, ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s)
          (Real.mittagLeffler β 1 (lam * t ^ β)) := by
        refine (Real.hasSum_mittagLeffler hβ₀ 1 (lam * t ^ β)).congr_fun fun k ↦ ?_
        have hcongr_k : Set.EqOn
            (fun s : ℝ ↦ ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * F k s)
            (fun s : ℝ ↦ (lam ^ k / Real.Gamma (β * k + β)) *
              (((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (s - 0) ^ (β * k + β - 1)))
            (Set.Ioo 0 t) := fun s _ ↦ by dsimp [F]; simp only [sub_zero]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr_k, integral_const_mul]
        have hrl_k : (∫ s in Set.Ioo (0 : ℝ) t,
              ((t - s) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * (s - 0) ^ (β * k + β - 1)) =
            MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
              (fun s : ℝ ↦ (s - 0) ^ (β * k + β - 1)) t := by
          rw [MeasureTheory.riemannLiouvilleIntegral_def]; rfl
        rw [hrl_k, MeasureTheory.riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hβ_lt)
          (by linarith [mul_nonneg hβ₀.le (Nat.cast_nonneg (α := ℝ) k)]) ht]
        simp only [sub_zero]
        have hGβk : Real.Gamma (β * k + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        rw [show (β * k + β - 1) + 1 = β * k + β by ring,
          show (1 - β) + (β * k + β - 1) + 1 = β * k + 1 by ring,
          show (1 - β) + (β * k + β - 1) = β * k by ring,
          mul_pow, ← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht.le]
        field_simp [hGβk]
      rw [← hlhs, ← hhas_int.tsum_eq, hrhs.tsum_eq]
    rw [hrl_ml, heq ht]; ring

/-- Analytical stability region $\Sigma_\beta = \{\lambda \in \mathbb{C} \setminus \{0\} :
|\arg(\lambda)| > \beta \pi / 2\}$. -/
def analyticalStableRegion (β : ℝ) : Set ℂ :=
  {lam : ℂ | lam ≠ 0 ∧ β * Real.pi / 2 < |lam.arg|}

lemma mem_analyticalStableRegion_iff (β : ℝ) (lam : ℂ) :
    lam ∈ analyticalStableRegion β ↔ lam ≠ 0 ∧ β * Real.pi / 2 < |lam.arg| := by rfl

/-- Sectorial asymptotic stability of the analytical Mittag-Leffler test solution: for $0 < \beta
\le 1$ and $\lambda \in \Sigma_\beta$, $y(t) = y_0 E_\beta(\lambda t^\beta) \to 0$ as $t \to
\infty$. -/
theorem tendsto_analyticalTestSol_zero_of_mem_analyticalStableRegion {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {lam : ℂ} (hlam : lam ∈ analyticalStableRegion β) (y₀ : ℂ) :
    Tendsto (analyticalTestSol β lam y₀) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le hβ₁ with hβ_lt | rfl
  · have hpiβ : Real.pi * β < Real.pi := by nlinarith [Real.pi_pos]
    have hr₁ : Real.pi * β / 2 < |lam.arg| := by linarith [hlam.2]
    let r : ℝ := (Real.pi * β / 2 + min (Real.pi * β) |lam.arg|) / 2
    have hlt_min : Real.pi * β / 2 < min (Real.pi * β) |lam.arg| :=
      lt_min (by nlinarith [Real.pi_pos]) hr₁
    have hr_lo : Real.pi * β / 2 < r := by dsimp [r]; linarith
    have hr_hi : r < min Real.pi (Real.pi * β) := by
      have hr_lt_min : r < min (Real.pi * β) |lam.arg| := by dsimp [r]; linarith
      have hr_lt_piβ : r < Real.pi * β := hr_lt_min.trans_le (min_le_left _ _)
      exact lt_min (hr_lt_piβ.trans hpiβ) hr_lt_piβ
    have hr_le_arg : r ≤ |lam.arg| := by
      dsimp [r]; linarith [min_le_right (Real.pi * β) |lam.arg|]
    obtain ⟨C, hC_pos, hbd⟩ :=
      Complex.exists_norm_mittagLeffler_le_div_one_add_norm hβ₀ 1 hr_lo hr_hi
    have harg_mul : ∀ t : ℝ, 0 < t → (lam * (t : ℂ) ^ (β : ℂ)).arg = lam.arg := by
      intro t ht
      have hpow : (t : ℂ) ^ (β : ℂ) = ((t ^ β : ℝ) : ℂ) := (Complex.ofReal_cpow ht.le β).symm
      rw [hpow, Complex.arg_mul_real (Real.rpow_pos_of_pos ht β)]
    have hbound_t : ∀ t : ℝ, 0 < t →
        ‖analyticalTestSol β lam y₀ t‖ ≤ ‖y₀‖ * C / (1 + ‖lam‖ * t ^ β) := by
      intro t ht
      rw [analyticalTestSol_def, norm_mul]
      have hml := hbd (lam * (t : ℂ) ^ (β : ℂ)) (by rw [harg_mul t ht]; exact hr_le_arg)
      have hnorm_z : ‖lam * (t : ℂ) ^ (β : ℂ)‖ = ‖lam‖ * t ^ β := by
        have hpow : (t : ℂ) ^ (β : ℂ) = ((t ^ β : ℝ) : ℂ) := (Complex.ofReal_cpow ht.le β).symm
        rw [hpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le β)]
      rw [hnorm_z] at hml
      calc ‖y₀‖ * ‖Complex.mittagLeffler (β : ℂ) 1 (lam * (t : ℂ) ^ (β : ℂ))‖
          ≤ ‖y₀‖ * (C / (1 + ‖lam‖ * t ^ β)) := mul_le_mul_of_nonneg_left hml (norm_nonneg _)
        _ = ‖y₀‖ * C / (1 + ‖lam‖ * t ^ β) := by ring
    have hlim_rhs : Tendsto (fun t : ℝ ↦ ‖y₀‖ * C / (1 + ‖lam‖ * t ^ β)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ β) atTop atTop := tendsto_rpow_atTop hβ₀
      have hden : Tendsto (fun t : ℝ ↦ 1 + ‖lam‖ * t ^ β) atTop atTop :=
        tendsto_const_nhds.add_atTop (hpow.const_mul_atTop (norm_pos_iff.mpr hlam.1))
      exact tendsto_const_nhds.div_atTop hden
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hbound_t t ht
  · have hre_neg : lam.re < 0 := by
      by_contra hre
      push Not at hre
      have harg_le : |lam.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre
      have harg_lt : Real.pi / 2 < |lam.arg| := by simpa using hlam.2
      exact harg_lt.not_ge harg_le
    have hmul_tendsto : Tendsto (fun t : ℝ ↦ lam.re * t) atTop atBot := by
      have hneg : 0 < -lam.re := neg_pos.mpr hre_neg
      have htop : Tendsto (fun t : ℝ ↦ (-lam.re) * t) atTop atTop :=
        tendsto_id.const_mul_atTop hneg
      have hcomp := tendsto_neg_atTop_atBot.comp htop
      refine hcomp.congr fun t ↦ ?_
      simp [Function.comp_apply]
    have hexp_tendsto : Tendsto (fun t : ℝ ↦ ‖y₀‖ * Real.exp (lam.re * t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (lam.re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hmul_tendsto
      simpa using (tendsto_const_nhds (x := ‖y₀‖)).mul h0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hexp_tendsto.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [analyticalTestSol_def, norm_mul]
    have hpow1 : (t : ℂ) ^ ((1 : ℝ) : ℂ) = (t : ℂ) := by simp
    rw [hpow1, Complex.ofReal_one, Complex.mittagLeffler_one_one, Complex.norm_exp]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- For $0 < \beta \le 1$, $\lambda > 0$, and $y_0 \neq 0$, the real analytical test solution
grows unboundedly in magnitude as $t \to \infty$ (specifically, $|y(t)| \to \infty$). -/
theorem tendsto_norm_analyticalTestSolReal_atTop_of_pos {β : ℝ} (hβ₀ : 0 < β)
    {lam : ℝ} (hlam : 0 < lam) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    Tendsto (fun t : ℝ ↦ |analyticalTestSolReal β lam y₀ t|) atTop atTop := by
  have hge : ∀ t ≥ (0 : ℝ),
      |y₀| * (1 + lam * t ^ β / Real.Gamma (β + 1)) ≤ |analyticalTestSolReal β lam y₀ t| := by
    intro t ht
    have hml : 1 + lam * t ^ β / Real.Gamma (β + 1) ≤
        (Complex.mittagLeffler β 1 ((lam * t ^ β : ℝ) : ℂ)).re := by
      have hsum : HasSum (fun k : ℕ ↦ ((lam * t ^ β : ℝ) ^ k / Real.Gamma (β * k + 1) : ℝ))
          (Complex.mittagLeffler β 1 ((lam * t ^ β : ℝ) : ℂ)).re := by
        have hc : HasSum (fun k : ℕ ↦
            ((lam * t ^ β : ℝ) : ℂ) ^ k / (Real.Gamma (β * k + 1) : ℂ))
            (Complex.mittagLeffler β 1 ((lam * t ^ β : ℝ) : ℂ)) := by
          refine (Complex.hasSum_mittagLeffler (α := (β : ℂ)) (by simpa using hβ₀) 1
            ((lam * t ^ β : ℝ) : ℂ)).congr_fun fun k ↦ ?_
          rw [← Complex.Gamma_ofReal]; push_cast; rfl
        have hr := Complex.reCLM.hasSum hc
        refine hr.congr_fun fun k ↦ ?_
        rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]
      have hterm0 : ((lam * t ^ β : ℝ) ^ 0 / Real.Gamma (β * (0 : ℕ) + 1) : ℝ) = 1 := by
        simp
      have hterm1 : ((lam * t ^ β : ℝ) ^ 1 / Real.Gamma (β * (1 : ℕ) + 1) : ℝ) =
          lam * t ^ β / Real.Gamma (β + 1) := by
        simp
      have hnn : ∀ k : ℕ, 0 ≤ ((lam * t ^ β : ℝ) ^ k / Real.Gamma (β * k + 1) : ℝ) := by
        intro k
        have htβ : 0 ≤ t ^ β := Real.rpow_nonneg ht β
        have hlt : 0 ≤ lam * t ^ β := mul_nonneg hlam.le htβ
        have hg : 0 < Real.Gamma (β * k + 1) := Real.Gamma_pos_of_pos (by positivity)
        exact div_nonneg (pow_nonneg hlt k) hg.le
      have hfin : (∑ k ∈ ({0, 1} : Finset ℕ),
          ((lam * t ^ β : ℝ) ^ k / Real.Gamma (β * k + 1) : ℝ)) ≤
          (Complex.mittagLeffler β 1 ((lam * t ^ β : ℝ) : ℂ)).re :=
        hsum.summable.sum_le_tsum {0, 1} (fun k _ ↦ hnn k) |>.trans_eq hsum.tsum_eq
      rw [Finset.sum_pair (by norm_num), hterm0, hterm1] at hfin
      exact hfin
    rw [analyticalTestSolReal_def, abs_mul]
    have hnn1 : 0 ≤ 1 + lam * t ^ β / Real.Gamma (β + 1) := by
      have htβ : 0 ≤ t ^ β := Real.rpow_nonneg ht β
      have hg : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    calc |y₀| * (1 + lam * t ^ β / Real.Gamma (β + 1))
        ≤ |y₀| * (Complex.mittagLeffler β 1 (lam * (t : ℂ) ^ (β : ℂ))).re := by
          rw [← Complex.ofReal_cpow ht]
          have hmul : ((lam : ℂ) * ((t ^ β : ℝ) : ℂ)) = ((lam * t ^ β : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hmul]
          exact mul_le_mul_of_nonneg_left hml (abs_nonneg _)
      _ ≤ |y₀| * |(Complex.mittagLeffler β 1 (lam * (t : ℂ) ^ (β : ℂ))).re| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
  have hlim : Tendsto (fun t : ℝ ↦ |y₀| * (1 + lam * t ^ β / Real.Gamma (β + 1))) atTop atTop := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ β) atTop atTop := tendsto_rpow_atTop hβ₀
    have hg : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hdiv : Tendsto (fun t : ℝ ↦ lam * t ^ β / Real.Gamma (β + 1)) atTop atTop :=
      ((hpow.const_mul_atTop hlam).atTop_div_const hg)
    have hadd : Tendsto (fun t : ℝ ↦ 1 + lam * t ^ β / Real.Gamma (β + 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop hdiv
    exact hadd.const_mul_atTop (abs_pos.mpr hy₀)
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun _ ht ↦ hge _ ht) hlim

end AnalyticalStability

/-! ### 2. Wedge Stability Definitions ($A(\alpha)$-Stable, $A$-Stable, Unconditional) -/

section WedgeStability

/-- Wedge $S(\alpha) = \{z \in \mathbb{C} \setminus \{0\} : |\arg(z)| > \pi - \alpha\}$ of
half-opening angle $\alpha$ around the negative real axis. -/
def stabilityWedge (α : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ Real.pi - α < |z.arg|}

lemma mem_stabilityWedge_iff (α : ℝ) (z : ℂ) :
    z ∈ stabilityWedge α ↔ z ≠ 0 ∧ Real.pi - α < |z.arg| := by rfl

/-- An FLMM with weights `w` is $A(\alpha)$-stable if `stabilityWedge α ⊆ flmmStabilityRegion w`. -/
def IsAAlphaStable (w : ℕ → ℝ) (α : ℝ) : Prop :=
  stabilityWedge α ⊆ flmmStabilityRegion w

lemma isAAlphaStable_def (w : ℕ → ℝ) (α : ℝ) :
    IsAAlphaStable w α ↔ stabilityWedge α ⊆ flmmStabilityRegion w := by rfl

/-- An FLMM with weights `w` of fractional order $\beta$ is $A$-stable (Definition 2(2)) if its
stability region contains the analytical stability region $\Sigma_\beta$:
`analyticalStableRegion β ⊆ flmmStabilityRegion w`. -/
def IsAStable (w : ℕ → ℝ) (β : ℝ) : Prop :=
  analyticalStableRegion β ⊆ flmmStabilityRegion w

lemma isAStable_def (w : ℕ → ℝ) (β : ℝ) :
    IsAStable w β ↔ analyticalStableRegion β ⊆ flmmStabilityRegion w := by rfl

/-- An FLMM with weights `w` is unconditionally stable (Definition 2(3)) if its stability region
contains the entire negative real line $(-\infty, 0) \subseteq S$. -/
def IsUnconditionallyStable (w : ℕ → ℝ) : Prop :=
  (fun r : ℝ ↦ (r : ℂ)) '' Set.Iio (0 : ℝ) ⊆ flmmStabilityRegion w

lemma isUnconditionallyStable_def (w : ℕ → ℝ) :
    IsUnconditionallyStable w ↔
      (fun r : ℝ ↦ (r : ℂ)) '' Set.Iio (0 : ℝ) ⊆ flmmStabilityRegion w := by rfl

lemma isUnconditionallyStable_iff (w : ℕ → ℝ) :
    IsUnconditionallyStable w ↔ ∀ r : ℝ, r < 0 → (r : ℂ) ∈ flmmStabilityRegion w := by
  rw [isUnconditionallyStable_def, Set.image_subset_iff]
  exact Iff.rfl

/-- For $\alpha = \pi / 2$, the wedge `stabilityWedge (π / 2)` coincides with the open left
half-plane `{z : ℂ | z.re < 0}`. -/
theorem stabilityWedge_pi_div_two : stabilityWedge (Real.pi / 2) = {z : ℂ | z.re < 0} := by
  ext z
  rw [mem_stabilityWedge_iff, Set.mem_ofPred_eq]
  have hhalf : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [hhalf]
  constructor
  · rintro ⟨_, harg⟩
    by_contra hre
    push Not at hre
    exact harg.not_ge (Complex.abs_arg_le_pi_div_two_iff.mpr hre)
  · intro hre
    have hnz : z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    refine ⟨hnz, ?_⟩
    by_contra hle
    push Not at hle
    exact hre.not_ge (Complex.abs_arg_le_pi_div_two_iff.mp hle)

/-- `IsAAlphaStable w (Real.pi / 2)` is equivalent to `{z : ℂ | z.re < 0} ⊆ flmmStabilityRegion w`.
-/
theorem isAAlphaStable_pi_div_two_iff (w : ℕ → ℝ) :
    IsAAlphaStable w (Real.pi / 2) ↔ {z : ℂ | z.re < 0} ⊆ flmmStabilityRegion w := by
  rw [isAAlphaStable_def, stabilityWedge_pi_div_two]

/-- The analytical stability region $\Sigma_\beta$ equals `stabilityWedge (π - β π / 2)`. -/
theorem analyticalStableRegion_eq_stabilityWedge (β : ℝ) :
    analyticalStableRegion β = stabilityWedge (Real.pi - β * Real.pi / 2) := by
  ext z
  simp [mem_analyticalStableRegion_iff, mem_stabilityWedge_iff]

/-- Fractional $A$-stability of order $\beta$ is equivalent to $A(\pi - \beta \pi / 2)$-stability
with the standard opening angle around $(-\infty, 0)$. -/
theorem isAStable_iff_isAAlphaStable (w : ℕ → ℝ) (β : ℝ) :
    IsAStable w β ↔ IsAAlphaStable w (Real.pi - β * Real.pi / 2) := by
  rw [isAStable_def, isAAlphaStable_def, analyticalStableRegion_eq_stabilityWedge]

/-- Classical order-1 $A$-stability (`IsAStable w 1`) is equivalent to $A(\pi / 2)$-stability. -/
theorem isAStable_iff_isAAlphaStable_pi_div_two (w : ℕ → ℝ) :
    IsAStable w 1 ↔ IsAAlphaStable w (Real.pi / 2) := by
  rw [isAStable_iff_isAAlphaStable]
  have hpi : Real.pi - 1 * Real.pi / 2 = Real.pi / 2 := by ring
  rw [hpi]

/-- For $\beta \le 1$, $A$-stability of an FLMM of order $\beta$ implies $A(\pi / 2)$-stability. -/
theorem IsAStable.isAAlphaStable_pi_div_two {w : ℕ → ℝ} {β : ℝ} (hβ : β ≤ 1)
    (h : IsAStable w β) : IsAAlphaStable w (Real.pi / 2) := by
  rw [isAAlphaStable_pi_div_two_iff]
  intro z hz
  apply h
  rw [mem_analyticalStableRegion_iff]
  have hlt : Real.pi / 2 < |z.arg| := by
    have hmem : z ∈ stabilityWedge (Real.pi / 2) := by
      rw [stabilityWedge_pi_div_two]; exact hz
    have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    exact hpi ▸ hmem.2
  have hnz : z ≠ 0 := by
    intro h0; rw [h0] at hz; simp [Complex.zero_re] at hz
  have hle : β * Real.pi / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  exact ⟨hnz, hle.trans_lt hlt⟩

/-- For any positive angle $\alpha > 0$, $A(\alpha)$-stability implies unconditional stability. -/
theorem IsAAlphaStable.isUnconditionallyStable {w : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (h : IsAAlphaStable w α) : IsUnconditionallyStable w := by
  rw [isUnconditionallyStable_iff]
  intro r hr
  apply h
  rw [mem_stabilityWedge_iff]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have harg : (r : ℂ).arg = Real.pi := Complex.arg_ofReal_of_neg hr
  refine ⟨hr_ne, ?_⟩
  rw [harg, abs_of_pos Real.pi_pos]
  linarith

/-- For $\beta \le 1$, $A$-stability of an FLMM of order $\beta$ implies unconditional stability. -/
theorem IsAStable.isUnconditionallyStable {w : ℕ → ℝ} {β : ℝ} (hβ : β ≤ 1)
    (h : IsAStable w β) : IsUnconditionallyStable w :=
  (h.isAAlphaStable_pi_div_two hβ).isUnconditionallyStable (by positivity)

/-- For $\beta \ge 0$, unconditional stability (`(-∞, 0) ⊆ S`) together with stability on the
non-real part of $\Sigma_\beta$ implies fractional $A$-stability of order $\beta$. -/
theorem IsUnconditionallyStable.isAStable {w : ℕ → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (h : IsUnconditionallyStable w)
    (hoff : ∀ z ∈ analyticalStableRegion β, z.im ≠ 0 → z ∈ flmmStabilityRegion w) :
    IsAStable w β := by
  intro z hz
  by_cases him : z.im = 0
  · rw [isUnconditionallyStable_iff] at h
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hre_neg : z.re < 0 := by
      have hre_ne : z.re ≠ 0 := by
        intro h0
        apply hz.1
        rw [hz_eq, h0, Complex.ofReal_zero]
      rcases lt_or_gt_of_ne hre_ne with hlt | hgt
      · exact hlt
      · exfalso
        have harg_gt : 0 < |z.arg| :=
          (div_nonneg (mul_nonneg hβ Real.pi_pos.le) zero_le_two).trans_lt hz.2
        rw [hz_eq, Complex.arg_ofReal_of_nonneg hgt.le] at harg_gt
        simp at harg_gt
    rw [hz_eq]
    exact h z.re hre_neg
  · exact hoff z hz him

/-- **Errata Item 2 witness**: in Section 5 (`Definition 2`, lines 671–674 of `arXiv:2201.09103v1`),
the displayed equivalence equates $\{z \neq 0 : |\arg(z) - \pi| \le \alpha\}$ with
$\{z \neq 0 : |\arg(z)| > \alpha\}$, which already fails at $\alpha = \pi / 4$ on $z = i$. -/
theorem errata_def2_wedge_ne :
    {z : ℂ | z ≠ 0 ∧ |z.arg - Real.pi| ≤ Real.pi / 4} ≠
      {z : ℂ | z ≠ 0 ∧ Real.pi / 4 < |z.arg|} := by
  intro heq
  have hmem : Complex.I ∈ {z : ℂ | z ≠ 0 ∧ Real.pi / 4 < |z.arg|} := by
    refine ⟨Complex.I_ne_zero, ?_⟩
    rw [Complex.arg_I, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  rw [← heq] at hmem
  have hbad := hmem.2
  rw [Complex.arg_I] at hbad
  have hneg : Real.pi / 2 - Real.pi = -(Real.pi / 2) := by ring
  rw [hneg, abs_neg, abs_of_pos (by positivity)] at hbad
  linarith [Real.pi_pos]

end WedgeStability

end Papers.arxiv_2201_09103
