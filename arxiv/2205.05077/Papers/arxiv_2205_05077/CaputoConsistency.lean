module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05077.SchemeAndMatrices
public import Papers.arxiv_2205_05077.TaylorConsistency

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caputo Quadrature Consistency, Lemma 3.1, and Exact Error Equations

Formalizes the pointwise $O(k^{2 - \beta})$ Caputo quadrature bounds, `gridNorm` Lemma 3.1
estimates (`\label{l1}`, `\label{36}`), the `discreteCaputoHalfPaper` counterexample, and the
exact error equations with $O(k(k + k^{2-\beta} + k^2 + h^4))$ residuals (`\label{32a}`,
`\label{29}`, `\label{32}`) from Sections 2–3 of Eric Ngondiep (`arXiv:2205.05077v1`).
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis
open scoped ContDiff Topology

/-! ### 1. Pointwise Caputo Quadrature Consistency (`O(k^{2 - β})`) -/

section PointwiseCaputoConsistency

/-- Derivative of the quadratic Lagrange interpolant on `[t₀, t₀ + k]` at `t₀, t₀ + k/2, t₀ + k`.
-/
def quadInterpDeriv (k : ℝ) (g : ℝ → ℝ) (t₀ s : ℝ) : ℝ :=
  (3 / 2 - 2 * ((s - t₀) / k)) * ((g (t₀ + k / 2) - g t₀) / (k / 2)) +
    (2 * ((s - t₀) / k) - 1 / 2) * ((g (t₀ + k) - g (t₀ + k / 2)) / (k / 2))

lemma quadInterpDeriv_def (k : ℝ) (g : ℝ → ℝ) (t₀ s : ℝ) : quadInterpDeriv k g t₀ s =
    (3 / 2 - 2 * ((s - t₀) / k)) * ((g (t₀ + k / 2) - g t₀) / (k / 2)) +
      (2 * ((s - t₀) / k) - 1 / 2) * ((g (t₀ + k) - g (t₀ + k / 2)) / (k / 2)) := by rfl

private lemma integrableOn_sub_rpow {t₁ t₂ tstar p : ℝ} (ht₁₂ : t₁ ≤ t₂) (hp : -1 < p) :
    IntegrableOn (fun s : ℝ ↦ (tstar - s) ^ p) (Set.Ioo t₁ t₂) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁₂).mp <| by
    simpa [sub_sub_cancel] using ((intervalIntegral.intervalIntegrable_rpow'
      (a := tstar - t₂) (b := tstar - t₁) hp).comp_sub_left tstar).symm

private lemma integral_sub_rpow_Ioo {t₁ t₂ tstar p : ℝ} (ht₁₂ : t₁ ≤ t₂) (hp : -1 < p) :
    ∫ s in Set.Ioo t₁ t₂, (tstar - s) ^ p =
      ((tstar - t₁) ^ (p + 1) - (tstar - t₂) ^ (p + 1)) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁₂,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ p) tstar, integral_rpow (Or.inl hp)]

private lemma rpow_one_add {x β : ℝ} (hx : 0 < x) : x * x ^ (1 - β) = x ^ (2 - β) := by
  nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring

private lemma gamma_two_sub {β : ℝ} (h1β : 1 - β ≠ 0) :
    Real.Gamma (2 - β) = (1 - β) * Real.Gamma (1 - β) := by
  rw [show 2 - β = (1 - β) + 1 by ring, Real.Gamma_add_one h1β]

/-- Uniform lower bound `exp (-2) ≤ Γ(y)` for every `y ≥ 1`. -/
lemma exp_neg_two_le_Gamma {y : ℝ} (hy : 1 ≤ y) : Real.exp (-2) ≤ Real.Gamma y := by
  have hy0 : 0 < y := by linarith
  rw [Real.Gamma_eq_integral hy0]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ lt_trans zero_lt_one ht.1
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (y - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hy0
  have hle1 : ∫ _ in Set.Ioo (1 : ℝ) 2, Real.exp (-2) ≤
      ∫ t in Set.Ioo (1 : ℝ) 2, Real.exp (-t) * t ^ (y - 1) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioo fun t ht ↦ ?_
    have h1 : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have h2 : (1 : ℝ) ≤ t ^ (y - 1) := Real.one_le_rpow ht.1.le (by linarith)
    calc Real.exp (-2) = Real.exp (-2) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-t) * t ^ (y - 1) := mul_le_mul h1 h2 zero_le_one (Real.exp_pos _).le
  have hle2 : ∫ t in Set.Ioo (1 : ℝ) 2, Real.exp (-t) * t ^ (y - 1) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (y - 1) :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)) hsub.eventuallySubset
  have hconst : ∫ _ in Set.Ioo (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1)]
    norm_num
  exact hconst ▸ hle1.trans hle2

/-- Uniform upper bound `(Γ(2 - β))⁻¹ ≤ exp 2` for every `β < 1`. -/
lemma inv_Gamma_two_sub_le {β : ℝ} (hβ1 : β < 1) : (Real.Gamma (2 - β))⁻¹ ≤ Real.exp 2 := by
  have hle := exp_neg_two_le_Gamma (by linarith : (1 : ℝ) ≤ 2 - β)
  calc (Real.Gamma (2 - β))⁻¹ ≤ (Real.exp (-2))⁻¹ := inv_anti₀ (Real.exp_pos (-2)) hle
    _ = Real.exp 2 := by rw [← Real.exp_neg, neg_neg]

/-- Uniform upper bound `(Γ(1 - β))⁻¹ ≤ exp 2` for every `β ∈ (0, 1)`. -/
lemma inv_Gamma_one_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (Real.Gamma (1 - β))⁻¹ ≤ Real.exp 2 := by
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hG2 : Real.Gamma (2 - β) ≤ Real.Gamma (1 - β) := by
    rw [gamma_two_sub (by linarith)]
    exact mul_le_of_le_one_left hG1.le (by linarith)
  have hle := (exp_neg_two_le_Gamma (by linarith : (1 : ℝ) ≤ 2 - β)).trans hG2
  calc (Real.Gamma (1 - β))⁻¹ ≤ (Real.exp (-2))⁻¹ := inv_anti₀ (Real.exp_pos (-2)) hle
    _ = Real.exp 2 := by rw [← Real.exp_neg, neg_neg]

/-- Exact fractional integral of the quadratic interpolation derivative on `(t₀, t₀ + k)`. -/
theorem caputo_quadInterpDeriv_integral_eq {k t₀ tstar β : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hβ1 : β < 1) (ht : t₀ + k < tstar) :
    (Real.Gamma (1 - β))⁻¹ *
        ∫ s in Set.Ioo t₀ (t₀ + k), (tstar - s) ^ (-β) * quadInterpDeriv k g t₀ s =
      k ^ (1 - β) / Real.Gamma (2 - β) *
        ((caputoTD ((tstar - t₀) / k) β - caputoTF ((tstar - t₀) / k) β) *
            ((g (t₀ + k / 2) - g t₀) / (k / 2)) +
          caputoTF ((tstar - t₀) / k) β * ((g (t₀ + k) - g (t₀ + k / 2)) / (k / 2))) := by
  set d₁ := (g (t₀ + k / 2) - g t₀) / (k / 2); set d₂ := (g (t₀ + k) - g (t₀ + k / 2)) / (k / 2)
  set X := (tstar - t₀) / k; have h1β : 1 - β ≠ 0 := by linarith
  have h2β : 2 - β ≠ 0 := by linarith
  have hG := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hXp : 0 < X := div_pos (by linarith) hk
  have hXm1 : 0 < X - 1 := by dsimp [X]; rw [sub_pos, lt_div_iff₀ hk]; linarith
  set A := (3 / 2 - 2 * X) * d₁ + (2 * X - 1 / 2) * d₂; set B := (2 / k) * (d₁ - d₂)
  rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ show (tstar - s) ^ (-β) *
      quadInterpDeriv k g t₀ s = (A • fun u ↦ (tstar - u) ^ (-β)) s +
      (B • fun u ↦ (tstar - u) ^ (1 - β)) s by
      have hp : (tstar - s) ^ (1 - β) = (tstar - s) ^ (-β) * (tstar - s) := by
        rw [show (1 : ℝ) - β = -β + 1 by ring, Real.rpow_add (by linarith [hs.2]), Real.rpow_one]
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp, quadInterpDeriv_def]
      dsimp only [A, B, d₁, d₂, X]; field_simp [hk.ne']; ring),
    integral_add ((integrableOn_sub_rpow (by linarith) (by linarith : -1 < -β)).smul A)
      ((integrableOn_sub_rpow (by linarith) (by linarith : -1 < 1 - β)).smul B)]
  change (Real.Gamma (1 - β))⁻¹ * ((∫ s in Set.Ioo t₀ (t₀ + k), A • (tstar - s) ^ (-β)) +
      (∫ s in Set.Ioo t₀ (t₀ + k), B • (tstar - s) ^ (1 - β))) = _
  rw [integral_smul, integral_smul, smul_eq_mul, smul_eq_mul,
    integral_sub_rpow_Ioo (by linarith) (by linarith : (-1 : ℝ) < -β),
    integral_sub_rpow_Ioo (by linarith) (by linarith : (-1 : ℝ) < 1 - β),
    show -β + 1 = 1 - β by ring, show 1 - β + 1 = 2 - β by ring,
    show tstar - t₀ = k * X by dsimp [X]; field_simp [hk.ne'],
    show tstar - (t₀ + k) = k * (X - 1) by dsimp [X]; field_simp [hk.ne']; ring]
  simp_rw [Real.mul_rpow hk.le hXp.le, Real.mul_rpow hk.le hXm1.le]
  rw [← rpow_one_add hk, caputoTD_def, caputoTF_def, ← rpow_one_add hXp, ← rpow_one_add hXm1,
    gamma_two_sub h1β]; dsimp only [A, B]; field_simp [hG.ne', h1β, h2β, hk.ne']; ring

private lemma taylor_uIcc_bound {f : ℝ → ℝ} {x₀ x B : ℝ} {n : ℕ}
    (hx₀ : ContDiffAt ℝ (n + 1) f x₀) (hf : ContDiffOn ℝ (n + 1) f (Set.uIcc x₀ x))
    (hB : ∀ y ∈ Set.uIcc x₀ x, |iteratedDeriv (n + 1) f y| ≤ B) :
    |f x - ∑ r ∈ Finset.range (n + 1),
        ((r.factorial : ℝ)⁻¹ * (x - x₀) ^ r) * iteratedDeriv r f x₀| ≤
      B * |x - x₀| ^ (n + 1) / (n + 1).factorial := by
  rcases eq_or_ne x₀ x with rfl | hne; · simp [Finset.sum_range_succ']
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf
  have hpoly : taylorWithinEval f n (Set.uIcc x₀ x) x₀ x = ∑ r ∈ Finset.range (n + 1),
      ((r.factorial : ℝ)⁻¹ * (x - x₀) ^ r) * iteratedDeriv r f x₀ := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne)
        (hx₀.of_le (by exact_mod_cast (by omega : r ≤ n + 1))) Set.left_mem_uIcc,
      ← iteratedDeriv_eq_iteratedFDeriv]
  rw [← hpoly, heq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hB x' (Set.uIoo_subset_uIcc_self hx')) (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _)

/-- Pointwise derivative error of the quadratic interpolant on `(t₀, t₀ + k)`. -/
theorem abs_deriv_sub_quadInterpDeriv_le {k T_ext B t₀ s : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (ht0 : 0 ≤ t₀) (htk : t₀ + k ≤ T_ext) (hs : s ∈ Set.Ioo t₀ (t₀ + k))
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    |deriv g s - quadInterpDeriv k g t₀ s| ≤ (13 / 12 : ℝ) * B * k ^ 2 := by
  have hs_oo : s ∈ Set.Ioo 0 T_ext := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg_at := hg.contDiffAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
  have hB_nn := (abs_nonneg _).trans
    (hB 0 (Set.left_mem_Icc.mpr (ht0.trans (by linarith))) 0 (by omega))
  set err : ℝ → ℝ := fun z ↦
    g z - (g s + (z - s) * deriv g s + 1 / 2 * (z - s) ^ 2 * iteratedDeriv 2 g s)
  have htay : ∀ z ∈ Set.Icc t₀ (t₀ + k), |err z| ≤ B * |z - s| ^ 3 / 6 := fun z hz ↦ by
    have hsub : Set.uIcc s z ⊆ Set.Icc 0 T_ext :=
      Set.uIcc_subset_Icc (Set.Ioo_subset_Icc_self hs_oo) ⟨ht0.trans hz.1, hz.2.trans htk⟩
    simpa [err, Finset.sum_range_succ, Nat.factorial] using
      taylor_uIcc_bound (n := 2) hg_at (hg.mono hsub) fun y hy ↦ hB y (hsub hy) 3 le_rfl
  have he02 : ∀ z ∈ Set.Icc t₀ (t₀ + k), |err z| ≤ B * k ^ 3 / 6 := fun z hz ↦
    (htay z hz).trans (by gcongr; exact abs_le.mpr ⟨by linarith [hz.1, hs.2],
      by linarith [hz.2, hs.1]⟩)
  have he1 : |err (t₀ + k / 2)| ≤ B * (k / 2) ^ 3 / 6 :=
    (htay (t₀ + k / 2) ⟨by linarith, by linarith⟩).trans (by
      gcongr; exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  set u := (s - t₀) / k
  have hu0 : 0 < u := div_pos (sub_pos.mpr hs.1) hk
  have hu1 : u < 1 := (div_lt_one hk).mpr (by linarith [hs.2])
  have hw₀ : |3 / 2 - 2 * u| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw₁ : |2 - 4 * u| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw₂ : |2 * u - 1 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show deriv g s - quadInterpDeriv k g t₀ s = (2 / k) * ((3 / 2 - 2 * u) * err t₀ -
      (2 - 4 * u) * err (t₀ + k / 2) - (2 * u - 1 / 2) * err (t₀ + k)) by
      rw [quadInterpDeriv_def]; dsimp only [u, err]; field_simp [hk.ne']; ring,
    abs_mul, abs_of_pos (by positivity : 0 < 2 / k)]
  have h1 := (abs_sub ((3 / 2 - 2 * u) * err t₀ - (2 - 4 * u) * err (t₀ + k / 2))
    ((2 * u - 1 / 2) * err (t₀ + k))).trans
    (add_le_add (abs_sub ((3 / 2 - 2 * u) * err t₀) ((2 - 4 * u) * err (t₀ + k / 2))) le_rfl)
  simp only [abs_mul] at h1
  have htri : |(3 / 2 - 2 * u) * err t₀ - (2 - 4 * u) * err (t₀ + k / 2) -
      (2 * u - 1 / 2) * err (t₀ + k)| ≤
      (3 / 2) * (B * k ^ 3 / 6) + 2 * (B * (k / 2) ^ 3 / 6) + (3 / 2) * (B * k ^ 3 / 6) := by
    have := he02 t₀ ⟨le_rfl, by linarith⟩; have := he02 (t₀ + k) ⟨by linarith, le_rfl⟩
    linarith [mul_le_mul hw₀ ‹|err t₀| ≤ _› (abs_nonneg _) (by norm_num),
      mul_le_mul hw₁ he1 (abs_nonneg _) (by norm_num),
      mul_le_mul hw₂ ‹|err (t₀ + k)| ≤ _› (abs_nonneg _) (by norm_num)]
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by field_simp [hk.ne']; ring)

private lemma secant_deriv_bound_Ioo {g : ℝ → ℝ} {T_ext B c₀ c₁ t₀ t₁ s : ℝ}
    (hc0 : 0 ≤ c₀) (hc1 : c₁ ≤ T_ext) (ht₀ : t₀ ∈ Set.Icc c₀ c₁) (ht₁ : t₁ ∈ Set.Icc c₀ c₁)
    (htlt : t₀ < t₁) (hs : s ∈ Set.Ioo c₀ c₁) (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    |deriv g s - (g t₁ - g t₀) / (t₁ - t₀)| ≤ B * (c₁ - c₀) := by
  have hB_nn := (abs_nonneg _).trans
    (hB 0 (Set.left_mem_Icc.mpr (by linarith [hc0, hs.1, hs.2, hc1])) 0 (by omega))
  have hdiff : DifferentiableOn ℝ g (Set.Ioo t₀ t₁) :=
    ((hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).mono fun t ht ↦
      ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₁.2]⟩).differentiableOn one_ne_zero
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) htlt
    (hg.continuousOn.mono (Set.Icc_subset_Icc (by linarith [ht₀.1]) (by linarith [ht₁.2])))
    fun t ht ↦ (hdiff.differentiableAt (IsOpen.mem_nhds isOpen_Ioo ht)).hasDerivAt
  have hg'_oo := (hg.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (m := 2) (by norm_num)
  have hξ_mem : ξ ∈ Set.Ioo c₀ c₁ := ⟨by linarith [ht₀.1, hξ.1], by linarith [ht₁.2, hξ.2]⟩
  have hlip := (convex_Ioo c₀ c₁).norm_image_sub_le_of_norm_deriv_le (f := deriv g)
    (fun y hy ↦ ((hg'_oo.contDiffAt (IsOpen.mem_nhds isOpen_Ioo ⟨by linarith [hc0, hy.1],
      by linarith [hc1, hy.2]⟩)).of_le one_le_two).differentiableAt one_ne_zero)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ']
      exact hB y (Set.Icc_subset_Icc hc0 hc1 (Set.Ioo_subset_Icc_self hy)) 2 (by omega))
    hξ_mem hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hslope] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hs.1, hξ_mem.2], by linarith [hs.2, hξ_mem.1]⟩) hB_nn)

private lemma integrableOn_sub_rpow_mul_cont {t₁ t₂ tstar β : ℝ} {f : ℝ → ℝ}
    (ht₁₂ : t₁ ≤ t₂) (ht₂s : t₂ ≤ tstar) (hβ1 : β < 1) (hf : ContinuousOn f (Set.Icc t₁ t₂)) :
    IntegrableOn (fun s ↦ (tstar - s) ^ (-β) * f s) (Set.Ioo t₁ t₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ((integrableOn_sub_rpow (tstar := tstar) ht₁₂ (by linarith : -1 < -β)).const_mul
    (max M 0)).mono' ((((continuousOn_const.sub continuousOn_id :
      ContinuousOn (fun s : ℝ ↦ tstar - s) _).rpow_const fun s hs ↦
        Or.inl (sub_ne_zero.mpr (by linarith [hs.2]))).mul
      (hf.mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le
    ((hM s (Set.Ioo_subset_Icc_self hs)).trans (le_max_left _ _)))
    (Real.rpow_nonneg (by linarith [hs.2]) _)

private lemma integrableOn_sub_rpow_mul_deriv {g : ℝ → ℝ} {T_ext B a b tstar β : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ tstar) (htT : tstar ≤ T_ext) (hβ1 : β < 1)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    IntegrableOn (fun s ↦ (tstar - s) ^ (-β) * deriv g s) (Set.Ioo a b) := by
  rcases eq_or_lt_of_le hab with rfl | _; · simp
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T_ext :=
    fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans_le (hbT.trans htT)⟩
  refine ((integrableOn_sub_rpow (tstar := tstar) hab (by linarith : -1 < -β)).const_mul B).mono'
    ((((continuousOn_const.sub continuousOn_id :
      ContinuousOn (fun s : ℝ ↦ tstar - s) _).rpow_const fun s hs ↦
        Or.inl (sub_ne_zero.mpr (by linarith [hs.2]))).mul
      (((hg.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (m := 2)
        (by norm_num)).continuousOn.mono hsub)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _),
    mul_comm, ← iteratedDeriv_one]
  exact mul_le_mul_of_nonneg_right (hB s (Set.Ioo_subset_Icc_self (hsub hs)) 1 (by omega))
    (Real.rpow_nonneg (by linarith [hs.2]) _)

private lemma integral_sub_rpow_abs_bound {t₁ t₂ tstar β C : ℝ} {f : ℝ → ℝ}
    (ht₁₂ : t₁ ≤ t₂) (ht₂s : t₂ ≤ tstar) (hβ1 : β < 1) (hf_bd : ∀ s ∈ Set.Ioo t₁ t₂, |f s| ≤ C) :
    |(Real.Gamma (1 - β))⁻¹ * (∫ s in Set.Ioo t₁ t₂, (tstar - s) ^ (-β) * f s)| ≤
      C / Real.Gamma (2 - β) * ((tstar - t₁) ^ (1 - β) - (tstar - t₂) ^ (1 - β)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have hG := Real.Gamma_pos_of_pos h1β
  have hI0 := integral_sub_rpow_Ioo (t₁ := t₁) (t₂ := t₂) (tstar := tstar) (p := -β)
    ht₁₂ (by linarith); rw [show -β + 1 = 1 - β by ring] at hI0
  have hle : |∫ s in Set.Ioo t₁ t₂, (tstar - s) ^ (-β) * f s| ≤
      ∫ s in Set.Ioo t₁ t₂, C * (tstar - s) ^ (-β) := by
    rw [← Real.norm_eq_abs]; refine norm_integral_le_of_norm_le
      ((integrableOn_sub_rpow ht₁₂ (by linarith : -1 < -β)).const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bd s hs) (Real.rpow_nonneg (by linarith [hs.2]) _)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hG)]
  refine (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hG).le).trans_eq ?_
  rw [integral_const_mul, hI0, gamma_two_sub h1β.ne']; field_simp [hG.ne', h1β.ne']

private lemma secant_caputo_piece_err {g : ℝ → ℝ} {T_ext B t₁ t₂ tstar β slope C : ℝ}
    (ht1 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂s : t₂ ≤ tstar) (htT : tstar ≤ T_ext) (hβ1 : β < 1)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B)
    (hsec : ∀ s ∈ Set.Ioo t₁ t₂, |deriv g s - slope| ≤ C) :
    |(Real.Gamma (1 - β))⁻¹ * (∫ s in Set.Ioo t₁ t₂, (tstar - s) ^ (-β) * deriv g s) -
      (((tstar - t₁) ^ (1 - β) - (tstar - t₂) ^ (1 - β)) / Real.Gamma (2 - β)) * slope| ≤
      C / Real.Gamma (2 - β) * ((tstar - t₁) ^ (1 - β) - (tstar - t₂) ^ (1 - β)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have hG := Real.Gamma_pos_of_pos h1β
  have hI0 := integral_sub_rpow_Ioo (t₁ := t₁) (t₂ := t₂) (tstar := tstar) (p := -β)
    ht₁₂ (by linarith); rw [show -β + 1 = 1 - β by ring] at hI0
  rw [show (((tstar - t₁) ^ (1 - β) - (tstar - t₂) ^ (1 - β)) / Real.Gamma (2 - β)) * slope =
      (Real.Gamma (1 - β))⁻¹ * ((∫ s in Set.Ioo t₁ t₂, (tstar - s) ^ (-β)) * slope) by
      rw [hI0, gamma_two_sub h1β.ne']; field_simp [hG.ne', h1β.ne'],
    ← integral_mul_const, ← mul_sub, ← integral_sub
      (integrableOn_sub_rpow_mul_deriv ht1 ht₁₂ ht₂s htT hβ1 hg hB)
      ((integrableOn_sub_rpow ht₁₂ (by linarith : -1 < -β)).mul_const slope),
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (mul_sub ((tstar - s) ^ (-β)) _ _).symm]
  exact integral_sub_rpow_abs_bound ht₁₂ ht₂s hβ1 hsec

private lemma integral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : IntegrableOn f (Set.Ioo a b)) (hf2 : IntegrableOn f (Set.Ioo b c)) :
    ∫ s in Set.Ioo a c, f s = (∫ s in Set.Ioo a b, f s) + ∫ s in Set.Ioo b c, f s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr hf2)).symm

private lemma caputoDeriv_eq_inv_Gamma_integral {g : ℝ → ℝ} {tstar β : ℝ} :
    caputoDeriv β 0 g tstar =
      (Real.Gamma (1 - β))⁻¹ * ∫ s in Set.Ioo 0 tstar, (tstar - s) ^ (-β) * deriv g s := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [smul_eq_mul, show 1 - β - 1 = -β by ring]; ring

private lemma secant_caputo_zero_err {g : ℝ → ℝ} {T_ext B k t₁ tstar β : ℝ}
    (hk : 0 < k) (ht1 : 0 < t₁) (ht1T : t₁ ≤ T_ext) (htsk : tstar ≤ k) (htsp : 0 < tstar)
    (htT : tstar ≤ T_ext) (hc : max t₁ tstar ≤ k) (hβ1 : β < 1)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    |caputoDeriv β 0 g tstar - (tstar ^ (1 - β) / Real.Gamma (2 - β)) * ((g t₁ - g 0) / t₁)| ≤
      B / Real.Gamma (2 - β) * k ^ (2 - β) := by
  have hB_nn := (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr (htsp.le.trans htT)) 0 (by omega))
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β); set c₁ := max t₁ tstar
  have hbd := secant_caputo_piece_err le_rfl htsp.le le_rfl htT hβ1 hg hB
    (slope := (g t₁ - g 0) / t₁) (C := B * c₁) fun s hs ↦ by
      rw [show (g t₁ - g 0) / t₁ = (g t₁ - g 0) / (t₁ - 0) by ring]
      exact (secant_deriv_bound_Ioo (c₀ := 0) (c₁ := c₁) le_rfl (max_le ht1T htT)
        ⟨le_rfl, by positivity⟩ ⟨ht1.le, le_max_left _ _⟩ ht1
        ⟨hs.1, lt_of_lt_of_le hs.2 (le_max_right _ _)⟩ hg hB).trans_eq (by rw [sub_zero])
  have hpow : c₁ * tstar ^ (1 - β) ≤ k ^ (2 - β) := by
    rw [← rpow_one_add hk]
    exact mul_le_mul hc (Real.rpow_le_rpow htsp.le htsk (by linarith)) (by positivity) hk.le
  rw [sub_zero, sub_self, Real.zero_rpow (by linarith : 1 - β ≠ 0), sub_zero] at hbd
  rw [caputoDeriv_eq_inv_Gamma_integral]
  exact hbd.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hpow (by positivity)))

/-- Initial-shift Caputo consistency bound at `t_α = α k` (`\label{15}`–`\label{16a}`). -/
theorem abs_caputoDeriv_sub_discreteCaputoInitAlpha_le {g : ℝ → ℝ} {T_ext B k α β : ℝ}
    (hk : 0 < k) (hα0 : 0 < α) (hα1 : α ≤ 1) (hαT : α * k ≤ T_ext) (hβ1 : β < 1)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    |caputoDeriv β 0 g (gridNodeTShift k α 0) -
        discreteCaputoInitAlpha k α β (g 0) (g (gridNodeTShift k α 0))| ≤
      B / Real.Gamma (2 - β) * k ^ (2 - β) := by
  set tα := gridNodeTShift k α 0; have htα : tα = α * k := gridNodeTShift_zero k α
  have htα_pos : 0 < tα := by rw [htα]; positivity
  rw [show discreteCaputoInitAlpha k α β (g 0) (g tα) =
      (tα ^ (1 - β) / Real.Gamma (2 - β)) * ((g tα - g 0) / tα) by
    rw [discreteCaputoInitAlpha_def, thetaWeightInitAlpha_def, initAlphaTimeDiff_apply, htα,
      Real.mul_rpow hα0.le hk.le, ← show α ^ (1 - β) * α⁻¹ = α ^ (-β) by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hα0]; congr 1; ring]
    field_simp [hα0.ne', hk.ne']]
  exact secant_caputo_zero_err hk htα_pos (by rw [htα]; exact hαT) (by rw [htα]; nlinarith)
    htα_pos (by rw [htα]; exact hαT) (max_le (by rw [htα]; nlinarith) (by rw [htα]; nlinarith))
    hβ1 hg hB

/-- Constant factor in Lemma 3.1 pointwise and `L^2` Caputo consistency bounds. -/
def caputoConsistencyConst (T_ext β B : ℝ) : ℝ :=
  B / Real.Gamma (2 - β) * ((13 / 12 : ℝ) * max 1 T_ext + 2) + B / (4 * Real.Gamma (1 - β))

lemma caputoConsistencyConst_def (T_ext β B : ℝ) :
    caputoConsistencyConst T_ext β B = B / Real.Gamma (2 - β) *
      ((13 / 12 : ℝ) * max 1 T_ext + 2) + B / (4 * Real.Gamma (1 - β)) := by rfl

lemma caputoConsistencyConst_nonneg {T_ext β B : ℝ} (hB : 0 ≤ B) (hβ1 : β < 1) :
    0 ≤ caputoConsistencyConst T_ext β B := by
  have hG1 := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β)
  have hmax : 0 ≤ max 1 T_ext := le_max_of_le_left zero_le_one
  rw [caputoConsistencyConst_def]; positivity

lemma caputoConsistencyConst_pos {T_ext β B : ℝ} (hB : 0 < B) (hβ1 : β < 1) :
    0 < caputoConsistencyConst T_ext β B := by
  have hG1 := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β)
  have hmax : 0 ≤ max 1 T_ext := le_max_of_le_left zero_le_one
  rw [caputoConsistencyConst_def]; positivity

/-- Uniform Caputo consistency constant independent of `β ∈ (0, 1)`. -/
def caputoConsistencyConstUnif (T_ext B : ℝ) : ℝ :=
  B * Real.exp 2 * ((13 / 12 : ℝ) * max 1 T_ext + 9 / 4)

lemma caputoConsistencyConstUnif_def (T_ext B : ℝ) :
    caputoConsistencyConstUnif T_ext B =
      B * Real.exp 2 * ((13 / 12 : ℝ) * max 1 T_ext + 9 / 4) := by rfl

lemma caputoConsistencyConstUnif_nonneg {T_ext B : ℝ} (hB : 0 ≤ B) :
    0 ≤ caputoConsistencyConstUnif T_ext B := by
  have hmax : 0 ≤ max 1 T_ext := le_max_of_le_left zero_le_one
  rw [caputoConsistencyConstUnif_def]; positivity

lemma caputoConsistencyConst_le_unif {T_ext β B : ℝ} (hB : 0 ≤ B) (hβ0 : 0 < β) (hβ1 : β < 1) :
    caputoConsistencyConst T_ext β B ≤ caputoConsistencyConstUnif T_ext B := by
  rw [caputoConsistencyConst_def, caputoConsistencyConstUnif_def]
  have hG2 : B / Real.Gamma (2 - β) ≤ B * Real.exp 2 := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_Gamma_two_sub_le hβ1) hB
  have hG1 : B / (4 * Real.Gamma (1 - β)) ≤ (1 / 4 : ℝ) * (B * Real.exp 2) := by
    rw [show B / (4 * Real.Gamma (1 - β)) = (1 / 4 : ℝ) * (B * (Real.Gamma (1 - β))⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_Gamma_one_sub_le hβ0 hβ1) hB) (by norm_num)
  have hmax : 0 ≤ (13 / 12 : ℝ) * max 1 T_ext + 2 := by
    have : (0 : ℝ) ≤ max 1 T_ext := le_max_of_le_left zero_le_one; positivity
  nlinarith

private def quadCaputoTailSum (g : ℝ → ℝ) (k α β : ℝ) (n off : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), k ^ (1 - β) / Real.Gamma (2 - β) *
    ((caputoTD ((n + 1 : ℝ) + α - i) β - caputoTF ((n + 1 : ℝ) + α - i) β) *
        ((g (gridNodeHalfT k (2 * i + off + 1)) - g (gridNodeHalfT k (2 * i + off))) / (k / 2)) +
      caputoTF ((n + 1 : ℝ) + α - i) β *
        ((g (gridNodeHalfT k (2 * i + off + 2)) - g (gridNodeHalfT k (2 * i + off + 1))) /
          (k / 2)))) +
    k ^ (1 - β) / Real.Gamma (2 - β) * α ^ (1 - β) *
      ((g (gridNodeHalfT k (2 * n + 2 + off)) - g (gridNodeHalfT k (2 * n + 1 + off))) / (k / 2))

private lemma caputo_quad_plus_tail_err {g : ℝ → ℝ} {T_ext B k α β : ℝ} (n off : ℕ)
    (hk : 0 < k) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ht : gridNodeTShift k α (2 * n + 2 + off) ≤ T_ext) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    let t_start := gridNodeHalfT k off; let tstar := gridNodeTShift k α (2 * n + 2 + off)
    |(Real.Gamma (1 - β))⁻¹ * (∫ s in Set.Ioo t_start tstar, (tstar - s) ^ (-β) * deriv g s) -
        quadCaputoTailSum g k α β n off| ≤
      (B / Real.Gamma (2 - β) * ((13 / 12 : ℝ) * max 1 T_ext + 1)) * k ^ (2 - β) := by
  intro t_start tstar
  have hkT : k ≤ T_ext := le_trans (by
    rw [gridNodeTShift_def]; have : (2 : ℝ) ≤ ((2 * n + 2 + off : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * n + 2 + off)
    nlinarith) ht
  have hB_nn := (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr (hk.le.trans hkT)) 0 (by omega))
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β)
  set tmid := t_start + ((n + 1 : ℕ) : ℝ) * k
  have hts_nn : 0 ≤ t_start := by dsimp [t_start]; rw [gridNodeHalfT_def]; positivity
  have htmid_eq : tmid = gridNodeHalfT k (2 * n + 2 + off) := by
    dsimp [tmid, t_start]; simp only [gridNodeHalfT_def]; push_cast; ring
  have htstar_eq : tstar = tmid + α * k := by dsimp [tstar]; rw [gridNodeTShift_eq_add, htmid_eq]
  have hts_mid : t_start ≤ tmid := le_add_of_nonneg_right (by positivity)
  have hmid_star : tmid ≤ tstar := by rw [htstar_eq]; linarith [mul_pos hα0 hk]
  have htstar_pos : 0 < tstar := by dsimp [tstar]; rw [gridNodeTShift_def]; positivity
  have hstep : ∀ m : ℕ, t_start + (m : ℝ) * k ≤ tstar →
      (∑ i ∈ Finset.range m, ∫ s in Set.Ioo (t_start + (i : ℝ) * k)
          (t_start + ((i + 1 : ℕ) : ℝ) * k), (tstar - s) ^ (-β) * deriv g s) =
        ∫ s in Set.Ioo t_start (t_start + (m : ℝ) * k), (tstar - s) ^ (-β) * deriv g s := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      intro hm; have hm' : t_start + (m : ℝ) * k ≤ tstar := by push_cast at hm; nlinarith
      rw [Finset.sum_range_succ, ih hm', ← integral_Ioo_split (by nlinarith)
        (by push_cast; nlinarith) (integrableOn_sub_rpow_mul_deriv hts_nn (by nlinarith) hm' ht
          hβ1 hg hB) (integrableOn_sub_rpow_mul_deriv (by positivity) (by push_cast; nlinarith)
          hm ht hβ1 hg hB)]
  have hquad : |(Real.Gamma (1 - β))⁻¹ *
        (∫ s in Set.Ioo t_start tmid, (tstar - s) ^ (-β) * deriv g s) -
      ∑ i ∈ Finset.range (n + 1), k ^ (1 - β) / Real.Gamma (2 - β) *
        ((caputoTD ((n + 1 : ℝ) + α - i) β - caputoTF ((n + 1 : ℝ) + α - i) β) *
            ((g (gridNodeHalfT k (2 * i + off + 1)) - g (gridNodeHalfT k (2 * i + off))) /
              (k / 2)) +
          caputoTF ((n + 1 : ℝ) + α - i) β *
            ((g (gridNodeHalfT k (2 * i + off + 2)) - g (gridNodeHalfT k (2 * i + off + 1))) /
              (k / 2)))| ≤ (13 / 12 : ℝ) * B / Real.Gamma (2 - β) * (k ^ 2 * tstar ^ (1 - β)) := by
    rw [← hstep (n + 1) hmid_star, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i : ℕ ↦
      (13 / 12 : ℝ) * B * k ^ 2 / Real.Gamma (2 - β) *
        ((tstar - (t_start + (i : ℝ) * k)) ^ (1 - β) -
          (tstar - (t_start + ((i + 1 : ℕ) : ℝ) * k)) ^ (1 - β))) fun i hi ↦ ?_).trans ?_)
    · rw [Finset.mem_range] at hi; set t₀ := t_start + (i : ℝ) * k
      have hlt_i : t₀ + k < tstar := by
        have : ((i : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n + 1)
        rw [htstar_eq]; dsimp [t₀, tmid]; nlinarith [mul_pos hα0 hk]
      have hg0 : gridNodeHalfT k (2 * i + off) = t₀ := by
        dsimp [t₀, t_start]; simp only [gridNodeHalfT_def]; push_cast; ring
      have hg1 : gridNodeHalfT k (2 * i + off + 1) = t₀ + k / 2 := by rw [gridNodeHalfT_succ, hg0]
      have hg2 : gridNodeHalfT k (2 * i + off + 2) = t₀ + k := by
        rw [show 2 * i + off + 2 = (2 * i + off + 1) + 1 by omega, gridNodeHalfT_succ, hg1]; ring
      have hq_int := integrableOn_sub_rpow_mul_cont (tstar := tstar) (by linarith : t₀ ≤ t₀ + k)
        hlt_i.le hβ1 (by simp only [quadInterpDeriv_def]; fun_prop :
          Continuous (fun s ↦ quadInterpDeriv k g t₀ s)).continuousOn
      rw [show t_start + ((i + 1 : ℕ) : ℝ) * k = t₀ + k by dsimp [t₀]; push_cast; ring, hg0, hg1,
        hg2, ← show (tstar - t₀) / k = (n + 1 : ℝ) + α - (i : ℝ) by
          rw [htstar_eq]; dsimp [t₀, tmid]; push_cast; field_simp [hk.ne']; ring,
        ← caputo_quadInterpDeriv_integral_eq hk hβ1 hlt_i, ← mul_sub,
        ← integral_sub (integrableOn_sub_rpow_mul_deriv (by dsimp [t₀]; positivity) (by linarith)
          hlt_i.le ht hβ1 hg hB) hq_int,
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (mul_sub ((tstar - s) ^ (-β)) _ _).symm]
      exact integral_sub_rpow_abs_bound (by linarith) hlt_i.le hβ1 fun s hs ↦
        abs_deriv_sub_quadInterpDeriv_le hk (by dsimp [t₀]; positivity) (by linarith) hs hg hB
    · rw [← Finset.mul_sum, Finset.sum_range_sub'
        (fun i : ℕ ↦ (tstar - (t_start + (i : ℝ) * k)) ^ (1 - β)) (n + 1)]
      simp only [Nat.cast_zero, zero_mul, add_zero,
        show t_start + ((n + 1 : ℕ) : ℝ) * k = tmid from rfl]
      have := Real.rpow_nonneg (sub_nonneg.mpr hmid_star) (1 - β)
      have := Real.rpow_le_rpow (sub_nonneg.mpr (hts_mid.trans hmid_star))
        (show tstar - t_start ≤ tstar by linarith) (by linarith : 0 ≤ 1 - β)
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (by ring)
  have hsub_t : tstar - tmid = α * k := by linarith
  have htail : |(Real.Gamma (1 - β))⁻¹ *
        (∫ s in Set.Ioo tmid tstar, (tstar - s) ^ (-β) * deriv g s) -
      k ^ (1 - β) / Real.Gamma (2 - β) * α ^ (1 - β) *
        ((g (gridNodeHalfT k (2 * n + 2 + off)) - g (gridNodeHalfT k (2 * n + 1 + off))) /
          (k / 2))| ≤ B / Real.Gamma (2 - β) * k ^ (2 - β) := by
    have hp : tmid - k / 2 = gridNodeHalfT k (2 * n + 1 + off) := by
      rw [htmid_eq, show 2 * n + 2 + off = (2 * n + 1 + off) + 1 by omega, gridNodeHalfT_succ]; ring
    have htm_half : 0 ≤ tmid - k / 2 := by rw [hp, gridNodeHalfT_def]; positivity
    rw [show k ^ (1 - β) / Real.Gamma (2 - β) * α ^ (1 - β) *
        ((g (gridNodeHalfT k (2 * n + 2 + off)) - g (gridNodeHalfT k (2 * n + 1 + off))) /
          (k / 2)) = (((tstar - tmid) ^ (1 - β) - (tstar - tstar) ^ (1 - β)) /
        Real.Gamma (2 - β)) * ((g tmid - g (tmid - k / 2)) / (tmid - (tmid - k / 2))) by
      rw [hsub_t, sub_self, Real.zero_rpow (by linarith : 1 - β ≠ 0), sub_zero,
        Real.mul_rpow hα0.le hk.le, show tmid - (tmid - k / 2) = k / 2 by ring, hp, htmid_eq]; ring]
    have hbd := secant_caputo_piece_err (by linarith [htm_half]) hmid_star le_rfl ht hβ1 hg hB
      (slope := (g tmid - g (tmid - k / 2)) / (tmid - (tmid - k / 2))) (C := B * k) fun s hs ↦
        (secant_deriv_bound_Ioo (c₀ := tmid - k / 2) (c₁ := tstar) htm_half ht
          ⟨le_rfl, by linarith⟩ ⟨by linarith, hmid_star⟩ (by linarith)
          ⟨by linarith [hs.1], hs.2⟩ hg hB).trans
          (mul_le_mul_of_nonneg_left (by rw [htstar_eq]; nlinarith) hB_nn)
    have hk_pow : k * (α * k) ^ (1 - β) ≤ k ^ (2 - β) := by
      rw [← rpow_one_add hk]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)) hk.le
    refine hbd.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk_pow (by positivity)))
    rw [hsub_t, sub_self, Real.zero_rpow (by linarith : 1 - β ≠ 0), sub_zero]; ring
  have hk_bound : k ^ 2 * tstar ^ (1 - β) ≤ max 1 T_ext * k ^ (2 - β) := by
    have hmax : 0 < max 1 T_ext := lt_of_lt_of_le zero_lt_one (le_max_left 1 T_ext)
    have hprod : k ^ β * tstar ^ (1 - β) ≤ max 1 T_ext :=
      (mul_le_mul (Real.rpow_le_rpow hk.le (hkT.trans (le_max_right 1 T_ext)) hβ0.le)
        (Real.rpow_le_rpow htstar_pos.le (ht.trans (le_max_right 1 T_ext)) (by linarith))
        (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hmax, add_sub_cancel, Real.rpow_one])
    refine (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hk.le _)).trans_eq' ?_
    rw [show (k ^ β * tstar ^ (1 - β)) * k ^ (2 - β) = (k ^ β * k ^ (2 - β)) * tstar ^ (1 - β)
      by ring, ← Real.rpow_add hk, show β + (2 - β) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [quadCaputoTailSum, integral_Ioo_split hts_mid hmid_star
      (integrableOn_sub_rpow_mul_deriv hts_nn hts_mid hmid_star ht hβ1 hg hB)
      (integrableOn_sub_rpow_mul_deriv (hts_nn.trans hts_mid) hmid_star le_rfl ht hβ1 hg hB),
    mul_add, show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) from
      fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans ((add_le_add hquad htail).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hk_bound (by positivity)) le_rfl).trans_eq (by ring)))

private lemma sum_pairs_split (f : ℕ → ℝ) (r : ℕ) :
    ∑ m ∈ Finset.range (2 * r), f m = ∑ i ∈ Finset.range r, (f (2 * i) + f (2 * i + 1)) := by
  induction r with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_paired_weights (g : ℝ → ℝ) (k α β : ℝ) (n off : ℕ) (w : ℕ → ℝ)
    (heven : ∀ i < n, w (2 * i + off) = k ^ (1 - β) / Real.Gamma (2 - β) *
      (caputoTD ((n + 1 : ℝ) + α - i) β - caputoTF ((n + 1 : ℝ) + α - i) β))
    (hodd : ∀ i < n, w (2 * i + off + 1) = k ^ (1 - β) / Real.Gamma (2 - β) *
      caputoTF ((n + 1 : ℝ) + α - i) β)
    (hlast1 : w (2 * n + off) = k ^ (1 - β) / Real.Gamma (2 - β) *
      (caputoTD (1 + α) β - caputoTF (1 + α) β))
    (hlast2 : w (2 * n + off + 1) = k ^ (1 - β) / Real.Gamma (2 - β) *
      (caputoTF (1 + α) β + α ^ (1 - β))) :
    (∑ m ∈ Finset.range (2 * n + 2), w (m + off) *
      ((g (gridNodeHalfT k (m + off + 1)) - g (gridNodeHalfT k (m + off))) / (k / 2))) =
    quadCaputoTailSum g k α β n off := by
  rw [quadCaputoTailSum, show 2 * n + 2 = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, sum_pairs_split _ n, Finset.sum_range_succ (n := n),
    show 2 * n + 1 + off = 2 * n + off + 1 by omega,
    show 2 * n + off + 1 + 1 = 2 * n + 2 + off by omega,
    show 2 * n + 1 + 1 + off = 2 * n + 2 + off by omega, hlast1, hlast2,
    show (n + 1 : ℝ) + α - (n : ℝ) = 1 + α by ring]
  have hsum : ∀ i ∈ Finset.range n,
      w (2 * i + off) *
          ((g (gridNodeHalfT k (2 * i + off + 1)) -
            g (gridNodeHalfT k (2 * i + off))) / (k / 2)) +
        w (2 * i + 1 + off) *
          ((g (gridNodeHalfT k (2 * i + 1 + off + 1)) -
            g (gridNodeHalfT k (2 * i + 1 + off))) / (k / 2)) =
      k ^ (1 - β) / Real.Gamma (2 - β) *
        ((caputoTD ((n + 1 : ℝ) + α - i) β - caputoTF ((n + 1 : ℝ) + α - i) β) *
            ((g (gridNodeHalfT k (2 * i + off + 1)) -
              g (gridNodeHalfT k (2 * i + off))) / (k / 2)) +
          caputoTF ((n + 1 : ℝ) + α - i) β *
            ((g (gridNodeHalfT k (2 * i + off + 2)) -
              g (gridNodeHalfT k (2 * i + off + 1))) / (k / 2))) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [show 2 * i + 1 + off = 2 * i + off + 1 by omega,
      show 2 * i + off + 1 + 1 = 2 * i + off + 2 by omega, heven i hi, hodd i hi]; ring
  rw [Finset.sum_congr rfl hsum]; ring

/-- Full-step pointwise Caputo consistency
(`|cD_{0t}^β g(t_{n+1+α}) - cΔ_{0t}^β g^{n+1+α}| ≤ C k^{2 - β}`). -/
theorem abs_caputoDeriv_sub_discreteCaputoFull_le {g : ℝ → ℝ} {T_ext B k α β : ℝ} {n : ℕ}
    (hk : 0 < k) (hα0 : 0 < α) (hα1 : α < 1 / 2) (ht : gridNodeTShift k α (2 * n + 2) ≤ T_ext)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    |caputoDeriv β 0 g (gridNodeTShift k α (2 * n + 2)) -
        discreteCaputoFull k α β (fun m ↦ g (gridNodeHalfT k m)) n| ≤
      caputoConsistencyConst T_ext β B * k ^ (2 - β) := by
  have hkT : k ≤ T_ext := le_trans (by
    rw [gridNodeTShift_def]
    have h2 : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n + 2)
    exact le_mul_of_one_le_left hk.le (by linarith)) ht
  have hB_nn := (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr (hk.le.trans hkT)) 0 (by omega))
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - β)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β)
  have hdisc : discreteCaputoFull k α β (fun m ↦ g (gridNodeHalfT k m)) n =
      quadCaputoTailSum g k α β n 0 := by
    simpa [discreteCaputoFull_def] using sum_paired_weights g k α β n 0 (thetaWeightFull k α β n)
      (fun i hi ↦ by rw [add_zero, thetaWeightFull_def, caputoCoeffFull_even hi.le])
      (fun i hi ↦ by rw [add_zero, thetaWeightFull_def, caputoCoeffFull_odd hi])
      (by rw [add_zero, thetaWeightFull_def, caputoCoeffFull_even le_rfl,
        show (n + 1 : ℝ) + α - (n : ℝ) = 1 + α by ring])
      (by rw [add_zero, thetaWeightFull_def, caputoCoeffFull_last])
  have herr := caputo_quad_plus_tail_err (g := g) n 0 hk hα0 hα1 ht hβ0 hβ1 hg hB
  rw [gridNodeHalfT_zero] at herr; rw [caputoDeriv_eq_inv_Gamma_integral, hdisc]
  refine herr.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk.le _))
  rw [caputoConsistencyConst_def]; linarith [show 0 ≤ B / Real.Gamma (2 - β) by positivity,
    show 0 ≤ B / (4 * Real.Gamma (1 - β)) by positivity]

/-- Repaired half-step pointwise Caputo consistency
(`|cD_{0t}^β g(t_{n+1/2+α}) - cΔ_{0t}^β g^{n+1/2+α}| ≤ C k^{2 - β}`). -/
theorem abs_caputoDeriv_sub_discreteCaputoHalfRepaired_le {g : ℝ → ℝ} {T_ext B k α β : ℝ} {n : ℕ}
    (hk : 0 < k) (hkT : k ≤ T_ext) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ht : gridNodeTShift k α (2 * n + 1) ≤ T_ext) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hg : ContDiffOn ℝ 3 g (Set.Icc 0 T_ext))
    (hB : ∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r g t| ≤ B) :
    |caputoDeriv β 0 g (gridNodeTShift k α (2 * n + 1)) -
        discreteCaputoHalfRepaired k α β (fun m ↦ g (gridNodeHalfT k m)) n| ≤
      caputoConsistencyConst T_ext β B * k ^ (2 - β) := by
  have hB_nn := (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr (hk.le.trans hkT)) 0 (by omega))
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - β)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - β)
  cases n with
  | zero =>
    set tstar := gridNodeTShift k α 1
    have htstar_eq : tstar = (1 / 2 + α) * k := by
      rw [show tstar = gridNodeTShift k α 1 by rfl, gridNodeTShift_def]; push_cast; ring
    rw [show discreteCaputoHalfRepaired k α β (fun m ↦ g (gridNodeHalfT k m)) 0 =
        (tstar ^ (1 - β) / Real.Gamma (2 - β)) * ((g (k / 2) - g 0) / (k / 2)) by
      rw [discreteCaputoHalfRepaired_def, Finset.range_one, Finset.sum_singleton,
        thetaWeightHalfRepaired_def, caputoCoeffHalfRepaired_zero_zero, gridNodeHalfT_zero,
        gridNodeHalfT_succ, gridNodeHalfT_zero, zero_add, htstar_eq,
        Real.mul_rpow (by linarith : 0 ≤ 1 / 2 + α) hk.le]; ring]
    refine (secant_caputo_zero_err hk (by positivity) (by linarith) (by rw [htstar_eq]; nlinarith)
      (by rw [htstar_eq]; positivity) ht (max_le (by linarith) (by rw [htstar_eq]; nlinarith))
      hβ1 hg hB).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk.le _))
    rw [caputoConsistencyConst_def]; have := le_max_left (1 : ℝ) T_ext
    nlinarith [show 0 ≤ B / Real.Gamma (2 - β) by positivity,
      show 0 ≤ B / (4 * Real.Gamma (1 - β)) by positivity]
  | succ n =>
    set t_half := gridNodeHalfT k 1; set tstar := gridNodeTShift k α (2 * n + 2 + 1)
    have ht_half_eq : t_half = k / 2 := by
      dsimp [t_half]; rw [gridNodeHalfT_succ, gridNodeHalfT_zero, zero_add]
    have ht_half_pos : 0 < t_half := by rw [ht_half_eq]; positivity
    have hts0 : tstar = ((n + 1 : ℝ) + 1 / 2 + α) * k := by
      dsimp [tstar]; rw [gridNodeTShift_def]; push_cast; ring
    have hts1 : tstar - t_half = ((n + 1 : ℝ) + α) * k := by rw [hts0, ht_half_eq]; ring
    have hth_le : t_half ≤ tstar := by rw [← sub_nonneg, hts1]; positivity
    change |caputoDeriv β 0 g tstar - _| ≤ _
    rw [show gridNodeTShift k α (2 * (n + 1) + 1) = tstar from rfl] at ht
    have hmvt_pow : tstar ^ (1 - β) - (tstar - t_half) ^ (1 - β) ≤
        (1 - β) * k ^ (1 - β) * (1 / 2) := by
      set X := (n + 1 : ℝ) + α
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (1 - β))
        (fun x ↦ (1 - β) * x ^ (-β)) (by linarith : X < X + 1 / 2)
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1]))
        fun x hx ↦ by
          have h := Real.hasDerivAt_rpow_const (x := x) (p := 1 - β) (Or.inl (by linarith [hx.1]))
          rwa [show (1 - β) - 1 = -β by ring] at h
      have hξ_pow : ξ ^ (-β) ≤ 1 := by
        rw [Real.rpow_neg (by linarith [hξ.1])]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hξ.1]) hβ0.le)
      have hdiff_X : (X + 1 / 2) ^ (1 - β) - X ^ (1 - β) ≤ (1 - β) / 2 := by
        rw [show (X + 1 / 2) ^ (1 - β) - X ^ (1 - β) = ((1 - β) * ξ ^ (-β)) * (X + 1 / 2 - X)
          from by rw [hslope]; field_simp]; nlinarith [show (0 : ℝ) < 1 - β by linarith]
      rw [hts1, hts0, show (n + 1 : ℝ) + 1 / 2 + α = X + 1 / 2 by ring,
        Real.mul_rpow (by linarith : 0 ≤ X + 1 / 2) hk.le,
        Real.mul_rpow (by linarith : 0 ≤ X) hk.le, ← sub_mul]
      exact (mul_le_mul_of_nonneg_right hdiff_X (Real.rpow_nonneg hk.le _)).trans_eq (by ring)
    have h0_err : |(Real.Gamma (1 - β))⁻¹ *
          (∫ s in Set.Ioo 0 t_half, (tstar - s) ^ (-β) * deriv g s) -
        thetaWeightHalfRepaired k α β (n + 1) 0 *
          ((g (gridNodeHalfT k 1) - g (gridNodeHalfT k 0)) / (k / 2))| ≤
        B / (4 * Real.Gamma (1 - β)) * k ^ (2 - β) := by
      have hbd := secant_caputo_piece_err le_rfl ht_half_pos.le hth_le ht hβ1 hg hB
        (slope := (g (gridNodeHalfT k 1) - g (gridNodeHalfT k 0)) / (k / 2))
        (C := B * (k / 2)) fun s hs ↦ by
          rw [gridNodeHalfT_zero, show gridNodeHalfT k 1 = t_half from rfl,
            show (g t_half - g 0) / (k / 2) = (g t_half - g 0) / (t_half - 0) by
              rw [ht_half_eq]; ring]
          exact (secant_deriv_bound_Ioo (c₀ := 0) (c₁ := t_half) le_rfl (hth_le.trans ht)
            ⟨le_rfl, ht_half_pos.le⟩ ⟨ht_half_pos.le, le_rfl⟩ ht_half_pos hs hg hB).trans_eq
            (by rw [sub_zero, ht_half_eq])
      rw [show thetaWeightHalfRepaired k α β (n + 1) 0 *
          ((g (gridNodeHalfT k 1) - g (gridNodeHalfT k 0)) / (k / 2)) =
          (((tstar - 0) ^ (1 - β) - (tstar - t_half) ^ (1 - β)) / Real.Gamma (2 - β)) *
            ((g (gridNodeHalfT k 1) - g (gridNodeHalfT k 0)) / (k / 2)) by
        rw [sub_zero, thetaWeightHalfRepaired_def, caputoCoeffHalfRepaired_succ_zero, hts1, hts0,
          Real.mul_rpow (by positivity) hk.le, Real.mul_rpow (by positivity) hk.le]; ring]
      refine hbd.trans (le_trans (show B * (k / 2) / Real.Gamma (2 - β) *
          ((tstar - 0) ^ (1 - β) - (tstar - t_half) ^ (1 - β)) ≤
          B * (k / 2) / Real.Gamma (2 - β) * ((1 - β) * k ^ (1 - β) * (1 / 2)) by
          rw [sub_zero]; exact mul_le_mul_of_nonneg_left hmvt_pow (by positivity)) (le_of_eq ?_))
      rw [gamma_two_sub (by linarith), ← rpow_one_add hk]
      field_simp [hG1.ne', show (1 - β : ℝ) ≠ 0 by linarith]; ring
    have hdisc : discreteCaputoHalfRepaired k α β (fun m ↦ g (gridNodeHalfT k m)) (n + 1) =
        thetaWeightHalfRepaired k α β (n + 1) 0 *
            ((g (gridNodeHalfT k 1) - g (gridNodeHalfT k 0)) / (k / 2)) +
          quadCaputoTailSum g k α β n 1 := by
      rw [discreteCaputoHalfRepaired_def, show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega,
        Finset.sum_range_succ', zero_add, add_comm]
      exact congrArg (_ + ·) (sum_paired_weights g k α β n 1
        (thetaWeightHalfRepaired k α β (n + 1))
        (fun i hi ↦ by rw [thetaWeightHalfRepaired_def, caputoCoeffHalfRepaired_succ_odd hi.le])
        (fun i hi ↦ by rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, thetaWeightHalfRepaired_def,
          caputoCoeffHalfRepaired_succ_even hi])
        (by rw [thetaWeightHalfRepaired_def, caputoCoeffHalfRepaired_succ_odd le_rfl,
          show (n + 1 : ℝ) + α - (n : ℝ) = 1 + α by ring])
        (by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, thetaWeightHalfRepaired_def,
          caputoCoeffHalfRepaired_succ_last]))
    have herr := caputo_quad_plus_tail_err (g := g) n 1 hk hα0 hα1 ht hβ0 hβ1 hg hB
    rw [caputoDeriv_eq_inv_Gamma_integral,
      integral_Ioo_split ht_half_pos.le hth_le
        (integrableOn_sub_rpow_mul_deriv le_rfl ht_half_pos.le hth_le ht hβ1 hg hB)
        (integrableOn_sub_rpow_mul_deriv ht_half_pos.le hth_le le_rfl ht hβ1 hg hB),
      mul_add, hdisc, show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) from
        fun _ _ _ _ ↦ by ring]
    refine (abs_add_le _ _).trans ((add_le_add h0_err herr).trans ?_)
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk.le _)
    rw [caputoConsistencyConst_def]; linarith [show 0 ≤ B / Real.Gamma (2 - β) by positivity]

end PointwiseCaputoConsistency

/-! ### 2. Lemma 3.1 (`\label{l1}`, eq `(36)`) in `gridNorm` & Counterexample -/

section Lemma31AndCounterexample

private lemma gridNorm_le_of_entrywise_le {L₀ L C : ℝ} {M : ℕ} (hL : L₀ ≤ L) (hM : 0 < M)
    (hC : 0 ≤ C) {v : Fin (M + 1) → ℝ} (hv : ∀ j, 2 ≤ j → j ≤ M - 2 → |valAt v j| ≤ C) :
    gridNorm (gridStepX L₀ L M) v ≤ Real.sqrt (L - L₀) * C := by
  set h := gridStepX L₀ L M
  have hsum : h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt v j ^ 2 ≤ (L - L₀) * C ^ 2 := by
    have hle : ∑ j ∈ Finset.Icc 2 (M - 2), valAt v j ^ 2 ≤ (M : ℝ) * C ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun j hj ↦ ?_).trans ?_
      · rw [Finset.mem_Icc] at hj; rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (valAt v j)]) (hv j hj.1 hj.2)
      · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M - 2 + 1 - 2 ≤ M))
          (sq_nonneg C)
    exact (mul_le_mul_of_nonneg_left hle (gridStepX_nonneg hL)).trans_eq <| by
      rw [← mul_assoc, mul_comm h (M : ℝ), mul_gridStepX hM]
  rw [gridNorm_def, gridNormSq_def, gridInner_def]; simp_rw [← sq]
  exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
    rw [Real.sqrt_mul (sub_nonneg.mpr hL), Real.sqrt_sq hC]

private lemma gridNorm_caputo_of_pt {L₀ L T T_ext β B : ℝ} {M N : ℕ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    {u : ℝ → ℝ → ℝ} (hu : IsBoundedContDiff63On L₀ L T_ext u B) (C : ℝ) (hC0 : 0 ≤ C)
    (op : ℝ → ℝ)
    (hpt : ∀ x ∈ Set.Icc L₀ L, ContDiffOn ℝ 3 (fun s ↦ u x s) (Set.Icc 0 T_ext) →
      (∀ t ∈ Set.Icc 0 T_ext, ∀ r ≤ 3, |iteratedDeriv r (fun s ↦ u x s) t| ≤ B) →
      |op x| ≤ C * gridStepT T N ^ (2 - β)) :
    gridNorm (gridStepX L₀ L M) (fun j : Fin (M + 1) ↦ op (gridNodeX L₀ (gridStepX L₀ L M) j.1)) ≤
      Real.sqrt (L - L₀) * C * gridStepT T N ^ (2 - β) := by
  refine (gridNorm_le_of_entrywise_le hL.le hM
    (mul_nonneg hC0 (Real.rpow_nonneg (gridStepT_pos hT hN).le _)) fun j _ hjM ↦ ?_).trans_eq
    (by ring)
  have hx := gridNodeX_mem_Icc hL.le hM (by omega : j ≤ M); rw [valAt_of_le _ (by omega)]
  exact hpt _ hx (hu.temporal_contDiffOn hx) fun t ht' r hr ↦ hu.abs_temporal_le hx ht' hr

/-- Lemma 3.1 (`\label{l1}`): full-step `L^2` Caputo consistency (`n < N`) for arbitrary
space-and-time variable order `β(x, t) ∈ (0, βbar]` with `βbar < 1`. -/
theorem gridNorm_caputoDeriv_sub_discreteCaputoFull_le {L₀ L T T_ext α βbar B : ℝ} {M N n : ℕ}
    {β : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    (hn : n < N) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let tstar := gridNodeTShift k α (2 * n + 2)
    gridNorm h (fun j : Fin (M + 1) ↦
      let x := gridNodeX L₀ h j.1
      caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
      discreteCaputoFull k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n) ≤
      Real.sqrt (L - L₀) * caputoConsistencyConstUnif T_ext B * k ^ (2 - βbar) := by
  intro h k tstar
  have hk := gridStepT_pos hT hN
  have ht_oc := gridNodeTShift_mem_Ioc hT hN hα0 (by omega : 2 * n + 2 ≤ 2 * N) hExt
  have ht_cc : tstar ∈ Set.Icc 0 T_ext := Set.Ioc_subset_Icc_self ht_oc
  refine gridNorm_caputo_of_pt (β := βbar) hL hT hM hN hu (caputoConsistencyConstUnif T_ext B)
    (caputoConsistencyConstUnif_nonneg hu.nonneg)
    (fun x ↦ caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
      discreteCaputoFull k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n)
    fun x hx hg hB ↦ ?_
  obtain ⟨hb0, hble⟩ := hβ x hx tstar ht_cc
  have hb1 : β x tstar < 1 := lt_of_le_of_lt hble hβ1
  calc |caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
          discreteCaputoFull k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n|
        ≤ caputoConsistencyConst T_ext (β x tstar) B * k ^ (2 - β x tstar) :=
          abs_caputoDeriv_sub_discreteCaputoFull_le hk hα0 hα1 ht_oc.2 hb0 hb1 hg hB
    _ ≤ caputoConsistencyConstUnif T_ext B * k ^ (2 - βbar) :=
          mul_le_mul (caputoConsistencyConst_le_unif hu.nonneg hb0 hb1)
            (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith))
            (Real.rpow_nonneg hk.le _) (caputoConsistencyConstUnif_nonneg hu.nonneg)

/-- Lemma 3.1 (`\label{l1}`): repaired half-step `L^2` Caputo consistency (`n < N`) for arbitrary
space-and-time variable order `β(x, t) ∈ (0, βbar]` with `βbar < 1`. -/
theorem gridNorm_caputoDeriv_sub_discreteCaputoHalfRepaired_le {L₀ L T T_ext α βbar B : ℝ}
    {M N n : ℕ} {β : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hT : 0 < T) (hM : 0 < M)
    (hN : 0 < N) (hn : n < N) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let tstar := gridNodeTShift k α (2 * n + 1)
    gridNorm h (fun j : Fin (M + 1) ↦
      let x := gridNodeX L₀ h j.1
      caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
      discreteCaputoHalfRepaired k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n) ≤
      Real.sqrt (L - L₀) * caputoConsistencyConstUnif T_ext B * k ^ (2 - βbar) := by
  intro h k tstar; have hk := gridStepT_pos hT hN
  have hkT : k ≤ T_ext := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hk_le : k ≤ T := by
      rw [show k = gridStepT T N from rfl, gridStepT_def]; exact div_le_self hT.le hN1
    linarith [mul_pos hα0 hk]
  have ht_oc := gridNodeTShift_mem_Ioc hT hN hα0 (by omega : 2 * n + 1 ≤ 2 * N) hExt
  have ht_cc : tstar ∈ Set.Icc 0 T_ext := Set.Ioc_subset_Icc_self ht_oc
  refine gridNorm_caputo_of_pt (β := βbar) hL hT hM hN hu (caputoConsistencyConstUnif T_ext B)
    (caputoConsistencyConstUnif_nonneg hu.nonneg)
    (fun x ↦ caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
      discreteCaputoHalfRepaired k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n)
    fun x hx hg hB ↦ ?_
  obtain ⟨hb0, hble⟩ := hβ x hx tstar ht_cc
  have hb1 : β x tstar < 1 := lt_of_le_of_lt hble hβ1
  calc |caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
          discreteCaputoHalfRepaired k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n|
        ≤ caputoConsistencyConst T_ext (β x tstar) B * k ^ (2 - β x tstar) :=
          abs_caputoDeriv_sub_discreteCaputoHalfRepaired_le hk hkT hα0 hα1 ht_oc.2 hb0 hb1 hg hB
    _ ≤ caputoConsistencyConstUnif T_ext B * k ^ (2 - βbar) :=
          mul_le_mul (caputoConsistencyConst_le_unif hu.nonneg hb0 hb1)
            (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith))
            (Real.rpow_nonneg hk.le _) (caputoConsistencyConstUnif_nonneg hu.nonneg)

/-- Initial-shift `L^2` Caputo consistency at `t_α = α k` for arbitrary space-and-time variable
order `β(x, t) ∈ (0, βbar]` with `βbar < 1`. -/
theorem gridNorm_caputoDeriv_sub_discreteCaputoInitAlpha_le {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {β : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    let tα := gridNodeTShift k α 0
    gridNorm h (fun j : Fin (M + 1) ↦
      let x := gridNodeX L₀ h j.1
      caputoDeriv (β x tα) 0 (fun s ↦ u x s) tα -
      discreteCaputoInitAlpha k α (β x tα) (u x 0) (u x tα)) ≤
      Real.sqrt (L - L₀) * (B * Real.exp 2) * k ^ (2 - βbar) := by
  intro h k tα
  have hk := gridStepT_pos hT hN
  have ht_oc := gridNodeTShift_mem_Ioc hT hN hα0 (Nat.zero_le (2 * N)) hExt
  have ht_cc : tα ∈ Set.Icc 0 T_ext := Set.Ioc_subset_Icc_self ht_oc
  refine gridNorm_caputo_of_pt (β := βbar) hL hT hM hN hu (B * Real.exp 2)
    (mul_nonneg hu.nonneg (Real.exp_pos 2).le)
    (fun x ↦ caputoDeriv (β x tα) 0 (fun s ↦ u x s) tα -
      discreteCaputoInitAlpha k α (β x tα) (u x 0) (u x tα))
    fun x hx hg hB ↦ ?_
  obtain ⟨_, hble⟩ := hβ x hx tα ht_cc
  have hb1 : β x tα < 1 := lt_of_le_of_lt hble hβ1
  have hG2 : B / Real.Gamma (2 - β x tα) ≤ B * Real.exp 2 := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_Gamma_two_sub_le hb1) hu.nonneg
  calc |caputoDeriv (β x tα) 0 (fun s ↦ u x s) tα -
          discreteCaputoInitAlpha k α (β x tα) (u x 0) (u x tα)|
        ≤ B / Real.Gamma (2 - β x tα) * k ^ (2 - β x tα) :=
          abs_caputoDeriv_sub_discreteCaputoInitAlpha_le hk hα0 (by linarith)
            (by linarith [mul_pos hα0 hk]) hb1 hg hB
    _ ≤ B * Real.exp 2 * k ^ (2 - βbar) :=
          mul_le_mul hG2 (Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith))
            (Real.rpow_nonneg hk.le _) (mul_nonneg hu.nonneg (Real.exp_pos 2).le)

/-- Lemma 3.1 (`\label{36}`, `s = 1`): maximum over `0 ≤ n ≤ N - 1` in `gridNorm` for arbitrary
space-and-time variable order `β(x, t) ∈ (0, βbar]`. -/
theorem sup_gridNorm_caputoDeriv_sub_discreteCaputoFull_le {L₀ L T T_ext α βbar B : ℝ} {M N : ℕ}
    {β : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ (fun n ↦
      let tstar := gridNodeTShift k α (2 * n + 2)
      gridNorm h (fun j : Fin (M + 1) ↦
        let x := gridNodeX L₀ h j.1
        caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
        discreteCaputoFull k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n)) ≤
      Real.sqrt (L - L₀) * caputoConsistencyConstUnif T_ext B * k ^ (2 - βbar) :=
  Finset.sup'_le _ _ fun _ hn ↦ gridNorm_caputoDeriv_sub_discreteCaputoFull_le
    hL hT hM hN (Finset.mem_range.mp hn) hα0 hα1 hβ1 hβ hk1 hExt hu

/-- Lemma 3.1 (`\label{36}`, `s = 1 / 2`): maximum over `0 ≤ n ≤ N - 1` in `gridNorm` for arbitrary
space-and-time variable order `β(x, t) ∈ (0, βbar]`. -/
theorem sup_gridNorm_caputoDeriv_sub_discreteCaputoHalfRepaired_le {L₀ L T T_ext α βbar B : ℝ}
    {M N : ℕ} {β : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hL : L₀ < L) (hT : 0 < T) (hM : 0 < M)
    (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ1 : βbar < 1)
    (hβ : ∀ x ∈ Set.Icc L₀ L, ∀ t ∈ Set.Icc 0 T_ext, 0 < β x t ∧ β x t ≤ βbar)
    (hk1 : gridStepT T N ≤ 1) (hExt : T + α * gridStepT T N ≤ T_ext)
    (hu : IsBoundedContDiff63On L₀ L T_ext u B) :
    let h := gridStepX L₀ L M; let k := gridStepT T N
    (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ (fun n ↦
      let tstar := gridNodeTShift k α (2 * n + 1)
      gridNorm h (fun j : Fin (M + 1) ↦
        let x := gridNodeX L₀ h j.1
        caputoDeriv (β x tstar) 0 (fun s ↦ u x s) tstar -
        discreteCaputoHalfRepaired k α (β x tstar) (fun m ↦ u x (gridNodeHalfT k m)) n)) ≤
      Real.sqrt (L - L₀) * caputoConsistencyConstUnif T_ext B * k ^ (2 - βbar) :=
  Finset.sup'_le _ _ fun _ hn ↦ gridNorm_caputoDeriv_sub_discreteCaputoHalfRepaired_le
    hL hT hM hN (Finset.mem_range.mp hn) hα0 hα1 hβ1 hβ hk1 hExt hu

private lemma iteratedDeriv_linear_time_le {c t : ℝ} {s : ℕ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hc : |c| ≤ 96) : |iteratedDeriv s (fun t' : ℝ ↦ t' * c) t| ≤ 192 := by
  have hder : deriv (fun t' : ℝ ↦ t' * c) = fun _ ↦ c := funext fun _ ↦ by simp
  rcases s with _ | _ | _
  · rw [iteratedDeriv_zero, abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg c]
  · rw [iteratedDeriv_one, hder]; linarith
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', hder,
      show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
      iteratedDeriv_fun_const_zero, abs_zero]; norm_num

/-- Counterexample showing `discreteCaputoHalfPaper` fails Lemma 3.1 (`O(k^{3/2})`) even for
`u(x, t) = t * x^2 * (1 - x)^2` on `[0, 1] × [0, 2]` with `β = 1/2`, `α = 1/4`: at `n = 0`,
`M = 4`, the `n = 0` initial weight `(1 / 2) α^{-β}` yields an `O(k^{1/2})` error. -/
theorem not_lemma31_discreteCaputoHalfPaper :
    let u : ℝ → ℝ → ℝ := fun x t ↦ t * x ^ 2 * (1 - x) ^ 2
    let h : ℝ := gridStepX 0 1 4
    (∃ B > 0, IsBoundedContDiff63On 0 1 2 u B) ∧
    ¬∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      let k := gridStepT 1 N
      gridNorm h (fun j : Fin 5 ↦
        caputoDeriv (1 / 2) 0 (fun s ↦ u (gridNodeX 0 h j.1) s) (gridNodeTShift k (1 / 4) 1) -
        discreteCaputoHalfPaper k (1 / 4) (1 / 2)
          (fun m ↦ u (gridNodeX 0 h j.1) (gridNodeHalfT k m)) 0) ≤
        C * k ^ (2 - (1 / 2 : ℝ)) := by
  intro u h; set φ : ℝ → ℝ := fun x ↦ x ^ 4 - 2 * x ^ 3 + x ^ 2
  have hu_eq : ∀ x t, u x t = t * φ x := fun x t ↦ by simp only [u, φ]; ring
  have hφ_sm : ContDiff ℝ 6 φ := (((contDiff_id.pow 4).sub (contDiff_const.mul
    (contDiff_id.pow 3))).add (contDiff_id.pow 2)).of_le le_top
  have hφ_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ r ≤ 6, |iteratedDeriv r φ x| ≤ 96 := fun x hx r _ ↦ by
    have hpow : ∀ m ≤ 4, |iteratedDeriv r (fun y : ℝ ↦ y ^ m) x| ≤ 24 := fun m _ ↦ by
      rw [iteratedDeriv_pow, abs_mul, Nat.abs_cast, abs_pow, abs_of_nonneg hx.1]
      have hdesc : (m.descFactorial r : ℝ) ≤ 24 := by
        rcases le_or_gt r 4 with _ | _
        · norm_cast; interval_cases m <;> interval_cases r <;> decide
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; norm_num
      exact (mul_le_mul hdesc (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 _) (by norm_num)).trans_eq
        (mul_one _)
    have hsm : ∀ m : ℕ, ContDiffAt ℝ r (fun y : ℝ ↦ y ^ m) x := fun m ↦
      (contDiff_id.pow m).contDiffAt.of_le le_top
    have hadd : iteratedDeriv r φ x = iteratedDeriv r (fun y : ℝ ↦ y ^ 4) x -
        2 * iteratedDeriv r (fun y : ℝ ↦ y ^ 3) x + iteratedDeriv r (fun y : ℝ ↦ y ^ 2) x := by
      rw [show φ = (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 3) + (fun y : ℝ ↦ y ^ 2) from rfl,
        iteratedDeriv_add ((hsm 4).sub (contDiffAt_const.mul (hsm 3))) (hsm 2),
        show (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 3) = (fun y : ℝ ↦ y ^ 4) - (fun y : ℝ ↦ 2 * y ^ 3)
          from rfl, iteratedDeriv_sub (hsm 4) (contDiffAt_const.mul (hsm 3)),
        iteratedDeriv_const_mul 2 (hsm 3)]
    have hsub := abs_sub (iteratedDeriv r (fun y : ℝ ↦ y ^ 4) x)
      (2 * iteratedDeriv r (fun y : ℝ ↦ y ^ 3) x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub; rw [hadd]
    have h4 := hpow 4 (by omega); have h3 := hpow 3 (by omega); have h2 := hpow 2 (by omega)
    exact (abs_add_le _ _).trans (by linarith)
  have hux : ∀ t' : ℝ, (fun y ↦ u y t') = fun y ↦ t' * φ y := fun t' ↦ funext fun y ↦ hu_eq y t'
  have hut : ∀ r ≤ 6, ∀ x : ℝ, (fun t' ↦ iteratedDeriv r (fun y ↦ u y t') x) =
      fun t' ↦ t' * iteratedDeriv r φ x := fun r hr x ↦ funext fun t' ↦ by
    rw [hux t', iteratedDeriv_const_mul t' (hφ_sm.contDiffAt.of_le (by exact_mod_cast hr))]
  constructor
  · refine ⟨192, by norm_num, (isBoundedContDiff63On_iff _ _ _ _ _).mpr ?_⟩
    refine ⟨by norm_num, fun t _ ↦ by rw [hux t]; exact (contDiff_const.mul hφ_sm).contDiffOn,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x hx r hr
      rw [hux t, iteratedDeriv_const_mul t (hφ_sm.contDiffAt.of_le (by exact_mod_cast hr)),
        abs_mul, abs_of_nonneg ht.1]
      have hle := mul_le_mul ht.2 (hφ_bd x hx r hr) (abs_nonneg _) zero_le_two
      linarith
    · intro x _
      rw [show (fun t' ↦ u x t') = fun t' ↦ t' * φ x from funext fun t' ↦ hu_eq x t']
      exact (contDiff_id.mul contDiff_const).contDiffOn.of_le le_top
    · intro x hx t ht s _
      rw [show (fun t' ↦ u x t') = fun t' ↦ t' * φ x from funext fun t' ↦ hu_eq x t']
      exact iteratedDeriv_linear_time_le ht
        (by simpa only [iteratedDeriv_zero] using hφ_bd x hx 0 (by omega))
    · intro r hr x _; rw [hut r (by omega) x]
      exact (contDiff_id.mul contDiff_const).contDiffOn.of_le le_top
    · intro r hr s _ x hx t ht; rw [hut r (by omega) x]
      exact iteratedDeriv_linear_time_le ht (hφ_bd x hx r (by omega))
  · rintro ⟨C, hC, hbd⟩; have hh : h = 1 / 4 := by norm_num [h, gridStepX_def]
    have hu2 : (fun s ↦ u (gridNodeX 0 h 2) s) = fun s ↦ s / 16 := funext fun s ↦ by
      rw [gridNodeX_def, hh]; simp only [u]; ring
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    set c₀ : ℝ := (2 - Real.sqrt 3) / (32 * Real.sqrt Real.pi)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc₀ : 0 < c₀ := div_pos (by nlinarith [Real.sqrt_nonneg 3]) (by positivity)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (C / c₀)
    have hN_pos : 0 < N := Nat.cast_pos.mp (lt_trans (div_pos hC hc₀) hN_gt)
    set k := gridStepT 1 N; have hk := gridStepT_pos zero_lt_one hN_pos
    have hts : gridNodeTShift k (1 / 4) 1 = (3 / 4 : ℝ) * k := by rw [gridNodeTShift_def]; norm_num
    have hcap : caputoDeriv (1 / 2) 0 (fun s ↦ s / 16) ((3 / 4 : ℝ) * k) =
        Real.sqrt 3 / (16 * Real.sqrt Real.pi) * k ^ (1 / 2 : ℝ) := by
      rw [caputoDeriv_eq_inv_Gamma_integral, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        Real.Gamma_one_half_eq,
        show deriv (fun s : ℝ ↦ s / 16) = fun _ ↦ 1 / 16 from funext fun _ ↦ by simp]
      simp_rw [mul_comm _ (1 / 16 : ℝ)]
      rw [integral_const_mul, integral_sub_rpow_Ioo (by positivity : 0 ≤ (3 / 4 : ℝ) * k)
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)), sub_zero, sub_self,
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
        Real.mul_rpow (by norm_num) hk.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]; ring
    have hdisc : discreteCaputoHalfPaper k (1 / 4) (1 / 2) (fun m ↦ gridNodeHalfT k m / 16) 0 =
        1 / (8 * Real.sqrt Real.pi) * k ^ (1 / 2 : ℝ) := by
      have hslope : (gridNodeHalfT k 1 / 16 - gridNodeHalfT k 0 / 16) / (k / 2) = 1 / 16 := by
        rw [gridNodeHalfT_succ, gridNodeHalfT_zero, zero_add, zero_div, sub_zero,
          show (k / 2) / 16 / (k / 2) = 1 / 16 * (k / k) by ring, div_self hk.ne', mul_one]
      rw [discreteCaputoHalfPaper_def, Finset.range_one, Finset.sum_singleton,
        thetaWeightHalfPaper_def, caputoCoeffHalfPaper_zero_zero, hslope,
        show (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
            show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
          norm_num, gamma_two_sub (by norm_num), show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        Real.Gamma_one_half_eq]; field_simp [hk.ne', hsqrt_pi.ne']; ring
    have hu2m : (fun m ↦ u (gridNodeX 0 h 2) (gridNodeHalfT k m)) =
        fun m ↦ gridNodeHalfT k m / 16 := funext fun m ↦ congrFun hu2 _
    have hgn : gridNorm h (fun j : Fin 5 ↦
        caputoDeriv (1 / 2) 0 (fun s ↦ u (gridNodeX 0 h j.1) s) (gridNodeTShift k (1 / 4) 1) -
        discreteCaputoHalfPaper k (1 / 4) (1 / 2)
          (fun m ↦ u (gridNodeX 0 h j.1) (gridNodeHalfT k m)) 0) = c₀ * k ^ (1 / 2 : ℝ) := by
      rw [gridNorm_def, gridNormSq_def, gridInner_def, show (4 - 2 : ℕ) = 2 by omega,
        Finset.Icc_self, Finset.sum_singleton, ← sq, valAt_of_le _ (by omega),
        show (⟨2, by omega⟩ : Fin 5).1 = 2 from rfl, hu2, hu2m, hts, hcap, hdisc, hh,
        show (1 / 4 : ℝ) * (Real.sqrt 3 / (16 * Real.sqrt Real.pi) * k ^ (1 / 2 : ℝ) -
          1 / (8 * Real.sqrt Real.pi) * k ^ (1 / 2 : ℝ)) ^ 2 = (c₀ * k ^ (1 / 2 : ℝ)) ^ 2 by
          dsimp [c₀]; ring]
      exact Real.sqrt_sq (mul_nonneg hc₀.le (Real.rpow_nonneg hk.le _))
    have hle := (hbd N hN_pos).trans_eq
      (by rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one])
    rw [hgn] at hle
    have hdiv := le_of_mul_le_mul_right (hle.trans_eq (by ring : C * (k * k ^ (1 / 2 : ℝ)) =
      (C * k) * k ^ (1 / 2 : ℝ))) (Real.rpow_pos_of_pos hk (1 / 2 : ℝ))
    rw [show k = (N : ℝ)⁻¹ by simp [k, gridStepT_def], ← div_eq_mul_inv,
      le_div_iff₀ (Nat.cast_pos.mpr hN_pos)] at hdiv
    linarith [(div_lt_iff₀ hc₀).mp hN_gt]

end Lemma31AndCounterexample

end

end Papers.arxiv_2205_05077
