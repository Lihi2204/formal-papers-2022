module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "Asymptotically Stable
   Non-Falling Solutions of the Kapitza-Whitney Pendulum", arXiv:2205.12057 (v2),
   https://arxiv.org/abs/2205.12057. Original paper copyright (c) 2022 Ivan Polekhin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12057.EquationsOfMotion
public import PaperLib.Analysis.ODE.PeriodicStability.PoincareBranchStability
public import PaperLib.Analysis.ODE.PeriodicStability.LyapunovSystem
public import PaperLib.Analysis.ODE.PeriodicStability.PeriodicTubeFlow
public import PaperLib.Analysis.ODE.PeriodicStability.PoincareStability

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Small Horizontal Forcing and Periodic Branches for the Averaged System (`arXiv:2205.12057v2`)

This module formalizes Proposition 1 and the repaired Theorem 1 bridge of Section 3.1 of Ivan
Polekhin's preprint (`main.tex`, lines 155--212) on the averaged
Kapitza--Whitney pendulum equation `\eqref{eq3}` (see `AveragedSmallForcingBranches` for
Proposition 2):

## Main declarations

* `Papers.arxiv_2205_12057.proposition_one_variational_energy_decay`: energy decay along the
  true linearized variational system at `(π, 0)` and absence of nontrivial `2π`-periodic
  solutions.
* `Papers.arxiv_2205_12057.proposition_one_averaged_small_forcing`: **Proposition 1**,
  producing for `μ > 0` and `2 < a ^ 2` an analytic `2π`-periodic branch around `(π, 0)` that
  is strictly non-falling and locally asymptotically stable on `Set.Ici t₀` for all `t₀ : ℝ`
  and small `c > 0`.
* `Papers.arxiv_2205_12057.repaired_theorem_one_lyapunov_system` and
  `Papers.arxiv_2205_12057.repaired_theorem_one_lyapunov_system_schurCohn`: full bridge for
  **Theorem 1** under `∀ n : ℤ, 2 * lam ≠ (n : ℝ)`, yielding strict Schur--Cohn monodromy and
  local asymptotic stability on `Set.Ici t₀` for all `t₀ : ℝ`.

## Source correspondence

* `main.tex`: Section 3.1, Proposition 1 (lines 155--185) and
  Theorem 1 (lines 191--212).

## Formalization Notes

* Section 3.1 (line 175): the preprint prints `-(1 + a ^ 2 / 2) φ - μ p` in the variational
  equations around `(π, 0)` instead of `-(a ^ 2 / 2 - 1) φ - μ p`.
* Section 3.1 (line 209): Theorem 1 prints `\partial f / \partial x + \partial F / \partial y`
  for `\partial F_x / \partial x + \partial F_y / \partial y` and omits `2λ ∉ ℤ`.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2205_12057

section AveragedSmallForcingHelpers

private lemma periodic_shift_mem_Icc_asf (t : ℝ) :
    t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
  have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

/-- Real analyticity of `(t, c, z) ↦ averagedField a μ (fun s ↦ c * f s) t z`. -/
theorem analyticOnNhd_averagedField_param (a μ : ℝ) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      averagedField a μ (fun s ↦ q.2.1 * f s) q.1 q.2.2) univ := by
  intro q _
  have ht : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.1) q := analyticAt_fst
  have hc : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.1) q :=
    analyticAt_fst.comp analyticAt_snd
  have hφ : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hp : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hf_q : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ f r.1) q := (hf_an q.1 trivial).comp ht
  simp only [averagedField_apply]
  exact hp.prod ((((Real.analyticAt_sin.comp hφ).neg.sub
    (analyticAt_const.mul hp)).sub
      (analyticAt_const.mul (Real.analyticAt_sin.comp (analyticAt_const.mul hφ)))).add
    ((hc.mul hf_q).mul (Real.analyticAt_cos.comp hφ)))

/-- Spatial Fréchet derivative of `averagedField a μ F s` at `z`. -/
theorem hasFDerivAt_averagedField (a μ : ℝ) (F : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (averagedField a μ F s)
      (ODE.prodMatrixCLM (Matrix.of ![![0, 1],
        ![-Real.cos z.1 - (a ^ 2 / 2) * Real.cos (2 * z.1) - F s * Real.sin z.1, -μ]])) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hz1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt
      (fun w : ℝ × ℝ ↦ -Real.sin w.1 - μ * w.2 - (a ^ 2 / 4) * Real.sin (2 * w.1) +
        F s * Real.cos w.1)
      ((-Real.cos z.1 - (a ^ 2 / 2) * Real.cos (2 * z.1) - F s * Real.sin z.1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ + (-μ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have hc := (((hz1.sin.neg.sub (h1.const_mul μ)).sub
      (((hz1.const_mul 2).sin).const_mul (a ^ 2 / 4))).add (hz1.cos.const_mul (F s)))
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [funext (averagedField_def a μ F s)]
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  ext <;> simp [ODE.prodMatrixCLM_apply]

/-- Uniform Grönwall bound for `2π`-periodic solutions of `averagedField` near `(φ₀, 0)`. -/
theorem averagedField_gronwall_bound {a φ₀ μ_max c_max : ℝ}
    (hμ_max : 0 ≤ μ_max) (hc_max : 0 ≤ c_max) (hsin : Real.sin φ₀ = 0)
    {f : ℝ → ℝ} (hf_cont : Continuous f) :
    ∃ (L : ℝ) (M_f : ℝ), 0 < L ∧ 0 ≤ M_f ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |f t| ≤ M_f) ∧
      ∀ {μ c : ℝ}, |μ| ≤ μ_max → |c| ≤ c_max →
        ∀ {w : ℝ → ℝ × ℝ},
          ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ (fun s ↦ c * f s)) w →
          ∀ t : ℝ, ‖w t - (φ₀, (0 : ℝ))‖ ≤
            gronwallBound ‖w 0 - (φ₀, (0 : ℝ))‖ L (M_f * |c|) (2 * Real.pi) := by
  obtain ⟨M_f0, hM_f0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  let M_f : ℝ := max M_f0 0
  have hM_f_nn : 0 ≤ M_f := le_max_right _ _
  have hM_f_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |f t| ≤ M_f := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hM_f0 t ht : |f t| ≤ M_f0).trans (le_max_left _ _)
  let L : ℝ := max 1 (1 + μ_max + a ^ 2 / 2 + c_max * M_f)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsin2 : Real.sin (2 * φ₀) = 0 := by rw [Real.sin_two_mul, hsin]; ring
  refine ⟨L, M_f, hL_pos, hM_f_nn, hM_f_bd, fun {μ c} hμ hc {w} hw t ↦ ?_⟩
  have hbound_Icc : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖w s - (φ₀, (0 : ℝ))‖ ≤
        gronwallBound ‖w 0 - (φ₀, (0 : ℝ))‖ L (M_f * |c|) (2 * Real.pi) := fun s hs ↦ by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (f := fun r ↦ w r - (φ₀, (0 : ℝ)))
      (f' := fun r ↦ averagedField a μ (fun τ ↦ c * f τ) r (w r))
      (a := 0) (b := 2 * Real.pi) (t₀ := 0)
      (δ := ‖w 0 - (φ₀, (0 : ℝ))‖) (K := L) (ε := M_f * |c|)
      (left_mem_Icc.mpr Real.two_pi_pos.le)
      (fun r _ ↦ ((hw.2 r).sub (hasDerivAt_const r (φ₀, (0 : ℝ)))).congr_deriv
        (by simp) |>.hasDerivWithinAt)
      le_rfl
      (fun r hr ↦ by
        let u := w r
        have hd1 : |u.1 - φ₀| ≤ ‖u - (φ₀, (0 : ℝ))‖ := by
          simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (u - (φ₀, (0 : ℝ)))
        have hd2 : |u.2| ≤ ‖u - (φ₀, (0 : ℝ))‖ := by
          simpa only [Prod.snd_sub, sub_zero, Real.norm_eq_abs] using
            norm_snd_le (u - (φ₀, (0 : ℝ)))
        have hsin1 : |Real.sin u.1 - Real.sin φ₀| ≤ ‖u - (φ₀, (0 : ℝ))‖ := by
          have h := Real.lipschitzWith_sin.dist_le_mul u.1 φ₀
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans hd1
        have hsin2d : |Real.sin (2 * u.1) - Real.sin (2 * φ₀)| ≤ 2 * ‖u - (φ₀, (0 : ℝ))‖ := by
          have h := Real.lipschitzWith_sin.dist_le_mul (2 * u.1) (2 * φ₀)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
          rw [show |2 * u.1 - 2 * φ₀| = 2 * |u.1 - φ₀| by
            rw [← mul_sub, abs_mul, abs_of_pos two_pos]] at h
          exact h.trans (mul_le_mul_of_nonneg_left hd1 zero_le_two)
        have hcos1 : |Real.cos u.1 - Real.cos φ₀| ≤ ‖u - (φ₀, (0 : ℝ))‖ := by
          have h := Real.lipschitzWith_cos.dist_le_mul u.1 φ₀
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans hd1
        have hcf : |c * f r| ≤ c_max * M_f := by
          rw [abs_mul]; exact mul_le_mul hc (hM_f_bd r hr) (abs_nonneg _) hc_max
        have heq : -Real.sin u.1 - μ * u.2 - (a ^ 2 / 4) * Real.sin (2 * u.1) +
              (c * f r) * Real.cos u.1 =
            (-(Real.sin u.1 - Real.sin φ₀) - μ * u.2 -
                (a ^ 2 / 4) * (Real.sin (2 * u.1) - Real.sin (2 * φ₀)) +
                (c * f r) * (Real.cos u.1 - Real.cos φ₀)) + (c * f r) * Real.cos φ₀ := by
          simp only [hsin, hsin2, sub_zero]; ring
        have h2nd : |-Real.sin u.1 - μ * u.2 - (a ^ 2 / 4) * Real.sin (2 * u.1) +
              (c * f r) * Real.cos u.1| ≤
            (1 + μ_max + a ^ 2 / 2 + c_max * M_f) * ‖u - (φ₀, (0 : ℝ))‖ + M_f * |c| := by
          rw [heq]
          have ht1 : |-(Real.sin u.1 - Real.sin φ₀)| ≤ 1 * ‖u - (φ₀, (0 : ℝ))‖ := by
            rw [abs_neg, one_mul]; exact hsin1
          have ht2 : |μ * u.2| ≤ μ_max * ‖u - (φ₀, (0 : ℝ))‖ := by
            rw [abs_mul]; exact mul_le_mul hμ hd2 (abs_nonneg _) hμ_max
          have ht3 : |(a ^ 2 / 4) * (Real.sin (2 * u.1) - Real.sin (2 * φ₀))| ≤
              (a ^ 2 / 2) * ‖u - (φ₀, (0 : ℝ))‖ := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left hsin2d (by positivity)).trans_eq (by ring)
          have ht4 : |(c * f r) * (Real.cos u.1 - Real.cos φ₀)| ≤
              (c_max * M_f) * ‖u - (φ₀, (0 : ℝ))‖ := by
            rw [abs_mul]; exact mul_le_mul hcf hcos1 (abs_nonneg _) (mul_nonneg hc_max hM_f_nn)
          have hA : |-(Real.sin u.1 - Real.sin φ₀) - μ * u.2 -
              (a ^ 2 / 4) * (Real.sin (2 * u.1) - Real.sin (2 * φ₀)) +
              (c * f r) * (Real.cos u.1 - Real.cos φ₀)| ≤
              (1 + μ_max + a ^ 2 / 2 + c_max * M_f) * ‖u - (φ₀, (0 : ℝ))‖ := by
            have htri := (abs_add_le _ _).trans (add_le_add
              ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
                (add_le_add ht1 ht2)) ht3)) ht4)
            linarith
          have hB : |(c * f r) * Real.cos φ₀| ≤ M_f * |c| := by
            rw [abs_mul, abs_mul]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM_f_bd r hr) (abs_nonneg _))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact (abs_add_le _ _).trans (add_le_add hA hB)
        have hcomp1 : |u.2| ≤ L * ‖u - (φ₀, (0 : ℝ))‖ + M_f * |c| := by
          have hle : ‖u - (φ₀, (0 : ℝ))‖ ≤ L * ‖u - (φ₀, (0 : ℝ))‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
          linarith [hd2, mul_nonneg hM_f_nn (abs_nonneg c)]
        have hcomp2 : |-Real.sin u.1 - μ * u.2 - (a ^ 2 / 4) * Real.sin (2 * u.1) +
              (c * f r) * Real.cos u.1| ≤ L * ‖u - (φ₀, (0 : ℝ))‖ + M_f * |c| :=
          h2nd.trans (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl)
        simpa only [averagedField_apply, u, Prod.norm_def, Real.norm_eq_abs]
          using max_le hcomp1 hcomp2) s hs
    have hmono : gronwallBound ‖w 0 - (φ₀, (0 : ℝ))‖ L (M_f * |c|) |s - 0| ≤
        gronwallBound ‖w 0 - (φ₀, (0 : ℝ))‖ L (M_f * |c|) (2 * Real.pi) := by
      rw [sub_zero, abs_of_nonneg hs.1]
      exact gronwallBound_mono (norm_nonneg _) (mul_nonneg hM_f_nn (abs_nonneg _)) hL_pos.le hs.2
    exact hgr.trans hmono
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  rw [(hw.1.sub_int_mul_eq k).symm]
  exact hbound_Icc _ (periodic_shift_mem_Icc_asf t)

/-- Translation invariance of nonautonomous asymptotic stability by a constant vector `c`. -/
theorem isNonautAsymptoticallyStableOn_add_const_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (f : ℝ → E → E) (xStar : ℝ → E)
    (t₀ : ℝ) :
    ODE.IsNonautAsymptoticallyStableOn (fun t y ↦ f t (y + c)) (fun t ↦ xStar t - c) t₀ ↔
      ODE.IsNonautAsymptoticallyStableOn f xStar t₀ := by
  have hsol_iff : ∀ (g : ℝ → E),
      ODE.IsNonautForwardODESolIci (fun t y ↦ f t (y + c)) t₀ g ↔
        ODE.IsNonautForwardODESolIci f t₀ (fun t ↦ g t + c) := fun g ↦
    ⟨fun hg t ht ↦ ((hg t ht).add_const c).congr_deriv (by simp),
      fun hg t ht ↦ by simpa [add_sub_cancel_right] using (hg t ht).add_const (-c)⟩
  have hlyap_iff :
      ODE.IsNonautLyapunovStableOn (fun t y ↦ f t (y + c)) (fun t ↦ xStar t - c) t₀ ↔
        ODE.IsNonautLyapunovStableOn f xStar t₀ := by
    refine ⟨fun ⟨hstar, hstab⟩ ↦ ⟨?_, fun ε hε ↦ ?_⟩, fun ⟨hstar, hstab⟩ ↦ ⟨?_, fun ε hε ↦ ?_⟩⟩
    · simpa [sub_add_cancel] using (hsol_iff (fun t ↦ xStar t - c)).mp hstar
    · obtain ⟨δ, hδ, hex, hbd⟩ := hstab ε hε
      refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_, fun x hx hx₀ t ht ↦ ?_⟩
      · obtain ⟨y, hy, hyt₀⟩ := hex (x₀ - c) (by simpa [sub_sub_sub_cancel_right] using hx₀)
        exact ⟨fun t ↦ y t + c, (hsol_iff y).mp hy, by simp [hyt₀]⟩
      · have hy := (hsol_iff (fun s ↦ x s - c)).mpr (by simpa [sub_add_cancel] using hx)
        simpa [sub_sub_sub_cancel_right] using
          hbd (fun s ↦ x s - c) hy (by simpa [sub_sub_sub_cancel_right] using hx₀) t ht
    · exact (hsol_iff (fun t ↦ xStar t - c)).mpr (by simpa [sub_add_cancel] using hstar)
    · obtain ⟨δ, hδ, hex, hbd⟩ := hstab ε hε
      refine ⟨δ, hδ, fun y₀ hy₀ ↦ ?_, fun y hy hy₀ t ht ↦ ?_⟩
      · obtain ⟨x, hx, hxt₀⟩ := hex (y₀ + c) (by simpa [sub_eq_add_neg, add_assoc] using hy₀)
        exact ⟨fun t ↦ x t - c, (hsol_iff (fun t ↦ x t - c)).mpr
          (by simpa [sub_add_cancel] using hx), by simp [hxt₀]⟩
      · have hx := (hsol_iff y).mp hy
        simpa [sub_eq_add_neg, add_assoc] using
          hbd (fun s ↦ y s + c) hx (by simpa [sub_eq_add_neg, add_assoc] using hy₀) t ht
  refine ⟨fun ⟨hl, δ₀, hδ₀, hattr⟩ ↦ ⟨hlyap_iff.mp hl, δ₀, hδ₀, fun x hx hx₀ ↦ ?_⟩,
    fun ⟨hl, δ₀, hδ₀, hattr⟩ ↦ ⟨hlyap_iff.mpr hl, δ₀, hδ₀, fun y hy hy₀ ↦ ?_⟩⟩
  · have hy := (hsol_iff (fun s ↦ x s - c)).mpr (by simpa [sub_add_cancel] using hx)
    simpa [sub_sub_sub_cancel_right] using
      hattr (fun s ↦ x s - c) hy (by simpa [sub_sub_sub_cancel_right] using hx₀)
  · have hx := (hsol_iff y).mp hy
    simpa [sub_eq_add_neg, add_assoc] using
      hattr (fun s ↦ y s + c) hx (by simpa [sub_eq_add_neg, add_assoc] using hy₀)

end AveragedSmallForcingHelpers

/-! ## Section 3.1: Proposition 1 -/

section PropositionOne

/-- **Variational energy decay and absence of `2π`-periodic linearized solutions**:
along any solution `(φ, p)` of the true linearized variational system around `(π, 0)`,
`φ' = p`, `p' = -(a ^ 2 / 2 - 1) φ - μ p` (note that the preprint prints the downward stiffness
`1 + a ^ 2 / 2` instead of `a ^ 2 / 2 - 1`), the quadratic energy
`H(φ, p) = p ^ 2 / 2 + (a ^ 2 / 2 - 1) * φ ^ 2 / 2` satisfies `H' = -μ * p ^ 2`, and the only
`2π`-periodic solution for `μ > 0`, `a ^ 2 > 2` is `(φ, p) = (0, 0)`. -/
theorem proposition_one_variational_energy_decay {a μ : ℝ} (hμ : 0 < μ) (ha : 2 < a ^ 2)
    {φ p : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (p t) t)
    (hp : ∀ t : ℝ, HasDerivAt p (-(a ^ 2 / 2 - 1) * φ t - μ * p t) t) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ p s ^ 2 / 2 + (a ^ 2 / 2 - 1) * φ s ^ 2 / 2)
      (-μ * p t ^ 2) t) ∧
    (Function.Periodic φ (2 * Real.pi) → Function.Periodic p (2 * Real.pi) →
      ∀ t : ℝ, φ t = 0 ∧ p t = 0) := by
  have hH : ∀ t : ℝ, HasDerivAt (fun s ↦ p s ^ 2 / 2 + (a ^ 2 / 2 - 1) * φ s ^ 2 / 2)
      (-μ * p t ^ 2) t := fun t ↦
    ((((hp t).pow 2).div_const 2).add
      ((((hφ t).pow 2).const_mul (a ^ 2 / 2 - 1)).div_const 2)).congr_deriv (by ring)
  refine ⟨hH, fun hφ_per hp_per ↦ ?_⟩
  let H : ℝ → ℝ := fun s ↦ p s ^ 2 / 2 + (a ^ 2 / 2 - 1) * φ s ^ 2 / 2
  have hH_anti : Antitone H := antitone_of_deriv_nonpos
    (fun t ↦ (hH t).differentiableAt) fun t ↦ by
      rw [(hH t).deriv]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg _)
  have hH_per : Function.Periodic H (2 * Real.pi) := fun t ↦ by simp only [H, hp_per t, hφ_per t]
  have hH_const : ∀ t : ℝ, H t = H 0 := fun t ↦ by
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    have hs := periodic_shift_mem_Icc_asf t
    have hper0 : H (2 * Real.pi) = H 0 := by simpa only [zero_add] using hH_per 0
    exact (hH_per.sub_int_mul_eq k).symm.trans
      (le_antisymm (hH_anti hs.1) (hper0 ▸ hH_anti hs.2))
  have hp_zero : ∀ t : ℝ, p t = 0 := fun t ↦ by
    have hd_zero : deriv H t = 0 := by rw [(funext hH_const : H = fun _ ↦ H 0)]; simp
    rw [(hH t).deriv] at hd_zero; exact sq_eq_zero_iff.mp (by nlinarith)
  intro t
  have hp0 : p t = 0 := hp_zero t
  have hdp : deriv p t = 0 := by rw [(funext hp_zero : p = fun _ ↦ 0)]; simp
  rw [(hp t).deriv, hp0, mul_zero, sub_zero] at hdp
  have hstiff : 0 < a ^ 2 / 2 - 1 := by linarith
  exact ⟨by nlinarith, hp0⟩

/-- **Proposition 1** (Section 3.1): for `μ > 0`, `a ^ 2 > 2`, and a real-analytic `2π`-periodic
forcing `f`, the averaged system `\eqref{eq3}` with `F(t) = c f(t)` admits a real-analytic
`2π`-periodic branch `x c` coinciding with `upwardEquilibrium` at `c = 0` that is locally unique,
strictly non-falling, and locally asymptotically stable on `Set.Ici t₀` for all `t₀ : ℝ` and all
sufficiently small `c > 0`. -/
theorem proposition_one_averaged_small_forcing {a μ : ℝ} (hμ : 0 < μ) (ha : 2 < a ^ 2)
    {f : ℝ → ℝ} (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi)) :
    let field : ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun t c z ↦ averagedField a μ (fun s ↦ c * f s) t z
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (Real.pi, (0 : ℝ)) ∈ O ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (Real.pi, 0) ∧
          ∃ x : ℝ → ℝ → ℝ × ℝ, ∃ δ > 0,
            (∀ c ∈ V,
              ODE.IsNonautPeriodicODESol (2 * Real.pi) (fun t ↦ field t c) (x c) ∧
              x c 0 = z₀ c ∧ x c 0 ∈ O ∧
              ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn (fun t ↦ field t c) (x c) t₀) ∧
            (∀ c ∈ V, ∀ y : ℝ → ℝ × ℝ,
              ODE.IsNonautPeriodicODESol (2 * Real.pi) (fun t ↦ field t c) y →
              y 0 ∈ O → ∀ t : ℝ, y t = x c t) ∧
            (∀ t : ℝ, x 0 t = upwardEquilibrium t) ∧
            (∀ c ∈ Ioo 0 δ, c ∈ V ∧ IsStrictNonFalling (fun t ↦ (x c t).1)) := by
  intro field
  have hf_field_an : AnalyticOnNhd ℝ
      (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ field q.1 q.2.1 q.2.2) univ :=
    analyticOnNhd_averagedField_param a μ hf_an
  have hf_field_per : ∀ t c z, field (t + 2 * Real.pi) c z = field t c z := fun t c z ↦ by
    simp only [field, averagedField_apply, hf_per t]
  have hxStar_per : ODE.IsNonautPeriodicODESol (2 * Real.pi) (fun t ↦ field t 0)
      upwardEquilibrium := by
    have hfield0 : (fun t ↦ field t 0) = averagedField a μ 0 := by
      ext t z <;> simp [field, averagedField_apply]
    rw [hfield0]; exact isNonautPeriodicODESol_upwardEquilibrium a μ
  let A_var : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-(a ^ 2 / 2 - 1), -μ]]
  have hA_eq : (fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ field (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z)
        (upwardEquilibrium (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t))
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) = fun _ : ℝ ↦ A_var := by
    ext t i j
    have hfd := (hasFDerivAt_averagedField a μ (fun s ↦ (0 : ℝ) * f s)
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) (Real.pi, 0)).fderiv
    rw [show (fun z ↦ field (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) =
        averagedField a μ (fun s ↦ (0 : ℝ) * f s)
          (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) from rfl, upwardEquilibrium_apply, hfd]
    fin_cases i <;> fin_cases j <;>
      simp [A_var, ODE.prodMatrixCLM_apply, Real.cos_pi, Real.cos_two_pi, Real.sin_pi]
  have htr_neg : A_var.trace < 0 := by
    rw [Matrix.trace_fin_two]; simp only [A_var, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  have hdet_pos : 0 < A_var.det := by
    rw [Matrix.det_fin_two]; simp only [A_var, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  obtain ⟨hdet_sc, htr_sc⟩ :=
    ODE.monodromyOp_const_hurwitz_schurCohn Real.two_pi_pos htr_neg hdet_pos
  rw [← hA_eq] at hdet_sc htr_sc
  obtain ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an, hz₀_base, x, hx_spec, hx_uniq⟩ :=
    PaperLib.ODE.exists_analyticOnNhd_asymptoticallyStable_periodic_branch
      Real.two_pi_pos isOpen_univ hf_field_an hf_field_per 0 hxStar_per
      (fun _ _ ↦ trivial) hdet_sc htr_sc
  have hx0_eq : ∀ t : ℝ, x 0 t = upwardEquilibrium t := fun t ↦
    (hx_uniq 0 h0_V upwardEquilibrium hxStar_per h0_O (fun _ _ ↦ trivial) t).symm
  obtain ⟨L, M_f, hL_pos, _, _, hgr⟩ := averagedField_gronwall_bound (a := a) (φ₀ := Real.pi)
    (abs_nonneg μ) zero_le_one Real.sin_pi hf_an.continuous
  have htend_gb : Tendsto
      (fun c : ℝ ↦ gronwallBound ‖z₀ c - (Real.pi, (0 : ℝ))‖ L (M_f * |c|) (2 * Real.pi))
      (𝓝 0) (𝓝 0) := by
    have hz0_c : ContinuousAt z₀ 0 := (hz₀_an 0 h0_V).continuousAt
    have hcont_rhs : ContinuousAt (fun c : ℝ ↦ ‖z₀ c - (Real.pi, (0 : ℝ))‖ *
        Real.exp (L * (2 * Real.pi)) + (M_f * |c|) / L * (Real.exp (L * (2 * Real.pi)) - 1)) 0 :=
      by fun_prop
    rw [show (fun c : ℝ ↦ gronwallBound ‖z₀ c - (Real.pi, (0 : ℝ))‖ L (M_f * |c|) (2 * Real.pi)) =
        fun c : ℝ ↦ ‖z₀ c - (Real.pi, (0 : ℝ))‖ * Real.exp (L * (2 * Real.pi)) +
          (M_f * |c|) / L * (Real.exp (L * (2 * Real.pi)) - 1) from
      funext fun c ↦ congrFun (gronwallBound_of_K_ne_0 hL_pos.ne') (2 * Real.pi)]
    simpa [hz₀_base] using hcont_rhs.tendsto
  have hc1_ev : ∀ᶠ c : ℝ in 𝓝 0, |c| ≤ 1 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun c hc ↦ by
      simpa [Real.dist_eq] using (Metric.mem_ball.mp hc).le
  have hev_all : ∀ᶠ c : ℝ in 𝓝 0, c ∈ V ∧ |c| ≤ 1 ∧
      gronwallBound ‖z₀ c - (Real.pi, (0 : ℝ))‖ L (M_f * |c|) (2 * Real.pi) < Real.pi / 2 :=
    (hV_open.eventually_mem h0_V).and
      (hc1_ev.and (htend_gb.eventually (gt_mem_nhds (half_pos Real.pi_pos))))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev_all
  refine ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an, hz₀_base, x, δ, hδ_pos,
    fun c hc ↦ ⟨(hx_spec c hc).1, (hx_spec c hc).2.1, (hx_spec c hc).2.2.1,
      (hx_spec c hc).2.2.2.2⟩,
    fun c hc y hy_per hy0 t ↦ hx_uniq c hc y hy_per hy0 (fun _ _ ↦ trivial) t,
    hx0_eq, fun c hc ↦ ?_⟩
  obtain ⟨hcV, hc1, hgb_lt⟩ := hδ_ball
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hc.1]; exact hc.2)
  refine ⟨hcV, fun t ↦ ?_⟩
  have hnorm_le := hgr (le_rfl : |μ| ≤ |μ|) hc1 (hx_spec c hcV).1 t
  rw [(hx_spec c hcV).2.1] at hnorm_le
  have hphi_abs : |(x c t).1 - Real.pi| < Real.pi / 2 :=
    ((le_max_left _ _ : |(x c t).1 - Real.pi| ≤ ‖x c t - (Real.pi, (0 : ℝ))‖).trans
      hnorm_le).trans_lt hgb_lt
  rcases abs_lt.mp hphi_abs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

end PropositionOne

/-! ## Section 3.1: Repaired Theorem 1 Bridge -/

section RepairedTheoremOne

/-- **Repaired Theorem 1 with Schur--Cohn monodromy**: refines
`repaired_theorem_one_lyapunov_system` by also exposing the strict Schur--Cohn inequalities on
the period-`2π` variational monodromy matrix. -/
theorem repaired_theorem_one_lyapunov_system_schurCohn
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (h0_U₀ : (0, 0) ∈ U₀)
    {I : Set ℝ} (hI : IsOpen I) (h0_I : (0 : ℝ) ∈ I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    (hfx0 : fx (0, 0) = 0) (hfy0 : fy (0, 0) = 0)
    (hdfx0 : fderiv ℝ fx (0, 0) = 0) (hdfy0 : fderiv ℝ fy (0, 0) = 0)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    (hFx_per : ∀ t z μ, Fx (t + 2 * Real.pi, z, μ) = Fx (t, z, μ))
    (hFy_per : ∀ t z μ, Fy (t + 2 * Real.pi, z, μ) = Fy (t, z, μ))
    (hlam2 : ∀ n : ℤ, 2 * lam ≠ (n : ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧ V ⊆ I ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (0, 0) ∈ O ∧ O ⊆ U₀ ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (0, 0) ∧
          ∃ z : ℝ → ℝ → ℝ × ℝ,
            (∀ μ ∈ V, ODE.IsNonautPeriodicODESol (2 * Real.pi)
              (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) ∧
              z μ 0 = z₀ μ ∧ z μ 0 ∈ O ∧ ∀ t : ℝ, z μ t ∈ U₀) ∧
            (∀ t : ℝ, z 0 t = (0, 0)) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) y →
              y 0 ∈ O →
              (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), y t ∈ U₀) →
              ∀ t : ℝ, y t = z μ t) ∧
            ∃ δ₀ > 0, ∀ μ ∈ V, |μ| < δ₀ →
              μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
                (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
                  fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 →
              (let M := TauCeti.monodromyOp
                  (ODE.lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ)) (2 * Real.pi) 0;
                |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
              ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
                (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) t₀ := by
  obtain ⟨V, hV_open, h0_V, hV_I, O, hO_open, h0_O, hO_U₀, z₀, hz₀_an, hz₀_base,
      z, hz_spec, hz_zero, hz_uniq, δ₀, hδ₀_pos, hSC⟩ :=
    ODE.existsUnique_analyticOnNhd_asymptoticallyStable_lyapunovSystem hU₀ h0_U₀ hI h0_I hS_an
      hfx_ham hfy_ham hfx0 hfy0 hdfx0 hdfy0 hFx_an hFy_an hFx_per hFy_per hlam2
  have hfx_an : AnalyticOnNhd ℝ fx U₀ := fun w hw ↦ by
    have hg : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ -(fderiv ℝ S z (0, 1))) w :=
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp
        (hS_an.fderiv w hw)).neg
    refine hg.congr (eventuallyEq_of_mem (hU₀.mem_nhds hw) fun q hq ↦ ?_)
    have hc : HasFDerivAt (fun y : ℝ ↦ S (q.1, y))
        ((fderiv ℝ S q).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) q.2 :=
      (hS_an q hq).differentiableAt.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
    rw [hfx_ham q hq, hc.fderiv]; rfl
  have hfy_an : AnalyticOnNhd ℝ fy U₀ := fun w hw ↦ by
    have hg : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ S z (1, 0)) w :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp (hS_an.fderiv w hw)
    refine hg.congr (eventuallyEq_of_mem (hU₀.mem_nhds hw) fun q hq ↦ ?_)
    have hc : HasFDerivAt (fun x : ℝ ↦ S (x, q.2))
        ((fderiv ℝ S q).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) q.1 :=
      (hS_an q hq).differentiableAt.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)
    rw [hfy_ham q hq, hc.fderiv]; rfl
  refine ⟨V, hV_open, h0_V, hV_I, O, hO_open, h0_O, hO_U₀, z₀, hz₀_an, hz₀_base,
    z, hz_spec, hz_zero, hz_uniq, δ₀, hδ₀_pos, fun μ hμ hμ_lt hdiv ↦ ?_⟩
  obtain ⟨hdet, htr⟩ := hSC μ hμ hμ_lt hdiv
  refine ⟨⟨hdet, htr⟩, fun t₀ ↦ ?_⟩
  have hfield_an : AnalyticOnNhd ℝ (fun q : ℝ × (ℝ × ℝ) ↦
      ODE.lyapunovSystemField lam fx fy Fx Fy q.1 μ q.2) (univ ×ˢ U₀) := fun q hq ↦ by
    have hz1 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) q := analyticAt_fst.comp analyticAt_snd
    have hz2 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) q := analyticAt_snd.comp analyticAt_snd
    have hFx_q : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ Fx (r.1, r.2, μ)) q :=
      AnalyticAt.comp (f := fun r : ℝ × (ℝ × ℝ) ↦ (r.1, r.2, μ)) (g := Fx)
        (hFx_an (q.1, q.2, μ) ⟨trivial, hq.2, hV_I hμ⟩)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    have hFy_q : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ Fy (r.1, r.2, μ)) q :=
      AnalyticAt.comp (f := fun r : ℝ × (ℝ × ℝ) ↦ (r.1, r.2, μ)) (g := Fy)
        (hFy_an (q.1, q.2, μ) ⟨trivial, hq.2, hV_I hμ⟩)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    simp only [ODE.lyapunovSystemField_apply]
    exact (((analyticAt_const.mul hz2).add ((hfx_an q.2 hq.2).comp analyticAt_snd)).add
      (analyticAt_const.mul hFx_q)).prod (((analyticAt_const.mul hz1).add
        ((hfy_an q.2 hq.2).comp analyticAt_snd)).add (analyticAt_const.mul hFy_q))
  have hfield_c1 : ContDiffOn ℝ 1 (Function.uncurry
      (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ)) (univ ×ˢ U₀) :=
    hfield_an.contDiffOn (isOpen_univ.prod hU₀).uniqueDiffOn
  have hfield_per : ∀ t w, ODE.lyapunovSystemField lam fx fy Fx Fy (t + 2 * Real.pi) μ w =
      ODE.lyapunovSystemField lam fx fy Fx Fy t μ w := fun t w ↦ by
    simp only [ODE.lyapunovSystemField_apply, hFx_per, hFy_per]
  exact ODE.isNonautAsymptoticallyStableOn_of_monodromy_schurCohn Real.two_pi_pos
    (isOpen_univ.prod hU₀) hfield_c1 hfield_per (hz_spec μ hμ).1
    (fun t _ ↦ ⟨trivial, (hz_spec μ hμ).2.2.2 t⟩) hdet htr t₀

/-- **Repaired Theorem 1** (Section 3.1): non-autonomous perturbed planar Lyapunov system theorem
with the required second-order nonresonance assumption `∀ n : ℤ, 2 * lam ≠ (n : ℝ)`, concluding
both the real-analytic `2π`-periodic branch and its local asymptotic stability on `Set.Ici t₀`
for all `t₀ : ℝ` whenever the averaged divergence has negative `μ`-sign. -/
theorem repaired_theorem_one_lyapunov_system
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (h0_U₀ : (0, 0) ∈ U₀)
    {I : Set ℝ} (hI : IsOpen I) (h0_I : (0 : ℝ) ∈ I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    (hfx0 : fx (0, 0) = 0) (hfy0 : fy (0, 0) = 0)
    (hdfx0 : fderiv ℝ fx (0, 0) = 0) (hdfy0 : fderiv ℝ fy (0, 0) = 0)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    (hFx_per : ∀ t z μ, Fx (t + 2 * Real.pi, z, μ) = Fx (t, z, μ))
    (hFy_per : ∀ t z μ, Fy (t + 2 * Real.pi, z, μ) = Fy (t, z, μ))
    (hlam2 : ∀ n : ℤ, 2 * lam ≠ (n : ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧ V ⊆ I ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (0, 0) ∈ O ∧ O ⊆ U₀ ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (0, 0) ∧
          ∃ z : ℝ → ℝ → ℝ × ℝ,
            (∀ μ ∈ V, ODE.IsNonautPeriodicODESol (2 * Real.pi)
              (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) ∧
              z μ 0 = z₀ μ ∧ z μ 0 ∈ O ∧ ∀ t : ℝ, z μ t ∈ U₀) ∧
            (∀ t : ℝ, z 0 t = (0, 0)) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) y →
              y 0 ∈ O →
              (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), y t ∈ U₀) →
              ∀ t : ℝ, y t = z μ t) ∧
            ∃ δ₀ > 0, ∀ μ ∈ V, |μ| < δ₀ →
              μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
                (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
                  fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 →
              ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
                (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) t₀ := by
  obtain ⟨V, hV_open, h0_V, hV_I, O, hO_open, h0_O, hO_U₀, z₀, hz₀_an, hz₀_base,
      z, hz_spec, hz_zero, hz_uniq, δ₀, hδ₀_pos, hstab⟩ :=
    repaired_theorem_one_lyapunov_system_schurCohn hU₀ h0_U₀ hI h0_I hS_an hfx_ham hfy_ham hfx0 hfy0
      hdfx0 hdfy0 hFx_an hFy_an hFx_per hFy_per hlam2
  exact ⟨V, hV_open, h0_V, hV_I, O, hO_open, h0_O, hO_U₀, z₀, hz₀_an, hz₀_base,
    z, hz_spec, hz_zero, hz_uniq, δ₀, hδ₀_pos, fun μ hμ hμ_lt hdiv ↦ (hstab μ hμ hμ_lt hdiv).2⟩

end RepairedTheoremOne


end Papers.arxiv_2205_12057
