module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10318.Defs
public import Papers.arxiv_2205_10318.Variations
public import Papers.arxiv_2205_10318.EigenvalueAnalysis
public import Papers.arxiv_2205_10318.TrajFamilyBridge
public import Papers.arxiv_2205_10318.DampedOscillator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximum Exclusion and General 1D Herglotz Kinetic-Focus Dichotomy

Completion of Section I (line 100), Section II.A (`\label{eq:kinetic_focus}`, lines 214–220),
and Section III (`\label{sec:3}`, lines 336–343 and 447–466) of Joseph Ryan, *"When action is not
least for systems with action-dependent Lagrangians"* (`arXiv:2205.10318`), proved under standard
Lean axioms:

* **Maximum exclusion** (`herglotz_secondVar_never_attains_max`): in any nontrivial real Hilbert
  space `E`, a uniformly Legendre-positive Herglotz second variation never attains a maximum.
* **General 1D Herglotz kinetic-focus dichotomy** (building on `TrajFamilyBridge` for the action
  family and Jacobi Sturm–Liouville bridge `herglotz1D_trajFamily_jacobi_bridge`):
  * `herglotz1D_paperReducedSecondVar_eq_sturmQuadForm`: gauge-transformed Sturm–Liouville
    reduction of `paperReducedSecondVar`.
  * `herglotz1D_secondVar_pos_before_kineticFocus`: strict positivity (`0 < δ²S`) before `t_{KF,1}`.
  * `herglotz1D_secondVar_at_first_kineticFocus`: nonnegativity and exact zero-mode rigidity at
    `t_{KF,1}`.
  * `herglotz1D_secondVar_saddle_past_kineticFocus`: strict saddle point (`δ²S < 0` on a `C¹`
    mode and `0 < δ²S` on a `C²` mode) past `t_{KF,1}`.
  * `herglotz1D_secondVar_pos_iff_no_kineticFocus`: full positive-definiteness equivalence.
  * `herglotz1D_dichotomy_joint_nonvacuity_witness`: joint instantiation on the non-conservative
    (`B = -1`) underdamped damped harmonic oscillator across `tf = 1`, `tf = t_{KF,1}`, and
    `tf = 5`.

## Main declarations

* `Papers.arxiv_2205_10318.herglotz_secondVar_never_attains_max`
* `Papers.arxiv_2205_10318.herglotz1D_paperReducedSecondVar_eq_sturmQuadForm`
* `Papers.arxiv_2205_10318.herglotz1D_secondVar_pos_before_kineticFocus`
* `Papers.arxiv_2205_10318.herglotz1D_secondVar_at_first_kineticFocus`
* `Papers.arxiv_2205_10318.herglotz1D_secondVar_saddle_past_kineticFocus`
* `Papers.arxiv_2205_10318.herglotz1D_secondVar_pos_iff_no_kineticFocus`
* `Papers.arxiv_2205_10318.herglotz1D_dichotomy_joint_nonvacuity_witness`

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`), lines 100,
214–220, 336–343, and 447–466.

## Formalization notes

None (see `Papers/arxiv_2205_10318/README.md` under `## Formalization Notes` for Section II.B,
Section III, and Appendix A–B notes proved in `Variations`, `EigenvalueAnalysis`, and
`ActionDiffCounterexamples`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. General Maximum Exclusion (`herglotz_secondVar_never_attains_max`) -/

section GeneralMaximumExclusion

/-- **Maximum exclusion for Herglotz second variations** (generalizing Gray–Taylor 2007, line 100):
in any nontrivial real Hilbert space `E`, if the Legendre Hessian `herglotzP L` is uniformly
positive definite along `(x, S₀)` on `[0, tf]`, there always exists a `C²` Dirichlet variation
`y` (`y 0 = y tf = 0`) with `0 < paperSecondVar L x S₀ y tf`. -/
theorem herglotz_secondVar_never_attains_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hP_pos : ∀ t ∈ Icc 0 tf, ∀ w : E,
      m₀ * ‖w‖ ^ 2 ≤ herglotzP L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) w w) :
    ∃ y : ℝ → E, ContDiffOn ℝ 2 y (Icc 0 tf) ∧ y 0 = 0 ∧ y tf = 0 ∧
      0 < paperSecondVar L x S₀ y tf := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := (‖v‖⁻¹ : ℝ) • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
  have hu := uniqueDiffOn_Icc htf
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have hz : ContDiffOn ℝ 1 z (Icc 0 tf) :=
    contDiffOn_id.prodMk ((hx.of_le one_le_two).prodMk ((hx.derivWithin hu le_rfl).prodMk hS₀))
  have hB : ContDiffOn ℝ 1 (fun τ ↦ herglotzDerivS L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzDerivS (m := 1) hL2).comp_contDiffOn hz
  have hP : ContDiffOn ℝ 1 (fun τ ↦ herglotzP L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzP (m := 1) hL).comp_contDiffOn hz
  have hQ : ContDiffOn ℝ 1 (fun τ ↦ herglotzQ L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn hz
  have hR0 : ContDiffOn ℝ 1 (fun τ ↦ herglotzR0 L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzR0 (m := 1) hL).comp_contDiffOn hz
  have hBP : ContDiffOn ℝ 1 (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ)) (Icc 0 tf) := by
    have heq : (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ)) = fun τ ↦
        ((lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
          (herglotzDerivS L (z τ))).comp (herglotzP L (z τ)) := by ext; rfl
    rw [heq]
    exact (((lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      hB).clm_comp hP)
  have hQ_c : ContinuousOn (fun τ ↦ |herglotzQ L (z τ) e e|) (Icc 0 tf) :=
    (((hQ.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const).norm)
  have hR_c : ContinuousOn (fun τ ↦ herglotzR L x S₀ 0 tf τ e e) (Icc 0 tf) := by
    have heq : (fun τ ↦ herglotzR L x S₀ 0 tf τ e e) = fun τ ↦
        herglotzR0 L (z τ) e e + herglotzDerivS L (z τ) * herglotzQ L (z τ) e e +
          (1 / 4 : ℝ) * herglotzDerivS L (z τ) ^ 2 * herglotzP L (z τ) e e -
          (1 / 2 : ℝ) * derivWithin (fun u ↦ herglotzDerivS L (z u) • herglotzP L (z u))
            (Icc 0 tf) τ e e := by
      ext τ; simp only [herglotzR_def, sub_apply, add_apply, smul_apply, flip_apply, smul_eq_mul, z]
      ring
    rw [heq]
    exact ((((hR0.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      (hB.continuousOn.mul ((hQ.continuousOn.clm_apply continuousOn_const).clm_apply
        continuousOn_const))).add ((continuousOn_const.mul (hB.continuousOn.pow 2)).mul
      ((hP.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const))).sub
      (continuousOn_const.mul (((hBP.continuousOn_derivWithin hu le_rfl).clm_apply
        continuousOn_const).clm_apply continuousOn_const))
  obtain ⟨MQ, hMQ⟩ := isCompact_Icc.bddAbove_image hQ_c
  obtain ⟨MR, hMR⟩ := isCompact_Icc.bddAbove_image hR_c.norm
  have hMQ_nn : 0 ≤ MQ := (abs_nonneg _).trans
    (hMQ (mem_image_of_mem (fun τ ↦ |herglotzQ L (z τ) e e|) (left_mem_Icc.2 htf.le)))
  have hMR_nn : 0 ≤ MR := (norm_nonneg _).trans
    (hMR (mem_image_of_mem (fun τ ↦ ‖herglotzR L x S₀ 0 tf τ e e‖) (left_mem_Icc.2 htf.le)))
  let C_R := MR + 2 * MQ ^ 2 / m₀
  let n : ℕ := Nat.floor (tf * Real.sqrt (2 * C_R / m₀) / Real.pi) + 1
  have hn_pos : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  let b : ℝ → ℝ := dirichletSineMode 0 tf n
  let y : ℝ → E := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, herglotzDerivS L (z s)) •
    (b t • e)
  have hprim_d : ∀ t ∈ Icc 0 tf,
      HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, herglotzDerivS L (z s))
        (herglotzDerivS L (z t)) (Icc 0 tf) t := fun t ht ↦
    have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hB.continuousOn.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hB.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hB.continuousOn t ht)
  have hprim_cd : ContDiffOn ℝ 2
      (fun t ↦ ∫ s in (0 : ℝ)..t, herglotzDerivS L (z s)) (Icc 0 tf) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun t ht ↦ (hprim_d t ht).differentiableWithinAt, by simp,
      hB.congr fun t ht ↦ (hprim_d t ht).derivWithin (hu t ht)⟩
  have hb_cd : ContDiffOn ℝ 2 b (Icc 0 tf) :=
    ((contDiff_dirichletSineMode 0 tf n).of_le le_top).contDiffOn
  have hy_cd : ContDiffOn ℝ 2 y (Icc 0 tf) :=
    ((contDiffOn_const.mul hprim_cd).exp).smul (hb_cd.smul contDiffOn_const)
  have hy0 : y 0 = 0 := by simp [y, b]
  have hytf : y tf = 0 := by simp [y, b, dirichletSineMode_right htf]
  obtain ⟨_, _, _, hjac⟩ := herglotzReducedSecondVar_eq_jacobi hL2 htf (hx.of_le one_le_two)
    (hy_cd.of_le one_le_two) hy0 hytf hS₀.continuousOn hBP
  have hη_eq : (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, herglotzDerivS L (z s)) •
      y t) = fun t ↦ b t • e := funext fun t ↦ by
    simp only [y, smul_smul, ← mul_assoc, ← Real.exp_add]
    rw [show -(1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = 0 by ring, Real.exp_zero, one_mul]
  rw [hη_eq] at hjac
  have hlower : ∀ t ∈ Icc 0 tf,
      (m₀ / 2 : ℝ) * derivWithin b (Icc 0 tf) t ^ 2 - C_R * b t ^ 2 ≤
        herglotzP L (z t) (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t)
            (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t) +
          2 * herglotzQ L (z t) (b t • e) (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t) +
          herglotzR L x S₀ 0 tf t (b t • e) (b t • e) := fun t ht ↦ by
    have hd_b : derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t = derivWithin b (Icc 0 tf) t • e :=
      (((hasDerivAt_dirichletSineMode htf n t).hasDerivWithinAt.smul_const e).derivWithin
        (hu t ht)).trans (by
          rw [(hasDerivAt_dirichletSineMode htf n t).hasDerivWithinAt.derivWithin (hu t ht)])
    rw [hd_b]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hP_lb : m₀ * derivWithin b (Icc 0 tf) t ^ 2 ≤
        derivWithin b (Icc 0 tf) t * (derivWithin b (Icc 0 tf) t * herglotzP L (z t) e e) := by
      have hp := hP_pos t ht e
      rw [he, one_pow, mul_one] at hp
      nlinarith [sq_nonneg (derivWithin b (Icc 0 tf) t)]
    have hQ_ub : |herglotzQ L (z t) e e| ≤ MQ :=
      hMQ (mem_image_of_mem (fun τ ↦ |herglotzQ L (z τ) e e|) ht)
    have hR_ub : |herglotzR L x S₀ 0 tf t e e| ≤ MR := by
      simpa [Real.norm_eq_abs] using
        hMR (mem_image_of_mem (fun τ ↦ ‖herglotzR L x S₀ 0 tf τ e e‖) ht)
    have hQ_young : -(2 * |b t| * |derivWithin b (Icc 0 tf) t| * MQ) ≤
        2 * (b t * (derivWithin b (Icc 0 tf) t * herglotzQ L (z t) e e)) := by
      have h1 : |b t * (derivWithin b (Icc 0 tf) t * herglotzQ L (z t) e e)| ≤
          |b t| * |derivWithin b (Icc 0 tf) t| * MQ := by
        rw [abs_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hQ_ub (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith [(abs_le.1 h1).1]
    have h_sq : 0 ≤ (m₀ * |derivWithin b (Icc 0 tf) t| - 2 * MQ * |b t|) ^ 2 := sq_nonneg _
    have h_young2 : 2 * |b t| * |derivWithin b (Icc 0 tf) t| * MQ ≤
        (m₀ / 2 : ℝ) * derivWithin b (Icc 0 tf) t ^ 2 + (2 * MQ ^ 2 / m₀) * b t ^ 2 := by
      have hm_ne : m₀ ≠ 0 := hm₀.ne'
      have hmul : 2 * m₀ * (2 * |b t| * |derivWithin b (Icc 0 tf) t| * MQ) ≤
          2 * m₀ * ((m₀ / 2 : ℝ) * derivWithin b (Icc 0 tf) t ^ 2 +
            (2 * MQ ^ 2 / m₀) * b t ^ 2) := by
        field_simp [hm_ne]
        nlinarith [sq_abs (derivWithin b (Icc 0 tf) t), sq_abs (b t)]
      nlinarith
    have hR_lb : -(MR * b t ^ 2) ≤ b t * (b t * herglotzR L x S₀ 0 tf t e e) := by
      have h1 := (abs_le.1 hR_ub).1
      nlinarith [sq_nonneg (b t)]
    dsimp [C_R]; linarith
  have hRHS_c : ContinuousOn (fun t ↦
      herglotzP L (z t) (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t)
          (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t) +
        2 * herglotzQ L (z t) (b t • e) (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf) t) +
        herglotzR L x S₀ 0 tf t (b t • e) (b t • e)) (Icc 0 tf) := by
    have hbe_c : ContinuousOn (fun τ ↦ b τ • e) (Icc 0 tf) :=
      hb_cd.continuousOn.smul continuousOn_const
    have hbe'_c : ContinuousOn (derivWithin (fun τ ↦ b τ • e) (Icc 0 tf)) (Icc 0 tf) :=
      (hb_cd.smul contDiffOn_const).continuousOn_derivWithin hu one_le_two
    have hR_be : ContinuousOn (fun t ↦ herglotzR L x S₀ 0 tf t (b t • e) (b t • e)) (Icc 0 tf) := by
      have heq : (fun t ↦ herglotzR L x S₀ 0 tf t (b t • e) (b t • e)) = fun t ↦
          b t * (b t * herglotzR L x S₀ 0 tf t e e) := by
        ext t; simp only [map_smul, smul_apply, smul_eq_mul]
      rw [heq]; exact hb_cd.continuousOn.mul (hb_cd.continuousOn.mul hR_c)
    exact (((hP.continuousOn.clm_apply hbe'_c).clm_apply hbe'_c).add
      (continuousOn_const.mul ((hQ.continuousOn.clm_apply hbe_c).clm_apply hbe'_c))).add hR_be
  have hLHS_c : ContinuousOn (fun t ↦ (m₀ / 2 : ℝ) * derivWithin b (Icc 0 tf) t ^ 2 - C_R * b t ^ 2)
      (Icc 0 tf) :=
    (continuousOn_const.mul ((hb_cd.continuousOn_derivWithin hu one_le_two).pow 2)).sub
      (continuousOn_const.mul (hb_cd.continuousOn.pow 2))
  have h_quad_eq : sturmQuadForm (fun _ ↦ m₀ / 2) (fun _ ↦ C_R) b 0 tf =
      (m₀ / 2 : ℝ) * (n * Real.pi / tf) ^ 2 - C_R := by
    have hb_sum : b = ∑ k ∈ Finset.Icc 1 n, (if k = n then (1 : ℝ) else 0) •
        dirichletSineMode 0 tf k := by
      ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn])
        (fun h ↦ (h (Finset.mem_Icc.2 ⟨hn_pos, le_rfl⟩)).elim)]
      simp [b]
    have hsq := sturmQuadForm_sum_dirichletSineMode (p₀ := m₀ / 2) (q₀ := C_R) htf n
      (fun k ↦ if k = n then (1 : ℝ) else 0)
    rw [← hb_sum, Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn])
      (fun h ↦ (h (Finset.mem_Icc.2 ⟨hn_pos, le_rfl⟩)).elim)] at hsq
    simpa [sub_zero] using hsq
  have h_quad_pos : 0 < sturmQuadForm (fun _ ↦ m₀ / 2) (fun _ ↦ C_R) b 0 tf := by
    rw [h_quad_eq]
    have hn_gt : tf * Real.sqrt (2 * C_R / m₀) / Real.pi < (n : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (tf * Real.sqrt (2 * C_R / m₀) / Real.pi)
    have hCR_nn : 0 ≤ C_R := by dsimp [C_R]; positivity
    have h_lt_npi : Real.sqrt (2 * C_R / m₀) < n * Real.pi / tf := by
      rw [lt_div_iff₀ htf]; nlinarith [(div_lt_iff₀ Real.pi_pos).1 hn_gt]
    have h_sq : 2 * C_R / m₀ < (n * Real.pi / tf) ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_R / m₀)]
      rw [Real.sqrt_sq (by positivity)]
      exact Real.lt_sq_of_sqrt_lt h_lt_npi
    have hmul : C_R < (m₀ / 2 : ℝ) * (n * Real.pi / tf) ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left h_sq (by positivity : 0 < m₀ / 2)
      have h2 : (m₀ / 2 : ℝ) * (2 * C_R / m₀) = C_R := by
        have hm_ne : m₀ ≠ 0 := hm₀.ne'
        field_simp
      exact h2 ▸ h1
    exact sub_pos.2 hmul
  have h_red_pos : 0 < paperReducedSecondVar L x S₀ y tf := by
    rw [paperReducedSecondVar_apply, hjac]
    rw [sturmQuadForm_def] at h_quad_pos
    refine h_quad_pos.trans_le (intervalIntegral.integral_mono_on htf.le
      (hLHS_c.intervalIntegrable_of_Icc htf.le) (hRHS_c.intervalIntegrable_of_Icc htf.le) hlower)
  exact ⟨y, hy_cd, hy0, hytf, (paperSecondVar_pos_iff L x S₀ y tf).2 h_red_pos⟩

end GeneralMaximumExclusion

/-! ### 2. General 1D Herglotz Kinetic-Focus Dichotomy & Trajectory-Family Bridge -/

section General1DKineticFocusDichotomy

private lemma hasDerivWithinAt_exp_integral {B : ℝ → ℝ} {tf c : ℝ}
    (hB : ContinuousOn B (Icc 0 tf)) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    HasDerivWithinAt (fun u ↦ Real.exp (c * ∫ s in (0 : ℝ)..u, B s))
      (c * B t * Real.exp (c * ∫ s in (0 : ℝ)..t, B s)) (Icc 0 tf) t := by
  have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
  have hprim : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, B s) (B t) (Icc 0 tf) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hB.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hB.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hB t ht)
  exact ((hprim.const_mul c).exp).congr_deriv (by ring)

private lemma clm_bilin_apply_real (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (a b : ℝ) :
    B a b = B 1 1 * a * b := by
  have h1 : B a = a • B 1 := by
    calc B a = B (a • (1 : ℝ)) := by simp
      _ = a • B 1 := B.map_smul a 1
  rw [h1, smul_apply]
  have h2 : B 1 b = b • B 1 1 := by
    calc B 1 b = B 1 (b • (1 : ℝ)) := by simp
      _ = b • B 1 1 := (B 1).map_smul b 1
  rw [h2, smul_eq_mul, smul_eq_mul]; ring

/-- Reduction of `paperReducedSecondVar` for a general 1D `C³` Herglotz Lagrangian on `[0, tf]`
to the canonical Sturm–Liouville quadratic form `sturmQuadForm P (Q' - R) η 0 tf` via
integration by parts on `2 Q η η'`. -/
theorem herglotz1D_paperReducedSecondVar_eq_sturmQuadForm {L : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → ℝ} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let P := fun t ↦ herglotzP L (z t) 1 1
    let Q := fun t ↦ herglotzQ L (z t) 1 1
    let R := fun t ↦ herglotzR L x S₀ 0 tf t 1 1
    let η := paperGaugeEta L x S₀ tf y
    ContDiffOn ℝ 1 η (Icc 0 tf) ∧ η 0 = 0 ∧ η tf = 0 ∧
      ContDiffOn ℝ 1 P (Icc 0 tf) ∧ ContinuousOn (fun t ↦ derivWithin Q (Icc 0 tf) t - R t)
        (Icc 0 tf) ∧
      paperReducedSecondVar L x S₀ y tf =
        sturmQuadForm P (fun t ↦ derivWithin Q (Icc 0 tf) t - R t) η 0 tf := by
  intro z P Q R η
  have hu := uniqueDiffOn_Icc htf
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have hz : ContDiffOn ℝ 1 z (Icc 0 tf) :=
    contDiffOn_id.prodMk ((hx.of_le one_le_two).prodMk ((hx.derivWithin hu le_rfl).prodMk hS₀))
  have hB : ContDiffOn ℝ 1 (fun τ ↦ herglotzDerivS L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzDerivS (m := 1) hL2).comp_contDiffOn hz
  have hP_op : ContDiffOn ℝ 1 (fun τ ↦ herglotzP L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzP (m := 1) hL).comp_contDiffOn hz
  have hQ_op : ContDiffOn ℝ 1 (fun τ ↦ herglotzQ L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn hz
  have hR0_op : ContDiffOn ℝ 1 (fun τ ↦ herglotzR0 L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzR0 (m := 1) hL).comp_contDiffOn hz
  have hP_cd : ContDiffOn ℝ 1 P (Icc 0 tf) :=
    (hP_op.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hQ_cd : ContDiffOn ℝ 1 Q (Icc 0 tf) :=
    (hQ_op.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hBP : ContDiffOn ℝ 1 (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ)) (Icc 0 tf) := by
    have heq : (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ)) = fun τ ↦
        ((lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ))
          (herglotzDerivS L (z τ))).comp (herglotzP L (z τ)) := by ext; rfl
    rw [heq]
    exact (((lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      hB).clm_comp hP_op)
  have hR_c : ContinuousOn R (Icc 0 tf) := by
    have heq : R = fun τ ↦ herglotzR0 L (z τ) 1 1 + herglotzDerivS L (z τ) * Q τ +
        (1 / 4 : ℝ) * herglotzDerivS L (z τ) ^ 2 * P τ -
        (1 / 2 : ℝ) * derivWithin (fun u ↦ herglotzDerivS L (z u) • herglotzP L (z u))
          (Icc 0 tf) τ 1 1 := by
      ext τ; simp only [R, Q, P, herglotzR_def, sub_apply, add_apply, smul_apply, flip_apply,
        smul_eq_mul, z]; ring
    rw [heq]
    exact ((((hR0_op.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      (hB.continuousOn.mul hQ_cd.continuousOn)).add
      ((continuousOn_const.mul (hB.continuousOn.pow 2)).mul hP_cd.continuousOn)).sub
      (continuousOn_const.mul (((hBP.continuousOn_derivWithin hu le_rfl).clm_apply
        continuousOn_const).clm_apply continuousOn_const))
  have hq_c : ContinuousOn (fun t ↦ derivWithin Q (Icc 0 tf) t - R t) (Icc 0 tf) :=
    (hQ_cd.continuousOn_derivWithin hu le_rfl).sub hR_c
  obtain ⟨hη_cd, hη0, hηtf, hjac⟩ := herglotzReducedSecondVar_eq_jacobi hL2 htf
    (hx.of_le one_le_two) hy hy0 hytf hS₀.continuousOn hBP
  have hη_eq : (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, herglotzDerivS L (z s)) •
      y t) = η := funext fun t ↦ (paperGaugeEta_apply L x S₀ tf y t).symm
  rw [hη_eq] at hη_cd hη0 hηtf hjac
  refine ⟨hη_cd, hη0, hηtf, hP_cd, hq_c, ?_⟩
  have hQ_ibp : (∫ t in (0 : ℝ)..tf, (derivWithin Q (Icc 0 tf) t * η t ^ 2 +
      2 * Q t * η t * derivWithin η (Icc 0 tf) t)) = 0 := by
    have hg'_c : ContinuousOn (fun t ↦ derivWithin Q (Icc 0 tf) t * η t ^ 2 +
        2 * Q t * η t * derivWithin η (Icc 0 tf) t) (Icc 0 tf) :=
      ((hQ_cd.continuousOn_derivWithin hu le_rfl).mul (hη_cd.continuousOn.pow 2)).add
        (((continuousOn_const.mul hQ_cd.continuousOn).mul hη_cd.continuousOn).mul
          (hη_cd.continuousOn_derivWithin hu le_rfl))
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htf.le
      (hQ_cd.continuousOn.mul (hη_cd.continuousOn.pow 2)) (fun t ht ↦ by
        have ht' := Ioo_subset_Icc_self ht
        exact (((hQ_cd.differentiableOn one_ne_zero t ht').hasDerivWithinAt.mul
          ((hη_cd.differentiableOn one_ne_zero t ht').hasDerivWithinAt.pow 2)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).congr_deriv (by simp [Pi.pow_apply]; ring))
      (hg'_c.intervalIntegrable_of_Icc htf.le)
    simpa [hη0, hηtf] using hsub
  have hi₁ : IntervalIntegrable (fun t ↦ P t * derivWithin η (Icc 0 tf) t ^ 2 +
      2 * Q t * η t * derivWithin η (Icc 0 tf) t + R t * η t ^ 2) volume 0 tf :=
    (((hP_cd.continuousOn.mul ((hη_cd.continuousOn_derivWithin hu le_rfl).pow 2)).add
      (((continuousOn_const.mul hQ_cd.continuousOn).mul hη_cd.continuousOn).mul
        (hη_cd.continuousOn_derivWithin hu le_rfl))).add
      (hR_c.mul (hη_cd.continuousOn.pow 2))).intervalIntegrable_of_Icc htf.le
  have hi₂ : IntervalIntegrable (fun t ↦ derivWithin Q (Icc 0 tf) t * η t ^ 2 +
      2 * Q t * η t * derivWithin η (Icc 0 tf) t) volume 0 tf :=
    (((hQ_cd.continuousOn_derivWithin hu le_rfl).mul (hη_cd.continuousOn.pow 2)).add
      (((continuousOn_const.mul hQ_cd.continuousOn).mul hη_cd.continuousOn).mul
        (hη_cd.continuousOn_derivWithin hu le_rfl))).intervalIntegrable_of_Icc htf.le
  rw [paperReducedSecondVar_apply, hjac, sturmQuadForm_def]
  have hcongr_lhs : (∫ t in (0 : ℝ)..tf,
      (herglotzP L (z t) (derivWithin η (Icc 0 tf) t) (derivWithin η (Icc 0 tf) t) +
        2 * herglotzQ L (z t) (η t) (derivWithin η (Icc 0 tf) t) +
        herglotzR L x S₀ 0 tf t (η t) (η t))) =
      ∫ t in (0 : ℝ)..tf, (P t * derivWithin η (Icc 0 tf) t ^ 2 +
        2 * Q t * η t * derivWithin η (Icc 0 tf) t + R t * η t ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [clm_bilin_apply_real (herglotzP L (z t)), clm_bilin_apply_real (herglotzQ L (z t)),
      clm_bilin_apply_real (herglotzR L x S₀ 0 tf t)]
    dsimp only [P, Q, R]; ring
  rw [hcongr_lhs]
  have hsub := intervalIntegral.integral_sub hi₁ hi₂
  rw [hQ_ibp, sub_zero] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- **1D Herglotz second variation positivity before the first kinetic focus** (`\label{sec:3}`,
lines 336–343, 447–466): if `X(v, t)` has no kinetic foci on `(0, tf]`, then every nontrivial
`C¹` Dirichlet variation `y` (`y 0 = y tf = 0`) has strictly positive `paperReducedSecondVar` and
`paperSecondVar`. -/
theorem herglotz1D_secondVar_pos_before_kineticFocus {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {X : ℝ → ℝ → ℝ} {S₀ : ℝ → ℝ} {v₀ x₀ s₀ tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hX : ContDiffOn ℝ 2 X.uncurry (Ioo (v₀ - δ) (v₀ + δ) ×ˢ Icc 0 tf))
    (hX_init : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), X v 0 = x₀)
    (hS₀ : IsPaperHerglotzAction L (X v₀) tf s₀ S₀)
    (hP_pos : ∀ t ∈ Icc 0 tf,
      0 < herglotzP L (t, X v₀ t, derivWithin (X v₀) (Icc 0 tf) t, S₀ t) 1 1)
    (hEL : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ∃ S_v : ℝ → ℝ,
      IsPaperHerglotzAction L (X v) tf s₀ S_v ∧
      ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L
          (τ, X v τ, derivWithin (X v) (Icc 0 tf) τ, S_v τ)) (Icc 0 tf) t =
        herglotzGradQ L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) +
          herglotzDerivS L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) •
            herglotzGradV L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t))
    (hnoKF : ∀ t ∈ Ioc 0 tf, ¬ IsKineticFocus1D X v₀ t) :
    ∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
      (∃ t ∈ Icc 0 tf, y t ≠ 0) →
      0 < paperReducedSecondVar L (X v₀) S₀ y tf ∧
        0 < paperSecondVar L (X v₀) S₀ y tf := by
  obtain ⟨hx_cd, hS₀_cd, _, _, _, _, hP_cd, hq_c, hSL, _, hdiff, hη_zero⟩ :=
    herglotz1D_trajFamily_jacobi_bridge hL htf hδ hX hX_init hS₀ hP_pos hEL
  have hηw_ioc : ∀ t ∈ Ioc 0 tf, paperGaugeEta L (X v₀) S₀ tf
      (fun s ↦ deriv (fun v ↦ X v s) v₀) t ≠ 0 := by
    intro t ht hzero
    exact hnoKF t ht (isKineticFocus1D_iff.2 ⟨ht.1, hdiff t (Ioc_subset_Icc_self ht),
      (hη_zero t (Ioc_subset_Icc_self ht)).1 hzero⟩)
  intro y hy hy0 hytf ⟨t₀, ht₀, hyt₀⟩
  obtain ⟨hη_cd, hη0, hηtf, _, _, hred_eq⟩ :=
    herglotz1D_paperReducedSecondVar_eq_sturmQuadForm hL htf hx_cd hy hy0 hytf hS₀_cd
  have hη_ne : ∃ t ∈ Icc 0 tf, paperGaugeEta L (X v₀) S₀ tf y t ≠ 0 :=
    ⟨t₀, ht₀, by rw [paperGaugeEta_apply, smul_eq_mul]; exact mul_ne_zero (Real.exp_pos _).ne' hyt₀⟩
  have hpos : 0 < paperReducedSecondVar L (X v₀) S₀ y tf := by
    rw [hred_eq]
    exact sturmQuadForm_pos_of_ne_zero_Ioc htf hP_cd.continuousOn hq_c hSL hηw_ioc hη_cd hη0 hηtf
      hη_ne
  exact ⟨hpos, (paperSecondVar_pos_iff L (X v₀) S₀ y tf).2 hpos⟩

/-- **1D Herglotz second variation rigidity at the first kinetic focus** (`\label{sec:3}`,
lines 336–343, 447–453): at `tf = t_{KF,1}`, `paperReducedSecondVar ≥ 0` and
`paperSecondVar ≥ 0` for all `C¹` Dirichlet variations `y`, vanishing iff `y` is a scalar
multiple of the Jacobi zero mode `y_*(t) = (∂X / ∂v)(v₀, t)`, which itself achieves zero. -/
theorem herglotz1D_secondVar_at_first_kineticFocus {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {X : ℝ → ℝ → ℝ} {S₀ : ℝ → ℝ} {v₀ x₀ s₀ tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hX : ContDiffOn ℝ 2 X.uncurry (Ioo (v₀ - δ) (v₀ + δ) ×ˢ Icc 0 tf))
    (hX_init : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), X v 0 = x₀)
    (hS₀ : IsPaperHerglotzAction L (X v₀) tf s₀ S₀)
    (hP_pos : ∀ t ∈ Icc 0 tf,
      0 < herglotzP L (t, X v₀ t, derivWithin (X v₀) (Icc 0 tf) t, S₀ t) 1 1)
    (hEL : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ∃ S_v : ℝ → ℝ,
      IsPaperHerglotzAction L (X v) tf s₀ S_v ∧
      ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L
          (τ, X v τ, derivWithin (X v) (Icc 0 tf) τ, S_v τ)) (Icc 0 tf) t =
        herglotzGradQ L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) +
          herglotzDerivS L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) •
            herglotzGradV L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t))
    (hKF1 : IsFirstKineticFocus1D X v₀ tf) :
    let y_star : ℝ → ℝ := fun t ↦ deriv (fun v ↦ X v t) v₀
    (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
      0 ≤ paperReducedSecondVar L (X v₀) S₀ y tf ∧
      0 ≤ paperSecondVar L (X v₀) S₀ y tf ∧
      (paperSecondVar L (X v₀) S₀ y tf = 0 ↔
        ∃ c : ℝ, ∀ t ∈ Icc 0 tf, y t = c * y_star t)) ∧
    ContDiffOn ℝ 1 y_star (Icc 0 tf) ∧ y_star 0 = 0 ∧ y_star tf = 0 ∧
      (∃ t ∈ Icc 0 tf, y_star t ≠ 0) ∧
      paperReducedSecondVar L (X v₀) S₀ y_star tf = 0 ∧
      paperSecondVar L (X v₀) S₀ y_star tf = 0 := by
  intro y_star
  obtain ⟨hx_cd, hS₀_cd, hw_cd, hw0, hηw_cd, hηw0, hP_cd, hq_c, hSL, _, _, hη_zero⟩ :=
    herglotz1D_trajFamily_jacobi_bridge hL htf hδ hX hX_init hS₀ hP_pos hEL
  have hKF1' := isFirstKineticFocus1D_iff.1 hKF1
  have hkf := isKineticFocus1D_iff.1 hKF1'.1
  have hwtf : y_star tf = 0 := hkf.2.2
  have hw_ioo := hKF1'.2
  have hηwtf : paperGaugeEta L (X v₀) S₀ tf y_star tf = 0 :=
    (hη_zero tf (right_mem_Icc.2 htf.le)).2 hwtf
  have hηw_ioo : ∀ t ∈ Ioo 0 tf, paperGaugeEta L (X v₀) S₀ tf y_star t ≠ 0 := fun t ht h0 ↦
    hw_ioo t ht ((hη_zero t (Ioo_subset_Icc_self ht)).1 h0)
  have hmain : ∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
      0 ≤ paperReducedSecondVar L (X v₀) S₀ y tf ∧
      0 ≤ paperSecondVar L (X v₀) S₀ y tf ∧
      (paperSecondVar L (X v₀) S₀ y tf = 0 ↔
        ∃ c : ℝ, ∀ t ∈ Icc 0 tf, y t = c * y_star t) := by
    intro y hy hy0 hytf
    obtain ⟨hη_cd, hη0, hηtf, _, _, hred_eq⟩ :=
      herglotz1D_paperReducedSecondVar_eq_sturmQuadForm hL htf hx_cd hy hy0 hytf hS₀_cd
    have hnn : 0 ≤ paperReducedSecondVar L (X v₀) S₀ y tf := by
      rw [hred_eq]
      exact sturmQuadForm_nonneg_of_ne_zero_Ioo htf hP_cd.continuousOn hq_c hSL hηw_ioo
        hη_cd hη0 hηtf
    refine ⟨hnn, (paperSecondVar_nonneg_iff L (X v₀) S₀ y tf).2 hnn, ?_⟩
    rw [paperSecondVar_eq_zero_iff, hred_eq, sturmQuadForm_eq_zero_iff_of_first_conjugate htf
      hP_cd.continuousOn hq_c hSL hηw0 hηwtf hηw_ioo hη_cd hη0 hηtf]
    refine exists_congr fun c ↦ forall₂_congr fun t _ ↦ ?_
    simp only [paperGaugeEta_apply, smul_eq_mul]
    have hexp : Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, herglotzDerivS L
        (s, X v₀ s, derivWithin (X v₀) (Icc 0 tf) s, S₀ s)) ≠ 0 := (Real.exp_pos _).ne'
    exact ⟨fun h ↦ mul_left_cancel₀ hexp (by linarith), fun h ↦ by rw [h]; ring⟩
  obtain ⟨_, hsec_nn, hzero_iff⟩ := hmain y_star hw_cd hw0 hwtf
  have hsec0 : paperSecondVar L (X v₀) S₀ y_star tf = 0 :=
    hzero_iff.2 ⟨1, fun t _ ↦ by ring⟩
  exact ⟨hmain, hw_cd, hw0, hwtf,
    ⟨tf / 2, ⟨by linarith, by linarith⟩, hw_ioo (tf / 2) ⟨by linarith, by linarith⟩⟩,
    (paperSecondVar_eq_zero_iff L (X v₀) S₀ y_star tf).1 hsec0, hsec0⟩

/-- **1D Herglotz second variation saddle point past a kinetic focus** (`\label{sec:3}`,
lines 336–343, 447–466): if `X(v, t)` admits an interior kinetic focus `tKF ∈ (0, tf)` and has
nondegenerate initial velocity variation `(∂/∂v)|_{v=v₀} (D_{[0,tf]} (X v) 0) ≠ 0`, then
`paperSecondVar` realizes both a strictly negative value (along a `C¹` Dirichlet variation) and
a strictly positive value (along a `C²` Dirichlet variation). -/
theorem herglotz1D_secondVar_saddle_past_kineticFocus {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {X : ℝ → ℝ → ℝ} {S₀ : ℝ → ℝ} {v₀ x₀ s₀ tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hX : ContDiffOn ℝ 2 X.uncurry (Ioo (v₀ - δ) (v₀ + δ) ×ˢ Icc 0 tf))
    (hX_init : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), X v 0 = x₀)
    (hS₀ : IsPaperHerglotzAction L (X v₀) tf s₀ S₀)
    (hP_pos : ∀ t ∈ Icc 0 tf,
      0 < herglotzP L (t, X v₀ t, derivWithin (X v₀) (Icc 0 tf) t, S₀ t) 1 1)
    (hEL : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ∃ S_v : ℝ → ℝ,
      IsPaperHerglotzAction L (X v) tf s₀ S_v ∧
      ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L
          (τ, X v τ, derivWithin (X v) (Icc 0 tf) τ, S_v τ)) (Icc 0 tf) t =
        herglotzGradQ L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) +
          herglotzDerivS L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) •
            herglotzGradV L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t))
    (hX_vel : deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ ≠ 0)
    (hKF : ∃ tKF ∈ Ioo 0 tf, IsKineticFocus1D X v₀ tKF) :
    (∃ y_neg : ℝ → ℝ, ContDiffOn ℝ 1 y_neg (Icc 0 tf) ∧ y_neg 0 = 0 ∧ y_neg tf = 0 ∧
      (∃ t ∈ Icc 0 tf, y_neg t ≠ 0) ∧
      paperReducedSecondVar L (X v₀) S₀ y_neg tf < 0 ∧
      paperSecondVar L (X v₀) S₀ y_neg tf < 0) ∧
    (∃ y_pos : ℝ → ℝ, ContDiffOn ℝ 2 y_pos (Icc 0 tf) ∧ y_pos 0 = 0 ∧ y_pos tf = 0 ∧
      (∃ t ∈ Icc 0 tf, y_pos t ≠ 0) ∧
      0 < paperReducedSecondVar L (X v₀) S₀ y_pos tf ∧
      0 < paperSecondVar L (X v₀) S₀ y_pos tf) := by
  obtain ⟨hx_cd, hS₀_cd, _, _, _, hηw0, hP_cd, hq_c, hSL, hu₁_0, _, hη_zero⟩ :=
    herglotz1D_trajFamily_jacobi_bridge hL htf hδ hX hX_init hS₀ hP_pos hEL
  obtain ⟨tKF, htKF, hkf⟩ := hKF
  have hu₁0_ne : herglotzP L (0, X v₀ 0, derivWithin (X v₀) (Icc 0 tf) 0, S₀ 0) 1 1 *
      deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ ≠ 0 :=
    mul_ne_zero (hP_pos 0 (left_mem_Icc.2 htf.le)).ne' hX_vel
  have hηw_tKF : paperGaugeEta L (X v₀) S₀ tf (fun t ↦ deriv (fun v ↦ X v t) v₀) tKF = 0 :=
    (hη_zero tKF (Ioo_subset_Icc_self htKF)).2 (isKineticFocus1D_iff.1 hkf).2.2
  obtain ⟨η_neg, hη_neg_cd, hη_neg0, hη_negtf, _, hη_neg_lt⟩ :=
    exists_sturmQuadForm_neg_of_exists_zero_Ioo htf hP_cd.continuousOn hq_c hSL hηw0
      (by simpa only [hu₁_0] using hu₁0_ne) ⟨tKF, htKF, hηw_tKF⟩
  let z := fun τ ↦ (τ, X v₀ τ, derivWithin (X v₀) (Icc 0 tf) τ, S₀ τ)
  let B := fun τ ↦ herglotzDerivS L (z τ)
  let E_pos : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, B s)
  have hu := uniqueDiffOn_Icc htf
  have hB_c : ContinuousOn B (Icc 0 tf) :=
    ((contDiff_herglotzDerivS (m := 0) (hL.of_le (by norm_num))).continuous.comp_continuousOn
      (continuousOn_id.prodMk ((hx_cd.of_le one_le_two).continuousOn.prodMk
        ((hx_cd.continuousOn_derivWithin hu one_le_two).prodMk hS₀_cd.continuousOn))))
  have hE_d : ∀ t ∈ Icc 0 tf,
      HasDerivWithinAt E_pos ((1 / 2 : ℝ) * B t * E_pos t) (Icc 0 tf) t := fun t ht ↦
    hasDerivWithinAt_exp_integral hB_c ht
  have hE_cd : ContDiffOn ℝ 1 E_pos (Icc 0 tf) :=
    (contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht ↦ (hE_d t ht).differentiableWithinAt,
      ((continuousOn_const.mul hB_c).mul (fun t ht ↦
        (hE_d t ht).continuousWithinAt)).congr fun t ht ↦ (hE_d t ht).derivWithin (hu t ht)⟩
  let y_neg : ℝ → ℝ := fun t ↦ E_pos t * η_neg t
  have hy_neg_cd : ContDiffOn ℝ 1 y_neg (Icc 0 tf) := hE_cd.mul hη_neg_cd.contDiffOn
  have hy_neg0 : y_neg 0 = 0 := by simp [y_neg, hη_neg0]
  have hy_negtf : y_neg tf = 0 := by simp [y_neg, hη_negtf]
  obtain ⟨_, _, _, _, _, hred_neg_eq⟩ :=
    herglotz1D_paperReducedSecondVar_eq_sturmQuadForm hL htf hx_cd hy_neg_cd hy_neg0 hy_negtf
      hS₀_cd
  have hη_neg_back : paperGaugeEta L (X v₀) S₀ tf y_neg = η_neg := funext fun t ↦ by
    simp only [paperGaugeEta_apply, smul_eq_mul, y_neg, E_pos, ← mul_assoc, ← Real.exp_add]
    rw [show -(1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = 0 by ring, Real.exp_zero, one_mul]
  have hred_neg : paperReducedSecondVar L (X v₀) S₀ y_neg tf < 0 := by
    rw [hred_neg_eq, hη_neg_back]; exact hη_neg_lt
  have hy_neg_ne : ∃ t ∈ Icc 0 tf, y_neg t ≠ 0 := by
    by_contra h0; push Not at h0
    have hη_0 : ∀ t ∈ Icc 0 tf, η_neg t = 0 := fun t ht ↦
      (mul_eq_zero.1 (h0 t ht)).resolve_left (Real.exp_pos _).ne'
    have hz : sturmQuadForm (fun t ↦ herglotzP L (z t) 1 1)
        (fun t ↦ derivWithin (fun u ↦ herglotzQ L (z u) 1 1) (Icc 0 tf) t -
          herglotzR L (X v₀) S₀ 0 tf t 1 1) η_neg 0 tf = 0 := by
      rw [sturmQuadForm_congr_Icc htf.le (η₂ := 0) hη_0, sturmQuadForm_zero]
    linarith
  obtain ⟨t_min, ht_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.2 htf.le⟩ hP_cd.continuousOn
  have hm₀ : 0 < herglotzP L (z t_min) 1 1 := hP_pos t_min ht_min
  obtain ⟨y_pos, hy_pos_cd, hy_pos0, hy_postf, hsec_pos⟩ :=
    herglotz_secondVar_never_attains_max hL htf hx_cd hS₀_cd hm₀ fun t ht w ↦ by
      have hp_bp : herglotzP L (z t) w w = herglotzP L (z t) 1 1 * w ^ 2 := by
        rw [clm_bilin_apply_real (herglotzP L (z t)) w w]; ring
      rw [hp_bp, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hmin ht) (sq_nonneg w)
  have hy_pos_ne : ∃ t ∈ Icc 0 tf, y_pos t ≠ 0 := by
    by_contra h0; push Not at h0
    have hη_0 : ∀ t ∈ Icc 0 tf, paperGaugeEta L (X v₀) S₀ tf y_pos t = 0 := fun t ht ↦ by
      simp [paperGaugeEta_apply, h0 t ht]
    obtain ⟨_, _, _, _, _, hred_pos_eq⟩ := herglotz1D_paperReducedSecondVar_eq_sturmQuadForm hL htf
      hx_cd (hy_pos_cd.of_le one_le_two) hy_pos0 hy_postf hS₀_cd
    have hred_0 : paperReducedSecondVar L (X v₀) S₀ y_pos tf = 0 := by
      rw [hred_pos_eq, sturmQuadForm_congr_Icc htf.le (η₂ := 0) hη_0, sturmQuadForm_zero]
    linarith [(paperSecondVar_pos_iff L (X v₀) S₀ y_pos tf).1 hsec_pos]
  exact ⟨⟨y_neg, hy_neg_cd, hy_neg0, hy_negtf, hy_neg_ne, hred_neg,
      (paperSecondVar_neg_iff L (X v₀) S₀ y_neg tf).2 hred_neg⟩,
    ⟨y_pos, hy_pos_cd, hy_pos0, hy_postf, hy_pos_ne,
      (paperSecondVar_pos_iff L (X v₀) S₀ y_pos tf).1 hsec_pos, hsec_pos⟩⟩

/-- **Complete 1D kinetic-focus positive-definiteness equivalence**:
under Legendre positivity and nondegenerate initial velocity variation, `paperSecondVar` is
strictly positive for every nontrivial `C¹` Dirichlet variation on `[0, tf]` if and only if
`X` has no kinetic foci in `(0, tf]`. -/
theorem herglotz1D_secondVar_pos_iff_no_kineticFocus {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {X : ℝ → ℝ → ℝ} {S₀ : ℝ → ℝ} {v₀ x₀ s₀ tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hX : ContDiffOn ℝ 2 X.uncurry (Ioo (v₀ - δ) (v₀ + δ) ×ˢ Icc 0 tf))
    (hX_init : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), X v 0 = x₀)
    (hS₀ : IsPaperHerglotzAction L (X v₀) tf s₀ S₀)
    (hP_pos : ∀ t ∈ Icc 0 tf,
      0 < herglotzP L (t, X v₀ t, derivWithin (X v₀) (Icc 0 tf) t, S₀ t) 1 1)
    (hEL : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ∃ S_v : ℝ → ℝ,
      IsPaperHerglotzAction L (X v) tf s₀ S_v ∧
      ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L
          (τ, X v τ, derivWithin (X v) (Icc 0 tf) τ, S_v τ)) (Icc 0 tf) t =
        herglotzGradQ L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) +
          herglotzDerivS L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) •
            herglotzGradV L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t))
    (hX_vel : deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ ≠ 0) :
    (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
      (∃ t ∈ Icc 0 tf, y t ≠ 0) → 0 < paperSecondVar L (X v₀) S₀ y tf) ↔
      ∀ t ∈ Ioc 0 tf, ¬ IsKineticFocus1D X v₀ t := by
  refine ⟨fun hpos t ht hkf ↦ ?_, fun hnoKF y hy hy0 hytf hne ↦
    (herglotz1D_secondVar_pos_before_kineticFocus hL htf hδ hX hX_init hS₀ hP_pos hEL hnoKF y hy
      hy0 hytf hne).2⟩
  obtain ⟨hx_cd, hS₀_cd, _, _, _, hηw0, hP_cd, hq_c, hSL, hu₁_0, _, hη_zero⟩ :=
    herglotz1D_trajFamily_jacobi_bridge hL htf hδ hX hX_init hS₀ hP_pos hEL
  have hu₁0_ne : herglotzP L (0, X v₀ 0, derivWithin (X v₀) (Icc 0 tf) 0, S₀ 0) 1 1 *
      deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ ≠ 0 :=
    mul_ne_zero (hP_pos 0 (left_mem_Icc.2 htf.le)).ne' hX_vel
  have hiff := forall_sturmQuadForm_pos_iff_ne_zero_Ioc htf hP_cd.continuousOn hq_c hSL hηw0
    (by simpa only [hu₁_0] using hu₁0_ne)
  let z := fun τ ↦ (τ, X v₀ τ, derivWithin (X v₀) (Icc 0 tf) τ, S₀ τ)
  let B := fun τ ↦ herglotzDerivS L (z τ)
  let E_pos : ℝ → ℝ := fun s ↦ Real.exp ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, B u)
  have hu := uniqueDiffOn_Icc htf
  have hB_c : ContinuousOn B (Icc 0 tf) :=
    ((contDiff_herglotzDerivS (m := 0) (hL.of_le (by norm_num))).continuous.comp_continuousOn
      (continuousOn_id.prodMk ((hx_cd.of_le one_le_two).continuousOn.prodMk
        ((hx_cd.continuousOn_derivWithin hu one_le_two).prodMk hS₀_cd.continuousOn))))
  have hE_d : ∀ s ∈ Icc 0 tf,
      HasDerivWithinAt E_pos ((1 / 2 : ℝ) * B s * E_pos s) (Icc 0 tf) s := fun s hs ↦
    hasDerivWithinAt_exp_integral hB_c hs
  have hE_cd : ContDiffOn ℝ 1 E_pos (Icc 0 tf) :=
    (contDiffOn_one_iff_derivWithin hu).2 ⟨fun s hs ↦ (hE_d s hs).differentiableWithinAt,
      ((continuousOn_const.mul hB_c).mul (fun s hs ↦
        (hE_d s hs).continuousWithinAt)).congr fun s hs ↦ (hE_d s hs).derivWithin (hu s hs)⟩
  have hquad : ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Icc 0 tf) → η 0 = 0 → η tf = 0 →
      (∃ s ∈ Icc 0 tf, η s ≠ 0) →
      0 < sturmQuadForm (fun s ↦ herglotzP L (z s) 1 1)
        (fun s ↦ derivWithin (fun u ↦ herglotzQ L (z u) 1 1) (Icc 0 tf) s -
          herglotzR L (X v₀) S₀ 0 tf s 1 1) η 0 tf := by
    intro η hη hη0 hηtf ⟨s₀, hs₀, hηs₀⟩
    let y : ℝ → ℝ := fun s ↦ E_pos s * η s
    have hy_cd : ContDiffOn ℝ 1 y (Icc 0 tf) := hE_cd.mul hη
    have hy0 : y 0 = 0 := by simp [y, hη0]
    have hytf : y tf = 0 := by simp [y, hηtf]
    obtain ⟨_, _, _, _, _, hred_eq⟩ :=
      herglotz1D_paperReducedSecondVar_eq_sturmQuadForm hL htf hx_cd hy_cd hy0 hytf hS₀_cd
    have hη_back : paperGaugeEta L (X v₀) S₀ tf y = η := funext fun s ↦ by
      simp only [paperGaugeEta_apply, smul_eq_mul, y, E_pos, ← mul_assoc, ← Real.exp_add]
      rw [show -(1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = 0 by ring, Real.exp_zero, one_mul]
    have hsec := hpos y hy_cd hy0 hytf
      ⟨s₀, hs₀, by simp only [y]; exact mul_ne_zero (Real.exp_pos _).ne' hηs₀⟩
    rw [← hη_back, ← hred_eq]
    exact (paperSecondVar_pos_iff L (X v₀) S₀ y tf).1 hsec
  exact (hiff.1 hquad) t ht
    ((hη_zero t (Ioc_subset_Icc_self ht)).2 (isKineticFocus1D_iff.1 hkf).2.2)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- **Joint intended-domain non-vacuity witness** instantiating
`herglotz_secondVar_never_attains_max`, `herglotz1D_trajFamily_jacobi_bridge`,
`herglotz1D_secondVar_pos_before_kineticFocus`, `herglotz1D_secondVar_at_first_kineticFocus`,
`herglotz1D_secondVar_saddle_past_kineticFocus`, and `herglotz1D_secondVar_pos_iff_no_kineticFocus`
on the genuinely non-conservative (`B = -1`) underdamped harmonic oscillator (`m = 1`, `ω₀ = 1`,
`a = 1`, `v₀ = 1`, `s₀ = 0`) across `tf = 1`, `tf = t_{KF,1}`, and `tf = 5`. -/
theorem herglotz1D_dichotomy_joint_nonvacuity_witness :
    let L := dampedSHOLagrangian 1 1 1
    let X := underdampedSHOTrajectory 1 1
    let tKF := dampedSHOFirstKineticFocus 1 1
    let S₁ := dampedSHOHerglotzAction 1 1 1 (X 1) 1 0
    let S_KF := dampedSHOHerglotzAction 1 1 1 (X 1) tKF 0
    let S₅ := dampedSHOHerglotzAction 1 1 1 (X 1) 5 0
    1 < tKF ∧ tKF < 5 ∧
      (∀ z, herglotzDerivS L z = -1) ∧
      (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 1) → y 0 = 0 → y 1 = 0 →
        (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) → 0 < paperSecondVar L (X 1) S₁ y 1) ∧
      (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tKF) → y 0 = 0 → y tKF = 0 →
        0 ≤ paperSecondVar L (X 1) S_KF y tKF ∧
        (paperSecondVar L (X 1) S_KF y tKF = 0 ↔
          ∃ c : ℝ, ∀ t ∈ Icc 0 tKF, y t = c * deriv (fun v ↦ X v t) 1)) ∧
      (∃ y_neg : ℝ → ℝ, ContDiffOn ℝ 1 y_neg (Icc 0 5) ∧ y_neg 0 = 0 ∧ y_neg 5 = 0 ∧
        paperSecondVar L (X 1) S₅ y_neg 5 < 0) ∧
      (∃ y_pos : ℝ → ℝ, ContDiffOn ℝ 2 y_pos (Icc 0 5) ∧ y_pos 0 = 0 ∧ y_pos 5 = 0 ∧
        0 < paperSecondVar L (X 1) S₅ y_pos 5) := by
  intro L X tKF S₁ S_KF S₅
  have ha : |(1 : ℝ)| < 2 * 1 := by norm_num
  have h1_lt : 1 < tKF := by
    rw [show tKF = dampedSHOFirstKineticFocus 1 1 from rfl, dampedSHOFirstKineticFocus_def,
      dampedFreq_def, dampedFreqSq_def]
    have hlt : Real.sqrt (1 ^ 2 - 1 ^ 2 / 4) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith [Real.pi_gt_three]
  have hlt_5 : tKF < 5 := by
    rw [show tKF = dampedSHOFirstKineticFocus 1 1 from rfl, dampedSHOFirstKineticFocus_def,
      dampedFreq_def, dampedFreqSq_def]
    have hgt : (4 / 5 : ℝ) < Real.sqrt (1 ^ 2 - 1 ^ 2 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith [Real.pi_lt_four]
  have htKF : 0 < tKF := zero_lt_one.trans h1_lt
  have hL_cd : ContDiff ℝ 3 L := by
    have : L = fun z : ℝ × ℝ × ℝ × ℝ ↦
        (1 / 2 : ℝ) * 1 * z.2.2.1 ^ 2 - (1 / 2 : ℝ) * 1 * 1 ^ 2 * z.2.1 ^ 2 + (-1) * z.2.2.2 :=
      funext fun w ↦ dampedSHOLagrangian_apply 1 1 1 w
    rw [this]; fun_prop
  have hB : ∀ z, herglotzDerivS L z = -1 := fun z ↦ by
    rw [herglotzDerivS_def]
    have hfn : (fun s : ℝ ↦ L (z.1, z.2.1, z.2.2.1, s)) =
        fun s ↦ ((1 / 2 : ℝ) * 1 * z.2.2.1 ^ 2 - (1 / 2 : ℝ) * 1 * 1 ^ 2 * z.2.1 ^ 2) +
          (-1) * s := funext fun s ↦ by
      change dampedSHOLagrangian 1 1 1 _ = _
      rw [dampedSHOLagrangian_apply]
    rw [hfn]
    exact (((hasDerivAt_const z.2.2.2 _).add
      (((hasDerivAt_id' z.2.2.2).const_mul (-1)).congr_deriv (mul_one _))).congr_deriv
      (zero_add _)).deriv
  have hP_pos : ∀ z, 0 < herglotzP L z 1 1 := fun z ↦ by
    rw [show L = dampedSHOLagrangian 1 1 1 from rfl, dampedSHOLagrangian_def,
      herglotzP_potentialDamping_1D]; norm_num
  have hX_cd : ContDiff ℝ 2 X.uncurry := by
    have hfun : X.uncurry = fun p : ℝ × ℝ ↦ (p.1 / dampedFreq 1 1) * Real.exp (-(1 * p.2 / 2)) *
        Real.sin (dampedFreq 1 1 * p.2) := funext fun p ↦ underdampedSHOTrajectory_def 1 1 p.1 p.2
    rw [hfun]; fun_prop
  have hX_init : ∀ v ∈ Ioo ((1 : ℝ) - 1) (1 + 1), X v 0 = 0 := fun v _ ↦ by
    simp [X]
  have hfam_el (tf : ℝ) (htf : 0 < tf) : ∀ v ∈ Ioo ((1 : ℝ) - 1) (1 + 1), ∃ S_v : ℝ → ℝ,
      IsPaperHerglotzAction L (X v) tf 0 S_v ∧
      ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L
          (τ, X v τ, derivWithin (X v) (Icc 0 tf) τ, S_v τ)) (Icc 0 tf) t =
        herglotzGradQ L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) +
          herglotzDerivS L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) •
            herglotzGradV L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) := fun v _ ↦ by
    have hXv_cd : ContDiffOn ℝ 2 (X v) (Icc 0 tf) :=
      (contDiff_underdampedSHOTrajectory 1 1 v).of_le le_top |>.contDiffOn
    obtain ⟨hS_sol, hS_cd⟩ :=
      isPaperHerglotzAction_dampedSHOHerglotzAction (m := 1) (ω₀ := 1) (a := 1) (s₀ := 0) htf
        (hXv_cd.of_le one_le_two)
    have hfv := (dampedSHO_firstVar_eq_zero_iff_eom (m := 1) (ω₀ := 1) (a := 1) htf one_ne_zero
      hXv_cd hS_cd.continuousOn).2 (underdampedSHOTrajectory_eom ha htf v)
    have hel := ((paperFirstVar_eq_zero_iff_eulerLagrange (hL_cd.of_le (by norm_num)) htf
      (hXv_cd.of_le one_le_two) hS_cd.continuousOn).1 hfv).2
    exact ⟨dampedSHOHerglotzAction 1 1 1 (X v) tf 0, hS_sol, hel⟩
  have hS1_sol : IsPaperHerglotzAction L (X 1) 1 0 S₁ :=
    (isPaperHerglotzAction_dampedSHOHerglotzAction (m := 1) (ω₀ := 1) (a := 1) (s₀ := 0)
      zero_lt_one ((contDiff_underdampedSHOTrajectory 1 1 1).of_le le_top).contDiffOn).1
  have hSKF_sol : IsPaperHerglotzAction L (X 1) tKF 0 S_KF :=
    (isPaperHerglotzAction_dampedSHOHerglotzAction (m := 1) (ω₀ := 1) (a := 1) (s₀ := 0)
      htKF ((contDiff_underdampedSHOTrajectory 1 1 1).of_le le_top).contDiffOn).1
  have hS5_sol : IsPaperHerglotzAction L (X 1) 5 0 S₅ :=
    (isPaperHerglotzAction_dampedSHOHerglotzAction (m := 1) (ω₀ := 1) (a := 1) (s₀ := 0)
      (by norm_num) ((contDiff_underdampedSHOTrajectory 1 1 1).of_le le_top).contDiffOn).1
  have hKF1 := isFirstKineticFocus1D_underdampedSHO ha 1
  have hnoKF_1 : ∀ t ∈ Ioc (0 : ℝ) 1, ¬ IsKineticFocus1D X 1 t := fun t ht hkf ↦
    (isFirstKineticFocus1D_iff.1 hKF1).2 t ⟨ht.1, ht.2.trans_lt h1_lt⟩
      (isKineticFocus1D_iff.1 hkf).2.2
  have hX_vel5 : deriv (fun v ↦ derivWithin (X v) (Icc 0 5) 0) 1 ≠ 0 := by
    have heq : (fun v ↦ derivWithin (X v) (Icc 0 5) 0) = fun v ↦ v := funext fun v ↦ by
      have hu5 := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 5)
      have hx_d : HasDerivAt (X v) (deriv (X v) 0) 0 :=
        ((contDiff_underdampedSHOTrajectory 1 1 v).differentiable (by simp) 0).hasDerivAt
      rw [(hx_d.hasDerivWithinAt (s := Icc 0 5)).derivWithin (hu5 0 (left_mem_Icc.2 (by norm_num))),
        deriv_underdampedSHOTrajectory_zero ha v]
    rw [heq, deriv_id'']; exact one_ne_zero
  have hpos1 : ∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 1) → y 0 = 0 → y 1 = 0 →
      (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) → 0 < paperSecondVar L (X 1) S₁ y 1 :=
    fun y hy hy0 hy1 hne ↦
      (herglotz1D_secondVar_pos_before_kineticFocus hL_cd zero_lt_one zero_lt_one hX_cd.contDiffOn
        hX_init hS1_sol (fun t _ ↦ hP_pos _) (hfam_el 1 zero_lt_one) hnoKF_1 y hy hy0 hy1 hne).2
  obtain ⟨hmain_kf, _⟩ := herglotz1D_secondVar_at_first_kineticFocus hL_cd htKF zero_lt_one
    hX_cd.contDiffOn hX_init hSKF_sol (fun t _ ↦ hP_pos _) (hfam_el tKF htKF) hKF1
  obtain ⟨⟨y_neg, hy_neg_cd, hy_neg0, hy_neg5, _, _, hsec_neg⟩,
      ⟨y_pos, hy_pos_cd, hy_pos0, hy_pos5, _, _, hsec_pos⟩⟩ :=
    herglotz1D_secondVar_saddle_past_kineticFocus hL_cd (by norm_num : (0 : ℝ) < 5) zero_lt_one
      hX_cd.contDiffOn hX_init hS5_sol (fun t _ ↦ hP_pos _) (hfam_el 5 (by norm_num)) hX_vel5
      ⟨tKF, ⟨htKF, hlt_5⟩, (isFirstKineticFocus1D_iff.1 hKF1).1⟩
  exact ⟨h1_lt, hlt_5, hB, hpos1, fun y hy hy0 hytf ↦ ⟨(hmain_kf y hy hy0 hytf).2.1,
    (hmain_kf y hy hy0 hytf).2.2⟩, ⟨y_neg, hy_neg_cd, hy_neg0, hy_neg5, hsec_neg⟩,
    ⟨y_pos, hy_pos_cd, hy_pos0, hy_pos5, hsec_pos⟩⟩

end General1DKineticFocusDichotomy

end Papers.arxiv_2205_10318

end
