module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04526.NormalisedSystemDefs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.FormalExtractionAux
import Papers.arxiv_2201_04526.FormalExtractionTaylor
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RemovableSingularity

/-!
# Lemma 2: Normalised System Reduction and Asymptotic Transfer

Formalizes Lemma 2 and uniform Gevrey-1
lift from Section 1.4 (`project.tex:454-496`) of `arXiv:2201.04526v4`.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section Lemma2NormalisedReduction

private lemma taylorCoeff_eq_of_analytic_extension' {N : ℕ} {X S S₀ : Set ℂ}
    {Y : Set (Fin N → ℂ)} (hX : IsOpen X) (hY : IsOpen Y)
    (hS : (0 : ℂ) ∈ closure (S \ {0})) (hS₀ : IsOpen S₀) (h0S₀ : (0 : ℂ) ∈ S₀)
    {F_an F_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF_ext : DifferentiableOn ℂ F_ext (X ×ˢ (S₀ ×ˢ Y)))
    (hEq : Set.EqOn F_ext F_an (X ×ˢ (((S \ {0}) ∩ S₀) ×ˢ Y)))
    (hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F) :
    ∀ k : ℕ, ∀ x ∈ X, ∀ y ∈ Y,
      F k (x, y) = (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ F_ext (x, h, y)) 0 := by
  intro k x hx y hy
  let φ : ℂ → Fin N → ℂ := fun h ↦ F_ext (x, h, y)
  let G : ℕ → Fin N → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ • iteratedDeriv j φ 0
  have hφ_an : AnalyticAt ℂ φ 0 :=
    (hF_ext.analyticAt_of_finiteDimensional ((hX.prod (hS₀.prod hY)).mem_nhds
      ⟨hx, h0S₀, hy⟩)).comp_of_eq (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  obtain ⟨Wx, Wy, _, _, _, _, hxW, hyW, hbd⟩ := hAsymp x hx y hy
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨C₁, _, δ₁, hδ₁, hbd₁⟩ := hbd (k + 1)
    obtain ⟨R, hR_an, hR_ev⟩ := hφ_an.exists_eventuallyEq_sum_add_pow_mul (k + 1)
    have hR_bd : ∀ᶠ h in 𝓝 (0 : ℂ), ‖R h‖ ≤ ‖R 0‖ + 1 := by
      filter_upwards [hR_an.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (R 0) zero_lt_one)]
        with h hh
      linarith [norm_sub_norm_le (R h) (R 0),
        show ‖R h - R 0‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hh]
    have hgood : ∀ᶠ h in 𝓝 (0 : ℂ), h ∈ S₀ ∧ ‖h‖ < δ₁ ∧ ‖R h‖ ≤ ‖R 0‖ + 1 ∧
        φ h = (∑ j ∈ Finset.range (k + 1), (h ^ j / (j.factorial : ℂ)) • iteratedDeriv j φ 0) +
          h ^ (k + 1) • R h := by
      filter_upwards [hS₀.mem_nhds h0S₀, Metric.ball_mem_nhds (0 : ℂ) hδ₁, hR_bd, hR_ev]
        with h hhS₀ hhδ₁ hhR hhφ
      exact ⟨hhS₀, by simpa [Metric.mem_ball, dist_zero_right] using hhδ₁, hhR, hhφ⟩
    refine eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (norm_nonneg _)))
    rw [zero_add]; let M : ℝ := max (C₁ + ‖R 0‖ + 1) 1; have hM : 0 < M := by positivity
    obtain ⟨h, ⟨hh_eps, hhS₀, hhδ₁, hhR, hhφ⟩, hhS, hh0⟩ := mem_closure_iff_nhds.mp hS _
      ((Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos hε hM)) fun h hh ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hh).and hgood)
    have hphi_bd : ‖φ h - ∑ j ∈ Finset.range (k + 1), h ^ j • G j‖ ≤
        (‖R 0‖ + 1) * ‖h‖ ^ (k + 1) := by
      rw [hhφ, Finset.sum_congr rfl fun j _ ↦ show (h ^ j / (j.factorial : ℂ)) •
            iteratedDeriv j φ 0 = h ^ j • G j by simp [G, div_eq_mul_inv, mul_smul],
          add_sub_cancel_left, norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_left hhR (pow_nonneg (norm_nonneg h) (k + 1))).trans_eq
        (mul_comm _ _)
    have hdiff_sum : (∑ j ∈ Finset.range (k + 1), h ^ j • F j (x, y)) -
        ∑ j ∈ Finset.range (k + 1), h ^ j • G j = h ^ k • (F k (x, y) - G k) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)],
        add_sub_add_left_eq_sub, smul_sub]
    have hnorm_mul : ‖h‖ ^ k * ‖F k (x, y) - G k‖ ≤ (C₁ + ‖R 0‖ + 1) * (‖h‖ ^ k * ‖h‖) := by
      rw [← pow_succ, ← norm_pow, ← norm_smul, ← hdiff_sum, show (∑ j ∈ Finset.range (k + 1),
          h ^ j • F j (x, y)) - ∑ j ∈ Finset.range (k + 1), h ^ j • G j =
        (φ h - ∑ j ∈ Finset.range (k + 1), h ^ j • G j) -
          (F_an (x, h, y) - ∑ j ∈ Finset.range (k + 1), h ^ j • F j (x, y)) by
        dsimp only [φ]; rw [hEq ⟨hx, ⟨⟨hhS, hh0⟩, hhS₀⟩, hy⟩]; abel]
      exact (norm_sub_le _ _).trans ((add_le_add hphi_bd
        (hbd₁ x hxW y hyW h ⟨hhS, hh0⟩ hhδ₁)).trans_eq (by ring))
    have h1 : ‖F k (x, y) - G k‖ ≤ (C₁ + ‖R 0‖ + 1) * ‖h‖ :=
      le_of_mul_le_mul_left (by linarith) (pow_pos (norm_pos_iff.mpr hh0) k)
    exact h1.trans (((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)).trans
      (mul_le_mul_of_nonneg_left hh_eps.le hM.le)).trans_eq (mul_div_cancel₀ ε hM.ne'))

private lemma differentiableOn_normalisedReductionGAn {N : ℕ} {X U S₁ S₀ : Set ℂ}
    {Y Y' : Set (Fin N → ℂ)} (hX : IsOpen X) (h0Y : (0 : Fin N → ℂ) ∈ Y)
    (hU_sub : U ⊆ X) (hS₁_sub : S₁ ⊆ S₀) (hS₁_ne : ∀ h ∈ S₁, h ≠ 0)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hFan : DifferentiableOn ℂ F_an (X ×ˢ (S₀ ×ˢ Y)))
    (hF1 : DifferentiableOn ℂ (F_ser 1) (X ×ˢ Y))
    (hmap : ∀ x ∈ U, ∀ h ∈ S₁, ∀ y ∈ Y', h • (normalFormOrderOneCoeff F_ser lam x + y) ∈ Y) :
    DifferentiableOn ℂ (normalisedReductionGAn F_an F_ser lam) (U ×ˢ (S₁ ×ˢ Y')) := by
  let a := normalFormOrderOneCoeff F_ser lam
  have ha_diff := differentiableOn_normalFormOrderOneCoeff h0Y hlam_diff hlam_ne hF1
  let D := U ×ˢ (S₁ ×ˢ Y')
  have hfst : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.1) D := differentiableOn_fst
  have hh : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.1) D :=
    (differentiable_fst.comp differentiable_snd).differentiableOn
  have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2) D :=
    (differentiable_snd.comp differentiable_snd).differentiableOn
  have ha_p : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ a p.1) D :=
    ha_diff.comp hfst fun _ hp ↦ hU_sub hp.1
  have harg : DifferentiableOn ℂ
      (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2))) D :=
    hfst.prodMk (hh.prodMk (hh.smul (ha_p.add hy)))
  refine differentiableOn_pi.mpr fun i ↦ ?_
  have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ (p.2.1 ^ 2)⁻¹) D :=
    (hh.pow 2).inv fun _ hp ↦ pow_ne_zero 2 (hS₁_ne _ hp.2.1)
  have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ (lam i p.1)⁻¹) D :=
    ((hlam_diff i).comp hfst fun _ hp ↦ hU_sub hp.1).inv fun _ hp ↦ hlam_ne i _ (hU_sub hp.1)
  have hF_p := ((differentiableOn_pi.mp hFan) i).comp harg
    fun _ hp ↦ ⟨hU_sub hp.1, hS₁_sub hp.2.1, hmap _ hp.1 _ hp.2.1 _ hp.2.2⟩
  have hda := (((differentiableOn_pi.mp ha_diff) i).deriv hX).comp hfst fun _ hp ↦ hU_sub hp.1
  exact ((h1.mul ((h2.mul hF_p).sub (hh.mul ((differentiableOn_pi.mp hy) i)))).sub
    (h2.mul hda)).congr fun p _ ↦ by
      simp only [normalisedReductionGAn_apply, normalisedHAn_apply, Pi.sub_apply, Pi.mul_apply,
        Function.comp_apply, a]

/-- Locally uniform asymptotic expansion of `normalisedReductionGAn`. -/
theorem hasLocallyUniformAsymptoticExpansion_normalisedReduction {N : ℕ}
    {X U S S' : Set ℂ} {Y Y' : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hY : IsOpen Y) (h0Y : (0 : Fin N → ℂ) ∈ Y)
    (hU : IsOpen U) (hU_sub : U ⊆ X) (hY' : IsOpen Y') (hS'_sub : S' ⊆ S)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y))
    {lam : Fin N → ℂ → ℂ} (hNF : IsNormalForm X Y F_ser lam)
    (hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F_ser) :
    HasLocallyUniformAsymptoticExpansion U S' Y'
      (normalisedReductionGAn F_an F_ser lam) (normalisedReductionGSer F_ser lam) := by
  let a := normalFormOrderOneCoeff F_ser lam
  let H_ser := normalisedHSer F_ser lam
  let G_ser := normalisedReductionGSer F_ser lam
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have ha_diff := differentiableOn_normalFormOrderOneCoeff h0Y hlam_diff hlam_ne (hF 1)
  have hH_diff := differentiableOn_normalisedHSer hlam_diff hlam_ne hF
  have hG_diff := differentiableOn_normalisedReductionGSer hX hY h0Y hlam_diff hlam_ne hF
  intro x₁ hx₁ y₁ hy₁
  obtain ⟨Vx, Vy, hVx, hVy, hVx_sub, hVy_sub, hx₁V, h0Vy, hbd⟩ := hAsymp x₁ (hU_sub hx₁) 0 h0Y
  obtain ⟨rx0, hrx0, hbx0⟩ := Metric.isOpen_iff.mp (hVx.inter hU) x₁ ⟨hx₁V, hx₁⟩
  obtain ⟨rx1, hrx1, hbx1⟩ := Metric.mem_nhds_iff.mp
    ((ha_diff.continuousOn.continuousAt (hX.mem_nhds (hU_sub hx₁))).preimage_mem_nhds
      (Metric.ball_mem_nhds (a x₁) one_pos))
  let r_x : ℝ := min rx0 rx1 / 2
  have hr_x : 0 < r_x := half_pos (lt_min hrx0 hrx1)
  have hcb_x : Metric.closedBall x₁ r_x ⊆ Vx ∩ U :=
    (Metric.closedBall_subset_ball
      ((half_lt_self (lt_min hrx0 hrx1)).trans_le (min_le_left _ _))).trans hbx0
  have ha_bd : ∀ x ∈ Metric.closedBall x₁ r_x, ‖a x‖ ≤ ‖a x₁‖ + 1 := fun x hx ↦ by
    have hlt : ‖a x - a x₁‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hbx1 (Metric.closedBall_subset_ball
        ((half_lt_self (lt_min hrx0 hrx1)).trans_le (min_le_right _ _)) hx)
    linarith [norm_sub_norm_le (a x) (a x₁)]
  obtain ⟨ry0, hry0, hby0⟩ := Metric.isOpen_iff.mp hY' y₁ hy₁
  let r_y : ℝ := ry0 / 2
  have hr_y : 0 < r_y := half_pos hry0
  have hcb_y : Metric.closedBall y₁ r_y ⊆ Y' :=
    (Metric.closedBall_subset_ball (half_lt_self hry0)).trans hby0
  let Wx := Metric.ball x₁ r_x
  let Wy := Metric.ball y₁ r_y
  let M_y : ℝ := ‖a x₁‖ + 1 + ‖y₁‖ + r_y + 1
  have hMy_bd : ∀ x ∈ Wx, ∀ y ∈ Wy, ‖a x + y‖ ≤ M_y := fun x hx y hy ↦ by
    have hax := ha_bd x (Metric.ball_subset_closedBall hx)
    have hy_d : ‖y - y₁‖ < r_y := by simpa [Wy, Metric.mem_ball, dist_eq_norm] using hy
    have hy_n : ‖y‖ ≤ ‖y₁‖ + r_y := by linarith [norm_sub_norm_le y y₁]
    exact (norm_add_le _ _).trans (by dsimp [M_y]; linarith)
  obtain ⟨ρ_y, hρ_y, hball_Vy⟩ := Metric.isOpen_iff.mp hVy 0 h0Vy
  let R_t : ℝ := ρ_y / (2 * (M_y + 1))
  have hR_t : 0 < R_t := by positivity
  have hcb_Vy : Metric.closedBall (0 : Fin N → ℂ) (ρ_y / 2) ⊆ Vy :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_y)).trans hball_Vy
  have ht_mem : ∀ x ∈ Wx, ∀ y ∈ Wy, ∀ t ∈ Metric.closedBall (0 : ℂ) R_t,
      t • (a x + y) ∈ Metric.closedBall (0 : Fin N → ℂ) (ρ_y / 2) := fun x hx y hy t ht ↦ by
    have ht_le : ‖t‖ ≤ R_t := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    calc ‖t‖ * ‖a x + y‖ ≤ R_t * M_y := mul_le_mul ht_le (hMy_bd x hx y hy) (norm_nonneg _) hR_t.le
      _ ≤ ρ_y / 2 := by
          dsimp [R_t]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
          nlinarith [norm_nonneg (a x₁), norm_nonneg y₁]
  have hlam_bd (i : Fin N) : ∃ B : ℝ, ∀ x ∈ Metric.closedBall x₁ r_x, ‖(lam i x)⁻¹‖ ≤ B :=
    (isCompact_closedBall x₁ r_x).exists_bound_of_continuousOn
      (((hlam_diff i).inv (hlam_ne i)).continuousOn.mono fun _ hx ↦ hU_sub (hcb_x hx).2)
  choose B_lam hB_lam using hlam_bd
  let A_lam : ℝ := ∑ i : Fin N, max (B_lam i) 0 + 1
  have hA_lam : 0 < A_lam := by positivity
  have hAlam_le (i : Fin N) {x : ℂ} (hx : x ∈ Wx) : ‖(lam i x)⁻¹‖ ≤ A_lam :=
    ((hB_lam i x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun j _ ↦ le_max_right (B_lam j) 0) (Finset.mem_univ i)).trans
        (by linarith))
  have hBH_ex (r : ℕ) : ∃ B > (0 : ℝ), ∀ x ∈ Metric.closedBall x₁ r_x,
      ∀ z ∈ Metric.closedBall (0 : Fin N → ℂ) (ρ_y / 2), ‖H_ser r (x, z)‖ ≤ B := by
    obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall x₁ r_x).prod
      (isCompact_closedBall (0 : Fin N → ℂ) (ρ_y / 2))).exists_bound_of_continuousOn
      ((hH_diff r).continuousOn.mono fun _ hp ↦ ⟨hU_sub (hcb_x hp.1).2, hVy_sub (hcb_Vy hp.2)⟩)
    exact ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx z hz ↦ (hB₀ (x, z) ⟨hx, hz⟩).trans (le_max_left _ _)⟩
  choose B_H hBH_pos hBH_bd using hBH_ex
  obtain ⟨BG0, hBG0⟩ := ((isCompact_closedBall x₁ r_x).prod
    (isCompact_closedBall y₁ r_y)).exists_bound_of_continuousOn
    ((hG_diff 0).continuousOn.mono fun _ hp ↦ ⟨hU_sub (hcb_x hp.1).2, trivial⟩)
  let B_G0 : ℝ := max BG0 1
  have hbd_succ (m : ℕ) : ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Wx, ∀ y ∈ Wy,
      ∀ h ∈ S' \ {0}, ‖h‖ < δ →
        ‖normalisedReductionGAn F_an F_ser lam (x, h, y) -
          ∑ k ∈ Finset.range (m + 1), h ^ k • G_ser k (x, y)‖ ≤ C * ‖h‖ ^ (m + 1) := by
    obtain ⟨C_F, hC_F, δ_F, hδ_F, hbd_F⟩ := hbd (m + 3)
    let C_m : ℝ := A_lam * C_F + ∑ r ∈ Finset.range (m + 3), 2 * B_H r / R_t ^ (m + 3 - r) + 1
    have hCm_pos : 0 < C_m := add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hA_lam.le hC_F.le)
      (Finset.sum_nonneg fun r _ ↦ by have := hBH_pos r; positivity)) zero_lt_one
    refine ⟨C_m, hCm_pos, min (R_t / 2) δ_F, lt_min (half_pos hR_t) hδ_F,
      fun x hx y hy h hh hlt ↦ ?_⟩
    have hh_ne : h ≠ 0 := hh.2
    have hh_Rt : h ∈ Metric.ball (0 : ℂ) (R_t / 2) :=
      mem_ball_zero_iff.mpr (hlt.trans_le (min_le_left _ _))
    have hh_cb : h ∈ Metric.closedBall (0 : ℂ) R_t :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR_t.le) hh_Rt)
    let z : Fin N → ℂ := h • (a x + y)
    have hF_bd := hbd_F x (hcb_x (Metric.ball_subset_closedBall hx)).1 z
      (hcb_Vy (ht_mem x hx y hy h hh_cb)) h ⟨hS'_sub hh.1, hh_ne⟩ (hlt.trans_le (min_le_right _ _))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCm_pos.le (by positivity))).mpr fun i ↦ ?_
    have hdiff_coord : (normalisedReductionGAn F_an F_ser lam (x, h, y) -
        ∑ k ∈ Finset.range (m + 1), h ^ k • G_ser k (x, y)) i =
        normalisedReductionGAn F_an F_ser lam (x, h, y) i -
          ∑ k ∈ Finset.range (m + 1), h ^ k * G_ser k (x, y) i := by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hdiff_coord]
    have hreidx := sum_normalisedReductionGSer_reidx hY (hF 0) hNF (hU_sub (hcb_x
      (Metric.ball_subset_closedBall hx)).2) y i (m + 1) h
    have hk0_sum : ∑ k ∈ Finset.range (m + 1), h ^ (k + 2) *
          (if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) =
        h ^ 2 * ((lam i x)⁻¹ * deriv (fun u ↦ a u i) x) := by
      rw [Finset.sum_range_succ']; simp
    have hmul_id : h ^ 2 * (normalisedReductionGAn F_an F_ser lam (x, h, y) i -
          ∑ k ∈ Finset.range (m + 1), h ^ k * G_ser k (x, y) i) =
        (normalisedHAn F_an lam (x, h, z) i -
          ∑ r ∈ Finset.range (m + 3), h ^ r * H_ser r (x, z) i) +
          ∑ r ∈ Finset.range (m + 3), h ^ r * (H_ser r (x, z) i -
            ∑ d ∈ Finset.range (m + 3 - r), (h ^ d / (d.factorial : ℂ)) *
              iteratedDeriv d (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0) := by
      have hG_an_mul : h ^ 2 * normalisedReductionGAn F_an F_ser lam (x, h, y) i =
          normalisedHAn F_an lam (x, h, z) i - h * y i -
            h ^ 2 * ((lam i x)⁻¹ * deriv (fun u ↦ a u i) x) := by
        simp only [normalisedReductionGAn_apply]; field_simp [hh_ne]; ring
      have hsum_split : ∑ k ∈ Finset.range (m + 1), h ^ (k + 2) * (G_ser k (x, y) i +
            if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) =
          h ^ 2 * (∑ k ∈ Finset.range (m + 1), h ^ k * G_ser k (x, y) i) +
            h ^ 2 * ((lam i x)⁻¹ * deriv (fun u ↦ a u i) x) := by
        simp only [mul_add, Finset.sum_add_distrib, hk0_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
      have hsum_r : ∑ r ∈ Finset.range (m + 3), h ^ r * (H_ser r (x, z) i -
            ∑ d ∈ Finset.range (m + 3 - r), (h ^ d / (d.factorial : ℂ)) *
              iteratedDeriv d (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0) =
          (∑ r ∈ Finset.range (m + 3), h ^ r * H_ser r (x, z) i) -
            (h * y i + h ^ 2 * (∑ k ∈ Finset.range (m + 1), h ^ k * G_ser k (x, y) i) +
              h ^ 2 * ((lam i x)⁻¹ * deriv (fun u ↦ a u i) x)) := by
        dsimp only [G_ser] at hsum_split ⊢
        rw [add_assoc (h * y i), ← hsum_split, hreidx]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [pow_add]; ring
      rw [hsum_r, mul_sub, hG_an_mul]; ring
    have h1_bd : ‖normalisedHAn F_an lam (x, h, z) i -
        ∑ r ∈ Finset.range (m + 3), h ^ r * H_ser r (x, z) i‖ ≤
        A_lam * C_F * ‖h‖ ^ (m + 3) := by
      have hrew : normalisedHAn F_an lam (x, h, z) i -
            ∑ r ∈ Finset.range (m + 3), h ^ r * H_ser r (x, z) i =
          (lam i x)⁻¹ *
            (F_an (x, h, z) - ∑ r ∈ Finset.range (m + 3), h ^ r • F_ser r (x, z)) i := by
        simp only [normalisedHAn_apply, H_ser, normalisedHSer_apply, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hrew, norm_mul]
      exact (mul_le_mul (hAlam_le i hx) ((norm_le_pi_norm _ i).trans hF_bd) (norm_nonneg _)
        hA_lam.le).trans_eq (by ring)
    have h2_bd (r : ℕ) (hr : r ∈ Finset.range (m + 3)) :
        ‖h ^ r * (H_ser r (x, z) i - ∑ d ∈ Finset.range (m + 3 - r),
          (h ^ d / (d.factorial : ℂ)) *
            iteratedDeriv d (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0)‖ ≤
        (2 * B_H r / R_t ^ (m + 3 - r)) * ‖h‖ ^ (m + 3) := by
      have hr_le : r ≤ m + 3 := (Finset.mem_range.mp hr).le
      have hslice_diff : DifferentiableOn ℂ (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i)
          (Metric.closedBall (0 : ℂ) R_t) :=
        ((differentiableOn_pi.mp (hH_diff r)) i).comp
          (by fun_prop : DifferentiableOn ℂ (fun t : ℂ ↦ (x, t • (a x + y)))
            (Metric.closedBall (0 : ℂ) R_t))
          fun t ht ↦ ⟨hU_sub (hcb_x (Metric.ball_subset_closedBall hx)).2,
            hVy_sub (hcb_Vy (ht_mem x hx y hy t ht))⟩
      have htay := norm_taylor_sub_sum_le_of_closedBall hR_t hslice_diff
        (fun w hw ↦ (norm_le_pi_norm _ i).trans
          (hBH_bd r x (Metric.ball_subset_closedBall hx) _ (ht_mem x hx y hy w hw)))
        (m + 3 - r) hh_Rt
      simp only [smul_eq_mul, max_eq_left (hBH_pos r).le] at htay
      rw [norm_mul, norm_pow]
      calc ‖h‖ ^ r * ‖H_ser r (x, z) i - ∑ d ∈ Finset.range (m + 3 - r),
              (h ^ d / (d.factorial : ℂ)) *
                iteratedDeriv d (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0‖
          ≤ ‖h‖ ^ r * (2 * B_H r * (‖h‖ / R_t) ^ (m + 3 - r)) :=
            mul_le_mul_of_nonneg_left htay (by positivity)
        _ = (2 * B_H r / R_t ^ (m + 3 - r)) * ‖h‖ ^ (m + 3) := by
            rw [div_pow, ← mul_assoc, mul_div_assoc', mul_comm (‖h‖ ^ r), mul_assoc,
              ← pow_add, add_tsub_cancel_of_le hr_le]; ring
    have hmul_bd : ‖h‖ ^ 2 * ‖normalisedReductionGAn F_an F_ser lam (x, h, y) i -
        ∑ k ∈ Finset.range (m + 1), h ^ k * G_ser k (x, y) i‖ ≤
        C_m * (‖h‖ ^ 2 * ‖h‖ ^ (m + 1)) := by
      rw [← norm_pow, ← norm_mul, hmul_id]
      refine (norm_add_le _ _).trans ((add_le_add h1_bd ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum h2_bd).trans_eq (Finset.sum_mul _ _ _).symm))).trans ?_)
      rw [← add_mul, norm_pow, ← pow_add, show 2 + (m + 1) = m + 3 by omega]
      exact mul_le_mul_of_nonneg_right (by dsimp [C_m]; linarith) (by positivity)
    exact le_of_mul_le_mul_left (by linarith) (pow_pos (norm_pos_iff.mpr hh_ne) 2)
  refine ⟨Wx, Wy, Metric.isOpen_ball, Metric.isOpen_ball,
    fun _ hx ↦ (hcb_x (Metric.ball_subset_closedBall hx)).2,
    fun _ hy ↦ hcb_y (Metric.ball_subset_closedBall hy),
    Metric.mem_ball_self hr_x, Metric.mem_ball_self hr_y, fun n ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨C₁, hC₁, δ₁, hδ₁, hbd₁⟩ := hbd_succ 0
    refine ⟨C₁ + B_G0 + 1, by positivity, min δ₁ 1, lt_min hδ₁ zero_lt_one,
      fun x hx y hy h hh hlt ↦ ?_⟩
    have h1 := hbd₁ x hx y hy h hh (hlt.trans_le (min_le_left _ _))
    have h2 : ‖G_ser 0 (x, y)‖ ≤ B_G0 :=
      (hBG0 (x, y) ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hy⟩).trans
        (le_max_left _ _)
    have hh1 : ‖h‖ ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      pow_one] at h1
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    calc ‖normalisedReductionGAn F_an F_ser lam (x, h, y)‖
        = ‖(normalisedReductionGAn F_an F_ser lam (x, h, y) - G_ser 0 (x, y)) + G_ser 0 (x, y)‖ :=
          by rw [sub_add_cancel]
      _ ≤ ‖normalisedReductionGAn F_an F_ser lam (x, h, y) - G_ser 0 (x, y)‖ + ‖G_ser 0 (x, y)‖ :=
          norm_add_le _ _
      _ ≤ C₁ * ‖h‖ + B_G0 := add_le_add h1 h2
      _ ≤ C₁ + B_G0 + 1 := by nlinarith
  | succ m => exact hbd_succ m

/-- **Holomorphic extension across `ℏ = 0`** for `normalisedReductionGAn` (`project.tex:486`). -/
theorem normalisedReductionGAn_holomorphic_across_zero {N : ℕ} {X S S₀ U S₁ : Set ℂ}
    {Y Y' : Set (Fin N → ℂ)} {F_an F_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hsys : IsSingularlyPerturbedSystem X S Y F_an F_ser)
    (hNF : IsNormalForm X Y F_ser lam)
    (hS₀ : IsOpen S₀) (h0S₀ : (0 : ℂ) ∈ S₀)
    (hF_ext : DifferentiableOn ℂ F_ext (X ×ˢ (S₀ ×ˢ Y)))
    (hEq : Set.EqOn F_ext F_an (X ×ˢ ((S ∩ S₀) ×ˢ Y)))
    (hU : IsOpen U) (hU_sub : U ⊆ X)
    (hY' : IsOpen Y') (_h0Y' : (0 : Fin N → ℂ) ∈ Y')
    (hS₁ : IsOpen S₁) (h0S₁ : (0 : ℂ) ∈ S₁) (hS₁_sub : S₁ ⊆ S₀)
    (hmap : ∀ x ∈ U, ∀ h ∈ S₁, ∀ y ∈ Y', h • (normalFormOrderOneCoeff F_ser lam x + y) ∈ Y) :
    ∃ G_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ,
      DifferentiableOn ℂ G_ext (U ×ˢ (S₁ ×ˢ Y')) ∧
      Set.EqOn G_ext (normalisedReductionGAn F_ext F_ser lam) (U ×ˢ ((S₁ \ {0}) ×ˢ Y')) ∧
      Set.EqOn G_ext (normalisedReductionGAn F_an F_ser lam) (U ×ˢ (((S ∩ S₁) \ {0}) ×ˢ Y')) ∧
      ∀ k : ℕ, ∀ x ∈ U, ∀ y ∈ Y',
        normalisedReductionGSer F_ser lam k (x, y) =
          (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ G_ext (x, h, y)) 0 := by
  obtain ⟨hX, hY, _, hS_cl, _, hF_diff, hAsymp⟩ := hsys
  let a := normalFormOrderOneCoeff F_ser lam
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  let φ : (ℂ × (Fin N → ℂ)) × ℂ → Fin N → ℂ :=
    fun q ↦ normalisedReductionGAn F_ext F_ser lam (q.1.1, q.2, q.1.2)
  have hG_ext_diff0 : DifferentiableOn ℂ (normalisedReductionGAn F_ext F_ser lam)
      (U ×ˢ ((S₁ \ {0}) ×ˢ Y')) :=
    differentiableOn_normalisedReductionGAn hX hNF.1 hU_sub
      (Set.sdiff_subset.trans hS₁_sub) (fun _ hh ↦ hh.2) hlam_diff hlam_ne hF_ext (hF_diff 1)
      fun x hx h hh y hy ↦ hmap x hx h hh.1 y hy
  have hφ_diff : DifferentiableOn ℂ φ ((U ×ˢ Y') ×ˢ (S₁ \ {0})) :=
    hG_ext_diff0.comp
      ((differentiable_fst.comp differentiable_fst).prodMk
        (differentiable_snd.prodMk (differentiable_snd.comp differentiable_fst))).differentiableOn
      fun _ hq ↦ ⟨hq.1.1, hq.2, hq.1.2⟩
  have hF_taylor := taylorCoeff_eq_of_analytic_extension' hX hY hS_cl hS₀ h0S₀ hF_ext
    (fun _ hp ↦ hEq ⟨hp.1, ⟨hp.2.1.1.1, hp.2.1.2⟩, hp.2.2⟩) hAsymp
  have hbd : (0 : ℂ) ∈ S₁ → ∀ w ∈ U ×ˢ Y', ∃ t ∈ 𝓝 (0 : ℂ),
      BddAbove ((norm ∘ fun z ↦ φ (w, z)) '' (t \ {0})) := fun _ ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp hS₁ 0 h0S₁
    let R := ρ / 2
    have hR : 0 < R := half_pos hρ
    have hcb : Metric.closedBall (0 : ℂ) R ⊆ S₁ :=
      (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball_ρ
    let ψ : ℂ → Fin N → ℂ := fun h ↦ normalisedHAn F_ext lam (x, h, h • (a x + y))
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.closedBall (0 : ℂ) R) := by
      refine differentiableOn_pi.mpr fun i ↦ ?_
      have hψi : (fun h ↦ ψ h i) =
          (fun _ : ℂ ↦ (lam i x)⁻¹) * (fun p ↦ F_ext p i) ∘ fun h ↦ (x, h, h • (a x + y)) := by
        ext h; simp [ψ, normalisedHAn_apply]
      rw [hψi]
      exact (differentiableOn_const (lam i x)⁻¹).mul
        (((differentiableOn_pi.mp hF_ext) i).comp
          ((differentiableOn_const x).prodMk ((differentiableOn_id (𝕜 := ℂ)).prodMk
            (by fun_prop : DifferentiableOn ℂ (fun h : ℂ ↦ h • (a x + y))
              (Metric.closedBall (0 : ℂ) R))))
          fun h hh ↦ ⟨hU_sub hx, hS₁_sub (hcb hh), hmap x hx h (hcb hh) y hy⟩)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hψ_diff.continuousOn
    have hψ0 : ψ 0 = 0 := by
      ext i; have h0 := hF_taylor 0 x (hU_sub hx) 0 hNF.1
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul] at h0
      simp [ψ, normalisedHAn_apply, ← h0, hNF.2.2.1 x (hU_sub hx)]
    have hψ1 : deriv ψ 0 = y := by
      let Φ : ℂ × (Fin N → ℂ) → Fin N → ℂ := fun p ↦ F_ext (x, p.1, p.2)
      have hΦ_at : DifferentiableAt ℂ Φ (0, 0) :=
        (hF_ext.comp ((differentiableOn_const x).prodMk differentiableOn_id)
          fun _ hp ↦ ⟨hU_sub hx, hp⟩).differentiableAt ((hS₀.prod hY).mem_nhds ⟨h0S₀, hNF.1⟩)
      have hu : HasDerivAt (fun h : ℂ ↦ (h, h • (a x + y))) (1, a x + y) 0 :=
        (hasDerivAt_id (0 : ℂ)).prodMk
          (((hasDerivAt_id (0 : ℂ)).smul_const (a x + y)).congr_deriv (one_smul ℂ (a x + y)))
      have hcomp0 : HasDerivAt (Φ ∘ fun h : ℂ ↦ (h, h • (a x + y)))
          (fderiv ℂ Φ (0, 0) (1, a x + y)) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 (by simpa [zero_smul] using hΦ_at.hasFDerivAt) hu
      have hcomp' : HasDerivAt (fun h ↦ F_ext (x, h, h • (a x + y)))
          (fderiv ℂ Φ (0, 0) (1, a x + y)) 0 := hcomp0
      have h10 : fderiv ℂ Φ (0, 0) (1, 0) = F_ser 1 (x, 0) := by
        have ht1 := hF_taylor 1 x (hU_sub hx) 0 hNF.1
        simp only [Nat.factorial_one, Nat.cast_one, inv_one, iteratedDeriv_one, one_smul] at ht1
        have hu10 : HasDerivAt (fun h : ℂ ↦ (h, (0 : Fin N → ℂ))) (1, 0) 0 :=
          (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : Fin N → ℂ))
        have hc : HasDerivAt (Φ ∘ fun h : ℂ ↦ (h, (0 : Fin N → ℂ)))
            (fderiv ℂ Φ (0, 0) (1, 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt 0 hΦ_at.hasFDerivAt hu10
        exact hc.deriv.symm.trans ht1.symm
      have h01 :
          fderiv ℂ Φ (0, 0) (0, a x + y) = fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0 (a x + y) := by
        have hd2 : HasFDerivAt (fun z : Fin N → ℂ ↦ Φ (0, z))
            ((fderiv ℂ Φ (0, 0)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ))) 0 :=
          hΦ_at.hasFDerivAt.comp 0 ((hasFDerivAt_const (0 : ℂ) (0 : Fin N → ℂ)).prodMk
            (hasFDerivAt_id (0 : Fin N → ℂ)))
        have hev : (fun z : Fin N → ℂ ↦ Φ (0, z)) =ᶠ[𝓝 0] fun z ↦ F_ser 0 (x, z) :=
          Filter.eventually_of_mem (hY.mem_nhds hNF.1) fun z hz ↦ by
            simpa using (hF_taylor 0 x (hU_sub hx) z hz).symm
        have heq := congr_arg (fun L : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) ↦ L (a x + y))
          (hd2.fderiv.symm.trans hev.fderiv_eq)
        simpa [ContinuousLinearMap.comp_apply] using heq
      have hF_deriv : deriv (fun h ↦ F_ext (x, h, h • (a x + y))) 0 =
          F_ser 1 (x, 0) + fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0 (a x + y) := by
        rw [hcomp'.deriv, show ((1 : ℂ), a x + y) = (1, 0) + (0, a x + y) by ext <;> simp,
          map_add, h10, h01]
      let L_lam : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun i ↦
        (lam i x)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i
      have hψ_deriv : HasDerivAt ψ
          (L_lam (F_ser 1 (x, 0) + fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0 (a x + y))) 0 := by
        rw [show ψ = L_lam ∘ fun h ↦ F_ext (x, h, h • (a x + y)) by
          ext h i; simp [ψ, L_lam, normalisedHAn_apply]]
        refine L_lam.hasFDerivAt.comp_hasDerivAt 0 ?_
        rw [← hF_deriv, hcomp'.deriv]; exact hcomp'
      rw [hψ_deriv.deriv]; ext i
      have hlam_i := hlam_ne i x (hU_sub hx)
      have ha_i : a x i = -(lam i x)⁻¹ * F_ser 1 (x, 0) i :=
        normalFormOrderOneCoeff_apply F_ser lam x i
      simp only [L_lam, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, map_add]
      rw [hNF.2.2.2 x (hU_sub hx) (a x) i, hNF.2.2.2 x (hU_sub hx) y i, ha_i]
      field_simp [hlam_i]
      ring
    refine ⟨Metric.ball 0 (R / 2), Metric.ball_mem_nhds 0 (half_pos hR),
      2 * max B 0 / R ^ 2 + ‖fun i ↦ (lam i x)⁻¹ * deriv (fun u ↦ a u i) x‖, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have htay := norm_taylor_sub_sum_le_of_closedBall hR hψ_diff hB 2 hh.1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at htay
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
      one_smul, pow_one, Nat.factorial_one, iteratedDeriv_one, hψ0, hψ1, zero_add] at htay
    have hphi_rew : φ ((x, y), h) = (h ^ 2)⁻¹ • (ψ h - h • y) -
        fun i ↦ (lam i x)⁻¹ * deriv (fun u ↦ a u i) x := by
      ext i; simp only [φ, normalisedReductionGAn_apply, ψ, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [Function.comp_apply, hphi_rew]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, norm_inv, norm_pow]
    have hinv : (‖h‖ ^ 2)⁻¹ * (2 * max B 0 * (‖h‖ / R) ^ 2) = 2 * max B 0 / R ^ 2 := by
      rw [div_pow]; field_simp [norm_ne_zero_iff.mpr hh.2, hR.ne']
    exact (mul_le_mul_of_nonneg_left htay (by positivity)).trans_eq hinv
  have hφ_an : AnalyticOnNhd ℂ φ ((U ×ˢ Y') ×ˢ (S₁ \ {0})) := fun q hq ↦
    hφ_diff.analyticAt_of_finiteDimensional
      (((hU.prod hY').prod (hS₁.sdiff isClosed_singleton)).mem_nhds hq)
  obtain ⟨g, hg_an, hg_eq⟩ := TauCeti.exists_analyticOnNhd_prod_eqOn (hU.prod hY') hS₁ hφ_an hbd
  let G_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ := fun p ↦ g ((p.1, p.2.2), p.2.1)
  have hG_diff : DifferentiableOn ℂ G_ext (U ×ˢ (S₁ ×ˢ Y')) :=
    hg_an.differentiableOn.comp
      ((differentiable_fst.prodMk (differentiable_snd.comp differentiable_snd)).prodMk
        (differentiable_fst.comp differentiable_snd)).differentiableOn
      fun _ hp ↦ ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
  have hG_eq1 : Set.EqOn G_ext (normalisedReductionGAn F_ext F_ser lam)
      (U ×ˢ ((S₁ \ {0}) ×ˢ Y')) := fun p hp ↦ hg_eq ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
  have hG_eq2 : Set.EqOn G_ext (normalisedReductionGAn F_an F_ser lam)
      (U ×ˢ (((S ∩ S₁) \ {0}) ×ˢ Y')) := fun p hp ↦ by
    rw [hG_eq1 ⟨hp.1, ⟨hp.2.1.1.2, hp.2.1.2⟩, hp.2.2⟩]
    ext i; simp only [normalisedReductionGAn_apply, normalisedHAn_apply]
    rw [hEq (x := (p.1, p.2.1, p.2.1 • (normalFormOrderOneCoeff F_ser lam p.1 + p.2.2)))
      ⟨hU_sub hp.1, ⟨hp.2.1.1.1, hS₁_sub hp.2.1.1.2⟩,
        hmap p.1 hp.1 p.2.1 hp.2.1.1.2 p.2.2 hp.2.2⟩]
  refine ⟨G_ext, hG_diff, hG_eq1, hG_eq2, fun k x hx y hy ↦ ?_⟩
  exact taylorCoeff_eq_of_analytic_extension' hU hY' hS_cl hS₁ h0S₁ hG_diff
    (fun _ hp ↦ hG_eq2 ⟨hp.1, ⟨⟨hp.2.1.1.1, hp.2.1.2⟩, hp.2.1.1.2⟩, hp.2.2⟩)
    (hasLocallyUniformAsymptoticExpansion_normalisedReduction hX hY hNF.1 hU hU_sub hY'
      Subset.rfl hF_diff hNF hAsymp) k x hx y hy

/-- **Lemma 2**: reducing a system in normal
form around `x₀ ∈ X` via `f = ℏ (a + g)` yields a normalised system on open subdomains `U' ⊆ X`,
`S' ⊆ S`, `Y' ∋ 0`; if `F_an` extends holomorphically across `ℏ = 0`, so does `G_an`. -/
theorem lemma2_normalised_reduction {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hsys : IsSingularlyPerturbedSystem X S Y F_an F_ser)
    (hNF : IsNormalForm X Y F_ser lam) {x₀ : ℂ} (hx₀ : x₀ ∈ X) :
    ∃ U' S' : Set ℂ, ∃ Y' : Set (Fin N → ℂ),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ X ∧ IsOpen Y' ∧ (0 : Fin N → ℂ) ∈ Y' ∧
      IsOpen S' ∧ S' ⊆ S ∧ (∀ h ∈ S', h ≠ 0) ∧ (0 : ℂ) ∈ closure (S' \ {0}) ∧
      (∀ x ∈ U', ∀ h ∈ S', ∀ y ∈ Y',
        h • (normalFormOrderOneCoeff F_ser lam x + y) ∈ Y) ∧
      IsNormalisedSystem U' S' Y' lam
        (normalisedReductionGAn F_an F_ser lam) (normalisedReductionGSer F_ser lam) ∧
      (∀ {S₀ : Set ℂ} {F_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ},
        IsOpen S₀ → (0 : ℂ) ∈ S₀ → DifferentiableOn ℂ F_ext (X ×ˢ (S₀ ×ˢ Y)) →
        Set.EqOn F_ext F_an (X ×ˢ ((S ∩ S₀) ×ˢ Y)) →
        ∃ S₁ : Set ℂ, ∃ G_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ,
          IsOpen S₁ ∧ (0 : ℂ) ∈ S₁ ∧ S₁ ⊆ S₀ ∧ DifferentiableOn ℂ G_ext (U' ×ˢ (S₁ ×ˢ Y')) ∧
          Set.EqOn G_ext (normalisedReductionGAn F_an F_ser lam) (U' ×ˢ ((S' ∩ S₁) ×ˢ Y')) ∧
          ∀ k : ℕ, ∀ x ∈ U', ∀ y ∈ Y', normalisedReductionGSer F_ser lam k (x, y) =
            (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ G_ext (x, h, y)) 0) := by
  obtain ⟨hX, hY, hS_open, hS_cl, hFan_diff, hF_diff, hAsymp⟩ := hsys
  let a := normalFormOrderOneCoeff F_ser lam
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have ha_diff := differentiableOn_normalFormOrderOneCoeff hNF.1 hlam_diff hlam_ne (hF_diff 1)
  obtain ⟨r₀, hr₀, hbx₀⟩ := Metric.isOpen_iff.mp hX x₀ hx₀
  obtain ⟨r₁, hr₁, hba⟩ := Metric.mem_nhds_iff.mp
    ((ha_diff.continuousOn.continuousAt (hX.mem_nhds hx₀)).preimage_mem_nhds
      (Metric.ball_mem_nhds (a x₀) one_pos))
  obtain ⟨δ_Y, hδ_Y, hball_Y⟩ := Metric.isOpen_iff.mp hY 0 hNF.1
  let r_x : ℝ := min r₀ r₁
  let M_a : ℝ := ‖a x₀‖ + 1
  let r_h : ℝ := δ_Y / (M_a + 2)
  have hr_x : 0 < r_x := lt_min hr₀ hr₁
  have hr_h : 0 < r_h := by positivity
  let U' : Set ℂ := Metric.ball x₀ r_x
  let Y' : Set (Fin N → ℂ) := Metric.ball 0 1
  let S' : Set ℂ := (S \ {0}) ∩ Metric.ball 0 r_h
  have hU'_sub : U' ⊆ X := (Metric.ball_subset_ball (min_le_left _ _)).trans hbx₀
  have hS'_cl : (0 : ℂ) ∈ closure (S' \ {0}) := by
    rw [mem_closure_iff_nhds]; intro W hW
    obtain ⟨h, hhW, hhS, hh0⟩ := mem_closure_iff_nhds.mp hS_cl _
      (Filter.inter_mem hW (Metric.ball_mem_nhds (0 : ℂ) hr_h))
    exact ⟨h, hhW.1, ⟨⟨hhS, hh0⟩, hhW.2⟩, hh0⟩
  have hmap_gen : ∀ x ∈ U', ∀ h ∈ Metric.ball (0 : ℂ) r_h, ∀ y ∈ Y', h • (a x + y) ∈ Y :=
    fun x hx h hh y hy ↦ by
      have ha_lt : ‖a x - a x₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using
          hba (Metric.ball_subset_ball (min_le_right _ _) hx)
      have ha_n : ‖a x‖ ≤ M_a := by dsimp [M_a]; linarith [norm_sub_norm_le (a x) (a x₀)]
      have hy_n : ‖y‖ < 1 := by simpa [Y', Metric.mem_ball, dist_zero_right] using hy
      have hh_n : ‖h‖ < r_h := by simpa [Metric.mem_ball, dist_zero_right] using hh
      refine hball_Y (mem_ball_zero_iff.mpr ?_)
      rw [norm_smul]
      calc ‖h‖ * ‖a x + y‖ ≤ r_h * (M_a + 1) :=
            mul_le_mul hh_n.le ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) hr_h.le
        _ < δ_Y := by
            dsimp [r_h]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (a x₀)]
  have hS'_sub : S' ⊆ S := fun _ hh ↦ hh.1.1
  have hS'_ne : ∀ h ∈ S', h ≠ 0 := fun _ hh ↦ hh.1.2
  have hG_an_diff := differentiableOn_normalisedReductionGAn hX hNF.1 hU'_sub
    hS'_sub hS'_ne hlam_diff hlam_ne hFan_diff (hF_diff 1)
    fun x hx h hh y hy ↦ hmap_gen x hx h hh.2 y hy
  refine ⟨U', S', Y', Metric.isOpen_ball, Metric.mem_ball_self hr_x, hU'_sub, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos, (hS_open.sdiff isClosed_singleton).inter Metric.isOpen_ball,
    hS'_sub, hS'_ne, hS'_cl,
    fun x hx h hh y hy ↦ hmap_gen x hx h hh.2 y hy,
    ⟨Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      (hS_open.sdiff isClosed_singleton).inter Metric.isOpen_ball, hS'_cl,
      fun i ↦ ⟨(hlam_diff i).mono hU'_sub, fun x hx ↦ hlam_ne i x (hU'_sub hx)⟩, hG_an_diff,
      fun k ↦ (differentiableOn_normalisedReductionGSer hX hY hNF.1
        hlam_diff hlam_ne hF_diff k).mono (Set.prod_mono hU'_sub (Set.subset_univ _)),
      hasLocallyUniformAsymptoticExpansion_normalisedReduction hX hY hNF.1 Metric.isOpen_ball
        hU'_sub Metric.isOpen_ball hS'_sub hF_diff hNF hAsymp⟩, ?_⟩
  intro S₀ F_ext hS₀ h0S₀ hF_ext hEq
  let S₁ : Set ℂ := S₀ ∩ Metric.ball 0 r_h
  obtain ⟨G_ext, hG_ext_diff, _, hG_ext_eq, hG_ext_taylor⟩ :=
    normalisedReductionGAn_holomorphic_across_zero ⟨hX, hY, hS_open, hS_cl, hFan_diff, hF_diff,
      hAsymp⟩ hNF hS₀ h0S₀ hF_ext hEq Metric.isOpen_ball hU'_sub Metric.isOpen_ball
      (Metric.mem_ball_self one_pos) (hS₀.inter Metric.isOpen_ball)
      ⟨h0S₀, Metric.mem_ball_self hr_h⟩
      Set.inter_subset_left (fun x hx h hh y hy ↦ hmap_gen x hx h hh.2 y hy)
  exact ⟨S₁, G_ext, hS₀.inter Metric.isOpen_ball, ⟨h0S₀, Metric.mem_ball_self hr_h⟩,
    Set.inter_subset_left, hG_ext_diff,
    fun _ hp ↦ hG_ext_eq ⟨hp.1, ⟨⟨hp.2.1.1.1.1, hp.2.1.2⟩, hp.2.1.1.1.2⟩, hp.2.2⟩, hG_ext_taylor⟩

end Lemma2NormalisedReduction

section UniformGevreyLift

/-- Uniform Gevrey-1 transfer for `f_an x ℏ = ℏ • (a x + g_an x ℏ)` (used by Proposition 2). -/
theorem hasUniformGevrey1Param_normalisedReductionLift {N : ℕ} {U S : Set ℂ} {R B_a : ℝ}
    (hS_bd : ∀ h ∈ S, ‖h‖ ≤ R)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (ha_bd : ∀ x ∈ U, ‖normalFormOrderOneCoeff F_ser lam x‖ ≤ B_a)
    {g_an : ℂ → ℂ → Fin N → ℂ} {g_ser : ℕ → ℂ → Fin N → ℂ}
    (hg : HasUniformGevrey1Param U S g_an g_ser) :
    HasUniformGevrey1Param U S
      (fun x h ↦ h • (normalFormOrderOneCoeff F_ser lam x + g_an x h))
      (normalisedReductionLift F_ser lam g_ser) := by
  have h1 := ((HasUniformGevrey1Param.of_indep (S := S) ha_bd).add hg).id_smul_of_norm_le hS_bd
  have hser : (fun k x ↦ if k = 0 then (0 : Fin N → ℂ) else
      (if k - 1 = 0 then normalFormOrderOneCoeff F_ser lam x else 0) + g_ser (k - 1) x) =
      normalisedReductionLift F_ser lam g_ser := by
    funext k x; rcases k with _ | _ | m <;> simp
  exact hser ▸ h1

/-- `borelDisc` specialization of `hasUniformGevrey1Param_normalisedReductionLift`. -/
theorem hasUniformGevrey1Param_normalisedReductionLift_borelDisc {N : ℕ} {U : Set ℂ}
    {θ R B_a : ℝ} (hR : 0 < R)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (ha_bd : ∀ x ∈ U, ‖normalFormOrderOneCoeff F_ser lam x‖ ≤ B_a)
    {g_an : ℂ → ℂ → Fin N → ℂ} {g_ser : ℕ → ℂ → Fin N → ℂ}
    (hg : HasUniformGevrey1Param U (Asymptotics.borelDisc θ R) g_an g_ser) :
    HasUniformGevrey1Param U (Asymptotics.borelDisc θ R)
      (fun x h ↦ h • (normalFormOrderOneCoeff F_ser lam x + g_an x h))
      (normalisedReductionLift F_ser lam g_ser) :=
  hasUniformGevrey1Param_normalisedReductionLift
    (fun _ hh ↦ (Asymptotics.norm_lt_of_mem_borelDisc hR hh).le) ha_bd hg

end UniformGevreyLift

section Witness

/-- Concrete non-vacuity witness for Lemma 2 with proper open `Y = ball 0 1 ≠ Set.univ`. -/
theorem normalisedReduction_witness_n2 :
    let X : Set ℂ := Set.univ
    let S : Set ℂ := Metric.ball 0 1
    let Y : Set (Fin 2 → ℂ) := Metric.ball 0 1
    let lam : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]
    let F_an : ℂ × ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ :=
      fun p ↦ ![p.2.2 0 + p.2.2 1 ^ 2 + p.2.1, 2 * p.2.2 1 + p.2.1 * (1 + p.2.2 0)]
    let F_ser : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ
      | 0 => fun p ↦ ![p.2 0 + p.2 1 ^ 2, 2 * p.2 1]
      | 1 => fun p ↦ ![1, 1 + p.2 0]
      | _ + 2 => fun _ ↦ 0
    Y ≠ Set.univ ∧ IsSingularlyPerturbedSystem X S Y F_an F_ser ∧
      IsNormalForm X Y F_ser lam := by
  intro X S Y lam F_an F_ser
  refine ⟨fun hY ↦ ?_, ⟨isOpen_univ, Metric.isOpen_ball, Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩,
    ⟨Metric.mem_ball_self one_pos, fun i ↦ ⟨?_, fun x _ ↦ ?_⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp [F_ser], fun x _ v i ↦ ?_⟩⟩
  · have hmem : (fun _ : Fin 2 ↦ (2 : ℂ)) ∈ Y := hY ▸ Set.mem_univ _
    have hmem' : ‖(fun _ : Fin 2 ↦ (2 : ℂ))‖ < 1 := by
      simp [Y, Metric.mem_ball, dist_zero_right] at hmem
    have hlt := (norm_le_pi_norm (fun _ : Fin 2 ↦ (2 : ℂ)) 0).trans_lt hmem'
    norm_num at hlt
  · rw [mem_closure_iff_nhds]; intro W hW
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
    let h : ℂ := ((min r 1 / 2 : ℝ) : ℂ)
    have hh0 : h ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hhn : ‖h‖ = min r 1 / 2 := by simp [h, hr.le]
    exact ⟨h, hrW (mem_ball_zero_iff.mpr (by rw [hhn]; linarith [min_le_left r 1])),
      mem_ball_zero_iff.mpr (by rw [hhn]; linarith [min_le_right r 1]), hh0⟩
  · refine differentiableOn_pi.mpr fun i ↦ ?_; fin_cases i <;> dsimp [F_an] <;> fun_prop
  · intro k; refine differentiableOn_pi.mpr fun i ↦ ?_
    rcases k with _ | _ | _ <;> fin_cases i <;> dsimp [F_ser] <;> fun_prop
  · intro x₀ _ y₀ hy₀
    refine ⟨Set.univ, Metric.ball (0 : Fin 2 → ℂ) 1, isOpen_univ, Metric.isOpen_ball,
      Subset.rfl, Subset.rfl, trivial, hy₀, fun n ↦ ?_⟩
    rcases n with _ | _ | m
    · refine ⟨6, by positivity, 1, zero_lt_one, fun x _ y hy h _ hh ↦ ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      have hy0 : ‖y 0‖ ≤ 1 := (norm_le_pi_norm y 0).trans (mem_ball_zero_iff.mp hy).le
      have hy1 : ‖y 1‖ ≤ 1 := (norm_le_pi_norm y 1).trans (mem_ball_zero_iff.mp hy).le
      have hy1_sq : ‖y 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y 1)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i <;> dsimp [F_an]
      · have h_tri : ‖y 0 + y 1 ^ 2 + h‖ ≤ ‖y 0‖ + ‖y 1‖ ^ 2 + ‖h‖ := by
          calc ‖y 0 + y 1 ^ 2 + h‖ ≤ ‖y 0 + y 1 ^ 2‖ + ‖h‖ := norm_add_le _ _
            _ ≤ ‖y 0‖ + ‖y 1 ^ 2‖ + ‖h‖ := add_le_add (norm_add_le _ _) le_rfl
            _ = ‖y 0‖ + ‖y 1‖ ^ 2 + ‖h‖ := by rw [norm_pow]
        linarith
      · have h_tri : ‖2 * y 1 + h * (1 + y 0)‖ ≤ 2 * ‖y 1‖ + ‖h‖ * (1 + ‖y 0‖) := by
          refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using norm_add_le 1 (y 0)) (norm_nonneg _)
        nlinarith [norm_nonneg h, norm_nonneg (y 0)]
    · refine ⟨3, by positivity, 1, zero_lt_one, fun x _ y hy h _ _ ↦ ?_⟩
      have hy0 : ‖y 0‖ ≤ 1 := (norm_le_pi_norm y 0).trans (mem_ball_zero_iff.mp hy).le
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      have hdiff : F_an (x, h, y) - ∑ k ∈ Finset.range 1, h ^ k • F_ser k (x, y) =
          h • F_ser 1 (x, y) := by
        ext j; fin_cases j <;> simp [F_an, F_ser]
      rw [hdiff, Pi.smul_apply, smul_eq_mul, norm_mul, mul_comm ‖h‖, Nat.zero_add, pow_one]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      fin_cases i
      · simp [F_ser]
      · dsimp [F_ser]
        change ‖1 + y 0‖ ≤ 3
        exact (norm_add_le 1 (y 0)).trans
          (by simpa using (add_le_add_right hy0 1).trans (by norm_num))
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ y _ h _ _ ↦ ?_⟩
      have hdiff : F_an (x, h, y) - ∑ k ∈ Finset.range (m + 2), h ^ k • F_ser k (x, y) = 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        ext j; fin_cases j <;> simp [F_an, F_ser] <;> ring
      rw [hdiff, norm_zero]; positivity
  · fin_cases i <;> exact differentiableOn_const _
  · fin_cases i <;> simp [lam]
  · let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, (2 : ℂ) • ContinuousLinearMap.proj 1]
    have hfd0 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) (0 : Fin 2 → ℂ) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
    have hfd1 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 1 ^ 2)
        (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) (0 : Fin 2 → ℂ) := by
      have h : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 1 * y 1)
          ((0 : Fin 2 → ℂ) 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1 +
            (0 : Fin 2 → ℂ) 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)
          (0 : Fin 2 → ℂ) := hp1.mul hp1
      rw [Pi.zero_apply, zero_smul, add_zero] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ pow_two (y 1))
    have hfd : HasFDerivAt (fun y : Fin 2 → ℂ ↦ F_ser 0 (x, y)) L 0 := by
      rw [hasFDerivAt_pi]
      intro j; fin_cases j
      · have h0 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 0 + y 1 ^ 2)
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
              (0 : (Fin 2 → ℂ) →L[ℂ] ℂ)) (0 : Fin 2 → ℂ) := hfd0.add hfd1
        simpa [F_ser, L] using h0
      · simpa [F_ser, L] using hp1.const_mul (2 : ℂ)
    rw [hfd.fderiv]; fin_cases i <;> simp [L, lam]

end Witness

end Papers.arxiv_2201_04526
