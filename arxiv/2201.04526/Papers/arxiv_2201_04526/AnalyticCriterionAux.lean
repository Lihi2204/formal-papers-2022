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

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Papers.arxiv_2201_04526.CharacteristicFlow
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.NormalForm
public import Papers.arxiv_2201_04526.NormalisedSystemDefs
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
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RemovableSingularity

/-!
# Auxiliary Estimates for Proposition 2 (Analytic Coefficient Criterion)

Provides Cauchy derivative estimates, Taylor-coefficient identification for holomorphic extensions
of `H = Λ⁻¹ F` and `G = ℏ⁻² K - V a`, uniform Gevrey-1 reduction bounds, and the Gevrey-1
lift transfer used by `Papers.arxiv_2201_04526.AnalyticCriterion`.
-/

public section

namespace Papers.arxiv_2201_04526

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

section AnalyticCriterionHelpers

lemma norm_iteratedDeriv_le_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E} {r K : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) r))
    (hb : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖φ w‖ ≤ K) (n : ℕ) :
    ‖iteratedDeriv n φ 0‖ ≤ (n.factorial : ℝ) * K / r ^ n := by
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n hφ
  have hnorm_circ : ‖∮ w in C((0 : ℂ), r), (1 / (w - 0) ^ (n + 1)) • φ w‖ ≤
      2 * Real.pi * r * (K / r ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_norm : ‖w - 0‖ = r := by simpa [dist_eq_norm] using hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; simpa using hw_norm.le
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb w hw_cb) (by positivity)
  have hnorm_lhs :
      ‖(2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n φ 0‖ =
        (2 * Real.pi / (n.factorial : ℝ)) * ‖iteratedDeriv n φ 0‖ := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hcauchy, hnorm_lhs, show 2 * Real.pi * r * (K / r ^ (n + 1)) =
      (2 * Real.pi / (n.factorial : ℝ)) * ((n.factorial : ℝ) * K / r ^ n) by
    rw [pow_succ']
    field_simp [hr.ne', (Nat.cast_pos.mpr n.factorial_pos).ne', Real.two_pi_pos.ne']] at hnorm_circ
  exact le_of_mul_le_mul_left hnorm_circ (by positivity)

private lemma iteratedDeriv_eq_zero_of_bound_pow' {φ : ℂ → ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ρ)) {m : ℕ}
    (hbd : ∀ h ∈ Metric.ball (0 : ℂ) ρ, ‖φ h‖ ≤ K * ‖h‖ ^ (m + 1)) :
    iteratedDeriv m φ 0 = 0 := by
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  let K' : ℝ := max K 0
  let M_c : ℝ := (m.factorial : ℝ) * K' + 1
  have hM_c : 0 < M_c := by positivity
  let δ : ℝ := min (ρ / 2) (ε / M_c)
  have hδ : 0 < δ := lt_min (half_pos hρ) (div_pos hε hM_c)
  have hcb : Metric.closedBall (0 : ℂ) δ ⊆ Metric.ball (0 : ℂ) ρ :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ))
  have hca := norm_iteratedDeriv_le_of_closedBall hδ (hφ.mono hcb) (fun w hw ↦ by
    have hw_le : ‖w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (hbd w (hcb hw)).trans (mul_le_mul (le_max_left K 0)
      (pow_le_pow_left₀ (norm_nonneg w) hw_le (m + 1)) (by positivity) (le_max_right K 0))) m
  rw [show (m.factorial : ℝ) * (K' * δ ^ (m + 1)) / δ ^ m = (m.factorial : ℝ) * K' * δ by
    rw [pow_succ]; field_simp [hδ.ne']] at hca
  calc ‖iteratedDeriv m φ 0‖ ≤ (m.factorial : ℝ) * K' * δ := hca
    _ ≤ M_c * δ := mul_le_mul_of_nonneg_right (by dsimp [M_c]; linarith) hδ.le
    _ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_c.le).trans_eq
        (mul_div_cancel₀ ε hM_c.ne')

private lemma iteratedDeriv_id_mul_zero' {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun h : ℂ ↦ h * φ h) 0 =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k φ 0 := by
  induction k generalizing φ with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_one, one_mul]
    have hderiv : HasDerivAt (fun h : ℂ ↦ h * φ h) (1 * φ 0 + 0 * deriv φ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hφ.differentiableAt.hasDerivAt
    simpa using hderiv.deriv
  | succ k ih =>
    have hev : deriv (fun h : ℂ ↦ h * φ h) =ᶠ[𝓝 (0 : ℂ)] fun h ↦ φ h + h * deriv φ h := by
      filter_upwards [hφ.eventually_analyticAt] with h hh
      exact ((hasDerivAt_id h).mul hh.differentiableAt.hasDerivAt).deriv.trans (by simp)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
    have hcd1 : ContDiffAt ℂ (k + 1) φ 0 := hφ.contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (k + 1) (fun h : ℂ ↦ h * deriv φ h) 0 :=
      (analyticAt_id.mul hφ.deriv).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_add hcd1 hcd2, ih hφ.deriv, ← iteratedDeriv_succ' (n := k)]
    push_cast; ring

private lemma iteratedDeriv_pow_mul_zero' {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    {r m : ℕ} (hrm : r ≤ m) :
    ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun h : ℂ ↦ h ^ r * φ h) 0) =
      ((m - r).factorial : ℂ)⁻¹ * iteratedDeriv (m - r) φ 0 := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hrk : r ≤ k := by omega
    have hrew : (fun h : ℂ ↦ h ^ (r + 1) * φ h) = fun h ↦ h * (h ^ r * φ h) := by
      ext h; rw [pow_succ']; ring
    have hpow_an : AnalyticAt ℂ (fun h : ℂ ↦ h ^ r * φ h) 0 := (analyticAt_id.pow r).mul hφ
    rw [hrew, iteratedDeriv_id_mul_zero' hpow_an k]
    have hk_eq : ((k + 1 : ℕ) : ℂ) * ((k + 1).factorial : ℂ)⁻¹ = (k.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    calc ((k + 1).factorial : ℂ)⁻¹ * (((k + 1 : ℕ) : ℂ) * iteratedDeriv k (fun h ↦ h ^ r * φ h) 0)
        = (((k + 1 : ℕ) : ℂ) * ((k + 1).factorial : ℂ)⁻¹) *
            iteratedDeriv k (fun h ↦ h ^ r * φ h) 0 := by ring
      _ = (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun h ↦ h ^ r * φ h) 0 := by rw [hk_eq]
      _ = ((k - r).factorial : ℂ)⁻¹ * iteratedDeriv (k - r) φ 0 := ih hrk
      _ = ((k + 1 - (r + 1)).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1 - (r + 1)) φ 0 := by
          simp [Nat.succ_sub_succ]

lemma hasUniformGevrey1Param_normalisedReductionLift_borelDisc' {N : ℕ} {U : Set ℂ}
    {θ R B_a : ℝ} (hR : 0 < R)
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (ha_bd : ∀ x ∈ U, ‖normalFormOrderOneCoeff F_ser lam x‖ ≤ B_a)
    {g_an : ℂ → ℂ → Fin N → ℂ} {g_ser : ℕ → ℂ → Fin N → ℂ}
    (hg : HasUniformGevrey1Param U (Asymptotics.borelDisc θ R) g_an g_ser) :
    HasUniformGevrey1Param U (Asymptotics.borelDisc θ R)
      (fun x h ↦ h • (normalFormOrderOneCoeff F_ser lam x + g_an x h))
      (normalisedReductionLift F_ser lam g_ser) := by
  have h1 := ((HasUniformGevrey1Param.of_indep (S := Asymptotics.borelDisc θ R)
    ha_bd).add hg).id_smul_of_norm_le fun _ hh ↦ (Asymptotics.norm_lt_of_mem_borelDisc hR hh).le
  have hser : (fun k x ↦ if k = 0 then (0 : Fin N → ℂ) else
      (if k - 1 = 0 then normalFormOrderOneCoeff F_ser lam x else 0) + g_ser (k - 1) x) =
      normalisedReductionLift F_ser lam g_ser := by
    funext k x; rcases k with _ | _ | m <;> simp
  exact hser ▸ h1

private lemma hasLocallyUniformAsymptoticExpansion_normalisedH {N : ℕ} {X D S S' : Set ℂ}
    {Y Y' : Set (Fin N → ℂ)} (hD : IsOpen D) (hY' : IsOpen Y')
    (hD_sub : D ⊆ X) (hS_sub : S' ⊆ S) (hY_sub : Y' ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F_ser) :
    HasLocallyUniformAsymptoticExpansion D S' Y'
      (normalisedHAn F_an lam) (normalisedHSer F_ser lam) := by
  intro x₀ hx₀ y₀ hy₀
  obtain ⟨Wx, Wy, hWx, hWy, _, _, hx₀W, hy₀W, hbd⟩ := hAsymp x₀ (hD_sub hx₀) y₀ (hY_sub hy₀)
  obtain ⟨r_x, hr_x, hbx⟩ := Metric.isOpen_iff.mp (hWx.inter hD) x₀ ⟨hx₀W, hx₀⟩
  let Vx : Set ℂ := Metric.ball x₀ (r_x / 2)
  have hVx_cb : Metric.closedBall x₀ (r_x / 2) ⊆ Wx ∩ D :=
    (Metric.closedBall_subset_ball (half_lt_self hr_x)).trans hbx
  have hlam_bd (i : Fin N) : ∃ B : ℝ, ∀ x ∈ Metric.closedBall x₀ (r_x / 2), ‖(lam i x)⁻¹‖ ≤ B :=
    (isCompact_closedBall x₀ (r_x / 2)).exists_bound_of_continuousOn
      (((hlam_diff i).inv (hlam_ne i)).continuousOn.mono fun _ hx ↦ hD_sub (hVx_cb hx).2)
  choose B_lam hB_lam using hlam_bd
  let B : ℝ := ∑ i : Fin N, max (B_lam i) 0 + 1
  have hB_pos : 0 < B := by positivity
  have hB_le (i : Fin N) {x : ℂ} (hx : x ∈ Vx) : ‖(lam i x)⁻¹‖ ≤ B :=
    ((hB_lam i x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun j _ ↦ le_max_right (B_lam j) 0) (Finset.mem_univ i)).trans
        (by linarith))
  refine ⟨Vx, Wy ∩ Y', Metric.isOpen_ball, hWy.inter hY',
    fun _ hx ↦ (hVx_cb (Metric.ball_subset_closedBall hx)).2, Set.inter_subset_right,
    Metric.mem_ball_self (half_pos hr_x), ⟨hy₀W, hy₀⟩, fun n ↦ ?_⟩
  obtain ⟨C, hC, δ, hδ, hbdn⟩ := hbd n
  refine ⟨B * C + 1, by positivity, δ, hδ, fun x hx y hy h hh hlt ↦ ?_⟩
  have hFn := hbdn x (hVx_cb (Metric.ball_subset_closedBall hx)).1 y hy.1 h ⟨hS_sub hh.1, hh.2⟩ hlt
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hrew : (normalisedHAn F_an lam (x, h, y) -
        ∑ k ∈ Finset.range n, h ^ k • normalisedHSer F_ser lam k (x, y)) i =
      (lam i x)⁻¹ * (F_an (x, h, y) - ∑ k ∈ Finset.range n, h ^ k • F_ser k (x, y)) i := by
    simp only [normalisedHAn_apply, normalisedHSer_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, norm_mul]
  calc ‖(lam i x)⁻¹‖ * ‖(F_an (x, h, y) - ∑ k ∈ Finset.range n, h ^ k • F_ser k (x, y)) i‖
      ≤ B * (C * ‖h‖ ^ n) :=
        mul_le_mul (hB_le i hx) ((norm_le_pi_norm _ i).trans hFn) (norm_nonneg _) hB_pos.le
    _ ≤ (B * C + 1) * ‖h‖ ^ n := by rw [← mul_assoc]; gcongr; linarith

private lemma iteratedDeriv_H_ext_eq {N : ℕ} {X D : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H : ℝ} (hD : IsOpen D) (hD_sub : D ⊆ X)
    (hr : 0 < r) (hρ : 0 < ρ) (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hAsymp : HasLocallyUniformAsymptoticExpansion X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (D ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ D ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (D ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R))) :
    ∀ k : ℕ, ∀ x ∈ D, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
      normalisedHSer F_ser lam k (x, y) =
        (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ H_ext (x, h, y)) 0 := by
  let S' : Set ℂ := Asymptotics.borelDisc 0 (min r ρ)
  have hrρ : 0 < min r ρ := lt_min hr hρ
  have hS'_sub_r : S' ⊆ Asymptotics.borelDisc 0 r :=
    Asymptotics.borelDisc_mono hrρ (min_le_left _ _)
  have hS'_sub_ρ : S' ⊆ Metric.ball (0 : ℂ) ρ :=
    (Asymptotics.borelDisc_mono hrρ (min_le_right _ _)).trans (Asymptotics.borelDisc_subset_ball hρ)
  have hS'_cl : (0 : ℂ) ∈ closure (S' \ {0}) := by
    have hsdiff : S' \ {0} = S' :=
      Set.sdiff_singleton_eq_self fun h0 ↦ (Asymptotics.mem_borelDisc_iff.mp h0).1 rfl
    rw [hsdiff]; exact Asymptotics.zero_mem_closure_borelDisc hrρ
  have hAsympH := hasLocallyUniformAsymptoticExpansion_normalisedH hD Metric.isOpen_ball
    hD_sub hS'_sub_r hRY hlam_diff hlam_ne hAsymp
  have hAsymp1 : HasLocallyUniformAsymptoticExpansion D S' (Metric.ball (0 : Fin N → ℂ) R)
      H_ext (normalisedHSer F_ser lam) := by
    intro x₀ hx₀ y₀ hy₀
    obtain ⟨Wx, Wy, hWx, hWy, hWx_sub, hWy_sub, hx₀W, hy₀W, hbd⟩ := hAsympH x₀ hx₀ y₀ hy₀
    refine ⟨Wx, Wy, hWx, hWy, hWx_sub, hWy_sub, hx₀W, hy₀W, fun n ↦ ?_⟩
    obtain ⟨C, hC, δ, hδ, hbdn⟩ := hbd n
    refine ⟨C, hC, δ, hδ, fun x hx y hy h hh hlt ↦ ?_⟩
    rw [hH_eq ⟨hWx_sub hx, ⟨hS'_sub_r hh.1, hS'_sub_ρ hh.1⟩, hWy_sub hy⟩]
    exact hbdn x hx y hy h hh hlt
  let G : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ :=
    fun k p ↦ (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ H_ext (p.1, h, p.2)) 0
  have hAsymp2 : HasLocallyUniformAsymptoticExpansion D S' (Metric.ball (0 : Fin N → ℂ) R)
      H_ext G := by
    intro x₀ hx₀ y₀ hy₀
    refine ⟨D, Metric.ball 0 R, hD, Metric.isOpen_ball, Subset.rfl, Subset.rfl, hx₀, hy₀,
      fun n ↦ ⟨2 * M_H / (ρ / 2) ^ n + 1, by positivity, ρ / 4, by positivity,
        fun x hx y hy h _ hlt ↦ ?_⟩⟩
    have hcb : Metric.closedBall (0 : ℂ) (ρ / 2) ⊆ Metric.ball (0 : ℂ) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ)
    have hslice_diff : DifferentiableOn ℂ (fun u ↦ H_ext (x, u, y))
        (Metric.closedBall (0 : ℂ) (ρ / 2)) :=
      hH_diff.comp ((differentiableOn_const x).prodMk
        (differentiableOn_id.prodMk (differentiableOn_const y))) fun u hu ↦ ⟨hx, hcb hu, hy⟩
    have hh_ball : h ∈ Metric.ball (0 : ℂ) (ρ / 2 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have htay := norm_taylor_sub_sum_le_of_closedBall (half_pos hρ) hslice_diff
      (fun w hw ↦ hH_bd (x, w, y) ⟨hx, hcb hw, hy⟩) n hh_ball
    rw [max_eq_left hMH.le] at htay
    have hsum_eq : ∑ k ∈ Finset.range n, h ^ k • G k (x, y) =
        ∑ k ∈ Finset.range n, (h ^ k / (k.factorial : ℂ)) •
          iteratedDeriv k (fun u ↦ H_ext (x, u, y)) 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [G, div_eq_mul_inv, smul_smul]
    rw [hsum_eq]
    calc ‖H_ext (x, h, y) - ∑ k ∈ Finset.range n, (h ^ k / (k.factorial : ℂ)) •
            iteratedDeriv k (fun u ↦ H_ext (x, u, y)) 0‖
        ≤ 2 * M_H * (‖h‖ / (ρ / 2)) ^ n := htay
      _ = (2 * M_H / (ρ / 2) ^ n) * ‖h‖ ^ n := by rw [div_pow]; ring
      _ ≤ (2 * M_H / (ρ / 2) ^ n + 1) * ‖h‖ ^ n := by gcongr; linarith
  exact HasLocallyUniformAsymptoticExpansion.eqOn hS'_cl hAsymp1 hAsymp2

lemma norm_orderOneCoeff_le_of_H_ext {N : ℕ} {X D : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H : ℝ} (hD : IsOpen D) (hD_sub : D ⊆ X)
    (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R) (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hAsymp : HasLocallyUniformAsymptoticExpansion X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (D ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ D ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (D ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R))) :
    ∀ x ∈ D, ‖normalFormOrderOneCoeff F_ser lam x‖ ≤ 2 * M_H / ρ := by
  intro x hx
  have htay1 := iteratedDeriv_H_ext_eq hD hD_sub hr hρ hRY hlam_diff hlam_ne hAsymp
    hMH hH_diff hH_bd hH_eq 1 x hx 0 (Metric.mem_ball_self hR)
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at htay1
  have ha_eq : normalFormOrderOneCoeff F_ser lam x =
      -iteratedDeriv 1 (fun h ↦ H_ext (x, h, 0)) 0 := by
    rw [← htay1]; ext i; simp [normalFormOrderOneCoeff_apply, normalisedHSer_apply]
  have hcb : Metric.closedBall (0 : ℂ) (ρ / 2) ⊆ Metric.ball (0 : ℂ) ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hslice_diff : DifferentiableOn ℂ (fun h ↦ H_ext (x, h, 0))
      (Metric.closedBall (0 : ℂ) (ρ / 2)) :=
    hH_diff.comp ((differentiableOn_const x).prodMk
      (differentiableOn_id.prodMk (differentiableOn_const 0)))
      fun h hh ↦ ⟨hx, hcb hh, Metric.mem_ball_self hR⟩
  have hca := norm_iteratedDeriv_le_of_closedBall (half_pos hρ) hslice_diff
    (fun w hw ↦ hH_bd (x, w, 0) ⟨hx, hcb hw, Metric.mem_ball_self hR⟩) 1
  rw [ha_eq, norm_neg]
  exact hca.trans_eq (by simp; ring)

private lemma K_ext_vanishes_order_two {N : ℕ} {X U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H R₁ : ℝ} (hY : IsOpen Y) (hU : IsOpen U) (hU_sub : U ⊆ X)
    (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R) (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {lam : Fin N → ℂ → ℂ}
    (hF0 : DifferentiableOn ℂ (F_ser 0) (X ×ˢ Y))
    (hNF : IsNormalForm X Y F_ser lam)
    (hAsymp : HasLocallyUniformAsymptoticExpansion X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (U ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R))) :
    let a := normalFormOrderOneCoeff F_ser lam
    let K_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ :=
      fun p ↦ H_ext (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) - p.2.1 • p.2.2
    ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      K_ext (x, 0, y) = 0 ∧ deriv (fun h ↦ K_ext (x, h, y)) 0 = 0 := by
  intro a K_ext x hx y _
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ z ∈ X, lam i z ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have htay := iteratedDeriv_H_ext_eq hU hU_sub hr hρ hRY hlam_diff hlam_ne hAsymp
    hMH hH_diff hH_bd hH_eq
  have hH00 : H_ext (x, 0, 0) = 0 := by
    have ht0 := htay 0 x hx 0 (Metric.mem_ball_self hR)
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul] at ht0
    rw [← ht0]; ext i; simp [normalisedHSer_apply, hNF.2.2.1 x (hU_sub hx)]
  refine ⟨by simp [K_ext, hH00], ?_⟩
  let Φ : ℂ × (Fin N → ℂ) → Fin N → ℂ := fun p ↦ H_ext (x, p.1, p.2)
  have hΦ_at : DifferentiableAt ℂ Φ (0, 0) :=
    (hH_diff.comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun _ hp ↦ ⟨hx, hp⟩).differentiableAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hR⟩)
  have hu : HasDerivAt (fun h : ℂ ↦ (h, h • (a x + y))) (1, a x + y) 0 := by
    have h2 : HasDerivAt (fun h : ℂ ↦ h • (a x + y)) (a x + y) 0 := by
      have h' := (hasDerivAt_id (0 : ℂ)).smul_const (a x + y)
      rwa [one_smul] at h'
    exact (hasDerivAt_id (0 : ℂ)).prodMk h2
  have hcomp : HasDerivAt (Φ ∘ fun h : ℂ ↦ (h, h • (a x + y)))
      (fderiv ℂ Φ (0, 0) (1, a x + y)) 0 := by
    have hfd : HasFDerivAt Φ (fderiv ℂ Φ (0, 0)) (0, (0 : ℂ) • (a x + y)) := by
      rw [zero_smul ℂ]; exact hΦ_at.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hu
  have h10 : fderiv ℂ Φ (0, 0) (1, 0) = -a x := by
    have ht1 := htay 1 x hx 0 (Metric.mem_ball_self hR)
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, iteratedDeriv_one, one_smul] at ht1
    have hder : deriv (Φ ∘ fun h : ℂ ↦ (h, (0 : Fin N → ℂ))) 0 = -a x := by
      change deriv (fun h ↦ H_ext (x, h, 0)) 0 = -a x
      rw [← ht1]; ext i; simp [a, normalFormOrderOneCoeff_apply, normalisedHSer_apply]
    have hc0 : HasDerivAt (fun h : ℂ ↦ (h, (0 : Fin N → ℂ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : Fin N → ℂ))
    exact (hΦ_at.hasFDerivAt.comp_hasDerivAt 0 hc0).deriv.symm.trans hder
  have h01 : fderiv ℂ Φ (0, 0) (0, a x + y) = a x + y := by
    have hd2 : HasFDerivAt (fun z : Fin N → ℂ ↦ Φ (0, z))
        ((fderiv ℂ Φ (0, 0)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ))) 0 :=
      hΦ_at.hasFDerivAt.comp 0
        ((hasFDerivAt_const (0 : ℂ) (0 : Fin N → ℂ)).prodMk (hasFDerivAt_id (0 : Fin N → ℂ)))
    let L_lam : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun i ↦
      (lam i x)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i
    have hev : (fun z : Fin N → ℂ ↦ Φ (0, z)) =ᶠ[𝓝 0] fun z ↦ L_lam (F_ser 0 (x, z)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin N → ℂ) hR] with z hz
      have ht0 := htay 0 x hx z hz
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul] at ht0
      change H_ext (x, 0, z) = L_lam (F_ser 0 (x, z))
      rw [← ht0]; ext i; simp [L_lam, normalisedHSer_apply]
    have hF0_at : DifferentiableAt ℂ (fun z : Fin N → ℂ ↦ F_ser 0 (x, z)) 0 :=
      (hF0.comp ((differentiableOn_const x).prodMk differentiableOn_id)
        fun _ hz ↦ ⟨hU_sub hx, hz⟩).differentiableAt (hY.mem_nhds hNF.1)
    have hd_L : HasFDerivAt (fun z : Fin N → ℂ ↦ L_lam (F_ser 0 (x, z)))
        (L_lam.comp (fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0)) 0 :=
      L_lam.hasFDerivAt.comp 0 hF0_at.hasFDerivAt
    have hfd_eq := (hd2.congr_of_eventuallyEq hev.symm).fderiv.symm.trans hd_L.fderiv
    have hval := congrArg (fun T : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) ↦ T (a x + y)) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hval
    rw [hval]; ext i
    simp only [L_lam, ContinuousLinearMap.coe_pi', smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hNF.2.2.2 x (hU_sub hx) (a x + y) i,
      inv_mul_cancel_left₀ (hlam_ne i x (hU_sub hx))]
  have hy_deriv : HasDerivAt (fun h : ℂ ↦ h • y) y 0 := by
    have h' := (hasDerivAt_id (0 : ℂ)).smul_const y
    rwa [one_smul] at h'
  have hcomp' : HasDerivAt (fun h ↦ H_ext (x, h, h • (a x + y))) y 0 := by
    change HasDerivAt (Φ ∘ fun h ↦ (h, h • (a x + y))) y 0
    convert hcomp using 1
    rw [show ((1 : ℂ), a x + y) = (1, 0) + (0, a x + y) by ext <;> simp, map_add, h10, h01]; abel
  exact (hcomp'.sub hy_deriv).deriv.trans (sub_self y)

private lemma iteratedDeriv_G_ext_eq {N : ℕ} {X U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H ρ₁ R₁ ρ₃ : ℝ} (hU : IsOpen U) (hU_sub : U ⊆ X)
    (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R) (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {lam : Fin N → ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y))
    (hNF : IsNormalForm X Y F_ser lam)
    (hAsymp : HasLocallyUniformAsymptoticExpansion X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (U ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R)))
    (hmap : ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : ℂ) ρ₁, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      h • (normalFormOrderOneCoeff F_ser lam x + y) ∈ Metric.ball (0 : Fin N → ℂ) R)
    {G_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hG_ext_diff : DifferentiableOn ℂ G_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ₃ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)))
    (hG_ext_eq : ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      ∀ h ∈ Metric.ball (0 : ℂ) ρ₃ \ {0},
        G_ext (x, h, y) =
          (h ^ 2)⁻¹ • (H_ext (x, h, h • (normalFormOrderOneCoeff F_ser lam x + y)) - h • y) -
            fun i ↦ (lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x) :
    ∀ k : ℕ, ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      normalisedReductionGSer F_ser lam k (x, y) =
        (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ G_ext (x, h, y)) 0 := by
  let a := normalFormOrderOneCoeff F_ser lam
  let H_ser := normalisedHSer F_ser lam
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ z ∈ X, lam i z ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have hHser_diff := differentiableOn_normalisedHSer hlam_diff hlam_ne hF
  have htay := iteratedDeriv_H_ext_eq hU hU_sub hr hρ hRY hlam_diff hlam_ne hAsymp
    hMH hH_diff hH_bd hH_eq
  intro k x hx y hy
  have hH00 : H_ext (x, 0, 0) = 0 := by
    have ht0 := htay 0 x hx 0 (Metric.mem_ball_self hR)
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_smul] at ht0
    rw [← ht0]; ext i; simp [normalisedHSer_apply, hNF.2.2.1 x (hU_sub hx)]
  have hG_an_h : AnalyticOnNhd ℂ (fun h ↦ G_ext (x, h, y)) (Metric.ball (0 : ℂ) ρ₃) :=
    (hG_ext_diff.comp ((differentiableOn_const x).prodMk
      (differentiableOn_id.prodMk (differentiableOn_const y)))
      fun _ hh ↦ ⟨hx, hh, hy⟩).analyticOnNhd Metric.isOpen_ball
  ext i
  rw [normalisedReductionGSer_apply, Pi.smul_apply, smul_eq_mul]
  let φ : ℂ → ℂ := fun h ↦ G_ext (x, h, y) i
  have hφ_an : AnalyticAt ℂ φ 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).analyticAt _).comp
      (hG_an_h 0 (Metric.mem_ball_self hρ₃))
  have hproj_k : iteratedDeriv k (fun h ↦ G_ext (x, h, y)) 0 i = iteratedDeriv k φ 0 := by
    change (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i)
      (iteratedDeriv k (fun h ↦ G_ext (x, h, y)) 0) = _
    rw [← continuousLinearMap_iteratedDeriv_comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i)
      ((hG_an_h 0 (Metric.mem_ball_self hρ₃)).contDiffAt.of_le le_top)]
    rfl
  rw [hproj_k]
  let Va_xi : ℂ := (lam i x)⁻¹ * deriv (fun u ↦ a u i) x
  let f₁ : ℂ → ℂ := fun h ↦ H_ext (x, h, h • (a x + y)) i
  let f₂ : ℂ → ℂ := fun h ↦ ∑ r ∈ Finset.range (k + 3), h ^ r * H_ser r (x, h • (a x + y)) i
  let δ₀ : ℝ := min (min ρ₃ (ρ / 4)) (ρ₁ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hρ₃ (by positivity)) (half_pos hρ₁)
  have hδ₀_ρ : δ₀ ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_ρ₁ : δ₀ ≤ ρ₁ := (min_le_right _ _).trans (half_le_self hρ₁.le)
  have hev_mul : (fun h : ℂ ↦ h ^ 2 * φ h) =ᶠ[𝓝 0]
      fun h : ℂ ↦ f₁ h - h * y i - h ^ 2 * Va_xi :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ₃) fun h hh ↦ by
      by_cases hh0 : h = 0
      · subst hh0; simp [f₁, hH00]
      · have h1 := congrFun (hG_ext_eq x hx y hy h ⟨hh, hh0⟩) i
        simp only [φ, f₁, Va_xi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [h1]; field_simp [hh0]; ring
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) δ₀) :=
    ((differentiableOn_pi.mp hH_diff) i).comp
      ((differentiableOn_const x).prodMk (differentiableOn_id.prodMk
        (differentiable_id.smul_const (a x + y)).differentiableOn))
      fun h hh ↦ ⟨hx, Metric.ball_subset_ball (hδ₀_ρ.trans (by linarith)) hh,
        hmap x hx h (Metric.ball_subset_ball hδ₀_ρ₁ hh) y hy⟩
  have hf₁_an : AnalyticAt ℂ f₁ 0 :=
    (hf₁_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hδ₀)
  have hH_slice_diff (r : ℕ) : DifferentiableOn ℂ (fun h : ℂ ↦ H_ser r (x, h • (a x + y)) i)
      (Metric.ball (0 : ℂ) δ₀) :=
    ((differentiableOn_pi.mp (hHser_diff r)) i).comp
      ((differentiableOn_const x).prodMk (differentiable_id.smul_const (a x + y)).differentiableOn)
      fun h hh ↦ ⟨hU_sub hx, hRY (hmap x hx h (Metric.ball_subset_ball hδ₀_ρ₁ hh) y hy)⟩
  have hH_slice_an (r : ℕ) : AnalyticAt ℂ (fun h : ℂ ↦ H_ser r (x, h • (a x + y)) i) 0 :=
    ((hH_slice_diff r).analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hδ₀)
  have hf₂_diff : DifferentiableOn ℂ f₂ (Metric.ball (0 : ℂ) δ₀) :=
    DifferentiableOn.fun_sum fun r _ ↦ (differentiable_pow r).differentiableOn.mul (hH_slice_diff r)
  have hφ_step : (k.factorial : ℂ)⁻¹ * iteratedDeriv k φ 0 =
      ((k + 2).factorial : ℂ)⁻¹ * iteratedDeriv (k + 2) f₁ 0 -
        if k = 0 then Va_xi else 0 := by
    have hpow2 := iteratedDeriv_pow_mul_zero' hφ_an (r := 2) (m := k + 2) (by omega)
    simp only [Nat.add_sub_cancel] at hpow2
    rw [← hpow2, hev_mul.iteratedDeriv_eq]
    have hcd1 : ContDiffAt ℂ (k + 2) f₁ 0 := hf₁_an.contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (k + 2) (fun h : ℂ ↦ h * y i) 0 :=
      (analyticAt_id.mul analyticAt_const).contDiffAt.of_le le_top
    have hcd3 : ContDiffAt ℂ (k + 2) (fun h : ℂ ↦ h ^ 2 * Va_xi) 0 :=
      ((analyticAt_id.pow 2).mul analyticAt_const).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sub (hcd1.sub hcd2) hcd3, iteratedDeriv_fun_sub hcd1 hcd2]
    have hy_zero : iteratedDeriv (k + 2) (fun h : ℂ ↦ h * y i) 0 = 0 := by
      rw [show (fun h : ℂ ↦ h * y i) = fun h ↦ h ^ 1 * y i by ext h; simp,
        iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.cast_zero, zero_mul]
    have hva_term :
        ((k + 2).factorial : ℂ)⁻¹ * iteratedDeriv (k + 2) (fun h : ℂ ↦ h ^ 2 * Va_xi) 0 =
          if k = 0 then Va_xi else 0 := by
      have hp := iteratedDeriv_pow_mul_zero' (analyticAt_const (𝕜 := ℂ) (v := Va_xi) (x := 0))
        (r := 2) (m := k + 2) (by omega)
      simp only [Nat.add_sub_cancel, iteratedDeriv_const] at hp
      rw [hp]; by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hy_zero, sub_zero, mul_sub, hva_term]
  have hf₂_an : AnalyticAt ℂ f₂ 0 :=
    (hf₂_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hδ₀)
  have hf₁_eq_f₂ : iteratedDeriv (k + 2) f₁ 0 = iteratedDeriv (k + 2) f₂ 0 := by
    refine sub_eq_zero.mp ((iteratedDeriv_fun_sub (hf₁_an.contDiffAt.of_le le_top)
      (hf₂_an.contDiffAt.of_le le_top)).symm.trans ?_)
    refine iteratedDeriv_eq_zero_of_bound_pow' hδ₀ (hf₁_diff.sub hf₂_diff)
      (K := 2 * M_H / (ρ / 2) ^ (k + 3)) fun h hh ↦ ?_
    have hcb : Metric.closedBall (0 : ℂ) (ρ / 2) ⊆ Metric.ball (0 : ℂ) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ)
    have hz_mem : h • (a x + y) ∈ Metric.ball (0 : Fin N → ℂ) R :=
      hmap x hx h (Metric.ball_subset_ball hδ₀_ρ₁ hh) y hy
    have hslice_diff : DifferentiableOn ℂ (fun u ↦ H_ext (x, u, h • (a x + y)))
        (Metric.closedBall (0 : ℂ) (ρ / 2)) :=
      hH_diff.comp ((differentiableOn_const x).prodMk
        (differentiableOn_id.prodMk (differentiableOn_const _))) fun u hu ↦ ⟨hx, hcb hu, hz_mem⟩
    have hh_ball : h ∈ Metric.ball (0 : ℂ) (ρ / 2 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_ball_zero_iff.mp hh).trans_le (hδ₀_ρ.trans (by linarith))
    have htay_h := norm_taylor_sub_sum_le_of_closedBall (half_pos hρ) hslice_diff
      (fun w hw ↦ hH_bd _ ⟨hx, hcb hw, hz_mem⟩) (k + 3) hh_ball
    rw [max_eq_left hMH.le] at htay_h
    have hsum_eq : ∑ r ∈ Finset.range (k + 3), (h ^ r / (r.factorial : ℂ)) •
          iteratedDeriv r (fun u ↦ H_ext (x, u, h • (a x + y))) 0 =
        ∑ r ∈ Finset.range (k + 3), h ^ r • H_ser r (x, h • (a x + y)) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [div_eq_mul_inv, ← smul_smul, ← htay r x hx _ hz_mem]
    rw [hsum_eq] at htay_h
    have hcoord : f₁ h - f₂ h = (H_ext (x, h, h • (a x + y)) -
        ∑ r ∈ Finset.range (k + 3), h ^ r • H_ser r (x, h • (a x + y))) i := by
      simp only [f₁, f₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.sub_apply, hcoord]
    refine (norm_le_pi_norm _ i).trans (htay_h.trans_eq ?_)
    rw [div_pow]; ring
  have hf₂_val : ((k + 2).factorial : ℂ)⁻¹ * iteratedDeriv (k + 2) f₂ 0 =
      ∑ r ∈ Finset.range (k + 3), ((k + 2 - r).factorial : ℂ)⁻¹ *
        iteratedDeriv (k + 2 - r) (fun h : ℂ ↦ H_ser r (x, h • (a x + y)) i) 0 := by
    have hcd_sum : iteratedDeriv (k + 2) f₂ 0 = ∑ r ∈ Finset.range (k + 3),
        iteratedDeriv (k + 2) (fun h : ℂ ↦ h ^ r * H_ser r (x, h • (a x + y)) i) 0 :=
      iteratedDeriv_fun_sum fun r _ ↦
        (((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow r).mul
          (hH_slice_an r)).contDiffAt.of_le le_top
    rw [hcd_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact iteratedDeriv_pow_mul_zero' (hH_slice_an r) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [hφ_step, hf₁_eq_f₂, hf₂_val]

/-- Constructs the reduced normalised system data and uniform Gevrey-1 estimate for
`normalisedReductionGAn F_an F_ser lam` under the analytic coefficient criterion hypotheses. -/
lemma exists_normalisedReduction_gevrey {N : ℕ} {X U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {r ρ R M_H : ℝ} (hX : IsOpen X) (hY : IsOpen Y) (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R)
    (hRY : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ} {lam : Fin N → ℂ → ℂ}
    (hsys : IsSingularlyPerturbedSystem X (Asymptotics.borelDisc 0 r) Y F_an F_ser)
    (hNF : IsNormalForm X Y F_ser lam)
    (hU : IsCommonForwardInvariantDomain X lam U)
    (hVa_bd : ∃ B_va > (0 : ℝ), ∀ x ∈ U, ∀ i : Fin N,
      ‖(lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x‖ ≤ B_va)
    {H_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hMH : 0 < M_H)
    (hH_diff : DifferentiableOn ℂ H_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hH_bd : ∀ p ∈ U ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin N → ℂ) R),
      ‖H_ext p‖ ≤ M_H)
    (hH_eq : Set.EqOn H_ext (normalisedHAn F_an lam)
      (U ×ˢ ((Asymptotics.borelDisc 0 r ∩ Metric.ball (0 : ℂ) ρ) ×ˢ
        Metric.ball (0 : Fin N → ℂ) R))) :
    ∃ R₁ > (0 : ℝ), ∃ r₁ > (0 : ℝ), r₁ ≤ r ∧ ∃ ρ₁ > (0 : ℝ),
      (∀ x ∈ U, ‖normalFormOrderOneCoeff F_ser lam x‖ ≤ 2 * M_H / ρ) ∧
      (∀ x ∈ U, ∀ h ∈ Metric.ball (0 : ℂ) ρ₁, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
        h • (normalFormOrderOneCoeff F_ser lam x + y) ∈ Metric.ball (0 : Fin N → ℂ) R) ∧
      (Asymptotics.borelDisc 0 r₁ ⊆ Metric.ball (0 : ℂ) ρ₁) ∧
      DifferentiableOn ℂ (normalisedReductionGAn F_an F_ser lam)
        (U ×ˢ (Asymptotics.borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)) ∧
      (∀ k, DifferentiableOn ℂ (normalisedReductionGSer F_ser lam k)
        (U ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)) ∧
      HasLocallyUniformAsymptoticExpansion U (Asymptotics.borelDisc 0 r₁)
        (Metric.ball (0 : Fin N → ℂ) R₁)
        (normalisedReductionGAn F_an F_ser lam) (normalisedReductionGSer F_ser lam) ∧
      (∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U,
        ∀ ℏ ∈ Asymptotics.borelDisc 0 r₁, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
          ‖normalisedReductionGAn F_an F_ser lam (x, ℏ, y) -
            ∑ k ∈ Finset.range m, ℏ ^ k • normalisedReductionGSer F_ser lam k (x, y)‖ ≤
              C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m) := by
  have hF_diff : ∀ k, DifferentiableOn ℂ (F_ser k) (X ×ˢ Y) := hsys.2.2.2.2.2.1
  have hAsymp := hsys.2.2.2.2.2.2
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X := fun i ↦ (hNF.2.1 i).1
  have hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0 := fun i ↦ (hNF.2.1 i).2
  have hU_open : IsOpen U := hU.1
  have hU_sub : U ⊆ X := hU.2.1
  let a := normalFormOrderOneCoeff F_ser lam
  have ha_diff : DifferentiableOn ℂ a U :=
    (differentiableOn_normalFormOrderOneCoeff hNF.1 hlam_diff hlam_ne (hF_diff 1)).mono hU_sub
  let B_a : ℝ := 2 * M_H / ρ
  have hBa_pos : 0 < B_a := by positivity
  have ha_bd : ∀ x ∈ U, ‖a x‖ ≤ B_a :=
    norm_orderOneCoeff_le_of_H_ext hU_open hU_sub hr hρ hR hRY hlam_diff hlam_ne hAsymp
      hMH hH_diff hH_bd hH_eq
  let R₁ : ℝ := R / 2
  have hR₁ : 0 < R₁ := half_pos hR
  let ρ₁ : ℝ := min (ρ / 2) (R / (2 * (B_a + R₁)))
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hρ) (by positivity)
  have hρ₁_lt_ρ : ρ₁ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hmap : ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : ℂ) ρ₁, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      h • (a x + y) ∈ Metric.ball (0 : Fin N → ℂ) R := fun x hx h hh y hy ↦ by
    have hh_lt : ‖h‖ < ρ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hy_lt : ‖y‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [Metric.mem_ball, dist_zero_right, norm_smul]
    calc ‖h‖ * ‖a x + y‖ ≤ ρ₁ * (‖a x‖ + ‖y‖) :=
          mul_le_mul hh_lt.le (norm_add_le _ _) (norm_nonneg _) hρ₁.le
      _ ≤ ρ₁ * (B_a + R₁) := mul_le_mul_of_nonneg_left (add_le_add (ha_bd x hx) hy_lt.le) hρ₁.le
      _ ≤ (R / (2 * (B_a + R₁))) * (B_a + R₁) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = R / 2 := by field_simp [(by positivity : B_a + R₁ ≠ 0)]
      _ < R := half_lt_self hR
  let K_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ :=
    fun p ↦ H_ext (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) - p.2.1 • p.2.2
  have hK_diff : DifferentiableOn ℂ K_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)) := by
    let dom := U ×ˢ (Metric.ball (0 : ℂ) ρ₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)
    have hh : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.1) dom :=
      (differentiable_fst.comp differentiable_snd).differentiableOn
    have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2) dom :=
      (differentiable_snd.comp differentiable_snd).differentiableOn
    have ha_p : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ a p.1) dom :=
      ha_diff.comp differentiableOn_fst fun _ hp ↦ hp.1
    exact (hH_diff.comp (differentiableOn_fst.prodMk (hh.prodMk (hh.smul (ha_p.add hy))))
      fun p hp ↦ ⟨hp.1, Metric.ball_subset_ball hρ₁_lt_ρ.le hp.2.1,
        hmap p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2⟩).sub (hh.smul hy)
  let M_K : ℝ := M_H + ρ₁ * R₁
  have hMK : 0 < M_K := by positivity
  have hK_bd : ∀ p ∈ U ×ˢ (Metric.ball (0 : ℂ) ρ₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁),
      ‖K_ext p‖ ≤ M_K := fun p hp ↦ by
    have h1 : ‖H_ext (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2))‖ ≤ M_H :=
      hH_bd _ ⟨hp.1, Metric.ball_subset_ball hρ₁_lt_ρ.le hp.2.1,
        hmap p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2⟩
    have hh_lt : ‖p.2.1‖ < ρ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hp.2.1
    have hy_lt : ‖p.2.2‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hp.2.2
    have h2 : ‖p.2.1 • p.2.2‖ ≤ ρ₁ * R₁ := by
      rw [norm_smul]; exact mul_le_mul hh_lt.le hy_lt.le (norm_nonneg _) hρ₁.le
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hK_van := K_ext_vanishes_order_two (R₁ := R₁) hY hU_open hU_sub hr hρ hR hRY
    (hF_diff 0) hNF hAsymp hMH hH_diff hH_bd hH_eq
  let ρ₃ : ℝ := ρ₁ / 4
  have hρ₃ : 0 < ρ₃ := by positivity
  have hρ₃_le : ρ₃ ≤ ρ₁ := by dsimp [ρ₃]; linarith
  have hK_quad : ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁, ∀ h ∈ Metric.ball (0 : ℂ) ρ₃,
      ‖K_ext (x, h, y)‖ ≤ (8 * M_K / ρ₁ ^ 2) * ‖h‖ ^ 2 := fun x hx y hy h hh ↦ by
    have hcb : Metric.closedBall (0 : ℂ) (ρ₁ / 2) ⊆ Metric.ball (0 : ℂ) ρ₁ :=
      Metric.closedBall_subset_ball (half_lt_self hρ₁)
    have hslice_diff : DifferentiableOn ℂ (fun u ↦ K_ext (x, u, y))
        (Metric.closedBall (0 : ℂ) (ρ₁ / 2)) :=
      hK_diff.comp ((differentiableOn_const x).prodMk
        (differentiableOn_id.prodMk (differentiableOn_const y))) fun u hu ↦ ⟨hx, hcb hu, hy⟩
    have hh_ball : h ∈ Metric.ball (0 : ℂ) (ρ₁ / 2 / 2) := by
      rw [Metric.mem_ball, dist_zero_right] at hh ⊢; dsimp [ρ₃] at hh; linarith
    have htay := norm_taylor_sub_sum_le_of_closedBall (half_pos hρ₁) hslice_diff
      (fun w hw ↦ hK_bd _ ⟨hx, hcb hw, hy⟩) 2 hh_ball
    have hk0 : K_ext (x, 0, y) = 0 := (hK_van x hx y hy).1
    have hk1 : deriv (fun u ↦ K_ext (x, u, y)) 0 = 0 := (hK_van x hx y hy).2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at htay
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, one_smul,
      pow_one, Nat.factorial_one, iteratedDeriv_one, max_eq_left hMK.le] at htay
    rw [hk0, hk1, smul_zero, add_zero, sub_zero] at htay
    exact htay.trans_eq (by rw [div_pow]; ring)
  obtain ⟨B_va, hBva_pos, hVa⟩ := hVa_bd
  let Va : ℂ → Fin N → ℂ := fun x i ↦ (lam i x)⁻¹ * deriv (fun u ↦ a u i) x
  have hVa_diff : DifferentiableOn ℂ Va U := differentiableOn_pi.mpr fun i ↦
    (((hlam_diff i).mono hU_sub).inv fun x hx ↦ hlam_ne i x (hU_sub hx)).mul
      (((differentiableOn_pi.mp ha_diff) i).deriv hU_open)
  have hVa_norm : ∀ x ∈ U, ‖Va x‖ ≤ B_va := fun x hx ↦
    (pi_norm_le_iff_of_nonneg hBva_pos.le).mpr fun i ↦ hVa x hx i
  let φ : (ℂ × (Fin N → ℂ)) × ℂ → Fin N → ℂ :=
    fun q ↦ (q.2 ^ 2)⁻¹ • K_ext (q.1.1, q.2, q.1.2) - Va q.1.1
  have hφ_diff : DifferentiableOn ℂ φ
      ((U ×ˢ Metric.ball (0 : Fin N → ℂ) R₁) ×ˢ (Metric.ball (0 : ℂ) ρ₃ \ {0})) := by
    let dom := (U ×ˢ Metric.ball (0 : Fin N → ℂ) R₁) ×ˢ (Metric.ball (0 : ℂ) ρ₃ \ {0})
    have hx_d : DifferentiableOn ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ q.1.1) dom :=
      (differentiable_fst.comp differentiable_fst).differentiableOn
    have hy_d : DifferentiableOn ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ q.1.2) dom :=
      (differentiable_snd.comp differentiable_fst).differentiableOn
    have hh_d : DifferentiableOn ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ q.2) dom :=
      differentiableOn_snd
    have hK_comp : DifferentiableOn ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ K_ext (q.1.1, q.2, q.1.2))
        dom :=
      hK_diff.comp (hx_d.prodMk (hh_d.prodMk hy_d)) fun q hq ↦
        ⟨hq.1.1, Metric.ball_subset_ball hρ₃_le hq.2.1, hq.1.2⟩
    have hinv : DifferentiableOn ℂ (fun q : (ℂ × (Fin N → ℂ)) × ℂ ↦ (q.2 ^ 2)⁻¹) dom :=
      (hh_d.pow 2).inv fun _ hq ↦ pow_ne_zero 2 hq.2.2
    exact (hinv.smul hK_comp).sub (hVa_diff.comp hx_d fun _ hq ↦ hq.1.1)
  have hφ_an : AnalyticOnNhd ℂ φ
      ((U ×ˢ Metric.ball (0 : Fin N → ℂ) R₁) ×ˢ (Metric.ball (0 : ℂ) ρ₃ \ {0})) := fun _ hq ↦
    hφ_diff.analyticAt_of_finiteDimensional
      (((hU_open.prod Metric.isOpen_ball).prod
        (Metric.isOpen_ball.sdiff isClosed_singleton)).mem_nhds hq)
  let M_G : ℝ := 8 * M_K / ρ₁ ^ 2 + B_va + 1
  have hMG_pos : 0 < M_G := by positivity
  have hφ_bd : ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      ∀ h ∈ Metric.ball (0 : ℂ) ρ₃ \ {0}, ‖φ ((x, y), h)‖ ≤ 8 * M_K / ρ₁ ^ 2 + B_va :=
    fun x hx y hy h hh ↦ by
      have h1 : ‖(h ^ 2)⁻¹ • K_ext (x, h, y)‖ ≤ 8 * M_K / ρ₁ ^ 2 := by
        rw [norm_smul, norm_inv, norm_pow]
        have hpos : 0 < ‖h‖ ^ 2 := pow_pos (norm_pos_iff.mpr hh.2) 2
        calc (‖h‖ ^ 2)⁻¹ * ‖K_ext (x, h, y)‖
            ≤ (‖h‖ ^ 2)⁻¹ * ((8 * M_K / ρ₁ ^ 2) * ‖h‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hK_quad x hx y hy h hh.1) (by positivity)
          _ = 8 * M_K / ρ₁ ^ 2 := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
      exact (norm_sub_le _ _).trans (add_le_add h1 (hVa_norm x hx))
  have hbd_rem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ₃ →
      ∀ w ∈ U ×ˢ Metric.ball (0 : Fin N → ℂ) R₁, ∃ t ∈ 𝓝 (0 : ℂ),
        BddAbove ((norm ∘ fun z ↦ φ (w, z)) '' (t \ {0})) := fun _ ⟨x, y⟩ ⟨hx, hy⟩ ↦
    ⟨Metric.ball 0 ρ₃, Metric.ball_mem_nhds 0 hρ₃, 8 * M_K / ρ₁ ^ 2 + B_va, by
      rintro _ ⟨h, hh, rfl⟩; exact hφ_bd x hx y hy h hh⟩
  obtain ⟨g_ext, hg_ext_an, hg_ext_eq⟩ := TauCeti.exists_analyticOnNhd_prod_eqOn
    (hU_open.prod Metric.isOpen_ball) Metric.isOpen_ball hφ_an hbd_rem
  let G_ext : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ := fun p ↦ g_ext ((p.1, p.2.2), p.2.1)
  have hG_ext_diff : DifferentiableOn ℂ G_ext
      (U ×ˢ (Metric.ball (0 : ℂ) ρ₃ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)) :=
    hg_ext_an.differentiableOn.comp
      ((differentiable_fst.prodMk (differentiable_snd.comp differentiable_snd)).prodMk
        (differentiable_fst.comp differentiable_snd)).differentiableOn
      fun _ hp ↦ ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
  have hG_ext_bd : ∀ x ∈ U, ∀ h ∈ Metric.ball (0 : ℂ) ρ₃, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
      ‖G_ext (x, h, y)‖ ≤ M_G := fun x hx h hh y hy ↦ by
    by_cases hh0 : h = 0
    · subst hh0
      have hcont : ContinuousWithinAt (fun u : ℂ ↦ ‖G_ext (x, u, y)‖)
          (Metric.ball (0 : ℂ) ρ₃ \ {0}) 0 :=
        ((hG_ext_diff.comp ((differentiableOn_const x).prodMk
          (differentiableOn_id.prodMk (differentiableOn_const y)))
          fun _ hu ↦ ⟨hx, hu, hy⟩).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₃))).norm.continuousWithinAt
      have hmem_cl : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) ρ₃ \ {0}) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        let t : ℝ := min (ε / 2) (ρ₃ / 2)
        have ht : 0 < t := lt_min (half_pos hε) (half_pos hρ₃)
        refine ⟨(t : ℂ), ⟨?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact (min_le_right _ _).trans_lt (half_lt_self hρ₃)
        · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have : NeBot (𝓝[Metric.ball (0 : ℂ) ρ₃ \ {0}] (0 : ℂ)) :=
        mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
      refine le_of_tendsto hcont (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_)
      rw [show G_ext (x, u, y) = φ ((x, y), u) from hg_ext_eq ⟨⟨hx, hy⟩, hu⟩]
      exact (hφ_bd x hx y hy u hu).trans (by dsimp [M_G]; linarith)
    · rw [show G_ext (x, h, y) = φ ((x, y), h) from hg_ext_eq ⟨⟨hx, hy⟩, ⟨hh, hh0⟩⟩]
      exact (hφ_bd x hx y hy h ⟨hh, hh0⟩).trans (by dsimp [M_G]; linarith)
  let r₁ : ℝ := min r (ρ₃ / 4)
  have hr₁ : 0 < r₁ := lt_min hr (by positivity)
  have hr₁_le_r : r₁ ≤ r := min_le_left _ _
  have hr₁_sub : Asymptotics.borelDisc 0 r₁ ⊆ Asymptotics.borelDisc 0 r :=
    Asymptotics.borelDisc_mono hr₁ hr₁_le_r
  have hr₁_ball : Asymptotics.borelDisc 0 r₁ ⊆ Metric.ball (0 : ℂ) ρ₃ \ {0} := fun h hh ↦
    ⟨(Asymptotics.borelDisc_subset_ball hr₁ hh).trans_le
      ((min_le_right r (ρ₃ / 4)).trans (show ρ₃ / 4 ≤ ρ₃ by linarith)),
      (Asymptotics.mem_borelDisc_iff.mp hh).1⟩
  let G_an := normalisedReductionGAn F_an F_ser lam
  let G_ser := normalisedReductionGSer F_ser lam
  have hG_ext_eq_an : Set.EqOn G_ext G_an
      (U ×ˢ (Asymptotics.borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)) := fun p hp ↦ by
    have h1 : G_ext p = φ ((p.1, p.2.2), p.2.1) := hg_ext_eq ⟨⟨hp.1, hp.2.2⟩, hr₁_ball hp.2.1⟩
    have h2 : H_ext (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) =
        normalisedHAn F_an lam (p.1, p.2.1, p.2.1 • (a p.1 + p.2.2)) :=
      hH_eq ⟨hp.1, ⟨hr₁_sub hp.2.1, Metric.ball_subset_ball (hρ₃_le.trans hρ₁_lt_ρ.le)
        (hr₁_ball hp.2.1).1⟩, hmap p.1 hp.1 p.2.1
        (Metric.ball_subset_ball hρ₃_le (hr₁_ball hp.2.1).1) p.2.2 hp.2.2⟩
    rw [h1]; ext i
    simp only [φ, K_ext, Va, G_an, normalisedReductionGAn_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, h2, a]
  have hGan_diff : DifferentiableOn ℂ G_an
      (U ×ˢ (Asymptotics.borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R₁)) :=
    (hG_ext_diff.mono (Set.prod_mono Subset.rfl
      (Set.prod_mono (hr₁_ball.trans Set.sdiff_subset) Subset.rfl))).congr
      fun _ hp ↦ (hG_ext_eq_an hp).symm
  have hGser_diff : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R₁) :=
    fun k ↦ (differentiableOn_normalisedReductionGSer hX hY hNF.1 hlam_diff hlam_ne hF_diff k).mono
      (Set.prod_mono hU_sub (Set.subset_univ _))
  have hG_taylor := iteratedDeriv_G_ext_eq (R₁ := R₁) hU_open hU_sub hr hρ hR hRY hρ₁ hρ₃
    hF_diff hNF hAsymp hMH hH_diff hH_bd hH_eq hmap hG_ext_diff fun x hx y hy h hh ↦
      hg_ext_eq ⟨⟨hx, hy⟩, hh⟩
  have hG_gev : ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U,
      ∀ ℏ ∈ Asymptotics.borelDisc 0 r₁, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R₁,
        ‖G_an (x, ℏ, y) - ∑ k ∈ Finset.range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by
    refine ⟨2 * M_G, by positivity, 2 / ρ₃, by positivity, fun m x hx ℏ hℏ y hy ↦ ?_⟩
    have hcb : Metric.closedBall (0 : ℂ) (ρ₃ / 2) ⊆ Metric.ball (0 : ℂ) ρ₃ :=
      Metric.closedBall_subset_ball (half_lt_self hρ₃)
    have hslice_diff : DifferentiableOn ℂ (fun u ↦ G_ext (x, u, y))
        (Metric.closedBall (0 : ℂ) (ρ₃ / 2)) :=
      hG_ext_diff.comp ((differentiableOn_const x).prodMk
        (differentiableOn_id.prodMk (differentiableOn_const y))) fun u hu ↦ ⟨hx, hcb hu, hy⟩
    have hℏ_ball : ℏ ∈ Metric.ball (0 : ℂ) (ρ₃ / 2 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (Asymptotics.norm_lt_of_mem_borelDisc hr₁ hℏ).trans_le
        ((min_le_right _ _).trans_eq (by ring))
    have htay := norm_taylor_sub_sum_le_of_closedBall (half_pos hρ₃) hslice_diff
      (fun w hw ↦ hG_ext_bd x hx w (hcb hw) y hy) m hℏ_ball
    rw [max_eq_left hMG_pos.le] at htay
    have hsum_eq : ∑ k ∈ Finset.range m, ℏ ^ k • G_ser k (x, y) =
        ∑ k ∈ Finset.range m, (ℏ ^ k / (k.factorial : ℂ)) •
          iteratedDeriv k (fun u ↦ G_ext (x, u, y)) 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [G_ser]
        rw [hG_taylor k x hx y hy, div_eq_mul_inv, smul_smul, mul_comm]
    rw [← hG_ext_eq_an ⟨hx, hℏ, hy⟩, hsum_eq]
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.factorial_pos
    calc ‖G_ext (x, ℏ, y) - ∑ k ∈ Finset.range m, (ℏ ^ k / (k.factorial : ℂ)) •
            iteratedDeriv k (fun u ↦ G_ext (x, u, y)) 0‖
        ≤ 2 * M_G * (‖ℏ‖ / (ρ₃ / 2)) ^ m := htay
      _ = (2 * M_G) * (2 / ρ₃) ^ m * 1 * ‖ℏ‖ ^ m := by
          rw [div_pow, show ρ₃ / 2 = (2 / ρ₃)⁻¹ by field_simp [hρ₃.ne'], inv_pow, div_inv_eq_mul]
          ring
      _ ≤ (2 * M_G) * (2 / ρ₃) ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by gcongr
  have hG_asymp : HasLocallyUniformAsymptoticExpansion U (Asymptotics.borelDisc 0 r₁)
      (Metric.ball (0 : Fin N → ℂ) R₁) G_an G_ser := by
    obtain ⟨C, hC, M, hM, hgev⟩ := hG_gev
    intro x₀ hx₀ y₀ hy₀
    refine ⟨U, Metric.ball 0 R₁, hU_open, Metric.isOpen_ball, Subset.rfl, Subset.rfl,
      hx₀, hy₀, fun n ↦ ⟨C * M ^ n * (n.factorial : ℝ), by positivity, 1, zero_lt_one,
        fun x hx y hy h hh _ ↦ hgev n x hx h hh.1 y hy⟩⟩
  exact ⟨R₁, hR₁, r₁, hr₁, hr₁_le_r, ρ₁, hρ₁, ha_bd, hmap,
    fun h hh ↦ Metric.ball_subset_ball hρ₃_le (hr₁_ball hh).1,
    hGan_diff, hGser_diff, hG_asymp, hG_gev⟩

end AnalyticCriterionHelpers

end Papers.arxiv_2201_04526
