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
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.LocalGevreyEstimate
import PaperLib.Analysis.Asymptotics.GevreyBorel.AnalyticBorelTransform
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Shrinking-Domain Uniform Gevrey-1 Estimates for Normalised Systems (Main Bounds)

Completes Step 2 of the proof of Theorem 2 (`project.tex`, lines 630–712) of `arXiv:2201.04526v4`:

- `hasUniformGevrey1Param_of_normalised_bounded_solution`: uniform Gevrey-1 asymptotic estimate
  and coefficient bounds on `U₀ ×ˢ borelDisc θ r₀` for any bounded holomorphic solution of a
  normalised system on `U ×ˢ borelDisc θ r₀` when the closed `d`-neighbourhood of `U₀` lies in `U`.
- Concrete non-vacuity witness on a nontrivial nonlinear normalised system.
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_le_sum sum_range_succ sum_range_succ')

private lemma sum_two_pow_sub_le (n : ℕ) :
    ∑ k ∈ range n, (2 : ℝ) ^ (n - k) ≤ 2 * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.sub_zero, show ∀ k : ℕ, n + 1 - (k + 1) = n - k from fun k ↦ by omega]
    calc (∑ k ∈ range n, (2 : ℝ) ^ (n - k)) + (2 : ℝ) ^ (n + 1)
        ≤ 2 * (2 : ℝ) ^ n + (2 : ℝ) ^ (n + 1) := add_le_add ih le_rfl
      _ = 2 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma sum_half_pow_le (n : ℕ) :
    ∑ k ∈ range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ']
    calc (∑ k ∈ range n, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) + 1
        = (1 / 2 : ℝ) * (∑ k ∈ range n, (1 / 2 : ℝ) ^ k) + 1 := by rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * 2 + 1 := by gcongr
      _ = 2 := by norm_num

private lemma pow_le_exp_one_pow_mul_factorial {n k : ℕ} (hkn : k ≤ n) :
    (n : ℝ) ^ (n - k) * (k.factorial : ℝ) ≤ Real.exp 1 ^ (n - k) * (n.factorial : ℝ) := by
  have h := pow_mul_factorial_le_exp_mul_factorial hkn
  rw [← Nat.cast_sub hkn, ← mul_one ((n - k : ℕ) : ℝ), Real.exp_nat_mul] at h
  exact h

private lemma pow_self_le_exp_one_pow_mul_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ Real.exp 1 ^ n * (n.factorial : ℝ) := by
  simpa using pow_le_exp_one_pow_mul_factorial (Nat.zero_le n)

section Step2Helpers

private lemma factorial_le_pow_of_lt {k n : ℕ} (hkn : k < n) :
    (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    exact mul_le_mul hk_le (ih (Nat.lt_of_succ_lt hkn)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma norm_G_ser_le {N : ℕ} {U : Set ℂ} {θ r₀ R C M : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C) (hM : 0 < M)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_gev : ∀ n : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range n, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n)
    {x : ℂ} (hx : x ∈ U) {y : Fin N → ℂ} (hy : y ∈ Metric.ball (0 : Fin N → ℂ) R) (k : ℕ) :
    ‖G_ser k (x, y)‖ ≤ 2 * C * M ^ k * (k.factorial : ℝ) :=
  Asymptotics.norm_coeff_le_of_hasUniformGevrey1On_borelDisc hr₀ hC hM
    (fun n ℏ hh ↦ hG_gev n x hx ℏ hh y hy) k

private lemma norm_approxPoly_le {N : ℕ} {U : Set ℂ} {θ r₀ R C M c : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C) (hM : 0 < M) (hMc : M * c ≤ 1 / 2) {n : ℕ} (hn : 0 < n)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {x : ℂ} (hx : x ∈ U) {y : Fin N → ℂ} (hy : y ∈ Metric.ball (0 : Fin N → ℂ) R)
    {z : ℂ} (hz : ‖z‖ ≤ c / n) :
    ‖∑ k ∈ range n, z ^ k • G_ser k (x, y)‖ ≤ 4 * C := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_nn : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have : c / n < 0 := div_neg_of_neg_of_pos hneg hn_pos
    linarith [norm_nonneg z]
  have hterm : ∀ k ∈ range n, ‖z ^ k • G_ser k (x, y)‖ ≤ 2 * C * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hG_bd := norm_G_ser_le hr₀ hC hM hG_gev hx hy k
    have hfac := factorial_le_pow_of_lt hkn
    have hMc0 : 0 ≤ M * c := mul_nonneg hM.le hc_nn
    rw [norm_smul, norm_pow]
    calc ‖z‖ ^ k * ‖G_ser k (x, y)‖
        ≤ (c / n) ^ k * (2 * C * M ^ k * (k.factorial : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz k) hG_bd (norm_nonneg _) (by positivity)
      _ ≤ (c / n) ^ k * (2 * C * M ^ k * (n : ℝ) ^ k) := by gcongr
      _ = 2 * C * (M * c) ^ k := by
          rw [div_pow]; field_simp [hn_pos.ne']; ring
      _ ≤ 2 * C * (1 / 2 : ℝ) ^ k := by gcongr
  calc ‖∑ k ∈ range n, z ^ k • G_ser k (x, y)‖
      ≤ ∑ k ∈ range n, ‖z ^ k • G_ser k (x, y)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range n, 2 * C * (1 / 2 : ℝ) ^ k := sum_le_sum hterm
    _ = 2 * C * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C * 2 := by gcongr; exact sum_half_pow_le n
    _ = 4 * C := by ring

private lemma differentiableOn_deriv_fst {D S : Set ℂ} (hD : IsOpen D) (hS : IsOpen S)
    {v : ℂ × ℂ → ℂ} (hv : DifferentiableOn ℂ v (D ×ˢ S)) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ deriv (fun u ↦ v (u, p.2)) p.1) (D ×ˢ S) := by
  have hv_an : AnalyticOnNhd ℂ v (D ×ˢ S) := hv.analyticOnNhd_of_finiteDimensional (hD.prod hS)
  let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1, 0)
  have heq : Set.EqOn (fun p : ℂ × ℂ ↦ deriv (fun u ↦ v (u, p.2)) p.1)
      (fun p : ℂ × ℂ ↦ ev (fderiv ℂ v p)) (D ×ˢ S) := by
    intro p hp
    have hdiff : DifferentiableAt ℂ v p := hv.differentiableAt ((hD.prod hS).mem_nhds hp)
    have hcomp : HasFDerivAt (fun u : ℂ ↦ v (u, p.2))
        ((fderiv ℂ v p).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) p.1 :=
      hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
    simpa [ev] using hcomp.hasDerivAt.deriv
  refine DifferentiableOn.congr (fun p hp ↦ ?_) heq
  exact ((ev.analyticAt _).comp (hv_an p hp).fderiv).differentiableAt.differentiableWithinAt

private lemma iteratedDeriv_eq_zero_of_isLittleO_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {m : ℕ} (hg : AnalyticAt ℂ g 0)
    (ho : g =o[𝓝 0] fun h : ℂ ↦ h ^ m) :
    iteratedDeriv m g 0 = 0 := by
  have hord : ((m + 1 : ℕ) : ENat) ≤ analyticOrderAt g 0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp (hk ▸ hlt))
    obtain ⟨φ, hφ_an, hφ0, hfg⟩ := (hg.analyticOrderAt_eq_natCast).mp hk.symm
    have hnorm : 0 < ‖φ 0‖ := norm_pos_iff.mpr hφ0
    have hpos_ev : ∀ᶠ h in 𝓝 (0 : ℂ), ‖φ 0‖ / 2 ≤ ‖φ h‖ :=
      hφ_an.continuousAt.norm.eventually (Ici_mem_nhds (half_lt_self hnorm))
    have hsmall : ∀ᶠ h in 𝓝 (0 : ℂ), ‖h‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with h hh
      simpa [Metric.mem_closedBall, dist_zero_right] using hh
    have hbound := ho.bound (half_pos (half_pos hnorm))
    have hzero_nhds : {h : ℂ | h = 0} ∈ 𝓝 (0 : ℂ) := by
      filter_upwards [hfg, hpos_ev, hsmall, hbound] with h hEq hφh h1 hb
      by_contra hne
      have hg_eq : g h = h ^ k • φ h := by simpa using hEq
      have hpow_le : ‖h‖ ^ m ≤ ‖h‖ ^ k := pow_le_pow_of_le_one (norm_nonneg h) h1 hkm
      have hpow_pos : 0 < ‖h‖ ^ k := pow_pos (norm_pos_iff.mpr hne) k
      have h1' : (‖φ 0‖ / 2) * ‖h‖ ^ k ≤ ‖g h‖ := by
        rw [hg_eq, norm_smul, norm_pow, mul_comm (‖h‖ ^ k)]
        exact mul_le_mul_of_nonneg_right hφh (pow_nonneg (norm_nonneg h) k)
      have h2' : ‖g h‖ ≤ (‖φ 0‖ / 2 / 2) * ‖h‖ ^ k :=
        hb.trans (by rw [norm_pow]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity))
      nlinarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hzero_nhds
    have hval : ((δ / 2 : ℝ) : ℂ) = 0 := hball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith)
    have hval' : δ / 2 = 0 := by exact_mod_cast hval
    linarith
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mp hord m (Nat.lt_succ_self m)

private lemma inv_factorial_iteratedDeriv_pow_smul {N : ℕ} {φ : ℂ → Fin N → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (m k : ℕ) :
    ((k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun z : ℂ ↦ z ^ m • φ z) 0) =
      if m ≤ k then (((k - m).factorial : ℂ)⁻¹ • iteratedDeriv (k - m) φ 0) else 0 := by
  ext i
  have hprod_cd : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ m • φ z) 0 :=
    ((analyticAt_id.pow m).smul hφ).contDiffAt.of_le le_top
  have hproj_prod : iteratedDeriv k (fun z : ℂ ↦ z ^ m • φ z) 0 i =
      iteratedDeriv k (fun z ↦ (z ^ m • φ z) i) 0 :=
    (continuousLinearMap_iteratedDeriv_comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i) hprod_cd).symm
  have hφ_cd : ContDiffAt ℂ (k - m) φ 0 := hφ.contDiffAt.of_le le_top
  have hproj_φ : iteratedDeriv (k - m) φ 0 i = iteratedDeriv (k - m) (fun z ↦ φ z i) 0 :=
    (continuousLinearMap_iteratedDeriv_comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i) hφ_cd).symm
  have hφi : ContDiffAt ℂ k (fun z ↦ φ z i) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).analyticAt _ |>.comp
      hφ).contDiffAt.of_le le_top
  have hpow : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ m) 0 := (analyticAt_id.pow m).contDiffAt.of_le le_top
  have hmul := iteratedDeriv_mul hpow hφi (x := (0 : ℂ))
  have hfun : (fun z : ℂ ↦ (z ^ m • φ z) i) = (fun z : ℂ ↦ z ^ m) * fun z ↦ φ z i := rfl
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hproj_prod, hfun, hmul]
  have hsum :
      (∑ r ∈ range (k + 1), (k.choose r : ℂ) * iteratedDeriv r (fun z : ℂ ↦ z ^ m) 0 *
          iteratedDeriv (k - r) (fun z ↦ φ z i) 0) =
        if m ≤ k then (k.choose m : ℂ) * (m.factorial : ℂ) *
            iteratedDeriv (k - m) (fun z ↦ φ z i) 0
        else 0 := by
    have hterm : ∀ r ∈ range (k + 1),
        (k.choose r : ℂ) * iteratedDeriv r (fun z : ℂ ↦ z ^ m) 0 *
            iteratedDeriv (k - r) (fun z ↦ φ z i) 0 =
          if r = m then (k.choose m : ℂ) * (m.factorial : ℂ) *
              iteratedDeriv (k - m) (fun z ↦ φ z i) 0
          else 0 := fun r _ ↦ by
      rw [iteratedDeriv_fun_pow_zero]
      split_ifs with hrm
      · subst hrm; rfl
      · simp
    rw [sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [hsum]
  split_ifs with hmk
  · simp only [Pi.smul_apply, smul_eq_mul, hproj_φ]
    have hch : (k.choose m : ℂ) * (m.factorial : ℂ) * ((k - m).factorial : ℂ) =
        (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkm_ne : ((k - m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
    calc (k.factorial : ℂ)⁻¹ *
          ((k.choose m : ℂ) * (m.factorial : ℂ) * iteratedDeriv (k - m) (fun z ↦ φ z i) 0)
        = ((k.choose m : ℂ) * (m.factorial : ℂ)) / (k.factorial : ℂ) *
            iteratedDeriv (k - m) (fun z ↦ φ z i) 0 := by ring
      _ = ((k - m).factorial : ℂ)⁻¹ * iteratedDeriv (k - m) (fun z ↦ φ z i) 0 := by
          field_simp [hk_ne, hkm_ne]; rw [← hch]; ring
  · simp

private lemma iteratedDeriv_comp_taylor_congr {N : ℕ} {U : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hY : IsOpen Y) {G : ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG : DifferentiableOn ℂ G (U ×ˢ Y)) {x : ℂ} (hx : x ∈ U)
    {u : ℂ → Fin N → ℂ} (hu_an : AnalyticAt ℂ u 0) (hu0 : u 0 ∈ Y)
    {g_ser : ℕ → ℂ → Fin N → ℂ} {d : ℕ}
    (hcoeff : ∀ r ≤ d, ((r.factorial : ℂ)⁻¹ • iteratedDeriv r u 0) = g_ser r x) :
    iteratedDeriv d (fun z : ℂ ↦ G (x, u z)) 0 =
      iteratedDeriv d (fun z : ℂ ↦ G (x, ∑ r ∈ range (d + 1), z ^ r • g_ser r x)) 0 := by
  let Q : ℂ → Fin N → ℂ := fun z ↦ ∑ r ∈ range (d + 1), z ^ r • g_ser r x
  have hQ_an : AnalyticAt ℂ Q 0 :=
    Finset.analyticAt_fun_sum _ fun r _ ↦ (analyticAt_id.pow r).smul analyticAt_const
  have hQ0 : Q 0 = u 0 := by
    have h0 : Q 0 = g_ser 0 x := by
      dsimp [Q]; rw [sum_range_succ']
      simp only [pow_zero, one_smul, zero_pow (Nat.succ_ne_zero _), zero_smul,
        Finset.sum_const_zero, zero_add]
    have hu_eq : g_ser 0 x = u 0 := by simpa using (hcoeff 0 (Nat.zero_le d)).symm
    exact h0.trans hu_eq
  have hGx_an : AnalyticAt ℂ (fun y : Fin N → ℂ ↦ G (x, y)) (u 0) :=
    ((hG.comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun _ hy ↦ ⟨hx, hy⟩).analyticAt_of_finiteDimensional (hY.mem_nhds hu0))
  obtain ⟨R, hR_an, hRem⟩ := hu_an.exists_eventuallyEq_sum_add_pow_mul (d + 1)
  have huQ_ev : (fun z ↦ u z - Q z) =ᶠ[𝓝 0] fun z ↦ z ^ (d + 1) • R z := by
    filter_upwards [hRem] with z hz
    have hpoly : (∑ r ∈ range (d + 1), (z ^ r / (r.factorial : ℂ)) • iteratedDeriv r u 0) =
      Q z := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [div_eq_mul_inv, mul_smul, hcoeff r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    rw [hz, hpoly, add_sub_cancel_left]
  have hR_bigO : R =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
    hR_an.continuousAt.isBigO_one ℂ
  have huQ_bigO : (fun z ↦ u z - Q z) =O[𝓝 0] fun z : ℂ ↦ z ^ (d + 1) := by
    have h1 : (fun z : ℂ ↦ z ^ (d + 1) • R z) =O[𝓝 0] fun z : ℂ ↦ z ^ (d + 1) • (1 : ℂ) :=
      (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (d + 1)) (𝓝 0)).smul hR_bigO
    simpa only [smul_eq_mul, mul_one] using h1.congr' huQ_ev.symm (EventuallyEq.refl _ _)
  have hpow_littleO : (fun z : ℂ ↦ z ^ (d + 1)) =o[𝓝 0] fun z : ℂ ↦ z ^ d := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_pow, norm_pow, pow_succ, mul_comm (‖z‖ ^ d)]
    exact mul_le_mul_of_nonneg_right hz.le (pow_nonneg (norm_nonneg z) d)
  have huQ_littleO : (fun z ↦ u z - Q z) =o[𝓝 0] fun z : ℂ ↦ z ^ d :=
    huQ_bigO.trans_isLittleO hpow_littleO
  have hpair : Tendsto (fun z : ℂ ↦ (u z, Q z)) (𝓝 0) (𝓝 (u 0, u 0)) :=
    hu_an.continuousAt.tendsto.prodMk_nhds (hQ0 ▸ hQ_an.continuousAt.tendsto)
  have hstrict := hGx_an.hasStrictFDerivAt.isLittleO.comp_tendsto hpair
  let L_G := fderiv ℂ (fun y ↦ G (x, y)) (u 0)
  have hdiff_littleO : (fun z ↦ G (x, u z) - G (x, Q z) - L_G (u z - Q z)) =o[𝓝 0]
      fun z ↦ u z - Q z := by
    simpa [Function.comp_def] using hstrict
  have hG_littleO : (fun z ↦ G (x, u z) - G (x, Q z)) =o[𝓝 0] fun z : ℂ ↦ z ^ d := by
    have hLG : (fun z ↦ L_G (u z - Q z)) =O[𝓝 0] fun z ↦ u z - Q z :=
      L_G.isBigO_comp _ _
    exact (hdiff_littleO.isBigO.add hLG).congr' (by filter_upwards with z; simp)
      (EventuallyEq.refl _ _)
      |>.trans_isLittleO huQ_littleO
  have hdiff_an : AnalyticAt ℂ (fun z ↦ G (x, u z) - G (x, Q z)) 0 :=
    (hGx_an.comp_of_eq hu_an rfl).sub (hGx_an.comp_of_eq hQ_an hQ0)
  have hzero := iteratedDeriv_eq_zero_of_isLittleO_pow hdiff_an hG_littleO
  have hcd_u : ContDiffAt ℂ d (fun z : ℂ ↦ G (x, u z)) 0 :=
    (hGx_an.comp_of_eq hu_an rfl).contDiffAt.of_le le_top
  have hcd_Q : ContDiffAt ℂ d (fun z : ℂ ↦ G (x, Q z)) 0 :=
    (hGx_an.comp_of_eq hQ_an hQ0).contDiffAt.of_le le_top
  have hsub := iteratedDeriv_sub hcd_u hcd_Q
  have hsub' : iteratedDeriv d (fun z ↦ G (x, u z)) 0 - iteratedDeriv d (fun z ↦ G (x, Q z)) 0 =
    0 := by
    simpa [Pi.sub_def] using hsub.symm.trans hzero
  exact sub_eq_zero.mp hsub'

private lemma deriv_iteratedDeriv_comm {D : Set ℂ} (hD : IsOpen D) {r : ℝ} (hr : 0 < r)
    {v : ℂ → ℂ → ℂ} (hv : DifferentiableOn ℂ (Function.uncurry v) (D ×ˢ Metric.ball (0 : ℂ) r))
    {x : ℂ} (hx : x ∈ D) (k : ℕ) :
    deriv (fun u ↦ iteratedDeriv k (fun z ↦ v u z) 0) x =
      iteratedDeriv k (fun z ↦ deriv (fun u ↦ v u z) x) 0 := by
  let r_z : ℝ := r / 2
  have hr_z : 0 < r_z := half_pos hr
  have hcb_sub : Metric.closedBall (0 : ℂ) r_z ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hv_an : AnalyticOnNhd ℂ (Function.uncurry v) (D ×ˢ Metric.ball (0 : ℂ) r) :=
    hv.analyticOnNhd_of_finiteDimensional (hD.prod Metric.isOpen_ball)
  let c₀ : ℂ := (k.factorial : ℂ) / (2 * Real.pi * Complex.I)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcancel : c₀ * (2 * Real.pi * Complex.I / (k.factorial : ℂ)) = 1 := by
    simp only [c₀]; field_simp [h2pi, hfac]
  have hLHS_eq : (fun u ↦ iteratedDeriv k (fun z ↦ v u z) 0) =ᶠ[𝓝 x]
      fun u ↦ c₀ * ∮ ζ in C((0 : ℂ), r_z), (1 / (ζ - 0) ^ (k + 1)) * v u ζ := by
    filter_upwards [hD.mem_nhds hx] with u hu
    have hslice : DifferentiableOn ℂ (fun z ↦ v u z) (Metric.closedBall 0 r_z) :=
      hv.comp ((differentiableOn_const u).prodMk differentiableOn_id) fun _ hz ↦ ⟨hu, hcb_sub hz⟩
    have hc := hslice.circleIntegral_one_div_sub_center_pow_smul hr_z k
    have hc' := congrArg (c₀ * ·) hc
    simp only [smul_eq_mul] at hc'
    calc iteratedDeriv k (fun z ↦ v u z) 0
        = 1 * iteratedDeriv k (fun z ↦ v u z) 0 := (one_mul _).symm
      _ = c₀ * (2 * Real.pi * Complex.I / (k.factorial : ℂ)) *
            iteratedDeriv k (fun z ↦ v u z) 0 := by rw [hcancel]
      _ = c₀ * ((2 * Real.pi * Complex.I / (k.factorial : ℂ)) *
            iteratedDeriv k (fun z ↦ v u z) 0) := mul_assoc _ _ _
      _ = c₀ * ∮ ζ in C((0 : ℂ), r_z), (1 / (ζ - 0) ^ (k + 1)) * v u ζ := hc'.symm
  let f : ℂ × ℂ → ℂ := fun p ↦ (1 / (p.2 - 0) ^ (k + 1)) * v p.1 p.2
  have hf_an : ∀ ζ ∈ sphere (0 : ℂ) |r_z|, AnalyticAt ℂ f (x, ζ) := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = r_z := by
      simpa [mem_sphere_zero_iff_norm, abs_of_pos hr_z] using hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm ▸ hr_z.ne')
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) r :=
      hcb_sub (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hζ_norm.le))
    exact (analyticAt_const.div ((analyticAt_snd.sub analyticAt_const).pow (k + 1))
      (pow_ne_zero (k + 1) (by simpa using hζ0))).mul (hv_an (x, ζ) ⟨hx, hζ_ball⟩)
  have hfderiv := TauCeti.hasFDerivAt_circleIntegral (V := ℂ) (E := ℂ) hf_an
  have hderiv_int : HasDerivAt (fun u ↦ ∮ ζ in C((0 : ℂ), r_z), f (u, ζ))
      ((∮ ζ in C((0 : ℂ), r_z), (fderiv ℂ f (x, ζ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) 1) x :=
    hfderiv.hasDerivAt
  have hint_ev :
      ((∮ ζ in C((0 : ℂ), r_z), (fderiv ℂ f (x, ζ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) 1) =
        ∮ ζ in C((0 : ℂ), r_z), (1 / (ζ - 0) ^ (k + 1)) * deriv (fun u ↦ v u ζ) x := by
    let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
    have hcontL : ContinuousOn (fun ζ ↦ deriv (circleMap 0 r_z) ζ •
        ((fderiv ℂ f (x,
          circleMap 0 r_z ζ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) (uIcc 0 (2 * Real.pi)) := by
      refine Continuous.continuousOn ?_
      have hcm : Continuous (fun ζ ↦ deriv (circleMap 0 r_z) ζ) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 r_z).mul continuous_const
      refine hcm.smul ?_
      have hfan : Continuous fun θ : ℝ ↦ fderiv ℂ f (x, circleMap 0 r_z θ) := by
        rw [continuous_iff_continuousAt]
        intro θ
        have hmem : circleMap 0 r_z θ ∈ sphere (0 : ℂ) |r_z| := by
          rw [abs_of_pos hr_z]; exact circleMap_mem_sphere 0 hr_z.le θ
        have h_in : ContinuousAt (fun t : ℝ ↦ (x, circleMap 0 r_z t)) θ :=
          (continuous_const.prodMk (continuous_circleMap 0 r_z)).continuousAt
        exact ContinuousAt.comp' (f := fun t : ℝ ↦ (x, circleMap 0 r_z t))
          (hf_an _ hmem).fderiv.continuousAt h_in
      exact ((ContinuousLinearMap.compL ℂ ℂ (ℂ × ℂ) ℂ).flip
        (ContinuousLinearMap.inl ℂ ℂ ℂ)).continuous.comp hfan
    rw [circleIntegral]
    change ev (∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 r_z) θ •
        ((fderiv ℂ f (x, circleMap 0 r_z θ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) = _
    rw [← ev.intervalIntegral_comp_comm hcontL.intervalIntegrable, circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmem : circleMap 0 r_z θ ∈ sphere (0 : ℂ) |r_z| := by
      rw [abs_of_pos hr_z]; exact circleMap_mem_sphere 0 hr_z.le θ
    have hζ0 : circleMap 0 r_z θ ≠ 0 := by
      intro h0
      have hnorm : ‖circleMap 0 r_z θ‖ = r_z := by
        simpa [dist_zero_right] using (circleMap_mem_sphere 0 hr_z.le θ)
      rw [h0, norm_zero] at hnorm
      exact hr_z.ne' hnorm.symm
    have hζ_ball : circleMap 0 r_z θ ∈ Metric.ball (0 : ℂ) r :=
      hcb_sub (sphere_subset_closedBall (circleMap_mem_sphere 0 hr_z.le θ))
    have hv_at : DifferentiableAt ℂ (fun u ↦ v u (circleMap 0 r_z θ)) x :=
      (hv.comp (differentiableOn_id.prodMk (differentiableOn_const _))
        fun u hu ↦ ⟨hu, hζ_ball⟩).differentiableAt (hD.mem_nhds hx)
    have hprod : HasFDerivAt (fun e : ℂ ↦ (e, circleMap 0 r_z θ))
        (ContinuousLinearMap.inl ℂ ℂ ℂ) x :=
      hasFDerivAt_prodMk_left x (circleMap 0 r_z θ)
    have hfg : HasFDerivAt f (fderiv ℂ f (x, circleMap 0 r_z θ)) (x, circleMap 0 r_z θ) :=
      (hf_an _ hmem).differentiableAt.hasFDerivAt
    have hf_deriv : ((fderiv ℂ f (x, circleMap 0 r_z θ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) 1 =
        deriv (fun u ↦ f (u, circleMap 0 r_z θ)) x := (hfg.comp x hprod).hasDerivAt.deriv.symm
    have hconst_deriv : deriv (fun u ↦ (1 / (circleMap 0 r_z θ - 0) ^ (k +
      1)) * v u (circleMap 0 r_z θ)) x =
        (1 / (circleMap 0 r_z θ - 0) ^ (k + 1)) * deriv (fun u ↦ v u (circleMap 0 r_z θ)) x :=
      (hv_at.hasDerivAt.const_mul _).deriv
    simp only [ev, ContinuousLinearMap.apply_apply, map_smul, hf_deriv, f, hconst_deriv]
  have hRHS_diff : DifferentiableOn ℂ (fun z ↦ deriv (fun u ↦ v u z) x) (Metric.closedBall 0 r_z) :=
    (differentiableOn_deriv_fst hD Metric.isOpen_ball hv).comp
      ((differentiableOn_const x).prodMk differentiableOn_id) fun _ hz ↦ ⟨hx, hcb_sub hz⟩
  have hRHS_cauchy := hRHS_diff.circleIntegral_one_div_sub_center_pow_smul hr_z k
  rw [hLHS_eq.deriv_eq, (hderiv_int.const_mul c₀).deriv, hint_ev]
  have hRHS' := congrArg (c₀ * ·) hRHS_cauchy
  simp only [smul_eq_mul] at hRHS'
  calc c₀ * ∮ ζ in C((0 : ℂ), r_z), (1 / (ζ - 0) ^ (k + 1)) * deriv (fun u ↦ v u ζ) x
      = c₀ * ((2 * Real.pi * Complex.I / (k.factorial : ℂ)) *
          iteratedDeriv k (fun z ↦ deriv (fun u ↦ v u z) x) 0) := hRHS'
    _ = (c₀ * (2 * Real.pi * Complex.I / (k.factorial : ℂ))) *
          iteratedDeriv k (fun z ↦ deriv (fun u ↦ v u z) x) 0 := (mul_assoc _ _ _).symm
    _ = iteratedDeriv k (fun z ↦ deriv (fun u ↦ v u z) x) 0 := by rw [hcancel, one_mul]

end Step2Helpers

section Step2Main

private noncomputable def approxSol {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) (n : ℕ) :
    ℕ → ℂ → ℂ → Fin N → ℂ
  | 0 => fun _ _ _ ↦ 0
  | j + 1 => fun x z i ↦
      z * (lam i x)⁻¹ * deriv (fun u ↦ approxSol G_ser lam n j u z i) x -
        z * (∑ k ∈ range n, z ^ k • G_ser k (x, approxSol G_ser lam n j x z)) i

private lemma approxSol_diff_and_bound {N : ℕ} {U U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    {d θ r₀ R ρ C M c A_lam : ℝ} (hd : 0 < d) (hU₀d : ∀ x ∈ U₀, Metric.closedBall x d ⊆ U)
    (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hρR : ρ < R) (hC : 0 < C) (hM : 0 < M) (hc : 0 < c)
    (hMc : M * c ≤ 1 / 2) (hc_rho : c * ((2 * A_lam / d) * ρ + 4 * C) ≤ ρ)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0) (hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ A_lam)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {n : ℕ} (hn : 0 < n) (j : ℕ) (hjn : j ≤ n) :
    DifferentiableOn ℂ (Function.uncurry (approxSol G_ser lam n j))
        (shrinkingDomain U₀ d n j ×ˢ Metric.ball (0 : ℂ) (c / n)) ∧
      ∀ x ∈ shrinkingDomain U₀ d n j, ∀ z ∈ Metric.ball (0 : ℂ) (c / n),
        ‖approxSol G_ser lam n j x z‖ ≤ ρ := by
  induction j with
  | zero =>
    refine ⟨differentiableOn_const _, fun _ _ _ _ ↦ ?_⟩
    rw [show approxSol G_ser lam n 0 _ _ = 0 from rfl, norm_zero]
    exact hρ.le
  | succ j ih =>
    have hj_lt : j < n := hjn
    obtain ⟨ih_diff, ih_bd⟩ := ih hj_lt.le
    have hD_open : IsOpen (shrinkingDomain U₀ d n (j + 1)) := isOpen_shrinkingDomain hU₀ d n (j + 1)
    have hDj_open : IsOpen (shrinkingDomain U₀ d n j) := isOpen_shrinkingDomain hU₀ d n j
    have hS_open : IsOpen (Metric.ball (0 : ℂ) (c / n)) := Metric.isOpen_ball
    have hsub_j : shrinkingDomain U₀ d n (j + 1) ⊆ shrinkingDomain U₀ d n j :=
      shrinkingDomain_mono hd n j
    have hsub_U : shrinkingDomain U₀ d n (j + 1) ⊆ U :=
      shrinkingDomain_subset hd.le hU₀d n (j + 1)
    have hu_diff : DifferentiableOn ℂ (Function.uncurry (approxSol G_ser lam n (j + 1)))
        (shrinkingDomain U₀ d n (j + 1) ×ˢ Metric.ball (0 : ℂ) (c / n)) := by
      refine differentiableOn_pi.mpr fun i ↦ ?_
      have hderiv : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
          deriv (fun u ↦ approxSol G_ser lam n j u p.2 i) p.1)
          (shrinkingDomain U₀ d n (j + 1) ×ˢ Metric.ball (0 : ℂ) (c / n)) :=
        (differentiableOn_deriv_fst hDj_open hS_open ((differentiableOn_pi.mp ih_diff) i)).mono
          (Set.prod_mono hsub_j Subset.rfl)
      have hlam_inv : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (lam i p.1)⁻¹)
          (shrinkingDomain U₀ d n (j + 1) ×ˢ Metric.ball (0 : ℂ) (c / n)) :=
        ((hlam_diff i).inv (hlam_ne i)).comp differentiableOn_fst fun _ hp ↦ hsub_U hp.1
      have hpoly : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
          (∑ k ∈ range n, p.2 ^ k • G_ser k (p.1, approxSol G_ser lam n j p.1 p.2)) i)
          (shrinkingDomain U₀ d n (j + 1) ×ˢ Metric.ball (0 : ℂ) (c / n)) := by
        refine (differentiableOn_pi.mp ?_) i
        refine DifferentiableOn.fun_sum fun k _ ↦ ?_
        refine ((differentiableOn_snd : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.2) _).pow k).smul ?_
        have hcomp_maps : Set.MapsTo (fun p : ℂ × ℂ ↦ (p.1, approxSol G_ser lam n j p.1 p.2))
            (shrinkingDomain U₀ d n (j + 1) ×ˢ Metric.ball (0 : ℂ) (c / n))
            (U ×ˢ Metric.ball (0 : Fin N → ℂ) R) := by
          intro p hp
          exact ⟨hsub_U hp.1, Metric.mem_ball.mpr (by
            simpa [dist_zero_right] using (ih_bd p.1 (hsub_j hp.1) p.2 hp.2).trans_lt hρR)⟩
        exact (hG_ser k).comp (differentiableOn_fst.prodMk (ih_diff.mono
          (Set.prod_mono hsub_j Subset.rfl))) hcomp_maps
      exact ((differentiableOn_snd.mul hlam_inv).mul hderiv).sub (differentiableOn_snd.mul hpoly)
    refine ⟨hu_diff, fun x hx z hz ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg hρ.le]
    intro i
    have hz_norm : ‖z‖ ≤ c / n := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hslice_diff : DifferentiableOn ℂ (fun u ↦ approxSol G_ser lam n j u z)
        (shrinkingDomain U₀ d n j) :=
      ih_diff.comp (differentiableOn_id.prodMk (differentiableOn_const z))
        fun u hu ↦ ⟨hu, hz⟩
    have h1 := norm_inv_mul_deriv_le_of_mem_shrinkingDomain hd hj_lt
      (fun i' u hu ↦ hlam_bd i' u (hsub_U hu)) hslice_diff
      (fun u hu ↦ ih_bd u hu z hz) hx i
    have h2 := norm_approxPoly_le hr₀ hC hM hMc hn hG_gev (hsub_U hx)
      (Metric.mem_ball.mpr (by
        simpa [dist_zero_right] using (ih_bd x (hsub_j hx) z hz).trans_lt hρR)) hz_norm
    have h2i : ‖(∑ k ∈ range n, z ^ k • G_ser k (x, approxSol G_ser lam n j x z)) i‖ ≤ 4 * C :=
      (norm_le_pi_norm _ i).trans h2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnz : (n : ℝ) * ‖z‖ ≤ c := by
      calc (n : ℝ) * ‖z‖ ≤ (n : ℝ) * (c / n) := mul_le_mul_of_nonneg_left hz_norm hn_pos.le
        _ = c := by field_simp [hn_pos.ne']
    have hzc : ‖z‖ ≤ c := hz_norm.trans (div_le_self hc.le (by exact_mod_cast hn))
    calc ‖approxSol G_ser lam n (j + 1) x z i‖
        ≤ ‖z * ((lam i x)⁻¹ * deriv (fun u ↦ approxSol G_ser lam n j u z i) x)‖ +
            ‖z * (∑ k ∈ range n, z ^ k • G_ser k (x, approxSol G_ser lam n j x z)) i‖ := by
          simpa [approxSol, mul_assoc] using
            norm_sub_le (z * ((lam i x)⁻¹ * deriv (fun u ↦ approxSol G_ser lam n j u z i) x))
              (z * (∑ k ∈ range n, z ^ k • G_ser k (x, approxSol G_ser lam n j x z)) i)
      _ ≤ ‖z‖ * ((2 * A_lam / d) * (n : ℝ) * ρ) + ‖z‖ * (4 * C) := by
          rw [norm_mul z, norm_mul z]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg z))
            (mul_le_mul_of_nonneg_left h2i (norm_nonneg z))
      _ = ((n : ℝ) * ‖z‖) * ((2 * A_lam / d) * ρ) + ‖z‖ * (4 * C) := by ring
      _ ≤ c * ((2 * A_lam / d) * ρ) + c * (4 * C) := by
          gcongr
          have hAlam0 : 0 ≤ A_lam := (norm_nonneg (lam i x)⁻¹).trans (hlam_bd i x (hsub_U hx))
          positivity
      _ = c * ((2 * A_lam / d) * ρ + 4 * C) := by ring
      _ ≤ ρ := hc_rho

private lemma approxSol_taylor_coeff {N : ℕ} {U U₀ : Set ℂ} (hU : IsOpen U) (hU₀ : IsOpen U₀)
    {d θ r₀ R ρ C M c A_lam : ℝ} (hd : 0 < d) (hU₀d : ∀ x ∈ U₀, Metric.closedBall x d ⊆ U)
    (hr₀ : 0 < r₀) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R) (hC : 0 < C) (hM : 0 < M)
    (hc : 0 < c) (hMc : M * c ≤ 1 / 2) (hc_rho : c * ((2 * A_lam / d) * ρ + 4 * C) ≤ ρ)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0) (hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ A_lam)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {g_ser : ℕ → ℂ → Fin N → ℂ}
    (hg_ser : IsFormalSolution U (Metric.ball (0 : Fin N → ℂ) R)
      (normalisedFormalSystem G_ser lam) g_ser)
    {n : ℕ} (hn : 0 < n) (j : ℕ) (hjn : j ≤ n) :
    ∀ x ∈ shrinkingDomain U₀ d n j, ∀ k ≤ j,
      ((k.factorial : ℂ)⁻¹ • iteratedDeriv k (approxSol G_ser lam n j x) 0) = g_ser k x := by
  obtain ⟨_, hg0, hrec⟩ :=
    (isFormalSolution_normalisedFormalSystem_iff hU hR hG_ser hlam_ne).mp hg_ser
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < c / n := div_pos hc hn_pos
  induction j with
  | zero =>
    intro x _ k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have h0 : approxSol G_ser lam n 0 x = 0 := rfl
    rw [h0, iteratedDeriv_zero, Pi.zero_apply, smul_zero,
      hg0 x (shrinkingDomain_subset hd.le hU₀d n 0 (by assumption))]
  | succ j ih =>
    have hj_lt : j < n := hjn
    have ih_diff := (approxSol_diff_and_bound hU₀ hd hU₀d hr₀ hρ hρR hC hM hc hMc hc_rho
      hlam_diff hlam_ne hlam_bd hG_ser hG_gev hn j hj_lt.le).1
    have ih_bd := (approxSol_diff_and_bound hU₀ hd hU₀d hr₀ hρ hρR hC hM hc hMc hc_rho
      hlam_diff hlam_ne hlam_bd hG_ser hG_gev hn j hj_lt.le).2
    have hDj_open : IsOpen (shrinkingDomain U₀ d n j) := isOpen_shrinkingDomain hU₀ d n j
    have hsub_j : shrinkingDomain U₀ d n (j + 1) ⊆ shrinkingDomain U₀ d n j :=
      shrinkingDomain_mono hd n j
    have hsub_U : shrinkingDomain U₀ d n (j + 1) ⊆ U :=
      shrinkingDomain_subset hd.le hU₀d n (j + 1)
    intro x hx k hkj
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero]
      ext i
      simp [approxSol, hg0 x (hsub_U hx)]
    | succ k =>
      have hkj' : k ≤ j := Nat.lt_succ_iff.mp hkj
      have hkn : k < n := hkj'.trans_lt hj_lt
      let φ₁ : ℂ → Fin N → ℂ := fun z i ↦
        (lam i x)⁻¹ * deriv (fun u ↦ approxSol G_ser lam n j u z i) x
      let φ₂ : ℂ → Fin N → ℂ := fun z ↦
        ∑ m ∈ range n, z ^ m • G_ser m (x, approxSol G_ser lam n j x z)
      have hsplit : approxSol G_ser lam n (j + 1) x =
          (fun z ↦ z • φ₁ z) - fun z ↦ z • φ₂ z := by
        ext z i
        simp [approxSol, φ₁, φ₂, mul_assoc]
      have hu_an : AnalyticAt ℂ (approxSol G_ser lam n j x) 0 := by
        have hslice : DifferentiableOn ℂ (approxSol G_ser lam n j x) (Metric.ball 0 (c / n)) :=
          ih_diff.comp ((differentiableOn_const x).prodMk differentiableOn_id)
            fun z hz ↦ ⟨hsub_j hx, hz⟩
        exact hslice.analyticAt (Metric.ball_mem_nhds 0 hr_pos)
      have hφ₁_an : AnalyticAt ℂ φ₁ 0 := by
        have hdiff_d : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ fun i ↦
            deriv (fun u ↦ approxSol G_ser lam n j u p.2 i) p.1)
            (shrinkingDomain U₀ d n j ×ˢ Metric.ball 0 (c / n)) :=
          differentiableOn_pi.mpr fun i ↦ differentiableOn_deriv_fst hDj_open Metric.isOpen_ball
            ((differentiableOn_pi.mp ih_diff) i)
        have hslice : DifferentiableOn ℂ φ₁ (Metric.ball 0 (c / n)) := by
          refine differentiableOn_pi.mpr fun i ↦ differentiableOn_const _ |>.mul ?_
          exact ((differentiableOn_pi.mp hdiff_d) i).comp
            ((differentiableOn_const x).prodMk differentiableOn_id) fun z hz ↦ ⟨hsub_j hx, hz⟩
        exact hslice.analyticAt (Metric.ball_mem_nhds 0 hr_pos)
      have hφ₂_an : AnalyticAt ℂ φ₂ 0 := by
        refine Finset.analyticAt_fun_sum _ fun m _ ↦ (analyticAt_id.pow m).smul ?_
        have hGm_an : AnalyticAt ℂ (G_ser m) (x, approxSol G_ser lam n j x 0) :=
          (hG_ser m).analyticAt_of_finiteDimensional ((hU.prod Metric.isOpen_ball).mem_nhds
            ⟨hsub_U hx, Metric.mem_ball.mpr (by
              simpa [dist_zero_right] using
                (ih_bd x (hsub_j hx) 0 (Metric.mem_ball_self hr_pos)).trans_lt hρR)⟩)
        exact hGm_an.comp_of_eq (analyticAt_const.prod hu_an) rfl
      have hder_eq : iteratedDeriv (k + 1) (approxSol G_ser lam n (j + 1) x) 0 =
          iteratedDeriv (k + 1) (fun z ↦ z • φ₁ z) 0 -
            iteratedDeriv (k + 1) (fun z ↦ z • φ₂ z) 0 := by
        rw [hsplit]
        exact iteratedDeriv_sub
          ((analyticAt_id.smul hφ₁_an).contDiffAt.of_le le_top)
          ((analyticAt_id.smul hφ₂_an).contDiffAt.of_le le_top)
      have hshift₁ := inv_factorial_iteratedDeriv_pow_smul hφ₁_an 1 (k + 1)
      have hshift₂ := inv_factorial_iteratedDeriv_pow_smul hφ₂_an 1 (k + 1)
      simp only [pow_one, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hshift₁ hshift₂
      rw [hder_eq, smul_sub, hshift₁, hshift₂]
      have hpart₁ : ((k.factorial : ℂ)⁻¹ • iteratedDeriv k φ₁ 0) =
          fun i ↦ (lam i x)⁻¹ * deriv (fun u ↦ g_ser k u i) x := by
        ext i
        have hproj : iteratedDeriv k φ₁ 0 i = iteratedDeriv k (fun z ↦ φ₁ z i) 0 :=
          (continuousLinearMap_iteratedDeriv_comp
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i)
            (hφ₁_an.contDiffAt.of_le le_top)).symm
        have hconst : iteratedDeriv k (fun z ↦ (lam i x)⁻¹ *
            deriv (fun u ↦ approxSol G_ser lam n j u z i) x) 0 =
            (lam i x)⁻¹ * iteratedDeriv k (fun z ↦
              deriv (fun u ↦ approxSol G_ser lam n j u z i) x) 0 :=
          iteratedDeriv_const_mul_field _ _
        have hcomm := deriv_iteratedDeriv_comm hDj_open hr_pos
          (v := fun u z ↦ approxSol G_ser lam n j u z i)
          ((differentiableOn_pi.mp ih_diff) i) (hsub_j hx) k
        have hev_eq : (fun u ↦ iteratedDeriv k (fun z ↦ approxSol G_ser lam n j u z i) 0) =ᶠ[𝓝 x]
            fun u ↦ (k.factorial : ℂ) * g_ser k u i := by
          filter_upwards [hDj_open.mem_nhds (hsub_j hx)] with u hu
          have hih := congrFun (ih hj_lt.le u hu k hkj') i
          have hproj_u : iteratedDeriv k (fun z ↦ approxSol G_ser lam n j u z i) 0 =
              iteratedDeriv k (approxSol G_ser lam n j u) 0 i := by
            have hu_an' : AnalyticAt ℂ (approxSol G_ser lam n j u) 0 :=
              (ih_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
                fun z hz ↦ ⟨hu, hz⟩).analyticAt (Metric.ball_mem_nhds 0 hr_pos)
            exact continuousLinearMap_iteratedDeriv_comp
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i)
              (hu_an'.contDiffAt.of_le le_top)
          rw [hproj_u, ← hih]
          simp only [Pi.smul_apply, smul_eq_mul]
          have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp [hfac]
        have hderiv_ev :
            deriv (fun u ↦ iteratedDeriv k (fun z ↦ approxSol G_ser lam n j u z i) 0) x =
              (k.factorial : ℂ) * deriv (fun u ↦ g_ser k u i) x := by
          rw [hev_eq.deriv_eq]
          exact ((differentiableAt_pi.mp
            ((hg_ser.2.2.1 k).differentiableAt (hU.mem_nhds (hsub_U hx))) i).hasDerivAt.const_mul
            (k.factorial : ℂ)).deriv
        have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        simp only [Pi.smul_apply, smul_eq_mul, hproj, φ₁, hconst, ← hcomm, hderiv_ev]
        field_simp [hfac]
      have hpart₂ : ((k.factorial : ℂ)⁻¹ • iteratedDeriv k φ₂ 0) =
          formalComposeCoeff G_ser g_ser k x := by
        have hcd_sum : ∀ m ∈ range n,
            ContDiffAt ℂ k (fun z ↦ z ^ m • G_ser m (x, approxSol G_ser lam n j x z)) 0 := by
          intro m _
          have hGm_an : AnalyticAt ℂ (G_ser m) (x, approxSol G_ser lam n j x 0) :=
            (hG_ser m).analyticAt_of_finiteDimensional ((hU.prod Metric.isOpen_ball).mem_nhds
              ⟨hsub_U hx, Metric.mem_ball.mpr (by
                simpa [dist_zero_right] using
                  (ih_bd x (hsub_j hx) 0 (Metric.mem_ball_self hr_pos)).trans_lt hρR)⟩)
          exact ((analyticAt_id.pow m).smul (hGm_an.comp_of_eq (analyticAt_const.prod hu_an)
            rfl)).contDiffAt.of_le le_top
        have hsum_d : iteratedDeriv k φ₂ 0 =
            ∑ m ∈ range n, iteratedDeriv k
              (fun z ↦ z ^ m • G_ser m (x, approxSol G_ser lam n j x z)) 0 :=
          iteratedDeriv_fun_sum hcd_sum
        rw [hsum_d, Finset.smul_sum,
          ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hkn))
            fun m _ hmk ↦ ?_, formalComposeCoeff_def]
        · refine sum_congr rfl fun m hm ↦ ?_
          have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hGm_an : AnalyticAt ℂ (fun z ↦ G_ser m (x, approxSol G_ser lam n j x z)) 0 :=
            ((hG_ser m).analyticAt_of_finiteDimensional ((hU.prod Metric.isOpen_ball).mem_nhds
              ⟨hsub_U hx, Metric.mem_ball.mpr (by
                simpa [dist_zero_right] using
                  (ih_bd x (hsub_j hx) 0 (Metric.mem_ball_self hr_pos)).trans_lt hρR)⟩)
              ).comp_of_eq (analyticAt_const.prod hu_an) rfl
          have hpow := inv_factorial_iteratedDeriv_pow_smul hGm_an m k
          simp only [hmk, ↓reduceIte] at hpow
          rw [hpow]
          congr 1
          exact iteratedDeriv_comp_taylor_congr Metric.isOpen_ball (hG_ser m) (hsub_U hx) hu_an
            (Metric.mem_ball.mpr (by
              simpa [dist_zero_right] using
                (ih_bd x (hsub_j hx) 0 (Metric.mem_ball_self hr_pos)).trans_lt hρR))
            fun r hr ↦ ih hj_lt.le x (hsub_j hx) r (hr.trans ((Nat.sub_le k m).trans hkj'))
        · have hkm : k < m := by simpa [Finset.mem_range] using hmk
          have hGm_an : AnalyticAt ℂ (fun z ↦ G_ser m (x, approxSol G_ser lam n j x z)) 0 :=
            ((hG_ser m).analyticAt_of_finiteDimensional ((hU.prod Metric.isOpen_ball).mem_nhds
              ⟨hsub_U hx, Metric.mem_ball.mpr (by
                simpa [dist_zero_right] using
                  (ih_bd x (hsub_j hx) 0 (Metric.mem_ball_self hr_pos)).trans_lt hρR)⟩)
              ).comp_of_eq (analyticAt_const.prod hu_an) rfl
          have hpow := inv_factorial_iteratedDeriv_pow_smul hGm_an m k
          simp only [not_le.mpr hkm, ↓reduceIte] at hpow
          exact hpow
      rw [hpart₁, hpart₂]
      ext i
      exact (hrec k x (hsub_U hx) i).symm

private lemma norm_approxSol_cauchy_bounds {N : ℕ} {U U₀ : Set ℂ} (hU : IsOpen U) (hU₀ : IsOpen U₀)
    {d θ r₀ R ρ C M c A_lam : ℝ} (hd : 0 < d) (hU₀d : ∀ x ∈ U₀, Metric.closedBall x d ⊆ U)
    (hr₀ : 0 < r₀) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R) (hC : 0 < C) (hM : 0 < M)
    (hc : 0 < c) (hMc : M * c ≤ 1 / 2) (hc_rho : c * ((2 * A_lam / d) * ρ + 4 * C) ≤ ρ)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0) (hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ A_lam)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {g_ser : ℕ → ℂ → Fin N → ℂ}
    (hg_ser : IsFormalSolution U (Metric.ball (0 : Fin N → ℂ) R)
      (normalisedFormalSystem G_ser lam) g_ser)
    {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ∈ U₀) :
    ‖g_ser n x‖ ≤ ρ * ((n : ℝ) / c) ^ n ∧
      ∀ ℏ : ℂ, ‖ℏ‖ ≤ c / (2 * n) →
        ‖approxSol G_ser lam n n x ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖ ≤
          2 * ρ * ((n : ℝ) / c) ^ n * ‖ℏ‖ ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxn : x ∈ shrinkingDomain U₀ d n n := by simpa [shrinkingDomain_n] using hx
  have hdiff_n := (approxSol_diff_and_bound hU₀ hd hU₀d hr₀ hρ hρR hC hM hc hMc hc_rho
    hlam_diff hlam_ne hlam_bd hG_ser hG_gev hn n le_rfl).1
  have hbd_n := (approxSol_diff_and_bound hU₀ hd hU₀d hr₀ hρ hρR hC hM hc hMc hc_rho
    hlam_diff hlam_ne hlam_bd hG_ser hG_gev hn n le_rfl).2
  have htaylor_n := approxSol_taylor_coeff hU hU₀ hd hU₀d hr₀ hR hρ hρR hC hM hc hMc hc_rho
    hlam_diff hlam_ne hlam_bd hG_ser hG_gev hg_ser hn n le_rfl x hxn
  let φ : ℂ → Fin N → ℂ := approxSol G_ser lam n n x
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 (c / n)) :=
    hdiff_n.comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun z hz ↦ ⟨hxn, hz⟩
  have hcoeff_bd (r_z : ℝ) (hr_z : 0 < r_z) (hr_lt : r_z < c / n) (m : ℕ) :
      ‖(m.factorial : ℂ)⁻¹ • iteratedDeriv m φ 0‖ ≤ ρ / r_z ^ m := by
    have hcb : Metric.closedBall (0 : ℂ) r_z ⊆ Metric.ball 0 (c / n) :=
      Metric.closedBall_subset_ball hr_lt
    have hcauchy := (hφ_diff.mono hcb).circleIntegral_one_div_sub_center_pow_smul hr_z m
    have hcirc : ‖∮ w in C((0 : ℂ), r_z), (1 / (w - 0) ^ (m + 1)) • φ w‖ ≤
        2 * Real.pi * r_z * (ρ / r_z ^ (m + 1)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr_z.le fun w hw ↦ ?_
      have hw_norm : ‖w - 0‖ = r_z := by simpa [dist_eq_norm] using hw
      rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hbd_n x hxn w (hcb (Metric.sphere_subset_closedBall hw)))
        (by positivity)
    have hnorm_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I / (m.factorial : ℂ)) • iteratedDeriv m φ 0‖ =
        (2 * Real.pi) * ‖(m.factorial : ℂ)⁻¹ • iteratedDeriv m φ 0‖ := by
      rw [norm_smul, norm_smul, norm_inv, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_natCast]
      ring
    rw [hcauchy, hnorm_lhs] at hcirc
    have hrhs_eq : 2 * Real.pi * r_z * (ρ / r_z ^ (m + 1)) = (2 * Real.pi) * (ρ / r_z ^ m) := by
      rw [pow_succ']; field_simp [hr_z.ne', Real.two_pi_pos.ne']
    rw [hrhs_eq] at hcirc
    exact le_of_mul_le_mul_left hcirc Real.two_pi_pos
  let r_seq : ℕ → ℝ := fun q ↦ (1 - 1 / ((q + 3 : ℕ) : ℝ)) * (c / n)
  have hr_seq_ge (q : ℕ) : c / (2 * n) < r_seq q := by
    have hq : (3 : ℝ) ≤ ((q + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 q
    have h1 : (1 / 2 : ℝ) < 1 - 1 / ((q + 3 : ℕ) : ℝ) := by
      have : 1 / ((q + 3 : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq
      linarith
    have hc_pos : 0 < c / n := div_pos hc hn_pos
    calc c / (2 * n) = (1 / 2 : ℝ) * (c / n) := by ring
      _ < (1 - 1 / ((q + 3 : ℕ) : ℝ)) * (c / n) := mul_lt_mul_of_pos_right h1 hc_pos
  have hr_seq_lt (q : ℕ) : r_seq q < c / n := by
    have hq_pos : (0 : ℝ) < ((q + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1 : 1 - 1 / ((q + 3 : ℕ) : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hq_pos)
    simpa [r_seq] using mul_lt_mul_of_pos_right h1 (div_pos hc hn_pos)
  have hr_seq_tendsto : Tendsto r_seq atTop (𝓝 (c / n)) := by
    have ht : Tendsto (fun q : ℕ ↦ (1 : ℝ) - 1 / ((q + 3 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)))
    rw [sub_zero] at ht
    simpa [r_seq] using ht.mul_const (c / n)
  have hgn_bd : ‖g_ser n x‖ ≤ ρ * ((n : ℝ) / c) ^ n := by
    have hle : ∀ q : ℕ, ‖g_ser n x‖ ≤ ρ / (r_seq q) ^ n := fun q ↦ by
      rw [← htaylor_n n le_rfl]
      exact hcoeff_bd (r_seq q) (lt_trans (by positivity) (hr_seq_ge q)) (hr_seq_lt q) n
    have hlim : Tendsto (fun q : ℕ ↦ ρ / (r_seq q) ^ n) atTop (𝓝 (ρ / (c / n) ^ n)) :=
      tendsto_const_nhds.div (hr_seq_tendsto.pow n) (pow_ne_zero n (div_pos hc hn_pos).ne')
    have hres := ge_of_tendsto hlim (Eventually.of_forall hle)
    refine hres.trans_eq ?_
    rw [div_pow, div_pow, div_eq_mul_inv, inv_div]
  refine ⟨hgn_bd, fun ℏ hℏ ↦ ?_⟩
  have hℏ_ball : ℏ ∈ Metric.ball (0 : ℂ) (c / n) := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖ℏ‖ ≤ c / (2 * n) := hℏ
      _ < c / n := div_lt_div_of_pos_left hc hn_pos (by linarith)
  have htay : HasSum (fun m : ℕ ↦ ℏ ^ m • ((m.factorial : ℂ)⁻¹ • iteratedDeriv m φ 0)) (φ ℏ) := by
    have ht := Complex.hasSum_taylorSeries_on_ball hφ_diff hℏ_ball
    simp only [sub_zero] at ht
    exact ht.congr_fun fun m ↦ smul_comm _ _ _
  have htay_tail :
      HasSum (fun m : ℕ ↦ ℏ ^ (n + m) • (((n + m).factorial : ℂ)⁻¹ • iteratedDeriv (n + m) φ 0))
        (φ ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x) := by
    have hpre : ∑ k ∈ range n, ℏ ^ k • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k φ 0) =
        ∑ k ∈ range n, ℏ ^ k • g_ser k x :=
      sum_congr rfl fun k hk ↦ by rw [htaylor_n k (Finset.mem_range.mp hk).le]
    rw [← hpre]
    exact ((hasSum_nat_add_iff' n).mpr htay).congr_fun fun m ↦ by simp only [add_comm n m]
  have hrem_q (q : ℕ) :
      ‖φ ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖ ≤
        ρ * (‖ℏ‖ / r_seq q) ^ n / (1 - ‖ℏ‖ / r_seq q) := by
    have hr_pos_q : 0 < r_seq q := lt_trans (by positivity) (hr_seq_ge q)
    have hratio_lt : ‖ℏ‖ / r_seq q < 1 := (div_lt_one hr_pos_q).mpr (hℏ.trans_lt (hr_seq_ge q))
    have hgeom : HasSum (fun m : ℕ ↦ (ρ * (‖ℏ‖ / r_seq q) ^ n) * (‖ℏ‖ / r_seq q) ^ m)
        (ρ * (‖ℏ‖ / r_seq q) ^ n / (1 - ‖ℏ‖ / r_seq q)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (by positivity) hratio_lt).mul_left
        (ρ * (‖ℏ‖ / r_seq q) ^ n)
    have hterm_le (m : ℕ) :
        ‖ℏ ^ (n + m) • (((n + m).factorial : ℂ)⁻¹ • iteratedDeriv (n + m) φ 0)‖ ≤
          (ρ * (‖ℏ‖ / r_seq q) ^ n) * (‖ℏ‖ / r_seq q) ^ m := by
      rw [norm_smul, norm_pow]
      calc ‖ℏ‖ ^ (n + m) * ‖((n + m).factorial : ℂ)⁻¹ • iteratedDeriv (n + m) φ 0‖
          ≤ ‖ℏ‖ ^ (n + m) * (ρ / r_seq q ^ (n + m)) :=
            mul_le_mul_of_nonneg_left (hcoeff_bd (r_seq q) hr_pos_q (hr_seq_lt q) (n + m))
              (pow_nonneg (norm_nonneg _) _)
        _ = (ρ * (‖ℏ‖ / r_seq q) ^ n) * (‖ℏ‖ / r_seq q) ^ m := by
            rw [div_pow, div_pow, pow_add, pow_add]; ring
    exact htay_tail.norm_le_of_bounded hgeom hterm_le
  have hratio_lim : ‖ℏ‖ / (c / n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (div_pos hc hn_pos)]
    exact hℏ.trans_eq (by ring)
  have hden_pos : 0 < 1 - ‖ℏ‖ / (c / n) := by linarith
  have hlim : Tendsto (fun q : ℕ ↦ ρ * (‖ℏ‖ / r_seq q) ^ n / (1 - ‖ℏ‖ / r_seq q)) atTop
      (𝓝 (ρ * (‖ℏ‖ / (c / n)) ^ n / (1 - ‖ℏ‖ / (c / n)))) :=
    ((tendsto_const_nhds.mul ((tendsto_const_nhds.div hr_seq_tendsto
      (div_pos hc hn_pos).ne').pow n)).div (tendsto_const_nhds.sub
        (tendsto_const_nhds.div hr_seq_tendsto (div_pos hc hn_pos).ne')) hden_pos.ne')
  have hres := ge_of_tendsto hlim (Eventually.of_forall hrem_q)
  calc ‖φ ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖
      ≤ ρ * (‖ℏ‖ / (c / n)) ^ n / (1 - ‖ℏ‖ / (c / n)) := hres
    _ ≤ ρ * (‖ℏ‖ / (c / n)) ^ n / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2 * ρ * ((n : ℝ) / c) ^ n * ‖ℏ‖ ^ n := by
        rw [div_pow, div_pow, div_pow]; field_simp [hc.ne', hn_pos.ne']

private lemma norm_sol_sub_approxSol_le {N : ℕ} {U U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    {d θ r₀ R ρ C M c A_lam L : ℝ} (hd : 0 < d) (hU₀d : ∀ x ∈ U₀, Metric.closedBall x d ⊆ U)
    (hρ : 0 < ρ) (hρR : ρ < R) (hC : 0 < C) (hM : 0 < M)
    (hc : 0 < c) (hMc : M * c ≤ 1 / 2) (hc_rho : c * ((2 * A_lam / d) * ρ + 4 * C) ≤ ρ)
    (hc_AL : c * (2 * A_lam / d + L) ≤ 1 / 2) (hA_lam : 0 ≤ A_lam) (hL : 0 < L)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0) (hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ A_lam)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    (hG_lip : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) - G_an (x, ℏ, y₂)‖ ≤ L * ‖y₁ - y₂‖)
    {g : ℂ → ℂ → Fin N → ℂ}
    (hg_diff : DifferentiableOn ℂ (Function.uncurry g) (U ×ˢ Asymptotics.borelDisc θ r₀))
    (hg_bd : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀, ‖g x ℏ‖ ≤ ρ)
    (hg_pde : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀, ∀ i : Fin N,
      ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i)
    {n : ℕ} (hn : 0 < n) (hr₀ : 0 < r₀) {ℏ : ℂ} (hh : ℏ ∈ Asymptotics.borelDisc θ r₀)
    (hℏ : ‖ℏ‖ ≤ c / (2 * n)) {x : ℂ} (hx : x ∈ U₀) :
    ‖g x ℏ - approxSol G_ser lam n n x ℏ‖ ≤
      ρ * ((2 * A_lam / d + L) * (n : ℝ) * ‖ℏ‖) ^ n +
        2 * C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh_ball : ℏ ∈ Metric.ball (0 : ℂ) (c / n) := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖ℏ‖ ≤ c / (2 * n) := hℏ
      _ < c / n := div_lt_div_of_pos_left hc hn_pos (by linarith)
  let A : ℝ := 2 * A_lam / d
  let q : ℝ := (A * n + L) * ‖ℏ‖
  let δ : ℝ := C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ (n + 1)
  let B : ℕ → ℝ := Nat.rec ρ (fun _ b ↦ q * b + δ)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hB_nonneg (k : ℕ) : 0 ≤ B k := by
    induction k with
    | zero => exact hρ.le
    | succ k ih => exact add_nonneg (mul_nonneg hq0 ih) hδ0
  have hB_bound (j : ℕ) (hjn : j ≤ n) :
      ∀ u ∈ shrinkingDomain U₀ d n j, ‖g u ℏ - approxSol G_ser lam n j u ℏ‖ ≤ B j := by
    induction j with
    | zero =>
      intro u hu
      have huU : u ∈ U := shrinkingDomain_subset hd.le hU₀d n 0 hu
      rw [show approxSol G_ser lam n 0 u ℏ = 0 from rfl, sub_zero]
      exact hg_bd u huU ℏ hh
    | succ j ih =>
      have hj_lt : j < n := hjn
      have hDj_open : IsOpen (shrinkingDomain U₀ d n j) := isOpen_shrinkingDomain hU₀ d n j
      have hsub_j : shrinkingDomain U₀ d n (j + 1) ⊆ shrinkingDomain U₀ d n j :=
        shrinkingDomain_mono hd n j
      have hsub_jU : shrinkingDomain U₀ d n j ⊆ U := shrinkingDomain_subset hd.le hU₀d n j
      have hsub_U : shrinkingDomain U₀ d n (j + 1) ⊆ U :=
        shrinkingDomain_subset hd.le hU₀d n (j + 1)
      obtain ⟨hu_diff, hu_bd⟩ := approxSol_diff_and_bound hU₀ hd hU₀d hr₀ hρ hρR hC hM hc hMc
        hc_rho hlam_diff hlam_ne hlam_bd hG_ser hG_gev hn j hj_lt.le
      have hg_slice : DifferentiableOn ℂ (fun w ↦ g w ℏ) (shrinkingDomain U₀ d n j) :=
        hg_diff.comp (differentiableOn_id.prodMk (differentiableOn_const ℏ))
          fun w hw ↦ ⟨hsub_jU hw, hh⟩
      have hu_slice : DifferentiableOn ℂ (fun w ↦ approxSol G_ser lam n j w ℏ)
          (shrinkingDomain U₀ d n j) :=
        hu_diff.comp (differentiableOn_id.prodMk (differentiableOn_const ℏ))
          fun w hw ↦ ⟨hw, hh_ball⟩
      let v : ℂ → Fin N → ℂ := fun w ↦ g w ℏ - approxSol G_ser lam n j w ℏ
      have hv_diff : DifferentiableOn ℂ v (shrinkingDomain U₀ d n j) := hg_slice.sub hu_slice
      intro u hu
      rw [pi_norm_le_iff_of_nonneg (hB_nonneg (j + 1))]
      intro i
      have huU : u ∈ U := hsub_U hu
      have huj : u ∈ shrinkingDomain U₀ d n j := hsub_j hu
      have hg_u : DifferentiableAt ℂ (fun w ↦ g w ℏ i) u :=
        ((differentiableOn_pi.mp hg_slice) i).differentiableAt (hDj_open.mem_nhds huj)
      have hu_u : DifferentiableAt ℂ (fun w ↦ approxSol G_ser lam n j w ℏ i) u :=
        ((differentiableOn_pi.mp hu_slice) i).differentiableAt (hDj_open.mem_nhds huj)
      have hpde_u : g u ℏ i =
          ℏ * (lam i u)⁻¹ * deriv (fun w ↦ g w ℏ i) u - ℏ * G_an (u, ℏ, g u ℏ) i :=
        eq_sub_of_add_eq (hg_pde u huU ℏ hh i).symm
      let t₁ : ℂ := ℏ * ((lam i u)⁻¹ * deriv (fun w ↦ v w i) u)
      let t₂ : ℂ :=
        ℏ * (G_an (u, ℏ, g u ℏ) i - G_an (u, ℏ, approxSol G_ser lam n j u ℏ) i)
      let t₃ : ℂ := ℏ * (G_an (u, ℏ, approxSol G_ser lam n j u ℏ) i -
        (∑ k ∈ range n, ℏ ^ k • G_ser k (u, approxSol G_ser lam n j u ℏ)) i)
      have hdiff_eq : (g u ℏ - approxSol G_ser lam n (j + 1) u ℏ) i = t₁ - t₂ - t₃ := by
        have hv_der : deriv (fun w ↦ v w i) u =
            deriv (fun w ↦ g w ℏ i) u - deriv (fun w ↦ approxSol G_ser lam n j w ℏ i) u :=
          deriv_sub hg_u hu_u
        simp only [Pi.sub_apply, approxSol, t₁, t₂, t₃]
        rw [hpde_u, hv_der]
        ring
      have h1 : ‖t₁‖ ≤ A * (n : ℝ) * ‖ℏ‖ * B j := by
        have hder := norm_inv_mul_deriv_le_of_mem_shrinkingDomain hd hj_lt
          (fun i' w hw ↦ hlam_bd i' w (hsub_U hw)) hv_diff (ih hj_lt.le) hu i
        dsimp [t₁]; rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hder (norm_nonneg ℏ)).trans_eq (by ring)
      have h2 : ‖t₂‖ ≤ L * ‖ℏ‖ * B j := by
        have hg_cb : g u ℏ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_bd u huU ℏ hh
        have hu_cb : approxSol G_ser lam n j u ℏ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu_bd u huj ℏ hh_ball
        have hlip := (norm_le_pi_norm _ i).trans (hG_lip u huU ℏ hh (g u ℏ) hg_cb
          (approxSol G_ser lam n j u ℏ) hu_cb)
        have hlip' := hlip.trans (mul_le_mul_of_nonneg_left (ih hj_lt.le u huj) hL.le)
        dsimp [t₂]; rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hlip' (norm_nonneg ℏ)).trans_eq (by ring)
      have h3 : ‖t₃‖ ≤ δ := by
        have hu_ball : approxSol G_ser lam n j u ℏ ∈ Metric.ball (0 : Fin N → ℂ) R :=
          Metric.mem_ball.mpr (by
            simpa [dist_zero_right] using (hu_bd u huj ℏ hh_ball).trans_lt hρR)
        have hgev := (norm_le_pi_norm _ i).trans (hG_gev n u huU ℏ hh
          (approxSol G_ser lam n j u ℏ) hu_ball)
        dsimp [t₃]; rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hgev (norm_nonneg ℏ)).trans_eq
          (by dsimp [δ]; rw [pow_succ']; ring)
      rw [hdiff_eq]
      calc ‖t₁ - t₂ - t₃‖ ≤ ‖t₁ - t₂‖ + ‖t₃‖ := norm_sub_le _ _
        _ ≤ (‖t₁‖ + ‖t₂‖) + ‖t₃‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (A * (n : ℝ) * ‖ℏ‖ * B j + L * ‖ℏ‖ * B j) + δ := add_le_add (add_le_add h1 h2) h3
        _ = B (j + 1) := by dsimp [B, q]; ring
  have hxn : x ∈ shrinkingDomain U₀ d n n := by simpa [shrinkingDomain_n] using hx
  have hqn : q ≤ (A + L) * (n : ℝ) * ‖ℏ‖ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hLn : L ≤ L * (n : ℝ) := le_mul_of_one_le_right hL.le hn1
    dsimp [q]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ℏ)
  have hq_half : q ≤ 1 / 2 := by
    calc q ≤ (A + L) * (n : ℝ) * ‖ℏ‖ := hqn
      _ ≤ (A + L) * (n : ℝ) * (c / (2 * n)) := mul_le_mul_of_nonneg_left hℏ (by positivity)
      _ = (c * (A + L)) / 2 := by field_simp [hn_pos.ne']
      _ ≤ (1 / 2) / 2 := div_le_div_of_nonneg_right hc_AL (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hB_unroll (j : ℕ) :
      B j ≤ ((A + L) * (n : ℝ) * ‖ℏ‖) ^ j * ρ + (∑ k ∈ range j, (1 / 2 : ℝ) ^ k) * δ := by
    induction j with
    | zero => simp [B]
    | succ j ih =>
      have hB_j := hB_nonneg j
      calc B (j + 1) = q * B j + δ := rfl
        _ ≤ q * (((A + L) * (n : ℝ) * ‖ℏ‖) ^ j * ρ +
              (∑ k ∈ range j, (1 / 2 : ℝ) ^ k) * δ) + δ :=
            add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl
        _ = q * (((A + L) * (n : ℝ) * ‖ℏ‖) ^ j * ρ) +
              (q * ∑ k ∈ range j, (1 / 2 : ℝ) ^ k + 1) * δ := by ring
        _ ≤ ((A + L) * (n : ℝ) * ‖ℏ‖) * (((A + L) * (n : ℝ) * ‖ℏ‖) ^ j * ρ) +
              ((1 / 2 : ℝ) * ∑ k ∈ range j, (1 / 2 : ℝ) ^ k + 1) * δ := by gcongr
        _ = ((A + L) * (n : ℝ) * ‖ℏ‖) ^ (j + 1) * ρ +
              (∑ k ∈ range (j + 1), (1 / 2 : ℝ) ^ k) * δ := by
            rw [pow_succ', mul_assoc, sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, pow_succ']; ring
  have hgeom : ∑ k ∈ range n, (1 / 2 : ℝ) ^ k ≤ 2 := sum_half_pow_le n
  calc ‖g x ℏ - approxSol G_ser lam n n x ℏ‖
      ≤ B n := hB_bound n le_rfl x hxn
    _ ≤ ((A + L) * (n : ℝ) * ‖ℏ‖) ^ n * ρ + (∑ k ∈ range n, (1 / 2 : ℝ) ^ k) * δ := hB_unroll n
    _ ≤ ((A + L) * (n : ℝ) * ‖ℏ‖) ^ n * ρ + 2 * δ := by gcongr
    _ = ρ * ((2 * A_lam / d + L) * (n : ℝ) * ‖ℏ‖) ^ n +
          2 * C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ (n + 1) := by dsimp [A, δ]; ring

/-- **Step 2 (Shrinking-domain uniform Gevrey-1 estimate, Lipschitz form)** (`project.tex:630-712`):
given a bounded holomorphic solution `g` of a normalised system on `U ×ˢ borelDisc θ r₀` whose
nonlinear remainder `G_an` admits a uniform Gevrey-$1$ expansion `G_ser` on
`U ×ˢ borelDisc θ r₀ ×ˢ ball 0 R` and is uniformly `L`-Lipschitz on `closedBall 0 ρ` (`ρ < R`),
`g` admits the recursive formal solution `normalisedFormalCoeff G_ser lam` as a uniform Gevrey-$1$
asymptotic expansion on `U₀ ×ˢ borelDisc θ r₀` for any open `U₀` whose closed `d`-neighbourhood
lies in `U`, and the formal coefficients satisfy a uniform factorial bound on `U₀`. -/
theorem hasUniformGevrey1Param_of_normalised_bounded_solution_of_lipschitz {N : ℕ}
    {U U₀ : Set ℂ} (hU : IsOpen U) (hU₀ : IsOpen U₀) {d θ r₀ R ρ C M A_lam L : ℝ}
    (hd : 0 < d) (hU₀d : ∀ x ∈ U₀, Metric.closedBall x d ⊆ U)
    (hr₀ : 0 < r₀) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R)
    (hC : 0 < C) (hM : 0 < M) (hA_lam : 0 < A_lam) (hL : 0 < L)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0) (hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ A_lam)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    (hG_lip : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) - G_an (x, ℏ, y₂)‖ ≤ L * ‖y₁ - y₂‖)
    {g : ℂ → ℂ → Fin N → ℂ}
    (hg_diff : DifferentiableOn ℂ (Function.uncurry g) (U ×ˢ Asymptotics.borelDisc θ r₀))
    (hg_bd : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀, ‖g x ℏ‖ ≤ ρ)
    (hg_pde : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀, ∀ i : Fin N,
      ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i) :
    HasUniformGevrey1Param U₀ (Asymptotics.borelDisc θ r₀) g
        (normalisedFormalCoeff G_ser lam) ∧
      ∃ C_c > (0 : ℝ), ∃ M_c > (0 : ℝ), ∀ k : ℕ, ∀ x ∈ U₀,
        ‖normalisedFormalCoeff G_ser lam k x‖ ≤ C_c * M_c ^ k * (k.factorial : ℝ) := by
  let g_ser := normalisedFormalCoeff G_ser lam
  have hg_ser : IsFormalSolution U (Metric.ball (0 : Fin N → ℂ) R)
      (normalisedFormalSystem G_ser lam) g_ser :=
    isFormalSolution_normalisedFormalCoeff hU hR hlam_diff hlam_ne hG_ser
  let A : ℝ := 2 * A_lam / d
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let c : ℝ := min (1 / (2 * M)) (min (ρ / (A * ρ + 4 * C)) (1 / (2 * (A + L))))
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hMc : M * c ≤ 1 / 2 := by
    calc M * c ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  have hc_rho : c * ((2 * A_lam / d) * ρ + 4 * C) ≤ ρ := by
    calc c * (A * ρ + 4 * C)
        ≤ (ρ / (A * ρ + 4 * C)) * (A * ρ + 4 * C) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      _ = ρ := by field_simp [show (A * ρ + 4 * C : ℝ) ≠ 0 by positivity]
  have hc_AL : c * (2 * A_lam / d + L) ≤ 1 / 2 := by
    calc c * (A + L)
        ≤ (1 / (2 * (A + L))) * (A + L) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = 1 / 2 := by field_simp [show (A + L : ℝ) ≠ 0 by positivity]
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hcoeff_bd (k : ℕ) {x : ℂ} (hx : x ∈ U₀) :
      ‖g_ser k x‖ ≤ ρ * (Real.exp 1 / c) ^ k * (k.factorial : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show g_ser 0 x = 0 from normalisedFormalCoeff_zero G_ser lam x, norm_zero]
      positivity
    · have hk_bd := (norm_approxSol_cauchy_bounds hU hU₀ hd hU₀d hr₀ hR hρ hρR hC hM hc hMc
        hc_rho hlam_diff hlam_ne hlam_bd hG_ser hG_gev hg_ser hk hx).1
      have hpow_fac := pow_self_le_exp_one_pow_mul_factorial k
      calc ‖g_ser k x‖ ≤ ρ * ((k : ℝ) / c) ^ k := hk_bd
        _ = ρ * ((k : ℝ) ^ k / c ^ k) := by rw [div_pow]
        _ ≤ ρ * ((Real.exp 1 ^ k * (k.factorial : ℝ)) / c ^ k) := by gcongr
        _ = ρ * (Real.exp 1 / c) ^ k * (k.factorial : ℝ) := by rw [div_pow]; ring
  let C_g : ℝ := 3 * ρ + 2 * C * r₀
  let M_g : ℝ := 2 * Real.exp 1 / c
  have hAL_le_Mg : (2 * A_lam / d + L) * Real.exp 1 ≤ M_g := by
    have hAL_le : A + L ≤ 2 / c :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hc_AL.trans (by norm_num))
    calc (2 * A_lam / d + L) * Real.exp 1 = (A + L) * Real.exp 1 := rfl
      _ ≤ (2 / c) * Real.exp 1 := mul_le_mul_of_nonneg_right hAL_le (Real.exp_pos _).le
      _ = M_g := by dsimp [M_g]; ring
  have hM_le_Mg : M ≤ M_g := by
    have hM_le : M ≤ 2 / c := (le_div_iff₀ hc).mpr (hMc.trans (by norm_num))
    calc M ≤ 2 * 1 / c := by linarith
      _ ≤ 2 * Real.exp 1 / c := by gcongr
  have hEc_le_Mg : Real.exp 1 / c ≤ M_g := by
    calc Real.exp 1 / c = 1 * Real.exp 1 / c := by ring
      _ ≤ 2 * Real.exp 1 / c := by gcongr; norm_num
  refine ⟨?_, ρ, hρ, Real.exp 1 / c, by positivity, fun k x hx ↦ hcoeff_bd k hx⟩
  rw [hasUniformGevrey1Param_iff]
  refine ⟨C_g, by dsimp [C_g]; positivity, M_g, by dsimp [M_g]; positivity, fun n x hx ℏ hh ↦ ?_⟩
  have hxU : x ∈ U := hU₀d x hx (Metric.mem_closedBall_self hd.le)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one]
    exact (hg_bd x hxU ℏ hh).trans (by dsimp [C_g]; linarith [mul_pos hC hr₀])
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_n := pow_self_le_exp_one_pow_mul_factorial n
    by_cases hℏ_le : ‖ℏ‖ ≤ c / (2 * n)
    · have h1 := norm_sol_sub_approxSol_le hU₀ hd hU₀d hρ hρR hC hM hc hMc hc_rho hc_AL
        hA_lam.le hL hlam_diff hlam_ne hlam_bd hG_ser hG_gev hG_lip hg_diff hg_bd hg_pde hn hr₀
        hh hℏ_le hx
      have h2 := (norm_approxSol_cauchy_bounds hU hU₀ hd hU₀d hr₀ hR hρ hρR hC hM hc hMc hc_rho
        hlam_diff hlam_ne hlam_bd hG_ser hG_gev hg_ser hn hx).2 ℏ hℏ_le
      have htri : ‖g x ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖ ≤
          ‖g x ℏ - approxSol G_ser lam n n x ℏ‖ +
            ‖approxSol G_ser lam n n x ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖ := by
        simpa using norm_add_le (g x ℏ - approxSol G_ser lam n n x ℏ)
          (approxSol G_ser lam n n x ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x)
      have hhbar_r0 : ‖ℏ‖ ≤ r₀ := (Asymptotics.norm_lt_of_mem_borelDisc hr₀ hh).le
      have hterm1 : ρ * ((2 * A_lam / d + L) * (n : ℝ) * ‖ℏ‖) ^ n ≤
          ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
        calc ρ * ((2 * A_lam / d + L) * (n : ℝ) * ‖ℏ‖) ^ n
            = ρ * (2 * A_lam / d + L) ^ n * (n : ℝ) ^ n * ‖ℏ‖ ^ n := by rw [mul_pow, mul_pow]; ring
          _ ≤ ρ * (2 * A_lam / d + L) ^ n * (Real.exp 1 ^ n * (n.factorial : ℝ)) * ‖ℏ‖ ^ n := by
              gcongr
          _ = ρ * ((2 * A_lam / d + L) * Real.exp 1) ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
              rw [mul_pow]; ring
          _ ≤ ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by gcongr
      have hterm2 : 2 * C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ (n + 1) ≤
          2 * C * r₀ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
        calc 2 * C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ (n + 1)
            = (2 * C * ‖ℏ‖) * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by rw [pow_succ']; ring
          _ ≤ (2 * C * r₀) * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by gcongr
      have hterm3 : 2 * ρ * ((n : ℝ) / c) ^ n * ‖ℏ‖ ^ n ≤
          2 * ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
        calc 2 * ρ * ((n : ℝ) / c) ^ n * ‖ℏ‖ ^ n
            = 2 * ρ * ((n : ℝ) ^ n / c ^ n) * ‖ℏ‖ ^ n := by rw [div_pow]
          _ ≤ 2 * ρ * ((Real.exp 1 ^ n * (n.factorial : ℝ)) / c ^ n) * ‖ℏ‖ ^ n := by gcongr
          _ = 2 * ρ * (Real.exp 1 / c) ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by rw [div_pow]; ring
          _ ≤ 2 * ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by gcongr
      calc ‖g x ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖
          ≤ (ρ * ((2 * A_lam / d + L) * (n : ℝ) * ‖ℏ‖) ^ n +
                2 * C * M ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ (n + 1)) +
              2 * ρ * ((n : ℝ) / c) ^ n * ‖ℏ‖ ^ n := htri.trans (add_le_add h1 h2)
        _ ≤ (ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n +
                2 * C * r₀ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n) +
              2 * ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = C_g * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by dsimp [C_g]; ring
    · have hℏ_gt : c / (2 * n) < ‖ℏ‖ := lt_of_not_ge hℏ_le
      have hone_le : 1 ≤ (2 * (n : ℝ) / c) * ‖ℏ‖ := by
        have hmul := mul_le_mul_of_nonneg_left hℏ_gt.le (by positivity : 0 ≤ 2 * (n : ℝ) / c)
        exact (by field_simp [hc.ne', hn_pos.ne'] : (2 * (n : ℝ) / c) * (c / (2 * n)) = 1) ▸ hmul
      have hm_pow (m : ℕ) : 1 ≤ (2 / c) ^ m * (n : ℝ) ^ m * ‖ℏ‖ ^ m := by
        refine (one_le_pow₀ (n := m) hone_le).trans_eq ?_; rw [mul_pow, div_pow, mul_pow]; ring
      have hg_term : ‖g x ℏ‖ ≤ ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
        calc ‖g x ℏ‖ ≤ ρ * 1 := by simpa using hg_bd x hxU ℏ hh
          _ ≤ ρ * ((2 / c) ^ n * (n : ℝ) ^ n * ‖ℏ‖ ^ n) :=
              mul_le_mul_of_nonneg_left (hm_pow n) hρ.le
          _ ≤ ρ * ((2 / c) ^ n * (Real.exp 1 ^ n * (n.factorial : ℝ)) * ‖ℏ‖ ^ n) := by gcongr
          _ = ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
            simp only [M_g, div_pow, mul_pow]; ring
      have hsum_term (k : ℕ) (hk : k ∈ range n) :
          ‖ℏ ^ k • g_ser k x‖ ≤
            ρ * (Real.exp 1 / c) ^ n * (2 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
        have hkle : k ≤ n := (Finset.mem_range.mp hk).le
        have hpow_fac := pow_le_exp_one_pow_mul_factorial hkle
        have hcoeff_k := hcoeff_bd k hx
        have he_add : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkle]
        have hc_add : c ^ k * c ^ (n - k) = c ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkle]
        rw [norm_smul, norm_pow]
        calc ‖ℏ‖ ^ k * ‖g_ser k x‖
            ≤ (‖ℏ‖ ^ k * (ρ * (Real.exp 1 / c) ^ k * (k.factorial : ℝ))) * 1 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hcoeff_k (pow_nonneg (norm_nonneg _) _)
          _ ≤ (‖ℏ‖ ^ k * (ρ * (Real.exp 1 / c) ^ k * (k.factorial : ℝ))) *
                ((2 / c) ^ (n - k) * (n : ℝ) ^ (n - k) * ‖ℏ‖ ^ (n - k)) :=
              mul_le_mul_of_nonneg_left (hm_pow (n - k)) (by positivity)
          _ = ρ * (Real.exp 1 / c) ^ k * (2 / c) ^ (n - k) *
                ((n : ℝ) ^ (n - k) * (k.factorial : ℝ)) * (‖ℏ‖ ^ k * ‖ℏ‖ ^ (n - k)) := by ring
          _ ≤ ρ * (Real.exp 1 / c) ^ k * (2 / c) ^ (n - k) *
                (Real.exp 1 ^ (n - k) * (n.factorial : ℝ)) * ‖ℏ‖ ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hkle]; gcongr
          _ = ρ * ((Real.exp 1 ^ k * Real.exp 1 ^ (n - k)) / (c ^ k * c ^ (n - k))) *
                (2 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
              rw [div_pow, div_pow]; ring
          _ = ρ * (Real.exp 1 / c) ^ n * (2 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
              rw [he_add, hc_add, div_pow]
      have hsum_le :
          ‖∑ k ∈ range n, ℏ ^ k • g_ser k x‖ ≤
            2 * ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
        calc ‖∑ k ∈ range n, ℏ ^ k • g_ser k x‖
            ≤ ∑ k ∈ range n, ‖ℏ ^ k • g_ser k x‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ range n,
                ρ * (Real.exp 1 / c) ^ n * (2 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ‖ℏ‖ ^ n :=
              sum_le_sum hsum_term
          _ = (ρ * (Real.exp 1 / c) ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n) *
                ∑ k ∈ range n, (2 : ℝ) ^ (n - k) := by
              rw [Finset.mul_sum]; refine sum_congr rfl fun k _ ↦ ?_; ring
          _ ≤ (ρ * (Real.exp 1 / c) ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n) * (2 * (2 : ℝ) ^ n) := by
              gcongr; exact sum_two_pow_sub_le n
          _ = 2 * ρ * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
              simp only [M_g, div_pow, mul_pow]; ring
      calc ‖g x ℏ - ∑ k ∈ range n, ℏ ^ k • g_ser k x‖
          ≤ ‖g x ℏ‖ + ‖∑ k ∈ range n, ℏ ^ k • g_ser k x‖ := norm_sub_le _ _
        _ ≤ (3 * ρ) * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by linarith
        _ ≤ C_g * M_g ^ n * (n.factorial : ℝ) * ‖ℏ‖ ^ n := by
            gcongr; dsimp [C_g]; linarith [mul_pos hC hr₀]

/-- **Step 2 (Shrinking-domain uniform Gevrey-1 estimate)** (`project.tex:630-712`):
given a bounded holomorphic solution `g` of a normalised system on `U ×ˢ borelDisc θ r₀` whose
holomorphic remainder `G_an` admits a uniform Gevrey-$1$ asymptotic expansion `G_ser` on
`U ×ˢ borelDisc θ r₀ ×ˢ ball 0 R`, `g` admits `normalisedFormalCoeff G_ser lam` as a uniform
Gevrey-$1$ asymptotic expansion on `U₀ ×ˢ borelDisc θ r₀` for any open `U₀` whose closed
`d`-neighbourhood lies in `U`, and the formal coefficients satisfy a uniform factorial bound
on `U₀`. -/
theorem hasUniformGevrey1Param_of_normalised_bounded_solution {N : ℕ}
    {U U₀ : Set ℂ} (hU : IsOpen U) (hU₀ : IsOpen U₀) {d θ r₀ R ρ C M A_lam : ℝ}
    (hd : 0 < d) (hU₀d : ∀ x ∈ U₀, Metric.closedBall x d ⊆ U)
    (hr₀ : 0 < r₀) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R)
    (hC : 0 < C) (hM : 0 < M) (hA_lam : 0 < A_lam)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0) (hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ A_lam)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_diff : DifferentiableOn ℂ G_an
      (U ×ˢ (Asymptotics.borelDisc θ r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {g : ℂ → ℂ → Fin N → ℂ}
    (hg_diff : DifferentiableOn ℂ (Function.uncurry g) (U ×ˢ Asymptotics.borelDisc θ r₀))
    (hg_bd : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀, ‖g x ℏ‖ ≤ ρ)
    (hg_pde : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc θ r₀, ∀ i : Fin N,
      ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i) :
    HasUniformGevrey1Param U₀ (Asymptotics.borelDisc θ r₀) g
        (normalisedFormalCoeff G_ser lam) ∧
      ∃ C_c > (0 : ℝ), ∃ M_c > (0 : ℝ), ∀ k : ℕ, ∀ x ∈ U₀,
        ‖normalisedFormalCoeff G_ser lam k x‖ ≤ C_c * M_c ^ k * (k.factorial : ℝ) := by
  obtain ⟨L, hL, hG_lip⟩ := exists_lipschitz_of_differentiableOn_ball hρR hG_diff
    fun ⟨x, ℏ, y⟩ ⟨hx, hh, hy⟩ ↦ by simpa using hG_gev 0 x hx ℏ hh y hy
  exact hasUniformGevrey1Param_of_normalised_bounded_solution_of_lipschitz hU hU₀ hd hU₀d hr₀ hR
    hρ hρR hC hM hA_lam hL hlam_diff hlam_ne hlam_bd hG_ser hG_gev hG_lip hg_diff hg_bd hg_pde

end Step2Main

section NonVacuityWitness

/-- Concrete non-vacuity witness for Step 2 on a nontrivial nonlinear normalised system
(`λ(x) = 1 + x / 4`, quadratic nonlinearity `(y 0)^2`, `U₀ = ball 0 1 ⊆ U = ball 0 2`,
`g(x, ℏ) = ℏ * x / 16`). -/
theorem nonvacuity_nonlinear_normalised_localGevrey :
    let U : Set ℂ := Metric.ball (0 : ℂ) 2
    let U₀ : Set ℂ := Metric.ball (0 : ℂ) 1
    let lam : Fin 1 → ℂ → ℂ := fun _ x ↦ 1 + x / 4
    let G_ser : ℕ → ℂ × (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun k p _ ↦
      match k with
      | 0 => p.2 0 ^ 2 - p.1 / 16
      | 1 => (1 + p.1 / 4)⁻¹ / 16
      | 2 => -(p.1 / 16) ^ 2
      | _ + 3 => 0
    let G_an : ℂ × ℂ × (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun p i ↦
      G_ser 0 (p.1, p.2.2) i + p.2.1 * G_ser 1 (p.1, p.2.2) i + p.2.1 ^ 2 * G_ser 2 (p.1, p.2.2) i
    let g : ℂ → ℂ → Fin 1 → ℂ := fun x ℏ _ ↦ ℏ * x / 16
    (∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2), ∀ i : Fin 1,
        ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i) ∧
      HasUniformGevrey1Param U₀ (Asymptotics.borelDisc 0 (1 / 2)) g
        (normalisedFormalCoeff G_ser lam) ∧
      (∃ C_c > (0 : ℝ), ∃ M_c > (0 : ℝ), ∀ k : ℕ, ∀ x ∈ U₀,
        ‖normalisedFormalCoeff G_ser lam k x‖ ≤ C_c * M_c ^ k * (k.factorial : ℝ)) ∧
      normalisedFormalCoeff G_ser lam 1 (1 / 2) 0 = (1 : ℂ) / 32 ∧
      G_ser 0 (0, fun _ ↦ 1) 0 ≠ 2 * G_ser 0 (0, fun _ ↦ 1 / 2) 0 := by
  intro U U₀ lam G_ser G_an g
  have hU : IsOpen U := Metric.isOpen_ball; have hU₀ : IsOpen U₀ := Metric.isOpen_ball
  have hU₀d : ∀ x ∈ U₀, Metric.closedBall x (1 / 2) ⊆ U := fun x hx y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢; rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have htr := norm_add_le (y - x) x; rw [sub_add_cancel] at htr; linarith
  have hlam_lower : ∀ x ∈ U, (1 / 2 : ℝ) < ‖1 + x / 4‖ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx4 : ‖x / 4‖ < 1 / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have h1 := norm_sub_le (1 + x / 4) (x / 4); rw [add_sub_cancel_right, norm_one] at h1; linarith
  have hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U := fun _ ↦
    (differentiable_const (1 : ℂ) |>.add (differentiable_id.div_const 4)).differentiableOn
  have hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0 := fun _ x hx h0 ↦ by
    have hgt := hlam_lower x hx; change 1 + x / 4 = 0 at h0; rw [h0, norm_zero] at hgt; linarith
  have hlam_bd : ∀ i, ∀ x ∈ U, ‖(lam i x)⁻¹‖ ≤ (2 : ℝ) := fun _ x hx ↦ by
    change ‖(1 + x / 4)⁻¹‖ ≤ 2; rw [norm_inv]
    exact (inv_anti₀ (by norm_num) (hlam_lower x hx).le).trans_eq (by norm_num)
  have hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin 1 → ℂ) 1) := by
    let S : Set (ℂ × (Fin 1 → ℂ)) := U ×ˢ Metric.ball (0 : Fin 1 → ℂ) 1
    have hfst : DifferentiableOn ℂ (fun p : ℂ × (Fin 1 → ℂ) ↦ p.1) S := differentiableOn_fst
    have hsnd0 : DifferentiableOn ℂ (fun p : ℂ × (Fin 1 → ℂ) ↦ p.2 0) S :=
      (differentiableOn_pi.mp differentiableOn_snd) 0
    intro k; refine differentiableOn_pi.mpr fun _ ↦ ?_
    rcases k with _ | _ | _ | k
    · change DifferentiableOn ℂ (fun p : ℂ × (Fin 1 → ℂ) ↦ p.2 0 ^ 2 - p.1 / (16 : ℂ)) S
      simp only [div_eq_mul_inv]
      exact (hsnd0.pow 2).sub (hfst.mul (differentiableOn_const (16 : ℂ)⁻¹))
    · change DifferentiableOn ℂ (fun p : ℂ × (Fin 1 → ℂ) ↦ (1 + p.1 / (4 : ℂ))⁻¹ / (16 : ℂ)) S
      simp only [div_eq_mul_inv]
      exact (((differentiableOn_const (1 : ℂ)).add
        (hfst.mul (differentiableOn_const (4 : ℂ)⁻¹))).inv fun p hp ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, ← div_eq_mul_inv]; exact hlam_ne 0 p.1 hp.1).mul
        (differentiableOn_const (16 : ℂ)⁻¹)
    · change DifferentiableOn ℂ (fun p : ℂ × (Fin 1 → ℂ) ↦ -(p.1 / (16 : ℂ)) ^ 2) S
      simp only [div_eq_mul_inv]
      exact ((hfst.mul (differentiableOn_const (16 : ℂ)⁻¹)).pow 2).neg
    · exact differentiableOn_const (0 : ℂ)
  have hG_diff : DifferentiableOn ℂ G_an
      (U ×ˢ (Asymptotics.borelDisc 0 (1 / 2) ×ˢ Metric.ball (0 : Fin 1 → ℂ) 1)) := by
    let S3 := U ×ˢ (Asymptotics.borelDisc 0 (1 / 2) ×ˢ Metric.ball (0 : Fin 1 → ℂ) 1)
    let projXY : ℂ × ℂ × (Fin 1 → ℂ) → ℂ × (Fin 1 → ℂ) := fun p ↦ (p.1, p.2.2)
    have hprojXY : DifferentiableOn ℂ projXY S3 :=
      differentiableOn_fst.prodMk (differentiableOn_snd.comp differentiableOn_snd fun _ hp ↦ hp.2)
    have hmaps : Set.MapsTo projXY S3 (U ×ˢ Metric.ball (0 : Fin 1 → ℂ) 1) :=
      fun p hp ↦ ⟨hp.1, hp.2.2⟩
    have hh : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 1 → ℂ) ↦ p.2.1) S3 :=
      differentiableOn_fst.comp differentiableOn_snd fun _ hp ↦ hp.2
    refine differentiableOn_pi.mpr fun i ↦ ?_
    exact ((differentiableOn_pi.mp ((hG_ser 0).comp hprojXY hmaps)) i |>.add
      (hh.mul ((differentiableOn_pi.mp ((hG_ser 1).comp hprojXY hmaps)) i))).add
      ((hh.pow 2).mul ((differentiableOn_pi.mp ((hG_ser 2).comp hprojXY hmaps)) i))
  have hG_gev : ∀ m : ℕ, ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2),
      ∀ y ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          (4 : ℝ) * (1 : ℝ) ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by
    intro m x hx ℏ hh y hy
    have hx_lt : ‖x‖ < 2 := by simpa [dist_zero_right] using Metric.mem_ball.mp hx
    have hy_lt : ‖y‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hy
    have hℏ_lt : ‖ℏ‖ < 1 / 2 := Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hh
    have hy0 : ‖y 0‖ < 1 := (norm_le_pi_norm y 0).trans_lt hy_lt
    have hb0 : ‖G_ser 0 (x, y)‖ ≤ 2 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have h := norm_sub_le (y 0 ^ 2) (x / 16); rw [norm_pow, norm_div, Complex.norm_ofNat] at h
        nlinarith [norm_nonneg (y 0), norm_nonneg x]
    have hb1 : ‖G_ser 1 (x, y)‖ ≤ 2 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        change ‖(lam 0 x)⁻¹ / (16 : ℂ)‖ ≤
          2; rw [norm_div, Complex.norm_ofNat]; linarith [hlam_bd 0 x hx]
    have hb2 : ‖G_ser 2 (x, y)‖ ≤ 2 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have : ‖-(x / (16 : ℂ)) ^ 2‖ = (‖x‖ / 16) ^ 2 := by
          rw [norm_neg, norm_pow, norm_div, Complex.norm_ofNat]
        nlinarith [norm_nonneg x]
    have hGan_eq : G_an (x, ℏ, y) =
        G_ser 0 (x, y) + ℏ • G_ser 1 (x, y) + ℏ ^ 2 • G_ser 2 (x, y) := by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    rcases m with _ | _ | _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, pow_zero, hGan_eq]
      have h1 := norm_add_le (G_ser 0 (x, y) + ℏ • G_ser 1 (x, y)) (ℏ ^ 2 • G_ser 2 (x, y))
      have h2 := norm_add_le (G_ser 0 (x, y)) (ℏ • G_ser 1 (x, y))
      rw [norm_smul, norm_pow] at h1; rw [norm_smul] at h2
      nlinarith [norm_nonneg ℏ, norm_nonneg (G_ser 1 (x, y)), norm_nonneg (G_ser 2 (x, y))]
    · change ‖G_an (x, ℏ, y) - ∑ k ∈ range 1, ℏ ^ k • G_ser k (x, y)‖ ≤
          (4 : ℝ) * (1 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ) * ‖ℏ‖ ^ 1
      rw [Finset.sum_range_one, pow_zero, one_smul, hGan_eq]
      simp only [pow_one, mul_one, Nat.factorial_one, Nat.cast_one]
      have hsub1 : G_ser 0 (x, y) + ℏ • G_ser 1 (x, y) + ℏ ^ 2 • G_ser 2 (x, y) - G_ser 0 (x, y) =
          ℏ • (G_ser 1 (x, y) + ℏ • G_ser 2 (x, y)) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub1, norm_smul]
      have h1 := norm_add_le (G_ser 1 (x, y)) (ℏ • G_ser 2 (x, y)); rw [norm_smul] at h1
      have hrest : ‖G_ser 1 (x, y) + ℏ • G_ser 2 (x, y)‖ ≤ 4 := by
        nlinarith [norm_nonneg ℏ, norm_nonneg (G_ser 2 (x, y))]
      exact (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans_eq (by ring)
    · change ‖G_an (x, ℏ, y) - ∑ k ∈ range 2, ℏ ^ k • G_ser k (x, y)‖ ≤
          (4 : ℝ) * (1 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * ‖ℏ‖ ^ 2
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one, hGan_eq,
        add_sub_cancel_left, norm_smul, norm_pow]
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [one_pow, mul_one, hfac2]; nlinarith [pow_nonneg (norm_nonneg ℏ) 2]
    · have hsum_eq : ∑ k ∈ range (m + 3), ℏ ^ k • G_ser k (x, y) = G_an (x, ℏ, y) := by
        rw [show m + 3 = 3 + m from Nat.add_comm m 3, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
          pow_one]
        have htail : ∑ k ∈ range m, ℏ ^ (3 + k) • G_ser (3 + k) (x, y) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [Nat.add_comm 3 k]; have hz : G_ser (k + 3) (x, y) = 0 := rfl; rw [hz, smul_zero]
        rw [htail, add_zero, hGan_eq]
      rw [hsum_eq, sub_self, norm_zero]; positivity
  have hg_diff :
      DifferentiableOn ℂ (Function.uncurry g) (U ×ˢ Asymptotics.borelDisc 0 (1 / 2)) := by
    let S2 : Set (ℂ × ℂ) := U ×ˢ Asymptotics.borelDisc 0 (1 / 2)
    refine differentiableOn_pi.mpr fun _ ↦ ?_
    change DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1 / (16 : ℂ)) S2
    simp only [div_eq_mul_inv]
    exact (differentiableOn_snd.mul differentiableOn_fst).mul (differentiableOn_const (16 : ℂ)⁻¹)
  have hg_bd : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2), ‖g x ℏ‖ ≤ (1 / 2 : ℝ) := by
    intro x hx ℏ hh
    have hx_lt : ‖x‖ < 2 := by simpa [dist_zero_right] using Metric.mem_ball.mp hx
    have hℏ_lt : ‖ℏ‖ < 1 / 2 := Asymptotics.norm_lt_of_mem_borelDisc (by norm_num) hh
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have : ‖ℏ * x / 16‖ = ‖ℏ‖ * ‖x‖ / 16 := by rw [norm_div, norm_mul, Complex.norm_ofNat]
      nlinarith [norm_nonneg ℏ, norm_nonneg x]
  have hg_pde : ∀ x ∈ U, ∀ ℏ ∈ Asymptotics.borelDisc 0 (1 / 2), ∀ i : Fin 1,
      ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i := by
    intro x _ ℏ _ i; obtain rfl : i = 0 := Subsingleton.elim i 0
    change ℏ * (1 + x / 4)⁻¹ * deriv (fun u ↦ ℏ * u / 16) x =
      ℏ * x / 16 + ℏ * G_an (x, ℏ, fun _ ↦ ℏ * x / 16) 0
    rw [show deriv (fun u ↦ ℏ * u / 16) x = ℏ / 16 by simp]; simp only [G_an, G_ser]; ring
  obtain ⟨hgev, hcoef⟩ := hasUniformGevrey1Param_of_normalised_bounded_solution hU hU₀
    (by norm_num : (0 : ℝ) < 1 / 2) hU₀d (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    hlam_diff hlam_ne hlam_bd hG_diff hG_ser hG_gev hg_diff hg_bd hg_pde
  refine ⟨hg_pde, hgev, hcoef, ?_, ?_⟩
  · rw [normalisedFormalCoeff_succ, formalComposeCoeff_zero, normalisedFormalCoeff_zero,
      show (fun u ↦ normalisedFormalCoeff G_ser lam 0 u 0) = fun _ ↦ 0 from
        funext fun u ↦ by rw [normalisedFormalCoeff_zero]; rfl, deriv_const, mul_zero, zero_sub]
    change -(0 ^ 2 - ((1 : ℂ) / 2) / 16) = (1 : ℂ) / 32; norm_num
  · change ((1 : ℂ) ^ 2 - 0 / 16) ≠ 2 * ((1 / 2 : ℂ) ^ 2 - 0 / 16); norm_num

end NonVacuityWitness

end Papers.arxiv_2201_04526
