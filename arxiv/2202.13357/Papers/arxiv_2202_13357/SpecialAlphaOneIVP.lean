module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13357.IVPComparison

import PaperLib.Analysis.IntegralEquation.WeaklySingularVolterra
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Section 2.4: Variable-Coefficient Existence and Uniqueness for $\alpha_1 = 1$

Formalizes Section 2.4 (`\label{sec:special}`) of Kopteva and Stynes (`arXiv:2202.13357`, DOI
`10.1007/s10915-022-01936-2`): existence and uniqueness of a $C^1[0, T]$ solution (and
`TimeContLipOn T 1` uniqueness) to the variable-coefficient multiterm fractional initial-value
problem when $\alpha_1 = 1$ and $q_1(t) > 0$ on $[0, T]$, proved via the weakly singular Volterra
integral equation `\eqref{phi1}` for $w'(t)$.

## Main declarations

- `Papers.«arxiv-2202.13357».lem_special`,
  `Papers.«arxiv-2202.13357».lem_special_unique_timeContLipOn`

## Source correspondence & errata

* `MultitermL1_apostV18.tex` (`L367–389`):
  `\ref{lem:special}` and `\eqref{phi1}` (`lem_special`, `lem_special_unique_timeContLipOn`).
* Source discrepancies: In `\eqref{phi1}` (`MultitermL1_apostV18.tex:378`), each Volterra kernel
  term
  $(t - s)^{-\alpha_i} q_i(t) \phi(s)$ omits the normalizing factor $1 / \Gamma(1 - \alpha_i)$
  from `\eqref{CaputoEquiv}`; the proof of `lem_special` uses the exact Volterra equation with
  $1 / \Gamma(1 - \alpha_i)$.
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section SpecialAlphaOne

private lemma contDiff_add_integral_projIcc {T : ℝ} (hT : 0 ≤ T) (c₀ : ℝ) (f : C(Icc 0 T, ℝ)) :
    ContDiff ℝ 1 (fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, f (Set.projIcc 0 T hT s)) ∧
      ∀ t, HasDerivAt (fun r ↦ c₀ + ∫ s in (0 : ℝ)..r, f (Set.projIcc 0 T hT s))
        (f (Set.projIcc 0 T hT t)) t := by
  have hf_cont : Continuous (fun s : ℝ ↦ f (Set.projIcc 0 T hT s)) :=
    f.continuous.comp continuous_projIcc
  have hd : ∀ t, HasDerivAt (fun r ↦ c₀ + ∫ s in (0 : ℝ)..r, f (Set.projIcc 0 T hT s))
      (f (Set.projIcc 0 T hT t)) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).const_add c₀
  exact ⟨contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd t).differentiableAt, hf_cont.congr fun t ↦ (hd t).deriv.symm⟩, hd⟩

private lemma contDiffOn_Icc_eq_integral {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    f r - f 0 = ∫ u in (0 : ℝ)..r, derivWithin f (Icc 0 T) u := by
  have hd_cont : ContinuousOn (derivWithin f (Icc 0 T)) (Icc 0 T) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hf.continuousOn.mono (Icc_subset_Icc_right hr.2)) (fun u hu ↦ ?_)
    ((hd_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
  have hnhds : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_le hr.2)
  rw [derivWithin_of_mem_nhds hnhds]
  exact (((hf u ⟨hu.1.le, hu.2.le.trans hr.2⟩).contDiffAt hnhds).differentiableAt
    one_ne_zero).hasDerivAt

private lemma timeFracDeriv_of_hasDerivAt_projIcc {T γ t : ℝ} (hT : 0 < T)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 1 u (Icc 0 T))
    (ψ : C(Icc 0 T, ℝ)) (hud : ∀ (s : ℝ) (hs : s ∈ Icc 0 T), HasDerivAt u (ψ ⟨s, hs⟩) s)
    (ht : t ∈ Ioc 0 T) :
    timeFracDeriv γ u t = (Real.Gamma (1 - γ))⁻¹ *
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-γ) * ψ (Set.projIcc 0 T hT.le s) := by
  rw [timeFracDeriv_of_ne_one hγ1.ne,
    marchaudCaputoZeroDeriv_eq_caputoDeriv_of_contDiffOn hγ0 hγ1 ht.1
      (hu_cd.mono (Icc_subset_Icc_right ht.2)),
    caputoDeriv_def, riemannLiouvilleIntegral_def,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1.le] at hs
  have hs_cc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [(hud s hs_cc).deriv, Set.projIcc_of_mem hT.le hs_cc, smul_eq_mul,
    show (1 : ℝ) - γ - 1 = -γ by ring]; ring

/-- **Existence and $C^1[0, T]$ uniqueness for $\alpha_1 = 1$ and $q_1(t) > 0$**: when
$\alpha_0 = 1$, $q_0(t) > 0$ on $[0, T]$, and $v, q_i \in C[0, T]$, the variable-coefficient
initial-value problem $(D_t^{\bar\alpha} + \lambda) w = v$, $w(0) = w_0$ has a $C^1[0, T]$
solution, and this solution is unique among $C^1[0, T]$ functions. -/
theorem lem_special {n : ℕ} {T : ℝ} (hT : 0 < T) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 = 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq0_pos : ∀ t ∈ Icc 0 T, 0 < q 0 t)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 T)) (lam w₀ : ℝ) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Icc 0 T) ∧ w 0 = w₀ ∧
      (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) ∧
      (∀ w' : ℝ → ℝ, ContDiffOn ℝ 1 w' (Icc 0 T) → w' 0 = w₀ →
        (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w' t + lam * w' t = v t) →
        EqOn w' w (Icc 0 T)) := by
  let β : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α i.succ) 0
  have hβ0 : ∀ j, 0 ≤ β j := fun j ↦ j.lastCases (by simp [β]) fun i ↦ by
    dsimp only [β]; rw [Fin.snoc_castSucc]; exact (hα_pos i.succ).le
  have hβ1 : ∀ j, β j < 1 := fun j ↦ j.lastCases (by simp [β]) fun i ↦ by
    dsimp only [β]; rw [Fin.snoc_castSucc]; exact hα0 ▸ hα_anti (Fin.succ_pos i)
  let g : Fin (n + 1) → C(Icc 0 T, ℝ) := Fin.snoc
    (fun i : Fin n ↦ ⟨fun t ↦ q i.succ t.1 / (q 0 t.1 * Real.Gamma (1 - α i.succ)),
      ((hq_cont i.succ).comp_continuous continuous_subtype_val (fun t ↦ t.2)).div
        (((hq_cont 0).comp_continuous continuous_subtype_val (fun t ↦ t.2)).mul continuous_const)
        fun t ↦ mul_ne_zero (hq0_pos t.1 t.2).ne'
          (Real.Gamma_pos_of_pos (sub_pos.mpr (hα0 ▸ hα_anti (Fin.succ_pos i)))).ne'⟩)
    ⟨fun t ↦ lam / q 0 t.1, continuous_const.div
      ((hq_cont 0).comp_continuous continuous_subtype_val (fun t ↦ t.2))
      fun t ↦ (hq0_pos t.1 t.2).ne'⟩
  let rhs : C(Icc 0 T, ℝ) := ⟨fun t ↦ (v t.1 - lam * w₀) / q 0 t.1,
    (((hv_cont.comp_continuous continuous_subtype_val (fun t ↦ t.2)).sub continuous_const).div
      ((hq_cont 0).comp_continuous continuous_subtype_val (fun t ↦ t.2))
      fun t ↦ (hq0_pos t.1 t.2).ne')⟩
  obtain ⟨ϕ, hϕ_eq, hϕ_uniq⟩ :=
    existsUnique_add_sum_weaklySingularVolterra_eq_unconditional hT.le hβ0 hβ1 g rhs
  obtain ⟨hw_cd, hw_deriv⟩ := contDiff_add_integral_projIcc hT.le w₀ ϕ
  let w : ℝ → ℝ := fun t ↦ w₀ + ∫ s in (0 : ℝ)..t, ϕ (Set.projIcc 0 T hT.le s)
  refine ⟨w, hw_cd.contDiffOn, by simp [w], fun t ht ↦ ?_, fun w' hw' hw'0 hw'_ivp t ht ↦ ?_⟩
  · have ht_cc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hvt := hϕ_eq ⟨t, ht_cc⟩
    rw [Fin.sum_univ_castSucc] at hvt
    simp only [g, β, rhs, Fin.snoc_castSucc, Fin.snoc_last, ContinuousMap.coe_mk, neg_zero,
      Real.rpow_zero, one_mul] at hvt
    rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ, hα0, timeFracDeriv_one,
      ((hw_deriv t).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic t),
      Set.projIcc_of_mem hT.le ht_cc]
    simp only [smul_eq_mul]
    have hcap_i : ∀ i : Fin n, timeFracDeriv (α i.succ) w t =
        (Real.Gamma (1 - α i.succ))⁻¹ *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (-α i.succ) * ϕ (Set.projIcc 0 T hT.le s) := fun i ↦
      timeFracDeriv_of_hasDerivAt_projIcc hT (hα_pos i.succ) (hα0 ▸ hα_anti (Fin.succ_pos i))
        hw_cd.contDiffOn ϕ (fun s hs ↦ by
          simpa [Set.projIcc_of_mem hT.le hs] using hw_deriv s) ht
    simp_rw [hcap_i]
    have hq0_ne := (hq0_pos t ht_cc).ne'
    have hmul := congrArg (q 0 t * ·) hvt
    rw [mul_add, mul_add, mul_div_cancel₀ _ hq0_ne, Finset.mul_sum] at hmul
    have hsum_q : (∑ i : Fin n, q 0 t * (q i.succ t / (q 0 t * Real.Gamma (1 - α i.succ)) *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (-α i.succ) * ϕ (Set.projIcc 0 T hT.le s))) =
        ∑ i : Fin n, q i.succ t * ((Real.Gamma (1 - α i.succ))⁻¹ *
          ∫ s in (0 : ℝ)..t, (t - s) ^ (-α i.succ) * ϕ (Set.projIcc 0 T hT.le s)) :=
      Finset.sum_congr rfl fun i _ ↦ by field_simp [hq0_ne]
    have hlam_q : q 0 t * (lam / q 0 t * ∫ s in (0 : ℝ)..t, ϕ (Set.projIcc 0 T hT.le s)) =
        lam * ∫ s in (0 : ℝ)..t, ϕ (Set.projIcc 0 T hT.le s) := by field_simp [hq0_ne]
    rw [hsum_q, hlam_q] at hmul; dsimp only [w]; linarith [hmul]
  · let ψ : C(Icc 0 T, ℝ) := ⟨fun s ↦ derivWithin w' (Icc 0 T) s.1,
      (hw'.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
    let ψExt : ℝ → ℝ := fun s ↦ ψ (Set.projIcc 0 T hT.le s)
    have hw'_ftc : ∀ r ∈ Icc 0 T, w' r = w₀ + ∫ s in (0 : ℝ)..r, ψExt s := fun r hr ↦ by
      have h1 := contDiffOn_Icc_eq_integral hT hw' hr
      have hcongr : ∫ s in (0 : ℝ)..r, derivWithin w' (Icc 0 T) s = ∫ s in (0 : ℝ)..r, ψExt s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr.1] at hs
          simp [ψExt, ψ, Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans hr.2⟩]
      linarith [hw'0]
    obtain ⟨hw'E_cd, hw'E_d⟩ := contDiff_add_integral_projIcc hT.le w₀ ψ
    have hψ_iic : ∀ (r : ℝ) (hr : r ∈ Ioc 0 T),
        HasDerivWithinAt w' (ψ ⟨r, Ioc_subset_Icc_self hr⟩) (Iic r) r := fun r hr ↦ by
      have hd := (hw'E_d r).hasDerivWithinAt (s := Iic r)
      simp only [Set.projIcc_of_mem hT.le (Ioc_subset_Icc_self hr)] at hd
      refine hd.congr_of_eventuallyEq ?_ (hw'_ftc r (Ioc_subset_Icc_self hr))
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr.1))
        self_mem_nhdsWithin] with s ⟨hs0, hsr⟩
      exact hw'_ftc s ⟨hs0.le, hsr.trans hr.2⟩
    have hψ_vol_ioc : ∀ (r : ℝ) (hr : r ∈ Ioc 0 T), ψ ⟨r, Ioc_subset_Icc_self hr⟩ +
        ∑ j : Fin (n + 1), g j ⟨r, Ioc_subset_Icc_self hr⟩ *
          ∫ s in (0 : ℝ)..r, (r - s) ^ (-β j) * ψExt s = rhs ⟨r, Ioc_subset_Icc_self hr⟩ := by
      intro r hr
      have hr_cc : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
      have hivp_r := hw'_ivp r hr
      rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ, hα0, timeFracDeriv_one,
        (hψ_iic r hr).derivWithin (uniqueDiffWithinAt_Iic r)] at hivp_r
      simp only [smul_eq_mul] at hivp_r
      have hcap_i : ∀ i : Fin n, timeFracDeriv (α i.succ) w' r =
          (Real.Gamma (1 - α i.succ))⁻¹ *
            ∫ s in (0 : ℝ)..r, (r - s) ^ (-α i.succ) * ψExt s := fun i ↦ by
        have hlt : α i.succ < 1 := hα0 ▸ hα_anti (Fin.succ_pos i)
        have hcongr_tf : timeFracDeriv (α i.succ) w' r =
            timeFracDeriv (α i.succ) (fun u ↦ w₀ + ∫ s in (0 : ℝ)..u, ψExt s) r :=
          timeFracDeriv_congr hr.1 (hw'_ftc 0 ⟨le_rfl, hT.le⟩) (hw'_ftc r hr_cc)
            fun s hs ↦ hw'_ftc s ⟨hs.1.le, hs.2.le.trans hr.2⟩
        rw [hcongr_tf]
        exact timeFracDeriv_of_hasDerivAt_projIcc hT (hα_pos i.succ) hlt hw'E_cd.contDiffOn ψ
          (fun s hs ↦ by simpa [Set.projIcc_of_mem hT.le hs] using hw'E_d s) hr
      simp_rw [hcap_i] at hivp_r; rw [hw'_ftc r hr_cc] at hivp_r; rw [Fin.sum_univ_castSucc]
      simp only [g, β, rhs, Fin.snoc_castSucc, Fin.snoc_last, ContinuousMap.coe_mk, neg_zero,
        Real.rpow_zero, one_mul]
      have hq0_ne := (hq0_pos r hr_cc).ne'
      have hsum_div : (∑ i : Fin n, q i.succ r / (q 0 r * Real.Gamma (1 - α i.succ)) *
            ∫ s in (0 : ℝ)..r, (r - s) ^ (-α i.succ) * ψExt s) =
          (∑ i : Fin n, q i.succ r * ((Real.Gamma (1 - α i.succ))⁻¹ *
            ∫ s in (0 : ℝ)..r, (r - s) ^ (-α i.succ) * ψExt s)) / q 0 r := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hq0_ne]
      rw [hsum_div]
      have hlin : q 0 r * ψ ⟨r, hr_cc⟩ +
          (∑ i : Fin n, q i.succ r * ((Real.Gamma (1 - α i.succ))⁻¹ *
            ∫ s in (0 : ℝ)..r, (r - s) ^ (-α i.succ) * ψExt s)) +
          lam * ∫ s in (0 : ℝ)..r, ψExt s = v r - lam * w₀ := by linarith [hivp_r]
      calc ψ ⟨r, hr_cc⟩ +
            ((∑ i : Fin n, q i.succ r * ((Real.Gamma (1 - α i.succ))⁻¹ *
              ∫ s in (0 : ℝ)..r, (r - s) ^ (-α i.succ) * ψExt s)) / q 0 r +
              lam / q 0 r * ∫ s in (0 : ℝ)..r, ψExt s)
          = (q 0 r * ψ ⟨r, hr_cc⟩ +
              (∑ i : Fin n, q i.succ r * ((Real.Gamma (1 - α i.succ))⁻¹ *
                ∫ s in (0 : ℝ)..r, (r - s) ^ (-α i.succ) * ψExt s)) +
              lam * ∫ s in (0 : ℝ)..r, ψExt s) / q 0 r := by field_simp [hq0_ne]; ring
        _ = (v r - lam * w₀) / q 0 r := by rw [hlin]
    have hψ_vol : ∀ r : Icc 0 T, ψ r + ∑ j : Fin (n + 1), g j r *
        ∫ s in (0 : ℝ)..r.1, (r.1 - s) ^ (-β j) * ψExt s = rhs r := by
      intro r; rcases r.2.1.eq_or_lt with hr0 | hr_pos
      · rw [show r = ⟨0, ⟨le_rfl, hT.le⟩⟩ from Subtype.ext hr0.symm]
        have hsum_cont : ∀ S : Finset (Fin (n + 1)), Continuous (fun u : Icc 0 T ↦
            ∑ j ∈ S, g j u * ∫ s in (0 : ℝ)..u.1, (u.1 - s) ^ (-β j) * ψExt s) := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a S ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (MeasureTheory.continuous_weaklySingularVolterra hT.le
              (hβ0 a) (hβ1 a) (g a) ψ).add ih
        have hlhs_cont : Continuous (fun u : Icc 0 T ↦ ψ u + ∑ j : Fin (n + 1), g j u *
            ∫ s in (0 : ℝ)..u.1, (u.1 - s) ^ (-β j) * ψExt s) :=
          ψ.continuous.add (hsum_cont Finset.univ)
        let seq : ℕ → Icc 0 T := fun k ↦ ⟨min T (1 / ((k : ℝ) + 1)),
          ⟨le_min hT.le (by positivity), min_le_left _ _⟩⟩
        have hseq_tendsto : Tendsto seq atTop (𝓝 ⟨0, ⟨le_rfl, hT.le⟩⟩) := by
          rw [tendsto_subtype_rng]
          have h0 : Tendsto (fun k : ℕ ↦ min T (1 / ((k : ℝ) + 1))) atTop (𝓝 (min T 0)) :=
            (tendsto_const_nhds (x := T)).min tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [min_eq_right hT.le] at h0
        exact tendsto_nhds_unique (hlhs_cont.continuousAt.tendsto.comp hseq_tendsto)
          ((rhs.continuous.continuousAt.tendsto.comp hseq_tendsto).congr fun k ↦
            (hψ_vol_ioc (seq k).1 ⟨lt_min hT (by positivity), min_le_left _ _⟩).symm)
      · exact hψ_vol_ioc r.1 ⟨hr_pos, r.2.2⟩
    have hψ_eq_ϕ : ψ = ϕ := hϕ_uniq ψ hψ_vol
    rw [hw'_ftc t ht]; dsimp only [w, ψExt]; rw [hψ_eq_ϕ]

/-- **Uniqueness of the $\alpha_1 = 1$ solution among `TimeContLipOn T 1` functions**: when
additionally $q_i(t) \ge 0$ on $(0, T]$ and $\lambda \ge 0$, any two `TimeContLipOn T 1` solutions
with the same initial data agree on $[0, T]$. -/
theorem lem_special_unique_timeContLipOn {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 = 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq0_pos : ∀ t ∈ Ioc 0 T, 0 < q 0 t)
    {v : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (w₀ : ℝ)
    {w w' : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w) (hw0 : w 0 = w₀)
    (hw_ivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t)
    (hw' : TimeContLipOn T (α 0) w') (hw'0 : w' 0 = w₀)
    (hw'_ivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w' t + lam * w' t = v t) :
    EqOn w' w (Icc 0 T) :=
  ivp_unique hα_anti hα_pos hα0.le hq_nn
    (fun t ht ↦ by
      rw [Fin.sum_univ_succ]
      exact add_pos_of_pos_of_nonneg (hq0_pos t ht)
        (Finset.sum_nonneg fun i _ ↦ hq_nn i.succ t ht))
    hlam hw' hw (hw'0.trans hw0.symm) fun t ht ↦ (hw'_ivp t ht).trans (hw_ivp t ht).symm

end SpecialAlphaOne

end Papers.arxiv_2202_13357
