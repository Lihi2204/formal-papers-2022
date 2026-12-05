module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.EulerScheme

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform-in-`n` Euler Moment and Increment Estimates

Establishes the uniform-in-$n$ $L^p$ moment bound `\eqref{sup2}`, the repaired $L^p$ time-increment
estimate `\eqref{rglo}` (with the exact $\mathbf{1}_{\alpha \ge 0} n^{-p\alpha} |t - s|^{p/2}$
boundary term for $\alpha \in [0, 1/2)$), and the uniform $O(n^{-p(\alpha + 1/2)})$ one-step grid
increment estimate for solutions of `\eqref{euler}`.

## Main declarations

* `Papers.arxiv_2203_02460.eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution`: uniform-in-$n$
  `L^{2k}(P)` bound on $[0, T]$.
* `Papers.arxiv_2203_02460.eulerVolterraSolution_moment_lt`,
  `Papers.arxiv_2203_02460.eulerVolterraSolution_sup_moment_lt`: Eq. (3.3)
  (`main.tex:225–227`).
* `Papers.arxiv_2203_02460.eLpNorm_sub_two_mul_le_of_isEulerVolterraSolution`,
  `Papers.arxiv_2203_02460.eulerVolterraSolution_increment_moment_le`: repaired Eq. (3.4)
  (`main.tex:229–231`).
* `Papers.arxiv_2203_02460.eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution`,
  `Papers.arxiv_2203_02460.eulerVolterraSolution_grid_increment_moment_le`: uniform
  $O(n^{-p(\alpha + 1/2)})$ grid increment bound for `etaGrid` and `etaLeft`.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - Section 3 `\eqref{sup2}` (`L225–227`): `eulerVolterraSolution_sup_moment_lt`.
  - Section 3 `\eqref{rglo}` (`L229–231`): `eulerVolterraSolution_increment_moment_le`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

private lemma eLpNorm_const_toReal_le'' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) (q : ℝ≥0∞) :
    (eLpNorm (fun _ : Ω ↦ c) q P).toReal ≤ |c| := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    simp
  · rw [eLpNorm_const c hq0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma exists_two_mul_ge' (p : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ p ≤ ((2 * k : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  have h1 : p ≤ (max m 1 : ℕ) := hm.trans (by exact_mod_cast le_max_left m 1)
  have h2 : ((max m 1 : ℕ) : ℝ) ≤ ((2 * max m 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (max m 1) zero_lt_two
  exact h1.trans h2

private lemma memLp_two_mul_of_isEulerVolterraSolution_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨X_sol, hX_sol, _, hX_sol_lp⟩ :=
    exists_isEulerVolterraSolution hW hc hn hα_lo hα_hi T X₀ hσ
  have hae : ∀ t ≤ T, X t =ᵐ[P] X_sol t :=
    isEulerVolterraSolution_ae_eq hW hc hn hα_lo hσ hX hX_sol
  have hX_lp : ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P :=
    fun t ht ↦ (hX_sol_lp k hk t ht).ae_eq (hae t ht).symm
  let N_T : ℕ := Nat.ceil (T * n)
  let M_node : ℝ := ∑ j ∈ Finset.range (N_T + 1),
    (eLpNorm (X (min ((j : ℝ≥0) / n) T)) (2 * k : ℕ) P).toReal
  let M_σ : ℝ := |σ 0| + (L : ℝ) * M_node
  let M_bd : ℝ := |X₀| + Real.sqrt (k * (2 * k - 1)) * M_σ *
    Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
      if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (T : ℝ) else 0)
  have hM_bd_nn : 0 ≤ M_bd := by
    have h2α1 : 0 < 2 * α + 1 := by linarith
    positivity
  refine ⟨hX_lp, M_bd, hM_bd_nn, fun t ht ↦ ?_⟩
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have hZ_pred := isStronglyPredictable_etaLeft_comp hX.stronglyPredictable.stronglyAdapted n
  have hσ_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X (etaLeft n s) ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hZ_pred
  have hG_lp : ∀ s ∈ Ioc 0 t, MemLp (fun ω ↦ σ (X (etaLeft n s) ω)) (2 * k : ℕ) P := fun s hs ↦
    (memLp_sigma_comp_and_le hσ hk hZ_pred (hX_lp _ ((etaLeft_le n s).trans (hs.2.trans ht)))).1
  have hG_le : ∀ s ∈ Ioc 0 t,
      (eLpNorm (fun ω ↦ σ (X (etaLeft n s) ω)) (2 * k : ℕ) P).toReal ≤ M_σ := by
    intro s hs
    have hetaT : etaLeft n s ≤ T := (etaLeft_le n s).trans (hs.2.trans ht)
    have hmem : idxLeft n s ∈ Finset.range (N_T + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (idxLeft_le_nat_ceil hn (hs.2.trans ht)))
    have heta_eq : etaLeft n s = min ((idxLeft n s : ℝ≥0) / n) T := by
      rw [← etaLeft_eq_idxLeft_div, min_eq_left hetaT]
    have hle_M : (eLpNorm (X (etaLeft n s)) (2 * k : ℕ) P).toReal ≤ M_node := by
      rw [heta_eq]
      dsimp only [M_node]
      exact Finset.single_le_sum
        (f := fun j : ℕ ↦ (eLpNorm (X (min ((j : ℝ≥0) / n) T)) (2 * k : ℕ) P).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
    exact (memLp_sigma_comp_and_le hσ hk hZ_pred (hX_lp (etaLeft n s) hetaT)).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_M L.coe_nonneg))
  have hker_int_m : IntervalIntegrable
      (fun s ↦ (eulerVolterraKernel n α (t : ℝ) s * M_σ) ^ 2) volume 0 (t : ℝ) := by
    simpa only [mul_pow] using
      (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg).mul_const (M_σ ^ 2)
  have hito_lp := memLp_kernel_itoIntegral_two_mul_of_le hW hc hk
    (measurable_eulerVolterraKernel n α (t : ℝ))
    (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
    hσ_pred hG_lp measurable_const hG_le hker_int_m
  have hito_bd := eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc hk
    (measurable_eulerVolterraKernel n α (t : ℝ))
    (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
    hσ_pred hG_lp (by positivity) hG_le
    (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg)
  have hker_int : ∫ s in (0 : ℝ)..(t : ℝ), (eulerVolterraKernel n α (t : ℝ) s) ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - etaGrid n s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le t.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hte : 0 ≤ (t : ℝ) - etaGrid n s :=
      sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
    rw [eulerVolterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hte,
      mul_comm α 2]
  have hker_le := euler_kernel_tail_sq_le hn hα_lo hα_hi le_rfl t.coe_nonneg
  rw [sub_zero] at hker_le
  have htail_mono :
      (t : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
        (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (t : ℝ) else 0) ≤
      (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
        (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (T : ℝ) else 0) := by
    have h2α1 : 0 < 2 * α + 1 := by linarith
    have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    have h1 : (t : ℝ) ^ (2 * α + 1) / (2 * α + 1) ≤ (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow t.coe_nonneg htT h2α1.le) h2α1.le
    split_ifs with hα0
    · exact add_le_add h1 (mul_le_mul_of_nonneg_left htT (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · exact add_le_add h1 le_rfl
  have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (eulerVolterraKernel n α (t : ℝ) s) ^ 2) ≤
      Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
        if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (T : ℝ) else 0) :=
    Real.sqrt_le_sqrt (hker_int ▸ hker_le.trans htail_mono)
  rw [eLpNorm_congr_ae (hX.eq_ae t ht)]
  calc (eLpNorm (fun ω ↦ X₀ + hW.itoIntegral _ t ω) (2 * k : ℕ) P).toReal
      ≤ (eLpNorm (fun _ : Ω ↦ X₀) (2 * k : ℕ) P).toReal +
          (eLpNorm (hW.itoIntegral _ t) (2 * k : ℕ) P).toReal :=
        eLpNorm_add_toReal_le h1_le_2k (memLp_const X₀) hito_lp
    _ ≤ |X₀| + Real.sqrt (k * (2 * k - 1)) * M_σ *
          Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (eulerVolterraKernel n α (t : ℝ) s) ^ 2) :=
        add_le_add (eLpNorm_const_toReal_le'' X₀ _) hito_bd
    _ ≤ M_bd := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))

/-- Uniform-in-`n` `L^{2k}(P)` boundedness on `[0, T]` for all solutions of the Euler scheme
`\eqref{euler}` (`k ≥ 1`). -/
theorem eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      (∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P) ∧
      (∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  let c₀ : ℝ := 4 * (k : ℝ) * (2 * (k : ℝ) - 1)
  have hc₀_nn : 0 ≤ c₀ := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k1 : (0 : ℝ) ≤ 2 * k - 1 := by linarith
    dsimp only [c₀]; positivity
  let K_ker : ℝ := if α < 0 then (T : ℝ) ^ (2 * α + 1) / (2 * α + 1)
    else (T : ℝ) * (T : ℝ) ^ (2 * α)
  have hK_ker_nn : 0 ≤ K_ker := by dsimp only [K_ker]; split_ifs <;> positivity
  let β : ℝ := if α < 0 then 2 * α + 1 else 1
  have hβ_pos : 0 < β := by dsimp only [β]; split_ifs <;> linarith
  let A : ℝ := 2 * |X₀| ^ 2 + c₀ * |σ 0| ^ 2 * K_ker
  have hA_nn : 0 ≤ A := by positivity
  let w : ℝ := c₀ * (L : ℝ) ^ 2 * (if α < 0 then 1 else (T : ℝ) ^ (2 * α))
  have hw_nn : 0 ≤ w := by dsimp only [w]; split_ifs <;> positivity
  let M_sq : ℝ := A * Real.mittagLeffler β 1 (w * Real.Gamma β * (T : ℝ) ^ β)
  have hM_sq_nn : 0 ≤ M_sq :=
    mul_nonneg hA_nn (Real.mittagLeffler_pos hβ_pos zero_lt_one (by positivity)).le
  let M : ℝ := max |X₀| (Real.sqrt M_sq)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨M, hM_nn, fun {n} hn {X} hX ↦ ?_⟩
  obtain ⟨hX_lp, M_n, hM_n_nn, hX_le_n⟩ :=
    memLp_two_mul_of_isEulerVolterraSolution_aux hW hc hn hα_lo hα_hi hσ hX hk
  refine ⟨hX_lp, fun t ht ↦ ?_⟩
  have hX0_ae : X 0 =ᵐ[P] fun _ ↦ X₀ := by
    have hbi0 := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX.stronglyPredictable hk hX_lp
      hX_le_n (zero_le : (0 : ℝ≥0) ≤ T)
    filter_upwards [hX.eq_ae 0 (zero_le : (0 : ℝ≥0) ≤ T),
      hW.itoIntegral_zero_ae_eq hc hbi0] with ω h0 hi0
    simp only [NNReal.coe_zero, Pi.zero_apply] at h0 hi0
    linarith [h0, hi0]
  rcases eq_or_lt_of_le (t.coe_nonneg : (0 : ℝ) ≤ (t : ℝ)) with ht0_r | ht_pos
  · have ht0 : t = 0 := NNReal.eq ht0_r.symm
    subst ht0
    rw [eLpNorm_congr_ae hX0_ae]
    exact (eLpNorm_const_toReal_le'' X₀ _).trans (le_max_left _ _)
  · have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le ht_pos (by exact_mod_cast ht)
    let u : ℝ → ℝ := fun r ↦
      if hr : 0 ≤ r ∧ r ≤ (T : ℝ) then (eLpNorm (X ⟨r, hr.1⟩) (2 * k : ℕ) P).toReal ^ 2 else 0
    have hu_nn : ∀ r : ℝ, 0 ≤ u r := fun r ↦ by
      dsimp only [u]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hu_le : ∀ r : ℝ, u r ≤ M_n ^ 2 := fun r ↦ by
      dsimp only [u]
      split_ifs with hr
      · exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hX_le_n ⟨r, hr.1⟩ hr.2) 2
      · exact sq_nonneg M_n
    have hu_eval : ∀ r : ℝ≥0, r ≤ T → u (r : ℝ) = (eLpNorm (X r) (2 * k : ℕ) P).toReal ^ 2 := by
      intro r hr
      dsimp only [u]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨r.coe_nonneg, hr⟩
    let env : ℝ → ℝ := fun r ↦
      if r < 0 then 0 else sSup (u '' Icc 0 (min r (T : ℝ)))
    have henv_nonempty : ∀ r : ℝ, 0 ≤ r → (u '' Icc 0 (min r (T : ℝ))).Nonempty := fun r hr ↦
      ⟨u 0, 0, ⟨le_rfl, le_min hr T.coe_nonneg⟩, rfl⟩
    have henv_bdd : ∀ r : ℝ, BddAbove (u '' Icc 0 (min r (T : ℝ))) := fun r ↦
      ⟨M_n ^ 2, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hu_le s⟩
    have hu_le_env : ∀ r : ℝ, 0 ≤ r → r ≤ (T : ℝ) → u r ≤ env r := fun r hr hrT ↦ by
      rw [show env r = sSup (u '' Icc 0 (min r (T : ℝ))) from ite_eq_right hr.not_gt]
      exact le_csSup (henv_bdd r) ⟨r, ⟨hr, le_min le_rfl hrT⟩, rfl⟩
    have henv_nn : ∀ r : ℝ, 0 ≤ env r := fun r ↦ by
      dsimp only [env]
      split_ifs with hr
      · exact le_rfl
      · exact le_csSup_of_le (henv_bdd r) ⟨0, ⟨le_rfl, le_min (not_lt.mp hr) T.coe_nonneg⟩, rfl⟩
          (hu_nn 0)
    have henv_le : ∀ r : ℝ, env r ≤ M_n ^ 2 := fun r ↦ by
      dsimp only [env]
      split_ifs with hr
      · exact sq_nonneg M_n
      · exact csSup_le (henv_nonempty r (not_lt.mp hr)) fun _ ⟨s, _, hs⟩ ↦ hs ▸ hu_le s
    have henv_mono : Monotone env := by
      intro a b hab
      by_cases ha : a < 0
      · rw [show env a = 0 from ite_eq_left ha]; exact henv_nn b
      · have hb : ¬ b < 0 := ((not_lt.mp ha).trans hab).not_gt
        rw [show env a = sSup (u '' Icc 0 (min a (T : ℝ))) from ite_eq_right ha,
          show env b = sSup (u '' Icc 0 (min b (T : ℝ))) from ite_eq_right hb]
        refine csSup_le_csSup (henv_bdd b) (henv_nonempty a (not_lt.mp ha)) ?_
        exact Set.image_mono (Set.Icc_subset_Icc_right (min_le_min_right (T : ℝ) hab))
    have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    have hu_step : ∀ τ : ℝ, 0 ≤ τ → τ ≤ (T : ℝ) →
        u τ ≤ A + w * ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s := by
      intro τ hτ0 hτT
      let τ₀ : ℝ≥0 := ⟨τ, hτ0⟩
      have hτ₀_T : τ₀ ≤ T := hτT
      have hZ_pred := isStronglyPredictable_etaLeft_comp hX.stronglyPredictable.stronglyAdapted n
      have hσ_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X (etaLeft n s) ω)) :=
        isStronglyPredictable_comp_of_continuous hσ.continuous hZ_pred
      let B : ℝ → ℝ := fun s ↦ |σ 0| + (L : ℝ) * Real.sqrt (env s)
      have hB_meas : Measurable B :=
        measurable_const.add (measurable_const.mul henv_mono.measurable.sqrt)
      have hB_le_c : ∀ s : ℝ, |B s| ≤ |σ 0| + (L : ℝ) * M_n := fun s ↦ by
        rw [abs_of_nonneg (by dsimp only [B]; positivity)]
        dsimp only [B]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (henv_le s)).trans_eq (Real.sqrt_sq hM_n_nn)) L.coe_nonneg)
      have hG_lp : ∀ s ∈ Ioc 0 τ₀, MemLp (fun ω ↦ σ (X (etaLeft n s) ω)) (2 * k : ℕ) P :=
        fun s hs ↦ (memLp_sigma_comp_and_le hσ hk hZ_pred
          (hX_lp _ ((etaLeft_le n s).trans (hs.2.trans hτ₀_T)))).1
      have hB_le : ∀ s ∈ Ioc 0 τ₀,
          (eLpNorm (fun ω ↦ σ (X (etaLeft n s) ω)) (2 * k : ℕ) P).toReal ≤ B (s : ℝ) := by
        intro s hs
        have hetaT : etaLeft n s ≤ T := (etaLeft_le n s).trans (hs.2.trans hτ₀_T)
        have hu_eta : u (etaLeft n s : ℝ) ≤ env (s : ℝ) :=
          (hu_le_env (etaLeft n s : ℝ) (etaLeft n s).coe_nonneg (by exact_mod_cast hetaT)).trans
            (henv_mono (by exact_mod_cast etaLeft_le n s))
        have hsqrt_eta : (eLpNorm (X (etaLeft n s)) (2 * k : ℕ) P).toReal ≤
            Real.sqrt (env (s : ℝ)) := by
          rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← hu_eval (etaLeft n s) hetaT]
          exact Real.sqrt_le_sqrt hu_eta
        exact (memLp_sigma_comp_and_le hσ hk hZ_pred (hX_lp _ hetaT)).2.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_eta L.coe_nonneg))
      have hB_int : IntervalIntegrable (fun s ↦ (eulerVolterraKernel n α τ s * B s) ^ 2)
          volume 0 τ := by
        have hmeas_fb : Measurable (fun s ↦ (eulerVolterraKernel n α τ s * B s) ^ 2) :=
          ((measurable_eulerVolterraKernel n α τ).mul hB_meas).pow_const 2
        refine ((intervalIntegrable_eulerVolterraKernel_sq hn hα_lo hτ0).const_mul
          ((|σ 0| + (L : ℝ) * M_n) ^ 2)).mono_fun' hmeas_fb.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow,
          mul_comm ((|σ 0| + (L : ℝ) * M_n) ^ 2) _]
        refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg _)
        simpa [abs_of_nonneg (by positivity : 0 ≤ |σ 0| + (L : ℝ) * M_n)] using hB_le_c s
      have hito_lp := memLp_kernel_itoIntegral_two_mul_of_le hW hc hk
        (measurable_eulerVolterraKernel n α τ)
        (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr (show τ ≤ s from hs)])
        hσ_pred hG_lp hB_meas hB_le hB_int
      have hito_bd := eLpNorm_kernel_itoIntegral_two_mul_le_of_le hW hc hk
        (measurable_eulerVolterraKernel n α τ)
        (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr (show τ ≤ s from hs)])
        hσ_pred hG_lp hB_meas hB_le hB_int
      have hnorm_le : (eLpNorm (X τ₀) (2 * k : ℕ) P).toReal ≤ |X₀| +
          Real.sqrt (k * (2 * k - 1)) *
            Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2) := by
        rw [eLpNorm_congr_ae (hX.eq_ae τ₀ hτ₀_T)]
        calc (eLpNorm (fun ω ↦ X₀ + hW.itoIntegral _ τ₀ ω) (2 * k : ℕ) P).toReal
            ≤ (eLpNorm (fun _ : Ω ↦ X₀) (2 * k : ℕ) P).toReal +
                (eLpNorm (hW.itoIntegral _ τ₀) (2 * k : ℕ) P).toReal :=
              eLpNorm_add_toReal_le h1_le_2k (memLp_const X₀) hito_lp
          _ ≤ |X₀| + Real.sqrt (k * (2 * k - 1)) *
                Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2) :=
              add_le_add (eLpNorm_const_toReal_le'' X₀ _) hito_bd
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ) - 1) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h2k1 : (0 : ℝ) ≤ 2 * k - 1 := by linarith
        positivity
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2 :=
        intervalIntegral.integral_nonneg hτ0 fun _ _ ↦ sq_nonneg _
      have hsq_step : u τ ≤ 2 * |X₀| ^ 2 + 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) *
          ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2 := by
        rw [show u τ = (eLpNorm (X τ₀) (2 * k : ℕ) P).toReal ^ 2 from hu_eval τ₀ hτ₀_T]
        have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm_le 2
        have h2 : (|X₀| + Real.sqrt (k * (2 * k - 1)) *
            Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2)) ^ 2 ≤
            2 * |X₀| ^ 2 + 2 * (Real.sqrt (k * (2 * k - 1)) *
            Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2)) ^ 2 := by
          nlinarith [sq_nonneg (|X₀| - Real.sqrt (k * (2 * k - 1)) *
            Real.sqrt (∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2))]
        rw [mul_pow, Real.sq_sqrt hk_nn, Real.sq_sqrt hint_nn] at h2
        linarith [h1, h2]
      have hker_eq : ∫ s in (0 : ℝ)..τ, (eulerVolterraKernel n α τ s * B s) ^ 2 =
          ∫ s in (0 : ℝ)..τ, (τ - etaGrid n s) ^ (2 * α) * B s ^ 2 := by
        rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hte : 0 ≤ τ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
        rw [eulerVolterraKernel_def, ite_eq_left hs.2, mul_pow, ← Real.rpow_two,
          ← Real.rpow_mul hte, mul_comm α 2]
      have hB_sq : ∀ s : ℝ, B s ^ 2 ≤ 2 * |σ 0| ^ 2 + 2 * (L : ℝ) ^ 2 * env s := fun s ↦ by
        dsimp only [B]
        have h2 : (|σ 0| + (L : ℝ) * Real.sqrt (env s)) ^ 2 ≤
            2 * |σ 0| ^ 2 + 2 * ((L : ℝ) * Real.sqrt (env s)) ^ 2 := by
          nlinarith [sq_nonneg (|σ 0| - (L : ℝ) * Real.sqrt (env s))]
        rwa [mul_pow, Real.sq_sqrt (henv_nn s), ← mul_assoc] at h2
      have hker_int_l : IntervalIntegrable
          (fun s ↦ (τ - etaGrid n s) ^ (2 * α) * B s ^ 2) volume 0 τ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0]
        have hm : Measurable (fun s ↦ (τ - etaGrid n s) ^ (2 * α) * B s ^ 2) :=
          ((measurable_const.sub (measurable_etaGrid n)).pow_const (2 * α)).mul
            (hB_meas.pow_const 2)
        refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0).mp
          ((intervalIntegrable_euler_tail_sq hn hα_lo le_rfl hτ0).mul_const
            ((|σ 0| + (L : ℝ) * M_n) ^ 2))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hte : 0 ≤ τ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hte _) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (Real.rpow_nonneg hte _)
        simpa [abs_of_nonneg (by positivity : 0 ≤ |σ 0| + (L : ℝ) * M_n)] using hB_le_c s
      by_cases hα_neg : α < 0
      · have hβ_eq : β = 2 * α + 1 := ite_eq_left hα_neg
        have hK_eq : K_ker = (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) := ite_eq_left hα_neg
        have hw_eq : w = c₀ * (L : ℝ) ^ 2 := by simp [w, hα_neg]
        have hi1 : IntervalIntegrable (fun s ↦ (τ - s) ^ (2 * α) * (2 * |σ 0| ^ 2)) volume 0 τ :=
          (TauCeti.intervalIntegrable_sub_rpow (r := 2 * α) (by linarith) 0 τ).mul_const _
        have hi2 : IntervalIntegrable (fun s ↦ (τ - s) ^ (2 * α) * (2 * (L : ℝ) ^ 2 * env s))
            volume 0 τ := by
          have hm : Measurable (fun s ↦ (τ - s) ^ (2 * α) * (2 * (L : ℝ) ^ 2 * env s)) :=
            ((measurable_const.sub measurable_id).pow_const (2 * α)).mul
              (measurable_const.mul henv_mono.measurable)
          refine ((TauCeti.intervalIntegrable_sub_rpow (r := 2 * α) (by linarith) 0 τ).const_mul
            (2 * (L : ℝ) ^ 2 * M_n ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
          rw [uIoc_of_le hτ0] at hs
          have hts : 0 ≤ τ - s := sub_nonneg.mpr hs.2
          have he_nn : 0 ≤ 2 * (L : ℝ) ^ 2 * env s := mul_nonneg (by positivity) (henv_nn s)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hts _) he_nn)]
          calc (τ - s) ^ (2 * α) * (2 * (L : ℝ) ^ 2 * env s)
              ≤ (τ - s) ^ (2 * α) * (2 * (L : ℝ) ^ 2 * M_n ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (henv_le s) (by positivity))
                  (Real.rpow_nonneg hts _)
            _ = (2 * (L : ℝ) ^ 2 * M_n ^ 2) * (τ - s) ^ (2 * α) := by ring
        have hint_dom : IntervalIntegrable
            (fun s ↦ (τ - s) ^ (2 * α) * (2 * |σ 0| ^ 2 + 2 * (L : ℝ) ^ 2 * env s))
            volume 0 τ :=
          (hi1.add hi2).congr fun s _ ↦ by ring
        have hmono := intervalIntegral_mono_Ioo hτ0 hker_int_l hint_dom ?_
        swap
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 < τ - s := sub_pos.mpr hs.2
          have hp := Real.rpow_le_rpow_of_nonpos hts
            (sub_le_sub_left (etaGrid_le hn hs.1.le) τ) (by linarith : 2 * α ≤ 0)
          exact mul_le_mul hp (hB_sq s) (sq_nonneg _) (Real.rpow_nonneg hts.le _)
        have hsplit : ∫ s in (0 : ℝ)..τ,
            (τ - s) ^ (2 * α) * (2 * |σ 0| ^ 2 + 2 * (L : ℝ) ^ 2 * env s) =
            2 * |σ 0| ^ 2 * (τ ^ (2 * α + 1) / (2 * α + 1)) +
              2 * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..τ, (τ - s) ^ (2 * α) * env s := by
          have hadd_fn : (fun s ↦ (τ - s) ^ (2 * α) * (2 * |σ 0| ^ 2 + 2 * (L : ℝ) ^ 2 * env s)) =
              fun s ↦ (τ - s) ^ (2 * α) * (2 * |σ 0| ^ 2) +
                (τ - s) ^ (2 * α) * (2 * (L : ℝ) ^ 2 * env s) := by ext s; ring
          rw [hadd_fn, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
            TauCeti.integral_sub_rpow (by linarith) 0 τ, sub_zero]
          have hr : (fun s ↦ (τ - s) ^ (2 * α) * (2 * (L : ℝ) ^ 2 * env s)) =
              fun s ↦ (2 * (L : ℝ) ^ 2) * ((τ - s) ^ (2 * α) * env s) := by ext s; ring
          rw [hr, intervalIntegral.integral_const_mul]
          ring
        have htau_pow : τ ^ (2 * α + 1) / (2 * α + 1) ≤ K_ker := by
          rw [hK_eq]
          exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hτ0 hτT h2α1.le) h2α1.le
        rw [hker_eq] at hsq_step
        have hcomb := hsq_step.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hmono.trans hsplit.le) (by positivity)))
        rw [hβ_eq, show 2 * α + 1 - 1 = 2 * α by ring, hw_eq]
        have hmul_ker : c₀ * |σ 0| ^ 2 * (τ ^ (2 * α + 1) / (2 * α + 1)) ≤ c₀ * |σ 0| ^ 2 * K_ker :=
          mul_le_mul_of_nonneg_left htau_pow (by positivity)
        have hA_eq : 2 * |X₀| ^ 2 + c₀ * |σ 0| ^ 2 * K_ker = A := rfl
        have hcoef1 : 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (2 * |σ 0| ^ 2 *
            (τ ^ (2 * α + 1) / (2 * α + 1))) =
            c₀ * |σ 0| ^ 2 * (τ ^ (2 * α + 1) / (2 * α + 1)) := by dsimp only [c₀]; ring
        have hcoef2 : 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (2 * (L : ℝ) ^ 2 *
            ∫ s in (0 : ℝ)..τ, (τ - s) ^ (2 * α) * env s) =
            c₀ * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..τ, (τ - s) ^ (2 * α) * env s := by
          dsimp only [c₀]; ring
        linarith [hcomb, hmul_ker, hA_eq, hcoef1, hcoef2]
      · push Not at hα_neg
        have hβ_eq : β = 1 := ite_eq_right hα_neg.not_gt
        have hK_eq : K_ker = (T : ℝ) * (T : ℝ) ^ (2 * α) := ite_eq_right hα_neg.not_gt
        have hw_eq : w = c₀ * (L : ℝ) ^ 2 * (T : ℝ) ^ (2 * α) := by simp [w, hα_neg.not_gt]
        have hint_dom : IntervalIntegrable
            (fun s ↦ (T : ℝ) ^ (2 * α) * (2 * |σ 0| ^ 2 + 2 * (L : ℝ) ^ 2 * env s)) volume 0 τ :=
          (intervalIntegrable_const.add ((henv_mono.intervalIntegrable).const_mul _)).const_mul _
        have hmono := intervalIntegral_mono_Ioo hτ0 hker_int_l hint_dom ?_
        swap
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hte_nn : 0 ≤ τ - etaGrid n s :=
            sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
          have hte_le : τ - etaGrid n s ≤ (T : ℝ) :=
            (sub_le_self τ (etaGrid_nonneg n s)).trans hτT
          have hp := Real.rpow_le_rpow hte_nn hte_le (by linarith : 0 ≤ 2 * α)
          exact mul_le_mul hp (hB_sq s) (sq_nonneg _) (Real.rpow_nonneg T.coe_nonneg _)
        have hsplit : ∫ s in (0 : ℝ)..τ,
            (T : ℝ) ^ (2 * α) * (2 * |σ 0| ^ 2 + 2 * (L : ℝ) ^ 2 * env s) =
            2 * |σ 0| ^ 2 * (τ * (T : ℝ) ^ (2 * α)) +
              2 * (L : ℝ) ^ 2 * (T : ℝ) ^ (2 * α) * ∫ s in (0 : ℝ)..τ, env s := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const
              ((henv_mono.intervalIntegrable).const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            intervalIntegral.integral_const_mul]
          ring
        have htau_le : τ * (T : ℝ) ^ (2 * α) ≤ K_ker := by
          rw [hK_eq]
          exact mul_le_mul_of_nonneg_right hτT (Real.rpow_nonneg T.coe_nonneg _)
        rw [hker_eq] at hsq_step
        have hcomb := hsq_step.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hmono.trans hsplit.le) (by positivity)))
        rw [hβ_eq, sub_self]
        have hrpow0 : (fun s ↦ (τ - s) ^ (0 : ℝ) * env s) = env := by ext s; simp
        rw [hrpow0, hw_eq]
        have hmul_ker : c₀ * |σ 0| ^ 2 * (τ * (T : ℝ) ^ (2 * α)) ≤ c₀ * |σ 0| ^ 2 * K_ker :=
          mul_le_mul_of_nonneg_left htau_le (by positivity)
        have hA_eq : 2 * |X₀| ^ 2 + c₀ * |σ 0| ^ 2 * K_ker = A := rfl
        have hcoef1 : 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (2 * |σ 0| ^ 2 *
            (τ * (T : ℝ) ^ (2 * α))) = c₀ * |σ 0| ^ 2 * (τ * (T : ℝ) ^ (2 * α)) := by
          dsimp only [c₀]; ring
        have hcoef2 : 2 * ((k : ℝ) * (2 * (k : ℝ) - 1)) * (2 * (L : ℝ) ^ 2 * (T : ℝ) ^ (2 * α) *
            ∫ s in (0 : ℝ)..τ, env s) =
            c₀ * (L : ℝ) ^ 2 * (T : ℝ) ^ (2 * α) * ∫ s in (0 : ℝ)..τ, env s := by
          dsimp only [c₀]; ring
        linarith [hcomb, hmul_ker, hA_eq, hcoef1, hcoef2]
    have henv_step : ∀ r ∈ Ioc 0 (T : ℝ),
        env r ≤ A * r ^ ((1 : ℝ) - 1) +
          w * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * env s := by
      intro r hr
      rw [sub_self, Real.rpow_zero, mul_one]
      rw [show env r = sSup (u '' Icc 0 (min r (T : ℝ))) from ite_eq_right hr.1.le.not_gt]
      refine csSup_le (henv_nonempty r hr.1.le) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hτr : τ ≤ r := hτ.2.trans (min_le_left _ _)
      have hτT : τ ≤ (T : ℝ) := hτ.2.trans (min_le_right _ _)
      have hint_mono : ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s ≤
          ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * env s := by
        have hint_sub : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1) * env (c - v))
            volume 0 c := fun c hc0 ↦ by
          have hm : Measurable (fun v : ℝ ↦ v ^ (β - 1) * env (c - v)) :=
            (measurable_id.pow_const _).mul
              (henv_mono.measurable.comp (measurable_const.sub measurable_id))
          have hsing : IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1)) volume 0 c := by
            apply intervalIntegral.intervalIntegrable_rpow'
            dsimp only [β]
            split_ifs <;> linarith
          refine (hsing.const_mul (M_n ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
          rw [uIoc_of_le hc0] at hv
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (henv_nn _)),
            mul_comm (M_n ^ 2) _]
          exact mul_le_mul_of_nonneg_left (henv_le _) (Real.rpow_nonneg hv.1.le _)
        have hch1 : ∫ s in (0 : ℝ)..τ, (τ - s) ^ (β - 1) * env s =
            ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (τ - v) := by
          have hc := intervalIntegral.integral_comp_sub_left
            (fun v ↦ v ^ (β - 1) * env (τ - v)) τ (a := (0 : ℝ)) (b := τ)
          simpa using hc
        have hch2 : ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * env s =
            ∫ v in (0 : ℝ)..r, v ^ (β - 1) * env (r - v) := by
          have hc := intervalIntegral.integral_comp_sub_left
            (fun v ↦ v ^ (β - 1) * env (r - v)) r (a := (0 : ℝ)) (b := r)
          simpa using hc
        rw [hch1, hch2]
        have hi_τr : ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (τ - v) ≤
            ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (r - v) := by
          refine intervalIntegral_mono_Ioo hτ.1 (hint_sub τ hτ.1)
            ((hint_sub r hr.1.le).mono_set
              (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hτ.1, hτr⟩)))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact mul_le_mul_of_nonneg_left (henv_mono (sub_le_sub_right hτr v))
            (Real.rpow_nonneg hv.1.le _)
        have hi_tail : ∫ v in (0 : ℝ)..τ, v ^ (β - 1) * env (r - v) ≤
            ∫ v in (0 : ℝ)..r, v ^ (β - 1) * env (r - v) := by
          refine intervalIntegral.integral_mono_interval le_rfl hτ.1 hτr ?_
            (hint_sub r hr.1.le)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact mul_nonneg (Real.rpow_nonneg hv.1.le _) (henv_nn _)
        exact hi_τr.trans hi_tail
      exact (hu_step τ hτ.1 hτT).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_mono hw_nn))
    have hgron := fractional_gronwall_rpow_mittagLeffler (γ := 1) hβ_pos zero_lt_one hA_nn
      (fun s _ ↦ henv_nn s) (henv_mono.intervalIntegrable)
      (fun _ _ ↦ hw_nn) (fun _ _ _ _ _ ↦ le_rfl) henv_step (t := (t : ℝ)) ⟨ht_pos, ht⟩ le_rfl
    have ht0_r : ((t : ℝ)) ^ ((1 : ℝ) - 1) = 1 := by simp
    have hml_mono : Real.mittagLeffler β 1 (w * Real.Gamma β * (t : ℝ) ^ β) ≤
        Real.mittagLeffler β 1 (w * Real.Gamma β * (T : ℝ) ^ β) := by
      have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ_pos
      refine mittagLeffler_mono_of_nonneg hβ_pos zero_lt_one (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.coe_nonneg ht hβ_pos.le)
        (mul_nonneg hw_nn hGβ.le)
    have hsq_le_M : (eLpNorm (X t) (2 * k : ℕ) P).toReal ^ 2 ≤ M_sq := by
      rw [← hu_eval t ht]
      refine (hu_le_env (t : ℝ) t.coe_nonneg (by exact_mod_cast ht)).trans (hgron.trans ?_)
      rw [Real.Gamma_one, mul_one, ht0_r, mul_one]
      exact mul_le_mul_of_nonneg_left hml_mono hA_nn
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg]
    exact (Real.sqrt_le_sqrt hsq_le_M).trans (le_max_right _ _)

/-- Uniform-in-`n` pointwise `L^p(P)` moment bound `\eqref{sup2}` (`main.tex:225–227`) for any
solution of the Euler scheme `\eqref{euler}` and any `p ≥ 2`. -/
theorem eulerVolterraSolution_moment_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      ∀ t ≤ T, ∫ ω, |X t ω| ^ p ∂P < C_p := by
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge' p
  obtain ⟨M, hM_nn, hM_bd⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨M ^ p + 1, by positivity, fun {n} hn {X} hX t ht ↦ ?_⟩
  obtain ⟨hX_lp, hX_le⟩ := hM_bd hn hX
  exact lt_of_le_of_lt
    (integral_rpow_abs_le_of_eLpNorm_le (hX_lp t ht) hp_pos hpk hM_nn (hX_le t ht))
    (lt_add_one _)

/-- Exact supremum version of `\eqref{sup2}` (`main.tex:226`): $\sup_{0 \le t \le T}
\mathbb{E}[|X^n_t|^p] < C_p$ uniformly in $n \ge 1$. -/
theorem eulerVolterraSolution_sup_moment_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      (⨆ t : Set.Iic T, ∫ ω, |X t.1 ω| ^ p ∂P) < C_p := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := eulerVolterraSolution_moment_lt hW hc hα_lo hα_hi X₀ hσ hp
  refine ⟨C₀ + 1, by positivity, fun {n} hn {X} hX ↦ ?_⟩
  have hsup_le : (⨆ t : Set.Iic T, ∫ ω, |X t.1 ω| ^ p ∂P) ≤ C₀ :=
    ciSup_le fun t ↦ (hbd hn hX t.1 t.2).le
  exact lt_of_le_of_lt hsup_le (lt_add_one C₀)

/-- Uniform-in-`n` `L^{2k}(P)` time-increment bound for solutions of the Euler scheme
`\eqref{euler}` (`k ≥ 1`). -/
theorem eLpNorm_sub_two_mul_le_of_isEulerVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      ∀ s ≤ T, ∀ t ≤ T,
        (eLpNorm (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P).toReal ≤
          C * Real.sqrt (|(t : ℝ) - (s : ℝ)| ^ (2 * α + 1) +
            if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * |(t : ℝ) - (s : ℝ)| else 0) := by
  obtain ⟨M, hM_nn, hM_bd⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  obtain ⟨C₀, hC₀_pos, hker⟩ := eLpNorm_eulerItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  let M_σ : ℝ := |σ 0| + (L : ℝ) * M
  have hM_σ_nn : 0 ≤ M_σ := by positivity
  let C : ℝ := Real.sqrt (k * (2 * k - 1)) * M_σ * Real.sqrt C₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {n} hn {X} hX s hs t ht ↦ ?_⟩
  obtain ⟨hX_lp, hX_le⟩ := hM_bd hn hX
  have hZ_pred := isStronglyPredictable_etaLeft_comp hX.stronglyPredictable.stronglyAdapted n
  have hG_pred : IsStronglyPredictable ℱ (fun r ω ↦ σ (X (etaLeft n r) ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hZ_pred
  have hG_lp : ∀ u ≤ T, ∀ r ∈ Ioc 0 u,
      MemLp (fun ω ↦ σ (X (etaLeft n r) ω)) (2 * k : ℕ) P := fun u hu r hr ↦
    (memLp_sigma_comp_and_le hσ hk hZ_pred (hX_lp _ ((etaLeft_le n r).trans (hr.2.trans hu)))).1
  have hG_le : ∀ u ≤ T, ∀ r ∈ Ioc 0 u,
      (eLpNorm (fun ω ↦ σ (X (etaLeft n r) ω)) (2 * k : ℕ) P).toReal ≤ M_σ := fun u hu r hr ↦
    (memLp_sigma_comp_and_le hσ hk hZ_pred
      (hX_lp _ ((etaLeft_le n r).trans (hr.2.trans hu)))).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hX_le _ ((etaLeft_le n r).trans (hr.2.trans hu))) L.coe_nonneg))
  have hord : ∀ u v : ℝ≥0, u ≤ v → v ≤ T →
      (eLpNorm (fun ω ↦ X v ω - X u ω) (2 * k : ℕ) P).toReal ≤
        C * Real.sqrt (((v : ℝ) - (u : ℝ)) ^ (2 * α + 1) +
          if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((v : ℝ) - (u : ℝ)) else 0) := by
    intro u v huv hvT
    have huT : u ≤ T := huv.trans hvT
    have hae : (fun ω ↦ X v ω - X u ω) =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun r ω' ↦ eulerVolterraKernel n α (v : ℝ) (r : ℝ) *
          σ (X (etaLeft n r) ω')) v ω -
        hW.itoIntegral (fun r ω' ↦ eulerVolterraKernel n α (u : ℝ) (r : ℝ) *
          σ (X (etaLeft n r) ω')) u ω := by
      filter_upwards [hX.eq_ae v hvT, hX.eq_ae u huT] with ω hv hu
      rw [hv, hu]; ring
    rw [eLpNorm_congr_ae hae]
    refine (hker hn hk huv hG_pred (hG_lp v hvT) hM_σ_nn (hG_le v hvT)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    dsimp only [C]; linarith
  rcases le_total s t with hst | hts
  · have hdt : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    simpa only [abs_of_nonneg hdt] using hord s t hst ht
  · have hds : 0 ≤ (s : ℝ) - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast hts)
    have hneg : (fun ω ↦ X t ω - X s ω) = -(fun ω ↦ X s ω - X t ω) := by
      ext ω; simp [Pi.neg_apply]
    rw [hneg, eLpNorm_neg, abs_sub_comm, abs_of_nonneg hds]
    exact hord t s hts hs

/-- Repaired `L^p(P)` time-increment bound `\eqref{rglo}` (`main.tex:229–231`) for any solution of
the Euler scheme `\eqref{euler}` and any `p ≥ 2`, including the exact boundary term
$\mathbf{1}_{\alpha \ge 0} n^{-p\alpha} |t - s|^{p/2}$ required for $\alpha \in [0, 1/2)$. -/
theorem eulerVolterraSolution_increment_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      ∀ s ≤ T, ∀ t ≤ T,
        ∫ ω, |X t ω - X s ω| ^ p ∂P ≤
          C_p * (|(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) +
            if 0 ≤ α then (n : ℝ) ^ (-(p * α)) * |(t : ℝ) - (s : ℝ)| ^ (p / 2) else 0) := by
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge' p
  obtain ⟨_, _, hM_bd⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  obtain ⟨C, hC_pos, hinc⟩ :=
    eLpNorm_sub_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨C ^ p * (2 : ℝ) ^ (p / 2) + 1, by positivity, fun {n} hn {X} hX s hs t ht ↦ ?_⟩
  obtain ⟨hX_lp, _⟩ := hM_bd hn hX
  have hdiff_lp : MemLp (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P :=
    (hX_lp t ht).sub (hX_lp s hs)
  let A : ℝ := |(t : ℝ) - (s : ℝ)| ^ (2 * α + 1)
  let B : ℝ := if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * |(t : ℝ) - (s : ℝ)| else 0
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (abs_nonneg _) _
  have hB_nn : 0 ≤ B := by dsimp only [B]; split_ifs <;> positivity
  have hR_nn : 0 ≤ C * Real.sqrt (A + B) := by positivity
  have hint := integral_rpow_abs_le_of_eLpNorm_le hdiff_lp hp_pos hpk hR_nn (hinc hn hX s hs t ht)
  have hsqrt_pow : (C * Real.sqrt (A + B)) ^ p = C ^ p * (A + B) ^ (p / 2) := by
    rw [Real.mul_rpow hC_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (add_nonneg hA_nn hB_nn), show (1 / 2 : ℝ) * p = p / 2 by ring]
  have hrpow_max : (A + B) ^ (p / 2) ≤ (2 : ℝ) ^ (p / 2) * (A ^ (p / 2) + B ^ (p / 2)) := by
    have hAB_le : A + B ≤ 2 * max A B := by linarith [le_max_left A B, le_max_right A B]
    have hm_nn : 0 ≤ max A B := le_trans hA_nn (le_max_left _ _)
    have hp2_nn : 0 ≤ p / 2 := by positivity
    calc (A + B) ^ (p / 2)
        ≤ (2 * max A B) ^ (p / 2) := Real.rpow_le_rpow (add_nonneg hA_nn hB_nn) hAB_le hp2_nn
      _ = (2 : ℝ) ^ (p / 2) * (max A B) ^ (p / 2) := Real.mul_rpow (by norm_num) hm_nn
      _ = (2 : ℝ) ^ (p / 2) * max (A ^ (p / 2)) (B ^ (p / 2)) := by
          rcases le_total A B with hAB | hBA
          · rw [max_eq_right hAB, max_eq_right (Real.rpow_le_rpow hA_nn hAB hp2_nn)]
          · rw [max_eq_left hBA, max_eq_left (Real.rpow_le_rpow hB_nn hBA hp2_nn)]
      _ ≤ (2 : ℝ) ^ (p / 2) * (A ^ (p / 2) + B ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hB_nn _))
            (le_add_of_nonneg_left (Real.rpow_nonneg hA_nn _))) (by positivity)
  have hApow : A ^ (p / 2) = |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
    dsimp only [A]
    rw [← Real.rpow_mul (abs_nonneg _), show (2 * α + 1) * (p / 2) = p * (α + 1 / 2) by ring]
  have hBpow : B ^ (p / 2) =
      if 0 ≤ α then (n : ℝ) ^ (-(p * α)) * |(t : ℝ) - (s : ℝ)| ^ (p / 2) else 0 := by
    dsimp only [B]
    split_ifs with hα0
    · rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (abs_nonneg _),
        ← Real.rpow_mul (Nat.cast_nonneg n), show -(2 * α) * (p / 2) = -(p * α) by ring]
    · simp [Real.zero_rpow (by linarith : p / 2 ≠ 0)]
  rw [hsqrt_pow] at hint
  rw [hApow, hBpow] at hrpow_max
  refine hint.trans ((mul_le_mul_of_nonneg_left hrpow_max (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by split_ifs <;> positivity))

/-- Uniform-in-`n` `L^{2k}(P)` one-step grid increment bound
$\|X^n_s - X^n_{\eta_n(s)}\|_{2k} \le C n^{-(\alpha + 1/2)}$ for `etaGrid` and `etaLeft`. -/
theorem eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      ∀ s ≤ T,
        (eLpNorm (fun ω ↦ X s ω -
          X ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω) (2 * k : ℕ) P).toReal ≤
            C * (n : ℝ) ^ (-(α + 1 / 2)) ∧
        (eLpNorm (fun ω ↦ X s ω - X (etaLeft n s) ω) (2 * k : ℕ) P).toReal ≤
            C * (n : ℝ) ^ (-(α + 1 / 2)) := by
  obtain ⟨C₀, hC₀_pos, hinc⟩ :=
    eLpNorm_sub_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun {n} hn {X} hX s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbd_dt : ∀ u : ℝ≥0, u ≤ T → |(s : ℝ) - (u : ℝ)| ≤ (n : ℝ)⁻¹ →
      (eLpNorm (fun ω ↦ X s ω - X u ω) (2 * k : ℕ) P).toReal ≤
        (C₀ * Real.sqrt 2) * (n : ℝ) ^ (-(α + 1 / 2)) := by
    intro u hu hdt
    have h1 := hinc hn hX u hu s hs
    have hpow1 : |(s : ℝ) - (u : ℝ)| ^ (2 * α + 1) ≤ (n : ℝ) ^ (-(2 * α + 1)) := by
      have h := Real.rpow_le_rpow (abs_nonneg _) hdt (by linarith : 0 ≤ 2 * α + 1)
      rwa [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, neg_one_mul] at h
    have hterm2 : (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * |(s : ℝ) - (u : ℝ)| else 0) ≤
        (n : ℝ) ^ (-(2 * α + 1)) := by
      split_ifs with hα0
      · calc (n : ℝ) ^ (-(2 * α)) * |(s : ℝ) - (u : ℝ)|
            ≤ (n : ℝ) ^ (-(2 * α)) * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hdt (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-(2 * α + 1)) := by
              rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; ring_nf
      · exact Real.rpow_nonneg hn_pos.le _
    have hsqrt : Real.sqrt (|(s : ℝ) - (u : ℝ)| ^ (2 * α + 1) +
          if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * |(s : ℝ) - (u : ℝ)| else 0) ≤
        Real.sqrt 2 * (n : ℝ) ^ (-(α + 1 / 2)) := by
      refine (Real.sqrt_le_sqrt (add_le_add hpow1 hterm2)).trans_eq ?_
      rw [← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
        ← Real.rpow_mul hn_pos.le]
      ring_nf
    exact h1.trans ((mul_le_mul_of_nonneg_left hsqrt hC₀_pos.le).trans_eq (by ring))
  have heta_g_le : (⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ : ℝ≥0) ≤ T :=
    (show etaGrid n (s : ℝ) ≤ (s : ℝ) from etaGrid_le hn s.coe_nonneg).trans
      (by exact_mod_cast hs)
  have hdt_g : |(s : ℝ) - (⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ : ℝ≥0)| ≤ (n : ℝ)⁻¹ := by
    change |(s : ℝ) - etaGrid n (s : ℝ)| ≤ (n : ℝ)⁻¹
    rw [abs_of_nonneg (self_sub_etaGrid_nonneg hn s.coe_nonneg)]
    exact self_sub_etaGrid_le_inv hn (s : ℝ)
  exact ⟨hbd_dt _ heta_g_le hdt_g,
    hbd_dt _ ((etaLeft_le n s).trans hs) (self_sub_etaLeft_le_inv hn s)⟩

/-- Uniform `L^p(P)` one-step grid increment bound for any solution of `\eqref{euler}` and any
`p ≥ 2` (`n^{-p(\alpha + 1/2)}` rate on `etaGrid` and `etaLeft`). -/
theorem eulerVolterraSolution_grid_increment_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X →
      ∀ s ≤ T,
        ∫ ω, |X s ω - X ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ ω| ^ p ∂P ≤
          C_p * (n : ℝ) ^ (-(p * (α + 1 / 2))) ∧
        ∫ ω, |X s ω - X (etaLeft n s) ω| ^ p ∂P ≤
          C_p * (n : ℝ) ^ (-(p * (α + 1 / 2))) := by
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge' p
  obtain ⟨_, _, hM_bd⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  obtain ⟨C, hC_pos, hinc⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ hk
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨C ^ p + 1, by positivity, fun {n} hn {X} hX s hs ↦ ?_⟩
  obtain ⟨hX_lp, _⟩ := hM_bd hn hX
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_nn : 0 ≤ C * (n : ℝ) ^ (-(α + 1 / 2)) :=
    mul_nonneg hC_pos.le (Real.rpow_nonneg hn_pos.le _)
  have hpow_eq : (C * (n : ℝ) ^ (-(α + 1 / 2))) ^ p = C ^ p * (n : ℝ) ^ (-(p * (α + 1 / 2))) := by
    rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have heta_g_le : (⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩ : ℝ≥0) ≤ T :=
    (show etaGrid n (s : ℝ) ≤ (s : ℝ) from etaGrid_le hn s.coe_nonneg).trans
      (by exact_mod_cast hs)
  have hg := integral_rpow_abs_le_of_eLpNorm_le ((hX_lp s hs).sub (hX_lp _ heta_g_le))
    hp_pos hpk hR_nn (hinc hn hX s hs).1
  have hl := integral_rpow_abs_le_of_eLpNorm_le
    ((hX_lp s hs).sub (hX_lp (etaLeft n s) ((etaLeft_le n s).trans hs)))
    hp_pos hpk hR_nn (hinc hn hX s hs).2
  rw [hpow_eq] at hg hl
  exact ⟨hg.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
      (Real.rpow_nonneg hn_pos.le _)),
    hl.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
      (Real.rpow_nonneg hn_pos.le _))⟩

end

end

end Papers.arxiv_2203_02460
