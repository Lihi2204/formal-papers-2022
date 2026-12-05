module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilio De Santis, Fabio Spizzichino,
   "Existence and construction of voting situations concordant with ranking patterns",
   arXiv:2205.15679v1, https://arxiv.org/abs/2205.15679v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2205_15679.LoadSharing

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Conditional Hazard Rates and Residual-Law Factorization of `lsMeasure`

Formalization of the multivariate conditional hazard rate (m.c.h.r.) characterization and
conditional residual-law factorization for order-dependent load-sharing models (Appendix,
`main.tex:2314-2361`, eqs. `DefMCHR`, `DefMCHR2`, `DefTHLSMNv`) of Emilio De Santis and Fabio
Spizzichino, *Existence and construction of voting situations concordant with ranking patterns*
(`arXiv:2205.15679`).

## Main declarations

* `mchr_empty_lsMeasure`: initial multivariate conditional hazard rate `λ_j(t | ∅) = μ_j(∅)` on
  `lsMeasure M` (eq. `DefMCHR2`).
* `residualEmb`, `residualIdx`, `PrefixTuple.appendResidual`, `OrderDependentLS.afterPrefix`:
  residual `(m - k)`-component order-dependent load-sharing model after prefix `t₀`.
* `appendResidualPerm`, `lsPermWeight_appendResidualPerm`: exact bijection between permutations
  extending `t₀` and residual permutations, together with multiplicative weight factorization.
* `prefixTimes`, `lastCoord`, `lastPrefixTime`, `residualTimes`, `splitTimes`, `lsPrefixTimeLaw`,
  `cond_prefixEvent_map_prefixTimes_residualTimes_lsMeasure`,
  `cond_prefixEvent_map_residualTimes_lsMeasure`: exact conditional product-law factorization
  directly on `lsMeasure M` showing that, conditional on `prefixEvent t₀`, the shifted residual
  failure times are independent of the first `k` failure times and have law
  `lsMeasure (M.afterPrefix k hk t₀)`.
* `prefixWindowEvent`, `mchr_cond_lsMeasure_direct`, `orderedBox`, `lsPrefixTimeLaw_orderedBox_pos`,
  `mchr_cond_lsMeasure_orderedBox`, `mchr_cond_lsMeasure`: direct conditional m.c.h.r. limit
  `λ_j(t | t₀; t_1, ..., t_k) = μ_j(t₀)` certified directly on `lsMeasure M` for every `k < m`
  (eqs. `DefMCHR`, `DefTHLSMNv`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### Initial multivariate conditional hazard rates (eq. `DefMCHR2`) -/

private theorem tendsto_inv_mul_one_sub_exp (r : ℝ) :
    Tendsto (fun Δt : ℝ ↦ Δt⁻¹ * (1 - Real.exp (-(r * Δt))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
  have hd : HasDerivAt (fun a : ℝ ↦ -Real.exp (-(r * a))) r 0 := by
    simpa using ProbabilityTheory.hasDerivAt_neg_exp_mul_exp (r := r) (x := 0)
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr'
    (eventually_nhdsWithin_of_forall fun Δt _ ↦ ?_)
  simp only [slope_def_field, sub_zero, mul_zero, neg_zero, Real.exp_zero, sub_neg_eq_add,
    div_eq_inv_mul]; ring

private theorem tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem fin_Iic_zero' {m : ℕ} (hm : 0 < m) :
    Finset.Iic (⟨0, hm⟩ : Fin m) = {⟨0, hm⟩} := by
  ext r; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]; omega

private theorem cumSumEquiv_zero {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) (s : Fin m → ℝ) :
    cumSumEquiv π s (π ⟨0, hm⟩) = s ⟨0, hm⟩ := by
  rw [cumSumEquiv_apply_perm, fin_Iic_zero' hm, Finset.sum_singleton]

private theorem lsExpPi_single_zero {m : ℕ} (hm : 0 < m) (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) (I : Set ℝ) :
    lsExpPi M π (Set.univ.pi fun k : Fin m ↦ if k.1 = 0 then I else Set.univ) =
      ProbabilityTheory.expMeasure (M.totalRate 0 hm (PrefixTuple.empty m)) I := by
  have := lsExpFactor_prob M π
  rw [lsExpPi_def, Measure.pi_pi, Finset.prod_eq_single (⟨0, hm⟩ : Fin m)]
  · simp only [↓reduceIte, PrefixTuple.eq_empty (PrefixTuple.ofPerm π 0 (le_of_lt hm))]
  · intro k _ hne; simp [show k.1 ≠ 0 from fun h0 ↦ hne (Fin.ext h0)]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem lsConeMeasure_all_gt {m : ℕ} (hm : 0 < m) (M : OrderDependentLS m)
    (π : Equiv.Perm (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    lsConeMeasure M π {x : Fin m → ℝ | ∀ i, t < x i} =
      ENNReal.ofReal (Real.exp (-(M.totalRate 0 hm (PrefixTuple.empty m) * t))) := by
  rw [lsConeMeasure_eq_map_lsExpPi, Measure.map_apply (measurable_cumSumEquiv π)
    (measurableSet_all_gt t)]
  have hbox : cumSumEquiv π ⁻¹' {x : Fin m → ℝ | ∀ i, t < x i} =ᵐ[lsExpPi M π]
      Set.univ.pi (fun k : Fin m ↦ if k.1 = 0 then Set.Ioi t else Set.univ) := by
    filter_upwards [lsExpPi_ae_pos M π] with s hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun hall k ↦ ?_, fun hbox i ↦ ?_⟩
    · split_ifs with hk
      · rw [show k = ⟨0, hm⟩ from Fin.ext hk, ← cumSumEquiv_zero hm π s]; exact hall _
      · trivial
    · have hle := (cumSumEquiv_mem_permEvent π hs).monotone
        (show (⟨0, hm⟩ : Fin m) ≤ π.symm i from Nat.zero_le _)
      dsimp only at hle; rw [cumSumEquiv_zero hm π s, Equiv.apply_symm_apply] at hle
      exact lt_of_lt_of_le (by simpa using hbox ⟨0, hm⟩) hle
  rw [measure_congr hbox, lsExpPi_single_zero hm M π,
    expMeasure_Ioi_of_nonneg (M.totalRate_pos' _ _ _) ht]

private theorem lsConeMeasure_first_hit_eq {m : ℕ} (hm : 0 < m) (M : OrderDependentLS m)
    {π : Equiv.Perm (Fin m)} {j : Fin m} (hπ0 : π ⟨0, hm⟩ = j)
    {t Δt : ℝ} (ht : 0 ≤ t) (hΔ : 0 < Δt) :
    lsConeMeasure M π ({x : Fin m → ℝ | ∀ i, t < x i} ∩ {x | x j ≤ t + Δt}) =
      ENNReal.ofReal (Real.exp (-(M.totalRate 0 hm (PrefixTuple.empty m) * t)) *
        (1 - Real.exp (-(M.totalRate 0 hm (PrefixTuple.empty m) * Δt)))) := by
  rw [lsConeMeasure_eq_map_lsExpPi, Measure.map_apply (measurable_cumSumEquiv π)
    ((measurableSet_all_gt t).inter (measurableSet_le (measurable_pi_apply j) measurable_const))]
  have hbox :
      cumSumEquiv π ⁻¹' ({x : Fin m → ℝ | ∀ i, t < x i} ∩ {x | x j ≤ t + Δt}) =ᵐ[lsExpPi M π]
        Set.univ.pi (fun k : Fin m ↦ if k.1 = 0 then Set.Ioc t (t + Δt) else Set.univ) := by
    filter_upwards [lsExpPi_ae_pos M π] with s hs
    have hxj : cumSumEquiv π s j = s ⟨0, hm⟩ := by rw [← hπ0, cumSumEquiv_zero hm π s]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_univ_pi]
    refine ⟨fun ⟨hall, hle⟩ k ↦ ?_, fun hmem ↦ ?_⟩
    · split_ifs with hk
      · rw [show k = ⟨0, hm⟩ from Fin.ext hk, ← hxj]; exact ⟨hall j, hle⟩
      · trivial
    · have h0 : t < s ⟨0, hm⟩ ∧ s ⟨0, hm⟩ ≤ t + Δt := by simpa using hmem ⟨0, hm⟩
      refine ⟨fun i ↦ ?_, by rw [hxj]; exact h0.2⟩
      have hle := (cumSumEquiv_mem_permEvent π hs).monotone
        (show (⟨0, hm⟩ : Fin m) ≤ π.symm i from Nat.zero_le _)
      dsimp only at hle; rw [hπ0, hxj, Equiv.apply_symm_apply] at hle
      exact lt_of_lt_of_le h0.1 hle
  rw [measure_congr hbox, lsExpPi_single_zero hm M π,
    expMeasure_Ioc_of_nonneg (M.totalRate_pos' _ _ _) ht (by linarith)]
  congr 1; rw [mul_add, neg_add, Real.exp_add]; ring

private theorem lsConeMeasure_later_hit_le {m : ℕ} (hm : 0 < m) (hm1 : 1 < m)
    (M : OrderDependentLS m) {π : Equiv.Perm (Fin m)} {j : Fin m} (hπ0 : π ⟨0, hm⟩ ≠ j)
    {t Δt : ℝ} (ht : 0 ≤ t) (hΔ : 0 < Δt) :
    lsConeMeasure M π ({x : Fin m → ℝ | ∀ i, t < x i} ∩ {x | x j ≤ t + Δt}) ≤
      ENNReal.ofReal (Real.exp (-(M.totalRate 0 hm (PrefixTuple.empty m) * t)) *
        (1 - Real.exp (-(M.totalRate 0 hm (PrefixTuple.empty m) * Δt)))) *
      ENNReal.ofReal
        (1 - Real.exp (-(M.totalRate 1 hm1 (PrefixTuple.ofPerm π 1 (le_of_lt hm1)) * Δt))) := by
  have := lsExpFactor_prob M π
  rw [lsConeMeasure_eq_map_lsExpPi, Measure.map_apply (measurable_cumSumEquiv π)
    ((measurableSet_all_gt t).inter (measurableSet_le (measurable_pi_apply j) measurable_const))]
  let box : Set (Fin m → ℝ) := Set.univ.pi fun k : Fin m ↦
    if k.1 = 0 then Set.Ioc t (t + Δt) else if k.1 = 1 then Set.Ioc 0 Δt else Set.univ
  have hsub :
      cumSumEquiv π ⁻¹' ({x : Fin m → ℝ | ∀ i, t < x i} ∩ {x | x j ≤ t + Δt}) ≤ᵐ[lsExpPi M π]
        box := by
    filter_upwards [lsExpPi_ae_pos M π] with s hs
    rintro ⟨hall, (hle : cumSumEquiv π s j ≤ t + Δt)⟩ k _
    have hs0_gt : t < s ⟨0, hm⟩ := by
      have h0 := hall (π ⟨0, hm⟩); rwa [cumSumEquiv_zero hm π s] at h0
    have hr1 : 1 ≤ (π.symm j).1 := by
      by_contra h0
      exact hπ0 (by rw [← (Fin.ext (show (π.symm j).1 = 0 by omega) : π.symm j = ⟨0, hm⟩),
        Equiv.apply_symm_apply])
    have hsum01 : s ⟨0, hm⟩ + s ⟨1, hm1⟩ ≤ cumSumEquiv π s j := by
      have hpair : ({⟨0, hm⟩, ⟨1, hm1⟩} : Finset (Fin m)) ⊆ Finset.Iic (π.symm j) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_Iic.mpr (Nat.zero_le _)
        · exact Finset.mem_Iic.mpr hr1
      calc s ⟨0, hm⟩ + s ⟨1, hm1⟩
          = ∑ r ∈ ({⟨0, hm⟩, ⟨1, hm1⟩} : Finset (Fin m)), s r :=
            (Finset.sum_pair (by simp [Fin.ext_iff])).symm
        _ ≤ ∑ r ∈ Finset.Iic (π.symm j), s r :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun r _ _ ↦ le_of_lt (hs r)
    dsimp only [box]; split_ifs with hk0 hk1
    · rw [show k = ⟨0, hm⟩ from Fin.ext hk0]; exact ⟨hs0_gt, by linarith [hs ⟨1, hm1⟩]⟩
    · rw [show k = ⟨1, hm1⟩ from Fin.ext hk1]; exact ⟨hs ⟨1, hm1⟩, by linarith⟩
    · trivial
  calc lsExpPi M π (cumSumEquiv π ⁻¹' ({x : Fin m → ℝ | ∀ i, t < x i} ∩ {x | x j ≤ t + Δt}))
      ≤ lsExpPi M π box := measure_mono_ae hsub
    _ = ∏ k : Fin m, ProbabilityTheory.expMeasure
          (M.totalRate k.1 k.2 (PrefixTuple.ofPerm π k.1 (le_of_lt k.2)))
          (if k.1 = 0 then Set.Ioc t (t + Δt) else if k.1 = 1 then Set.Ioc 0 Δt else Set.univ) := by
        rw [lsExpPi_def, Measure.pi_pi]
    _ = ProbabilityTheory.expMeasure (M.totalRate 0 hm (PrefixTuple.empty m)) (Set.Ioc t (t + Δt)) *
        ProbabilityTheory.expMeasure (M.totalRate 1 hm1 (PrefixTuple.ofPerm π 1 (le_of_lt hm1)))
          (Set.Ioc 0 Δt) := by
        rw [← Finset.prod_subset (Finset.subset_univ ({⟨0, hm⟩, ⟨1, hm1⟩} : Finset (Fin m)))]
        · rw [Finset.prod_pair (by simp [Fin.ext_iff])]
          simp [PrefixTuple.eq_empty (PrefixTuple.ofPerm π 0 (le_of_lt hm))]
        · intro k _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hnot
          simp [hnot.1, hnot.2]
    _ = _ := by
        rw [expMeasure_Ioc_of_nonneg (M.totalRate_pos' _ _ _) ht (by linarith),
          expMeasure_Ioc_of_nonneg (M.totalRate_pos' _ _ _) le_rfl (le_of_lt hΔ)]
        congr 1
        · congr 1; rw [mul_add, neg_add, Real.exp_add]; ring
        · congr 1; simp

private theorem sum_first_permWeight_mul_totalRate {m : ℕ} (hm : 0 < m)
    (M : OrderDependentLS m) (j : Fin m) :
    (∑ π : Equiv.Perm (Fin m),
      if π ⟨0, hm⟩ = j then lsPermWeight M π * M.totalRate 0 hm (PrefixTuple.empty m) else 0) =
      M.rate 0 hm (PrefixTuple.empty m) j (by simp) := by
  let t₁ : PrefixTuple m 1 := (PrefixTuple.empty m).snoc j (by simp)
  have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ π ⟨0, hm⟩ = j) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ PrefixTuple.ofPerm π 1 hm = t₁) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ Subtype.ext (funext fun r ↦ ?_), fun h ↦ ?_⟩
    · rw [show r = ⟨0, Nat.one_pos⟩ from Fin.ext (by have := r.2; omega)]
      simpa [PrefixTuple.ofPerm_apply, t₁, PrefixTuple.snoc_apply] using h
    · have h0 := congrArg (fun u : PrefixTuple m 1 ↦ u.1 ⟨0, Nat.one_pos⟩) h
      simpa [PrefixTuple.ofPerm_apply, t₁, PrefixTuple.snoc_apply] using h0
  rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_lsPermWeight_of_prefix,
    lsPrefixWeight_snoc M 0 hm (PrefixTuple.empty m) j (by simp), lsPrefixWeight_zero, one_mul]
  exact div_mul_cancel₀ _ (ne_of_gt (M.totalRate_pos' _ _ _))

/-- Initial multivariate conditional hazard rate `λ_j(t | ∅) = μ_j(∅)` for `lsMeasure M`
(eq. `DefMCHR2`). -/
theorem mchr_empty_lsMeasure {m : ℕ} (hm : 0 < m) (M : OrderDependentLS m) (j : Fin m)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto
      (fun Δt : ℝ ↦
        Δt⁻¹ * ((lsMeasure M)[|{x : Fin m → ℝ | ∀ i, t < x i}]).real {x | x j ≤ t + Δt})
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.rate 0 hm (PrefixTuple.empty m) j (by simp))) := by
  let S : Set (Fin m → ℝ) := {x | ∀ i, t < x i}
  let M₀ := M.totalRate 0 hm (PrefixTuple.empty m)
  have hM₀_pos : 0 < M₀ := M.totalRate_pos' _ _ _
  have hexp_pos : 0 < Real.exp (-(M₀ * t)) := Real.exp_pos _
  have hexp_ne : Real.exp (-(M₀ * t)) ≠ 0 := ne_of_gt hexp_pos
  have hS_val : lsMeasure M S = ENNReal.ofReal (Real.exp (-(M₀ * t))) := by
    dsimp only [S]; rw [lsMeasure_apply]; simp_rw [lsConeMeasure_all_gt hm M _ ht, ← Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ lsPermWeight_nonneg M π),
      sum_lsPermWeight_eq_one, ENNReal.ofReal_one, one_mul]
  let term : Equiv.Perm (Fin m) → ℝ → ℝ := fun π Δt ↦
    lsPermWeight M π * (Δt⁻¹ * (Real.exp (-(M₀ * t)))⁻¹ *
      (lsConeMeasure M π (S ∩ {x | x j ≤ t + Δt})).toReal)
  have hlim_sum : Tendsto (fun Δt ↦ ∑ π : Equiv.Perm (Fin m), term π Δt)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ π : Equiv.Perm (Fin m),
        if π ⟨0, hm⟩ = j then lsPermWeight M π * M₀ else 0)) := by
    refine tendsto_finset_sum' _ _ _ fun π _ ↦ ?_
    by_cases hπ0 : π ⟨0, hm⟩ = j
    · simp only [hπ0, ↓reduceIte]
      refine ((tendsto_inv_mul_one_sub_exp M₀).const_mul (lsPermWeight M π)).congr'
        (eventually_nhdsWithin_of_forall fun Δt (hΔ : 0 < Δt) ↦ ?_)
      simp only [term, S]
      rw [lsConeMeasure_first_hit_eq hm M hπ0 ht hΔ, ENNReal.toReal_ofReal
        (mul_nonneg (le_of_lt hexp_pos) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))]
      field_simp [hexp_ne]; rfl
    · simp only [hπ0, ↓reduceIte]
      have hm1 : 1 < m := by
        by_contra hle; have : m = 1 := by omega
        subst this; exact hπ0 (Subsingleton.elim _ _)
      let r₁ := M.totalRate 1 hm1 (PrefixTuple.ofPerm π 1 (le_of_lt hm1))
      have hr₁_pos : 0 < r₁ := M.totalRate_pos' _ _ _
      have hupper : Tendsto (fun Δt : ℝ ↦
          lsPermWeight M π * (Δt⁻¹ * (1 - Real.exp (-(M₀ * Δt)))) *
            (1 - Real.exp (-(r₁ * Δt)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun Δt : ℝ ↦ 1 - Real.exp (-(r₁ * Δt))) := by fun_prop
        simpa using ((tendsto_inv_mul_one_sub_exp M₀).const_mul (lsPermWeight M π)).mul
          ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (eventually_nhdsWithin_of_forall fun Δt (hΔ : 0 < Δt) ↦
          mul_nonneg (lsPermWeight_nonneg M π) (mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hΔ)) (inv_nonneg.mpr (le_of_lt hexp_pos)))
            ENNReal.toReal_nonneg))
        (eventually_nhdsWithin_of_forall fun Δt (hΔ : 0 < Δt) ↦ ?_)
      have htoReal : (lsConeMeasure M π (S ∩ {x | x j ≤ t + Δt})).toReal ≤
          Real.exp (-(M₀ * t)) * (1 - Real.exp (-(M₀ * Δt))) * (1 - Real.exp (-(r₁ * Δt))) := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (lsConeMeasure_later_hit_le hm hm1 M hπ0 ht hΔ)
        rwa [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hexp_pos)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))),
          ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))] at h
      have hc_nn : 0 ≤ lsPermWeight M π * (Δt⁻¹ * (Real.exp (-(M₀ * t)))⁻¹) :=
        mul_nonneg (lsPermWeight_nonneg M π)
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hΔ)) (inv_nonneg.mpr (le_of_lt hexp_pos)))
      have hle := mul_le_mul_of_nonneg_left htoReal hc_nn
      calc term π Δt = _ := by simp only [term]; ring
        _ ≤ _ := hle
        _ = _ := by field_simp [hexp_ne]
  rw [sum_first_permWeight_mul_totalRate hm M j] at hlim_sum
  refine hlim_sum.congr' (eventually_nhdsWithin_of_forall fun Δt _ ↦ ?_)
  dsimp only; symm
  rw [measureReal_def, cond_apply (measurableSet_all_gt t),
    show {x : Fin m → ℝ | ∀ i, t < x i} = S from rfl, hS_val, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (le_of_lt hexp_pos), lsMeasure_apply,
    ENNReal.toReal_sum (fun π _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lsPermWeight_nonneg M π)]
  simp only [term]; ring

/-! ### Residual indexing and `OrderDependentLS.afterPrefix` -/

/-- Order embedding of `Fin (m - k)` onto the surviving components `t₀.toFinsetᶜ`. -/
def residualEmb {m k : ℕ} (t₀ : PrefixTuple m k) : Fin (m - k) ↪o Fin m :=
  t₀.toFinsetᶜ.orderEmbOfFin (by rw [Finset.card_compl, t₀.card_toFinset, Fintype.card_fin])

theorem residualEmb_not_mem {m k : ℕ} (t₀ : PrefixTuple m k) (i : Fin (m - k)) :
    residualEmb t₀ i ∉ t₀.toFinset :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem t₀.toFinsetᶜ _ i)

theorem exists_residualEmb_eq {m k : ℕ} (t₀ : PrefixTuple m k) {j : Fin m}
    (hj : j ∉ t₀.toFinset) : ∃ i : Fin (m - k), residualEmb t₀ i = j := by
  have hjc : j ∈ ((t₀.toFinsetᶜ : Finset (Fin m)) : Set (Fin m)) :=
    Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rwa [← Finset.range_orderEmbOfFin t₀.toFinsetᶜ
    (by rw [Finset.card_compl, t₀.card_toFinset, Fintype.card_fin])] at hjc

/-- Index in `Fin (m - k)` corresponding to a surviving component `j ∉ t₀.toFinset`. -/
noncomputable def residualIdx {m k : ℕ} (t₀ : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t₀.toFinset) : Fin (m - k) := (exists_residualEmb_eq t₀ hj).choose

@[simp]
theorem residualEmb_residualIdx {m k : ℕ} (t₀ : PrefixTuple m k) (j : Fin m)
    (hj : j ∉ t₀.toFinset) : residualEmb t₀ (residualIdx t₀ j hj) = j :=
  (exists_residualEmb_eq t₀ hj).choose_spec

@[simp]
theorem residualIdx_residualEmb {m k : ℕ} (t₀ : PrefixTuple m k) (i : Fin (m - k)) :
    residualIdx t₀ (residualEmb t₀ i) (residualEmb_not_mem t₀ i) = i :=
  (residualEmb t₀).injective (residualEmb_residualIdx t₀ _ _)

/-- Concatenate a prefix `t₀ : PrefixTuple m k` with an embedded residual prefix `u`. -/
def PrefixTuple.appendResidual {m k r : ℕ} (t₀ : PrefixTuple m k) (u : PrefixTuple (m - k) r) :
    PrefixTuple m (k + r) :=
  ⟨fun i ↦ if h : i.1 < k then t₀.1 ⟨i.1, h⟩ else residualEmb t₀ (u.1 ⟨i.1 - k, by omega⟩), by
    intro a b hab; dsimp only at hab; split_ifs at hab with ha hb hb
    · exact Fin.ext (Fin.mk.inj (t₀.2 hab))
    · exact absurd ((PrefixTuple.mem_toFinset_iff t₀ _).mpr ⟨⟨a.1, ha⟩, hab⟩)
        (residualEmb_not_mem t₀ _)
    · exact absurd ((PrefixTuple.mem_toFinset_iff t₀ _).mpr ⟨⟨b.1, hb⟩, hab.symm⟩)
        (residualEmb_not_mem t₀ _)
    · have h1 := congrArg Fin.val (u.2 ((residualEmb t₀).injective hab))
      dsimp only at h1; exact Fin.ext (by omega)⟩

theorem residualEmb_not_mem_appendResidual {m k r : ℕ} (t₀ : PrefixTuple m k)
    (u : PrefixTuple (m - k) r) {j' : Fin (m - k)} (hj' : j' ∉ u.toFinset) :
    residualEmb t₀ j' ∉ (t₀.appendResidual u).toFinset := fun hmem ↦ by
  rcases (PrefixTuple.mem_toFinset_iff _ _).mp hmem with ⟨i, hi⟩
  simp only [PrefixTuple.appendResidual] at hi; split_ifs at hi with h
  · exact residualEmb_not_mem t₀ j' ((PrefixTuple.mem_toFinset_iff t₀ _).mpr ⟨⟨i.1, h⟩, hi⟩)
  · exact hj' ((PrefixTuple.mem_toFinset_iff u j').mpr
      ⟨⟨i.1 - k, by omega⟩, (residualEmb t₀).injective hi⟩)

private theorem sum_afterPrefix_rates {m k r : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (hr : r < m - k) (t₀ : PrefixTuple m k) (u : PrefixTuple (m - k) r) :
    (∑ j' : {j' : Fin (m - k) // j' ∉ u.toFinset},
      M.rate (k + r) (by omega) (t₀.appendResidual u) (residualEmb t₀ j'.1)
        (residualEmb_not_mem_appendResidual t₀ u j'.2)) =
    M.totalRate (k + r) (by omega) (t₀.appendResidual u) := by
  have hnot_t₀ : ∀ j : {j : Fin m // j ∉ (t₀.appendResidual u).toFinset}, j.1 ∉ t₀.toFinset :=
    fun j hj ↦ j.2 <| by
      rcases (PrefixTuple.mem_toFinset_iff t₀ j.1).mp hj with ⟨i, hi⟩
      exact (PrefixTuple.mem_toFinset_iff _ _).mpr
        ⟨⟨i.1, by omega⟩, by simp [PrefixTuple.appendResidual, i.2, hi]⟩
  have hnot_u : ∀ j : {j : Fin m // j ∉ (t₀.appendResidual u).toFinset},
      residualIdx t₀ j.1 (hnot_t₀ j) ∉ u.toFinset := fun j hmem ↦ j.2 <| by
    rcases (PrefixTuple.mem_toFinset_iff u _).mp hmem with ⟨i, hi⟩
    exact (PrefixTuple.mem_toFinset_iff _ _).mpr
      ⟨⟨k + i.1, by omega⟩, by simp [PrefixTuple.appendResidual, hi]⟩
  rw [OrderDependentLS.totalRate_def]
  exact Fintype.sum_equiv
    { toFun := fun j' ↦ ⟨residualEmb t₀ j'.1, residualEmb_not_mem_appendResidual t₀ u j'.2⟩
      invFun := fun j ↦ ⟨residualIdx t₀ j.1 (hnot_t₀ j), hnot_u j⟩
      left_inv := fun j' ↦ Subtype.ext (residualIdx_residualEmb t₀ j'.1)
      right_inv := fun j ↦ Subtype.ext (residualEmb_residualIdx t₀ j.1 (hnot_t₀ j)) }
    _ _ fun _ ↦ rfl

/-- Residual order-dependent load-sharing model on the `m - k` surviving components after prefix
`t₀ : PrefixTuple m k` has failed. -/
def OrderDependentLS.afterPrefix {m : ℕ} (M : OrderDependentLS m) (k : ℕ) (hk : k < m)
    (t₀ : PrefixTuple m k) : OrderDependentLS (m - k) where
  rate r hr u j' hj' :=
    M.rate (k + r) (by omega) (t₀.appendResidual u) (residualEmb t₀ j')
      (residualEmb_not_mem_appendResidual t₀ u hj')
  rate_nonneg _ _ _ _ _ := M.rate_nonneg _ _ _ _ _
  totalRate_pos r hr u := by
    rw [sum_afterPrefix_rates M hk hr t₀ u]; exact M.totalRate_pos' _ _ _

theorem OrderDependentLS.afterPrefix_totalRate {m : ℕ} (M : OrderDependentLS m) (k : ℕ)
    (hk : k < m) (t₀ : PrefixTuple m k) (r : ℕ) (hr : r < m - k) (u : PrefixTuple (m - k) r) :
    (M.afterPrefix k hk t₀).totalRate r hr u =
      M.totalRate (k + r) (by omega) (t₀.appendResidual u) := by
  rw [OrderDependentLS.totalRate_def]; exact sum_afterPrefix_rates M hk hr t₀ u

/-! ### Residual permutation bijection and weight factorization -/

/-- Full permutation on `Fin m` extending prefix `t₀ : PrefixTuple m k` by a residual permutation
`ρ` on the `m - k` surviving components. -/
noncomputable def appendResidualPerm {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    (ρ : Equiv.Perm (Fin (m - k))) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective
    (fun r : Fin m ↦ if h : r.1 < k then t₀.1 ⟨r.1, h⟩ else residualEmb t₀ (ρ ⟨r.1 - k, by omega⟩))
    (Finite.injective_iff_bijective.mp fun a b hab ↦ by
      split_ifs at hab with ha hb hb
      · exact Fin.ext (Fin.mk.inj (t₀.2 hab))
      · exact absurd ((PrefixTuple.mem_toFinset_iff t₀ _).mpr ⟨⟨a.1, ha⟩, hab⟩)
          (residualEmb_not_mem t₀ _)
      · exact absurd ((PrefixTuple.mem_toFinset_iff t₀ _).mpr ⟨⟨b.1, hb⟩, hab.symm⟩)
          (residualEmb_not_mem t₀ _)
      · have h1 := congrArg Fin.val (ρ.injective ((residualEmb t₀).injective hab))
        dsimp only at h1; exact Fin.ext (by omega))

theorem appendResidualPerm_apply_lt {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    (ρ : Equiv.Perm (Fin (m - k))) {r : Fin m} (hr : r.1 < k) :
    appendResidualPerm hk t₀ ρ r = t₀.1 ⟨r.1, hr⟩ := by
  simp [appendResidualPerm, hr]

theorem appendResidualPerm_apply_ge {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    (ρ : Equiv.Perm (Fin (m - k))) {r : Fin m} (hr : k ≤ r.1) :
    appendResidualPerm hk t₀ ρ r = residualEmb t₀ (ρ ⟨r.1 - k, by omega⟩) := by
  have hnot : ¬ r.1 < k := not_lt.mpr hr
  simp [appendResidualPerm, hnot]

theorem appendResidualPerm_symm_prefix {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    (ρ : Equiv.Perm (Fin (m - k))) (r : Fin k) :
    (appendResidualPerm hk t₀ ρ).symm (t₀.1 r) = ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := by
  apply (appendResidualPerm hk t₀ ρ).injective
  rw [Equiv.apply_symm_apply, appendResidualPerm_apply_lt hk t₀ ρ r.2]

theorem appendResidualPerm_symm_residual {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    (ρ : Equiv.Perm (Fin (m - k))) (i : Fin (m - k)) :
    (appendResidualPerm hk t₀ ρ).symm (residualEmb t₀ i) = ⟨k + (ρ.symm i).1, by omega⟩ := by
  apply (appendResidualPerm hk t₀ ρ).injective
  rw [Equiv.apply_symm_apply, appendResidualPerm_apply_ge hk t₀ ρ (Nat.le_add_right k _)]
  simp

theorem ofPerm_appendResidualPerm_le {m k r : ℕ} (hk : k ≤ m) (hr : r ≤ k)
    (t₀ : PrefixTuple m k) (ρ : Equiv.Perm (Fin (m - k))) :
    PrefixTuple.ofPerm (appendResidualPerm hk t₀ ρ) r (le_trans hr hk) = t₀.take r hr := by
  apply Subtype.ext; funext u
  rw [PrefixTuple.ofPerm_apply, PrefixTuple.take_apply,
    appendResidualPerm_apply_lt hk t₀ ρ (lt_of_lt_of_le u.2 hr)]

theorem ofPerm_appendResidualPerm {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    (ρ : Equiv.Perm (Fin (m - k))) :
    PrefixTuple.ofPerm (appendResidualPerm hk t₀ ρ) k hk = t₀ := by
  rw [ofPerm_appendResidualPerm_le hk le_rfl t₀ ρ, PrefixTuple.take_self]

theorem ofPerm_appendResidualPerm_add {m k r : ℕ} (hk : k ≤ m) (hr : r ≤ m - k)
    (t₀ : PrefixTuple m k) (ρ : Equiv.Perm (Fin (m - k))) :
    PrefixTuple.ofPerm (appendResidualPerm hk t₀ ρ) (k + r) (by omega) =
      t₀.appendResidual (PrefixTuple.ofPerm ρ r hr) := by
  apply Subtype.ext; funext u
  rw [PrefixTuple.ofPerm_apply]
  dsimp only [PrefixTuple.appendResidual]
  split_ifs with hu
  · exact appendResidualPerm_apply_lt hk t₀ ρ hu
  · rw [appendResidualPerm_apply_ge hk t₀ ρ (not_lt.mp hu), PrefixTuple.ofPerm_apply]

theorem appendResidualPerm_injective {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k) :
    Function.Injective (appendResidualPerm hk t₀) := by
  intro ρ₁ ρ₂ h
  ext s
  have h1 := congrArg (fun π : Equiv.Perm (Fin m) ↦ π ⟨k + s.1, by omega⟩) h
  rw [appendResidualPerm_apply_ge hk t₀ ρ₁ (Nat.le_add_right k _),
    appendResidualPerm_apply_ge hk t₀ ρ₂ (Nat.le_add_right k _)] at h1
  have h2 := (residualEmb t₀).injective h1
  simpa using congrArg Fin.val h2

theorem exists_appendResidualPerm_of_ofPerm_eq {m k : ℕ} (hk : k ≤ m) (t₀ : PrefixTuple m k)
    {π : Equiv.Perm (Fin m)} (hπ : PrefixTuple.ofPerm π k hk = t₀) :
    ∃ ρ : Equiv.Perm (Fin (m - k)), appendResidualPerm hk t₀ ρ = π := by
  have hnot : ∀ s : Fin (m - k), π ⟨k + s.1, by omega⟩ ∉ t₀.toFinset := fun s hmem ↦ by
    rcases (PrefixTuple.mem_toFinset_iff t₀ _).mp hmem with ⟨r, hr⟩
    have hr' : π ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = t₀.1 r := by
      simpa [PrefixTuple.ofPerm_apply] using congrArg (fun u : PrefixTuple m k ↦ u.1 r) hπ
    have hfin := π.injective (hr'.trans hr)
    have hval := congrArg Fin.val hfin; dsimp only at hval; have := r.2; omega
  let f : Fin (m - k) → Fin (m - k) := fun s ↦ residualIdx t₀ (π ⟨k + s.1, by omega⟩) (hnot s)
  have hf : Function.Injective f := fun s₁ s₂ hs ↦ by
    have heq := congrArg (residualEmb t₀) hs
    rw [residualEmb_residualIdx, residualEmb_residualIdx] at heq
    have hval := congrArg Fin.val (π.injective heq); dsimp only at hval; exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), Equiv.ext fun r ↦ ?_⟩
  by_cases hr : r.1 < k
  · rw [appendResidualPerm_apply_lt hk t₀ _ hr]
    simpa [PrefixTuple.ofPerm_apply] using
      (congrArg (fun u : PrefixTuple m k ↦ u.1 ⟨r.1, hr⟩) hπ).symm
  · rw [appendResidualPerm_apply_ge hk t₀ _ (not_lt.mp hr)]
    change residualEmb t₀ (f ⟨r.1 - k, by omega⟩) = π r
    rw [residualEmb_residualIdx]
    exact congrArg π (Fin.ext (by dsimp only; omega))

private def finSplitEquiv (k m : ℕ) (hk : k ≤ m) : Fin k ⊕ Fin (m - k) ≃ Fin m where
  toFun s := match s with
    | Sum.inl r => ⟨r.1, lt_of_lt_of_le r.2 hk⟩
    | Sum.inr i => ⟨k + i.1, by omega⟩
  invFun r := if h : r.1 < k then Sum.inl ⟨r.1, h⟩ else Sum.inr ⟨r.1 - k, by omega⟩
  left_inv s := by
    cases s with
    | inl r => simp [r.2]
    | inr i =>
      have hnot : ¬ k + i.1 < k := by omega
      simp [hnot]
  right_inv r := by
    dsimp only; split_ifs with h
    · rfl
    · exact Fin.ext (by dsimp only; omega)

/-- Multiplicative factorization of `lsPermWeight` under extending prefix `t₀` by a residual
permutation `ρ`. -/
theorem lsPermWeight_appendResidualPerm {m k : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (t₀ : PrefixTuple m k) (ρ : Equiv.Perm (Fin (m - k))) :
    lsPermWeight M (appendResidualPerm (le_of_lt hk) t₀ ρ) =
      lsPrefixWeight M k (le_of_lt hk) t₀ * lsPermWeight (M.afterPrefix k hk t₀) ρ := by
  let π := appendResidualPerm (le_of_lt hk) t₀ ρ
  rw [lsPermWeight_def, lsPrefixWeight_def, lsPrefixWeight_def, lsPermWeight_def,
    lsPrefixWeight_def]
  rw [← Fintype.prod_equiv (finSplitEquiv k m (le_of_lt hk))
    (fun s ↦
      let r := finSplitEquiv k m (le_of_lt hk) s
      M.rate r.1 r.2 ((PrefixTuple.ofPerm π m le_rfl).take r.1 (le_of_lt r.2))
        ((PrefixTuple.ofPerm π m le_rfl).1 r)
        ((PrefixTuple.ofPerm π m le_rfl).not_mem_take_toFinset r) /
      M.totalRate r.1 r.2 ((PrefixTuple.ofPerm π m le_rfl).take r.1 (le_of_lt r.2)))
    _ (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp only [finSplitEquiv]
    have htake : (PrefixTuple.ofPerm π m le_rfl).take r.1
        (le_of_lt (lt_of_lt_of_le r.2 (le_of_lt hk))) = t₀.take r.1 (le_of_lt r.2) := by
      rw [PrefixTuple.take_ofPerm, ofPerm_appendResidualPerm_le (le_of_lt hk) (le_of_lt r.2) t₀ ρ]
    have hval : (PrefixTuple.ofPerm π m le_rfl).1 ⟨r.1, lt_of_lt_of_le r.2 (le_of_lt hk)⟩ =
        t₀.1 r := by
      rw [PrefixTuple.ofPerm_apply, appendResidualPerm_apply_lt (le_of_lt hk) t₀ ρ r.2]
    congr 1
    · exact M.rate_congr _ _ rfl (heq_of_eq htake) hval _ _
    · exact M.totalRate_congr _ _ rfl (heq_of_eq htake)
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only [finSplitEquiv]
    have htake : (PrefixTuple.ofPerm π m le_rfl).take (k + s.1) (by omega) =
        t₀.appendResidual ((PrefixTuple.ofPerm ρ (m - k) le_rfl).take s.1 (le_of_lt s.2)) := by
      rw [PrefixTuple.take_ofPerm, PrefixTuple.take_ofPerm,
        ofPerm_appendResidualPerm_add (le_of_lt hk) (le_of_lt s.2) t₀ ρ]
    have hval : (PrefixTuple.ofPerm π m le_rfl).1 ⟨k + s.1, by omega⟩ =
        residualEmb t₀ ((PrefixTuple.ofPerm ρ (m - k) le_rfl).1 s) := by
      rw [PrefixTuple.ofPerm_apply, PrefixTuple.ofPerm_apply,
        appendResidualPerm_apply_ge (le_of_lt hk) t₀ ρ (Nat.le_add_right k _)]
      simp
    congr 1
    · exact M.rate_congr _ _ rfl (heq_of_eq htake) hval _ _
    · rw [OrderDependentLS.afterPrefix_totalRate]
      exact M.totalRate_congr _ _ rfl (heq_of_eq htake)

/-! ### Conditional joint product law and residual-law factorization on `lsMeasure` -/

/-- Coordinates of the first `k` failed components `t₀.1 0, ..., t₀.1 (k - 1)`. -/
def prefixTimes {m k : ℕ} (t₀ : PrefixTuple m k) (x : Fin m → ℝ) : Fin k → ℝ :=
  fun r ↦ x (t₀.1 r)

/-- Last coordinate of a `k`-tuple of prefix failure times (`0` when `k = 0`). -/
def lastCoord {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  if h : 0 < k then u ⟨k - 1, by omega⟩ else 0

/-- Failure time of the `k`-th failed component (`0` when `k = 0`). -/
def lastPrefixTime {m k : ℕ} (t₀ : PrefixTuple m k) (x : Fin m → ℝ) : ℝ :=
  lastCoord (prefixTimes t₀ x)

/-- Shifted residual failure times `x (residualEmb t₀ i) - t_k` of the `m - k` surviving
components after prefix `t₀`. -/
def residualTimes {m k : ℕ} (t₀ : PrefixTuple m k) (x : Fin m → ℝ) : Fin (m - k) → ℝ :=
  fun i ↦ x (residualEmb t₀ i) - lastPrefixTime t₀ x

/-- Joint map extracting both the prefix failure times and the shifted residual failure times. -/
def splitTimes {m k : ℕ} (t₀ : PrefixTuple m k) (x : Fin m → ℝ) :
    (Fin k → ℝ) × (Fin (m - k) → ℝ) :=
  (prefixTimes t₀ x, residualTimes t₀ x)

theorem measurable_prefixTimes {m k : ℕ} (t₀ : PrefixTuple m k) : Measurable (prefixTimes t₀) :=
  Measurable.of_eval fun r ↦ measurable_pi_apply (t₀.1 r)

theorem measurable_lastCoord {k : ℕ} : Measurable (lastCoord (k := k)) := by
  unfold lastCoord; split_ifs with h
  · exact measurable_pi_apply (⟨k - 1, by omega⟩ : Fin k)
  · exact measurable_const

theorem measurable_lastPrefixTime {m k : ℕ} (t₀ : PrefixTuple m k) :
    Measurable (lastPrefixTime t₀) :=
  measurable_lastCoord.comp (measurable_prefixTimes t₀)

theorem measurable_residualTimes {m k : ℕ} (t₀ : PrefixTuple m k) :
    Measurable (residualTimes t₀) :=
  Measurable.of_eval fun i ↦
    (measurable_pi_apply (residualEmb t₀ i)).sub (measurable_lastPrefixTime t₀)

theorem measurable_splitTimes {m k : ℕ} (t₀ : PrefixTuple m k) : Measurable (splitTimes t₀) :=
  (measurable_prefixTimes t₀).prodMk (measurable_residualTimes t₀)

/-- Product exponential waiting-time law of the first `k` inter-failure gaps along prefix `t₀`. -/
noncomputable def lsPrefixExpPi {m k : ℕ} (M : OrderDependentLS m) (hk : k ≤ m)
    (t₀ : PrefixTuple m k) : Measure (Fin k → ℝ) :=
  Measure.pi fun r : Fin k ↦ ProbabilityTheory.expMeasure
    (M.totalRate r.1 (lt_of_lt_of_le r.2 hk) (t₀.take r.1 (le_of_lt r.2)))

private theorem lsPrefixExpFactor_prob {m k : ℕ} (M : OrderDependentLS m) (hk : k ≤ m)
    (t₀ : PrefixTuple m k) (r : Fin k) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure
      (M.totalRate r.1 (lt_of_lt_of_le r.2 hk) (t₀.take r.1 (le_of_lt r.2)))) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (M.totalRate_pos' _ _ _)

instance isProbabilityMeasure_lsPrefixExpPi {m k : ℕ} (M : OrderDependentLS m) (hk : k ≤ m)
    (t₀ : PrefixTuple m k) : IsProbabilityMeasure (lsPrefixExpPi M hk t₀) := by
  have := lsPrefixExpFactor_prob M hk t₀; unfold lsPrefixExpPi; infer_instance

/-- Cumulative-sum map sending inter-failure gaps `s : Fin k → ℝ` to ordered prefix failure
times `r ↦ ∑_{u ≤ r} s u`. -/
def prefixCumSum {k : ℕ} (s : Fin k → ℝ) : Fin k → ℝ :=
  fun r ↦ ∑ u ∈ Finset.Iic r, s u

theorem measurable_prefixCumSum {k : ℕ} : Measurable (prefixCumSum (k := k)) :=
  Measurable.of_eval fun r ↦
    Finset.measurable_sum (Finset.Iic r) fun u _ ↦ measurable_pi_apply u

/-- Conditional joint law of the first `k` failure times `(X_{t₀(0)}, ..., X_{t₀(k - 1)})` given
that the first `k` failures occur in order `t₀`. -/
noncomputable def lsPrefixTimeLaw {m k : ℕ} (M : OrderDependentLS m) (hk : k ≤ m)
    (t₀ : PrefixTuple m k) : Measure (Fin k → ℝ) :=
  (lsPrefixExpPi M hk t₀).map prefixCumSum

instance isProbabilityMeasure_lsPrefixTimeLaw {m k : ℕ} (M : OrderDependentLS m) (hk : k ≤ m)
    (t₀ : PrefixTuple m k) : IsProbabilityMeasure (lsPrefixTimeLaw M hk t₀) :=
  (Measure.isProbabilityMeasure_map_iff measurable_prefixCumSum.aemeasurable).mpr inferInstance

private def splitFinEquiv (k m : ℕ) (hk : k ≤ m) :
    (Fin m → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (m - k) → ℝ) where
  toFun s := (fun r ↦ s ⟨r.1, lt_of_lt_of_le r.2 hk⟩, fun i ↦ s ⟨k + i.1, by omega⟩)
  invFun p r := if h : r.1 < k then p.1 ⟨r.1, h⟩ else p.2 ⟨r.1 - k, by omega⟩
  left_inv s := funext fun r ↦ by
    dsimp only; split_ifs with h
    · rfl
    · exact congrArg s (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext (funext fun r ↦ by simp [r.2]) (funext fun i ↦ ?_)
    have hnot : ¬ k + i.1 < k := by omega
    simp [hnot]
  measurable_toFun :=
    (Measurable.of_eval fun r ↦ measurable_pi_apply (⟨r.1, lt_of_lt_of_le r.2 hk⟩ : Fin m)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨k + i.1, by omega⟩ : Fin m))
  measurable_invFun := Measurable.of_eval fun r ↦ by
    change Measurable fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) ↦
      if h : r.1 < k then p.1 ⟨r.1, h⟩ else p.2 ⟨r.1 - k, by omega⟩
    split_ifs with h
    · exact (measurable_pi_apply (⟨r.1, h⟩ : Fin k)).comp measurable_fst
    · exact (measurable_pi_apply (⟨r.1 - k, by omega⟩ : Fin (m - k))).comp measurable_snd

private theorem measure_pi_map_splitFinEquiv {k m : ℕ} (hk : k ≤ m)
    (μ : Fin m → Measure ℝ) [∀ r, SigmaFinite (μ r)] :
    (Measure.pi μ).map (splitFinEquiv k m hk) =
      (Measure.pi fun r : Fin k ↦ μ ⟨r.1, lt_of_lt_of_le r.2 hk⟩).prod
        (Measure.pi fun i : Fin (m - k) ↦ μ ⟨k + i.1, by omega⟩) := by
  let e := splitFinEquiv k m hk
  let ν₁ := Measure.pi fun r : Fin k ↦ μ ⟨r.1, lt_of_lt_of_le r.2 hk⟩
  let ν₂ := Measure.pi fun i : Fin (m - k) ↦ μ ⟨k + i.1, by omega⟩
  have hpi : Measure.pi μ = (ν₁.prod ν₂).map e.symm := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun r : Fin k ↦ s ⟨r.1, lt_of_lt_of_le r.2 hk⟩) ×ˢ
        (Set.univ.pi fun i : Fin (m - k) ↦ s ⟨k + i.1, by omega⟩) := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      refine ⟨fun h ↦ ⟨fun r ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ r ↦ ?_⟩
      · simpa [e, splitFinEquiv, r.2] using h ⟨r.1, lt_of_lt_of_le r.2 hk⟩
      · have hnot : ¬ k + i.1 < k := by omega
        simpa [e, splitFinEquiv, hnot] using h ⟨k + i.1, by omega⟩
      · change (if hr : r.1 < k then p₁ ⟨r.1, hr⟩ else p₂ ⟨r.1 - k, by omega⟩) ∈ s r
        split_ifs with hr
        · exact h1 ⟨r.1, hr⟩
        · have hidx : (⟨k + (r.1 - k), by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
          simpa [hidx] using h2 ⟨r.1 - k, by omega⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    rw [← Fintype.prod_equiv (finSplitEquiv k m hk)
      (fun u ↦ μ (finSplitEquiv k m hk u) (s (finSplitEquiv k m hk u))) _ (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    rfl
  rw [hpi, Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  rfl

private theorem splitTimes_cumSumEquiv_appendResidualPerm {m k : ℕ} (hk : k ≤ m)
    (t₀ : PrefixTuple m k) (ρ : Equiv.Perm (Fin (m - k))) (s : Fin m → ℝ) :
    splitTimes t₀ (cumSumEquiv (appendResidualPerm hk t₀ ρ) s) =
      Prod.map prefixCumSum (cumSumEquiv ρ) (splitFinEquiv k m hk s) := by
  let π := appendResidualPerm hk t₀ ρ
  refine Prod.ext (funext fun r ↦ ?_) (funext fun i ↦ ?_)
  · change cumSumEquiv π s (t₀.1 r) = ∑ u ∈ Finset.Iic r, s ⟨u.1, lt_of_lt_of_le u.2 hk⟩
    have hπr : π ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = t₀.1 r := appendResidualPerm_apply_lt hk t₀ ρ r.2
    rw [← hπr, cumSumEquiv_apply_perm]
    refine Finset.sum_bij (fun (u : Fin m) hu ↦
        (⟨u.1, by
          have h1 : u ≤ ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := Finset.mem_Iic.mp hu
          have h2 : u.1 ≤ r.1 := h1
          exact lt_of_le_of_lt h2 r.2⟩ : Fin k))
      (fun u hu ↦ Finset.mem_Iic.mpr (by
        have h1 : u ≤ ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := Finset.mem_Iic.mp hu
        exact show u.1 ≤ r.1 from h1))
      (fun u₁ _ u₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun u hu ↦ ⟨⟨u.1, lt_of_lt_of_le u.2 hk⟩,
        Finset.mem_Iic.mpr (by
          have h1 : u ≤ r := Finset.mem_Iic.mp hu
          exact show u.1 ≤ r.1 from h1), rfl⟩)
      (fun _ _ ↦ rfl)
  · change cumSumEquiv π s (residualEmb t₀ i) - lastPrefixTime t₀ (cumSumEquiv π s) =
      cumSumEquiv ρ (fun j ↦ s ⟨k + j.1, by omega⟩) i
    have hres : cumSumEquiv π s (residualEmb t₀ i) =
        ∑ u ∈ Finset.Iic (⟨k + (ρ.symm i).1, by omega⟩ : Fin m), s u := by
      have h1 := cumSumEquiv_apply_perm π s ⟨k + (ρ.symm i).1, by omega⟩
      rw [appendResidualPerm_apply_ge hk t₀ ρ (Nat.le_add_right k _)] at h1
      simpa using h1
    have hlast : lastPrefixTime t₀ (cumSumEquiv π s) =
        ∑ u ∈ (Finset.Iic (⟨k + (ρ.symm i).1, by omega⟩ : Fin m)).filter (fun u ↦ u.1 < k),
          s u := by
      unfold lastPrefixTime lastCoord prefixTimes
      split_ifs with hk0
      · have hπk : π ⟨k - 1, by omega⟩ = t₀.1 ⟨k - 1, by omega⟩ :=
          appendResidualPerm_apply_lt hk t₀ ρ (Nat.sub_lt hk0 Nat.one_pos)
        rw [← hπk, cumSumEquiv_apply_perm]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u
        simp only [Finset.mem_Iic, Finset.mem_filter, Fin.le_iff_val_le_val]
        omega
      · symm; refine Finset.sum_eq_zero fun u hu ↦ ?_
        have := (Finset.mem_filter.mp hu).2; omega
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.Iic (⟨k + (ρ.symm i).1, by omega⟩ : Fin m)) (fun u : Fin m ↦ u.1 < k) s).symm
    have htail :
        (∑ u ∈ (Finset.Iic (⟨k + (ρ.symm i).1, by omega⟩ : Fin m)).filter (fun u ↦ ¬ u.1 < k), s u)
          = cumSumEquiv ρ (fun j ↦ s ⟨k + j.1, by omega⟩) i := by
      conv_rhs => rw [← Equiv.apply_symm_apply ρ i]
      rw [cumSumEquiv_apply_perm]
      refine Finset.sum_bij (fun (u : Fin m) hu ↦
          (⟨u.1 - k, by have := u.2; have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin (m - k)))
        (fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val] at hu ⊢
          have h1 : u.1 ≤ k + (ρ.symm i).1 := hu.1
          omega)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          simp only [Finset.mem_filter] at hu₁ hu₂
          have hv : u₁.1 - k = u₂.1 - k := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun v hv ↦ ⟨⟨k + v.1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val] at hv ⊢
          have h1 : v.1 ≤ (ρ.symm i).1 := hv
          exact ⟨by omega, by omega⟩,
          Fin.ext (by change (k + v.1) - k = v.1; omega)⟩)
        (fun u hu ↦ by
          simp only [Finset.mem_filter] at hu
          exact congrArg s (Fin.ext (by change u.1 = k + (u.1 - k); omega)))
    rw [hres, hlast, hsplit, htail]; ring

/-- Each cone measure for a permutation extending `t₀` pushes forward under `splitTimes t₀` to
the exact product of the prefix failure-time law and the residual cone measure. -/
theorem lsConeMeasure_appendResidualPerm_map_split {m k : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (t₀ : PrefixTuple m k) (ρ : Equiv.Perm (Fin (m - k))) :
    (lsConeMeasure M (appendResidualPerm (le_of_lt hk) t₀ ρ)).map (splitTimes t₀) =
      (lsPrefixTimeLaw M (le_of_lt hk) t₀).prod (lsConeMeasure (M.afterPrefix k hk t₀) ρ) := by
  let π := appendResidualPerm (le_of_lt hk) t₀ ρ
  have := lsExpFactor_prob M π
  have := lsPrefixExpFactor_prob M (le_of_lt hk) t₀
  have := lsExpFactor_prob (M.afterPrefix k hk t₀) ρ
  have := isProbabilityMeasure_lsExpPi (M.afterPrefix k hk t₀) ρ
  rw [lsConeMeasure_eq_map_lsExpPi, Measure.map_map (measurable_splitTimes t₀)
    (measurable_cumSumEquiv π)]
  have hcomp : splitTimes t₀ ∘ cumSumEquiv π =
      Prod.map prefixCumSum (cumSumEquiv ρ) ∘ splitFinEquiv k m (le_of_lt hk) :=
    funext (splitTimes_cumSumEquiv_appendResidualPerm (le_of_lt hk) t₀ ρ)
  rw [hcomp, ← Measure.map_map (measurable_prefixCumSum.prodMap (measurable_cumSumEquiv ρ))
    (splitFinEquiv k m (le_of_lt hk)).measurable, lsExpPi_def,
    measure_pi_map_splitFinEquiv (le_of_lt hk)]
  have hfirst :
      (Measure.pi fun r : Fin k ↦ ProbabilityTheory.expMeasure
        (M.totalRate r.1 (lt_of_lt_of_le r.2 (le_of_lt hk))
          (PrefixTuple.ofPerm π r.1 (le_of_lt (lt_of_lt_of_le r.2 (le_of_lt hk)))))) =
      lsPrefixExpPi M (le_of_lt hk) t₀ := by
    unfold lsPrefixExpPi; congr 1; funext r; congr 1
    rw [ofPerm_appendResidualPerm_le (le_of_lt hk) (le_of_lt r.2) t₀ ρ]
  have hsecond :
      (Measure.pi fun i : Fin (m - k) ↦ ProbabilityTheory.expMeasure
        (M.totalRate (k + i.1) (by omega) (PrefixTuple.ofPerm π (k + i.1) (by omega)))) =
      lsExpPi (M.afterPrefix k hk t₀) ρ := by
    rw [lsExpPi_def]; congr 1; funext i; congr 1
    rw [OrderDependentLS.afterPrefix_totalRate,
      ofPerm_appendResidualPerm_add (le_of_lt hk) (le_of_lt i.2) t₀ ρ]
  rw [hfirst, hsecond, lsPrefixTimeLaw, lsConeMeasure_eq_map_lsExpPi,
    Measure.map_prod_map _ _ measurable_prefixCumSum (measurable_cumSumEquiv ρ)]

private theorem lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem prod_lsMeasure_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (N : OrderDependentLS n)
    {S : Set (α × (Fin n → ℝ))} (hS : MeasurableSet S) :
    (μ.prod (lsMeasure N)) S =
      ∑ ρ : Equiv.Perm (Fin n),
        ENNReal.ofReal (lsPermWeight N ρ) * (μ.prod (lsConeMeasure N ρ)) S := by
  rw [Measure.prod_apply hS]
  simp_rw [lsMeasure_apply]
  rw [lintegral_finset_sum' μ _ _ fun ρ _ ↦
    (measurable_measure_prodMk_left (ν := lsConeMeasure N ρ) hS).const_mul _]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hS), Measure.prod_apply hS]

/-- Exact restricted joint law under `lsMeasure M` on `prefixEvent t₀`: the joint distribution of
`(prefixTimes t₀, residualTimes t₀)` equals `lsPrefixWeight M k t₀` times the product of
`lsPrefixTimeLaw M t₀` and `lsMeasure (M.afterPrefix k hk t₀)`. -/
theorem lsMeasure_restrict_prefixEvent_map_split {m k : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (t₀ : PrefixTuple m k) :
    ((lsMeasure M).restrict (prefixEvent t₀)).map (splitTimes t₀) =
      ENNReal.ofReal (lsPrefixWeight M k (le_of_lt hk) t₀) •
        ((lsPrefixTimeLaw M (le_of_lt hk) t₀).prod (lsMeasure (M.afterPrefix k hk t₀))) := by
  ext S hS
  rw [Measure.map_apply (measurable_splitTimes t₀) hS,
    Measure.restrict_apply ((measurable_splitTimes t₀) hS), lsMeasure_apply, smul_apply,
    smul_eq_mul, prod_lsMeasure_apply _ _ hS, Finset.mul_sum]
  have hcone : ∀ π : Equiv.Perm (Fin m),
      lsConeMeasure M π (splitTimes t₀ ⁻¹' S ∩ prefixEvent t₀) =
        if PrefixTuple.ofPerm π k (le_of_lt hk) = t₀ then
          lsConeMeasure M π (splitTimes t₀ ⁻¹' S)
        else 0 := fun π ↦ by
    split_ifs with heq
    · have hcompl : lsConeMeasure M π (prefixEvent t₀)ᶜ = 0 := by
        rw [prob_compl_eq_one_sub (measurableSet_prefixEvent t₀),
          lsConeMeasure_prefixEvent M (le_of_lt hk) t₀ π]
        simp [heq]
      have hdiff : lsConeMeasure M π (splitTimes t₀ ⁻¹' S \ prefixEvent t₀) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hcompl
      have hpart := measure_inter_add_sdiff (μ := lsConeMeasure M π) (splitTimes t₀ ⁻¹' S)
        (measurableSet_prefixEvent t₀)
      rw [hdiff, add_zero] at hpart; exact hpart
    · refine measure_mono_null Set.inter_subset_right ?_
      rw [lsConeMeasure_prefixEvent M (le_of_lt hk) t₀ π]
      simp [heq]
  simp_rw [hcone, mul_ite, mul_zero, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun ρ _ ↦ appendResidualPerm (le_of_lt hk) t₀ ρ)
    (fun ρ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ofPerm_appendResidualPerm (le_of_lt hk) t₀ ρ⟩)
    (fun _ _ _ _ h ↦ appendResidualPerm_injective (le_of_lt hk) t₀ h)
    (fun π hπ ↦ by
      rcases exists_appendResidualPerm_of_ofPerm_eq (le_of_lt hk) t₀ (Finset.mem_filter.mp hπ).2
        with ⟨ρ, rfl⟩
      exact ⟨ρ, Finset.mem_univ _, rfl⟩)
    (fun ρ _ ↦ ?_)
  rw [lsPermWeight_appendResidualPerm M hk t₀ ρ,
    ENNReal.ofReal_mul (lsPrefixWeight_nonneg M k (le_of_lt hk) t₀), mul_assoc,
    ← lsConeMeasure_appendResidualPerm_map_split M hk t₀ ρ,
    Measure.map_apply (measurable_splitTimes t₀) hS]

/-- Conditional on `prefixEvent t₀` (when `lsPrefixWeight M k t₀ > 0`), under `lsMeasure M` the
prefix failure times `prefixTimes t₀` and the shifted residual failure times `residualTimes t₀`
are independent, with laws `lsPrefixTimeLaw M t₀` and `lsMeasure (M.afterPrefix k hk t₀)`. -/
theorem cond_prefixEvent_map_prefixTimes_residualTimes_lsMeasure {m k : ℕ}
    (M : OrderDependentLS m) (hk : k < m) (t₀ : PrefixTuple m k)
    (hpos : 0 < lsPrefixWeight M k (le_of_lt hk) t₀) :
    ((lsMeasure M)[|prefixEvent t₀]).map (splitTimes t₀) =
      (lsPrefixTimeLaw M (le_of_lt hk) t₀).prod (lsMeasure (M.afterPrefix k hk t₀)) := by
  have hw0 : ENNReal.ofReal (lsPrefixWeight M k (le_of_lt hk) t₀) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [ProbabilityTheory.cond, Measure.map_smul, prefixMeasure_lsMeasure M (le_of_lt hk) t₀,
    lsMeasure_restrict_prefixEvent_map_split M hk t₀, smul_smul,
    ENNReal.inv_mul_cancel hw0 ENNReal.ofReal_ne_top, one_smul]
  exact (measurable_splitTimes t₀).aemeasurable

/-- Conditional on `prefixEvent t₀`, the shifted residual failure times `residualTimes t₀` under
`lsMeasure M` have exact distribution `lsMeasure (M.afterPrefix k hk t₀)`. -/
theorem cond_prefixEvent_map_residualTimes_lsMeasure {m k : ℕ} (M : OrderDependentLS m)
    (hk : k < m) (t₀ : PrefixTuple m k) (hpos : 0 < lsPrefixWeight M k (le_of_lt hk) t₀) :
    ((lsMeasure M)[|prefixEvent t₀]).map (residualTimes t₀) =
      lsMeasure (M.afterPrefix k hk t₀) := by
  have hcomp : residualTimes t₀ = Prod.snd ∘ splitTimes t₀ := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_splitTimes t₀),
    cond_prefixEvent_map_prefixTimes_residualTimes_lsMeasure M hk t₀ hpos,
    Measure.map_snd_prod, measure_univ, one_smul]

/-! ### Direct conditional m.c.h.r. limit on `lsMeasure M` (eqs. `DefMCHR`, `DefTHLSMNv`) -/

/-- Conditioning event that the first `k` components fail in order `t₀` with failure times lying
in `B` and all remaining `m - k` components survive strictly beyond time `t`. -/
def prefixWindowEvent {m k : ℕ} (t₀ : PrefixTuple m k) (B : Set (Fin k → ℝ)) (t : ℝ) :
    Set (Fin m → ℝ) :=
  prefixEvent t₀ ∩ {x | prefixTimes t₀ x ∈ B} ∩ {x | ∀ i, i ∉ t₀.toFinset → t < x i}

theorem measurableSet_prefixWindowEvent {m k : ℕ} (t₀ : PrefixTuple m k)
    {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) (t : ℝ) :
    MeasurableSet (prefixWindowEvent t₀ B t) := by
  have hsurv : MeasurableSet {x : Fin m → ℝ | ∀ i, i ∉ t₀.toFinset → t < x i} := by
    have heq : {x : Fin m → ℝ | ∀ i, i ∉ t₀.toFinset → t < x i} =
        ⋂ i : {i : Fin m // i ∉ t₀.toFinset}, {x | t < x i.1} := by
      ext x; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (measurable_pi_apply i.1)
  exact ((measurableSet_prefixEvent t₀).inter (hB.preimage (measurable_prefixTimes t₀))).inter hsurv

/-- Direct conditional multivariate conditional hazard rate limit on `lsMeasure M` (eqs. `DefMCHR`
and `DefTHLSMNv`): for any `k < m`, prefix `t₀` of positive probability, surviving component
`j ∉ t₀.toFinset`, time `t`, and measurable prefix-time event `B` with positive probability
supported on `lastCoord u ≤ t`, the conditional hazard rate at time `t` equals
`M.rate k hk t₀ j hj`. -/
theorem mchr_cond_lsMeasure_direct {m k : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (t₀ : PrefixTuple m k) (hpos : 0 < lsPrefixWeight M k (le_of_lt hk) t₀)
    (j : Fin m) (hj : j ∉ t₀.toFinset) (t : ℝ)
    {B : Set (Fin k → ℝ)} (hB_meas : MeasurableSet B)
    (hB_pos : 0 < lsPrefixTimeLaw M (le_of_lt hk) t₀ B)
    (hB_le : ∀ u ∈ B, lastCoord u ≤ t) :
    Tendsto
      (fun Δt : ℝ ↦
        Δt⁻¹ * ((lsMeasure M)[|prefixWindowEvent t₀ B t]).real {x | x j ≤ t + Δt})
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.rate k hk t₀ j hj)) := by
  have hmk : 0 < m - k := by omega
  let M' := M.afterPrefix k hk t₀
  let j' : Fin (m - k) := residualIdx t₀ j hj
  let μp := lsPrefixTimeLaw M (le_of_lt hk) t₀
  let R₀ := M'.totalRate 0 hmk (PrefixTuple.empty (m - k))
  have hR₀_pos : 0 < R₀ := M'.totalRate_pos' _ _ _
  let W : Set ((Fin k → ℝ) × (Fin (m - k) → ℝ)) :=
    {p | p.1 ∈ B ∧ ∀ i : Fin (m - k), t - lastCoord p.1 < p.2 i}
  have hW_meas : MeasurableSet W := by
    have heq : W = (B ×ˢ Set.univ) ∩
        ⋂ i : Fin (m - k), {p : (Fin k → ℝ) × (Fin (m - k) → ℝ) | t - lastCoord p.1 < p.2 i} := by
      ext p; simp [W]
    rw [heq]
    exact (hB_meas.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_const.sub (measurable_lastCoord.comp measurable_fst))
        ((measurable_pi_apply i).comp measurable_snd))
  let Wh : ℝ → Set ((Fin k → ℝ) × (Fin (m - k) → ℝ)) := fun Δt ↦
    W ∩ {p | p.2 j' ≤ (t - lastCoord p.1) + Δt}
  have hWh_meas : ∀ Δt : ℝ, MeasurableSet (Wh Δt) := fun Δt ↦
    hW_meas.inter (measurableSet_le ((measurable_pi_apply j').comp measurable_snd)
      ((measurable_const.sub (measurable_lastCoord.comp measurable_fst)).add measurable_const))
  have hE_eq : prefixWindowEvent t₀ B t = splitTimes t₀ ⁻¹' W ∩ prefixEvent t₀ := by
    ext x; simp only [prefixWindowEvent, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      W, splitTimes, residualTimes, lastPrefixTime]
    refine ⟨fun ⟨⟨hp, hB⟩, hsurv⟩ ↦ ⟨⟨hB, fun i ↦ ?_⟩, hp⟩,
      fun ⟨⟨hB, hsurv⟩, hp⟩ ↦ ⟨⟨hp, hB⟩, fun i hi ↦ ?_⟩⟩
    · linarith [hsurv (residualEmb t₀ i) (residualEmb_not_mem t₀ i)]
    · have h1 := hsurv (residualIdx t₀ i hi)
      rw [residualEmb_residualIdx] at h1; linarith
  have hEh_eq : ∀ Δt : ℝ,
      prefixWindowEvent t₀ B t ∩ {x | x j ≤ t + Δt} =
        splitTimes t₀ ⁻¹' (Wh Δt) ∩ prefixEvent t₀ := fun Δt ↦ by
    ext x; rw [hE_eq]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Wh, splitTimes,
      residualTimes, lastPrefixTime, j', residualEmb_residualIdx]
    constructor
    · rintro ⟨⟨hW, hp⟩, hle⟩; exact ⟨⟨hW, by linarith⟩, hp⟩
    · rintro ⟨⟨hW, hle⟩, hp⟩; exact ⟨⟨hW, hp⟩, by linarith⟩
  let g : (Fin k → ℝ) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-(R₀ * (t - lastCoord u))))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_const.sub measurable_lastCoord)).neg))
  let C : ℝ≥0∞ := ∫⁻ u in B, g u ∂μp
  have hC_pos : 0 < C := by
    dsimp only [C]; rw [setLIntegral_pos_iff hg_meas]
    have hsupp : Function.support g = Set.univ := by
      ext u; simp only [Function.mem_support, Set.mem_univ, iff_true, g, ne_eq,
        ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos _
    rwa [hsupp, Set.univ_inter]
  have hC_ne_top : C ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top μp B) ?_
    dsimp only [C]
    calc ∫⁻ u in B, g u ∂μp ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂μp := by
          refine setLIntegral_mono' hB_meas fun u hu ↦ ?_
          have hle : 0 ≤ t - lastCoord u := sub_nonneg.mpr (hB_le u hu)
          dsimp only [g]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
      _ = μp B := by simp
  have hC_toReal_pos : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_ne_top
  have hC_toReal_ne : C.toReal ≠ 0 := ne_of_gt hC_toReal_pos
  have hW_cone : ∀ ρ : Equiv.Perm (Fin (m - k)), (μp.prod (lsConeMeasure M' ρ)) W = C := fun ρ ↦ by
    rw [Measure.prod_apply hW_meas]
    have hind : (fun u ↦ lsConeMeasure M' ρ (Prod.mk u ⁻¹' W)) = B.indicator g := by
      funext u; by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu]
        have hsec : Prod.mk u ⁻¹' W = {y : Fin (m - k) → ℝ | ∀ i, t - lastCoord u < y i} := by
          ext y; simp [W, hu]
        rw [hsec, lsConeMeasure_all_gt hmk M' ρ (sub_nonneg.mpr (hB_le u hu))]
      · rw [Set.indicator_of_notMem hu]
        have hsec : Prod.mk u ⁻¹' W = ∅ := by ext y; simp [W, hu]
        rw [hsec, measure_empty]
    rw [hind, lintegral_indicator hB_meas]
  have hE_meas : lsMeasure M (prefixWindowEvent t₀ B t) =
      ENNReal.ofReal (lsPrefixWeight M k (le_of_lt hk) t₀) * C := by
    rw [hE_eq, ← Measure.restrict_apply (measurable_splitTimes t₀ hW_meas),
      ← Measure.map_apply (measurable_splitTimes t₀) hW_meas,
      lsMeasure_restrict_prefixEvent_map_split M hk t₀, smul_apply, smul_eq_mul,
      prod_lsMeasure_apply μp M' hW_meas]
    simp_rw [hW_cone, ← Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ρ _ ↦ lsPermWeight_nonneg M' ρ),
      sum_lsPermWeight_eq_one, ENNReal.ofReal_one, one_mul]
  have hWh_first : ∀ (ρ : Equiv.Perm (Fin (m - k))) (_ : ρ ⟨0, hmk⟩ = j') {Δt : ℝ} (_ : 0 < Δt),
      (μp.prod (lsConeMeasure M' ρ)) (Wh Δt) =
        C * ENNReal.ofReal (1 - Real.exp (-(R₀ * Δt))) := fun ρ hρ0 {Δt} hΔ ↦ by
    rw [Measure.prod_apply (hWh_meas Δt)]
    have hind : (fun u ↦ lsConeMeasure M' ρ (Prod.mk u ⁻¹' Wh Δt)) =
        B.indicator (fun u ↦ g u * ENNReal.ofReal (1 - Real.exp (-(R₀ * Δt)))) := by
      funext u; by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu]
        have hsec : Prod.mk u ⁻¹' Wh Δt =
            {y : Fin (m - k) → ℝ | ∀ i, t - lastCoord u < y i} ∩
              {y | y j' ≤ (t - lastCoord u) + Δt} := by ext y; simp [Wh, W, hu]
        rw [hsec, lsConeMeasure_first_hit_eq hmk M' hρ0 (sub_nonneg.mpr (hB_le u hu)) hΔ,
          ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      · rw [Set.indicator_of_notMem hu]
        have hsec : Prod.mk u ⁻¹' Wh Δt = ∅ := by ext y; simp [Wh, W, hu]
        rw [hsec, measure_empty]
    rw [hind, lintegral_indicator hB_meas, lintegral_mul_const _ hg_meas]
  have hWh_later : ∀ (hm1 : 1 < m - k) (ρ : Equiv.Perm (Fin (m - k))) (_ : ρ ⟨0, hmk⟩ ≠ j')
      {Δt : ℝ} (_ : 0 < Δt),
      (μp.prod (lsConeMeasure M' ρ)) (Wh Δt) ≤
        C * ENNReal.ofReal (1 - Real.exp (-(R₀ * Δt))) *
          ENNReal.ofReal (1 - Real.exp (-(M'.totalRate 1 hm1
            (PrefixTuple.ofPerm ρ 1 (le_of_lt hm1)) * Δt))) := fun hm1 ρ hρ0 {Δt} hΔ ↦ by
    rw [Measure.prod_apply (hWh_meas Δt)]
    let c₁ := ENNReal.ofReal (1 - Real.exp (-(R₀ * Δt)))
    let c₂ := ENNReal.ofReal (1 - Real.exp (-(M'.totalRate 1 hm1
      (PrefixTuple.ofPerm ρ 1 (le_of_lt hm1)) * Δt)))
    calc ∫⁻ u, lsConeMeasure M' ρ (Prod.mk u ⁻¹' Wh Δt) ∂μp
        ≤ ∫⁻ u, B.indicator (fun u ↦ g u * (c₁ * c₂)) u ∂μp := by
          refine lintegral_mono fun u ↦ ?_
          by_cases hu : u ∈ B
          · rw [Set.indicator_of_mem hu]
            have hsec : Prod.mk u ⁻¹' Wh Δt =
                {y : Fin (m - k) → ℝ | ∀ i, t - lastCoord u < y i} ∩
                  {y | y j' ≤ (t - lastCoord u) + Δt} := by ext y; simp [Wh, W, hu]
            rw [hsec]
            have hle := lsConeMeasure_later_hit_le hmk hm1 M' hρ0 (sub_nonneg.mpr (hB_le u hu)) hΔ
            rwa [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), mul_assoc] at hle
          · rw [Set.indicator_of_notMem hu]
            have hsec : Prod.mk u ⁻¹' Wh Δt = ∅ := by ext y; simp [Wh, W, hu]
            rw [hsec, measure_empty]
      _ = C * c₁ * c₂ := by
          rw [lintegral_indicator hB_meas, lintegral_mul_const _ hg_meas, mul_assoc]
  let term : Equiv.Perm (Fin (m - k)) → ℝ → ℝ := fun ρ Δt ↦
    lsPermWeight M' ρ * (Δt⁻¹ * C.toReal⁻¹ * ((μp.prod (lsConeMeasure M' ρ)) (Wh Δt)).toReal)
  have hlim_sum : Tendsto (fun Δt ↦ ∑ ρ : Equiv.Perm (Fin (m - k)), term ρ Δt)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ ρ : Equiv.Perm (Fin (m - k)),
        if ρ ⟨0, hmk⟩ = j' then lsPermWeight M' ρ * R₀ else 0)) := by
    refine tendsto_finset_sum' _ _ _ fun ρ _ ↦ ?_
    by_cases hρ0 : ρ ⟨0, hmk⟩ = j'
    · simp only [hρ0, ↓reduceIte]
      refine ((tendsto_inv_mul_one_sub_exp R₀).const_mul (lsPermWeight M' ρ)).congr'
        (eventually_nhdsWithin_of_forall fun Δt (hΔ : 0 < Δt) ↦ ?_)
      simp only [term]
      rw [hWh_first ρ hρ0 hΔ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      field_simp [hC_toReal_ne]
    · simp only [hρ0, ↓reduceIte]
      have hm1 : 1 < m - k := by
        by_contra hle; have h1 : m - k = 1 := by omega
        have : ρ ⟨0, hmk⟩ = j' := Fin.ext (by have := (ρ ⟨0, hmk⟩).2; have := j'.2; omega)
        exact hρ0 this
      let r₁ := M'.totalRate 1 hm1 (PrefixTuple.ofPerm ρ 1 (le_of_lt hm1))
      have hr₁_pos : 0 < r₁ := M'.totalRate_pos' _ _ _
      have hupper : Tendsto (fun Δt : ℝ ↦
          lsPermWeight M' ρ * (Δt⁻¹ * (1 - Real.exp (-(R₀ * Δt)))) *
            (1 - Real.exp (-(r₁ * Δt)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun Δt : ℝ ↦ 1 - Real.exp (-(r₁ * Δt))) := by fun_prop
        simpa using ((tendsto_inv_mul_one_sub_exp R₀).const_mul (lsPermWeight M' ρ)).mul
          ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (eventually_nhdsWithin_of_forall fun Δt (hΔ : 0 < Δt) ↦
          mul_nonneg (lsPermWeight_nonneg M' ρ) (mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hΔ)) (inv_nonneg.mpr (le_of_lt hC_toReal_pos)))
            ENNReal.toReal_nonneg))
        (eventually_nhdsWithin_of_forall fun Δt (hΔ : 0 < Δt) ↦ ?_)
      have htoReal : ((μp.prod (lsConeMeasure M' ρ)) (Wh Δt)).toReal ≤
          C.toReal * (1 - Real.exp (-(R₀ * Δt))) * (1 - Real.exp (-(r₁ * Δt))) := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_ne_top ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top)
          (hWh_later hm1 ρ hρ0 hΔ)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
          ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))] at h
      have hc_nn : 0 ≤ lsPermWeight M' ρ * (Δt⁻¹ * C.toReal⁻¹) :=
        mul_nonneg (lsPermWeight_nonneg M' ρ)
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hΔ)) (inv_nonneg.mpr (le_of_lt hC_toReal_pos)))
      have hle := mul_le_mul_of_nonneg_left htoReal hc_nn
      calc term ρ Δt = _ := by simp only [term]; ring
        _ ≤ _ := hle
        _ = _ := by field_simp [hC_toReal_ne]
  have hsum_val :
      (∑ ρ : Equiv.Perm (Fin (m - k)),
        if ρ ⟨0, hmk⟩ = j' then lsPermWeight M' ρ * R₀ else 0) = M.rate k hk t₀ j hj := by
    rw [sum_first_permWeight_mul_totalRate hmk M' j']
    have hemp : t₀.appendResidual (PrefixTuple.empty (m - k)) = t₀ :=
      Subtype.ext (funext fun _ ↦ by simp [PrefixTuple.appendResidual])
    exact M.rate_congr (by omega) hk rfl (heq_of_eq hemp) (residualEmb_residualIdx t₀ j hj) _ _
  rw [hsum_val] at hlim_sum
  refine hlim_sum.congr' (eventually_nhdsWithin_of_forall fun Δt _ ↦ ?_)
  dsimp only; symm
  have hnum : lsMeasure M (prefixWindowEvent t₀ B t ∩ {x | x j ≤ t + Δt}) =
      ENNReal.ofReal (lsPrefixWeight M k (le_of_lt hk) t₀) *
        (μp.prod (lsMeasure M')) (Wh Δt) := by
    rw [hEh_eq Δt, ← Measure.restrict_apply (measurable_splitTimes t₀ (hWh_meas Δt)),
      ← Measure.map_apply (measurable_splitTimes t₀) (hWh_meas Δt),
      lsMeasure_restrict_prefixEvent_map_split M hk t₀, smul_apply, smul_eq_mul]
  have hw_ne : lsPrefixWeight M k (le_of_lt hk) t₀ ≠ 0 := ne_of_gt hpos
  rw [measureReal_def, cond_apply (measurableSet_prefixWindowEvent t₀ hB_meas t), hE_meas, hnum,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_of_lt hpos), prod_lsMeasure_apply μp M' (hWh_meas Δt),
    ENNReal.toReal_sum (fun ρ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lsPermWeight_nonneg M' ρ)]
  simp only [term]; field_simp [hw_ne, hC_toReal_ne]

/-- Ordered positive-width box `∏_{r < k} (a r, b r]` in `Fin k → ℝ`. -/
def orderedBox {k : ℕ} (a b : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {u | ∀ r : Fin k, a r < u r ∧ u r ≤ b r}

theorem measurableSet_orderedBox {k : ℕ} (a b : Fin k → ℝ) : MeasurableSet (orderedBox a b) := by
  have heq : orderedBox a b = Set.univ.pi fun r : Fin k ↦ Set.Ioc (a r) (b r) := by
    ext u; simp [orderedBox]
  rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Every ordered positive-width failure-time box `0 ≤ a 0 < b 0 ≤ a 1 < ... < b (k - 1)` has
strictly positive probability under `lsPrefixTimeLaw M hk t₀`. -/
theorem lsPrefixTimeLaw_orderedBox_pos {m k : ℕ} (M : OrderDependentLS m) (hk : k ≤ m)
    (t₀ : PrefixTuple m k) {a b : Fin k → ℝ}
    (ha0 : ∀ r : Fin k, 0 ≤ a r) (hab : ∀ r : Fin k, a r < b r)
    (hsep : ∀ r₁ r₂ : Fin k, r₁ < r₂ → b r₁ ≤ a r₂) :
    0 < lsPrefixTimeLaw M hk t₀ (orderedBox a b) := by
  have := lsPrefixExpFactor_prob M hk t₀
  rw [lsPrefixTimeLaw, Measure.map_apply measurable_prefixCumSum (measurableSet_orderedBox a b)]
  by_cases hk0 : k = 0
  · subst hk0
    have huniv : prefixCumSum ⁻¹' orderedBox a b = Set.univ := by
      ext s; simp [orderedBox]
    rw [huniv, measure_univ]; exact zero_lt_one
  · let mid : Fin k → ℝ := fun r ↦ (a r + b r) / 2
    let gap : Fin k → ℝ := fun r ↦
      if hr : r.1 = 0 then mid r else mid r - mid ⟨r.1 - 1, by omega⟩
    have hgap_pos : ∀ r : Fin k, 0 < gap r := fun r ↦ by
      dsimp only [gap, mid]; split_ifs with hr
      · linarith [ha0 r, hab r]
      · have hlt : (⟨r.1 - 1, by omega⟩ : Fin k) < r := by
          change r.1 - 1 < r.1; omega
        linarith [hab ⟨r.1 - 1, by omega⟩, hsep _ _ hlt, hab r]
    have hgap_sum : ∀ r : Fin k, ∑ u ∈ Finset.Iic r, gap u = mid r := by
      have hrec : ∀ (n : ℕ) (hn : n < k),
          ∑ u ∈ Finset.Iic (⟨n, hn⟩ : Fin k), gap u = mid ⟨n, hn⟩ := fun n ↦ by
        induction n with
        | zero =>
          intro hn; rw [fin_Iic_zero' hn, Finset.sum_singleton]; simp [gap]
        | succ n ih =>
          intro hn
          have hsucc : Finset.Iic (⟨n + 1, hn⟩ : Fin k) =
              insert ⟨n + 1, hn⟩ (Finset.Iic ⟨n, Nat.lt_of_succ_lt hn⟩) := by
            ext u; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val,
              Fin.ext_iff]; omega
          have hnot : (⟨n + 1, hn⟩ : Fin k) ∉ Finset.Iic ⟨n, Nat.lt_of_succ_lt hn⟩ := by
            simp [Fin.le_iff_val_le_val]
          rw [hsucc, Finset.sum_insert hnot, ih (Nat.lt_of_succ_lt hn)]
          simp [gap]
      intro r; exact hrec r.1 r.2
    let margin : Fin k → ℝ := fun r ↦ min ((b r - a r) / (2 * (k : ℝ))) (gap r / 2)
    have hmargin_pos : ∀ r : Fin k, 0 < margin r := fun r ↦
      lt_min (div_pos (sub_pos.mpr (hab r)) (by positivity)) (half_pos (hgap_pos r))
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, Finset.mem_univ _⟩
    let η : ℝ := Finset.univ.inf' hne margin
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hmargin_pos r
    have hη_le : ∀ r : Fin k, η ≤ margin r := fun r ↦ Finset.inf'_le margin (Finset.mem_univ r)
    let sbox : Set (Fin k → ℝ) :=
      Set.univ.pi fun r : Fin k ↦ Set.Ioc (gap r - η / 2) (gap r + η / 2)
    have hsub : sbox ⊆ prefixCumSum ⁻¹' orderedBox a b := fun s hs r ↦ by
      have hcard : ((Finset.Iic r).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show (Finset.Iic r).card ≤ k from
          le_trans (Finset.card_le_univ (Finset.Iic r)) (by simp [Fintype.card_fin]))
      have hlo : mid r - ((Finset.Iic r).card : ℝ) * (η / 2) < prefixCumSum s r := by
        rw [prefixCumSum, ← hgap_sum r]
        have hlt : ∑ u ∈ Finset.Iic r, (gap u - η / 2) < ∑ u ∈ Finset.Iic r, s u :=
          Finset.sum_lt_sum_of_nonempty ⟨r, Finset.mem_Iic.mpr le_rfl⟩ fun u _ ↦
            (hs u (Set.mem_univ u)).1
        simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hlt
      have hhi : prefixCumSum s r ≤ mid r + ((Finset.Iic r).card : ℝ) * (η / 2) := by
        rw [prefixCumSum, ← hgap_sum r]
        have hle : ∑ u ∈ Finset.Iic r, s u ≤ ∑ u ∈ Finset.Iic r, (gap u + η / 2) :=
          Finset.sum_le_sum fun u _ ↦ (hs u (Set.mem_univ u)).2
        simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using hle
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hηr : η ≤ (b r - a r) / (2 * (k : ℝ)) := le_trans (hη_le r) (min_le_left _ _)
      have hbound : ((Finset.Iic r).card : ℝ) * (η / 2) ≤ (b r - a r) / 2 := by
        calc ((Finset.Iic r).card : ℝ) * (η / 2)
            ≤ (k : ℝ) * (η / 2) := by nlinarith
          _ ≤ (k : ℝ) * (((b r - a r) / (2 * (k : ℝ))) / 2) := by nlinarith
          _ = (b r - a r) / 4 := by field_simp [ne_of_gt hk_pos]; ring
          _ ≤ (b r - a r) / 2 := by linarith [hab r]
      dsimp only [mid] at hlo hhi
      exact ⟨by linarith, by linarith⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [lsPrefixExpPi, Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    have hηg : η ≤ gap r / 2 := le_trans (hη_le r) (min_le_right _ _)
    have hr_pos : 0 < M.totalRate r.1 (lt_of_lt_of_le r.2 hk) (t₀.take r.1 (le_of_lt r.2)) :=
      M.totalRate_pos' _ _ _
    rw [expMeasure_Ioc_of_nonneg hr_pos (by linarith) (by linarith)]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))).ne'

/-- Direct conditional multivariate conditional hazard rate limit on `lsMeasure M` conditioned on
any ordered positive-width failure-time box `∏_{r < k} (a r, b r]` lying at or before time `t`
(eqs. `DefMCHR`, `DefTHLSMNv`). -/
theorem mchr_cond_lsMeasure_orderedBox {m k : ℕ} (M : OrderDependentLS m) (hk : k < m)
    (t₀ : PrefixTuple m k) (hpos : 0 < lsPrefixWeight M k (le_of_lt hk) t₀)
    (j : Fin m) (hj : j ∉ t₀.toFinset) (a b : Fin k → ℝ) (t : ℝ)
    (ha0 : ∀ r : Fin k, 0 ≤ a r) (hab : ∀ r : Fin k, a r < b r)
    (hsep : ∀ r₁ r₂ : Fin k, r₁ < r₂ → b r₁ ≤ a r₂)
    (ht0 : 0 ≤ t) (hbt : ∀ r : Fin k, b r ≤ t) :
    Tendsto
      (fun Δt : ℝ ↦
        Δt⁻¹ * ((lsMeasure M)[|prefixWindowEvent t₀ (orderedBox a b) t]).real {x | x j ≤ t + Δt})
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.rate k hk t₀ j hj)) :=
  mchr_cond_lsMeasure_direct M hk t₀ hpos j hj t (measurableSet_orderedBox a b)
    (lsPrefixTimeLaw_orderedBox_pos M (le_of_lt hk) t₀ ha0 hab hsep)
    fun u hu ↦ by
      unfold lastCoord; split_ifs with hk0
      · exact le_trans (hu ⟨k - 1, by omega⟩).2 (hbt ⟨k - 1, by omega⟩)
      · exact ht0

/-- Conditional multivariate conditional hazard rate `λ_j(t | t₀; t_1, ..., t_k) = μ_j(t₀)`
evaluated on the residual load-sharing law `lsMeasure (M.afterPrefix k hk t₀)` (linked to
`lsMeasure M` via `cond_prefixEvent_map_residualTimes_lsMeasure`). -/
theorem mchr_cond_lsMeasure {m : ℕ} (M : OrderDependentLS m) (k : ℕ) (hk : k < m)
    (t₀ : PrefixTuple m k) (j : Fin m) (hj : j ∉ t₀.toFinset)
    (t_k t : ℝ) (ht : t_k ≤ t) :
    Tendsto
      (fun Δt : ℝ ↦
        Δt⁻¹ * ((lsMeasure (M.afterPrefix k hk t₀))[|{x | ∀ i, t - t_k < x i}]).real
          {x | x (residualIdx t₀ j hj) ≤ (t - t_k) + Δt})
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.rate k hk t₀ j hj)) := by
  have hmk : 0 < m - k := by omega
  have h := mchr_empty_lsMeasure hmk (M.afterPrefix k hk t₀) (residualIdx t₀ j hj) (t - t_k)
    (by linarith)
  have hemp : t₀.appendResidual (PrefixTuple.empty (m - k)) = t₀ :=
    Subtype.ext (funext fun _ ↦ by simp [PrefixTuple.appendResidual])
  have hrate :
      (M.afterPrefix k hk t₀).rate 0 hmk (PrefixTuple.empty (m - k)) (residualIdx t₀ j hj)
        (by simp) = M.rate k hk t₀ j hj :=
    M.rate_congr (by omega) hk rfl (heq_of_eq hemp) (residualEmb_residualIdx t₀ j hj) _ _
  rwa [hrate] at h

end Papers.arxiv_2205_15679
