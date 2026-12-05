module

public import Papers.arxiv_2205_12200.HkAlphaCutoffs
public import TauCeti.Analysis.Normed.Interpolation.RealMethod

import PaperLib.Analysis.Interpolation.JMethod
import Papers.arxiv_2205_12200.HkAlphaTraceBounds
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Real Interpolation of Boundary-Adapted Kawahara Sobolev Spaces

Peetre `K`-method real interpolation equivalence `(L²(I), H^5_α(I))_{k/5, 2} ≃L[ℝ] H^k_α(I)` for
`1 ≤ k ≤ 4` and operator interpolation across `H^k_α(I)` (`0 ≤ k ≤ 5`), using the `J`-method
intersection density for the forward embedding and Hermite boundary cutoffs, dual moment trace
bounds, and multiplicative Haar Hardy inequalities for the reverse embedding.

## Main declarations

* `hkAlphaKMethodEquiv`, `sumSpaceEmbed_hkAlphaKMethodEquiv`,
  `sumSpaceEmbed_hkAlphaKMethodEquiv_symm`: continuous linear equivalence between the Peetre
  `K`-method interpolation space `(hkAlphaCouple α).KMethodSpace (k / 5) 2` and `HkAlphaSpace α k`
  for `1 ≤ k ≤ 4`.
* `hkAlphaInterpConst`, `hkAlphaInterpConst_pos`, `hkAlphaInterpolatedOp`,
  `valueHkL_hkAlphaInterpolatedOp`, `norm_hkAlphaInterpolatedOp_le`: operator interpolation on
  `H^k_α(I)` (`1 ≤ k ≤ 4`) with an operator-independent constant.

Every declaration in this module uses only standard Lean axioms.

## Source correspondence

* Section 2.2 (`main.tex` L364–370): interpolation between `L²(I)`
  and `D(A) = H^5_α(I)` yielding intermediate `H^k_α(I)` estimates for `k = 1, 2, 3, 4`.

## Formalization Notes

None in this module.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace Papers.arxiv_2205_12200

/-! ### 1. Forward Embedding `(L²(I), H^5_α(I))_{k/5, 2} →L[ℝ] H^k_α(I)` -/

private lemma ratio_mem_Ioo {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : (k : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, by linarith [show (k : ℝ) ≤ 4 by exact_mod_cast hk4]⟩

private def alphaToFullSumL (α : ℝ) : (hkAlphaCouple α).SumSpace →L[ℝ] hkFullCouple.SumSpace :=
  (hkAlphaCouple α).sumLift hkFullCouple.fstToSum
    (hkFullCouple.sndToSum.comp (hkAlphaSubmodule α 5).subtypeL) fun x ↦
      hkFullCouple.sumSpace_ext <| by
        simpa [hkAlphaCouple_embed₀, hkAlphaCouple_embed₁, hkFullCouple_embed₀,
          hkFullCouple_embed₁] using (hkAlphaCouple α).embed₀_interFst x

private lemma alphaToFullSumL_fst (α : ℝ) (f : L2Space) :
    (alphaToFullSumL α).toLinearMap ((hkAlphaCouple α).fstToSum f) =
      hkFullCouple.fstToSum (ContinuousLinearMap.id ℝ L2Space f) := by simp [alphaToFullSumL]

private lemma alphaToFullSumL_snd (α : ℝ) (u : HkAlphaSpace α 5) :
    (alphaToFullSumL α).toLinearMap ((hkAlphaCouple α).sndToSum u) =
      hkFullCouple.sndToSum ((hkAlphaSubmodule α 5).subtypeL u) := by simp [alphaToFullSumL]

private def lowerOrderChain : (m n : ℕ) → m ≤ n → HkSpace n →L[ℝ] HkSpace m
  | m, 0, h => by have hm : m = 0 := Nat.le_zero.mp h; subst hm; exact ContinuousLinearMap.id ℝ _
  | m, n + 1, h =>
      if heq : m = n + 1 then heq ▸ ContinuousLinearMap.id ℝ (HkSpace m)
      else (lowerOrderChain m n (Nat.lt_succ_iff.mp (lt_of_le_of_ne h heq))).comp
        (lowerOrderHkL n)

private lemma valueHkL_lowerOrderChain :
    ∀ (m n : ℕ) (h : m ≤ n) (u : HkSpace n), valueHkL m (lowerOrderChain m n h u) = valueHkL n u
  | m, 0, h, u => by have hm : m = 0 := Nat.le_zero.mp h; subst hm; rfl
  | m, n + 1, h, u => by
      dsimp only [lowerOrderChain]; split_ifs with heq
      · subst heq; rfl
      · rw [ContinuousLinearMap.comp_apply, valueHkL_lowerOrderChain m n _, lowerOrderHkL_apply,
          valueHkL_apply, ← TauCeti.Wkp.value_succ, ← valueHkL_apply]

private lemma lowerOrderHkL_mem_hkAlpha {α : ℝ} {m : ℕ} (hm : m ≤ 4) {u : HkSpace (m + 1)}
    (hu : u ∈ hkAlphaSubmodule α (m + 1)) : lowerOrderHkL m u ∈ hkAlphaSubmodule α m := by
  refine ((isClosed_hkAlphaSubmodule α m).preimage
    (lowerOrderHkL m).continuous).closure_subset_iff.mpr (fun _ hv ↦ hv)
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨f, hf, hmem, hlt⟩ :=
    exists_contDiff_infty_mem_hkAlpha_dist_lt α (m + 1) (by omega) ⟨u, hu⟩ hε
  let fs : smoothSubmodule := mkSmooth f hf
  refine ⟨smoothToHkₗ (m + 1) fs, ?_, ?_⟩
  · change lowerOrderHkL m (smoothToHkₗ (m + 1) fs) ∈ hkAlphaSubmodule α m
    rw [lowerOrderHkL_smoothToHkₗ, mem_hkAlphaSubmodule_iff]
    have hmem' : smoothToHkₗ (m + 1) fs ∈ hkAlphaSubmodule α (m + 1) := by
      dsimp only [fs]; rw [smoothToHkₗ_mkSmooth]; exact hmem
    rw [mem_hkAlphaSubmodule_iff] at hmem'
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h0 := hmem'.1 i (Nat.lt_succ_of_lt hi)
      rw [traceZeroL_smoothToHkₗ, traceOneL_smoothToHkₗ] at h0 ⊢; exact h0
    · have h1 := hmem'.2.1 i (Nat.lt_succ_of_lt hi)
      rw [traceZeroL_smoothToHkₗ, traceOneL_smoothToHkₗ] at h1 ⊢; exact h1
    · have h2 := hmem'.2.2 i (Nat.lt_succ_of_lt hi)
      rw [traceZeroL_smoothToHkₗ, traceOneL_smoothToHkₗ] at h2 ⊢; exact h2
  · rw [dist_eq_norm']
    dsimp only [fs]; rw [smoothToHkₗ_mkSmooth]; exact hlt

private lemma lowerOrderChain_mem_hkAlpha {α : ℝ} :
    ∀ (m n : ℕ) (h : m ≤ n) (_hn : n ≤ 5) {u : HkSpace n},
      u ∈ hkAlphaSubmodule α n → lowerOrderChain m n h u ∈ hkAlphaSubmodule α m
  | m, 0, h, _, u, hu => by have hm : m = 0 := Nat.le_zero.mp h; subst hm; exact hu
  | m, n + 1, h, hn, u, hu => by
      dsimp only [lowerOrderChain]; split_ifs with heq
      · subst heq; exact hu
      · exact lowerOrderChain_mem_hkAlpha m n _ (by omega)
          (lowerOrderHkL_mem_hkAlpha (by omega) hu)

private lemma denseRange_ofInter_hkAlpha (α : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    DenseRange (TauCeti.CompatibleCouple.KMethodSpace.ofInter (C := hkAlphaCouple α) θ 2 hθ) := by
  let C := hkAlphaCouple α
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨v, hrep, hJ4⟩ := TauCeti.CompatibleCouple.exists_isJRep_jFunctional_le
    (C := C) hθ two_ne_zero (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)
  let cJ : ℝ := 2 * (Real.log 2) ^ (2 : ℝ)⁻¹ * (2 : ℝ) ^ |θ| *
    TauCeti.CompatibleCouple.jKernelSum θ
  have hcJ_pos : 0 < cJ := mul_pos (mul_pos (mul_pos two_pos
    (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)) (by positivity))
    (TauCeti.CompatibleCouple.jKernelSum_pos hθ)
  have h4 : C.jSeqENorm θ 2 v ≤ ENNReal.ofReal 4 *
      eLpNorm (fun m : ℤ ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
        C.kFunctional ((2 : ℝ) ^ (m : ℝ)) (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u))
        2 Measure.count := by
    rw [TauCeti.CompatibleCouple.jSeqENorm_def,
      (Real.eNorm_of_nonneg (by positivity) : ‖(4 : ℝ)‖ₑ = ENNReal.ofReal 4).symm,
      ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae_real .of_discrete (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (C.jFunctional_nonneg _)),
      Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hJ4 m) (by positivity)).trans_eq (by ring)
  have h4_lt : C.jSeqENorm θ 2 v < (⊤ : ℝ≥0∞) := h4.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((TauCeti.CompatibleCouple.mem_kMethod_iff_eLpNorm_dyadic_lt_top
        (C := C) two_ne_zero).1 (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u)))
  rw [TauCeti.CompatibleCouple.jSeqENorm_def] at h4_lt
  let a : ℤ → ℝ := fun m ↦
    ((2 : ℝ) ^ (-θ * (m : ℝ)) * C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (v m)) ^ 2
  have ha_sum : Summable a :=
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
      ((memℓp_iff_eLpNorm_count_lt_top two_ne_zero).mpr h4_lt)).congr fun m ↦ by
        simp only [a, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hsum_Icc : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a m) atTop
      (𝓝 (∑' m : ℤ, a m)) := ha_sum.hasSum.comp (tendsto_atTop_atTop.mpr fun t ↦
    ⟨t.sup Int.natAbs, fun N hN m hm ↦ Finset.mem_Icc.mpr ⟨by
      have := (Finset.le_sup (f := Int.natAbs) hm).trans hN; omega,
      by have := (Finset.le_sup (f := Int.natAbs) hm).trans hN; omega⟩⟩)
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' m : ℤ,
      if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else a m) atTop (𝓝 0) := by
    have hdiff_ev : (fun N : ℕ ↦ ∑' m : ℤ,
        if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else a m) = fun N : ℕ ↦
        (∑' m : ℤ, a m) - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a m := funext fun N ↦ by
      let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hind : (fun m : ℤ ↦ if m ∈ s then (0 : ℝ) else a m) = (s : Set ℤ)ᶜ.indicator a := by
        ext m; by_cases hm : m ∈ s <;> simp [hm]
      rw [hind, ← _root_.tsum_subtype (s : Set ℤ)ᶜ a, ← ha_sum.sum_add_tsum_subtype_compl s]
      exact (add_sub_cancel_left _ _).symm
    rw [hdiff_ev]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' m : ℤ, a m)).sub hsum_Icc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 (by
    simpa [mul_zero, Real.sqrt_zero] using htend_tail.sqrt.const_mul cJ)).2 ε hε)
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨∑ m ∈ s, v m, ?_⟩
  have hrep_sub : C.IsJRep (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u -
      TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
        (TauCeti.CompatibleCouple.KMethodSpace.ofInter (C := C) θ 2 hθ (∑ m ∈ s, v m)))
      (fun m ↦ if m ∈ s then 0 else v m) := by
    rw [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_ofInter, TauCeti.CompatibleCouple.isJRep_iff]
    rw [TauCeti.CompatibleCouple.isJRep_iff] at hrep
    have hx_sum : C.fstToSum (C.interFst (∑ m ∈ s, v m)) =
        ∑ m ∈ s, if m ∈ s then C.fstToSum (C.interFst (v m)) else 0 := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun m hm ↦ (ite_eq_left_iff.mpr fun h ↦ (h hm).elim).symm
    have hsub_eq : (fun m : ℤ ↦ C.fstToSum (C.interFst (if m ∈ s then 0 else v m))) =
        fun m : ℤ ↦ C.fstToSum (C.interFst (v m)) -
          if m ∈ s then C.fstToSum (C.interFst (v m)) else 0 := by
      ext m; by_cases hm : m ∈ s <;> simp [hm]
    rw [hx_sum, hsub_eq]
    exact hrep.sub (hasSum_sum_of_ne_finset_zero (f := fun m : ℤ ↦
      if m ∈ s then C.fstToSum (C.interFst (v m)) else 0) fun m hm ↦
        ite_eq_right_iff.mpr fun h ↦ (hm h).elim)
  have hk_le := TauCeti.CompatibleCouple.kMethodENorm_le_mul_jMethodENorm hθ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u -
      TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
        (TauCeti.CompatibleCouple.KMethodSpace.ofInter (C := C) θ 2 hθ (∑ m ∈ s, v m)))
  have hj_le := TauCeti.CompatibleCouple.jMethodENorm_le_of_isJRep (θ := θ) (q := 2) hrep_sub
  let tail : ℝ := ∑' m : ℤ, if m ∈ s then (0 : ℝ) else a m
  have htail_nn : 0 ≤ tail := tsum_nonneg fun m ↦ by split_ifs <;> positivity
  have hjseq_le : C.jSeqENorm θ 2 (fun m ↦ if m ∈ s then 0 else v m) =
      ENNReal.ofReal (Real.sqrt tail) := by
    rw [TauCeti.CompatibleCouple.jSeqENorm_def, eLpNorm_count_eq_tsum (by norm_num) (by norm_num)]
    let g : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) *
      C.jFunctional ((2 : ℝ) ^ (m : ℝ)) (if m ∈ s then 0 else v m)
    have hg_sq : ∀ m : ℤ, ‖g m‖ ^ (2 : ℝ) = if m ∈ s then (0 : ℝ) else a m := fun m ↦ by
      by_cases hm : m ∈ s
      · simp [g, a, hm]
      · simp [g, a, hm, ← abs_mul, sq_abs]
    have hg_sum : Summable fun m : ℤ ↦ ‖g m‖ ^ (2 : ℝ) := ha_sum.of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ by
        rw [hg_sq m]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hts_eq : ∑' m : ℤ, ‖g m‖ₑ ^ (2 : ℝ) = ENNReal.ofReal tail := by
      simp_rw [fun m : ℤ ↦ show ‖g m‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖g m‖ ^ (2 : ℝ)) by
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hg_sum]
      exact congrArg ENNReal.ofReal (tsum_congr hg_sq)
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [hts_eq, Real.sqrt_eq_rpow, one_div, ENNReal.ofReal_rpow_of_nonneg htail_nn (by norm_num)]
  have hdist_le : dist u
      (TauCeti.CompatibleCouple.KMethodSpace.ofInter (C := C) θ 2 hθ (∑ m ∈ s, v m)) ≤
      cJ * Real.sqrt tail := by
    rw [dist_eq_norm, TauCeti.CompatibleCouple.KMethodSpace.norm_def, map_sub]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hk_le.trans ?_)
    rw [ENNReal.ofReal_mul hcJ_pos.le,
      show ENNReal.ofReal (2 * Real.log 2 ^ (ENNReal.toReal 2)⁻¹ *
        2 ^ |θ| * TauCeti.CompatibleCouple.jKernelSum θ) = ENNReal.ofReal cJ by
      simp only [cJ, ENNReal.toReal_ofNat]]
    exact mul_le_mul_right (hj_le.trans hjseq_le.le) _
  exact hdist_le.trans_lt (by simpa [tail, s, Finset.mem_Icc] using hN N le_rfl)

private def alphaKMethodToHkAlphaL (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (hkAlphaCouple α).KMethodSpace ((k : ℝ) / 5) 2 →L[ℝ] HkAlphaSpace α k :=
  let Tfull : (hkAlphaCouple α).KMethodSpace ((k : ℝ) / 5) 2 →L[ℝ] HkSpace k :=
    (hkFullKMethodEquiv k hk1 hk4).toContinuousLinearMap.comp
      (TauCeti.CompatibleCouple.KMethodSpace.map (alphaToFullSumL α).toLinearMap
        (T₀ := ContinuousLinearMap.id ℝ L2Space) (T₁ := (hkAlphaSubmodule α 5).subtypeL)
        (alphaToFullSumL_fst α) (alphaToFullSumL_snd α))
  Tfull.codRestrict (hkAlphaSubmodule α k) fun w ↦ by
    have hθ := ratio_mem_Ioo hk1 hk4
    refine (denseRange_ofInter_hkAlpha α hθ).induction_on w
      ((isClosed_hkAlphaSubmodule α k).preimage Tfull.continuous) fun x ↦ ?_
    have hv_eq : valueHkL k (Tfull (TauCeti.CompatibleCouple.KMethodSpace.ofInter
        ((k : ℝ) / 5) 2 hθ x)) =
        valueHkL k (lowerOrderChain k 5 (by omega)
          ((hkAlphaCouple α).interSnd x : HkSpace 5)) := by
      dsimp only [Tfull, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [← sumSpaceEmbed_hkFullKMethodEquiv, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map,
        TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_ofInter]
      change hkFullCouple.sumSpaceEmbed ((alphaToFullSumL α).toLinearMap
        ((hkAlphaCouple α).fstToSum ((hkAlphaCouple α).interFst x))) = _
      rw [alphaToFullSumL_fst, ContinuousLinearMap.id_apply,
        TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, hkFullCouple_embed₀_apply]
      have hinter := (hkAlphaCouple α).embed₀_interFst x
      rw [hkAlphaCouple_embed₀_apply, hkAlphaCouple_embed₁_apply] at hinter
      rw [hinter, valueHkL_lowerOrderChain k 5 (by omega)]
    change Tfull (TauCeti.CompatibleCouple.KMethodSpace.ofInter ((k : ℝ) / 5) 2 hθ x) ∈
      hkAlphaSubmodule α k
    rw [valueHkL_injective k hv_eq]
    exact lowerOrderChain_mem_hkAlpha k 5 (by omega) le_rfl ((hkAlphaCouple α).interSnd x).2

private lemma valueHkL_alphaKMethodToHkAlphaL (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (w : (hkAlphaCouple α).KMethodSpace ((k : ℝ) / 5) 2) :
    valueHkL k (alphaKMethodToHkAlphaL α k hk1 hk4 w : HkSpace k) =
      (hkAlphaCouple α).sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w) := by
  dsimp only [alphaKMethodToHkAlphaL]
  rw [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← sumSpaceEmbed_hkFullKMethodEquiv,
    TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map]
  obtain ⟨x₀, x₁, hx⟩ := (hkAlphaCouple α).exists_fstToSum_add_sndToSum_eq
    (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w)
  rw [← hx, map_add, alphaToFullSumL_fst, alphaToFullSumL_snd, ContinuousLinearMap.id_apply,
    Submodule.subtypeL_apply, map_add, map_add, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
    TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum,
    TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
    TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum, hkFullCouple_embed₀_apply,
    hkFullCouple_embed₁_apply, hkAlphaCouple_embed₀_apply, hkAlphaCouple_embed₁_apply]

/-! ### 2. Reverse Embedding `H^k_α(I) →L[ℝ] (L²(I), H^5_α(I))_{k/5, 2}` and Equivalence -/

private noncomputable def hermiteScaleConst : ℝ := (1 + 243 * Real.sqrt 6) * hermiteCutBound
private noncomputable def revConstA (α : ℝ) : ℝ :=
  1 + 12 * hermiteScaleConst * (1 + |α|) * dualPolyBound
private noncomputable def revConstB (α : ℝ) : ℝ :=
  3 * hermiteScaleConst * (1 + |α|) * dualPolyBound

private lemma revConstA_pos (α : ℝ) : 0 < revConstA α := by
  have h1 : 0 ≤ hermiteScaleConst :=
    mul_nonneg (by positivity) hermiteCutBound_nonneg
  have h2 : 0 ≤ dualPolyBound := dualPolyBound_nonneg
  have h3 : 0 ≤ 12 * hermiteScaleConst * (1 + |α|) * dualPolyBound := by positivity
  unfold revConstA; linarith

private lemma revConstB_nonneg (α : ℝ) : 0 ≤ revConstB α := by
  have h1 : 0 ≤ hermiteScaleConst :=
    mul_nonneg (by positivity) hermiteCutBound_nonneg
  have h2 : 0 ≤ dualPolyBound := dualPolyBound_nonneg
  unfold revConstB; positivity

private lemma hermiteStep_le_two (α : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hk4 : k ≤ 4)
    (f : smoothSubmodule) (hf_mem : smoothToHkₗ k f ∈ hkAlphaSubmodule α k)
    (g₀ : ℝ → ℝ) (hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀)
    {t h S H_L H_R : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hh0 : 0 < h) (hh1 : h ≤ 1 / 3)
    (hS0 : 0 ≤ S) (hHL0 : 0 ≤ H_L) (hHR0 : 0 ≤ H_R)
    (hHL_def : H_L = h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k f.1 s|)
    (hHR_def : H_R = h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (1 - h) 1, |iteratedDeriv k f.1 s|)
    (hr₀_avg_le : ∀ {s : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → volume s = ENNReal.ofReal h →
      h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |f.1 x - g₀ x| ≤ S)
    (hg5_avg_le : ∀ {s : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → volume s = ENNReal.ofReal h →
      h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |iteratedDeriv 5 g₀ x|) ≤ S)
    (hterm_scale : ∀ (c : ℝ) (Φ : smoothSubmodule) (j : Fin 3),
      ‖valueHkL 5 (smoothToHkₗ 5 Φ)‖ ≤ hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) →
      ‖smoothToHkₗ 5 Φ‖ ≤ Real.sqrt 6 * hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) / h ^ 5 →
      ‖valueHkL 5 (smoothToHkₗ 5 (c • Φ))‖ + t * ‖smoothToHkₗ 5 (c • Φ)‖ ≤
        hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |c|)) :
    ∃ (b : smoothSubmodule), smoothToHkₗ 5 (mkSmooth g₀ hg₀ - b) ∈ hkAlphaSubmodule α 5 ∧
      ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖ ≤
        12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S +
          3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
  let g_sm : smoothSubmodule := mkSmooth g₀ hg₀
  have hsc0 : 0 ≤ hermiteScaleConst := mul_nonneg (by positivity) hermiteCutBound_nonneg
  have hdp0 : 0 ≤ dualPolyBound := dualPolyBound_nonneg
  have hhk0 : 0 ≤ h ^ (k : ℝ) := Real.rpow_nonneg hh0.le _
  have hIooL_sub : Ioo (0 : ℝ) h ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith)
  have hIooR_sub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (by linarith)
  have hvolL : volume (Ioo (0 : ℝ) h) = ENNReal.ofReal h := by rw [Real.volume_Ioo, sub_zero]
  have hvolR : volume (Ioo (1 - h) 1) = ENNReal.ofReal h := by rw [Real.volume_Ioo]; congr 1; ring
  have hdec : ∀ x ∈ Ioo (0 : ℝ) 1, f.1 x = (f.1 x - g₀ x) + g₀ x := fun _ _ ↦ by ring
  have hu_mem := mem_hkAlphaSubmodule_iff.mp hf_mem
  have hf0L : ∀ (j : Fin 3), j.1 < k → iteratedDeriv j.1 f.1 0 = 0 := fun j hj ↦ by
    rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
    · rw [hj0]; simpa [traceZeroL_smoothToHkₗ] using (hu_mem.1 0 (by omega)).1
    · rw [hj1]; simpa [traceZeroL_smoothToHkₗ] using (hu_mem.2.1 0 (by omega)).1
  have hf0R : ∀ (j : Fin 3), j.1 < k → iteratedDeriv j.1 f.1 1 = 0 := fun j hj ↦ by
    rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
    · rw [hj0]; simpa [traceOneL_smoothToHkₗ] using (hu_mem.1 0 (by omega)).2
    · rw [hj1]; simpa [traceOneL_smoothToHkₗ] using (hu_mem.2.1 0 (by omega)).2
  let b : smoothSubmodule := ∑ j : Fin 3,
    (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)
  refine ⟨b, ?_, ?_⟩
  · have hlin : ∀ m : Fin 3,
        iteratedDeriv m.1 (g_sm - b).1 0 = 0 ∧ iteratedDeriv m.1 (g_sm - b).1 1 = 0 := by
      intro m
      have hsub_fn : (g_sm - b).1 = g₀ - fun x ↦ ∑ j : Fin 3,
          (iteratedDeriv j.1 g₀ 0 * (hermitePhiL j.1 h).1 x +
            iteratedDeriv j.1 g₀ 1 * (hermitePhiR j.1 h).1 x) := by
        ext x; simp [b, g_sm, Fin.sum_univ_three]
      have hm_le : (m.1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m.1 : ℕ∞) ≤ ⊤)
      have hc_sum : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ j : Fin 3,
          (iteratedDeriv j.1 g₀ 0 * (hermitePhiL j.1 h).1 x +
            iteratedDeriv j.1 g₀ 1 * (hermitePhiR j.1 h).1 x)) :=
        ContDiff.sum fun j _ ↦ (contDiff_const.mul (contDiff_smoothSubmodule _)).add
          (contDiff_const.mul (contDiff_smoothSubmodule _))
      have hder : ∀ x : ℝ, iteratedDeriv m.1 (g_sm - b).1 x = iteratedDeriv m.1 g₀ x -
          ∑ j : Fin 3, (iteratedDeriv j.1 g₀ 0 * iteratedDeriv m.1 (hermitePhiL j.1 h).1 x +
            iteratedDeriv j.1 g₀ 1 * iteratedDeriv m.1 (hermitePhiR j.1 h).1 x) := fun x ↦ by
        rw [hsub_fn, iteratedDeriv_sub (hg₀.of_le hm_le).contDiffAt (hc_sum.of_le hm_le).contDiffAt,
          iteratedDeriv_sum_contDiff Finset.univ (fun j _ ↦
            (contDiff_const.mul (contDiff_smoothSubmodule _)).add
              (contDiff_const.mul (contDiff_smoothSubmodule _))) m.1 x]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        let fl : ℝ → ℝ := fun y ↦ iteratedDeriv j.1 g₀ 0 * (hermitePhiL j.1 h).1 y
        let fr : ℝ → ℝ := fun y ↦ iteratedDeriv j.1 g₀ 1 * (hermitePhiR j.1 h).1 y
        have ha1 : ContDiff ℝ (⊤ : ℕ∞) fl := contDiff_const.mul (contDiff_smoothSubmodule _)
        have ha2 : ContDiff ℝ (⊤ : ℕ∞) fr := contDiff_const.mul (contDiff_smoothSubmodule _)
        change iteratedDeriv m.1 (fl + fr) x = _
        rw [iteratedDeriv_add (ha1.of_le hm_le).contDiffAt (ha2.of_le hm_le).contDiffAt,
          show fl = iteratedDeriv j.1 g₀ 0 • (hermitePhiL j.1 h).1 from funext fun _ ↦ rfl,
          show fr = iteratedDeriv j.1 g₀ 1 • (hermitePhiR j.1 h).1 from funext fun _ ↦ rfl,
          iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, smul_eq_mul, smul_eq_mul]
      constructor <;> rw [hder]
      · simp_rw [fun j : Fin 3 ↦ (hermitePhiL_traces (j := j.1) (m := m.1) hh0 hh1).1,
          fun j : Fin 3 ↦ (hermitePhiR_traces (j := j.1) (m := m.1) hh0 hh1).1,
          mul_zero, add_zero]
        rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
          simp [Fin.sum_univ_three]
      · simp_rw [fun j : Fin 3 ↦ (hermitePhiL_traces (j := j.1) (m := m.1) hh0 hh1).2,
          fun j : Fin 3 ↦ (hermitePhiR_traces (j := j.1) (m := m.1) hh0 hh1).2,
          mul_zero, zero_add]
        rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
          simp [Fin.sum_univ_three]
    rw [mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl,
      traceZeroL_smoothToHkₗ, traceOneL_smoothToHkₗ, traceZeroL_smoothToHkₗ,
      traceOneL_smoothToHkₗ, traceOneL_smoothToHkₗ, traceZeroL_smoothToHkₗ]
    have hlin2 : iteratedDeriv 2 (g_sm - b).1 0 = 0 ∧
        iteratedDeriv 2 (g_sm - b).1 1 = 0 := hlin 2
    exact ⟨(hlin 0).1, (hlin 0).2, (hlin 1).1, (hlin 1).2, by rw [hlin2.1, hlin2.2, mul_zero]⟩
  · have hbL : ∀ j : Fin 3, h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 0| ≤
        2 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * H_L := fun j ↦ by
      have ht_tr := abs_trace_from_decomp (j := j) hk1 hk4
        (contDiff_smoothSubmodule f) hg₀ (hf0L j) hdec hh0 hh1
      have hd1 := mul_le_mul_of_nonneg_left (hr₀_avg_le hIooL_sub hvolL) hdp0
      have hd2 := mul_le_mul_of_nonneg_left (hg5_avg_le hIooL_sub hvolL) hdp0
      rw [← hHL_def] at ht_tr; linarith
    have hbR : ∀ j : Fin 3, h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 1| ≤
        2 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * H_R := fun j ↦ by
      have ht_tr := abs_trace_from_decomp_one (j := j) hk1 hk4
        (contDiff_smoothSubmodule f) hg₀ (hf0R j) hdec hh0 hh1
      have hd1 := mul_le_mul_of_nonneg_left (hr₀_avg_le hIooR_sub hvolR) hdp0
      have hd2 := mul_le_mul_of_nonneg_left (hg5_avg_le hIooR_sub hvolR) hdp0
      rw [← hHR_def] at ht_tr; linarith
    have hb_term : ∀ j : Fin 3,
        ‖valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h +
          iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))‖ +
        t * ‖smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h +
          iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)‖ ≤
        hermiteScaleConst * (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) :=
      fun j ↦ by
      have hL := hterm_scale (iteratedDeriv j.1 g₀ 0) (hermitePhiL j.1 h) j
        (norm_hermitePhiL_le j.2 hh0 hh1).1 (norm_hermitePhiL_le j.2 hh0 hh1).2
      have hR := hterm_scale (iteratedDeriv j.1 g₀ 1) (hermitePhiR j.1 h) j
        (norm_hermitePhiR_le j.2 hh0 hh1).1 (norm_hermitePhiR_le j.2 hh0 hh1).2
      rw [map_add, map_add]
      have hn1 := norm_add_le
        (valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h)))
        (valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)))
      have hn2 := norm_add_le (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h))
        (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))
      have hsum_b : hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 0|) +
          hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 1|) ≤
          hermiteScaleConst *
            (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [hbL j, hbR j]) hsc0
      have ht_mul := mul_le_mul_of_nonneg_left hn2 ht.1.le; linarith
    have hn_sum : ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖ ≤
        3 * (hermiteScaleConst *
          (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R))) := by
      dsimp only [b]; rw [map_sum, map_sum]
      have hs1 := norm_sum_le (s := Finset.univ) fun j : Fin 3 ↦ valueHkL 5 (smoothToHkₗ 5
        (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))
      have hs2 := norm_sum_le (s := Finset.univ) fun j : Fin 3 ↦ smoothToHkₗ 5
        (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)
      have hs_le : (∑ j : Fin 3, ‖valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 •
          hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))‖) +
          t * ∑ j : Fin 3, ‖smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 •
          hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)‖ ≤
          3 * (hermiteScaleConst *
            (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact (Finset.sum_le_sum fun j _ ↦ hb_term j).trans_eq (by simp)
      have ht_mul := mul_le_mul_of_nonneg_left hs2 ht.1.le; linarith
    have h1α : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    calc ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖
        ≤ 3 * (hermiteScaleConst * (4 * dualPolyBound * S +
            dualPolyBound * h ^ (k : ℝ) * (H_L + H_R))) := hn_sum
      _ = 12 * hermiteScaleConst * 1 * dualPolyBound * S +
            3 * hermiteScaleConst * 1 * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by ring
      _ ≤ 12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S +
            3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
          gcongr

private lemma hermiteStep_ge_three (α : ℝ) {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (f : smoothSubmodule) (hf_mem : smoothToHkₗ k f ∈ hkAlphaSubmodule α k)
    (g₀ : ℝ → ℝ) (hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀)
    {t h S H_L H_R : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hh0 : 0 < h) (hh1 : h ≤ 1 / 3)
    (hS0 : 0 ≤ S) (hHL0 : 0 ≤ H_L) (hHR0 : 0 ≤ H_R)
    (hHL_def : H_L = h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k f.1 s|)
    (hHR_def : H_R = h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (1 - h) 1, |iteratedDeriv k f.1 s|)
    (hr₀_avg_le : ∀ {s : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → volume s = ENNReal.ofReal h →
      h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |f.1 x - g₀ x| ≤ S)
    (hg5_avg_le : ∀ {s : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → volume s = ENNReal.ofReal h →
      h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |iteratedDeriv 5 g₀ x|) ≤ S)
    (hterm_scale : ∀ (c : ℝ) (Φ : smoothSubmodule) (j : Fin 3),
      ‖valueHkL 5 (smoothToHkₗ 5 Φ)‖ ≤ hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) →
      ‖smoothToHkₗ 5 Φ‖ ≤ Real.sqrt 6 * hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) / h ^ 5 →
      ‖valueHkL 5 (smoothToHkₗ 5 (c • Φ))‖ + t * ‖smoothToHkₗ 5 (c • Φ)‖ ≤
        hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |c|)) :
    ∃ (b : smoothSubmodule), smoothToHkₗ 5 (mkSmooth g₀ hg₀ - b) ∈ hkAlphaSubmodule α 5 ∧
      ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖ ≤
        12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S +
          3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
  let g_sm : smoothSubmodule := mkSmooth g₀ hg₀
  have hk1 : 1 ≤ k := by omega
  have hsc0 : 0 ≤ hermiteScaleConst := mul_nonneg (by positivity) hermiteCutBound_nonneg
  have hdp0 : 0 ≤ dualPolyBound := dualPolyBound_nonneg
  have hhk0 : 0 ≤ h ^ (k : ℝ) := Real.rpow_nonneg hh0.le _
  have hIooL_sub : Ioo (0 : ℝ) h ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith)
  have hIooR_sub : Ioo (1 - h) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (by linarith)
  have hvolL : volume (Ioo (0 : ℝ) h) = ENNReal.ofReal h := by rw [Real.volume_Ioo, sub_zero]
  have hvolR : volume (Ioo (1 - h) 1) = ENNReal.ofReal h := by rw [Real.volume_Ioo]; congr 1; ring
  have hdec : ∀ x ∈ Ioo (0 : ℝ) 1, f.1 x = (f.1 x - g₀ x) + g₀ x := fun _ _ ↦ by ring
  have hu_mem := mem_hkAlphaSubmodule_iff.mp hf_mem
  have hf0L : ∀ (j : Fin 2), (⟨j.1, by omega⟩ : Fin 3).1 < k →
      iteratedDeriv (⟨j.1, by omega⟩ : Fin 3).1 f.1 0 = 0 := fun j _ ↦ by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [traceZeroL_smoothToHkₗ] using (hu_mem.1 0 (by omega)).1
    · simpa [traceZeroL_smoothToHkₗ] using (hu_mem.2.1 0 (by omega)).1
  have hf0R : ∀ (j : Fin 2), (⟨j.1, by omega⟩ : Fin 3).1 < k →
      iteratedDeriv (⟨j.1, by omega⟩ : Fin 3).1 f.1 1 = 0 := fun j _ ↦ by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [traceOneL_smoothToHkₗ] using (hu_mem.1 0 (by omega)).2
    · simpa [traceOneL_smoothToHkₗ] using (hu_mem.2.1 0 (by omega)).2
  have hf2_eq : iteratedDeriv 2 f.1 1 = α * iteratedDeriv 2 f.1 0 := by
    simpa [traceZeroL_smoothToHkₗ, traceOneL_smoothToHkₗ] using hu_mem.2.2 0 (by omega)
  let p01 : smoothSubmodule := ∑ j : Fin 2,
    (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)
  let c2 : ℝ := iteratedDeriv 2 g₀ 1 - α * iteratedDeriv 2 g₀ 0
  let b : smoothSubmodule := p01 + c2 • hermitePhiR 2 h
  refine ⟨b, ?_, ?_⟩
  · have hb_fn : (g_sm - b).1 = g₀ - ((∑ j : Fin 2,
        (iteratedDeriv j.1 g₀ 0 • (hermitePhiL j.1 h).1 +
          iteratedDeriv j.1 g₀ 1 • (hermitePhiR j.1 h).1)) + c2 • (hermitePhiR 2 h).1) := by
      ext x; simp [b, p01, g_sm, Fin.sum_univ_two]
    have hder : ∀ (m : ℕ) (x : ℝ), iteratedDeriv m (g_sm - b).1 x = iteratedDeriv m g₀ x -
        ((∑ j : Fin 2, (iteratedDeriv j.1 g₀ 0 * iteratedDeriv m (hermitePhiL j.1 h).1 x +
          iteratedDeriv j.1 g₀ 1 * iteratedDeriv m (hermitePhiR j.1 h).1 x)) +
          c2 * iteratedDeriv m (hermitePhiR 2 h).1 x) := fun m x ↦ by
      have hm_le : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
      let fn1 : ℝ → ℝ := fun y ↦ ∑ j : Fin 2,
          (iteratedDeriv j.1 g₀ 0 * (hermitePhiL j.1 h).1 y +
            iteratedDeriv j.1 g₀ 1 * (hermitePhiR j.1 h).1 y)
      let fn2 : ℝ → ℝ := fun y ↦ c2 * (hermitePhiR 2 h).1 y
      have h1 : ContDiff ℝ (⊤ : ℕ∞) fn1 :=
        ContDiff.sum fun _ _ ↦ (contDiff_const.mul (contDiff_smoothSubmodule _)).add
          (contDiff_const.mul (contDiff_smoothSubmodule _))
      have h2 : ContDiff ℝ (⊤ : ℕ∞) fn2 := contDiff_const.mul (contDiff_smoothSubmodule _)
      have h12 : ContDiff ℝ (⊤ : ℕ∞) (fn1 + fn2) := h1.add h2
      have hb_fn' : (g_sm - b).1 = g₀ - (fn1 + fn2) := by
        rw [hb_fn]; ext y; simp [fn1, fn2, smul_eq_mul]
      rw [hb_fn', iteratedDeriv_sub (hg₀.of_le hm_le).contDiffAt (h12.of_le hm_le).contDiffAt,
        iteratedDeriv_add (h1.of_le hm_le).contDiffAt (h2.of_le hm_le).contDiffAt]
      dsimp only [fn1, fn2]
      rw [iteratedDeriv_sum_contDiff Finset.univ (fun _ _ ↦
          (contDiff_const.mul (contDiff_smoothSubmodule _)).add
            (contDiff_const.mul (contDiff_smoothSubmodule _))) m x]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        let fl : ℝ → ℝ := fun y ↦ iteratedDeriv j.1 g₀ 0 * (hermitePhiL j.1 h).1 y
        let fr : ℝ → ℝ := fun y ↦ iteratedDeriv j.1 g₀ 1 * (hermitePhiR j.1 h).1 y
        have ha1 : ContDiff ℝ (⊤ : ℕ∞) fl := contDiff_const.mul (contDiff_smoothSubmodule _)
        have ha2 : ContDiff ℝ (⊤ : ℕ∞) fr := contDiff_const.mul (contDiff_smoothSubmodule _)
        change iteratedDeriv m (fl + fr) x = _
        rw [iteratedDeriv_add (ha1.of_le hm_le).contDiffAt (ha2.of_le hm_le).contDiffAt,
          show fl = iteratedDeriv j.1 g₀ 0 • (hermitePhiL j.1 h).1 from funext fun _ ↦ rfl,
          show fr = iteratedDeriv j.1 g₀ 1 • (hermitePhiR j.1 h).1 from funext fun _ ↦ rfl,
          iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, smul_eq_mul, smul_eq_mul]
      · rw [show (fun y ↦ c2 * (hermitePhiR 2 h).1 y) = c2 • (hermitePhiR 2 h).1 from rfl,
          iteratedDeriv_const_smul_field, smul_eq_mul]
    rw [mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl,
      traceZeroL_smoothToHkₗ, traceOneL_smoothToHkₗ, traceZeroL_smoothToHkₗ,
      traceOneL_smoothToHkₗ, traceOneL_smoothToHkₗ, traceZeroL_smoothToHkₗ]
    have htrL : ∀ j m : ℕ, iteratedDeriv m (hermitePhiL j h).1 0 = if m = j then 1 else 0 :=
      fun _ _ ↦ (hermitePhiL_traces hh0 hh1).1
    have htrL1 : ∀ j m : ℕ, iteratedDeriv m (hermitePhiL j h).1 1 = 0 :=
      fun _ _ ↦ (hermitePhiL_traces hh0 hh1).2
    have htrR0 : ∀ j m : ℕ, iteratedDeriv m (hermitePhiR j h).1 0 = 0 :=
      fun _ _ ↦ (hermitePhiR_traces hh0 hh1).1
    have htrR1 : ∀ j m : ℕ, iteratedDeriv m (hermitePhiR j h).1 1 = if m = j then 1 else 0 :=
      fun _ _ ↦ (hermitePhiR_traces hh0 hh1).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hder 0 0]; simp [Fin.sum_univ_two, htrL, htrR0]
    · rw [hder 0 1]; simp [Fin.sum_univ_two, htrL1, htrR1]
    · rw [hder 1 0]; simp [Fin.sum_univ_two, htrL, htrR0]
    · rw [hder 1 1]; simp [Fin.sum_univ_two, htrL1, htrR1]
    · rw [hder 2 1, hder 2 0]; simp [Fin.sum_univ_two, htrL, htrL1, htrR0, htrR1, c2]
  · have hL01 : ∀ j : Fin 2, h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 0| ≤
        2 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * H_L := fun j ↦ by
      have ht_tr := abs_trace_from_decomp (j := ⟨j.1, by omega⟩) hk1 hk4
        (contDiff_smoothSubmodule f) hg₀ (hf0L j) hdec hh0 hh1
      have hd1 := mul_le_mul_of_nonneg_left (hr₀_avg_le hIooL_sub hvolL) hdp0
      have hd2 := mul_le_mul_of_nonneg_left (hg5_avg_le hIooL_sub hvolL) hdp0
      rw [← hHL_def] at ht_tr; linarith
    have hR01 : ∀ j : Fin 2, h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 1| ≤
        2 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * H_R := fun j ↦ by
      have ht_tr := abs_trace_from_decomp_one (j := ⟨j.1, by omega⟩) hk1 hk4
        (contDiff_smoothSubmodule f) hg₀ (hf0R j) hdec hh0 hh1
      have hd1 := mul_le_mul_of_nonneg_left (hr₀_avg_le hIooR_sub hvolR) hdp0
      have hd2 := mul_le_mul_of_nonneg_left (hg5_avg_le hIooR_sub hvolR) hdp0
      rw [← hHR_def] at ht_tr; linarith
    have hcp2 : h ^ ((2 : ℝ) + 1 / 2) * |c2| ≤
        2 * (1 + |α|) * dualPolyBound * S +
          (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
      have ht2 := abs_coupled_trace_two_from_decomp hk3 hk4 (contDiff_smoothSubmodule f)
        hg₀ hf2_eq hdec hh0 hh1
      have ha0 : 0 ≤ |α| := abs_nonneg α
      have hd1L := mul_le_mul_of_nonneg_left (hr₀_avg_le hIooL_sub hvolL) (mul_nonneg ha0 hdp0)
      have hd1R := mul_le_mul_of_nonneg_left (hr₀_avg_le hIooR_sub hvolR) hdp0
      have hd2R := mul_le_mul_of_nonneg_left (hg5_avg_le hIooR_sub hvolR) hdp0
      have hd2L := mul_le_mul_of_nonneg_left (hg5_avg_le hIooL_sub hvolL) (mul_nonneg ha0 hdp0)
      have h3_le : dualPolyBound * h ^ (k : ℝ) * (H_R + |α| * H_L) ≤
          (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
        have hlin : H_R + |α| * H_L ≤ (1 + |α|) * (H_L + H_R) := by
          have h2 : 0 ≤ |α| * H_R := mul_nonneg ha0 hHR0; linarith
        calc dualPolyBound * h ^ (k : ℝ) * (H_R + |α| * H_L)
            ≤ dualPolyBound * h ^ (k : ℝ) * ((1 + |α|) * (H_L + H_R)) :=
              mul_le_mul_of_nonneg_left hlin (mul_nonneg hdp0 hhk0)
          _ = (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by ring
      have h_ring1 : dualPolyBound * h ^ (5 : ℝ) *
          ((h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g₀ s|) +
            |α| * (h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g₀ s|)) =
          dualPolyBound * (h ^ (5 : ℝ) *
            (h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g₀ s|)) +
          (|α| * dualPolyBound) * (h ^ (5 : ℝ) *
            (h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g₀ s|)) := by ring
      have hlhs : dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (1 - h) 1, |f.1 x - g₀ x|) +
          |α| * dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (0 : ℝ) h, |f.1 x - g₀ x|) +
          dualPolyBound * h ^ (5 : ℝ) * ((h ^ (-(1 / 2 : ℝ)) *
            ∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g₀ s|) +
            |α| * (h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g₀ s|)) ≤
          2 * (1 + |α|) * dualPolyBound * S := by rw [h_ring1]; linarith
      rw [← hHL_def, ← hHR_def] at ht2; dsimp only [c2]; linarith
    have hb01_term : ∀ j : Fin 2,
        ‖valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h +
          iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))‖ +
        t * ‖smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h +
          iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)‖ ≤
        hermiteScaleConst * (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) :=
      fun j ↦ by
      have hj3 : j.1 < 3 := by omega
      have hL := hterm_scale (iteratedDeriv j.1 g₀ 0) (hermitePhiL j.1 h) ⟨j.1, hj3⟩
        (norm_hermitePhiL_le hj3 hh0 hh1).1 (norm_hermitePhiL_le hj3 hh0 hh1).2
      have hR := hterm_scale (iteratedDeriv j.1 g₀ 1) (hermitePhiR j.1 h) ⟨j.1, hj3⟩
        (norm_hermitePhiR_le hj3 hh0 hh1).1 (norm_hermitePhiR_le hj3 hh0 hh1).2
      rw [map_add, map_add]
      have hn1 := norm_add_le
        (valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h)))
        (valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)))
      have hn2 := norm_add_le (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h))
        (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))
      have hsum_b : hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 0|) +
          hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g₀ 1|) ≤
          hermiteScaleConst *
            (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [hL01 j, hR01 j]) hsc0
      have ht_mul := mul_le_mul_of_nonneg_left hn2 ht.1.le; linarith
    have hp01_sum : ‖valueHkL 5 (smoothToHkₗ 5 p01)‖ + t * ‖smoothToHkₗ 5 p01‖ ≤
        2 * (hermiteScaleConst *
          (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R))) := by
      dsimp only [p01]; rw [map_sum, map_sum]
      have hs1 := norm_sum_le (s := Finset.univ) fun j : Fin 2 ↦ valueHkL 5 (smoothToHkₗ 5
        (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))
      have hs2 := norm_sum_le (s := Finset.univ) fun j : Fin 2 ↦ smoothToHkₗ 5
        (iteratedDeriv j.1 g₀ 0 • hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)
      have hs_le : (∑ j : Fin 2, ‖valueHkL 5 (smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 •
          hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h))‖) +
          t * ∑ j : Fin 2, ‖smoothToHkₗ 5 (iteratedDeriv j.1 g₀ 0 •
          hermitePhiL j.1 h + iteratedDeriv j.1 g₀ 1 • hermitePhiR j.1 h)‖ ≤
          2 * (hermiteScaleConst *
            (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact (Finset.sum_le_sum fun j _ ↦ hb01_term j).trans_eq (by simp)
      have ht_mul := mul_le_mul_of_nonneg_left hs2 ht.1.le; linarith
    have hc2_term : ‖valueHkL 5 (smoothToHkₗ 5 (c2 • hermitePhiR 2 h))‖ +
        t * ‖smoothToHkₗ 5 (c2 • hermitePhiR 2 h)‖ ≤
        hermiteScaleConst * (2 * (1 + |α|) * dualPolyBound * S +
          (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by
      have hR2 := hterm_scale c2 (hermitePhiR 2 h) 2
        (norm_hermitePhiR_le (by decide) hh0 hh1).1 (norm_hermitePhiR_le (by decide) hh0 hh1).2
      exact hR2.trans (mul_le_mul_of_nonneg_left hcp2 hsc0)
    have hb_add : ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖ ≤
        (‖valueHkL 5 (smoothToHkₗ 5 p01)‖ + t * ‖smoothToHkₗ 5 p01‖) +
          (‖valueHkL 5 (smoothToHkₗ 5 (c2 • hermitePhiR 2 h))‖ +
            t * ‖smoothToHkₗ 5 (c2 • hermitePhiR 2 h)‖) := by
      dsimp only [b]; rw [map_add, map_add]
      have hn1 := norm_add_le (valueHkL 5 (smoothToHkₗ 5 p01))
        (valueHkL 5 (smoothToHkₗ 5 (c2 • hermitePhiR 2 h)))
      have hn2 := norm_add_le (smoothToHkₗ 5 p01) (smoothToHkₗ 5 (c2 • hermitePhiR 2 h))
      have ht_mul := mul_le_mul_of_nonneg_left hn2 ht.1.le; linarith
    have h1α : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    have hbd_S : 0 ≤ hermiteScaleConst * dualPolyBound * S := by positivity
    have hbd_H : 0 ≤ hermiteScaleConst * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by positivity
    calc ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖
        ≤ 2 * (hermiteScaleConst *
              (4 * dualPolyBound * S + dualPolyBound * h ^ (k : ℝ) * (H_L + H_R))) +
            hermiteScaleConst * (2 * (1 + |α|) * dualPolyBound * S +
              (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by linarith
      _ = 8 * 1 * (hermiteScaleConst * dualPolyBound * S) +
            2 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) +
            2 * 1 * (hermiteScaleConst * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) +
            (1 + |α|) * (hermiteScaleConst * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by ring
      _ ≤ 8 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) +
            2 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) +
            2 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) +
            (1 + |α|) * (hermiteScaleConst * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by
          gcongr
      _ = 10 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) +
            3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
          ring
      _ ≤ 12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S +
            3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
          have h10 : 10 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) ≤
              12 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) := by
            have hpos : 0 ≤ (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) :=
              mul_nonneg (by positivity) hbd_S
            linarith
          have h12 : 12 * (1 + |α|) * (hermiteScaleConst * dualPolyBound * S) =
              12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S := by ring
          linarith

private lemma kFunctional_hkAlpha_le_of_decomp (α : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (f : smoothSubmodule) (hf_mem : smoothToHkₗ k f ∈ hkAlphaSubmodule α k)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (hkAlphaCouple α).kFunctional t ((hkAlphaCouple α).fstToSum (valueHkL k (smoothToHkₗ k f))) ≤
      revConstA α * hkFullCouple.kFunctional t
        (hkFullCouple.fstToSum (valueHkL k (smoothToHkₗ k f))) +
      revConstB α * ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ) *
        ((((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |iteratedDeriv k f.1 s|) +
         (((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) 1, |iteratedDeriv k f.1 s|)) := by
  let h : ℝ := (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)
  have hh0 : 0 < h := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _)
  have hh1 : h ≤ 1 / 3 := by
    have : t ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
    dsimp only [h]; linarith
  have ht_eq : 243 * h ^ 5 = t := by
    have hpow : (t ^ (1 / 5 : ℝ)) ^ 5 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
    dsimp only [h]; rw [mul_pow, hpow]; ring
  let H_L : ℝ := h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k f.1 s|
  let H_R : ℝ := h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (1 - h) 1, |iteratedDeriv k f.1 s|
  have hHL0 : 0 ≤ H_L :=
    mul_nonneg (Real.rpow_nonneg hh0.le _)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
  have hHR0 : 0 ≤ H_R :=
    mul_nonneg (Real.rpow_nonneg hh0.le _)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hA := revConstA_pos α
  let δ₁ : ℝ := ε / (3 * revConstA α)
  have hδ₁_pos : 0 < δ₁ := div_pos hε (by positivity)
  obtain ⟨x₀, x₁, hxsum, hxnorm⟩ := (hkFullCouple.kFunctional_lt_iff
      (u := hkFullCouple.fstToSum (valueHkL k (smoothToHkₗ k f))) ht.1.le).mp
    (lt_add_of_pos_right _ hδ₁_pos)
  have hx_l2 : x₀ + valueHkL 5 x₁ = valueHkL k (smoothToHkₗ k f) := by
    have h0 := congrArg hkFullCouple.sumSpaceEmbed hxsum
    rw [map_add, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      hkFullCouple_embed₀_apply, hkFullCouple_embed₁_apply, hkFullCouple_embed₀_apply] at h0
    exact h0
  obtain ⟨g₀, hg₀, hdist_g⟩ := exists_contDiff_infty_ofContDiffHk_dist_lt 5 x₁
    (div_pos hδ₁_pos (show (0 : ℝ) < 1 + t by linarith [ht.1]))
  let g_sm : smoothSubmodule := mkSmooth g₀ hg₀
  let g₁ : HkSpace 5 := smoothToHkₗ 5 g_sm
  have hg₁_eq : g₁ = ofContDiffHk 5 g₀ (hg₀.of_le (by simp)) :=
    smoothToHkₗ_mkSmooth 5 g₀ hg₀
  have hg₁_dist : ‖g₁ - x₁‖ < δ₁ / (1 + t) := by
    rw [hg₁_eq]; exact hdist_g
  let r₀_l2 : L2Space := valueHkL k (smoothToHkₗ k f) - valueHkL 5 g₁
  have hr₀_eq : r₀_l2 = x₀ + valueHkL 5 (x₁ - g₁) := by
    dsimp only [r₀_l2]; rw [← hx_l2, map_sub]; abel
  have hr₀_norm : ‖r₀_l2‖ ≤ ‖x₀‖ + δ₁ := by
    have h1 : ‖valueHkL 5 (x₁ - g₁)‖ ≤ ‖x₁ - g₁‖ := norm_valueHkL_apply_le 5 _
    have h2 : ‖x₁ - g₁‖ ≤ δ₁ := by
      rw [norm_sub_rev]
      exact hg₁_dist.le.trans (div_le_self hδ₁_pos.le (by linarith [ht.1]))
    calc ‖r₀_l2‖ = ‖x₀ + valueHkL 5 (x₁ - g₁)‖ := by rw [hr₀_eq]
      _ ≤ ‖x₀‖ + ‖valueHkL 5 (x₁ - g₁)‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + δ₁ := by linarith
  have hg₁_norm : t * ‖g₁‖ ≤ t * ‖x₁‖ + δ₁ := by
    have h1 : ‖g₁‖ ≤ ‖x₁‖ + δ₁ / (1 + t) := by
      calc ‖g₁‖ = ‖x₁ + (g₁ - x₁)‖ := by congr 1; abel
        _ ≤ ‖x₁‖ + ‖g₁ - x₁‖ := norm_add_le _ _
        _ ≤ ‖x₁‖ + δ₁ / (1 + t) := by linarith [hg₁_dist.le]
    have h2 : t * (δ₁ / (1 + t)) ≤ δ₁ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith [ht.1])]
      nlinarith [ht.1, hδ₁_pos]
    nlinarith [ht.1]
  let S : ℝ := ‖r₀_l2‖ + t * ‖g₁‖
  have hS0 : 0 ≤ S := add_nonneg (norm_nonneg _) (mul_nonneg ht.1.le (norm_nonneg _))
  have hS_lt : S < hkFullCouple.kFunctional t
      (hkFullCouple.fstToSum (valueHkL k (smoothToHkₗ k f))) + 3 * δ₁ := by
    dsimp only [S]; linarith
  have hr₀_fun_ae : (fun x : ℝ ↦ f.1 x - g₀ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (r₀_l2 : ℝ → ℝ) := by
    have hf_ae := valueHkL_smoothToHkₗ_ae k f
    have hg_ae := valueHkL_smoothToHkₗ_ae 5 g_sm
    have hsub := Lp.coeFn_sub (valueHkL k (smoothToHkₗ k f)) (valueHkL 5 g₁)
    filter_upwards [hf_ae, hg_ae, hsub] with x hfx hgx hsx
    dsimp only [r₀_l2, g₁]
    rw [hsx, Pi.sub_apply, hfx, hgx]; simp [g_sm]
  have hr₀_avg_le : ∀ {s : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → volume s = ENNReal.ofReal h →
      h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |f.1 x - g₀ x| ≤ S := fun {s} hs_sub hvol ↦ by
    have hint_eq : ∫ x in s, |f.1 x - g₀ x| = ∫ x in s, |(r₀_l2 : ℝ → ℝ) x| :=
      integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs_sub hr₀_fun_ae).mono
        fun _ hx ↦ congrArg abs hx)
    rw [hint_eq]
    exact (rpow_neg_half_mul_setIntegral_l2Space_le r₀_l2 hs_sub hh0 hvol).trans
      (by dsimp only [S]; linarith [mul_nonneg ht.1.le (norm_nonneg g₁)])
  have hg5_avg_le : ∀ {s : Set ℝ}, s ⊆ Ioo (0 : ℝ) 1 → volume s = ENNReal.ofReal h →
      h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |iteratedDeriv 5 g₀ x|) ≤ S :=
    fun {s} hs_sub hvol ↦ by
    let g5 : L2Space := iteratedDerivLpL 5 5 le_rfl g₁
    have hg5_ae : (g5 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] iteratedDeriv 5 g₀ := by
      have h0 := iteratedDerivLpL_ofContDiffHk_ae 5 5 le_rfl g₀ (hg₀.of_le (by simp))
      dsimp only [g5]
      rw [hg₁_eq]
      exact h0
    have hint_eq : ∫ x in s, |iteratedDeriv 5 g₀ x| = ∫ x in s, |(g5 : ℝ → ℝ) x| :=
      integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs_sub hg5_ae.symm).mono
        fun _ hx ↦ congrArg abs hx)
    rw [hint_eq]
    have hcs := (rpow_neg_half_mul_setIntegral_l2Space_le g5 hs_sub hh0 hvol).trans
      (norm_iteratedDerivLpL_apply_le 5 5 le_rfl g₁)
    have hh5_eq : h ^ (5 : ℝ) = t / 243 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [ht_eq]
    calc h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |(g5 : ℝ → ℝ) x|)
        ≤ h ^ (5 : ℝ) * ‖g₁‖ := mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hh0.le _)
      _ = (t * ‖g₁‖) / 243 := by rw [hh5_eq]; ring
      _ ≤ t * ‖g₁‖ := div_le_self (mul_nonneg ht.1.le (norm_nonneg g₁)) (by norm_num)
      _ ≤ S := by dsimp only [S]; linarith [norm_nonneg r₀_l2]
  have hterm_scale : ∀ (c : ℝ) (Φ : smoothSubmodule) (j : Fin 3),
      ‖valueHkL 5 (smoothToHkₗ 5 Φ)‖ ≤ hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) →
      ‖smoothToHkₗ 5 Φ‖ ≤ Real.sqrt 6 * hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) / h ^ 5 →
      ‖valueHkL 5 (smoothToHkₗ 5 (c • Φ))‖ + t * ‖smoothToHkₗ 5 (c • Φ)‖ ≤
        hermiteScaleConst * (h ^ ((j.1 : ℝ) + 1 / 2) * |c|) := fun c Φ j h0 h5 ↦ by
    rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |c| * ‖valueHkL 5 (smoothToHkₗ 5 Φ)‖ ≤
        |c| * (hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    have h2 : t * (|c| * ‖smoothToHkₗ 5 Φ‖) ≤
        243 * Real.sqrt 6 * hermiteCutBound * (h ^ ((j.1 : ℝ) + 1 / 2) * |c|) := by
      have hh5_ne : h ^ 5 ≠ 0 := pow_ne_zero _ hh0.ne'
      calc t * (|c| * ‖smoothToHkₗ 5 Φ‖)
          ≤ t * (|c| * (Real.sqrt 6 * hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) / h ^ 5)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) ht.1.le
        _ = (243 * h ^ 5) *
              (|c| * (Real.sqrt 6 * hermiteCutBound * h ^ ((j.1 : ℝ) + 1 / 2) / h ^ 5)) := by
            rw [ht_eq]
        _ = 243 * Real.sqrt 6 * hermiteCutBound * (h ^ ((j.1 : ℝ) + 1 / 2) * |c|) := by
            field_simp [hh5_ne]
    dsimp only [hermiteScaleConst]; linarith
  have hk_step : ∃ (b : smoothSubmodule), smoothToHkₗ 5 (g_sm - b) ∈ hkAlphaSubmodule α 5 ∧
      ‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖ ≤
        12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S +
          3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R) := by
    by_cases hk2 : k ≤ 2
    · exact hermiteStep_le_two α hk1 hk2 hk4 f hf_mem g₀ hg₀ ht hh0 hh1 hS0 hHL0 hHR0
        rfl rfl hr₀_avg_le hg5_avg_le hterm_scale
    · exact hermiteStep_ge_three α (by omega) hk4 f hf_mem g₀ hg₀ ht hh0 hh1 hS0 hHL0 hHR0
        rfl rfl hr₀_avg_le hg5_avg_le hterm_scale
  obtain ⟨b, hb_mem, hb_bound⟩ := hk_step
  let y₁ : HkAlphaSpace α 5 := ⟨smoothToHkₗ 5 (g_sm - b), hb_mem⟩
  let y₀ : L2Space := r₀_l2 + valueHkL 5 (smoothToHkₗ 5 b)
  have hy_sum : (hkAlphaCouple α).fstToSum y₀ + (hkAlphaCouple α).sndToSum y₁ =
      (hkAlphaCouple α).fstToSum (valueHkL k (smoothToHkₗ k f)) := by
    apply (hkAlphaCouple α).sumSpace_ext
    rw [map_add, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      hkAlphaCouple_embed₀_apply, hkAlphaCouple_embed₁_apply, hkAlphaCouple_embed₀_apply]
    change (r₀_l2 + valueHkL 5 (smoothToHkₗ 5 b)) + valueHkL 5 (smoothToHkₗ 5 (g_sm - b)) =
      valueHkL k (smoothToHkₗ k f)
    rw [map_sub, map_sub]
    dsimp only [r₀_l2, g₁]
    abel
  have hkf := (hkAlphaCouple α).kFunctional_le ht.1.le hy_sum
  have hy₀_norm : ‖y₀‖ ≤ ‖r₀_l2‖ + ‖valueHkL 5 (smoothToHkₗ 5 b)‖ := norm_add_le _ _
  have hy₁_norm : ‖y₁‖ ≤ ‖g₁‖ + ‖smoothToHkₗ 5 b‖ := by
    change ‖smoothToHkₗ 5 (g_sm - b)‖ ≤ ‖g₁‖ + ‖smoothToHkₗ 5 b‖
    rw [map_sub]
    exact norm_sub_le g₁ (smoothToHkₗ 5 b)
  have hS_step : ‖y₀‖ + t * ‖y₁‖ ≤
      S + (‖valueHkL 5 (smoothToHkₗ 5 b)‖ + t * ‖smoothToHkₗ 5 b‖) := by
    have ht_mul := mul_le_mul_of_nonneg_left hy₁_norm ht.1.le
    dsimp only [S]; linarith
  have hA_eq : 1 + 12 * hermiteScaleConst * (1 + |α|) * dualPolyBound = revConstA α := rfl
  have hB_eq : 3 * hermiteScaleConst * (1 + |α|) * dualPolyBound = revConstB α := rfl
  have hε_eq : revConstA α * (3 * δ₁) = ε := by dsimp only [δ₁]; field_simp [hA.ne']
  have hfin_lt : ‖y₀‖ + t * ‖y₁‖ < revConstA α * hkFullCouple.kFunctional t
      (hkFullCouple.fstToSum (valueHkL k (smoothToHkₗ k f))) +
      revConstB α * h ^ (k : ℝ) * (H_L + H_R) + ε := by
    calc ‖y₀‖ + t * ‖y₁‖
        ≤ S + (12 * hermiteScaleConst * (1 + |α|) * dualPolyBound * S +
            3 * hermiteScaleConst * (1 + |α|) * dualPolyBound * h ^ (k : ℝ) * (H_L + H_R)) := by
          linarith
      _ = revConstA α * S + revConstB α * h ^ (k : ℝ) * (H_L + H_R) := by
          rw [← hA_eq, ← hB_eq]; ring
      _ < revConstA α * (hkFullCouple.kFunctional t
            (hkFullCouple.fstToSum (valueHkL k (smoothToHkₗ k f))) + 3 * δ₁) +
            revConstB α * h ^ (k : ℝ) * (H_L + H_R) := by
          linarith [mul_lt_mul_of_pos_left hS_lt hA]
      _ = revConstA α * hkFullCouple.kFunctional t
            (hkFullCouple.fstToSum (valueHkL k (smoothToHkₗ k f))) +
            revConstB α * h ^ (k : ℝ) * (H_L + H_R) + ε := by
          rw [mul_add, hε_eq]; ring
  exact (hkf.trans_lt hfin_lt).le

private noncomputable def revConstFull (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : ℝ :=
  revConstA α * ‖(hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap‖ +
    4 * Real.sqrt 5 * revConstB α +
    (TauCeti.CompatibleCouple.kMethodConst ((k : ℝ) / 5) 2).toReal

private lemma revConstFull_pos (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    0 < revConstFull α k hk1 hk4 := by
  have hA := (revConstA_pos α).le
  have hB := revConstB_nonneg α
  have hc := ENNReal.toReal_pos
    (TauCeti.CompatibleCouple.kMethodConst_ne_zero _ two_ne_zero)
    (TauCeti.CompatibleCouple.kMethodConst_lt_top (ratio_mem_Ioo hk1 hk4) 2).ne
  have h1 : 0 ≤ revConstA α * ‖(hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap‖ :=
    mul_nonneg hA (norm_nonneg _)
  have h2 : 0 ≤ 4 * Real.sqrt 5 * revConstB α := by positivity
  dsimp only [revConstFull]; linarith

private lemma kMethodENorm_smooth_le (α : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (f : smoothSubmodule) (hf_mem : smoothToHkₗ k f ∈ hkAlphaSubmodule α k) :
    (hkAlphaCouple α).kMethodENorm ((k : ℝ) / 5) 2
        ((hkAlphaCouple α).fstToSum (valueHkL k (smoothToHkₗ k f))) ≤
      ENNReal.ofReal (revConstFull α k hk1 hk4 * ‖smoothToHkₗ k f‖) := by
  let θ : ℝ := (k : ℝ) / 5
  have hθ := ratio_mem_Ioo hk1 hk4
  let u : HkSpace k := smoothToHkₗ k f
  let g_full : ℝ → ℝ := fun t ↦ revConstA α *
    (t ^ (-θ) * hkFullCouple.kFunctional t (hkFullCouple.fstToSum (valueHkL k u)))
  let lhs_L : ℝ → ℝ := fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then
    ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
      ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |iteratedDeriv k f.1 s| else 0
  let lhs_R : ℝ → ℝ := fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then
    ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
      ∫ s in Ioo (1 - (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) 1, |iteratedDeriv k f.1 s| else 0
  let g_L : ℝ → ℝ := fun t ↦ revConstB α * lhs_L t
  let g_R : ℝ → ℝ := fun t ↦ revConstB α * lhs_R t
  let g_tail : ℝ → ℝ := fun t ↦ ‖u‖ * (t ^ (-θ) * min 1 t)
  have hpt_le : ∀ t > 0, t ^ (-θ) *
      (hkAlphaCouple α).kFunctional t ((hkAlphaCouple α).fstToSum (valueHkL k u)) ≤
      (g_full + g_L + g_R + g_tail) t := fun t ht0 ↦ by
    change _ ≤ g_full t + g_L t + g_R t + g_tail t
    have hg_full_nn : 0 ≤ g_full t := mul_nonneg (revConstA_pos α).le
      (mul_nonneg (Real.rpow_nonneg ht0.le _) (hkFullCouple.kFunctional_nonneg ht0.le))
    have hg_tail_nn : 0 ≤ g_tail t :=
      mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg ht0.le _) (le_min zero_le_one ht0.le))
    by_cases ht1 : t < 1
    · have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
      have hkf := kFunctional_hkAlpha_le_of_decomp α hk1 hk4 f hf_mem ht_mem
      have hsc_le : t ^ (-θ) * ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ) ≤ 1 := by
        have ht15_nn : 0 ≤ t ^ (1 / 5 : ℝ) := Real.rpow_nonneg ht0.le _
        have hr1 : ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ) =
            (1 / 3 : ℝ) ^ (k : ℝ) * t ^ θ := by
          rw [Real.mul_rpow (by norm_num) ht15_nn, ← Real.rpow_mul ht0.le]
          congr 2; dsimp only [θ]; ring
        have hr2 : (1 / 3 : ℝ) ^ (k : ℝ) ≤ 1 :=
          Real.rpow_le_one (by norm_num) (by norm_num) (Nat.cast_nonneg k)
        have ht_cancel : t ^ (-θ) * t ^ θ = 1 := by
          rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
        calc t ^ (-θ) * ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ)
            = (1 / 3 : ℝ) ^ (k : ℝ) * (t ^ (-θ) * t ^ θ) := by rw [hr1]; ring
          _ = (1 / 3 : ℝ) ^ (k : ℝ) := by rw [ht_cancel, mul_one]
          _ ≤ 1 := hr2
      have hHL0 : 0 ≤ ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |iteratedDeriv k f.1 s| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
      have hHR0 : 0 ≤ ∫ s in Ioo (1 - (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) 1,
          |iteratedDeriv k f.1 s| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
      have hsum_LR_nn : 0 ≤ lhs_L t + lhs_R t := by
        dsimp only [lhs_L, lhs_R]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim]
        exact add_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hHL0)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) hHR0)
      have hB_term : t ^ (-θ) * (revConstB α * ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ) *
          (lhs_L t + lhs_R t)) ≤ g_L t + g_R t := by
        have hstep : t ^ (-θ) * (revConstB α * ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ) *
            (lhs_L t + lhs_R t)) =
            (revConstB α * (lhs_L t + lhs_R t)) *
              (t ^ (-θ) * ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (k : ℝ)) := by ring
        rw [hstep]
        have hle1 := mul_le_mul_of_nonneg_left hsc_le
          (mul_nonneg (revConstB_nonneg α) hsum_LR_nn)
        dsimp only [g_L, g_R]; linarith
      have hmul := mul_le_mul_of_nonneg_left hkf (Real.rpow_nonneg ht0.le (-θ))
      dsimp only [lhs_L, lhs_R] at hB_term
      rw [ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim] at hB_term
      have hgL_eq : g_L t = revConstB α * (((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |iteratedDeriv k f.1 s|) := by
        dsimp only [g_L, lhs_L]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim]
      have hgR_eq : g_R t = revConstB α * (((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) 1, |iteratedDeriv k f.1 s|) := by
        dsimp only [g_R, lhs_R]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim]
      linarith [hgL_eq, hgR_eq, hg_tail_nn]
    · have ht1_le : 1 ≤ t := not_lt.mp ht1
      have ht_nmem : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ (not_lt.mpr ht1_le) h.2
      have hkf : (hkAlphaCouple α).kFunctional t ((hkAlphaCouple α).fstToSum (valueHkL k u)) ≤
          ‖u‖ :=
        ((hkAlphaCouple α).kFunctional_fstToSum_le ht0.le _).trans (norm_valueHkL_apply_le k u)
      have htail_le : t ^ (-θ) *
          (hkAlphaCouple α).kFunctional t ((hkAlphaCouple α).fstToSum (valueHkL k u)) ≤
          g_tail t := by
        dsimp only [g_tail]; rw [min_eq_left ht1_le, mul_one, mul_comm ‖u‖]
        exact mul_le_mul_of_nonneg_left hkf (Real.rpow_nonneg ht0.le (-θ))
      have hgL0 : g_L t = 0 := by
        dsimp only [g_L, lhs_L]; rw [ite_eq_right_iff.mpr fun h ↦ (ht_nmem h).elim, mul_zero]
      have hgR0 : g_R t = 0 := by
        dsimp only [g_R, lhs_R]; rw [ite_eq_right_iff.mpr fun h ↦ (ht_nmem h).elim, mul_zero]
      linarith [hg_full_nn, hgL0, hgR0, htail_le]
  have hf_k_cont : Continuous fun s : ℝ ↦ |iteratedDeriv k f.1 s| :=
    ((contDiff_smoothSubmodule f).continuous_iteratedDeriv k
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).abs
  have hf_k_int : IntegrableOn (fun s : ℝ ↦ |iteratedDeriv k f.1 s|) (Ioo (0 : ℝ) 1) volume :=
    hf_k_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm_full : AEStronglyMeasurable g_full TauCeti.multHaar :=
    ((hkFullCouple.aestronglyMeasurable_rpow_neg_mul_kFunctional θ
      (hkFullCouple.fstToSum (valueHkL k u))).const_smul (revConstA α))
  have hm_lhsL : Measurable lhs_L := by
    let G : ℝ → ℝ := fun v ↦ ∫ s in Ioo (0 : ℝ) (min v 1), |iteratedDeriv k f.1 s|
    have hG_mono : Monotone G := fun v₁ v₂ hv ↦ setIntegral_mono_set
      (hf_k_int.mono_set (Ioo_subset_Ioo_right (min_le_right _ _)))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hs ↦ Ioo_subset_Ioo_right (min_le_min_right 1 hv) hs)
    have heq : lhs_L = fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) * G ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ))
      else 0 := funext fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have hle1 : (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ) ≤ 1 := by
          have : t ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num); linarith
        dsimp only [lhs_L, G]
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim, min_eq_left hle1]
      · dsimp only [lhs_L]; rw [ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim,
          ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim]
    rw [heq]; exact Measurable.ite measurableSet_Ioo
      ((by fun_prop : Measurable fun t : ℝ ↦ ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ))).mul
        (hG_mono.measurable.comp (by fun_prop))) measurable_const
  have hm_lhsR : Measurable lhs_R := by
    let G : ℝ → ℝ := fun v ↦ ∫ s in Ioo (max (1 - v) 0) 1, |iteratedDeriv k f.1 s|
    have hG_mono : Monotone G := fun v₁ v₂ hv ↦ setIntegral_mono_set
      (hf_k_int.mono_set (Ioo_subset_Ioo_left (le_max_right _ _)))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hs ↦
        Ioo_subset_Ioo_left (max_le_max_right 0 (by linarith)) hs)
    have heq : lhs_R = fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) * G ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ))
      else 0 := funext fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have hle1 : (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ) ≤ 1 := by
          have : t ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num); linarith
        dsimp only [lhs_R, G]
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim, max_eq_left (by linarith)]
      · dsimp only [lhs_R]; rw [ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim,
          ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim]
    rw [heq]; exact Measurable.ite measurableSet_Ioo
      ((by fun_prop : Measurable fun t : ℝ ↦ ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ))).mul
        (hG_mono.measurable.comp (by fun_prop))) measurable_const
  have hm_gL : AEStronglyMeasurable g_L TauCeti.multHaar :=
    (hm_lhsL.const_mul (revConstB α)).aestronglyMeasurable
  have hm_gR : AEStronglyMeasurable g_R TauCeti.multHaar :=
    (hm_lhsR.const_mul (revConstB α)).aestronglyMeasurable
  have hm_tail : AEStronglyMeasurable g_tail TauCeti.multHaar :=
    (((measurable_id.pow_const (-θ)).mul (measurable_const.min measurable_id)).const_mul
      ‖u‖).aestronglyMeasurable
  let uk : L2Space := iteratedDerivLpL k k le_rfl u
  have hae : (uk : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] iteratedDeriv k f.1 := by
    have h0 := iteratedDerivLpL_ofContDiffHk_ae k k le_rfl f.1
      ((contDiff_smoothSubmodule f).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
    change (iteratedDerivLpL k k le_rfl (smoothToHkₗ k f) : ℝ → ℝ) =ᵐ[
      volume.restrict (unitIntervalOpen : Set ℝ)] iteratedDeriv k f.1
    simpa only [smoothToHkₗ_apply] using h0
  have hf_k_memLp : MemLp (iteratedDeriv k f.1) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp uk).ae_eq hae
  have hφ_norm : eLpNorm (iteratedDeriv k f.1) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal ‖u‖ := by
    have heq : eLpNorm (iteratedDeriv k f.1) 2 (volume.restrict (Ioo (0 : ℝ) 1)) =
        eLpNorm uk 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
      eLpNorm_congr_ae hae.symm
    have hnorm_uk : eLpNorm uk 2 (volume.restrict (unitIntervalOpen : Set ℝ)) =
        ENNReal.ofReal ‖uk‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp uk).eLpNorm_ne_top]
    rw [heq, hnorm_uk]
    exact ENNReal.ofReal_le_ofReal (norm_iteratedDerivLpL_apply_le k k le_rfl u)
  have hbd_full : eLpNorm g_full 2 TauCeti.multHaar ≤
      ENNReal.ofReal (revConstA α * ‖(hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap‖ *
        ‖u‖) := by
    change eLpNorm (revConstA α • fun t ↦ t ^ (-θ) *
      hkFullCouple.kFunctional t (hkFullCouple.fstToSum (valueHkL k u))) 2 TauCeti.multHaar ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (revConstA_pos α).le,
      ← TauCeti.CompatibleCouple.kMethodENorm_def]
    have hsum_eq : TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
        ((hkFullKMethodEquiv k hk1 hk4).symm u) = hkFullCouple.fstToSum (valueHkL k u) := by
      apply hkFullCouple.sumSpace_ext
      rw [sumSpaceEmbed_hkFullKMethodEquiv_symm k hk1 hk4 u,
        TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, hkFullCouple_embed₀_apply]
    rw [← hsum_eq, ← TauCeti.CompatibleCouple.KMethodSpace.ofReal_norm,
      ← ENNReal.ofReal_mul (revConstA_pos α).le]
    exact ENNReal.ofReal_le_ofReal <| by
      have hn : ‖(hkFullKMethodEquiv k hk1 hk4).symm u‖ ≤
          ‖(hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap‖ * ‖u‖ :=
        ((hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap).le_opNorm u
      nlinarith [(revConstA_pos α).le]
  have hbd_L : eLpNorm g_L 2 TauCeti.multHaar ≤
      ENNReal.ofReal (revConstB α * (2 * Real.sqrt 5) * ‖u‖) := by
    change eLpNorm (revConstB α • lhs_L) 2 TauCeti.multHaar ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (revConstB_nonneg α)]
    calc ENNReal.ofReal (revConstB α) * eLpNorm lhs_L 2 TauCeti.multHaar
        ≤ ENNReal.ofReal (revConstB α) *
            (ENNReal.ofReal (2 * Real.sqrt 5) *
              eLpNorm (iteratedDeriv k f.1) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
          mul_le_mul_right (eLpNorm_hardy_Ioo_le hf_k_memLp) _
      _ ≤ ENNReal.ofReal (revConstB α) * (ENNReal.ofReal (2 * Real.sqrt 5) * ENNReal.ofReal ‖u‖) :=
          mul_le_mul_right (mul_le_mul_right hφ_norm _) _
      _ = ENNReal.ofReal (revConstB α * (2 * Real.sqrt 5) * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (revConstB_nonneg α)]
          congr 1; ring
  have hbd_R : eLpNorm g_R 2 TauCeti.multHaar ≤
      ENNReal.ofReal (revConstB α * (2 * Real.sqrt 5) * ‖u‖) := by
    change eLpNorm (revConstB α • lhs_R) 2 TauCeti.multHaar ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (revConstB_nonneg α)]
    calc ENNReal.ofReal (revConstB α) * eLpNorm lhs_R 2 TauCeti.multHaar
        ≤ ENNReal.ofReal (revConstB α) *
            (ENNReal.ofReal (2 * Real.sqrt 5) *
              eLpNorm (iteratedDeriv k f.1) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
          mul_le_mul_right (eLpNorm_hardy_Ioo_reflect_le hf_k_memLp) _
      _ ≤ ENNReal.ofReal (revConstB α) * (ENNReal.ofReal (2 * Real.sqrt 5) * ENNReal.ofReal ‖u‖) :=
          mul_le_mul_right (mul_le_mul_right hφ_norm _) _
      _ = ENNReal.ofReal (revConstB α * (2 * Real.sqrt 5) * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (revConstB_nonneg α)]
          congr 1; ring
  have hbd_tail : eLpNorm g_tail 2 TauCeti.multHaar =
      ENNReal.ofReal (‖u‖ * (TauCeti.CompatibleCouple.kMethodConst θ 2).toReal) := by
    change eLpNorm (‖u‖ • fun t : ℝ ↦ t ^ (-θ) * min 1 t) 2 TauCeti.multHaar = _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (norm_nonneg _),
      ← TauCeti.CompatibleCouple.kMethodConst_def, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_toReal (TauCeti.CompatibleCouple.kMethodConst_lt_top hθ 2).ne]
  have h1_le2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  calc (hkAlphaCouple α).kMethodENorm θ 2 ((hkAlphaCouple α).fstToSum (valueHkL k u))
      ≤ eLpNorm (g_full + g_L + g_R + g_tail) 2 TauCeti.multHaar :=
        (hkAlphaCouple α).kMethodENorm_le_eLpNorm_of_le hpt_le
    _ ≤ eLpNorm (g_full + g_L + g_R) 2 TauCeti.multHaar + eLpNorm g_tail 2 TauCeti.multHaar :=
        eLpNorm_add_le h1_le2
    _ ≤ (eLpNorm (g_full + g_L) 2 TauCeti.multHaar + eLpNorm g_R 2 TauCeti.multHaar) +
          eLpNorm g_tail 2 TauCeti.multHaar :=
        add_le_add (eLpNorm_add_le h1_le2) le_rfl
    _ ≤ ((eLpNorm g_full 2 TauCeti.multHaar + eLpNorm g_L 2 TauCeti.multHaar) +
          eLpNorm g_R 2 TauCeti.multHaar) + eLpNorm g_tail 2 TauCeti.multHaar :=
        add_le_add (add_le_add (eLpNorm_add_le h1_le2) le_rfl) le_rfl
    _ ≤ ((ENNReal.ofReal (revConstA α *
            ‖(hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap‖ * ‖u‖) +
          ENNReal.ofReal (revConstB α * (2 * Real.sqrt 5) * ‖u‖)) +
          ENNReal.ofReal (revConstB α * (2 * Real.sqrt 5) * ‖u‖)) +
          ENNReal.ofReal (‖u‖ * (TauCeti.CompatibleCouple.kMethodConst θ 2).toReal) := by
        gcongr; exact hbd_tail.le
    _ = ENNReal.ofReal (revConstFull α k hk1 hk4 * ‖u‖) := by
        have h0_1 : 0 ≤ revConstA α * ‖(hkFullKMethodEquiv k hk1 hk4).symm.toContinuousLinearMap‖ *
            ‖u‖ := mul_nonneg (mul_nonneg (revConstA_pos α).le (norm_nonneg _)) (norm_nonneg _)
        have h0_2 : 0 ≤ revConstB α * (2 * Real.sqrt 5) * ‖u‖ :=
          mul_nonneg (mul_nonneg (revConstB_nonneg α) (by positivity)) (norm_nonneg _)
        have h0_3 : 0 ≤ ‖u‖ * (TauCeti.CompatibleCouple.kMethodConst θ 2).toReal :=
          mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_add h0_1 h0_2, ← ENNReal.ofReal_add (add_nonneg h0_1 h0_2) h0_2,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h0_1 h0_2) h0_2) h0_3]
        congr 1; dsimp only [revConstFull, θ]; ring

private lemma mem_kMethod_and_norm_le_of_hkAlpha (α : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (u : HkAlphaSpace α k) :
    ∃ hw : (hkAlphaCouple α).fstToSum (valueHkL k (u : HkSpace k)) ∈
        (hkAlphaCouple α).kMethod ((k : ℝ) / 5) 2,
      ‖TauCeti.CompatibleCouple.KMethodSpace.mk _ hw‖ ≤ revConstFull α k hk1 hk4 * ‖u‖ := by
  let θ : ℝ := (k : ℝ) / 5
  have hθ := ratio_mem_Ioo hk1 hk4
  have : CompleteSpace (HkAlphaSpace α 5) := (isClosed_hkAlphaSubmodule α 5).completeSpace_coe
  have hseq : ∀ n : ℕ, ∃ f : smoothSubmodule, smoothToHkₗ k f ∈ hkAlphaSubmodule α k ∧
      ‖smoothToHkₗ k f - (u : HkSpace k)‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨f₀, hf₀, hm, hlt⟩ :=
      exists_contDiff_infty_mem_hkAlpha_dist_lt α k (by omega) u
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨mkSmooth f₀ hf₀, by simpa only [smoothToHkₗ_mkSmooth] using hm,
      by simpa only [smoothToHkₗ_mkSmooth] using hlt⟩
  choose f hf_mem hf_dist using hseq
  let u_seq : ℕ → HkAlphaSpace α k := fun n ↦ ⟨smoothToHkₗ k (f n), hf_mem n⟩
  have hw_mem : ∀ n : ℕ, (hkAlphaCouple α).fstToSum (valueHkL k (u_seq n : HkSpace k)) ∈
      (hkAlphaCouple α).kMethod θ 2 := fun n ↦ by
    rw [TauCeti.CompatibleCouple.mem_kMethod_iff]
    exact (kMethodENorm_smooth_le α hk1 hk4 (f n) (hf_mem n)).trans_lt ENNReal.ofReal_lt_top
  let w_seq : ℕ → (hkAlphaCouple α).KMethodSpace θ 2 := fun n ↦
    TauCeti.CompatibleCouple.KMethodSpace.mk _ (hw_mem n)
  have hw_norm_diff : ∀ m n : ℕ,
      ‖w_seq m - w_seq n‖ ≤ revConstFull α k hk1 hk4 * ‖u_seq m - u_seq n‖ := fun m n ↦ by
    have hdiff_mem : smoothToHkₗ k (f m - f n) ∈ hkAlphaSubmodule α k := by
      rw [map_sub]; exact Submodule.sub_mem _ (hf_mem m) (hf_mem n)
    have hsub_eq : TauCeti.CompatibleCouple.KMethodSpace.toSumₗ (w_seq m - w_seq n) =
        (hkAlphaCouple α).fstToSum (valueHkL k (smoothToHkₗ k (f m - f n))) := by
      rw [map_sub, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk,
        TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk, map_sub, map_sub, ← map_sub, ← map_sub]
    rw [TauCeti.CompatibleCouple.KMethodSpace.norm_def, hsub_eq]
    have hm_nn : 0 ≤ revConstFull α k hk1 hk4 * ‖smoothToHkₗ k (f m - f n)‖ :=
      mul_nonneg (revConstFull_pos α k hk1 hk4).le (norm_nonneg _)
    refine (ENNReal.toReal_le_of_le_ofReal hm_nn
      (kMethodENorm_smooth_le α hk1 hk4 (f m - f n) hdiff_mem)).trans_eq ?_
    rw [map_sub]; rfl
  have hu_tend : Tendsto u_seq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hf_dist n).le) ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hw_cauchy : CauchySeq w_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hC := revConstFull_pos α k hk1 hk4
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_tend.cauchySeq (ε / revConstFull α k hk1 hk4)
      (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    exact (hw_norm_diff m n).trans_lt <| (mul_lt_mul_of_pos_left hmn hC).trans_eq
      (mul_div_cancel₀ ε hC.ne')
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have h_emb_seq : Tendsto (fun n ↦ (hkAlphaCouple α).sumSpaceEmbed
      (TauCeti.CompatibleCouple.KMethodSpace.toSum (w_seq n))) atTop
      (𝓝 ((hkAlphaCouple α).sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSum w))) :=
    ((hkAlphaCouple α).sumSpaceEmbed.continuous.comp
      TauCeti.CompatibleCouple.KMethodSpace.toSum.continuous).tendsto w |>.comp hw_tend
  have h_emb_u : Tendsto (fun n ↦ (hkAlphaCouple α).sumSpaceEmbed
      (TauCeti.CompatibleCouple.KMethodSpace.toSum (w_seq n))) atTop
      (𝓝 (valueHkL k (u : HkSpace k))) := by
    have h_eq : (fun n ↦ (hkAlphaCouple α).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSum (w_seq n))) =
        fun n ↦ valueHkL k (u_seq n : HkSpace k) := funext fun n ↦ by
      rw [TauCeti.CompatibleCouple.KMethodSpace.toSum_apply]
      dsimp only [w_seq]
      rw [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk,
        TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, hkAlphaCouple_embed₀_apply]
    rw [h_eq]
    exact ((valueHkL k).continuous.comp continuous_subtype_val).tendsto u |>.comp hu_tend
  have hw_sum : TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w =
      (hkAlphaCouple α).fstToSum (valueHkL k (u : HkSpace k)) := by
    apply (hkAlphaCouple α).sumSpace_ext
    rw [← TauCeti.CompatibleCouple.KMethodSpace.toSum_apply,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, hkAlphaCouple_embed₀_apply]
    exact tendsto_nhds_unique h_emb_seq h_emb_u
  have hw_mem_u : (hkAlphaCouple α).fstToSum (valueHkL k (u : HkSpace k)) ∈
      (hkAlphaCouple α).kMethod θ 2 :=
    hw_sum ▸ TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem w
  refine ⟨hw_mem_u, ?_⟩
  have hmk_eq : TauCeti.CompatibleCouple.KMethodSpace.mk _ hw_mem_u = w :=
    TauCeti.CompatibleCouple.KMethodSpace.ext <| by
      rw [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk]
      exact hw_sum.symm
  rw [hmk_eq]
  have hn_seq : ∀ n : ℕ, ‖w_seq n‖ ≤ revConstFull α k hk1 hk4 * ‖u_seq n‖ := fun n ↦ by
    rw [TauCeti.CompatibleCouple.KMethodSpace.norm_mk]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (revConstFull_pos α k hk1 hk4).le (norm_nonneg _))
      (kMethodENorm_smooth_le α hk1 hk4 (f n) (hf_mem n))
  exact le_of_tendsto_of_tendsto (continuous_norm.tendsto w |>.comp hw_tend)
    ((continuous_const.mul continuous_norm).tendsto u |>.comp hu_tend)
    (Filter.Eventually.of_forall hn_seq)

private def hkAlphaToKMethodL (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    HkAlphaSpace α k →L[ℝ] (hkAlphaCouple α).KMethodSpace ((k : ℝ) / 5) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.CompatibleCouple.KMethodSpace.mk _
        (mem_kMethod_and_norm_le_of_hkAlpha α hk1 hk4 u).choose
      map_add' := fun u v ↦ TauCeti.CompatibleCouple.KMethodSpace.ext <| by
        simp only [TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk, map_add, Submodule.coe_add]
      map_smul' := fun c u ↦ TauCeti.CompatibleCouple.KMethodSpace.ext <| by
        simp only [RingHom.id_apply, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk, map_smul,
          SetLike.val_smul] }
    (revConstFull α k hk1 hk4)
    (fun u ↦ (mem_kMethod_and_norm_le_of_hkAlpha α hk1 hk4 u).choose_spec)

/-- Peetre `K`-method real interpolation equivalence
`(L²(I), H⁵_α(I))_{k/5, 2} ≃L[ℝ] H^k_α(I)` for `1 ≤ k ≤ 4`. -/
def hkAlphaKMethodEquiv (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (hkAlphaCouple α).KMethodSpace ((k : ℝ) / 5) 2 ≃L[ℝ] HkAlphaSpace α k :=
  ContinuousLinearEquiv.equivOfInverse
    (alphaKMethodToHkAlphaL α k hk1 hk4)
    (hkAlphaToKMethodL α k hk1 hk4)
    (fun w ↦ TauCeti.CompatibleCouple.KMethodSpace.ext <| (hkAlphaCouple α).sumSpace_ext <| by
      simp only [hkAlphaToKMethodL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk,
        TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, hkAlphaCouple_embed₀_apply]
      exact valueHkL_alphaKMethodToHkAlphaL α k hk1 hk4 w)
    (fun u ↦ Subtype.ext <| valueHkL_injective k <| by
      rw [valueHkL_alphaKMethodToHkAlphaL α k hk1 hk4]
      simp only [hkAlphaToKMethodL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk,
        TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum, hkAlphaCouple_embed₀_apply])

theorem sumSpaceEmbed_hkAlphaKMethodEquiv (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (w : (hkAlphaCouple α).KMethodSpace ((k : ℝ) / 5) 2) :
    (hkAlphaCouple α).sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ w) =
      valueHkL k (hkAlphaKMethodEquiv α k hk1 hk4 w : HkSpace k) :=
  (valueHkL_alphaKMethodToHkAlphaL α k hk1 hk4 w).symm

theorem sumSpaceEmbed_hkAlphaKMethodEquiv_symm (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (u : HkAlphaSpace α k) :
    (hkAlphaCouple α).sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ
        ((hkAlphaKMethodEquiv α k hk1 hk4).symm u)) = valueHkL k (u : HkSpace k) := by
  rw [sumSpaceEmbed_hkAlphaKMethodEquiv α k hk1 hk4, ContinuousLinearEquiv.apply_symm_apply]

/-! ### 3. Operator Interpolation on `H^k_α(I)` (`1 ≤ k ≤ 4`) -/

/-- Operator-independent interpolation constant on `H^k_α(I)` (`1 ≤ k ≤ 4`). -/
def hkAlphaInterpConst (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : ℝ :=
  1 + ‖(hkAlphaKMethodEquiv α k hk1 hk4).toContinuousLinearMap‖ *
    ‖(hkAlphaKMethodEquiv α k hk1 hk4).symm.toContinuousLinearMap‖

theorem hkAlphaInterpConst_pos (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    0 < hkAlphaInterpConst α k hk1 hk4 := by
  dsimp only [hkAlphaInterpConst]; positivity

private def hkAlphaSumLift {α : ℝ} (T₀ : L2Space →L[ℝ] L2Space)
    (T₅ : HkAlphaSpace α 5 →L[ℝ] HkAlphaSpace α 5)
    (hcompat : ∀ u : HkAlphaSpace α 5,
      valueHkL 5 (T₅ u : HkSpace 5) = T₀ (valueHkL 5 (u : HkSpace 5))) :
    (hkAlphaCouple α).SumSpace →L[ℝ] (hkAlphaCouple α).SumSpace :=
  (hkAlphaCouple α).sumLift ((hkAlphaCouple α).fstToSum.comp T₀)
    ((hkAlphaCouple α).sndToSum.comp T₅) fun x ↦ by
      apply (hkAlphaCouple α).sumSpace_ext
      simp only [ContinuousLinearMap.comp_apply, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
        TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum, hkAlphaCouple_embed₀_apply]
      rw [hkAlphaCouple_embed₁_apply, hcompat, ← hkAlphaCouple_embed₁_apply,
        ← (hkAlphaCouple α).embed₀_interFst x, hkAlphaCouple_embed₀_apply]

/-- Interpolated continuous linear operator on `H^k_α(I)` (`1 ≤ k ≤ 4`) induced by compatible
operators `T₀ : L²(I) →L[ℝ] L²(I)` and `T₅ : H⁵_α(I) →L[ℝ] H⁵_α(I)`. -/
def hkAlphaInterpolatedOp (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (T₀ : L2Space →L[ℝ] L2Space) (T₅ : HkAlphaSpace α 5 →L[ℝ] HkAlphaSpace α 5)
    (hcompat : ∀ u : HkAlphaSpace α 5,
      valueHkL 5 (T₅ u : HkSpace 5) = T₀ (valueHkL 5 (u : HkSpace 5))) :
    HkAlphaSpace α k →L[ℝ] HkAlphaSpace α k :=
  (hkAlphaKMethodEquiv α k hk1 hk4).toContinuousLinearMap.comp
    ((TauCeti.CompatibleCouple.KMethodSpace.map (hkAlphaSumLift T₀ T₅ hcompat).toLinearMap
      (T₀ := T₀) (T₁ := T₅)
      (fun x ↦ by simp [hkAlphaSumLift]) (fun x ↦ by simp [hkAlphaSumLift])).comp
      (hkAlphaKMethodEquiv α k hk1 hk4).symm.toContinuousLinearMap)

theorem valueHkL_hkAlphaInterpolatedOp (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (T₀ : L2Space →L[ℝ] L2Space) (T₅ : HkAlphaSpace α 5 →L[ℝ] HkAlphaSpace α 5)
    (hcompat : ∀ u : HkAlphaSpace α 5,
      valueHkL 5 (T₅ u : HkSpace 5) = T₀ (valueHkL 5 (u : HkSpace 5)))
    (u : HkAlphaSpace α k) :
    valueHkL k (hkAlphaInterpolatedOp α k hk1 hk4 T₀ T₅ hcompat u : HkSpace k) =
      T₀ (valueHkL k (u : HkSpace k)) := by
  dsimp only [hkAlphaInterpolatedOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [← sumSpaceEmbed_hkAlphaKMethodEquiv α k hk1 hk4,
    TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map]
  have hsum : ∀ w : (hkAlphaCouple α).SumSpace,
      (hkAlphaCouple α).sumSpaceEmbed (hkAlphaSumLift T₀ T₅ hcompat w) =
        T₀ ((hkAlphaCouple α).sumSpaceEmbed w) := fun w ↦ by
    obtain ⟨x₀, x₁, hw⟩ := (hkAlphaCouple α).exists_fstToSum_add_sndToSum_eq w
    rw [← hw, map_add, map_add, map_add, hkAlphaSumLift,
      TauCeti.CompatibleCouple.sumLift_fstToSum, TauCeti.CompatibleCouple.sumLift_sndToSum,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
      TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum,
      hkAlphaCouple_embed₀_apply, hkAlphaCouple_embed₁_apply,
      hkAlphaCouple_embed₀_apply, hkAlphaCouple_embed₁_apply, hcompat, map_add]
  rw [ContinuousLinearMap.coe_coe, hsum, sumSpaceEmbed_hkAlphaKMethodEquiv_symm]

theorem norm_hkAlphaInterpolatedOp_le (α : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (T₀ : L2Space →L[ℝ] L2Space) (T₅ : HkAlphaSpace α 5 →L[ℝ] HkAlphaSpace α 5)
    (hcompat : ∀ u : HkAlphaSpace α 5,
      valueHkL 5 (T₅ u : HkSpace 5) = T₀ (valueHkL 5 (u : HkSpace 5)))
    {M₀ M₅ : ℝ} (hM₀ : 0 < M₀) (hM₅ : 0 < M₅)
    (h₀ : ∀ x : L2Space, ‖T₀ x‖ ≤ M₀ * ‖x‖)
    (h₅ : ∀ x : HkAlphaSpace α 5, ‖T₅ x‖ ≤ M₅ * ‖x‖)
    (u : HkAlphaSpace α k) :
    ‖hkAlphaInterpolatedOp α k hk1 hk4 T₀ T₅ hcompat u‖ ≤
      hkAlphaInterpConst α k hk1 hk4 * M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) * ‖u‖ := by
  let E := hkAlphaKMethodEquiv α k hk1 hk4
  dsimp only [hkAlphaInterpolatedOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have h1 : ‖E (TauCeti.CompatibleCouple.KMethodSpace.map
      (hkAlphaSumLift T₀ T₅ hcompat).toLinearMap (T₀ := T₀) (T₁ := T₅)
      (fun x ↦ by simp [hkAlphaSumLift]) (fun x ↦ by simp [hkAlphaSumLift]) (E.symm u))‖ ≤
      ‖E.toContinuousLinearMap‖ *
        ‖TauCeti.CompatibleCouple.KMethodSpace.map (hkAlphaSumLift T₀ T₅ hcompat).toLinearMap
          (T₀ := T₀) (T₁ := T₅) (fun x ↦ by simp [hkAlphaSumLift])
          (fun x ↦ by simp [hkAlphaSumLift]) (E.symm u)‖ :=
    E.toContinuousLinearMap.le_opNorm _
  have h2 := TauCeti.CompatibleCouple.KMethodSpace.norm_map_le (θ := (k : ℝ) / 5) (q := 2)
    (hkAlphaSumLift T₀ T₅ hcompat).toLinearMap
    (fun x ↦ by simp [hkAlphaSumLift]) (fun x ↦ by simp [hkAlphaSumLift])
    hM₀ hM₅ h₀ h₅ (E.symm u)
  have h3 : ‖E.symm u‖ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖u‖ :=
    E.symm.toContinuousLinearMap.le_opNorm u
  have hconst_le : ‖E.toContinuousLinearMap‖ * ‖E.symm.toContinuousLinearMap‖ ≤
      hkAlphaInterpConst α k hk1 hk4 := by
    dsimp only [hkAlphaInterpConst, E]; linarith
  have hM_nn : 0 ≤ M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) :=
    mul_nonneg (Real.rpow_nonneg hM₀.le _) (Real.rpow_nonneg hM₅.le _)
  calc ‖E (TauCeti.CompatibleCouple.KMethodSpace.map _ _ _ (E.symm u))‖
      ≤ ‖E.toContinuousLinearMap‖ *
          (M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) * ‖E.symm u‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ ≤ ‖E.toContinuousLinearMap‖ *
          (M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) *
            (‖E.symm.toContinuousLinearMap‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hM_nn) (norm_nonneg _)
    _ = (‖E.toContinuousLinearMap‖ * ‖E.symm.toContinuousLinearMap‖) *
          (M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) * ‖u‖) := by ring
    _ ≤ hkAlphaInterpConst α k hk1 hk4 *
          (M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) * ‖u‖) :=
        mul_le_mul_of_nonneg_right hconst_le (mul_nonneg hM_nn (norm_nonneg _))
    _ = hkAlphaInterpConst α k hk1 hk4 * M₀ ^ (1 - (k : ℝ) / 5) * M₅ ^ ((k : ℝ) / 5) * ‖u‖ := by
        ring

end Papers.arxiv_2205_12200
