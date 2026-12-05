module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.GalerkinApprox

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bochner Weak-Compactness, Navier Boundary Closure, and Nonlinear Passage Helpers

This module provides paper-internal functional-analytic helpers supporting the Galerkin weak-limit
passage in `WeakLimit.lean` for N. A. Larkin (`arXiv:2203.14739v1`):

1. **Finite-index and diagonal subsequence extraction** (`exists_subseq_forall_fin`,
   `exists_diagonal_subseq`).
2. **Bochner `L²` uniqueness and infinite-horizon gluing**
   (`eLpNorm_two_le_of_intervalIntegral_sq_le`, `ae_eq_of_weak_bochner_eq`,
   `memLp_two_Ioi_of_iUnion_Ioo`).
3. **Weak closure of `H¹₀(Ω)` boundary constraints** (`ae_mem_closedSubmodule_of_weak_bochner`):
   via Hilbert orthogonal complements `(Kᗮ)ᗮ = K` and separability of `W^{1,2}(Ω)`.
4. **Finite Hilbert-sum weak lower semicontinuity** (`hilbert_sum_le_of_weak_tendsto`,
   `hilbert_pair_sum_le_of_weak_tendsto`): preserves `(3.11)` and `(3.12)` without norm loss.
5. **Continuity and strong-weak passage of `ksNonlinearityLp`** (`continuous_ksNonlinearityLp`,
   `tendsto_integral_inner_ksNonlinearityLp_basis`): combines
   `inner_ksNonlinearityLp_eq_neg_half_sq`, smooth eigenfunction gradient bounds, and strong
   `L²(0, T; L²(Ω))` convergence.

## Main declarations

* `Papers.arxiv_2203_14739.exists_subseq_forall_fin`
* `Papers.arxiv_2203_14739.exists_diagonal_subseq`
* `Papers.arxiv_2203_14739.eLpNorm_two_le_of_intervalIntegral_sq_le`
* `Papers.arxiv_2203_14739.ae_eq_of_weak_bochner_eq`
* `Papers.arxiv_2203_14739.memLp_two_Ioi_of_iUnion_Ioo`
* `Papers.arxiv_2203_14739.ae_mem_closedSubmodule_of_weak_bochner`
* `Papers.arxiv_2203_14739.hilbert_sum_le_of_weak_tendsto`
* `Papers.arxiv_2203_14739.hilbert_pair_sum_le_of_weak_tendsto`
* `Papers.arxiv_2203_14739.continuous_ksNonlinearityLp`
* `Papers.arxiv_2203_14739.tendsto_integral_inner_ksNonlinearityLp_basis`

## Source correspondence

* Supports the Galerkin limit passage in the proof of Theorem 3.1 in
  `main.tex` (`arXiv:2203.14739v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Real Topology ZeroAtInfty

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {l : Filter α} {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {ι X β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → X → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Finite-Index and Diagonal Subsequence Extraction -/

section SubseqExtraction

/-- Given a subsequence-hereditary property `P j` on `Fin m` that can always be satisfied along a
further strictly increasing subsequence, a single strictly increasing subsequence satisfies `P j`
simultaneously for all `j : Fin m`. -/
theorem exists_subseq_forall_fin {m : ℕ} (P : Fin m → (ℕ → ℕ) → Prop)
    (hcomp : ∀ j φ σ, StrictMono σ → P j φ → P j (φ ∘ σ))
    (hstep : ∀ j (φ : ℕ → ℕ), StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P j (φ ∘ σ))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j : Fin m, P j (τ ∘ σ) := by
  induction m generalizing τ with
  | zero => exact ⟨id, strictMono_id, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    let P' : Fin m → (ℕ → ℕ) → Prop := fun j φ ↦ P j.castSucc φ
    obtain ⟨σ₁, hσ₁_mono, hσ₁_P⟩ :=
      ih P' (fun j φ σ hσ hP ↦ hcomp j.castSucc φ σ hσ hP)
        (fun j φ hφ ↦ hstep j.castSucc φ hφ) hτ
    obtain ⟨σ₂, hσ₂_mono, hσ₂_P⟩ := hstep (Fin.last m) (τ ∘ σ₁) (hτ.comp hσ₁_mono)
    refine ⟨σ₁ ∘ σ₂, hσ₁_mono.comp hσ₂_mono, fun j ↦ ?_⟩
    by_cases hj : j.1 < m
    · have hj_eq : j = (⟨j.1, hj⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hj_eq, show τ ∘ (σ₁ ∘ σ₂) = (τ ∘ σ₁) ∘ σ₂ from rfl]
      exact hcomp _ (τ ∘ σ₁) σ₂ hσ₂_mono (hσ₁_P ⟨j.1, hj⟩)
    · have hj_lt := j.isLt
      have hj_eq : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hj_eq, show τ ∘ (σ₁ ∘ σ₂) = (τ ∘ σ₁) ∘ σ₂ from rfl]
      exact hσ₂_P

/-- Cantor diagonal subsequence extraction across countably many shift- and subsequence-stable
properties `P k`. -/
theorem exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hshift : ∀ k (φ : ℕ → ℕ) (m : ℕ), P k (fun n ↦ φ (n + m)) → P k φ)
    (hcomp : ∀ k (φ ψ : ℕ → ℕ), StrictMono ψ → P k φ → P k (φ ∘ ψ))
    (hex : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k φ := by
  have hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ →
      {ψ : ℕ → ℕ // StrictMono ψ ∧ P k (φ ∘ ψ)} := fun k φ hφ ↦ by
    choose ψ hψ using hex k φ hφ
    exact ⟨ψ, hψ⟩
  let build : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      let next := hstep k prev.1 prev.2
      ⟨prev.1 ∘ next.1, prev.2.comp next.2.1⟩
  have hbuild_P : ∀ k, P k (build (k + 1)).1 :=
    fun k ↦ (hstep k (build k).1 (build k).2).2.2
  have hsub : ∀ a b, a ≤ b → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build b).1 = (build a).1 ∘ τ := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      let next := hstep m (build m).1 (build m).2
      refine ⟨τ ∘ next.1, hτ.comp next.2.1, ?_⟩
      funext n
      exact congrArg (· (next.1 n)) hEq
  let φ : ℕ → ℕ := fun n ↦ (build (n + 1)).1 n
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    let next := hstep (n + 1) (build (n + 1)).1 (build (n + 1)).2
    have hge : n + 1 ≤ next.1 (n + 1) := next.2.1.id_le (n + 1)
    have hlt : n < next.1 (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hge
    exact (build (n + 1)).2 hlt
  refine ⟨φ, hφ_strict, fun k ↦ hshift k φ k ?_⟩
  have htail_ex : ∀ n : ℕ, ∃ m : ℕ, φ (n + k) = (build (k + 1)).1 m := by
    intro n
    obtain ⟨τ, _, hτ⟩ := hsub (k + 1) (n + k + 1) (by omega)
    exact ⟨τ (n + k), by change (build (n + k + 1)).1 (n + k) = _; rw [hτ]; rfl⟩
  choose τ hτ_eq using htail_ex
  have hτ_strict : StrictMono τ := by
    intro a b hab
    have hlt : φ (a + k) < φ (b + k) := hφ_strict (Nat.add_lt_add_right hab k)
    rw [hτ_eq a, hτ_eq b] at hlt
    exact (build (k + 1)).2.lt_iff_lt.mp hlt
  have hfun : (fun n ↦ φ (n + k)) = (build (k + 1)).1 ∘ τ := funext hτ_eq
  rw [hfun]
  exact hcomp k (build (k + 1)).1 τ hτ_strict (hbuild_P k)

end SubseqExtraction

/-! ### 2. Bochner `L²` Norm Bounds, Uniqueness, and Infinite-Horizon Gluing -/

section BochnerHelpers

/-- Convert an interval-integral `L²(0, T₁; E)` bound `∫₀^{T₁} ‖f s‖² ≤ C²` into an `eLpNorm` bound
on `volume.restrict (Ioo 0 T₁)`. -/
theorem eLpNorm_two_le_of_intervalIntegral_sq_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T₁ C : ℝ} (hT₁ : 0 ≤ T₁) (hC : 0 ≤ C)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T₁)))
    (hint : ∫ s in (0 : ℝ)..T₁, ‖f s‖ ^ 2 ≤ C ^ 2) :
    eLpNorm f (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) ≤ ENNReal.ofReal C := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let F_lp : Lp E 2 μ := hf.toLp f
  have hsq : ‖F_lp‖ ^ 2 ≤ C ^ 2 := by
    have hcongr : (fun s ↦ ‖F_lp s‖ ^ 2) =ᵐ[μ] fun s ↦ ‖f s‖ ^ 2 :=
      hf.coeFn_toLp.mono fun s hs ↦ by
        change ‖(hf.toLp f : ℝ → E) s‖ ^ 2 = ‖f s‖ ^ 2
        rw [hs]
    rw [← Lp.integral_norm_sq_eq_norm_sq F_lp, integral_congr_ae hcongr]
    change ∫ s in Ioo 0 T₁, ‖f s‖ ^ 2 ≤ C ^ 2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT₁]
    exact hint
  have hnorm : ‖F_lp‖ ≤ C := by nlinarith [norm_nonneg F_lp]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2, eLpNorm_congr_ae hf.coeFn_toLp.symm,
    ← ENNReal.ofReal_toReal (Lp.memLp F_lp).eLpNorm_ne_top, ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Uniqueness of weak Bochner `L²(μ; E)` limits when `E` is a separable real normed space. -/
theorem ae_eq_of_weak_bochner_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u₁ u₂ : ℝ → E} (hu₁ : MemLp u₁ 2 μ) (hu₂ : MemLp u₂ 2 μ)
    (hweak : ∀ ψ : ℝ → StrongDual ℝ E, MemLp ψ (ENNReal.ofReal 2) μ →
      ∫ t, ψ t (u₁ t) ∂μ = ∫ t, ψ t (u₂ t) ∂μ) :
    u₁ =ᵐ[μ] u₂ := by
  obtain ⟨d, _, hd_inj⟩ :=
    TauCeti.exists_seq_dual_injOn_of_isSeparable ℝ
      (TopologicalSpace.isSeparable_univ_iff.mpr (inferInstance : SeparableSpace E))
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hk_ae : ∀ k : ℕ, ∀ᵐ t ∂μ, d k (u₁ t) = d k (u₂ t) := fun k ↦ by
    have hdiff_ae : ∀ᵐ t ∂μ, d k (u₁ t) - d k (u₂ t) = 0 := by
      refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦ ?_) fun s hs _ ↦ ?_
      · exact (((d k).comp_memLp' hu₁).integrable one_le_two).sub
          (((d k).comp_memLp' hu₂).integrable one_le_two) |>.integrableOn
      · let ψ : ℝ → StrongDual ℝ E := s.indicator (fun _ ↦ d k)
        have hψ_mem : MemLp ψ (ENNReal.ofReal 2) μ := by
          rw [h2]
          refine (memLp_top_of_bound
            ((stronglyMeasurable_const.indicator hs).aestronglyMeasurable) ‖d k‖
            (Eventually.of_forall fun t ↦ ?_)).mono_exponent le_top
          by_cases ht : t ∈ s <;> simp [ht]
        have heq := hweak ψ hψ_mem
        have hrew : ∀ w : ℝ → E, MemLp w 2 μ →
            ∫ t, ψ t (w t) ∂μ = ∫ t in s, d k (w t) ∂μ := fun w _ ↦ by
          rw [← integral_indicator hs]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ s <;> simp [ψ, ht]
        rw [hrew u₁ hu₁, hrew u₂ hu₂] at heq
        have hi₁ : IntegrableOn (fun x ↦ d k (u₁ x)) s μ :=
          (((d k).comp_memLp' hu₁).integrable one_le_two).integrableOn
        have hi₂ : IntegrableOn (fun x ↦ d k (u₂ x)) s μ :=
          (((d k).comp_memLp' hu₂).integrable one_le_two).integrableOn
        rw [integral_sub hi₁ hi₂, heq, sub_self]
    filter_upwards [hdiff_ae] with t ht
    exact sub_eq_zero.mp ht
  filter_upwards [ae_all_iff.mpr hk_ae] with t ht
  exact hd_inj (mem_univ _) (mem_univ _) (funext ht)

/-- Monotone gluing of uniform `L²((0, M + 1); E)` bounds into
`MemLp f 2 (volume.restrict (Ioi 0))`. -/
theorem memLp_two_Ioi_of_iUnion_Ioo {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {C : ℝ}
    (hloc : ∀ M : ℕ, MemLp f 2 (volume.restrict (Ioo 0 ((M : ℝ) + 1))))
    (hbd : ∀ M : ℕ,
      eLpNorm f (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) ≤ ENNReal.ofReal C) :
    MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let s : ℕ → Set ℝ := fun M ↦ Ioo 0 ((M : ℝ) + 1)
  have hsm_ind : AEStronglyMeasurable ((Ioi (0 : ℝ)).indicator f) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun M ↦ (s M).indicator f)
      (fun M ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hloc M).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, Filter.tendsto_atTop']
      intro U hU
      obtain ⟨N, hN⟩ := exists_nat_gt t
      refine ⟨N, fun M hMN ↦ ?_⟩
      have hlt : t < (M : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hMN)
      have hmem : t ∈ s M := ⟨ht, hlt⟩
      simpa only [indicator_of_mem hmem] using mem_of_mem_nhds hU
    · simp only [indicator_of_notMem ht]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun M ↦ ?_)
      have hnm : t ∉ s M := fun h ↦ ht h.1
      simp only [indicator_of_notMem hnm]
  have hf_sm : AEStronglyMeasurable f μ :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mp hsm_ind
  let g : ℝ → E := hf_sm.mk f
  have hg_enorm_meas : Measurable (fun x ↦ ‖g x‖ₑ) := hf_sm.stronglyMeasurable_mk.eNorm
  have hfg : f =ᵐ[μ] g := hf_sm.ae_eq_mk
  have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have heLp_le : eLpNorm g 2 μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf_sm.stronglyMeasurable_mk.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hsup : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t) =
        fun t ↦ ⨆ M : ℕ, (s M).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t := by
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht]
        apply le_antisymm
        · obtain ⟨M, hM⟩ := exists_nat_gt t
          refine le_iSup_of_le M ?_
          have htm : t ∈ s M := ⟨ht, hM.trans (by linarith)⟩
          rw [indicator_of_mem htm]
        · refine iSup_le fun M ↦ ?_
          by_cases htm : t ∈ s M
          · rw [indicator_of_mem htm]
          · simp [indicator_of_notMem htm]
      · rw [indicator_of_notMem ht]
        symm
        refine iSup_eq_bot.mpr fun M ↦ ?_
        have hnm : t ∉ s M := fun h ↦ ht h.1
        simp [indicator_of_notMem hnm]
    have hmono : Monotone fun M t ↦ (s M).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t := by
      intro M N hMN t
      by_cases ht : t ∈ s M
      · have htN : t ∈ s N := ⟨ht.1, ht.2.trans_le (by exact_mod_cast Nat.add_le_add_right hMN 1)⟩
        simp [indicator_of_mem ht, indicator_of_mem htN]
      · simp [indicator_of_notMem ht]
    have hmeas_fun : ∀ M, Measurable fun t ↦ (s M).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t :=
      fun M ↦ (hg_enorm_meas.pow_const 2).indicator measurableSet_Ioo
    have hint_le : ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C ^ (2 : ℝ) := by
      calc ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ t, (Ioi (0 : ℝ)).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t ∂volume := by
            rw [← lintegral_indicator measurableSet_Ioi]
        _ = ∫⁻ t, ⨆ M : ℕ, (s M).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t ∂volume := by
            simp_rw [hsup]
        _ = ⨆ M : ℕ, ∫⁻ t, (s M).indicator (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) t ∂volume :=
            lintegral_iSup hmeas_fun hmono
        _ ≤ ENNReal.ofReal C ^ (2 : ℝ) := by
            refine iSup_le fun M ↦ ?_
            rw [lintegral_indicator measurableSet_Ioo]
            have hfg_M : (f : ℝ → E) =ᵐ[volume.restrict (s M)] g :=
              ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfg
            have hg_sm_M : AEStronglyMeasurable g (volume.restrict (s M)) :=
              hf_sm.stronglyMeasurable_mk.aestronglyMeasurable.mono_measure
                (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
            have hlhs : ∫⁻ t in s M, ‖g t‖ₑ ^ (2 : ℝ) ∂volume =
                eLpNorm f 2 (volume.restrict (s M)) ^ (2 : ℝ) := by
              rw [eLpNorm_congr_ae hfg_M,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_sm_M]
              simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀
                (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
            rw [hlhs]
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            simpa only [h2_eq] using hbd M
    calc (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal C ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [memLp_iff, eLpNorm_congr_ae hfg]
  exact heLp_le.trans_lt ENNReal.ofReal_lt_top

end BochnerHelpers

/-! ### 3. Weak Closure of Closed Submodules and Finite Hilbert-Sum L.S.C. -/

section WeakClosureAndLSC

/-- If `K` is a closed subspace of a separable real Hilbert space `E`, `L : W →L[ℝ] E`, and
`L (u_k t) ∈ K` everywhere while `u_k ⇀ u` weakly in `L²(μ; W)`, then `L (u t) ∈ K` for
`μ`-almost every `t`. -/
theorem ae_mem_closedSubmodule_of_weak_bochner {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (K : ClosedSubmodule ℝ E) (L : W →L[ℝ] E)
    {u_seq : ℕ → ℝ → W} {u_lim : ℝ → W}
    (hu_lim : MemLp u_lim 2 μ)
    (hmem : ∀ k t, L (u_seq k t) ∈ K)
    (hweak : ∀ ψ : ℝ → StrongDual ℝ W, MemLp ψ (ENNReal.ofReal 2) μ →
      Tendsto (fun k ↦ ∫ t, ψ t (u_seq k t) ∂μ) atTop (𝓝 (∫ t, ψ t (u_lim t) ∂μ))) :
    ∀ᵐ t ∂μ, L (u_lim t) ∈ K := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let d : ℕ → (Kᗮ : ClosedSubmodule ℝ E) :=
    TopologicalSpace.denseSeq (Kᗮ : ClosedSubmodule ℝ E)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq (Kᗮ : ClosedSubmodule ℝ E)
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hm_ae : ∀ m : ℕ, ∀ᵐ t ∂μ, ⟪(d m : E), L (u_lim t)⟫_ℝ = 0 := fun m ↦ by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦ ?_) fun s hs _ ↦ ?_
    · exact (((innerSL ℝ (d m : E)).comp L).comp_memLp' hu_lim).integrable one_le_two
        |>.integrableOn
    · let ℓ : StrongDual ℝ W := (innerSL ℝ (d m : E)).comp L
      let ψ : ℝ → StrongDual ℝ W := s.indicator (fun _ ↦ ℓ)
      have hψ_mem : MemLp ψ (ENNReal.ofReal 2) μ := by
        rw [h2]
        refine (memLp_top_of_bound
          ((stronglyMeasurable_const.indicator hs).aestronglyMeasurable) ‖ℓ‖
          (Eventually.of_forall fun t ↦ ?_)).mono_exponent le_top
        by_cases ht : t ∈ s <;> simp [ht]
      have hlim := hweak ψ hψ_mem
      have hzero_k : ∀ k, ∫ t, ψ t (u_seq k t) ∂μ = 0 := fun k ↦ by
        have hint0 : (fun t ↦ ψ t (u_seq k t)) = 0 := by
          ext t
          by_cases ht : t ∈ s
          · simp only [ψ, indicator_of_mem ht, ℓ, ContinuousLinearMap.comp_apply,
              innerSL_apply_apply, Pi.zero_apply]
            exact (Submodule.mem_orthogonal' (K : Submodule ℝ E) (d m : E)).mp (d m).2 _
              (hmem k t)
          · simp [ψ, ht]
        simp [hint0]
      have hlim_zero : ∫ t, ψ t (u_lim t) ∂μ = 0 :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hzero_k k).symm)
      have heq_set : ∫ t, ψ t (u_lim t) ∂μ = ∫ t in s, ⟪(d m : E), L (u_lim t)⟫_ℝ ∂μ := by
        rw [← integral_indicator hs]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ s <;> simp [ψ, ℓ, ht]
      exact heq_set.symm.trans hlim_zero
  filter_upwards [ae_all_iff.mpr hm_ae] with t ht
  rw [← ClosedSubmodule.orthogonal_orthogonal_eq K]
  change L (u_lim t) ∈ ((K : Submodule ℝ E)ᗮ)ᗮ
  rw [Submodule.mem_orthogonal']
  intro v hv
  have hker : IsClosed {w : (Kᗮ : ClosedSubmodule ℝ E) | ⟪(w : E), L (u_lim t)⟫_ℝ = 0} :=
    isClosed_eq ((innerSL ℝ (L (u_lim t))).continuous.comp
      continuous_subtype_val |>.congr fun w ↦ real_inner_comm _ _) continuous_const
  have hsub : closure (range d) ⊆
      {w : (Kᗮ : ClosedSubmodule ℝ E) | ⟪(w : E), L (u_lim t)⟫_ℝ = 0} :=
    closure_minimal (by rintro _ ⟨m, rfl⟩; exact ht m) hker
  rw [hd.closure_eq] at hsub
  exact (real_inner_comm _ _).trans (hsub (mem_univ ⟨v, hv⟩))

/-- Finite Hilbert-sum weak lower semicontinuity: if `u m j ⇀ x j` weakly for each `j : Fin n`
and `∑ j, ‖u m j‖² ≤ B` for all `m`, then `∑ j, ‖x j‖² ≤ B`. -/
theorem hilbert_sum_le_of_weak_tendsto {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → Fin n → H} {x : Fin n → H} {B : ℝ}
    (hlim : ∀ j : Fin n, ∀ y : H, Tendsto (fun m ↦ ⟪u m j, y⟫_ℝ) atTop (𝓝 ⟪x j, y⟫_ℝ))
    (hbd : ∀ m : ℕ, ∑ j : Fin n, ‖u m j‖ ^ 2 ≤ B) :
    ∑ j : Fin n, ‖x j‖ ^ 2 ≤ B := by
  let S : ℝ := ∑ j : Fin n, ‖x j‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · exact hS0.symm.trans_le ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hbd 0))
  · have htend : Tendsto (fun m ↦ ∑ j : Fin n, ⟪u m j, x j⟫_ℝ) atTop (𝓝 S) := by
      have hid : S = ∑ j : Fin n, ⟪x j, x j⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ (real_inner_self_eq_norm_sq _).symm
      rw [hid]
      exact tendsto_sum_finset Finset.univ fun j _ ↦ hlim j (x j)
    have hsq_bd : ∀ m : ℕ, (∑ j : Fin n, ⟪u m j, x j⟫_ℝ) ^ 2 ≤ B * S := fun m ↦ by
      have hle : |∑ j : Fin n, ⟪u m j, x j⟫_ℝ| ≤ ∑ j : Fin n, ‖u m j‖ * ‖x j‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm (u m j) (x j))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ ‖u m j‖) (fun j ↦ ‖x j‖)
      calc (∑ j : Fin n, ⟪u m j, x j⟫_ℝ) ^ 2
          = |∑ j : Fin n, ⟪u m j, x j⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j : Fin n, ‖u m j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ ≤ (∑ j : Fin n, ‖u m j‖ ^ 2) * S := hcs
        _ ≤ B * S := mul_le_mul_of_nonneg_right (hbd m) hS_nn
    have hlim_sq : S ^ 2 ≤ B * S :=
      le_of_tendsto (htend.pow 2) (Eventually.of_forall hsq_bd)
    nlinarith

/-- Paired finite Hilbert-sum weak lower semicontinuity across two Hilbert spaces `H₁`, `H₂`:
if `u₁ m j ⇀ x₁ j` and `u₂ m j ⇀ x₂ j` weakly and `(∑ j, ‖u₁ m j‖²) + (∑ j, ‖u₂ m j‖²) ≤ B`,
then `(∑ j, ‖x₁ j‖²) + (∑ j, ‖x₂ j‖²) ≤ B`. -/
theorem hilbert_pair_sum_le_of_weak_tendsto {n : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u₁ : ℕ → Fin n → H₁} {x₁ : Fin n → H₁}
    {u₂ : ℕ → Fin n → H₂} {x₂ : Fin n → H₂} {B : ℝ}
    (hlim₁ : ∀ j : Fin n, ∀ y : H₁, Tendsto (fun m ↦ ⟪u₁ m j, y⟫_ℝ) atTop (𝓝 ⟪x₁ j, y⟫_ℝ))
    (hlim₂ : ∀ j : Fin n, ∀ y : H₂, Tendsto (fun m ↦ ⟪u₂ m j, y⟫_ℝ) atTop (𝓝 ⟪x₂ j, y⟫_ℝ))
    (hbd : ∀ m : ℕ, (∑ j : Fin n, ‖u₁ m j‖ ^ 2) + (∑ j : Fin n, ‖u₂ m j‖ ^ 2) ≤ B) :
    (∑ j : Fin n, ‖x₁ j‖ ^ 2) + (∑ j : Fin n, ‖x₂ j‖ ^ 2) ≤ B := by
  let S₁ : ℝ := ∑ j : Fin n, ‖x₁ j‖ ^ 2
  let S₂ : ℝ := ∑ j : Fin n, ‖x₂ j‖ ^ 2
  let S : ℝ := S₁ + S₂
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S := add_nonneg hS₁_nn hS₂_nn
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · exact hS0.symm.trans_le
      ((add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hbd 0))
  · have htend : Tendsto
        (fun m ↦ (∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ) + (∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ))
        atTop (𝓝 S) := by
      have hid₁ : S₁ = ∑ j : Fin n, ⟪x₁ j, x₁ j⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ (real_inner_self_eq_norm_sq _).symm
      have hid₂ : S₂ = ∑ j : Fin n, ⟪x₂ j, x₂ j⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ (real_inner_self_eq_norm_sq _).symm
      change Tendsto _ atTop (𝓝 (S₁ + S₂))
      rw [hid₁, hid₂]
      exact (tendsto_sum_finset Finset.univ fun j _ ↦ hlim₁ j (x₁ j)).add
        (tendsto_sum_finset Finset.univ fun j _ ↦ hlim₂ j (x₂ j))
    have hsq_bd : ∀ m : ℕ,
        ((∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ) + (∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ)) ^ 2 ≤ B * S :=
      fun m ↦ by
      let A₁ := Real.sqrt (∑ j : Fin n, ‖u₁ m j‖ ^ 2)
      let A₂ := Real.sqrt (∑ j : Fin n, ‖u₂ m j‖ ^ 2)
      let B₁ := Real.sqrt S₁
      let B₂ := Real.sqrt S₂
      have hA₁_nn : 0 ≤ A₁ := Real.sqrt_nonneg _
      have hA₂_nn : 0 ≤ A₂ := Real.sqrt_nonneg _
      have hB₁_nn : 0 ≤ B₁ := Real.sqrt_nonneg _
      have hB₂_nn : 0 ≤ B₂ := Real.sqrt_nonneg _
      have hp₁ : |∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ| ≤ A₁ * B₁ := by
        have h1 : |∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ| ≤ ∑ j : Fin n, ‖u₁ m j‖ * ‖x₁ j‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm (u₁ m j) (x₁ j))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u₁ m j‖) (fun j ↦ ‖x₁ j‖)
        have hsq : |∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ| ^ 2 ≤ (A₁ * B₁) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hS₁_nn]
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans hcs
        nlinarith [abs_nonneg (∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ), mul_nonneg hA₁_nn hB₁_nn]
      have hp₂ : |∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ| ≤ A₂ * B₂ := by
        have h2 : |∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ| ≤ ∑ j : Fin n, ‖u₂ m j‖ * ‖x₂ j‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm (u₂ m j) (x₂ j))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u₂ m j‖) (fun j ↦ ‖x₂ j‖)
        have hsq : |∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ| ^ 2 ≤ (A₂ * B₂) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hS₂_nn]
          exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans hcs
        nlinarith [abs_nonneg (∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ), mul_nonneg hA₂_nn hB₂_nn]
      have hsum_abs : |(∑ j : Fin n, ⟪u₁ m j, x₁ j⟫_ℝ) + (∑ j : Fin n, ⟪u₂ m j, x₂ j⟫_ℝ)| ≤
          A₁ * B₁ + A₂ * B₂ := (abs_add_le _ _).trans (add_le_add hp₁ hp₂)
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
      rw [sq_abs] at hsq1
      have hcs2 : (A₁ * B₁ + A₂ * B₂) ^ 2 ≤ (A₁ ^ 2 + A₂ ^ 2) * (B₁ ^ 2 + B₂ ^ 2) := by
        nlinarith [sq_nonneg (A₁ * B₂ - A₂ * B₁)]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt hS₁_nn, Real.sq_sqrt hS₂_nn] at hcs2
      exact (hsq1.trans hcs2).trans (mul_le_mul_of_nonneg_right (hbd m) hS_nn)
    have hlim_sq : S ^ 2 ≤ B * S :=
      le_of_tendsto (htend.pow 2) (Eventually.of_forall hsq_bd)
    nlinarith

end WeakClosureAndLSC

/-! ### 4. Continuity and Strong–Weak Passage of the K–S Nonlinearity -/

section NonlinearityPassage

private lemma zeroAtInfty_abs_le_norm' {n : ℕ} (φ : C₀(EuclideanSpace ℝ (Fin n), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    |φ x| ≤ ‖φ‖ := by
  calc |φ x| = ‖φ.toBCF x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ.toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x
    _ = ‖φ‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

private lemma memLp_two_mul_bdd' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : Continuous F) {M : ℝ}
    (hF_bdd : ∀ x, |F x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (fun x ↦ F x * g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ((Lp.memLp g).norm.const_mul M).mono'
    (hF_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hF_bdd x) (abs_nonneg _)

/-- Continuity of the Kuramoto–Sivashinsky convective nonlinearity
`u ↦ ksNonlinearityLp hn hn7 hΩ u j` from `(Fin n → W^{4,2}(Ω))` to `L²(Ω)`. -/
theorem continuous_ksNonlinearityLp {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) (j : Fin n) :
    Continuous (fun u : Fin n → TauCeti.Wkp volume Ω 2 4 ↦
      ksNonlinearityLp hn hn7 hΩ u j) := by
  obtain ⟨T₀, _, _, hT₀⟩ := PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  let mulLp : C₀(EuclideanSpace ℝ (Fin n), ℝ) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun F g ↦
    (memLp_two_mul_bdd' (F := fun x ↦ F x) F.continuous (zeroAtInfty_abs_le_norm' F) g).toLp
      (fun x ↦ F x * g x)
  have hmul_sub : ∀ (F₁ F₂ : C₀(EuclideanSpace ℝ (Fin n), ℝ))
      (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      ‖mulLp F₁ g₁ - mulLp F₂ g₂‖ ≤ ‖F₁ - F₂‖ * ‖g₁‖ + ‖F₂‖ * ‖g₁ - g₂‖ := by
    intro F₁ F₂ g₁ g₂
    have heq : mulLp F₁ g₁ - mulLp F₂ g₂ = mulLp (F₁ - F₂) g₁ + mulLp F₂ (g₁ - g₂) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (mulLp F₁ g₁) (mulLp F₂ g₂),
        Lp.coeFn_add (mulLp (F₁ - F₂) g₁) (mulLp F₂ (g₁ - g₂)),
        MemLp.coeFn_toLp (memLp_two_mul_bdd' (F := fun x ↦ F₁ x) F₁.continuous
          (zeroAtInfty_abs_le_norm' F₁) g₁),
        MemLp.coeFn_toLp (memLp_two_mul_bdd' (F := fun x ↦ F₂ x) F₂.continuous
          (zeroAtInfty_abs_le_norm' F₂) g₂),
        MemLp.coeFn_toLp (memLp_two_mul_bdd' (F := fun x ↦ (F₁ - F₂) x) (F₁ - F₂).continuous
          (zeroAtInfty_abs_le_norm' (F₁ - F₂)) g₁),
        MemLp.coeFn_toLp (memLp_two_mul_bdd' (F := fun x ↦ F₂ x) F₂.continuous
          (zeroAtInfty_abs_le_norm' F₂) (g₁ - g₂)),
        Lp.coeFn_sub g₁ g₂] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, Pi.sub_apply, Pi.add_apply]
      dsimp only [mulLp]
      rw [h3, h4, h5, h6, h7]
      change F₁ x * g₁ x - F₂ x * g₂ x = (F₁ x - F₂ x) * g₁ x + F₂ x * (g₁ x - g₂ x)
      ring
    have hnorm_mul : ∀ (F : C₀(EuclideanSpace ℝ (Fin n), ℝ))
        (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        ‖mulLp F g‖ ≤ ‖F‖ * ‖g‖ := fun F g ↦ by
      obtain ⟨hmem, hle⟩ := memLp_two_mul_of_bdd F.continuous (norm_nonneg F)
        (zeroAtInfty_abs_le_norm' F) g
      rwa [show mulLp F g = hmem.toLp (fun x ↦ F x * g x) from MemLp.toLp_congr _ _ .rfl]
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hnorm_mul (F₁ - F₂) g₁) (hnorm_mul F₂ (g₁ - g₂)))
  have hcomp_cont : ∀ i : Fin n,
      Continuous (fun u : Fin n → TauCeti.Wkp volume Ω 2 4 ↦
        mulLp (T₀ (u i)) (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))) := by
    intro i
    rw [Metric.continuous_iff]
    intro u ε hε
    let L₁ : (Fin n → TauCeti.Wkp volume Ω 2 4) →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ) :=
      T₀.comp (ContinuousLinearMap.proj i)
    let L₂ : (Fin n → TauCeti.Wkp volume Ω 2 4) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((weakPartialL Ω j).comp (TauCeti.Wkp.firstOrderL 3)).comp (ContinuousLinearMap.proj i)
    let M : ℝ := ‖L₁‖ * (‖L₂ u‖ + ‖L₂‖) + ‖L₁ u‖ * ‖L₂‖ + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hv1 : ‖v - u‖ ≤ 1 := hv.le.trans (min_le_left _ _)
    have hvε : ‖v - u‖ < ε / M := hv.trans_le (min_le_right _ _)
    have hL₁ : ‖L₁ v - L₁ u‖ ≤ ‖L₁‖ * ‖v - u‖ := by
      rw [← map_sub]; exact L₁.le_opNorm (v - u)
    have hL₂ : ‖L₂ v - L₂ u‖ ≤ ‖L₂‖ * ‖v - u‖ := by
      rw [← map_sub]; exact L₂.le_opNorm (v - u)
    have hL₂v : ‖L₂ v‖ ≤ ‖L₂ u‖ + ‖L₂‖ := by
      calc ‖L₂ v‖ = ‖(L₂ v - L₂ u) + L₂ u‖ := by congr 1; abel
        _ ≤ ‖L₂ v - L₂ u‖ + ‖L₂ u‖ := norm_add_le _ _
        _ ≤ ‖L₂‖ * ‖v - u‖ + ‖L₂ u‖ := by linarith
        _ ≤ ‖L₂‖ * 1 + ‖L₂ u‖ := by
            linarith [mul_le_mul_of_nonneg_left hv1 (norm_nonneg L₂)]
        _ = ‖L₂ u‖ + ‖L₂‖ := by ring
    have hstep := hmul_sub (L₁ v) (L₁ u) (L₂ v) (L₂ u)
    have hmul_le : ‖L₁ v - L₁ u‖ * ‖L₂ v‖ + ‖L₁ u‖ * ‖L₂ v - L₂ u‖ ≤
        (‖L₁‖ * (‖L₂ u‖ + ‖L₂‖) + ‖L₁ u‖ * ‖L₂‖) * ‖v - u‖ := by
      have h1 := mul_le_mul hL₁ hL₂v (norm_nonneg _)
        (mul_nonneg (norm_nonneg L₁) (norm_nonneg (v - u)))
      have h2 := mul_le_mul_of_nonneg_left hL₂ (norm_nonneg (L₁ u))
      linarith
    have hlt_ε : (‖L₁‖ * (‖L₂ u‖ + ‖L₂‖) + ‖L₁ u‖ * ‖L₂‖) * ‖v - u‖ < ε := by
      have hcoef : 0 ≤ ‖L₁‖ * (‖L₂ u‖ + ‖L₂‖) + ‖L₁ u‖ * ‖L₂‖ := by positivity
      calc (‖L₁‖ * (‖L₂ u‖ + ‖L₂‖) + ‖L₁ u‖ * ‖L₂‖) * ‖v - u‖
          ≤ M * ‖v - u‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hvε hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hgoal : ‖mulLp (L₁ v) (L₂ v) - mulLp (L₁ u) (L₂ u)‖ < ε :=
      hstep.trans_lt (hmul_le.trans_lt hlt_ε)
    dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hgoal
    rwa [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply] at hgoal
  have hks_eq : ∀ u : Fin n → TauCeti.Wkp volume Ω 2 4,
      ksNonlinearityLp hn hn7 hΩ u j =
        ∑ i : Fin n, mulLp (T₀ (u i)) (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i))) :=
    fun u ↦ by
      refine Lp.ext ?_
      have hall : ∀ᵐ x ∂volume.restrict (Ω : Set _), ∀ i : Fin n,
          (mulLp (T₀ (u i)) (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i))) :
            EuclideanSpace ℝ (Fin n) → ℝ) x =
            TauCeti.Wkp.value 4 (u i) x *
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u i)) x j := by
        rw [ae_all_iff]
        intro i
        filter_upwards [(memLp_two_mul_bdd' (F := fun y ↦ T₀ (u i) y) (T₀ (u i)).continuous
            (zeroAtInfty_abs_le_norm' (T₀ (u i)))
            (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).coeFn_toLp,
          (hT₀ (u i)).1,
          weakPartialL_apply_ae j (TauCeti.Wkp.firstOrder 3 (u i))] with x hx1 hxT hx2
        dsimp only [mulLp]
        rw [hx1, ← hxT, hx2]
      filter_upwards [ksNonlinearityLp_apply_ae hn hn7 hΩ u j,
        Lp.coeFn_fun_finsetSum Finset.univ
          (fun i : Fin n ↦ mulLp (T₀ (u i)) (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))),
        hall] with x hx_ks hx_sum hx_all
      rw [hx_ks, hx_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hx_all i).symm
  simp_rw [hks_eq]
  exact continuous_sum_finset Finset.univ fun i _ ↦ hcomp_cont i

/-- Uniform a.e. pointwise bound on `weakPartialL Ω j (D.eigfunW1 k : W1p volume Ω 2)` on `Ω`
deduced from `D.eigfun_weak_gradient` and `D.eigfun_iteratedFDeriv_le 1 k`. -/
theorem abs_weakPartialL_eigfunW1_le {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne) (j : Fin n) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |weakPartialL Ω j (D.eigfunW1 k : TauCeti.W1p volume Ω 2) x| ≤ M := by
  let M : ℝ := D.polyBoundC 1 * (1 + D.eigval k) ^ D.polyBoundDeg 1
  have hM_nn : 0 ≤ M :=
    mul_nonneg (D.polyBoundC_nonneg 1) (pow_nonneg (by linarith [D.eigval_pos k]) _)
  refine ⟨M, hM_nn, ?_⟩
  filter_upwards [weakPartialL_apply_ae j (D.eigfunW1 k : TauCeti.W1p volume Ω 2),
    D.eigfun_weak_gradient k] with x hx1 hx2
  rw [hx1, hx2]
  have hcoord : |gradient (D.eigfun k) x j| ≤ ‖gradient (D.eigfun k) x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (D.eigfun k) x) j
  have hgrad_norm : ‖gradient (D.eigfun k) x‖ = ‖iteratedFDeriv ℝ 1 (D.eigfun k) x‖ := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one]
  exact hcoord.trans (hgrad_norm ▸ D.eigfun_iteratedFDeriv_le 1 k x)

private lemma l2_abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ |f x * g x|) μ ∧ ∫ x, |f x * g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hf_abs : MemLp (fun x ↦ |f x|) 2 μ := (Lp.memLp f).norm
  have hg_abs : MemLp (fun x ↦ |g x|) 2 μ := (Lp.memLp g).norm
  let fA : Lp ℝ 2 μ := hf_abs.toLp (fun x ↦ |f x|)
  let gA : Lp ℝ 2 μ := hg_abs.toLp (fun x ↦ |g x|)
  have hfA_norm : ‖fA‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf_abs.coeFn_toLp]
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm f (Lp.aestronglyMeasurable f)]
  have hgA_norm : ‖gA‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_abs.coeFn_toLp]
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm g (Lp.aestronglyMeasurable g)]
  have hint_inner : ∫ x, ⟪fA x, gA x⟫_ℝ ∂μ = ⟪fA, gA⟫_ℝ := (L2.inner_def fA gA).symm
  have hae : (fun x ↦ ⟪fA x, gA x⟫_ℝ) =ᵐ[μ] fun x ↦ |f x * g x| := by
    filter_upwards [hf_abs.coeFn_toLp, hg_abs.coeFn_toLp] with x hfx hgx
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, abs_mul, mul_comm]
  have hint : Integrable (fun x ↦ |f x * g x|) μ :=
    (L2.integrable_inner fA gA).congr hae
  refine ⟨hint, ?_⟩
  rw [← integral_congr_ae hae, hint_inner, ← hfA_norm, ← hgA_norm]
  exact real_inner_le_norm fA gA

private lemma abs_sq_weighted_integral_sub_le {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} {M : ℝ} (hM : 0 ≤ M)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |w x| ≤ M)
    (v₁ v₂ : TauCeti.Wkp volume Ω 2 4) :
    IntegrableOn (fun x ↦ (TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    IntegrableOn (fun x ↦ (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    |(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x)| ≤
      M * (‖TauCeti.Wkp.value 4 v₁‖ + ‖TauCeti.Wkp.value 4 v₂‖) *
        ‖TauCeti.Wkp.value 4 v₁ - TauCeti.Wkp.value 4 v₂‖ := by
  obtain ⟨T₀, _, _, hT₀⟩ := PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  have hint_sq : ∀ v : TauCeti.Wkp volume Ω 2 4,
      IntegrableOn (fun x ↦ (TauCeti.Wkp.value 4 v x) ^ 2 * w x) (Ω : Set _) := fun v ↦ by
    have hm := memLp_two_mul_bdd' (F := fun x ↦ T₀ v x) (T₀ v).continuous
      (zeroAtInfty_abs_le_norm' (T₀ v)) (TauCeti.Wkp.value 4 v)
    let p_v := hm.toLp (fun x ↦ T₀ v x * TauCeti.Wkp.value 4 v x)
    refine (L2.integrable_inner p_v w).congr ?_
    filter_upwards [hm.coeFn_toLp, (hT₀ v).1] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, ← hx2]; ring
  refine ⟨hint_sq v₁, hint_sq v₂, ?_⟩
  rw [← integral_sub (hint_sq v₁) (hint_sq v₂)]
  let μΩ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  let s_lp : Lp ℝ 2 μΩ := TauCeti.Wkp.value 4 v₁ + TauCeti.Wkp.value 4 v₂
  let d_lp : Lp ℝ 2 μΩ := TauCeti.Wkp.value 4 v₁ - TauCeti.Wkp.value 4 v₂
  obtain ⟨habs_int, habs_le⟩ := l2_abs_integral_mul_le s_lp d_lp
  have hae_bd : ∀ᵐ x ∂μΩ,
      |(TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x| ≤
        M * |s_lp x * d_lp x| := by
    filter_upwards [hw_bdd, Lp.coeFn_add (TauCeti.Wkp.value 4 v₁) (TauCeti.Wkp.value 4 v₂),
      Lp.coeFn_sub (TauCeti.Wkp.value 4 v₁) (TauCeti.Wkp.value 4 v₂)] with x hwx hs hd
    have hdiff :
        (TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x =
        ((TauCeti.Wkp.value 4 v₁ x + TauCeti.Wkp.value 4 v₂ x) *
          (TauCeti.Wkp.value 4 v₁ x - TauCeti.Wkp.value 4 v₂ x)) * w x := by ring
    have hsx : s_lp x = TauCeti.Wkp.value 4 v₁ x + TauCeti.Wkp.value 4 v₂ x := by
      dsimp only [s_lp]; rw [hs, Pi.add_apply]
    have hdx : d_lp x = TauCeti.Wkp.value 4 v₁ x - TauCeti.Wkp.value 4 v₂ x := by
      dsimp only [d_lp]; rw [hd, Pi.sub_apply]
    rw [hdiff, hsx, hdx, abs_mul, mul_comm _ (|w x|)]
    exact mul_le_mul_of_nonneg_right hwx (abs_nonneg _)
  have hnorm_mono :
      ‖∫ x in (Ω : Set _),
        ((TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x)‖ ≤
        ∫ x in (Ω : Set _),
          ‖(TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x‖ :=
    norm_integral_le_integral_norm _
  have hint_sub : IntegrableOn
      (fun x ↦ (TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x)
      (Ω : Set _) :=
    (hint_sq v₁).sub (hint_sq v₂)
  have hmono : ∫ x in (Ω : Set _),
        ‖(TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x‖ ≤
      ∫ x in (Ω : Set _), M * |s_lp x * d_lp x| := by
    refine integral_mono_ae hint_sub.norm (habs_int.const_mul M) ?_
    filter_upwards [hae_bd] with x hx
    rwa [Real.norm_eq_abs]
  rw [integral_const_mul] at hmono
  calc |∫ x in (Ω : Set _),
          ((TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x)|
      = ‖∫ x in (Ω : Set _),
          ((TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (Ω : Set _),
          ‖(TauCeti.Wkp.value 4 v₁ x) ^ 2 * w x - (TauCeti.Wkp.value 4 v₂ x) ^ 2 * w x‖ :=
        hnorm_mono
    _ ≤ M * ∫ x in (Ω : Set _), |s_lp x * d_lp x| := hmono
    _ ≤ M * (‖s_lp‖ * ‖d_lp‖) := mul_le_mul_of_nonneg_left habs_le hM
    _ ≤ M * ((‖TauCeti.Wkp.value 4 v₁‖ + ‖TauCeti.Wkp.value 4 v₂‖) * ‖d_lp‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)) hM
    _ = M * (‖TauCeti.Wkp.value 4 v₁‖ + ‖TauCeti.Wkp.value 4 v₂‖) * ‖d_lp‖ := by ring

/-- Passage to the limit in the time-integrated Kuramoto–Sivashinsky nonlinear pairing against
`D.basis b` from strong `L²((0, T₁); L²(Ω))` convergence of `Wkp.value 4`. -/
theorem tendsto_integral_inner_ksNonlinearityLp_basis {n : ℕ} {hn : 2 ≤ n} (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    {T₁ : ℝ} {S : Set ℝ} (hS_sub : S ⊆ Ioo 0 T₁)
    {u_seq : ℕ → ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_lim : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hseq_sm : ∀ m i, AEStronglyMeasurable (fun s ↦ u_seq m s i) (volume.restrict (Ioo 0 T₁)))
    (hlim_sm : ∀ i, AEStronglyMeasurable (fun s ↦ u_lim s i) (volume.restrict (Ioo 0 T₁)))
    (hseq_mem : ∀ m i, MemLp (fun s ↦ TauCeti.Wkp.value 4 (u_seq m s i)) 2
      (volume.restrict (Ioo 0 T₁)))
    (hseq_bd : ∀ m i, eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_seq m s i)) 2
      (volume.restrict (Ioo 0 T₁)) ≤ ENNReal.ofReal C₁)
    (hlim_mem : ∀ i, MemLp (fun s ↦ TauCeti.Wkp.value 4 (u_lim s i)) 2
      (volume.restrict (Ioo 0 T₁)))
    (hstrong : ∀ i, Tendsto (fun m ↦ eLpNorm (fun s ↦
        TauCeti.Wkp.value 4 (u_seq m s i) - TauCeti.Wkp.value 4 (u_lim s i)) 2
      (volume.restrict (Ioo 0 T₁))) atTop (𝓝 0))
    (j : Fin n) (b : ℕ) :
    Tendsto (fun m ↦ ∫ s in S, ⟪ksNonlinearityLp hn hn7 hΩ (u_seq m s) j, D.basis b⟫_ℝ) atTop
      (𝓝 (∫ s in S, ⟪ksNonlinearityLp hn hn7 hΩ (u_lim s) j, D.basis b⟫_ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T₁)
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let w_jb := weakPartialL Ω j (D.eigfunW1 b : TauCeti.W1p volume Ω 2)
  obtain ⟨M_b, hMb_nn, hMb_ae⟩ := abs_weakPartialL_eigfunW1_le D j b
  let Φ : TauCeti.Wkp volume Ω 2 4 → ℝ :=
    fun v ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (TauCeti.Wkp.value 4 v x) ^ 2 * w_jb x
  have hΦ_lip : ∀ v₁ v₂, |Φ v₁ - Φ v₂| ≤
      M_b * (‖TauCeti.Wkp.value 4 v₁‖ + ‖TauCeti.Wkp.value 4 v₂‖) *
        ‖TauCeti.Wkp.value 4 v₁ - TauCeti.Wkp.value 4 v₂‖ := fun v₁ v₂ ↦ by
    simpa only [Φ, w_jb] using
      (abs_sq_weighted_integral_sub_le hn hn7 hΩ hMb_nn hMb_ae v₁ v₂).2.2
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro v ε hε
    let K : ℝ := M_b * (2 * ‖TauCeti.Wkp.value 4 v‖ + 1) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun u hu ↦ ?_⟩
    rw [Real.dist_eq]
    have huv1 : ‖u - v‖ ≤ 1 := (dist_eq_norm u v ▸ hu).le.trans (min_le_left _ _)
    have huvε : ‖u - v‖ < ε / K := (dist_eq_norm u v ▸ hu).trans_le (min_le_right _ _)
    have hval_diff : ‖TauCeti.Wkp.value 4 u - TauCeti.Wkp.value 4 v‖ ≤ ‖u - v‖ := by
      rw [← TauCeti.Wkp.valueL_apply, ← TauCeti.Wkp.valueL_apply, ← map_sub,
        TauCeti.Wkp.valueL_apply]
      exact TauCeti.Wkp.norm_value_le 4 (u - v)
    have hval_u : ‖TauCeti.Wkp.value 4 u‖ ≤ ‖TauCeti.Wkp.value 4 v‖ + 1 := by
      have htri : ‖TauCeti.Wkp.value 4 u‖ ≤
          ‖TauCeti.Wkp.value 4 u - TauCeti.Wkp.value 4 v‖ + ‖TauCeti.Wkp.value 4 v‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (TauCeti.Wkp.value 4 u - TauCeti.Wkp.value 4 v) (TauCeti.Wkp.value 4 v)
      linarith
    calc |Φ u - Φ v|
        ≤ M_b * (‖TauCeti.Wkp.value 4 u‖ + ‖TauCeti.Wkp.value 4 v‖) *
            ‖TauCeti.Wkp.value 4 u - TauCeti.Wkp.value 4 v‖ := hΦ_lip u v
      _ ≤ M_b * (2 * ‖TauCeti.Wkp.value 4 v‖ + 1) * ‖u - v‖ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hMb_nn) hval_diff
            (norm_nonneg _) (by positivity)
      _ ≤ K * ‖u - v‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left huvε hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hΦ_zero : Φ 0 = 0 := by
    have hv0 : TauCeti.Wkp.value 4 (0 : TauCeti.Wkp volume Ω 2 4) = 0 := by
      rw [← TauCeti.Wkp.valueL_apply, map_zero]
    dsimp only [Φ]
    rw [hv0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
    rw [hx, Pi.zero_apply]; ring
  have hΦ_bound : ∀ v, |Φ v| ≤ M_b * ‖TauCeti.Wkp.value 4 v‖ ^ 2 := fun v ↦ by
    have h0 := hΦ_lip v 0
    have hv0 : TauCeti.Wkp.value 4 (0 : TauCeti.Wkp volume Ω 2 4) = 0 := by
      rw [← TauCeti.Wkp.valueL_apply, map_zero]
    rw [hΦ_zero, sub_zero, hv0, sub_zero, norm_zero, add_zero, mul_assoc, ← sq] at h0
    exact h0
  have hΦ_int : ∀ (w : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4) (i : Fin n),
      AEStronglyMeasurable (fun s ↦ w s i) μ →
      MemLp (fun s ↦ TauCeti.Wkp.value 4 (w s i)) 2 μ →
      IntegrableOn (fun s ↦ Φ (w s i)) S := fun w i hw_sm hw_mem ↦ by
    have hcomp_sm : AEStronglyMeasurable (fun s ↦ Φ (w s i)) (volume.restrict S) :=
      (hΦ_cont.comp_aestronglyMeasurable hw_sm).mono_measure (Measure.restrict_mono hS_sub le_rfl)
    have hsq_int : Integrable (fun s ↦ M_b * ‖TauCeti.Wkp.value 4 (w s i)‖ ^ 2)
        (volume.restrict S) :=
      ((hw_mem.integrable_norm_pow two_ne_zero).const_mul M_b).mono_measure
        (Measure.restrict_mono hS_sub le_rfl)
    refine hsq_int.mono' hcomp_sm (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]; exact hΦ_bound (w s i)
  have hinner_eq : ∀ w : Fin n → TauCeti.Wkp volume Ω 2 4,
      ⟪ksNonlinearityLp hn hn7 hΩ w j, D.basis b⟫_ℝ = -(1 / 2 : ℝ) * ∑ i : Fin n, Φ (w i) :=
    fun w ↦ by
    simpa only [Φ, w_jb, D.basis_val b] using
      inner_ksNonlinearityLp_eq_neg_half_sq hn hn7 hΩ w j
        (D.eigfunW1 b : TauCeti.W1p volume Ω 2) (D.eigfunW1 b).2
  have hterm_tend : ∀ i : Fin n,
      Tendsto (fun m ↦ ∫ s in S, Φ (u_seq m s i)) atTop (𝓝 (∫ s in S, Φ (u_lim s i))) := by
    intro i
    let C₂ : ℝ := ‖(hlim_mem i).toLp (fun s ↦ TauCeti.Wkp.value 4 (u_lim s i))‖
    have hC₂_nn : 0 ≤ C₂ := norm_nonneg _
    have hlim_bd : eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_lim s i)) 2 μ ≤ ENNReal.ofReal C₂ := by
      have hne : eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_lim s i)) 2 μ ≠ ⊤ :=
        (hlim_mem i).eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hne]
      refine ENNReal.ofReal_le_ofReal ?_
      change (eLpNorm _ 2 μ).toReal ≤ ‖(hlim_mem i).toLp _‖
      rw [Lp.norm_def, eLpNorm_congr_ae (hlim_mem i).coeFn_toLp]
    have hdiff_tend : Tendsto (fun m ↦ (eLpNorm (fun s ↦
        TauCeti.Wkp.value 4 (u_seq m s i) - TauCeti.Wkp.value 4 (u_lim s i)) 2 μ).toReal)
        atTop (𝓝 0) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hstrong i)).congr (fun _ ↦ rfl)
    have hzero_rhs : Tendsto (fun m ↦ M_b * (C₁ + C₂) * (eLpNorm (fun s ↦
        TauCeti.Wkp.value 4 (u_seq m s i) - TauCeti.Wkp.value 4 (u_lim s i)) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa using hdiff_tend.const_mul (M_b * (C₁ + C₂))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      hzero_rhs)
    rw [Real.norm_eq_abs, ← integral_sub (hΦ_int (u_seq m) i (hseq_sm m i) (hseq_mem m i))
      (hΦ_int u_lim i (hlim_sm i) (hlim_mem i))]
    let s_fn : ℝ → ℝ :=
      fun s ↦ ‖TauCeti.Wkp.value 4 (u_seq m s i)‖ + ‖TauCeti.Wkp.value 4 (u_lim s i)‖
    let d_fn : ℝ → ℝ :=
      fun s ↦ ‖TauCeti.Wkp.value 4 (u_seq m s i) - TauCeti.Wkp.value 4 (u_lim s i)‖
    have hs_mem : MemLp s_fn 2 μ := (hseq_mem m i).norm.add (hlim_mem i).norm
    have hd_mem : MemLp d_fn 2 μ := ((hseq_mem m i).sub (hlim_mem i)).norm
    let s_lp : Lp ℝ 2 μ := hs_mem.toLp s_fn
    let d_lp : Lp ℝ 2 μ := hd_mem.toLp d_fn
    obtain ⟨habs_int, habs_le⟩ := l2_abs_integral_mul_le s_lp d_lp
    have hs_lp_norm : ‖s_lp‖ ≤ C₁ + C₂ := by
      have htri : eLpNorm s_fn 2 μ ≤
          eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_seq m s i)) 2 μ +
          eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_lim s i)) 2 μ := by
        have h1 : eLpNorm s_fn 2 μ ≤
            eLpNorm (fun s ↦ ‖TauCeti.Wkp.value 4 (u_seq m s i)‖) 2 μ +
            eLpNorm (fun s ↦ ‖TauCeti.Wkp.value 4 (u_lim s i)‖) 2 μ := eLpNorm_add_le one_le_two
        rwa [eLpNorm_norm _ (hseq_mem m i).aestronglyMeasurable,
          eLpNorm_norm _ (hlim_mem i).aestronglyMeasurable] at h1
      have hs_toReal : ‖s_lp‖ = (eLpNorm s_fn 2 μ).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hs_mem.coeFn_toLp]
      have hadd_toReal : (eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_seq m s i)) 2 μ +
          eLpNorm (fun s ↦ TauCeti.Wkp.value 4 (u_lim s i)) 2 μ).toReal ≤ C₁ + C₂ := by
        rw [ENNReal.toReal_add (hseq_mem m i).eLpNorm_ne_top (hlim_mem i).eLpNorm_ne_top]
        exact add_le_add
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hseq_bd m i)).trans_eq
            (ENNReal.toReal_ofReal hC₁))
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_bd).trans_eq
            (ENNReal.toReal_ofReal hC₂_nn))
      exact hs_toReal.le.trans ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(hseq_mem m i).eLpNorm_ne_top, (hlim_mem i).eLpNorm_ne_top⟩) htri).trans hadd_toReal)
    have hd_lp_norm : ‖d_lp‖ = (eLpNorm (fun s ↦
        TauCeti.Wkp.value 4 (u_seq m s i) - TauCeti.Wkp.value 4 (u_lim s i)) 2 μ).toReal := by
      have hd_eq : d_fn = fun s ↦
          ‖((fun x ↦ TauCeti.Wkp.value 4 (u_seq m x i)) -
            (fun x ↦ TauCeti.Wkp.value 4 (u_lim x i))) s‖ := rfl
      rw [Lp.norm_def, eLpNorm_congr_ae hd_mem.coeFn_toLp, hd_eq,
        eLpNorm_norm _ ((hseq_mem m i).sub (hlim_mem i)).aestronglyMeasurable]
      dsimp only [μ]
      rfl
    have hae_sub : ∀ᵐ s ∂volume.restrict S,
        ‖Φ (u_seq m s i) - Φ (u_lim s i)‖ ≤ M_b * |s_lp s * d_lp s| := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hS_sub hs_mem.coeFn_toLp
      have h2 := ae_restrict_of_ae_restrict_of_subset hS_sub hd_mem.coeFn_toLp
      filter_upwards [h1, h2] with s hs_eq hd_eq
      rw [Real.norm_eq_abs, hs_eq, hd_eq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _)
        (norm_nonneg _)), abs_of_nonneg (norm_nonneg _)]
      have hlip := hΦ_lip (u_seq m s i) (u_lim s i)
      rwa [mul_assoc] at hlip
    have hint_diff : IntegrableOn (fun s ↦ Φ (u_seq m s i) - Φ (u_lim s i)) S :=
      (hΦ_int (u_seq m) i (hseq_sm m i) (hseq_mem m i)).sub
        (hΦ_int u_lim i (hlim_sm i) (hlim_mem i))
    have hmono_S : ∫ s in S, ‖Φ (u_seq m s i) - Φ (u_lim s i)‖ ≤
        ∫ s in S, M_b * |s_lp s * d_lp s| :=
      integral_mono_ae hint_diff.norm
        ((habs_int.mono_measure (Measure.restrict_mono hS_sub le_rfl)).const_mul M_b) hae_sub
    have hmono_Ioo : ∫ s in S, M_b * |s_lp s * d_lp s| ≤
        ∫ s in Ioo 0 T₁, M_b * |s_lp s * d_lp s| :=
      setIntegral_mono_set (habs_int.const_mul M_b)
        (Eventually.of_forall fun _ ↦ mul_nonneg hMb_nn (abs_nonneg _)) hS_sub.eventuallySubset
    calc |∫ s in S, (Φ (u_seq m s i) - Φ (u_lim s i))|
        = ‖∫ s in S, (Φ (u_seq m s i) - Φ (u_lim s i))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in S, ‖Φ (u_seq m s i) - Φ (u_lim s i)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in S, M_b * |s_lp s * d_lp s| := hmono_S
      _ ≤ ∫ s in Ioo 0 T₁, M_b * |s_lp s * d_lp s| := hmono_Ioo
      _ = M_b * ∫ s in Ioo 0 T₁, |s_lp s * d_lp s| := integral_const_mul _ _
      _ ≤ M_b * (‖s_lp‖ * ‖d_lp‖) := mul_le_mul_of_nonneg_left habs_le hMb_nn
      _ ≤ M_b * ((C₁ + C₂) * ‖d_lp‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_lp_norm (norm_nonneg _)) hMb_nn
      _ = M_b * (C₁ + C₂) * (eLpNorm (fun s ↦
          TauCeti.Wkp.value 4 (u_seq m s i) - TauCeti.Wkp.value 4 (u_lim s i)) 2 μ).toReal := by
          rw [hd_lp_norm]; ring
  have hrew_seq : ∀ m : ℕ, ∫ s in S, ⟪ksNonlinearityLp hn hn7 hΩ (u_seq m s) j, D.basis b⟫_ℝ =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∫ s in S, Φ (u_seq m s i) := fun m ↦ by
    simp_rw [hinner_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      hΦ_int (u_seq m) i (hseq_sm m i) (hseq_mem m i)]
  have hrew_lim : ∫ s in S, ⟪ksNonlinearityLp hn hn7 hΩ (u_lim s) j, D.basis b⟫_ℝ =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∫ s in S, Φ (u_lim s i) := by
    simp_rw [hinner_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      hΦ_int u_lim i (hlim_sm i) (hlim_mem i)]
  simp_rw [hrew_seq, hrew_lim]
  exact (tendsto_sum_finset Finset.univ fun i _ ↦ hterm_tend i).const_mul (-(1 / 2 : ℝ))

end NonlinearityPassage

end Papers.arxiv_2203_14739

end
end
