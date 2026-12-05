module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.EstEq
public import Papers.arxiv_2204_09787.ValueBound

import Papers.arxiv_2204_09787.Telescope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixing-Policy Marginals and Bridge Identity

This module formalizes the mixing-policy state marginal `mixStateMarg`, the one-step conditional
next-observation joint density `mixStateNextObs`, their measurability and normalization properties,
the backward bridge identity `mixStateNextObs_bridge_ae`, and supporting $L^1$ bridge-kernel and
ENNReal product-integral helpers for `Lemma \ref{regret-transform}` (`appendix.tex:1696-1833`) from
Cai, Yang, and Wang (`arXiv:2204.09787v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.mixStateMarg`: mixing-policy state marginal density at
  step $m$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.mixStateNextObs`: mixing-policy joint density of
  $(\mathbf{s}_m, \mathbf{o}_{m+1})$ under $\mathrm{do}(\mathbf{a}_m = a)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.mixStateNextObs_bridge_ae`: almost-everywhere backward
  bridge-operator representation of `mixStateNextObs`.

## Source correspondence

* `appendix.tex` §G.1 (`Lemma \ref{regret-transform}`, lines 1772–1833).

## Formalization notes

None for this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09787

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal EpisodicPOMDP

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-! ### Bridge-Kernel Bounds and Mixing-Policy Marginals -/

lemma lintegral_abs_bridgeKernelB_le_rt {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A) (o : O) :
    ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2|
      ∂(M.μO.prod M.μO) ≤ ENNReal.ofReal A2.γ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (M.integrable_bridgeKernelB A2 θ h a o).abs
    (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (M.l1_bridgeKernelB_le A2 θ h a o)

lemma lintegral_abs_bridgeKernelB_diff_le {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ θ' : Θ) (h : ℕ) (a : A) (o : O) :
    ∫⁻ p : O × O, ENNReal.ofReal
        |M.bridgeKernelB A2 θ h a o p.1 p.2 - M.bridgeKernelB A2 θ' h a o p.1 p.2|
      ∂(M.μO.prod M.μO) ≤ ENNReal.ofReal (2 * A2.γ) := by
  have hm1 : Measurable (fun p : O × O ↦ ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2|) :=
    (continuous_abs.measurable.comp
      ((M.measurable_bridgeKernelB A2 θ h a).comp (measurable_const.prodMk measurable_id)))
      |>.ennreal_ofReal
  calc _ ≤ ∫⁻ p : O × O, (ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2| +
            ENNReal.ofReal |M.bridgeKernelB A2 θ' h a o p.1 p.2|) ∂(M.μO.prod M.μO) :=
          lintegral_mono fun _ ↦ (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans_eq
            (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
    _ = (∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ h a o p.1 p.2| ∂(M.μO.prod M.μO)) +
          ∫⁻ p : O × O, ENNReal.ofReal |M.bridgeKernelB A2 θ' h a o p.1 p.2|
            ∂(M.μO.prod M.μO) := lintegral_add_left hm1 _
    _ ≤ ENNReal.ofReal A2.γ + ENNReal.ofReal A2.γ :=
          add_le_add (M.lintegral_abs_bridgeKernelB_le_rt A2 θ h a o)
            (M.lintegral_abs_bridgeKernelB_le_rt A2 θ' h a o)
    _ = ENNReal.ofReal (2 * A2.γ) := by
          rw [← ENNReal.ofReal_add A2.γ_pos.le A2.γ_pos.le, two_mul]

lemma tsum_pmf_mul_eq_subtype (πBar : MixingPolicy O A) (f : DetPolicy O A → ℝ) :
    ∑' π' : DetPolicy O A, (πBar π').toReal * f π' =
      ∑' π' : πBar.support, (πBar π'.1).toReal * f π'.1 := by
  have hsup : Function.support (fun π' : DetPolicy O A ↦ (πBar π').toReal * f π') ⊆
      πBar.support := fun π' hπ' ↦ by
    by_contra hnot
    have h0 : πBar π' = 0 := by simpa [PMF.mem_support_iff] using hnot
    simp [h0] at hπ'
  exact (tsum_subtype_eq_of_support_subset hsup).symm

lemma tsum_pmf_support_eq_one (πBar : MixingPolicy O A) :
    ∑' π' : πBar.support, πBar π'.1 = 1 := by
  have h1 : ∑' π' : πBar.support, πBar π'.1 = ∑' π' : DetPolicy O A, πBar π' :=
    tsum_subtype_eq_of_support_subset (fun _ h ↦ h)
  rw [h1, πBar.tsum_coe]

lemma lintegral_stateMarginalDet_eq_one [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π' : DetPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) :
    ∫⁻ s, ENNReal.ofReal (M.stateMarginalDet θ π' m s) ∂M.μS = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (M.integrable_stateMarginalDet A1 θ π' hm)
    (ae_of_all _ (M.stateMarginalDet_nonneg A1 θ π' hm)),
    M.integral_stateMarginalDet A1 θ π' hm, ENNReal.ofReal_one]

lemma obsTripleDet_nonneg_rt [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π' : DetPolicy O A)
    {m' : ℕ} (hmH : m' + 2 ≤ M.H) (a a' : A) (x : O × O × O) :
    0 ≤ M.obsTripleDet θ π' (m' + 2) a a' x := by
  rw [M.obsTripleDet_apply]
  exact integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg
    (M.stateMarginalDet_nonneg A1 θ π' (by omega) _) (M.emit_nonneg ..))
    (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (M.trans_nonneg ..) (M.emit_nonneg ..))
      (integral_nonneg fun _ ↦ mul_nonneg (M.trans_nonneg ..) (M.emit_nonneg ..)))

/-- Mixing-policy state marginal density at step `m` under `M.thetaStar`. -/
def mixStateMarg (πBar : MixingPolicy O A) (m : ℕ) (s : S) : ℝ :=
  ∑' π' : DetPolicy O A, (πBar π').toReal * M.stateMarginalDet M.thetaStar π' m s

lemma mixStateMarg_apply (πBar : MixingPolicy O A) (m : ℕ) (s : S) :
    M.mixStateMarg πBar m s =
      ∑' π' : DetPolicy O A, (πBar π').toReal * M.stateMarginalDet M.thetaStar π' m s := by
  rfl

/-- Mixing-policy joint density of `(s_m, o_{m+1})` under `do(a_m = a)` and `M.thetaStar`. -/
def mixStateNextObs (πBar : MixingPolicy O A) (m : ℕ) (a : A) (s : S) (o : O) : ℝ :=
  ∑' π' : DetPolicy O A, (πBar π').toReal * M.stateNextObsDoDet M.thetaStar π' m a s o

lemma mixStateNextObs_apply (πBar : MixingPolicy O A) (m : ℕ) (a : A) (s : S) (o : O) :
    M.mixStateNextObs πBar m a s o =
      ∑' π' : DetPolicy O A, (πBar π').toReal * M.stateNextObsDoDet M.thetaStar π' m a s o := by
  rfl

lemma mixStateMarg_nonneg [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) (s : S) : 0 ≤ M.mixStateMarg πBar m s :=
  tsum_nonneg fun π' ↦ mul_nonneg ENNReal.toReal_nonneg
    (M.stateMarginalDet_nonneg A1 M.thetaStar π' hm s)

private lemma summable_mixStateMarg [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) (s : S) :
    Summable (fun π' : DetPolicy O A ↦
      (πBar π').toReal * M.stateMarginalDet M.thetaStar π' m s) := by
  have hle : ∀ π' : DetPolicy O A, M.stateMarginalDet M.thetaStar π' m s ≤
      ∑ i : Fin ds, A1.ψ i s := fun π' ↦ by
    obtain ⟨κ, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ :=
      mem_convexHull_iff_exists_fintype.mp (M.stateMarginalDet_mem_convexHull A1 M.thetaStar π' hm)
    have hx := congrFun hz_eq.symm s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx; rw [hx]
    exact (Finset.sum_le_sum fun k _ ↦ by
      obtain ⟨i, hi⟩ := hz_mem k
      exact mul_le_mul_of_nonneg_left
        (hi ▸ Finset.single_le_sum (fun j _ ↦ A1.ψ_nonneg j s) (Finset.mem_univ i)) (hw_nn k))
      |>.trans_eq (by rw [← Finset.sum_mul, hw_sum, one_mul])
  exact Summable.of_nonneg_of_le
    (fun π' ↦ mul_nonneg ENNReal.toReal_nonneg (M.stateMarginalDet_nonneg A1 M.thetaStar π' hm s))
    (fun π' ↦ mul_le_mul_of_nonneg_left (hle π') ENNReal.toReal_nonneg)
    ((ENNReal.summable_toReal (by rw [πBar.tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)

lemma mixStateNextObs_eq_mul (πBar : MixingPolicy O A)
    (m : ℕ) (a : A) (s : S) (o : O) :
    M.mixStateNextObs πBar m a s o =
      M.mixStateMarg πBar m s * M.obsGivenPrevState M.thetaStar m a s o := by
  dsimp only [mixStateNextObs, mixStateMarg]
  simp_rw [M.stateNextObsDoDet_apply, ← M.obsGivenPrevState_apply, ← mul_assoc]
  exact tsum_mul_right

lemma mixStateNextObs_nonneg [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) (a : A) (s : S) (o : O) :
    0 ≤ M.mixStateNextObs πBar m a s o := by
  rw [M.mixStateNextObs_eq_mul]
  exact mul_nonneg (M.mixStateMarg_nonneg A1 πBar hm s) (M.obsGivenPrevState_nonneg ..)

lemma measurable_mixStateMarg [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) : Measurable (M.mixStateMarg πBar m) := by
  have hc : Countable πBar.support := πBar.support_countable.to_subtype
  rw [show M.mixStateMarg πBar m = fun s ↦ (∑' π' : πBar.support, ENNReal.ofReal
      ((πBar π'.1).toReal * M.stateMarginalDet M.thetaStar π'.1 m s)).toReal from funext fun s ↦ by
    dsimp only [mixStateMarg]
    rw [tsum_pmf_mul_eq_subtype, ← ENNReal.ofReal_tsum_of_nonneg
        (fun π' : πBar.support ↦ mul_nonneg ENNReal.toReal_nonneg
          (M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 hm s))
        ((M.summable_mixStateMarg A1 πBar hm s).subtype (· ∈ πBar.support)),
      ENNReal.toReal_ofReal (tsum_nonneg fun π' : πBar.support ↦ mul_nonneg ENNReal.toReal_nonneg
        (M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 hm s))]]
  exact ENNReal.measurable_toReal.comp (Measurable.tsum fun π' ↦
    ((M.measurable_stateMarginalDet M.thetaStar π'.1 m).const_mul _).ennreal_ofReal)

lemma integrable_mixStateMarg [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) :
    Integrable (M.mixStateMarg πBar m) M.μS ∧ ∫ s, M.mixStateMarg πBar m s ∂M.μS = 1 := by
  have hc : Countable πBar.support := πBar.support_countable.to_subtype
  let F : πBar.support → S → ℝ := fun π' s ↦
    (πBar π'.1).toReal * M.stateMarginalDet M.thetaStar π'.1 m s
  have hF_norm : ∀ π' : πBar.support, ∫⁻ s, ‖F π' s‖ₑ ∂M.μS = πBar π'.1 := fun π' ↦ by
    rw [show (fun s ↦ ‖F π' s‖ₑ) = fun s ↦
          πBar π'.1 * ENNReal.ofReal (M.stateMarginalDet M.thetaStar π'.1 m s) from
          funext fun s ↦ by
        dsimp only [F]; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg (M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 hm s),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top πBar π'.1)],
      lintegral_const_mul' _ _ (PMF.apply_ne_top πBar π'.1),
      M.lintegral_stateMarginalDet_eq_one A1 M.thetaStar π'.1 hm, mul_one]
  have hlint_eq : ∫⁻ s, ENNReal.ofReal (M.mixStateMarg πBar m s) ∂M.μS = 1 := by
    have hpt : ∀ s, ENNReal.ofReal (M.mixStateMarg πBar m s) = ∑' π' : πBar.support, ‖F π' s‖ₑ :=
      fun s ↦ by
        dsimp only [mixStateMarg, F]
        rw [tsum_pmf_mul_eq_subtype, ENNReal.ofReal_tsum_of_nonneg
          (fun π' : πBar.support ↦ mul_nonneg ENNReal.toReal_nonneg
            (M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 hm s))
          ((M.summable_mixStateMarg A1 πBar hm s).subtype (· ∈ πBar.support))]
        exact tsum_congr fun π' ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
            (M.stateMarginalDet_nonneg A1 M.thetaStar π'.1 hm s))]
    simp_rw [hpt]
    rw [lintegral_tsum fun π' : πBar.support ↦ (show Measurable (F π') from
      (M.measurable_stateMarginalDet M.thetaStar π'.1 m).const_mul _).aestronglyMeasurable.eNorm]
    simp_rw [hF_norm]; exact tsum_pmf_support_eq_one πBar
  have hint := integrable_of_lintegral_lt_top
    (M.measurable_mixStateMarg A1 πBar hm).aestronglyMeasurable
    (M.mixStateMarg_nonneg A1 πBar hm) (hlint_eq.symm ▸ ENNReal.one_lt_top)
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (M.mixStateMarg_nonneg A1 πBar hm))
  exact ⟨hint, by rwa [hlint_eq, ENNReal.ofReal_eq_one] at hof⟩

lemma measurable_mixStateNextObs [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) (a : A) :
    Measurable (fun p : S × O ↦ M.mixStateNextObs πBar m a p.1 p.2) := by
  rw [show (fun p : S × O ↦ M.mixStateNextObs πBar m a p.1 p.2) = fun p ↦
      M.mixStateMarg πBar m p.1 * M.obsGivenPrevState M.thetaStar m a p.1 p.2 from
    funext fun p ↦ M.mixStateNextObs_eq_mul ..]
  exact ((M.measurable_mixStateMarg A1 πBar hm).comp measurable_fst).mul
    (M.measurable_obsGivenPrevState M.thetaStar m a)

lemma lintegral_mixStateNextObs [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (πBar : MixingPolicy O A)
    {m : ℕ} (hm : m ≤ M.H + 1) (a : A) :
    ∫⁻ p : S × O, ENNReal.ofReal (M.mixStateNextObs πBar m a p.1 p.2) ∂(M.μS.prod M.μO) = 1 := by
  rw [MeasureTheory.lintegral_prod _
    ((M.measurable_mixStateNextObs A1 πBar hm a).ennreal_ofReal).aemeasurable]
  simp_rw [fun s : S ↦ show ∫⁻ o : O, ENNReal.ofReal (M.mixStateNextObs πBar m a s o) ∂M.μO =
      ENNReal.ofReal (M.mixStateMarg πBar m s) by
    simp_rw [M.mixStateNextObs_eq_mul πBar m a s]
    exact lintegral_ofReal_mul_eq_of_one (M.mixStateMarg_nonneg A1 πBar hm s)
      (M.lintegral_obsGivenPrevState ..)]
  obtain ⟨hint, h1⟩ := M.integrable_mixStateMarg A1 πBar hm
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (M.mixStateMarg_nonneg A1 πBar hm)), h1, ENNReal.ofReal_one]

lemma mixStateNextObs_bridge_ae [Finite A] [MeasurableSingletonClass A]
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (πBar : MixingPolicy O A) {m' : ℕ} (hmH : m' + 2 ≤ M.H) (a : A) :
    ∀ᵐ s ∂M.μS, ∀ᵐ o ∂M.μO,
      M.mixStateNextObs πBar (m' + 1) a s o =
        ∫ o' : O, A2.Z M.thetaStar (m' + 1) s o' *
          M.emissionFun M.thetaStar (m' + 1)
            (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' o) o' ∂M.μO := by
  have hm_num := M.measurable_mixStateNextObs A1 πBar (m := m' + 1) (by omega) a
  have hint_num : Integrable (fun p : S × O ↦ M.mixStateNextObs πBar (m' + 1) a p.1 p.2)
      (M.μS.prod M.μO) := integrable_of_lintegral_lt_top hm_num.aestronglyMeasurable
    (fun p ↦ M.mixStateNextObs_nonneg A1 πBar (by omega) a p.1 p.2)
    (by rw [M.lintegral_mixStateNextObs A1 πBar (by omega) a]; exact ENNReal.one_lt_top)
  have hm_em : Measurable (fun p : O × O ↦ M.emissionFun M.thetaStar (m' + 1)
      (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' p.2) p.1) := by
    rw [show (fun p : O × O ↦ M.emissionFun M.thetaStar (m' + 1)
          (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' p.2) p.1) = fun p ↦ ∫ s',
          M.emitDensity M.thetaStar (m' + 1) p.1 s' *
            M.mixStateNextObs πBar (m' + 1) a s' p.2 ∂M.μS from
        funext fun _ ↦ M.emissionFun_apply ..]
    exact (((M.measurable_emit M.thetaStar (m' + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm_num.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hm_rhs : Measurable (fun p : S × O ↦ ∫ o', A2.Z M.thetaStar (m' + 1) p.1 o' *
      M.emissionFun M.thetaStar (m' + 1)
        (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' p.2) o' ∂M.μO) :=
    (((A2.measurable_Z M.thetaStar (m' + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm_em.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hae_o_s : ∀ᵐ o ∂M.μO, ∀ᵐ s ∂M.μS, M.mixStateNextObs πBar (m' + 1) a s o =
      ∫ o', A2.Z M.thetaStar (m' + 1) s o' * M.emissionFun M.thetaStar (m' + 1)
        (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' o) o' ∂M.μO := by
    filter_upwards [hint_num.prod_left_ae] with o ho_int
    let den : ℝ := ∫ s', M.mixStateNextObs πBar (m' + 1) a s' o ∂M.μS
    by_cases hden : den = 0
    · have hae0 : (fun s ↦ M.mixStateNextObs πBar (m' + 1) a s o) =ᵐ[M.μS] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun s ↦ M.mixStateNextObs_nonneg A1 πBar (by omega) a s o) ho_int).mp hden
      have hem0 : ∀ o', M.emissionFun M.thetaStar (m' + 1)
          (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' o) o' = 0 := fun o' ↦ by
        rw [M.emissionFun_apply]
        exact integral_eq_zero_of_ae (hae0.mono fun _ h ↦ by simp [h])
      exact hae0.mono fun s hs ↦ by simp only [hem0, mul_zero, integral_zero]; exact hs
    · have h1 := A1.backward_mem_hull
      rw [M.backwardStateDensitySet_def] at h1
      obtain ⟨g, hg_hull, hg_ae⟩ :=
        h1 _ ⟨m' + 1, M.thetaStar, o, a, πBar, by omega, by omega, rfl⟩
      have hg_span : g ∈ Submodule.span ℝ (Set.range A1.ψ) :=
        convexHull_min (fun _ hx ↦ Submodule.subset_span hx)
          (Submodule.span ℝ (Set.range A1.ψ)).convex hg_hull
      have hscale : (fun s ↦ M.mixStateNextObs πBar (m' + 1) a s o) =
          den • M.condStateFutureMix M.thetaStar πBar (m' + 1) o a := by
        ext s; simp only [Pi.smul_apply, smul_eq_mul, M.condStateFutureMix_def]
        change M.mixStateNextObs πBar (m' + 1) a s o =
          den * (if den = 0 then M.initDensity s else M.mixStateNextObs πBar (m' + 1) a s o / den)
        simp only [hden, ↓reduceIte]; exact (mul_div_cancel₀ _ hden).symm
      have hmix_ae : (fun s ↦ M.mixStateNextObs πBar (m' + 1) a s o) =ᵐ[M.μS] den • g := by
        rw [hscale]
        exact hg_ae.mono fun s hs ↦ by simp only [Pi.smul_apply, hs]
      have hem_eq : ∀ o', M.emissionFun M.thetaStar (m' + 1)
          (fun s' ↦ M.mixStateNextObs πBar (m' + 1) a s' o) o' =
          M.emissionFun M.thetaStar (m' + 1) (den • g) o' := fun o' ↦ by
        rw [M.emissionFun_apply, M.emissionFun_apply]
        exact integral_congr_ae (hmix_ae.mono fun s' hs' ↦
          congrArg (fun v ↦ M.emitDensity M.thetaStar (m' + 1) o' s' * v) hs')
      filter_upwards [hmix_ae] with s hs
      simp only [hem_eq]
      exact hs.trans (A2.left_inv_on_span M.thetaStar (m' + 1) (by omega) (by omega) _
        (Submodule.smul_mem _ den hg_span) s).symm
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae <|
    (Measure.ae_prod_iff_ae_ae (measurable_swap (measurableSet_eq_fun hm_num hm_rhs))).mpr hae_o_s)

lemma ofReal_integral_mul_integral_rt {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α → ℝ} {g : α → β → ℝ} (hf_m : Measurable f) (hf_nn : ∀ a, 0 ≤ f a)
    (hg_m : Measurable (Function.uncurry g)) (hg_nn : ∀ a b, 0 ≤ g a b)
    (hfin : ∫⁻ a, ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν ∂μ < ∞) :
    ENNReal.ofReal (∫ a, f a * ∫ b, g a b ∂ν ∂μ) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν ∂μ := by
  have hm_fg : Measurable (fun p : α × β ↦ ENNReal.ofReal (f p.1 * g p.1 p.2)) :=
    ((hf_m.comp measurable_fst).mul hg_m).ennreal_ofReal
  have hae_eq : (fun a ↦ ENNReal.ofReal (f a * ∫ b, g a b ∂ν)) =ᵐ[μ]
      fun a ↦ ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν := by
    filter_upwards [ae_lt_top hm_fg.lintegral_prod_right' hfin.ne] with a ha
    rcases eq_or_lt_of_le (hf_nn a) with h0 | hpos
    · simp [← h0]
    · have hmg_a : Measurable (fun b ↦ g a b) := hg_m.comp (measurable_const.prodMk measurable_id)
      simp_rw [ENNReal.ofReal_mul hpos.le] at ha ⊢
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at ha ⊢
      have hg_lt : ∫⁻ b, ENNReal.ofReal (g a b) ∂ν < ∞ := by
        rcases ENNReal.mul_lt_top_iff.mp ha with ⟨_, h2⟩ | h0 | h0
        · exact h2
        · exact absurd h0 (ENNReal.ofReal_ne_zero_iff.mpr hpos)
        · simp [h0]
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_lt_top
        hmg_a.aestronglyMeasurable (hg_nn a) hg_lt) (ae_of_all _ (hg_nn a))]
  have hm_out : Measurable (fun a ↦ f a * ∫ b, g a b ∂ν) :=
    hf_m.mul hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hint_out := integrable_of_lintegral_lt_top hm_out.aestronglyMeasurable
    (fun a ↦ mul_nonneg (hf_nn a) (integral_nonneg (hg_nn a))) (by rwa [lintegral_congr_ae hae_eq])
  rw [ofReal_integral_eq_lintegral_ofReal hint_out
    (ae_of_all _ fun a ↦ mul_nonneg (hf_nn a) (integral_nonneg (hg_nn a))),
    lintegral_congr_ae hae_eq]

end EpisodicPOMDP

end Papers.arxiv_2204_09787
