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

public import Papers.arxiv_2204_09787.Trajectory

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# State Marginal Convex Hull Invariance and Telescope of Error (`Lemma \ref{lemma-tel}`)

This module formalizes the uniform prefix mixing policy `prefixMix`, convex-hull invariance for
expectations of functions taking values in the convex hull of a finite function family, state
marginal membership in $\mathrm{conh}(\psi)$ under Assumption 1, and the error-telescoping lemma
(`Lemma \ref{lemma-tel}`) from Cai, Yang, and Wang (`arXiv:2204.09787v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.prefixMix`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.prefixMix_of_pos`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.tsum_prefixMix_mul`: uniform mixing policy
  $\overline{\pi}_k = \mathrm{mixing}\{\pi_0, \dots, \pi_{k-1}\}$ and its expectation identity.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.integral_mem_convexHull_of_mem_convexHull`: convex-hull
  invariance of expectations of measurable slices in $\mathrm{conh}(\psi)$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.stateMarginalDet_mem_convexHull`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.stateMarginalDet_nonneg`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.measurable_stateMarginalDet_of_A1`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.integrable_stateMarginalDet`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.integral_stateMarginalDet`: convex-hull membership
  and density properties of `stateMarginalDet` for `h ≤ M.H + 1` under Assumption 1.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.x_le_two_mul_log_one_add`: elementary bound
  $x \le 2 \log(1 + x)$ on $[0, 1]$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_tel`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_tel_mix`: Telescope of Error
  (`Lemma \ref{lemma-tel}`).

## Source correspondence

* `body.tex` §3.3 (`\eqref{mixpolicy}`) and §4 (`Lemma \ref{lemma-tel}`).
* `appendix.tex` §D.3 (`Section \ref{lemma-telp}`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

/-! ### Prefix Mixing Policy -/

section PrefixMix

variable {O A : Type*} [MeasurableSpace O] [MeasurableSpace A]

/-- Uniform mixing policy $\overline{\pi}_k = \mathrm{mixing}\{\pi_0, \dots, \pi_{k-1}\}$ for
$k \ge 1$ (`\eqref{mixpolicy}`; defaults to $\pi_0$ at $k = 0$). -/
def prefixMix (π : ℕ → DetPolicy O A) (k : ℕ) : MixingPolicy O A :=
  if hk : 0 < k then uniformMixingPolicy hk (fun i : Fin k ↦ π i.1) else (π 0).toMixing

/-- Definitional equation for `EpisodicPOMDP.prefixMix`. -/
theorem prefixMix_def (π : ℕ → DetPolicy O A) (k : ℕ) :
    prefixMix π k =
      if hk : 0 < k then uniformMixingPolicy hk (fun i : Fin k ↦ π i.1) else (π 0).toMixing := by
  rfl

/-- Evaluation of `prefixMix` at positive horizon `0 < k`. -/
@[simp]
theorem prefixMix_of_pos (π : ℕ → DetPolicy O A) {k : ℕ} (hk : 0 < k) :
    prefixMix π k = uniformMixingPolicy hk (fun i : Fin k ↦ π i.1) := by
  simp [prefixMix, hk]

/-- Weighted sum over a uniform mixing policy reduces to the empirical average over its
constituents. -/
theorem tsum_uniformMixingPolicy_mul {k : ℕ} (hk : 0 < k) (πs : Fin k → DetPolicy O A)
    (F : DetPolicy O A → ℝ) :
    ∑' π : DetPolicy O A, (uniformMixingPolicy hk πs π).toReal * F π =
      (k : ℝ)⁻¹ * ∑ i : Fin k, F (πs i) := by
  classical
  have hpmf : ∀ π : DetPolicy O A,
      (uniformMixingPolicy hk πs π).toReal =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ πs i = π), (k : ℝ)⁻¹ := fun π ↦ by
    rw [uniformMixingPolicy_def, PMF.map_apply, tsum_fintype]
    simp only [PMF.ofFintype_apply]
    have hsum_enn : (∑ b : Fin k, if π = πs b then (k : ℝ≥0∞)⁻¹ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ πs i = π), (k : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : πs i = π
      · simp [hi]
      · simp [hi, Ne.symm hi]
    rw [hsum_enn,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hk.ne'))]
    simp [ENNReal.toReal_inv]
  have hsupp : Function.support (fun π : DetPolicy O A ↦
      (uniformMixingPolicy hk πs π).toReal * F π) ⊆
      (Finset.univ.image πs : Set (DetPolicy O A)) := by
    intro π hπ
    by_contra hnot
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ πs i = π) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ heq ↦
        hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩))
    have hzero : (uniformMixingPolicy hk πs π).toReal = 0 := by rw [hpmf, hfilt]; simp
    simp [hzero] at hπ
  rw [tsum_eq_sum (s := Finset.univ.image πs) (fun π hπ ↦ by
    by_contra hne
    exact hπ (hsupp hne))]
  calc ∑ π ∈ Finset.univ.image πs, (uniformMixingPolicy hk πs π).toReal * F π
      = ∑ π ∈ Finset.univ.image πs,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ πs i = π), (k : ℝ)⁻¹ * F (πs i) := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [hpmf, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : Fin k, (k : ℝ)⁻¹ * F (πs i) :=
        Finset.sum_fiberwise_of_maps_to
          (fun i _ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) _
    _ = (k : ℝ)⁻¹ * ∑ i : Fin k, F (πs i) := (Finset.mul_sum _ _ _).symm

/-- Weighted sum over `prefixMix π k` for `0 < k` reduces to the average over `Finset.range k`. -/
theorem tsum_prefixMix_mul (π : ℕ → DetPolicy O A) {k : ℕ} (hk : 0 < k)
    (F : DetPolicy O A → ℝ) :
    ∑' π' : DetPolicy O A, (prefixMix π k π').toReal * F π' =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, F (π j) := by
  rw [prefixMix_of_pos π hk, tsum_uniformMixingPolicy_mul hk,
    Fin.sum_univ_eq_sum_range (fun i ↦ F (π i)) k]

end PrefixMix

/-! ### Convex-Hull Invariance under Expectation -/

section ConvexHullIntegral

/-- Any finite-dimensional subspace `V ≤ (ι → ℝ)` admits a finite subset `t : Finset ι` on which
coordinate evaluation `V →ₗ[ℝ] (t → ℝ)` is injective. -/
private lemma exists_finset_injOn_subspace {ι : Type*} (V : Submodule ℝ (ι → ℝ))
    [FiniteDimensional ℝ V] :
    ∃ t : Finset ι, LinearMap.ker
      ((LinearMap.funLeft ℝ ℝ ((↑) : t → ι)).comp V.subtype) = ⊥ := by
  classical
  let ev : ι → V →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun v ↦ v.1 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_step : ∀ (U : Submodule ℝ V), U ≠ ⊥ → ∃ i : ι, (U ⊓ LinearMap.ker (ev i)) ≠ U := by
    intro U hU
    by_contra hnone
    push Not at hnone
    obtain ⟨v, hvU, hvne⟩ := (Submodule.ne_bot_iff U).mp hU
    apply hvne
    ext i
    have hle : U ≤ LinearMap.ker (ev i) := inf_eq_left.mp (hnone i)
    exact hle hvU
  suffices h : ∀ (n : ℕ) (U : Submodule ℝ V), Module.finrank ℝ U ≤ n →
      ∃ t : Finset ι, (U ⊓ ⨅ i ∈ t, LinearMap.ker (ev i)) = ⊥ by
    obtain ⟨t, ht⟩ := h (Module.finrank ℝ V) ⊤ (le_of_eq (finrank_top ℝ V))
    refine ⟨t, eq_bot_iff.mpr fun v hv ↦ ?_⟩
    have hv_mem : v ∈ (⊤ : Submodule ℝ V) ⊓ ⨅ i ∈ t, LinearMap.ker (ev i) := by
      refine ⟨trivial, ?_⟩
      change v ∈ ⨅ i ∈ t, LinearMap.ker (ev i)
      rw [Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_iInf]
      intro hi
      exact congrFun hv ⟨i, hi⟩
    rwa [ht] at hv_mem
  intro n
  induction n with
  | zero =>
    intro U hU
    refine ⟨∅, ?_⟩
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    simp [hbot]
  | succ m ih =>
    intro U hU
    by_cases hbot : U = ⊥
    · exact ⟨∅, by simp [hbot]⟩
    · obtain ⟨i, hi⟩ := hker_step U hbot
      have hlt : U ⊓ LinearMap.ker (ev i) < U := lt_of_le_of_ne inf_le_left hi
      have hfin : Module.finrank ℝ ↥(U ⊓ LinearMap.ker (ev i)) ≤ m := by
        have hstr : Module.finrank ℝ ↥(U ⊓ LinearMap.ker (ev i)) < Module.finrank ℝ ↥U :=
          Submodule.finrank_strictMono hlt
        omega
      obtain ⟨t, ht⟩ := ih (U ⊓ LinearMap.ker (ev i)) hfin
      refine ⟨insert i t, ?_⟩
      have heq_inf : (U ⊓ ⨅ j ∈ insert i t, LinearMap.ker (ev j)) =
          (U ⊓ LinearMap.ker (ev i)) ⊓ ⨅ j ∈ t, LinearMap.ker (ev j) := by
        rw [Finset.iInf_insert, inf_assoc]
      rw [heq_inf, ht]

/-- Representation of an element of `convexHull ℝ (Set.range f)` as an explicit finite convex
combination of `f`. -/
private lemma mem_convexHull_range_exists_weights {X ι : Type*} [Fintype ι]
    {f : ι → X → ℝ} {g : X → ℝ} (hg : g ∈ convexHull ℝ (Set.range f)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x, g x = ∑ i, w i * f i x := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hg
  obtain ⟨κ, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := hg
  choose idx hidx using hz_mem
  refine ⟨fun i ↦ ∑ k : κ, if idx k = i then w k else 0, ?_, ?_, ?_⟩
  · exact fun i ↦ Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hw_nn k; exact le_rfl]
  · calc ∑ i : ι, ∑ k : κ, (if idx k = i then w k else 0)
        = ∑ k : κ, ∑ i : ι, (if idx k = i then w k else 0) := Finset.sum_comm
      _ = ∑ k : κ, w k := Finset.sum_congr rfl fun k _ ↦ by simp
      _ = 1 := hw_sum
  · intro x
    have hx := congrFun hz_eq.symm x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
    calc ∑ k : κ, w k * z k x
        = ∑ k : κ, w k * f (idx k) x := Finset.sum_congr rfl fun k _ ↦ by rw [hidx k]
      _ = ∑ k : κ, ∑ i : ι, (if idx k = i then w k else 0) * f i x :=
          Finset.sum_congr rfl fun k _ ↦ by simp
      _ = ∑ i : ι, ∑ k : κ, (if idx k = i then w k else 0) * f i x := Finset.sum_comm
      _ = ∑ i : ι, (∑ k : κ, if idx k = i then w k else 0) * f i x :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- Integrating a kernel `K : X → S → ℝ` over a probability measure `μ` preserves membership
in the convex hull of a finite family `ψ : Fin ds → S → ℝ` whenever every coordinate slice
`x ↦ K x s` is measurable. -/
theorem integral_mem_convexHull_of_mem_convexHull
    {X S : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ds : ℕ} (ψ : Fin ds → S → ℝ) {K : X → S → ℝ}
    (hK_mem : ∀ x, K x ∈ convexHull ℝ (Set.range ψ))
    (hK_meas : ∀ s, Measurable (fun x ↦ K x s)) :
    (fun s ↦ ∫ x, K x s ∂μ) ∈ convexHull ℝ (Set.range ψ) := by
  classical
  let V : Submodule ℝ (S → ℝ) := Submodule.span ℝ (Set.range ψ)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  obtain ⟨t, ht⟩ := exists_finset_injOn_subspace V
  let Rmap : V →ₗ[ℝ] (t → ℝ) := (LinearMap.funLeft ℝ ℝ ((↑) : t → S)).comp V.subtype
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Rmap ht
  have hL_eq : ∀ v : V, L (Rmap v) = v := LinearMap.ext_iff.mp hL
  let L_emb : (t → ℝ) →ₗ[ℝ] (S → ℝ) := V.subtype.comp L
  let ψ_t : Fin ds → (t → ℝ) := fun i s ↦ ψ i s.1
  let S_t : Set (t → ℝ) := convexHull ℝ (Set.range ψ_t)
  have hS_t_compact : IsCompact S_t := (Set.finite_range ψ_t).isCompact_convexHull ℝ
  have hS_t_closed : IsClosed S_t := hS_t_compact.isClosed
  have hS_t_convex : Convex ℝ S_t := convex_convexHull ℝ _
  let res : (S → ℝ) →ₗ[ℝ] (t → ℝ) := LinearMap.funLeft ℝ ℝ ((↑) : t → S)
  let g : X → (t → ℝ) := fun x s ↦ K x s.1
  have hg_mem : ∀ x, g x ∈ S_t := fun x ↦ by
    have him : res (K x) ∈ res '' convexHull ℝ (Set.range ψ) := ⟨K x, hK_mem x, rfl⟩
    rw [res.image_convexHull] at him
    have hrange : res '' Set.range ψ = Set.range ψ_t := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨ψ i, ⟨i, rfl⟩, rfl⟩
    rw [hrange] at him
    exact him
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun s ↦ hK_meas s.1
  obtain ⟨C, hC⟩ := hS_t_compact.isBounded.subset_closedBall (0 : t → ℝ)
  have hg_int : Integrable g μ := by
    refine (integrable_const C).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (hg_mem x)
  have hint_mem : (∫ x, g x ∂μ) ∈ S_t :=
    hS_t_convex.integral_mem hS_t_closed (ae_of_all _ hg_mem) hg_int
  have hV_sub : convexHull ℝ (Set.range ψ) ⊆ (V : Set (S → ℝ)) :=
    convexHull_min (fun _ hx ↦ Submodule.subset_span hx) V.convex
  have heval : ∀ s' : S, L_emb (∫ x, g x ∂μ) s' = ∫ x, K x s' ∂μ := fun s' ↦ by
    let φ : (t → ℝ) →L[ℝ] ℝ :=
      ((LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s').comp L_emb).toContinuousLinearMap
    have hcomm := φ.integral_comp_comm hg_int
    have hL_g : ∀ x, L_emb (g x) = K x := fun x ↦ by
      have hxV : K x ∈ V := hV_sub (hK_mem x)
      have hR : Rmap ⟨K x, hxV⟩ = g x := rfl
      exact congrArg Subtype.val (hR ▸ hL_eq ⟨K x, hxV⟩)
    have hlhs : φ (∫ x, g x ∂μ) = L_emb (∫ x, g x ∂μ) s' := rfl
    have hrhs : (fun x ↦ φ (g x)) = fun x ↦ K x s' := funext fun x ↦ by
      change L_emb (g x) s' = K x s'
      rw [hL_g x]
    rw [← hlhs, ← hcomm, hrhs]
  have heq_fn : (fun s' ↦ ∫ x, K x s' ∂μ) = L_emb (∫ x, g x ∂μ) :=
    funext fun s' ↦ (heval s').symm
  rw [heq_fn]
  have him : L_emb (∫ x, g x ∂μ) ∈ L_emb '' S_t := ⟨∫ x, g x ∂μ, hint_mem, rfl⟩
  rw [show L_emb '' S_t = convexHull ℝ (L_emb '' Set.range ψ_t) from
    L_emb.image_convexHull _] at him
  have hrange : L_emb '' Set.range ψ_t = Set.range ψ := by
    ext f
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have hiV : ψ i ∈ V := Submodule.subset_span ⟨i, rfl⟩
      have hR : Rmap ⟨ψ i, hiV⟩ = ψ_t i := rfl
      exact ⟨i, (congrArg Subtype.val (hR ▸ hL_eq ⟨ψ i, hiV⟩)).symm⟩
    · rintro ⟨i, rfl⟩
      have hiV : ψ i ∈ V := Submodule.subset_span ⟨i, rfl⟩
      have hR : Rmap ⟨ψ i, hiV⟩ = ψ_t i := rfl
      exact ⟨ψ_t i, ⟨i, rfl⟩, congrArg Subtype.val (hR ▸ hL_eq ⟨ψ i, hiV⟩)⟩
  rwa [hrange] at him

end ConvexHullIntegral

/-! ### State Marginal Convex-Hull Invariance and Properties -/

section StateMarginals

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- Under Assumption 1, every deterministic state marginal density
$p_{\theta, \pi}(\mathbf{s}_h = \cdot)$ for $h \le H + 1$ belongs to $\mathrm{conh}(\psi)$. -/
theorem stateMarginalDet_mem_convexHull [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π : DetPolicy O A) {h : ℕ}
    (hh : h ≤ M.H + 1) :
    M.stateMarginalDet θ π h ∈ convexHull ℝ (Set.range A1.ψ) := by
  have hmem := A1.forward_mem_hull
  rw [M.forwardStateDensitySet_def] at hmem
  cases h with
  | zero =>
    have heq : M.stateMarginalDet θ π 0 = M.initDensity := funext (M.stateMarginalDet_zero θ π)
    rw [heq]
    exact hmem (Or.inl rfl)
  | succ n =>
    cases n with
    | zero =>
      have heq : M.stateMarginalDet θ π 1 = M.initDensity := funext (M.stateMarginalDet_one θ π)
      rw [heq]
      exact hmem (Or.inl rfl)
    | succ m =>
      have : IsProbabilityMeasure (M.trajMeasure θ π (m + 1)) :=
        M.isProbabilityMeasure_trajMeasure θ π (m + 1)
      let K : Traj S O (m + 1) → S → ℝ := fun τs s' ↦
        M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)
      have hK_mem : ∀ τs, K τs ∈ convexHull ℝ (Set.range A1.ψ) := fun τs ↦
        hmem (Or.inr ⟨m + 1, θ, τs.lastState, π.act (m + 1) τs.toObsHist,
          by omega, by omega, rfl⟩)
      have hK_meas : ∀ s', Measurable (fun τs ↦ K τs s') := fun s' ↦
        measurable_act_choice
          ((π.measurable_act (m + 1)).comp (measurable_traj_toObsHist (m + 1)))
          fun a ↦ (M.measurable_trans θ (m + 1) a).comp
            (measurable_const.prodMk (measurable_traj_lastState m))
      have hint_eq : M.stateMarginalDet θ π (m + 2) =
          fun s' ↦ ∫ τs, K τs s' ∂(M.trajMeasure θ π (m + 1)) := by
        ext s'
        rw [M.stateMarginalDet_succ_succ, M.trajMeasure_def, M.trajMeasureDo_def,
          integral_withDensity_eq_integral_toReal_smul
            (M.measurable_trajJointDensityDo θ π (fun _ ↦ none) (m + 1)).ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun τs ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (M.trajJointDensityDo_nonneg θ π (fun _ ↦ none) τs),
          smul_eq_mul, M.trajJointDensity_def]
      rw [hint_eq]
      exact integral_mem_convexHull_of_mem_convexHull A1.ψ hK_mem hK_meas

/-- Nonnegativity of `M.stateMarginalDet θ π h` for `h ≤ M.H + 1` under Assumption 1. -/
lemma stateMarginalDet_nonneg [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π : DetPolicy O A) {h : ℕ}
    (hh : h ≤ M.H + 1) (s : S) : 0 ≤ M.stateMarginalDet θ π h s := by
  obtain ⟨c, hc_nn, _, hc_eq⟩ :=
    mem_convexHull_range_exists_weights (M.stateMarginalDet_mem_convexHull A1 θ π hh)
  rw [hc_eq s]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_nn i) (A1.ψ_nonneg i s)

/-- Measurability of `M.stateMarginalDet θ π h` for `h ≤ M.H + 1` from Assumption 1. -/
lemma measurable_stateMarginalDet_of_A1 [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π : DetPolicy O A) {h : ℕ}
    (hh : h ≤ M.H + 1) : Measurable (M.stateMarginalDet θ π h) := by
  obtain ⟨c, _, _, hc_eq⟩ :=
    mem_convexHull_range_exists_weights (M.stateMarginalDet_mem_convexHull A1 θ π hh)
  rw [show M.stateMarginalDet θ π h = fun s ↦ ∑ i, c i * A1.ψ i s from funext hc_eq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (A1.measurable_ψ i).const_mul (c i)

/-- Integrability of `M.stateMarginalDet θ π h` with respect to `M.μS` for `h ≤ M.H + 1`. -/
lemma integrable_stateMarginalDet [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π : DetPolicy O A) {h : ℕ}
    (hh : h ≤ M.H + 1) : Integrable (M.stateMarginalDet θ π h) M.μS := by
  obtain ⟨c, _, _, hc_eq⟩ :=
    mem_convexHull_range_exists_weights (M.stateMarginalDet_mem_convexHull A1 θ π hh)
  rw [show M.stateMarginalDet θ π h = fun s ↦ ∑ i, c i * A1.ψ i s from funext hc_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_of_integral_eq_one (A1.ψ_integral i)).const_mul (c i)

/-- Normalization $\int_{\mathcal{S}} p_{\theta, \pi}(\mathbf{s}_h = s)\,d\mu_{\mathcal{S}}(s)
= 1$ for $h \le H + 1$ under Assumption 1. -/
lemma integral_stateMarginalDet [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) (π : DetPolicy O A) {h : ℕ}
    (hh : h ≤ M.H + 1) : ∫ s, M.stateMarginalDet θ π h s ∂M.μS = 1 := by
  obtain ⟨c, _, hc_sum, hc_eq⟩ :=
    mem_convexHull_range_exists_weights (M.stateMarginalDet_mem_convexHull A1 θ π hh)
  simp_rw [hc_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_of_integral_eq_one (A1.ψ_integral i)).const_mul (c i)]
  simp_rw [integral_const_mul, A1.ψ_integral, mul_one]
  exact hc_sum

end StateMarginals

/-! ### Elementary Logarithm Bound and `Lemma \ref{lemma-tel}` -/

section TelescopeLemma

/-- Elementary inequality $x \le 2 \log(1 + x)$ for $x \in [0, 1]$ (`appendix.tex:1143`). -/
theorem x_le_two_mul_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ 2 * Real.log (1 + x) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2 : ℝ) := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2 : ℝ)
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  have hcomb : (1 - x) • (0 : ℝ) + x • (1 / 2 : ℝ) = x / 2 := by
    simp only [smul_eq_mul]
    ring
  have hexp_le : Real.exp (x / 2) ≤ 1 + x := by
    rw [← hcomb]
    refine hconv.trans ?_
    simp only [smul_eq_mul, Real.exp_zero, mul_one]
    nlinarith
  have hlog : x / 2 ≤ Real.log (1 + x) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hexp_le
  linarith

private lemma sum_Icc_sub_prev (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (a + 1) b, (f k - f (k - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    simp only [Nat.add_sub_cancel]
    ring

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-- **Telescope of Error** (`Lemma \ref{lemma-tel}`, `body.tex:604-612`,
`appendix.tex:1071-1176`): elliptic-potential telescoping bound comparing the errors along the
executed policies $\pi_1, \dots, \pi_K$ against the maximum prefix-averaged error over
$k \in [K]$. -/
theorem lemma_tel [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) {K : ℕ} (hK : 0 < K) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.H) {γ : ℝ} (hγ : 0 ≤ γ) (π : ℕ → DetPolicy O A)
    (e : ℕ → S → ℝ)
    (he_meas : ∀ k ∈ Finset.Icc 1 K, Measurable (e k))
    (he_nn : ∀ k ∈ Finset.Icc 1 K, ∀ s, 0 ≤ e k s)
    (he_bdd : ∀ k ∈ Finset.Icc 1 K, ∀ s, e k s ≤ 2 * γ * (M.H : ℝ)) :
    ∑ k ∈ Finset.Icc 1 K, ∫ s, M.stateMarginalDet θ (π k) (h - 1) s * e k s ∂M.μS ≤
      4 * γ * (ds : ℝ) * (M.H : ℝ) +
        2 * (ds : ℝ) * Real.log (K : ℝ) *
          Finset.sup' (Finset.Icc 1 K) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
            (fun k ↦ ∑ j ∈ Finset.range k,
              ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS) := by
  classical
  have hc_ex : ∀ j : ℕ, ∃ c : Fin ds → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
      ∀ s, M.stateMarginalDet θ (π j) (h - 1) s = ∑ i, c i * A1.ψ i s := fun j ↦
    mem_convexHull_range_exists_weights (M.stateMarginalDet_mem_convexHull A1 θ (π j) (by omega))
  choose c hc_nn hc_sum hc_eq using hc_ex
  let b : ℕ → Fin ds → ℝ := fun k i ↦ ∫ s, A1.ψ i s * e k s ∂M.μS
  have hint_ψe : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin ds,
      Integrable (fun s ↦ A1.ψ i s * e k s) M.μS := fun k hk i ↦ by
    refine ((integrable_of_integral_eq_one (A1.ψ_integral i)).norm.const_mul
      (2 * γ * (M.H : ℝ))).mono'
      (((A1.measurable_ψ i).mul (he_meas k hk)).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (A1.ψ_nonneg i s),
      abs_of_nonneg (he_nn k hk s), Real.norm_eq_abs, abs_of_nonneg (A1.ψ_nonneg i s), mul_comm]
    exact mul_le_mul_of_nonneg_right (he_bdd k hk s) (A1.ψ_nonneg i s)
  have hb_nn : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin ds, 0 ≤ b k i := fun k hk i ↦
    integral_nonneg fun s ↦ mul_nonneg (A1.ψ_nonneg i s) (he_nn k hk s)
  have hb_le : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin ds, b k i ≤ 2 * γ * (M.H : ℝ) := fun k hk i ↦ by
    calc b k i
        ≤ ∫ s, A1.ψ i s * (2 * γ * (M.H : ℝ)) ∂M.μS :=
          integral_mono (hint_ψe k hk i)
            ((integrable_of_integral_eq_one (A1.ψ_integral i)).mul_const _)
            (fun s ↦ mul_le_mul_of_nonneg_left (he_bdd k hk s) (A1.ψ_nonneg i s))
      _ = (∫ s, A1.ψ i s ∂M.μS) * (2 * γ * (M.H : ℝ)) := integral_mul_const _ _
      _ = 2 * γ * (M.H : ℝ) := by rw [A1.ψ_integral i, one_mul]
  have hint_eq : ∀ (j : ℕ) (k : ℕ), k ∈ Finset.Icc 1 K →
      ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS =
        ∑ i : Fin ds, b k i * c j i := fun j k hk ↦ by
    have hfun : ∀ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s =
        ∑ i : Fin ds, c j i * (A1.ψ i s * e k s) := fun s ↦ by
      rw [hc_eq j s, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hfun]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hint_ψe k hk i).const_mul (c j i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  let Mstar : ℝ := Finset.sup' (Finset.Icc 1 K) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
    (fun k ↦ ∑ j ∈ Finset.range k, ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS)
  have hMstar_nn : 0 ≤ Mstar := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.range k,
      ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS) h1)
    exact Finset.sum_nonneg fun j _ ↦ integral_nonneg fun s ↦
      mul_nonneg (M.stateMarginalDet_nonneg A1 θ (π j) (by omega) s) (he_nn 1 h1 s)
  have hMstar_bound : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin ds,
      b k i * ∑ j ∈ Finset.range k, c j i ≤ Mstar := fun k hk i ↦ by
    calc b k i * ∑ j ∈ Finset.range k, c j i
        = ∑ j ∈ Finset.range k, b k i * c j i := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range k, ∑ l : Fin ds, b k l * c j l :=
          Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
            (fun l _ ↦ mul_nonneg (hb_nn k hk l) (hc_nn j l)) (Finset.mem_univ i)
      _ = ∑ j ∈ Finset.range k, ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS :=
          Finset.sum_congr rfl fun j _ ↦ (hint_eq j k hk).symm
      _ ≤ Mstar := Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.range k,
          ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS) hk
  let S_i : Fin ds → ℕ → ℝ := fun i m ↦ ∑ j ∈ Finset.Icc 1 m, c j i
  have hS_nonneg : ∀ i m, 0 ≤ S_i i m := fun i m ↦
    Finset.sum_nonneg fun j _ ↦ hc_nn j i
  have hS_mono : ∀ i {m n : ℕ}, m ≤ n → S_i i m ≤ S_i i n := fun i _ _ hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun j _ _ ↦ hc_nn j i
  have hc_le_one : ∀ j i, c j i ≤ 1 := fun j i ↦ by
    simpa only [hc_sum j] using
      Finset.single_le_sum (fun l _ ↦ hc_nn j l) (Finset.mem_univ i)
  have hS_le_cast : ∀ i m, S_i i m ≤ (m : ℝ) := fun i m ↦ by
    calc S_i i m
        ≤ ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hc_le_one j i
      _ = ((Finset.Icc 1 m).card : ℝ) := by simp
      _ = (m : ℝ) := by rw [Nat.card_Icc]; simp
  let F : Fin ds → Finset ℕ := fun i ↦
    (Finset.Icc 1 K).filter (fun m ↦ 1 ≤ S_i i m ∨ m = K)
  have hF_nonempty : ∀ i, (F i).Nonempty := fun i ↦
    ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK, le_rfl⟩, Or.inr rfl⟩⟩
  let k0 : Fin ds → ℕ := fun i ↦ (F i).min' (hF_nonempty i)
  have hk0_mem : ∀ i, k0 i ∈ Finset.Icc 1 K := fun i ↦
    (Finset.mem_filter.mp ((F i).min'_mem (hF_nonempty i))).1
  have hk0_cond : ∀ i, 1 ≤ S_i i (k0 i) ∨ k0 i = K := fun i ↦
    (Finset.mem_filter.mp ((F i).min'_mem (hF_nonempty i))).2
  have hk0_1 : ∀ i, 1 ≤ k0 i := fun i ↦ (Finset.mem_Icc.mp (hk0_mem i)).1
  have hk0_K : ∀ i, k0 i ≤ K := fun i ↦ (Finset.mem_Icc.mp (hk0_mem i)).2
  have hS_prev_le : ∀ i, S_i i (k0 i - 1) ≤ 1 := fun i ↦ by
    by_cases h1 : k0 i = 1
    · simp [S_i, h1]
    · have hk1 := hk0_1 i
      have hkK := hk0_K i
      have hmem_Icc : k0 i - 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hnot : k0 i - 1 ∉ F i := fun hmem ↦ by
        have hmin := (F i).min'_le _ hmem
        change k0 i ≤ k0 i - 1 at hmin
        omega
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact (hnot hmem_Icc).1.le
  have hS_step : ∀ (i : Fin ds) {m : ℕ}, 1 ≤ m → S_i i m = S_i i (m - 1) + c m i := by
    intro i m hm
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    dsimp only [S_i]
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  have hpart1 : ∀ i : Fin ds,
      ∑ k ∈ Finset.Icc 1 (k0 i), b k i * c k i ≤ 4 * γ * (M.H : ℝ) := fun i ↦ by
    have hIcc_sub : Finset.Icc 1 (k0 i) ⊆ Finset.Icc 1 K :=
      Finset.Icc_subset_Icc_right (hk0_K i)
    calc ∑ k ∈ Finset.Icc 1 (k0 i), b k i * c k i
        ≤ ∑ k ∈ Finset.Icc 1 (k0 i), (2 * γ * (M.H : ℝ)) * c k i :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (hb_le k (hIcc_sub hk) i) (hc_nn k i)
      _ = (2 * γ * (M.H : ℝ)) * S_i i (k0 i) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * γ * (M.H : ℝ)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hS_step i (hk0_1 i)]
          linarith [hS_prev_le i, hc_le_one (k0 i) i]
      _ = 4 * γ * (M.H : ℝ) := by ring
  have hpart2 : ∀ i : Fin ds,
      ∑ k ∈ Finset.Icc (k0 i + 1) K, b k i * c k i ≤ 2 * Real.log (K : ℝ) * Mstar := fun i ↦ by
    by_cases hk0_eq : k0 i = K
    · have hemp : Finset.Icc (k0 i + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.log_natCast_nonneg K)) hMstar_nn
    · have hk0_lt : k0 i < K := lt_of_le_of_ne (hk0_K i) hk0_eq
      have hS_k0_ge : 1 ≤ S_i i (k0 i) := (hk0_cond i).resolve_right hk0_eq
      have hterm : ∀ k ∈ Finset.Icc (k0 i + 1) K,
          b k i * c k i ≤
            Mstar * (2 * Real.log (S_i i k) - 2 * Real.log (S_i i (k - 1))) := fun k hk ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
        have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by have := hk0_1 i; omega, hk_hi⟩
        have hS_prev_ge : 1 ≤ S_i i (k - 1) :=
          le_trans hS_k0_ge (hS_mono i (by omega))
        have hS_prev_pos : 0 < S_i i (k - 1) := lt_of_lt_of_le zero_lt_one hS_prev_ge
        have hS_prev_le_range : S_i i (k - 1) ≤ ∑ j ∈ Finset.range k, c j i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hc_nn j i)
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        have hb_mul_prev : b k i * S_i i (k - 1) ≤ Mstar := by
          calc b k i * S_i i (k - 1)
              ≤ b k i * ∑ j ∈ Finset.range k, c j i :=
                mul_le_mul_of_nonneg_left hS_prev_le_range (hb_nn k hk_mem i)
            _ ≤ Mstar := hMstar_bound k hk_mem i
        have hb_le_div : b k i ≤ Mstar / S_i i (k - 1) :=
          (le_div_iff₀ hS_prev_pos).mpr hb_mul_prev
        have hratio_nn : 0 ≤ c k i / S_i i (k - 1) :=
          div_nonneg (hc_nn k i) hS_prev_pos.le
        have hratio_le : c k i / S_i i (k - 1) ≤ 1 :=
          (div_le_one hS_prev_pos).mpr ((hc_le_one k i).trans hS_prev_ge)
        have hlog_step : c k i / S_i i (k - 1) ≤
            2 * Real.log (S_i i k) - 2 * Real.log (S_i i (k - 1)) := by
          have hS_k_pos : 0 < S_i i k :=
            lt_of_lt_of_le hS_prev_pos (hS_mono i (by omega))
          have h1add : 1 + c k i / S_i i (k - 1) = S_i i k / S_i i (k - 1) := by
            have hstep := hS_step i (m := k) (by have hk01 := hk0_1 i; omega)
            rw [hstep]
            field_simp [hS_prev_pos.ne']
          calc c k i / S_i i (k - 1)
              ≤ 2 * Real.log (1 + c k i / S_i i (k - 1)) :=
                x_le_two_mul_log_one_add hratio_nn hratio_le
            _ = 2 * Real.log (S_i i k / S_i i (k - 1)) := by rw [h1add]
            _ = 2 * Real.log (S_i i k) - 2 * Real.log (S_i i (k - 1)) := by
                rw [Real.log_div hS_k_pos.ne' hS_prev_pos.ne']
                ring
        calc b k i * c k i
            ≤ (Mstar / S_i i (k - 1)) * c k i :=
              mul_le_mul_of_nonneg_right hb_le_div (hc_nn k i)
          _ = Mstar * (c k i / S_i i (k - 1)) := by ring
          _ ≤ Mstar * (2 * Real.log (S_i i k) - 2 * Real.log (S_i i (k - 1))) :=
              mul_le_mul_of_nonneg_left hlog_step hMstar_nn
      have hS_K_pos : 0 < S_i i K :=
        lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hS_k0_ge) (hS_mono i (hk0_K i))
      calc ∑ k ∈ Finset.Icc (k0 i + 1) K, b k i * c k i
          ≤ ∑ k ∈ Finset.Icc (k0 i + 1) K,
              Mstar * (2 * Real.log (S_i i k) - 2 * Real.log (S_i i (k - 1))) :=
            Finset.sum_le_sum hterm
        _ = Mstar * ∑ k ∈ Finset.Icc (k0 i + 1) K,
              (2 * Real.log (S_i i k) - 2 * Real.log (S_i i (k - 1))) :=
            (Finset.mul_sum _ _ _).symm
        _ = Mstar * (2 * Real.log (S_i i K) - 2 * Real.log (S_i i (k0 i))) := by
            rw [sum_Icc_sub_prev (k0 i) K (hk0_K i) (fun m ↦ 2 * Real.log (S_i i m))]
        _ ≤ Mstar * (2 * Real.log (K : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hMstar_nn
            have h1 : Real.log (S_i i K) ≤ Real.log (K : ℝ) :=
              Real.log_le_log hS_K_pos (hS_le_cast i K)
            have h2 : 0 ≤ Real.log (S_i i (k0 i)) := Real.log_nonneg hS_k0_ge
            linarith
        _ = 2 * Real.log (K : ℝ) * Mstar := by ring
  have hsplit_sum : ∀ i : Fin ds,
      ∑ k ∈ Finset.Icc 1 K, b k i * c k i =
        (∑ k ∈ Finset.Icc 1 (k0 i), b k i * c k i) +
          ∑ k ∈ Finset.Icc (k0 i + 1) K, b k i * c k i := fun i ↦ by
    have hunion : Finset.Icc 1 K = Finset.Icc 1 (k0 i) ∪ Finset.Icc (k0 i + 1) K := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      have hk1 := hk0_1 i
      have hkK := hk0_K i
      omega
    have hdisj : Disjoint (Finset.Icc 1 (k0 i)) (Finset.Icc (k0 i + 1) K) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hdisj]
  calc ∑ k ∈ Finset.Icc 1 K, ∫ s, M.stateMarginalDet θ (π k) (h - 1) s * e k s ∂M.μS
      = ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin ds, b k i * c k i :=
        Finset.sum_congr rfl fun k hk ↦ hint_eq k k hk
    _ = ∑ i : Fin ds, ∑ k ∈ Finset.Icc 1 K, b k i * c k i := Finset.sum_comm
    _ = ∑ i : Fin ds,
          ((∑ k ∈ Finset.Icc 1 (k0 i), b k i * c k i) +
            ∑ k ∈ Finset.Icc (k0 i + 1) K, b k i * c k i) :=
        Finset.sum_congr rfl fun i _ ↦ hsplit_sum i
    _ ≤ ∑ i : Fin ds, (4 * γ * (M.H : ℝ) + 2 * Real.log (K : ℝ) * Mstar) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add (hpart1 i) (hpart2 i)
    _ = 4 * γ * (ds : ℝ) * (M.H : ℝ) + 2 * (ds : ℝ) * Real.log (K : ℝ) * Mstar := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Telescope of Error in terms of the mixing policy** (`Lemma \ref{lemma-tel}`,
`body.tex:604-612`): rewrites the empirical sum over `j ∈ Finset.range k` in the maximum on the
right-hand side of `lemma_tel` as
`k * 𝔼_{π' ∼ prefixMix π k}[∫ s, p_{θ, π'}(s_{h-1}=s) e^k(s)]`. -/
theorem lemma_tel_mix [Finite A] [MeasurableSingletonClass A] {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (θ : Θ) {K : ℕ} (hK : 0 < K) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.H) {γ : ℝ} (hγ : 0 ≤ γ) (π : ℕ → DetPolicy O A)
    (e : ℕ → S → ℝ)
    (he_meas : ∀ k ∈ Finset.Icc 1 K, Measurable (e k))
    (he_nn : ∀ k ∈ Finset.Icc 1 K, ∀ s, 0 ≤ e k s)
    (he_bdd : ∀ k ∈ Finset.Icc 1 K, ∀ s, e k s ≤ 2 * γ * (M.H : ℝ)) :
    ∑ k ∈ Finset.Icc 1 K, ∫ s, M.stateMarginalDet θ (π k) (h - 1) s * e k s ∂M.μS ≤
      4 * γ * (ds : ℝ) * (M.H : ℝ) +
        2 * (ds : ℝ) * Real.log (K : ℝ) *
          Finset.sup' (Finset.Icc 1 K) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
            (fun k ↦ (k : ℝ) * ∑' π' : DetPolicy O A, (prefixMix π k π').toReal *
              ∫ s, M.stateMarginalDet θ π' (h - 1) s * e k s ∂M.μS) := by
  have hsup : Finset.sup' (Finset.Icc 1 K) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
        (fun k ↦ ∑ j ∈ Finset.range k,
          ∫ s, M.stateMarginalDet θ (π j) (h - 1) s * e k s ∂M.μS) =
      Finset.sup' (Finset.Icc 1 K) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
        (fun k ↦ (k : ℝ) * ∑' π' : DetPolicy O A, (prefixMix π k π').toReal *
          ∫ s, M.stateMarginalDet θ π' (h - 1) s * e k s ∂M.μS) := by
    refine Finset.sup'_congr _ rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [tsum_prefixMix_mul π hk_pos
        (fun π' ↦ ∫ s, M.stateMarginalDet θ π' (h - 1) s * e k s ∂M.μS),
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'), one_mul]
  rw [← hsup]
  exact M.lemma_tel A1 θ hK hh1 hhH hγ π e he_meas he_nn he_bdd

end TelescopeLemma

end EpisodicPOMDP

end Papers.arxiv_2204_09787
