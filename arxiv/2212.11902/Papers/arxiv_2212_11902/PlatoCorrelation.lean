module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2212_11902.PlatoKTransform

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Order.Disjointed
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Correlation Measures and `L¹` Extension of the `K`-Transform on Plato Space

This module formalizes Section 3.2 of *Classical gases with singular densities*
(`arXiv:2212.11902v1`), establishing the pre-kernel and transition kernel from `Π(ℝ^d_0 × ℝ^d)` to
`Π_0(ℝ^d_0 × ℝ^d)`, correlation measures, the finite-local-moment characterization of local
finiteness, the dual operator `K^*`, the `L¹` extension of the `K`-transform, and the `μ`-almost
sure `⋆`-convolution identity, proved under standard Lean axioms.

## Main declarations

- `platoPreKernel`, `platoPreKernel_empty`, `platoPreKernel_nonneg`, `platoPreKernel_iUnion`:
  pre-kernel `𝒦(A, γ) = (K 1_A)(γ)` on bounded Borel sets `ℬ_b(Π_0)` and its `σ`-additivity.
- `platoKernel`, `platoKernel_apply`, `platoKernel_apply_of_isBoundedFinitePlatoSet`,
  `eq_platoKernel_of_apply_isBoundedFinitePlatoSet`: unique transition kernel extension on
  `ℬ(Π_0) × Π`.
- `lintegral_platoKernel`, `integral_platoKernel_of_integrable`,
  `integral_platoKernel_of_isBoundedLocalSupportPi`: integration against `platoKernel`.
- `platoCorrMeasure`, `HasFiniteLocalMomentsPi`, `isLocallyFiniteMeasurePi0_platoCorrMeasure_iff`:
  correlation measure `ρ_μ`, finite local moments `ℳ^1_fm(Π)`, and equivalence with
  `ρ_μ ∈ ℳ_lf(Π_0)`.
- `lintegral_platoCorrMeasure`, `integrable_platoCorrMeasure_of_isBoundedBoundedSupportPi`,
  `integral_platoCorrMeasure_of_isBoundedBoundedSupportPi`,
  `platoCorrMeasure_eq_integral_platoPreKernel`, `kTransformDualPi`: duality on `B_bs(Π_0)` and
  dual operator `K^* : ℳ^1_fm(Π) → ℳ_lf(Π_0)`.
- `tendsto_eLpNorm_one_kTransformPi`,
  `exists_integrable_tendsto_kTransformPi_of_isBoundedBoundedSupportPi`,
  `ae_summable_norm_finSub_of_integrable`, `integrable_kTransformPi_of_integrable`,
  `l1Norm_kTransformPi_le`, `eLpNorm_one_kTransformPi_le`,
  `integral_platoCorrMeasure_eq_integral_kTransformPi`: `L¹` continuity and
  `L¹(Π_0, ρ_μ) → L¹(Π, μ)` extension of `K`.
- `kTransformPiENN_ofReal_starConvPi_of_nonneg`, `kTransformPi_starConvPi_of_nonneg`,
  `ae_kTransformPi_starConvPi_of_integrable_abs`, `ae_kTransformPi_starConvPi_of_integrable`,
  `ae_kTransformPi_starConvPi`: `μ`-almost sure multiplicativity `K(G₁ ⋆ G₂) = K G₁ · K G₂`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`, Section 3.2, lines 569–706):
  - Definition 3.9 (`\label{prekernel_pi}`, lines 571–589): `platoPreKernel`,
    `platoPreKernel_empty`, `platoPreKernel_iUnion`.
  - Lemma 3.10 (`\label{prekernel_ext_pi}`, lines 590–599): `platoKernel`,
    `eq_platoKernel_of_apply_isBoundedFinitePlatoSet`.
  - Proposition 3.11 (`\label{prop_2.52}`, lines 602–614): `lintegral_platoKernel`,
    `integral_platoKernel_of_isBoundedLocalSupportPi`.
  - Definition 3.12 (lines 616–621): `platoCorrMeasure`.
  - Proposition 3.13 & Definition 3.14 (`\label{finite_moments_pi}`, lines 624–634):
    `HasFiniteLocalMomentsPi`, `isLocallyFiniteMeasurePi0_platoCorrMeasure_iff`.
  - Proposition 3.15, Remark 3.16 & Definition 3.17 (lines 636–659):
    `integrable_platoCorrMeasure_of_isBoundedBoundedSupportPi`,
    `integral_platoCorrMeasure_of_isBoundedBoundedSupportPi`,
    `platoCorrMeasure_eq_integral_platoPreKernel`, `kTransformDualPi`.
  - Lemma 3.18 (lines 663–669): `tendsto_eLpNorm_one_kTransformPi`,
    `exists_integrable_tendsto_kTransformPi_of_isBoundedBoundedSupportPi`.
  - Theorem 3.19 (`\label{Ktrf_extension}`, lines 671–689):
    `ae_summable_norm_finSub_of_integrable`, `integrable_kTransformPi_of_integrable`,
    `l1Norm_kTransformPi_le`, `integral_platoCorrMeasure_eq_integral_kTransformPi`.
  - Proposition 3.20 (lines 691–705): `ae_kTransformPi_starConvPi`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma plato_isPinpointed {d : ℕ} (γ : PlatoSpace d) ⦃p₁⦄ (h₁ : p₁ ∈ γ.pts) ⦃p₂⦄
    (h₂ : p₂ ∈ γ.pts) (hx : p₁.2 = p₂.2) : p₁.1 = p₂.1 :=
  isPinpointed_iff.mp γ.isPinpointed (PlatoSpace.pts_def γ ▸ h₁) (PlatoSpace.pts_def γ ▸ h₂) hx

private lemma real_enorm_eq_ofReal_abs (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := by
  rw [← eNorm_norm, Real.norm_eq_abs, Real.eNorm_eq_ofReal (abs_nonneg x)]

private lemma IsBoundedFinitePlatoSet.measurableSet {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) : MeasurableSet A :=
  (isBoundedFinitePlatoSet_iff.mp hA).1

/-! ### 1. Exhaustion of `Π_0` and the pre-kernel `platoPreKernel` (Definition 3.9) -/

section PreKernel

private def phaseCompactExhaustion (d k : ℕ) : Set (PhaseSpace d) :=
  {v : PuncturedEuclidean d | (1 / (k + 1 : ℝ)) ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ k + 1} ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k + 1)

private lemma isCompact_phaseCompactExhaustion (d k : ℕ) :
    IsCompact (phaseCompactExhaustion d k) :=
  (PuncturedEuclidean.isCompact_annulus (one_div_pos.mpr (Nat.cast_add_one_pos k))).prod
    (isCompact_closedBall 0 (k + 1))

private lemma measurableSet_phaseCompactExhaustion (d k : ℕ) :
    MeasurableSet (phaseCompactExhaustion d k) :=
  (isCompact_phaseCompactExhaustion d k).isClosed.measurableSet

private lemma monotone_phaseCompactExhaustion (d : ℕ) : Monotone (phaseCompactExhaustion d) := by
  intro j k hjk p hp
  have hle : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
  refine ⟨⟨(one_div_le_one_div_of_le (Nat.cast_add_one_pos j) hle).trans hp.1.1,
    hp.1.2.trans hle⟩, Metric.closedBall_subset_closedBall hle hp.2⟩

private lemma exists_mem_platoSupportedIn_phaseCompactExhaustion {d : ℕ}
    (ξ : FinitePlatoSpace d) :
    ∃ k : ℕ, ξ ∈ platoSupportedIn d (phaseCompactExhaustion d k) := by
  have hfin : ξ.pts.Finite := by rw [FinitePlatoSpace.pts_def]; exact ξ.finite_pts
  obtain ⟨a, b, ha, hab⟩ := PuncturedEuclidean.exists_norm_bounds_of_isCompact
    (hfin.isCompact.image continuous_fst)
  obtain ⟨R, hR⟩ := (hfin.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_gt (max a⁻¹ (max b R))
  have hk1 : a⁻¹ < (k : ℝ) + 1 :=
    (le_max_left _ _).trans_lt (hk.trans (lt_add_one (k : ℝ)))
  have hkb : b ≤ (k : ℝ) + 1 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  have hkR : R ≤ (k : ℝ) + 1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨k, mem_platoSupportedIn.mpr fun p hp ↦
    ⟨⟨?_, (hab p.1 (mem_image_of_mem _ hp)).2.trans hkb⟩,
      Metric.closedBall_subset_closedBall hkR (hR (mem_image_of_mem _ hp))⟩⟩
  have hinv : 1 / ((k : ℝ) + 1) ≤ a := by
    rw [one_div]
    exact ((inv_lt_comm₀ ha (Nat.cast_add_one_pos k)).mp hk1).le
  exact hinv.trans (hab p.1 (mem_image_of_mem _ hp)).1

private def boundedPlatoBall (d k : ℕ) : Set (FinitePlatoSpace d) :=
  ⋃ n ≤ k, platoNPoint d n ∩ platoSupportedIn d (phaseCompactExhaustion d k)

private lemma measurableSet_boundedPlatoBall (d k : ℕ) :
    MeasurableSet (boundedPlatoBall d k) :=
  MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_platoNPoint d n).inter
      (measurableSet_platoSupportedIn (measurableSet_phaseCompactExhaustion d k))

private lemma isBoundedFinitePlatoSet_boundedPlatoBall (d k : ℕ) :
    IsBoundedFinitePlatoSet (boundedPlatoBall d k) :=
  isBoundedFinitePlatoSet_iff.mpr
    ⟨measurableSet_boundedPlatoBall d k, phaseCompactExhaustion d k,
      isCompact_phaseCompactExhaustion d k, k, Subset.rfl⟩

private lemma iUnion_boundedPlatoBall (d : ℕ) :
    (⋃ k : ℕ, boundedPlatoBall d k) = univ := by
  ext ξ
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k₀, hk₀⟩ := exists_mem_platoSupportedIn_phaseCompactExhaustion ξ
  refine ⟨max ξ.card k₀, mem_iUnion₂.mpr ⟨ξ.card, le_max_left _ _, mem_platoNPoint.mpr rfl, ?_⟩⟩
  exact mem_platoSupportedIn.mpr
    ((mem_platoSupportedIn.mp hk₀).trans (monotone_phaseCompactExhaustion d (le_max_right _ _)))

private def disjointBoundedPlatoExhaustion (d : ℕ) : ℕ → Set (FinitePlatoSpace d) :=
  disjointed (boundedPlatoBall d)

private lemma pairwise_disjoint_disjointBoundedPlatoExhaustion (d : ℕ) :
    Pairwise (Disjoint on disjointBoundedPlatoExhaustion d) :=
  disjoint_disjointed _

private lemma iUnion_disjointBoundedPlatoExhaustion (d : ℕ) :
    (⋃ k : ℕ, disjointBoundedPlatoExhaustion d k) = univ :=
  iUnion_disjointed.trans (iUnion_boundedPlatoBall d)

private lemma isBoundedFinitePlatoSet_of_subset {d : ℕ} {A B : Set (FinitePlatoSpace d)}
    (hAm : MeasurableSet A) (hB : IsBoundedFinitePlatoSet B) (hsub : A ⊆ B) :
    IsBoundedFinitePlatoSet A := by
  rcases isBoundedFinitePlatoSet_iff.mp hB with ⟨_, Λ, hΛc, N, hBN⟩
  exact isBoundedFinitePlatoSet_iff.mpr ⟨hAm, Λ, hΛc, N, hsub.trans hBN⟩

private lemma isBoundedFinitePlatoSet_disjointBoundedPlatoExhaustion (d k : ℕ) :
    IsBoundedFinitePlatoSet (disjointBoundedPlatoExhaustion d k) := by
  have hm : MeasurableSet (disjointBoundedPlatoExhaustion d k) := by
    rw [disjointBoundedPlatoExhaustion, disjointed_eq_inter_compl]
    exact (measurableSet_boundedPlatoBall d k).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_boundedPlatoBall d j).compl)
  exact isBoundedFinitePlatoSet_of_subset hm (isBoundedFinitePlatoSet_boundedPlatoBall d k)
    (disjointed_subset _ k)

private lemma isBoundedBoundedSupportPi_indicator {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) :
    IsBoundedBoundedSupportPi (A.indicator (1 : FinitePlatoSpace d → ℝ)) := by
  rcases isBoundedFinitePlatoSet_iff.mp hA with ⟨hAm, Λ, hΛc, N, hAsub⟩
  refine isBoundedBoundedSupportPi_iff.mpr
    ⟨measurable_const.indicator hAm, Λ, hΛc.isClosed.measurableSet,
      hΛc.isClosed.closure_eq.symm ▸ hΛc, N, 1, zero_lt_one, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ A
  · obtain ⟨n, hn, hcard, hsupp⟩ := mem_iUnion₂.mp (hAsub hξ)
    have hc : ξ ∈ {η : FinitePlatoSpace d | η.card ≤ N} := by
      change ξ.card ≤ N; exact (mem_platoNPoint.mp hcard).le.trans hn
    simp [hξ, hsupp, hc]
  · have hnn : 0 ≤ (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) ξ *
        {η : FinitePlatoSpace d | η.card ≤ N}.indicator (1 : FinitePlatoSpace d → ℝ) ξ :=
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) ξ)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) ξ)
    simpa [hξ] using hnn

private lemma finite_finSub_of_isBoundedFinitePlatoSet {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) (γ : PlatoSpace d) :
    {ξ : FinSub γ | ξ.1 ∈ A}.Finite := by
  rcases isBoundedFinitePlatoSet_iff.mp hA with ⟨_, Λ, hΛc, _, hAsub⟩
  refine (finite_finSub_inter_of_isBounded γ hΛc.isBounded).subset fun ξ hξ ↦ ?_
  obtain ⟨_, _, _, hsupp⟩ := mem_iUnion₂.mp (hAsub hξ)
  exact mem_platoSupportedIn.mp hsupp

/-- Pre-kernel `𝒦(A, γ) = (K 1_A)(γ)` on `Π_0(ℝ^d_0 × ℝ^d) × Π(ℝ^d_0 × ℝ^d)`. -/
def platoPreKernel {d : ℕ} (A : Set (FinitePlatoSpace d)) (γ : PlatoSpace d) : ℝ :=
  kTransformPi (A.indicator (1 : FinitePlatoSpace d → ℝ)) γ

theorem platoPreKernel_def {d : ℕ} (A : Set (FinitePlatoSpace d)) (γ : PlatoSpace d) :
    platoPreKernel A γ = kTransformPi (A.indicator (1 : FinitePlatoSpace d → ℝ)) γ := (rfl)

@[simp, grind =]
theorem platoPreKernel_empty {d : ℕ} (γ : PlatoSpace d) : platoPreKernel ∅ γ = 0 := by
  rw [platoPreKernel_def, indicator_empty, kTransformPi_def, tsum_zero]

/-- Nonnegativity of the pre-kernel `platoPreKernel`. -/
theorem platoPreKernel_nonneg {d : ℕ} (A : Set (FinitePlatoSpace d)) (γ : PlatoSpace d) :
    0 ≤ platoPreKernel A γ :=
  kTransformPi_nonneg (fun ξ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ξ) γ

/-- For every bounded Borel set `A ∈ ℬ_b(Π_0)`, `platoPreKernel A` is Borel measurable on `Π`. -/
@[fun_prop]
theorem measurable_platoPreKernel {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) : Measurable (platoPreKernel A) :=
  measurable_kTransformPi
    (isBoundedBoundedSupportPi_indicator hA).isBoundedLocalSupportPi.isLocallySupportedPi

/-- For every bounded Borel set `A ∈ ℬ_b(Π_0)` and `γ ∈ Π`, the defining subconfiguration series
for `platoPreKernel A γ` is summable. -/
theorem summable_indicator_finSub_of_isBoundedFinitePlatoSet {d : ℕ}
    {A : Set (FinitePlatoSpace d)} (hA : IsBoundedFinitePlatoSet A) (γ : PlatoSpace d) :
    Summable (fun ξ : FinSub γ ↦ (A.indicator (1 : FinitePlatoSpace d → ℝ)) ξ.1) := by
  have hfin := finite_finSub_of_isBoundedFinitePlatoSet hA γ
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun ξ hξ ↦
    indicator_of_notMem (by simpa using hξ) _

private lemma ofReal_platoPreKernel_eq_kTransformPiENN {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) (γ : PlatoSpace d) :
    ENNReal.ofReal (platoPreKernel A γ) =
      kTransformPiENN (A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞)) γ := by
  have hts := ENNReal.ofReal_tsum_of_nonneg
    (f := fun ξ : FinSub γ ↦ (A.indicator (1 : FinitePlatoSpace d → ℝ)) ξ.1)
    (fun ξ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ξ.1)
    (summable_indicator_finSub_of_isBoundedFinitePlatoSet hA γ)
  rw [platoPreKernel_def, kTransformPi_def, kTransformPiENN_def, hts]
  refine tsum_congr fun ξ ↦ ?_
  by_cases hξ : ξ.1 ∈ A
  · rw [Set.indicator_of_mem hξ (1 : FinitePlatoSpace d → ℝ),
      Set.indicator_of_mem hξ (1 : FinitePlatoSpace d → ℝ≥0∞), Pi.one_apply, Pi.one_apply,
      ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hξ (1 : FinitePlatoSpace d → ℝ),
      Set.indicator_of_notMem hξ (1 : FinitePlatoSpace d → ℝ≥0∞), ENNReal.ofReal_zero]

/-- Countable additivity of `platoPreKernel` on pairwise disjoint bounded Borel sets whose union is
also a bounded Borel set. -/
theorem platoPreKernel_iUnion {d : ℕ} {A : ℕ → Set (FinitePlatoSpace d)}
    (hdisj : Pairwise (Disjoint on A)) (hA : ∀ i, IsBoundedFinitePlatoSet (A i))
    (hU : IsBoundedFinitePlatoSet (⋃ i, A i)) (γ : PlatoSpace d) :
    Summable (fun i ↦ platoPreKernel (A i) γ) ∧
      platoPreKernel (⋃ i, A i) γ = ∑' i, platoPreKernel (A i) γ := by
  have henn : ∑' i, ENNReal.ofReal (platoPreKernel (A i) γ) =
      ENNReal.ofReal (platoPreKernel (⋃ i, A i) γ) := by
    simp_rw [ofReal_platoPreKernel_eq_kTransformPiENN (hA _),
      ofReal_platoPreKernel_eq_kTransformPiENN hU, kTransformPiENN_def]
    rw [tsum_comm]
    refine tsum_congr fun ξ ↦ ?_
    by_cases hmem : ξ.1 ∈ ⋃ i, A i
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hmem
      rw [indicator_of_mem hmem, Pi.one_apply,
        tsum_eq_single i₀ fun j hj ↦
          indicator_of_notMem (disjoint_left.mp (hdisj hj.symm) hi₀) _,
        indicator_of_mem hi₀, Pi.one_apply]
    · have hnot : ∀ i, (A i).indicator (1 : FinitePlatoSpace d → ℝ≥0∞) ξ.1 = 0 :=
        fun i ↦ indicator_of_notMem (fun hi ↦ hmem (mem_iUnion.mpr ⟨i, hi⟩)) _
      simp [hmem, hnot]
  have hne_top : (∑' i, ENNReal.ofReal (platoPreKernel (A i) γ)) ≠ ⊤ := by
    rw [henn]; exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun i ↦ platoPreKernel (A i) γ) := by
    have hnn : ∀ i, 0 ≤ platoPreKernel (A i) γ := fun i ↦ platoPreKernel_nonneg (A i) γ
    have hsum_nn : Summable (fun i ↦ Real.toNNReal (platoPreKernel (A i) γ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hne_top)
    exact (NNReal.summable_coe.mpr hsum_nn).congr fun i ↦ Real.coe_toNNReal _ (hnn i)
  refine ⟨hsum, ?_⟩
  have h1 := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_ofReal (platoPreKernel_nonneg _ γ),
    ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ platoPreKernel_nonneg (A i) γ) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ platoPreKernel_nonneg (A i) γ)] at h1
  exact h1.symm

end PreKernel

/-! ### 2. Unique extension to `platoKernel` and kernel integration (Lemma 3.10, Prop. 3.11) -/

section PlatoKernel

private def platoKernelRaw {d : ℕ} (γ : PlatoSpace d) : Measure (FinitePlatoSpace d) :=
  Measure.sum fun ξ : FinSub γ ↦ Measure.dirac ξ.1

private lemma platoKernelRaw_apply {d : ℕ} (γ : PlatoSpace d) {A : Set (FinitePlatoSpace d)}
    (hA : MeasurableSet A) :
    platoKernelRaw γ A = kTransformPiENN (A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞)) γ := by
  rw [platoKernelRaw, Measure.sum_apply _ hA, kTransformPiENN_def]
  exact tsum_congr fun ξ ↦ Measure.dirac_apply' ξ.1 hA

private lemma measurable_platoKernelRaw {d : ℕ} :
    Measurable (platoKernelRaw (d := d)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let D := disjointBoundedPlatoExhaustion d
  have hD_meas : ∀ k, MeasurableSet (A ∩ D k) :=
    fun k ↦ hA.inter (isBoundedFinitePlatoSet_disjointBoundedPlatoExhaustion d k).measurableSet
  have hD_disj : Pairwise (Disjoint on fun k ↦ A ∩ D k) := fun i j hij ↦
    (pairwise_disjoint_disjointBoundedPlatoExhaustion d hij).mono inter_subset_right
      inter_subset_right
  have hA_eq : A = ⋃ k, A ∩ D k := by
    rw [← inter_iUnion, iUnion_disjointBoundedPlatoExhaustion, inter_univ]
  have heq : (fun γ : PlatoSpace d ↦ platoKernelRaw γ A) =
      fun γ ↦ ∑' k, ENNReal.ofReal (platoPreKernel (A ∩ D k) γ) := funext fun γ ↦ by
    conv_lhs => rw [hA_eq]
    rw [measure_iUnion hD_disj hD_meas]
    refine tsum_congr fun k ↦ ?_
    have hbdd : IsBoundedFinitePlatoSet (A ∩ D k) :=
      isBoundedFinitePlatoSet_of_subset (hD_meas k)
        (isBoundedFinitePlatoSet_disjointBoundedPlatoExhaustion d k) inter_subset_right
    rw [platoKernelRaw_apply γ (hD_meas k), ← ofReal_platoPreKernel_eq_kTransformPiENN hbdd γ]
  rw [heq]
  exact Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (measurable_platoPreKernel
    (isBoundedFinitePlatoSet_of_subset (hD_meas k)
      (isBoundedFinitePlatoSet_disjointBoundedPlatoExhaustion d k) inter_subset_right))

/-- The transition kernel `𝒦 : Π(ℝ^d_0 × ℝ^d) ⇝ Π_0(ℝ^d_0 × ℝ^d)` summing Dirac masses over all
finite subconfigurations `ξ ⋐ γ`. -/
def platoKernel {d : ℕ} : Kernel (PlatoSpace d) (FinitePlatoSpace d) where
  toFun := platoKernelRaw
  measurable' := measurable_platoKernelRaw

theorem platoKernel_def {d : ℕ} (γ : PlatoSpace d) :
    platoKernel γ = Measure.sum fun ξ : FinSub γ ↦ Measure.dirac ξ.1 := (rfl)

/-- Evaluation of `platoKernel` on any Borel set `A ⊆ Π_0` equals `kTransformPiENN (A.indicator 1)`.
-/
theorem platoKernel_apply {d : ℕ} (γ : PlatoSpace d) {A : Set (FinitePlatoSpace d)}
    (hA : MeasurableSet A) :
    platoKernel γ A = kTransformPiENN (A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞)) γ :=
  platoKernelRaw_apply γ hA

/-- `platoKernel` extends `platoPreKernel` from bounded Borel sets `ℬ_b(Π_0)` to `ℬ(Π_0)`. -/
theorem platoKernel_apply_of_isBoundedFinitePlatoSet {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) (γ : PlatoSpace d) :
    platoKernel γ A = ENNReal.ofReal (platoPreKernel A γ) := by
  rw [platoKernel_apply γ hA.measurableSet, ofReal_platoPreKernel_eq_kTransformPiENN hA γ]

/-- Every bounded Borel set `A ∈ ℬ_b(Π_0)` has finite `platoKernel γ` measure. -/
theorem platoKernel_lt_top_of_isBoundedFinitePlatoSet {d : ℕ} {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) (γ : PlatoSpace d) :
    platoKernel γ A < ⊤ := by
  rw [platoKernel_apply_of_isBoundedFinitePlatoSet hA γ]
  exact ENNReal.ofReal_lt_top

/-- Uniqueness of the kernel extension from `ℬ_b(Π_0)` to `ℬ(Π_0)`: any transition kernel agreeing
with `platoPreKernel` on all bounded Borel sets equals `platoKernel`. -/
theorem eq_platoKernel_of_apply_isBoundedFinitePlatoSet {d : ℕ}
    {κ : Kernel (PlatoSpace d) (FinitePlatoSpace d)}
    (hκ : ∀ A : Set (FinitePlatoSpace d), IsBoundedFinitePlatoSet A →
      ∀ γ : PlatoSpace d, κ γ A = ENNReal.ofReal (platoPreKernel A γ)) :
    κ = platoKernel := by
  rw [Kernel.ext_iff']
  intro γ A hA
  let D := disjointBoundedPlatoExhaustion d
  have hD_meas : ∀ k, MeasurableSet (A ∩ D k) :=
    fun k ↦ hA.inter (isBoundedFinitePlatoSet_disjointBoundedPlatoExhaustion d k).measurableSet
  have hD_disj : Pairwise (Disjoint on fun k ↦ A ∩ D k) := fun i j hij ↦
    (pairwise_disjoint_disjointBoundedPlatoExhaustion d hij).mono inter_subset_right
      inter_subset_right
  have hD_bdd : ∀ k, IsBoundedFinitePlatoSet (A ∩ D k) := fun k ↦
    isBoundedFinitePlatoSet_of_subset (hD_meas k)
      (isBoundedFinitePlatoSet_disjointBoundedPlatoExhaustion d k) inter_subset_right
  have hA_eq : A = ⋃ k, A ∩ D k := by
    rw [← inter_iUnion, iUnion_disjointBoundedPlatoExhaustion, inter_univ]
  conv_lhs => rw [hA_eq]
  conv_rhs => rw [hA_eq]
  rw [measure_iUnion hD_disj hD_meas, measure_iUnion hD_disj hD_meas]
  exact tsum_congr fun k ↦
    (hκ _ (hD_bdd k) γ).trans (platoKernel_apply_of_isBoundedFinitePlatoSet (hD_bdd k) γ).symm

/-- Lebesgue integration of a measurable `ℝ≥0∞`-valued function against `platoKernel γ` equals
`kTransformPiENN G γ`. -/
theorem lintegral_platoKernel {d : ℕ} (γ : PlatoSpace d) {G : FinitePlatoSpace d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂(platoKernel γ) = kTransformPiENN G γ := by
  rw [platoKernel_def, lintegral_sum_measure, kTransformPiENN_def]
  exact tsum_congr fun ξ ↦ lintegral_dirac' ξ.1 hG

/-- Lebesgue integration of `ENNReal.ofReal ∘ G` against `platoKernel γ` for measurable
`G : Π_0 → ℝ`. -/
theorem lintegral_ofReal_platoKernel {d : ℕ} (γ : PlatoSpace d) {G : FinitePlatoSpace d → ℝ}
    (hGm : Measurable G) :
    ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂(platoKernel γ) =
      kTransformPiENN (fun ξ ↦ ENNReal.ofReal (G ξ)) γ :=
  lintegral_platoKernel γ hGm.ennreal_ofReal

/-- For a nonnegative measurable function `G : Π_0 → ℝ`, the `eNorm` Lebesgue integral against
`platoKernel γ` equals `kTransformPiENN (ENNReal.ofReal ∘ G) γ`. -/
theorem lintegral_enorm_platoKernel_of_nonneg {d : ℕ} (γ : PlatoSpace d)
    {G : FinitePlatoSpace d → ℝ} (hGm : Measurable G) (hG : ∀ ξ, 0 ≤ G ξ) :
    ∫⁻ ξ, ‖G ξ‖ₑ ∂(platoKernel γ) = kTransformPiENN (fun ξ ↦ ENNReal.ofReal (G ξ)) γ := by
  simp_rw [Real.eNorm_eq_ofReal (hG _)]
  exact lintegral_ofReal_platoKernel γ hGm

/-- Characterization of Bochner integrability against `platoKernel γ` by absolute summability over
finite subconfigurations `ξ ⋐ γ`. -/
theorem integrable_platoKernel_iff {d : ℕ} {γ : PlatoSpace d} {G : FinitePlatoSpace d → ℝ} :
    Integrable G (platoKernel γ) ↔ Summable (fun ξ : FinSub γ ↦ ‖G ξ.1‖) := by
  have := countable_finSub γ
  rw [platoKernel_def, integrable_sum_measure_iff]
  simp_rw [integral_dirac]
  exact and_iff_right fun _ ↦ integrable_dirac (by simp)

/-- Bochner integral of a `platoKernel γ`-integrable function `G : Π_0 → ℝ` equals
`kTransformPi G γ`. -/
theorem integral_platoKernel_of_integrable {d : ℕ} {γ : PlatoSpace d}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoKernel γ)) :
    ∫ ξ, G ξ ∂(platoKernel γ) = kTransformPi G γ := by
  rw [platoKernel_def] at hG ⊢
  rw [integral_sum_measure hG, kTransformPi_def]
  exact tsum_congr fun ξ ↦ integral_dirac G ξ.1

private lemma integral_platoKernel_eq_kTransformPi_all {d : ℕ} (G : FinitePlatoSpace d → ℝ)
    (γ : PlatoSpace d) :
    ∫ ξ, G ξ ∂(platoKernel γ) = kTransformPi G γ := by
  by_cases hG : Integrable G (platoKernel γ)
  · exact integral_platoKernel_of_integrable hG
  · have hns : ¬ Summable (fun ξ : FinSub γ ↦ G ξ.1) :=
      fun hs ↦ hG (integrable_platoKernel_iff.mpr hs.norm)
    rw [integral_undef hG, kTransformPi_def, tsum_eq_zero_of_not_summable hns]

/-- Every locally supported measurable function `G ∈ B^0_ls(Π_0)` is Bochner integrable against
`platoKernel γ` for every `γ ∈ Π`. -/
theorem integrable_platoKernel_of_isLocallySupportedPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsLocallySupportedPi G) (γ : PlatoSpace d) :
    Integrable G (platoKernel γ) := by
  rcases isLocallySupportedPi_iff.mp hG with ⟨_, Λ, _, hΛc, hsupp⟩
  have hfin := finite_finSub_inter_of_isBounded γ (hΛc.isBounded.subset subset_closure)
  rw [integrable_platoKernel_iff]
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun ξ hξ ↦ ?_
  rw [norm_eq_zero]
  exact hsupp ξ.1 (mt mem_platoSupportedIn.mp (by simpa using hξ))

/-- For every `G ∈ B^0_ls(Π_0)` and `γ ∈ Π`, `∫ G d(platoKernel γ) = (K G)(γ)`. -/
theorem integral_platoKernel_of_isLocallySupportedPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsLocallySupportedPi G) (γ : PlatoSpace d) :
    ∫ ξ, G ξ ∂(platoKernel γ) = kTransformPi G γ :=
  integral_platoKernel_of_integrable (integrable_platoKernel_of_isLocallySupportedPi hG γ)

/-- For every `G ∈ B_ls(Π_0)` and `γ ∈ Π`, `∫ G d(platoKernel γ) = (K G)(γ)`. -/
theorem integral_platoKernel_of_isBoundedLocalSupportPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsBoundedLocalSupportPi G) (γ : PlatoSpace d) :
    ∫ ξ, G ξ ∂(platoKernel γ) = kTransformPi G γ :=
  integral_platoKernel_of_isLocallySupportedPi hG.isLocallySupportedPi γ

end PlatoKernel

/-! ### 3. Correlation measures, finite local moments, and dual operator (Defs. 3.12, 3.14, 3.17;
Props. 3.13, 3.15; Remark 3.16) -/

section CorrelationMeasures

/-- Correlation measure `ρ_μ = μ.bind platoKernel` on `Π_0(ℝ^d_0 × ℝ^d)` associated to a measure `μ`
on `Π(ℝ^d_0 × ℝ^d)`. -/
def platoCorrMeasure {d : ℕ} (μ : Measure (PlatoSpace d)) : Measure (FinitePlatoSpace d) :=
  μ.bind platoKernel

theorem platoCorrMeasure_def {d : ℕ} (μ : Measure (PlatoSpace d)) :
    platoCorrMeasure μ = μ.bind platoKernel := (rfl)

@[simp, grind =]
theorem platoCorrMeasure_apply {d : ℕ} (μ : Measure (PlatoSpace d))
    {A : Set (FinitePlatoSpace d)} (hA : MeasurableSet A) :
    platoCorrMeasure μ A = ∫⁻ γ, platoKernel γ A ∂μ :=
  Measure.bind_apply hA platoKernel.aemeasurable

/-- Probability measures `ℳ^1_fm(Π)` on `Π(ℝ^d_0 × ℝ^d)` having finite local moments of all orders
on every relatively compact Borel window `Λ ⊆ ℝ^d_0 × ℝ^d`. -/
def HasFiniteLocalMomentsPi {d : ℕ} (μ : Measure (PlatoSpace d)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ Λ : Set (PhaseSpace d), MeasurableSet Λ → IsCompact (closure Λ) →
      ∀ N : ℕ, ∫⁻ γ, ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ N ∂μ < ⊤

@[simp, grind =]
theorem hasFiniteLocalMomentsPi_iff {d : ℕ} {μ : Measure (PlatoSpace d)} :
    HasFiniteLocalMomentsPi μ ↔
      IsProbabilityMeasure μ ∧
        ∀ Λ : Set (PhaseSpace d), MeasurableSet Λ → IsCompact (closure Λ) →
          ∀ N : ℕ, ∫⁻ γ, ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ N ∂μ < ⊤ := Iff.rfl

private lemma measurable_ncard_inter_plato {d : ℕ} {Λ : Set (PhaseSpace d)}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    Measurable fun γ : PlatoSpace d ↦ (γ.pts ∩ Λ).ncard := by
  have heq : (fun γ : PlatoSpace d ↦ (γ.pts ∩ Λ).ncard) =
      (fun ω : ConfigSpace d ↦ (ω.pts ∩ Λ).ncard) ∘ PlatoSpace.toConfig :=
    funext fun γ ↦ by rw [Function.comp_apply, PlatoSpace.pts_def]
  rw [heq]
  exact (measurable_ncard_inter_of_isBounded hΛb hΛm).comp PlatoSpace.measurable_toConfig

/-- Characterization of `HasFiniteLocalMomentsPi` in terms of Bochner integrability of all local
particle-number powers `|γ ∩ Λ|^N`. -/
theorem hasFiniteLocalMomentsPi_iff_integrable {d : ℕ} {μ : Measure (PlatoSpace d)} :
    HasFiniteLocalMomentsPi μ ↔
      IsProbabilityMeasure μ ∧
        ∀ Λ : Set (PhaseSpace d), MeasurableSet Λ → IsCompact (closure Λ) →
          ∀ N : ℕ, Integrable (fun γ : PlatoSpace d ↦ ((γ.pts ∩ Λ).ncard : ℝ) ^ N) μ := by
  rw [hasFiniteLocalMomentsPi_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun Λ ↦ imp_congr_right fun hΛm ↦
    imp_congr_right fun hΛc ↦ forall_congr' fun N ↦ ?_
  have hm : Measurable (fun γ : PlatoSpace d ↦ ((γ.pts ∩ Λ).ncard : ℝ) ^ N) :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) ^ N)).comp
      (measurable_ncard_inter_plato (hΛc.isBounded.subset subset_closure) hΛm))
  have henorm : ∀ γ : PlatoSpace d,
      ‖((γ.pts ∩ Λ).ncard : ℝ) ^ N‖ₑ = ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ N := fun γ ↦ by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [Integrable, and_iff_right hm.aestronglyMeasurable, HasFiniteIntegral]
  simp_rw [henorm]

/-- Every Dirac probability measure at a finite configuration belongs to `ℳ^1_fm(Π)`. -/
theorem hasFiniteLocalMomentsPi_dirac_toPlato {d : ℕ} (ξ : FinitePlatoSpace d) :
    HasFiniteLocalMomentsPi (Measure.dirac ξ.toPlato) := by
  refine ⟨inferInstance, fun Λ hΛm hΛc N ↦ ?_⟩
  have hm : Measurable (fun γ : PlatoSpace d ↦ ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ N) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ≥0∞) ^ N)).comp
      (measurable_ncard_inter_plato (hΛc.isBounded.subset subset_closure) hΛm)
  rw [lintegral_dirac' _ hm]
  exact ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)

/-- On `Π_0^{(m)} ∩ Π_0(Λ)` for bounded measurable `Λ`, `platoKernel γ` evaluates to the binomial
coefficient `(|γ ∩ Λ|).choose m`. -/
theorem platoKernel_platoNPoint_inter_platoSupportedIn {d : ℕ} {Λ : Set (PhaseSpace d)}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) (m : ℕ) (γ : PlatoSpace d) :
    platoKernel γ (platoNPoint d m ∩ platoSupportedIn d Λ) =
      (((γ.pts ∩ Λ).ncard).choose m : ℝ≥0∞) := by
  classical
  let A := platoNPoint d m ∩ platoSupportedIn d Λ
  have hAbdd : IsBoundedFinitePlatoSet A := isBoundedFinitePlatoSet_iff.mpr
    ⟨(measurableSet_platoNPoint d m).inter (measurableSet_platoSupportedIn hΛm),
      closure Λ, hΛb.isCompact_closure, m,
      fun ξ ⟨hc, hs⟩ ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hc,
        mem_platoSupportedIn.mpr ((mem_platoSupportedIn.mp hs).trans subset_closure)⟩⟩
  rw [platoKernel_apply_of_isBoundedFinitePlatoSet hAbdd γ, platoPreKernel_def]
  have hsupp : ∀ ξ : FinitePlatoSpace d, ξ ∉ platoSupportedIn d Λ →
      A.indicator (1 : FinitePlatoSpace d → ℝ) ξ = 0 :=
    fun ξ hξ ↦ indicator_of_notMem (fun h : ξ ∈ A ↦ hξ h.2) _
  let η := FinitePlatoSpace.windowToFinite Λ hΛb γ
  rw [kTransformPi_eq_window hΛb hsupp γ,
    show γ.window Λ = η.toPlato from (FinitePlatoSpace.toPlato_windowToFinite Λ hΛb γ).symm,
    kTransformPi_toPlato_eq_sum_powerset]
  have hterm : ∀ s ∈ η.toFinset.powerset,
      A.indicator (1 : FinitePlatoSpace d → ℝ) (η.window (s : Set (PhaseSpace d))) =
        if s.card = m then 1 else 0 := fun s hs ↦ by
    have hcard : (η.window (s : Set _)).card = s.card := by
      rw [FinitePlatoSpace.card_def,
        FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)]
    have hmemΛ : η.window (s : Set _) ∈ platoSupportedIn d Λ := by
      rw [mem_platoSupportedIn, FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_windowToFinite]
      exact inter_subset_left.trans inter_subset_right
    by_cases hcm : s.card = m
    · have hmemA : η.window (s : Set _) ∈ A := ⟨mem_platoNPoint.mpr (hcard.trans hcm), hmemΛ⟩
      simp [hmemA, hcm]
    · have hnotA : η.window (s : Set _) ∉ A :=
        fun h : η.window (s : Set _) ∈ A ↦ hcm (hcard.symm.trans (mem_platoNPoint.mp h.1))
      simp [hnotA, hcm]
  have hScard : η.toFinset.card = (γ.pts ∩ Λ).ncard := by
    rw [← FinitePlatoSpace.card_def, FinitePlatoSpace.card_eq_ncard,
      FinitePlatoSpace.pts_windowToFinite]
  have hpow : η.toFinset.powerset.filter (fun s ↦ s.card = m) = η.toFinset.powersetCard m := by
    ext s; simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, hpow, Finset.card_powersetCard, hScard, nsmul_one, ENNReal.ofReal_natCast]

private lemma pow_le_const_add_mul_choose (k N : ℕ) :
    k ^ N ≤ N ^ N + N ^ N * N.factorial * k.choose N := by
  rcases eq_zero_or_pos N with rfl | hNpos
  · simp
  · by_cases hk : k < N
    · exact (Nat.pow_le_pow_left hk.le N).trans (Nat.le_add_right _ _)
    · push Not at hk
      have hdesc : ∀ m ≤ N, k ^ m ≤ N ^ m * k.descFactorial m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hmN
            have step1 : k ^ m ≤ N ^ m * k.descFactorial m := ih (Nat.le_of_succ_le hmN)
            have step2 : k ≤ N * (k - m) := by
              set r := k - N
              set s := N - (m + 1)
              have hk_eq : k = m + 1 + s + r := by omega
              have hN_eq : N = m + 1 + s := by omega
              have hkm_eq : k - m = 1 + s + r := by omega
              rw [hkm_eq, hk_eq, hN_eq]
              nlinarith
            calc k ^ (m + 1)
                = k ^ m * k := pow_succ k m
              _ ≤ (N ^ m * k.descFactorial m) * (N * (k - m)) := Nat.mul_le_mul step1 step2
              _ = N ^ (m + 1) * ((k - m) * k.descFactorial m) := by rw [pow_succ]; ring
              _ = N ^ (m + 1) * k.descFactorial (m + 1) := by rw [Nat.descFactorial_succ]
      have hN := hdesc N le_rfl
      rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc] at hN
      exact hN.trans (Nat.le_add_left _ _)

/-- For a probability measure `μ` on `Π(ℝ^d_0 × ℝ^d)`, its correlation measure `ρ_μ` is locally
finite (`ρ_μ ∈ ℳ_lf(Π_0)`) if and only if `μ` has finite local moments of all orders. -/
theorem isLocallyFiniteMeasurePi0_platoCorrMeasure_iff {d : ℕ} (μ : Measure (PlatoSpace d))
    [IsProbabilityMeasure μ] :
    IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ) ↔
      ∀ Λ : Set (PhaseSpace d), MeasurableSet Λ → IsCompact (closure Λ) →
        ∀ N : ℕ, ∫⁻ γ, ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ N ∂μ < ⊤ := by
  rw [isLocallyFiniteMeasurePi0_def]
  refine ⟨fun hρ Λ hΛm hΛc N ↦ ?_, fun hmom Λ hΛm hΛc m ↦ ?_⟩
  · have hΛb : IsBounded Λ := hΛc.isBounded.subset subset_closure
    have hρN := hρ Λ hΛm hΛc N
    rw [platoCorrMeasure_apply μ
      ((measurableSet_platoNPoint d N).inter (measurableSet_platoSupportedIn hΛm))] at hρN
    simp_rw [platoKernel_platoNPoint_inter_platoSupportedIn hΛb hΛm N] at hρN
    have hchoose_meas : Measurable
        (fun γ : PlatoSpace d ↦ (((γ.pts ∩ Λ).ncard).choose N : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k.choose N : ℝ≥0∞))).comp
        (measurable_ncard_inter_plato hΛb hΛm)
    have hle : ∀ γ : PlatoSpace d, ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ N ≤
        (N ^ N : ℝ≥0∞) +
          (N ^ N * N.factorial : ℝ≥0∞) * (((γ.pts ∩ Λ).ncard).choose N : ℝ≥0∞) := fun γ ↦ by
      exact_mod_cast pow_le_const_add_mul_choose (γ.pts ∩ Λ).ncard N
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hchoose_meas]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top (ENNReal.natCast_lt_top N),
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top N))
          (ENNReal.natCast_lt_top _)) hρN⟩
  · have hΛb : IsBounded Λ := hΛc.isBounded.subset subset_closure
    rw [platoCorrMeasure_apply μ
      ((measurableSet_platoNPoint d m).inter (measurableSet_platoSupportedIn hΛm))]
    simp_rw [platoKernel_platoNPoint_inter_platoSupportedIn hΛb hΛm m]
    have hch : ∀ γ : PlatoSpace d,
        (((γ.pts ∩ Λ).ncard).choose m : ℝ≥0∞) ≤ ((γ.pts ∩ Λ).ncard : ℝ≥0∞) ^ m := fun γ ↦ by
      have hnat : ((γ.pts ∩ Λ).ncard).choose m ≤ ((γ.pts ∩ Λ).ncard) ^ m := calc
        ((γ.pts ∩ Λ).ncard).choose m
            ≤ m.factorial * ((γ.pts ∩ Λ).ncard).choose m :=
              Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
        _ = ((γ.pts ∩ Λ).ncard).descFactorial m :=
              (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ ((γ.pts ∩ Λ).ncard) ^ m := Nat.descFactorial_le_pow _ _
      exact_mod_cast hnat
    exact (lintegral_mono hch).trans_lt (hmom Λ hΛm hΛc m)

/-- Every `μ ∈ ℳ^1_fm(Π)` has a locally finite correlation measure `ρ_μ ∈ ℳ_lf(Π_0)`. -/
theorem isLocallyFiniteMeasurePi0_platoCorrMeasure {d : ℕ} {μ : Measure (PlatoSpace d)}
    (hμ : HasFiniteLocalMomentsPi μ) :
    IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ) := by
  have := hμ.1
  exact (isLocallyFiniteMeasurePi0_platoCorrMeasure_iff μ).mpr hμ.2

/-- Lebesgue integral against `platoCorrMeasure μ` equals the `μ`-Lebesgue integral of
`kTransformPiENN G`. -/
theorem lintegral_platoCorrMeasure {d : ℕ} (μ : Measure (PlatoSpace d))
    {G : FinitePlatoSpace d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂(platoCorrMeasure μ) = ∫⁻ γ, kTransformPiENN G γ ∂μ := by
  rw [platoCorrMeasure_def, Measure.lintegral_bind platoKernel.aemeasurable hG.aemeasurable]
  exact lintegral_congr fun γ ↦ lintegral_platoKernel γ hG

/-- Lebesgue integral of `ENNReal.ofReal ∘ G` against `platoCorrMeasure μ`. -/
theorem lintegral_ofReal_platoCorrMeasure {d : ℕ} (μ : Measure (PlatoSpace d))
    {G : FinitePlatoSpace d → ℝ} (hGm : Measurable G) :
    ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂(platoCorrMeasure μ) =
      ∫⁻ γ, kTransformPiENN (fun ξ ↦ ENNReal.ofReal (G ξ)) γ ∂μ :=
  lintegral_platoCorrMeasure μ hGm.ennreal_ofReal

/-- For a nonnegative measurable function `G : Π_0 → ℝ`, the `eNorm` Lebesgue integral against
`platoCorrMeasure μ` equals `∫⁻ γ, kTransformPiENN (ENNReal.ofReal ∘ G) γ ∂μ`. -/
theorem lintegral_enorm_platoCorrMeasure_of_nonneg {d : ℕ} (μ : Measure (PlatoSpace d))
    {G : FinitePlatoSpace d → ℝ} (hGm : Measurable G) (hG : ∀ ξ, 0 ≤ G ξ) :
    ∫⁻ ξ, ‖G ξ‖ₑ ∂(platoCorrMeasure μ) =
      ∫⁻ γ, kTransformPiENN (fun ξ ↦ ENNReal.ofReal (G ξ)) γ ∂μ := by
  simp_rw [Real.eNorm_eq_ofReal (hG _)]
  exact lintegral_ofReal_platoCorrMeasure μ hGm

/-- For `μ ∈ ℳ^1_fm(Π)` and `G ∈ B_bs(Π_0)`, `G` is Bochner integrable with respect to `ρ_μ`. -/
theorem integrable_platoCorrMeasure_of_isBoundedBoundedSupportPi {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hμ : HasFiniteLocalMomentsPi μ)
    {G : FinitePlatoSpace d → ℝ} (hG : IsBoundedBoundedSupportPi G) :
    Integrable G (platoCorrMeasure μ) := by
  rcases isBoundedBoundedSupportPi_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, N, C, _, hbd⟩
  let B : Set (FinitePlatoSpace d) := ⋃ n ≤ N, platoNPoint d n ∩ platoSupportedIn d Λ
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_platoNPoint d n).inter (measurableSet_platoSupportedIn hΛm)
  have hBbdd : IsBoundedFinitePlatoSet B := isBoundedFinitePlatoSet_iff.mpr
    ⟨hBm, closure Λ, hΛc, N, fun ξ hξ ↦ by
      obtain ⟨n, hn, hc, hs⟩ := mem_iUnion₂.mp hξ
      exact mem_iUnion₂.mpr
        ⟨n, hn, hc, mem_platoSupportedIn.mpr ((mem_platoSupportedIn.mp hs).trans subset_closure)⟩⟩
  have hBfin : platoCorrMeasure μ B < ⊤ :=
    isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet.mp
      (isLocallyFiniteMeasurePi0_platoCorrMeasure hμ) B hBbdd
  refine ⟨hmG.aestronglyMeasurable, ?_⟩
  have hle : ∀ ξ : FinitePlatoSpace d,
      ‖G ξ‖ₑ ≤ B.indicator (fun _ ↦ ENNReal.ofReal C) ξ := fun ξ ↦ by
    rw [real_enorm_eq_ofReal_abs]
    by_cases hξB : ξ ∈ B
    · obtain ⟨n, hn, hc, hs⟩ := mem_iUnion₂.mp hξB
      have hcard : ξ ∈ {η : FinitePlatoSpace d | η.card ≤ N} :=
        (mem_platoNPoint.mp hc).le.trans hn
      have h1 : |G ξ| ≤ C := by simpa [hs, hcard] using hbd ξ
      rw [indicator_of_mem hξB]; exact ENNReal.ofReal_le_ofReal h1
    · have h0 : |G ξ| ≤ 0 := by
        by_cases hs : ξ ∈ platoSupportedIn d Λ
        · have hnc : ξ ∉ {η : FinitePlatoSpace d | η.card ≤ N} :=
            fun hc ↦ hξB (mem_iUnion₂.mpr ⟨ξ.card, hc, mem_platoNPoint.mpr rfl, hs⟩)
          simpa [hs, hnc] using hbd ξ
        · simpa [hs] using hbd ξ
      rw [abs_nonpos_iff.mp h0, abs_zero, ENNReal.ofReal_zero, indicator_of_notMem hξB]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator_const hBm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin

/-- For `μ ∈ ℳ^1_fm(Π)` and `G ∈ B_bs(Π_0)`, `K G` is Bochner integrable with respect to `μ`. -/
theorem integrable_kTransformPi_of_isBoundedBoundedSupportPi {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hμ : HasFiniteLocalMomentsPi μ)
    {G : FinitePlatoSpace d → ℝ} (hG : IsBoundedBoundedSupportPi G) :
    Integrable (kTransformPi G) μ := by
  have hInt := integrable_platoCorrMeasure_of_isBoundedBoundedSupportPi hμ hG
  simpa only [platoCorrMeasure_def, integral_platoKernel_eq_kTransformPi_all G] using
    Measure.integrable_integral_bind platoKernel.measurable hInt

/-- Duality identity `∫ G dρ_μ = ∫ (K G) dμ` for `μ ∈ ℳ^1_fm(Π)` and `G ∈ B_bs(Π_0)`. -/
theorem integral_platoCorrMeasure_of_isBoundedBoundedSupportPi {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hμ : HasFiniteLocalMomentsPi μ)
    {G : FinitePlatoSpace d → ℝ} (hG : IsBoundedBoundedSupportPi G) :
    ∫ ξ, G ξ ∂(platoCorrMeasure μ) = ∫ γ, kTransformPi G γ ∂μ := by
  have hInt := integrable_platoCorrMeasure_of_isBoundedBoundedSupportPi hμ hG
  rw [platoCorrMeasure_def, Measure.integral_bind platoKernel.aemeasurable hInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun γ ↦
    integral_platoKernel_of_isBoundedLocalSupportPi hG.isBoundedLocalSupportPi γ)

/-- For `μ ∈ ℳ^1_fm(Π)` and `A ∈ ℬ_b(Π_0)`, `platoPreKernel A` belongs to `L¹(Π, μ)`. -/
theorem integrable_platoPreKernel {d : ℕ} {μ : Measure (PlatoSpace d)}
    (hμ : HasFiniteLocalMomentsPi μ) {A : Set (FinitePlatoSpace d)}
    (hA : IsBoundedFinitePlatoSet A) :
    Integrable (platoPreKernel A) μ :=
  integrable_kTransformPi_of_isBoundedBoundedSupportPi hμ (isBoundedBoundedSupportPi_indicator hA)

/-- Real evaluation `(ρ_μ(A)).toReal = ∫ (K 1_A)(γ) dμ` on bounded Borel sets `A ∈ ℬ_b(Π_0)`. -/
theorem platoCorrMeasure_toReal_eq_integral_platoPreKernel {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hμ : HasFiniteLocalMomentsPi μ)
    {A : Set (FinitePlatoSpace d)} (hA : IsBoundedFinitePlatoSet A) :
    (platoCorrMeasure μ A).toReal = ∫ γ, platoPreKernel A γ ∂μ := by
  have h1 := integral_platoCorrMeasure_of_isBoundedBoundedSupportPi hμ
    (isBoundedBoundedSupportPi_indicator hA)
  rwa [integral_indicator_one hA.measurableSet, Measure.real_def] at h1

/-- Direct integral representation `ρ_μ(A) = ENNReal.ofReal (∫ (K 1_A)(γ) dμ)` for `μ ∈ ℳ^1_fm(Π)`
and `A ∈ ℬ_b(Π_0)`. -/
theorem platoCorrMeasure_eq_integral_platoPreKernel {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hμ : HasFiniteLocalMomentsPi μ)
    {A : Set (FinitePlatoSpace d)} (hA : IsBoundedFinitePlatoSet A) :
    platoCorrMeasure μ A = ENNReal.ofReal (∫ γ, platoPreKernel A γ ∂μ) := by
  have hfin : platoCorrMeasure μ A < ⊤ :=
    isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet.mp
      (isLocallyFiniteMeasurePi0_platoCorrMeasure hμ) A hA
  rw [← platoCorrMeasure_toReal_eq_integral_platoPreKernel hμ hA, ENNReal.ofReal_toReal hfin.ne]

/-- Dual operator `K^* : ℳ^1_fm(Π) → ℳ_lf(Π_0)` sending `μ` to its correlation measure `ρ_μ`. -/
def kTransformDualPi {d : ℕ}
    (μ : {ν : Measure (PlatoSpace d) // HasFiniteLocalMomentsPi ν}) :
    {ρ : Measure (FinitePlatoSpace d) // IsLocallyFiniteMeasurePi0 ρ} :=
  ⟨platoCorrMeasure μ.1, isLocallyFiniteMeasurePi0_platoCorrMeasure μ.2⟩

theorem kTransformDualPi_def {d : ℕ}
    (μ : {ν : Measure (PlatoSpace d) // HasFiniteLocalMomentsPi ν}) :
    kTransformDualPi μ = ⟨platoCorrMeasure μ.1, isLocallyFiniteMeasurePi0_platoCorrMeasure μ.2⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_kTransformDualPi {d : ℕ}
    (μ : {ν : Measure (PlatoSpace d) // HasFiniteLocalMomentsPi ν}) :
    (kTransformDualPi μ).1 = platoCorrMeasure μ.1 := (rfl)

end CorrelationMeasures

/-! ### 4. `L¹` extension of `K` and `⋆`-convolution on `L¹` (Lemma 3.18, Thm. 3.19, Prop. 3.20) -/

section L1ExtensionAndConvolution

/-- Pointwise triangle inequality `|(K G)(γ)| ≤ (K |G|)(γ)` for every `G : Π_0 → ℝ` and `γ ∈ Π`. -/
theorem abs_kTransformPi_le_kTransformPi_abs {d : ℕ} (G : FinitePlatoSpace d → ℝ)
    (γ : PlatoSpace d) :
    |kTransformPi G γ| ≤ kTransformPi (fun ξ ↦ |G ξ|) γ := by
  rw [← integral_platoKernel_eq_kTransformPi_all G γ,
    ← integral_platoKernel_eq_kTransformPi_all (fun ξ ↦ |G ξ|) γ, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm G

/-- For every `G ∈ L¹(Π_0, ρ_μ)`, the series `∑_{ξ ⋐ γ} ‖G(ξ)‖` converges for `μ`-almost every
`γ ∈ Π`. -/
theorem ae_summable_norm_finSub_of_integrable {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoCorrMeasure μ)) :
    ∀ᵐ γ ∂μ, Summable (fun ξ : FinSub γ ↦ ‖G ξ.1‖) := by
  rw [platoCorrMeasure_def] at hG
  filter_upwards [((Measure.integrable_bind_iff platoKernel.measurable hG.1).mp hG).1] with γ hγ
  exact integrable_platoKernel_iff.mp hγ

/-- For every `G ∈ L¹(Π_0, ρ_μ)`, `K |G|` belongs to `L¹(Π, μ)`. -/
theorem integrable_kTransformPi_abs_of_integrable {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoCorrMeasure μ)) :
    Integrable (kTransformPi (fun ξ ↦ |G ξ|)) μ := by
  rw [platoCorrMeasure_def] at hG
  have h := ((Measure.integrable_bind_iff platoKernel.measurable hG.1).mp hG).2
  simpa only [Real.norm_eq_abs, integral_platoKernel_eq_kTransformPi_all (fun ξ ↦ |G ξ|)] using h

/-- For every `G ∈ L¹(Π_0, ρ_μ)`, `K G` belongs to `L¹(Π, μ)`. -/
theorem integrable_kTransformPi_of_integrable {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoCorrMeasure μ)) :
    Integrable (kTransformPi G) μ := by
  rw [platoCorrMeasure_def] at hG
  simpa only [integral_platoKernel_eq_kTransformPi_all G] using
    Measure.integrable_integral_bind platoKernel.measurable hG

/-- Extension of the duality identity `∫ G dρ_μ = ∫ (K G) dμ` to all `G ∈ L¹(Π_0, ρ_μ)`. -/
theorem integral_platoCorrMeasure_eq_integral_kTransformPi {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoCorrMeasure μ)) :
    ∫ ξ, G ξ ∂(platoCorrMeasure μ) = ∫ γ, kTransformPi G γ ∂μ := by
  rw [platoCorrMeasure_def] at hG ⊢
  rw [Measure.integral_bind platoKernel.aemeasurable hG]
  exact integral_congr_ae (Filter.Eventually.of_forall fun γ ↦
    integral_platoKernel_eq_kTransformPi_all G γ)

/-- `L¹` norm bound `∫ |K G| dμ ≤ ∫ (K |G|) dμ` and norm identity `∫ (K |G|) dμ = ∫ |G| dρ_μ` for
`G ∈ L¹(Π_0, ρ_μ)`. -/
theorem l1Norm_kTransformPi_le {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoCorrMeasure μ)) :
    ∫ γ, |kTransformPi G γ| ∂μ ≤ ∫ γ, kTransformPi (fun ξ ↦ |G ξ|) γ ∂μ ∧
      ∫ γ, kTransformPi (fun ξ ↦ |G ξ|) γ ∂μ = ∫ ξ, |G ξ| ∂(platoCorrMeasure μ) := by
  refine ⟨integral_mono (integrable_kTransformPi_of_integrable hG).abs
    (integrable_kTransformPi_abs_of_integrable hG) (abs_kTransformPi_le_kTransformPi_abs G), ?_⟩
  exact (integral_platoCorrMeasure_eq_integral_kTransformPi hG.abs).symm

/-- Contraction bound `‖K G‖_{L¹(μ)} ≤ ‖G‖_{L¹(ρ_μ)}` in `eLpNorm` for `G ∈ L¹(Π_0, ρ_μ)`. -/
theorem eLpNorm_one_kTransformPi_le {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : FinitePlatoSpace d → ℝ} (hG : Integrable G (platoCorrMeasure μ)) :
    eLpNorm (kTransformPi G) 1 μ ≤ eLpNorm G 1 (platoCorrMeasure μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_kTransformPi_of_integrable hG).1,
    eLpNorm_one_eq_lintegral_eNorm hG.1]
  have h1 : ∀ γ : PlatoSpace d,
      ‖kTransformPi G γ‖ₑ ≤ ENNReal.ofReal (kTransformPi (fun ξ ↦ |G ξ|) γ) := fun γ ↦ by
    rw [real_enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_kTransformPi_le_kTransformPi_abs G γ)
  have hIntAbs := integrable_kTransformPi_abs_of_integrable hG
  have hnn : 0 ≤ᶠ[ae μ] kTransformPi (fun ξ ↦ |G ξ|) :=
    Filter.Eventually.of_forall fun γ ↦ kTransformPi_nonneg (fun ξ ↦ abs_nonneg _) γ
  have hnnG : 0 ≤ᶠ[ae (platoCorrMeasure μ)] fun ξ ↦ |G ξ| :=
    Filter.Eventually.of_forall fun ξ ↦ abs_nonneg _
  calc ∫⁻ γ, ‖kTransformPi G γ‖ₑ ∂μ
      ≤ ∫⁻ γ, ENNReal.ofReal (kTransformPi (fun ξ ↦ |G ξ|) γ) ∂μ := lintegral_mono h1
    _ = ENNReal.ofReal (∫ γ, kTransformPi (fun ξ ↦ |G ξ|) γ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hIntAbs hnn).symm
    _ = ENNReal.ofReal (∫ ξ, |G ξ| ∂(platoCorrMeasure μ)) := by
          rw [(l1Norm_kTransformPi_le hG).2]
    _ = ∫⁻ ξ, ENNReal.ofReal |G ξ| ∂(platoCorrMeasure μ) :=
          ofReal_integral_eq_lintegral_ofReal hG.abs hnnG
    _ = ∫⁻ ξ, ‖G ξ‖ₑ ∂(platoCorrMeasure μ) :=
          lintegral_congr fun ξ ↦ (real_enorm_eq_ofReal_abs (G ξ)).symm

/-- Continuity of `K : L¹(Π_0, ρ_μ) → L¹(Π, μ)`: convergence `G_n → H` in `L¹(Π_0, ρ_μ)` implies
convergence `K G_n → K H` in `L¹(Π, μ)`. -/
theorem tendsto_eLpNorm_one_kTransformPi {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G : ℕ → FinitePlatoSpace d → ℝ} {H : FinitePlatoSpace d → ℝ}
    (hG : ∀ n, Integrable (G n) (platoCorrMeasure μ))
    (hH : Integrable H (platoCorrMeasure μ))
    (htend : Tendsto (fun n ↦ eLpNorm (G n - H) 1 (platoCorrMeasure μ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (kTransformPi (G n) - kTransformPi H) 1 μ) atTop (𝓝 0) := by
  have hae : ∀ n, (kTransformPi (G n) - kTransformPi H : PlatoSpace d → ℝ) =ᵐ[μ]
      kTransformPi (G n - H) := fun n ↦ by
    filter_upwards [ae_summable_norm_finSub_of_integrable (hG n),
      ae_summable_norm_finSub_of_integrable hH] with γ hsG hsH
    change kTransformPi (G n) γ - kTransformPi H γ = kTransformPi (fun ξ ↦ G n ξ - H ξ) γ
    rw [kTransformPi_def, kTransformPi_def, kTransformPi_def,
      ← (summable_norm_iff.mp hsG).tsum_sub (summable_norm_iff.mp hsH)]
  have hle : ∀ n, eLpNorm (kTransformPi (G n) - kTransformPi H) 1 μ ≤
      eLpNorm (G n - H) 1 (platoCorrMeasure μ) := fun n ↦ by
    rw [eLpNorm_congr_ae (hae n)]
    exact eLpNorm_one_kTransformPi_le ((hG n).sub hH)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ ↦ (0 : ℝ≥0∞))
    tendsto_const_nhds htend (fun _ ↦ zero_le) hle

/-- If `μ ∈ ℳ^1_fm(Π)` and a sequence `G_n ∈ B_bs(Π_0)` converges in `L¹(Π_0, ρ_μ)` to `H`, then
every `K G_n` belongs to `L¹(Π, μ)` and `K G_n` converges in `L¹(Π, μ)`. -/
theorem exists_integrable_tendsto_kTransformPi_of_isBoundedBoundedSupportPi {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hμ : HasFiniteLocalMomentsPi μ)
    {G : ℕ → FinitePlatoSpace d → ℝ} (hG : ∀ n, IsBoundedBoundedSupportPi (G n))
    {H : FinitePlatoSpace d → ℝ} (hH : Integrable H (platoCorrMeasure μ))
    (htend : Tendsto (fun n ↦ eLpNorm (G n - H) 1 (platoCorrMeasure μ)) atTop (𝓝 0)) :
    (∀ n, Integrable (kTransformPi (G n)) μ) ∧
      ∃ F : PlatoSpace d → ℝ, Integrable F μ ∧
        Tendsto (fun n ↦ eLpNorm (kTransformPi (G n) - F) 1 μ) atTop (𝓝 0) :=
  ⟨fun n ↦ integrable_kTransformPi_of_isBoundedBoundedSupportPi hμ (hG n),
    kTransformPi H, integrable_kTransformPi_of_integrable hH,
    tendsto_eLpNorm_one_kTransformPi
      (fun n ↦ integrable_platoCorrMeasure_of_isBoundedBoundedSupportPi hμ (hG n)) hH htend⟩

private lemma abs_starConvPi_le {d : ℕ} (G₁ G₂ : FinitePlatoSpace d → ℝ)
    (ξ : FinitePlatoSpace d) :
    |starConvPi G₁ G₂ ξ| ≤ starConvPi (fun η ↦ |G₁ η|) (fun η ↦ |G₂ η|) ξ := by
  rw [starConvPi_eq_three_partitions, starConvPi_eq_three_partitions]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_mul]

private lemma starConvPi_nonneg {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) (ξ : FinitePlatoSpace d) :
    0 ≤ starConvPi G₁ G₂ ξ := by
  rw [starConvPi_eq_three_partitions]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (h₁ _) (h₂ _)

private lemma starConvPi_sub_left {d : ℕ} (G₁ H₁ G₂ : FinitePlatoSpace d → ℝ)
    (ξ : FinitePlatoSpace d) :
    starConvPi (fun η ↦ G₁ η - H₁ η) G₂ ξ = starConvPi G₁ G₂ ξ - starConvPi H₁ G₂ ξ := by
  simp_rw [starConvPi_eq_three_partitions, sub_mul]
  exact Finset.sum_sub_distrib _ _

private lemma starConvPi_sub_right {d : ℕ} (G₁ G₂ H₂ : FinitePlatoSpace d → ℝ)
    (ξ : FinitePlatoSpace d) :
    starConvPi G₁ (fun η ↦ G₂ η - H₂ η) ξ = starConvPi G₁ G₂ ξ - starConvPi G₁ H₂ ξ := by
  simp_rw [starConvPi_eq_three_partitions, mul_sub]
  exact Finset.sum_sub_distrib _ _

private lemma kTransformPi_starConvPi_toPlato {d : ℕ} (G₁ G₂ : FinitePlatoSpace d → ℝ)
    (η : FinitePlatoSpace d) :
    kTransformPi (starConvPi G₁ G₂) η.toPlato =
      kTransformPi G₁ η.toPlato * kTransformPi G₂ η.toPlato := by
  classical
  let S := η.pts
  have hSfin : S.Finite := by
    rw [show S = η.toPlato.pts from FinitePlatoSpace.pts_def η]; exact η.finite_pts
  have hSc : IsCompact S := hSfin.isCompact
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hsubfin : (platoSupportedIn d S).Finite := by
    let f : platoSupportedIn d S → η.toFinset.powerset := fun ξ ↦
      ⟨ξ.1.toFinset, Finset.mem_powerset.mpr fun p hp ↦
        FinitePlatoSpace.mem_toFinset.mpr
          ((mem_platoSupportedIn.mp ξ.2) (FinitePlatoSpace.mem_toFinset.mp hp))⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective f fun _ _ h ↦
      Subtype.ext (FinitePlatoSpace.toFinset_injective (congrArg Subtype.val h)))
  have hmeas_ind : ∀ H : FinitePlatoSpace d → ℝ,
      Measurable ((platoSupportedIn d S).indicator H) := fun H ↦ by
    have heq : (platoSupportedIn d S).indicator H =
        fun ζ ↦ ∑ ξ ∈ hsubfin.toFinset,
          ({ξ} : Set (FinitePlatoSpace d)).indicator (fun _ ↦ H ξ) ζ := by
      ext ζ
      by_cases hζ : ζ ∈ platoSupportedIn d S
      · rw [indicator_of_mem hζ,
          Finset.sum_eq_single ζ
            (fun ξ _ hξζ ↦ indicator_of_notMem (mem_singleton_iff.not.mpr (Ne.symm hξζ)) _)
            (fun hnot ↦ False.elim (hnot (hsubfin.mem_toFinset.mpr hζ))),
          indicator_of_mem (mem_singleton ζ)]
      · rw [indicator_of_notMem hζ, Finset.sum_eq_zero fun ξ hξ ↦
          indicator_of_notMem (mem_singleton_iff.not.mpr fun h ↦
            hζ (by rw [h]; exact hsubfin.mem_toFinset.mp hξ)) _]
    rw [heq]
    exact Finset.measurable_sum _ fun ξ _ ↦
      measurable_const.indicator (measurableSet_singleton ξ)
  let G₁' := (platoSupportedIn d S).indicator G₁
  let G₂' := (platoSupportedIn d S).indicator G₂
  have hloc₁ : IsLocallySupportedPi G₁' := isLocallySupportedPi_iff.mpr
    ⟨hmeas_ind G₁, S, hSm, hSc.isClosed.closure_eq.symm ▸ hSc,
      fun _ hξ ↦ indicator_of_notMem hξ _⟩
  have hloc₂ : IsLocallySupportedPi G₂' := isLocallySupportedPi_iff.mpr
    ⟨hmeas_ind G₂, S, hSm, hSc.isClosed.closure_eq.symm ▸ hSc,
      fun _ hξ ↦ indicator_of_notMem hξ _⟩
  have hid := kTransformPi_starConvPi hloc₁ hloc₂ η.toPlato
  have hmem : ∀ ξ : FinSub η.toPlato, ξ.1 ∈ platoSupportedIn d S := fun ξ ↦
    mem_platoSupportedIn.mpr
      (by rw [show S = η.toPlato.pts from FinitePlatoSpace.pts_def η]; exact ξ.2)
  have hwin : ∀ (ξ : FinSub η.toPlato) (U : Set (PhaseSpace d)),
      ξ.1.window U ∈ platoSupportedIn d S := fun ξ U ↦ by
    rw [mem_platoSupportedIn, FinitePlatoSpace.pts_window]
    exact inter_subset_left.trans (mem_platoSupportedIn.mp (hmem ξ))
  have heq₁ : kTransformPi G₁' η.toPlato = kTransformPi G₁ η.toPlato := by
    rw [kTransformPi_def, kTransformPi_def]
    exact tsum_congr fun ξ ↦ indicator_of_mem (hmem ξ) _
  have heq₂ : kTransformPi G₂' η.toPlato = kTransformPi G₂ η.toPlato := by
    rw [kTransformPi_def, kTransformPi_def]
    exact tsum_congr fun ξ ↦ indicator_of_mem (hmem ξ) _
  have heq_conv : kTransformPi (starConvPi G₁' G₂') η.toPlato =
      kTransformPi (starConvPi G₁ G₂) η.toPlato := by
    rw [kTransformPi_def, kTransformPi_def]
    refine tsum_congr fun ξ ↦ ?_
    rw [starConvPi_eq_three_partitions, starConvPi_eq_three_partitions]
    exact Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [G₁', G₂']
      rw [indicator_of_mem (hwin ξ _), indicator_of_mem (hwin ξ _)]
  rwa [heq_conv, heq₁, heq₂] at hid

/-- Extended nonnegative `⋆`-convolution identity for arbitrary nonnegative functions
`G₁, G₂ : Π_0 → ℝ` and every `γ ∈ Π`. -/
theorem kTransformPiENN_ofReal_starConvPi_of_nonneg {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) (γ : PlatoSpace d) :
    kTransformPiENN (fun ξ ↦ ENNReal.ofReal (starConvPi G₁ G₂ ξ)) γ =
      kTransformPiENN (fun ξ ↦ ENNReal.ofReal (G₁ ξ)) γ *
        kTransformPiENN (fun ξ ↦ ENNReal.ofReal (G₂ ξ)) γ := by
  classical
  let toSub : Finset γ.pts → FinSub γ := fun s ↦
    ⟨FinitePlatoSpace.ofFinset (s.image Subtype.val) fun p₁ hp₁ p₂ hp₂ hx ↦ by
        rcases Finset.mem_image.mp hp₁ with ⟨q₁, -, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨q₂, -, rfl⟩
        exact plato_isPinpointed γ q₁.2 q₂.2 hx,
      by rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image]; rintro _ ⟨q, -, rfl⟩; exact q.2⟩
  let toSubFin : FinSub γ → Finset γ.pts :=
    fun ξ ↦ ξ.1.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  have htoSub_toSubFin : ∀ ξ : FinSub γ, toSub (toSubFin ξ) = ξ := fun ξ ↦
    Subtype.ext (FinitePlatoSpace.ext_pts (by
      rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image]
      ext p; simp only [mem_image, Finset.mem_coe]
      exact ⟨by rintro ⟨q, hq, rfl⟩
                exact FinitePlatoSpace.mem_toFinset.mp (Finset.mem_preimage.mp hq),
        fun hp ↦ ⟨⟨p, ξ.2 hp⟩,
          Finset.mem_preimage.mpr (FinitePlatoSpace.mem_toFinset.mpr hp), rfl⟩⟩))
  have hinj : Injective toSub := fun s₁ s₂ heq ↦ by
    have hpts := congrArg (fun ξ : FinSub γ ↦ ξ.1.pts) heq
    simp only [toSub, FinitePlatoSpace.pts_ofFinset, Finset.coe_image] at hpts
    ext p; simpa [Subtype.val_injective.mem_set_image] using
      show p.1 ∈ Subtype.val '' (s₁ : Set γ.pts) ↔ p.1 ∈ Subtype.val '' (s₂ : Set γ.pts) by
        rw [hpts]
  have hsub_eq : ∀ H : FinitePlatoSpace d → ℝ, (∀ ξ, 0 ≤ H ξ) → ∀ S : Finset γ.pts,
      ENNReal.ofReal (kTransformPi H (toSub S).1.toPlato) =
        ∑ ξ ∈ S.powerset.image toSub, ENNReal.ofReal (H ξ.1) := fun H hH S ↦ by
    rw [kTransformPi_toPlato_eq_sum_powerset, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hH _,
      Finset.sum_image hinj.injOn]
    have htf : (toSub S).1.toFinset = S.image Subtype.val :=
      FinitePlatoSpace.toFinset_ofFinset _ _
    rw [htf]
    refine Finset.sum_bij (fun u _ ↦ u.preimage Subtype.val Subtype.val_injective.injOn)
      (fun u hu ↦ Finset.mem_powerset.mpr fun q hq ↦ by
        rcases Finset.mem_image.mp (Finset.mem_powerset.mp hu (Finset.mem_preimage.mp hq)) with
          ⟨r, hr, hreq⟩
        exact Subtype.ext hreq ▸ hr)
      (fun u₁ hu₁ u₂ hu₂ heq ↦ by
        ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
        · rcases Finset.mem_image.mp (Finset.mem_powerset.mp hu₁ hp) with ⟨q, -, rfl⟩
          exact Finset.mem_preimage.mp (heq ▸ Finset.mem_preimage.mpr hp)
        · rcases Finset.mem_image.mp (Finset.mem_powerset.mp hu₂ hp) with ⟨q, -, rfl⟩
          exact Finset.mem_preimage.mp (heq.symm ▸ Finset.mem_preimage.mpr hp))
      (fun t ht ↦ ⟨t.image Subtype.val,
        Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp ht)),
        by ext q; simp [Subtype.val_injective.eq_iff]⟩)
      (fun u hu ↦ congrArg (ENNReal.ofReal ∘ H) (FinitePlatoSpace.ext_pts (by
        rw [FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_ofFinset,
          FinitePlatoSpace.pts_ofFinset, Finset.coe_image, Finset.coe_image]
        ext p; refine ⟨fun ⟨_, hp⟩ ↦ ⟨⟨p, ?_⟩, Finset.mem_preimage.mpr hp, rfl⟩, ?_⟩
        · rcases Finset.mem_image.mp (Finset.mem_powerset.mp hu hp) with ⟨q, _, rfl⟩; exact q.2
        · rintro ⟨q, hq, rfl⟩
          have hqu : q.1 ∈ u := Finset.mem_preimage.mp hq
          refine ⟨mem_image_of_mem _ ?_, hqu⟩
          rcases Finset.mem_image.mp (Finset.mem_powerset.mp hu hqu) with ⟨r, hr, hreq⟩
          exact Finset.mem_coe.mpr (Subtype.ext hreq ▸ hr))))
  have htsum_eq_iSup : ∀ H : FinitePlatoSpace d → ℝ, (∀ ξ, 0 ≤ H ξ) →
      kTransformPiENN (fun ξ ↦ ENNReal.ofReal (H ξ)) γ =
        ⨆ S : Finset γ.pts, ENNReal.ofReal (kTransformPi H (toSub S).1.toPlato) := fun H hH ↦ by
    rw [kTransformPiENN_def, tsum_eq_iSup_sum]
    simp_rw [hsub_eq H hH]
    refine le_antisymm (iSup_le fun F ↦ ?_) (iSup_le fun S ↦ le_iSup
      (fun F : Finset (FinSub γ) ↦ ∑ ξ ∈ F, ENNReal.ofReal (H ξ.1)) (S.powerset.image toSub))
    let S := F.biUnion toSubFin
    refine (Finset.sum_le_sum_of_subset fun ξ hξ ↦ ?_).trans
      (le_iSup (fun T : Finset γ.pts ↦ ∑ ζ ∈ T.powerset.image toSub, ENNReal.ofReal (H ζ.1)) S)
    exact Finset.mem_image.mpr ⟨toSubFin ξ,
      Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem toSubFin hξ), htoSub_toSubFin ξ⟩
  rw [htsum_eq_iSup _ (starConvPi_nonneg h₁ h₂), htsum_eq_iSup _ h₁, htsum_eq_iSup _ h₂]
  have hmono : ∀ H : FinitePlatoSpace d → ℝ, (∀ ξ, 0 ≤ H ξ) →
      Monotone (fun S : Finset γ.pts ↦ ENNReal.ofReal (kTransformPi H (toSub S).1.toPlato)) :=
    fun H hH S₁ S₂ hsub ↦ by
      dsimp only
      rw [hsub_eq H hH S₁, hsub_eq H hH S₂]
      exact Finset.sum_le_sum_of_subset
        (Finset.image_subset_image (Finset.powerset_mono.mpr hsub))
  let f₁ : Finset γ.pts → ℝ≥0∞ :=
    fun S ↦ ENNReal.ofReal (kTransformPi G₁ (toSub S).1.toPlato)
  let f₂ : Finset γ.pts → ℝ≥0∞ :=
    fun S ↦ ENNReal.ofReal (kTransformPi G₂ (toSub S).1.toPlato)
  have hmul_iSup : (⨆ S, f₁ S) * (⨆ T, f₂ T) = ⨆ S, f₁ S * f₂ S := by
    rw [ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun S ↦ iSup_le fun T ↦ ?_)
      (iSup_le fun S ↦ le_iSup₂ (f := fun U V ↦ f₁ U * f₂ V) S S)
    exact (mul_le_mul' (hmono G₁ h₁ Finset.subset_union_left)
      (hmono G₂ h₂ Finset.subset_union_right)).trans (le_iSup (fun U ↦ f₁ U * f₂ U) (S ∪ T))
  change (⨆ S : Finset γ.pts,
      ENNReal.ofReal (kTransformPi (starConvPi G₁ G₂) (toSub S).1.toPlato)) =
    (⨆ S, f₁ S) * (⨆ T, f₂ T)
  rw [hmul_iSup]
  refine iSup_congr fun S ↦ ?_
  dsimp only [f₁, f₂]
  rw [← ENNReal.ofReal_mul (kTransformPi_nonneg h₁ _), kTransformPi_starConvPi_toPlato]

private lemma kTransformPi_starConvPi_of_summable_nonneg {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) {γ : PlatoSpace d}
    (hs₁ : Summable (fun ξ : FinSub γ ↦ G₁ ξ.1))
    (hs₂ : Summable (fun ξ : FinSub γ ↦ G₂ ξ.1)) :
    Summable (fun ξ : FinSub γ ↦ starConvPi G₁ G₂ ξ.1) ∧
      kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  have henn := kTransformPiENN_ofReal_starConvPi_of_nonneg h₁ h₂ γ
  have hts₁ := ENNReal.ofReal_tsum_of_nonneg (f := fun ξ : FinSub γ ↦ G₁ ξ.1)
    (fun ξ ↦ h₁ ξ.1) hs₁
  have hts₂ := ENNReal.ofReal_tsum_of_nonneg (f := fun ξ : FinSub γ ↦ G₂ ξ.1)
    (fun ξ ↦ h₂ ξ.1) hs₂
  have hmul := ENNReal.ofReal_mul (p := ∑' ξ : FinSub γ, G₁ ξ.1) (q := ∑' ξ : FinSub γ, G₂ ξ.1)
    (tsum_nonneg fun ξ ↦ h₁ ξ.1)
  rw [kTransformPiENN_def, kTransformPiENN_def, kTransformPiENN_def,
    ← hts₁, ← hts₂, ← hmul] at henn
  have hne_top : (∑' ξ : FinSub γ, ENNReal.ofReal (starConvPi G₁ G₂ ξ.1)) ≠ ⊤ := by
    rw [henn]; exact ENNReal.ofReal_ne_top
  have hsum_nn : Summable (fun ξ : FinSub γ ↦ Real.toNNReal (starConvPi G₁ G₂ ξ.1)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hne_top)
  have hsum : Summable (fun ξ : FinSub γ ↦ starConvPi G₁ G₂ ξ.1) :=
    (NNReal.summable_coe.mpr hsum_nn).congr fun ξ ↦
      Real.coe_toNNReal _ (starConvPi_nonneg h₁ h₂ ξ.1)
  refine ⟨hsum, ?_⟩
  have htsc := ENNReal.ofReal_tsum_of_nonneg
    (f := fun ξ : FinSub γ ↦ starConvPi G₁ G₂ ξ.1)
    (fun ξ ↦ starConvPi_nonneg h₁ h₂ ξ.1) hsum
  rw [← htsc] at henn
  have htr := congrArg ENNReal.toReal henn
  have hnn_c : 0 ≤ ∑' ξ : FinSub γ, starConvPi G₁ G₂ ξ.1 :=
    tsum_nonneg fun ξ ↦ starConvPi_nonneg h₁ h₂ ξ.1
  have hnn_m : 0 ≤ (∑' ξ : FinSub γ, G₁ ξ.1) * (∑' ξ : FinSub γ, G₂ ξ.1) :=
    mul_nonneg (tsum_nonneg fun ξ ↦ h₁ ξ.1) (tsum_nonneg fun ξ ↦ h₂ ξ.1)
  rwa [ENNReal.toReal_ofReal hnn_c, ENNReal.toReal_ofReal hnn_m,
    ← kTransformPi_def, ← kTransformPi_def, ← kTransformPi_def] at htr

private lemma kTransformPi_starConvPi_of_summable_abs {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    {γ : PlatoSpace d}
    (hs₁ : Summable (fun ξ : FinSub γ ↦ |G₁ ξ.1|))
    (hs₂ : Summable (fun ξ : FinSub γ ↦ |G₂ ξ.1|)) :
    Summable (fun ξ : FinSub γ ↦ |starConvPi G₁ G₂ ξ.1|) ∧
      kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  let P₁ : FinitePlatoSpace d → ℝ := fun ξ ↦ max (G₁ ξ) 0
  let N₁ : FinitePlatoSpace d → ℝ := fun ξ ↦ max (-G₁ ξ) 0
  let P₂ : FinitePlatoSpace d → ℝ := fun ξ ↦ max (G₂ ξ) 0
  let N₂ : FinitePlatoSpace d → ℝ := fun ξ ↦ max (-G₂ ξ) 0
  have hP₁_nn : ∀ ξ, 0 ≤ P₁ ξ := fun _ ↦ le_max_right _ _
  have hN₁_nn : ∀ ξ, 0 ≤ N₁ ξ := fun _ ↦ le_max_right _ _
  have hP₂_nn : ∀ ξ, 0 ≤ P₂ ξ := fun _ ↦ le_max_right _ _
  have hN₂_nn : ∀ ξ, 0 ≤ N₂ ξ := fun _ ↦ le_max_right _ _
  have hsP₁ : Summable (fun ξ : FinSub γ ↦ P₁ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hP₁_nn _)
      (fun ξ ↦ max_le (le_abs_self _) (abs_nonneg _)) hs₁
  have hsN₁ : Summable (fun ξ : FinSub γ ↦ N₁ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hN₁_nn _)
      (fun ξ ↦ max_le (neg_le_abs _) (abs_nonneg _)) hs₁
  have hsP₂ : Summable (fun ξ : FinSub γ ↦ P₂ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hP₂_nn _)
      (fun ξ ↦ max_le (le_abs_self _) (abs_nonneg _)) hs₂
  have hsN₂ : Summable (fun ξ : FinSub γ ↦ N₂ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hN₂_nn _)
      (fun ξ ↦ max_le (neg_le_abs _) (abs_nonneg _)) hs₂
  obtain ⟨hPP_s, hPP_eq⟩ := kTransformPi_starConvPi_of_summable_nonneg hP₁_nn hP₂_nn hsP₁ hsP₂
  obtain ⟨hPN_s, hPN_eq⟩ := kTransformPi_starConvPi_of_summable_nonneg hP₁_nn hN₂_nn hsP₁ hsN₂
  obtain ⟨hNP_s, hNP_eq⟩ := kTransformPi_starConvPi_of_summable_nonneg hN₁_nn hP₂_nn hsN₁ hsP₂
  obtain ⟨hNN_s, hNN_eq⟩ := kTransformPi_starConvPi_of_summable_nonneg hN₁_nn hN₂_nn hsN₁ hsN₂
  obtain ⟨habs_s, _⟩ := kTransformPi_starConvPi_of_summable_nonneg
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hs₁ hs₂
  have hs_conv_abs : Summable (fun ξ : FinSub γ ↦ |starConvPi G₁ G₂ ξ.1|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ξ ↦ abs_starConvPi_le G₁ G₂ ξ.1) habs_s
  refine ⟨hs_conv_abs, ?_⟩
  have hG₁_eq : G₁ = fun ξ ↦ P₁ ξ - N₁ ξ :=
    funext fun ξ ↦ (max_zero_sub_max_neg_zero_eq_self (G₁ ξ)).symm
  have hG₂_eq : G₂ = fun ξ ↦ P₂ ξ - N₂ ξ :=
    funext fun ξ ↦ (max_zero_sub_max_neg_zero_eq_self (G₂ ξ)).symm
  have hconv_decomp : ∀ ξ : FinitePlatoSpace d,
      starConvPi G₁ G₂ ξ =
        (starConvPi P₁ P₂ ξ - starConvPi P₁ N₂ ξ) -
          (starConvPi N₁ P₂ ξ - starConvPi N₁ N₂ ξ) := fun ξ ↦ by
    conv_lhs => rw [hG₁_eq, hG₂_eq]
    rw [starConvPi_sub_left, starConvPi_sub_right, starConvPi_sub_right]
  have hK₁ : kTransformPi G₁ γ = kTransformPi P₁ γ - kTransformPi N₁ γ := by
    conv_lhs => rw [hG₁_eq]
    rw [kTransformPi_def, kTransformPi_def, kTransformPi_def, hsP₁.tsum_sub hsN₁]
  have hK₂ : kTransformPi G₂ γ = kTransformPi P₂ γ - kTransformPi N₂ γ := by
    conv_lhs => rw [hG₂_eq]
    rw [kTransformPi_def, kTransformPi_def, kTransformPi_def, hsP₂.tsum_sub hsN₂]
  rw [kTransformPi_def]
  simp_rw [hconv_decomp]
  rw [(hPP_s.sub hPN_s).tsum_sub (hNP_s.sub hNN_s), hPP_s.tsum_sub hPN_s, hNP_s.tsum_sub hNN_s,
    ← kTransformPi_def, ← kTransformPi_def, ← kTransformPi_def, ← kTransformPi_def,
    hPP_eq, hPN_eq, hNP_eq, hNN_eq, hK₁, hK₂]
  ring

private lemma kTransformPi_starConvPi_of_summable_starConv_abs {d : ℕ}
    {G₁ G₂ : FinitePlatoSpace d → ℝ} {γ : PlatoSpace d}
    (hs : Summable (fun ξ : FinSub γ ↦ starConvPi (fun η ↦ |G₁ η|) (fun η ↦ |G₂ η|) ξ.1)) :
    Summable (fun ξ : FinSub γ ↦ |starConvPi G₁ G₂ ξ.1|) ∧
      kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  have hs_abs : Summable (fun ξ : FinSub γ ↦ |starConvPi G₁ G₂ ξ.1|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ξ ↦ abs_starConvPi_le G₁ G₂ ξ.1) hs
  by_cases h₁0 : ∀ ξ : FinSub γ, G₁ ξ.1 = 0
  · refine ⟨hs_abs, ?_⟩
    have hc0 : ∀ ξ : FinSub γ, starConvPi G₁ G₂ ξ.1 = 0 := fun ξ ↦ by
      rw [starConvPi_eq_three_partitions]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hsub : (ξ.1.window ((p.1 : Set _) ∪ p.2.1)).pts ⊆ γ.pts := by
        rw [FinitePlatoSpace.pts_window]; exact inter_subset_left.trans ξ.2
      rw [h₁0 ⟨_, hsub⟩, zero_mul]
    simp [kTransformPi_def, h₁0, hc0]
  · by_cases h₂0 : ∀ ξ : FinSub γ, G₂ ξ.1 = 0
    · refine ⟨hs_abs, ?_⟩
      have hc0 : ∀ ξ : FinSub γ, starConvPi G₁ G₂ ξ.1 = 0 := fun ξ ↦ by
        rw [starConvPi_eq_three_partitions]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hsub : (ξ.1.window ((p.2.1 : Set _) ∪ p.2.2)).pts ⊆ γ.pts := by
          rw [FinitePlatoSpace.pts_window]; exact inter_subset_left.trans ξ.2
        rw [h₂0 ⟨_, hsub⟩, mul_zero]
      simp [kTransformPi_def, h₂0, hc0]
    · push Not at h₁0 h₂0
      obtain ⟨ξ₁, hξ₁⟩ := h₁0
      obtain ⟨ξ₂, hξ₂⟩ := h₂0
      have henn := kTransformPiENN_ofReal_starConvPi_of_nonneg
        (G₁ := fun η ↦ |G₁ η|) (G₂ := fun η ↦ |G₂ η|)
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) γ
      have htsc := ENNReal.ofReal_tsum_of_nonneg
        (f := fun ξ : FinSub γ ↦ starConvPi (fun η ↦ |G₁ η|) (fun η ↦ |G₂ η|) ξ.1)
        (fun ξ ↦ starConvPi_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) ξ.1) hs
      rw [kTransformPiENN_def, ← htsc] at henn
      have hprod_lt : kTransformPiENN (fun ξ ↦ ENNReal.ofReal |G₁ ξ|) γ *
          kTransformPiENN (fun ξ ↦ ENNReal.ofReal |G₂ ξ|) γ < ⊤ := by
        rw [← henn]; exact ENNReal.ofReal_lt_top
      have hpos₁ : 0 < kTransformPiENN (fun ξ ↦ ENNReal.ofReal |G₁ ξ|) γ := by
        rw [kTransformPiENN_def]
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hξ₁)).trans_le
          (le_tsum (fun ξ : FinSub γ ↦ ENNReal.ofReal |G₁ ξ.1|) ξ₁)
      have hpos₂ : 0 < kTransformPiENN (fun ξ ↦ ENNReal.ofReal |G₂ ξ|) γ := by
        rw [kTransformPiENN_def]
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hξ₂)).trans_le
          (le_tsum (fun ξ : FinSub γ ↦ ENNReal.ofReal |G₂ ξ.1|) ξ₂)
      have hne₁ : kTransformPiENN (fun ξ ↦ ENNReal.ofReal |G₁ ξ|) γ ≠ ⊤ :=
        fun htop ↦ hprod_lt.ne (by rw [htop, ENNReal.top_mul hpos₂.ne'])
      have hne₂ : kTransformPiENN (fun ξ ↦ ENNReal.ofReal |G₂ ξ|) γ ≠ ⊤ :=
        fun htop ↦ hprod_lt.ne (by rw [htop, ENNReal.mul_top hpos₁.ne'])
      have hs₁ : Summable (fun ξ : FinSub γ ↦ |G₁ ξ.1|) := by
        rw [kTransformPiENN_def] at hne₁
        have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp
          (by simpa only [ENNReal.ofReal] using hne₁)
        exact (NNReal.summable_coe.mpr hnn).congr fun ξ ↦ Real.coe_toNNReal _ (abs_nonneg _)
      have hs₂ : Summable (fun ξ : FinSub γ ↦ |G₂ ξ.1|) := by
        rw [kTransformPiENN_def] at hne₂
        have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp
          (by simpa only [ENNReal.ofReal] using hne₂)
        exact (NNReal.summable_coe.mpr hnn).congr fun ξ ↦ Real.coe_toNNReal _ (abs_nonneg _)
      exact kTransformPi_starConvPi_of_summable_abs hs₁ hs₂

/-- For nonnegative functions `G₁, G₂ : Π_0 → ℝ` and every `γ ∈ Π`, the series for
`K(G₁ ⋆ G₂)(γ)` is summable whenever `K G₁(γ)` and `K G₂(γ)` are summable, and
`K(G₁ ⋆ G₂)(γ) = (K G₁)(γ) · (K G₂)(γ)` holds whenever both `G₁` and `G₂` are summable over
`FinSub γ` (in particular for all `G₁, G₂ ∈ B^0_ls(Π_0)`). -/
theorem kTransformPi_starConvPi_of_nonneg {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) {γ : PlatoSpace d}
    (hs₁ : Summable (fun ξ : FinSub γ ↦ G₁ ξ.1))
    (hs₂ : Summable (fun ξ : FinSub γ ↦ G₂ ξ.1)) :
    Summable (fun ξ : FinSub γ ↦ starConvPi G₁ G₂ ξ.1) ∧
      kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ :=
  kTransformPi_starConvPi_of_summable_nonneg h₁ h₂ hs₁ hs₂

/-- If `G₁, G₂ : Π_0 → ℝ` are measurable and `|G₁| ⋆ |G₂| ∈ L¹(Π_0, ρ_μ)`, then
`G₁ ⋆ G₂ ∈ L¹(Π_0, ρ_μ)`. -/
theorem integrable_starConvPi_of_integrable_abs {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G₁ G₂ : FinitePlatoSpace d → ℝ} (h₁ : Measurable G₁) (h₂ : Measurable G₂)
    (hInt : Integrable (starConvPi (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (platoCorrMeasure μ)) :
    Integrable (starConvPi G₁ G₂) (platoCorrMeasure μ) :=
  hInt.mono' (measurable_starConvPi h₁ h₂).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact abs_starConvPi_le G₁ G₂ ξ)

/-- If `G₁, G₂ : Π_0 → ℝ` are measurable and `|G₁| ⋆ |G₂| ∈ L¹(Π_0, ρ_μ)`, then
`K(G₁ ⋆ G₂) ∈ L¹(Π, μ)`. -/
theorem integrable_kTransformPi_starConvPi_of_integrable_abs {d : ℕ}
    {μ : Measure (PlatoSpace d)} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂)
    (hInt : Integrable (starConvPi (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (platoCorrMeasure μ)) :
    Integrable (kTransformPi (starConvPi G₁ G₂)) μ :=
  integrable_kTransformPi_of_integrable (integrable_starConvPi_of_integrable_abs h₁ h₂ hInt)

/-- If `|G₁| ⋆ |G₂| ∈ L¹(Π_0, ρ_μ)`, then for `μ`-almost every `γ ∈ Π` the series for
`K(G₁ ⋆ G₂)(γ)` converges absolutely and equals `(K G₁)(γ) · (K G₂)(γ)`. -/
theorem ae_kTransformPi_starConvPi_of_integrable_abs {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (hInt : Integrable (starConvPi (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (platoCorrMeasure μ)) :
    ∀ᵐ γ ∂μ, Summable (fun ξ : FinSub γ ↦ |starConvPi G₁ G₂ ξ.1|) ∧
      kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  filter_upwards [ae_summable_norm_finSub_of_integrable hInt] with γ hs
  refine kTransformPi_starConvPi_of_summable_starConv_abs (hs.congr fun ξ ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (starConvPi_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) ξ.1)]

/-- If `G₁, G₂ ∈ L¹(Π_0, ρ_μ)`, then for `μ`-almost every `γ ∈ Π` the series for `K G₁`, `K G₂`,
and `K(G₁ ⋆ G₂)` converge absolutely and `K(G₁ ⋆ G₂)(γ) = (K G₁)(γ) · (K G₂)(γ)`. -/
theorem ae_kTransformPi_starConvPi_of_integrable {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : Integrable G₁ (platoCorrMeasure μ)) (h₂ : Integrable G₂ (platoCorrMeasure μ)) :
    ∀ᵐ γ ∂μ, Summable (fun ξ : FinSub γ ↦ |starConvPi G₁ G₂ ξ.1|) ∧
      kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  filter_upwards [ae_summable_norm_finSub_of_integrable h₁,
    ae_summable_norm_finSub_of_integrable h₂] with γ hs₁ hs₂
  exact kTransformPi_starConvPi_of_summable_abs
    (by simpa only [Real.norm_eq_abs] using hs₁)
    (by simpa only [Real.norm_eq_abs] using hs₂)

/-- Unified `μ`-almost sure `⋆`-convolution identity `K(G₁ ⋆ G₂) = K G₁ · K G₂` under any of the
three sufficient conditions:
1. `G₁, G₂ ∈ B^0_ls(Π_0)` (in particular `G₁, G₂ ∈ B_ls(Π_0)` with `G₁, G₂ ≥ 0`),
2. `|G₁| ⋆ |G₂| ∈ L¹(Π_0, ρ_μ)`, or
3. `G₁, G₂ ∈ L¹(Π_0, ρ_μ)`. -/
theorem ae_kTransformPi_starConvPi {d : ℕ} {μ : Measure (PlatoSpace d)}
    {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h : (IsLocallySupportedPi G₁ ∧ IsLocallySupportedPi G₂) ∨
      Integrable (starConvPi (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (platoCorrMeasure μ) ∨
      (Integrable G₁ (platoCorrMeasure μ) ∧ Integrable G₂ (platoCorrMeasure μ))) :
    ∀ᵐ γ ∂μ, kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  rcases h with ⟨h₁, h₂⟩ | hInt | ⟨h₁, h₂⟩
  · exact Filter.Eventually.of_forall (kTransformPi_starConvPi h₁ h₂)
  · exact (ae_kTransformPi_starConvPi_of_integrable_abs hInt).mono fun _ hγ ↦ hγ.2
  · exact (ae_kTransformPi_starConvPi_of_integrable h₁ h₂).mono fun _ hγ ↦ hγ.2

end L1ExtensionAndConvolution

end Papers.arxiv_2212_11902
