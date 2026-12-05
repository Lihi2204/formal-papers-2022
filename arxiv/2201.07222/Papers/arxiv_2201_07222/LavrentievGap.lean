module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.ReparamEngine
public import Papers.arxiv_2201_07222.ManiaExamples

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Avoidance of the Lavrentiev Gap for Constrained Non-Autonomous Functionals

This module formalizes Section 3.1 (Theorem 3.2 and Remarks 3.3–3.5) and Section 4.3 (the proof
of Theorem 3.2 for both two-endpoint and one-endpoint state-constrained problems, together with
the terminal-endpoint counterpart) of Carlo Mariconda, *Avoidance of the Lavrentiev gap for
one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».factoredEnergy_lt_top_of_lintegral_lt_top`,
  `Papers.«arxiv-2201.07222».pos_setDistLike_of_tendstoTopAtDomBoundary`,
  `Papers.«arxiv-2201.07222».hasConditionDOn_of_tendstoTopAtDomBoundary`,
  `Papers.«arxiv-2201.07222».bddOn_wellInside_euclidDistLike_of_bddOn_compact`:
  sufficient conditions from Section 3.1 for finite factored energy, compatibility Condition (D)
  under boundary divergence, and boundedness on `euclidDistLike`-well-inside sets from boundedness
  on compact subsets of the effective domain.
* `Papers.«arxiv-2201.07222».noLavrentievGapAt_oneEndpointTraj`,
  `Papers.«arxiv-2201.07222».noLavrentievGapAt_rightEndpointTraj`,
  `Papers.«arxiv-2201.07222».not_noLavrentievGapAt_mania_oneEndpoint`:
  non-occurrence of the Lavrentiev gap for initial-endpoint and terminal-endpoint constrained
  trajectories (Claim 1 of Theorem 3.2 and the final-endpoint remark), together with sharpness of
  Condition (S) for the initial-endpoint problem in Manià's example.
* `Papers.«arxiv-2201.07222».noLavrentievGapAt_twoEndpointTraj`:
  non-occurrence of the Lavrentiev gap for two-endpoint state-constrained trajectories (Claim 2 of
  Theorem 3.2).

## Source correspondence

* Section 3.1 (`\label{thm:Lav2}`, `\label{rem:positivity}`, Remark 3.5):
  `factoredEnergy_lt_top_of_lintegral_lt_top`,
  `pos_setDistLike_of_tendstoTopAtDomBoundary`,
  `hasConditionDOn_of_tendstoTopAtDomBoundary`,
  `bddOn_wellInside_euclidDistLike_of_bddOn_compact`,
  `noLavrentievGapAt_oneEndpointTraj`, `noLavrentievGapAt_twoEndpointTraj`,
  `not_noLavrentievGapAt_mania_oneEndpoint`.
* Section 4.3 (Proof of Theorem 3.2, Claims 1–2, final-endpoint and constructive remarks):
  `noLavrentievGapAt_twoEndpointTraj`, `noLavrentievGapAt_oneEndpointTraj`,
  `noLavrentievGapAt_rightEndpointTraj`.

## Formalization notes

In Section 3.1 (`\label{thm:Lav2}`), the local time-Lipschitz Condition (S) (`HasConditionSOn`) is
omitted from the printed theorem header, although Remark 3.5 and Step `xvi` of Section 4.3
explicitly invoke Condition (S). `not_noLavrentievGapAt_mania_oneEndpoint` (together with
`not_noLavrentievGapAt_mania_twoEndpoint` in `ManiaExamples.lean`) proves that `HasConditionSOn`
is strictly necessary in both Claim 1 and Claim 2 of Theorem 3.2. See
`Papers/arxiv-2201.07222/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Domain, Compactness, and Energy Finiteness Criteria (Section 3.1) -/

section DomainAndCompactnessCriteria

/-- Under boundedness of `Ψ` on `[t, T] × y([t, T])`, finiteness of
`∫⁻ s in Icc t T, Λ (s, y s, deriv y s)` implies finiteness of `factoredEnergy t T Λ Ψ y`. -/
theorem factoredEnergy_lt_top_of_lintegral_lt_top {t T MΨ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hΨ : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ) :
    factoredEnergy t T Λ Ψ y < ⊤ := by
  rw [factoredEnergy_apply]
  have hle : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s) * Ψ (s, y s)) ≤
      (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) * ENNReal.ofReal MΨ := by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
    gcongr
    exact hΨ s hs (y s) ⟨s, hs, rfl⟩
  exact hle.trans_lt (ENNReal.mul_lt_top hΛ_int ENNReal.ofReal_lt_top)

/-- Uniform boundary divergence `TendstoTopAtDomBoundary t T Λ d G` implies that every point
`(s, z, v) ∈ effectiveDom t T Λ` with `(s, z) ∈ G` has strictly positive `d`-distance to
`ambientDomCompl t T Λ`. -/
theorem pos_setDistLike_of_tendstoTopAtDomBoundary {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {G : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {s : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    (hlim : TendstoTopAtDomBoundary t T Λ d G)
    (hdom : (s, z, v) ∈ effectiveDom t T Λ) (hG : (s, z) ∈ G) :
    0 < setDistLike d (s, z, v) (ambientDomCompl t T Λ) := by
  have hfin : Λ (s, z, v) < ⊤ := (mem_effectiveDom_iff.mp hdom).2
  set r : ℝ := (Λ (s, z, v)).toReal + 1
  have hr_pos : 0 < r := by positivity
  obtain ⟨ρ, hρ, hbound⟩ := tendstoTopAtDomBoundary_iff.mp hlim r hr_pos
  refine (ENNReal.ofReal_pos.mpr hρ).trans_le ?_
  by_contra! hlt
  have hge := hbound s z v hdom hlt.le hG
  have hle_real := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hge
  dsimp [r] at hle_real
  linarith

/-- Uniform boundary divergence `TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ univ)` implies
compatibility Condition (D) (`HasConditionDOn t T Λ d`). -/
theorem hasConditionDOn_of_tendstoTopAtDomBoundary {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hlim : TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ univ)) :
    HasConditionDOn t T Λ d := by
  refine hasConditionDOn_of_pos_setDistLike fun ⟨s, z, v⟩ hdom ↦ ?_
  exact pos_setDistLike_of_tendstoTopAtDomBoundary hlim hdom
    ⟨(mem_effectiveDom_iff.mp hdom).1, mem_univ z⟩

/-- For `d = euclidDistLike` and compact `K ⊆ ℝⁿ`, if `(Λ ω).toReal` is bounded above on every
compact subset of `effectiveDom t T Λ ∩ (Icc t T ×ˢ (K ×ˢ closedBall 0 lam))`, then `(Λ ω).toReal`
is bounded above on every `euclidDistLike`-well-inside subset `B` of
`Icc t T ×ˢ (K ×ˢ closedBall 0 lam)`. -/
theorem bddOn_wellInside_euclidDistLike_of_bddOn_compact {t T lam : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {B : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K)
    (hC_bdd : ∀ C, IsCompact C →
      C ⊆ effectiveDom t T Λ ∩ (Icc t T ×ˢ (K ×ˢ Metric.closedBall 0 lam)) →
      ∃ M : ℝ, ∀ ω ∈ C, (Λ ω).toReal ≤ M)
    (hB_sub : B ⊆ Icc t T ×ˢ (K ×ˢ Metric.closedBall 0 lam))
    (hB_well : IsWellInsideDom t T Λ euclidDistLike B) :
    ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M := by
  let P := Icc t T ×ˢ (K ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) lam)
  have hP_compact : IsCompact P :=
    isCompact_Icc.prod (hK.prod (isCompact_closedBall 0 lam))
  have hcl_sub : closure B ⊆ P := closure_minimal hB_sub hP_compact.isClosed
  have hcl_compact : IsCompact (closure B) :=
    hP_compact.of_isClosed_subset isClosed_closure hcl_sub
  obtain ⟨-, ρ, hρ, hB_dist⟩ := isWellInsideDom_iff.mp hB_well
  have hcl_dom : closure B ⊆ effectiveDom t T Λ := by
    intro ω₀ hω₀
    have hω₀_Icc : ω₀.1 ∈ Icc t T := (hcl_sub hω₀).1
    rw [mem_effectiveDom_iff]
    refine ⟨hω₀_Icc, ?_⟩
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    have hcompl : ω₀ ∈ ambientDomCompl t T Λ := mem_ambientDomCompl_iff.mpr ⟨hω₀_Icc, hnot⟩
    obtain ⟨ω, hωB, hdist⟩ := Metric.mem_closure_iff.mp hω₀ (ρ / 4) (by positivity)
    have hd1 : |ω₀.1 - ω.1| ≤ ρ / 4 := by
      simpa [Real.dist_eq] using (le_max_left (dist ω₀.1 ω.1) (dist ω₀.2 ω.2)).trans hdist.le
    have hd2 : ‖ω₀.2.1 - ω.2.1‖ ≤ ρ / 4 := by
      simpa [dist_eq_norm] using
        ((le_max_left (dist ω₀.2.1 ω.2.1) (dist ω₀.2.2 ω.2.2)).trans
          (le_max_right (dist ω₀.1 ω.1) _)).trans hdist.le
    have hd3 : ‖ω₀.2.2 - ω.2.2‖ ≤ ρ / 4 := by
      simpa [dist_eq_norm] using
        ((le_max_right (dist ω₀.2.1 ω.2.1) (dist ω₀.2.2 ω.2.2)).trans
          (le_max_right (dist ω₀.1 ω.1) _)).trans hdist.le
    have hsq : (ω₀.1 - ω.1) ^ 2 + ‖ω₀.2.1 - ω.2.1‖ ^ 2 + ‖ω₀.2.2 - ω.2.2‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
      have hsq1 : (ω₀.1 - ω.1) ^ 2 ≤ (ρ / 4) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd1 2
      have hsq2 : ‖ω₀.2.1 - ω.2.1‖ ^ 2 ≤ (ρ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd2 2
      have hsq3 : ‖ω₀.2.2 - ω.2.2‖ ^ 2 ≤ (ρ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd3 2
      nlinarith
    have hdist_le : setDistLike euclidDistLike ω (ambientDomCompl t T Λ) ≤
        ENNReal.ofReal (ρ / 2) := by
      rw [setDistLike_apply]
      refine (sInf_le (mem_image_of_mem (euclidDistLike ω) hcompl)).trans ?_
      rw [euclidDistLike_apply]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩)
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ρ / 2)).mp
      ((hB_dist ω hωB).trans hdist_le)]
  obtain ⟨M, hM⟩ := hC_bdd (closure B) hcl_compact (subset_inter hcl_dom hcl_sub)
  exact ⟨M, fun ω hω ↦ hM ω (subset_closure hω)⟩

end DomainAndCompactnessCriteria


/-! ### 2. Initial-Endpoint, Terminal-Endpoint, and Manià Sharpness Results (Section 3.1, 4.3) -/

section OneEndpointAndMania

private lemma noLavrentievGap_oneEndpoint_core {p t T a : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hyW : MemW1pInterval p t T y) (hy_img : y '' Icc t T ⊆ S) (haI : a ∈ Icc t T)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (reparam : (ℝ → ℝ) → ℝ → ℝ)
    (hrep_ac : ∀ w, IntegrableOn w (Icc t T) volume →
      AbsolutelyContinuousOnInterval (reparam w) t T)
    (hrep_deriv : ∀ w, IntegrableOn w (Icc t T) volume →
      deriv (reparam w) =ᵐ[volume.restrict (Icc t T)] w)
    (hrep_surj : ∀ w, IntegrableOn w (Icc t T) volume →
      (∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w τ) → Icc t T ⊆ reparam w '' Icc t T)
    (hrep_dev : ∀ w, IntegrableOn w (Icc t T) volume →
      ∀ τ ∈ Icc t T, |reparam w τ - τ| ≤ ∫ u in Icc t T, |w u - 1|)
    (hrep_self : ∀ w, reparam w a = a) :
    ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ MemW1pInterval p t T (ySeq h) ∧
        ySeq h a = y a ∧ ySeq h '' Icc t T ⊆ S) ∧
      Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
        factoredEnergy t T Λ Ψ y ∧
      TendstoInW1pInterval p t T ySeq y := by
  obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
  have hy_int := hyW.integrableOn_deriv hp htT
  let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
  have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw
  let ν : ℕ → ℝ := fun h ↦ max ν₀ 1 + (h : ℝ) + 1
  have hν_ge : ∀ h, 1 ≤ ν h := fun h ↦ by
    dsimp [ν]; linarith [le_max_right ν₀ 1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hν_pos : ∀ h, 0 < ν h := fun h ↦ zero_lt_one.trans_le (hν_ge h)
  have hν_top : Tendsto ν atTop atTop :=
    Filter.tendsto_atTop_mono (fun h ↦ by dsimp [ν]; linarith [le_max_right ν₀ 1])
      tendsto_natCast_atTop_atTop
  let Sh : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
  let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (Sh h) ∅ 1 (ν h)
  let φ : ℕ → ℝ → ℝ := fun h ↦ reparam (w h)
  have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae le_rfl (hν_pos h)
    MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
  have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
  have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T := fun h ↦ hrep_ac (w h) (hw_int h)
  have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
    fun h ↦ hrep_deriv (w h) (hw_int h)
  have hw_ge1 : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w h τ := fun h ↦
    Filter.Eventually.of_forall fun τ ↦ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_ge1 : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ deriv (φ h) τ := fun h ↦
    (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
    (hφ_ge1 h).mono fun _ h1 ↦ zero_lt_one.trans_le h1
  have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by
    rw [← image_Icc_eq_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)]
    exact hrep_surj (w h) (hw_int h) (hw_ge1 h)
  have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
    fun h ↦ by
      filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
  let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
  refine ⟨ySeq, fun h ↦ ?_, ?_, ?_⟩
  · have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) zero_lt_one
      (hν_pos h).le (hφ_ge1 h) (hy_speed h) (hφ_surj h)
    obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
    have hψa : reparamInvOn (φ h) t T a = a := by
      have h1 := hinv.1 haI; rwa [show φ h a = a from hrep_self (w h)] at h1
    exact ⟨hW.1, hW.2.1, show y (reparamInvOn (φ h) t T a) = y a by rw [hψa], hW.2.2.2.trans hy_img⟩
  · exact factoredEnergy_reparam_bound htT hp hBasic hS hStruct hyW hu_sm hu_ae hΛ_int hBΨ hCΨ
      ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one hν_ge hν_top
      (fun _ ↦ MeasurableSet.empty) (fun _ ↦ empty_subset _) (fun _ ↦ disjoint_empty _)
      (fun _ _ hτ ↦ False.elim hτ) (by simp) (fun _ _ ↦ rfl) (fun _ _ hτ ↦ False.elim hτ)
      (fun _ _ hτ ↦ False.elim hτ) (fun _ _ hτ ↦ False.elim hτ) (fun _ _ hτ ↦ False.elim hτ)
      hφ_ac hφ_deriv hφ_surj (fun h τ hτ ↦ hrep_dev (w h) (hw_int h) τ hτ)
  · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae zero_lt_one le_rfl hν_pos hν_top
      (fun _ ↦ MeasurableSet.empty) (fun _ ↦ empty_subset _) (fun _ ↦ disjoint_empty _)
      (fun _ _ hτ ↦ False.elim hτ) (by simp) hφ_ac hφ_deriv hφ_surj
      (fun h τ hτ ↦ hrep_dev (w h) (hw_int h) τ hτ)

/-- Claim 1 of Theorem 3.2 (with repaired local time-Lipschitz Condition (S)): for any initial-
endpoint state-constrained trajectory `y ∈ oneEndpointTraj p t T X S` with integrable `Λ`, bounded
and continuous `Ψ`, and bounded `Λ` on small velocities, there is no Lavrentiev gap at `y`. -/
theorem noLavrentievGapAt_oneEndpointTraj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hy : y ∈ oneEndpointTraj p t T X S)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) :
    NoLavrentievGapAt p t T Λ Ψ (oneEndpointTraj p t T X S) y := by
  obtain ⟨hyW, hy_t, hy_img⟩ := mem_oneEndpointTraj_iff.mp hy
  obtain ⟨ySeq, hseq, hlim, htend⟩ := noLavrentievGap_oneEndpoint_core htT hp hBasic hS hStruct
    hyW hy_img (left_mem_Icc.mpr htT) hΛ_int hBΨ hCΨ hBw (reparamFromLeft t)
    (fun _ hw ↦ absolutelyContinuousOnInterval_reparamFromLeft htT hw)
    (fun _ hw ↦ ae_deriv_reparamFromLeft htT hw)
    (fun _ hw hge ↦ subset_image_reparamFromLeft_of_one_le htT hw hge)
    (fun _ hw _ hτ ↦ abs_reparamFromLeft_sub_self_le hw hτ) (reparamFromLeft_self t)
  exact noLavrentievGapAt_iff.mpr ⟨ySeq, fun h ↦ ⟨(hseq h).1,
    mem_oneEndpointTraj_iff.mpr ⟨(hseq h).2.1, (hseq h).2.2.1.trans hy_t, (hseq h).2.2.2⟩⟩,
    hlim, htend⟩

/-- Final-endpoint remark of Section 4.3 (symmetric counterpart to Claim 1 of Theorem 3.2):
there is no Lavrentiev gap at any `y ∈ rightEndpointTraj p t T Y S` under the same assumptions. -/
theorem noLavrentievGapAt_rightEndpointTraj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hy : y ∈ rightEndpointTraj p t T Y S)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) :
    NoLavrentievGapAt p t T Λ Ψ (rightEndpointTraj p t T Y S) y := by
  obtain ⟨hyW, hy_T, hy_img⟩ := mem_rightEndpointTraj_iff.mp hy
  obtain ⟨ySeq, hseq, hlim, htend⟩ := noLavrentievGap_oneEndpoint_core htT hp hBasic hS hStruct
    hyW hy_img (right_mem_Icc.mpr htT) hΛ_int hBΨ hCΨ hBw (reparamFromRight T)
    (fun _ hw ↦ absolutelyContinuousOnInterval_reparamFromRight htT hw)
    (fun _ hw ↦ ae_deriv_reparamFromRight htT hw)
    (fun _ hw hge ↦ subset_image_reparamFromRight_of_one_le htT hw hge)
    (fun _ hw _ hτ ↦ abs_reparamFromRight_sub_self_le hw hτ) (reparamFromRight_self T)
  exact noLavrentievGapAt_iff.mpr ⟨ySeq, fun h ↦ ⟨(hseq h).1,
    mem_rightEndpointTraj_iff.mpr ⟨(hseq h).2.1, (hseq h).2.2.1.trans hy_T, (hseq h).2.2.2⟩⟩,
    hlim, htend⟩

/-- Strictness of Condition (S) in Claim 1 of Theorem 3.2: even for the initial-endpoint problem
on `[0, 1]` with `y(0) = 0` and no right-endpoint constraint, Manià's example still exhibits a
Lavrentiev gap at `maniaCurve`. -/
theorem not_noLavrentievGapAt_mania_oneEndpoint :
    ¬ NoLavrentievGapAt 1 0 1 maniaLag maniaPsi (oneEndpointTraj 1 0 1 0 univ) maniaCurve := by
  rw [noLavrentievGapAt_iff]
  rintro ⟨ySeq, hseq, hlimsup, htend⟩
  have he_lim := (tendstoInW1pInterval_iff.mp htend).2
  have hint_zero : Tendsto (fun h ↦ ∫ s in Icc (0 : ℝ) 1, ‖deriv (ySeq h) s - deriv maniaCurve s‖)
      atTop (𝓝 0) := by
    have hfun : (fun h ↦ ∫ s in Icc (0 : ℝ) 1, ‖deriv (ySeq h) s - deriv maniaCurve s‖) =
        fun h ↦ (eLpNorm (deriv (ySeq h) - deriv maniaCurve) (ENNReal.ofReal 1)
          (volume.restrict (Icc 0 1))).toReal := by
      ext h
      have hy_lp := (memW1pInterval_iff.mp (mem_oneEndpointTraj_iff.mp (hseq h).2).1).2
      have hm_lp := (memW1pInterval_iff.mp memW1pInterval_maniaCurve).2
      rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm (hy_lp.sub hm_lp).aestronglyMeasurable]
      have hint : Integrable (fun s ↦ ‖deriv (ySeq h) s - deriv maniaCurve s‖)
          (volume.restrict (Icc 0 1)) := by
        have hsub : MemLp (deriv (ySeq h) - deriv maniaCurve) 1 (volume.restrict (Icc 0 1)) :=
          ENNReal.ofReal_one ▸ hy_lp.sub hm_lp
        simpa using hsub.integrable_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top
      have heq := ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      have hlint : ∫⁻ s in Icc (0 : ℝ) 1, ‖(deriv (ySeq h) - deriv maniaCurve) s‖ₑ =
          ENNReal.ofReal (∫ s in Icc (0 : ℝ) 1, ‖deriv (ySeq h) s - deriv maniaCurve s‖) := by
        simpa [ofReal_norm] using heq.symm
      rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [hfun, ENNReal.ofReal_one]
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.ofReal_one ▸ he_lim)).trans_eq
      (by simp)
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc3 : c ^ 3 = 2 := by
    dsimp [c]; rw [← Real.rpow_natCast (2 ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  let u₀ : ℝ := 199 / 200
  let s₀ : ℝ := u₀ / 2
  have hu₀_nn : 0 ≤ u₀ := by norm_num
  have hu₀_le1 : u₀ ≤ 1 := by norm_num
  have hs₀_nn : 0 ≤ s₀ := by norm_num
  have hs₀_le1 : s₀ ≤ 1 := by norm_num
  let δ : ℕ → ℝ := fun h ↦ 1 - c * ySeq h s₀ 0
  have hδ_lim : Tendsto δ atTop (𝓝 (1 - u₀ ^ (1 / 3 : ℝ))) := by
    have hpt : Tendsto (fun h ↦ ‖ySeq h s₀ - maniaCurve s₀‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hint_zero
      have hy_ac := (memW1pInterval_iff.mp (mem_oneEndpointTraj_iff.mp (hseq h).2).1).1.mono
        (by rw [uIcc_of_le hs₀_nn, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs₀_le1)
      have hm_ac := (memW1pInterval_iff.mp memW1pInterval_maniaCurve).1.mono
        (by rw [uIcc_of_le hs₀_nn, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs₀_le1)
      have hy0 := (mem_oneEndpointTraj_iff.mp (hseq h).2).2.1
      have hy_int := (mem_oneEndpointTraj_iff.mp (hseq h).2).1.integrableOn_deriv le_rfl zero_le_one
      have hm_int := memW1pInterval_maniaCurve.integrableOn_deriv le_rfl zero_le_one
      have hsub_int : ∫ s in (0 : ℝ)..s₀, (deriv (ySeq h) s - deriv maniaCurve s) =
          ySeq h s₀ - maniaCurve s₀ := by
        rw [intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₀_nn).mpr
            (hy_int.mono_set (Icc_subset_Icc le_rfl hs₀_le1)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₀_nn).mpr
            (hm_int.mono_set (Icc_subset_Icc le_rfl hs₀_le1))),
          hy_ac.integral_deriv_eq_sub_of_finiteDimensional,
          hm_ac.integral_deriv_eq_sub_of_finiteDimensional, hy0, maniaCurve_zero, sub_zero,
          sub_zero]
      rw [← hsub_int, intervalIntegral.integral_of_le hs₀_nn, ← integral_Icc_eq_integral_Ioc]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
        (hy_int.sub hm_int).norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl hs₀_le1)))
    have hc_mul : c * maniaCurve s₀ 0 = u₀ ^ (1 / 3 : ℝ) := by
      have hm0 : maniaCurve s₀ 0 = s₀ ^ (1 / 3 : ℝ) := by simp [maniaCurve_apply, hs₀_nn]
      rw [hm0]; dsimp [c, s₀]; rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hdiff_zero : Tendsto (fun h ↦ δ h - (1 - u₀ ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun h ↦ ?_) (by simpa using hpt.const_mul c)
      have hdiff : δ h - (1 - u₀ ^ (1 / 3 : ℝ)) = c * (maniaCurve s₀ 0 - ySeq h s₀ 0) := by
        dsimp [δ]; linarith [hc_mul]
      rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos hc_pos]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      simpa [Real.norm_eq_abs, PiLp.sub_apply, norm_sub_rev] using
        PiLp.norm_apply_le (maniaCurve s₀ - ySeq h s₀) 0
    simpa using hdiff_zero.add_const (1 - u₀ ^ (1 / 3 : ℝ))
  have hu₀_rpow_gt : u₀ < u₀ ^ (1 / 3 : ℝ) := by
    have h3_lt : u₀ ^ 3 < u₀ := by dsimp [u₀]; norm_num
    have h1 : (u₀ ^ (3 : ℕ)) ^ (1 / 3 : ℝ) < u₀ ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) h3_lt (by norm_num)
    rwa [← Real.rpow_natCast u₀ 3, ← Real.rpow_mul hu₀_nn,
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hu₀_rpow_lt1 : u₀ ^ (1 / 3 : ℝ) < 1 :=
    Real.rpow_lt_one hu₀_nn (by dsimp [u₀]; norm_num) (by norm_num)
  have hδ_ev : ∀ᶠ h in atTop, 0 < δ h ∧ δ h < 1 / 200 := by
    have hgt := hδ_lim.eventually (lt_mem_nhds (sub_pos.mpr hu₀_rpow_lt1))
    have hlt := hδ_lim.eventually (gt_mem_nhds (show 1 - u₀ ^ (1 / 3 : ℝ) < 1 / 200 by
      dsimp [u₀] at hu₀_rpow_gt ⊢; linarith))
    exact hgt.and hlt
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun h u ↦
    if u ≤ u₀ then c • ySeq h (u / 2)
    else (200 * (1 - u)) • (c • ySeq h s₀) + (200 * (u - u₀)) • EuclideanSpace.single 0 1
  have hw_lip : ∀ h, IsLipschitzCurveOn 0 1 (w h) := fun h ↦ by
    obtain ⟨K, hK⟩ := isLipschitzCurveOn_iff.mp (hseq h).1
    let w₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ c • ySeq h (u / 2)
    let w₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦
      (200 * (1 - u)) • (c • ySeq h s₀) + (200 * (u - u₀)) • EuclideanSpace.single 0 1
    have hw₁_lip : LipschitzOnWith (Real.toNNReal (c * (K : ℝ) / 2)) w₁ (Icc 0 u₀) := by
      refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
      have hd := hK.dist_le_mul (u₁ / 2) ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
        (u₂ / 2) ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm,
        show w₁ u₁ - w₁ u₂ = c • (ySeq h (u₁ / 2) - ySeq h (u₂ / 2)) by simp [w₁, smul_sub],
        norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      rw [dist_eq_norm, Real.dist_eq,
        show u₁ / 2 - u₂ / 2 = (u₁ - u₂) / 2 by ring, abs_div, abs_two] at hd
      calc
        c * ‖ySeq h (u₁ / 2) - ySeq h (u₂ / 2)‖ ≤ c * ((K : ℝ) * (|u₁ - u₂| / 2)) :=
          mul_le_mul_of_nonneg_left hd hc_pos.le
        _ = (c * (K : ℝ) / 2) * dist u₁ u₂ := by rw [Real.dist_eq]; ring
    have hw₂_lip : LipschitzOnWith (Real.toNNReal (200 * ‖EuclideanSpace.single (0 : Fin 1) 1 -
        c • ySeq h s₀‖)) w₂ (Icc u₀ 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun u₁ _ u₂ _ ↦ ?_
      have hdiff : w₂ u₁ - w₂ u₂ = (200 * (u₁ - u₂)) •
          (EuclideanSpace.single (0 : Fin 1) 1 - c • ySeq h s₀) := by dsimp [w₂]; module
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_mul, show |(200 : ℝ)| = 200 by norm_num, Real.dist_eq]; ring_nf; exact le_rfl
    let L := max (Real.toNNReal (c * (K : ℝ) / 2))
      (Real.toNNReal (200 * ‖EuclideanSpace.single (0 : Fin 1) 1 - c • ySeq h s₀‖))
    refine isLipschitzCurveOn_iff.mpr ⟨L, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hjoin : w₁ u₀ = w₂ u₀ := by dsimp [w₁, w₂, u₀, s₀]; norm_num
    have hw_eq₁ : ∀ u, u ≤ u₀ → w h u = w₁ u := fun _ hu ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hu).elim
    have hw_eq₂ : ∀ u, u₀ ≤ u → w h u = w₂ u := fun u hu ↦ by
      rcases hu.eq_or_lt with rfl | hgt
      · simpa [w, w₁] using hjoin
      · exact ite_eq_right_iff.mpr fun hle ↦ (hgt.not_ge hle).elim
    suffices hmono : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        dist (w h a) (w h b) ≤ (L : ℝ) * dist a b by
      rcases le_total u₁ u₂ with h12 | h21
      · exact hmono u₁ u₂ hu₁ hu₂ h12
      · rw [dist_comm, dist_comm u₁ u₂]; exact hmono u₂ u₁ hu₂ hu₁ h21
    intro a b ha hb hab
    rcases le_total b u₀ with hb2 | hb2
    · rw [hw_eq₁ a (hab.trans hb2), hw_eq₁ b hb2]
      exact (hw₁_lip.dist_le_mul a ⟨ha.1, hab.trans hb2⟩ b ⟨hb.1, hb2⟩).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
    · rcases le_total u₀ a with ha2 | ha2
      · rw [hw_eq₂ a ha2, hw_eq₂ b hb2]
        exact (hw₂_lip.dist_le_mul a ⟨ha2, ha.2⟩ b ⟨hb2, hb.2⟩).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
      · have hd₁ : dist (w₁ a) (w₁ u₀) ≤ (L : ℝ) * dist a u₀ :=
          (hw₁_lip.dist_le_mul a ⟨ha.1, ha2⟩ u₀ ⟨hu₀_nn, le_rfl⟩).trans
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
        have hd₂ : dist (w₂ u₀) (w₂ b) ≤ (L : ℝ) * dist u₀ b :=
          (hw₂_lip.dist_le_mul u₀ ⟨le_rfl, hu₀_le1⟩ b ⟨hb2, hb.2⟩).trans
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
        rw [hw_eq₁ a ha2, hw_eq₂ b hb2]
        calc
          dist (w₁ a) (w₂ b) ≤ dist (w₁ a) (w₁ u₀) + dist (w₂ u₀) (w₂ b) := by
            rw [hjoin]; exact dist_triangle _ _ _
          _ ≤ (L : ℝ) * dist a u₀ + (L : ℝ) * dist u₀ b := add_le_add hd₁ hd₂
          _ = (L : ℝ) * dist a b := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr ha2), abs_of_nonpos (sub_nonpos.mpr hb2),
              abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  have hw0 : ∀ h, w h 0 = 0 := fun h ↦ by
    have hy0 := (mem_oneEndpointTraj_iff.mp (hseq h).2).2.1
    rw [show w h 0 = c • ySeq h (0 / 2) from ite_eq_left_iff.mpr fun hn ↦ (hn hu₀_nn).elim]
    simp [hy0]
  have hw1 : ∀ h, w h 1 = EuclideanSpace.single 0 1 := fun h ↦ by
    have hnot : ¬ (1 : ℝ) ≤ u₀ := by dsimp [u₀]; norm_num
    rw [show w h 1 = _ from ite_eq_right_iff.mpr fun hle ↦ (hnot hle).elim]
    dsimp [u₀]; norm_num
  have hlower : ∀ h, ENNReal.ofReal (1 / 93312) ≤ factoredEnergy 0 1 maniaLag maniaPsi (w h) :=
    fun h ↦ mania_energy_ge_of_lipschitz (hw_lip h) (hw0 h) (hw1 h)
  have hupper : ∀ᶠ h in atTop, factoredEnergy 0 1 maniaLag maniaPsi (w h) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * factoredEnergy 0 1 maniaLag maniaPsi (ySeq h) +
        ENNReal.ofReal (9 / 8000000) := by
    filter_upwards [hδ_ev] with h ⟨hδ_pos, hδ_lt⟩
    rw [factoredEnergy_apply]
    have hsplit : ∫⁻ u in Icc (0 : ℝ) 1, maniaLag (u, w h u, deriv (w h) u) * maniaPsi (u, w h u) =
        (∫⁻ u in Ioo (0 : ℝ) u₀, maniaLag (u, w h u, deriv (w h) u)) +
          (∫⁻ u in Ioo u₀ 1, maniaLag (u, w h u, deriv (w h) u)) := by
      have hu_eq : Ioc (0 : ℝ) 1 = Ioc 0 u₀ ∪ Ioc u₀ 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc hu₀_nn hu₀_le1).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) u₀) (Ioc u₀ 1) :=
        Set.disjoint_left.mpr fun _ hx hy ↦ (hx.2.trans_lt hy.1).false
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
        show (∫⁻ u in Ioo (0 : ℝ) 1, maniaLag (u, w h u, deriv (w h) u) * maniaPsi (u, w h u)) =
          ∫⁻ u in Ioo (0 : ℝ) 1, maniaLag (u, w h u, deriv (w h) u) by simp [maniaPsi_apply],
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1),
        hu_eq, lintegral_union measurableSet_Ioc hdisj,
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) u₀ =ᵐ[volume] Ioc 0 u₀),
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo u₀ 1 =ᵐ[volume] Ioc u₀ 1)]
    have hleft : ∫⁻ u in Ioo (0 : ℝ) u₀, maniaLag (u, w h u, deriv (w h) u) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * factoredEnergy 0 1 maniaLag maniaPsi (ySeq h) := by
      let γ : ℝ → ℝ := fun s ↦ 2 * s
      have hγ_ac : AbsolutelyContinuousOnInterval γ 0 s₀ :=
        ((LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
            abs_two, NNReal.coe_ofNat] : LipschitzWith 2 γ).lipschitzOnWith
            (s := uIcc 0 s₀)).absolutelyContinuousOnInterval
      have hγ_bij : BijOn γ (Icc 0 s₀) (Icc 0 u₀) :=
        ⟨fun s hs ↦ ⟨by dsimp [γ]; linarith [hs.1],
            by have h2 : s ≤ u₀ / 2 := hs.2; dsimp [γ, u₀] at h2 ⊢; linarith⟩,
          fun _ _ _ _ h12 ↦ by dsimp [γ] at h12; linarith,
          fun u hu ↦ ⟨u / 2, ⟨by linarith [hu.1],
            by have h2 : u ≤ u₀ := hu.2; dsimp [s₀, u₀] at h2 ⊢; linarith⟩,
            by dsimp [γ]; ring⟩⟩
      have hγ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 s₀), 0 < deriv γ s :=
        Filter.Eventually.of_forall fun s ↦ by
          have hd : deriv γ s = 2 := by
            have := ((hasDerivAt_id s).const_mul (2 : ℝ)).deriv; simp [γ]
          linarith
      have hcov := setLIntegral_eq_of_ac_bijOn hs₀_nn hu₀_nn hγ_ac hγ_bij hγ_deriv
        (Ioc_subset_Icc_self : Ioc 0 u₀ ⊆ Icc 0 u₀)
        (f := fun u ↦ maniaLag (u, w h u, deriv (w h) u))
      have hpre : Icc 0 s₀ ∩ γ ⁻¹' Ioc 0 u₀ = Ioc 0 s₀ := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_preimage, mem_Ioc, γ]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2.1], h1.2⟩,
          fun hs ↦ ⟨⟨hs.1.le, hs.2⟩, ⟨by linarith [hs.1],
            by have h2 : s ≤ u₀ / 2 := hs.2; dsimp [u₀] at h2 ⊢; linarith⟩⟩⟩
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo 0 u₀ =ᵐ[volume] Ioc 0 u₀), hcov, hpre,
        ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo 0 s₀ =ᵐ[volume] Ioc 0 s₀)]
      have hle_s₀ : ∫⁻ s in Ioo 0 s₀, maniaLag (γ s, w h (γ s), deriv (w h) (γ s)) *
            ENNReal.ofReal (deriv γ s) ≤
          ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ s in Ioo 0 s₀, maniaLag (s, ySeq h s, deriv (ySeq h) s) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        have hγ_mem : γ s < u₀ := by have h2 : s < u₀ / 2 := hs.2; dsimp [γ, u₀] at h2 ⊢; linarith
        have hw_eq : w h (γ s) = c • ySeq h s := by
          rw [show w h (γ s) = c • ySeq h (γ s / 2) from
            ite_eq_left_iff.mpr fun hn ↦ (hn hγ_mem.le).elim]
          dsimp [γ]; ring_nf
        have hnhds : w h =ᶠ[𝓝 (γ s)] fun u ↦ c • ySeq h (u / 2) := by
          filter_upwards [Iio_mem_nhds hγ_mem] with u hu
          exact ite_eq_left_iff.mpr fun hn ↦ (hn hu.le).elim
        have hderiv_w : deriv (w h) (γ s) = (c / 2) • deriv (ySeq h) s := by
          have hdiv : (fun u : ℝ ↦ u / 2) = fun u : ℝ ↦ (1 / 2 : ℝ) * u := by ext u; ring
          have hcomp : deriv (fun u ↦ ySeq h (u / 2)) (γ s) = (1 / 2 : ℝ) • deriv (ySeq h) s := by
            by_cases hd : DifferentiableAt ℝ (ySeq h) s
            · have hds : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2) (γ s) := by
                simpa using (hasDerivAt_id (γ s)).const_mul (1 / 2 : ℝ)
              have hs_eq : (1 / 2 : ℝ) * γ s = s := by dsimp [γ]; ring
              have hs_eq' : (2 : ℝ)⁻¹ * γ s = s := by dsimp [γ]; ring
              have hdiv' : (fun u : ℝ ↦ ySeq h (u / 2)) = fun u ↦ ySeq h ((1 / 2 : ℝ) * u) := by
                ext u; ring_nf
              have hcomp_deriv := (HasDerivAt.scomp (γ s) (hs_eq ▸ hd.hasDerivAt) hds).deriv
              rw [hdiv']; simpa [Function.comp_def, hs_eq'] using hcomp_deriv
            · have hd2 : ¬ DifferentiableAt ℝ (fun u ↦ ySeq h (u / 2)) (γ s) := fun h2 ↦ by
                have h2s : (fun x ↦ ySeq h (γ x / 2)) = ySeq h := by ext x; dsimp [γ]; ring_nf
                have hc2 : DifferentiableAt ℝ γ s :=
                  ((hasDerivAt_id s).const_mul 2).differentiableAt
                exact hd (h2s ▸ h2.comp s hc2)
              rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd2,
                smul_zero]
          have hc_smul : deriv (fun u ↦ c • ySeq h (u / 2)) (γ s) =
              c • deriv (fun u ↦ ySeq h (u / 2)) (γ s) := by
            by_cases hd : DifferentiableAt ℝ (fun u ↦ ySeq h (u / 2)) (γ s)
            · exact deriv_const_smul c hd
            · have hd2 : ¬ DifferentiableAt ℝ (fun u ↦ c • ySeq h (u / 2)) (γ s) := fun h2 ↦ by
                have h3 : (fun u ↦ c⁻¹ • (c • ySeq h (u / 2))) = fun u ↦ ySeq h (u / 2) := by
                  ext u; simp [smul_smul, hc_pos.ne']
                exact hd (h3 ▸ h2.const_smul c⁻¹)
              rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd2,
                smul_zero]
          rw [hnhds.deriv_eq, hc_smul, hcomp, smul_smul, show c * (1 / 2 : ℝ) = c / 2 by ring]
        have hdγ : deriv γ s = 2 := by
          have := ((hasDerivAt_id s).const_mul (2 : ℝ)).deriv; simp [γ]
        simp only [maniaLag_apply, hw_eq, hderiv_w, hdγ, PiLp.smul_apply, smul_eq_mul]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hc6 : c ^ 6 = 4 := by
          calc
            c ^ 6 = (c ^ 3) ^ 2 := by ring
            _ = 4 := by rw [hc3]; norm_num
        calc
          ((c * ySeq h s 0) ^ 3 - γ s) ^ 2 * (c / 2 * deriv (ySeq h) s 0) ^ 6 * 2
            = (c ^ 3 * (ySeq h s 0) ^ 3 - 2 * s) ^ 2 *
                (c ^ 6 / 64 * (deriv (ySeq h) s 0) ^ 6) * 2 := by dsimp [γ]; ring
          _ = (2 * ((ySeq h s 0) ^ 3 - s)) ^ 2 * (4 / 64 * (deriv (ySeq h) s 0) ^ 6) * 2 := by
                rw [hc3, hc6]; ring_nf
          _ = 1 / 2 * (((ySeq h s 0) ^ 3 - s) ^ 2 * (deriv (ySeq h) s 0) ^ 6) := by ring
      refine hle_s₀.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      rw [factoredEnergy_apply]
      calc
        ∫⁻ s in Ioo 0 s₀, maniaLag (s, ySeq h s, deriv (ySeq h) s)
          = ∫⁻ s in Ioo 0 s₀,
              maniaLag (s, ySeq h s, deriv (ySeq h) s) * maniaPsi (s, ySeq h s) := by
              simp [maniaPsi_apply]
        _ ≤ ∫⁻ s in Icc 0 1, maniaLag (s, ySeq h s, deriv (ySeq h) s) * maniaPsi (s, ySeq h s) :=
              lintegral_mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀_le1))
    have hright : ∫⁻ u in Ioo u₀ 1, maniaLag (u, w h u, deriv (w h) u) ≤
        ENNReal.ofReal (9 / 8000000) := by
      have hpt : ∫⁻ u in Ioo u₀ 1, maniaLag (u, w h u, deriv (w h) u) ≤
          ∫⁻ _ in Ioo u₀ 1, ENNReal.ofReal (9 / 40000) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        have hnhds : w h =ᶠ[𝓝 u] fun x ↦
            (200 * (1 - x)) • (c • ySeq h s₀) + (200 * (x - u₀)) • EuclideanSpace.single 0 1 := by
          filter_upwards [Ioi_mem_nhds hu.1] with x hx
          exact ite_eq_right_iff.mpr fun hle ↦ (hx.not_ge hle).elim
        have hw_u : w h u = (200 * (1 - u)) • (c • ySeq h s₀) +
            (200 * (u - u₀)) • EuclideanSpace.single 0 1 :=
          ite_eq_right_iff.mpr fun hle ↦ (hu.1.not_ge hle).elim
        have hderiv : deriv (w h) u = (200 * δ h) • EuclideanSpace.single (0 : Fin 1) 1 := by
          have hd1 : HasDerivAt (fun x : ℝ ↦ (200 * (1 - x)) • (c • ySeq h s₀))
              ((-200 : ℝ) • (c • ySeq h s₀)) u := by
            have hsc : HasDerivAt (fun x : ℝ ↦ 200 * (1 - x)) (-200) u := by
              simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (200 : ℝ)
            exact hsc.smul_const (c • ySeq h s₀)
          have hd2 : HasDerivAt
              (fun x : ℝ ↦ (200 * (x - u₀)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
              ((200 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) u := by
            have hsc : HasDerivAt (fun x : ℝ ↦ 200 * (x - u₀)) 200 u := by
              simpa using ((hasDerivAt_id u).sub (hasDerivAt_const u u₀)).const_mul (200 : ℝ)
            exact hsc.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
          have hd12 : HasDerivAt (fun x : ℝ ↦ (200 * (1 - x)) • (c • ySeq h s₀) +
              (200 * (x - u₀)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
              ((-200 : ℝ) • (c • ySeq h s₀) + (200 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1) u :=
            hd1.add hd2
          rw [hnhds.deriv_eq, hd12.deriv]
          ext i; fin_cases i; simp [δ]; ring
        have hw_coord : w h u 0 = 1 - 200 * (1 - u) * δ h := by
          rw [hw_u]; simp [δ]; ring
        have hderiv_coord : deriv (w h) u 0 = 200 * δ h := by rw [hderiv]; simp
        have h200 : 0 ≤ 200 * (1 - u) ∧ 200 * (1 - u) ≤ 1 := by
          dsimp [u₀] at hu; constructor <;> linarith [hu.1, hu.2]
        have hw_mem : u₀ ≤ w h u 0 ∧ w h u 0 ≤ 1 := by
          rw [hw_coord]; dsimp [u₀]; constructor <;> nlinarith [hδ_pos, hδ_lt, h200.1, h200.2]
        have hcube_diff : |(w h u 0) ^ 3 - u| ≤ 3 / 200 := by
          have h1 : u₀ ^ 3 ≤ (w h u 0) ^ 3 := pow_le_pow_left₀ hu₀_nn hw_mem.1 3
          have h2 : (w h u 0) ^ 3 ≤ 1 := pow_le_one₀ (hu₀_nn.trans hw_mem.1) hw_mem.2
          dsimp [u₀] at h1 hu ⊢
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        have hd_le : |deriv (w h) u 0| ≤ 1 := by
          rw [hderiv_coord, abs_le]; constructor <;> linarith [hδ_pos, hδ_lt]
        have hsq : ((w h u 0) ^ 3 - u) ^ 2 ≤ (3 / 200 : ℝ) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcube_diff 2
        have hpow6 : (deriv (w h) u 0) ^ 6 ≤ 1 := by
          have h6 : |(deriv (w h) u 0)| ^ 6 ≤ 1 := by
            simpa using pow_le_pow_left₀ (abs_nonneg _) hd_le 6
          rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (deriv (w h) u 0) ^ 6)] at h6
        rw [maniaLag_apply]
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_mul hsq hpow6 (by positivity) (by positivity)).trans (by norm_num))
      refine hpt.trans_eq ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by norm_num)]
      dsimp [u₀]; norm_num
    rw [hsplit]
    exact add_le_add hleft hright
  rw [factoredEnergy_maniaCurve] at hlimsup
  have hev_small : ∀ᶠ h in atTop,
      factoredEnergy 0 1 maniaLag maniaPsi (ySeq h) < ENNReal.ofReal (1 / 1000000) :=
    Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt (ENNReal.ofReal_pos.mpr (by norm_num)))
  obtain ⟨h, hup, hsm⟩ := (hupper.and hev_small).exists
  have hbad : ENNReal.ofReal (1 / 93312) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 1000000) + ENNReal.ofReal (9 / 8000000) :=
    (hlower h).trans (hup.trans (add_le_add (mul_le_mul_of_nonneg_left hsm.le zero_le) le_rfl))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbad
  norm_num at hbad

end OneEndpointAndMania

/-! ### 3. Two-Endpoint Avoidance of the Lavrentiev Gap (Theorem 3.2, Claim 2) -/

section TwoEndpointLavrentievGap

/-- Given a measurable subset `Ω ⊆ [t, T]` (`t ≤ T`) and `0 ≤ r ≤ (volume Ω).toReal`, there exists
a measurable subset `Sig ⊆ Ω` with `(volume Sig).toReal = r`. -/
theorem exists_measurable_subset_volume_eq {t T r : ℝ} {Ω : Set ℝ}
    (htT : t ≤ T) (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ Icc t T)
    (hr0 : 0 ≤ r) (hr_le : r ≤ (volume Ω).toReal) :
    ∃ Sig : Set ℝ, MeasurableSet Sig ∧ Sig ⊆ Ω ∧ (volume Sig).toReal = r := by
  let g : ℝ → ℝ := fun x ↦ (volume (Ω ∩ Icc t x)).toReal
  have hΩ_fin : volume Ω ≠ ⊤ := ((measure_mono hΩ_sub).trans_lt measure_Icc_lt_top).ne
  have hg_t : g t = 0 := by
    have hsub : Ω ∩ Icc t t ⊆ {t} := fun x hx ↦ by
      rw [Icc_self] at hx; exact hx.2
    have h0 : volume (Ω ∩ Icc t t) = 0 := measure_mono_null hsub (measure_singleton t)
    dsimp [g]; rw [h0]; simp
  have hg_T : g T = (volume Ω).toReal := by
    simp [g, inter_eq_left.mpr hΩ_sub]
  have hg_step : ∀ a b, t ≤ a → a ≤ b → b ≤ T → 0 ≤ g b - g a ∧ g b - g a ≤ b - a := by
    intro a b hta hab _
    have hsplit : Ω ∩ Icc t b = (Ω ∩ Icc t a) ∪ (Ω ∩ Ioc a b) := by
      rw [← inter_union_distrib_left, Icc_union_Ioc_eq_Icc hta hab]
    have hdisj : Disjoint (Ω ∩ Icc t a) (Ω ∩ Ioc a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.2.trans_lt h2.2.1).false
    have hm1 : volume (Ω ∩ Icc t a) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hΩ_fin.lt_top).ne
    have hm2 : volume (Ω ∩ Ioc a b) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hΩ_fin.lt_top).ne
    have hadd : volume (Ω ∩ Icc t b) = volume (Ω ∩ Icc t a) + volume (Ω ∩ Ioc a b) := by
      rw [hsplit, measure_union hdisj (hΩ_meas.inter measurableSet_Ioc)]
    have hsub_eq : g b - g a = (volume (Ω ∩ Ioc a b)).toReal := by
      dsimp [g]
      rw [hadd, ENNReal.toReal_add hm1 hm2]
      ring
    have hle : (volume (Ω ∩ Ioc a b)).toReal ≤ b - a := by
      have h1 : volume (Ω ∩ Ioc a b) ≤ volume (Ioc a b) := measure_mono inter_subset_right
      have h2 := ENNReal.toReal_mono measure_Ioc_lt_top.ne h1
      rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h2
    exact ⟨hsub_eq.symm ▸ ENNReal.toReal_nonneg, hsub_eq.symm ▸ hle⟩
  have hg_lip : LipschitzOnWith 1 g (Icc t T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · have hs := hg_step x y hx.1 hxy hy.2
      rw [abs_sub_comm (g x) (g y), abs_sub_comm x y, abs_of_nonneg hs.1,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hs.2
    · have hs := hg_step y x hy.1 hyx hx.2
      rw [abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hs.2
  have hr_mem : r ∈ Icc (g t) (g T) := ⟨hg_t ▸ hr0, hg_T ▸ hr_le⟩
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc htT hg_lip.continuousOn hr_mem
  exact ⟨Ω ∩ Icc t c, hΩ_meas.inter measurableSet_Icc, inter_subset_left, hgc⟩

private lemma exists_twoEndpoint_slowdown_set {p t T lam : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlt : t < T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hd : IsDistanceLikeOn t T d) (hyW : MemW1pInterval p t T y)
    (hu_sm : StronglyMeasurable u_mk) (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤)
    (hlam_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam)
    (hB'_bdd : ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
      IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    ∃ (lam₁ μ δ M : ℝ) (Ω : Set ℝ),
      0 < lam₁ ∧ lam₁ < lam ∧ 0 < μ ∧ μ < 1 ∧ 0 < δ ∧ 0 ≤ M ∧
      MeasurableSet Ω ∧ Ω ⊆ Icc t T ∧ 0 < (volume Ω).toReal ∧
      ∀ τ ∈ Ω, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        Λ (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) < ⊤ ∧
        (Λ (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ))).toReal ≤ M ∧
        (Λ (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M := by
  have htT : t ≤ T := hlt.le
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  have hy_cont := hyW.continuousOn htT
  have hy_int := hyW.integrableOn_deriv hp htT
  let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
  have hI_nn : 0 ≤ I_norm := integral_nonneg fun _ ↦ norm_nonneg _
  let lam₁ : ℝ := (I_norm / (T - t) + lam) / 2
  have hlam₁_gt_avg : I_norm / (T - t) < lam₁ := by dsimp [lam₁, I_norm]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁, I_norm]; linarith
  have hlam₁_pos : 0 < lam₁ := (div_nonneg hI_nn hT_pos.le).trans_lt hlam₁_gt_avg
  have hI_lt : I_norm < lam₁ * (T - t) := (div_lt_iff₀ hT_pos).mp hlam₁_gt_avg
  let μ₀ : ℝ := (I_norm / (lam₁ * (T - t)) + 1) / 2
  have hratio_lt1 : I_norm / (lam₁ * (T - t)) < 1 :=
    (div_lt_one (mul_pos hlam₁_pos hT_pos)).mpr hI_lt
  have hμ₀_pos : 0 < μ₀ := by
    have : 0 ≤ I_norm / (lam₁ * (T - t)) := div_nonneg hI_nn (mul_pos hlam₁_pos hT_pos).le
    dsimp [μ₀]; linarith
  have hμ₀_lt1 : μ₀ < 1 := by dsimp [μ₀]; linarith
  have hratio_lt_μ₀ : I_norm / (lam₁ * (T - t)) < μ₀ := by dsimp [μ₀]; linarith
  let θ : ℝ := I_norm / (μ₀ * lam₁ * (T - t))
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity : 0 < μ₀ * lam₁ * (T - t))]
    have h1 := (div_lt_iff₀ (mul_pos hlam₁_pos hT_pos)).mp hratio_lt_μ₀
    linarith
  have h1θ_pos : 0 < (1 - θ) * (T - t) := mul_pos (sub_pos.mpr hθ_lt1) hT_pos
  have hu_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖) (Icc t T) volume :=
    hy_int.norm.congr (hu_ae.mono fun _ h ↦ by simp [h])
  have hu_eq_int : ∫ τ in Icc t T, ‖u_mk τ‖ = I_norm :=
    integral_congr_ae (hu_ae.mono fun _ h ↦ by simp [h])
  have hΩμ_vol : ∀ μ : ℝ, μ₀ ≤ μ →
      (1 - θ) * (T - t) ≤ (volume {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}).toReal := by
    intro μ hμ
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
    let Ac := {τ ∈ Icc t T | μ * lam₁ ≤ ‖u_mk τ‖}
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)
    have hAc_meas : MeasurableSet Ac :=
      measurableSet_Icc.inter (measurableSet_le measurable_const hu_sm.norm.measurable)
    have hAc_sub : Ac ⊆ Icc t T := fun _ h ↦ h.1
    have hAc_fin : volume Ac ≠ ⊤ := ((measure_mono hAc_sub).trans_lt measure_Icc_lt_top).ne
    have hA_fin : volume A ≠ ⊤ := ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt
      measure_Icc_lt_top).ne
    have hmarkov : μ * lam₁ * (volume Ac).toReal ≤ I_norm := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := hAc_fin))
        (hu_int.mono_set hAc_sub) hAc_meas fun _ h ↦ h.2
      have h2 := setIntegral_mono_set hu_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall hAc_sub)
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at h1
      exact h1.trans (h2.trans_eq hu_eq_int)
    have hAc_le : (volume Ac).toReal ≤ θ * (T - t) := by
      have h1 : (volume Ac).toReal ≤ I_norm / (μ * lam₁) :=
        (le_div_iff₀' (mul_pos hμ_pos hlam₁_pos)).mpr hmarkov
      have h2 : I_norm / (μ * lam₁) ≤ I_norm / (μ₀ * lam₁) :=
        div_le_div_of_nonneg_left hI_nn (mul_pos hμ₀_pos hlam₁_pos)
          (mul_le_mul_of_nonneg_right hμ hlam₁_pos.le)
      have h3 : I_norm / (μ₀ * lam₁) = θ * (T - t) := by
        dsimp [θ]; field_simp [hT_pos.ne', hμ₀_pos.ne', hlam₁_pos.ne']
      exact h1.trans (h2.trans_eq h3)
    have hunion : Icc t T = A ∪ Ac := by
      ext τ; simp only [A, Ac, mem_union, mem_ofPred_eq]
      exact ⟨fun hτ ↦ (lt_or_ge ‖u_mk τ‖ (μ * lam₁)).imp (fun h ↦ ⟨hτ, h⟩) (fun h ↦ ⟨hτ, h⟩),
        fun h ↦ h.elim (·.1) (·.1)⟩
    have hdisj : Disjoint A Ac := Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.2).false
    have hvol_sum : (T - t) = (volume A).toReal + (volume Ac).toReal := by
      have hvol : volume (Icc t T) = volume A + volume Ac := by
        rw [hunion, measure_union hdisj hAc_meas]
      have hreal := congrArg ENNReal.toReal hvol
      rw [Real.volume_Icc, ENNReal.toReal_ofReal hT_pos.le, ENNReal.toReal_add hA_fin hAc_fin]
        at hreal
      exact hreal
    linarith
  have hne_null : volume {τ ∈ Icc t T | deriv y τ ≠ u_mk τ} = 0 := by
    have h0 : (volume.restrict (Icc t T)) {τ | deriv y τ ≠ u_mk τ} = 0 := ae_iff.mp hu_ae
    rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
  rcases hDom with hReal | hL
  · obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hne_null
    let δ : ℝ := (lam - lam₁) / lam₁
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlam₁_lt) hlam₁_pos
    let B : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam)
    have hB_well : IsWellInsideDom t T Λ d B := by
      rw [isWellInsideDom_iff]
      refine ⟨fun ω hω ↦ mem_effectiveDom_iff.mpr ⟨hω.1, hReal ω.1 hω.1 ω.2.1 ω.2.2⟩,
        1, zero_lt_one, fun ω _ ↦ ?_⟩
      have hemp : ambientDomCompl t T Λ = ∅ := by
        ext ω'; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; exact (hReal ω'.1 h1 ω'.2.1 ω'.2.2).ne h2
      rw [setDistLike_apply, hemp, image_empty, sInf_empty]; exact le_top
    obtain ⟨M₀, hM₀⟩ := hB'_bdd B Subset.rfl hB_well
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ₀ * lam₁}
    let Ω := A \ N
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)
    have hΩ_meas : MeasurableSet Ω := hA_meas.diff hN_meas
    have hΩ_sub : Ω ⊆ Icc t T := fun _ h ↦ h.1.1
    have hΩ_vol_eq : volume Ω = volume A := measure_sdiff_null hN_vol
    have hΩ_vol_pos : 0 < (volume Ω).toReal :=
      h1θ_pos.trans_le (hΩ_vol_eq.symm ▸ hΩμ_vol μ₀ le_rfl)
    refine ⟨lam₁, μ₀, δ, M, Ω, hlam₁_pos, hlam₁_lt, hμ₀_pos, hμ₀_lt1, hδ_pos, hM_nn,
      hΩ_meas, hΩ_sub, hΩ_vol_pos, fun τ hτ ↦ ?_⟩
    have hτI : τ ∈ Icc t T := hτ.1.1
    have hτ_eq : deriv y τ = u_mk τ := by
      by_contra hne; exact hτ.2 (hN_sub ⟨hτI, hne⟩)
    have hτ_norm : ‖u_mk τ‖ < μ₀ * lam₁ := hτ.1.2
    have hnorm1 : ‖μ₀⁻¹ • deriv y τ‖ ≤ lam₁ := by
      rw [hτ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ₀_pos)]
      exact ((inv_mul_le_iff₀ hμ₀_pos).mpr hτ_norm.le)
    have hnorm2 : ‖(1 + δ) • (μ₀⁻¹ • deriv y τ)‖ ≤ lam := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + δ)]
      have h1d : 1 + δ = lam / lam₁ := by dsimp [δ]; field_simp [hlam₁_pos.ne']; ring
      rw [h1d]
      calc (lam / lam₁) * ‖μ₀⁻¹ • deriv y τ‖ ≤ (lam / lam₁) * lam₁ :=
            mul_le_mul_of_nonneg_left hnorm1 (div_nonneg (hlam₁_pos.trans hlam₁_lt).le hlam₁_pos.le)
        _ = lam := div_mul_cancel₀ lam hlam₁_pos.ne'
    have hmem1 : (τ, y τ, μ₀⁻¹ • deriv y τ) ∈ B :=
      ⟨hτI, ⟨τ, hτI, rfl⟩, mem_closedBall_zero_iff.mpr (hnorm1.trans hlam₁_lt.le)⟩
    have hmem2 : (τ, y τ, (1 + δ) • (μ₀⁻¹ • deriv y τ)) ∈ B :=
      ⟨hτI, ⟨τ, hτI, rfl⟩, mem_closedBall_zero_iff.mpr hnorm2⟩
    exact ⟨hτ_eq, hτ_norm, hReal τ hτI _ _, (hM₀ _ hmem2).trans (le_max_left _ _),
      (hM₀ _ hmem1).trans (le_max_left _ _)⟩
  · have hLu : TendstoTopAtDomBoundary t T Λ velDistLike (Icc t T ×ˢ (y '' Icc t T)) :=
      hL.to_velDistLike hd
    have hΛ_meas := (isFactoredLagrangianOn_iff.mp hBasic).1
    have hhy_aem : AEMeasurable (fun τ ↦ y τ) (volume.restrict (Icc t T)) :=
      (hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
    have hΛy_aem : AEMeasurable (fun τ ↦ Λ (τ, y τ, deriv y τ)) (volume.restrict (Icc t T)) :=
      hΛ_meas.comp_aemeasurable
        (aemeasurable_id.prodMk (hhy_aem.prodMk hy_int.aestronglyMeasurable.aemeasurable))
    let f_mk : ℝ → ℝ≥0∞ := hΛy_aem.mk (fun τ ↦ Λ (τ, y τ, deriv y τ))
    have hf_meas : Measurable f_mk := hΛy_aem.measurable_mk
    have hf_ae : (fun τ ↦ Λ (τ, y τ, deriv y τ)) =ᵐ[volume.restrict (Icc t T)] f_mk :=
      hΛy_aem.ae_eq_mk
    have hf_ne_null : volume {τ ∈ Icc t T | Λ (τ, y τ, deriv y τ) ≠ f_mk τ} = 0 := by
      have h0 : (volume.restrict (Icc t T)) {τ | Λ (τ, y τ, deriv y τ) ≠ f_mk τ} = 0 :=
        ae_iff.mp hf_ae
      rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
    obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ :=
      exists_measurable_superset_of_null (measure_union_null hne_null hf_ne_null)
    let L_val : ℝ := (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)).toReal
    let r : ℝ := (L_val + 1) / (((1 - θ) / 2) * (T - t)) + 1
    have hhalf_pos : 0 < ((1 - θ) / 2) * (T - t) := by linarith
    have hr_pos : 0 < r := by
      have : 0 ≤ L_val := ENNReal.toReal_nonneg
      dsimp [r]; positivity
    have hL_div_r : L_val / r < ((1 - θ) / 2) * (T - t) := by
      rw [div_lt_iff₀ hr_pos]
      have h1 : (L_val + 1) / (((1 - θ) / 2) * (T - t)) < r := by dsimp [r]; linarith
      have h2 := (div_lt_iff₀ hhalf_pos).mp h1
      linarith
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_bound⟩ := tendstoTopAtDomBoundary_iff.mp hLu r hr_pos
    let ρ : ℝ := ρ₀ / 2
    have hρ_pos : 0 < ρ := by positivity
    let μ : ℝ := max μ₀ (lam₁ / (lam₁ + ρ / 2))
    have hμ_ge_μ₀ : μ₀ ≤ μ := le_max_left _ _
    have hμ_ge_frac : lam₁ / (lam₁ + ρ / 2) ≤ μ := le_max_right _ _
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ_ge_μ₀
    have hμ_lt1 : μ < 1 := max_lt hμ₀_lt1 ((div_lt_one (by positivity)).mpr (by linarith))
    have hμ_shift : (μ⁻¹ - 1) * lam₁ ≤ ρ / 2 := by
      have h1 : lam₁ ≤ μ * (lam₁ + ρ / 2) := (div_le_iff₀ (by positivity)).mp hμ_ge_frac
      have h2 : μ⁻¹ * lam₁ ≤ lam₁ + ρ / 2 := (inv_mul_le_iff₀ hμ_pos).mpr (by linarith)
      linarith
    let δ : ℝ := min ((lam - lam₁) / lam₁) (μ * ρ / (2 * lam₁))
    have hδ_pos : 0 < δ :=
      lt_min (div_pos (sub_pos.mpr hlam₁_lt) hlam₁_pos)
        (div_pos (mul_pos hμ_pos hρ_pos) (by positivity))
    have hδ_rho : ((1 + δ) * μ⁻¹ - 1) * lam₁ ≤ ρ := by
      have h1 : δ ≤ μ * ρ / (2 * lam₁) := min_le_right _ _
      have h2 : δ * (2 * lam₁) ≤ μ * ρ := (le_div_iff₀ (by positivity)).mp h1
      have h3 : δ * μ⁻¹ * lam₁ ≤ ρ / 2 := by
        rw [mul_comm δ μ⁻¹, mul_assoc]
        exact (inv_mul_le_iff₀ hμ_pos).mpr (by linarith)
      linarith
    let J := {τ ∈ Icc t T | f_mk τ < ENNReal.ofReal r}
    let Jc := {τ ∈ Icc t T | ENNReal.ofReal r ≤ f_mk τ}
    have hJ_meas : MeasurableSet J :=
      measurableSet_Icc.inter (measurableSet_lt hf_meas measurable_const)
    have hJc_meas : MeasurableSet Jc :=
      measurableSet_Icc.inter (measurableSet_le measurable_const hf_meas)
    have hJc_sub : Jc ⊆ Icc t T := fun _ h ↦ h.1
    have hJc_vol_lt : (volume Jc).toReal < ((1 - θ) / 2) * (T - t) := by
      have hmark : ENNReal.ofReal r * volume Jc ≤ ∫⁻ s in Icc t T, Λ (s, y s, deriv y s) := by
        calc ENNReal.ofReal r * volume Jc
            = ∫⁻ _ in Jc, ENNReal.ofReal r := by rw [setLIntegral_const]
          _ ≤ ∫⁻ τ in Jc, f_mk τ := setLIntegral_mono' hJc_meas fun _ h ↦ h.2
          _ ≤ ∫⁻ τ in Icc t T, f_mk τ := lintegral_mono_set hJc_sub
          _ = ∫⁻ τ in Icc t T, Λ (τ, y τ, deriv y τ) := lintegral_congr_ae hf_ae.symm
      have hJc_fin : volume Jc ≠ ⊤ := ((measure_mono hJc_sub).trans_lt measure_Icc_lt_top).ne
      have hreal := ENNReal.toReal_mono hΛ_int.ne hmark
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le] at hreal
      exact ((le_div_iff₀' hr_pos).mpr hreal).trans_lt hL_div_r
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
    let Ω₀ := (A ∩ J) \ N
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)
    have hΩ₀_meas : MeasurableSet Ω₀ := (hA_meas.inter hJ_meas).diff hN_meas
    have hΩ₀_sub : Ω₀ ⊆ Icc t T := fun _ h ↦ h.1.1.1
    have hΩ₀_vol_pos : 0 < (volume Ω₀).toReal := by
      have hvol_eq : volume Ω₀ = volume (A ∩ J) := measure_sdiff_null hN_vol
      have hA_sub_union : A ⊆ (A ∩ J) ∪ Jc := by
        intro τ hτ
        by_cases hf : f_mk τ < ENNReal.ofReal r
        · exact Or.inl ⟨hτ, hτ.1, hf⟩
        · exact Or.inr ⟨hτ.1, not_lt.mp hf⟩
      have hA_fin : volume A ≠ ⊤ := ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt
        measure_Icc_lt_top).ne
      have hAJ_fin : volume (A ∩ J) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt
        hA_fin.lt_top).ne
      have hJc_fin : volume Jc ≠ ⊤ := ((measure_mono hJc_sub).trans_lt measure_Icc_lt_top).ne
      have hle_enn : volume A ≤ volume (A ∩ J) + volume Jc :=
        (measure_mono hA_sub_union).trans (measure_union_le _ _)
      have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAJ_fin, hJc_fin⟩) hle_enn
      rw [ENNReal.toReal_add hAJ_fin hJc_fin, ← hvol_eq] at hle_real
      linarith [hΩμ_vol μ hμ_ge_μ₀]
    have hΩ₀_vel : ∀ τ ∈ Ω₀, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        (τ, y τ, μ⁻¹ • deriv y τ) ∈ effectiveDom t T Λ ∧
        (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) ∈ effectiveDom t T Λ := by
      intro τ hτ
      have hτI : τ ∈ Icc t T := hτ.1.1.1
      have hτ_eq : deriv y τ = u_mk τ := by
        by_contra hne; exact hτ.2 (hN_sub (Or.inl ⟨hτI, hne⟩))
      have hτ_f : Λ (τ, y τ, deriv y τ) = f_mk τ := by
        by_contra hne; exact hτ.2 (hN_sub (Or.inr ⟨hτI, hne⟩))
      have hτ_norm : ‖u_mk τ‖ < μ * lam₁ := hτ.1.1.2
      have hΛ_lt_r : Λ (τ, y τ, deriv y τ) < ENNReal.ofReal r := hτ_f.symm ▸ hτ.1.2.2
      have hdom_τ : (τ, y τ, deriv y τ) ∈ effectiveDom t T Λ :=
        mem_effectiveDom_iff.mpr ⟨hτI, hΛ_lt_r.trans ENNReal.ofReal_lt_top⟩
      have hdist_2ρ : ENNReal.ofReal (2 * ρ) ≤
          setDistLike velDistLike (τ, y τ, deriv y τ) (ambientDomCompl t T Λ) := by
        have h2ρ : 2 * ρ = ρ₀ := by dsimp [ρ]; ring
        rw [h2ρ]
        by_contra! hlt_d
        have hge := hρ₀_bound τ (y τ) (deriv y τ) hdom_τ hlt_d.le ⟨hτI, τ, hτI, rfl⟩
        exact (hΛ_lt_r.trans_le hge).false
      have hdy_le : ‖deriv y τ‖ ≤ lam₁ := by
        rw [hτ_eq]; exact hτ_norm.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le)
      have hshift1 : ‖μ⁻¹ • deriv y τ - deriv y τ‖ ≤ 2 * ρ / 2 := by
        have heq : μ⁻¹ • deriv y τ - deriv y τ = (μ⁻¹ - 1) • deriv y τ := by
          rw [sub_smul, one_smul]
        have h1pos : 0 ≤ μ⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hμ_pos).mpr hμ_lt1.le)
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1pos]
        calc (μ⁻¹ - 1) * ‖deriv y τ‖ ≤ (μ⁻¹ - 1) * lam₁ := mul_le_mul_of_nonneg_left hdy_le h1pos
          _ ≤ ρ / 2 := hμ_shift
          _ ≤ 2 * ρ / 2 := by linarith
      have hshift2 : ‖(1 + δ) • (μ⁻¹ • deriv y τ) - deriv y τ‖ ≤ 2 * ρ / 2 := by
        have heq : (1 + δ) • (μ⁻¹ • deriv y τ) - deriv y τ = ((1 + δ) * μ⁻¹ - 1) • deriv y τ := by
          rw [smul_smul, sub_smul, one_smul]
        have hpos : 0 ≤ (1 + δ) * μ⁻¹ - 1 := by
          have h1 : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ_pos).mpr hμ_lt1.le
          nlinarith [hδ_pos]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
        calc ((1 + δ) * μ⁻¹ - 1) * ‖deriv y τ‖ ≤ ((1 + δ) * μ⁻¹ - 1) * lam₁ :=
              mul_le_mul_of_nonneg_left hdy_le hpos
          _ ≤ ρ := hδ_rho
          _ = 2 * ρ / 2 := by ring
      obtain ⟨hdom1, -⟩ := wellInside_shift_mem_and_dist isDistanceLikeOn_velDistLike
        hasVelTriangleOn_velDistLike (by positivity : 0 < 2 * ρ) hτI hdist_2ρ hshift1
      obtain ⟨hdom2, -⟩ := wellInside_shift_mem_and_dist isDistanceLikeOn_velDistLike
        hasVelTriangleOn_velDistLike (by positivity : 0 < 2 * ρ) hτI hdist_2ρ hshift2
      exact ⟨hτ_eq, hτ_norm, hdom1, hdom2⟩
    let y_cut : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ y (max t (min T τ))
    have hy_cut_cont : Continuous y_cut :=
      hy_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun τ ↦ ⟨le_max_left _ _, max_le htT (min_le_left _ _)⟩
    have hy_cut_eq : ∀ τ ∈ Icc t T, y_cut τ = y τ := fun τ hτ ↦ by
      dsimp [y_cut]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
    let h_fn : ℝ → ℝ≥0∞ := fun τ ↦
      max (Λ (τ, y_cut τ, (1 + δ) • (μ⁻¹ • u_mk τ))) (Λ (τ, y_cut τ, μ⁻¹ • u_mk τ))
    have hh_meas : Measurable h_fn :=
      (hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
        ((hu_sm.measurable.const_smul μ⁻¹).const_smul (1 + δ))))).max
        (hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
          (hu_sm.measurable.const_smul μ⁻¹))))
    let E : ℕ → Set ℝ := fun k ↦ {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      hΩ₀_meas.inter (measurableSet_le hh_meas measurable_const)
    have hΩ₀_cov : Ω₀ ⊆ ⋃ k : ℕ, E k := by
      intro τ hτ
      obtain ⟨hτ_eq, -, hdom1, hdom2⟩ := hΩ₀_vel τ hτ
      have hh_lt : h_fn τ < ⊤ := by
        dsimp [h_fn]
        rw [hy_cut_eq τ (hΩ₀_sub hτ), ← hτ_eq]
        exact max_lt (mem_effectiveDom_iff.mp hdom2).2 (mem_effectiveDom_iff.mp hdom1).2
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hh_lt.ne
      exact mem_iUnion.mpr ⟨k, hτ, hk.le⟩
    have hΩ₀_ne0 : volume Ω₀ ≠ 0 := fun h0 ↦ by
      rw [h0, ENNReal.toReal_zero] at hΩ₀_vol_pos
      exact lt_irrefl 0 hΩ₀_vol_pos
    have hk_ex : ∃ k : ℕ, volume (E k) ≠ 0 := by
      by_contra! hall
      exact hΩ₀_ne0 (measure_mono_null hΩ₀_cov (measure_iUnion_null hall))
    obtain ⟨k, hk_ne0⟩ := hk_ex
    let Ω : Set ℝ := E k
    have hΩ_meas : MeasurableSet Ω := hE_meas k
    have hΩ_sub : Ω ⊆ Icc t T := fun _ h ↦ hΩ₀_sub h.1
    have hΩ_fin : volume Ω ≠ ⊤ := ((measure_mono hΩ_sub).trans_lt measure_Icc_lt_top).ne
    have hΩ_vol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hk_ne0 hΩ_fin
    refine ⟨lam₁, μ, δ, (k : ℝ), Ω, hlam₁_pos, hlam₁_lt, hμ_pos, hμ_lt1, hδ_pos,
      Nat.cast_nonneg k, hΩ_meas, hΩ_sub, hΩ_vol_pos, fun τ hτ ↦ ?_⟩
    obtain ⟨hτ_eq, hτ_norm, hdom1, hdom2⟩ := hΩ₀_vel τ hτ.1
    have hle_k : h_fn τ ≤ ENNReal.ofReal (k : ℝ) := by
      simpa only [ENNReal.ofReal_natCast] using hτ.2
    have h1_le : Λ (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) ≤ ENNReal.ofReal (k : ℝ) := by
      have h1 := (le_max_left _ _).trans hle_k
      rwa [hy_cut_eq τ (hΩ_sub hτ), ← hτ_eq] at h1
    have h2_le : Λ (τ, y τ, μ⁻¹ • deriv y τ) ≤ ENNReal.ofReal (k : ℝ) := by
      have h2 := (le_max_right _ _).trans hle_k
      rwa [hy_cut_eq τ (hΩ_sub hτ), ← hτ_eq] at h2
    exact ⟨hτ_eq, hτ_norm, (mem_effectiveDom_iff.mp hdom2).2,
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) h1_le,
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) h2_le⟩

/-- Claim 2 of Theorem 3.2 (with repaired local time-Lipschitz Condition (S)): for any two-endpoint
state-constrained trajectory `y ∈ twoEndpointTraj p t T X Y S` with finite energy, bounded
continuous strictly positive `Ψ`, bounded `Λ` on small velocities (`B^w_{y,Λ}`) and on well-inside
subsets of `[t, T] × y([t, T]) × B_λ` (`B'_{y,Λ}`), and either real-valued `Λ` or boundary
divergence `(L_{y,Λ})`, there is no Lavrentiev gap at `y`. -/
theorem noLavrentievGapAt_twoEndpointTraj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hd : IsDistanceLikeOn t T d)
    (hy : y ∈ twoEndpointTraj p t T X Y S)
    (hFy : factoredEnergy t T Λ Ψ y < ⊤)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (hB' : ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ (y '' Icc t T))) :
    NoLavrentievGapAt p t T Λ Ψ (twoEndpointTraj p t T X Y S) y := by
  obtain ⟨hyW, hy_t, hy_T, hy_img⟩ := mem_twoEndpointTraj_iff.mp hy
  rcases htT.eq_or_lt with rfl | hlt
  · rw [noLavrentievGapAt_iff]
    refine ⟨fun _ _ ↦ y t, fun _ ↦ ?_, ?_, ?_⟩
    · have hlip : IsLipschitzCurveOn t t (fun _ ↦ y t) :=
        isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const (y t)).lipschitzOnWith⟩
      refine ⟨hlip, mem_twoEndpointTraj_iff.mpr ⟨hlip.memW1pInterval le_rfl, hy_t, hy_T, ?_⟩⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hy_img ⟨t, left_mem_Icc.mpr le_rfl, rfl⟩
    · simp [factoredEnergy_apply]
    · rw [tendstoInW1pInterval_iff]
      exact ⟨by simp, by simp⟩
  · obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
    have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
      (lintegral_lagrangian_le_div_of_psi_ge (Λ := Λ) hmΨ hPΨ').trans_lt
        (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
    obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
    have hy_int := hyW.integrableOn_deriv hp htT
    let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
    have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
    have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
    obtain ⟨lam, hlam_gt, hB'_bdd⟩ := hB'
    obtain ⟨lam₁, μ, δ, M, Ω, hlam₁_pos, _, hμ_pos, hμ_lt1, hδ_pos, hM_nn, hΩ_meas, hΩ_sub,
      hΩ_vol_pos, hΩ_prop⟩ :=
      exists_twoEndpoint_slowdown_set hlt hp hBasic hd hyW hu_sm hu_ae hΛ_int hlam_gt hB'_bdd hDom
    obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw
    let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
    have hI_nn : 0 ≤ I_norm := integral_nonneg fun _ ↦ norm_nonneg _
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
    let N₀ : ℝ := max (max ν₀ lam₁) (I_norm / ((1 - μ) * (volume Ω).toReal))
    let ν : ℕ → ℝ := fun h ↦ N₀ + (h : ℝ) + 1
    have hν_ge_lam : ∀ h, lam₁ ≤ ν h := fun h ↦ by
      have h1 : lam₁ ≤ N₀ := (le_max_right ν₀ lam₁).trans (le_max_left _ _)
      dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hν_pos : ∀ h, 0 < ν h := fun h ↦ hlam₁_pos.trans_le (hν_ge_lam h)
    have hν_top : Tendsto ν atTop atTop :=
      Filter.tendsto_atTop_mono (fun h ↦ by
        have hN0 : 0 ≤ N₀ := hlam₁_pos.le.trans ((le_max_right ν₀ lam₁).trans (le_max_left _ _))
        dsimp [ν]; linarith) tendsto_natCast_atTop_atTop
    let S : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
    let ε : ℕ → ℝ := fun h ↦ ∫ τ in S h, (‖u_mk τ‖ / ν h - 1)
    have hε_bounds : ∀ h, 0 ≤ ε h ∧ ε h ≤ I_norm / ν h := fun h ↦ by
      have hp0 := reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
        MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
      exact ⟨hp0.2.2.2.1, hp0.2.2.2.2.1⟩
    have hε_div_le : ∀ h, ε h / (1 - μ) ≤ (volume Ω).toReal := fun h ↦ by
      have h1 : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ ν h := by
        have hN : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ N₀ := le_max_right _ _
        dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      have h2 : I_norm / ν h ≤ (1 - μ) * (volume Ω).toReal :=
        (div_le_iff₀ (hν_pos h)).mpr ((div_le_iff₀ (mul_pos h1μ_pos hΩ_vol_pos)).mp h1 |>.trans_eq
          (mul_comm _ _))
      exact (div_le_iff₀ h1μ_pos).mpr ((hε_bounds h).2.trans (h2.trans_eq (mul_comm _ _)))
    have hSig_ex : ∀ h, ∃ Sig : Set ℝ, MeasurableSet Sig ∧ Sig ⊆ Ω ∧
        (volume Sig).toReal = ε h / (1 - μ) := fun h ↦
      exists_measurable_subset_volume_eq htT hΩ_meas hΩ_sub
        (div_nonneg (hε_bounds h).1 h1μ_pos.le) (hε_div_le h)
    choose Sig hSig_meas hSig_subΩ hSig_vol_eq using hSig_ex
    have hSig_sub : ∀ h, Sig h ⊆ Icc t T := fun h ↦ (hSig_subΩ h).trans hΩ_sub
    have hSig_disj : ∀ h, Disjoint (S h) (Sig h) := fun h ↦
      Set.disjoint_left.mpr fun τ hτS hτSig ↦ by
        have hlt_u : ‖u_mk τ‖ < μ * lam₁ := (hΩ_prop τ (hSig_subΩ h hτSig)).2.1
        have hle_ν : μ * lam₁ ≤ ν h := (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le).trans
          (hν_ge_lam h)
        linarith [hτS.2]
    have hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h := fun h τ hτ ↦
      (hΩ_prop τ (hSig_subΩ h hτ)).2.1.le.trans (mul_le_mul_of_nonneg_left (hν_ge_lam h) hμ_pos.le)
    have hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0) := by
      have hreal_zero : Tendsto (fun h ↦ (volume (Sig h)).toReal) atTop (𝓝 0) := by
        have hI_div_zero : Tendsto (fun h ↦ I_norm / ν h / (1 - μ)) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := I_norm)).div_atTop hν_top).div_const (1 - μ)
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun h ↦ ?_) hI_div_zero
        rw [hSig_vol_eq h]
        exact div_le_div_of_nonneg_right (hε_bounds h).2 h1μ_pos.le
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
      simp only [ENNReal.ofReal_zero] at hof
      refine hof.congr fun h ↦ ?_
      have hfin : volume (Sig h) ≠ ⊤ := ((measure_mono (hSig_sub h)).trans_lt measure_Icc_lt_top).ne
      exact ENNReal.ofReal_toReal hfin
    let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (S h) (Sig h) μ (ν h)
    let φ : ℕ → ℝ → ℝ := fun h ↦ reparamFromLeft t (w h)
    have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
      (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
    have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
    have hw_total : ∀ h, (∫ τ in Icc t T, w h τ) = T - t := fun h ↦ by
      rw [(hprops h).2.2.2.2.2.2.1, hSig_vol_eq h]
      field_simp [h1μ_pos.ne']; ring
    have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T :=
      fun h ↦ absolutelyContinuousOnInterval_reparamFromLeft htT (hw_int h)
    have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
      fun h ↦ ae_deriv_reparamFromLeft htT (hw_int h)
    have hφ_ge : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv (φ h) τ := fun h ↦
      (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
    have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
      (hφ_ge h).mono fun _ hμτ ↦ hμ_pos.trans_le hμτ
    have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
      fun h ↦ by
        filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
    have hφ_t : ∀ h, φ h t = t := fun h ↦ reparamFromLeft_self t (w h)
    have hφ_T : ∀ h, φ h T = T := fun h ↦ by
      dsimp [φ]
      rw [reparamFromLeft_apply, intervalIntegral.integral_of_le htT,
        ← integral_Icc_eq_integral_Ioc, hw_total h]
      ring
    have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by
      rw [hφ_t h, hφ_T h]
    let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
    rw [noLavrentievGapAt_iff]
    refine ⟨ySeq, fun h ↦ ?_, ?_, ?_⟩
    · have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) hμ_pos
        (hν_pos h).le (hφ_ge h) (hy_speed h) (hφ_surj h)
      obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
      have hψt : reparamInvOn (φ h) t T t = t := by
        have h1 := hinv.1 (left_mem_Icc.mpr htT); rwa [hφ_t h] at h1
      have hψT : reparamInvOn (φ h) t T T = T := by
        have h1 := hinv.1 (right_mem_Icc.mpr htT); rwa [hφ_T h] at h1
      exact ⟨hW.1, mem_twoEndpointTraj_iff.mpr ⟨hW.2.1,
        show y (reparamInvOn (φ h) t T t) = X by rw [hψt, hy_t],
        show y (reparamInvOn (φ h) t T T) = Y by rw [hψT, hy_T], hW.2.2.2.trans hy_img⟩⟩
    · exact factoredEnergy_reparam_bound htT hp hBasic hS hStruct hyW hu_sm hu_ae hΛ_int hBΨ hCΨ
        ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ hμ_pos hμ_lt1.le hδ_pos hM_nn hlam₁_pos hν_ge_lam hν_top
        hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol (fun hμ1 ↦ (hμ_lt1.ne hμ1).elim)
        (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.1)
        (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.2.1)
        (fun h τ hτ ↦ (hΩ_prop τ (hSig_subΩ h hτ)).2.2.2.2)
        (fun h τ hτ ↦ by
          have hpτ := hΩ_prop τ (hSig_subΩ h hτ)
          rw [hpτ.1]
          exact hpτ.2.1.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le))
        hφ_ac hφ_deriv hφ_surj (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)
    · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae hμ_pos hμ_lt1.le hν_pos hν_top
        hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol hφ_ac hφ_deriv hφ_surj
        (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)

end TwoEndpointLavrentievGap

end Papers.arxiv_2201_07222
