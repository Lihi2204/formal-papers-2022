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

public import Papers.arxiv_2201_07222.LavrentievGap
public import Papers.arxiv_2201_07222.ManiaReparam

/-!
# Non-Occurrence of the Lavrentiev Phenomenon for Constrained Non-Autonomous Functionals

This module formalizes Section 3.2 (Corollary 3.6, Remark 3.7, Remark 3.8, and Corollary 3.9) of
Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals
with state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_oneEndpointTraj`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_rightEndpointTraj`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_twoEndpointTraj`:
  non-occurrence of the Lavrentiev phenomenon for initial-endpoint, terminal-endpoint, and
  two-endpoint state-constrained problems (Corollary 3.6, Claims 1–2, with repaired local
  time-Lipschitz Condition (S) and velocity-shift triangle compatibility).
* `Papers.«arxiv-2201.07222».norm_le_add_right_of_hasLinearGrowthBelow`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_oneEndpointTraj_of_linearGrowth`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_rightEndpointTraj_of_linearGrowth`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth`:
  terminal-endpoint pointwise norm bound and localized single-`(K, λ)` criteria under linear
  growth from below `(G_Λ)` (Corollary 3.6, Claim 3).
* `Papers.«arxiv-2201.07222».mania_factorization_necessity_of_positivity`:
  sharpness of `Ψ ≥ m_Ψ > 0` in Claim 2 via Manià's autonomous-velocity factorization
  `(maniaVelLag, maniaStatePsi)` (Remark 3.7).
* `Papers.«arxiv-2201.07222».bddOn_smallVel_dom_of_bddOn_smallVel`,
  `Papers.«arxiv-2201.07222».bddOn_wellInside_of_bddOn_bounded_real`,
  `Papers.«arxiv-2201.07222».exists_tendstoTopAtDomBoundary_not_realValued`:
  comparison implications between `(B_Λ)`, `(U_Λ)`, `(B^w_Λ)`, `(B'_Λ)`, and `(L_Λ)`
  (Remark 3.8).
* `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_twoEndpointTraj_realValued`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_oneEndpointTraj_realValued`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_rightEndpointTraj_realValued`:
  non-occurrence of the Lavrentiev phenomenon for real-valued radially convex Lagrangians with
  continuous strictly positive `Ψ` and `Λ` bounded on bounded sets (Corollary 3.9, with repaired
  Condition (S)).

## Source correspondence

* Section 3.2 (`\label{coro:Lav3}` Claims 1–3):
  `noLavrentievPhenomenon_oneEndpointTraj`, `noLavrentievPhenomenon_rightEndpointTraj`,
  `noLavrentievPhenomenon_twoEndpointTraj`,
  `norm_le_add_right_of_hasLinearGrowthBelow`,
  `noLavrentievPhenomenon_oneEndpointTraj_of_linearGrowth`,
  `noLavrentievPhenomenon_rightEndpointTraj_of_linearGrowth`,
  `noLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth`.
* Section 3.2 (Remark 3.7): `mania_factorization_necessity_of_positivity`.
* Section 3.2 (`\label{rem:hdyroi}`):
  `bddOn_smallVel_dom_of_bddOn_smallVel`, `bddOn_wellInside_of_bddOn_bounded_real`,
  `exists_tendstoTopAtDomBoundary_not_realValued`.
* Section 3.2 (`\label{coro:Lav3real}`):
  `noLavrentievPhenomenon_twoEndpointTraj_realValued`,
  `noLavrentievPhenomenon_oneEndpointTraj_realValued`,
  `noLavrentievPhenomenon_rightEndpointTraj_realValued`.

## Formalization notes

In Section 3.2 (`\label{coro:Lav3}` and `\label{coro:Lav3real}`), Condition (S) (`HasConditionSOn`)
is omitted from the printed corollary headers, although both results deduce from Theorem 3.2,
whose proof explicitly relies on Condition (S). As shown by
`exists_counterexample_omitted_conditionS` in `ManiaExamples.lean`, omitting `HasConditionSOn`
leaves every printed hypothesis of Corollary 3.6 Claims 1–2 and Corollary 3.9 satisfied by
Manià's example while the Lavrentiev phenomenon occurs. Moreover, when `Λ` is extended-valued in
Claims 2–3, `HasVelTriangleOn t T d` is required for arbitrary distance-like functions
(`exists_counterexample_lemma_M_without_velTriangle` in `SubgradientBounds.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Non-Occurrence of the Lavrentiev Phenomenon (Corollary 3.6, Claims 1–2) -/

section CorollaryLav3

private lemma exists_pos_bound_image_Icc {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (htT : t ≤ T) (hy : MemW1pInterval p t T y) :
    ∃ K : ℝ, 0 < K ∧ y '' Icc t T ⊆ Metric.closedBall 0 K := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.continuousOn htT)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hC s hs).trans (le_max_left _ _)

private lemma tendstoTopAtDomBoundary_mono_set {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {G₁ G₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hsub : G₁ ⊆ G₂)
    (hlim : TendstoTopAtDomBoundary t T Λ d G₂) :
    TendstoTopAtDomBoundary t T Λ d G₁ := by
  rw [tendstoTopAtDomBoundary_iff] at hlim ⊢
  intro r hr
  obtain ⟨ρ, hρ, hbound⟩ := hlim r hr
  exact ⟨ρ, hρ, fun s z v hdom hd hG₁ ↦ hbound s z v hdom hd (hsub hG₁)⟩

/-- Claim 1 of Corollary 3.6 (with repaired local time-Lipschitz Condition (S)): non-occurrence
of the Lavrentiev phenomenon for the initial-endpoint state-constrained variational problem
`oneEndpointTraj p t T X S`. -/
theorem noLavrentievPhenomenon_oneEndpointTraj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {X : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hBΨ : ∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) :
    NoLavrentievPhenomenon p t T Λ Ψ (oneEndpointTraj p t T X S) := by
  refine noLavrentievPhenomenon_of_forall_noLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc htT hyW
  obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
  have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
    (lintegral_lagrangian_le_div_of_psi_ge hmΨ fun s hs z _ ↦ hPΨ' s hs z).trans_lt
      (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ K hK_pos
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw K hK_pos
  exact noLavrentievGapAt_oneEndpointTraj htT hp hBasic hS hStruct hy hΛ_int
    ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
    (fun z hz ↦ hCΨ K hK_pos z (hy_sub hz))
    ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩

/-- Symmetric terminal-endpoint counterpart to Claim 1 of Corollary 3.6 (with repaired local
time-Lipschitz Condition (S)): non-occurrence of the Lavrentiev phenomenon for
`rightEndpointTraj p t T Y S`. -/
theorem noLavrentievPhenomenon_rightEndpointTraj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hBΨ : ∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) :
    NoLavrentievPhenomenon p t T Λ Ψ (rightEndpointTraj p t T Y S) := by
  refine noLavrentievPhenomenon_of_forall_noLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc htT hyW
  obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
  have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
    (lintegral_lagrangian_le_div_of_psi_ge hmΨ fun s hs z _ ↦ hPΨ' s hs z).trans_lt
      (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ K hK_pos
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw K hK_pos
  exact noLavrentievGapAt_rightEndpointTraj htT hp hBasic hS hStruct hy hΛ_int
    ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
    (fun z hz ↦ hCΨ K hK_pos z (hy_sub hz))
    ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩

/-- Claim 2 of Corollary 3.6 (with repaired local time-Lipschitz Condition (S)): non-occurrence of
the Lavrentiev phenomenon for the two-endpoint state-constrained variational problem
`twoEndpointTraj p t T X Y S`. -/
theorem noLavrentievPhenomenon_twoEndpointTraj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {X Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hd : IsDistanceLikeOn t T d)
    (hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hBΨ : ∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (hB' : ∀ K : ℝ, 0 < K → ∀ lam : ℝ, 0 < lam →
      ∀ B, B ⊆ Icc t T ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      ∀ K : ℝ, 0 < K → TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ Metric.closedBall 0 K)) :
    NoLavrentievPhenomenon p t T Λ Ψ (twoEndpointTraj p t T X Y S) := by
  refine noLavrentievPhenomenon_of_forall_noLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc htT hyW
  obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ K hK_pos
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw K hK_pos
  let avg : ℝ := (∫ s in Icc t T, ‖deriv y s‖) / (T - t)
  let lam : ℝ := max avg 0 + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith [le_max_right avg 0]
  have hlam_gt : avg < lam := by dsimp [lam]; linarith [le_max_left avg 0]
  refine noLavrentievGapAt_twoEndpointTraj htT hp hBasic hS hStruct hd hy hFy
    ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
    (fun z hz ↦ hCΨ K hK_pos z (hy_sub hz))
    ⟨mΨ, hmΨ, fun s hs z _ ↦ hPΨ' s hs z⟩
    ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩
    ⟨lam, hlam_gt, fun B hB_sub hB_well ↦
      hB' K hK_pos lam hlam_pos B
        (hB_sub.trans (prod_mono Subset.rfl (prod_mono hy_sub Subset.rfl))) hB_well⟩
    (hDom.imp_right fun hL ↦
      tendstoTopAtDomBoundary_mono_set (prod_mono Subset.rfl hy_sub) (hL K hK_pos))

end CorollaryLav3

/-! ### 2. Localized Linear-Growth Criteria (Corollary 3.6, Claim 3) -/

section LinearGrowthCriteria

private lemma sInf_image_memW1p_le_lipschitz {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (htT : t ≤ T) :
    sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) ≤
      sInf (factoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ}) :=
  sInf_le_sInf (image_mono fun _ hy ↦ ⟨hy.1.memW1pInterval htT, hy.2⟩)

private lemma exists_near_min_traj {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (hinf : sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, MemW1pInterval p t T y ∧ y ∈ Γ ∧ factoredEnergy t T Λ Ψ y < ⊤ ∧
      factoredEnergy t T Λ Ψ y <
        sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) +
          ENNReal.ofReal δ ∧
      (factoredEnergy t T Λ Ψ y).toReal <
        (sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ})).toReal + δ := by
  let infW : ℝ≥0∞ := sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ})
  have hlt_add : infW < infW + ENNReal.ofReal δ :=
    ENNReal.lt_add_right hinf.ne (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨_, ⟨y, ⟨hyW, hyΓ⟩, rfl⟩, hy_lt⟩ := sInf_lt_iff.mp hlt_add
  have hadd_lt_top : infW + ENNReal.ofReal δ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hinf, ENNReal.ofReal_lt_top⟩
  have hFy_lt_top : factoredEnergy t T Λ Ψ y < ⊤ := hy_lt.trans hadd_lt_top
  have hy_toReal : (factoredEnergy t T Λ Ψ y).toReal < infW.toReal + δ := by
    have h1 := (ENNReal.toReal_lt_toReal hFy_lt_top.ne hadd_lt_top.ne).mpr hy_lt
    rwa [ENNReal.toReal_add hinf.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h1
  exact ⟨y, hyW, hyΓ, hFy_lt_top, hy_lt, hy_toReal⟩

private lemma sInf_lipschitz_le_of_noLavrentievGapAt {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ≥0} {δ : ℝ} (hδ : δ ≤ (ε : ℝ))
    (hy_lt : factoredEnergy t T Λ Ψ y <
      sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) +
        ENNReal.ofReal δ)
    (hgap : NoLavrentievGapAt p t T Λ Ψ Γ y) :
    sInf (factoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ}) ≤
      sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) + ε := by
  obtain ⟨ySeq, hseq, hlimsup, -⟩ := noLavrentievGapAt_iff.mp hgap
  have hε_le : ENNReal.ofReal δ ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hδ
  have hlt_add : Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop <
      sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) + ε :=
    hlimsup.trans_lt (hy_lt.trans_le (add_le_add le_rfl hε_le))
  obtain ⟨h, hh⟩ := (Filter.eventually_lt_of_limsup_lt hlt_add).exists
  exact (sInf_le (mem_image_of_mem _ (hseq h))).trans hh.le

private lemma image_subset_closedBall_of_linearGrowth {p t T α d_g mΨ K infVal : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X : EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hG : HasLinearGrowthBelow t T Λ α d_g) (hmΨ : 0 < mΨ)
    (hPΨ : ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hyW : MemW1pInterval p t T y) (hy_t : y t = X) (hFy : factoredEnergy t T Λ Ψ y < ⊤)
    (h_lt : (factoredEnergy t T Λ Ψ y).toReal - infVal <
      (K - (‖X‖ + (infVal + mΨ * d_g * (T - t)) / (mΨ * α))) * (mΨ * α)) :
    y '' Icc t T ⊆ Metric.closedBall 0 K := by
  have hα : 0 < α := (hasLinearGrowthBelow_iff.mp hG).1
  let K₀ : ℝ := ‖X‖ + (infVal + mΨ * d_g * (T - t)) / (mΨ * α)
  rintro _ ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm := norm_le_add_of_hasLinearGrowthBelow htT hp hBasic hyW hFy hG hmΨ
    (fun s' hs' z _ ↦ hPΨ s' hs' z) hs
  rw [hy_t] at hnorm
  have h_div : ((factoredEnergy t T Λ Ψ y).toReal - infVal) / (mΨ * α) < K - K₀ :=
    (div_lt_iff₀ (mul_pos hmΨ hα)).mpr h_lt
  have hid : ‖X‖ + ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) / (mΨ * α) =
      K₀ + ((factoredEnergy t T Λ Ψ y).toReal - infVal) / (mΨ * α) := by
    dsimp [K₀]; ring
  exact hnorm.trans (by linarith)

/-- Claim 3 of Corollary 3.6 for the initial-endpoint problem `oneEndpointTraj p t T X S`:
under `HasLinearGrowthBelow t T Λ α d_g` and `Ψ ≥ mΨ > 0`, it suffices that `(B_Ψ)`, `(C_Ψ)`,
and `(B^w_Λ)` hold for a single `K > K₀`. -/
theorem noLavrentievPhenomenon_oneEndpointTraj_of_linearGrowth
    {p t T α d_g mΨ K : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {X : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlt : t < T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hG : HasLinearGrowthBelow t T Λ α d_g) (hmΨ : 0 < mΨ)
    (hPΨ : ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hinf : sInf (factoredEnergy t T Λ Ψ ''
      {y | MemW1pInterval p t T y ∧ y ∈ oneEndpointTraj p t T X S}) < ⊤)
    (hK : ‖X‖ + ((sInf (factoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ oneEndpointTraj p t T X S})).toReal +
        mΨ * d_g * (T - t)) / (mΨ * α) < K)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ Metric.closedBall 0 K, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) :
    NoLavrentievPhenomenon p t T Λ Ψ (oneEndpointTraj p t T X S) := by
  rw [noLavrentievPhenomenon_iff]
  refine le_antisymm (sInf_image_memW1p_le_lipschitz hlt.le) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hα : 0 < α := (hasLinearGrowthBelow_iff.mp hG).1
  let infVal : ℝ := (sInf (factoredEnergy t T Λ Ψ ''
    {y | MemW1pInterval p t T y ∧ y ∈ oneEndpointTraj p t T X S})).toReal
  let K₀ : ℝ := ‖X‖ + (infVal + mΨ * d_g * (T - t)) / (mΨ * α)
  let δ₀ : ℝ := (K - K₀) * (mΨ * α)
  have hδ₀_pos : 0 < δ₀ := mul_pos (sub_pos.mpr hK) (mul_pos hmΨ hα)
  let δ : ℝ := min (ε : ℝ) δ₀
  have hδ_pos : 0 < δ := lt_min hε hδ₀_pos
  obtain ⟨y, hyW, hyΓ, hFy_lt_top, hy_lt, hy_toReal⟩ := exists_near_min_traj hinf hδ_pos
  have hy_sub : y '' Icc t T ⊆ Metric.closedBall 0 K :=
    image_subset_closedBall_of_linearGrowth (infVal := infVal) hlt.le hp hBasic hG hmΨ hPΨ hyW
      (mem_oneEndpointTraj_iff.mp hyΓ).2.1 hFy_lt_top (by linarith [min_le_right (ε : ℝ) δ₀])
  have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
    (lintegral_lagrangian_le_div_of_psi_ge hmΨ fun s hs z _ ↦ hPΨ s hs z).trans_lt
      (ENNReal.div_lt_top hFy_lt_top.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw
  have hgap := noLavrentievGapAt_oneEndpointTraj hlt.le hp hBasic hS hStruct hyΓ hΛ_int
    ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
    (fun z hz ↦ hCΨ z (hy_sub hz))
    ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩
  exact sInf_lipschitz_le_of_noLavrentievGapAt (min_le_left _ _) hy_lt hgap

/-- Symmetric terminal-endpoint pointwise trajectory norm bound along `[t, T]` under
`HasLinearGrowthBelow` and `Ψ ≥ mΨ > 0`: for every `s ∈ Icc t T`,
`‖y s‖ ≤ ‖y T‖ + (F(y) + mΨ d_g (T - t)) / (mΨ α)`. -/
theorem norm_le_add_right_of_hasLinearGrowthBelow {p t T α d_g mΨ s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hL : IsFactoredLagrangianOn t T Λ Ψ)
    (hyW : MemW1pInterval p t T y)
    (hFy : factoredEnergy t T Λ Ψ y < ⊤)
    (hG : HasLinearGrowthBelow t T Λ α d_g)
    (hmΨ : 0 < mΨ)
    (hΨ : ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hs : s ∈ Icc t T) :
    ‖y s‖ ≤ ‖y T‖ + ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) / (mΨ * α) := by
  have hsub_uIcc : uIcc s T ⊆ uIcc t T := by
    rw [uIcc_of_le hs.2, uIcc_of_le htT]
    exact Icc_subset_Icc hs.1 le_rfl
  have hftc : y T - y s = ∫ u in s..T, deriv y u :=
    (((memW1pInterval_iff.mp hyW).1.mono hsub_uIcc).integral_deriv_eq_sub_of_finiteDimensional).symm
  have hdiff_le : ‖y T - y s‖ ≤ ∫ u in Icc t T, ‖deriv y u‖ := by
    rw [hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.2).trans ?_
    rw [intervalIntegral.integral_of_le hs.2]
    exact setIntegral_mono_set (hyW.integrableOn_deriv hp htT).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun u hu ↦ ⟨hs.1.trans hu.1.le, hu.2⟩)
  have htri : ‖y s‖ ≤ ‖y T‖ + ‖y T - y s‖ := by
    calc ‖y s‖ = ‖y T - (y T - y s)‖ := by abel_nf
      _ ≤ ‖y T‖ + ‖y T - y s‖ := norm_sub_le _ _
  linarith [integral_norm_deriv_le_of_hasLinearGrowthBelow htT hp hL hyW hFy hG hmΨ
    (fun s' hs' z _ ↦ hΨ s' hs' z)]

/-- Symmetric terminal-endpoint counterpart to Claim 3 of Corollary 3.6 for
`rightEndpointTraj p t T Y S`: under `HasLinearGrowthBelow t T Λ α d_g` and `Ψ ≥ mΨ > 0`, it
suffices that `(B_Ψ)`, `(C_Ψ)`, and `(B^w_Λ)` hold for a single `K > K₀`. -/
theorem noLavrentievPhenomenon_rightEndpointTraj_of_linearGrowth
    {p t T α d_g mΨ K : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlt : t < T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hG : HasLinearGrowthBelow t T Λ α d_g) (hmΨ : 0 < mΨ)
    (hPΨ : ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hinf : sInf (factoredEnergy t T Λ Ψ ''
      {y | MemW1pInterval p t T y ∧ y ∈ rightEndpointTraj p t T Y S}) < ⊤)
    (hK : ‖Y‖ + ((sInf (factoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ rightEndpointTraj p t T Y S})).toReal +
        mΨ * d_g * (T - t)) / (mΨ * α) < K)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ Metric.closedBall 0 K, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) :
    NoLavrentievPhenomenon p t T Λ Ψ (rightEndpointTraj p t T Y S) := by
  rw [noLavrentievPhenomenon_iff]
  refine le_antisymm (sInf_image_memW1p_le_lipschitz hlt.le) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hα : 0 < α := (hasLinearGrowthBelow_iff.mp hG).1
  let infVal : ℝ := (sInf (factoredEnergy t T Λ Ψ ''
    {y | MemW1pInterval p t T y ∧ y ∈ rightEndpointTraj p t T Y S})).toReal
  let K₀ : ℝ := ‖Y‖ + (infVal + mΨ * d_g * (T - t)) / (mΨ * α)
  let δ₀ : ℝ := (K - K₀) * (mΨ * α)
  have hδ₀_pos : 0 < δ₀ := mul_pos (sub_pos.mpr hK) (mul_pos hmΨ hα)
  let δ : ℝ := min (ε : ℝ) δ₀
  have hδ_pos : 0 < δ := lt_min hε hδ₀_pos
  obtain ⟨y, hyW, hyΓ, hFy_lt_top, hy_lt, hy_toReal⟩ := exists_near_min_traj hinf hδ_pos
  have hy_sub : y '' Icc t T ⊆ Metric.closedBall 0 K := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := norm_le_add_right_of_hasLinearGrowthBelow hlt.le hp hBasic hyW hFy_lt_top
      hG hmΨ hPΨ hs
    rw [(mem_rightEndpointTraj_iff.mp hyΓ).2.1] at hnorm
    have h_mul : (factoredEnergy t T Λ Ψ y).toReal - infVal < (K - K₀) * (mΨ * α) := by
      linarith [min_le_right (ε : ℝ) δ₀]
    have h_div : ((factoredEnergy t T Λ Ψ y).toReal - infVal) / (mΨ * α) < K - K₀ :=
      (div_lt_iff₀ (mul_pos hmΨ hα)).mpr h_mul
    have hid : ‖Y‖ + ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) / (mΨ * α) =
        K₀ + ((factoredEnergy t T Λ Ψ y).toReal - infVal) / (mΨ * α) := by
      dsimp [K₀]; ring
    exact hnorm.trans (by linarith)
  have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
    (lintegral_lagrangian_le_div_of_psi_ge hmΨ fun s hs z _ ↦ hPΨ s hs z).trans_lt
      (ENNReal.div_lt_top hFy_lt_top.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw
  have hgap := noLavrentievGapAt_rightEndpointTraj hlt.le hp hBasic hS hStruct hyΓ hΛ_int
    ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
    (fun z hz ↦ hCΨ z (hy_sub hz))
    ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩
  exact sInf_lipschitz_le_of_noLavrentievGapAt (min_le_left _ _) hy_lt hgap

/-- Claim 3 of Corollary 3.6 for the two-endpoint problem `twoEndpointTraj p t T X Y S`:
under `HasLinearGrowthBelow t T Λ α d_g` and `Ψ ≥ mΨ > 0`, it suffices that `(B_Ψ)`, `(C_Ψ)`,
`(B^w_Λ)`, `(B'_Λ)`, and either real-valuedness or `(L_Λ)` hold for a single `K > K₀` and
`lam > lam₀`. -/
theorem noLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth
    {p t T α d_g mΨ K lam : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {X Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlt : t < T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hStruct : HasStructurePropsOn t T Λ)
    (hd : IsDistanceLikeOn t T d)
    (hG : HasLinearGrowthBelow t T Λ α d_g) (hmΨ : 0 < mΨ)
    (hPΨ : ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hinf : sInf (factoredEnergy t T Λ Ψ ''
      {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S}) < ⊤)
    (hK : ‖X‖ + ((sInf (factoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S})).toReal +
        mΨ * d_g * (T - t)) / (mΨ * α) < K)
    (hlam : ((sInf (factoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S})).toReal +
        mΨ * d_g * (T - t)) / (mΨ * α * (T - t)) < lam)
    (hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ z ∈ Metric.closedBall 0 K, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T))
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (hB' : ∀ B, B ⊆ Icc t T ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
      IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M)
    (hDom : (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T Λ d (Icc t T ×ˢ Metric.closedBall 0 K)) :
    NoLavrentievPhenomenon p t T Λ Ψ (twoEndpointTraj p t T X Y S) := by
  rw [noLavrentievPhenomenon_iff]
  refine le_antisymm (sInf_image_memW1p_le_lipschitz hlt.le) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hα : 0 < α := (hasLinearGrowthBelow_iff.mp hG).1
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  let infVal : ℝ := (sInf (factoredEnergy t T Λ Ψ ''
    {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S})).toReal
  let K₀ : ℝ := ‖X‖ + (infVal + mΨ * d_g * (T - t)) / (mΨ * α)
  let lam₀ : ℝ := (infVal + mΨ * d_g * (T - t)) / (mΨ * α * (T - t))
  let δ₀ : ℝ := min ((K - K₀) * (mΨ * α)) ((lam - lam₀) * (mΨ * α * (T - t)))
  have hδ₀_pos : 0 < δ₀ := lt_min (mul_pos (sub_pos.mpr hK) (mul_pos hmΨ hα))
    (mul_pos (sub_pos.mpr hlam) (mul_pos (mul_pos hmΨ hα) hT_pos))
  let δ : ℝ := min (ε : ℝ) δ₀
  have hδ_pos : 0 < δ := lt_min hε hδ₀_pos
  obtain ⟨y, hyW, hyΓ, hFy_lt_top, hy_lt, hy_toReal⟩ := exists_near_min_traj hinf hδ_pos
  have hδ_le : δ ≤ δ₀ := min_le_right _ _
  have hy_sub : y '' Icc t T ⊆ Metric.closedBall 0 K := by
    have hδ₀_K : δ₀ ≤ (K - K₀) * (mΨ * α) := min_le_left _ _
    exact image_subset_closedBall_of_linearGrowth (infVal := infVal) hlt.le hp hBasic hG hmΨ hPΨ
      hyW (mem_twoEndpointTraj_iff.mp hyΓ).2.1 hFy_lt_top (by linarith)
  have hlam_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam := by
    have hint_le := integral_norm_deriv_le_of_hasLinearGrowthBelow hlt.le hp hBasic hyW hFy_lt_top
      hG hmΨ (fun s' hs' z _ ↦ hPΨ s' hs' z)
    have hdiv_le : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) ≤
        ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) / (mΨ * α * (T - t)) := by
      rw [div_le_iff₀ hT_pos]
      calc (∫ s in Icc t T, ‖deriv y s‖)
          ≤ ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) / (mΨ * α) := hint_le
        _ = ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) /
              (mΨ * α * (T - t)) * (T - t) := by
            field_simp [hmΨ.ne', hα.ne', hT_pos.ne']
    have hδ₀_lam : δ₀ ≤ (lam - lam₀) * (mΨ * α * (T - t)) := min_le_right _ _
    have h_mul : (factoredEnergy t T Λ Ψ y).toReal - infVal <
        (lam - lam₀) * (mΨ * α * (T - t)) := by
      linarith
    have h_div : ((factoredEnergy t T Λ Ψ y).toReal - infVal) / (mΨ * α * (T - t)) <
        lam - lam₀ :=
      (div_lt_iff₀ (mul_pos (mul_pos hmΨ hα) hT_pos)).mpr h_mul
    have hid : ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d_g * (T - t)) /
          (mΨ * α * (T - t)) =
        lam₀ + ((factoredEnergy t T Λ Ψ y).toReal - infVal) / (mΨ * α * (T - t)) := by
      dsimp [lam₀]; ring
    linarith
  obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ
  obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw
  have hgap := noLavrentievGapAt_twoEndpointTraj hlt.le hp hBasic hS hStruct hd hyΓ hFy_lt_top
    ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
    (fun z hz ↦ hCΨ z (hy_sub hz))
    ⟨mΨ, hmΨ, fun s hs z _ ↦ hPΨ s hs z⟩
    ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩
    ⟨lam, hlam_gt, fun B hB_sub hB_well ↦
      hB' B (hB_sub.trans (prod_mono Subset.rfl (prod_mono hy_sub Subset.rfl))) hB_well⟩
    (hDom.imp_right fun hL ↦
      tendstoTopAtDomBoundary_mono_set (prod_mono Subset.rfl hy_sub) hL)
  exact sInf_lipschitz_le_of_noLavrentievGapAt (min_le_left _ _) hy_lt hgap

end LinearGrowthCriteria

/-! ### 3. Necessity of Strict Positivity of `Ψ` (Remark 3.7) -/

section RemarkPositivityNecessity

private lemma mul_pow_five_le_pow_six_add (c x : ℝ) :
    6 * c ^ 5 * x ≤ x ^ 6 + 5 * c ^ 6 := by
  have hsq : 0 ≤ (x - c) ^ 2 * ((x ^ 2 + c * x) ^ 2 + 2 * (c * x + c ^ 2) ^ 2 + 3 * c ^ 4) := by
    positivity
  linarith [show x ^ 6 + 5 * c ^ 6 - 6 * c ^ 5 * x =
      (x - c) ^ 2 * ((x ^ 2 + c * x) ^ 2 + 2 * (c * x + c ^ 2) ^ 2 + 3 * c ^ 4) by ring]

/-- Remark 3.7: in Claim 2 of Corollary 3.6, the strict positivity hypothesis `(P_Ψ)` (`Ψ ≥ m_Ψ
> 0`) cannot be relaxed to `Ψ ≥ 0` in general, even when `Λ` is autonomous (so Condition (S)
holds automatically). Manià's velocity/state factorization `(maniaVelLag, maniaStatePsi)` on
`[0, 1]` satisfies `IsFactoredLagrangianOn`, `HasConditionSOn`, `HasStructurePropsOn`,
real-valuedness, `(B_Ψ)`, `(C_Ψ)`, `(B^w_Λ)`, and `(B'_Λ)` for all `K, lam > 0`, yet fails
`(P_Ψ)` and exhibits the Lavrentiev phenomenon on the two-endpoint class. -/
theorem mania_factorization_necessity_of_positivity :
    IsFactoredLagrangianOn 0 1 maniaVelLag maniaStatePsi ∧
    HasConditionSOn 1 0 1 maniaVelLag ∧
    HasStructurePropsOn 0 1 maniaVelLag ∧
    (∀ ω, maniaVelLag ω < ⊤) ∧
    (∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K,
        maniaStatePsi (s, z) ≤ ENNReal.ofReal MΨ) ∧
    (∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K,
      ContinuousOn (fun s ↦ maniaStatePsi (s, z)) (Icc (0 : ℝ) 1)) ∧
    (∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K,
        ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ ν₀ →
          (s, z, v) ∈ effectiveDom 0 1 maniaVelLag → (maniaVelLag (s, z, v)).toReal ≤ M₀) ∧
    (∀ K : ℝ, 0 < K → ∀ lam : ℝ, 0 < lam →
      ∀ B, B ⊆ Icc (0 : ℝ) 1 ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) lam) →
        IsWellInsideDom 0 1 maniaVelLag euclidDistLike B →
        ∃ M : ℝ, ∀ ω ∈ B, (maniaVelLag ω).toReal ≤ M) ∧
    ¬ (∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal mΨ ≤ maniaStatePsi (s, z)) ∧
    ¬ NoLavrentievPhenomenon 1 0 1 maniaVelLag maniaStatePsi
      (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) univ) := by
  have hcoord0 : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ)
  have hBasic : IsFactoredLagrangianOn 0 1 maniaVelLag maniaStatePsi := by
    rw [isFactoredLagrangianOn_iff]
    have hcont_lag : Continuous (fun ω :
        ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ (ω.2.2 0) ^ 6) :=
      (hcoord0.comp (continuous_snd.comp continuous_snd)).pow 6
    have hcont_psi : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ ((p.2 0) ^ 3 - p.1) ^ 2) :=
      (((hcoord0.comp continuous_snd).pow 3).sub continuous_fst).pow 2
    refine ⟨?_, ?_, fun _ _ _ _ _ _ ↦ ?_⟩
    · rw [maniaVelLag_def]
      exact ENNReal.measurable_ofReal.comp hcont_lag.measurable
    · rw [maniaStatePsi_def]
      exact ENNReal.measurable_ofReal.comp hcont_psi.measurable
    · simp [maniaVelLag_apply, ENNReal.ofReal_lt_top]
  have hS : HasConditionSOn 1 0 1 maniaVelLag :=
    hasConditionSOn_of_autonomous (Λ₀ := fun p ↦ ENNReal.ofReal ((p.2 0) ^ 6)) fun s z v ↦
      by rw [maniaVelLag_apply]
  have hStruct : HasStructurePropsOn 0 1 maniaVelLag := by
    rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
    refine ⟨fun _ _ _ _ _ _ _ _ ↦ by simp [maniaVelLag_apply],
      Filter.Eventually.of_forall fun s z v r₁ _ r₂ _ a ha b hb hab ↦ ?_⟩
    set C : ℝ := (v 0) ^ 6
    have hC : 0 ≤ C := by positivity
    set c : ℝ := a * r₁ + b * r₂
    have hc_pow : c ^ 6 ≤ a * r₁ ^ 6 + b * r₂ ^ 6 := by
      have h1 := mul_le_mul_of_nonneg_left (mul_pow_five_le_pow_six_add c r₁) ha
      have h2 := mul_le_mul_of_nonneg_left (mul_pow_five_le_pow_six_add c r₂) hb
      have hsum : 6 * c ^ 5 * (a * r₁ + b * r₂) ≤
          a * r₁ ^ 6 + b * r₂ ^ 6 + 5 * c ^ 6 * (a + b) := by linarith
      rw [show a * r₁ + b * r₂ = c from rfl, hab] at hsum
      linarith
    have hval : ∀ r : ℝ, maniaVelLag (s, z, r • v) = ENNReal.ofReal (C * r ^ 6) := fun r ↦ by
      simp only [maniaVelLag_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1; dsimp [C]; ring
    rw [hval c, hval r₁, hval r₂, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hc_pow hC).trans_eq (by ring))
  refine ⟨hBasic, hS, hStruct, fun _ ↦ by rw [maniaVelLag_apply]; exact ENNReal.ofReal_lt_top,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    refine ⟨(K ^ 3 + 1) ^ 2, by positivity, fun s hs z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz0 : |z 0| ≤ K := by
      have h1 := PiLp.norm_apply_le z 0
      simpa [Real.norm_eq_abs] using h1.trans hz
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have habs : |(z 0) ^ 3 - s| ≤ K ^ 3 + 1 := by
      calc |(z 0) ^ 3 - s| ≤ |(z 0) ^ 3| + |s| := abs_sub _ _
        _ = |z 0| ^ 3 + |s| := by rw [abs_pow]
        _ ≤ K ^ 3 + 1 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hz0 3) hs_abs
    have hsq : |(z 0) ^ 3 - s| ^ 2 ≤ (K ^ 3 + 1) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [maniaStatePsi_apply]
    exact ENNReal.ofReal_le_ofReal (by simpa [sq_abs] using hsq)
  · intro K _ z _
    have hcont : Continuous (fun s : ℝ ↦ ((z 0) ^ 3 - s) ^ 2) :=
      (continuous_const.sub continuous_id).pow 2
    simp_rw [maniaStatePsi_apply]
    exact (ENNReal.continuous_ofReal.comp hcont).continuousOn
  · intro K _
    refine ⟨1, zero_lt_one, 1, zero_le_one, fun s _ z _ v hv _ ↦ ?_⟩
    have hv0 : |v 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 0).trans hv
    have h6 : (v 0) ^ 6 ≤ 1 := by
      have hle : |v 0| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg _) hv0
      rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (v 0) ^ 6)] at hle
    rw [maniaVelLag_apply, ENNReal.toReal_ofReal (by positivity)]
    exact h6
  · intro K _ lam hlam B hB_sub _
    refine ⟨lam ^ 6, fun ω hω ↦ ?_⟩
    have hv_ball := (hB_sub hω).2.2
    rw [Metric.mem_closedBall, dist_zero_right] at hv_ball
    have hv0 : |ω.2.2 0| ≤ lam := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω.2.2 0).trans hv_ball
    have h6 : (ω.2.2 0) ^ 6 ≤ lam ^ 6 := by
      have hle : |ω.2.2 0| ^ 6 ≤ lam ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hv0 6
      rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (ω.2.2 0) ^ 6)] at hle
    rw [maniaVelLag_apply, ENNReal.toReal_ofReal (by positivity)]
    exact h6
  · rintro ⟨mΨ, hmΨ, hge⟩
    have h0 := hge 0 ⟨le_rfl, zero_le_one⟩ 0
    simp only [maniaStatePsi_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, ENNReal.ofReal_zero] at h0
    exact (ENNReal.ofReal_pos.mpr hmΨ).not_ge h0
  · simp only [noLavrentievPhenomenon_iff, factoredEnergy_maniaVelLag_eq]
    rw [← noLavrentievPhenomenon_iff]
    exact not_noLavrentievPhenomenon_mania_twoEndpoint

end RemarkPositivityNecessity

/-! ### 4. Comparison of Boundedness and Boundary Hypotheses (Remark 3.8) -/

section ComparisonHypotheses

/-- Remark 3.8: Hypothesis `(B_Λ)` of [CM5, Corollary 3.6] (boundedness on `I × B_K × B_{ν₀}`)
implies `(B^w_Λ)` (boundedness on `(I × B_K × B_{ν₀}) ∩ Dom(Λ)`). -/
theorem bddOn_smallVel_dom_of_bddOn_smallVel {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hBΛ : ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v ∈ Metric.closedBall 0 ν₀,
        Λ (s, z, v) ≤ ENNReal.ofReal M₀) :
    ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀ := by
  intro K hK
  obtain ⟨ν₀, hν₀, M₀, hM₀, hbdd⟩ := hBΛ K hK
  refine ⟨ν₀, hν₀, M₀, hM₀, fun s hs z hz v hv _ ↦ ?_⟩
  have hle := hbdd s hs z hz v (mem_closedBall_zero_iff.mpr hv)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM₀)

/-- Remark 3.8: Hypothesis `(U_Λ)` (boundedness on `I × B_K × B_r` for all `K, r > 0`) implies
that `Λ` is real-valued on `[t, T] × ℝⁿ × ℝⁿ` and satisfies both `(B^w_Λ)` and `(B'_Λ)`. -/
theorem bddOn_wellInside_of_bddOn_bounded_real {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hUΛ : ∀ K : ℝ, 0 < K → ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v ∈ Metric.closedBall 0 r,
        Λ (s, z, v) ≤ ENNReal.ofReal M) :
    (∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤) ∧
      (∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
        ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v : EuclideanSpace ℝ (Fin n),
          ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) ∧
      (∀ K : ℝ, 0 < K → ∀ lam : ℝ, 0 < lam →
        ∀ B, B ⊆ Icc t T ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
          IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs z v
    obtain ⟨M, _, hM⟩ := hUΛ (max ‖z‖ 1) (zero_lt_one.trans_le (le_max_right _ _))
      (max ‖v‖ 1) (zero_lt_one.trans_le (le_max_right _ _))
    have hz : z ∈ Metric.closedBall 0 (max ‖z‖ 1) := mem_closedBall_zero_iff.mpr (le_max_left _ _)
    have hv : v ∈ Metric.closedBall 0 (max ‖v‖ 1) := mem_closedBall_zero_iff.mpr (le_max_left _ _)
    exact (hM s hs z hz v hv).trans_lt ENNReal.ofReal_lt_top
  · refine bddOn_smallVel_dom_of_bddOn_smallVel fun K hK ↦ ?_
    obtain ⟨M, hM, hbdd⟩ := hUΛ K hK 1 zero_lt_one
    exact ⟨1, zero_lt_one, M, hM, hbdd⟩
  · intro K hK lam hlam B hB_sub _
    obtain ⟨M, hM, hbdd⟩ := hUΛ K hK lam hlam
    refine ⟨M, fun ω hω ↦ ?_⟩
    rcases hB_sub hω with ⟨hs, hz, hv⟩
    have hle := hbdd ω.1 hs ω.2.1 hz ω.2.2 hv
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

private lemma invOneSubNorm_setDistLike_eq {s : ℝ} {z v : EuclideanSpace ℝ (Fin 1)}
    (hs : s ∈ Icc (0 : ℝ) 1) (hv : ‖v‖ < 1) :
    let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
      fun ω ↦ if ‖ω.2.2‖ < 1 then ENNReal.ofReal (1 / (1 - ‖ω.2.2‖)) else ⊤
    setDistLike euclidDistLike (s, z, v) (ambientDomCompl 0 1 Λ) =
      ENNReal.ofReal (1 - ‖v‖) := by
  intro Λ
  have h1v_pos : 0 < 1 - ‖v‖ := sub_pos.mpr hv
  refine le_antisymm ?_ ?_
  · let v' : EuclideanSpace ℝ (Fin 1) :=
      if v = 0 then EuclideanSpace.single 0 1 else (1 / ‖v‖) • v
    have hv'_norm : ‖v'‖ = 1 := by
      by_cases hv0 : v = 0
      · simp [v', hv0]
      · simp [v', hv0, norm_smul]
    have hv'_compl : (s, z, v') ∈ ambientDomCompl 0 1 Λ := by
      rw [mem_ambientDomCompl_iff]
      refine ⟨hs, ite_eq_right_iff.mpr fun h ↦ by linarith⟩
    have hdiff_norm : ‖v' - v‖ = 1 - ‖v‖ := by
      by_cases hv0 : v = 0
      · simp [v', hv0]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hvec : v' - v = (1 / ‖v‖ - 1) • v := by simp [v', hv0, sub_smul]
        rw [hvec, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (one_le_one_div hv_pos hv.le)), sub_mul,
          one_div_mul_cancel hv_pos.ne', one_mul]
    rw [setDistLike_apply]
    refine (sInf_le (mem_image_of_mem (euclidDistLike (s, z, v)) hv'_compl)).trans_eq ?_
    rw [euclidDistLike_apply]
    simp [Real.sqrt_sq h1v_pos.le, hdiff_norm]
  · rw [setDistLike_apply]
    refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨ω', hω', rfl⟩
    have hge1 : 1 ≤ ‖ω'.2.2‖ := by
      by_contra! hlt
      have htop := (mem_ambientDomCompl_iff.mp hω').2
      dsimp [Λ] at htop
      rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at htop
      exact ENNReal.ofReal_ne_top htop
    have hdiff_ge : 1 - ‖v‖ ≤ ‖ω'.2.2 - v‖ := by
      have htri : ‖ω'.2.2‖ ≤ ‖v‖ + ‖ω'.2.2 - v‖ := by
        calc ‖ω'.2.2‖ = ‖v + (ω'.2.2 - v)‖ := by abel_nf
          _ ≤ ‖v‖ + ‖ω'.2.2 - v‖ := norm_add_le _ _
      linarith
    have hsq_le : 1 - ‖v‖ ≤
        Real.sqrt ((ω'.1 - s) ^ 2 + ‖ω'.2.1 - z‖ ^ 2 + ‖ω'.2.2 - v‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by
        have hsq : (1 - ‖v‖) ^ 2 ≤ ‖ω'.2.2 - v‖ ^ 2 :=
          pow_le_pow_left₀ h1v_pos.le hdiff_ge 2
        nlinarith [sq_nonneg (ω'.1 - s), sq_nonneg ‖ω'.2.1 - z‖])
    rw [euclidDistLike_apply]
    exact ENNReal.ofReal_le_ofReal hsq_le

/-- Remark 3.8 (third bullet): unlike `(U_Λ)`, uniform boundary divergence `(L_Λ)` (together with
the Basic, Condition (S), Structure, `(D)`, `(B^w_Λ)`, and `(B'_Λ)` hypotheses) does not force
`Λ` to be real-valued. -/
theorem exists_tendstoTopAtDomBoundary_not_realValued :
    ∃ Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞,
      IsFactoredLagrangianOn 0 1 Λ (fun _ ↦ 1) ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      HasConditionDOn 0 1 Λ euclidDistLike ∧
      TendstoTopAtDomBoundary 0 1 Λ euclidDistLike (Icc 0 1 ×ˢ univ) ∧
      (∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K,
          ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ ν₀ →
            (s, z, v) ∈ effectiveDom 0 1 Λ → (Λ (s, z, v)).toReal ≤ M₀) ∧
      (∀ K : ℝ, 0 < K → ∀ lam : ℝ, 0 < lam →
        ∀ B, B ⊆ Icc (0 : ℝ) 1 ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) lam) →
          IsWellInsideDom 0 1 Λ euclidDistLike B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M) ∧
      ¬ (∀ s ∈ Icc (0 : ℝ) 1, ∀ z v : EuclideanSpace ℝ (Fin 1), Λ (s, z, v) < ⊤) := by
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun ω ↦ if ‖ω.2.2‖ < 1 then ENNReal.ofReal (1 / (1 - ‖ω.2.2‖)) else ⊤
  have hmem_dom_iff : ∀ {s : ℝ} {z v : EuclideanSpace ℝ (Fin 1)},
      (s, z, v) ∈ effectiveDom 0 1 Λ → ‖v‖ < 1 := by
    intro s z v hdom
    by_contra! hge
    have hlt := (mem_effectiveDom_iff.mp hdom).2
    dsimp [Λ] at hlt
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith] at hlt
    exact lt_irrefl ⊤ hlt
  have hBasic : IsFactoredLagrangianOn 0 1 Λ (fun _ ↦ 1) := by
    rw [isFactoredLagrangianOn_iff]
    have hnorm_meas : Measurable (fun ω :
        ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ‖ω.2.2‖) :=
      continuous_norm.measurable.comp (measurable_snd.comp measurable_snd)
    refine ⟨Measurable.ite (measurableSet_lt hnorm_meas measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.sub hnorm_meas)))
      measurable_const, measurable_const, fun _ _ _ _ z v ↦ by simp [Λ]⟩
  have hS : HasConditionSOn 1 0 1 Λ :=
    hasConditionSOn_of_autonomous
      (Λ₀ := fun p ↦ if ‖p.2‖ < 1 then ENNReal.ofReal (1 / (1 - ‖p.2‖)) else ⊤)
      fun _ _ _ ↦ rfl
  have hStruct : HasStructurePropsOn 0 1 Λ := by
    rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
    refine ⟨fun s hs z v r hv hr0 hr1 ↦ ?_,
      Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_⟩
    · have hlt1 := hmem_dom_iff (mem_effectiveDom_iff.mpr ⟨hs, hv⟩)
      have hr_lt1 : ‖r • v‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans_lt hlt1
      dsimp [Λ]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hr_lt1).elim]
      exact ENNReal.ofReal_lt_top
    · rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      by_cases h₁ : ‖r₁ • v‖ < 1
      · by_cases h₂ : ‖r₂ • v‖ < 1
        · have hc_nonneg : 0 ≤ a * r₁ + b * r₂ := by positivity
          have hc_lt1 : ‖(a * r₁ + b * r₂) • v‖ < 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg, add_mul]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁] at h₁
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂] at h₂
            nlinarith
          have hu : 0 < 1 - ‖r₁ • v‖ := sub_pos.mpr h₁
          have hv : 0 < 1 - ‖r₂ • v‖ := sub_pos.mpr h₂
          have hw_eq : 1 - ‖(a * r₁ + b * r₂) • v‖ =
              a * (1 - ‖r₁ • v‖) + b * (1 - ‖r₂ • v‖) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hc_nonneg, abs_of_pos hr₁, abs_of_pos hr₂]
            calc 1 - (a * r₁ + b * r₂) * ‖v‖
                = (a + b) - (a * r₁ + b * r₂) * ‖v‖ := by rw [hab]
              _ = a * (1 - r₁ * ‖v‖) + b * (1 - r₂ * ‖v‖) := by ring
          have hineq : 1 / (1 - ‖(a * r₁ + b * r₂) • v‖) ≤
              a * (1 / (1 - ‖r₁ • v‖)) + b * (1 / (1 - ‖r₂ • v‖)) := by
            rw [hw_eq]
            set u := 1 - ‖r₁ • v‖
            set w := 1 - ‖r₂ • v‖
            have hu_ne : u ≠ 0 := hu.ne'
            have hw_ne : w ≠ 0 := hv.ne'
            rw [div_le_iff₀ (by positivity : 0 < a * u + b * w)]
            have hdiff : (a * (1 / u) + b * (1 / w)) * (a * u + b * w) - 1 =
                a * b * (u - w) ^ 2 / (u * w) := by
              field_simp [hu_ne, hw_ne]
              calc (a * w + u * b) * (a * u + b * w) - u * w
                  = (a + b) ^ 2 * (u * w) - u * w + a * b * (u - w) ^ 2 := by ring
                _ = a * b * (u - w) ^ 2 := by rw [hab]; ring
            have hnn : 0 ≤ a * b * (u - w) ^ 2 / (u * w) := by positivity
            linarith
          dsimp [Λ]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hc_lt1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h₁).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h₂).elim,
            ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal hineq
        · dsimp [Λ]
          rw [ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne']
          simp
      · dsimp [Λ]
        rw [ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']
        simp
  have hlim : TendstoTopAtDomBoundary 0 1 Λ euclidDistLike (Icc 0 1 ×ˢ univ) := by
    rw [tendstoTopAtDomBoundary_iff]
    intro r hr
    refine ⟨1 / r, div_pos one_pos hr, fun s z v hdom hdist _ ↦ ?_⟩
    have hv_lt1 := hmem_dom_iff hdom
    have h1v_pos : 0 < 1 - ‖v‖ := sub_pos.mpr hv_lt1
    have hdist_eq := invOneSubNorm_setDistLike_eq (z := z) (mem_effectiveDom_iff.mp hdom).1 hv_lt1
    rw [hdist_eq] at hdist
    have h1v_le : 1 - ‖v‖ ≤ 1 / r :=
      (ENNReal.ofReal_le_ofReal_iff (div_pos one_pos hr).le).mp hdist
    have hr_le : r ≤ 1 / (1 - ‖v‖) := by
      rw [le_div_iff₀ h1v_pos]
      have h1 := (le_div_iff₀ hr).mp h1v_le
      linarith
    dsimp [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hv_lt1).elim]
    exact ENNReal.ofReal_le_ofReal hr_le
  refine ⟨Λ, hBasic, hS, hStruct, hasConditionDOn_of_tendstoTopAtDomBoundary hlim, hlim,
    ?_, ?_, ?_⟩
  · intro K _
    refine ⟨1 / 2, by norm_num, 2, by norm_num, fun s _ z _ v hv _ ↦ ?_⟩
    have hv1 : ‖v‖ < 1 := by linarith
    dsimp [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hv1).elim, ENNReal.toReal_ofReal (by positivity),
      div_le_iff₀ (by linarith : 0 < 1 - ‖v‖)]
    linarith
  · intro K _ lam _ B _ hB_well
    obtain ⟨hB_dom, ρ, hρ, hB_dist⟩ := isWellInsideDom_iff.mp hB_well
    refine ⟨1 / ρ, fun ω hω ↦ ?_⟩
    obtain ⟨hs, _⟩ := mem_effectiveDom_iff.mp (hB_dom hω)
    have hv_lt1 := hmem_dom_iff (hB_dom hω)
    have h1v_pos : 0 < 1 - ‖ω.2.2‖ := sub_pos.mpr hv_lt1
    have hdist_eq := invOneSubNorm_setDistLike_eq (z := ω.2.1) hs hv_lt1
    have hdist_ω := hB_dist ω hω
    rw [hdist_eq] at hdist_ω
    have hρ_le : ρ ≤ 1 - ‖ω.2.2‖ :=
      (ENNReal.ofReal_le_ofReal_iff h1v_pos.le).mp hdist_ω
    dsimp [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hv_lt1).elim, ENNReal.toReal_ofReal (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one hρ hρ_le
  · intro hreal
    have h0 := hreal 0 ⟨le_rfl, zero_le_one⟩ 0 (EuclideanSpace.single 0 1)
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
    dsimp [Λ] at h0
    rw [hnorm] at h0
    norm_num at h0

end ComparisonHypotheses

/-! ### 5. Real-Valued Continuous-Weight Case (Corollary 3.9) -/

section RealValuedCorollary

private lemma realValued_psi_and_lag_along_curve {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hyW : MemW1pInterval p t T y)
    (hΨ_real : ∀ s ∈ Icc t T, ∀ z, Ψ (s, z) < ⊤)
    (hΨ_cont : ContinuousOn (fun p ↦ (Ψ p).toReal) (Icc t T ×ˢ univ))
    (hΨ_pos : ∀ s ∈ Icc t T, ∀ z, 0 < Ψ (s, z))
    (hΛ_bdd : ∀ K > 0, ∀ r > 0, ∃ M : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v ∈ Metric.closedBall 0 r,
        (Λ (s, z, v)).toReal ≤ M) :
    (∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ) ∧
      (∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T)) ∧
      (∃ mΨ : ℝ, 0 < mΨ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z)) ∧
      (∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
        ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
          ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀) ∧
      (∃ K : ℝ, 0 < K ∧ y '' Icc t T ⊆ Metric.closedBall 0 K) := by
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc htT hyW
  have hy_comp : IsCompact (y '' Icc t T) :=
    isCompact_Icc.image_of_continuousOn (hyW.continuousOn htT)
  have hS_comp : IsCompact (Icc t T ×ˢ (y '' Icc t T)) := isCompact_Icc.prod hy_comp
  have hS_ne : (Icc t T ×ˢ (y '' Icc t T)).Nonempty :=
    (nonempty_Icc.mpr htT).prod ((nonempty_Icc.mpr htT).image y)
  have hS_sub : Icc t T ×ˢ (y '' Icc t T) ⊆ Icc t T ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have hΨ_cont_S : ContinuousOn (fun p ↦ (Ψ p).toReal) (Icc t T ×ˢ (y '' Icc t T)) :=
    hΨ_cont.mono hS_sub
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hS_comp.exists_isMaxOn hS_ne hΨ_cont_S
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hS_comp.exists_isMinOn hS_ne hΨ_cont_S
  have hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ (s, z) ≤ ENNReal.ofReal MΨ := by
    refine ⟨(Ψ p_max).toReal, ENNReal.toReal_nonneg, fun s hs z hz ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hΨ_real s hs z).ne]
    exact ENNReal.ofReal_le_ofReal (hp_max ⟨hs, hz⟩)
  have hCΨ : ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc t T) := by
    intro z _
    have hcomp : ContinuousOn (fun s ↦ ENNReal.ofReal ((Ψ (s, z)).toReal)) (Icc t T) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (hΨ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ z⟩)
    exact hcomp.congr fun s hs ↦ (ENNReal.ofReal_toReal (hΨ_real s hs z).ne).symm
  have hmΨ_pos : 0 < (Ψ p_min).toReal :=
    ENNReal.toReal_pos (hΨ_pos p_min.1 hp_min_mem.1 p_min.2).ne'
      (hΨ_real p_min.1 hp_min_mem.1 p_min.2).ne
  have hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z) := by
    refine ⟨(Ψ p_min).toReal, hmΨ_pos, fun s hs z hz ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hΨ_real s hs z).ne]
    exact ENNReal.ofReal_le_ofReal (hp_min ⟨hs, hz⟩)
  obtain ⟨M₀, hM₀⟩ := hΛ_bdd K hK_pos 1 zero_lt_one
  have hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀' : ℝ, 0 ≤ M₀' ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀' :=
    ⟨1, zero_lt_one, max M₀ 0, le_max_right _ _, fun s hs z hz v hv _ ↦
      (hM₀ s hs z (hy_sub hz) v (mem_closedBall_zero_iff.mpr hv)).trans (le_max_left _ _)⟩
  exact ⟨hBΨ, hCΨ, hPΨ, hBw, K, hK_pos, hy_sub⟩

/-- Corollary 3.9 (with repaired local time-Lipschitz Condition (S)): non-occurrence of the
Lavrentiev phenomenon for the two-endpoint state-constrained problem `twoEndpointTraj p t T X Y S`
when `Λ` and `Ψ` are real-valued, `Λ` is radially convex in velocity and bounded on bounded sets,
and `Ψ` is continuous and strictly positive. -/
theorem noLavrentievPhenomenon_twoEndpointTraj_realValued {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {X Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hrad : IsRadiallyConvexVelOn t T Λ)
    (hΛ_real : ∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤)
    (hΨ_real : ∀ s ∈ Icc t T, ∀ z, Ψ (s, z) < ⊤)
    (hΨ_cont : ContinuousOn (fun p ↦ (Ψ p).toReal) (Icc t T ×ˢ univ))
    (hΨ_pos : ∀ s ∈ Icc t T, ∀ z, 0 < Ψ (s, z))
    (hΛ_bdd : ∀ K > 0, ∀ r > 0, ∃ M : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v ∈ Metric.closedBall 0 r,
        (Λ (s, z, v)).toReal ≤ M) :
    NoLavrentievPhenomenon p t T Λ Ψ (twoEndpointTraj p t T X Y S) := by
  have hStruct : HasStructurePropsOn t T Λ :=
    hasStructurePropsOn_iff.mpr ⟨hasStarShapedVelDom_iff.mpr fun s hs z v r _ _ _ ↦
      hΛ_real s hs z (r • v), hrad⟩
  refine noLavrentievPhenomenon_of_forall_noLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨hBΨ, hCΨ, hPΨ, hBw, K, hK_pos, hy_sub⟩ :=
    realValued_psi_and_lag_along_curve htT hyW hΨ_real hΨ_cont hΨ_pos hΛ_bdd
  let avg : ℝ := (∫ s in Icc t T, ‖deriv y s‖) / (T - t)
  let lam : ℝ := max avg 0 + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith [le_max_right avg 0]
  have hlam_gt : avg < lam := by dsimp [lam]; linarith [le_max_left avg 0]
  obtain ⟨M, hM⟩ := hΛ_bdd K hK_pos lam hlam_pos
  exact noLavrentievGapAt_twoEndpointTraj htT hp hBasic hS hStruct isDistanceLikeOn_euclidDistLike
    hy hFy hBΨ hCΨ hPΨ hBw
    ⟨lam, hlam_gt, fun B hB_sub _ ↦ ⟨M, fun ω hω ↦ by
      rcases hB_sub hω with ⟨hs, hz, hv⟩
      exact hM ω.1 hs ω.2.1 (hy_sub hz) ω.2.2 hv⟩⟩
    (Or.inl hΛ_real)

/-- One-endpoint counterpart to Corollary 3.9 (with repaired local time-Lipschitz Condition (S)):
non-occurrence of the Lavrentiev phenomenon for `oneEndpointTraj p t T X S` in the real-valued
continuous-weight case. -/
theorem noLavrentievPhenomenon_oneEndpointTraj_realValued {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {X : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hrad : IsRadiallyConvexVelOn t T Λ)
    (hΛ_real : ∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤)
    (hΨ_real : ∀ s ∈ Icc t T, ∀ z, Ψ (s, z) < ⊤)
    (hΨ_cont : ContinuousOn (fun p ↦ (Ψ p).toReal) (Icc t T ×ˢ univ))
    (hΨ_pos : ∀ s ∈ Icc t T, ∀ z, 0 < Ψ (s, z))
    (hΛ_bdd : ∀ K > 0, ∀ r > 0, ∃ M : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v ∈ Metric.closedBall 0 r,
        (Λ (s, z, v)).toReal ≤ M) :
    NoLavrentievPhenomenon p t T Λ Ψ (oneEndpointTraj p t T X S) := by
  have hStruct : HasStructurePropsOn t T Λ :=
    hasStructurePropsOn_iff.mpr ⟨hasStarShapedVelDom_iff.mpr fun s hs z v r _ _ _ ↦
      hΛ_real s hs z (r • v), hrad⟩
  refine noLavrentievPhenomenon_of_forall_noLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨hBΨ, hCΨ, ⟨mΨ, hmΨ, hPΨ'⟩, hBw, -⟩ :=
    realValued_psi_and_lag_along_curve htT hyW hΨ_real hΨ_cont hΨ_pos hΛ_bdd
  have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
    (lintegral_lagrangian_le_div_of_psi_ge hmΨ hPΨ').trans_lt
      (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  exact noLavrentievGapAt_oneEndpointTraj htT hp hBasic hS hStruct hy hΛ_int hBΨ hCΨ hBw

/-- Terminal-endpoint counterpart to Corollary 3.9 (with repaired local time-Lipschitz Condition
(S)): non-occurrence of the Lavrentiev phenomenon for `rightEndpointTraj p t T Y S` in the
real-valued continuous-weight case. -/
theorem noLavrentievPhenomenon_rightEndpointTraj_realValued {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hS : HasConditionSOn p t T Λ) (hrad : IsRadiallyConvexVelOn t T Λ)
    (hΛ_real : ∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤)
    (hΨ_real : ∀ s ∈ Icc t T, ∀ z, Ψ (s, z) < ⊤)
    (hΨ_cont : ContinuousOn (fun p ↦ (Ψ p).toReal) (Icc t T ×ˢ univ))
    (hΨ_pos : ∀ s ∈ Icc t T, ∀ z, 0 < Ψ (s, z))
    (hΛ_bdd : ∀ K > 0, ∀ r > 0, ∃ M : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v ∈ Metric.closedBall 0 r,
        (Λ (s, z, v)).toReal ≤ M) :
    NoLavrentievPhenomenon p t T Λ Ψ (rightEndpointTraj p t T Y S) := by
  have hStruct : HasStructurePropsOn t T Λ :=
    hasStructurePropsOn_iff.mpr ⟨hasStarShapedVelDom_iff.mpr fun s hs z v r _ _ _ ↦
      hΛ_real s hs z (r • v), hrad⟩
  refine noLavrentievPhenomenon_of_forall_noLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨hBΨ, hCΨ, ⟨mΨ, hmΨ, hPΨ'⟩, hBw, -⟩ :=
    realValued_psi_and_lag_along_curve htT hyW hΨ_real hΨ_cont hΨ_pos hΛ_bdd
  have hΛ_int : (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) < ⊤ :=
    (lintegral_lagrangian_le_div_of_psi_ge hmΨ hPΨ').trans_lt
      (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  exact noLavrentievGapAt_rightEndpointTraj htT hp hBasic hS hStruct hy hΛ_int hBΨ hCΨ hBw

end RealValuedCorollary

end Papers.arxiv_2201_07222
