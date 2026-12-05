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

public import Papers.arxiv_2201_07222.FiniteSumTwoEndpoint

/-!
# Finite-Sum Factored Functionals: Lavrentiev Phenomenon Avoidance (Section 6, Remark 6.1(3))

This module formalizes the finite-sum extensions of Corollary 3.6 (Claims 1–3, including both
initial- and terminal-endpoint counterparts) from Section 6, Remark 6.1(3)
(`Lavrentiev_1DIM_CONVEX2.tex:1588`) of Carlo Mariconda, *Avoidance of the Lavrentiev gap for
one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_oneEndpointTraj`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_rightEndpointTraj`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_twoEndpointTraj`:
  finite-sum extensions of Corollary 3.6 Claims 1 and 2 (initial-, terminal-, and two-endpoint
  problems).
* `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_oneEndpointTraj_of_linearGrowth`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_rightEndpointTraj_of_linearGrowth`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth`:
  finite-sum extensions of Corollary 3.6 Claim 3 under linear growth from below for `0 < M`
  (initial-, terminal-, and two-endpoint problems).

## Source correspondence

* Section 6 (Remark 6.1(3), `Lavrentiev_1DIM_CONVEX2.tex:1588`):
  finite-sum extensions of Corollary 3.6 (Claims 1–3) for `∑_{i=1}^M Λ_i(s, z, v) Ψ_i(s, z)`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Finite-Sum Extensions of Corollary 3.6 (Section 6, Remark 6.1(3)) -/

section MultiCorollary36

private lemma exists_pos_bound_image_Icc_multi {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (htT : t ≤ T) (hy : MemW1pInterval p t T y) :
    ∃ K : ℝ, 0 < K ∧ y '' Icc t T ⊆ Metric.closedBall 0 K := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.continuousOn htT)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hC s hs).trans (le_max_left _ _)

private lemma tendstoTopAtDomBoundary_mono_set_multi {t T : ℝ} {n : ℕ}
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

/-- Finite-sum extension of Corollary 3.6 Claim 1 (`oneEndpointTraj`). -/
theorem multiNoLavrentievPhenomenon_oneEndpointTraj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {X : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hPΨ : ∀ i : Fin M, ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ i (s, z))
    (hBΨ : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ (oneEndpointTraj p t T X S) := by
  refine multiNoLavrentievPhenomenon_of_forall_multiNoLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc_multi htT hyW
  have hΛ_int := lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top htT hp hBasic hyW hFy
    fun i ↦ let ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ i; ⟨mΨ, hmΨ, fun s hs z _ ↦ hPΨ' s hs z⟩
  refine multiNoLavrentievGapAt_oneEndpointTraj htT hp hBasic hS hStruct hy hΛ_int
    (fun i ↦ ?_) (fun i z hz ↦ hCΨ i K hK_pos z (hy_sub hz)) (fun i ↦ ?_)
  · obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ i K hK_pos
    exact ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
  · obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw i K hK_pos
    exact ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩

/-- Finite-sum terminal-endpoint counterpart to Corollary 3.6 Claim 1 (`rightEndpointTraj`). -/
theorem multiNoLavrentievPhenomenon_rightEndpointTraj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hPΨ : ∀ i : Fin M, ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ i (s, z))
    (hBΨ : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ (rightEndpointTraj p t T Y S) := by
  refine multiNoLavrentievPhenomenon_of_forall_multiNoLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc_multi htT hyW
  have hΛ_int := lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top htT hp hBasic hyW hFy
    fun i ↦ let ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ i; ⟨mΨ, hmΨ, fun s hs z _ ↦ hPΨ' s hs z⟩
  refine multiNoLavrentievGapAt_rightEndpointTraj htT hp hBasic hS hStruct hy hΛ_int
    (fun i ↦ ?_) (fun i z hz ↦ hCΨ i K hK_pos z (hy_sub hz)) (fun i ↦ ?_)
  · obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ i K hK_pos
    exact ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
  · obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw i K hK_pos
    exact ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩

/-- Finite-sum extension of Corollary 3.6 Claim 2 (`twoEndpointTraj`). -/
theorem multiNoLavrentievPhenomenon_twoEndpointTraj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : Fin M → (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {X Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hd : ∀ i : Fin M, IsDistanceLikeOn t T (d i))
    (hPΨ : ∀ i : Fin M, ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal mΨ ≤ Ψ i (s, z))
    (hBΨ : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∀ z ∈ Metric.closedBall 0 K,
      ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀)
    (hB' : ∀ i : Fin M, ∀ K : ℝ, 0 < K → ∀ lam : ℝ, 0 < lam →
      ∀ B, B ⊆ Icc t T ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T (Λ i) (d i) B → ∃ M_b : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M_b)
    (hDom : ∀ i : Fin M, (∀ s ∈ Icc t T, ∀ z v, Λ i (s, z, v) < ⊤) ∨
      ∀ K : ℝ, 0 < K → TendstoTopAtDomBoundary t T (Λ i) (d i) (Icc t T ×ˢ Metric.closedBall 0 K)) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ (twoEndpointTraj p t T X Y S) := by
  refine multiNoLavrentievPhenomenon_of_forall_multiNoLavrentievGapAt htT fun y hy hyW hFy ↦ ?_
  obtain ⟨K, hK_pos, hy_sub⟩ := exists_pos_bound_image_Icc_multi htT hyW
  let avg : ℝ := (∫ s in Icc t T, ‖deriv y s‖) / (T - t)
  let lam : ℝ := max avg 0 + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith [le_max_right avg 0]
  have hlam_gt : avg < lam := by dsimp [lam]; linarith [le_max_left avg 0]
  refine multiNoLavrentievGapAt_twoEndpointTraj htT hp hBasic hS hStruct hd hy hFy
    (fun i ↦ ?_) (fun i z hz ↦ hCΨ i K hK_pos z (hy_sub hz)) (fun i ↦ ?_)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ i K hK_pos
    exact ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩
  · obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ i
    exact ⟨mΨ, hmΨ, fun s hs z _ ↦ hPΨ' s hs z⟩
  · obtain ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw i K hK_pos
    exact ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩
  · exact ⟨lam, hlam_gt, fun B hB_sub hB_well ↦
      hB' i K hK_pos lam hlam_pos B
        (hB_sub.trans (prod_mono Subset.rfl (prod_mono hy_sub Subset.rfl))) hB_well⟩
  · exact (hDom i).imp_right fun hL ↦
      tendstoTopAtDomBoundary_mono_set_multi (prod_mono Subset.rfl hy_sub) (hL K hK_pos)

private lemma multi_sInf_image_memW1p_le_lipschitz {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (htT : t ≤ T) :
    sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) ≤
      sInf (multiFactoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ}) :=
  sInf_le_sInf (image_mono fun _ hy ↦ ⟨hy.1.memW1pInterval htT, hy.2⟩)

private lemma exists_near_min_multi_traj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (hinf : sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, MemW1pInterval p t T y ∧ y ∈ Γ ∧ multiFactoredEnergy t T Λ Ψ y < ⊤ ∧
      multiFactoredEnergy t T Λ Ψ y <
        sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) +
          ENNReal.ofReal δ ∧
      (multiFactoredEnergy t T Λ Ψ y).toReal <
        (sInf (multiFactoredEnergy t T Λ Ψ ''
          {y | MemW1pInterval p t T y ∧ y ∈ Γ})).toReal + δ := by
  let infW : ℝ≥0∞ := sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ})
  have hlt_add : infW < infW + ENNReal.ofReal δ :=
    ENNReal.lt_add_right hinf.ne (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨_, ⟨y, ⟨hyW, hyΓ⟩, rfl⟩, hy_lt⟩ := sInf_lt_iff.mp hlt_add
  have hadd_lt_top : infW + ENNReal.ofReal δ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hinf, ENNReal.ofReal_lt_top⟩
  have hFy_lt_top : multiFactoredEnergy t T Λ Ψ y < ⊤ := hy_lt.trans hadd_lt_top
  have hy_toReal : (multiFactoredEnergy t T Λ Ψ y).toReal < infW.toReal + δ := by
    have h1 := (ENNReal.toReal_lt_toReal hFy_lt_top.ne hadd_lt_top.ne).mpr hy_lt
    rwa [ENNReal.toReal_add hinf.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h1
  exact ⟨y, hyW, hyΓ, hFy_lt_top, hy_lt, hy_toReal⟩

private lemma multi_linearGrowth_sum_pos {t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {α d_g mΨ : Fin M → ℝ} (hM : 0 < M)
    (hG : ∀ i : Fin M, HasLinearGrowthBelow t T (Λ i) (α i) (d_g i))
    (hmΨ : ∀ i : Fin M, 0 < mΨ i) :
    0 < ∑ i : Fin M, mΨ i * α i := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hmΨ i) (hasLinearGrowthBelow_iff.mp (hG i)).1) hne

private lemma multi_linearGrowth_deriv_and_norm_le {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {α d_g mΨ : Fin M → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hM : 0 < M)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hG : ∀ i : Fin M, HasLinearGrowthBelow t T (Λ i) (α i) (d_g i))
    (hmΨ : ∀ i : Fin M, 0 < mΨ i)
    (hPΨ : ∀ i : Fin M, ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z))
    (hyW : MemW1pInterval p t T y) (hFy : multiFactoredEnergy t T Λ Ψ y < ⊤) :
    let A : ℝ := ∑ i : Fin M, mΨ i * α i
    let D : ℝ := ∑ i : Fin M, mΨ i * d_g i
    0 < A ∧ 0 ≤ D ∧
      (∫ s in Icc t T, ‖deriv y s‖) ≤ ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A ∧
      (∀ s ∈ Icc t T,
        ‖y s‖ ≤ ‖y t‖ + ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A) ∧
      ∀ s ∈ Icc t T,
        ‖y s‖ ≤ ‖y T‖ + ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A := by
  have hsum_eq := multiFactoredEnergy_eq_sum_factoredEnergy htT hp hBasic hyW
  have hFy_i : ∀ i : Fin M, factoredEnergy t T (Λ i) (Ψ i) y < ⊤ := fun i ↦ by
    rw [hsum_eq] at hFy
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt hFy
  have hA_pos : 0 < ∑ i : Fin M, mΨ i * α i := multi_linearGrowth_sum_pos hM hG hmΨ
  have hD_nn : 0 ≤ ∑ i : Fin M, mΨ i * d_g i :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hmΨ i).le (hasLinearGrowthBelow_iff.mp (hG i)).2.1
  have hterm_le : ∀ i : Fin M,
      mΨ i * α i * (∫ s in Icc t T, ‖deriv y s‖) ≤
        (factoredEnergy t T (Λ i) (Ψ i) y).toReal + mΨ i * d_g i * (T - t) := by
    intro i
    have hα_i : 0 < α i := (hasLinearGrowthBelow_iff.mp (hG i)).1
    have hint_i := integral_norm_deriv_le_of_hasLinearGrowthBelow htT hp (hBasic i) hyW (hFy_i i)
      (hG i) (hmΨ i) (fun s hs z _ ↦ hPΨ i s hs z)
    have hmul := (le_div_iff₀' (mul_pos (hmΨ i) hα_i)).mp hint_i
    simpa [mul_assoc] using hmul
  have hsum_real : (multiFactoredEnergy t T Λ Ψ y).toReal =
      ∑ i : Fin M, (factoredEnergy t T (Λ i) (Ψ i) y).toReal := by
    rw [hsum_eq, ENNReal.toReal_sum fun i _ ↦ (hFy_i i).ne]
  have hsum_le : (∑ i : Fin M, mΨ i * α i) * (∫ s in Icc t T, ‖deriv y s‖) ≤
      (multiFactoredEnergy t T Λ Ψ y).toReal + (∑ i : Fin M, mΨ i * d_g i) * (T - t) := by
    rw [Finset.sum_mul, hsum_real, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [mul_assoc] using hterm_le i
  have hderiv_le : (∫ s in Icc t T, ‖deriv y s‖) ≤
      ((multiFactoredEnergy t T Λ Ψ y).toReal + (∑ i : Fin M, mΨ i * d_g i) * (T - t)) /
        (∑ i : Fin M, mΨ i * α i) :=
    (le_div_iff₀' hA_pos).mpr hsum_le
  refine ⟨hA_pos, hD_nn, hderiv_le, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hsub_uIcc : uIcc t s ⊆ uIcc t T := by
      rw [uIcc_of_le hs.1, uIcc_of_le htT]
      exact Icc_subset_Icc le_rfl hs.2
    have hftc : y s - y t = ∫ u in t..s, deriv y u := by
      have hac := (memW1pInterval_iff.mp hyW).1.mono hsub_uIcc
      exact hac.integral_deriv_eq_sub_of_finiteDimensional.symm
    have hle_t : ‖y s - y t‖ ≤ ∫ u in Icc t T, ‖deriv y u‖ := by
      rw [hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      rw [intervalIntegral.integral_of_le hs.1]
      exact setIntegral_mono_set (hyW.integrableOn_deriv hp htT).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun u hu ↦ ⟨hu.1.le, hu.2.trans hs.2⟩)
    have htri : ‖y s‖ ≤ ‖y t‖ + ‖y s - y t‖ := by
      calc ‖y s‖ = ‖y t + (y s - y t)‖ := by abel_nf
        _ ≤ ‖y t‖ + ‖y s - y t‖ := norm_add_le _ _
    linarith
  · have hsub_uIcc : uIcc s T ⊆ uIcc t T := by
      rw [uIcc_of_le hs.2, uIcc_of_le htT]
      exact Icc_subset_Icc hs.1 le_rfl
    have hftc : y T - y s = ∫ u in s..T, deriv y u := by
      have hac := (memW1pInterval_iff.mp hyW).1.mono hsub_uIcc
      exact hac.integral_deriv_eq_sub_of_finiteDimensional.symm
    have hle_T : ‖y T - y s‖ ≤ ∫ u in Icc t T, ‖deriv y u‖ := by
      rw [hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.2).trans ?_
      rw [intervalIntegral.integral_of_le hs.2]
      exact setIntegral_mono_set (hyW.integrableOn_deriv hp htT).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun u hu ↦ ⟨hs.1.trans hu.1.le, hu.2⟩)
    have htri : ‖y s‖ ≤ ‖y T‖ + ‖y T - y s‖ := by
      calc ‖y s‖ = ‖y T - (y T - y s)‖ := by abel_nf
        _ ≤ ‖y T‖ + ‖y T - y s‖ := norm_sub_le _ _
    linarith

private lemma multi_linearGrowth_image_subset_closedBall {n : ℕ} {t T A D E infVal K δ : ℝ}
    {Z : EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hA_pos : 0 < A) (hδ : δ ≤ (K - (‖Z‖ + (infVal + D * (T - t)) / A)) * A)
    (hE : E < infVal + δ)
    (hy_norm : ∀ s ∈ Icc t T, ‖y s‖ ≤ ‖Z‖ + (E + D * (T - t)) / A) :
    y '' Icc t T ⊆ Metric.closedBall 0 K := by
  rintro _ ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : (E - infVal) / A < K - (‖Z‖ + (infVal + D * (T - t)) / A) :=
    (div_lt_iff₀ hA_pos).mpr (by linarith)
  have h2 : ‖Z‖ + (E + D * (T - t)) / A =
      (‖Z‖ + (infVal + D * (T - t)) / A) + (E - infVal) / A := by
    ring
  exact (hy_norm s hs).trans (by linarith)

private lemma multiNoLavrentievPhenomenon_of_linearGrowth_gap {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {α d_g mΨ : Fin M → ℝ} {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p) (hM : 0 < M)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hG : ∀ i : Fin M, HasLinearGrowthBelow t T (Λ i) (α i) (d_g i))
    (hmΨ : ∀ i : Fin M, 0 < mΨ i)
    (hPΨ : ∀ i : Fin M, ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z))
    (hinf : sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) < ⊤)
    (hδ₀ : ∀ (A D infVal : ℝ),
      A = ∑ i : Fin M, mΨ i * α i → D = ∑ i : Fin M, mΨ i * d_g i →
      infVal = (sInf (multiFactoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ Γ})).toReal →
      0 < A →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ y, MemW1pInterval p t T y → y ∈ Γ →
        multiFactoredEnergy t T Λ Ψ y < ⊤ →
        (multiFactoredEnergy t T Λ Ψ y).toReal < infVal + δ₀ →
        (∫ s in Icc t T, ‖deriv y s‖) ≤
          ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A →
        (∀ s ∈ Icc t T,
          ‖y s‖ ≤ ‖y t‖ + ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A) →
        (∀ s ∈ Icc t T,
          ‖y s‖ ≤ ‖y T‖ + ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A) →
        MultiNoLavrentievGapAt p t T Λ Ψ Γ y) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ Γ := by
  rw [multiNoLavrentievPhenomenon_iff]
  refine le_antisymm (multi_sInf_image_memW1p_le_lipschitz htT) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let A : ℝ := ∑ i : Fin M, mΨ i * α i
  let D : ℝ := ∑ i : Fin M, mΨ i * d_g i
  let infVal : ℝ := (sInf (multiFactoredEnergy t T Λ Ψ ''
    {y | MemW1pInterval p t T y ∧ y ∈ Γ})).toReal
  have hA_pos : 0 < A := multi_linearGrowth_sum_pos hM hG hmΨ
  obtain ⟨δ₀, hδ₀_pos, hgap_of⟩ := hδ₀ A D infVal rfl rfl rfl hA_pos
  let δ : ℝ := min (ε : ℝ) δ₀
  have hδ_pos : 0 < δ := lt_min hε hδ₀_pos
  obtain ⟨y, hyW, hyΓ, hFy_lt_top, hy_lt, hy_toReal⟩ := exists_near_min_multi_traj hinf hδ_pos
  obtain ⟨-, -, hint_le, hy_norm_t, hy_norm_T⟩ :=
    multi_linearGrowth_deriv_and_norm_le htT hp hM hBasic hG hmΨ hPΨ hyW hFy_lt_top
  have hgap := hgap_of y hyW hyΓ hFy_lt_top
    (hy_toReal.trans_le (add_le_add le_rfl (min_le_right _ _))) hint_le hy_norm_t hy_norm_T
  obtain ⟨ySeq, hseq, hlimsup, -⟩ := multiNoLavrentievGapAt_iff.mp hgap
  have hε_le : ENNReal.ofReal δ ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hlt_add : Filter.limsup (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) atTop <
      sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) + ε :=
    hlimsup.trans_lt (hy_lt.trans_le (add_le_add le_rfl hε_le))
  obtain ⟨h, hh⟩ := (Filter.eventually_lt_of_limsup_lt hlt_add).exists
  exact (sInf_le (mem_image_of_mem _ (hseq h))).trans hh.le

/-- Finite-sum extension of Corollary 3.6 Claim 3 (`oneEndpointTraj`) for `0 < M`. -/
theorem multiNoLavrentievPhenomenon_oneEndpointTraj_of_linearGrowth
    {p t T K : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {α d_g mΨ : Fin M → ℝ}
    {X : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlt : t < T) (hp : 1 ≤ p) (hM : 0 < M)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hG : ∀ i : Fin M, HasLinearGrowthBelow t T (Λ i) (α i) (d_g i))
    (hmΨ : ∀ i : Fin M, 0 < mΨ i)
    (hPΨ : ∀ i : Fin M, ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z))
    (hinf : sInf (multiFactoredEnergy t T Λ Ψ ''
      {y | MemW1pInterval p t T y ∧ y ∈ oneEndpointTraj p t T X S}) < ⊤)
    (hK : ‖X‖ + ((sInf (multiFactoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ oneEndpointTraj p t T X S})).toReal +
        (∑ i : Fin M, mΨ i * d_g i) * (T - t)) / (∑ i : Fin M, mΨ i * α i) < K)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ Metric.closedBall 0 K, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ (oneEndpointTraj p t T X S) := by
  refine multiNoLavrentievPhenomenon_of_linearGrowth_gap hlt.le hp hM hBasic hG hmΨ hPΨ hinf
    fun A D infVal hA_eq hD_eq hinf_eq hA_pos ↦ ?_
  refine ⟨(K - (‖X‖ + (infVal + D * (T - t)) / A)) * A,
    mul_pos (sub_pos.mpr (by simpa [hA_eq, hD_eq, hinf_eq] using hK)) hA_pos,
    fun y hyW hyΓ hFy hy_lt _ hy_norm _ ↦ ?_⟩
  have hy_sub : y '' Icc t T ⊆ Metric.closedBall 0 K :=
    multi_linearGrowth_image_subset_closedBall hA_pos le_rfl hy_lt
      fun s hs ↦ by simpa [(mem_oneEndpointTraj_iff.mp hyΓ).2.1] using hy_norm s hs
  have hΛ_int := lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top hlt.le hp hBasic hyW hFy
    fun i ↦ ⟨mΨ i, hmΨ i, fun s hs z _ ↦ hPΨ i s hs z⟩
  exact multiNoLavrentievGapAt_oneEndpointTraj hlt.le hp hBasic hS hStruct hyΓ hΛ_int
    (fun i ↦ let ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ i
      ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩)
    (fun i z hz ↦ hCΨ i z (hy_sub hz))
    (fun i ↦ let ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw i
      ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩)

/-- Finite-sum terminal-endpoint counterpart to Corollary 3.6 Claim 3 (`rightEndpointTraj`)
for `0 < M`. -/
theorem multiNoLavrentievPhenomenon_rightEndpointTraj_of_linearGrowth
    {p t T K : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {α d_g mΨ : Fin M → ℝ}
    {Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlt : t < T) (hp : 1 ≤ p) (hM : 0 < M)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hG : ∀ i : Fin M, HasLinearGrowthBelow t T (Λ i) (α i) (d_g i))
    (hmΨ : ∀ i : Fin M, 0 < mΨ i)
    (hPΨ : ∀ i : Fin M, ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z))
    (hinf : sInf (multiFactoredEnergy t T Λ Ψ ''
      {y | MemW1pInterval p t T y ∧ y ∈ rightEndpointTraj p t T Y S}) < ⊤)
    (hK : ‖Y‖ + ((sInf (multiFactoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ rightEndpointTraj p t T Y S})).toReal +
        (∑ i : Fin M, mΨ i * d_g i) * (T - t)) / (∑ i : Fin M, mΨ i * α i) < K)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ Metric.closedBall 0 K, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ (rightEndpointTraj p t T Y S) := by
  refine multiNoLavrentievPhenomenon_of_linearGrowth_gap hlt.le hp hM hBasic hG hmΨ hPΨ hinf
    fun A D infVal hA_eq hD_eq hinf_eq hA_pos ↦ ?_
  refine ⟨(K - (‖Y‖ + (infVal + D * (T - t)) / A)) * A,
    mul_pos (sub_pos.mpr (by simpa [hA_eq, hD_eq, hinf_eq] using hK)) hA_pos,
    fun y hyW hyΓ hFy hy_lt _ _ hy_norm ↦ ?_⟩
  have hy_sub : y '' Icc t T ⊆ Metric.closedBall 0 K :=
    multi_linearGrowth_image_subset_closedBall hA_pos le_rfl hy_lt
      fun s hs ↦ by simpa [(mem_rightEndpointTraj_iff.mp hyΓ).2.1] using hy_norm s hs
  have hΛ_int := lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top hlt.le hp hBasic hyW hFy
    fun i ↦ ⟨mΨ i, hmΨ i, fun s hs z _ ↦ hPΨ i s hs z⟩
  exact multiNoLavrentievGapAt_rightEndpointTraj hlt.le hp hBasic hS hStruct hyΓ hΛ_int
    (fun i ↦ let ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ i
      ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩)
    (fun i z hz ↦ hCΨ i z (hy_sub hz))
    (fun i ↦ let ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw i
      ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩)

/-- Finite-sum extension of Corollary 3.6 Claim 3 (`twoEndpointTraj`) for `0 < M`. -/
theorem multiNoLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth
    {p t T K lam : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : Fin M → (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {α d_g mΨ : Fin M → ℝ}
    {X Y : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hlt : t < T) (hp : 1 ≤ p) (hM : 0 < M)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hd : ∀ i : Fin M, IsDistanceLikeOn t T (d i))
    (hG : ∀ i : Fin M, HasLinearGrowthBelow t T (Λ i) (α i) (d_g i))
    (hmΨ : ∀ i : Fin M, 0 < mΨ i)
    (hPΨ : ∀ i : Fin M, ∀ s ∈ Icc t T, ∀ z, ENNReal.ofReal (mΨ i) ≤ Ψ i (s, z))
    (hinf : sInf (multiFactoredEnergy t T Λ Ψ ''
      {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S}) < ⊤)
    (hK : ‖X‖ + ((sInf (multiFactoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S})).toReal +
        (∑ i : Fin M, mΨ i * d_g i) * (T - t)) / (∑ i : Fin M, mΨ i * α i) < K)
    (hlam : ((sInf (multiFactoredEnergy t T Λ Ψ ''
        {y | MemW1pInterval p t T y ∧ y ∈ twoEndpointTraj p t T X Y S})).toReal +
        (∑ i : Fin M, mΨ i * d_g i) * (T - t)) / ((∑ i : Fin M, mΨ i * α i) * (T - t)) < lam)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ Metric.closedBall 0 K, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ Metric.closedBall 0 K, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀)
    (hB' : ∀ i : Fin M, ∀ B,
      B ⊆ Icc t T ×ˢ (Metric.closedBall 0 K ×ˢ Metric.closedBall 0 lam) →
      IsWellInsideDom t T (Λ i) (d i) B → ∃ M_b : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M_b)
    (hDom : ∀ i : Fin M, (∀ s ∈ Icc t T, ∀ z v, Λ i (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T (Λ i) (d i) (Icc t T ×ˢ Metric.closedBall 0 K)) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ (twoEndpointTraj p t T X Y S) := by
  refine multiNoLavrentievPhenomenon_of_linearGrowth_gap hlt.le hp hM hBasic hG hmΨ hPΨ hinf
    fun A D infVal hA_eq hD_eq hinf_eq hA_pos ↦ ?_
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  let K₀ : ℝ := ‖X‖ + (infVal + D * (T - t)) / A
  let lam₀ : ℝ := (infVal + D * (T - t)) / (A * (T - t))
  have hK' : K₀ < K := by simpa [K₀, hA_eq, hD_eq, hinf_eq] using hK
  have hlam' : lam₀ < lam := by simpa [lam₀, hA_eq, hD_eq, hinf_eq] using hlam
  refine ⟨min ((K - K₀) * A) ((lam - lam₀) * (A * (T - t))),
    lt_min (mul_pos (sub_pos.mpr hK') hA_pos)
      (mul_pos (sub_pos.mpr hlam') (mul_pos hA_pos hT_pos)),
    fun y _ hyΓ hFy hy_lt hint_le hy_norm _ ↦ ?_⟩
  have hy_sub : y '' Icc t T ⊆ Metric.closedBall 0 K :=
    multi_linearGrowth_image_subset_closedBall hA_pos (min_le_left _ _) hy_lt
      fun s hs ↦ by simpa [(mem_twoEndpointTraj_iff.mp hyΓ).2.1] using hy_norm s hs
  have hlam_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam := by
    have hdiv_le : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) ≤
        ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / (A * (T - t)) := by
      rw [div_le_iff₀ hT_pos]
      calc (∫ s in Icc t T, ‖deriv y s‖)
          ≤ ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / A := hint_le
        _ = ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / (A * (T - t)) * (T - t) := by
            field_simp [hA_pos.ne', hT_pos.ne']
    have hδ_lam : min ((K - K₀) * A) ((lam - lam₀) * (A * (T - t))) ≤
        (lam - lam₀) * (A * (T - t)) := min_le_right _ _
    have h_div : ((multiFactoredEnergy t T Λ Ψ y).toReal - infVal) / (A * (T - t)) < lam - lam₀ :=
      (div_lt_iff₀ (mul_pos hA_pos hT_pos)).mpr (by linarith)
    have hid : ((multiFactoredEnergy t T Λ Ψ y).toReal + D * (T - t)) / (A * (T - t)) =
        lam₀ + ((multiFactoredEnergy t T Λ Ψ y).toReal - infVal) / (A * (T - t)) := by
      dsimp [lam₀]; ring
    linarith
  exact multiNoLavrentievGapAt_twoEndpointTraj hlt.le hp hBasic hS hStruct hd hyΓ hFy
    (fun i ↦ let ⟨MΨ, hMΨ_nn, hBΨ'⟩ := hBΨ i
      ⟨MΨ, hMΨ_nn, fun s hs z hz ↦ hBΨ' s hs z (hy_sub hz)⟩)
    (fun i z hz ↦ hCΨ i z (hy_sub hz))
    (fun i ↦ ⟨mΨ i, hmΨ i, fun s hs z _ ↦ hPΨ i s hs z⟩)
    (fun i ↦ let ⟨ν₀, hν₀, M₀, hM₀_nn, hBw'⟩ := hBw i
      ⟨ν₀, hν₀, M₀, hM₀_nn, fun s hs z hz v hv hdom ↦ hBw' s hs z (hy_sub hz) v hv hdom⟩)
    (fun i ↦ ⟨lam, hlam_gt, fun B hB_sub hB_well ↦
      hB' i B (hB_sub.trans (prod_mono Subset.rfl (prod_mono hy_sub Subset.rfl))) hB_well⟩)
    (fun i ↦ (hDom i).imp_right fun hL ↦
      tendstoTopAtDomBoundary_mono_set_multi (prod_mono Subset.rfl hy_sub) hL)

end MultiCorollary36

end Papers.arxiv_2201_07222
