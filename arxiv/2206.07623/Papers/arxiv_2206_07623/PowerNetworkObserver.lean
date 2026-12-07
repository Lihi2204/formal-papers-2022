module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_07623.PIObserver
public import «Papers».arxiv_2206_07623.PowerNetworkBounds

/-!
# End-to-End $H_\infty$ and PI State Observers for Multi-Machine Power Networks

End-to-end observer stability, exponential decay, and $L_2$-gain attenuation theorems connecting
the 4th-order synchronous-generator power-network NDAE model (`PowerNetworkModel.lean`), the
operating-box Lipschitz matrix and PMU/disturbance models (`PowerNetworkBounds.lean`), and the
$H_\infty$ and Proportional-Integral (PI) descriptor observer synthesis frameworks
(`HInftyObserver.lean`, `PIObserver.lean`).

## Main declarations

- `powerNetwork_HInfty_observer_isHInftyStable`: $H_\infty$ stability (`IsHInftyStable`) of the
  compact power-network NDAE observer under `IsP1Feasible`.
- `powerNetwork_HInfty_observer_trajectories`: plant-and-observer exponential convergence and
  $L_2$-gain bound on `PowerNetwork` trajectories remaining inside `box : OperatingBox` (auto-
  discharging the Lipschitz condition via `powerNetwork_nonlin_lipschitzOn_box`).
- `not_neg_observerLMI_posDef_of_common_kernel`, `not_isP1Feasible_of_common_kernel`: structural
  obstruction showing that any nonzero vector in `ker A ∩ ker C` precludes `(-observerLMI).PosDef`
  (and hence `IsP1Feasible`).
- `powerNetwork_pmu_observerLMI_not_negDef`, `powerNetwork_pmu_not_isP1Feasible`,
  `powerNetwork_pmu_pi_not_isP1Feasible`: for any power network with `Nonempty Gen`, the Appendix A
  PMU matrix `pmuOutputMatrix` and Appendix B linear matrix `compactA` share every generator
  rotor-angle basis vector in their common kernel, rendering the strict observer LMI Eq. `(15)`
  (`arxiv_final.tex:340`) and `IsP1Feasible` unsatisfiable (both directly and in the PI-augmented
  system).
- `powerNetwork_pi_observer_isHInftyStable`, `powerNetwork_pi_observer_trajectories`: end-to-end
  Proportional-Integral unknown-input observer theorems on `PowerNetwork` + `OperatingBox`.

## Source correspondence

Connects Sections II-A–II-B (`arxiv_final.tex:188-299`) and Appendices A–B
(`arxiv_final.tex:756-818`) to Section III-A `Theorem 1` (`arxiv_final.tex:334-498`) and
Section III-B PI estimation (`arxiv_final.tex:500-552`) of `arXiv:2206.07623v1`.
-/

public section

namespace Papers.arxiv_2206_07623

open Filter Matrix MeasureTheory Set
open scoped Topology

section PowerNetworkHInftyObserver

variable {Gen Load p q n_m : Type*}
  [Fintype Gen] [Fintype Load] [Fintype p] [Fintype q] [Fintype n_m]
  [DecidableEq Gen] [DecidableEq Load] [DecidableEq q]

/-- $H_\infty$ stability of the compact multi-machine power-network NDAE observer on an
operating box `box : OperatingBox Gen Load` under `IsP1Feasible`. -/
theorem powerNetwork_HInfty_observer_isHInftyStable
    (net : PowerNetwork Gen Load) (box : OperatingBox Gen Load)
    {C : Matrix p (StateIdx Gen Load) ℝ}
    {B_w : Matrix (StateIdx Gen Load) q ℝ} {D_w : Matrix p q ℝ}
    {Γ : Matrix n_m (StateIdx Gen Load) ℝ}
    {X : Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ}
    {R : Matrix p (StateIdx Gen Load) ℝ}
    {Y : Matrix (AlgebraicIdx Gen Load) (StateIdx Gen Load) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible (powerNetworkDescriptorDecomposition Gen Load)
      (compactA net) (compactF net) C B_w D_w
      (powerNetworkLipschitzMatrix net box) Γ X R Y ε γ) :
    let D := powerNetworkDescriptorDecomposition Gen Load
    let P := X * D.Z + D.perpT * Y
    IsHInftyStable (compactZ Gen Load) (compactA net) (compactF net) C B_w D_w
      (powerNetworkLipschitzMatrix net box) Γ ((Pᵀ)⁻¹ * Rᵀ) γ := by
  intro D P
  have hZ : D.Z = compactZ Gen Load := powerNetworkDescriptorDecomposition_Z Gen Load
  rw [← hZ]
  exact theorem_HInfty_observer_isHInftyStable D hP1

/-- End-to-end $H_\infty$ observer trajectory theorem on `net : PowerNetwork Gen Load` and
`box : OperatingBox Gen Load`: any plant trajectory `x` and observer trajectory `xHat` remaining
in `box` on `[0, ∞)` automatically satisfy the constructive Lipschitz bound
`powerNetwork_nonlin_lipschitzOn_box`, yielding exponential convergence `x t - xHat t → 0` at
`w = 0` and global $L_2$-gain attenuation `∫ ‖Γ (x - xHat)‖² ≤ γ ∫ ‖w‖²` from `x 0 = xHat 0`. -/
theorem powerNetwork_HInfty_observer_trajectories
    (net : PowerNetwork Gen Load) (box : OperatingBox Gen Load)
    {C : Matrix p (StateIdx Gen Load) ℝ}
    {B_w : Matrix (StateIdx Gen Load) q ℝ} {D_w : Matrix p q ℝ}
    {Γ : Matrix n_m (StateIdx Gen Load) ℝ} {ω₀ : ℝ}
    {X : Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ}
    {R : Matrix p (StateIdx Gen Load) ℝ}
    {Y : Matrix (AlgebraicIdx Gen Load) (StateIdx Gen Load) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible (powerNetworkDescriptorDecomposition Gen Load)
      (compactA net) (compactF net) C B_w D_w
      (powerNetworkLipschitzMatrix net box) Γ X R Y ε γ) :
    let D := powerNetworkDescriptorDecomposition Gen Load
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (u : ℝ → ControlIdx Gen → ℝ) (qBar : ℝ → LoadRenIdx Gen Load → ℝ)
        (x xHat : ℝ → StateIdx Gen Load → ℝ) (y yHat : ℝ → p → ℝ),
        IsNDAETrajectory (compactZ Gen Load) (compactA net) (compactF net) (compactNonlin net)
          C (compactBu net) (compactBq Gen Load) B_w D_w (compactH net) ω₀ u qBar 0 x y →
        IsNDAEObserverTrajectory (compactZ Gen Load) (compactA net) (compactF net)
          (compactNonlin net) C L (compactBu net) (compactBq Gen Load) (compactH net) ω₀
          u qBar y xHat yHat →
        (∀ t : ℝ, 0 ≤ t → box.mem (x t) ∧ box.mem (xHat t)) →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (x t - xHat t) ≤ K * Real.exp (-α * t) * euclideanNorm (x 0 - xHat 0)) ∧
        Tendsto (fun t ↦ x t - xHat t) atTop (𝓝 0)) ∧
    (∀ (u : ℝ → ControlIdx Gen → ℝ) (qBar : ℝ → LoadRenIdx Gen Load → ℝ) (w : ℝ → q → ℝ)
      (x xHat : ℝ → StateIdx Gen Load → ℝ) (y yHat : ℝ → p → ℝ),
      IsNDAETrajectory (compactZ Gen Load) (compactA net) (compactF net) (compactNonlin net)
        C (compactBu net) (compactBq Gen Load) B_w D_w (compactH net) ω₀ u qBar w x y →
      IsNDAEObserverTrajectory (compactZ Gen Load) (compactA net) (compactF net)
        (compactNonlin net) C L (compactBu net) (compactBq Gen Load) (compactH net) ω₀
        u qBar y xHat yHat →
      (∀ t : ℝ, 0 ≤ t → box.mem (x t) ∧ box.mem (xHat t)) →
      x 0 = xHat 0 →
      AEStronglyMeasurable (fun t ↦ x t - xHat t) (volume.restrict (Ici 0)) →
      AEStronglyMeasurable (fun t ↦ compactNonlin net (x t) - compactNonlin net (xHat t))
        (volume.restrict (Ici 0)) →
      AEStronglyMeasurable w (volume.restrict (Ici 0)) →
      (∀ T : ℝ, 0 ≤ T →
        IntervalIntegrable (fun t ↦ euclideanNorm (x t - xHat t) ^ 2) volume 0 T ∧
        IntervalIntegrable
          (fun t ↦ euclideanNorm (compactNonlin net (x t) - compactNonlin net (xHat t)) ^ 2)
          volume 0 T) →
      IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
      IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ (x t - xHat t)) ^ 2) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ), euclideanNorm (Γ *ᵥ (x t - xHat t)) ^ 2 ≤
        γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2) := by
  intro D P L
  obtain ⟨⟨K, α, hK, hα, hzero⟩, hdist⟩ :=
    theorem_HInfty_observer_trajectories (n_u := ControlIdx Gen) (n_q := LoadRenIdx Gen Load)
      (f := compactNonlin net) (B_u := compactBu net) (B_q := compactBq Gen Load)
      (H := compactH net) (ω₀ := ω₀) D hP1
  refine ⟨⟨K, α, hK, hα, fun u qBar x xHat y yHat hx hxHat hbox ↦ ?_⟩,
    fun u qBar w x xHat y yHat hx hxHat hbox hx0 he_m hΔ_m hw_m hloc hw_int ↦ ?_⟩
  · have hx' : IsNDAETrajectory D.Z (compactA net) (compactF net) (compactNonlin net)
        C (compactBu net) (compactBq Gen Load) B_w D_w (compactH net) ω₀ u qBar 0 x y := by
      simpa only [D, powerNetworkDescriptorDecomposition_Z] using hx
    have hxHat' : IsNDAEObserverTrajectory D.Z (compactA net) (compactF net) (compactNonlin net)
        C L (compactBu net) (compactBq Gen Load) (compactH net) ω₀ u qBar y xHat yHat := by
      simpa only [D, powerNetworkDescriptorDecomposition_Z] using hxHat
    exact hzero u qBar x xHat y yHat hx' hxHat' fun t ht ↦
      powerNetwork_nonlin_lipschitzOn_box net box (hbox t ht).1 (hbox t ht).2
  · have hx' : IsNDAETrajectory D.Z (compactA net) (compactF net) (compactNonlin net)
        C (compactBu net) (compactBq Gen Load) B_w D_w (compactH net) ω₀ u qBar w x y := by
      simpa only [D, powerNetworkDescriptorDecomposition_Z] using hx
    have hxHat' : IsNDAEObserverTrajectory D.Z (compactA net) (compactF net) (compactNonlin net)
        C L (compactBu net) (compactBq Gen Load) (compactH net) ω₀ u qBar y xHat yHat := by
      simpa only [D, powerNetworkDescriptorDecomposition_Z] using hxHat
    exact hdist u qBar w x xHat y yHat hx' hxHat'
      (fun t ht ↦ powerNetwork_nonlin_lipschitzOn_box net box (hbox t ht).1 (hbox t ht).2)
      hx0 he_m hΔ_m hw_m hloc hw_int

end PowerNetworkHInftyObserver

section PMULMIInfeasibility

/-- Structural obstruction to the strict observer LMI Eq. `(15)` (`arxiv_final.tex:340`): whenever
a nonzero vector `v` lies in `ker A ∩ ker C` and `0 ≤ ε`, evaluating the `(1,1)` block `Ω` at
`v` gives `v ⬝ᵥ Ω *ᵥ v = ε ‖G *ᵥ v‖₂² + ‖Γ *ᵥ v‖₂² ≥ 0`, so `(-observerLMI).PosDef` cannot hold. -/
theorem not_neg_observerLMI_posDef_of_common_kernel
    {n n_f p q n_g n_m : Type*} [Fintype n] [Fintype p] [Fintype n_g] [Fintype n_m]
    [DecidableEq n_f] [DecidableEq q]
    {A : Matrix n n ℝ} {F : Matrix n n_f ℝ} {C : Matrix p n ℝ}
    {B_w : Matrix n q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g n ℝ} {Γ : Matrix n_m n ℝ}
    {P : Matrix n n ℝ} {R : Matrix p n ℝ} {ε γ : ℝ} (hε : 0 ≤ ε)
    {v : n → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) (hCv : C *ᵥ v = 0) :
    ¬ (-observerLMI A F C B_w D_w G Γ P R ε γ).PosDef := by
  intro hPos
  have hsub : (-observerLMI A F C B_w D_w G Γ P R ε γ).submatrix
      (fun i : n ↦ Sum.inl (Sum.inl i)) (fun i : n ↦ Sum.inl (Sum.inl i)) =
      -observerLMIOmega A C G Γ P R ε := by
    ext i j
    simp [observerLMI_def, observerLMITopBlock_def]
  have hΩPos : (-observerLMIOmega A C G Γ P R ε).PosDef := by
    rw [← hsub]
    exact hPos.submatrix (Sum.inl_injective.comp Sum.inl_injective)
  have hlt : v ⬝ᵥ observerLMIOmega A C G Γ P R ε *ᵥ v < 0 := by
    have hpd : 0 < star v ⬝ᵥ (-observerLMIOmega A C G Γ P R ε) *ᵥ v := by
      simpa using hΩPos.dotProduct_mulVec_pos hv
    simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos] at hpd
    exact hpd
  have hΩ : v ⬝ᵥ observerLMIOmega A C G Γ P R ε *ᵥ v =
      ε * euclideanNorm (G *ᵥ v) ^ 2 + euclideanNorm (Γ *ᵥ v) ^ 2 := by
    rw [observerLMIOmega_def]
    simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have h1 : v ⬝ᵥ (Aᵀ * P) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hAv, zero_dotProduct]
    have h2 : v ⬝ᵥ (Pᵀ * A) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hAv, dotProduct_zero]
    have h3 : v ⬝ᵥ (Cᵀ * R) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hCv, zero_dotProduct]
    have h4 : v ⬝ᵥ (Rᵀ * C) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hCv, dotProduct_zero]
    have h5 : v ⬝ᵥ (Gᵀ * G) *ᵥ v = euclideanNorm (G *ᵥ v) ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, euclideanNorm_sq_eq_dotProduct]
    have h6 : v ⬝ᵥ (Γᵀ * Γ) *ᵥ v = euclideanNorm (Γ *ᵥ v) ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, euclideanNorm_sq_eq_dotProduct]
    rw [h1, h2, h3, h4, h5, h6]
    ring
  rw [hΩ] at hlt
  have hnonneg : 0 ≤ ε * euclideanNorm (G *ᵥ v) ^ 2 + euclideanNorm (Γ *ᵥ v) ^ 2 :=
    add_nonneg (mul_nonneg hε (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Any nonzero vector in `ker A ∩ ker C` precludes feasibility of Problem `(P₁)` (`IsP1Feasible`).
-/
theorem not_isP1Feasible_of_common_kernel
    {n_d n_a n_f p q n_g n_m : Type*} [Fintype n_d] [Fintype n_a]
    [Fintype p] [Fintype n_g] [Fintype n_m]
    [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q]
    (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    {v : n_d ⊕ n_a → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) (hCv : C *ᵥ v = 0) :
    ¬ IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ := by
  intro hP1
  rw [isP1Feasible_def] at hP1
  exact not_neg_observerLMI_posDef_of_common_kernel hP1.2.1.le hv hAv hCv hP1.2.2.2.2

private def rotorAngleBasis {Gen Load : Type*} [DecidableEq Gen] (g₀ : Gen) :
    StateIdx Gen Load → ℝ :=
  Sum.elim (mkDynVec (Pi.single g₀ (1 : ℝ)) 0 0 0) 0

private lemma rotorAngleBasis_ne_zero {Gen Load : Type*} [DecidableEq Gen] (g₀ : Gen) :
    (rotorAngleBasis g₀ : StateIdx Gen Load → ℝ) ≠ 0 := by
  intro h0
  have h1 : dynDelta (mkDynVec (Pi.single g₀ (1 : ℝ)) 0 0 0) g₀ = 0 := by
    rw [dynDelta_def]
    simpa [rotorAngleBasis] using congrFun h0 (Sum.inl (Sum.inl (Sum.inl g₀)))
  rw [dynDelta_mkDynVec] at h1
  simp at h1

private lemma compactA_mulVec_rotorAngleBasis {Gen Load : Type*}
    [Fintype Gen] [Fintype Load] [DecidableEq Gen]
    (net : PowerNetwork Gen Load) (g₀ : Gen) :
    compactA net *ᵥ rotorAngleBasis g₀ = 0 := by
  classical
  let xd : DynamicIdx Gen → ℝ := mkDynVec (Pi.single g₀ (1 : ℝ)) 0 0 0
  let xd0 : DynamicIdx Gen → ℝ := mkDynVec 0 0 0 0
  let xa0 : AlgebraicIdx Gen Load → ℝ := mkAlgVec 0 0 0 0
  let u0 : ControlIdx Gen → ℝ := mkControlVec 0 0
  let q0 : LoadRenIdx Gen Load → ℝ := mkLoadRenVec 0 0 0 0
  have hxd0 : xd0 = 0 := by
    ext ((i | i) | (i | i))
    · simpa only [xd0, Pi.zero_apply, dynDelta_def] using dynDelta_mkDynVec (0 : Gen → ℝ) 0 0 0 i
    · simpa only [xd0, Pi.zero_apply, dynOmega_def] using dynOmega_mkDynVec (0 : Gen → ℝ) 0 0 0 i
    · simpa only [xd0, Pi.zero_apply, dynEq'_def] using dynEq'_mkDynVec (0 : Gen → ℝ) 0 0 0 i
    · simpa only [xd0, Pi.zero_apply, dynEd'_def] using dynEd'_mkDynVec (0 : Gen → ℝ) 0 0 0 i
  have hxa0 : xa0 = 0 := by
    ext ((i | i) | (b | b))
    · simpa only [xa0, Pi.zero_apply, algPG_def] using
        algPG_mkAlgVec (0 : Gen → ℝ) 0 (0 : Bus Gen Load → ℝ) 0 i
    · simpa only [xa0, Pi.zero_apply, algQG_def] using
        algQG_mkAlgVec (0 : Gen → ℝ) 0 (0 : Bus Gen Load → ℝ) 0 i
    · simpa only [xa0, Pi.zero_apply, algV_def] using
        algV_mkAlgVec (0 : Gen → ℝ) 0 (0 : Bus Gen Load → ℝ) 0 b
    · simpa only [xa0, Pi.zero_apply, algTheta_def] using
        algTheta_mkAlgVec (0 : Gen → ℝ) 0 (0 : Bus Gen Load → ℝ) 0 b
  have hu0 : u0 = 0 := by
    rw [show u0 = mkControlVec 0 0 from rfl, mkControlVec_def]
    ext (i | i) <;> rfl
  have hq0 : q0 = 0 := by
    rw [show q0 = mkLoadRenVec 0 0 0 0 from rfl, mkLoadRenVec_def]
    ext ((b | b) | (b | b)) <;> rfl
  have hphys :
      IsGeneratorODE net 0 xd xd0 xa0 u0 ∧
      IsStatorPowerEq net xd xa0 ∧
      IsPowerBalanceEq net xa0 q0 := by
    rw [isGeneratorODE_def, isStatorPowerEq_def, isPowerBalanceEq_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · simp [xd, xd0, xa0, u0]
    · simp [xd, xa0]
    · rw [activePowerFlow_def, reactivePowerFlow_def]
      simp [xa0, q0]
    · rw [activePowerFlow_def, reactivePowerFlow_def]
      simp [xa0, q0]
  have hnonlin : compactNonlin net (Sum.elim xd (0 : AlgebraicIdx Gen Load → ℝ)) = 0 := by
    rw [compactNonlin_def, nonlinFd_def, nonlinFa_def]
    ext ((i | (i | i)) | (((((i | i) | (i | i)) | i) | ((i | i) | (j | j))))) <;>
      simp [algPG_def, algV_def, activePowerFlow_def, reactivePowerFlow_def]
  have hcompact :=
    (powerNetwork_equations_iff_compact_ndae net 0 xd xd0 xa0 u0 q0).mp hphys
  rw [hxd0, hxa0, hu0, hq0, hnonlin, mulVec_zero, mulVec_zero, mulVec_zero, zero_smul,
    add_zero, add_zero, add_zero, add_zero] at hcompact
  have hzero : Sum.elim (0 : DynamicIdx Gen → ℝ) (0 : AlgebraicIdx Gen Load → ℝ) = 0 := by
    ext (i | j) <;> rfl
  rw [hzero] at hcompact
  exact hcompact.symm

private lemma pmuOutputMatrix_mulVec_rotorAngleBasis {Gen Load PmuBus PmuBranch Branch : Type*}
    [Fintype Gen] [Fintype Load] [Fintype Branch] [DecidableEq Gen]
    (s_n : Matrix PmuBus (Bus Gen Load) ℝ) (S_n : Matrix PmuBranch Branch ℝ)
    (Y_ft : Matrix Branch (Bus Gen Load) ℂ) (g₀ : Gen) :
    pmuOutputMatrix s_n S_n Y_ft *ᵥ rotorAngleBasis g₀ = 0 := by
  rw [pmuOutputMatrix_def, rotorAngleBasis]
  ext r
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromCols]

/-- For any generator-bearing power network (`Nonempty Gen`), every generator rotor-angle basis
vector lies in `ker (compactA net) ∩ ker (pmuOutputMatrix s_n S_n Y_ft)`, so the strict observer
LMI Eq. `(15)` (`arxiv_final.tex:340`, `(-observerLMI ...).PosDef`) is infeasible for all choices of
`B_w`, `D_w`, `G`, `Γ`, `P`, `R`, `ε ≥ 0`, and `γ` (independent of `IsUnit P`). -/
theorem powerNetwork_pmu_observerLMI_not_negDef
    {Gen Load PmuBus PmuBranch Branch q n_g n_m : Type*}
    [Fintype Gen] [Fintype Load] [Fintype PmuBus] [Fintype PmuBranch] [Fintype Branch]
    [Fintype n_g] [Fintype n_m]
    [DecidableEq Gen] [DecidableEq Load] [DecidableEq q] [Nonempty Gen]
    (net : PowerNetwork Gen Load)
    (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ)
    (Y_ft : Matrix Branch (Bus Gen Load) ℂ)
    {B_w : Matrix (StateIdx Gen Load) q ℝ}
    {D_w : Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) q ℝ}
    {G : Matrix n_g (StateIdx Gen Load) ℝ} {Γ : Matrix n_m (StateIdx Gen Load) ℝ}
    {P : Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ}
    {R : Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) (StateIdx Gen Load) ℝ}
    {ε γ : ℝ} (hε : 0 ≤ ε) :
    ¬ (-observerLMI (compactA net) (compactF net) (pmuOutputMatrix s_n S_n Y_ft)
      B_w D_w G Γ P R ε γ).PosDef := by
  obtain ⟨g₀⟩ := ‹Nonempty Gen›
  exact not_neg_observerLMI_posDef_of_common_kernel hε
    (rotorAngleBasis_ne_zero g₀)
    (compactA_mulVec_rotorAngleBasis net g₀)
    (pmuOutputMatrix_mulVec_rotorAngleBasis s_n S_n Y_ft g₀)

/-- For any generator-bearing power network (`Nonempty Gen`), Problem `(P₁)` (`IsP1Feasible`) with
the Appendix A PMU output matrix `pmuOutputMatrix s_n S_n Y_ft` is provably infeasible. -/
theorem powerNetwork_pmu_not_isP1Feasible
    {Gen Load PmuBus PmuBranch Branch q n_g n_m : Type*}
    [Fintype Gen] [Fintype Load] [Fintype PmuBus] [Fintype PmuBranch] [Fintype Branch]
    [Fintype n_g] [Fintype n_m]
    [DecidableEq Gen] [DecidableEq Load] [DecidableEq q] [Nonempty Gen]
    (net : PowerNetwork Gen Load)
    (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ)
    (Y_ft : Matrix Branch (Bus Gen Load) ℂ)
    {B_w : Matrix (StateIdx Gen Load) q ℝ}
    {D_w : Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) q ℝ}
    {G : Matrix n_g (StateIdx Gen Load) ℝ} {Γ : Matrix n_m (StateIdx Gen Load) ℝ}
    {X : Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ}
    {R : Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) (StateIdx Gen Load) ℝ}
    {Y : Matrix (AlgebraicIdx Gen Load) (StateIdx Gen Load) ℝ} {ε γ : ℝ} :
    ¬ IsP1Feasible (powerNetworkDescriptorDecomposition Gen Load)
      (compactA net) (compactF net) (pmuOutputMatrix s_n S_n Y_ft)
      B_w D_w G Γ X R Y ε γ := by
  intro hP1
  rw [isP1Feasible_def] at hP1
  exact powerNetwork_pmu_observerLMI_not_negDef net s_n S_n Y_ft hP1.2.1.le hP1.2.2.2.2

/-- The same common-kernel obstruction renders the PI-augmented `IsP1Feasible` condition infeasible
for any generator-bearing power network (`Nonempty Gen`) with Appendix A output matrix
`pmuOutputMatrix s_n S_n Y_ft`. -/
theorem powerNetwork_pmu_pi_not_isP1Feasible
    {Gen Load PmuBus PmuBranch Branch q n_g n_m : Type*}
    [Fintype Gen] [Fintype Load] [Fintype PmuBus] [Fintype PmuBranch] [Fintype Branch]
    [Fintype n_g] [Fintype n_m]
    [DecidableEq Gen] [DecidableEq Load] [DecidableEq q] [Nonempty Gen]
    (net : PowerNetwork Gen Load)
    (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ)
    (Y_ft : Matrix Branch (Bus Gen Load) ℂ)
    {B_w : Matrix (StateIdx Gen Load) q ℝ}
    {D_w : Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) q ℝ}
    {G : Matrix n_g (StateIdx Gen Load) ℝ}
    {Γ_ϱ : Matrix n_m (StateIdx Gen Load ⊕ ControlIdx Gen) ℝ}
    {X : Matrix ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load)
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {R : Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch))
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {Y : Matrix (AlgebraicIdx Gen Load)
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ} {ε γ : ℝ} :
    let σ := piStatePerm (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
    ¬ IsP1Feasible
        (piDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen))
        ((piA (compactA net) (compactBu net)).submatrix σ.symm σ.symm)
        ((piF (compactF net) (ControlIdx Gen)).submatrix σ.symm (Equiv.refl _))
        ((piC (pmuOutputMatrix s_n S_n Y_ft) (ControlIdx Gen)).submatrix (Equiv.refl _) σ.symm)
        ((piBw B_w (ControlIdx Gen)).submatrix σ.symm (Equiv.refl _))
        D_w
        ((piLipschitzMatrix G (ControlIdx Gen)).submatrix (Equiv.refl _) σ.symm)
        (Γ_ϱ.submatrix (Equiv.refl _) σ.symm)
        X R Y ε γ := by
  intro σ
  obtain ⟨g₀⟩ := ‹Nonempty Gen›
  let w₀ : StateIdx Gen Load ⊕ ControlIdx Gen → ℝ := Sum.elim (rotorAngleBasis g₀) 0
  let v₀ : (DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load → ℝ := w₀ ∘ σ.symm
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    apply rotorAngleBasis_ne_zero (Load := Load) g₀
    ext s
    have h1 := congrFun h0 (σ (Sum.inl s))
    simpa [v₀, w₀] using h1
  have hAv₀ :
      ((piA (compactA net) (compactBu net)).submatrix σ.symm σ.symm) *ᵥ v₀ = 0 := by
    have h1 : piA (compactA net) (compactBu net) *ᵥ w₀ = 0 := by
      rw [piA_def, fromBlocks_mulVec]
      simp only [w₀, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, zero_mulVec,
        compactA_mulVec_rotorAngleBasis]
      ext (i | j) <;> rfl
    ext i
    change ∑ j, piA (compactA net) (compactBu net) (σ.symm i) (σ.symm j) * w₀ (σ.symm j) = 0
    rw [Equiv.sum_comp σ.symm (fun k ↦ piA (compactA net) (compactBu net) (σ.symm i) k * w₀ k)]
    exact congrFun h1 (σ.symm i)
  have hCv₀ :
      ((piC (pmuOutputMatrix s_n S_n Y_ft) (ControlIdx Gen)).submatrix (Equiv.refl _) σ.symm) *ᵥ
        v₀ = 0 := by
    have h1 : piC (pmuOutputMatrix s_n S_n Y_ft) (ControlIdx Gen) *ᵥ w₀ = 0 := by
      rw [piC_def]
      ext r
      have hr := congrFun (pmuOutputMatrix_mulVec_rotorAngleBasis s_n S_n Y_ft g₀) r
      simpa [w₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromCols] using hr
    ext r
    change ∑ j, piC (pmuOutputMatrix s_n S_n Y_ft) (ControlIdx Gen) r (σ.symm j) *
      w₀ (σ.symm j) = 0
    rw [Equiv.sum_comp σ.symm
      (fun k ↦ piC (pmuOutputMatrix s_n S_n Y_ft) (ControlIdx Gen) r k * w₀ k)]
    exact congrFun h1 r
  exact not_isP1Feasible_of_common_kernel
    (piDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen))
    hv₀ hAv₀ hCv₀

end PMULMIInfeasibility

section PowerNetworkPIObserver

variable {Gen Load p q n_m : Type*}
  [Fintype Gen] [Fintype Load] [Fintype p] [Fintype q] [Fintype n_m]
  [DecidableEq Gen] [DecidableEq Load] [DecidableEq q]

/-- End-to-end $H_\infty$ stability (`IsHInftyStable`) of the Proportional-Integral unknown-input
observer for `net : PowerNetwork Gen Load` on `box : OperatingBox Gen Load`. -/
theorem powerNetwork_pi_observer_isHInftyStable
    (net : PowerNetwork Gen Load) (box : OperatingBox Gen Load)
    {C : Matrix p (StateIdx Gen Load) ℝ}
    {B_w : Matrix (StateIdx Gen Load) q ℝ} {D_w : Matrix p q ℝ}
    {Γ_ϱ : Matrix n_m (StateIdx Gen Load ⊕ ControlIdx Gen) ℝ}
    {X : Matrix ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load)
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {R : Matrix p ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {Y : Matrix (AlgebraicIdx Gen Load)
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {ε γ : ℝ}
    (hP1 : let σ := piStatePerm (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
      IsP1Feasible
        (piDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen))
        ((piA (compactA net) (compactBu net)).submatrix σ.symm σ.symm)
        ((piF (compactF net) (ControlIdx Gen)).submatrix σ.symm (Equiv.refl _))
        ((piC C (ControlIdx Gen)).submatrix (Equiv.refl _) σ.symm)
        ((piBw B_w (ControlIdx Gen)).submatrix σ.symm (Equiv.refl _))
        D_w
        ((piLipschitzMatrix (powerNetworkLipschitzMatrix net box) (ControlIdx Gen)).submatrix
          (Equiv.refl _) σ.symm)
        (Γ_ϱ.submatrix (Equiv.refl _) σ.symm)
        X R Y ε γ) :
    let σ := piStatePerm (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
    let D_pi := piDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
    let P := X * D_pi.Z + D_pi.perpT * Y
    let L_ϱ := ((Pᵀ)⁻¹ * Rᵀ).submatrix σ (Equiv.refl _)
    let L_P := L_ϱ.submatrix Sum.inl id
    let L_I := L_ϱ.submatrix Sum.inr id
    IsHInftyStable (piZ (compactZ Gen Load) (ControlIdx Gen))
      (piA (compactA net) (compactBu net)) (piF (compactF net) (ControlIdx Gen))
      (piC C (ControlIdx Gen)) (piBw B_w (ControlIdx Gen)) D_w
      (piLipschitzMatrix (powerNetworkLipschitzMatrix net box) (ControlIdx Gen))
      Γ_ϱ (piObserverGain L_P L_I) γ := by
  intro σ D_pi P L_ϱ L_P L_I
  have hZ : (canonicalDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load)).Z =
      compactZ Gen Load := by
    rw [canonicalDescriptorDecomposition_Z, compactZ_def]
  rw [← hZ]
  exact theorem_pi_observer_isHInftyStable hP1

/-- End-to-end PI unknown-input observer trajectory theorem on `net : PowerNetwork Gen Load` and
`box : OperatingBox Gen Load`: for any plant trajectory `(x, Δu)` (`IsPINDAETrajectory`) and PI
observer trajectory `(xHat, ΔuHat)` (`IsPIObserverTrajectory`) whose state trajectories remain in
`box`, `(1)` at `w = 0`, both `x t - xHat t` and `Δu t - ΔuHat t` decay exponentially to `0`, and
`(2)` from zero initial error `x 0 = xHat 0`, `Δu 0 = ΔuHat 0`, the global $L_2$-gain bound holds
with attenuation level `γ`. -/
theorem powerNetwork_pi_observer_trajectories
    (net : PowerNetwork Gen Load) (box : OperatingBox Gen Load)
    {C : Matrix p (StateIdx Gen Load) ℝ}
    {B_w : Matrix (StateIdx Gen Load) q ℝ} {D_w : Matrix p q ℝ}
    {Γ_ϱ : Matrix n_m (StateIdx Gen Load ⊕ ControlIdx Gen) ℝ} {ω₀ : ℝ}
    {X : Matrix ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load)
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {R : Matrix p ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {Y : Matrix (AlgebraicIdx Gen Load)
      ((DynamicIdx Gen ⊕ ControlIdx Gen) ⊕ AlgebraicIdx Gen Load) ℝ}
    {ε γ : ℝ}
    (hP1 : let σ := piStatePerm (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
      IsP1Feasible
        (piDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen))
        ((piA (compactA net) (compactBu net)).submatrix σ.symm σ.symm)
        ((piF (compactF net) (ControlIdx Gen)).submatrix σ.symm (Equiv.refl _))
        ((piC C (ControlIdx Gen)).submatrix (Equiv.refl _) σ.symm)
        ((piBw B_w (ControlIdx Gen)).submatrix σ.symm (Equiv.refl _))
        D_w
        ((piLipschitzMatrix (powerNetworkLipschitzMatrix net box) (ControlIdx Gen)).submatrix
          (Equiv.refl _) σ.symm)
        (Γ_ϱ.submatrix (Equiv.refl _) σ.symm)
        X R Y ε γ) :
    let σ := piStatePerm (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
    let D_pi := piDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) (ControlIdx Gen)
    let P := X * D_pi.Z + D_pi.perpT * Y
    let L_ϱ := ((Pᵀ)⁻¹ * Rᵀ).submatrix σ (Equiv.refl _)
    let L_P := L_ϱ.submatrix Sum.inl id
    let L_I := L_ϱ.submatrix Sum.inr id
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (uBar : ℝ → ControlIdx Gen → ℝ) (qBar : ℝ → LoadRenIdx Gen Load → ℝ)
        (Δu ΔuHat : ℝ → ControlIdx Gen → ℝ)
        (x xHat : ℝ → StateIdx Gen Load → ℝ) (y yHat : ℝ → p → ℝ),
        IsPINDAETrajectory (compactZ Gen Load) (compactA net) (compactF net) (compactNonlin net)
          C (compactBu net) (compactBq Gen Load) B_w D_w (compactH net) ω₀ uBar qBar 0 Δu x y →
        IsPIObserverTrajectory (compactZ Gen Load) (compactA net) (compactF net)
          (compactNonlin net) C L_P L_I (compactBu net) (compactBq Gen Load) (compactH net) ω₀
          uBar qBar y ΔuHat xHat yHat →
        (∀ t : ℝ, 0 ≤ t → box.mem (x t) ∧ box.mem (xHat t)) →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ≤
            K * Real.exp (-α * t) *
              euclideanNorm (Sum.elim (x 0 - xHat 0) (Δu 0 - ΔuHat 0))) ∧
        Tendsto (fun t ↦ x t - xHat t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Δu t - ΔuHat t) atTop (𝓝 0)) ∧
    (∀ (uBar : ℝ → ControlIdx Gen → ℝ) (qBar : ℝ → LoadRenIdx Gen Load → ℝ) (w : ℝ → q → ℝ)
      (Δu ΔuHat : ℝ → ControlIdx Gen → ℝ)
      (x xHat : ℝ → StateIdx Gen Load → ℝ) (y yHat : ℝ → p → ℝ),
      IsPINDAETrajectory (compactZ Gen Load) (compactA net) (compactF net) (compactNonlin net)
        C (compactBu net) (compactBq Gen Load) B_w D_w (compactH net) ω₀ uBar qBar w Δu x y →
      IsPIObserverTrajectory (compactZ Gen Load) (compactA net) (compactF net)
        (compactNonlin net) C L_P L_I (compactBu net) (compactBq Gen Load) (compactH net) ω₀
        uBar qBar y ΔuHat xHat yHat →
      (∀ t : ℝ, 0 ≤ t → box.mem (x t) ∧ box.mem (xHat t)) →
      x 0 = xHat 0 →
      Δu 0 = ΔuHat 0 →
      AEStronglyMeasurable (fun t ↦ Sum.elim (x t - xHat t) (Δu t - ΔuHat t))
        (volume.restrict (Ici 0)) →
      AEStronglyMeasurable (fun t ↦ compactNonlin net (x t) - compactNonlin net (xHat t))
        (volume.restrict (Ici 0)) →
      AEStronglyMeasurable w (volume.restrict (Ici 0)) →
      (∀ T : ℝ, 0 ≤ T →
        IntervalIntegrable
          (fun t ↦ euclideanNorm (Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ^ 2) volume 0 T ∧
        IntervalIntegrable
          (fun t ↦ euclideanNorm (compactNonlin net (x t) - compactNonlin net (xHat t)) ^ 2)
          volume 0 T) →
      IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
      IntegrableOn
        (fun t ↦ euclideanNorm (Γ_ϱ *ᵥ Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ^ 2) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ),
        euclideanNorm (Γ_ϱ *ᵥ Sum.elim (x t - xHat t) (Δu t - ΔuHat t)) ^ 2 ≤
          γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2) := by
  intro σ D_pi P L_ϱ L_P L_I
  have hZ : (canonicalDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load)).Z =
      compactZ Gen Load := by
    rw [canonicalDescriptorDecomposition_Z, compactZ_def]
  obtain ⟨⟨K, α, hK, hα, hzero⟩, hdist⟩ :=
    theorem_pi_observer_trajectories (n_q := LoadRenIdx Gen Load)
      (f := compactNonlin net) (B_q := compactBq Gen Load)
      (H := compactH net) (ω₀ := ω₀) hP1
  refine ⟨⟨K, α, hK, hα, fun uBar qBar Δu ΔuHat x xHat y yHat hx hxHat hbox ↦ ?_⟩,
    fun uBar qBar w Δu ΔuHat x xHat y yHat hx hxHat hbox hx0 hΔu0 he_m hΔ_m hw_m hloc hw_int ↦ ?_⟩
  · rw [← hZ] at hx hxHat
    exact hzero uBar qBar Δu ΔuHat x xHat y yHat hx hxHat fun t ht ↦
      powerNetwork_nonlin_lipschitzOn_box net box (hbox t ht).1 (hbox t ht).2
  · rw [← hZ] at hx hxHat
    exact hdist uBar qBar w Δu ΔuHat x xHat y yHat hx hxHat
      (fun t ht ↦ powerNetwork_nonlin_lipschitzOn_box net box (hbox t ht).1 (hbox t ht).2)
      hx0 hΔu0 he_m hΔ_m hw_m hloc hw_int

end PowerNetworkPIObserver

end Papers.arxiv_2206_07623
