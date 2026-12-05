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

public import «Papers».arxiv_2206_07623.PowerNetworkObserver
public import «Papers».arxiv_2206_07623.PowerNetworkWitnesses
public import «Papers».arxiv_2206_07623.SampleObserverWitnesses

/-!
# End-to-End Power-Network Observer Witnesses and Re-exports

Combines `SampleObserverWitnesses` (general NDAE/PI observer witnesses and Theorem 1 / Definition 1
counterexamples) and `PowerNetworkWitnesses` (2-bus `PowerNetwork` / `OperatingBox` instance and
Appendix B inconsistency counterexamples) with the end-to-end power-network observer synthesis
certificates `sampleTwoBusNetwork_equilibrium_isPINDAETrajectory`,
`sampleTwoBusNetwork_isP2Feasible`, and `sampleTwoBusNetwork_isHInftyStable`.

## Main declarations

- `sampleTwoBusNetwork_equilibrium_isPINDAETrajectory`: constant equilibrium trajectory solving
  `IsPINDAETrajectory` with `pmuOutputMatrix`, `disturbanceInputMatrix`, and
  `disturbanceFeedthroughMatrix`.
- `sampleTwoBusNetwork_isP2Feasible`, `sampleTwoBusNetwork_isHInftyStable`: concrete `IsP2Feasible`
  and `powerNetwork_HInfty_observer_isHInftyStable` certificates on `sampleTwoBusNetwork` and
  `sampleOperatingBox` with `C = 1`.
-/

public section

namespace Papers.arxiv_2206_07623

open Matrix
open scoped Matrix.Norms.L2Operator

section PowerNetworkObserverWitness

/-- Output channel index type `(PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)` for the sample PMU
configuration (`PmuBus = Fin 1`, `PmuBranch = Fin 1`). -/
abbrev SamplePmuOutIdx := (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)

/-- Constant equilibrium trajectory (`x(t) = x*`, `ω₀ = 1`, `ū = [0; 1]`, `q̄ = 0`, `w = 0`,
`Δu = 0`) solves the physical power-network differential-algebraic equations and
`IsPINDAETrajectory` with concrete `pmuOutputMatrix`, `disturbanceInputMatrix`, and
`disturbanceFeedthroughMatrix`. -/
theorem sampleTwoBusNetwork_equilibrium_isPINDAETrajectory :
    let C_pmu := pmuOutputMatrix samplePmuBusSel samplePmuBranchSel sampleBranchAdmittance
    let Bw_pmu := disturbanceInputMatrix (p := SamplePmuOutIdx)
      (1 : Matrix (Bus (Fin 1) (Fin 1)) (Bus (Fin 1) (Fin 1)) ℝ) 1
    let Dw_pmu := disturbanceFeedthroughMatrix (Gen := Fin 1) (Load := Fin 1) (p := SamplePmuOutIdx)
    IsPINDAETrajectory (compactZ (Fin 1) (Fin 1)) (compactA sampleTwoBusNetwork)
      (compactF sampleTwoBusNetwork) (compactNonlin sampleTwoBusNetwork)
      C_pmu (compactBu sampleTwoBusNetwork) (compactBq (Fin 1) (Fin 1))
      Bw_pmu Dw_pmu (compactH sampleTwoBusNetwork) (1 : ℝ)
      (fun _ ↦ mkControlVec (fun _ ↦ 0) (fun _ ↦ 1))
      (fun _ ↦ mkLoadRenVec 0 0 0 0) 0 (0 : ℝ → ControlIdx (Fin 1) → ℝ)
      (fun _ ↦ sampleEquilibriumState)
      (fun _ ↦ C_pmu *ᵥ sampleEquilibriumState) := by
  intro C_pmu Bw_pmu Dw_pmu
  rw [isPINDAETrajectory_def]
  intro t _
  have hd : HasDerivAt (fun _ : ℝ ↦ compactZ (Fin 1) (Fin 1) *ᵥ sampleEquilibriumState) 0 t :=
    hasDerivAt_const t _
  have hrhs :
      compactA sampleTwoBusNetwork *ᵥ sampleEquilibriumState +
        compactF sampleTwoBusNetwork *ᵥ
          compactNonlin sampleTwoBusNetwork sampleEquilibriumState +
        compactBu sampleTwoBusNetwork *ᵥ (0 : ControlIdx (Fin 1) → ℝ) +
        compactBu sampleTwoBusNetwork *ᵥ mkControlVec (fun _ ↦ 0) (fun _ ↦ 1) +
        compactBq (Fin 1) (Fin 1) *ᵥ mkLoadRenVec 0 0 0 0 +
        (1 : ℝ) • compactH sampleTwoBusNetwork +
        Bw_pmu *ᵥ 0 = 0 := by
    have hphys := sampleTwoBusNetwork_equilibrium_phys
    have hcompact := (powerNetwork_equations_iff_compact_ndae sampleTwoBusNetwork (1 : ℝ)
      (sampleEquilibriumState ∘ Sum.inl) (mkDynVec 0 0 0 0) (sampleEquilibriumState ∘ Sum.inr)
      (mkControlVec (fun _ ↦ 0) (fun _ ↦ 1)) (mkLoadRenVec 0 0 0 0)).mp hphys
    have heq_elim : Sum.elim (sampleEquilibriumState ∘ Sum.inl)
        (sampleEquilibriumState ∘ Sum.inr) = sampleEquilibriumState := by
      ext (i | j) <;> rfl
    have hzero_elim : Sum.elim (mkDynVec 0 0 0 0 : DynamicIdx (Fin 1) → ℝ)
        (0 : AlgebraicIdx (Fin 1) (Fin 1) → ℝ) = 0 := by
      ext (((i | i) | (i | i)) | ((i | i) | (b | b)))
      · simpa only [Sum.elim_inl, Pi.zero_apply, dynDelta_def] using dynDelta_mkDynVec 0 0 0 0 i
      · simpa only [Sum.elim_inl, Pi.zero_apply, dynOmega_def] using dynOmega_mkDynVec 0 0 0 0 i
      · simpa only [Sum.elim_inl, Pi.zero_apply, dynEq'_def] using dynEq'_mkDynVec 0 0 0 0 i
      · simpa only [Sum.elim_inl, Pi.zero_apply, dynEd'_def] using dynEd'_mkDynVec 0 0 0 0 i
      · rfl
      · rfl
      · rfl
      · rfl
    rw [heq_elim, hzero_elim] at hcompact
    simp only [Matrix.mulVec_zero, add_zero] at hcompact ⊢
    exact hcompact.symm
  refine ⟨?_, hasDerivAt_const t 0, by simp⟩
  simp only [Pi.zero_apply]
  change HasDerivAt (fun _ : ℝ ↦ compactZ (Fin 1) (Fin 1) *ᵥ sampleEquilibriumState) _ t
  rw [hrhs]
  exact hd

/-- Explicit high-gain parameter `μ > 0` dominating `compactA`, `compactF`, and
`powerNetworkLipschitzMatrix` on `sampleTwoBusNetwork`. -/
noncomputable def samplePowerGainParam : ℝ :=
  ‖compactA sampleTwoBusNetwork‖ + ‖compactF sampleTwoBusNetwork‖ ^ 2 +
    (1 / 2 : ℝ) * ‖powerNetworkLipschitzMatrix sampleTwoBusNetwork sampleOperatingBox‖ ^ 2 + 2

/-- Algebraic multiplier `Y = [0, I_{n_a}]` so `P = I * Z + Z_perpT * Y = I` on `StateIdx`. -/
def samplePowerY : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (StateIdx (Fin 1) (Fin 1)) ℝ :=
  fromCols 0 (1 : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (AlgebraicIdx (Fin 1) (Fin 1)) ℝ)

private lemma samplePowerP_eq_one :
    let D := powerNetworkDescriptorDecomposition (Fin 1) (Fin 1)
    (1 : Matrix (StateIdx (Fin 1) (Fin 1)) (StateIdx (Fin 1) (Fin 1)) ℝ) * D.Z +
      D.perpT * samplePowerY = 1 := by
  intro D
  rw [DescriptorDecomposition.perpT_def]
  have hZ : D.Z = fromBlocks (1 : Matrix (DynamicIdx (Fin 1)) (DynamicIdx (Fin 1)) ℝ) 0 0
      (0 : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (AlgebraicIdx (Fin 1) (Fin 1)) ℝ) := by
    rw [powerNetworkDescriptorDecomposition_Z, compactZ_def]
  have hM : D.M = (1 : Matrix (StateIdx (Fin 1) (Fin 1)) (StateIdx (Fin 1) (Fin 1)) ℝ) :=
    powerNetworkDescriptorDecomposition_M (Fin 1) (Fin 1)
  rw [hZ, hM, Matrix.one_mul, transpose_one, Matrix.one_mul]
  ext (i | j) (i' | j') <;>
    simp [samplePowerY, fromBlocks, fromCols, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- Concrete `IsP2Feasible` certificate on `sampleTwoBusNetwork` and `sampleOperatingBox` with
full-state PMU output `C = 1`, disturbance matrices `B_w = 1`, `D_w = 0`, performance matrix
`Γ = 1`, `X = 1`, `R = samplePowerGainParam • 1`, `Y = samplePowerY`, `ε = 1`,
`γ = 2`, and `κ = 2`. -/
theorem sampleTwoBusNetwork_isP2Feasible :
    let S := StateIdx (Fin 1) (Fin 1)
    IsP2Feasible (powerNetworkDescriptorDecomposition (Fin 1) (Fin 1))
      (compactA sampleTwoBusNetwork) (compactF sampleTwoBusNetwork)
      (1 : Matrix S S ℝ) (1 : Matrix S S ℝ) (0 : Matrix S S ℝ)
      (powerNetworkLipschitzMatrix sampleTwoBusNetwork sampleOperatingBox)
      (1 : Matrix S S ℝ) (1 : Matrix S S ℝ)
      (samplePowerGainParam • (1 : Matrix S S ℝ))
      samplePowerY 1 2 2 := by
  intro S
  let D := powerNetworkDescriptorDecomposition (Fin 1) (Fin 1)
  let A := compactA sampleTwoBusNetwork
  let F := compactF sampleTwoBusNetwork
  let G := powerNetworkLipschitzMatrix sampleTwoBusNetwork sampleOperatingBox
  have hP1_eq : (1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY = 1 := samplePowerP_eq_one
  have hP_unit : IsUnit ((1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY) := by
    rw [hP1_eq]; exact isUnit_one
  have hX_pd : (1 : Matrix S S ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos isSymm_one ?_
    intro v hv
    simp only [star_trivial, one_mulVec]
    rw [← euclideanNorm_sq_eq_dotProduct]
    exact sq_pos_of_pos (euclideanNorm_pos_of_ne_zero hv)
  rw [isP2Feasible_def, isP1Feasible_def]
  refine ⟨⟨hX_pd, zero_lt_one, by norm_num, hP_unit, ?_⟩, by norm_num, ?_⟩
  · have hsymm := observerLMI_isSymm A F (1 : Matrix S S ℝ) (1 : Matrix S S ℝ) (0 : Matrix S S ℝ) G
      (1 : Matrix S S ℝ) ((1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY)
      (samplePowerGainParam • (1 : Matrix S S ℝ)) 1 2
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm.neg ?_
    intro z hz
    simp only [star_trivial]
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos]
    let e : S → ℝ := fun idx ↦ z (Sum.inl (Sum.inl idx))
    let Δf : NonlinIdx (Fin 1) (Fin 1) → ℝ := fun idx ↦ z (Sum.inl (Sum.inr idx))
    let w : S → ℝ := fun idx ↦ z (Sum.inr idx)
    have hz_elim : z = Sum.elim (Sum.elim e Δf) w := by ext ((a | a) | a) <;> rfl
    have hquad := observerNLMI_quadratic_identity A F (1 : Matrix S S ℝ) (1 : Matrix S S ℝ)
      (0 : Matrix S S ℝ) G (1 : Matrix S S ℝ) ((1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY)
      ((((1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY)ᵀ)⁻¹ *
        (samplePowerGainParam • (1 : Matrix S S ℝ))ᵀ) 1 2 e Δf w
    rw [← observerLMI_eq_observerNLMI A F (1 : Matrix S S ℝ) (1 : Matrix S S ℝ) (0 : Matrix S S ℝ) G
      (1 : Matrix S S ℝ) hP_unit (samplePowerGainParam • (1 : Matrix S S ℝ)) 1 2] at hquad
    rw [hz_elim]
    change (Sum.elim (Sum.elim e Δf) w) ⬝ᵥ observerLMI A F 1 1 0 G 1
      ((1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY)
      (samplePowerGainParam • 1) 1 2 *ᵥ (Sum.elim (Sum.elim e Δf) w) < 0
    rw [hquad]
    have hL_simp : ((((1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY)ᵀ)⁻¹ *
        (samplePowerGainParam • (1 : Matrix S S ℝ))ᵀ) = samplePowerGainParam • 1 := by
      rw [hP1_eq, transpose_one, inv_one, Matrix.one_mul, Matrix.transpose_smul, transpose_one]
    rw [hL_simp, hP1_eq]
    simp only [Matrix.mul_one, Matrix.mul_zero, sub_zero, one_mulVec, one_mul]
    have he_dot : ((A - samplePowerGainParam • (1 : Matrix S S ℝ)) *ᵥ e) ⬝ᵥ e =
        (A *ᵥ e) ⬝ᵥ e - samplePowerGainParam * euclideanNorm e ^ 2 := by
      rw [Matrix.sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, euclideanNorm_sq_eq_dotProduct]
    have hAe : (A *ᵥ e) ⬝ᵥ e ≤ ‖A‖ * euclideanNorm e ^ 2 := by
      calc (A *ᵥ e) ⬝ᵥ e ≤ |(A *ᵥ e) ⬝ᵥ e| := le_abs_self _
        _ ≤ euclideanNorm (A *ᵥ e) * euclideanNorm e := abs_dotProduct_le_euclideanNorm _ _
        _ ≤ (‖A‖ * euclideanNorm e) * euclideanNorm e :=
            mul_le_mul_of_nonneg_right (mulVec_euclideanNorm_le A e) (euclideanNorm_nonneg e)
        _ = ‖A‖ * euclideanNorm e ^ 2 := by ring
    have hFe : 2 * ((F *ᵥ Δf) ⬝ᵥ e) ≤
        2 * ‖F‖ ^ 2 * euclideanNorm e ^ 2 + (1 / 2 : ℝ) * euclideanNorm Δf ^ 2 := by
      have hcs : (F *ᵥ Δf) ⬝ᵥ e ≤ ‖F‖ * euclideanNorm Δf * euclideanNorm e := by
        calc (F *ᵥ Δf) ⬝ᵥ e ≤ |(F *ᵥ Δf) ⬝ᵥ e| := le_abs_self _
          _ ≤ euclideanNorm (F *ᵥ Δf) * euclideanNorm e := abs_dotProduct_le_euclideanNorm _ _
          _ ≤ (‖F‖ * euclideanNorm Δf) * euclideanNorm e :=
              mul_le_mul_of_nonneg_right (mulVec_euclideanNorm_le F Δf) (euclideanNorm_nonneg e)
      have hexp : 2 * (‖F‖ * euclideanNorm Δf * euclideanNorm e) =
          2 * ‖F‖ ^ 2 * euclideanNorm e ^ 2 + (1 / 2 : ℝ) * euclideanNorm Δf ^ 2 -
            ((2 : ℝ) * ‖F‖ * euclideanNorm e - euclideanNorm Δf) ^ 2 / 2 := by
        ring
      have hsq2 : 0 ≤ ((2 : ℝ) * ‖F‖ * euclideanNorm e - euclideanNorm Δf) ^ 2 := sq_nonneg _
      linarith
    have hwe : 2 * (w ⬝ᵥ e) ≤ euclideanNorm e ^ 2 + euclideanNorm w ^ 2 := by
      have hcs : w ⬝ᵥ e ≤ euclideanNorm w * euclideanNorm e :=
        (le_abs_self _).trans (abs_dotProduct_le_euclideanNorm w e)
      nlinarith [sq_nonneg (euclideanNorm e - euclideanNorm w)]
    have hGe : euclideanNorm (G *ᵥ e) ^ 2 ≤ ‖G‖ ^ 2 * euclideanNorm e ^ 2 := by
      have hle := mulVec_euclideanNorm_le G e
      nlinarith [euclideanNorm_nonneg (G *ᵥ e), norm_nonneg G, euclideanNorm_nonneg e]
    have hμ_def : samplePowerGainParam =
        ‖A‖ + ‖F‖ ^ 2 + (1 / 2 : ℝ) * ‖G‖ ^ 2 + 2 := rfl
    have hpos_norm : 0 < euclideanNorm z ^ 2 := sq_pos_of_pos (euclideanNorm_pos_of_ne_zero hz)
    have hz_norm : euclideanNorm z ^ 2 =
        euclideanNorm e ^ 2 + euclideanNorm Δf ^ 2 + euclideanNorm w ^ 2 := by
      rw [hz_elim, euclideanNorm_sumElim_sq, euclideanNorm_sumElim_sq]
    rw [hz_norm] at hpos_norm
    rw [add_dotProduct, add_dotProduct, he_dot]
    nlinarith
  · have hZ : D.Z = fromBlocks (1 : Matrix (DynamicIdx (Fin 1)) (DynamicIdx (Fin 1)) ℝ) 0 0
        (0 : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (AlgebraicIdx (Fin 1) (Fin 1)) ℝ) := by
      rw [powerNetworkDescriptorDecomposition_Z, compactZ_def]
    have hZZ : D.Zᵀ * (1 : Matrix S S ℝ) * D.Z =
        fromBlocks (1 : Matrix (DynamicIdx (Fin 1)) (DynamicIdx (Fin 1)) ℝ) 0 0
          (0 : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (AlgebraicIdx (Fin 1) (Fin 1)) ℝ) := by
      rw [Matrix.mul_one, hZ, fromBlocks_transpose, transpose_one, transpose_zero,
        fromBlocks_multiply]
      simp
    rw [hZZ]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · simp [IsHermitian, fromBlocks_transpose]
    · intro v hv
      simp only [star_trivial]
      let u := v ∘ Sum.inl
      let w := v ∘ Sum.inr
      have hv_eq : v = Sum.elim u w := by ext (i | j) <;> rfl
      have hpos : 0 < euclideanNorm v ^ 2 := sq_pos_of_pos (euclideanNorm_pos_of_ne_zero hv)
      have hv_split : euclideanNorm v ^ 2 = euclideanNorm u ^ 2 + euclideanNorm w ^ 2 := by
        conv_lhs => rw [hv_eq, euclideanNorm_sumElim_sq]
      have hfb : fromBlocks (1 : Matrix (DynamicIdx (Fin 1)) (DynamicIdx (Fin 1)) ℝ) 0 0
          (0 : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (AlgebraicIdx (Fin 1) (Fin 1)) ℝ) *ᵥ
            Sum.elim u w = Sum.elim u 0 := by
        rw [fromBlocks_mulVec]
        simp
      have hdot : Sum.elim u w ⬝ᵥ Sum.elim u (0 : AlgebraicIdx (Fin 1) (Fin 1) → ℝ) =
          euclideanNorm u ^ 2 := by
        rw [euclideanNorm_sq_eq_dotProduct]
        simp [dotProduct, Fintype.sum_sum_type]
      have hq : v ⬝ᵥ
          ((2 : ℝ) • (1 : Matrix S S ℝ) -
            fromBlocks (1 : Matrix (DynamicIdx (Fin 1)) (DynamicIdx (Fin 1)) ℝ) 0 0
              (0 : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (AlgebraicIdx (Fin 1) (Fin 1)) ℝ)) *ᵥ
              v =
          euclideanNorm u ^ 2 + 2 * euclideanNorm w ^ 2 := by
        rw [Matrix.sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, ← euclideanNorm_sq_eq_dotProduct, hv_split]
        conv_lhs => rw [hv_eq]
        rw [hfb, hdot]
        ring
      rw [hq]
      rw [hv_split] at hpos
      linarith [sq_nonneg (euclideanNorm w)]

/-- End-to-end instantiation of `powerNetwork_HInfty_observer_isHInftyStable` on
`sampleTwoBusNetwork` and `sampleOperatingBox`. -/
theorem sampleTwoBusNetwork_isHInftyStable :
    let S := StateIdx (Fin 1) (Fin 1)
    let D := powerNetworkDescriptorDecomposition (Fin 1) (Fin 1)
    let P := (1 : Matrix S S ℝ) * D.Z + D.perpT * samplePowerY
    let R := samplePowerGainParam • (1 : Matrix S S ℝ)
    IsHInftyStable (compactZ (Fin 1) (Fin 1)) (compactA sampleTwoBusNetwork)
      (compactF sampleTwoBusNetwork) (1 : Matrix S S ℝ)
      (1 : Matrix S S ℝ) (0 : Matrix S S ℝ)
      (powerNetworkLipschitzMatrix sampleTwoBusNetwork sampleOperatingBox)
      (1 : Matrix S S ℝ) ((Pᵀ)⁻¹ * Rᵀ) 2 := by
  have hP2 := sampleTwoBusNetwork_isP2Feasible
  dsimp only at hP2
  rw [isP2Feasible_def] at hP2
  exact powerNetwork_HInfty_observer_isHInftyStable sampleTwoBusNetwork sampleOperatingBox hP2.1

end PowerNetworkObserverWitness

end Papers.arxiv_2206_07623
