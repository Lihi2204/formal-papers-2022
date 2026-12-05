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

public import «Papers».arxiv_2206_07623.PowerNetworkBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Concrete Two-Bus Power Network Witness and Appendix B Inconsistency Proofs

Concrete 1-generator, 2-bus `PowerNetwork` and `OperatingBox` instance with Lipschitz bound,
rectangular PMU evaluation, physical equilibrium verification, and compiling inconsistency
counterexamples for Appendix B formulas (`arxiv_final.tex` lines 795, 815, 817).

## Main declarations

- `sampleTwoBusNetwork`, `sampleOperatingBox`, `sampleEquilibriumState`, `samplePerturbedState`,
  `sampleTwoBusNetwork_nonlin_ne`, `sampleTwoBusNetwork_lipschitz_witness`,
  `sampleTwoBusNetwork_pmuOutput_eval`, `sampleTwoBusNetwork_equilibrium_phys`.
- `appendixB_Bd_swapped_inconsistent`, `appendixB_Fd_xq'_inconsistent`,
  `appendixB_Bp_positive_PR_inconsistent`: compiling inconsistency witnesses documented in
  `Papers/arxiv-2206.07623/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2206_07623

open Matrix

section PowerNetworkWitness

/-- Concrete 1-generator, 2-bus `PowerNetwork (Fin 1) (Fin 1)` with realistic per-unit parameters
(`M = 4`, `D = 1`, `T'_{d0} = 5`, `T'_{q0} = 1`, `x_d = 1`, `x'_d = 1/4`, `x_q = 4/5`,
`x'_q = 2/5`, series admittance `G = 0`, `B = -2`). -/
noncomputable def sampleTwoBusNetwork : PowerNetwork (Fin 1) (Fin 1) where
  inertia := fun _ ↦ 4
  damping := fun _ ↦ 1
  td0 := fun _ ↦ 5
  tq0 := fun _ ↦ 1
  xd := fun _ ↦ 1
  xd' := fun _ ↦ 1 / 4
  xq := fun _ ↦ 4 / 5
  xq' := fun _ ↦ 2 / 5
  conductance := fun _ _ ↦ 0
  susceptance := fun b₁ b₂ ↦ if b₁ = b₂ then 2 else -2
  hInertia := fun _ ↦ by norm_num
  hTd0 := fun _ ↦ by norm_num
  hTq0 := fun _ ↦ zero_lt_one
  hXd' := fun _ ↦ by norm_num
  hXq := fun _ ↦ by norm_num

/-- Concrete operating box `𝒳_d × 𝒳_a` for `sampleTwoBusNetwork`. -/
noncomputable def sampleOperatingBox : OperatingBox (Fin 1) (Fin 1) where
  deltaMin := fun _ ↦ -1
  deltaMax := fun _ ↦ 1
  omegaMin := fun _ ↦ 1 / 2
  omegaMax := fun _ ↦ 3 / 2
  eqMin := fun _ ↦ 1 / 2
  eqMax := fun _ ↦ 3 / 2
  edMin := fun _ ↦ -1 / 2
  edMax := fun _ ↦ 1 / 2
  vMin := fun _ ↦ 4 / 5
  vMax := fun _ ↦ 6 / 5
  thetaMin := fun _ ↦ -1
  thetaMax := fun _ ↦ 1

/-- Equilibrium state `x*` (`δ = 0`, `ω = 1`, `E'_q = 1`, `E'_d = 0`, `v = 1`, `θ = 0`,
`P_G = 0`, `Q_G = 0`). -/
def sampleEquilibriumState : StateIdx (Fin 1) (Fin 1) → ℝ :=
  Sum.elim
    (mkDynVec (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0))
    (mkAlgVec (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0))

/-- `sampleEquilibriumState` belongs to `sampleOperatingBox`. -/
theorem sampleEquilibriumState_mem_box :
    sampleOperatingBox.mem sampleEquilibriumState := by
  rw [OperatingBox.mem_def]
  refine ⟨fun i ↦ ?_, fun b ↦ ?_⟩
  · simp [sampleEquilibriumState, sampleOperatingBox]
    norm_num
  · simp [sampleEquilibriumState, sampleOperatingBox]
    norm_num

/-- Distinct perturbed operating state (`δ = 1/2`, `P_G = 1/2`, `v = 11/10`) inside
`sampleOperatingBox`. -/
noncomputable def samplePerturbedState : StateIdx (Fin 1) (Fin 1) → ℝ :=
  Sum.elim
    (mkDynVec (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0))
    (mkAlgVec (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 11 / 10) (fun _ ↦ 0))

/-- `samplePerturbedState` belongs to `sampleOperatingBox`. -/
theorem samplePerturbedState_mem_box :
    sampleOperatingBox.mem samplePerturbedState := by
  rw [OperatingBox.mem_def]
  refine ⟨fun i ↦ ?_, fun b ↦ ?_⟩
  · simp [samplePerturbedState, sampleOperatingBox]
    norm_num
  · simp [samplePerturbedState, sampleOperatingBox]
    norm_num

/-- `samplePerturbedState` and `sampleEquilibriumState` are distinct states. -/
theorem samplePerturbedState_ne : samplePerturbedState ≠ sampleEquilibriumState := by
  intro h
  have h0 : algPG (samplePerturbedState ∘ Sum.inr) 0 =
      algPG (sampleEquilibriumState ∘ Sum.inr) 0 := by rw [h]
  have hp : algPG (samplePerturbedState ∘ Sum.inr) 0 = 1 / 2 :=
    algPG_mkAlgVec (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 11 / 10) (fun _ ↦ 0) 0
  have he : algPG (sampleEquilibriumState ∘ Sum.inr) 0 = 0 :=
    algPG_mkAlgVec (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) 0
  rw [hp, he] at h0
  norm_num at h0

/-- The stacked nonlinearity `compactNonlin sampleTwoBusNetwork` takes distinct values at
`samplePerturbedState` and `sampleEquilibriumState`. -/
theorem sampleTwoBusNetwork_nonlin_ne :
    compactNonlin sampleTwoBusNetwork samplePerturbedState ≠
      compactNonlin sampleTwoBusNetwork sampleEquilibriumState := by
  intro h
  have h0 := congrFun h (Sum.inl (Sum.inl 0))
  rw [compactNonlin_def, compactNonlin_def, nonlinFd_def, nonlinFd_def] at h0
  simp only [Sum.elim_inl] at h0
  have hp : algPG (samplePerturbedState ∘ Sum.inr) 0 = 1 / 2 :=
    algPG_mkAlgVec (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 11 / 10) (fun _ ↦ 0) 0
  have he : algPG (sampleEquilibriumState ∘ Sum.inr) 0 = 0 :=
    algPG_mkAlgVec (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) 0
  rw [hp, he] at h0
  norm_num at h0

/-- Non-trivial Lipschitz bound witness on distinct states `samplePerturbedState ≠
sampleEquilibriumState` in `sampleOperatingBox` with nonzero nonlinearity difference. -/
theorem sampleTwoBusNetwork_lipschitz_witness :
    euclideanNorm (compactNonlin sampleTwoBusNetwork samplePerturbedState -
        compactNonlin sampleTwoBusNetwork sampleEquilibriumState) ≤
      euclideanNorm (powerNetworkLipschitzMatrix sampleTwoBusNetwork sampleOperatingBox *ᵥ
        (samplePerturbedState - sampleEquilibriumState)) :=
  powerNetwork_nonlin_lipschitzOn_box sampleTwoBusNetwork sampleOperatingBox
    samplePerturbedState_mem_box sampleEquilibriumState_mem_box

/-- PMU bus selection matrix `s_n = [1, 0]` (PMU placed on generator bus `0`). -/
def samplePmuBusSel : Matrix (Fin 1) (Bus (Fin 1) (Fin 1)) ℝ :=
  fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Rectangular PMU branch selection matrix `S_n = [1, 0] : Matrix (Fin 1) (Fin 2) ℝ` selecting
the forward directed branch out of `2 |ℰ| = 2` directed branches. -/
def samplePmuBranchSel : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ b ↦ if b = 0 then 1 else 0

/-- Directed branch admittance matrix `Y_ft : Matrix (Fin 2) (Bus (Fin 1) (Fin 1)) ℂ` for the
2-bus lossless line (`y = -2 j`). -/
noncomputable def sampleBranchAdmittance : Matrix (Fin 2) (Bus (Fin 1) (Fin 1)) ℂ :=
  Matrix.of fun b j ↦
    if b = 0 then
      match j with
      | Sum.inl _ => -2 * Complex.I
      | Sum.inr _ => 2 * Complex.I
    else
      match j with
      | Sum.inl _ => 2 * Complex.I
      | Sum.inr _ => -2 * Complex.I

/-- Concrete evaluation of `pmuOutputMatrix` on `sampleEquilibriumState` via
`pmuOutputMatrix_mulVec_eq`. -/
theorem sampleTwoBusNetwork_pmuOutput_eval :
    pmuOutputMatrix samplePmuBusSel samplePmuBranchSel sampleBranchAdmittance *ᵥ
        sampleEquilibriumState =
      Sum.elim
        (Sum.elim (samplePmuBusSel *ᵥ fun _ ↦ 1) (samplePmuBusSel *ᵥ fun _ ↦ 0))
        (Sum.elim
          (samplePmuBranchSel *ᵥ fun b ↦
            ((sampleBranchAdmittance *ᵥ fun _ ↦ (1 : ℂ) + Complex.I * (0 : ℂ)) b).re)
          (samplePmuBranchSel *ᵥ fun b ↦
            ((sampleBranchAdmittance *ᵥ fun _ ↦ (1 : ℂ) + Complex.I * (0 : ℂ)) b).im)) :=
  pmuOutputMatrix_mulVec_eq samplePmuBusSel samplePmuBranchSel sampleBranchAdmittance
    (mkDynVec (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)


/-- Physical power-network equilibrium witness (`x*`, `ω₀ = 1`, `ū = [0; 1]`, `q̄ = 0`) satisfying
`IsGeneratorODE`, `IsStatorPowerEq`, and `IsPowerBalanceEq`. -/
theorem sampleTwoBusNetwork_equilibrium_phys :
    IsGeneratorODE sampleTwoBusNetwork (1 : ℝ) (sampleEquilibriumState ∘ Sum.inl)
      (mkDynVec 0 0 0 0) (sampleEquilibriumState ∘ Sum.inr)
      (mkControlVec (fun _ ↦ 0) (fun _ ↦ 1)) ∧
    IsStatorPowerEq sampleTwoBusNetwork (sampleEquilibriumState ∘ Sum.inl)
      (sampleEquilibriumState ∘ Sum.inr) ∧
    IsPowerBalanceEq sampleTwoBusNetwork (sampleEquilibriumState ∘ Sum.inr)
      (mkLoadRenVec 0 0 0 0) := by
  rw [isGeneratorODE_def, isStatorPowerEq_def, isPowerBalanceEq_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simp [sampleTwoBusNetwork, sampleEquilibriumState]
    norm_num
  · simp [sampleTwoBusNetwork, sampleEquilibriumState]
    norm_num
  · rw [activePowerFlow_def, reactivePowerFlow_def]
    fin_cases i
    simp [sampleTwoBusNetwork, sampleEquilibriumState]
  · rw [activePowerFlow_def, reactivePowerFlow_def]
    fin_cases j
    simp [sampleTwoBusNetwork, sampleEquilibriumState]

end PowerNetworkWitness

section AppendixBCounterexamples

/-- Literal Appendix B column-swapped `B_d` matrix (`[[0,0]; [0, 1/M]; [1/T'_{d0}, 0]; [0,0]]`)
conflicts with `IsGeneratorODE` on `sampleTwoBusNetwork` at equilibrium `(u = [0, 1])`. -/
theorem appendixB_Bd_swapped_inconsistent :
    let Bd_lit : Matrix (DynamicIdx (Fin 1)) (ControlIdx (Fin 1)) ℝ :=
      fromRows
        (fromRows (0 : Matrix (Fin 1) (ControlIdx (Fin 1)) ℝ)
          (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (diagonal (fun i ↦ 1 / sampleTwoBusNetwork.inertia i))))
        (fromRows
          (fromCols (diagonal (fun i ↦ 1 / sampleTwoBusNetwork.td0 i))
            (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (0 : Matrix (Fin 1) (ControlIdx (Fin 1)) ℝ))
    let xd := sampleEquilibriumState ∘ Sum.inl
    let xa := sampleEquilibriumState ∘ Sum.inr
    let u := mkControlVec (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
    IsGeneratorODE sampleTwoBusNetwork 1 xd (mkDynVec 0 0 0 0) xa u ∧
    mkDynVec 0 0 0 0 ≠
      stateMatrixAd sampleTwoBusNetwork *ᵥ xd +
        nonlinGainFd sampleTwoBusNetwork *ᵥ nonlinFd xd xa +
        Bd_lit *ᵥ u + (1 : ℝ) • syncSpeedVec sampleTwoBusNetwork := by
  intro Bd_lit xd xa u
  have hode : IsGeneratorODE sampleTwoBusNetwork 1 xd (mkDynVec 0 0 0 0) xa u := by
    rw [isGeneratorODE_def]
    intro i
    simp [sampleTwoBusNetwork, xd, xa, u, sampleEquilibriumState]
    norm_num
  refine ⟨hode, fun heq ↦ ?_⟩
  have hcorr := (generatorODE_iff_dyn_matrix sampleTwoBusNetwork 1 xd (mkDynVec 0 0 0 0) xa u).mp
    hode
  have hdiff : (Bd_lit *ᵥ u) (Sum.inl (Sum.inr 0)) =
      (controlInputBd sampleTwoBusNetwork *ᵥ u) (Sum.inl (Sum.inr 0)) := by
    have h1 := congrFun heq (Sum.inl (Sum.inr 0))
    have h2 := congrFun hcorr (Sum.inl (Sum.inr 0))
    simp only [Pi.add_apply] at h1 h2
    linarith
  rw [controlInputBd_def] at hdiff
  dsimp only [Bd_lit, u] at hdiff
  rw [mkControlVec_def] at hdiff
  simp [sampleTwoBusNetwork, fromRows_apply_inl, fromRows_apply_inr, fromCols,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hdiff

/-- Literal Appendix B `F_{d(4,3)}` matrix with denominator `x'_q * T'_{q0}` instead of
`x_q * T'_{q0}` conflicts with `IsGeneratorODE` on `sampleTwoBusNetwork` whenever
`sin(δ - θ) ≠ 0` (`δ = π / 2, θ = 0, v = 1`). -/
theorem appendixB_Fd_xq'_inconsistent :
    let Fd_lit : Matrix (DynamicIdx (Fin 1)) (NonlinDynIdx (Fin 1)) ℝ :=
      fromRows
        (fromRows
          (0 : Matrix (Fin 1) (NonlinDynIdx (Fin 1)) ℝ)
          (fromCols (-diagonal (fun i ↦ 1 / sampleTwoBusNetwork.inertia i))
            (0 : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)))
        (fromRows
          (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (fromCols (diagonal (fun i ↦
                (sampleTwoBusNetwork.xd i - sampleTwoBusNetwork.xd' i) /
                  (sampleTwoBusNetwork.xd' i * sampleTwoBusNetwork.td0 i)))
              (0 : Matrix (Fin 1) (Fin 1) ℝ)))
          (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
              (diagonal (fun i ↦
                (sampleTwoBusNetwork.xq i - sampleTwoBusNetwork.xq' i) /
                  (sampleTwoBusNetwork.xq' i * sampleTwoBusNetwork.tq0 i))))))
    let xd := mkDynVec (fun _ : Fin 1 ↦ Real.pi / 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    let xd' := mkDynVec (fun _ : Fin 1 ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1 / 2)
    let xa := mkAlgVec (fun _ : Fin 1 ↦ 0) (fun _ ↦ 0) (fun _ : Bus (Fin 1) (Fin 1) ↦ 1)
      (fun _ ↦ 0)
    let u := mkControlVec (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
    IsGeneratorODE sampleTwoBusNetwork 1 xd xd' xa u ∧
    xd' ≠ stateMatrixAd sampleTwoBusNetwork *ᵥ xd + Fd_lit *ᵥ nonlinFd xd xa +
      controlInputBd sampleTwoBusNetwork *ᵥ u + (1 : ℝ) • syncSpeedVec sampleTwoBusNetwork := by
  intro Fd_lit xd xd' xa u
  have hode : IsGeneratorODE sampleTwoBusNetwork 1 xd xd' xa u := by
    rw [isGeneratorODE_def]
    intro i
    simp [sampleTwoBusNetwork, xd, xd', xa, u, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  refine ⟨hode, fun heq ↦ ?_⟩
  have hcorr := (generatorODE_iff_dyn_matrix sampleTwoBusNetwork 1 xd xd' xa u).mp hode
  have hdiff : (Fd_lit *ᵥ nonlinFd xd xa) (Sum.inr (Sum.inr 0)) =
      (nonlinGainFd sampleTwoBusNetwork *ᵥ nonlinFd xd xa) (Sum.inr (Sum.inr 0)) := by
    have h1 := congrFun heq (Sum.inr (Sum.inr 0))
    have h2 := congrFun hcorr (Sum.inr (Sum.inr 0))
    simp only [Pi.add_apply] at h1 h2
    linarith
  rw [nonlinGainFd_def, nonlinFd_def] at hdiff
  dsimp only [Fd_lit] at hdiff
  simp [sampleTwoBusNetwork, xd, xa, Real.sin_pi_div_two,
    fromRows_apply_inr, fromCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hdiff
  norm_num at hdiff

/-- Literal Appendix B binary `{0, 1}` matrix `B_p` (with `+1` instead of `-1` on renewable
injections `(P_R, Q_R)`) conflicts with `IsPowerBalanceEq` on `sampleTwoBusNetwork` whenever
`P_R ≠ 0` (`P_R = 1, P_L = 1, P_G = 0` at `v = 1, θ = 0`). -/
theorem appendixB_Bp_positive_PR_inconsistent :
    let genOneL : Matrix (Fin 1) (Bus (Fin 1) (Fin 1)) ℝ :=
      fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    let loadOneR : Matrix (Fin 1) (Bus (Fin 1) (Fin 1)) ℝ :=
      fromCols 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Bp_lit : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) (LoadRenIdx (Fin 1) (Fin 1)) ℝ :=
      fromRows
        (fromCols (fromBlocks genOneL 0 0 genOneL) (fromBlocks genOneL 0 0 genOneL))
        (fromCols (0 : Matrix (Fin 1 ⊕ Fin 1) (Bus (Fin 1) (Fin 1) ⊕ Bus (Fin 1) (Fin 1)) ℝ)
          (fromBlocks loadOneR 0 0 loadOneR))
    let Ba_lit : Matrix (AlgebraicIdx (Fin 1) (Fin 1)) (LoadRenIdx (Fin 1) (Fin 1)) ℝ :=
      (fromRows (0 : Matrix (Fin 1 ⊕ Fin 1) (LoadRenIdx (Fin 1) (Fin 1)) ℝ) Bp_lit).submatrix
        (algRowEquiv (Fin 1) (Fin 1)) (Equiv.refl _)
    let xd := sampleEquilibriumState ∘ Sum.inl
    let xa := sampleEquilibriumState ∘ Sum.inr
    let q := mkLoadRenVec
      (fun b : Bus (Fin 1) (Fin 1) ↦ match b with | Sum.inl _ => 1 | Sum.inr _ => 0)
      0
      (fun b : Bus (Fin 1) (Fin 1) ↦ match b with | Sum.inl _ => 1 | Sum.inr _ => 0)
      0
    IsStatorPowerEq sampleTwoBusNetwork xd xa ∧
    IsPowerBalanceEq sampleTwoBusNetwork xa q ∧
    (0 : AlgebraicIdx (Fin 1) (Fin 1) → ℝ) ≠
      stateMatrixAa (Fin 1) (Fin 1) *ᵥ xa +
        nonlinGainFa sampleTwoBusNetwork *ᵥ nonlinFa sampleTwoBusNetwork xd xa +
        Ba_lit *ᵥ q := by
  intro genOneL loadOneR Bp_lit Ba_lit xd xa q
  have hst : IsStatorPowerEq sampleTwoBusNetwork xd xa := by
    rw [isStatorPowerEq_def]
    intro i
    simp [sampleTwoBusNetwork, xd, xa, sampleEquilibriumState]
    norm_num
  have hpb : IsPowerBalanceEq sampleTwoBusNetwork xa q := by
    rw [isPowerBalanceEq_def]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [activePowerFlow_def, reactivePowerFlow_def]
      fin_cases i
      simp [sampleTwoBusNetwork, xa, q, sampleEquilibriumState]
    · rw [activePowerFlow_def, reactivePowerFlow_def]
      fin_cases j
      simp [sampleTwoBusNetwork, xa, q, sampleEquilibriumState]
  refine ⟨hst, hpb, fun heq ↦ ?_⟩
  have hcorr := (statorAndPowerBalance_iff_alg_matrix sampleTwoBusNetwork xd xa q).mp ⟨hst, hpb⟩
  have hdiff : (Ba_lit *ᵥ q) (Sum.inr (Sum.inl (Sum.inl 0))) =
      (loadInputBa (Fin 1) (Fin 1) *ᵥ q) (Sum.inr (Sum.inl (Sum.inl 0))) := by
    have h1 := congrFun heq (Sum.inr (Sum.inl (Sum.inl 0)))
    have h2 := congrFun hcorr (Sum.inr (Sum.inl (Sum.inl 0)))
    simp only [Pi.zero_apply, Pi.add_apply] at h1 h2
    linarith
  rw [loadInputBa_def, rawLoadInputBa_def, rawLoadSelectionBp_def] at hdiff
  dsimp only [Ba_lit, Bp_lit, genOneL, loadOneR, q] at hdiff
  rw [mkLoadRenVec_def] at hdiff
  simp [Matrix.submatrix_apply, algRowEquiv_inr_inl_inl,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, fromBlocks, fromCols,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hdiff

end AppendixBCounterexamples

end Papers.arxiv_2206_07623
