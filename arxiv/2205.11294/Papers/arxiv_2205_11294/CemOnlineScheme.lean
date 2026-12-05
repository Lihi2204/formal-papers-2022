module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemMultiscaleBasis
public import Papers.arxiv_2205_11294.PicardConvergence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Online CEM-GMsFEM Picard Scheme, Initial Projection, and Single/Steady Reductions

Formalizes the online CEM-GMsFEM algorithm (`arXiv:2205.11294v1`, Section 4.4 )
under standard Lean axioms:

- Discrete CEM subspace inheritance `W_ms ≤ multiContinuumQ1Submodule N G_h`, inverse bounds, and
  end-to-end Picard contraction and Brouwer backward-Euler existence on `multiscaleSubmodule` and
  discrete CEM subspaces.
- Initial CEM projection `\eqref{pms0}` (coupled Galerkin form `IsInitialCemProjection` and literal
  componentwise form `IsInitialCemProjectionComponentwise`) and Lax--Milgram unique solvability.
- Online linearized Picard step `\eqref{ongmspicard}` (`IsCemPicardStep` and
  `IsCemPicardStepComponentwise`), halted time-stepping trajectories `\eqref{predatacem}`
  (`IsCemOnlineTrajectory`, repaired from the literal `\eqref{predatacem}` step-1 reset
  `IsLiteralPredatacemTrajectory`), exact backward-Euler CEM trajectories
  (`IsCemBackwardEulerTrajectory`), and trajectory existence theorems.
- Single-continuum ($N = 1$) and steady-state reductions (`Remark \ref{cemgen}`), including
  Lax--Milgram steady Picard solvability and Brouwer steady CEM Galerkin existence.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 4.4 (, lines 1061--1104): `\eqref{pms0}`, `\eqref{ongmspicard}`,
  `\eqref{predatacem}`, and Remark `\ref{cemgen}`.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): (1) `\eqref{pms0}` (`line 1068`)
  and `\eqref{ongmspicard}` (`line 1080`) test componentwise per continuum $i$ on the coupled
  multiscale space $\mathbf{V}_{\mathrm{ms}}$ rather than summing over $i = 1, \dots, N$ (repaired
  by `IsInitialCemProjection` and `IsCemPicardStep`, and witnessed by genuine-carrier
  counterexamples in `Papers/arxiv_2205_11294/CemOnlineCounterexamples.lean`); (2)
  `\eqref{predatacem}` (`line 1085`) contains the subscript typo $\mathbf{p}_{\mathrm{ms}, s+1} =
  \mathbf{p}_{\mathrm{ms}, 1}^\alpha$ resetting every step to step $1$ instead of
  $\mathbf{p}_{\mathrm{ms}, s+1}^\alpha$ (repaired in `IsCemOnlineTrajectory`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Discrete CEM Subspaces, `multiscaleSubmodule` Steps, and Inverse Bounds -/

section DiscreteCemSubspaces

variable {d N : ℕ} {a b : Fin d → ℝ}

/-- Any submodule `W_ms ≤ multiContinuumQ1Submodule N G_h` inherits the uniform
$W^{1,\infty}$-to-$L^2$ inverse value and weak-gradient bounds. -/
theorem exists_ae_le_mul_l2_norm_of_le_q1 (G_h : CartesianBoxGrid d a b)
    (W_ms : Submodule ℝ (MultiContinuumSpace N (FiniteElement.openBox a b)))
    (hle : W_ms ≤ multiContinuumQ1Submodule N G_h) :
    ∃ K_val ≥ (0 : ℝ), ∃ K_grad ≥ (0 : ℝ), ∀ w : W_ms, ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.1 i).1 x| ≤
            K_val * ‖multiContinuumValueL N (FiniteElement.openBox a b) w.1‖ ∧
          ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤
            K_grad * ‖multiContinuumValueL N (FiniteElement.openBox a b) w.1‖ := by
  obtain ⟨Kv, hKv, Kg, hKg, hq1⟩ := exists_q1_ae_le_mul_l2_norm (N := N) G_h
  exact ⟨Kv, hKv, Kg, hKg, fun w i ↦ hq1 ⟨w.1, hle w.2⟩ i⟩

/-- Brouwer backward-Euler existence on `multiscaleSubmodule` under `IsSymmetricExchange Q`. -/
theorem exists_isSubspaceBackwardEulerStep_multiscale_of_symmetric
    {B : ℕ} (hd : 0 < d) (hB : 0 < B)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) {weights : Fin B → ℝ}
    (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
    {φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)}
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (m : ℕ) (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    {τ : ℝ} (hτ : 0 < τ) (p_prev : MultiContinuumSpace N (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    ∃ p_sol : multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m,
      IsSubspaceBackwardEulerStep (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m)
        κ Q τ p_prev f_curr p_sol :=
  exists_isSubspaceBackwardEulerStep_of_symmetric
    (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m) hκ hQ hQ_symm hκ_cont hQ_cont
    hτ p_prev f_curr

/-- Brouwer backward-Euler existence on `multiscaleSubmodule` for a general (possibly asymmetric)
auxiliary basis construction when $1 \le N$ and $\tau$ satisfies the Gårding small-step bound. -/
theorem exists_isSubspaceBackwardEulerStep_multiscale_of_asymmetric
    {B : ℕ} (hd : 0 < d) (hB : 0 < B)
    {κ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min₀ κ_max₀ : ℝ}
    {Q₀ : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min₀ β_max₀ : ℝ}
    (hκ₀ : IsConductivityFamily κ₀ κ_min₀ κ_max₀) (hQ₀ : IsExchangeFamily Q₀ β_min₀ β_max₀)
    (hQ₀_symm : IsSymmetricExchange Q₀) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) {weights : Fin B → ℝ}
    (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
    {φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)}
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ₀ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (m : ℕ) {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) (hN : 1 ≤ N)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    {τ : ℝ} (hτ : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹)
    (p_prev : MultiContinuumSpace N (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    ∃ p_sol : multiscaleSubmodule hd hB hκ₀ hQ₀ hQ₀_symm G samples hw hortho m,
      IsSubspaceBackwardEulerStep
        (multiscaleSubmodule hd hB hκ₀ hQ₀ hQ₀_symm G samples hw hortho m)
        κ Q τ p_prev f_curr p_sol :=
  exists_isSubspaceBackwardEulerStep_of_asymmetric
    (multiscaleSubmodule hd hB hκ₀ hQ₀ hQ₀_symm G samples hw hortho m)
    hκ hQ hN hκ_cont hQ_cont hτ p_prev f_curr

/-- End-to-end nonlinear backward-Euler existence, uniqueness, and geometric $[L^2]^N$/$[H^1_0]^N$
Picard convergence on any discrete CEM subspace `W_ms ≤ multiContinuumQ1Submodule N G_h` under
`IsSymmetricExchange Q`. -/
theorem existsUnique_discreteCem_backwardEuler_picard_of_symmetric
    (G_h : CartesianBoxGrid d a b)
    (W_ms : Submodule ℝ (MultiContinuumSpace N (FiniteElement.openBox a b)))
    (hle : W_ms ≤ multiContinuumQ1Submodule N G_h)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    let : FiniteDimensional ℝ W_ms := Submodule.finiteDimensional_of_le hle
    let : CompleteSpace W_ms := (Submodule.isClosed_of_finiteDimensional W_ms).completeSpace_coe
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ < τ_max →
      let hcoerc := isCoercive_picardStepForm_of_symmetric hκ hQ hQ_symm
        (FiniteElement.openBox a b) hτ
      let lam := picardContractionRate C_lip 0 τ
      lam < 1 ∧ (∃! p_sol : W_ms, IsSubspaceBackwardEulerStep W_ms κ Q τ p_prev f_curr p_sol) ∧
        ∀ p_sol : W_ms, IsSubspaceBackwardEulerStep W_ms κ Q τ p_prev f_curr p_sol →
          ∀ p₀ : W_ms,
            (∀ n : ℕ, ‖multiContinuumValueL N (FiniteElement.openBox a b)
                ((picardIterates W_ms hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W_ms) :
                  MultiContinuumSpace N (FiniteElement.openBox a b))‖ ≤
              lam ^ n * ‖multiContinuumValueL N (FiniteElement.openBox a b)
                ((p₀ - p_sol : W_ms) :
                  MultiContinuumSpace N (FiniteElement.openBox a b))‖) ∧
            Filter.Tendsto (picardIterates W_ms hκ hQ τ hcoerc p_prev f_curr p₀)
              Filter.atTop (nhds p_sol) := by
  let : FiniteDimensional ℝ W_ms := Submodule.finiteDimensional_of_le hle
  let : CompleteSpace W_ms := (Submodule.isClosed_of_finiteDimensional W_ms).completeSpace_coe
  exact existsUnique_subspace_backwardEuler_picard_of_symmetric (FiniteElement.openBox a b) W_ms
    hκ hκ_lip hQ hQ_symm hQ_lip p_prev f_curr (exists_ae_le_mul_l2_norm_of_le_q1 G_h W_ms hle)
    fun hτ ↦ exists_isSubspaceBackwardEulerStep_of_symmetric W_ms hκ hQ hQ_symm
      hκ_lip.continuous_in_state hQ_lip.continuous_in_state hτ p_prev f_curr

private theorem existsUnique_subspace_picard_of_asymmetric_guarded
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin d))) (W : Submodule ℝ (MultiContinuumSpace N Ω₀))
    [CompleteSpace W] (hN : 1 ≤ N)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N Ω₀) (f_curr : MultiContinuumL2 N Ω₀)
    (hq1 : ∃ K_val ≥ (0 : ℝ), ∃ K_grad ≥ (0 : ℝ), ∀ w : W, ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value (w.1 i).1 x| ≤ K_val * ‖multiContinuumValueL N Ω₀ w.1‖ ∧
          ‖TauCeti.W1p.gradient (w.1 i).1 x‖ ≤ K_grad * ‖multiContinuumValueL N Ω₀ w.1‖)
    (hex : ∀ {τ : ℝ}, ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹ →
      ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) :
    let C_β := 2 * ((N : ℝ) - 1) * β_max
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ hτ_asym : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹,
        let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ hQ hN Ω₀ hτ_asym
        let lam := picardContractionRate C_lip C_β τ
        C_β < τ⁻¹ ∧ lam < 1 ∧
          (∃! p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol) ∧
          ∀ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol →
            ∀ p₀ : W,
              (∀ n : ℕ, ‖multiContinuumValueL N Ω₀
                  ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W) :
                    MultiContinuumSpace N Ω₀)‖ ≤
                lam ^ n * ‖multiContinuumValueL N Ω₀
                  ((p₀ - p_sol : W) : MultiContinuumSpace N Ω₀)‖) ∧
              Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
                Filter.atTop (nhds p_sol) := by
  intro C_β
  let i0 : Fin N := ⟨0, hN⟩
  have hβ_le : β_min ≤ β_max := (hQ.bounds i0 i0 0 0 0).1.trans (hQ.bounds i0 i0 0 0 0).2
  have hβ_max : 0 < β_max := hQ.pos.trans_le hβ_le
  have hN0 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  have hC_β : 0 ≤ C_β := mul_nonneg (mul_nonneg zero_le_two hN0) hβ_max.le
  have hpos : 0 < C_β + 1 := by linarith only [hC_β]
  rcases existsUnique_subspace_backwardEuler_picard_of_asymmetric Ω₀ W
      hN hκ hκ_lip hQ hQ_lip p_prev f_curr hq1 hex with
    ⟨C_lip, hC_lip, τ_max, hτ_max, hres⟩
  refine ⟨C_lip, hC_lip, min τ_max (C_β + 1)⁻¹, lt_min hτ_max (inv_pos.mpr hpos),
    fun {τ} hτ hτ_lt ↦ ?_⟩
  have hC_β_inv : C_β + 1 < τ⁻¹ :=
    (lt_inv_comm₀ hτ hpos).mp (lt_of_lt_of_le hτ_lt (min_le_right _ _))
  have hC_β_lt : C_β < τ⁻¹ := by linarith only [hC_β_inv]
  exact (hres hτ (lt_of_lt_of_le hτ_lt (min_le_left _ _))).elim fun hτ_asym hrest ↦
    ⟨hτ_asym, by dsimp only [C_β] at hC_β_lt ⊢; exact hC_β_lt, hrest.1, hrest.2.1, hrest.2.2⟩

/-- End-to-end nonlinear backward-Euler existence, uniqueness, and geometric $[L^2]^N$/$[H^1_0]^N$
Picard convergence on any discrete CEM subspace `W_ms ≤ multiContinuumQ1Submodule N G_h` under
general (possibly asymmetric) `IsExchangeFamily Q` for $1 \le N$. -/
theorem existsUnique_discreteCem_backwardEuler_picard_of_asymmetric
    (G_h : CartesianBoxGrid d a b)
    (W_ms : Submodule ℝ (MultiContinuumSpace N (FiniteElement.openBox a b)))
    (hle : W_ms ≤ multiContinuumQ1Submodule N G_h) (hN : 1 ≤ N)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q)
    (p_prev : MultiContinuumSpace N (FiniteElement.openBox a b))
    (f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    let : FiniteDimensional ℝ W_ms := Submodule.finiteDimensional_of_le hle
    let : CompleteSpace W_ms := (Submodule.isClosed_of_finiteDimensional W_ms).completeSpace_coe
    let C_β := 2 * ((N : ℝ) - 1) * β_max
    ∃ C_lip ≥ (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ {τ : ℝ}, 0 < τ → τ < τ_max →
      ∃ hτ_asym : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹,
        let hcoerc := isCoercive_picardStepForm_of_asymmetric hκ hQ hN
          (FiniteElement.openBox a b) hτ_asym
        let lam := picardContractionRate C_lip C_β τ
        C_β < τ⁻¹ ∧ lam < 1 ∧
          (∃! p_sol : W_ms, IsSubspaceBackwardEulerStep W_ms κ Q τ p_prev f_curr p_sol) ∧
          ∀ p_sol : W_ms, IsSubspaceBackwardEulerStep W_ms κ Q τ p_prev f_curr p_sol →
            ∀ p₀ : W_ms,
              (∀ n : ℕ, ‖multiContinuumValueL N (FiniteElement.openBox a b)
                  ((picardIterates W_ms hκ hQ τ hcoerc p_prev f_curr p₀ n - p_sol : W_ms) :
                    MultiContinuumSpace N (FiniteElement.openBox a b))‖ ≤
                lam ^ n * ‖multiContinuumValueL N (FiniteElement.openBox a b)
                  ((p₀ - p_sol : W_ms) :
                    MultiContinuumSpace N (FiniteElement.openBox a b))‖) ∧
              Filter.Tendsto (picardIterates W_ms hκ hQ τ hcoerc p_prev f_curr p₀)
                Filter.atTop (nhds p_sol) := by
  let : FiniteDimensional ℝ W_ms := Submodule.finiteDimensional_of_le hle
  let : CompleteSpace W_ms := (Submodule.isClosed_of_finiteDimensional W_ms).completeSpace_coe
  exact existsUnique_subspace_picard_of_asymmetric_guarded (FiniteElement.openBox a b) W_ms
    hN hκ hκ_lip hQ hQ_lip p_prev f_curr (exists_ae_le_mul_l2_norm_of_le_q1 G_h W_ms hle)
    fun hτ_asym ↦ exists_isSubspaceBackwardEulerStep_of_asymmetric W_ms hκ hQ hN
      hκ_lip.continuous_in_state hQ_lip.continuous_in_state hτ_asym p_prev f_curr

end DiscreteCemSubspaces

section AbstractSubspaceLaxMilgram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E)

private def subspaceBilSol [CompleteSpace W] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B)
    (ℓ : StrongDual ℝ E) : W :=
  (isCoercive_bilinearComp_subtypeL hB W).solutionOfFunctional (ℓ.comp W.subtypeL)

private theorem apply_subspaceBilSol [CompleteSpace W] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ E) (v : W) :
    B (subspaceBilSol W hB ℓ : E) (v : E) = ℓ (v : E) :=
  (isCoercive_bilinearComp_subtypeL hB W).apply_solutionOfFunctional_eq (ℓ.comp W.subtypeL) v

private theorem existsUnique_subspaceBil [CompleteSpace W] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ E) :
    ∃! p : W, ∀ v : W, B (p : E) (v : E) = ℓ (v : E) :=
  (isCoercive_bilinearComp_subtypeL hB W).existsUnique_forall_eq (ℓ.comp W.subtypeL)

private theorem norm_subspaceBilSol_le [CompleteSpace W] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ E) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ p : E, α * ‖p‖ ^ 2 ≤ B p p) :
    ‖subspaceBilSol W hB ℓ‖ ≤ ‖ℓ‖ / α := by
  let p : W := subspaceBilSol W hB ℓ
  by_cases hp0 : ‖p‖ = 0
  · rw [hp0]; exact div_nonneg (norm_nonneg _) hα.le
  · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
    have h1 : α * ‖p‖ ^ 2 ≤ ℓ (p : E) := by simpa [p, apply_subspaceBilSol] using hbound (p : E)
    have h2 : ℓ (p : E) ≤ ‖ℓ‖ * ‖p‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm (p : E))
    have hle : α * ‖p‖ ≤ ‖ℓ‖ := by nlinarith [h1, h2, hp_pos]
    rwa [le_div_iff₀ hα, mul_comm]

private theorem continuous_subspaceBilSol [FiniteDimensional ℝ W]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) (hbound : ∀ u p : E, α * ‖p‖ ^ 2 ≤ B u p p)
    (hcont : ∀ p v : E, Continuous (fun u : W ↦ B (u : E) p v))
    (hcoerc : ∀ u : E, IsCoercive (B u)) (ℓ : StrongDual ℝ E) :
    Continuous (fun u : W ↦ subspaceBilSol W (hcoerc (u : E)) ℓ) := by
  let G (u : W) : W := subspaceBilSol W (hcoerc (u : E)) ℓ
  let b := Module.finBasis ℝ W
  let cL (m : Fin (Module.finrank ℝ W)) : W →L[ℝ] ℝ := (b.coord m).toContinuousLinearMap
  rw [continuous_iff_continuousAt]; intro u₀
  let err (u : W) : ℝ := ∑ m : Fin (Module.finrank ℝ W),
    ‖cL m‖ * |B (u₀ : E) (G u₀ : E) (b m : E) - B (u : E) (G u₀ : E) (b m : E)|
  have herr_bound (u : W) : dist (G u) (G u₀) ≤ α⁻¹ * err u := by
    rw [dist_eq_norm]; let e : W := G u - G u₀
    by_cases he0 : ‖e‖ = 0
    · rw [he0]; exact mul_nonneg (inv_nonneg.mpr hα.le)
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg (cL m)) (abs_nonneg _))
    · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
      have hco : α * ‖e‖ ^ 2 ≤ B (u : E) (e : E) (e : E) := by simpa using hbound (u : E) (e : E)
      let diffL : W →L[ℝ] ℝ := (B (u₀ : E) (G u₀ : E) - B (u : E) (G u₀ : E)).comp W.subtypeL
      have hsub_eq : B (u : E) (e : E) (e : E) = diffL e := by
        simp only [e, diffL, Submodule.coe_sub, map_sub, sub_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, G, apply_subspaceBilSol]
      have hsum : diffL e = ∑ m : Fin (Module.finrank ℝ W), b.repr e m * diffL (b m) := by
        conv_lhs => rw [← b.sum_repr e]
        rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ map_smul diffL _ _
      have hdiff_le : diffL e ≤ err u * ‖e‖ := by
        rw [hsum, Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
        have hc : |b.repr e m| ≤ ‖cL m‖ * ‖e‖ := by
          simpa [cL, Real.norm_eq_abs] using (cL m).le_opNorm e
        exact ((le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _)))).trans_eq
          (by change _ = ‖cL m‖ * |diffL (b m)| * ‖e‖; ring)
      have hle : α * ‖e‖ ≤ err u := by nlinarith [hco, hsub_eq, hdiff_le, he_pos]
      exact (inv_mul_cancel_left₀ hα.ne' ‖e‖).symm.trans_le
        (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le))
  have hcont_err : Continuous err := continuous_finsetSum _ fun m _ ↦
    continuous_const.mul ((continuous_const.sub (hcont (G u₀ : E) (b m : E))).abs)
  have htend : Filter.Tendsto (fun u : W ↦ α⁻¹ * err u) (nhds u₀) (nhds 0) := by
    have h0 : α⁻¹ * err u₀ = 0 := by simp [err]
    rw [← h0]; exact (continuous_const.mul hcont_err).continuousAt
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) herr_bound htend)

private theorem exists_subspaceBil_fixedPoint [FiniteDimensional ℝ W]
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ u p : E, α * ‖p‖ ^ 2 ≤ B u p p)
    (hcont : ∀ p v : E, Continuous (fun u : W ↦ B (u : E) p v))
    (ℓ : StrongDual ℝ E) : ∃ p : W, ∀ v : W, B (p : E) (p : E) (v : E) = ℓ (v : E) := by
  have hcoerc : ∀ u : E, IsCoercive (B u) := fun u ↦ ⟨α, hα, fun p ↦ by
    rw [mul_assoc, ← sq]; exact hbound u p⟩
  let G (u : W) : W := subspaceBilSol W (hcoerc (u : E)) ℓ
  let R : ℝ := ‖ℓ‖ / α
  have hmaps : MapsTo G (Metric.closedBall (0 : W) R) (Metric.closedBall (0 : W) R) := fun u _ ↦
    mem_closedBall_zero_iff.mpr (norm_subspaceBilSol_le W (hcoerc (u : E)) ℓ hα (hbound _))
  have hGc : Continuous G := continuous_subspaceBilSol W hα hbound hcont hcoerc ℓ
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : W) (div_nonneg (norm_nonneg _) hα.le)
    ⟨hmaps.restrict G _ _, hGc.continuousOn.mapsToRestrict hmaps⟩
  exact ⟨(y : W), fun v ↦ (congrArg (fun q : W ↦ B (y.1 : E) (q : E) (v : E))
    (congrArg Subtype.val hy)).symm.trans (apply_subspaceBilSol W (hcoerc (y.1 : E)) ℓ v)⟩

end AbstractSubspaceLaxMilgram

/-! ### 2. Initial CEM Projection (`\eqref{pms0}`) -/

section InitialProjection

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

private lemma cem_integrableOn_exchange
    (hQ : IsExchangeFamily Q β_min β_max) (i l : Fin N)
    (u p : MultiContinuumSpace N Ω) (v_i : RichardsSpace Ω) :
    IntegrableOn
      (fun x ↦ Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) *
        (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
        TauCeti.W1p.value v_i.1 x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  refine (integrable_richardsExchangeIntegrand hQ Ω i l u
    (TauCeti.W1p.value (p i).1 - TauCeti.W1p.value (p l).1) (TauCeti.W1p.value v_i.1)).congr ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (p i).1)
    (TauCeti.W1p.value (p l).1)] with x hx
  rw [hx, Pi.sub_apply]

/-- Repaired coupled Galerkin initial CEM projection (`\eqref{pms0}` summed over $i = 1,\dots,N$):
$a_Q(\mathbf{p}_{h,0} - \mathbf{p}_{\mathrm{ms},0}, \mathbf{v}; \mathbf{p}_{h,0}) = 0$ for all
$\mathbf{v} \in W$. -/
def IsInitialCemProjection (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (p_h0 : MultiContinuumSpace N Ω) (p_ms0 : W) : Prop :=
  ∀ v ∈ W,
    (∀ i : Fin N,
      IntegrableOn
          (fun x ↦ κ i x (TauCeti.W1p.value (p_h0 i).1 x) *
            ⟪TauCeti.W1p.gradient (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i).1 x,
              TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
        ∀ l : Fin N, IntegrableOn
          (fun x ↦ Q i l x (TauCeti.W1p.value (p_h0 i).1 x) (TauCeti.W1p.value (p_h0 l).1 x) *
            (TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) i).1 x -
              TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) l).1 x) *
            TauCeti.W1p.value (v i).1 x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
    ∑ i : Fin N,
      (richardsDiffusionIntegral κ Ω i (p_h0 i) (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i)
          (v i) +
        richardsExchangeIntegral Q Ω i p_h0 (p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) (v i)) = 0

/-- Definitional characterization of `IsInitialCemProjection`. -/
@[grind =]
theorem isInitialCemProjection_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)}
    {p_h0 : MultiContinuumSpace N Ω} {p_ms0 : W} :
    IsInitialCemProjection W κ Q p_h0 p_ms0 ↔
      ∀ v ∈ W,
        (∀ i : Fin N,
          IntegrableOn
              (fun x ↦ κ i x (TauCeti.W1p.value (p_h0 i).1 x) *
                ⟪TauCeti.W1p.gradient (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i).1 x,
                  TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
            ∀ l : Fin N, IntegrableOn
              (fun x ↦ Q i l x (TauCeti.W1p.value (p_h0 i).1 x) (TauCeti.W1p.value (p_h0 l).1 x) *
                (TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) i).1 x -
                  TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) l).1 x) *
                TauCeti.W1p.value (v i).1 x)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
        ∑ i : Fin N,
          (richardsDiffusionIntegral κ Ω i (p_h0 i)
              (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i) (v i) +
            richardsExchangeIntegral Q Ω i p_h0 (p_h0 - (p_ms0 : MultiContinuumSpace N Ω))
              (v i)) = 0 := by
  rfl

private lemma coupledRichardsForm_sub_left {d N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (u p q v : MultiContinuumSpace N Ω) :
    coupledRichardsForm hκ hQ Ω u (p - q) v =
      coupledRichardsForm hκ hQ Ω u p v - coupledRichardsForm hκ hQ Ω u q v :=
  (congrArg (fun f : MultiContinuumSpace N Ω →L[ℝ] ℝ ↦ f v)
    ((coupledRichardsForm hκ hQ Ω u).map_sub p q)).trans (sub_apply _ _ v)

/-- Characterization of `IsInitialCemProjection` via `coupledRichardsForm`. -/
theorem isInitialCemProjection_iff_coupledRichardsForm
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (p_h0 : MultiContinuumSpace N Ω) (p_ms0 : W) :
    IsInitialCemProjection W κ Q p_h0 p_ms0 ↔
      ∀ v : W, coupledRichardsForm hκ hQ Ω p_h0 ↑p_ms0 ↑v =
        coupledRichardsForm hκ hQ Ω p_h0 p_h0 ↑v := by
  have hdiff (v : MultiContinuumSpace N Ω) :
      coupledRichardsForm hκ hQ Ω p_h0 p_h0 v - coupledRichardsForm hκ hQ Ω p_h0 ↑p_ms0 v =
        ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i (p_h0 i)
            (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i) (v i) +
          richardsExchangeIntegral Q Ω i p_h0 (p_h0 - ↑p_ms0) (v i)) := by
    rw [← coupledRichardsForm_sub_left, coupledRichardsForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply]
  rw [isInitialCemProjection_iff]
  exact ⟨fun h v ↦ (sub_eq_zero.mp ((hdiff v.1).trans (h v.1 v.2).2)).symm,
    fun h v hv ↦ ⟨fun i ↦ ⟨integrable_richardsDiffusionIntegrand hκ Ω i (p_h0 i) _ (v i),
        fun l ↦ cem_integrableOn_exchange hQ i l p_h0 (p_h0 - ↑p_ms0) (v i)⟩,
      (hdiff v).symm.trans (sub_eq_zero.mpr (h ⟨v, hv⟩).symm)⟩⟩

/-- Literal componentwise initial CEM projection `\eqref{pms0}` testing each continuum $i$
separately on $\mathbf{v} \in W$ (overdetermined on coupled $\mathbf{V}_{\mathrm{ms}}$ for
$N \ge 2$). -/
def IsInitialCemProjectionComponentwise (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (p_h0 : MultiContinuumSpace N Ω) (p_ms0 : W) : Prop :=
  ∀ i : Fin N, ∀ v ∈ W,
    IntegrableOn
        (fun x ↦ κ i x (TauCeti.W1p.value (p_h0 i).1 x) *
          ⟪TauCeti.W1p.gradient (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i).1 x,
            TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (∀ l : Fin N, IntegrableOn
        (fun x ↦ Q i l x (TauCeti.W1p.value (p_h0 i).1 x) (TauCeti.W1p.value (p_h0 l).1 x) *
          (TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) i).1 x -
            TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) l).1 x) *
          TauCeti.W1p.value (v i).1 x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
      richardsDiffusionIntegral κ Ω i (p_h0 i) (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i)
          (v i) +
        richardsExchangeIntegral Q Ω i p_h0 (p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) (v i) = 0

/-- Definitional characterization of `IsInitialCemProjectionComponentwise`. -/
@[grind =]
theorem isInitialCemProjectionComponentwise_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)}
    {p_h0 : MultiContinuumSpace N Ω} {p_ms0 : W} :
    IsInitialCemProjectionComponentwise W κ Q p_h0 p_ms0 ↔
      ∀ i : Fin N, ∀ v ∈ W,
        IntegrableOn
            (fun x ↦ κ i x (TauCeti.W1p.value (p_h0 i).1 x) *
              ⟪TauCeti.W1p.gradient (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i).1 x,
                TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          (∀ l : Fin N, IntegrableOn
            (fun x ↦ Q i l x (TauCeti.W1p.value (p_h0 i).1 x) (TauCeti.W1p.value (p_h0 l).1 x) *
              (TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) i).1 x -
                TauCeti.W1p.value ((p_h0 - (p_ms0 : MultiContinuumSpace N Ω)) l).1 x) *
              TauCeti.W1p.value (v i).1 x)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
          richardsDiffusionIntegral κ Ω i (p_h0 i)
              (p_h0 i - (p_ms0 : MultiContinuumSpace N Ω) i) (v i) +
            richardsExchangeIntegral Q Ω i p_h0 (p_h0 - (p_ms0 : MultiContinuumSpace N Ω))
              (v i) = 0 := by
  rfl

/-- Every literal componentwise initial projection satisfies the coupled Galerkin projection. -/
theorem IsInitialCemProjectionComponentwise.isInitialCemProjection
    {W : Submodule ℝ (MultiContinuumSpace N Ω)} {p_h0 : MultiContinuumSpace N Ω} {p_ms0 : W}
    (h : IsInitialCemProjectionComponentwise W κ Q p_h0 p_ms0) :
    IsInitialCemProjection W κ Q p_h0 p_ms0 :=
  fun v hv ↦ ⟨fun i ↦ ⟨(isInitialCemProjectionComponentwise_iff.mp h i v hv).1,
      (isInitialCemProjectionComponentwise_iff.mp h i v hv).2.1⟩,
    Finset.sum_eq_zero fun i _ ↦ (isInitialCemProjectionComponentwise_iff.mp h i v hv).2.2⟩

/-- Unique solvability of the coupled initial CEM projection `IsInitialCemProjection` on any
complete subspace `W` whenever `coupledRichardsForm hκ hQ Ω p_h0` is coercive. -/
theorem existsUnique_initialCemProjection (W : Submodule ℝ (MultiContinuumSpace N Ω))
    [CompleteSpace W] (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (p_h0 : MultiContinuumSpace N Ω)
    (hcoerc : IsCoercive (coupledRichardsForm hκ hQ Ω p_h0)) :
    ∃! p_ms0 : W, IsInitialCemProjection W κ Q p_h0 p_ms0 := by
  let _ : InnerProductSpace ℝ (MultiContinuumSpace N Ω) := inferInstance
  simp_rw [isInitialCemProjection_iff_coupledRichardsForm W hκ hQ p_h0]
  exact existsUnique_subspaceBil W hcoerc (coupledRichardsForm hκ hQ Ω p_h0 p_h0)

/-- Unconditional unique solvability of `IsInitialCemProjection` on any complete subspace `W` under
`IsSymmetricExchange Q` on bounded open domains ($d > 0$). -/
theorem existsUnique_initialCemProjection_of_symmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (p_h0 : MultiContinuumSpace N Ω) :
    ∃! p_ms0 : W, IsInitialCemProjection W κ Q p_h0 p_ms0 :=
  existsUnique_initialCemProjection W hκ hQ p_h0
    (isCoercive_coupledRichardsForm hκ hQ hQ_symm hd hΩ p_h0)

/-- Unique solvability of the initial CEM projection on `multiscaleSubmodule` applied to
`p_h0 = (fineGridL2Proj N G_h p₀).1`. -/
theorem existsUnique_initialCemProjection_multiscale {B : ℕ} {a b : Fin d → ℝ}
    (hd : 0 < d) (hB : 0 < B)
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (G G_h : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) {weights : Fin B → ℝ}
    (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
    {φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)}
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (m : ℕ) (p₀ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    ∃! p_ms0 : multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m,
      IsInitialCemProjection (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m)
        κ Q (fineGridL2Proj N G_h (multiContinuumValueL N (FiniteElement.openBox a b) p₀)) p_ms0 :=
  existsUnique_initialCemProjection_of_symmetric
    (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m) hκ hQ hQ_symm hd
    (FiniteElement.isBounded_openBox a b) _

end InitialProjection

/-! ### 3. Online CEM Picard Step (`\eqref{ongmspicard}`) and Trajectories (`\eqref{predatacem}`)
-/

section OnlinePicardAndTrajectory

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Repaired coupled CEM-GMsFEM Picard linearization step (`\eqref{ongmspicard}` summed over
$i = 1, \dots, N$) on $W \le \mathbf{V}$ with positive time step $\tau > 0$. -/
def IsCemPicardStep (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (τ : ℝ) (p_prev : MultiContinuumSpace N Ω)
    (f_curr : MultiContinuumL2 N Ω) (p_guess p_next : W) : Prop :=
  0 < τ ∧ ∀ v ∈ W,
    (∀ i : Fin N,
      IntegrableOn
          (fun x ↦ κ i x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x) *
            ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace N Ω) i).1 x,
              TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
        ∀ l : Fin N, IntegrableOn
          (fun x ↦ Q i l x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x)
              (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) l).1 x) *
            (TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) i).1 x -
              TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) l).1 x) *
            TauCeti.W1p.value (v i).1 x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
    τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_next - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
      ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i ((p_guess : MultiContinuumSpace N Ω) i)
          ((p_next : MultiContinuumSpace N Ω) i) (v i) +
        richardsExchangeIntegral Q Ω i ↑p_guess ↑p_next (v i)) =
      ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ

/-- Definitional characterization of `IsCemPicardStep`. -/
@[grind =]
theorem isCemPicardStep_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)} {τ : ℝ}
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} {p_guess p_next : W} :
    IsCemPicardStep W κ Q τ p_prev f_curr p_guess p_next ↔
      0 < τ ∧ ∀ v ∈ W,
        (∀ i : Fin N,
          IntegrableOn
              (fun x ↦ κ i x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x) *
                ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace N Ω) i).1 x,
                  TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
            ∀ l : Fin N, IntegrableOn
              (fun x ↦ Q i l x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x)
                  (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) l).1 x) *
                (TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) i).1 x -
                  TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) l).1 x) *
                TauCeti.W1p.value (v i).1 x)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
        τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_next - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
          ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i ((p_guess : MultiContinuumSpace N Ω) i)
              ((p_next : MultiContinuumSpace N Ω) i) (v i) +
            richardsExchangeIntegral Q Ω i ↑p_guess ↑p_next (v i)) =
          ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ := by
  rfl

/-- Equivalence between `IsCemPicardStep` and `picardStepForm = picardStepRHS`. -/
theorem isCemPicardStep_iff_picardStepForm (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) (τ : ℝ)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) (p_guess p_next : W) :
    IsCemPicardStep W κ Q τ p_prev f_curr p_guess p_next ↔
      0 < τ ∧ ∀ v : W, picardStepForm hκ hQ Ω τ ↑p_guess ↑p_next ↑v =
        picardStepRHS Ω τ p_prev f_curr ↑v := by
  rw [isCemPicardStep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · exact (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr ↑p_guess ↑p_next ↑v).mpr
      ((congrArg (_ + ·) (coupledRichardsForm_apply hκ hQ Ω ↑p_guess ↑p_next ↑v)).trans
        (h v.1 v.2).2)
  · refine ⟨fun i ↦ ⟨integrable_richardsDiffusionIntegrand hκ Ω i
        ((p_guess : MultiContinuumSpace N Ω) i) ((p_next : MultiContinuumSpace N Ω) i) (v i),
      fun l ↦ cem_integrableOn_exchange hQ i l ↑p_guess ↑p_next (v i)⟩, ?_⟩
    exact (congrArg (_ + ·) (coupledRichardsForm_apply hκ hQ Ω ↑p_guess ↑p_next v).symm).trans
      ((picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr ↑p_guess ↑p_next v).mp
        (h ⟨v, hv⟩))

/-- `subspacePicardMap` realizes `IsCemPicardStep`. -/
theorem isCemPicardStep_subspacePicardMap (W : Submodule ℝ (MultiContinuumSpace N Ω))
    [CompleteSpace W] (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (τ : ℝ) (hτ : 0 < τ)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) (u : W) :
    IsCemPicardStep W κ Q τ p_prev f_curr u
      (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u) :=
  (isCemPicardStep_iff_picardStepForm W hκ hQ τ p_prev f_curr u _).mpr
    ⟨hτ, picardStepForm_subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u⟩

/-- Successive iterates of `picardIterates` satisfy `IsCemPicardStep` at every $n \in \mathbb{N}$.
-/
theorem isCemPicardStep_picardIterates (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) (τ : ℝ)
    (hτ : 0 < τ)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) (p₀ : W) (n : ℕ) :
    IsCemPicardStep W κ Q τ p_prev f_curr
      (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n)
      (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ (n + 1)) := by
  rw [picardIterates_succ]
  exact isCemPicardStep_subspacePicardMap W hκ hQ τ hτ hcoerc p_prev f_curr _

/-- Literal componentwise `\eqref{ongmspicard}` testing each continuum $i$ separately against any
$\psi \in W$ (overdetermined on coupled $\mathbf{V}_{\mathrm{ms}}$ for $N \ge 2$), with positive
time step $\tau > 0$. -/
def IsCemPicardStepComponentwise (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (τ : ℝ) (p_prev : MultiContinuumSpace N Ω)
    (f_curr : MultiContinuumL2 N Ω) (p_guess p_next : W) : Prop :=
  0 < τ ∧ ∀ i : Fin N, ∀ ψ ∈ W,
    IntegrableOn
        (fun x ↦ κ i x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x) *
          ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace N Ω) i).1 x,
            TauCeti.W1p.gradient (ψ i).1 x⟫_ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (∀ l : Fin N, IntegrableOn
        (fun x ↦ Q i l x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x)
            (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) l).1 x) *
          (TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) i).1 x -
            TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) l).1 x) *
          TauCeti.W1p.value (ψ i).1 x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
      τ⁻¹ * ⟪TauCeti.W1p0.valueL ((p_next : MultiContinuumSpace N Ω) i - p_prev i),
          TauCeti.W1p0.valueL (ψ i)⟫_ℝ +
        richardsDiffusionIntegral κ Ω i ((p_guess : MultiContinuumSpace N Ω) i)
          ((p_next : MultiContinuumSpace N Ω) i) (ψ i) +
        richardsExchangeIntegral Q Ω i ↑p_guess ↑p_next (ψ i) =
        ⟪f_curr i, TauCeti.W1p0.valueL (ψ i)⟫_ℝ

/-- Definitional characterization of `IsCemPicardStepComponentwise`. -/
@[grind =]
theorem isCemPicardStepComponentwise_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)} {τ : ℝ}
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} {p_guess p_next : W} :
    IsCemPicardStepComponentwise W κ Q τ p_prev f_curr p_guess p_next ↔
      0 < τ ∧ ∀ i : Fin N, ∀ ψ ∈ W,
        IntegrableOn
            (fun x ↦ κ i x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x) *
              ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace N Ω) i).1 x,
                TauCeti.W1p.gradient (ψ i).1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          (∀ l : Fin N, IntegrableOn
            (fun x ↦ Q i l x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x)
                (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) l).1 x) *
              (TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) i).1 x -
                TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) l).1 x) *
              TauCeti.W1p.value (ψ i).1 x)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
          τ⁻¹ * ⟪TauCeti.W1p0.valueL ((p_next : MultiContinuumSpace N Ω) i - p_prev i),
              TauCeti.W1p0.valueL (ψ i)⟫_ℝ +
            richardsDiffusionIntegral κ Ω i ((p_guess : MultiContinuumSpace N Ω) i)
              ((p_next : MultiContinuumSpace N Ω) i) (ψ i) +
            richardsExchangeIntegral Q Ω i ↑p_guess ↑p_next (ψ i) =
            ⟪f_curr i, TauCeti.W1p0.valueL (ψ i)⟫_ℝ := by
  rfl

/-- Every literal componentwise CEM Picard step satisfies the coupled `IsCemPicardStep`. -/
theorem IsCemPicardStepComponentwise.isCemPicardStep {W : Submodule ℝ (MultiContinuumSpace N Ω)}
    {τ : ℝ} {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω}
    {p_guess p_next : W} (h : IsCemPicardStepComponentwise W κ Q τ p_prev f_curr p_guess p_next) :
    IsCemPicardStep W κ Q τ p_prev f_curr p_guess p_next := by
  rw [isCemPicardStep_iff]
  rw [isCemPicardStepComponentwise_iff] at h
  refine ⟨h.1, fun v hv ↦ ⟨fun i ↦ ⟨(h.2 i v hv).1, (h.2 i v hv).2.1⟩, ?_⟩⟩
  have hL : ⟪multiContinuumValueL N Ω (↑p_next - p_prev), multiContinuumValueL N Ω v⟫_ℝ =
      ∑ i : Fin N, ⟪TauCeti.W1p0.valueL ((p_next : MultiContinuumSpace N Ω) i - p_prev i),
        TauCeti.W1p0.valueL (v i)⟫_ℝ :=
    (inner_multiContinuumValueL_eq_sum _ _).trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [multiContinuumValueL_apply_eq_valueL]; rfl)
  have hR : ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ =
      ∑ i : Fin N, ⟪f_curr i, TauCeti.W1p0.valueL (v i)⟫_ℝ := inner_multiContinuumValueL_eq_sum _ _
  rw [hL, Finset.mul_sum, ← Finset.sum_add_distrib, hR]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi := (h.2 i v hv).2.2; linarith only [hi]

/-- Complete online CEM-GMsFEM trajectory over $S$ uniform time steps on $[0, T]$ (repaired from
the `\eqref{predatacem}` step-1 subscript typo): initialized by `IsInitialCemProjection`, each
step runs `IsCemPicardStep` until `MeetsPicardStoppingCriterion` at $\alpha_{s+1} = n + 1$ and sets
$\mathbf{p}_{\mathrm{ms}, s+1} = \mathbf{p}_{\mathrm{ms}, s+1}^{\alpha_{s+1}}$. -/
def IsCemOnlineTrajectory (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) (T : ℝ) (S : ℕ) (δ₀ : ℝ)
    (p_h0 : MultiContinuumSpace N Ω) (f : ℕ → MultiContinuumL2 N Ω) (p_guess : ℕ → W)
    (iter : ℕ → ℕ → W) (p_ms : ℕ → W) : Prop :=
  0 < T ∧ 0 < S ∧ 0 < δ₀ ∧ IsInitialCemProjection W κ Q p_h0 (p_ms 0) ∧
    ∀ s < S, iter s 0 = p_guess s ∧
      (∀ n : ℕ, IsCemPicardStep W κ Q (temporalStepSize T S) (p_ms s : MultiContinuumSpace N Ω)
        (f (s + 1)) (iter s n) (iter s (n + 1))) ∧
      ∃ n : ℕ, MeetsPicardStoppingCriterion Ω δ₀ (iter s n).1 (iter s (n + 1)).1 ∧
        p_ms (s + 1) = iter s (n + 1)

/-- Definitional characterization of `IsCemOnlineTrajectory`. -/
@[grind =]
theorem isCemOnlineTrajectory_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)} {T : ℝ} {S : ℕ}
    {δ₀ : ℝ} {p_h0 : MultiContinuumSpace N Ω} {f : ℕ → MultiContinuumL2 N Ω} {p_guess : ℕ → W}
    {iter : ℕ → ℕ → W} {p_ms : ℕ → W} :
    IsCemOnlineTrajectory W κ Q T S δ₀ p_h0 f p_guess iter p_ms ↔
      0 < T ∧ 0 < S ∧ 0 < δ₀ ∧ IsInitialCemProjection W κ Q p_h0 (p_ms 0) ∧
        ∀ s < S, iter s 0 = p_guess s ∧
          (∀ n : ℕ, IsCemPicardStep W κ Q (temporalStepSize T S)
            (p_ms s : MultiContinuumSpace N Ω) (f (s + 1)) (iter s n) (iter s (n + 1))) ∧
          ∃ n : ℕ, MeetsPicardStoppingCriterion Ω δ₀ (iter s n).1 (iter s (n + 1)).1 ∧
            p_ms (s + 1) = iter s (n + 1) := by
  rfl

/-- Literal `\eqref{predatacem}` reset trajectory setting $\mathbf{p}_{\mathrm{ms}, s+1} =
\mathbf{p}_{\mathrm{ms}, 1}^{\alpha_0}$ at every time step $s < S$. -/
def IsLiteralPredatacemTrajectory (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) (T : ℝ) (S : ℕ) (δ₀ : ℝ)
    (p_h0 : MultiContinuumSpace N Ω) (f : ℕ → MultiContinuumL2 N Ω) (p_guess : ℕ → W)
    (iter : ℕ → ℕ → W) (p_ms : ℕ → W) : Prop :=
  0 < T ∧ 0 < S ∧ 0 < δ₀ ∧ IsInitialCemProjection W κ Q p_h0 (p_ms 0) ∧
    ∃ n₀ : ℕ, MeetsPicardStoppingCriterion Ω δ₀ (iter 0 n₀).1 (iter 0 (n₀ + 1)).1 ∧
      ∀ s < S, iter s 0 = p_guess s ∧
        (∀ n : ℕ, IsCemPicardStep W κ Q (temporalStepSize T S) (p_ms s : MultiContinuumSpace N Ω)
          (f (s + 1)) (iter s n) (iter s (n + 1))) ∧
        p_ms (s + 1) = iter 0 (n₀ + 1)

/-- Definitional characterization of `IsLiteralPredatacemTrajectory`. -/
@[grind =]
theorem isLiteralPredatacemTrajectory_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)}
    {T : ℝ} {S : ℕ} {δ₀ : ℝ} {p_h0 : MultiContinuumSpace N Ω} {f : ℕ → MultiContinuumL2 N Ω}
    {p_guess : ℕ → W} {iter : ℕ → ℕ → W} {p_ms : ℕ → W} :
    IsLiteralPredatacemTrajectory W κ Q T S δ₀ p_h0 f p_guess iter p_ms ↔
      0 < T ∧ 0 < S ∧ 0 < δ₀ ∧ IsInitialCemProjection W κ Q p_h0 (p_ms 0) ∧
        ∃ n₀ : ℕ, MeetsPicardStoppingCriterion Ω δ₀ (iter 0 n₀).1 (iter 0 (n₀ + 1)).1 ∧
          ∀ s < S, iter s 0 = p_guess s ∧
            (∀ n : ℕ, IsCemPicardStep W κ Q (temporalStepSize T S)
              (p_ms s : MultiContinuumSpace N Ω) (f (s + 1)) (iter s n) (iter s (n + 1))) ∧
            p_ms (s + 1) = iter 0 (n₀ + 1) := by
  rfl

/-- Exact subspace backward-Euler trajectory on $W$ initialized by `IsInitialCemProjection`. -/
def IsCemBackwardEulerTrajectory (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) (T : ℝ) (S : ℕ)
    (p_h0 : MultiContinuumSpace N Ω) (f : ℕ → MultiContinuumL2 N Ω) (p_ms : ℕ → W) : Prop :=
  0 < T ∧ 0 < S ∧ IsInitialCemProjection W κ Q p_h0 (p_ms 0) ∧
    ∀ s < S, IsSubspaceBackwardEulerStep W κ Q (temporalStepSize T S)
      (p_ms s : MultiContinuumSpace N Ω) (f (s + 1)) (p_ms (s + 1))

/-- Definitional characterization of `IsCemBackwardEulerTrajectory`. -/
@[grind =]
theorem isCemBackwardEulerTrajectory_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)} {T : ℝ}
    {S : ℕ} {p_h0 : MultiContinuumSpace N Ω} {f : ℕ → MultiContinuumL2 N Ω} {p_ms : ℕ → W} :
    IsCemBackwardEulerTrajectory W κ Q T S p_h0 f p_ms ↔
      0 < T ∧ 0 < S ∧ IsInitialCemProjection W κ Q p_h0 (p_ms 0) ∧
        ∀ s < S, IsSubspaceBackwardEulerStep W κ Q (temporalStepSize T S)
          (p_ms s : MultiContinuumSpace N Ω) (f (s + 1)) (p_ms (s + 1)) := by
  rfl

private theorem exists_cemBackwardEulerTrajectory_of_step
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) {p_h0 : MultiContinuumSpace N Ω}
    (hinit : ∃ p₀ : W, IsInitialCemProjection W κ Q p_h0 p₀)
    {T : ℝ} {S : ℕ} (hT : 0 < T) (hS : 0 < S) (f : ℕ → MultiContinuumL2 N Ω)
    (hstep : ∀ (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω),
      ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q (temporalStepSize T S) p_prev f_curr p_sol) :
    ∃ p_ms : ℕ → W, IsCemBackwardEulerTrajectory W κ Q T S p_h0 f p_ms := by
  let p₀ : W := hinit.choose
  let next (s : ℕ) (p_s : W) : W := (hstep p_s.1 (f (s + 1))).choose
  let p_ms : ℕ → W := Nat.rec p₀ next
  refine ⟨p_ms, hT, hS, hinit.choose_spec, fun s _ ↦ ?_⟩
  exact (hstep (p_ms s).1 (f (s + 1))).choose_spec

/-- Existence of an exact $S$-step `IsCemBackwardEulerTrajectory` on finite-dimensional `W` under
`IsSymmetricExchange Q` on bounded open domains ($d > 0$). -/
theorem exists_cemBackwardEulerTrajectory_of_symmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    {T : ℝ} {S : ℕ} (hT : 0 < T) (hS : 0 < S)
    (p_h0 : MultiContinuumSpace N Ω) (f : ℕ → MultiContinuumL2 N Ω) :
    ∃ p_ms : ℕ → W, IsCemBackwardEulerTrajectory W κ Q T S p_h0 f p_ms := by
  have : CompleteSpace W := (Submodule.isClosed_of_finiteDimensional W).completeSpace_coe
  exact exists_cemBackwardEulerTrajectory_of_step W
    (existsUnique_initialCemProjection_of_symmetric W hκ hQ hQ_symm hd hΩ p_h0).exists hT hS f
    fun p_prev f_curr ↦ exists_isSubspaceBackwardEulerStep_of_symmetric W hκ hQ hQ_symm hκ_cont
      hQ_cont (temporalStepSize_pos hT hS) p_prev f_curr

/-- Existence of an exact $S$-step `IsCemBackwardEulerTrajectory` on finite-dimensional `W` under
general `IsExchangeFamily Q` ($1 \le N$) when `coupledRichardsForm hκ hQ Ω p_h0` is coercive and
$\tau = T / S$ satisfies the Gårding bound. -/
theorem exists_cemBackwardEulerTrajectory_of_asymmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) (hN : 1 ≤ N)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    {T : ℝ} {S : ℕ} (hT : 0 < T) (hS : 0 < S)
    (hτ : ((N : ℝ) - 1) * (β_max - β_min) / 2 < (temporalStepSize T S)⁻¹)
    (p_h0 : MultiContinuumSpace N Ω) (hcoerc₀ : IsCoercive (coupledRichardsForm hκ hQ Ω p_h0))
    (f : ℕ → MultiContinuumL2 N Ω) :
    ∃ p_ms : ℕ → W, IsCemBackwardEulerTrajectory W κ Q T S p_h0 f p_ms := by
  have : CompleteSpace W := (Submodule.isClosed_of_finiteDimensional W).completeSpace_coe
  exact exists_cemBackwardEulerTrajectory_of_step W
    (existsUnique_initialCemProjection W hκ hQ p_h0 hcoerc₀).exists hT hS f
    fun p_prev f_curr ↦ exists_isSubspaceBackwardEulerStep_of_asymmetric W hκ hQ hN hκ_cont
      hQ_cont hτ p_prev f_curr

private theorem eventually_meetsPicardStoppingCriterion_of_tendsto
    {seq : ℕ → MultiContinuumSpace N Ω} {L_lim : MultiContinuumL2 N Ω}
    (htend : Filter.Tendsto (fun n ↦ multiContinuumValueL N Ω (seq n)) Filter.atTop (nhds L_lim))
    (hlim : ∀ i : Fin N, L_lim i ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ n in Filter.atTop, MeetsPicardStoppingCriterion Ω δ₀ (seq n) (seq (n + 1)) := by
  have hev : ∀ i : Fin N, ∀ᶠ n in Filter.atTop, 0 < ‖TauCeti.W1p0.valueL (seq n i)‖ ∧
      ‖TauCeti.W1p0.valueL (seq (n + 1) i - seq n i)‖ /
        ‖TauCeti.W1p0.valueL (seq n i)‖ ≤ δ₀ := fun i ↦ by
    have htend_i : Filter.Tendsto (fun n ↦ TauCeti.W1p0.valueL (seq n i))
        Filter.atTop (nhds (L_lim i)) :=
      (((PiLp.continuous_apply 2 _ i).tendsto L_lim).comp htend).congr
        fun _ ↦ multiContinuumValueL_apply_eq_valueL _ i
    have hL : 0 < ‖L_lim i‖ := norm_pos_iff.mpr (hlim i)
    have hsub : Filter.Tendsto
        (fun n ↦ ‖TauCeti.W1p0.valueL (seq (n + 1) i) - TauCeti.W1p0.valueL (seq n i)‖)
        Filter.atTop (nhds 0) := by
      simpa [sub_self, norm_zero] using
        ((htend_i.comp (Filter.tendsto_add_atTop_nat 1)).sub htend_i).norm
    have hdiv := Filter.Tendsto.div hsub htend_i.norm hL.ne'
    rw [zero_div] at hdiv
    filter_upwards [htend_i.norm.eventually (lt_mem_nhds hL),
      hdiv.eventually (gt_mem_nhds hδ₀)] with n hn_pos hn_lt
    refine ⟨hn_pos, ?_⟩
    rw [map_sub TauCeti.W1p0.valueL (seq (n + 1) i) (seq n i)]
    exact hn_lt.le
  exact (Filter.eventually_all.mpr hev).mono fun _ h ↦
    meetsPicardStoppingCriterion_iff.mpr ⟨hδ₀, h⟩

/-- Existence of a halted $S$-step online CEM-GMsFEM trajectory `IsCemOnlineTrajectory` on any
complete subspace `W` whenever step-indexed admissible sets `A : ℕ → Set W` contain an initial
projection and, from each `p_prev ∈ A s`, the Picard iterates converge to a limit with
non-vanishing $L^2$ components in the interior of `A (s + 1)`. -/
theorem exists_cemOnlineTrajectory_of_convergent
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    {T : ℝ} {S : ℕ} {δ₀ : ℝ} (hT : 0 < T) (hS : 0 < S) (hδ₀ : 0 < δ₀)
    (p_h0 : MultiContinuumSpace N Ω) (A : ℕ → Set W)
    (hinit : ∃ p₀ ∈ A 0, IsInitialCemProjection W κ Q p_h0 p₀)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω,
      IsCoercive (picardStepForm hκ hQ Ω (temporalStepSize T S) u))
    (f : ℕ → MultiContinuumL2 N Ω) (p_guess : ℕ → W)
    (hconv : ∀ s < S, ∀ p_prev ∈ A s, ∃ p_sol : W,
      (∀ i : Fin N, p_sol.1 i ≠ 0) ∧ A (s + 1) ∈ nhds p_sol ∧
      Filter.Tendsto
        (picardIterates W hκ hQ (temporalStepSize T S) hcoerc p_prev.1 (f (s + 1)) (p_guess s))
        Filter.atTop (nhds p_sol)) :
    ∃ iter p_ms, IsCemOnlineTrajectory W κ Q T S δ₀ p_h0 f p_guess iter p_ms := by
  classical
  have step_halts : ∀ (s : ℕ) (hs : s < S) (p_prev : W) (hp : p_prev ∈ A s), ∃ n : ℕ,
      let seq := picardIterates W hκ hQ (temporalStepSize T S) hcoerc p_prev.1 (f (s + 1))
        (p_guess s)
      MeetsPicardStoppingCriterion Ω δ₀ (seq n).1 (seq (n + 1)).1 ∧ seq (n + 1) ∈ A (s + 1) := by
    intro s hs p_prev hp
    obtain ⟨p_sol, hp_nz, hA_nhds, htend⟩ := hconv s hs p_prev hp
    let seq := picardIterates W hκ hQ (temporalStepSize T S) hcoerc p_prev.1 (f (s + 1))
      (p_guess s)
    let valW : W →L[ℝ] MultiContinuumL2 N Ω := (multiContinuumValueL N Ω).comp W.subtypeL
    have htend_l2 : Filter.Tendsto (fun n ↦ multiContinuumValueL N Ω (seq n).1)
        Filter.atTop (nhds (multiContinuumValueL N Ω p_sol.1)) :=
      (valW.continuous.tendsto p_sol).comp htend
    have hlim_nz : ∀ i : Fin N, multiContinuumValueL N Ω p_sol.1 i ≠ 0 := fun i h0 ↦
      hp_nz i (w1p0_valueL_injective Ω
        ((multiContinuumValueL_apply_eq_valueL p_sol.1 i).symm.trans (h0.trans (map_zero _).symm)))
    have hstop : ∀ᶠ n in Filter.atTop,
        MeetsPicardStoppingCriterion Ω δ₀ (seq n).1 (seq (n + 1)).1 :=
      eventually_meetsPicardStoppingCriterion_of_tendsto (seq := fun n ↦ (seq n).1)
        htend_l2 hlim_nz hδ₀
    have hmem : ∀ᶠ n in Filter.atTop, seq (n + 1) ∈ A (s + 1) :=
      (htend.comp (Filter.tendsto_add_atTop_nat 1)).eventually hA_nhds
    exact (hstop.and hmem).exists
  let p₀ : W := hinit.choose
  have hp₀A : p₀ ∈ A 0 := hinit.choose_spec.1
  have hp₀_init : IsInitialCemProjection W κ Q p_h0 p₀ := hinit.choose_spec.2
  let stepFn (s : ℕ) (p_s : W) : W :=
    if h : s < S ∧ p_s ∈ A s then
      let n := (step_halts s h.1 p_s h.2).choose
      picardIterates W hκ hQ (temporalStepSize T S) hcoerc p_s.1 (f (s + 1)) (p_guess s) (n + 1)
    else p_s
  let p_ms : ℕ → W := Nat.rec p₀ stepFn
  have hp_mem : ∀ s ≤ S, p_ms s ∈ A s := by
    intro s
    induction s with
    | zero => intro _; exact hp₀A
    | succ s ih =>
      intro hs
      have hlt : s < S := Nat.lt_of_succ_le hs
      have hp_s : p_ms s ∈ A s := ih hlt.le
      have hcond : s < S ∧ p_ms s ∈ A s := ⟨hlt, hp_s⟩
      change stepFn s (p_ms s) ∈ A (s + 1)
      dsimp only [stepFn]
      rw [dite_eq_left hcond]
      exact (step_halts s hlt (p_ms s) hp_s).choose_spec.2
  let iter (s n : ℕ) : W :=
    picardIterates W hκ hQ (temporalStepSize T S) hcoerc (p_ms s).1 (f (s + 1)) (p_guess s) n
  refine ⟨iter, p_ms, hT, hS, hδ₀, hp₀_init, fun s hs ↦ ?_⟩
  have hp_s : p_ms s ∈ A s := hp_mem s hs.le
  refine ⟨picardIterates_zero _ _ _ _ _ _ _ _, fun n ↦ ?_,
    (step_halts s hs (p_ms s) hp_s).choose, (step_halts s hs (p_ms s) hp_s).choose_spec.1, ?_⟩
  · exact isCemPicardStep_picardIterates W hκ hQ (temporalStepSize T S)
      (temporalStepSize_pos hT hS) hcoerc (p_ms s).1 (f (s + 1)) (p_guess s) n
  · have hcond : s < S ∧ p_ms s ∈ A s := ⟨hs, hp_s⟩
    change stepFn s (p_ms s) = iter s ((step_halts s hs (p_ms s) hp_s).choose + 1)
    dsimp only [stepFn, iter]
    rw [dite_eq_left hcond]

end OnlinePicardAndTrajectory

/-! ### 4. Single-Continuum and Steady-State Reductions (`Remark \ref{cemgen}`) -/

section RemarkCemGen

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

private lemma cem_integrableOn_exchange_fin_one
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (i l : Fin 1) (u p : MultiContinuumSpace 1 Ω) (v_i : RichardsSpace Ω) :
    IntegrableOn
      (fun x ↦ Q₁ i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) *
        (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
        TauCeti.W1p.value v_i.1 x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  obtain rfl : l = i := Subsingleton.elim l i
  simpa only [sub_self, mul_zero, zero_mul] using
    (integrableOn_zero : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume)

/-- In the single-continuum case (`N = 1`), the literal componentwise initial projection
`\eqref{pms0}` coincides with `IsInitialCemProjection`. -/
theorem isInitialCemProjectionComponentwise_iff_of_fin_one
    (W : Submodule ℝ (MultiContinuumSpace 1 Ω))
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (p_h0 : MultiContinuumSpace 1 Ω) (p_ms0 : W) :
    IsInitialCemProjectionComponentwise W κ₁ Q₁ p_h0 p_ms0 ↔
      IsInitialCemProjection W κ₁ Q₁ p_h0 p_ms0 := by
  rw [isInitialCemProjectionComponentwise_iff, isInitialCemProjection_iff]
  refine ⟨fun h v hv ↦ ⟨fun i ↦ ?_, (Fin.sum_univ_one _).trans (h 0 v hv).2.2⟩,
    fun h i v hv ↦ ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨(h 0 v hv).1, (h 0 v hv).2.1⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨((h v hv).1 0).1, ((h v hv).1 0).2, (Fin.sum_univ_one _).symm.trans (h v hv).2⟩

/-- Single-continuum decoupling of `IsInitialCemProjection` (`Remark \ref{cemgen}`): the
inter-continuum exchange term vanishes identically at $N = 1$. -/
theorem isInitialCemProjection_of_fin_one (W : Submodule ℝ (MultiContinuumSpace 1 Ω))
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (p_h0 : MultiContinuumSpace 1 Ω) (p_ms0 : W) :
    IsInitialCemProjection W κ₁ Q₁ p_h0 p_ms0 ↔
      ∀ v ∈ W,
        IntegrableOn
            (fun x ↦ κ₁ 0 x (TauCeti.W1p.value (p_h0 0).1 x) *
              ⟪TauCeti.W1p.gradient (p_h0 0 - (p_ms0 : MultiContinuumSpace 1 Ω) 0).1 x,
                TauCeti.W1p.gradient (v 0).1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          richardsDiffusionIntegral κ₁ Ω 0 (p_h0 0)
            (p_h0 0 - (p_ms0 : MultiContinuumSpace 1 Ω) 0) (v 0) = 0 := by
  rw [isInitialCemProjection_iff]
  refine forall₂_congr fun v _ ↦ ?_
  have hsum : ∑ i : Fin 1, (richardsDiffusionIntegral κ₁ Ω i (p_h0 i)
        (p_h0 i - (p_ms0 : MultiContinuumSpace 1 Ω) i) (v i) +
      richardsExchangeIntegral Q₁ Ω i p_h0 (p_h0 - ↑p_ms0) (v i)) =
      richardsDiffusionIntegral κ₁ Ω 0 (p_h0 0)
        (p_h0 0 - (p_ms0 : MultiContinuumSpace 1 Ω) 0) (v 0) :=
    (Fin.sum_univ_one _).trans ((congrArg (_ + ·)
      (richardsExchangeIntegral_of_subsingleton Q₁ Ω 0 p_h0 (p_h0 - ↑p_ms0) (v 0))).trans
      (add_zero _))
  refine ⟨fun h ↦ ⟨(h.1 0).1, hsum.symm.trans h.2⟩, fun h ↦ ⟨fun i ↦ ?_, hsum.trans h.2⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact ⟨h.1, fun l ↦ cem_integrableOn_exchange_fin_one 0 l p_h0 (p_h0 - ↑p_ms0) (v 0)⟩

private lemma cemPicardStep_eq_fin_one_iff
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} (τ : ℝ)
    (p_prev : MultiContinuumSpace 1 Ω) (f_curr : MultiContinuumL2 1 Ω)
    (p_guess p_next v : MultiContinuumSpace 1 Ω) :
    (τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_next 0 - p_prev 0), TauCeti.W1p0.valueL (v 0)⟫_ℝ +
        richardsDiffusionIntegral κ₁ Ω 0 (p_guess 0) (p_next 0) (v 0) +
        richardsExchangeIntegral Q₁ Ω 0 p_guess p_next (v 0) =
      ⟪f_curr 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ) ↔
    (τ⁻¹ * ⟪multiContinuumValueL 1 Ω (p_next - p_prev), multiContinuumValueL 1 Ω v⟫_ℝ +
        ∑ i : Fin 1, (richardsDiffusionIntegral κ₁ Ω i (p_guess i) (p_next i) (v i) +
          richardsExchangeIntegral Q₁ Ω i p_guess p_next (v i)) =
      ⟪f_curr, multiContinuumValueL 1 Ω v⟫_ℝ) := by
  have hinn :
      ⟪multiContinuumValueL 1 Ω (p_next - p_prev), multiContinuumValueL 1 Ω v⟫_ℝ =
        ⟪TauCeti.W1p0.valueL (p_next 0 - p_prev 0), TauCeti.W1p0.valueL (v 0)⟫_ℝ :=
    (inner_multiContinuumValueL_eq_sum _ _).trans ((Fin.sum_univ_one _).trans (by
      rw [multiContinuumValueL_apply_eq_valueL]; rfl))
  have hrhs : ⟪f_curr, multiContinuumValueL 1 Ω v⟫_ℝ = ⟪f_curr 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ :=
    (inner_multiContinuumValueL_eq_sum f_curr v).trans (Fin.sum_univ_one _)
  have hsum :
      ∑ i : Fin 1, (richardsDiffusionIntegral κ₁ Ω i (p_guess i) (p_next i) (v i) +
        richardsExchangeIntegral Q₁ Ω i p_guess p_next (v i)) =
        richardsDiffusionIntegral κ₁ Ω 0 (p_guess 0) (p_next 0) (v 0) +
          richardsExchangeIntegral Q₁ Ω 0 p_guess p_next (v 0) :=
    Fin.sum_univ_one _
  have hlhs :
      τ⁻¹ * ⟪multiContinuumValueL 1 Ω (p_next - p_prev), multiContinuumValueL 1 Ω v⟫_ℝ +
        ∑ i : Fin 1, (richardsDiffusionIntegral κ₁ Ω i (p_guess i) (p_next i) (v i) +
          richardsExchangeIntegral Q₁ Ω i p_guess p_next (v i)) =
        τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_next 0 - p_prev 0), TauCeti.W1p0.valueL (v 0)⟫_ℝ +
          richardsDiffusionIntegral κ₁ Ω 0 (p_guess 0) (p_next 0) (v 0) +
          richardsExchangeIntegral Q₁ Ω 0 p_guess p_next (v 0) :=
    (congrArg₂ (· + ·) (congrArg (τ⁻¹ * ·) hinn) hsum).trans (add_assoc _ _ _).symm
  exact ⟨fun h ↦ hlhs.trans (h.trans hrhs.symm), fun h ↦ hlhs.symm.trans (h.trans hrhs)⟩

/-- In the single-continuum case (`N = 1`), the literal componentwise online Picard step
`\eqref{ongmspicard}` coincides with `IsCemPicardStep`. -/
theorem isCemPicardStepComponentwise_iff_of_fin_one
    (W : Submodule ℝ (MultiContinuumSpace 1 Ω))
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} (τ : ℝ)
    (p_prev : MultiContinuumSpace 1 Ω) (f_curr : MultiContinuumL2 1 Ω) (p_guess p_next : W) :
    IsCemPicardStepComponentwise W κ₁ Q₁ τ p_prev f_curr p_guess p_next ↔
      IsCemPicardStep W κ₁ Q₁ τ p_prev f_curr p_guess p_next := by
  rw [isCemPicardStepComponentwise_iff, isCemPicardStep_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h v hv ↦ ⟨Fin.forall_fin_one.mpr ⟨(h 0 v hv).1, (h 0 v hv).2.1⟩,
        (cemPicardStep_eq_fin_one_iff τ p_prev f_curr ↑p_guess ↑p_next v).mp (h 0 v hv).2.2⟩,
      fun h ↦ Fin.forall_fin_one.mpr fun v hv ↦
        ⟨((h v hv).1 0).1, ((h v hv).1 0).2,
          (cemPicardStep_eq_fin_one_iff τ p_prev f_curr ↑p_guess ↑p_next v).mpr (h v hv).2⟩⟩

private lemma cemPicardStep_fin_one_eq_no_exchange
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} (τ : ℝ)
    (p_prev : MultiContinuumSpace 1 Ω) (p_guess p_next v : MultiContinuumSpace 1 Ω) :
    (τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_next 0 - p_prev 0), TauCeti.W1p0.valueL (v 0)⟫_ℝ +
        richardsDiffusionIntegral κ₁ Ω 0 (p_guess 0) (p_next 0) (v 0)) +
      richardsExchangeIntegral Q₁ Ω 0 p_guess p_next (v 0) =
    τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_next 0 - p_prev 0), TauCeti.W1p0.valueL (v 0)⟫_ℝ +
      richardsDiffusionIntegral κ₁ Ω 0 (p_guess 0) (p_next 0) (v 0) :=
  (congrArg (_ + ·)
    (richardsExchangeIntegral_of_subsingleton Q₁ Ω 0 p_guess p_next (v 0))).trans (add_zero _)

private lemma isCemPicardStep_of_fin_one_eq
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} (τ : ℝ)
    (p_prev : MultiContinuumSpace 1 Ω) (f_curr : MultiContinuumL2 1 Ω)
    (p_guess p_next v : MultiContinuumSpace 1 Ω) :
    (τ⁻¹ * ⟪multiContinuumValueL 1 Ω (p_next - p_prev), multiContinuumValueL 1 Ω v⟫_ℝ +
        ∑ i : Fin 1, (richardsDiffusionIntegral κ₁ Ω i (p_guess i) (p_next i) (v i) +
          richardsExchangeIntegral Q₁ Ω i p_guess p_next (v i)) =
      ⟪f_curr, multiContinuumValueL 1 Ω v⟫_ℝ) ↔
    (τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_next 0 - p_prev 0), TauCeti.W1p0.valueL (v 0)⟫_ℝ +
        richardsDiffusionIntegral κ₁ Ω 0 (p_guess 0) (p_next 0) (v 0) =
      ⟪f_curr 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ) :=
  (cemPicardStep_eq_fin_one_iff τ p_prev f_curr p_guess p_next v).symm.trans (by
    rw [cemPicardStep_fin_one_eq_no_exchange (κ₁ := κ₁) (Q₁ := Q₁) τ p_prev p_guess p_next v])

/-- Single-continuum decoupling of `IsCemPicardStep` (`Remark \ref{cemgen}`): the
inter-continuum transfer term vanishes identically at $N = 1$. -/
theorem isCemPicardStep_of_fin_one (W : Submodule ℝ (MultiContinuumSpace 1 Ω))
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} (τ : ℝ)
    (p_prev : MultiContinuumSpace 1 Ω) (f_curr : MultiContinuumL2 1 Ω) (p_guess p_next : W) :
    IsCemPicardStep W κ₁ Q₁ τ p_prev f_curr p_guess p_next ↔
      0 < τ ∧ ∀ v ∈ W,
        IntegrableOn
            (fun x ↦ κ₁ 0 x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace 1 Ω) 0).1 x) *
              ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace 1 Ω) 0).1 x,
                TauCeti.W1p.gradient (v 0).1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          τ⁻¹ * ⟪TauCeti.W1p0.valueL ((p_next : MultiContinuumSpace 1 Ω) 0 - p_prev 0),
              TauCeti.W1p0.valueL (v 0)⟫_ℝ +
            richardsDiffusionIntegral κ₁ Ω 0 ((p_guess : MultiContinuumSpace 1 Ω) 0)
              ((p_next : MultiContinuumSpace 1 Ω) 0) (v 0) =
            ⟪f_curr 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ := by
  rw [isCemPicardStep_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  refine ⟨fun h ↦ ⟨(h.1 0).1,
      (isCemPicardStep_of_fin_one_eq τ p_prev f_curr ↑p_guess ↑p_next v).mp h.2⟩,
    fun h ↦ ⟨fun i ↦ ?_,
      (isCemPicardStep_of_fin_one_eq τ p_prev f_curr ↑p_guess ↑p_next v).mpr h.2⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact ⟨h.1, fun l ↦ cem_integrableOn_exchange_fin_one (Q₁ := Q₁) 0 l ↑p_guess ↑p_next (v 0)⟩

/-- Steady-state CEM-GMsFEM Galerkin weak solution predicate on $W \le \mathbf{V}$ (`Remark
\ref{cemgen}`): $a_Q(\mathbf{p}_{\mathrm{ms}}, \mathbf{v}; \mathbf{p}_{\mathrm{ms}}) =
(\mathbf{f}, \mathbf{v})$ for all $\mathbf{v} \in W$. -/
def IsSubspaceSteadySolution (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (f : MultiContinuumL2 N Ω) (p_sol : W) : Prop :=
  ∀ v ∈ W,
    (∀ i : Fin N,
      IntegrableOn
          (fun x ↦ κ i x (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) i).1 x) *
            ⟪TauCeti.W1p.gradient ((p_sol : MultiContinuumSpace N Ω) i).1 x,
              TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
        ∀ l : Fin N, IntegrableOn
          (fun x ↦ Q i l x (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) i).1 x)
              (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) l).1 x) *
            (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) i).1 x -
              TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) l).1 x) *
            TauCeti.W1p.value (v i).1 x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
    ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i ((p_sol : MultiContinuumSpace N Ω) i)
        ((p_sol : MultiContinuumSpace N Ω) i) (v i) +
      richardsExchangeIntegral Q Ω i ↑p_sol ↑p_sol (v i)) = ⟪f, multiContinuumValueL N Ω v⟫_ℝ

/-- Definitional characterization of `IsSubspaceSteadySolution`. -/
@[grind =]
theorem isSubspaceSteadySolution_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)}
    {f : MultiContinuumL2 N Ω} {p_sol : W} :
    IsSubspaceSteadySolution W κ Q f p_sol ↔
      ∀ v ∈ W,
        (∀ i : Fin N,
          IntegrableOn
              (fun x ↦ κ i x (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) i).1 x) *
                ⟪TauCeti.W1p.gradient ((p_sol : MultiContinuumSpace N Ω) i).1 x,
                  TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
            ∀ l : Fin N, IntegrableOn
              (fun x ↦ Q i l x (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) i).1 x)
                  (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) l).1 x) *
                (TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) i).1 x -
                  TauCeti.W1p.value ((p_sol : MultiContinuumSpace N Ω) l).1 x) *
                TauCeti.W1p.value (v i).1 x)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
        ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i
            ((p_sol : MultiContinuumSpace N Ω) i) ((p_sol : MultiContinuumSpace N Ω) i) (v i) +
          richardsExchangeIntegral Q Ω i ↑p_sol ↑p_sol (v i)) =
          ⟪f, multiContinuumValueL N Ω v⟫_ℝ := by
  rfl

/-- Characterization of `IsSubspaceSteadySolution` via `coupledRichardsForm`. -/
theorem isSubspaceSteadySolution_iff_coupledRichardsForm
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (f : MultiContinuumL2 N Ω) (p_sol : W) :
    IsSubspaceSteadySolution W κ Q f p_sol ↔
      ∀ v : W, coupledRichardsForm hκ hQ Ω ↑p_sol ↑p_sol ↑v =
        ⟪f, multiContinuumValueL N Ω ↑v⟫_ℝ := by
  rw [isSubspaceSteadySolution_iff]
  refine ⟨fun h v ↦ (coupledRichardsForm_apply hκ hQ Ω ↑p_sol ↑p_sol ↑v).trans (h v.1 v.2).2,
    fun h v hv ↦ ⟨fun i ↦ ⟨integrable_richardsDiffusionIntegrand hκ Ω i
        ((p_sol : MultiContinuumSpace N Ω) i) ((p_sol : MultiContinuumSpace N Ω) i) (v i),
      fun l ↦ cem_integrableOn_exchange hQ i l ↑p_sol ↑p_sol (v i)⟩,
      (coupledRichardsForm_apply hκ hQ Ω ↑p_sol ↑p_sol v).symm.trans (h ⟨v, hv⟩)⟩⟩

/-- Steady-state CEM-GMsFEM Picard linearization step (`Remark \ref{cemgen}`). -/
def IsCemSteadyPicardStep (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (f : MultiContinuumL2 N Ω) (p_guess p_next : W) : Prop :=
  ∀ v ∈ W,
    (∀ i : Fin N,
      IntegrableOn
          (fun x ↦ κ i x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x) *
            ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace N Ω) i).1 x,
              TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
        ∀ l : Fin N, IntegrableOn
          (fun x ↦ Q i l x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x)
              (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) l).1 x) *
            (TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) i).1 x -
              TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) l).1 x) *
            TauCeti.W1p.value (v i).1 x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
    ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i ((p_guess : MultiContinuumSpace N Ω) i)
        ((p_next : MultiContinuumSpace N Ω) i) (v i) +
      richardsExchangeIntegral Q Ω i ↑p_guess ↑p_next (v i)) = ⟪f, multiContinuumValueL N Ω v⟫_ℝ

/-- Definitional characterization of `IsCemSteadyPicardStep`. -/
@[grind =]
theorem isCemSteadyPicardStep_iff {W : Submodule ℝ (MultiContinuumSpace N Ω)}
    {f : MultiContinuumL2 N Ω} {p_guess p_next : W} :
    IsCemSteadyPicardStep W κ Q f p_guess p_next ↔
      ∀ v ∈ W,
        (∀ i : Fin N,
          IntegrableOn
              (fun x ↦ κ i x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x) *
                ⟪TauCeti.W1p.gradient ((p_next : MultiContinuumSpace N Ω) i).1 x,
                  TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
            ∀ l : Fin N, IntegrableOn
              (fun x ↦ Q i l x (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) i).1 x)
                  (TauCeti.W1p.value ((p_guess : MultiContinuumSpace N Ω) l).1 x) *
                (TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) i).1 x -
                  TauCeti.W1p.value ((p_next : MultiContinuumSpace N Ω) l).1 x) *
                TauCeti.W1p.value (v i).1 x)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
        ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i
            ((p_guess : MultiContinuumSpace N Ω) i) ((p_next : MultiContinuumSpace N Ω) i) (v i) +
          richardsExchangeIntegral Q Ω i ↑p_guess ↑p_next (v i)) =
          ⟪f, multiContinuumValueL N Ω v⟫_ℝ := by
  rfl

/-- Characterization of `IsCemSteadyPicardStep` via `coupledRichardsForm`. -/
theorem isCemSteadyPicardStep_iff_coupledRichardsForm
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (f : MultiContinuumL2 N Ω) (p_guess p_next : W) :
    IsCemSteadyPicardStep W κ Q f p_guess p_next ↔
      ∀ v : W, coupledRichardsForm hκ hQ Ω ↑p_guess ↑p_next ↑v =
        ⟪f, multiContinuumValueL N Ω ↑v⟫_ℝ := by
  rw [isCemSteadyPicardStep_iff]
  refine ⟨fun h v ↦ (coupledRichardsForm_apply hκ hQ Ω ↑p_guess ↑p_next ↑v).trans (h v.1 v.2).2,
    fun h v hv ↦ ⟨fun i ↦ ⟨integrable_richardsDiffusionIntegrand hκ Ω i
        ((p_guess : MultiContinuumSpace N Ω) i) ((p_next : MultiContinuumSpace N Ω) i) (v i),
      fun l ↦ cem_integrableOn_exchange hQ i l ↑p_guess ↑p_next (v i)⟩,
      (coupledRichardsForm_apply hκ hQ Ω ↑p_guess ↑p_next v).symm.trans (h ⟨v, hv⟩)⟩⟩

/-- Single-continuum decoupling of `IsSubspaceSteadySolution` (`Remark \ref{cemgen}`): the
inter-continuum transfer term vanishes identically at $N = 1$. -/
theorem isSubspaceSteadySolution_of_fin_one (W : Submodule ℝ (MultiContinuumSpace 1 Ω))
    {κ₁ : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Q₁ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (f : MultiContinuumL2 1 Ω) (p_sol : W) :
    IsSubspaceSteadySolution W κ₁ Q₁ f p_sol ↔
      ∀ v ∈ W,
        IntegrableOn
            (fun x ↦ κ₁ 0 x (TauCeti.W1p.value ((p_sol : MultiContinuumSpace 1 Ω) 0).1 x) *
              ⟪TauCeti.W1p.gradient ((p_sol : MultiContinuumSpace 1 Ω) 0).1 x,
                TauCeti.W1p.gradient (v 0).1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          richardsDiffusionIntegral κ₁ Ω 0 ((p_sol : MultiContinuumSpace 1 Ω) 0)
              ((p_sol : MultiContinuumSpace 1 Ω) 0) (v 0) =
            ⟪f 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ := by
  rw [isSubspaceSteadySolution_iff]
  refine forall₂_congr fun v _ ↦ ?_
  have hlhs :
      ∑ i : Fin 1, (richardsDiffusionIntegral κ₁ Ω i ((p_sol : MultiContinuumSpace 1 Ω) i)
          ((p_sol : MultiContinuumSpace 1 Ω) i) (v i) +
        richardsExchangeIntegral Q₁ Ω i ↑p_sol ↑p_sol (v i)) =
        richardsDiffusionIntegral κ₁ Ω 0 ((p_sol : MultiContinuumSpace 1 Ω) 0)
          ((p_sol : MultiContinuumSpace 1 Ω) 0) (v 0) :=
    (Fin.sum_univ_one _).trans ((congrArg (_ + ·)
      (richardsExchangeIntegral_of_subsingleton Q₁ Ω 0 ↑p_sol ↑p_sol (v 0))).trans (add_zero _))
  have hrhs : ⟪f, multiContinuumValueL 1 Ω v⟫_ℝ = ⟪f 0, TauCeti.W1p0.valueL (v 0)⟫_ℝ :=
    (inner_multiContinuumValueL_eq_sum f v).trans (Fin.sum_univ_one _)
  refine ⟨fun h ↦ ⟨(h.1 0).1, hlhs.symm.trans (h.2.trans hrhs)⟩,
    fun h ↦ ⟨fun i ↦ ?_, hlhs.trans (h.2.trans hrhs.symm)⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact ⟨h.1, fun l ↦ cem_integrableOn_exchange_fin_one 0 l ↑p_sol ↑p_sol (v 0)⟩

/-- Lax--Milgram unique solvability of the steady CEM Picard step `IsCemSteadyPicardStep` under
`IsSymmetricExchange Q` on bounded open domains ($d > 0$). -/
theorem existsUnique_subspaceSteadyPicardStep (W : Submodule ℝ (MultiContinuumSpace N Ω))
    [CompleteSpace W] (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : MultiContinuumL2 N Ω) (p_guess : W) :
    ∃! p_next : W, IsCemSteadyPicardStep W κ Q f p_guess p_next := by
  let _ : InnerProductSpace ℝ (MultiContinuumSpace N Ω) := inferInstance
  simp_rw [isCemSteadyPicardStep_iff_coupledRichardsForm W hκ hQ f p_guess,
    ← multiContinuumForcing_apply]
  exact existsUnique_subspaceBil W
    (isCoercive_coupledRichardsForm hκ hQ hQ_symm hd hΩ ↑p_guess) (multiContinuumForcing f)

private theorem steady_lp_coeFn_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    ((∑ m ∈ s, g m : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ m ∈ s, g m x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ m ∈ s, g m), ih] with x hadd hsum
    rw [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

private theorem steady_continuous_ae_rep {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] {μ : Measure α} (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (L : E →L[ℝ] Lp ℝ 2 μ) :
    ∃ eval : W → α → ℝ, (∀ x, Continuous (fun u ↦ eval u x)) ∧
      (∀ u, AEStronglyMeasurable (eval u) μ) ∧ ∀ u : W, (L (u : E) : α → ℝ) =ᵐ[μ] eval u := by
  let b := Module.finBasis ℝ W; let LW : W →L[ℝ] Lp ℝ 2 μ := L.comp W.subtypeL
  refine ⟨fun u x ↦ ∑ m : Fin (Module.finrank ℝ W), b.repr u m * LW (b m) x,
    fun x ↦ continuous_finsetSum _ fun m _ ↦
      ((b.coord m).continuous_of_finiteDimensional).mul continuous_const,
    fun u ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
      (Lp.aestronglyMeasurable _).const_mul (b.repr u m), fun u ↦ ?_⟩
  have hu : LW u = ∑ m : Fin (Module.finrank ℝ W), b.repr u m • LW (b m) := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ map_smul LW _ _
  filter_upwards [hu ▸ steady_lp_coeFn_sum Finset.univ _,
    Filter.eventually_all.mpr fun m ↦ Lp.coeFn_smul (b.repr u m) (LW (b m))] with x hx1 hx2
  exact hx1.trans (Finset.sum_congr rfl fun m _ ↦ hx2 m)

private theorem steady_continuous_coupledRichardsForm_in_state
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    (p v : MultiContinuumSpace N Ω) :
    Continuous (fun u : W ↦ coupledRichardsForm hκ hQ Ω ↑u p v) := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω
  let valProj (i : Fin N) : MultiContinuumSpace N Ω →L[ℝ] Lp ℝ 2 μ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N ↦ Lp ℝ 2 μ) i).comp
      (multiContinuumValueL N Ω)
  choose evalW hcont_evalW hmeas_evalW hae_evalW using
    fun i : Fin N ↦ steady_continuous_ae_rep W (valProj i)
  have hae_val (i : Fin N) (u : W) :
      (TauCeti.W1p.value ((u : MultiContinuumSpace N Ω) i).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
        evalW i u := by
    have h1 : valProj i (u : MultiContinuumSpace N Ω) =
        TauCeti.W1p.value ((u : MultiContinuumSpace N Ω) i).1 :=
      multiContinuumValueL_apply (u : MultiContinuumSpace N Ω) i
    exact (congrArg (fun g : Lp ℝ 2 μ ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ)) h1) ▸ hae_evalW i u
  have hdiff_cont (i : Fin N) : Continuous (fun u : W ↦
      richardsDiffusionIntegral κ Ω i ((u : MultiContinuumSpace N Ω) i) (p i) (v i)) := by
    let gp := TauCeti.W1p.gradient (p i).1; let gv := TauCeti.W1p.gradient (v i).1
    refine (continuous_of_dominated (F := fun u x ↦ κ i x (evalW i u x) * ⟪gp x, gv x⟫_ℝ)
      (bound := fun x ↦ κ_max * (‖gp x‖ * ‖gv x‖))
      (fun u ↦ (hκ.aestronglyMeasurable_comp i (hmeas_evalW i u)).mul
        (L2.integrable_inner (𝕜 := ℝ) gp gv).aestronglyMeasurable)
      (fun u ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul (hκ.norm_apply_le i x (evalW i u x))
          (norm_inner_le_norm (gp x) (gv x)) (norm_nonneg _)
          (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2)))
      (((Lp.memLp gp).norm.integrable_mul (Lp.memLp gv).norm).const_mul κ_max)
      (Filter.Eventually.of_forall fun x ↦
        ((hκ_cont i x).comp (hcont_evalW i x)).mul continuous_const)).congr fun u ↦ ?_
    rw [richardsDiffusionIntegral_def]
    exact integral_congr_ae ((hae_val i u).symm.mono fun x hx ↦ congrArg (κ i x · * _) hx)
  have hexch_cont (i : Fin N) :
      Continuous (fun u : W ↦ richardsExchangeIntegral Q Ω i ↑u p (v i)) := by
    let vp (j : Fin N) : Lp ℝ 2 μ := TauCeti.W1p.value (p j).1
    let fv : Lp ℝ 2 μ := TauCeti.W1p.value (v i).1
    have hterm (l : Fin N) : Continuous (fun u : W ↦
        ∫ x, Q i l x (evalW i u x) (evalW l u x) * (vp i x - vp l x) * fv x ∂μ) := by
      let fp : Lp ℝ 2 μ := vp i - vp l
      exact continuous_of_dominated
        (F := fun u x ↦ Q i l x (evalW i u x) (evalW l u x) * (vp i x - vp l x) * fv x)
        (bound := fun x ↦ β_max * (‖fp x‖ * ‖fv x‖))
        (fun u ↦ ((hQ.aestronglyMeasurable_comp i l (hmeas_evalW i u) (hmeas_evalW l u)).mul
          ((Lp.aestronglyMeasurable (vp i)).sub (Lp.aestronglyMeasurable (vp l)))).mul
          (Lp.aestronglyMeasurable fv))
        (fun u ↦ (Lp.coeFn_sub (vp i) (vp l)).mono fun x hx ↦ by
          have hsub : ‖vp i x - vp l x‖ = ‖fp x‖ := congrArg norm hx.symm
          rw [norm_mul, norm_mul, mul_assoc, hsub]
          exact mul_le_mul_of_nonneg_right (hQ.norm_apply_le i l x (evalW i u x) (evalW l u x))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (((Lp.memLp fp).norm.integrable_mul (Lp.memLp fv).norm).const_mul β_max)
        (Filter.Eventually.of_forall fun x ↦
          (((hQ_cont i l x).comp ((hcont_evalW i x).prodMk (hcont_evalW l x))).mul
            continuous_const).mul continuous_const)
    refine (continuous_finsetSum Finset.univ fun l _ ↦ hterm l).congr fun u ↦ ?_
    rw [richardsExchangeIntegral_def]; refine Finset.sum_congr rfl fun l _ ↦ integral_congr_ae ?_
    filter_upwards [hae_val i u, hae_val l u] with x hxi hxl
    exact congrArg (· * _ * _) (congrArg₂ (Q i l x) hxi.symm hxl.symm)
  exact (continuous_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
    (hdiff_cont i).add (hexch_cont i)).congr fun u ↦ (coupledRichardsForm_apply hκ hQ Ω _ p v).symm

private lemma uniform_coupledRichards_coercivity {d N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ α > (0 : ℝ), ∀ u p : MultiContinuumSpace N Ω,
      α * ‖p‖ ^ 2 ≤ coupledRichardsForm hκ hQ Ω u p p := by
  obtain ⟨R_dom, _, hball⟩ := hΩ.subset_ball_lt 0 0
  let r0 : Fin d := ⟨0, hd⟩
  have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), x r0 ∈ Icc (-R_dom) R_dom :=
    fun x hx ↦ by
      have hxR : ‖x r0‖ ≤ R_dom := (PiLp.norm_apply_le x r0).trans
        (by simpa [dist_zero_right] using (Metric.mem_ball.mp (hball hx)).le)
      rw [Real.norm_eq_abs] at hxR; exact abs_le.mp hxR
  refine ⟨κ_min / ((R_dom - -R_dom) ^ 2 + 1), div_pos hκ.pos (by positivity), fun u p ↦ ?_⟩
  have hpoinc := norm_multiContinuumValueL_sq_le_of_subset_slab (by linarith) hslab p
  have hnorm := norm_multiContinuumSpace_sq p
  have hgrad := coupledRichardsForm_self_ge_gradNormSq hκ hQ hQ_symm Ω u p
  have hle : κ_min / ((R_dom - -R_dom) ^ 2 + 1) * ‖p‖ ^ 2 ≤
      κ_min * multiContinuumGradNormSq p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hnorm]
    nlinarith [hκ.pos, hpoinc]
  exact hle.trans hgrad

/-- Brouwer fixed-point existence of a steady CEM-GMsFEM Galerkin weak solution
`IsSubspaceSteadySolution` on any finite-dimensional subspace `W` (including steady-sample
`multiscaleSubmodule` from `Remark \ref{cemgen}`) under `IsSymmetricExchange Q`. -/
theorem exists_subspaceSteadySolution_of_symmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    (f : MultiContinuumL2 N Ω) :
    ∃ p_sol : W, IsSubspaceSteadySolution W κ Q f p_sol := by
  let _ : InnerProductSpace ℝ (MultiContinuumSpace N Ω) := inferInstance
  obtain ⟨α, hα, hbound⟩ := uniform_coupledRichards_coercivity Ω hκ hQ hQ_symm hd hΩ
  obtain ⟨y, hy⟩ := exists_subspaceBil_fixedPoint W (coupledRichardsForm hκ hQ Ω) hα hbound
    (steady_continuous_coupledRichardsForm_in_state W hκ hQ hκ_cont hQ_cont)
    (multiContinuumForcing f)
  exact ⟨y, (isSubspaceSteadySolution_iff_coupledRichardsForm W hκ hQ f y).mpr
    fun v ↦ (hy v).trans (multiContinuumForcing_apply f ↑v)⟩

end RemarkCemGen

end Papers.arxiv_2205_11294
