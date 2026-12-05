module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.DGSEMEntropy
import Papers.arxiv_2203_11184.SGEntropyConvexity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Joint Non-Vacuity Witness for Pure-Phase Time-Derivative Entropy Inequality

Formalization of a `P = 2`, `d = 2` joint-hypothesis non-vacuity witness under standard Lean
axioms for `thm_dgsem_entropy_inequality_purePhase_hasDerivAt` (Theorem 3.1 (iv), eq. (37)) from
Abgrall, Rai, Renac (`arXiv:2203.11184`), instantiating GLL nodes/weights/differentiation matrix,
nonzero velocity, `Π₀ = 1 > 0`, non-constant initial state `U₀`, Rusanov-dissipated EC interface
flux, and linear time-varying trajectory `U s = U₀ + s • dU₀` with `dU₀ ≠ 0` and strict
entropy dissipation.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix Topology
open NumericalAnalysis.SummationByParts

/-! ### Joint Non-Vacuity Witness for `thm_dgsem_entropy_inequality_purePhase_hasDerivAt` -/

private lemma dotProduct_state_ent {d : ℕ} (u w : Fin (d + 4) → ℝ) :
    u ⬝ᵥ w = density u * density w + (momentum u ⬝ᵥ momentum w) +
      totalEnergy u * totalEnergy w + gammaParam u * gammaParam w + piParam u * piParam w := by
  calc u ⬝ᵥ w
      = mkState (density u) (momentum u) (totalEnergy u) (gammaParam u) (piParam u) ⬝ᵥ
          mkState (density w) (momentum w) (totalEnergy w) (gammaParam w) (piParam w) := by
        rw [mkState_eta, mkState_eta]
    _ = _ := dotProduct_mkState _ _ _ _ _ _ _ _ _ _

private lemma gllDiffMatrix_two_one :
    gllDiffMatrix 2 1 0 = -(1 / 2 : ℝ) ∧ gllDiffMatrix 2 1 1 = 0 ∧
      gllDiffMatrix 2 1 2 = 1 / 2 := by
  have h0 : gllRefNodes 2 0 = -1 := gllRefNodes_zero 2
  have h1 : gllRefNodes 2 1 = 0 := gllRefNodes_two_one
  have h2 : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
  have hp0 := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 2) (p := 1) (by simp)) 1
  have hp1 := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 2)
    (p := Polynomial.X) (by simp)) 1
  have hp2 := congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 2)
    (p := Polynomial.X ^ 2) (by simp)) 1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hp0 hp1 hp2
  simp only [Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero, mul_one,
    Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_pow, Polynomial.derivative_X_pow,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Polynomial.eval_mul,
    Fin.isValue, h0, h1, h2] at hp0 hp1 hp2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma gllState2Ent_admissible (i : Fin 3) :
    Admissible (mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) := by
  have hMem := gllRefNodes_mem_Icc 2 i
  have hρ1 : 1 ≤ 2 + gllRefNodes 2 i := by linarith [hMem.1]
  have hρ3 : 2 + gllRefNodes 2 i ≤ 3 := by linarith [hMem.2]
  have hρPos : 0 < density
      (mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) := by
    simp; linarith
  have hInt : internalEnergyDensity
      (mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) =
      20 - (5 / 2 : ℝ) * (2 + gllRefNodes 2 i) := by
    rw [internalEnergyDensity_def, Fin.sum_univ_two]
    simp only [density_mkState, momentum_mkState, totalEnergy_mkState, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [show (2 + gllRefNodes 2 i) ≠ 0 by linarith]
    ring
  have hpInf : pInf
      (mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) = 1 / 2 := by
    simp [pInf_def, pInfOfParams_def]; norm_num
  refine admissible_iff.mpr ⟨hρPos, ?_, by simp, by simp⟩
  rw [hpInf, hInt]; linarith

private lemma entropyVars_mono_purePhase_ent {d : ℕ} {Cv Γ₀ pi₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) {uL uR : Fin (d + 4) → ℝ}
    (huL : uL ∈ purePhaseSet d Γ₀ pi₀) (huR : uR ∈ purePhaseSet d Γ₀ pi₀) :
    0 ≤ (entropyVars Cv uR - entropyVars Cv uL) ⬝ᵥ (uR - uL) := by
  have hSub : ∀ a b : Fin (d + 4) → ℝ,
      a ∈ purePhaseSet d Γ₀ pi₀ → b ∈ purePhaseSet d Γ₀ pi₀ →
      entropyVars Cv a ⬝ᵥ (b - a) ≤ entropy Cv b - entropy Cv a := by
    intro a b ha hb
    obtain ⟨haAdm, hΓa, hPia⟩ := (mem_purePhaseSet_iff).mp ha
    obtain ⟨_, hΓb, hPib⟩ := (mem_purePhaseSet_iff).mp hb
    have hd := hasDerivAt_entropy_purePhase_dir (dU := b - a) hCv haAdm
      (by rw [gammaParam_sub, hΓb, hΓa, sub_self])
      (by rw [piParam_sub, hPib, hPia, sub_self])
    have htend : Filter.Tendsto (fun n : ℕ => slope (fun t : ℝ => entropy Cv (a + t • (b - a))) 0
        ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (entropyVars Cv a ⬝ᵥ (b - a))) := by
      have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹)
          Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (Filter.tendsto_atTop_add_const_right _ 2
            tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        · filter_upwards with n
          exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))
      exact (hasDerivAt_iff_tendsto_slope.mp hd).comp hInv
    refine le_of_tendsto htend ?_
    filter_upwards with n
    set t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hEq : a + t • (b - a) = (1 - t) • a + t • b := by
      ext c; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hConv := (convexOn_entropy_purePhase hCv hΓ hPi).2 ha hb
      (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    simp only [smul_eq_mul] at hConv
    rw [slope_def_field, sub_zero, zero_smul, add_zero, hEq, div_le_iff₀ ht0]
    linarith
  have h1 := hSub uL uR huL huR
  have h2 := hSub uR uL huR huL
  have hSwap : entropyVars Cv uR ⬝ᵥ (uL - uR) = -(entropyVars Cv uR ⬝ᵥ (uR - uL)) := by
    rw [← neg_sub uR uL, dotProduct_neg]
  rw [sub_dotProduct]
  linarith

private lemma entropyStableFluct_rusanovEC_ent {d : ℕ} {Cv Γ₀ pi₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) :
    EntropyStableFluct {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}
      (entropyFluxVec Cv) (entropyVars Cv)
      (fun uL uR n => hEC Cv uL uR n - (1 / 2 : ℝ) • (uR - uL)) dECMinus dECPlus := by
  intro uM huM uP huP n
  have huMP : uM ∈ purePhaseSet d Γ₀ pi₀ :=
    mem_purePhaseSet_iff.mpr ⟨mem_admissibleSet_iff.mp huM.1, huM.2.1, huM.2.2⟩
  have huPP : uP ∈ purePhaseSet d Γ₀ pi₀ :=
    mem_purePhaseSet_iff.mpr ⟨mem_admissibleSet_iff.mp huP.1, huP.2.1, huP.2.2⟩
  have hEC_eq := prop_EC_fluctuation_flux hCv ((mem_purePhaseSet_iff).mp huMP).1
    ((mem_purePhaseSet_iff).mp huPP).1
    (((mem_purePhaseSet_iff).mp huMP).2.1.trans ((mem_purePhaseSet_iff).mp huPP).2.1.symm)
    (((mem_purePhaseSet_iff).mp huMP).2.2.trans ((mem_purePhaseSet_iff).mp huPP).2.2.symm) n
  let hB : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ) :=
    fun uL uR n => hEC Cv uL uR n - (1 / 2 : ℝ) • (uR - uL)
  have hMin : fluctMinus hB dECMinus uM uP n =
      fluctMinus (hEC Cv) dECMinus uM uP n - (1 / 2 : ℝ) • (uP - uM) := by
    rw [fluctMinus_def, fluctMinus_def]; dsimp only [hB]; abel
  have hPls : fluctPlus hB dECPlus uM uP n =
      fluctPlus (hEC Cv) dECPlus uM uP n + (1 / 2 : ℝ) • (uP - uM) := by
    rw [fluctPlus_def, fluctPlus_def]; dsimp only [hB]; abel
  rw [hMin, hPls, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hMono := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (entropyVars_mono_purePhase_ent hCv hΓ hPi huMP huPP)
  rw [sub_dotProduct] at hMono
  linarith

/-- Joint-hypothesis non-vacuity witness (`P = 2`, `d = 2`, GLL weights/nodes/differentiation
matrix, `Cv = 1`, `Γ₀ = 1`, `Π₀ = 1 > 0`, nonzero velocity `![1, 2]`, non-constant initial state
`U₀`, and linear time-varying trajectory `U s = U₀ + s • dU₀`) for
`thm_dgsem_entropy_inequality_purePhase_hasDerivAt` at `t = 0`, establishing `dU₀ ≠ 0`, all
hypotheses, `HasDerivAt`, and the strict and nonpositive `deriv` entropy inequalities under
standard Lean axioms. -/
theorem witness_dgsem_entropy_inequality_purePhase_hasDerivAt :
    let w := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let jac : Fin 3 → Fin 3 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let metricXi : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![(1 / 2 : ℝ), 0]
    let metricEta : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![0, (1 / 2 : ℝ)]
    let JEdge : QuadEdge → Fin 3 → ℝ := fun _ _ => (1 / 2 : ℝ)
    let nEdge : QuadEdge → Fin 3 → Fin 2 → ℝ := fun e _ => match e with
      | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1]
    let hBnd : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ :=
      fun uL uR n => hEC 1 uL uR n - (1 / 2 : ℝ) • (uR - uL)
    let U₀ : Fin 3 → Fin 3 → Fin 6 → ℝ := fun i _ =>
      mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1
    let uPlus : ℝ → QuadEdge → Fin 3 → Fin 6 → ℝ := fun _ _ k => U₀ k 0
    let dU₀ : Fin 3 → Fin 3 → Fin 6 → ℝ := fun i j =>
      -(w i * w j * jac i j)⁻¹ • dgsemSpatialResidual w (hEC 1) dECMinus dECPlus
        hBnd dECMinus metricXi metricEta JEdge nEdge U₀ (uPlus 0) i j
    let U : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun s i j => U₀ i j + s • dU₀ i j
    let dU : ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ := fun _ i j => dU₀ i j
    U 0 0 0 ≠ U 0 2 0 ∧
    dU₀ ≠ 0 ∧
    velocity (U 0 0 0) ≠ 0 ∧
    0 < piParam (U 0 0 0) ∧
    (∀ k l : Fin 3, w k * gllDiffMatrix 2 k l + w l * gllDiffMatrix 2 l k =
      (if k = Fin.last 2 ∧ l = Fin.last 2 then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0)) ∧
    (∀ k : Fin 3, 0 ≤ w k) ∧
    elementVolume w jac ≠ 0 ∧
    (∀ e : QuadEdge, ∀ k : Fin 3, 0 ≤ JEdge e k) ∧
    EdgeMetricLink metricXi metricEta JEdge nEdge ∧
    (∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0) ∧
    EntropyStableFluct {u ∈ admissibleSet 2 | gammaParam u = 1 ∧ piParam u = 1}
      (entropyFluxVec 1) (entropyVars 1) hBnd dECMinus dECPlus ∧
    dgsemSemiDiscrete w jac (hEC 1) dECMinus dECPlus hBnd dECMinus
      metricXi metricEta JEdge nEdge U dU uPlus 0 ∧
    (∀ i j : Fin 3,
      Admissible (U 0 i j) ∧ gammaParam (U 0 i j) = 1 ∧ piParam (U 0 i j) = 1) ∧
    (∀ e : QuadEdge, ∀ k : Fin 3,
      Admissible (uPlus 0 e k) ∧ gammaParam (uPlus 0 e k) = 1 ∧ piParam (uPlus 0 e k) = 1) ∧
    (∀ i j : Fin 3, HasDerivAt (fun s => U s i j) (dU 0 i j) 0) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin 3,
      gammaParam (U s i j) = 1 ∧ piParam (U s i j) = 1) ∧
    HasDerivAt (fun s => cellAverage w jac (fun i j => entropy 1 (U s i j)))
      (cellAverage w jac (fun i j => entropyVars 1 (U 0 i j) ⬝ᵥ dU 0 i j)) 0 ∧
    elementVolume w jac *
        deriv (fun s => cellAverage w jac (fun i j => entropy 1 (U s i j))) 0 +
      ∑ e : QuadEdge, ∑ k : Fin 3, w k * JEdge e k *
        entropyNumerFlux (entropyFluxVec 1) (entropyVars 1)
          (fluctMinus hBnd dECMinus) (fluctPlus hBnd dECPlus)
          (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k) < 0 ∧
    elementVolume w jac *
        deriv (fun s => cellAverage w jac (fun i j => entropy 1 (U s i j))) 0 +
      ∑ e : QuadEdge, ∑ k : Fin 3, w k * JEdge e k *
        entropyNumerFlux (entropyFluxVec 1) (entropyVars 1)
          (fluctMinus hBnd dECMinus) (fluctPlus hBnd dECPlus)
          (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k) ≤ 0 := by
  intro w jac metricXi metricEta JEdge nEdge hBnd U₀ uPlus dU₀ U dU
  have hwPos : ∀ i : Fin 3, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2)
  have hSBP := gllSBP (by omega : 1 ≤ 2)
  have hVolNe : elementVolume w jac ≠ 0 :=
    elementVolume_ne_zero hwPos (fun _ _ => by norm_num [jac])
  have hLink : EdgeMetricLink metricXi metricEta JEdge nEdge := by
    rw [EdgeMetricLink_iff]
    refine ⟨fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;>
      ext dir <;> fin_cases dir <;> simp [metricXi, metricEta, JEdge, nEdge]
  have hMet20 : ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0 := by
    intro i j
    dsimp only [metricXi, metricEta]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul, zero_add,
      ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  have hES := entropyStableFluct_rusanovEC_ent (d := 2) (Cv := 1) (Γ₀ := 1) (pi₀ := 1)
    zero_lt_one zero_lt_one zero_le_one
  have hU₀ : ∀ i j : Fin 3,
      Admissible (U₀ i j) ∧ gammaParam (U₀ i j) = 1 ∧ piParam (U₀ i j) = 1 := fun i _ =>
    ⟨gllState2Ent_admissible i, by simp [U₀], by simp [U₀]⟩
  have hΓPi_tilde : ∀ uL uR : Fin 6 → ℝ, ∀ n : Fin 2 → ℝ,
      gammaParam uL = 1 → gammaParam uR = 1 → piParam uL = 1 → piParam uR = 1 →
      gammaParam (fluctTilde (hEC 1) dECMinus dECPlus uL uR n) = 0 ∧
        piParam (fluctTilde (hEC 1) dECMinus dECPlus uL uR n) = 0 := by
    intro uL uR n hΓL hΓR hPiL hPiR
    rw [fluctTilde_def, fluctMinus_def, fluctPlus_def, dECMinus_def, dECPlus_def]
    simp [gammaParam_hEC, piParam_hEC, gammaParam_physFluxDot, piParam_physFluxDot,
      gammaParam_dCPMinus, piParam_dCPMinus, gammaParam_dCPPlus, piParam_dCPPlus,
      hΓL, hΓR, hPiL, hPiR]
  have hΓPi_bnd : ∀ uL uR : Fin 6 → ℝ, ∀ n : Fin 2 → ℝ,
      gammaParam uL = 1 → gammaParam uR = 1 → piParam uL = 1 → piParam uR = 1 →
      gammaParam (fluctMinus hBnd dECMinus uL uR n) = 0 ∧
        piParam (fluctMinus hBnd dECMinus uL uR n) = 0 := by
    intro uL uR n hΓL hΓR hPiL hPiR
    rw [fluctMinus_def, dECMinus_def]
    simp [hBnd, gammaParam_hEC, piParam_hEC, gammaParam_physFluxDot, piParam_physFluxDot,
      gammaParam_dCPMinus, piParam_dCPMinus, hΓL, hΓR, hPiL, hPiR]
  have hΓdU : ∀ i j : Fin 3, gammaParam (dU₀ i j) = 0 := by
    intro i j
    dsimp only [dU₀]
    rw [gammaParam_smul, dgsemSpatialResidual_def, dgsemVolumeFluctSum_def, gammaParam_add,
      gammaParam_smul, gammaParam_sum, gammaParam_sum]
    have hV : ∀ k : Fin 3, gammaParam (gllDiffMatrix 2 i k •
          fluctTilde (hEC 1) dECMinus dECPlus (U₀ i j) (U₀ k j) (normalAvgXi metricXi i k j) +
        gllDiffMatrix 2 j k •
          fluctTilde (hEC 1) dECMinus dECPlus (U₀ i j) (U₀ i k) (normalAvgEta metricEta i j k)) =
        0 := fun k => by
      rw [gammaParam_add, gammaParam_smul, gammaParam_smul,
        (hΓPi_tilde (U₀ i j) (U₀ k j) _ (hU₀ i j).2.1 (hU₀ k j).2.1
          (hU₀ i j).2.2 (hU₀ k j).2.2).1,
        (hΓPi_tilde (U₀ i j) (U₀ i k) _ (hU₀ i j).2.1 (hU₀ i k).2.1
          (hU₀ i j).2.2 (hU₀ i k).2.2).1,
        mul_zero, mul_zero, add_zero]
    have hB : ∀ e : QuadEdge, gammaParam (∑ k : Fin 3, (phiEdge 2 e i j k * w k * JEdge e k) •
        fluctMinus hBnd dECMinus (U₀ i j) (uPlus 0 e k) (nEdge e k)) = 0 := fun e => by
      rw [gammaParam_sum]
      exact Finset.sum_eq_zero fun k _ => by
        rw [gammaParam_smul,
          (hΓPi_bnd (U₀ i j) (uPlus 0 e k) _ (hU₀ i j).2.1 (hU₀ k 0).2.1
            (hU₀ i j).2.2 (hU₀ k 0).2.2).1,
          mul_zero]
    rw [Finset.sum_eq_zero (fun k _ => hV k), Finset.sum_eq_zero (fun e _ => hB e)]
    ring
  have hPidU : ∀ i j : Fin 3, piParam (dU₀ i j) = 0 := by
    intro i j
    dsimp only [dU₀]
    rw [piParam_smul, dgsemSpatialResidual_def, dgsemVolumeFluctSum_def, piParam_add,
      piParam_smul, piParam_sum, piParam_sum]
    have hV : ∀ k : Fin 3, piParam (gllDiffMatrix 2 i k •
          fluctTilde (hEC 1) dECMinus dECPlus (U₀ i j) (U₀ k j) (normalAvgXi metricXi i k j) +
        gllDiffMatrix 2 j k •
          fluctTilde (hEC 1) dECMinus dECPlus (U₀ i j) (U₀ i k) (normalAvgEta metricEta i j k)) =
        0 := fun k => by
      rw [piParam_add, piParam_smul, piParam_smul,
        (hΓPi_tilde (U₀ i j) (U₀ k j) _ (hU₀ i j).2.1 (hU₀ k j).2.1
          (hU₀ i j).2.2 (hU₀ k j).2.2).2,
        (hΓPi_tilde (U₀ i j) (U₀ i k) _ (hU₀ i j).2.1 (hU₀ i k).2.1
          (hU₀ i j).2.2 (hU₀ i k).2.2).2,
        mul_zero, mul_zero, add_zero]
    have hB : ∀ e : QuadEdge, piParam (∑ k : Fin 3, (phiEdge 2 e i j k * w k * JEdge e k) •
        fluctMinus hBnd dECMinus (U₀ i j) (uPlus 0 e k) (nEdge e k)) = 0 := fun e => by
      rw [piParam_sum]
      exact Finset.sum_eq_zero fun k _ => by
        rw [piParam_smul,
          (hΓPi_bnd (U₀ i j) (uPlus 0 e k) _ (hU₀ i j).2.1 (hU₀ k 0).2.1
            (hU₀ i j).2.2 (hU₀ k 0).2.2).2,
          mul_zero]
    rw [Finset.sum_eq_zero (fun k _ => hV k), Finset.sum_eq_zero (fun e _ => hB e)]
    ring
  have hU0_eq : U 0 = U₀ := by ext i j c; simp [U]
  have hU : ∀ i j : Fin 3,
      Admissible (U 0 i j) ∧ gammaParam (U 0 i j) = 1 ∧ piParam (U 0 i j) = 1 := fun i j => by
    rw [hU0_eq]; exact hU₀ i j
  have huPlus : ∀ e : QuadEdge, ∀ k : Fin 3,
      Admissible (uPlus 0 e k) ∧ gammaParam (uPlus 0 e k) = 1 ∧ piParam (uPlus 0 e k) = 1 :=
    fun _ k => hU₀ k 0
  have hSemi : dgsemSemiDiscrete w jac (hEC 1) dECMinus dECPlus hBnd dECMinus
      metricXi metricEta JEdge nEdge U dU uPlus 0 := by
    rw [dgsemSemiDiscrete_def]
    intro i j
    have hm : w i * w j * jac i j ≠ 0 :=
      (mul_pos (mul_pos (hwPos i) (hwPos j)) (by norm_num [jac])).ne'
    rw [hU0_eq]
    dsimp only [dU, dU₀]
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hm, neg_smul, one_smul, neg_add_cancel]
  have hOde : ∀ i j : Fin 3, HasDerivAt (fun s => U s i j) (dU 0 i j) 0 := fun i j => by
    simpa [U, dU] using ((hasDerivAt_id (0 : ℝ)).smul_const (dU₀ i j)).const_add (U₀ i j)
  have hPureNbhd : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin 3,
      gammaParam (U s i j) = 1 ∧ piParam (U s i j) = 1 :=
    Filter.Eventually.of_forall fun s i j =>
      ⟨by simp [U, U₀, hΓdU i j], by simp [U, U₀, hPidU i j]⟩
  have hNonConst : U 0 0 0 ≠ U 0 2 0 := by
    intro h
    have hd := congrArg density h
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [U, U₀, zero_smul, add_zero, density_mkState, gllRefNodes_zero, hLast] at hd
    norm_num at hd
  have hv0 : velocity (U 0 0 0) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    have hρ : density (U 0 0 0) ≠ 0 := (hU 0 0).1.density_ne_zero
    simp only [U, U₀, zero_smul, add_zero, velocity_def, momentum_mkState, density_mkState,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0
    norm_num at h0
  have hdU_ne : dU₀ ≠ 0 := by
    have hPhi11 : ∀ e : QuadEdge, ∀ k : Fin 3, phiEdge 2 e 1 1 k = 0 := by
      intro e k
      rw [phiEdge_apply, ite_eq_right_iff]
      intro h
      cases e <;> simp only [edgeNode_xiNeg, edgeNode_xiPos, edgeNode_etaNeg,
        edgeNode_etaPos, Prod.mk.injEq] at h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.2 (by decide)
      · exact absurd h.2 (by decide)
    have hVelU₀ : ∀ i j : Fin 3, velocity (U₀ i j) = ![1, 2] := fun i j => by
      have hρ : 2 + gllRefNodes 2 i ≠ 0 := by
        have h0 := (hU₀ i j).1.density_ne_zero
        simpa [U₀] using h0
      ext dir; fin_cases dir <;>
        simp [U₀, velocity_def, momentum_mkState, density_mkState, hρ]
    have hFluctDens : ∀ a b : Fin 3,
        density (fluctTilde (hEC 1) dECMinus dECPlus (U₀ 1 1) (U₀ a b)
          (normalAvgXi metricXi 1 a 1)) =
          Real.logarithmicMean (density (U₀ 1 1)) (density (U₀ a b)) - 2 := fun a b => by
      have hSym :
          hEC 1 (U₀ a b) (U₀ 1 1) (normalAvgXi metricXi 1 a 1) =
            hEC 1 (U₀ 1 1) (U₀ a b) (normalAvgXi metricXi 1 a 1) :=
        isSymmetricFlux_hEC 2 1 (normalAvgXi metricXi 1 a 1) (U₀ a b) (Set.mem_univ _)
          (U₀ 1 1) (Set.mem_univ _)
      rw [fluctTilde_def, fluctMinus_def, fluctPlus_def, dECMinus_def, dECPlus_def, hSym]
      have hn : normalAvgXi metricXi 1 a 1 = ![(1 / 2 : ℝ), 0] := by
        ext dir; fin_cases dir <;> simp [normalAvgXi_apply, metricXi]; norm_num
      have hρ1 : density (U₀ 1 1) = 2 := by
        simp [U₀, gllRefNodes_two_one]
      have hvdot : vecArithMean (velocity (U₀ 1 1)) (velocity (U₀ a b)) ⬝ᵥ
          normalAvgXi metricXi 1 a 1 = 1 / 2 := by
        rw [hVelU₀ 1 1, hVelU₀ a b, vecArithMean_self, hn, dotProduct, Fin.sum_univ_two]
        norm_num
      have hfdot : density (physFluxDot (U₀ 1 1) (normalAvgXi metricXi 1 a 1)) = 1 := by
        rw [physFluxDot_apply (hU₀ 1 1).1.density_ne_zero, density_mkState, hρ1, hVelU₀ 1 1, hn,
          dotProduct, Fin.sum_univ_two]
        norm_num
      simp only [density_sub, density_add, density_hEC, density_dCPMinus, density_dCPPlus,
        hvdot, hfdot, add_zero]
      ring
    have hEtaZero : ∀ k : Fin 3,
        fluctTilde (hEC 1) dECMinus dECPlus (U₀ 1 1) (U₀ 1 k) (normalAvgEta metricEta 1 1 k) =
          0 := fun k => by
      have hEq : U₀ 1 k = U₀ 1 1 := rfl
      have hCons : hEC 1 (U₀ 1 1) (U₀ 1 1) (normalAvgEta metricEta 1 1 k) =
          physFluxDot (U₀ 1 1) (normalAvgEta metricEta 1 1 k) :=
        isConsistentFlux_hEC (d := 2) zero_lt_one (normalAvgEta metricEta 1 1 k) (U₀ 1 1)
          (mem_admissibleSet_iff.mpr (hU₀ 1 1).1)
      rw [hEq, fluctTilde_def, fluctMinus_def, fluctPlus_def, dECMinus_def, dECPlus_def,
        dCPMinus_self, dCPPlus_self, hCons]
      simp only [sub_self, add_zero]
    have hDensRes :
        density (dgsemSpatialResidual w (hEC 1) dECMinus dECPlus hBnd dECMinus
          metricXi metricEta JEdge nEdge U₀ (uPlus 0) 1 1) =
          w 1 * w 1 * ((1 / 2 : ℝ) *
            (Real.logarithmicMean 2 3 - Real.logarithmicMean 2 1)) := by
      rw [dgsemSpatialResidual_def, dgsemVolumeFluctSum_def, density_add, density_smul,
        density_sum]
      have hB0 : density (∑ e : QuadEdge, ∑ k : Fin 3, (phiEdge 2 e 1 1 k * w k * JEdge e k) •
          fluctMinus hBnd dECMinus (U₀ 1 1) (uPlus 0 e k) (nEdge e k)) = 0 := by
        rw [density_sum]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [density_sum]
        exact Finset.sum_eq_zero fun k _ => by rw [density_smul, hPhi11 e k]; ring
      rw [hB0, add_zero]
      congr 1
      simp_rw [density_add, density_smul, hEtaZero, density_zero, mul_zero, add_zero, hFluctDens]
      rw [Fin.sum_univ_three]
      obtain ⟨hD0, hD1, hD2⟩ := gllDiffMatrix_two_one
      have hn0 : density (U₀ 0 1) = 1 := by simp [U₀, gllRefNodes_zero]; norm_num
      have hn1 : density (U₀ 1 1) = 2 := by simp [U₀, gllRefNodes_two_one]
      have hn2 : density (U₀ 2 1) = 3 := by
        have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
        simp [U₀, hLast]; norm_num
      rw [hD0, hD1, hD2, hn0, hn1, hn2]
      ring
    have hL21 : Real.logarithmicMean 2 1 ≤ 3 / 2 := by
      have h := Real.logarithmicMean_le_add_div_two (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have hL23 : 2 ≤ Real.logarithmicMean 2 3 :=
      le_trans (le_min le_rfl (by norm_num))
        (Real.min_le_logarithmicMean (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3))
    have hDens_neg : density (dU₀ 1 1) < 0 := by
      dsimp only [dU₀]
      rw [density_smul, hDensRes]
      have hw1 : 0 < w 1 := hwPos 1
      have hjac1 : jac 1 1 = 1 / 4 := rfl
      have hpos1 : 0 < (w 1 * w 1 * jac 1 1)⁻¹ := inv_pos.mpr (by positivity)
      have hpos2 : 0 < w 1 * w 1 * ((1 / 2 : ℝ) *
          (Real.logarithmicMean 2 3 - Real.logarithmicMean 2 1)) :=
        mul_pos (mul_pos hw1 hw1) (by linarith)
      nlinarith
    intro hZero
    have h0 : density (dU₀ 1 1) = 0 := by rw [hZero]; simp
    linarith
  obtain ⟨hHasDeriv, hIneqLe⟩ := thm_dgsem_entropy_inequality_purePhase_hasDerivAt
    (by omega : 1 ≤ 2) w jac hSBP (fun k => (hwPos k).le) hVolNe zero_lt_one
    hBnd dECMinus dECPlus metricXi metricEta JEdge (fun _ _ => by norm_num [JEdge])
    nEdge hLink hMet20 hES U dU uPlus 0 hSemi hU huPlus hOde hPureNbhd
  have hIneqStrict :
      elementVolume w jac *
          deriv (fun s => cellAverage w jac (fun i j => entropy 1 (U s i j))) 0 +
        ∑ e : QuadEdge, ∑ k : Fin 3, w k * JEdge e k *
          entropyNumerFlux (entropyFluxVec 1) (entropyVars 1)
            (fluctMinus hBnd dECMinus) (fluctPlus hBnd dECPlus)
            (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k) < 0 := by
    let ΩPure : Set (Fin 6 → ℝ) := {u ∈ admissibleSet 2 | gammaParam u = 1 ∧ piParam u = 1}
    have hConsVol : ConsistentFluctuations ΩPure (hEC 1) dECMinus dECPlus := fun u hu n =>
      ⟨isConsistentFlux_hEC zero_lt_one n u hu.1, dECMinus_self u n, dECPlus_self u n⟩
    have hECVol : EntropyConservativeFluct ΩPure
        (entropyFluxVec 1) (entropyVars 1) (hEC 1) dECMinus dECPlus := fun uM huM uP huP n =>
      prop_EC_fluctuation_flux zero_lt_one (mem_admissibleSet_iff.mp huM.1)
        (mem_admissibleSet_iff.mp huP.1) (huM.2.1.trans huP.2.1.symm)
        (huM.2.2.trans huP.2.2.symm) n
    have hProd := dgsem_entropy_production_eq (by omega : 1 ≤ 2) w jac hSBP hVolNe
      (entropyFluxVec 1) (entropyVars 1) (hEC 1) dECMinus dECPlus hBnd dECMinus dECPlus
      metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hECVol U dU uPlus 0 hSemi
      (fun i j => ⟨mem_admissibleSet_iff.mpr (hU i j).1, (hU i j).2⟩)
    rw [hHasDeriv.deriv, hProd]
    let diss : QuadEdge → Fin 3 → ℝ := fun e k =>
      w k * JEdge e k *
        ((entropyVars 1 (edgeState 2 (U 0) e k) ⬝ᵥ
            fluctMinus hBnd dECMinus (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k) +
          entropyVars 1 (uPlus 0 e k) ⬝ᵥ
            fluctPlus hBnd dECPlus (edgeState 2 (U 0) e k) (uPlus 0 e k) (nEdge e k)) -
         (entropyFluxVec 1 (uPlus 0 e k) - entropyFluxVec 1 (edgeState 2 (U 0) e k)) ⬝ᵥ
           nEdge e k)
    have hDissNonneg : ∀ e : QuadEdge, ∀ k : Fin 3, 0 ≤ diss e k := fun e k => by
      have hEdgeU : edgeState 2 (U 0) e k ∈ ΩPure := by
        rw [edgeState_apply]
        exact ⟨mem_admissibleSet_iff.mpr (hU _ _).1, (hU _ _).2⟩
      have huP : uPlus 0 e k ∈ ΩPure :=
        ⟨mem_admissibleSet_iff.mpr (huPlus e k).1, (huPlus e k).2⟩
      have hES_ek := hES (edgeState 2 (U 0) e k) hEdgeU (uPlus 0 e k) huP (nEdge e k)
      exact mul_nonneg (mul_nonneg (hwPos k).le (by norm_num [JEdge])) (sub_nonneg.mpr hES_ek)
    have hDissXi2 : 0 < diss .xiNeg 2 := by
      have hEdgeEq : edgeState 2 (U 0) .xiNeg 2 = U₀ 0 0 := by
        rw [edgeState_apply, edgeNode_xiNeg, hU0_eq]
      have huPEq : uPlus 0 .xiNeg 2 = U₀ 2 0 := rfl
      have hEC_02 := prop_EC_fluctuation_flux (d := 2) zero_lt_one
        (hU₀ 0 0).1 (hU₀ 2 0).1 ((hU₀ 0 0).2.1.trans (hU₀ 2 0).2.1.symm)
        ((hU₀ 0 0).2.2.trans (hU₀ 2 0).2.2.symm) (nEdge .xiNeg 2)
      have hMin : fluctMinus hBnd dECMinus (U₀ 0 0) (U₀ 2 0) (nEdge .xiNeg 2) =
          fluctMinus (hEC 1) dECMinus (U₀ 0 0) (U₀ 2 0) (nEdge .xiNeg 2) -
            (1 / 2 : ℝ) • (U₀ 2 0 - U₀ 0 0) := by
        rw [fluctMinus_def, fluctMinus_def]; dsimp only [hBnd]; abel
      have hPls : fluctPlus hBnd dECPlus (U₀ 0 0) (U₀ 2 0) (nEdge .xiNeg 2) =
          fluctPlus (hEC 1) dECPlus (U₀ 0 0) (U₀ 2 0) (nEdge .xiNeg 2) +
            (1 / 2 : ℝ) • (U₀ 2 0 - U₀ 0 0) := by
        rw [fluctPlus_def, fluctPlus_def]; dsimp only [hBnd]; abel
      have hTermEq :
          (entropyVars 1 (U₀ 0 0) ⬝ᵥ fluctMinus hBnd dECMinus (U₀ 0 0) (U₀ 2 0) (nEdge .xiNeg 2) +
            entropyVars 1 (U₀ 2 0) ⬝ᵥ fluctPlus hBnd dECPlus (U₀ 0 0) (U₀ 2 0) (nEdge .xiNeg 2)) -
           (entropyFluxVec 1 (U₀ 2 0) - entropyFluxVec 1 (U₀ 0 0)) ⬝ᵥ nEdge .xiNeg 2 =
            (1 / 2 : ℝ) * ((entropyVars 1 (U₀ 2 0) - entropyVars 1 (U₀ 0 0)) ⬝ᵥ
              (U₀ 2 0 - U₀ 0 0)) := by
        rw [hMin, hPls, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← hEC_02, sub_dotProduct]
        ring
      have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
      have hρ0 : density (U₀ 0 0) = 1 := by simp [U₀, gllRefNodes_zero]; norm_num
      have hρ2 : density (U₀ 2 0) = 3 := by simp [U₀, hLast]; norm_num
      have hv0_eq : velocity (U₀ 0 0) = ![1, 2] := by
        ext dir; fin_cases dir <;> simp [U₀, gllRefNodes_zero, velocity_def] <;> norm_num
      have hv2_eq : velocity (U₀ 2 0) = ![1, 2] := by
        ext dir; fin_cases dir <;> simp [U₀, hLast, velocity_def] <;> norm_num
      have hp0 : pressure (U₀ 0 0) + pInf (U₀ 0 0) = 17 := by
        simp [pressure_def, internalEnergyDensity_def, pInf_def, pInfOfParams_def, U₀,
          gllRefNodes_zero, Fin.sum_univ_two]
        norm_num
      have hp2 : pressure (U₀ 2 0) + pInf (U₀ 2 0) = 12 := by
        simp [pressure_def, internalEnergyDensity_def, pInf_def, pInfOfParams_def, U₀,
          hLast, Fin.sum_univ_two]
        norm_num
      have hγ0 : gamma (U₀ 0 0) = 2 := by
        simp [gamma_def, gammaOfGamma_def, U₀]; norm_num
      have hγ2 : gamma (U₀ 2 0) = 2 := by
        simp [gamma_def, gammaOfGamma_def, U₀]; norm_num
      have hζ0 : zeta 1 (U₀ 0 0) = 1 / 17 := by
        rw [zeta_def, hγ0, hρ0, hp0]; norm_num
      have hζ2 : zeta 1 (U₀ 2 0) = 1 / 4 := by
        rw [zeta_def, hγ2, hρ2, hp2]; norm_num
      have hs0 : specificEntropyState 1 (U₀ 0 0) = Real.log 17 := by
        rw [specificEntropyState_eq_log_pressure (hU₀ 0 0).1, hp0, hρ0, hγ0, Real.log_one]; ring
      have hs2 : specificEntropyState 1 (U₀ 2 0) = Real.log 12 - 2 * Real.log 3 := by
        rw [specificEntropyState_eq_log_pressure (hU₀ 2 0).1, hp2, hρ2, hγ2]; ring
      have hDotPos :
          0 < (entropyVars 1 (U₀ 2 0) - entropyVars 1 (U₀ 0 0)) ⬝ᵥ (U₀ 2 0 - U₀ 0 0) := by
        rw [dotProduct_state_ent]
        have hmDot : momentum (entropyVars 1 (U₀ 2 0) - entropyVars 1 (U₀ 0 0)) ⬝ᵥ
            momentum (U₀ 2 0 - U₀ 0 0) = 5 * (1 / 4 - 1 / 17) + 5 * (1 / 4 - 1 / 17) := by
          rw [dotProduct, Fin.sum_univ_two]
          simp_rw [momentum_sub, momentum_entropyVars, hv0_eq, hv2_eq, hζ0, hζ2]
          simp [U₀, gllRefNodes_zero, hLast]
          ring
        simp only [density_sub, totalEnergy_sub, gammaParam_sub, piParam_sub,
          density_entropyVars, totalEnergy_entropyVars, gammaParam_entropyVars,
          piParam_entropyVars, hγ0, hγ2, hρ0, hρ2, hs0, hs2, hζ0, hζ2, hv0_eq, hv2_eq,
          hmDot, U₀]
        simp only [totalEnergy_mkState, gammaParam_mkState, piParam_mkState, sub_self, mul_zero,
          add_zero, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hlog1 : Real.log 12 < Real.log 17 := Real.log_lt_log (by norm_num) (by norm_num)
        have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        linarith
      dsimp only [diss]
      rw [hEdgeEq, huPEq, hTermEq]
      have hw2 : 0 < w 2 := hwPos 2
      have hJ2 : 0 < JEdge .xiNeg 2 := by norm_num [JEdge]
      positivity
    have hSumPos : 0 < ∑ e : QuadEdge, ∑ k : Fin 3, diss e k := by
      have h1 : diss .xiNeg 2 ≤ ∑ k : Fin 3, diss .xiNeg k :=
        Finset.single_le_sum (fun k _ => hDissNonneg .xiNeg k) (Finset.mem_univ 2)
      have h2 : (∑ k : Fin 3, diss .xiNeg k) ≤ ∑ e : QuadEdge, ∑ k : Fin 3, diss e k :=
        Finset.single_le_sum (fun e _ => Finset.sum_nonneg fun k _ => hDissNonneg e k)
          (Finset.mem_univ QuadEdge.xiNeg)
      linarith
    have hNeg : -(1 / 2 : ℝ) * ∑ e : QuadEdge, ∑ k : Fin 3, diss e k < 0 := by linarith
    exact hNeg
  exact ⟨hNonConst, hdU_ne, hv0, by simp [U, U₀], hSBP, fun k => (hwPos k).le, hVolNe,
    fun _ _ => by norm_num [JEdge], hLink, hMet20, hES, hSemi, hU, huPlus, hOde, hPureNbhd,
    hHasDeriv, hIneqStrict, hIneqLe⟩

end

end Papers.arxiv_2203_11184
