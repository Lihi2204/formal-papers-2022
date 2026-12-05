module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Panagiotopoulos, Jens Starke, Jan
   Sieber, Wolfram Just, "Continuation with Non-invasive Control Schemes: Revealing Unstable
   States in a Pedestrian Evacuation Scenario", arXiv:2203.02484,
   https://arxiv.org/abs/2203.02484, DOI: https://doi.org/10.1137/22m1482032. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02484.Defs
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Slow-Dimension Analysis, Reduced Hurwitz Criteria, and Singular Perturbation

This module formalizes the single-slow-dimension analysis of non-invasive control-based
continuation from `arXiv:2203.02484` under standard Lean axioms, covering:

1. Algebraic properties of the spectral projection `stableProj`, eigenvector normalization under
   partial observability, and sign constancy of continuous nonvanishing scalars on closed
   intervals.
2. Equilibrium-branch tangency via the chain rule, quantitative `O(ε)` bounds on the stable
   projection of the branch tangent and output-gradient approximation, and the exact geometric
   orientation decomposition of the reduced determinant.
3. Necessary and sufficient Hurwitz stability and gain-existence criteria for the reduced 2D
   washout-filter (`washoutSlowJac`), parameter-control (`paramSlowJac`), and zero-in-equilibrium
   (`zieSlowJac`) slow-manifold Jacobians, including the quantitative gain lower bound for
   parameter control and the arbitrarily-small output gain theorem for ZIE control.
4. A full-dimensional two-timescale singular-perturbation Hurwitz theorem proved via block
   Lyapunov equations from `PaperLib.Analysis.Matrix.HurwitzLyapunov` and
   `PaperLib.Optimization.Control.Riccati.ContinuousExistence`, specialized to the full ZIE
   block Jacobian.
5. Secant-orthogonality and parameter-control gain-bound inequalities for the pedestrian-flow
   continuation setup.

## Main declarations

- `Papers.arxiv_2203_02484.stableProj_mul_self`,
  `Papers.arxiv_2203_02484.stableProj_mulVec_vC`,
  `Papers.arxiv_2203_02484.wC_vecMul_stableProj`,
  `Papers.arxiv_2203_02484.wC_dotProduct_stableProj_mulVec`,
  `Papers.arxiv_2203_02484.stableProj_comm_fx`,
  `Papers.arxiv_2203_02484.spectral_split_eq`,
  `Papers.arxiv_2203_02484.exists_rescaled_slow_eigenvectors`,
  `Papers.arxiv_2203_02484.sign_constant_of_continuousOn_ne_zero`.
- `Papers.arxiv_2203_02484.branch_tangent_eq_of_isEquilibriumBranch`,
  `Papers.arxiv_2203_02484.branch_tangency_center`,
  `Papers.arxiv_2203_02484.branch_tangency_stable_eq`,
  `Papers.arxiv_2203_02484.norm_stableProj_branch_tangent_le`,
  `Papers.arxiv_2203_02484.output_tangent_approx_center`,
  `Papers.arxiv_2203_02484.output_branch_orthogonality_bound`,
  `Papers.arxiv_2203_02484.det_paramSlowJac_orthogonal_decomp`,
  `Papers.arxiv_2203_02484.exists_orientation_det_decomp`.
- `Papers.arxiv_2203_02484.isHurwitzStable_washoutSlowJac_iff`,
  `Papers.arxiv_2203_02484.isHurwitzStable_washoutSlowJac_of_pos_iff`,
  `Papers.arxiv_2203_02484.isHurwitzStable_washoutSlowJac_of_neg_iff`,
  `Papers.arxiv_2203_02484.not_isHurwitzStable_washoutSlowJac_zero`,
  `Papers.arxiv_2203_02484.exists_isHurwitzStable_washoutSlowJac_iff`,
  `Papers.arxiv_2203_02484.exists_isHurwitzStable_washoutSlowJac_iff_ne_zero`.
- `Papers.arxiv_2203_02484.isHurwitzStable_paramSlowJac_iff`,
  `Papers.arxiv_2203_02484.exists_isHurwitzStable_paramSlowJac_iff`.
- `Papers.arxiv_2203_02484.isHurwitzStable_zieSlowJac_iff`,
  `Papers.arxiv_2203_02484.exists_isHurwitzStable_zieSlowJac_iff`,
  `Papers.arxiv_2203_02484.not_isHurwitzStable_zieSlowJac_zero_gains`,
  `Papers.arxiv_2203_02484.isHurwitzStable_zieSlowJac_of_neg_zero_output_gain`,
  `Papers.arxiv_2203_02484.abs_gain_lower_bound_paramControl`,
  `Papers.arxiv_2203_02484.zie_exists_arbitrarily_small_output_gain`.
- `Papers.arxiv_2203_02484.isHurwitzStable_twoTimescale_block_of_small_eps`,
  `Papers.arxiv_2203_02484.isHurwitzStable_fullZie_of_zieSlowJac_and_small_eps`.
- `Papers.arxiv_2203_02484.secant_orthogonal_to_control_line`,
  `Papers.arxiv_2203_02484.paramControl_pedestrian_gain_bounds`.

## Source correspondence

Compiled source `Pedestrian_flows_revised.tex` (`arXiv:2203.02484`):
- , ,  (L1058–1135): spectral
  projection identities, eigenvector rescaling, and sign constancy.
- , , ,
   (L1163–1193): 2D washout-filter Hurwitz criteria and fold singularity.
- , ,  (L1220–1238):
  2D parameter-control Hurwitz criteria.
- , , , ,
   (L1239–1298): branch tangency, repaired stable-projection
  equation, output approximation, and geometric orientation decomposition.
- , ,
  (L1345–1436): 2D ZIE Hurwitz criteria, zero-gain counterexample, and quantitative gain advantage.
- ,  (L1760–1773, 1897–1901): pedestrian-flow
  secant orthogonality and parameter-control gain bounds.
-/

public section

open Matrix

namespace Papers.arxiv_2203_02484

/-! ### 1. Spectral Projection, Eigenvector Normalization, and Partial Observability -/

section SpectralProjection

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The spectral projection annihilates the slow right eigenvector `vC` when `wC · vC = 1`. -/
theorem stableProj_mulVec_vC {vC wC : n → R} (hnorm : wC ⬝ᵥ vC = 1) :
    stableProj vC wC *ᵥ vC = 0 := by
  rw [stableProj_mulVec, hnorm, one_smul, sub_self]

/-- Left multiplication by `wC` annihilates `stableProj vC wC` when `wC · vC = 1`. -/
theorem wC_vecMul_stableProj {vC wC : n → R} (hnorm : wC ⬝ᵥ vC = 1) :
    wC ᵥ* stableProj vC wC = 0 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, stableProj_apply, Pi.zero_apply, mul_sub,
    Finset.sum_sub_distrib]
  have h1 : ∑ i : n, wC i * (1 : Matrix n n R) i j = wC j := by
    simp [Matrix.one_apply]
  have h2 : ∑ i : n, wC i * (vC i * wC j) = (wC ⬝ᵥ vC) * wC j := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2, hnorm, one_mul, sub_self]

/-- The image of `stableProj vC wC` is orthogonal to `wC` when `wC · vC = 1`. -/
theorem wC_dotProduct_stableProj_mulVec {vC wC : n → R} (hnorm : wC ⬝ᵥ vC = 1) (x : n → R) :
    wC ⬝ᵥ (stableProj vC wC *ᵥ x) = 0 := by
  rw [Matrix.dotProduct_mulVec, wC_vecMul_stableProj hnorm, zero_dotProduct]

/-- The spectral projection `stableProj vC wC` is idempotent when `wC · vC = 1`. -/
theorem stableProj_mul_self {vC wC : n → R} (hnorm : wC ⬝ᵥ vC = 1) :
    stableProj vC wC * stableProj vC wC = stableProj vC wC := by
  rw [stableProj_def]
  have hsq : Matrix.vecMulVec vC wC * Matrix.vecMulVec vC wC = Matrix.vecMulVec vC wC := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hsum : ∑ k : n, vC i * wC k * (vC k * wC j) = vC i * (wC ⬝ᵥ vC) * wC j := by
      rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, hnorm, mul_one]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hsq]
  abel

/-- The spectral projection commutes with `fx` whenever `vC` and `wC` are right and left
eigenvectors of `fx` for the same eigenvalue `lamC`. -/
theorem stableProj_comm_fx {fx : Matrix n n R} {lamC : R} {vC wC : n → R}
    (hv : fx *ᵥ vC = lamC • vC) (hw : wC ᵥ* fx = lamC • wC) :
    stableProj vC wC * fx = fx * stableProj vC wC := by
  rw [stableProj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hleft : ∑ k : n, vC i * wC k * fx k j = vC i * (wC ᵥ* fx) j := by
    rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hright : ∑ k : n, fx i k * (vC k * wC j) = (fx *ᵥ vC) i * wC j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hleft, hright, hw, hv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Decomposition of any state vector into its slow component along `vC` and its projection onto
`ker wCᵀ`. -/
theorem spectral_split_eq (vC wC x : n → R) :
    x = (wC ⬝ᵥ x) • vC + stableProj vC wC *ᵥ x := by
  rw [stableProj_mulVec, add_sub_cancel]

end SpectralProjection

section RescalingAndSign

/-- Under partial linear observability `gx · vC ≠ 0`, the slow right and left eigenvectors can be
rescaled to `vC' = (gx · vC)⁻¹ • vC` and `wC' = (gx · vC) • wC`, preserving `HasSingleSlowMode`
while enforcing the output normalization `gx · vC' = 1`. -/
theorem exists_rescaled_slow_eigenvectors {n : Type*} [Fintype n]
    {fx : Matrix n n ℝ} {lamC cSpec cSt eps : ℝ} {vC wC gx : n → ℝ}
    (hslow : HasSingleSlowMode fx lamC vC wC cSpec cSt eps)
    (hobs : HasPartialObservability gx vC) :
    ∃ vC' wC' : n → ℝ,
      vC' = (gx ⬝ᵥ vC)⁻¹ • vC ∧
      wC' = (gx ⬝ᵥ vC) • wC ∧
      HasSingleSlowMode fx lamC vC' wC' cSpec cSt eps ∧
      gx ⬝ᵥ vC' = 1 := by
  have hs : gx ⬝ᵥ vC ≠ 0 := hasPartialObservability_iff.mp hobs
  obtain ⟨hv, hw, hnorm, hcSpec, hcSt, heps, hspec, hinv⟩ := hasSingleSlowMode_iff.mp hslow
  set s : ℝ := gx ⬝ᵥ vC
  refine ⟨s⁻¹ • vC, s • wC, rfl, rfl, ?_, ?_⟩
  · rw [hasSingleSlowMode_iff]
    refine ⟨?_, ?_, ?_, hcSpec, hcSt, heps, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hv, smul_comm]
    · rw [Matrix.smul_vecMul, hw, smul_comm]
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm, mul_one,
        mul_inv_cancel₀ hs]
    · intro μ v hv0 horth heig
      have horth' : (algebraMap ℝ ℂ ∘ wC) ⬝ᵥ v = 0 := by
        have hcomp : (algebraMap ℝ ℂ ∘ (s • wC)) ⬝ᵥ v =
            algebraMap ℝ ℂ s * ((algebraMap ℝ ℂ ∘ wC) ⬝ᵥ v) := by
          simp only [dotProduct, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
            Finset.mul_sum, mul_assoc]
        rw [hcomp] at horth
        have hsC : algebraMap ℝ ℂ s ≠ 0 := Complex.ofReal_ne_zero.mpr hs
        exact (mul_eq_zero.mp horth).resolve_left hsC
      exact hspec μ v hv0 horth' heig
    · intro v horth
      rw [smul_dotProduct, smul_eq_mul] at horth
      exact hinv v ((mul_eq_zero.mp horth).resolve_left hs)
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hs]

/-- A continuous nonvanishing real-valued function on a closed interval `[sMin, sMax]` has constant
strict sign on the entire interval. -/
theorem sign_constant_of_continuousOn_ne_zero {h : ℝ → ℝ} {sMin sMax : ℝ}
    (hcont : ContinuousOn h (Set.Icc sMin sMax))
    (hne : ∀ s ∈ Set.Icc sMin sMax, h s ≠ 0) :
    (∀ s ∈ Set.Icc sMin sMax, 0 < h s) ∨ (∀ s ∈ Set.Icc sMin sMax, h s < 0) := by
  by_cases hle : sMin ≤ sMax
  · have hmin_mem : sMin ∈ Set.Icc sMin sMax := ⟨le_rfl, hle⟩
    rcases lt_or_gt_of_ne (hne sMin hmin_mem) with hneg | hpos
    · right
      intro s hs
      by_contra hnot
      have hspos : 0 < h s := lt_of_le_of_ne (not_lt.mp hnot) (hne s hs).symm
      have hsub : Set.Icc sMin s ⊆ Set.Icc sMin sMax := fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
      have h0mem : (0 : ℝ) ∈ Set.Icc (h sMin) (h s) := ⟨hneg.le, hspos.le⟩
      obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hs.1 (hcont.mono hsub) h0mem
      exact hne t (hsub ht) htz
    · left
      intro s hs
      by_contra hnot
      have hsneg : h s < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hne s hs)
      have hsub : Set.Icc sMin s ⊆ Set.Icc sMin sMax := fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
      have h0mem : (0 : ℝ) ∈ Set.Icc (h s) (h sMin) := ⟨hsneg.le, hpos.le⟩
      obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hs.1 (hcont.mono hsub) h0mem
      exact hne t (hsub ht) htz
  · left
    intro s hs
    exact absurd (hs.1.trans hs.2) hle

end RescalingAndSign

/-! ### 2. Equilibrium-Branch Tangency and Geometric Orientation -/

section BranchTangency

/-- Differentiating an equilibrium branch `f(x_eq(s), μ_eq(s), 0) = 0` at an interior point `s`
yields the tangent relation `fx *ᵥ xEq' + μEq' • fμ = 0`. -/
theorem branch_tangent_eq_of_isEquilibriumBranch {n n_u : Type*} [Fintype n]
    {f : (n → ℝ) → ℝ → (n_u → ℝ) → (n → ℝ)} {sMin sMax s : ℝ}
    {xEq : ℝ → n → ℝ} {μEq : ℝ → ℝ} {xEq' fμ : n → ℝ} {μEq' : ℝ}
    {fx : Matrix n n ℝ} {L : ((n → ℝ) × ℝ) →L[ℝ] (n → ℝ)}
    (hbranch : IsEquilibriumBranch f sMin sMax xEq μEq)
    (hs : s ∈ Set.Ioo sMin sMax)
    (hf : HasFDerivAt (fun z : (n → ℝ) × ℝ ↦ f z.1 z.2 0) L (xEq s, μEq s))
    (hL : ∀ dx dμ, L (dx, dμ) = fx *ᵥ dx + dμ • fμ)
    (hx : HasDerivAt xEq xEq' s) (hμ : HasDerivAt μEq μEq' s) :
    fx *ᵥ xEq' + μEq' • fμ = 0 := by
  have hcomp : HasDerivAt (fun t ↦ f (xEq t) (μEq t) 0) (L (xEq', μEq')) s := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt s (hx.prodMk hμ)
  have hev : (fun t ↦ f (xEq t) (μEq t) 0) =ᶠ[nhds s] fun _ ↦ (0 : n → ℝ) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact isEquilibriumBranch_iff.mp hbranch t ⟨ht.1.le, ht.2.le⟩
  have hzero : HasDerivAt (fun t ↦ f (xEq t) (μEq t) 0) 0 s :=
    (hasDerivAt_const s (0 : n → ℝ)).congr_of_eventuallyEq hev
  rw [← hL xEq' μEq']
  exact hcomp.unique hzero

/-- Projecting the equilibrium-branch tangent equation onto the left slow eigenvector `wC` gives
`lamC * (wC · xEq') + (wC · fμ) * μEq' = 0`. -/
theorem branch_tangency_center {n : Type*} [Fintype n]
    {fx : Matrix n n ℝ} {lamC μEq' : ℝ} {wC xEq' fμ : n → ℝ}
    (hw : wC ᵥ* fx = lamC • wC) (htan : fx *ᵥ xEq' + μEq' • fμ = 0) :
    lamC * (wC ⬝ᵥ xEq') + (wC ⬝ᵥ fμ) * μEq' = 0 := by
  have hdot : wC ⬝ᵥ (fx *ᵥ xEq' + μEq' • fμ) = 0 := by rw [htan, dotProduct_zero]
  rw [dotProduct_add, Matrix.dotProduct_mulVec, hw, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hdot
  linarith

/-- Exact projection of the equilibrium-branch tangent equation onto `ker wCᵀ`, retaining the
sign and factor `μEq'`. -/
theorem branch_tangency_stable_eq {n : Type*} [Fintype n] [DecidableEq n]
    {fx : Matrix n n ℝ} {lamC μEq' : ℝ} {vC wC xEq' fμ : n → ℝ}
    (hv : fx *ᵥ vC = lamC • vC) (hw : wC ᵥ* fx = lamC • wC)
    (htan : fx *ᵥ xEq' + μEq' • fμ = 0) :
    fx *ᵥ (stableProj vC wC *ᵥ xEq') = -(μEq' • (stableProj vC wC *ᵥ fμ)) := by
  have hfx : fx *ᵥ xEq' = -(μEq' • fμ) := eq_neg_of_add_eq_zero_left htan
  calc
    fx *ᵥ (stableProj vC wC *ᵥ xEq') = (fx * stableProj vC wC) *ᵥ xEq' := by
      rw [Matrix.mulVec_mulVec]
    _ = (stableProj vC wC * fx) *ᵥ xEq' := by rw [← stableProj_comm_fx hv hw]
    _ = stableProj vC wC *ᵥ (fx *ᵥ xEq') := by rw [Matrix.mulVec_mulVec]
    _ = stableProj vC wC *ᵥ (-(μEq' • fμ)) := by rw [hfx]
    _ = -(μEq' • (stableProj vC wC *ᵥ fμ)) := by rw [Matrix.mulVec_neg, Matrix.mulVec_smul]

/-- Quantitative `O(eps)` upper bound on the stable-subspace projection of the equilibrium-branch
tangent vector under `HasSingleSlowMode`. -/
theorem norm_stableProj_branch_tangent_le {n : Type*} [Fintype n] [DecidableEq n]
    {fx : Matrix n n ℝ} {lamC cSpec cSt eps μEq' : ℝ} {vC wC xEq' fμ : n → ℝ}
    (hslow : HasSingleSlowMode fx lamC vC wC cSpec cSt eps)
    (htan : fx *ᵥ xEq' + μEq' • fμ = 0) :
    ‖stableProj vC wC *ᵥ xEq'‖ ≤ eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'| := by
  obtain ⟨hv, hw, hnorm, _, _, _, _, hinv⟩ := hasSingleSlowMode_iff.mp hslow
  have horth : wC ⬝ᵥ (stableProj vC wC *ᵥ xEq') = 0 :=
    wC_dotProduct_stableProj_mulVec hnorm xEq'
  have hle := hinv (stableProj vC wC *ᵥ xEq') horth
  rw [branch_tangency_stable_eq hv hw htan, norm_neg, norm_smul, Real.norm_eq_abs] at hle
  linarith

private theorem abs_dotProduct_le_sum_abs_mul_norm {n : Type*} [Fintype n] (a v : n → ℝ) :
    |a ⬝ᵥ v| ≤ (∑ i : n, |a i|) * ‖v‖ := by
  rw [dotProduct, Finset.sum_mul]
  calc
    |∑ i : n, a i * v i| ≤ ∑ i : n, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : n, |a i| * |v i| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : n, |a i| * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hvi : |v i| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm v i
      exact mul_le_mul_of_nonneg_left hvi (abs_nonneg _)

/-- Exact decomposition and `O(eps)` approximation of the output tangent `yEq' = gx · xEq'` by
the center-direction component `wC · xEq'` under the normalization `gx · vC = 1`. -/
theorem output_tangent_approx_center {n : Type*} [Fintype n] [DecidableEq n]
    {fx : Matrix n n ℝ} {lamC cSpec cSt eps μEq' yEq' : ℝ} {vC wC gx xEq' fμ : n → ℝ}
    (hslow : HasSingleSlowMode fx lamC vC wC cSpec cSt eps)
    (hgx : gx ⬝ᵥ vC = 1) (htan : fx *ᵥ xEq' + μEq' • fμ = 0) (hy : yEq' = gx ⬝ᵥ xEq') :
    yEq' = wC ⬝ᵥ xEq' + gx ⬝ᵥ (stableProj vC wC *ᵥ xEq') ∧
      |yEq' - wC ⬝ᵥ xEq'| ≤
        (∑ i : n, |gx i|) * eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'| := by
  have hy_eq : yEq' = wC ⬝ᵥ xEq' + gx ⬝ᵥ (stableProj vC wC *ᵥ xEq') := by
    rw [hy]
    conv_lhs => rw [spectral_split_eq vC wC xEq']
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hgx, mul_one]
  refine ⟨hy_eq, ?_⟩
  have hdiff : yEq' - wC ⬝ᵥ xEq' = gx ⬝ᵥ (stableProj vC wC *ᵥ xEq') := by linarith
  rw [hdiff]
  have hsum_nonneg : 0 ≤ ∑ i : n, |gx i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hbound := norm_stableProj_branch_tangent_le hslow htan
  calc
    |gx ⬝ᵥ (stableProj vC wC *ᵥ xEq')|
      ≤ (∑ i : n, |gx i|) * ‖stableProj vC wC *ᵥ xEq'‖ :=
        abs_dotProduct_le_sum_abs_mul_norm gx _
    _ ≤ (∑ i : n, |gx i|) * (eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'|) :=
        mul_le_mul_of_nonneg_left hbound hsum_nonneg
    _ = (∑ i : n, |gx i|) * eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'| := by ring

/-- Quantitative `O(eps)` approximate orthogonality between `(lamC, wC · fμ)` and the
output-parameter equilibrium curve tangent `(yEq', μEq')`. -/
theorem output_branch_orthogonality_bound {n : Type*} [Fintype n] [DecidableEq n]
    {fx : Matrix n n ℝ} {lamC cSpec cSt eps μEq' yEq' : ℝ} {vC wC gx xEq' fμ : n → ℝ}
    (hslow : HasSingleSlowMode fx lamC vC wC cSpec cSt eps)
    (hgx : gx ⬝ᵥ vC = 1) (htan : fx *ᵥ xEq' + μEq' • fμ = 0) (hy : yEq' = gx ⬝ᵥ xEq') :
    |lamC * yEq' + (wC ⬝ᵥ fμ) * μEq'| ≤
      |lamC| * (∑ i : n, |gx i|) * eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'| := by
  obtain ⟨_, hw, _, _, _, _, _, _⟩ := hasSingleSlowMode_iff.mp hslow
  have hcenter := branch_tangency_center hw htan
  have happrox := (output_tangent_approx_center hslow hgx htan hy).2
  have hrewrite : lamC * yEq' + (wC ⬝ᵥ fμ) * μEq' = lamC * (yEq' - wC ⬝ᵥ xEq') := by linarith
  rw [hrewrite, abs_mul]
  calc
    |lamC| * |yEq' - wC ⬝ᵥ xEq'|
      ≤ |lamC| * ((∑ i : n, |gx i|) * eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'|) :=
        mul_le_mul_of_nonneg_left happrox (abs_nonneg _)
    _ = |lamC| * (∑ i : n, |gx i|) * eps * cSt * ‖stableProj vC wC *ᵥ fμ‖ * |μEq'| := by ring

/-- Exact orthogonal decomposition of `(lamC, wFμ)` and the reduced determinant
`lamC * kStμ - wFμ * kStY` relative to any nonzero planar tangent `(y', μ')`. -/
theorem det_paramSlowJac_orthogonal_decomp {lamC wFμ y' μ' kStY kStμ : ℝ}
    (hne : y' ^ 2 + μ' ^ 2 ≠ 0) :
    let r := lamC * y' + wFμ * μ'
    let q := lamC * μ' - wFμ * y'
    lamC = (q / (y' ^ 2 + μ' ^ 2)) * μ' + (r / (y' ^ 2 + μ' ^ 2)) * y' ∧
    wFμ = -(q / (y' ^ 2 + μ' ^ 2)) * y' + (r / (y' ^ 2 + μ' ^ 2)) * μ' ∧
    lamC * kStμ - wFμ * kStY =
      (q / (y' ^ 2 + μ' ^ 2)) * (μ' * kStμ + y' * kStY) +
      (r / (y' ^ 2 + μ' ^ 2)) * (y' * kStμ - μ' * kStY) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hne]; ring

/-- Orientation decomposition of the reduced determinant: whenever `lamC * μ' - wFμ * y' ≠ 0`,
there exist a strictly positive scale `p > 0` and an orientation sign `σ ∈ {-1, 1}` expressing
the determinant in terms of `σ * (μ' * kStμ + y' * kStY)` plus the orthogonality residual. -/
theorem exists_orientation_det_decomp {lamC wFμ y' μ' : ℝ}
    (hne : y' ^ 2 + μ' ^ 2 ≠ 0) (hq : lamC * μ' - wFμ * y' ≠ 0) :
    ∃ p σ : ℝ, 0 < p ∧ (σ = 1 ∨ σ = -1) ∧
      (lamC * μ' - wFμ * y') / (y' ^ 2 + μ' ^ 2) = p * σ ∧
      ∀ kStY kStμ : ℝ,
        lamC * kStμ - wFμ * kStY =
          p * σ * (μ' * kStμ + y' * kStY) +
          ((lamC * y' + wFμ * μ') / (y' ^ 2 + μ' ^ 2)) * (y' * kStμ - μ' * kStY) := by
  set d : ℝ := y' ^ 2 + μ' ^ 2
  set q : ℝ := lamC * μ' - wFμ * y'
  have hd_pos : 0 < d := lt_of_le_of_ne (by positivity) hne.symm
  have hp_pos : 0 < |q| / d := div_pos (abs_pos.mpr hq) hd_pos
  rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
  · refine ⟨|q| / d, -1, hp_pos, Or.inr rfl, ?_, ?_⟩
    · rw [abs_of_neg hq_neg]; ring
    · intro kStY kStμ
      have hdec := (det_paramSlowJac_orthogonal_decomp (lamC := lamC) (wFμ := wFμ)
        (kStY := kStY) (kStμ := kStμ) hne).2.2
      rw [hdec, abs_of_neg hq_neg]
      ring
  · refine ⟨|q| / d, 1, hp_pos, Or.inl rfl, ?_, ?_⟩
    · rw [abs_of_pos hq_pos]; ring
    · intro kStY kStμ
      have hdec := (det_paramSlowJac_orthogonal_decomp (lamC := lamC) (wFμ := wFμ)
        (kStY := kStY) (kStμ := kStμ) hne).2.2
      rw [hdec, abs_of_pos hq_pos]
      ring

end BranchTangency

/-! ### 3. Reduced 2D Washout-Filter Hurwitz Criteria -/

section WashoutHurwitz

/-- Necessary and sufficient Hurwitz stability criterion for the reduced 2D washout-filter
slow-manifold Jacobian `washoutSlowJac`. -/
theorem isHurwitzStable_washoutSlowJac_iff (lamC wFu kSt kWo : ℝ) :
    (washoutSlowJac lamC wFu kSt kWo).IsHurwitzStable ↔
      lamC + kWo + wFu * kSt < 0 ∧ 0 < lamC * kWo := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_washoutSlowJac, det_washoutSlowJac]

/-- Reduced washout-filter Hurwitz stability criterion on an unstable branch (`0 < lamC`). -/
theorem isHurwitzStable_washoutSlowJac_of_pos_iff {lamC : ℝ} (hlam : 0 < lamC)
    (wFu kSt kWo : ℝ) :
    (washoutSlowJac lamC wFu kSt kWo).IsHurwitzStable ↔
      lamC + kWo < (-wFu) * kSt ∧ 0 < kWo := by
  rw [isHurwitzStable_washoutSlowJac_iff, mul_pos_iff_of_pos_left hlam]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Reduced washout-filter Hurwitz stability criterion on a stable branch (`lamC < 0`). -/
theorem isHurwitzStable_washoutSlowJac_of_neg_iff {lamC : ℝ} (hlam : lamC < 0)
    (wFu kSt kWo : ℝ) :
    (washoutSlowJac lamC wFu kSt kWo).IsHurwitzStable ↔
      lamC + kWo < (-wFu) * kSt ∧ kWo < 0 := by
  rw [isHurwitzStable_washoutSlowJac_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    by_contra hk
    have hk_nn : 0 ≤ kWo := not_lt.mp hk
    have hprod : lamC * kWo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam.le hk_nn
    linarith
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, mul_pos_of_neg_of_neg hlam h2⟩

/-- At a fold bifurcation (`lamC = 0`), the reduced washout-filter Jacobian is never Hurwitz
stable for any choice of control gains. -/
theorem not_isHurwitzStable_washoutSlowJac_zero (wFu kSt kWo : ℝ) :
    ¬ (washoutSlowJac 0 wFu kSt kWo).IsHurwitzStable := by
  rw [isHurwitzStable_washoutSlowJac_iff]
  simp

/-- Complete characterization of when stabilizing washout-filter gains `(kSt, kWo)` exist. -/
theorem exists_isHurwitzStable_washoutSlowJac_iff (lamC wFu : ℝ) :
    (∃ kSt kWo : ℝ, (washoutSlowJac lamC wFu kSt kWo).IsHurwitzStable) ↔
      lamC < 0 ∨ (0 < lamC ∧ wFu ≠ 0) := by
  constructor
  · rintro ⟨kSt, kWo, hstab⟩
    rw [isHurwitzStable_washoutSlowJac_iff] at hstab
    rcases lt_trichotomy lamC 0 with hneg | rfl | hpos
    · exact Or.inl hneg
    · simp at hstab
    · refine Or.inr ⟨hpos, ?_⟩
      intro hw
      have hkWo : 0 < kWo := (mul_pos_iff_of_pos_left hpos).mp hstab.2
      rw [hw, zero_mul, add_zero] at hstab
      linarith
  · rintro (hneg | ⟨hpos, hw⟩)
    · refine ⟨0, -1, ?_⟩
      rw [isHurwitzStable_washoutSlowJac_iff]
      exact ⟨by linarith, by nlinarith⟩
    · refine ⟨-(lamC + 2) / wFu, 1, ?_⟩
      rw [isHurwitzStable_washoutSlowJac_iff]
      have hmul : wFu * (-(lamC + 2) / wFu) = -(lamC + 2) := mul_div_cancel₀ _ hw
      rw [hmul]
      exact ⟨by linarith, by linarith⟩

/-- Under partial controllability `wFu ≠ 0`, stabilizing washout-filter gains exist if and only
if `lamC ≠ 0`. -/
theorem exists_isHurwitzStable_washoutSlowJac_iff_ne_zero {lamC wFu : ℝ} (hw : wFu ≠ 0) :
    (∃ kSt kWo : ℝ, (washoutSlowJac lamC wFu kSt kWo).IsHurwitzStable) ↔ lamC ≠ 0 := by
  rw [exists_isHurwitzStable_washoutSlowJac_iff]
  constructor
  · rintro (hneg | ⟨hpos, _⟩)
    · exact ne_of_lt hneg
    · exact ne_of_gt hpos
  · intro hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inl hneg
    · exact Or.inr ⟨hpos, hw⟩

end WashoutHurwitz

/-! ### 4. Reduced 2D Parameter-Control Hurwitz Criteria -/

section ParamControlHurwitz

/-- Necessary and sufficient Hurwitz stability criterion for the reduced 2D parameter-control
slow-manifold Jacobian `paramSlowJac`. -/
theorem isHurwitzStable_paramSlowJac_iff (lamC wFμ kStY kStμ : ℝ) :
    (paramSlowJac lamC wFμ kStY kStμ).IsHurwitzStable ↔
      kStμ < -lamC ∧ 0 < lamC * kStμ - wFμ * kStY := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_paramSlowJac, det_paramSlowJac]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Complete characterization of when stabilizing parameter-control gains `(kStY, kStμ)` exist:
either `wFμ ≠ 0` or the uncontrolled slow mode is already stable (`lamC < 0`). -/
theorem exists_isHurwitzStable_paramSlowJac_iff (lamC wFμ : ℝ) :
    (∃ kStY kStμ : ℝ, (paramSlowJac lamC wFμ kStY kStμ).IsHurwitzStable) ↔
      wFμ ≠ 0 ∨ lamC < 0 := by
  constructor
  · rintro ⟨kStY, kStμ, hstab⟩
    rw [isHurwitzStable_paramSlowJac_iff] at hstab
    by_cases hw : wFμ = 0
    · right
      rw [hw, zero_mul, sub_zero] at hstab
      by_contra hnot
      have hlam : 0 ≤ lamC := not_lt.mp hnot
      have hkμ : kStμ < 0 := by linarith
      have hprod : lamC * kStμ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hkμ.le
      linarith
    · exact Or.inl hw
  · rintro (hw | hneg)
    · refine ⟨(lamC * (-lamC - 1) - 1) / wFμ, -lamC - 1, ?_⟩
      rw [isHurwitzStable_paramSlowJac_iff]
      have hmul : wFμ * ((lamC * (-lamC - 1) - 1) / wFμ) = lamC * (-lamC - 1) - 1 :=
        mul_div_cancel₀ _ hw
      rw [hmul]
      exact ⟨by linarith, by linarith⟩
    · refine ⟨0, -1, ?_⟩
      rw [isHurwitzStable_paramSlowJac_iff]
      exact ⟨by linarith, by nlinarith⟩

end ParamControlHurwitz

/-! ### 5. Reduced 2D ZIE Hurwitz Criteria and Quantitative Gain Advantage -/

section ZIEHurwitz

/-- Necessary and sufficient Hurwitz stability criterion for the reduced 2D zero-in-equilibrium
slow-manifold Jacobian `zieSlowJac`. -/
theorem isHurwitzStable_zieSlowJac_iff (lamC wFμ wFu a kStY kStμ : ℝ) :
    (zieSlowJac lamC wFμ wFu a kStY kStμ).IsHurwitzStable ↔
      kStμ + a * wFu * kStY < -lamC ∧ 0 < lamC * kStμ - wFμ * kStY := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_zieSlowJac, det_zieSlowJac]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Complete characterization of when stabilizing ZIE gains `(a, kStY, kStμ)` exist: violated
only at codimension-two events (`wFμ = 0`, `lamC ≥ 0`, and `lamC = 0 ∨ wFu = 0`). -/
theorem exists_isHurwitzStable_zieSlowJac_iff (lamC wFμ wFu : ℝ) :
    (∃ a kStY kStμ : ℝ, (zieSlowJac lamC wFμ wFu a kStY kStμ).IsHurwitzStable) ↔
      wFμ ≠ 0 ∨ (lamC ≠ 0 ∧ wFu ≠ 0) ∨ lamC < 0 := by
  constructor
  · rintro ⟨a, kStY, kStμ, hstab⟩
    rw [isHurwitzStable_zieSlowJac_iff] at hstab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hwμ, hmid, hlam_nonneg⟩
    rw [hwμ, zero_mul, sub_zero] at hstab
    rcases eq_or_lt_of_le hlam_nonneg with rfl | hlam_pos
    · simp at hstab
    · have hwu : wFu = 0 := hmid (ne_of_gt hlam_pos)
      rw [hwu, mul_zero, zero_mul, add_zero] at hstab
      have hkμ : kStμ < 0 := by linarith
      have hprod : lamC * kStμ < 0 := mul_neg_of_pos_of_neg hlam_pos hkμ
      linarith
  · rintro (hwμ | ⟨hlam_ne, hwu⟩ | hlam_neg)
    · obtain ⟨kStY, kStμ, hstab⟩ :=
        (exists_isHurwitzStable_paramSlowJac_iff lamC wFμ).mpr (Or.inl hwμ)
      refine ⟨0, kStY, kStμ, ?_⟩
      rwa [zieSlowJac_zero]
    · rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
      · obtain ⟨kStY, kStμ, hstab⟩ :=
          (exists_isHurwitzStable_paramSlowJac_iff lamC wFμ).mpr (Or.inr hlam_neg)
        refine ⟨0, kStY, kStμ, ?_⟩
        rwa [zieSlowJac_zero]
      · set kStμ : ℝ := (|wFμ| + 1) / lamC
        set a : ℝ := -(lamC + kStμ + 1) / wFu
        refine ⟨a, 1, kStμ, ?_⟩
        rw [isHurwitzStable_zieSlowJac_iff]
        have h1 : a * wFu * 1 = -(lamC + kStμ + 1) := by
          dsimp only [a]
          rw [mul_one, div_mul_cancel₀ _ hwu]
        have h2 : lamC * kStμ = |wFμ| + 1 := mul_div_cancel₀ _ (ne_of_gt hlam_pos)
        have h3 : wFμ ≤ |wFμ| := le_abs_self wFμ
        rw [h1, h2]
        exact ⟨by linarith, by linarith⟩
    · obtain ⟨kStY, kStμ, hstab⟩ :=
        (exists_isHurwitzStable_paramSlowJac_iff lamC wFμ).mpr (Or.inr hlam_neg)
      refine ⟨0, kStY, kStμ, ?_⟩
      rwa [zieSlowJac_zero]

/-- Zero feedback gains `(kStY, kStμ) = (0, 0)` never render `zieSlowJac` Hurwitz stable, since
the augmented parameter mode has a zero eigenvalue (`det A_ZIE = 0`). -/
theorem not_isHurwitzStable_zieSlowJac_zero_gains (lamC wFμ wFu a : ℝ) :
    ¬ (zieSlowJac lamC wFμ wFu a 0 0).IsHurwitzStable := by
  rw [isHurwitzStable_zieSlowJac_iff]
  simp

/-- On a stable branch (`lamC < 0`), vanishing output gain `kStY = 0` paired with any strictly
negative parameter gain `kStμ < 0` stabilizes `zieSlowJac` without requiring `wFu ≠ 0`. -/
theorem isHurwitzStable_zieSlowJac_of_neg_zero_output_gain {lamC kStμ : ℝ}
    (hlam : lamC < 0) (hkμ : kStμ < 0) (wFμ wFu a : ℝ) :
    (zieSlowJac lamC wFμ wFu a 0 kStμ).IsHurwitzStable := by
  rw [isHurwitzStable_zieSlowJac_iff]
  refine ⟨by linarith, ?_⟩
  rw [mul_zero, sub_zero]
  exact mul_pos_of_neg_of_neg hlam hkμ

/-- Quantitative lower bound on the parameter-control output gain on an unstable branch
(`0 < lamC`, `wFμ ≠ 0`): any stabilizing gains must satisfy `kStμ < -lamC` and
`lamC ^ 2 / |wFμ| < |kStY|`. -/
theorem abs_gain_lower_bound_paramControl {lamC wFμ kStY kStμ : ℝ}
    (hlam : 0 < lamC) (hw : wFμ ≠ 0)
    (hstab : (paramSlowJac lamC wFμ kStY kStμ).IsHurwitzStable) :
    kStμ < -lamC ∧ lamC ^ 2 / |wFμ| < |kStY| := by
  obtain ⟨hkμ, hdet⟩ := (isHurwitzStable_paramSlowJac_iff lamC wFμ kStY kStμ).mp hstab
  refine ⟨hkμ, ?_⟩
  have hprod : lamC * kStμ < -(lamC ^ 2) := by nlinarith
  have hneg : lamC ^ 2 < -(wFμ * kStY) := by linarith
  have habs : -(wFμ * kStY) ≤ |wFμ| * |kStY| := by
    rw [← abs_mul]
    exact neg_le_abs _
  have hlt : lamC ^ 2 < |wFμ| * |kStY| := lt_of_lt_of_le hneg habs
  rw [div_lt_iff₀ (abs_pos.mpr hw)]
  linarith

/-- Quantitative advantage of ZIE control over pure parameter control: on an unstable branch
(`0 < lamC`) with partial input controllability (`wFu ≠ 0`), for any tolerance `ε > 0` and any
positive parameter gain `kStμ > 0`, there exist `a` and `kStY` with `0 < |kStY| < ε` that make
`zieSlowJac` Hurwitz stable. -/
theorem zie_exists_arbitrarily_small_output_gain {lamC wFμ wFu ε kStμ : ℝ}
    (hlam : 0 < lamC) (hwu : wFu ≠ 0) (hε : 0 < ε) (hkμ : 0 < kStμ) :
    ∃ a kStY : ℝ, 0 < |kStY| ∧ |kStY| < ε ∧
      (zieSlowJac lamC wFμ wFu a kStY kStμ).IsHurwitzStable := by
  have hdenom : 0 < 2 * (|wFμ| + 1) := by positivity
  set kStY : ℝ := min (ε / 2) ((lamC * kStμ) / (2 * (|wFμ| + 1)))
  have hkY_pos : 0 < kStY := lt_min (by linarith) (div_pos (mul_pos hlam hkμ) hdenom)
  have hkY_ne : kStY ≠ 0 := ne_of_gt hkY_pos
  have hkY_le_eps : kStY ≤ ε / 2 := min_le_left _ _
  have hkY_le_det : kStY ≤ (lamC * kStμ) / (2 * (|wFμ| + 1)) := min_le_right _ _
  set a : ℝ := -(lamC + kStμ + 1) / (wFu * kStY)
  refine ⟨a, kStY, ?_, ?_, ?_⟩
  · rwa [abs_of_pos hkY_pos]
  · rw [abs_of_pos hkY_pos]
    linarith
  · rw [isHurwitzStable_zieSlowJac_iff]
    refine ⟨?_, ?_⟩
    · have hprod : a * wFu * kStY = -(lamC + kStμ + 1) := by
        dsimp only [a]
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hwu hkY_ne)]
      rw [hprod]
      linarith
    · have hwmul : wFμ * kStY ≤ (lamC * kStμ) / 2 := by
        have h1 : wFμ * kStY ≤ (|wFμ| + 1) * kStY := by
          have hle : wFμ ≤ |wFμ| + 1 := by linarith [le_abs_self wFμ]
          exact mul_le_mul_of_nonneg_right hle hkY_pos.le
        have h2 : (|wFμ| + 1) * kStY ≤ (lamC * kStμ) / 2 := by
          calc
            (|wFμ| + 1) * kStY ≤ (|wFμ| + 1) * ((lamC * kStμ) / (2 * (|wFμ| + 1))) :=
              mul_le_mul_of_nonneg_left hkY_le_det (by positivity)
            _ = (lamC * kStμ) / 2 := by
              have hne : |wFμ| + 1 ≠ 0 := by positivity
              field_simp [hne]
        exact h1.trans h2
      have hpos : 0 < lamC * kStμ := mul_pos hlam hkμ
      linarith

end ZIEHurwitz

/-! ### 6. Full-Dimensional Two-Timescale Singular-Perturbation Hurwitz Stability -/

section SingularPerturbation

private theorem isControllable_one {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) : A.IsControllable (1 : Matrix m m ℝ) := by
  rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
  refine ⟨1, ?_⟩
  rw [Matrix.controllabilityGramian_def]
  simp [Matrix.PosDef.one]

private theorem exists_posDef_lyapunov_neg_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHurwitzStable) :
    ∃ P : Matrix m m ℝ, P.PosDef ∧ Pᵀ = P ∧ Aᵀ * P + P * A = -1 := by
  let P : Matrix m m ℝ := Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix m m ℝ)
  have hAT : Aᵀ.IsHurwitzStable := hA.transpose
  refine ⟨P, hAT.posDef_infiniteControllabilityGramian (isControllable_one Aᵀ),
    Matrix.transpose_infiniteControllabilityGramian Aᵀ 1, ?_⟩
  have hlyap := hAT.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix m m ℝ)
  simpa [P] using hlyap

private theorem dotProduct_fromBlocks_mulVec {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (M₁₁ : Matrix m₁ m₁ ℝ) (M₁₂ : Matrix m₁ m₂ ℝ)
    (M₂₁ : Matrix m₂ m₁ ℝ) (M₂₂ : Matrix m₂ m₂ ℝ)
    (v : m₁ ⊕ m₂ → ℝ) :
    v ⬝ᵥ (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (M₁₁ *ᵥ (v ∘ Sum.inl)) +
      (v ∘ Sum.inl) ⬝ᵥ (M₁₂ *ᵥ (v ∘ Sum.inr)) +
      (v ∘ Sum.inr) ⬝ᵥ (M₂₁ *ᵥ (v ∘ Sum.inl)) +
      (v ∘ Sum.inr) ⬝ᵥ (M₂₂ *ᵥ (v ∘ Sum.inr)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Function.comp_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem posDef_fromBlocks_diag {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    {P₁ : Matrix m₁ m₁ ℝ} {P₂ : Matrix m₂ m₂ ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    (Matrix.fromBlocks P₁ 0 0 P₂).PosDef := by
  cases nonempty_fintype m₁
  cases nonempty_fintype m₂
  obtain ⟨hP₁_herm, hP₁_dot⟩ := Matrix.posDef_iff_dotProduct_mulVec.mp hP₁
  obtain ⟨hP₂_herm, hP₂_dot⟩ := Matrix.posDef_iff_dotProduct_mulVec.mp hP₂
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (Matrix.fromBlocks P₁ 0 0 P₂)ᴴ = Matrix.fromBlocks P₁ 0 0 P₂
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_zero]
    have h1 : P₁ᵀ = P₁ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP₁_herm.eq
    have h2 : P₂ᵀ = P₂ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP₂_herm.eq
    rw [h1, h2]
  · intro v hv
    rw [star_trivial, dotProduct_fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
    set u : m₁ → ℝ := v ∘ Sum.inl
    set w : m₂ → ℝ := v ∘ Sum.inr
    have hu_nn : 0 ≤ u ⬝ᵥ (P₁ *ᵥ u) := by
      by_cases hu : u = 0
      · simp [hu]
      · exact (by simpa [star_trivial] using hP₁_dot hu : 0 < u ⬝ᵥ (P₁ *ᵥ u)).le
    have hw_nn : 0 ≤ w ⬝ᵥ (P₂ *ᵥ w) := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (by simpa [star_trivial] using hP₂_dot hw : 0 < w ⬝ᵥ (P₂ *ᵥ w)).le
    have hne_or : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext x
      cases x with
      | inl i => exact congr_fun hboth.1 i
      | inr j => exact congr_fun hboth.2 j
    rcases hne_or with hu | hw
    · have hu_pos : 0 < u ⬝ᵥ (P₁ *ᵥ u) := by simpa [star_trivial] using hP₁_dot hu
      linarith
    · have hw_pos : 0 < w ⬝ᵥ (P₂ *ᵥ w) := by simpa [star_trivial] using hP₂_dot hw
      linarith

private theorem two_mul_dotProduct_mulVec_le {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (C : Matrix m₁ m₂ ℝ) (u : m₁ → ℝ) (w : m₂ → ℝ) :
    2 * (u ⬝ᵥ (C *ᵥ w)) ≤
      (1 / 2 : ℝ) * (u ⬝ᵥ u) +
      (2 * ((Fintype.card m₂ : ℝ) + 1) * ∑ i : m₁, ∑ j : m₂, (C i j) ^ 2) * (w ⬝ᵥ w) := by
  set k : ℝ := (Fintype.card m₂ : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hterm : ∀ i : m₁, ∀ j : m₂,
      2 * (u i * (C i j * w j)) ≤
        (u i) ^ 2 / (2 * k) + 2 * k * (C i j) ^ 2 * (w j) ^ 2 := by
    intro i j
    have hsq : 0 ≤ (u i - 2 * k * C i j * w j) ^ 2 := sq_nonneg _
    have h2k : 0 < 2 * k := by positivity
    have hdiv_nn : 0 ≤ (u i - 2 * k * C i j * w j) ^ 2 / (2 * k) := div_nonneg hsq h2k.le
    have hident :
        ((u i) ^ 2 / (2 * k) + 2 * k * (C i j) ^ 2 * (w j) ^ 2) -
          2 * (u i * (C i j * w j)) =
        (u i - 2 * k * C i j * w j) ^ 2 / (2 * k) := by
      field_simp [h2k.ne']
      ring
    linarith
  have hsum : 2 * (u ⬝ᵥ (C *ᵥ w)) ≤
      (∑ i : m₁, ∑ _j : m₂, (u i) ^ 2 / (2 * k)) +
      (∑ i : m₁, ∑ j : m₂, 2 * k * (C i j) ^ 2 * (w j) ^ 2) := by
    have hlhs : 2 * (u ⬝ᵥ (C *ᵥ w)) = ∑ i : m₁, ∑ j : m₂, 2 * (u i * (C i j * w j)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hlhs, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hpart1 : ∑ i : m₁, ∑ _j : m₂, (u i) ^ 2 / (2 * k) ≤ (1 / 2 : ℝ) * (u ⬝ᵥ u) := by
    have hcard : (Fintype.card m₂ : ℝ) / (2 * k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [k]
      linarith
    calc
      ∑ i : m₁, ∑ _j : m₂, (u i) ^ 2 / (2 * k)
        = ((Fintype.card m₂ : ℝ) / (2 * k)) * ∑ i : m₁, (u i) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ (1 / 2 : ℝ) * ∑ i : m₁, (u i) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      _ = (1 / 2 : ℝ) * (u ⬝ᵥ u) := by
          congr 1
          simp [dotProduct, sq]
  have hpart2 : ∑ i : m₁, ∑ j : m₂, 2 * k * (C i j) ^ 2 * (w j) ^ 2 ≤
      (2 * k * ∑ i : m₁, ∑ j : m₂, (C i j) ^ 2) * (w ⬝ᵥ w) := by
    rw [Finset.sum_comm]
    have hrow : ∀ j : m₂, ∑ i : m₁, (C i j) ^ 2 ≤ ∑ i : m₁, ∑ j' : m₂, (C i j') ^ 2 := by
      intro j
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.single_le_sum (f := fun j' ↦ (C i j') ^ 2)
        (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
    calc
      ∑ j : m₂, ∑ i : m₁, 2 * k * (C i j) ^ 2 * (w j) ^ 2
        = ∑ j : m₂, (2 * k * ∑ i : m₁, (C i j) ^ 2) * (w j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ j : m₂, (2 * k * ∑ i : m₁, ∑ j' : m₂, (C i j') ^ 2) * (w j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hrow j) (by positivity)) (sq_nonneg _)
      _ = (2 * k * ∑ i : m₁, ∑ j' : m₂, (C i j') ^ 2) * (w ⬝ᵥ w) := by
          rw [← Finset.mul_sum]
          congr 1
          simp [dotProduct, sq]
  linarith

private theorem dotProduct_mulVec_le_sum_abs {m : Type*} [Fintype m]
    (D : Matrix m m ℝ) (w : m → ℝ) :
    w ⬝ᵥ (D *ᵥ w) ≤ (∑ i : m, ∑ j : m, |D i j|) * (w ⬝ᵥ w) := by
  set M : ℝ := ∑ i : m, ∑ j : m, |D i j|
  have hterm : ∀ i j : m, w i * (D i j * w j) ≤
      (1 / 2 : ℝ) * |D i j| * (w i) ^ 2 + (1 / 2 : ℝ) * |D i j| * (w j) ^ 2 := by
    intro i j
    have h1 : w i * (D i j * w j) ≤ |D i j| * (|w i| * |w j|) := by
      have h := le_abs_self (w i * (D i j * w j))
      rw [abs_mul, abs_mul] at h
      linarith
    have h2 : |w i| * |w j| ≤ (1 / 2 : ℝ) * (w i) ^ 2 + (1 / 2 : ℝ) * (w j) ^ 2 := by
      have hsq : 0 ≤ (|w i| - |w j|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (w i), sq_abs (w j)]
    have h3 : |D i j| * (|w i| * |w j|) ≤
        |D i j| * ((1 / 2 : ℝ) * (w i) ^ 2 + (1 / 2 : ℝ) * (w j) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  have hsum : w ⬝ᵥ (D *ᵥ w) ≤
      (∑ i : m, ∑ j : m, (1 / 2 : ℝ) * |D i j| * (w i) ^ 2) +
      (∑ i : m, ∑ j : m, (1 / 2 : ℝ) * |D i j| * (w j) ^ 2) := by
    have hlhs : w ⬝ᵥ (D *ᵥ w) = ∑ i : m, ∑ j : m, w i * (D i j * w j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hlhs, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hpart1 : ∑ i : m, ∑ j : m, (1 / 2 : ℝ) * |D i j| * (w i) ^ 2 ≤
      (1 / 2 : ℝ) * M * (w ⬝ᵥ w) := by
    have hrow : ∀ i : m, ∑ j : m, |D i j| ≤ M := fun i ↦
      Finset.single_le_sum (f := fun i' ↦ ∑ j : m, |D i' j|)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc
      ∑ i : m, ∑ j : m, (1 / 2 : ℝ) * |D i j| * (w i) ^ 2
        = ∑ i : m, ((1 / 2 : ℝ) * ∑ j : m, |D i j|) * (w i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ i : m, ((1 / 2 : ℝ) * M) * (w i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hrow i) (by positivity)) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * M * (w ⬝ᵥ w) := by
          rw [← Finset.mul_sum]
          congr 1
          simp [dotProduct, sq]
  have hpart2 : ∑ i : m, ∑ j : m, (1 / 2 : ℝ) * |D i j| * (w j) ^ 2 ≤
      (1 / 2 : ℝ) * M * (w ⬝ᵥ w) := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : m, ∑ i : m, |D i j| ≤ M := fun j ↦
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun j' ↦ |D i j'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    calc
      ∑ j : m, ∑ i : m, (1 / 2 : ℝ) * |D i j| * (w j) ^ 2
        = ∑ j : m, ((1 / 2 : ℝ) * ∑ i : m, |D i j|) * (w j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ j : m, ((1 / 2 : ℝ) * M) * (w j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcol j) (by positivity)) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * M * (w ⬝ᵥ w) := by
          rw [← Finset.mul_sum]
          congr 1
          simp [dotProduct, sq]
  linarith

private theorem dotProduct_self_pos_of_ne_zero {m : Type*} [Fintype m] {v : m → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hex : ∃ i : m, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : v i₀ * v i₀ ≤ ∑ i : m, v i * v i :=
    Finset.single_le_sum (f := fun i ↦ v i * v i)
      (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (mul_self_pos.mpr hi₀) hle

/-- Two-timescale singular-perturbation Hurwitz stability theorem: if the slow block `A₁₁` and
fast block `F₀` are both Hurwitz stable, then for every coupling `(A₁₂, A₂₁, A₂₂)` the full
coupled block matrix `fromBlocks A₁₁ A₁₂ A₂₁ (ε⁻¹ • F₀ + A₂₂)` is Hurwitz stable for all
sufficiently small `ε > 0`. -/
theorem isHurwitzStable_twoTimescale_block_of_small_eps
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {A₁₁ : Matrix m₁ m₁ ℝ} {F₀ : Matrix m₂ m₂ ℝ}
    (hA₁₁ : A₁₁.IsHurwitzStable) (hF₀ : F₀.IsHurwitzStable)
    (A₁₂ : Matrix m₁ m₂ ℝ) (A₂₁ : Matrix m₂ m₁ ℝ) (A₂₂ : Matrix m₂ m₂ ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ (ε⁻¹ • F₀ + A₂₂)).IsHurwitzStable := by
  obtain ⟨P₁, hP₁_pos, hP₁_symm, hP₁_lyap⟩ := exists_posDef_lyapunov_neg_one hA₁₁
  obtain ⟨P₂, hP₂_pos, hP₂_symm, hP₂_lyap⟩ := exists_posDef_lyapunov_neg_one hF₀
  let P : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := Matrix.fromBlocks P₁ 0 0 P₂
  have hP_pos : P.PosDef := posDef_fromBlocks_diag hP₁_pos hP₂_pos
  let C : Matrix m₁ m₂ ℝ := P₁ * A₁₂ + A₂₁ᵀ * P₂
  let D : Matrix m₂ m₂ ℝ := A₂₂ᵀ * P₂ + P₂ * A₂₂
  let M_C : ℝ := 2 * ((Fintype.card m₂ : ℝ) + 1) * ∑ i : m₁, ∑ j : m₂, (C i j) ^ 2
  let M_D : ℝ := ∑ i : m₂, ∑ j : m₂, |D i j|
  let B : ℝ := M_C + M_D + 1
  have hB_pos : 0 < B := by
    have h1 : 0 ≤ M_C := by
      dsimp only [M_C]
      positivity
    have h2 : 0 ≤ M_D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [B]
    linarith
  refine ⟨B⁻¹, inv_pos.mpr hB_pos, ?_⟩
  intro ε hε_pos hε_lt
  let J : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ (ε⁻¹ • F₀ + A₂₂)
  apply Matrix.isHurwitzStable_of_posDef_lyapunov hP_pos
  have hQ_eq : -(Jᵀ * P + P * J) =
      Matrix.fromBlocks (1 : Matrix m₁ m₁ ℝ) (-C) (-Cᵀ) (ε⁻¹ • (1 : Matrix m₂ m₂ ℝ) - D) := by
    have hC_tr : Cᵀ = A₁₂ᵀ * P₁ + P₂ * A₂₁ := by
      dsimp only [C]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP₁_symm, hP₂_symm]
    have hJP : Jᵀ * P = Matrix.fromBlocks (A₁₁ᵀ * P₁) (A₂₁ᵀ * P₂) (A₁₂ᵀ * P₁)
        ((ε⁻¹ • F₀ᵀ + A₂₂ᵀ) * P₂) := by
      dsimp only [J, P]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.fromBlocks_multiply]
      simp
    have hPJ : P * J = Matrix.fromBlocks (P₁ * A₁₁) (P₁ * A₁₂) (P₂ * A₂₁)
        (P₂ * (ε⁻¹ • F₀ + A₂₂)) := by
      dsimp only [J, P]
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [hJP, hPJ, Matrix.fromBlocks_add, Matrix.fromBlocks_neg]
    congr 1
    · rw [hP₁_lyap, neg_neg]
    · dsimp only [C]
      rw [add_comm]
    · rw [hC_tr]
    · have h22 : (ε⁻¹ • F₀ᵀ + A₂₂ᵀ) * P₂ + P₂ * (ε⁻¹ • F₀ + A₂₂) =
          -(ε⁻¹ • (1 : Matrix m₂ m₂ ℝ)) + D := by
        dsimp only [D]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        calc
          ε⁻¹ • (F₀ᵀ * P₂) + A₂₂ᵀ * P₂ + (ε⁻¹ • (P₂ * F₀) + P₂ * A₂₂)
            = ε⁻¹ • (F₀ᵀ * P₂ + P₂ * F₀) + (A₂₂ᵀ * P₂ + P₂ * A₂₂) := by
              rw [smul_add]; abel
          _ = ε⁻¹ • (-1 : Matrix m₂ m₂ ℝ) + (A₂₂ᵀ * P₂ + P₂ * A₂₂) := by rw [hP₂_lyap]
          _ = -(ε⁻¹ • (1 : Matrix m₂ m₂ ℝ)) + (A₂₂ᵀ * P₂ + P₂ * A₂₂) := by rw [smul_neg]
      rw [h22]
      abel
  rw [hQ_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (Matrix.fromBlocks (1 : Matrix m₁ m₁ ℝ) (-C) (-Cᵀ)
      (ε⁻¹ • (1 : Matrix m₂ m₂ ℝ) - D))ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]
    have hD_symm : Dᵀ = D := by
      dsimp only [D]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP₂_symm, add_comm]
    rw [hD_symm]
  · intro v hv
    rw [star_trivial, dotProduct_fromBlocks_mulVec]
    set u : m₁ → ℝ := v ∘ Sum.inl
    set w : m₂ → ℝ := v ∘ Sum.inr
    have h11 : u ⬝ᵥ ((1 : Matrix m₁ m₁ ℝ) *ᵥ u) = u ⬝ᵥ u := by rw [Matrix.one_mulVec]
    have h12 : u ⬝ᵥ ((-C) *ᵥ w) = -(u ⬝ᵥ (C *ᵥ w)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
    have h21 : w ⬝ᵥ ((-Cᵀ) *ᵥ u) = -(u ⬝ᵥ (C *ᵥ w)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    have h22 : w ⬝ᵥ ((ε⁻¹ • (1 : Matrix m₂ m₂ ℝ) - D) *ᵥ w) =
        ε⁻¹ * (w ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    rw [h11, h12, h21, h22]
    have hboundC := two_mul_dotProduct_mulVec_le C u w
    have hboundD := dotProduct_mulVec_le_sum_abs D w
    have hinv_gt : B < ε⁻¹ := by
      have hmul : ε * B < 1 := by
        calc
          ε * B < B⁻¹ * B := mul_lt_mul_of_pos_right hε_lt hB_pos
          _ = 1 := inv_mul_cancel₀ hB_pos.ne'
      have hdiv := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hε_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul, mul_one] at hdiv
    have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j)
    have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hne_or : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext x
      cases x with
      | inl i => exact congr_fun hboth.1 i
      | inr j => exact congr_fun hboth.2 j
    have hquad : (1 / 2 : ℝ) * (u ⬝ᵥ u) + (ε⁻¹ - M_C - M_D) * (w ⬝ᵥ w) ≤
        u ⬝ᵥ u + -(u ⬝ᵥ (C *ᵥ w)) + -(u ⬝ᵥ (C *ᵥ w)) +
          (ε⁻¹ * (w ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w)) := by
      dsimp only [M_C, M_D] at *
      linarith
    have hcoeff : 1 < ε⁻¹ - M_C - M_D := by
      dsimp only [B] at hinv_gt
      linarith
    rcases hne_or with hu | hw
    · have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu
      have hw_term : 0 ≤ (ε⁻¹ - M_C - M_D) * (w ⬝ᵥ w) :=
        mul_nonneg (by linarith) hww_nn
      linarith
    · have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
      have hw_term : 0 < (ε⁻¹ - M_C - M_D) * (w ⬝ᵥ w) :=
        mul_pos (by linarith) hw_pos
      linarith

/-- Specialization of the two-timescale Hurwitz stability theorem to the full zero-in-equilibrium
block Jacobian: if the reduced 2D ZIE gain criteria hold and the fast subsystem `F₀` is Hurwitz
stable, then the full coupled block Jacobian is Hurwitz stable for all sufficiently small `ε > 0`.
-/
theorem isHurwitzStable_fullZie_of_zieSlowJac_and_small_eps
    {mFast : Type*} [Fintype mFast] [DecidableEq mFast]
    {lamC wFμ wFu a kStY kStμ : ℝ} {F₀ : Matrix mFast mFast ℝ}
    (htr : kStμ + a * wFu * kStY < -lamC)
    (hdet : 0 < lamC * kStμ - wFμ * kStY)
    (hF₀ : F₀.IsHurwitzStable)
    (A₁₂ : Matrix (Fin 2) mFast ℝ) (A₂₁ : Matrix mFast (Fin 2) ℝ)
    (A₂₂ : Matrix mFast mFast ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (Matrix.fromBlocks (zieSlowJac lamC wFμ wFu a kStY kStμ) A₁₂ A₂₁
        (ε⁻¹ • F₀ + A₂₂)).IsHurwitzStable :=
  isHurwitzStable_twoTimescale_block_of_small_eps
    ((isHurwitzStable_zieSlowJac_iff lamC wFμ wFu a kStY kStμ).mpr ⟨htr, hdet⟩)
    hF₀ A₁₂ A₂₁ A₂₂

end SingularPerturbation

/-! ### 7. Pedestrian-Flow Gain-Choice Inequalities -/

section PedestrianGains

/-- With gains `kStΦ = -1/5` and `kStμ = -(1/5) * (vμ / vΦ)`, every displacement `(Δμ, ΔΦ)` on
the control line `kStΦ * ΔΦ + kStμ * Δμ = 0` is orthogonal to the secant vector `(vμ, vΦ)`. -/
theorem secant_orthogonal_to_control_line {vμ vΦ Δμ ΔΦ : ℝ} (hvΦ : vΦ ≠ 0)
    (hline : (-(1 / 5 : ℝ)) * ΔΦ + (-(1 / 5 : ℝ) * (vμ / vΦ)) * Δμ = 0) :
    vμ * Δμ + vΦ * ΔΦ = 0 := by
  have hscaled : (-5 * vΦ) * ((-(1 / 5 : ℝ)) * ΔΦ + (-(1 / 5 : ℝ) * (vμ / vΦ)) * Δμ) = 0 := by
    rw [hline, mul_zero]
  have hsimp : (-5 * vΦ) * ((-(1 / 5 : ℝ)) * ΔΦ + (-(1 / 5 : ℝ) * (vμ / vΦ)) * Δμ) =
      vμ * Δμ + vΦ * ΔΦ := by
    field_simp [hvΦ]
    ring
  linarith

/-- Necessary parameter-control gain bounds along the unstable pedestrian-flow equilibrium branch
where `0 < lamC`, `dμ < 0`, `dΦ < 0`, and the input orientation is `σ = -1`. -/
theorem paramControl_pedestrian_gain_bounds {lamC dμ dΦ kStΦ kStμ : ℝ}
    (hlam : 0 < lamC) (hdμ : dμ < 0) (hdΦ : dΦ < 0)
    (hkμ : kStμ < -lamC) (horient : 0 < -(dμ * kStμ + dΦ * kStΦ)) :
    kStμ < -lamC ∧ -lamC < 0 ∧
      -(dμ / dΦ) * kStμ < kStΦ ∧
      (dμ / dΦ) * lamC < -(dμ / dΦ) * kStμ ∧
      0 < (dμ / dΦ) * lamC := by
  have hratio_pos : 0 < dμ / dΦ := div_pos_of_neg_of_neg hdμ hdΦ
  have h1 : -(dμ / dΦ) * kStμ < kStΦ := by
    have hmul : dΦ * kStΦ < -(dμ * kStμ) := by linarith
    have hdiv : -(dμ * kStμ) / dΦ < kStΦ := (div_lt_iff_of_neg hdΦ).mpr (by linarith)
    have hrew : -(dμ * kStμ) / dΦ = -(dμ / dΦ) * kStμ := by ring
    rwa [hrew] at hdiv
  have h2 : (dμ / dΦ) * lamC < -(dμ / dΦ) * kStμ := by
    have hlt : lamC < -kStμ := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt hratio_pos
    linarith
  exact ⟨hkμ, by linarith, h1, h2, mul_pos hratio_pos hlam⟩

end PedestrianGains

end Papers.arxiv_2203_02484
