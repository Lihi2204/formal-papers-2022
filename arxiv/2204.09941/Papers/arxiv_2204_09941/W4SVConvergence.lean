module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotada Okawa, Kotaro Fujisawa, Yu
   Yamamoto, Nobutoshi Yasutake, Misa Ogata, Shoichi Yamada, "Singularity-Avoiding
   Multi-Dimensional Root-Finder", arXiv:2204.09941v1, https://arxiv.org/abs/2204.09941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2204_09941.SVD2x2
public import Papers.arxiv_2204_09941.TestProblems
public import Papers.arxiv_2204_09941.W4Method
public import Papers.arxiv_2204_09941.W4SV

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Local Convergence and Singularity Escape of the W4SV Method

Formalizes Proposition 1 (`\label{prop:w4sv_nonsingular}`) and Theorem 1 (lines 614–646) of
Okawa et al., *Singularity-Avoiding Multi-Dimensional Root-Finder* (`arXiv:2204.09941v1`), together
with explicit instantiations on the paper's benchmark problems (`TestProblems.lean`) and on a
canonical singular-Jacobian-at-root model (sharpness counterexamples for Proposition 1 and Theorem 1
live in `W4SVCounterexamples.lean`):

- **Nonsingular local convergence (Proposition 1)**: `prop_w4sv_nonsingular_convergence` proves
  that whenever `F x* = 0`, `F` is Fréchet differentiable at `x*` with Jacobian `J x*` continuous
  at `x*` and having nonzero singular values (`0 < sigmaMinus (J x*)`), and `svd` is a full SVD
  selector whose right-singular frame `(svd (J x)).V` is continuous at `x*`, the W4SV iterates
  `w4svIter F J svd Δτ z₀ n` with `0 < Δτ < 1` converge to `(x*, 0)` for all initial states `z₀`
  sufficiently close to `(x*, 0)`. `exists_svd_tendsto_w4svIter_of_nonsingular` constructs such a
  continuous SVD selector via `exists_continuousAt_fullSVD2x2` whenever
  `0 < sigmaMinus (J x*) < sigmaPlus (J x*)`.
- **Singularity escape and synthesis (Theorem 1)**: `thm1_w4sv_singular_escape_o2` and
  `thm1_w4sv_singular_escape` combine Proposition 2 (`w4svIter_two_step_increment_inner_ne_zero`,
  `w4svIter_two_step_increment_trig`, and `w4sv_singular_alignment_iff`) to show that at any
  singular step `(J xₙ).det = 0` with `0 < sigmaPlus (J xₙ)` and `F xₙ ≠ 0` where the alignment
  condition (`\label{eq:condition}`) fails, the two-step W4SV increment at `Δτ = 1 / 2` has a
  strictly nonzero component along the null singular vector `v₋^{(n)}` and escapes `xₙ₊₁`.
  `thm1_w4sv_synthesis` unifies the nonsingular convergence and full-`O(2)` singular-step escape
  regimes, and `singular_root_quad_model_w4sv_convergence` establishes explicit exponential
  convergence of W4SV (`Δτ = 1 / 2`) at a singular root (`F(x, y) = (x^2, y)` with
  `det J(0, 0) = 0` and `σ₊(J(0, 0)) = 1 > 0`).
- **Benchmark applications**: `rosenbrock_w4sv_local_convergence`,
  `beale_w4sv_local_convergence`, `fujisawa_w4sv_local_convergence`, and
  `beale_init1_w4sv_singular_escape`.

## Main declarations

- `Papers.«arxiv-2204.09941».prop_w4sv_nonsingular_convergence`,
  `Papers.«arxiv-2204.09941».exists_svd_tendsto_w4svIter_of_nonsingular`.
- `Papers.«arxiv-2204.09941».thm1_w4sv_singular_escape_o2`,
  `Papers.«arxiv-2204.09941».thm1_w4sv_singular_escape`,
  `Papers.«arxiv-2204.09941».thm1_w4sv_synthesis`,
  `Papers.«arxiv-2204.09941».quadSingularF`, `Papers.«arxiv-2204.09941».quadSingularJ`,
  `Papers.«arxiv-2204.09941».hasFDerivAt_quadSingularF`,
  `Papers.«arxiv-2204.09941».continuous_quadSingularJ`,
  `Papers.«arxiv-2204.09941».singular_root_quad_model_w4sv_convergence`.
- `Papers.«arxiv-2204.09941».rosenbrock_w4sv_local_convergence`,
  `Papers.«arxiv-2204.09941».beale_w4sv_local_convergence`,
  `Papers.«arxiv-2204.09941».fujisawa_w4sv_local_convergence`,
  `Papers.«arxiv-2204.09941».beale_init1_w4sv_singular_escape`.

## Source correspondence

- `draft_W4SV_v5.tex`, Section 2.3 (`\label{ssec:W4}`):
  - Proposition 1 (`\label{prop:w4sv_nonsingular}`, lines 454–483):
    `prop_w4sv_nonsingular_convergence`, `exists_svd_tendsto_w4svIter_of_nonsingular`
    (sharpness counterexamples in `W4SVCounterexamples.lean`).
  - Theorem 1 (lines 614–646): `thm1_w4sv_singular_escape_o2`, `thm1_w4sv_singular_escape`,
    `thm1_w4sv_synthesis`, `singular_root_quad_model_w4sv_convergence`
    (singular-root convergence counterexample in `W4SVCounterexamples.lean`).
- `draft_W4SV_v5.tex`, Section 3 (`\label{sec:results}`):
  - Benchmark local convergence and singular-escape applications:
    `rosenbrock_w4sv_local_convergence`, `beale_w4sv_local_convergence`,
    `fujisawa_w4sv_local_convergence`, `beale_init1_w4sv_singular_escape`.

## Formalization notes

See `Papers/arxiv-2204.09941/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
and `Papers/arxiv-2204.09941/W4SVCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2204_09941

open Filter
open scoped Matrix Topology

/-! ### 1. Orthogonal Norm Preservation and Operator Norm Bounds -/

section LyapunovHelpers

private lemma norm_toEuclideanLin_orth (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(Matrix.toEuclideanLin Q) v‖ = ‖v‖ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ
  have hsq_lhs : ‖(Matrix.toEuclideanLin Q) v‖ ^ 2 = (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, sq]
  have hsq_rhs : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hdot : (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    calc (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp)
        = ((Q *ᵥ v.ofLp) ᵥ* Q) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (v.ofLp ᵥ* (Qᵀ * Q)) ⬝ᵥ v.ofLp := by
          rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose]
          simp [Matrix.transpose_mul]
      _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hQtQ, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hsq_lhs, hsq_rhs, hdot])

private lemma toEuclideanLin_mul_fin2 (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanLin (A * B)) v =
      (Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_le_two_mul_max (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(Matrix.toEuclideanLin A) v‖ ≤ 2 * (∑ i : Fin 2, ∑ j : Fin 2, |A i j|) * ‖v‖ := by
  have hcoord : ∀ i : Fin 2, |((Matrix.toEuclideanLin A) v) i| ≤
      (∑ j : Fin 2, |A i j|) * ‖v‖ := by
    intro i
    have hval : ((Matrix.toEuclideanLin A) v) i = ∑ j : Fin 2, A i j * v j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hval]
    calc |∑ j : Fin 2, A i j * v j|
        ≤ ∑ j : Fin 2, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 2, |A i j| * |v j| := by simp [abs_mul]
      _ ≤ ∑ j : Fin 2, |A i j| * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
      _ = (∑ j : Fin 2, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 ≤
      (2 * (∑ i : Fin 2, ∑ j : Fin 2, |A i j|) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 := hcoord 0
    have h1 := hcoord 1
    have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, |A i j| := by positivity
    have hsum_eq : ∑ i : Fin 2, ∑ j : Fin 2, |A i j| =
        (∑ j : Fin 2, |A 0 j|) + (∑ j : Fin 2, |A 1 j|) := Fin.sum_univ_two _
    have h0_le : |((Matrix.toEuclideanLin A) v) 0| ≤
        (∑ i : Fin 2, ∑ j : Fin 2, |A i j|) * ‖v‖ := by
      have : ∑ j : Fin 2, |A 0 j| ≤ ∑ i : Fin 2, ∑ j : Fin 2, |A i j| := by
        rw [hsum_eq]
        linarith [show (0 : ℝ) ≤ ∑ j : Fin 2, |A 1 j| by positivity]
      exact h0.trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
    have h1_le : |((Matrix.toEuclideanLin A) v) 1| ≤
        (∑ i : Fin 2, ∑ j : Fin 2, |A i j|) * ‖v‖ := by
      have : ∑ j : Fin 2, |A 1 j| ≤ ∑ i : Fin 2, ∑ j : Fin 2, |A i j| := by
        rw [hsum_eq]
        linarith [show (0 : ℝ) ≤ ∑ j : Fin 2, |A 0 j| by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
    rw [← sq_abs (((Matrix.toEuclideanLin A) v) 0), ← sq_abs (((Matrix.toEuclideanLin A) v) 1)]
    nlinarith [abs_nonneg (((Matrix.toEuclideanLin A) v) 0),
      abs_nonneg (((Matrix.toEuclideanLin A) v) 1), norm_nonneg v]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_w4svY_mulVec_le {J : Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix.FullSVD 2 2}
    (hD : D.IsFullSVD J) (hs1 : 0 < sigmaMinus J) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(Matrix.toEuclideanLin (w4svY D)) v‖ ≤ (sigmaMinus J)⁻¹ * ‖v‖ := by
  have hs0_pos : 0 < sigmaPlus J := lt_of_lt_of_le hs1 (sigmaMinus_le_sigmaPlus J)
  have hs0_ne : D.s (0 : Fin 2) ≠ 0 := (fullSVD_s_zero_eq hD).symm ▸ hs0_pos.ne'
  have hs1_ne : D.s (1 : Fin 2) ≠ 0 := (fullSVD_s_one_eq hD).symm ▸ hs1.ne'
  have hUt : D.Uᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hD.1
  rw [w4svY_eq_hatSigmaInv_mul_transpose hD, toEuclideanLin_mul_fin2,
    hatSigmaInv_of_ne_zero hs0_ne hs1_ne, fullSVD_s_zero_eq hD, fullSVD_s_one_eq hD]
  let w : EuclideanSpace ℝ (Fin 2) := (Matrix.toEuclideanLin D.Uᵀ) v
  have hw_norm : ‖w‖ = ‖v‖ := norm_toEuclideanLin_orth D.Uᵀ hUt v
  have hs0_inv_le : (sigmaPlus J)⁻¹ ≤ (sigmaMinus J)⁻¹ :=
    inv_anti₀ hs1 (sigmaMinus_le_sigmaPlus J)
  have hsq :
      ‖(Matrix.toEuclideanLin (Matrix.diagonal ![(sigmaPlus J)⁻¹, (sigmaMinus J)⁻¹])) w‖ ^ 2 ≤
        ((sigmaMinus J)⁻¹ * ‖w‖) ^ 2 := by
    have hsq_lhs :
        ‖(Matrix.toEuclideanLin (Matrix.diagonal ![(sigmaPlus J)⁻¹, (sigmaMinus J)⁻¹])) w‖ ^ 2 =
          ((sigmaPlus J)⁻¹ * w 0) ^ 2 + ((sigmaMinus J)⁻¹ * w 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        mul_pow]
    have hsq_rhs : ((sigmaMinus J)⁻¹ * ‖w‖) ^ 2 = ((sigmaMinus J)⁻¹) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hsq_lhs, hsq_rhs]
    have hinv_sq : ((sigmaPlus J)⁻¹) ^ 2 ≤ ((sigmaMinus J)⁻¹) ^ 2 := by
      nlinarith [inv_nonneg.mpr hs0_pos.le, inv_nonneg.mpr hs1.le]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  rw [← hw_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma sigmaMinus_lt_sigmaPlus_of_gram_ne (J : Matrix (Fin 2) (Fin 2) ℝ)
    (h : (Jᵀ * J) 0 0 ≠ (Jᵀ * J) 1 1 ∨ (Jᵀ * J) 0 1 ≠ 0) :
    sigmaMinus J < sigmaPlus J := by
  have h10 : (Jᵀ * J) 1 0 = (Jᵀ * J) 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hdisc_pos : 0 < (Jᵀ * J).trace ^ 2 - 4 * (Jᵀ * J).det := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h10]
    have hid : ((Jᵀ * J) 0 0 + (Jᵀ * J) 1 1) ^ 2 -
        4 * ((Jᵀ * J) 0 0 * (Jᵀ * J) 1 1 - (Jᵀ * J) 0 1 * (Jᵀ * J) 0 1) =
        ((Jᵀ * J) 0 0 - (Jᵀ * J) 1 1) ^ 2 + 4 * ((Jᵀ * J) 0 1) ^ 2 := by ring
    rw [hid]
    rcases h with hdiag | hoff
    · have hne : (Jᵀ * J) 0 0 - (Jᵀ * J) 1 1 ≠ 0 := sub_ne_zero.mpr hdiag
      nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((Jᵀ * J) 0 1)]
    · nlinarith [sq_nonneg ((Jᵀ * J) 0 0 - (Jᵀ * J) 1 1), sq_pos_of_ne_zero hoff]
  have hsq_lt : sigmaMinus J ^ 2 < sigmaPlus J ^ 2 := by
    rw [sigmaPlus_sq_eq, sigmaMinus_sq_eq]
    have hsqrt_pos : 0 < √((Jᵀ * J).trace ^ 2 - 4 * (Jᵀ * J).det) :=
      Real.sqrt_pos.mpr hdisc_pos
    linarith
  by_contra! hle
  have hsq_ge : sigmaPlus J ^ 2 ≤ sigmaMinus J ^ 2 :=
    sq_le_sq' (by linarith [sigmaPlus_nonneg J, sigmaMinus_nonneg J]) hle
  linarith

end LyapunovHelpers

/-! ### 2. Nonsingular Local Convergence (Proposition 1) -/

section NonsingularConvergence

/-- Suppose `F x* = 0`, `F` is Fréchet differentiable at `x*` with Jacobian `J x*` continuous at
`x*` and having nonzero singular values (`0 < sigmaMinus (J x*)`), and `svd` is a full SVD
selector whose right-singular frame `(svd (J x)).V` is continuous at `x*`. Then for any
`0 < Δτ < 1`, there exists `δ > 0` such that for every initial state `z₀` with `‖z₀.1 - x*‖ < δ`
and `‖z₀.2‖ < δ`, the W4SV iterates `w4svIter F J svd Δτ z₀ n` converge to `(x*, 0)` as
`n → ∞`. -/
theorem prop_w4sv_nonsingular_convergence
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (hsvd : ∀ A, (svd A).IsFullSVD A)
    (xStar : EuclideanSpace ℝ (Fin 2))
    (hxStar : F xStar = 0)
    (hF : HasFDerivAt F (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap xStar)
    (hJ : ContinuousAt J xStar)
    (hsvd_V : ContinuousAt (fun x ↦ (svd (J x)).V) xStar)
    (hns : 0 < sigmaMinus (J xStar))
    {Δτ : ℝ} (hΔτ0 : 0 < Δτ) (hΔτ1 : Δτ < 1) :
    ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖z₀.1 - xStar‖ < δ → ‖z₀.2‖ < δ →
      Tendsto (fun n : ℕ ↦ (w4svIter F J svd Δτ z₀ n).1) atTop (𝓝 xStar) ∧
      Tendsto (fun n : ℕ ↦ (w4svIter F J svd Δτ z₀ n).2) atTop (𝓝 0) := by
  let ρ : ℝ := 1 - Δτ
  have hρ0 : 0 < ρ := sub_pos.mpr hΔτ1
  have hρ1 : ρ < 1 := sub_lt_self 1 hΔτ0
  let c : ℝ := (2 * Δτ) / (1 - ρ)
  have hc0 : 0 < c := div_pos (by positivity) (sub_pos.mpr hρ1)
  have hc_two : c = 2 := by
    have h1 : 1 - ρ = Δτ := by dsimp only [ρ]; ring
    change (2 * Δτ) / (1 - ρ) = 2
    rw [h1, mul_div_cancel_right₀ _ hΔτ0.ne']
  have hρc : ρ + Δτ / c < 1 := by
    rw [hc_two]
    dsimp only [ρ]
    linarith
  let r : ℝ := (1 + (ρ + Δτ / c)) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [div_pos hΔτ0 hc0]
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_gt : ρ + Δτ / c < r := by dsimp only [r]; linarith
  let denomε : ℝ := 1 + 2 * ((1 + 2 * c) / c)
  have hdenomε : 0 < denomε := by dsimp only [denomε]; positivity
  let ε : ℝ := (r - (ρ + Δτ / c)) / denomε
  have hε0 : 0 < ε := div_pos (sub_pos.mpr hr_gt) hdenomε
  let lyap : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    ‖z.1 - xStar‖ +
      c * ‖(z.1 - xStar) + (Matrix.toEuclideanLin (svd (J z.1)).V) z.2‖
  have hlyap_nonneg : ∀ z, 0 ≤ lyap z := fun z ↦ by
    dsimp only [lyap]
    positivity
  have hlyap_lower : ∀ z, ‖z.1 - xStar‖ ≤ lyap z ∧
      c * ‖z.2‖ ≤ (1 + c) * lyap z := by
    intro z
    have hD := hsvd (J z.1)
    have hp_norm : ‖(Matrix.toEuclideanLin (svd (J z.1)).V) z.2‖ = ‖z.2‖ :=
      norm_toEuclideanLin_orth (svd (J z.1)).V hD.2.1 z.2
    have htri : ‖z.2‖ ≤
        ‖(z.1 - xStar) + (Matrix.toEuclideanLin (svd (J z.1)).V) z.2‖ + ‖z.1 - xStar‖ := by
      rw [← hp_norm]
      simpa using norm_sub_le ((z.1 - xStar) + (Matrix.toEuclideanLin (svd (J z.1)).V) z.2)
        (z.1 - xStar)
    dsimp only [lyap]
    have hc_nonneg : 0 ≤ c * ‖(z.1 - xStar) + (Matrix.toEuclideanLin (svd (J z.1)).V) z.2‖ :=
      mul_nonneg hc0.le (norm_nonneg _)
    refine ⟨by linarith, ?_⟩
    nlinarith [norm_nonneg (z.1 - xStar),
      norm_nonneg ((z.1 - xStar) + (Matrix.toEuclideanLin (svd (J z.1)).V) z.2)]
  have hlyap_upper : ∀ z, lyap z ≤ (1 + c) * (‖z.1 - xStar‖ + ‖z.2‖) := by
    intro z
    have hD := hsvd (J z.1)
    have hp_norm : ‖(Matrix.toEuclideanLin (svd (J z.1)).V) z.2‖ = ‖z.2‖ :=
      norm_toEuclideanLin_orth (svd (J z.1)).V hD.2.1 z.2
    have htri : ‖(z.1 - xStar) + (Matrix.toEuclideanLin (svd (J z.1)).V) z.2‖ ≤
        ‖z.1 - xStar‖ + ‖z.2‖ := by
      rw [← hp_norm]
      exact norm_add_le _ _
    dsimp only [lyap]
    nlinarith [norm_nonneg (z.1 - xStar), norm_nonneg z.2]
  have hsm_cont : ContinuousAt (fun x ↦ sigmaMinus (J x)) xStar :=
    continuous_sigmaMinus.continuousAt.comp hJ
  have hev_sm : ∀ᶠ x in 𝓝 xStar, sigmaMinus (J xStar) / 2 < sigmaMinus (J x) :=
    hsm_cont.eventually (lt_mem_nhds (by linarith))
  let hM : ℝ := 2 * (sigmaMinus (J xStar))⁻¹
  have hM_pos : 0 < hM := by dsimp only [hM]; positivity
  let η₁ : ℝ := ε / (2 * c * Δτ * hM + 1)
  have hη₁ : 0 < η₁ := div_pos hε0 (by positivity)
  have hev_F : ∀ᶠ x in 𝓝 xStar,
      ‖F x - F xStar - (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap (x - xStar)‖ ≤
        η₁ * ‖x - xStar‖ :=
    hF.isLittleO.bound hη₁
  have hev_J : ∀ᶠ x in 𝓝 xStar,
      2 * (∑ i : Fin 2, ∑ j : Fin 2, |(J x - J xStar) i j|) ≤ η₁ := by
    have hentry : ∀ i j : Fin 2, ContinuousAt (fun x ↦ |(J x - J xStar) i j|) xStar :=
      fun i j ↦ ContinuousAt.abs
        (((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hJ)).sub
          continuousAt_const)
    have hcont_sum : ContinuousAt
        (fun x ↦ 2 * (∑ i : Fin 2, ∑ j : Fin 2, |(J x - J xStar) i j|)) xStar := by
      simp only [Fin.sum_univ_two]
      exact continuousAt_const.mul
        (((hentry 0 0).add (hentry 0 1)).add ((hentry 1 0).add (hentry 1 1)))
    have hval0 : 2 * (∑ i : Fin 2, ∑ j : Fin 2, |(J xStar - J xStar) i j|) = 0 := by simp
    exact (hcont_sum.eventually (by rw [← hval0] at hη₁; exact gt_mem_nhds hη₁)).mono
      fun _ h ↦ le_of_lt h
  let η₂ : ℝ := ε / (c * (1 + 2 * Δτ + Δτ * hM *
      (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) + 1)
  have hη₂ : 0 < η₂ := div_pos hε0 (by positivity)
  have hev_V : ∀ᶠ x in 𝓝 xStar,
      2 * (∑ i : Fin 2, ∑ j : Fin 2, |((svd (J x)).V - (svd (J xStar)).V) i j|) ≤ η₂ := by
    have hventry : ∀ i j : Fin 2,
        ContinuousAt (fun x ↦ |((svd (J x)).V - (svd (J xStar)).V) i j|) xStar :=
      fun i j ↦ ContinuousAt.abs
        (((continuous_apply j).continuousAt.comp
          ((continuous_apply i).continuousAt.comp hsvd_V)).sub continuousAt_const)
    have hcont_V : ContinuousAt
        (fun x ↦ 2 * (∑ i : Fin 2, ∑ j : Fin 2,
          |((svd (J x)).V - (svd (J xStar)).V) i j|)) xStar := by
      simp only [Fin.sum_univ_two]
      exact continuousAt_const.mul
        (((hventry 0 0).add (hventry 0 1)).add ((hventry 1 0).add (hventry 1 1)))
    have hval0 : 2 * (∑ i : Fin 2, ∑ j : Fin 2,
        |((svd (J xStar)).V - (svd (J xStar)).V) i j|) = 0 := by simp
    exact (hcont_V.eventually (by rw [← hval0] at hη₂; exact gt_mem_nhds hη₂)).mono
      fun _ h ↦ le_of_lt h
  have hev_all : ∀ᶠ x in 𝓝 xStar,
      sigmaMinus (J xStar) / 2 < sigmaMinus (J x) ∧
      ‖F x - F xStar - (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap (x - xStar)‖ ≤
        η₁ * ‖x - xStar‖ ∧
      2 * (∑ i : Fin 2, ∑ j : Fin 2, |(J x - J xStar) i j|) ≤ η₁ ∧
      2 * (∑ i : Fin 2, ∑ j : Fin 2, |((svd (J x)).V - (svd (J xStar)).V) i j|) ≤ η₂ :=
    hev_sm.and (hev_F.and (hev_J.and hev_V))
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let δ : ℝ := δ₀ / (4 * (1 + c))
  have hδ_pos : 0 < δ := div_pos hδ₀_pos (by positivity)
  have hstep_bound : ∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      lyap z < δ₀ / 2 → lyap (w4svStep F J svd Δτ z) ≤ r * lyap z := by
    intro z hlyap_lt
    have he_lt_δ₀ : ‖z.1 - xStar‖ < δ₀ := by
      have h1 := (hlyap_lower z).1
      linarith
    have hx_mem : dist z.1 xStar < δ₀ := by simpa [dist_eq_norm] using he_lt_δ₀
    obtain ⟨hsm_x, hF_x, hJ_x, hV_x⟩ := hball hx_mem
    have hD := hsvd (J z.1)
    have hsm_pos : 0 < sigmaMinus (J z.1) := by linarith
    have hdet_ne : (J z.1).det ≠ 0 :=
      (sigmaMinus_eq_zero_iff_det_eq_zero (J z.1)).not.mp hsm_pos.ne'
    let e : EuclideanSpace ℝ (Fin 2) := z.1 - xStar
    let q : EuclideanSpace ℝ (Fin 2) := (Matrix.toEuclideanLin (svd (J z.1)).V) z.2
    let s : EuclideanSpace ℝ (Fin 2) := e + q
    let z' := w4svStep F J svd Δτ z
    let e' : EuclideanSpace ℝ (Fin 2) := z'.1 - xStar
    have he'_eq : e' = ρ • e + Δτ • s := by
      have h1 : e' = e + Δτ • q := by
        dsimp only [e', z', e, q]
        rw [w4svStep_fst, w4svX_def]
        abel
      rw [h1]
      dsimp only [s, ρ]
      rw [smul_add, sub_smul, one_smul]
      abel
    have he'_norm : ‖e'‖ ≤ ρ * ‖e‖ + Δτ * ‖s‖ := by
      calc ‖e'‖ = ‖ρ • e + Δτ • s‖ := congrArg norm he'_eq
        _ ≤ ‖ρ • e‖ + ‖Δτ • s‖ := norm_add_le _ _
        _ = ρ * ‖e‖ + Δτ * ‖s‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hΔτ0.le]
    let rem : EuclideanSpace ℝ (Fin 2) :=
      (F z.1 - F xStar - (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e) -
        (Matrix.toEuclideanLin (J z.1 - J xStar)) e
    have hF_decomp : F z.1 = (Matrix.toEuclideanLin (J z.1)) e + rem := by
      have hsub : (Matrix.toEuclideanLin (J z.1)) e - (Matrix.toEuclideanLin (J xStar)) e =
          (Matrix.toEuclideanLin (J z.1 - J xStar)) e := by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      dsimp only [rem, e]
      rw [hxStar, sub_zero, ← hsub]
      change F z.1 = (Matrix.toEuclideanLin (J z.1)) (z.1 - xStar) +
        ((F z.1 - (Matrix.toEuclideanLin (J xStar)) (z.1 - xStar)) -
          ((Matrix.toEuclideanLin (J z.1)) (z.1 - xStar) -
            (Matrix.toEuclideanLin (J xStar)) (z.1 - xStar)))
      abel
    have hrem_norm : ‖rem‖ ≤ 2 * η₁ * ‖e‖ := by
      have h1 : ‖F z.1 - F xStar - (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e‖ ≤
          η₁ * ‖e‖ := hF_x
      have h2 : ‖(Matrix.toEuclideanLin (J z.1 - J xStar)) e‖ ≤ η₁ * ‖e‖ :=
        (norm_toEuclideanLin_le_two_mul_max (J z.1 - J xStar) e).trans
          (mul_le_mul_of_nonneg_right hJ_x (norm_nonneg e))
      calc ‖rem‖ ≤ ‖F z.1 - F xStar - (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e‖ +
            ‖(Matrix.toEuclideanLin (J z.1 - J xStar)) e‖ := norm_sub_le _ _
        _ ≤ η₁ * ‖e‖ + η₁ * ‖e‖ := add_le_add h1 h2
        _ = 2 * η₁ * ‖e‖ := by ring
    have hY_norm_inv : (sigmaMinus (J z.1))⁻¹ ≤ hM := by
      have hhalf : sigmaMinus (J xStar) / 2 ≤ sigmaMinus (J z.1) := hsm_x.le
      have hpos_half : 0 < sigmaMinus (J xStar) / 2 := by linarith
      calc (sigmaMinus (J z.1))⁻¹ ≤ (sigmaMinus (J xStar) / 2)⁻¹ := inv_anti₀ hpos_half hhalf
        _ = hM := by dsimp only [hM]; ring
    have hYrem_norm : ‖(Matrix.toEuclideanLin (w4svY (svd (J z.1)))) rem‖ ≤ hM * (2 * η₁ * ‖e‖) :=
      (norm_w4svY_mulVec_le hD hsm_pos rem).trans
        (mul_le_mul hY_norm_inv hrem_norm (norm_nonneg _) hM_pos.le)
    have hYJ : w4svY (svd (J z.1)) * J z.1 = (svd (J z.1)).Vᵀ := by
      have h1 := w4svY_mul_J_mul_w4svX_of_det_ne_zero hD hdet_ne
      rw [w4svX_def] at h1
      calc w4svY (svd (J z.1)) * J z.1
          = (w4svY (svd (J z.1)) * J z.1) * ((svd (J z.1)).V * (svd (J z.1)).Vᵀ) := by
            rw [fullSVD_V_mul_transpose_self hD, Matrix.mul_one]
        _ = (w4svY (svd (J z.1)) * J z.1 * (svd (J z.1)).V) * (svd (J z.1)).Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = (svd (J z.1)).Vᵀ := by rw [h1, Matrix.one_mul]
    have hp_eq_Vtq : z.2 = (Matrix.toEuclideanLin (svd (J z.1)).Vᵀ) q := by
      dsimp only [q]
      rw [← toEuclideanLin_mul_fin2, fullSVD_V_transpose_mul_self hD]
      ext i; simp [Matrix.toEuclideanLin]
    have hz'2_eq : z'.2 =
        (Matrix.toEuclideanLin (svd (J z.1)).Vᵀ) ((1 - 2 * Δτ) • q - Δτ • e) -
          Δτ • (Matrix.toEuclideanLin (w4svY (svd (J z.1)))) rem := by
      dsimp only [z']
      rw [w4svStep_snd, hF_decomp, map_add, smul_add, ← sub_sub]
      congr 1
      rw [hp_eq_Vtq, ← toEuclideanLin_mul_fin2, ← toEuclideanLin_mul_fin2, hYJ,
        toEuclideanLin_mul_fin2]
      change (1 - 2 * Δτ) • (Matrix.toEuclideanLin (svd (J z.1)).Vᵀ) q -
        Δτ • (Matrix.toEuclideanLin (svd (J z.1)).Vᵀ) e =
        (Matrix.toEuclideanLin (svd (J z.1)).Vᵀ) ((1 - 2 * Δτ) • q - Δτ • e)
      simp only [map_sub, map_smul]
    have hz'2_norm : ‖z'.2‖ ≤ (1 + 2 * Δτ + Δτ * hM *
        (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * (‖e‖ + ‖z.2‖) := by
      have hF_norm : ‖F z.1‖ ≤ (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁) * ‖e‖ := by
        have h1 : ‖F z.1 - F xStar - (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e‖ ≤
            η₁ * ‖e‖ := hF_x
        have h2 : ‖(Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e‖ ≤
            (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|)) * ‖e‖ :=
          norm_toEuclideanLin_le_two_mul_max (J xStar) e
        have h3 : F z.1 = (F z.1 - F xStar -
            (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e) +
            (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap e := by
          rw [hxStar, sub_zero, sub_add_cancel]
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith [show
          (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁) * ‖e‖ =
          η₁ * ‖e‖ + (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|)) * ‖e‖ by ring])
      have hYF_norm : ‖(Matrix.toEuclideanLin (w4svY (svd (J z.1)))) (F z.1)‖ ≤
          hM * ((2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁) * ‖e‖) :=
        (norm_w4svY_mulVec_le hD hsm_pos (F z.1)).trans
          (mul_le_mul hY_norm_inv hF_norm (norm_nonneg _) hM_pos.le)
      have hp_term : ‖(1 - 2 * Δτ) • z.2‖ ≤ (1 + 2 * Δτ) * ‖z.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |1 - 2 * Δτ| ≤ 1 + 2 * Δτ := by
          rcases abs_cases (1 - 2 * Δτ) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
        exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      have hK_nn : 0 ≤ Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁) := by
        positivity
      have hΔτ_term : ‖Δτ • (Matrix.toEuclideanLin (w4svY (svd (J z.1)))) (F z.1)‖ ≤
          (Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * ‖e‖ := by
        rw [norm_smul, Real.norm_of_nonneg hΔτ0.le]
        have hmul := mul_le_mul_of_nonneg_left hYF_norm hΔτ0.le
        linarith [show Δτ * (hM * ((2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁) * ‖e‖)) =
          (Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * ‖e‖ by ring]
      dsimp only [z']
      rw [w4svStep_snd]
      calc ‖(1 - 2 * Δτ) • z.2 - Δτ • (Matrix.toEuclideanLin (w4svY (svd (J z.1)))) (F z.1)‖
          ≤ ‖(1 - 2 * Δτ) • z.2‖ +
              ‖Δτ • (Matrix.toEuclideanLin (w4svY (svd (J z.1)))) (F z.1)‖ := norm_sub_le _ _
        _ ≤ (1 + 2 * Δτ) * ‖z.2‖ +
              (Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * ‖e‖ :=
            add_le_add hp_term hΔτ_term
        _ ≤ (1 + 2 * Δτ + Δτ * hM *
              (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * (‖e‖ + ‖z.2‖) := by
            have h1 : 0 ≤ (1 + 2 * Δτ) * ‖e‖ := mul_nonneg (by positivity) (norm_nonneg e)
            have h2 : 0 ≤ (Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) *
                ‖z.2‖ := mul_nonneg hK_nn (norm_nonneg z.2)
            linarith [show (1 + 2 * Δτ + Δτ * hM *
              (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * (‖e‖ + ‖z.2‖) =
              (1 + 2 * Δτ) * ‖z.2‖ +
              (Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * ‖e‖ +
              (1 + 2 * Δτ) * ‖e‖ +
              (Δτ * hM * (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * ‖z.2‖ by ring]
    have he'_lt_δ₀ : ‖e'‖ < δ₀ := by
      have hρ_le : ρ * ‖e‖ ≤ 1 * ‖e‖ :=
        mul_le_mul_of_nonneg_right hρ1.le (norm_nonneg e)
      have hΔτ_le : Δτ * ‖s‖ ≤ 1 * (c * ‖s‖) := by
        rw [hc_two, show (1 : ℝ) * (2 * ‖s‖) = 2 * ‖s‖ by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg s)
      have hlyap_z : ‖e‖ + c * ‖s‖ = lyap z := rfl
      calc ‖e'‖ ≤ ρ * ‖e‖ + Δτ * ‖s‖ := he'_norm
        _ ≤ 1 * ‖e‖ + 1 * (c * ‖s‖) := add_le_add hρ_le hΔτ_le
        _ = lyap z := by rw [← hlyap_z]; ring
        _ < δ₀ := by linarith
    have hx'_mem : dist z'.1 xStar < δ₀ := by simpa [dist_eq_norm, e'] using he'_lt_δ₀
    have hV_x' := (hball hx'_mem).2.2.2
    have hV_diff : 2 * (∑ i : Fin 2, ∑ j : Fin 2,
        |((svd (J z'.1)).V - (svd (J z.1)).V) i j|) ≤ 2 * η₂ := by
      have htri_entry : ∀ i j : Fin 2,
          |((svd (J z'.1)).V - (svd (J z.1)).V) i j| ≤
            |((svd (J z'.1)).V - (svd (J xStar)).V) i j| +
              |((svd (J z.1)).V - (svd (J xStar)).V) i j| := by
        intro i j
        have hsub : ((svd (J z'.1)).V - (svd (J z.1)).V) i j =
            ((svd (J z'.1)).V - (svd (J xStar)).V) i j -
              ((svd (J z.1)).V - (svd (J xStar)).V) i j := by
          simp
        rw [hsub]
        exact abs_sub _ _
      have hsum_le : ∑ i : Fin 2, ∑ j : Fin 2, |((svd (J z'.1)).V - (svd (J z.1)).V) i j| ≤
          (∑ i : Fin 2, ∑ j : Fin 2, |((svd (J z'.1)).V - (svd (J xStar)).V) i j|) +
            ∑ i : Fin 2, ∑ j : Fin 2, |((svd (J z.1)).V - (svd (J xStar)).V) i j| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ htri_entry i j
      linarith
    let s' : EuclideanSpace ℝ (Fin 2) := e' + (Matrix.toEuclideanLin (svd (J z'.1)).V) z'.2
    have hs'_decomp : s' =
        ρ • s - Δτ • (Matrix.toEuclideanLin ((svd (J z.1)).V * w4svY (svd (J z.1)))) rem +
          (Matrix.toEuclideanLin ((svd (J z'.1)).V - (svd (J z.1)).V)) z'.2 := by
      have hV_split : (Matrix.toEuclideanLin (svd (J z'.1)).V) z'.2 =
          (Matrix.toEuclideanLin (svd (J z.1)).V) z'.2 +
            (Matrix.toEuclideanLin ((svd (J z'.1)).V - (svd (J z.1)).V)) z'.2 := by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hVz'2 : (Matrix.toEuclideanLin (svd (J z.1)).V) z'.2 =
          ((1 - 2 * Δτ) • q - Δτ • e) -
            Δτ • (Matrix.toEuclideanLin ((svd (J z.1)).V * w4svY (svd (J z.1)))) rem := by
        rw [hz'2_eq, map_sub, map_smul, ← toEuclideanLin_mul_fin2,
          fullSVD_V_mul_transpose_self hD, toEuclideanLin_mul_fin2]
        congr 1
        ext i; simp [Matrix.toEuclideanLin]
      dsimp only [s']
      rw [hV_split, hVz'2, he'_eq]
      dsimp only [s, ρ]
      module
    have hs'_norm : ‖s'‖ ≤ ρ * ‖s‖ + Δτ * hM * (2 * η₁ * ‖e‖) + 2 * η₂ * ‖z'.2‖ := by
      have h1 : ‖(Matrix.toEuclideanLin ((svd (J z.1)).V * w4svY (svd (J z.1)))) rem‖ ≤
          hM * (2 * η₁ * ‖e‖) := by
        rw [toEuclideanLin_mul_fin2, norm_toEuclideanLin_orth (svd (J z.1)).V hD.2.1]
        exact hYrem_norm
      have h2 : ‖(Matrix.toEuclideanLin ((svd (J z'.1)).V - (svd (J z.1)).V)) z'.2‖ ≤
          2 * η₂ * ‖z'.2‖ :=
        (norm_toEuclideanLin_le_two_mul_max ((svd (J z'.1)).V - (svd (J z.1)).V) z'.2).trans
          (mul_le_mul_of_nonneg_right hV_diff (norm_nonneg _))
      calc ‖s'‖ ≤ ‖ρ • s -
              Δτ • (Matrix.toEuclideanLin ((svd (J z.1)).V * w4svY (svd (J z.1)))) rem‖ +
            ‖(Matrix.toEuclideanLin ((svd (J z'.1)).V - (svd (J z.1)).V)) z'.2‖ := by
            rw [hs'_decomp]; exact norm_add_le _ _
        _ ≤ (‖ρ • s‖ +
              ‖Δτ • (Matrix.toEuclideanLin ((svd (J z.1)).V * w4svY (svd (J z.1)))) rem‖) +
            ‖(Matrix.toEuclideanLin ((svd (J z'.1)).V - (svd (J z.1)).V)) z'.2‖ :=
            add_le_add_left (norm_sub_le _ _) _
        _ ≤ ρ * ‖s‖ + Δτ * hM * (2 * η₁ * ‖e‖) + 2 * η₂ * ‖z'.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hΔτ0.le]
            have h1' := mul_le_mul_of_nonneg_left h1 hΔτ0.le
            linarith [show Δτ * (hM * (2 * η₁ * ‖e‖)) = Δτ * hM * (2 * η₁ * ‖e‖) by ring]
    have hη₁_bound : 2 * c * Δτ * hM * η₁ ≤ ε := by
      dsimp only [η₁]
      have hpos_d : 0 < 2 * c * Δτ * hM + 1 := by positivity
      calc 2 * c * Δτ * hM * (ε / (2 * c * Δτ * hM + 1))
          = (2 * c * Δτ * hM) / (2 * c * Δτ * hM + 1) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one hpos_d).mpr (by linarith)) hε0.le
        _ = ε := one_mul ε
    have hη₂_bound : 2 * c * (1 + 2 * Δτ + Δτ * hM *
        (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * η₂ ≤ 2 * ε := by
      dsimp only [η₂]
      have hpos_d : 0 < c * (1 + 2 * Δτ + Δτ * hM *
          (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) + 1 := by positivity
      calc 2 * c * (1 + 2 * Δτ + Δτ * hM *
            (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) *
            (ε / (c * (1 + 2 * Δτ + Δτ * hM *
              (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) + 1))
          = ((c * (1 + 2 * Δτ + Δτ * hM *
              (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁))) /
            (c * (1 + 2 * Δτ + Δτ * hM *
              (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) + 1)) * (2 * ε) := by ring
        _ ≤ 1 * (2 * ε) := by
            have hd1 : (c * (1 + 2 * Δτ + Δτ * hM *
                (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁))) /
              (c * (1 + 2 * Δτ + Δτ * hM *
                (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) + 1) ≤ 1 :=
              (div_le_one hpos_d).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = 2 * ε := one_mul _
    have hez_sum : ‖e‖ + ‖z.2‖ ≤ ((1 + 2 * c) / c) * lyap z := by
      obtain ⟨hl1, hl2⟩ := hlyap_lower z
      have hl2' : ‖z.2‖ ≤ ((1 + c) / c) * lyap z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
      have hadd : lyap z + ((1 + c) / c) * lyap z = ((1 + 2 * c) / c) * lyap z := by
        rw [← one_add_mul, one_add_div hc0.ne']
        congr 1; ring
      linarith
    have hlyap_z' : lyap z' = ‖e'‖ + c * ‖s'‖ := rfl
    have hmain : lyap z' ≤
        (ρ + Δτ / c) * lyap z + (ε + 2 * ε * ((1 + 2 * c) / c)) * lyap z := by
      have h1 : ‖e'‖ + c * ‖s'‖ ≤
          (ρ * ‖e‖ + Δτ * ‖s‖) +
            c * (ρ * ‖s‖ + Δτ * hM * (2 * η₁ * ‖e‖) + 2 * η₂ * ‖z'.2‖) :=
        add_le_add he'_norm (mul_le_mul_of_nonneg_left hs'_norm hc0.le)
      have h2 : ρ * ‖e‖ + Δτ * ‖s‖ + c * (ρ * ‖s‖) ≤ (ρ + Δτ / c) * lyap z := by
        have h1_e : ρ * ‖e‖ ≤ (ρ + Δτ / c) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (by linarith [div_pos hΔτ0 hc0]) (norm_nonneg e)
        have h1_s : Δτ * ‖s‖ + c * (ρ * ‖s‖) = (ρ + Δτ / c) * (c * ‖s‖) := by
          have hsc : Δτ * ‖s‖ = (Δτ / c) * (c * ‖s‖) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hc0.ne']
          linarith [show (ρ + Δτ / c) * (c * ‖s‖) = (Δτ / c) * (c * ‖s‖) + c * (ρ * ‖s‖) by ring]
        have hlyap_es : lyap z = ‖e‖ + c * ‖s‖ := rfl
        rw [hlyap_es]
        linarith [show (ρ + Δτ / c) * (‖e‖ + c * ‖s‖) =
          (ρ + Δτ / c) * ‖e‖ + (ρ + Δτ / c) * (c * ‖s‖) by ring]
      have h3 : c * (Δτ * hM * (2 * η₁ * ‖e‖)) ≤ ε * lyap z := by
        calc c * (Δτ * hM * (2 * η₁ * ‖e‖))
            = (2 * c * Δτ * hM * η₁) * ‖e‖ := by ring
          _ ≤ ε * lyap z := mul_le_mul hη₁_bound (hlyap_lower z).1 (norm_nonneg e) hε0.le
      have h4 : c * (2 * η₂ * ‖z'.2‖) ≤ 2 * ε * ((1 + 2 * c) / c) * lyap z := by
        calc c * (2 * η₂ * ‖z'.2‖)
            ≤ c * (2 * η₂ * ((1 + 2 * Δτ + Δτ * hM *
                (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * (‖e‖ + ‖z.2‖))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz'2_norm (by positivity))
                hc0.le
          _ = (2 * c * (1 + 2 * Δτ + Δτ * hM *
                (2 * (∑ i : Fin 2, ∑ j : Fin 2, |J xStar i j|) + η₁)) * η₂) * (‖e‖ + ‖z.2‖) := by
              ring
          _ ≤ (2 * ε) * (((1 + 2 * c) / c) * lyap z) :=
              mul_le_mul hη₂_bound hez_sum (by positivity) (by positivity)
          _ = 2 * ε * ((1 + 2 * c) / c) * lyap z := by ring
      rw [hlyap_z']
      linarith
    have hcoeff_eq : (ρ + Δτ / c) + (ε + 2 * ε * ((1 + 2 * c) / c)) = r := by
      have hfact : ε + 2 * ε * ((1 + 2 * c) / c) = ε * denomε := by
        dsimp only [denomε]; ring
      rw [hfact]
      dsimp only [ε]
      rw [div_mul_cancel₀ _ hdenomε.ne']
      ring
    calc lyap z' ≤ ((ρ + Δτ / c) + (ε + 2 * ε * ((1 + 2 * c) / c))) * lyap z := by
          linarith
      _ = r * lyap z := by rw [hcoeff_eq]
  refine ⟨δ, hδ_pos, fun z₀ hz₀1 hz₀2 ↦ ?_⟩
  have hlyap0_lt : lyap z₀ < δ₀ / 2 := by
    have hup := hlyap_upper z₀
    have hsum : ‖z₀.1 - xStar‖ + ‖z₀.2‖ < 2 * δ := by linarith
    have hprod : (1 + c) * (2 * δ) = δ₀ / 2 := by
      dsimp only [δ]
      have hc1 : 1 + c ≠ 0 := by positivity
      field_simp [hc1]
      ring
    have hlt := mul_lt_mul_of_pos_left hsum (by positivity : 0 < 1 + c)
    linarith
  have hiter_bound : ∀ n : ℕ, lyap (w4svIter F J svd Δτ z₀ n) ≤ r ^ n * lyap z₀ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hrk : r ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
      have hlyap_k : lyap (w4svIter F J svd Δτ z₀ k) < δ₀ / 2 := by
        have h1 : r ^ k * lyap z₀ ≤ 1 * lyap z₀ :=
          mul_le_mul_of_nonneg_right hrk (hlyap_nonneg z₀)
        linarith
      rw [w4svIter_succ]
      calc lyap (w4svStep F J svd Δτ (w4svIter F J svd Δτ z₀ k))
          ≤ r * lyap (w4svIter F J svd Δτ z₀ k) := hstep_bound _ hlyap_k
        _ ≤ r * (r ^ k * lyap z₀) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (k + 1) * lyap z₀ := by rw [pow_succ']; ring
  have hpow_lim : Tendsto (fun n : ℕ ↦ r ^ n * lyap z₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const (lyap z₀)
  refine ⟨?_, ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hlyap_lower (w4svIter F J svd Δτ z₀ n)).1.trans (hiter_bound n)) hpow_lim
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound2 : ∀ n : ℕ, ‖(w4svIter F J svd Δτ z₀ n).2‖ ≤
        ((1 + c) / c) * (r ^ n * lyap z₀) := by
      intro n
      have h1 := (hlyap_lower (w4svIter F J svd Δτ z₀ n)).2
      have h2 := hiter_bound n
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      nlinarith
    have hpow_lim2 : Tendsto (fun n : ℕ ↦ ((1 + c) / c) * (r ^ n * lyap z₀)) atTop (𝓝 0) := by
      simpa using hpow_lim.const_mul ((1 + c) / c)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound2 hpow_lim2

/-- Whenever `F x* = 0`, `F` is Fréchet differentiable at `x*` with Jacobian `J x*` continuous
at `x*` and having distinct positive singular values (`0 < sigmaMinus (J x*) < sigmaPlus (J x*)`),
there exists a full SVD selector `svd` (via `exists_continuousAt_fullSVD2x2`) for which the W4SV
iterates with `0 < Δτ < 1` converge to `(x*, 0)` from all initial states sufficiently close to
`(x*, 0)`. -/
theorem exists_svd_tendsto_w4svIter_of_nonsingular
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (xStar : EuclideanSpace ℝ (Fin 2))
    (hxStar : F xStar = 0)
    (hF : HasFDerivAt F (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap xStar)
    (hJ : ContinuousAt J xStar)
    (hgap : sigmaMinus (J xStar) < sigmaPlus (J xStar))
    (hns : 0 < sigmaMinus (J xStar))
    {Δτ : ℝ} (hΔτ0 : 0 < Δτ) (hΔτ1 : Δτ < 1) :
    ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
      (∀ A, (svd A).IsFullSVD A) ∧
      ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖z₀.1 - xStar‖ < δ → ‖z₀.2‖ < δ →
        Tendsto (fun n : ℕ ↦ (w4svIter F J svd Δτ z₀ n).1) atTop (𝓝 xStar) ∧
        Tendsto (fun n : ℕ ↦ (w4svIter F J svd Δτ z₀ n).2) atTop (𝓝 0) := by
  obtain ⟨svd, hsvd, _, hsvd_V⟩ := exists_continuousAt_fullSVD2x2 hgap hns
  exact ⟨svd, hsvd, prop_w4sv_nonsingular_convergence F J svd hsvd xStar hxStar hF hJ
    (hsvd_V.comp hJ) hns hΔτ0 hΔτ1⟩

end NonsingularConvergence

/-! ### 3. Singularity Escape and Synthesis (Theorem 1) -/

section SingularEscapeAndSynthesis

/-- Coordinate-free orthogonal singular-step escape: if at step `n` the `2 × 2` Jacobian `J xₙ`
is singular (`det = 0`) with `0 < sigmaPlus (J xₙ)` and `F xₙ ≠ 0`, and the non-alignment
condition
`⟪u₊^{(n)}, F xₙ⟫ ⟪v₋^{(n)}, v₊^{(n+1)}⟫ + σ₊^{(n)} ⟪u₋^{(n)}, F xₙ⟫ ⟪v₋^{(n)}, v₋^{(n+1)}⟫ ≠ 0`
holds (with no orientation-parity restriction on `Dₙ.V, Dₙ₊₁.V`), then the two-step W4SV
increment `xₙ₊₂ - xₙ₊₁` at `Δτ = 1 / 2` has strictly nonzero inner product along `v₋^{(n)}`, and
in particular `xₙ₊₂ ≠ xₙ₊₁`. -/
theorem thm1_w4sv_singular_escape_o2
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hDn : (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
      (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hdet : (J (w4svIter F J svd (1 / 2) z₀ n).1).det = 0)
    (hs0 : 0 < sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hnonalign :
      let zn := w4svIter F J svd (1 / 2) z₀ n
      let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
      let Dn := svd (J zn.1)
      let Dn1 := svd (J zn1.1)
      inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) (F zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 0)) +
        sigmaPlus (J zn.1) * inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) (F zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 1)) ≠ 0) :
    let zn := w4svIter F J svd (1 / 2) z₀ n
    let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
    let zn2 := w4svIter F J svd (1 / 2) z₀ (n + 2)
    let Dn := svd (J zn.1)
    let vm := WithLp.toLp 2 (Dn.V.col 1)
    inner ℝ vm (zn2.1 - zn1.1) ≠ 0 ∧ zn2.1 ≠ zn1.1 := by
  intro zn zn1 zn2 Dn vm
  have hinner_ne : inner ℝ vm (zn2.1 - zn1.1) ≠ 0 :=
    (w4svIter_two_step_increment_inner_ne_zero F J svd z₀ n hDn hdet hs0).mpr hnonalign
  refine ⟨hinner_ne, fun heq ↦ hinner_ne ?_⟩
  rw [heq, sub_self, inner_zero_right]

/-- Trigonometric singular-step escape: if at step `n` the `2 × 2` Jacobian `J xₙ` is singular
(`det = 0`) with `0 < sigmaPlus (J xₙ)` and `F xₙ ≠ 0`, and the angles `θ` (between `F xₙ` and
`u₊^{(n)}`) and `φ` (between `v₊^{(n)}` and `v₊^{(n+1)}`) do not satisfy the alignment condition,
then the two-step W4SV increment `xₙ₊₂ - xₙ₊₁` at `Δτ = 1 / 2` has strictly nonzero inner product
along the null right-singular direction `v₋^{(n)}`, and in particular `xₙ₊₂ ≠ xₙ₊₁`. -/
theorem thm1_w4sv_singular_escape
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (hDn : (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
      (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hdet : (J (w4svIter F J svd (1 / 2) z₀ n).1).det = 0)
    (hs0 : 0 < sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1))
    (hF : F (w4svIter F J svd (1 / 2) z₀ n).1 ≠ 0)
    (θ φ : ℝ)
    (hFu : inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).U.col 0))
        (F (w4svIter F J svd (1 / 2) z₀ n).1) =
      ‖F (w4svIter F J svd (1 / 2) z₀ n).1‖ * Real.cos θ)
    (hFum : inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).U.col 1))
        (F (w4svIter F J svd (1 / 2) z₀ n).1) =
      ‖F (w4svIter F J svd (1 / 2) z₀ n).1‖ * Real.sin θ)
    (hvp : WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ (n + 1)).1)).V.col 0) =
      Real.cos φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 0) -
        Real.sin φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
    (hvm : WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ (n + 1)).1)).V.col 1) =
      Real.sin φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 0) +
        Real.cos φ • WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
    (hnonalign : ¬ ((Real.cos θ = 0 ∧ Real.cos φ = 0) ∨
      (Real.cos θ ≠ 0 ∧ Real.cos φ ≠ 0 ∧
        Real.tan φ = sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1) * Real.tan θ))) :
    let zn := w4svIter F J svd (1 / 2) z₀ n
    let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
    let zn2 := w4svIter F J svd (1 / 2) z₀ (n + 2)
    let Dn := svd (J zn.1)
    let vm := WithLp.toLp 2 (Dn.V.col 1)
    inner ℝ vm (zn2.1 - zn1.1) ≠ 0 ∧ zn2.1 ≠ zn1.1 := by
  intro zn zn1 zn2 Dn vm
  obtain ⟨_, _, hvm_eq⟩ := w4svIter_two_step_increment_trig F J svd z₀ n hDn hdet hs0 θ φ
    hFu hFum hvp hvm
  have hFnorm : ‖F zn.1‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hcoeff_ne :
      ‖F zn.1‖ / (4 * sigmaPlus (J zn.1)) *
        (Real.cos θ * Real.sin φ - sigmaPlus (J zn.1) * Real.sin θ * Real.cos φ) ≠ 0 :=
    (w4sv_singular_alignment_iff hs0 hFnorm).not.mpr hnonalign
  have hinner_ne : inner ℝ vm (zn2.1 - zn1.1) ≠ 0 := by
    rw [hvm_eq]
    exact hcoeff_ne
  refine ⟨hinner_ne, fun heq ↦ hinner_ne ?_⟩
  rw [heq, sub_self, inner_zero_right]

/-- Combined nonsingular convergence and orthogonal singular-step escape for a two-dimensional
system `F` with matrix family `J` at step size `Δτ = 1 / 2`: at any nonsingular root `x*` where `F`
is Fréchet differentiable with `J` continuous at `x*` and
`0 < sigmaMinus (J x*) < sigmaPlus (J x*)`, there exists a full SVD selector `svd` such that the
W4SV iterates converge locally to `(x*, 0)`; and at any singular iterate `xₙ` (`det (J xₙ) = 0`,
`0 < sigmaPlus (J xₙ)`), the two-step W4SV increment escapes `xₙ₊₁` along `v₋^{(n)}` whenever the
coordinate-free alignment expression is nonzero. -/
theorem thm1_w4sv_synthesis
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ (xStar : EuclideanSpace ℝ (Fin 2)),
      F xStar = 0 →
      HasFDerivAt F (Matrix.toEuclideanLin (J xStar)).toContinuousLinearMap xStar →
      ContinuousAt J xStar →
      0 < sigmaMinus (J xStar) →
      sigmaMinus (J xStar) < sigmaPlus (J xStar) →
      ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
        (∀ A, (svd A).IsFullSVD A) ∧
        ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖z₀.1 - xStar‖ < δ → ‖z₀.2‖ < δ →
          Tendsto (fun n : ℕ ↦ (w4svIter F J svd (1 / 2) z₀ n).1) atTop (𝓝 xStar) ∧
          Tendsto (fun n : ℕ ↦ (w4svIter F J svd (1 / 2) z₀ n).2) atTop (𝓝 0)) ∧
    (∀ (svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2)
      (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (n : ℕ),
      (svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).IsFullSVD
        (J (w4svIter F J svd (1 / 2) z₀ n).1) →
      (J (w4svIter F J svd (1 / 2) z₀ n).1).det = 0 →
      0 < sigmaPlus (J (w4svIter F J svd (1 / 2) z₀ n).1) →
      (let zn := w4svIter F J svd (1 / 2) z₀ n
       let zn1 := w4svIter F J svd (1 / 2) z₀ (n + 1)
       let Dn := svd (J zn.1)
       let Dn1 := svd (J zn1.1)
       inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) (F zn.1) *
           inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 0)) +
         sigmaPlus (J zn.1) * inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) (F zn.1) *
           inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 1)) ≠ 0) →
      inner ℝ (WithLp.toLp 2 ((svd (J (w4svIter F J svd (1 / 2) z₀ n).1)).V.col 1))
        ((w4svIter F J svd (1 / 2) z₀ (n + 2)).1 - (w4svIter F J svd (1 / 2) z₀ (n + 1)).1) ≠ 0 ∧
      (w4svIter F J svd (1 / 2) z₀ (n + 2)).1 ≠ (w4svIter F J svd (1 / 2) z₀ (n + 1)).1) := by
  refine ⟨fun xStar hxStar hF hJ hns hgap ↦ ?_, fun svd z₀ n hDn hdet hs0 hna ↦ ?_⟩
  · exact exists_svd_tendsto_w4svIter_of_nonsingular F J xStar hxStar hF hJ hgap hns
      (by norm_num) (by norm_num)
  · exact thm1_w4sv_singular_escape_o2 F J svd z₀ n hDn hdet hs0 hna

/-! ### 4. Explicit Convergence at a Singular Root -/

/-- Canonical two-dimensional nonlinear model `F(x, y) = (x^2, y)^T` whose Jacobian at the root
`(0, 0)^T` is singular (`det J(0, 0) = 0`) with one positive singular value (`σ₊ = 1`). -/
def quadSingularF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 ^ 2, v 1]

/-- Jacobian matrix `diag(2 x, 1)` of `quadSingularF`. -/
def quadSingularJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2 * v 0, 1]

/-- Fréchet derivative of `quadSingularF` at `v` equals `(quadSingularJ v).toEuclideanLin`. -/
theorem hasFDerivAt_quadSingularF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadSingularF
      (Matrix.toEuclideanLin (quadSingularJ v)).toContinuousLinearMap v := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0 ^ 2, x 1])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (2 * v 0 ^ (2 - 1)) • p0 else p1) v := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [p0] using p0.hasFDerivAt.pow 2
    · simpa [p1] using p1.hasFDerivAt
  refine ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![v 0 ^ 2, v 1]).comp v hpi).congr_fderiv ?_
  ext w i
  fin_cases i <;>
    simp [p0, p1, quadSingularJ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- `quadSingularJ` is continuous everywhere. -/
theorem continuous_quadSingularJ : Continuous quadSingularJ := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private noncomputable def quadSingularSVD (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.FullSVD 2 2 :=
  if A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 1 ∧ |A 0 0| ≤ 1 then
    let ε : ℝ := if 0 ≤ A 0 0 then 1 else -1
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => ε | 1, 0 => 1 | 1, 1 => 0
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
    ⟨U, ![1, |A 0 0|], V⟩
  else
    Matrix.canonicalFullSVD A

private lemma isFullSVD_quadSingularSVD (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (quadSingularSVD A).IsFullSVD A := by
  by_cases h : A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 1 ∧ |A 0 0| ≤ 1
  · rw [quadSingularSVD, ite_eq_left h]
    obtain ⟨h01, h10, h11, hle⟩ := h
    refine ⟨?_, ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      split_ifs <;> norm_num
    · rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i
      · norm_num
      · exact abs_nonneg _
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hle
      · exact absurd hij (by decide)
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_fin_two]
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, zero_add]
        split_ifs with hp
        · rw [one_mul, mul_one]; exact (abs_of_nonneg hp).symm
        · push Not at hp
          rw [abs_of_neg hp]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h01]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
  · rw [quadSingularSVD, ite_eq_right h]
    exact Matrix.isFullSVD_canonicalFullSVD A

private lemma quadSingularStep_formulas (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (hx : |z.1 0| ≤ 1 / 2) :
    let z' := w4svStep quadSingularF quadSingularJ quadSingularSVD (1 / 2) z
    z'.1 0 = z.1 0 + z.2 1 / 2 ∧
    z'.1 1 = z.1 1 + z.2 0 / 2 ∧
    z'.2 0 = -(z.1 1 / 2) ∧
    z'.2 1 = -(z.1 0 / 4) := by
  intro z'
  have hcond : quadSingularJ z.1 0 1 = 0 ∧ quadSingularJ z.1 1 0 = 0 ∧
      quadSingularJ z.1 1 1 = 1 ∧ |quadSingularJ z.1 0 0| ≤ 1 := by
    refine ⟨by simp [quadSingularJ], by simp [quadSingularJ], by simp [quadSingularJ], ?_⟩
    simp only [quadSingularJ, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, abs_mul,
      Nat.abs_ofNat]
    linarith
  have hJ00 : quadSingularJ z.1 0 0 = 2 * z.1 0 := by simp [quadSingularJ]
  have hSVD_eq : quadSingularSVD (quadSingularJ z.1) =
      ⟨Matrix.of fun i j ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => (if 0 ≤ 2 * z.1 0 then 1 else -1) | 1, 0 => 1 | 1, 1 => 0,
        ![1, |2 * z.1 0|],
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0⟩ := by
    rw [quadSingularSVD, ite_eq_left hcond]
    simp [hJ00]
  have hs0_svd : (quadSingularSVD (quadSingularJ z.1)).s (0 : Fin 2) = 1 := by
    rw [hSVD_eq]; rfl
  have hs1_svd : (quadSingularSVD (quadSingularJ z.1)).s (1 : Fin 2) = |2 * z.1 0| := by
    rw [hSVD_eq]; rfl
  have hs0_ne : (quadSingularSVD (quadSingularJ z.1)).s (0 : Fin 2) ≠ 0 := by
    rw [hs0_svd]; norm_num
  have hD := isFullSVD_quadSingularSVD (quadSingularJ z.1)
  have hY : w4svY (quadSingularSVD (quadSingularJ z.1)) =
      hatSigmaInv (quadSingularSVD (quadSingularJ z.1)) *
        (quadSingularSVD (quadSingularJ z.1)).Uᵀ :=
    w4svY_eq_hatSigmaInv_mul_transpose hD
  have hx'_0 : z'.1 0 = z.1 0 + z.2 1 / 2 := by
    dsimp only [z']
    rw [w4svStep_fst, w4svX_def, hSVD_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hx'_1 : z'.1 1 = z.1 1 + z.2 0 / 2 := by
    dsimp only [z']
    rw [w4svStep_fst, w4svX_def, hSVD_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hU00 : (quadSingularSVD (quadSingularJ z.1)).U 0 0 = 0 := by rw [hSVD_eq]; rfl
  have hU10 : (quadSingularSVD (quadSingularJ z.1)).U 1 0 = 1 := by rw [hSVD_eq]; rfl
  have hp'_0 : z'.2 0 = -(z.1 1 / 2) := by
    dsimp only [z']
    rw [w4svStep_half_snd, hY]
    simp only [hatSigmaInv_def, hs0_svd, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, zero_ne_one, mul_zero, zero_mul,
      add_zero, zero_add, quadSingularF, hU00, hU10]
    ring
  have hU01 : (quadSingularSVD (quadSingularJ z.1)).U 0 1 =
      if 0 ≤ 2 * z.1 0 then 1 else -1 := by rw [hSVD_eq]; rfl
  have hU11 : (quadSingularSVD (quadSingularJ z.1)).U 1 1 = 0 := by rw [hSVD_eq]; rfl
  have hp'_1 : z'.2 1 = -(z.1 0 / 4) := by
    dsimp only [z']
    rw [w4svStep_half_snd, hY]
    by_cases hx0 : z.1 0 = 0
    · have hs1_zero : (quadSingularSVD (quadSingularJ z.1)).s (1 : Fin 2) = 0 := by
        rw [hs1_svd, hx0]; simp
      rw [hatSigmaInv_of_sigmaMinus_eq_zero hs0_ne hs1_zero, hs0_svd]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, quadSingularF, hx0, hU11]
      ring
    · have hs1_ne : (quadSingularSVD (quadSingularJ z.1)).s (1 : Fin 2) ≠ 0 := by
        rw [hs1_svd]; simp [hx0]
      rw [hatSigmaInv_of_ne_zero hs0_ne hs1_ne, hs0_svd, hs1_svd]
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, quadSingularF, hU01, hU11]
      have hsign : (if 0 ≤ 2 * z.1 0 then (1 : ℝ) else -1) * z.1 0 = |z.1 0| := by
        split_ifs with hp
        · rw [one_mul, abs_of_nonneg (by linarith)]
        · push Not at hp; rw [neg_one_mul, abs_of_neg (by linarith)]
      have habs2 : |2 * z.1 0| = 2 * |z.1 0| := by simp [abs_mul]
      have habs_ne : |z.1 0| ≠ 0 := abs_ne_zero.mpr hx0
      calc -(1 / 2) * (((|2 * z.1 0|)⁻¹ *
              (if 0 ≤ 2 * z.1 0 then (1 : ℝ) else -1)) * z.1 0 ^ 2)
          = -(1 / 2 * ((2 * |z.1 0|)⁻¹ *
              (((if 0 ≤ 2 * z.1 0 then (1 : ℝ) else -1) * z.1 0) * z.1 0))) := by
              rw [habs2]; ring
        _ = -(1 / 2 * ((2 * |z.1 0|)⁻¹ * (|z.1 0| * z.1 0))) := by rw [hsign]
        _ = -(z.1 0 / 4) := by field_simp [habs_ne]; ring
  exact ⟨hx'_0, hx'_1, hp'_0, hp'_1⟩

/-- **Explicit convergence at a singular root**: for `quadSingularF(x, y) = (x^2, y)^T`, the
Jacobian `quadSingularJ(x, y) = diag(2 x, 1)` is its continuous Fréchet derivative everywhere
and is singular at the root `(0, 0)^T` (`det J(0, 0) = 0`) with `sigmaPlus (J(0, 0)) = 1 > 0`,
yet there exists a full SVD selector `svd` such that the W4SV iteration with `Δτ = 1 / 2`
converges to `((0, 0)^T, (0, 0)^T)` from every initial state `z₀` sufficiently close to
`((0, 0)^T, (0, 0)^T)`. -/
theorem singular_root_quad_model_w4sv_convergence :
    quadSingularF 0 = 0 ∧
    (∀ v, HasFDerivAt quadSingularF
      (Matrix.toEuclideanLin (quadSingularJ v)).toContinuousLinearMap v) ∧
    Continuous quadSingularJ ∧
    (quadSingularJ 0).det = 0 ∧
    sigmaPlus (quadSingularJ 0) = 1 ∧
    ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
      (∀ A, (svd A).IsFullSVD A) ∧
      ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖z₀.1‖ < δ → ‖z₀.2‖ < δ →
        Tendsto (fun n : ℕ ↦ (w4svIter quadSingularF quadSingularJ svd (1 / 2) z₀ n).1)
          atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (w4svIter quadSingularF quadSingularJ svd (1 / 2) z₀ n).2)
          atTop (𝓝 0) := by
  have hF0 : quadSingularF 0 = 0 := by
    ext i; fin_cases i <;> simp [quadSingularF]
  have hJ0_det : (quadSingularJ 0).det = 0 := by simp [quadSingularJ]
  have hJ0_sp : sigmaPlus (quadSingularJ 0) = 1 := by
    have hD := isFullSVD_quadSingularSVD (quadSingularJ 0)
    have hcond : quadSingularJ 0 0 1 = 0 ∧ quadSingularJ 0 1 0 = 0 ∧
        quadSingularJ 0 1 1 = 1 ∧ |quadSingularJ 0 0 0| ≤ 1 := by
      simp [quadSingularJ]
    rw [← fullSVD_s_zero_eq hD, quadSingularSVD, ite_eq_left hcond]
    rfl
  refine ⟨hF0, hasFDerivAt_quadSingularF, continuous_quadSingularJ, hJ0_det, hJ0_sp,
    quadSingularSVD, isFullSVD_quadSingularSVD, 1 / 16, by norm_num, ?_⟩
  let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    |z.1 0| + (5 / 4) * |z.1 0 + z.2 1| + |z.1 1| + (5 / 4) * |z.1 1 + z.2 0|
  have hφ_nonneg : ∀ z, 0 ≤ φ z := fun z ↦ by dsimp only [φ]; positivity
  have hφ_step : ∀ z, φ z ≤ 1 / 2 →
      φ (w4svStep quadSingularF quadSingularJ quadSingularSVD (1 / 2) z) ≤ (9 / 10) * φ z := by
    intro z hφ_le
    have hx : |z.1 0| ≤ 1 / 2 := by
      dsimp only [φ] at hφ_le
      linarith [show 0 ≤ (5 / 4 : ℝ) * |z.1 0 + z.2 1| + |z.1 1| + (5 / 4) * |z.1 1 + z.2 0| by
        positivity]
    obtain ⟨hx0', hx1', hp0', hp1'⟩ := quadSingularStep_formulas z hx
    have h1 : |z.1 0 + z.2 1 / 2| ≤ (1 / 2) * |z.1 0| + (1 / 2) * |z.1 0 + z.2 1| := by
      have hid : z.1 0 + z.2 1 / 2 = (1 / 2) * z.1 0 + (1 / 2) * (z.1 0 + z.2 1) := by ring
      rw [hid]
      calc |(1 / 2) * z.1 0 + (1 / 2) * (z.1 0 + z.2 1)|
          ≤ |(1 / 2) * z.1 0| + |(1 / 2) * (z.1 0 + z.2 1)| := abs_add_le _ _
        _ = (1 / 2) * |z.1 0| + (1 / 2) * |z.1 0 + z.2 1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : |(z.1 0 + z.2 1 / 2) + -(z.1 0 / 4)| ≤
        (1 / 4) * |z.1 0| + (1 / 2) * |z.1 0 + z.2 1| := by
      have hid : (z.1 0 + z.2 1 / 2) + -(z.1 0 / 4) =
          (1 / 4) * z.1 0 + (1 / 2) * (z.1 0 + z.2 1) := by ring
      rw [hid]
      calc |(1 / 4) * z.1 0 + (1 / 2) * (z.1 0 + z.2 1)|
          ≤ |(1 / 4) * z.1 0| + |(1 / 2) * (z.1 0 + z.2 1)| := abs_add_le _ _
        _ = (1 / 4) * |z.1 0| + (1 / 2) * |z.1 0 + z.2 1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 : |z.1 1 + z.2 0 / 2| ≤ (1 / 2) * |z.1 1| + (1 / 2) * |z.1 1 + z.2 0| := by
      have hid : z.1 1 + z.2 0 / 2 = (1 / 2) * z.1 1 + (1 / 2) * (z.1 1 + z.2 0) := by ring
      rw [hid]
      calc |(1 / 2) * z.1 1 + (1 / 2) * (z.1 1 + z.2 0)|
          ≤ |(1 / 2) * z.1 1| + |(1 / 2) * (z.1 1 + z.2 0)| := abs_add_le _ _
        _ = (1 / 2) * |z.1 1| + (1 / 2) * |z.1 1 + z.2 0| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h4 : |(z.1 1 + z.2 0 / 2) + -(z.1 1 / 2)| = (1 / 2) * |z.1 1 + z.2 0| := by
      have hid : (z.1 1 + z.2 0 / 2) + -(z.1 1 / 2) = (1 / 2) * (z.1 1 + z.2 0) := by ring
      rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    dsimp only [φ]
    rw [hx0', hx1', hp0', hp1']
    linarith [abs_nonneg (z.1 0), abs_nonneg (z.1 0 + z.2 1),
      abs_nonneg (z.1 1), abs_nonneg (z.1 1 + z.2 0)]
  intro z₀ hz₀1 hz₀2
  have hφ0 : φ z₀ ≤ 1 / 2 := by
    have hx0 : |z₀.1 0| ≤ 1 / 16 := (PiLp.norm_apply_le z₀.1 0).trans hz₀1.le
    have hx1 : |z₀.1 1| ≤ 1 / 16 := (PiLp.norm_apply_le z₀.1 1).trans hz₀1.le
    have hp0 : |z₀.2 0| ≤ 1 / 16 := (PiLp.norm_apply_le z₀.2 0).trans hz₀2.le
    have hp1 : |z₀.2 1| ≤ 1 / 16 := (PiLp.norm_apply_le z₀.2 1).trans hz₀2.le
    have hs1 : |z₀.1 0 + z₀.2 1| ≤ 1 / 8 := (abs_add_le _ _).trans (by linarith)
    have hs2 : |z₀.1 1 + z₀.2 0| ≤ 1 / 8 := (abs_add_le _ _).trans (by linarith)
    dsimp only [φ]
    linarith
  have hiter_φ : ∀ n : ℕ,
      φ (w4svIter quadSingularF quadSingularJ quadSingularSVD (1 / 2) z₀ n) ≤
        (9 / 10 : ℝ) ^ n * φ z₀ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk_pow : (9 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hφ_k :
          φ (w4svIter quadSingularF quadSingularJ quadSingularSVD (1 / 2) z₀ k) ≤ 1 / 2 := by
        nlinarith [hφ_nonneg z₀]
      rw [w4svIter_succ]
      calc φ (w4svStep quadSingularF quadSingularJ quadSingularSVD (1 / 2)
              (w4svIter quadSingularF quadSingularJ quadSingularSVD (1 / 2) z₀ k))
          ≤ (9 / 10) * φ (w4svIter quadSingularF quadSingularJ quadSingularSVD (1 / 2) z₀ k) :=
            hφ_step _ hφ_k
        _ ≤ (9 / 10) * ((9 / 10 : ℝ) ^ k * φ z₀) := by linarith
        _ = (9 / 10 : ℝ) ^ (k + 1) * φ z₀ := by rw [pow_succ']; ring
  have hlim_φ : Tendsto (fun n : ℕ ↦ (9 / 10 : ℝ) ^ n * φ z₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) < 1)).mul_const (φ z₀)
  refine ⟨?_, ?_⟩
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hlim_φ.const_mul 2)
    let zn := w4svIter quadSingularF quadSingularJ quadSingularSVD (1 / 2) z₀ n
    have h0 : |zn.1 0| ≤ φ zn := by
      dsimp only [φ]; linarith [show 0 ≤ (5 / 4 : ℝ) * |zn.1 0 + zn.2 1| + |zn.1 1| +
        (5 / 4) * |zn.1 1 + zn.2 0| by positivity]
    have h1 : |zn.1 1| ≤ φ zn := by
      dsimp only [φ]; linarith [show 0 ≤ |zn.1 0| + (5 / 4 : ℝ) * |zn.1 0 + zn.2 1| +
        (5 / 4) * |zn.1 1 + zn.2 0| by positivity]
    have hsq : ‖zn.1‖ ^ 2 ≤ (2 * φ zn) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      rw [← sq_abs (zn.1 0), ← sq_abs (zn.1 1)]
      nlinarith [abs_nonneg (zn.1 0), abs_nonneg (zn.1 1)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
      (mul_le_mul_of_nonneg_left (hiter_φ n) (by norm_num))
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hlim_φ.const_mul 4)
    let zn := w4svIter quadSingularF quadSingularJ quadSingularSVD (1 / 2) z₀ n
    have h0 : |zn.1 0| ≤ φ zn := by
      dsimp only [φ]; linarith [show 0 ≤ (5 / 4 : ℝ) * |zn.1 0 + zn.2 1| + |zn.1 1| +
        (5 / 4) * |zn.1 1 + zn.2 0| by positivity]
    have h1 : |zn.1 1| ≤ φ zn := by
      dsimp only [φ]; linarith [show 0 ≤ |zn.1 0| + (5 / 4 : ℝ) * |zn.1 0 + zn.2 1| +
        (5 / 4) * |zn.1 1 + zn.2 0| by positivity]
    have hs1 : |zn.1 0 + zn.2 1| ≤ φ zn := by
      dsimp only [φ]; linarith [show 0 ≤ |zn.1 0| + |zn.1 1| +
        (5 / 4) * |zn.1 1 + zn.2 0| by positivity, abs_nonneg (zn.1 0 + zn.2 1)]
    have hs2 : |zn.1 1 + zn.2 0| ≤ φ zn := by
      dsimp only [φ]; linarith [show 0 ≤ |zn.1 0| + (5 / 4 : ℝ) * |zn.1 0 + zn.2 1| +
        |zn.1 1| by positivity, abs_nonneg (zn.1 1 + zn.2 0)]
    have hp0 : |zn.2 0| ≤ 2 * φ zn := by
      have hid : zn.2 0 = (zn.1 1 + zn.2 0) - zn.1 1 := by ring
      rw [hid]; exact (abs_sub _ _).trans (by linarith)
    have hp1 : |zn.2 1| ≤ 2 * φ zn := by
      have hid : zn.2 1 = (zn.1 0 + zn.2 1) - zn.1 0 := by ring
      rw [hid]; exact (abs_sub _ _).trans (by linarith)
    have hsq : ‖zn.2‖ ^ 2 ≤ (4 * φ zn) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      rw [← sq_abs (zn.2 0), ← sq_abs (zn.2 1)]
      nlinarith [abs_nonneg (zn.2 0), abs_nonneg (zn.2 1)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
      (mul_le_mul_of_nonneg_left (hiter_φ n) (by norm_num))

end SingularEscapeAndSynthesis

/-! ### 5. Benchmark Local Convergence Applications (Section 3) -/

section BenchmarkConvergence

private lemma continuousAt_euclid_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).continuousAt

/-- **Rosenbrock local convergence**: for any `0 < Δτ < 1`, there exists a full SVD selector `svd`
such that the W4SV iterates on `rosenbrockF` converge to the unique root `(1, 1)^T` from all
initial states sufficiently close to `((1, 1)^T, (0, 0)^T)`. -/
theorem rosenbrock_w4sv_local_convergence {Δτ : ℝ} (hΔτ0 : 0 < Δτ) (hΔτ1 : Δτ < 1) :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
      (∀ A, (svd A).IsFullSVD A) ∧
      ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖z₀.1 - xStar‖ < δ → ‖z₀.2‖ < δ →
        Tendsto (fun n : ℕ ↦ (w4svIter rosenbrockF rosenbrockJ svd Δτ z₀ n).1)
          atTop (𝓝 xStar) ∧
        Tendsto (fun n : ℕ ↦ (w4svIter rosenbrockF rosenbrockJ svd Δτ z₀ n).2)
          atTop (𝓝 0) := by
  intro xStar
  have hJ_cont : ContinuousAt rosenbrockJ xStar := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [rosenbrockJ_apply]
    · exact continuousAt_const.mul (continuousAt_euclid_coord xStar 0)
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
  have hdet : (rosenbrockJ xStar).det ≠ 0 := det_rosenbrockJ_ne_zero xStar
  have hns : 0 < sigmaMinus (rosenbrockJ xStar) :=
    lt_of_le_of_ne (sigmaMinus_nonneg _) (Ne.symm
      ((sigmaMinus_eq_zero_iff_det_eq_zero _).not.mpr hdet))
  have hgap : sigmaMinus (rosenbrockJ xStar) < sigmaPlus (rosenbrockJ xStar) := by
    refine sigmaMinus_lt_sigmaPlus_of_gram_ne (rosenbrockJ xStar) (Or.inl ?_)
    simp [rosenbrockJ_apply, xStar, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num
  exact exists_svd_tendsto_w4svIter_of_nonsingular rosenbrockF rosenbrockJ xStar
    rosenbrockF_root (hasFDerivAt_rosenbrockF xStar) hJ_cont hgap hns hΔτ0 hΔτ1

/-- **Beale local convergence**: for any `0 < Δτ < 1`, there exists a full SVD selector `svd`
such that the W4SV iterates on `bealeF` converge to the unique root `(3, 1/2)^T` from all
initial states sufficiently close to `((3, 1/2)^T, (0, 0)^T)`. -/
theorem beale_w4sv_local_convergence {Δτ : ℝ} (hΔτ0 : 0 < Δτ) (hΔτ1 : Δτ < 1) :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1 / 2]
    ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
      (∀ A, (svd A).IsFullSVD A) ∧
      ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖z₀.1 - xStar‖ < δ → ‖z₀.2‖ < δ →
        Tendsto (fun n : ℕ ↦ (w4svIter bealeF bealeJ svd Δτ z₀ n).1)
          atTop (𝓝 xStar) ∧
        Tendsto (fun n : ℕ ↦ (w4svIter bealeF bealeJ svd Δτ z₀ n).2)
          atTop (𝓝 0) := by
  intro xStar
  have hJ_cont : ContinuousAt bealeJ xStar := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [bealeJ_apply]
    · exact (continuousAt_euclid_coord xStar 1).sub continuousAt_const
    · exact continuousAt_euclid_coord xStar 0
    · exact ((continuousAt_euclid_coord xStar 1).pow 2).sub continuousAt_const
    · exact (continuousAt_const.mul (continuousAt_euclid_coord xStar 0)).mul
        (continuousAt_euclid_coord xStar 1)
  have hdet : (bealeJ xStar).det ≠ 0 := by rw [det_bealeJ_root]; norm_num
  have hns : 0 < sigmaMinus (bealeJ xStar) :=
    lt_of_le_of_ne (sigmaMinus_nonneg _) (Ne.symm
      ((sigmaMinus_eq_zero_iff_det_eq_zero _).not.mpr hdet))
  have hgap : sigmaMinus (bealeJ xStar) < sigmaPlus (bealeJ xStar) := by
    refine sigmaMinus_lt_sigmaPlus_of_gram_ne (bealeJ xStar) (Or.inl ?_)
    simp [bealeJ_apply, xStar, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num
  exact exists_svd_tendsto_w4svIter_of_nonsingular bealeF bealeJ xStar
    bealeF_root (hasFDerivAt_bealeF xStar) hJ_cont hgap hns hΔτ0 hΔτ1

/-- **Fujisawa local convergence**: for any `0 < Δτ < 1`, at the symmetric nonsingular root
`x* = (r, r^{-2})^T` (`r ∈ (1/2, 1)`) of Fujisawa's problem, there exists a full SVD selector
`svd` such that the W4SV iterates on `fujisawaF` converge to `x*` from all initial states
sufficiently close to `(x*, (0, 0)^T)`. -/
theorem fujisawa_w4sv_local_convergence {Δτ : ℝ} (hΔτ0 : 0 < Δτ) (hΔτ1 : Δτ < 1) :
    ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, r ^ (-2 : ℤ)]
      fujisawaF xStar = 0 ∧
      ∃ svd : Matrix (Fin 2) (Fin 2) ℝ → Matrix.FullSVD 2 2,
        (∀ A, (svd A).IsFullSVD A) ∧
        ∃ δ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖z₀.1 - xStar‖ < δ → ‖z₀.2‖ < δ →
          Tendsto (fun n : ℕ ↦ (w4svIter fujisawaF fujisawaJ svd Δτ z₀ n).1)
            atTop (𝓝 xStar) ∧
          Tendsto (fun n : ℕ ↦ (w4svIter fujisawaF fujisawaJ svd Δτ z₀ n).2)
            atTop (𝓝 0) := by
  obtain ⟨r, hr, hroot, _, hdet⟩ := exists_fujisawaF_root_symm
  refine ⟨r, hr, hroot, ?_⟩
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, r ^ (-2 : ℤ)]
  have hJ_cont : ContinuousAt fujisawaJ xStar := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [fujisawaJ_apply]
    · exact continuousAt_const.mul (continuousAt_euclid_coord xStar 0)
    · exact continuousAt_const.mul (continuousAt_euclid_coord xStar 1)
    · exact (continuousAt_const.mul (continuousAt_euclid_coord xStar 0)).mul
        (continuousAt_euclid_coord xStar 1)
    · exact ((continuousAt_euclid_coord xStar 0).pow 2)
  have hns : 0 < sigmaMinus (fujisawaJ xStar) :=
    lt_of_le_of_ne (sigmaMinus_nonneg _) (Ne.symm
      ((sigmaMinus_eq_zero_iff_det_eq_zero _).not.mpr hdet))
  have hgap : sigmaMinus (fujisawaJ xStar) < sigmaPlus (fujisawaJ xStar) := by
    refine sigmaMinus_lt_sigmaPlus_of_gram_ne (fujisawaJ xStar) (Or.inr ?_)
    have hr_pos : 0 < r := by linarith [hr.1]
    have hval : ((fujisawaJ xStar)ᵀ * fujisawaJ xStar) 0 1 =
        2 * xStar 0 * (2 * xStar 1) + 2 * xStar 0 * xStar 1 * (xStar 0 ^ 2) := by
      simp [fujisawaJ_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hval]
    have hx0 : xStar 0 = r := rfl
    have hx1 : xStar 1 = r ^ (-2 : ℤ) := rfl
    rw [hx0, hx1]
    have hpos1 : 0 < 2 * r * (2 * r ^ (-2 : ℤ)) := by positivity
    have hpos2 : 0 < 2 * r * r ^ (-2 : ℤ) * r ^ 2 := by positivity
    linarith
  exact exists_svd_tendsto_w4svIter_of_nonsingular fujisawaF fujisawaJ xStar
    hroot (hasFDerivAt_fujisawaF xStar) hJ_cont hgap hns hΔτ0 hΔτ1

/-- **Beale singular-start escape**: at the singular benchmark initial guess `bealeInit1 = (1, 1)^T`
with zero initial momentum, `(bealeJ bealeInit1).det = 0`, `0 < sigmaPlus (bealeJ bealeInit1)`,
and `thm1_w4sv_singular_escape_o2` applies directly with `Matrix.canonicalFullSVD` to guarantee
that the two-step W4SV iterate escapes along the null singular direction (`zn2.1 ≠ zn1.1`). -/
theorem beale_init1_w4sv_singular_escape :
    let svd := Matrix.canonicalFullSVD (m := 2) (n := 2)
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (bealeInit1, 0)
    (bealeJ bealeInit1).det = 0 ∧
    0 < sigmaPlus (bealeJ bealeInit1) ∧
    inner ℝ (WithLp.toLp 2 ((svd (bealeJ bealeInit1)).V.col 1))
      ((w4svIter bealeF bealeJ svd (1 / 2) z₀ 2).1 -
        (w4svIter bealeF bealeJ svd (1 / 2) z₀ 1).1) ≠ 0 ∧
    (w4svIter bealeF bealeJ svd (1 / 2) z₀ 2).1 ≠
      (w4svIter bealeF bealeJ svd (1 / 2) z₀ 1).1 := by
  intro svd z₀
  have hdet : (bealeJ bealeInit1).det = 0 := det_bealeJ_init1
  have hD0 : (svd (bealeJ bealeInit1)).IsFullSVD (bealeJ bealeInit1) :=
    Matrix.isFullSVD_canonicalFullSVD _
  have hs0 : 0 < sigmaPlus (bealeJ bealeInit1) := by
    have hsp_sq : sigmaPlus (bealeJ bealeInit1) ^ 2 = 5 := by
      have htr : ((bealeJ bealeInit1)ᵀ * bealeJ bealeInit1).trace = 5 := by
        have hi0 : bealeInit1 0 = 1 := rfl
        have hi1 : bealeInit1 1 = 1 := rfl
        simp only [bealeJ_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, hi0, hi1]
        norm_num
      have hdet_g : ((bealeJ bealeInit1)ᵀ * bealeJ bealeInit1).det = 0 := by
        rw [Matrix.det_mul, Matrix.det_transpose, hdet, mul_zero]
      rw [sigmaPlus_sq_eq, htr, hdet_g]
      have h25 : (5 : ℝ) ^ 2 - 4 * 0 = 5 ^ 2 := by norm_num
      rw [h25, Real.sqrt_sq (by norm_num)]
      norm_num
    nlinarith [sigmaPlus_nonneg (bealeJ bealeInit1)]
  have hz1_fst : (w4svIter bealeF bealeJ svd (1 / 2) z₀ 1).1 = bealeInit1 := by
    rw [w4svIter_succ, w4svIter_zero, w4svStep_fst]
    simp [z₀]
  have hD1_eq : svd (bealeJ (w4svIter bealeF bealeJ svd (1 / 2) z₀ 1).1) =
      svd (bealeJ bealeInit1) := by rw [hz1_fst]
  have hu_orth : (svd (bealeJ bealeInit1)).Uᵀ * (svd (bealeJ bealeInit1)).U = 1 :=
    fullSVD_U_transpose_mul_self hD0
  have hu_col1_norm :
      (svd (bealeJ bealeInit1)).U 0 1 ^ 2 + (svd (bealeJ bealeInit1)).U 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hu_orth 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    nlinarith
  have hJT_u1 : (bealeJ bealeInit1)ᵀ *ᵥ (svd (bealeJ bealeInit1)).U.col 1 = 0 := by
    rw [fullSVD_transpose_mulVec_col_U hD0 1, fullSVD_s_one_eq hD0,
      sigmaMinus_eq_zero_of_det_eq_zero hdet, zero_smul]
  have hu_rel : (svd (bealeJ bealeInit1)).U 0 1 + 2 * (svd (bealeJ bealeInit1)).U 1 1 = 0 := by
    have h := congrFun hJT_u1 1
    simp only [bealeJ_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply,
      Fin.sum_univ_two, Pi.zero_apply] at h
    have hi0 : bealeInit1 0 = 1 := rfl
    have hi1 : bealeInit1 1 = 1 := rfl
    rw [hi0, hi1] at h
    linarith
  have hu11_ne : (svd (bealeJ bealeInit1)).U 1 1 ≠ 0 := by
    intro h0
    have h01 : (svd (bealeJ bealeInit1)).U 0 1 = 0 := by linarith
    rw [h01, h0] at hu_col1_norm
    norm_num at hu_col1_norm
  have hV_orth : (svd (bealeJ bealeInit1)).Vᵀ * (svd (bealeJ bealeInit1)).V = 1 :=
    fullSVD_V_transpose_mul_self hD0
  have hna :
      let zn := w4svIter bealeF bealeJ svd (1 / 2) z₀ 0
      let zn1 := w4svIter bealeF bealeJ svd (1 / 2) z₀ 1
      let Dn := svd (bealeJ zn.1)
      let Dn1 := svd (bealeJ zn1.1)
      inner ℝ (WithLp.toLp 2 (Dn.U.col 0)) (bealeF zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 0)) +
        sigmaPlus (bealeJ zn.1) * inner ℝ (WithLp.toLp 2 (Dn.U.col 1)) (bealeF zn.1) *
          inner ℝ (WithLp.toLp 2 (Dn.V.col 1)) (WithLp.toLp 2 (Dn1.V.col 1)) ≠ 0 := by
    dsimp only
    rw [w4svIter_zero, hD1_eq]
    have hv_orth : inner ℝ (WithLp.toLp 2 ((svd (bealeJ bealeInit1)).V.col 1))
        (WithLp.toLp 2 ((svd (bealeJ bealeInit1)).V.col 0)) = 0 := by
      have h := congrFun (congrFun hV_orth 1) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
        one_ne_zero, ↓reduceIte] at h
      simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial]
      linarith
    have hv_self : inner ℝ (WithLp.toLp 2 ((svd (bealeJ bealeInit1)).V.col 1))
        (WithLp.toLp 2 ((svd (bealeJ bealeInit1)).V.col 1)) = 1 := by
      have h := congrFun (congrFun hV_orth 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
        ↓reduceIte] at h
      simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial]
      linarith
    rw [hv_orth, hv_self, mul_zero, zero_add, mul_one]
    refine mul_ne_zero hs0.ne' ?_
    have hF0 : bealeF bealeInit1 0 = 3 / 2 := by
      rw [bealeF_apply_zero]
      change (1.5 : ℝ) - 1 * (1 - 1) = 3 / 2
      norm_num
    have hF1 : bealeF bealeInit1 1 = 9 / 4 := by
      rw [bealeF_apply_one]
      change (2.25 : ℝ) - 1 * (1 - 1 ^ 2) = 9 / 4
      norm_num
    have hinner_val : inner ℝ (WithLp.toLp 2 ((svd (bealeJ bealeInit1)).U.col 1))
        (bealeF bealeInit1) = -(3 / 4 : ℝ) * (svd (bealeJ bealeInit1)).U 1 1 := by
      simp only [PiLp.inner_apply, Matrix.col_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial]
      change bealeF bealeInit1 0 * (svd (bealeJ bealeInit1)).U 0 1 +
        bealeF bealeInit1 1 * (svd (bealeJ bealeInit1)).U 1 1 =
        -(3 / 4 : ℝ) * (svd (bealeJ bealeInit1)).U 1 1
      rw [hF0, hF1]
      linarith
    rw [hinner_val]
    exact mul_ne_zero (by norm_num) hu11_ne
  obtain ⟨h1, h2⟩ := thm1_w4sv_singular_escape_o2 bealeF bealeJ svd z₀ 0
    (by simpa [z₀] using hD0) (by simpa [z₀] using hdet) (by simpa [z₀] using hs0) hna
  exact ⟨hdet, hs0, by simpa [z₀] using h1, by simpa [z₀] using h2⟩

end BenchmarkConvergence

end Papers.arxiv_2204_09941
