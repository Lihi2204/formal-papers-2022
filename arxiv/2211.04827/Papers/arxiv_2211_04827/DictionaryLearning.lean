module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2211_04827.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spectral Stepsize and Dictionary Learning Application

Formalizes Section 5 of Alberto De Marchi, *"Proximal gradient methods beyond monotony"*
(`arXiv:2211.04827`), together with non-degenerate nonmonotone `NMPGTrace` inhabitation witnesses:

1. **Spectral Barzilai–Borwein stepsize**: `spectralStepsize`, safeguarded projection
   `projectedSpectralStepsize` onto `[params.γMin, params.γMax]`, and exact curvature recovery
   `1 / μ` on isotropic quadratics `(μ / 2) ‖x‖²`.
2. **Dictionary learning composite model**: genuine Hilbert product carrier
   `DictionaryLearningSpace n l m`, Frobenius residual `dlResidual`, smooth loss `dlSmoothObj`,
   unit-norm atom constraint `dlAtomConstraint`, `ℓ₀` cardinality count `dlCardCount`, composite
   nonsmooth regularizer `dlNonsmoothReg`, and complete verification of all regularity hypotheses
   (continuous differentiability and locally Lipschitz gradient of `dlSmoothObj`, properness, lower
   semicontinuity, infinite prox-boundedness threshold `⊤`, and finite infimum of the composite
   objective).
3. **Non-degenerate `NMPGTrace` inhabitation**: an explicit nonconvex, nonsmooth, nonmonotone
   real trace exhibiting strict backtracking and `p_k = 1 / 2 < 1`, plus non-degenerate spectral
   nonmonotone traces for the dictionary learning problem.

Note: Section 5's empirical performance profiles comparing solver runs on randomly generated normal
matrices (`fig:dictionarylearning`) are numerical benchmarks rather than theorem statements and are
not simulated in Lean.

## Main declarations

* `Papers.arxiv_2211_04827.spectralStepsize`,
  `Papers.arxiv_2211_04827.projectedSpectralStepsize`,
  `Papers.arxiv_2211_04827.projectedSpectralStepsize_mem_Icc`,
  `Papers.arxiv_2211_04827.spectralStepsize_quadratic`:
  Barzilai–Borwein stepsize rule, safeguarded projection, and quadratic curvature recovery.
* `Papers.arxiv_2211_04827.DictionaryLearningSpace`,
  `Papers.arxiv_2211_04827.dlResidual`,
  `Papers.arxiv_2211_04827.dlSmoothObj`,
  `Papers.arxiv_2211_04827.dlAtomConstraint`,
  `Papers.arxiv_2211_04827.dlCardCount`,
  `Papers.arxiv_2211_04827.dlNonsmoothReg`,
  `Papers.arxiv_2211_04827.dlInitPoint`:
  dictionary learning composite optimization model and feasible witness.
* `Papers.arxiv_2211_04827.isClosed_dlAtomConstraint`,
  `Papers.arxiv_2211_04827.nonempty_dlAtomConstraint`,
  `Papers.arxiv_2211_04827.dl_isProperPotential`,
  `Papers.arxiv_2211_04827.dl_lowerSemicontinuous`,
  `Papers.arxiv_2211_04827.dl_highOrderProxThreshold_eq_top`,
  `Papers.arxiv_2211_04827.dl_smoothObj_contDiff`,
  `Papers.arxiv_2211_04827.dl_gradient_locallyLipschitz`,
  `Papers.arxiv_2211_04827.dl_iInf_erealCompositeObj_gt_bot`,
  `Papers.arxiv_2211_04827.dl_compositeObj_nonneg`:
  verification of all standing assumptions and local Lipschitz gradient regularity.
* `Papers.arxiv_2211_04827.nondegenerate_nonmonotone_nmpgTrace_real`,
  `Papers.arxiv_2211_04827.dictionaryLearning_exists_spectral_nmpgTrace`,
  `Papers.arxiv_2211_04827.dictionaryLearning_nonempty_nmpgTrace`:
  non-degenerate nonmonotone `NMPGTrace` inhabitation witnesses.

## Source correspondence

Read against `TeX/Text/NumericalTests.tex`:

* Equation `eq:spectral_stepsize` and projected initialization (`state:NMPG:init`):
  `spectralStepsize`, `spectralStepsize_eq_of_pos`, `projectedSpectralStepsize`,
  `projectedSpectralStepsize_mem_Icc`, `projectedSpectralStepsize_eq_spectralStepsize`,
  `spectralStepsize_quadratic`.
* Dictionary learning problem (`eq:dictionarylearning`):
  `DictionaryLearningSpace`, `dlResidual`, `dlSmoothObj`, `dlAtomConstraint`, `dlCardCount`,
  `dlNonsmoothReg`, `dlInitPoint`, `isClosed_dlAtomConstraint`, `nonempty_dlAtomConstraint`,
  `dl_isProperPotential`, `dl_lowerSemicontinuous`, `dl_highOrderProxThreshold_eq_top`,
  `dl_smoothObj_contDiff`, `dl_gradient_locallyLipschitz`, `dl_iInf_erealCompositeObj_gt_bot`,
  `dl_compositeObj_nonneg`, `dictionaryLearning_nonempty_nmpgTrace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_04827

/-! ### Spectral Barzilai–Borwein Stepsize -/

section SpectralStepsize

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Barzilai–Borwein spectral stepsize `‖Δx‖² / ⟪Δx, Δg⟫` for `Δx = xCurr - xPrev` and
`Δg = ∇f(xCurr) - ∇f(xPrev)`, returning `0` when the denominator inner product vanishes. -/
def spectralStepsize (f : X → ℝ) (xPrev xCurr : X) : ℝ :=
  if ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ = 0 then 0
  else ‖xCurr - xPrev‖ ^ 2 / ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫

/-- Definitional unfolding of `spectralStepsize`. -/
theorem spectralStepsize_def (f : X → ℝ) (xPrev xCurr : X) :
    spectralStepsize f xPrev xCurr =
      if ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ = 0 then 0
      else ‖xCurr - xPrev‖ ^ 2 / ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ := rfl

/-- Raw quotient representation of `spectralStepsize` matching totalized real division. -/
theorem spectralStepsize_eq_div (f : X → ℝ) (xPrev xCurr : X) :
    spectralStepsize f xPrev xCurr =
      ‖xCurr - xPrev‖ ^ 2 / ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ := by
  rw [spectralStepsize_def]
  split_ifs with h
  · rw [h, div_zero]
  · rfl

/-- Equivalent inner-product ratio `⟪Δx, Δx⟫ / ⟪Δx, Δg⟫` for `spectralStepsize`. -/
theorem spectralStepsize_eq_inner_div (f : X → ℝ) (xPrev xCurr : X) :
    spectralStepsize f xPrev xCurr =
      ⟪xCurr - xPrev, xCurr - xPrev⟫ /
        ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ := by
  rw [spectralStepsize_eq_div, real_inner_self_eq_norm_sq]

/-- Explicit evaluation of `spectralStepsize` when `0 < ⟪xCurr - xPrev, ∇f(xCurr) - ∇f(xPrev)⟫`. -/
theorem spectralStepsize_eq_of_pos {f : X → ℝ} {xPrev xCurr : X}
    (hpos : 0 < ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫) :
    spectralStepsize f xPrev xCurr =
      ‖xCurr - xPrev‖ ^ 2 / ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ := by
  rw [spectralStepsize_def, ite_eq_right hpos.ne']

/-- When `⟪xCurr - xPrev, ∇f(xCurr) - ∇f(xPrev)⟫ = 0`, `spectralStepsize` vanishes. -/
theorem spectralStepsize_eq_zero_of_inner_eq_zero {f : X → ℝ} {xPrev xCurr : X}
    (hzero : ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ = 0) :
    spectralStepsize f xPrev xCurr = 0 := by
  rw [spectralStepsize_def, ite_eq_left hzero]

/-- Multiplicative cancellation `spectralStepsize * ⟪Δx, Δg⟫ = ‖Δx‖²` when `⟪Δx, Δg⟫ ≠ 0`. -/
theorem spectralStepsize_mul_inner_eq {f : X → ℝ} {xPrev xCurr : X}
    (hne : ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ ≠ 0) :
    spectralStepsize f xPrev xCurr * ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ =
      ‖xCurr - xPrev‖ ^ 2 := by
  rw [spectralStepsize_def, ite_eq_right hne, div_mul_cancel₀ _ hne]

/-- Strict positivity of `spectralStepsize` when `xCurr ≠ xPrev` and `0 < ⟪Δx, Δg⟫`. -/
theorem spectralStepsize_pos {f : X → ℝ} {xPrev xCurr : X} (hne : xCurr ≠ xPrev)
    (hpos : 0 < ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫) :
    0 < spectralStepsize f xPrev xCurr := by
  rw [spectralStepsize_eq_of_pos hpos]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))) hpos

/-- Nonnegativity of `spectralStepsize` whenever `0 ≤ ⟪Δx, Δg⟫`. -/
theorem spectralStepsize_nonneg {f : X → ℝ} {xPrev xCurr : X}
    (hnonneg : 0 ≤ ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫) :
    0 ≤ spectralStepsize f xPrev xCurr := by
  rw [spectralStepsize_eq_div]
  exact div_nonneg (sq_nonneg _) hnonneg

/-- Safeguarded spectral stepsize: when `0 < ⟪Δx, Δg⟫`, clamps `spectralStepsize f xPrev xCurr`
onto `[params.γMin, params.γMax]`; otherwise falls back to `1` clamped onto
`[params.γMin, params.γMax]`. -/
def projectedSpectralStepsize (params : NMPGParams) (f : X → ℝ) (xPrev xCurr : X) : ℝ :=
  if 0 < ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ then
    max params.γMin (min params.γMax (spectralStepsize f xPrev xCurr))
  else
    max params.γMin (min params.γMax 1)

/-- Definitional unfolding of `projectedSpectralStepsize`. -/
theorem projectedSpectralStepsize_def (params : NMPGParams) (f : X → ℝ) (xPrev xCurr : X) :
    projectedSpectralStepsize params f xPrev xCurr =
      if 0 < ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫ then
        max params.γMin (min params.γMax (spectralStepsize f xPrev xCurr))
      else
        max params.γMin (min params.γMax 1) := rfl

/-- The safeguarded spectral stepsize always lies in `[params.γMin, params.γMax]`. -/
theorem projectedSpectralStepsize_mem_Icc (params : NMPGParams) (f : X → ℝ) (xPrev xCurr : X) :
    params.γMin ≤ projectedSpectralStepsize params f xPrev xCurr ∧
      projectedSpectralStepsize params f xPrev xCurr ≤ params.γMax := by
  rw [projectedSpectralStepsize_def]
  split_ifs
  · exact ⟨le_max_left _ _, max_le params.γMin_le_γMax (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le params.γMin_le_γMax (min_le_left _ _)⟩

/-- Inside `[params.γMin, params.γMax]` with `0 < ⟪Δx, Δg⟫`, `projectedSpectralStepsize` recovers
`spectralStepsize` exactly. -/
theorem projectedSpectralStepsize_eq_spectralStepsize (params : NMPGParams) (f : X → ℝ)
    {xPrev xCurr : X} (hpos : 0 < ⟪xCurr - xPrev, gradient f xCurr - gradient f xPrev⟫)
    (hmin : params.γMin ≤ spectralStepsize f xPrev xCurr)
    (hmax : spectralStepsize f xPrev xCurr ≤ params.γMax) :
    projectedSpectralStepsize params f xPrev xCurr = spectralStepsize f xPrev xCurr := by
  rw [projectedSpectralStepsize_def, ite_eq_left hpos, min_eq_right hmax, max_eq_right hmin]

/-- At identical points `xPrev = xCurr`, `projectedSpectralStepsize` evaluates to the clamped
initial stepsize `max params.γMin (min params.γMax 1)`. -/
theorem projectedSpectralStepsize_self (params : NMPGParams) (f : X → ℝ) (x : X) :
    projectedSpectralStepsize params f x x = max params.γMin (min params.γMax 1) := by
  rw [projectedSpectralStepsize_def, sub_self, inner_zero_left, ite_eq_right (lt_irrefl 0)]

/-- Exact curvature recovery: on an isotropic quadratic `x ↦ (μ / 2) * ‖x‖ ^ 2` with `μ > 0`,
`spectralStepsize` between distinct points equals `1 / μ`. -/
theorem spectralStepsize_quadratic {μ : ℝ} (hμ : 0 < μ) {xPrev xCurr : X} (hne : xPrev ≠ xCurr) :
    spectralStepsize (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev xCurr = 1 / μ := by
  have hgradPrev : gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev = μ • xPrev := by
    simpa only [add_zero] using TauCeti.gradient_mul_norm_sq_add μ 0 xPrev
  have hgradCurr : gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xCurr = μ • xCurr := by
    simpa only [add_zero] using TauCeti.gradient_mul_norm_sq_add μ 0 xCurr
  have hdx : ‖xCurr - xPrev‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.symm)
  have hnorm_pos : 0 < ‖xCurr - xPrev‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))
  have hinner : ⟪xCurr - xPrev, gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xCurr -
      gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev⟫ = μ * ‖xCurr - xPrev‖ ^ 2 := by
    rw [hgradCurr, hgradPrev, ← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hinner_pos : 0 < ⟪xCurr - xPrev, gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xCurr -
      gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev⟫ := by
    rw [hinner]
    exact mul_pos hμ hnorm_pos
  rw [spectralStepsize_eq_of_pos hinner_pos, hinner]
  field_simp [hμ.ne', hdx]

/-- When `1 / μ ∈ [params.γMin, params.γMax]` (`0 < μ`), `projectedSpectralStepsize` recovers
`1 / μ` on `x ↦ (μ / 2) * ‖x‖ ^ 2` between distinct points. -/
theorem projectedSpectralStepsize_quadratic (params : NMPGParams) {μ : ℝ} (hμ : 0 < μ)
    {xPrev xCurr : X} (hne : xPrev ≠ xCurr) (hmin : params.γMin ≤ 1 / μ)
    (hmax : 1 / μ ≤ params.γMax) :
    projectedSpectralStepsize params (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev xCurr = 1 / μ := by
  have hgradPrev : gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev = μ • xPrev := by
    simpa only [add_zero] using TauCeti.gradient_mul_norm_sq_add μ 0 xPrev
  have hgradCurr : gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xCurr = μ • xCurr := by
    simpa only [add_zero] using TauCeti.gradient_mul_norm_sq_add μ 0 xCurr
  have hnorm_pos : 0 < ‖xCurr - xPrev‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))
  have hinner_pos : 0 < ⟪xCurr - xPrev, gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xCurr -
      gradient (fun x : X ↦ (μ / 2) * ‖x‖ ^ 2) xPrev⟫ := by
    rw [hgradCurr, hgradPrev, ← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos hμ hnorm_pos
  have hbb := spectralStepsize_quadratic hμ hne
  rw [projectedSpectralStepsize_eq_spectralStepsize params _ hinner_pos
    (hbb ▸ hmin) (hbb ▸ hmax), hbb]

end SpectralStepsize

/-! ### Dictionary Learning Model and Regularity Verification -/

section DictionaryLearningModel

/-- Finite-dimensional `L²` Hilbert product space `ℝ^{n × l} × ℝ^{l × m}` representing dictionary
atom matrices `D = z.fst` and sparse coefficient matrices `C = z.snd`. -/
abbrev DictionaryLearningSpace (n l m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n × Fin l) × EuclideanSpace ℝ (Fin l × Fin m))

/-- Data-fitting matrix residual `Y - D * C` for dictionary learning. -/
def dlResidual {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) : EuclideanSpace ℝ (Fin n × Fin m) :=
  WithLp.toLp 2 fun p : Fin n × Fin m ↦ Y p - ∑ j : Fin l, z.fst (p.1, j) * z.snd (j, p.2)

/-- Definitional unfolding of `dlResidual`. -/
theorem dlResidual_def {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) :
    dlResidual Y z =
      WithLp.toLp 2 fun p : Fin n × Fin m ↦ Y p - ∑ j : Fin l, z.fst (p.1, j) * z.snd (j, p.2) :=
  rfl

/-- Entrywise evaluation of `dlResidual`. -/
@[simp, grind =]
theorem dlResidual_apply {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) (i : Fin n) (k : Fin m) :
    dlResidual Y z (i, k) = Y (i, k) - ∑ j : Fin l, z.fst (i, j) * z.snd (j, k) := rfl

/-- Smooth Frobenius objective `(1 / 2) * ‖Y - D * C‖_F²` for dictionary learning. -/
def dlSmoothObj {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) : ℝ :=
  (1 / 2) * ‖dlResidual Y z‖ ^ 2

/-- Definitional unfolding of `dlSmoothObj`. -/
theorem dlSmoothObj_def {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) :
    dlSmoothObj Y z = (1 / 2) * ‖dlResidual Y z‖ ^ 2 := rfl

/-- Nonnegativity of `dlSmoothObj`. -/
theorem dlSmoothObj_nonneg {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) : 0 ≤ dlSmoothObj Y z := by
  rw [dlSmoothObj_def]
  positivity

/-- Coordinate Frobenius sum formula for `dlSmoothObj`. -/
theorem dlSmoothObj_eq_sum_sq {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (z : DictionaryLearningSpace n l m) :
    dlSmoothObj Y z =
      (1 / 2) * ∑ p : Fin n × Fin m,
        (Y p - ∑ j : Fin l, z.fst (p.1, j) * z.snd (j, p.2)) ^ 2 := by
  rw [dlSmoothObj_def, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Unit-column constraint `{ (D, C) | ∀ j, ∑ i, D_{i,j}² = 1 }` normalizing every atom column
of `D` to unit Euclidean norm. -/
def dlAtomConstraint (n l m : ℕ) : Set (DictionaryLearningSpace n l m) :=
  {z | ∀ j : Fin l, ∑ i : Fin n, z.fst (i, j) ^ 2 = 1}

/-- Definitional unfolding of `dlAtomConstraint`. -/
theorem dlAtomConstraint_def (n l m : ℕ) :
    dlAtomConstraint n l m = {z | ∀ j : Fin l, ∑ i : Fin n, z.fst (i, j) ^ 2 = 1} := rfl

/-- Membership characterization for `dlAtomConstraint`. -/
@[simp, grind =]
theorem mem_dlAtomConstraint_iff {n l m : ℕ} {z : DictionaryLearningSpace n l m} :
    z ∈ dlAtomConstraint n l m ↔ ∀ j : Fin l, ∑ i : Fin n, z.fst (i, j) ^ 2 = 1 := Iff.rfl

/-- Column-norm characterization of `dlAtomConstraint`: every dictionary atom column `d_j` has
Euclidean norm `‖d_j‖₂ = 1`. -/
theorem mem_dlAtomConstraint_iff_norm_col_eq_one {n l m : ℕ}
    {z : DictionaryLearningSpace n l m} :
    z ∈ dlAtomConstraint n l m ↔
      ∀ j : Fin l,
        ‖(WithLp.toLp 2 fun i : Fin n ↦ z.fst (i, j) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  refine forall_congr' fun j ↦ ?_
  have hnonneg :
      0 ≤ ‖(WithLp.toLp 2 fun i : Fin n ↦ z.fst (i, j) : EuclideanSpace ℝ (Fin n))‖ :=
    norm_nonneg _
  rw [← sq_eq_sq₀ hnonneg zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]

/-- Exact `ℓ₀` cardinality count `‖C‖₀` of nonzero entries in
`C : EuclideanSpace ℝ (Fin l × Fin m)`. -/
def dlCardCount {l m : ℕ} (C : EuclideanSpace ℝ (Fin l × Fin m)) : ℕ := by
  classical exact (Finset.univ.filter fun p : Fin l × Fin m ↦ C p ≠ 0).card

/-- Definitional unfolding of `dlCardCount`. -/
theorem dlCardCount_def {l m : ℕ} (C : EuclideanSpace ℝ (Fin l × Fin m)) :
    dlCardCount C =
      (by classical exact (Finset.univ.filter fun p : Fin l × Fin m ↦ C p ≠ 0).card) :=
  rfl

/-- The `ℓ₀` cardinality count of the zero matrix vanishes. -/
@[simp, grind =]
theorem dlCardCount_zero (l m : ℕ) :
    dlCardCount (0 : EuclideanSpace ℝ (Fin l × Fin m)) = 0 := by
  classical
  simp [dlCardCount_def]

/-- Nonsmooth regularizer `δ_{dlAtomConstraint}(D) + λ ‖C‖₀` for dictionary learning. -/
def dlNonsmoothReg {n l m : ℕ} (lambda : ℝ) (z : DictionaryLearningSpace n l m) : EReal := by
  classical
  exact if z ∈ dlAtomConstraint n l m then ((lambda * (dlCardCount z.snd : ℝ) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `dlNonsmoothReg`. -/
theorem dlNonsmoothReg_def {n l m : ℕ} (lambda : ℝ) (z : DictionaryLearningSpace n l m) :
    dlNonsmoothReg lambda z =
      (by classical
        exact if z ∈ dlAtomConstraint n l m then ((lambda * (dlCardCount z.snd : ℝ) : ℝ) : EReal)
        else ⊤) := rfl

/-- Indicator-plus-cardinality decomposition of `dlNonsmoothReg`. -/
theorem dlNonsmoothReg_eq_charIndicator_add {n l m : ℕ} (lambda : ℝ)
    (z : DictionaryLearningSpace n l m) :
    dlNonsmoothReg lambda z =
      VariationalAnalysis.charIndicator (dlAtomConstraint n l m) z +
        ((lambda * (dlCardCount z.snd : ℝ) : ℝ) : EReal) := by
  classical
  rw [dlNonsmoothReg_def]
  by_cases hz : z ∈ dlAtomConstraint n l m
  · rw [ite_eq_left hz, VariationalAnalysis.charIndicator_of_mem hz, zero_add]
  · rw [ite_eq_right hz, VariationalAnalysis.charIndicator_of_notMem hz,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- The effective domain of `dlNonsmoothReg lambda` equals `dlAtomConstraint n l m`. -/
@[simp]
theorem effDom_dlNonsmoothReg {n l m : ℕ} (lambda : ℝ) :
    effDom (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) = dlAtomConstraint n l m := by
  classical
  ext z
  rw [mem_effDom_iff, dlNonsmoothReg_def]
  split_ifs with hz
  · exact iff_of_true (EReal.coe_ne_top _) hz
  · exact iff_of_false (not_not.2 rfl) hz

/-- `dlNonsmoothReg lambda` never takes the value `⊥`. -/
theorem dlNonsmoothReg_ne_bot {n l m : ℕ} (lambda : ℝ) (z : DictionaryLearningSpace n l m) :
    dlNonsmoothReg lambda z ≠ ⊥ := by
  classical
  rw [dlNonsmoothReg_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact bot_lt_top.ne'

/-- When `0 ≤ lambda`, `dlNonsmoothReg lambda` is everywhere nonnegative in `EReal`. -/
theorem dlNonsmoothReg_nonneg {n l m : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (z : DictionaryLearningSpace n l m) : (0 : EReal) ≤ dlNonsmoothReg lambda z := by
  classical
  rw [dlNonsmoothReg_def]
  split_ifs
  · exact EReal.coe_nonneg.2 (mul_nonneg hlambda (Nat.cast_nonneg _))
  · exact le_top

/-- Finite real evaluation of `dlNonsmoothReg lambda` on `dlAtomConstraint n l m`. -/
theorem dlNonsmoothReg_toReal_of_mem {n l m : ℕ} (lambda : ℝ)
    {z : DictionaryLearningSpace n l m} (hz : z ∈ dlAtomConstraint n l m) :
    (dlNonsmoothReg lambda z).toReal = lambda * (dlCardCount z.snd : ℝ) := by
  classical
  rw [dlNonsmoothReg_def, ite_eq_left hz, EReal.toReal_coe]

/-- Canonical feasible starting point `(D₀, 0)` where every column of `D₀` equals `e₀`. -/
def dlInitPoint (n l m : ℕ) : DictionaryLearningSpace n l m :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun p : Fin n × Fin l ↦ if p.1.val = 0 then (1 : ℝ) else 0,
     (0 : EuclideanSpace ℝ (Fin l × Fin m)))

/-- Definitional unfolding of `dlInitPoint`. -/
theorem dlInitPoint_def (n l m : ℕ) :
    dlInitPoint n l m =
      WithLp.toLp 2
        (WithLp.toLp 2 fun p : Fin n × Fin l ↦ if p.1.val = 0 then (1 : ℝ) else 0,
         (0 : EuclideanSpace ℝ (Fin l × Fin m))) := rfl

/-- Entrywise evaluation of the dictionary component of `dlInitPoint`. -/
theorem dlInitPoint_fst_apply (n l m : ℕ) (i : Fin n) (j : Fin l) :
    (dlInitPoint n l m).fst (i, j) = if i.val = 0 then (1 : ℝ) else 0 := rfl

/-- The coefficient matrix of `dlInitPoint` is zero. -/
@[simp]
theorem dlInitPoint_snd (n l m : ℕ) :
    (dlInitPoint n l m).snd = (0 : EuclideanSpace ℝ (Fin l × Fin m)) := rfl

/-- For `0 < n`, `dlInitPoint n l m` satisfies the unit-column constraint
`dlAtomConstraint n l m`. -/
theorem dlInitPoint_mem_dlAtomConstraint {n : ℕ} (hn : 0 < n) (l m : ℕ) :
    dlInitPoint n l m ∈ dlAtomConstraint n l m := by
  rw [mem_dlAtomConstraint_iff]
  intro j
  let i0 : Fin n := ⟨0, hn⟩
  have hsum : ∑ i : Fin n, (dlInitPoint n l m).fst (i, j) ^ 2 =
      ((dlInitPoint n l m).fst (i0, j)) ^ 2 := by
    refine Finset.sum_eq_single i0 ?_ (fun h ↦ False.elim (h (Finset.mem_univ i0)))
    intro i _ hi
    have hval : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
    simp [dlInitPoint_fst_apply, hval]
  rw [hsum, dlInitPoint_fst_apply]
  simp [i0]

/-- For `0 < n`, `dlAtomConstraint n l m` is nonempty. -/
theorem nonempty_dlAtomConstraint {n : ℕ} (hn : 0 < n) (l m : ℕ) :
    (dlAtomConstraint n l m).Nonempty :=
  ⟨dlInitPoint n l m, dlInitPoint_mem_dlAtomConstraint hn l m⟩

/-- For `0 < n`, `dlNonsmoothReg lambda` vanishes at `dlInitPoint n l m`. -/
theorem dlNonsmoothReg_dlInitPoint {n : ℕ} (hn : 0 < n) (l m : ℕ) (lambda : ℝ) :
    dlNonsmoothReg lambda (dlInitPoint n l m) = (0 : EReal) := by
  classical
  rw [dlNonsmoothReg_def, ite_eq_left (dlInitPoint_mem_dlAtomConstraint hn l m),
    dlInitPoint_snd, dlCardCount_zero, Nat.cast_zero, mul_zero, EReal.coe_zero]

/-- The unit-column constraint set `dlAtomConstraint n l m` is closed. -/
theorem isClosed_dlAtomConstraint (n l m : ℕ) : IsClosed (dlAtomConstraint n l m) := by
  have heq : dlAtomConstraint n l m =
      ⋂ j : Fin l, (fun z : DictionaryLearningSpace n l m ↦ ∑ i : Fin n, z.fst (i, j) ^ 2) ⁻¹'
        {1} := by
    ext z
    simp [mem_dlAtomConstraint_iff]
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_singleton.preimage ?_
  let L : Fin n → DictionaryLearningSpace n l m →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj (i, j)).comp (WithLp.fstL 2 ℝ _ _)
  have hcd : ContDiff ℝ 0
      (fun z : DictionaryLearningSpace n l m ↦ ∑ i : Fin n, L i z ^ 2) :=
    ContDiff.sum fun i _ ↦ (L i).contDiff.pow 2
  simpa only [L, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    WithLp.fstL_apply] using hcd.continuous

/-- For `0 < n`, `dlNonsmoothReg lambda` is a proper potential. -/
theorem dl_isProperPotential {n : ℕ} (hn : 0 < n) (l m : ℕ) (lambda : ℝ) :
    VariationalAnalysis.IsProperPotential (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) :=
  ⟨dlNonsmoothReg_ne_bot lambda, dlInitPoint n l m,
    by rw [dlNonsmoothReg_dlInitPoint hn l m lambda]; exact EReal.coe_ne_top 0⟩

private lemma eventually_le_dlCardCount {l m : ℕ} (C₀ : EuclideanSpace ℝ (Fin l × Fin m)) :
    ∀ᶠ C in 𝓝 C₀, dlCardCount C₀ ≤ dlCardCount C := by
  classical
  let S₀ : Finset (Fin l × Fin m) := Finset.univ.filter fun p ↦ C₀ p ≠ 0
  have hmem : ∀ p ∈ S₀, ∀ᶠ C in 𝓝 C₀, C p ≠ 0 := fun p hp ↦ by
    have hp0 : C₀ p ≠ 0 := (Finset.mem_filter.1 hp).2
    exact (isOpen_ne.preimage (PiLp.continuous_apply 2 _ p)).mem_nhds hp0
  have hall : ∀ᶠ C in 𝓝 C₀, ∀ p ∈ S₀, C p ≠ 0 :=
    (Filter.eventually_all_finset S₀).2 hmem
  filter_upwards [hall] with C hC
  exact Finset.card_le_card fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_univ p, hC p hp⟩

/-- For `0 ≤ lambda`, `dlNonsmoothReg lambda` is lower semicontinuous. -/
theorem dl_lowerSemicontinuous {n l m : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    LowerSemicontinuous (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) := by
  classical
  intro z₀ c hc
  by_cases hz₀ : z₀ ∈ dlAtomConstraint n l m
  · have hz₀_eq :
        dlNonsmoothReg lambda z₀ = ((lambda * (dlCardCount z₀.snd : ℝ) : ℝ) : EReal) := by
      rw [dlNonsmoothReg_def, ite_eq_left hz₀]
    have hnear : ∀ᶠ z in 𝓝 z₀, dlCardCount z₀.snd ≤ dlCardCount z.snd :=
      (WithLp.sndL 2 ℝ _ _).continuous.continuousAt.tendsto.eventually
        (eventually_le_dlCardCount z₀.snd)
    filter_upwards [hnear] with z hz
    by_cases hz_in : z ∈ dlAtomConstraint n l m
    · have hle : dlNonsmoothReg lambda z₀ ≤ dlNonsmoothReg lambda z := by
        rw [hz₀_eq, dlNonsmoothReg_def, ite_eq_left hz_in, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hz) hlambda
      exact hc.trans_le hle
    · have hc_top : c < ⊤ := hc.trans_le le_top
      rw [dlNonsmoothReg_def, ite_eq_right hz_in]
      exact hc_top
  · have hc_top : c < ⊤ := by
      rwa [dlNonsmoothReg_def, ite_eq_right hz₀] at hc
    have hopen : IsOpen (dlAtomConstraint n l m)ᶜ := (isClosed_dlAtomConstraint n l m).isOpen_compl
    filter_upwards [hopen.mem_nhds hz₀] with z hz
    rw [dlNonsmoothReg_def, ite_eq_right hz]
    exact hc_top

/-- For `0 ≤ lambda`, the quadratic prox-boundedness threshold of `dlNonsmoothReg lambda` is `⊤`. -/
theorem dl_highOrderProxThreshold_eq_top {n l m : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    VariationalAnalysis.highOrderProxThreshold
      (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) 2 = ⊤ :=
  VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow two_pos
    (dlNonsmoothReg_nonneg hlambda)

/-- For `0 < n` and `0 ≤ lambda`, `dlNonsmoothReg lambda` is quadratically prox-bounded. -/
theorem dl_isHighOrderProxBounded {n l m : ℕ} {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    VariationalAnalysis.IsHighOrderProxBounded
      (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) 2 :=
  VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold.2
    ((dl_highOrderProxThreshold_eq_top hlambda) ▸ ENNReal.zero_lt_top)

/-- The residual map `dlResidual Y` is `C^k` for every smoothness order `k`. -/
theorem dl_residual_contDiff {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (k : WithTop ℕ∞) : ContDiff ℝ k (dlResidual (l := l) Y) := by
  let Lfst : ∀ p : Fin n × Fin l, DictionaryLearningSpace n l m →L[ℝ] ℝ := fun p ↦
    (EuclideanSpace.proj p).comp (WithLp.fstL 2 ℝ _ _)
  let Lsnd : ∀ q : Fin l × Fin m, DictionaryLearningSpace n l m →L[ℝ] ℝ := fun q ↦
    (EuclideanSpace.proj q).comp (WithLp.sndL 2 ℝ _ _)
  have hpi : ContDiff ℝ k (fun z : DictionaryLearningSpace n l m ↦ fun p : Fin n × Fin m ↦
      Y p - ∑ j : Fin l, Lfst (p.1, j) z * Lsnd (j, p.2) z) := by
    refine contDiff_pi' fun p ↦ contDiff_const.sub ?_
    refine ContDiff.sum fun j _ ↦ ?_
    exact (Lfst (p.1, j)).contDiff.mul (Lsnd (j, p.2)).contDiff
  exact (EuclideanSpace.equiv (Fin n × Fin m) ℝ).symm.contDiff.comp hpi

/-- The smooth dictionary learning objective `dlSmoothObj Y` is `C^k` for every smoothness
order `k`. -/
theorem dl_smoothObj_contDiff {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (k : WithTop ℕ∞) : ContDiff ℝ k (dlSmoothObj (l := l) Y) := by
  have hsq : ContDiff ℝ k (fun z : DictionaryLearningSpace n l m ↦ ‖dlResidual Y z‖ ^ 2) :=
    (dl_residual_contDiff Y k).norm_sq ℝ
  exact contDiff_const.mul hsq

/-- `dlSmoothObj Y` is `C^2`. -/
theorem dl_smoothObj_contDiff_two {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m)) :
    ContDiff ℝ 2 (dlSmoothObj (l := l) Y) :=
  dl_smoothObj_contDiff Y 2

/-- `dlSmoothObj Y` is `C^1` (Assumption (A1)). -/
theorem dl_smoothObj_contDiff_one {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m)) :
    ContDiff ℝ 1 (dlSmoothObj (l := l) Y) :=
  dl_smoothObj_contDiff Y 1

/-- The gradient `gradient (dlSmoothObj Y)` is `C^1`. -/
theorem dl_gradient_contDiff {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m)) :
    ContDiff ℝ 1 (gradient (dlSmoothObj (l := l) Y)) :=
  (dl_smoothObj_contDiff_two Y).gradient_right (by norm_num)

/-- The gradient `gradient (dlSmoothObj Y)` is continuous. -/
theorem dl_gradient_continuous {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m)) :
    Continuous (gradient (dlSmoothObj (l := l) Y)) :=
  (dl_smoothObj_contDiff_one Y).continuous_gradient one_ne_zero

/-- The gradient `gradient (dlSmoothObj Y)` is locally Lipschitz continuous on
`DictionaryLearningSpace n l m`. -/
theorem dl_gradient_locallyLipschitz {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m)) :
    LocallyLipschitz (gradient (dlSmoothObj (l := l) Y)) :=
  (dl_gradient_contDiff Y).locallyLipschitz

/-- For `0 ≤ lambda`, the composite objective `dlSmoothObj Y + dlNonsmoothReg lambda` is
bounded below by `0` and hence satisfies `⊥ < ⨅ z, φ z`. -/
theorem dl_iInf_erealCompositeObj_gt_bot {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    (⊥ : EReal) <
      ⨅ z : DictionaryLearningSpace n l m,
        TauCeti.erealCompositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z := by
  have hnonneg : ∀ z : DictionaryLearningSpace n l m,
      (0 : EReal) ≤ TauCeti.erealCompositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z :=
    fun z ↦ by
      rw [TauCeti.erealCompositeObj_def]
      exact add_nonneg (EReal.coe_nonneg.2 (dlSmoothObj_nonneg Y z))
        (dlNonsmoothReg_nonneg hlambda z)
  exact (EReal.bot_lt_coe 0).trans_le (le_iInf hnonneg)

/-- For `0 < n`, the global infimum of `dlSmoothObj Y + dlNonsmoothReg lambda` is not `⊤`. -/
theorem dl_iInf_erealCompositeObj_ne_top {n l m : ℕ} (hn : 0 < n)
    (Y : EuclideanSpace ℝ (Fin n × Fin m)) (lambda : ℝ) :
    (⨅ z : DictionaryLearningSpace n l m,
      TauCeti.erealCompositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (iInf_le _ (dlInitPoint n l m))
  rw [TauCeti.erealCompositeObj_def, dlNonsmoothReg_dlInitPoint hn l m lambda, add_zero]
  exact EReal.coe_ne_top _

/-- On `effDom (dlNonsmoothReg lambda)` (equivalently `dlAtomConstraint n l m`), the real
composite objective `TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda)` is nonnegative
whenever `0 ≤ lambda`. -/
theorem dl_compositeObj_nonneg {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    {lambda : ℝ} (hlambda : 0 ≤ lambda) {z : DictionaryLearningSpace n l m}
    (hz : z ∈ effDom (dlNonsmoothReg (n := n) (l := l) (m := m) lambda)) :
    0 ≤ TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z := by
  rw [effDom_dlNonsmoothReg] at hz
  rw [TauCeti.compositeObj_def, dlNonsmoothReg_toReal_of_mem lambda hz]
  exact add_nonneg (dlSmoothObj_nonneg Y z) (mul_nonneg hlambda (Nat.cast_nonneg _))

/-- Exact real value of the dictionary learning composite objective on `dlAtomConstraint n l m`. -/
theorem dl_compositeObj_eq_of_mem {n l m : ℕ} (Y : EuclideanSpace ℝ (Fin n × Fin m))
    (lambda : ℝ) {z : DictionaryLearningSpace n l m} (hz : z ∈ dlAtomConstraint n l m) :
    TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z =
      (1 / 2) * ‖dlResidual Y z‖ ^ 2 + lambda * (dlCardCount z.snd : ℝ) := by
  rw [TauCeti.compositeObj_def, dlSmoothObj_def, dlNonsmoothReg_toReal_of_mem lambda hz]

/-- Complete verification of all standing assumptions (A1)–(A3), infinite prox-boundedness
threshold `γ_g = ⊤`, and local Lipschitz continuity of `∇f` for the dictionary learning problem
(`0 < n`, `0 ≤ lambda`). -/
theorem dl_assumptions_satisfied {n l m : ℕ} (hn : 0 < n)
    (Y : EuclideanSpace ℝ (Fin n × Fin m)) {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    ContDiff ℝ 1 (dlSmoothObj (l := l) Y) ∧
      LocallyLipschitz (gradient (dlSmoothObj (l := l) Y)) ∧
      VariationalAnalysis.IsProperPotential (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) ∧
      LowerSemicontinuous (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) ∧
      VariationalAnalysis.highOrderProxThreshold
        (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) 2 = ⊤ ∧
      (⊥ : EReal) < ⨅ z : DictionaryLearningSpace n l m,
        TauCeti.erealCompositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z ∧
      (⨅ z : DictionaryLearningSpace n l m,
        TauCeti.erealCompositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) z) ≠ ⊤ :=
  ⟨dl_smoothObj_contDiff_one Y,
   dl_gradient_locallyLipschitz Y,
   dl_isProperPotential hn l m lambda,
   dl_lowerSemicontinuous hlambda,
   dl_highOrderProxThreshold_eq_top hlambda,
   dl_iInf_erealCompositeObj_gt_bot Y hlambda,
   dl_iInf_erealCompositeObj_ne_top hn Y lambda⟩

end DictionaryLearningModel

/-! ### Non-Degenerate Nonmonotone `NMPGTrace` Inhabitation Witnesses -/

section TraceInhabitation

private lemma local_descent_of_lipschitzOnWith {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {x₀ : X} {R : ℝ} {K : ℝ≥0}
    (hf_diff : Differentiable ℝ f)
    (hK : LipschitzOnWith K (gradient f) (Metric.closedBall x₀ R))
    (hR : 0 ≤ R) {y : X} (hy : y ∈ Metric.closedBall x₀ R) :
    f y ≤ f x₀ + ⟪gradient f x₀, y - x₀⟫ + (K : ℝ) / 2 * ‖y - x₀‖ ^ 2 := by
  let γ : ℝ → X := fun t ↦ x₀ + t • (y - x₀)
  let φ : ℝ → ℝ := f ∘ γ
  let B : ℝ → ℝ :=
    fun t ↦ f x₀ + t * ⟪gradient f x₀, y - x₀⟫ + (K : ℝ) * ‖y - x₀‖ ^ 2 * (t * t / 2)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x₀) t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x₀)).const_add x₀
  have hφ : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (γ t), y - x₀⟫ t := fun t ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := X) (E := ℝ) t
      (hf_diff (γ t)).hasGradientAt.hasFDerivAt (hγ_deriv t)
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient f x₀, y - x₀⟫ + (K : ℝ) * ‖y - x₀‖ ^ 2 * t) t :=
    fun t ↦ by
      have hid := (hasDerivAt_id' t).mul_const ⟪gradient f x₀, y - x₀⟫
      rw [one_mul] at hid
      have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
        HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
      change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
      have hcm := (hss.div_const (2 : ℝ)).const_mul ((K : ℝ) * ‖y - x₀‖ ^ 2)
      rw [show (K : ℝ) * ‖y - x₀‖ ^ 2 * ((1 * t + t * 1) / 2) =
        (K : ℝ) * ‖y - x₀‖ ^ 2 * t by ring] at hcm
      exact (hid.const_add (f x₀)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient f (γ t), y - x₀⟫ ≤ ⟪gradient f x₀, y - x₀⟫ + (K : ℝ) * ‖y - x₀‖ ^ 2 * t :=
    fun t ht ↦ by
      have ht_mem : γ t ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        dsimp only [γ]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        have hy_norm : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        calc t * ‖y - x₀‖ ≤ 1 * R := mul_le_mul ht.2.le hy_norm (norm_nonneg _) zero_le_one
          _ = R := one_mul R
      have hx₀_mem : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR
      have hlip := hK.dist_le_mul (γ t) ht_mem x₀ hx₀_mem
      rw [dist_eq_norm, dist_eq_norm] at hlip
      dsimp only [γ] at hlip
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      have hcs := real_inner_le_norm (gradient f (γ t) - gradient f x₀) (y - x₀)
      rw [inner_sub_left] at hcs
      have hmul : ‖gradient f (γ t) - gradient f x₀‖ * ‖y - x₀‖ ≤
          (K : ℝ) * ‖y - x₀‖ ^ 2 * t := by
        nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x₀))]
      linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (by simp [φ, B, γ])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ, γ]
  have hB1 : B 1 = f x₀ + ⟪gradient f x₀, y - x₀⟫ + (K : ℝ) / 2 * ‖y - x₀‖ ^ 2 := by
    simp [B]; ring
  rwa [hφ1, hB1] at hle

private lemma proxOp_ball_bound_of_nonneg {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {g : X → EReal} (hg_nonneg : ∀ z : X, (0 : EReal) ≤ g z)
    {γ γMax : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ γMax) {xPrev z grad : X}
    (hx_bot : g xPrev ≠ ⊥) (hx_top : g xPrev ≠ ⊤)
    (hz : z ∈ VariationalAnalysis.highOrderProxOp g 2 γ (xPrev - γ • grad)) :
    ‖z - xPrev‖ ≤ 2 * γMax * ‖grad‖ + √(2 * γMax * (g xPrev).toReal) := by
  have hineq := proxOp2_toReal_le_self hγ hz hx_bot hx_top
  have hgz_nonneg : 0 ≤ (g z).toReal :=
    EReal.toReal_nonneg (hg_nonneg z)
  have hgx_nonneg : 0 ≤ (g xPrev).toReal :=
    EReal.toReal_nonneg (hg_nonneg xPrev)
  have hcs : -‖grad‖ * ‖z - xPrev‖ ≤ ⟪grad, z - xPrev⟫ := by
    have h := real_inner_le_norm (-grad) (z - xPrev)
    rw [inner_neg_left, norm_neg] at h
    linarith
  have hquad : ‖z - xPrev‖ ^ 2 / (2 * γ) ≤ ‖grad‖ * ‖z - xPrev‖ + (g xPrev).toReal := by
    linarith
  have hγ_pos2 : 0 < 2 * γ := by positivity
  have hmul : ‖z - xPrev‖ ^ 2 ≤
      2 * γ * ‖grad‖ * ‖z - xPrev‖ + 2 * γ * (g xPrev).toReal := by
    have h := mul_le_mul_of_nonneg_left hquad hγ_pos2.le
    have hrew : 2 * γ * (‖z - xPrev‖ ^ 2 / (2 * γ)) = ‖z - xPrev‖ ^ 2 := by
      field_simp [hγ_pos2.ne']
    nlinarith
  have hmax : ‖z - xPrev‖ ^ 2 ≤
      2 * γMax * ‖grad‖ * ‖z - xPrev‖ + 2 * γMax * (g xPrev).toReal := by
    have h1 : 2 * γ * ‖grad‖ * ‖z - xPrev‖ ≤ 2 * γMax * ‖grad‖ * ‖z - xPrev‖ := by
      gcongr
    have h2 : 2 * γ * (g xPrev).toReal ≤ 2 * γMax * (g xPrev).toReal := by
      gcongr
    linarith
  by_contra hlt
  push Not at hlt
  set A : ℝ := 2 * γMax * ‖grad‖
  set C : ℝ := 2 * γMax * (g xPrev).toReal
  have hγMax_nonneg : 0 ≤ γMax := hγ.le.trans hγ_le
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
  have hsqrt_le : √C ≤ ‖z - xPrev‖ :=
    le_trans (le_add_of_nonneg_left hA_nonneg) hlt.le
  have hC_le : C ≤ √C * ‖z - xPrev‖ := by
    calc C = √C * √C := (Real.mul_self_sqrt hC_nonneg).symm
      _ ≤ √C * ‖z - xPrev‖ := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg C)
  have hnorm_pos : 0 < ‖z - xPrev‖ :=
    lt_of_le_of_lt (add_nonneg hA_nonneg (Real.sqrt_nonneg C)) hlt
  have hsq_lt : (A + √C) * ‖z - xPrev‖ < ‖z - xPrev‖ ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right hlt hnorm_pos
  nlinarith

private lemma exists_nmpgBacktrackAccept_of_locallyLipschitz {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {params : NMPGParams} {f : X → ℝ}
    {g : X → EReal} (hf_diff : Differentiable ℝ f) (hf_lip : LocallyLipschitz (gradient f))
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hg_nonneg : ∀ z : X, (0 : EReal) ≤ g z)
    (hg_thresh : VariationalAnalysis.highOrderProxThreshold g 2 = ⊤)
    {xPrev : X} (hxPrev : xPrev ∈ effDom g) {ΦPrev : ℝ}
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 α β p : ℝ} (hγ0_ge : params.γMin ≤ γ0) (hγ0_le : γ0 ≤ params.γMax)
    (hα_ge : params.αMin ≤ α) (hα_le : α ≤ params.αMax)
    (hβ_ge : params.βMin ≤ β) (hβ_le : β ≤ params.βMax)
    (hp_ge : params.pMin ≤ p) (hp_le : p ≤ 1) :
    ∃ s : NMPGBacktrackAccept params f g xPrev ΦPrev, s.γ0 = γ0 ∧ s.p = p := by
  classical
  let R : ℝ :=
    2 * params.γMax * ‖gradient f xPrev‖ + √(2 * params.γMax * (g xPrev).toReal) + 1
  have hγMax_nonneg : 0 ≤ params.γMax := params.γMax_pos.le
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨K, hK⟩ := hf_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall xPrev R)
  let L : ℝ := max (K : ℝ) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_le_L : (K : ℝ) ≤ L := le_max_left _ _
  let γSeq : ℕ → ℝ := nmpgBacktrackGamma γ0 (fun _ ↦ β)
  have hγ0_pos : 0 < γ0 := params.γMin_pos.trans_le hγ0_ge
  have hβ_pos : 0 < β := params.βMin_pos.trans_le hβ_ge
  have hβ_lt_one : β < 1 := hβ_le.trans_lt params.βMax_lt_one
  have hγSeq_pos : ∀ j, 0 < γSeq j := fun j ↦
    nmpgBacktrackGamma_pos hγ0_pos (fun _ ↦ hβ_pos) j
  have hγSeq_le : ∀ j, γSeq j ≤ params.γMax := fun j ↦
    (nmpgBacktrackGamma_le_init hγ0_pos.le (fun _ ↦ hβ_pos.le)
      (fun _ ↦ hβ_lt_one.le) j).trans hγ0_le
  have hprox_ne : ∀ j, (VariationalAnalysis.highOrderProxOp g 2 (γSeq j)
      (xPrev - γSeq j • gradient f xPrev)).Nonempty := fun j ↦
    VariationalAnalysis.nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two (hγSeq_pos j)
      (hg_thresh ▸ ENNReal.ofReal_lt_top) _
  let xTrial : ℕ → X := fun j ↦ (hprox_ne j).some
  have hxTrial_mem : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2 (γSeq j)
      (xPrev - γSeq j • gradient f xPrev) := fun j ↦ (hprox_ne j).some_mem
  have hα_pos : 0 < α := params.αMin_pos.trans_le hα_ge
  have hlim : Tendsto γSeq atTop (𝓝 0) :=
    nmpgBacktrackGamma_tendsto_zero hγ0_pos.le (fun _ ↦ hβ_pos.le) (fun _ ↦ le_rfl) hβ_lt_one
  have hex_accept : ∃ j : ℕ, TauCeti.compositeObj f g (xTrial j) ≤
      ΦPrev - nmpgDelta α (γSeq j) xPrev (xTrial j) := by
    obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).2 (α / L) (div_pos hα_pos hL_pos)).exists
    refine ⟨j, ?_⟩
    have hball : xTrial j ∈ Metric.closedBall xPrev R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hb := proxOp_ball_bound_of_nonneg hg_nonneg (hγSeq_pos j) (hγSeq_le j)
        (hg_prop.ne_bot xPrev) hxPrev (hxTrial_mem j)
      dsimp only [R]
      linarith
    have hf_desc := local_descent_of_lipschitzOnWith hf_diff hK hR_nonneg hball
    have hL_le : (K : ℝ) / 2 ≤ α / (2 * γSeq j) := by
      have h1 : (K : ℝ) / 2 ≤ L / 2 := div_le_div_of_nonneg_right hK_le_L zero_le_two
      have h2 : L / 2 ≤ α / (2 * γSeq j) := by
        rw [div_le_div_iff₀ zero_lt_two (mul_pos two_pos (hγSeq_pos j))]
        have hmul : L * γSeq j ≤ α := (le_div_iff₀' hL_pos).1 hj.le
        linarith
      exact h1.trans h2
    have hf_quad : f (xTrial j) ≤ f xPrev + ⟪gradient f xPrev, xTrial j - xPrev⟫ +
        α / (2 * γSeq j) * ‖xTrial j - xPrev‖ ^ 2 := by
      have hsq_nonneg : 0 ≤ ‖xTrial j - xPrev‖ ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hL_le hsq_nonneg]
    have hg_prox := proxOp2_toReal_le_self (hγSeq_pos j) (hxTrial_mem j)
      (hg_prop.ne_bot xPrev) hxPrev
    rw [nmpgDelta_def]
    have hcomp_le : TauCeti.compositeObj f g (xTrial j) ≤
        TauCeti.compositeObj f g xPrev - (1 - α) / (2 * γSeq j) * ‖xTrial j - xPrev‖ ^ 2 := by
      rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
      have hrew : ‖xTrial j - xPrev‖ ^ 2 / (2 * γSeq j) -
          α / (2 * γSeq j) * ‖xTrial j - xPrev‖ ^ 2 =
          (1 - α) / (2 * γSeq j) * ‖xTrial j - xPrev‖ ^ 2 := by ring
      linarith
    exact hcomp_le.trans (sub_le_sub_right hΦPrev _)
  let m : ℕ := Nat.find hex_accept
  refine ⟨{
    backtrackCount := m
    γ0 := γ0
    γ0_ge := hγ0_ge
    γ0_le := hγ0_le
    αTrial := fun _ ↦ α
    αTrial_ge := fun _ ↦ hα_ge
    αTrial_le := fun _ ↦ hα_le
    βTrial := fun _ ↦ β
    βTrial_ge := fun _ ↦ hβ_ge
    βTrial_le := fun _ ↦ hβ_le
    xTrial := xTrial
    xTrial_mem := fun j _ ↦ hxTrial_mem j
    ls_rejected := fun j hj ↦ lt_of_not_ge (Nat.find_min hex_accept hj)
    ls_accepted := Nat.find_spec hex_accept
    p := p
    p_ge := hp_ge
    p_le := hp_le
  }, rfl, rfl⟩

private lemma sufficient_decrease_step {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (s : NMPGBacktrackAccept params f g xPrev ΦPrev) :
    TauCeti.compositeObj f g s.xNext ≤ s.ΦNext := by
  have hp_nonneg : 0 ≤ 1 - s.p := sub_nonneg.2 s.p_le
  have hacc : TauCeti.compositeObj f g s.xNext ≤ ΦPrev - s.δ := s.ls_accepted
  have hδ := s.δ_nonneg
  change TauCeti.compositeObj f g s.xNext ≤
    (1 - s.p) * ΦPrev + s.p * TauCeti.compositeObj f g s.xNext
  nlinarith

private lemma charIndicator_Ici_prox_self {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 < γ) :
    v ∈ VariationalAnalysis.highOrderProxOp (VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ)))
      2 γ v := by
  have hv_mem : v ∈ Set.Ici (0 : ℝ) := hv
  have hmin : IsMinOn
      (VariationalAnalysis.highOrderProxObj
        (VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))) 2 γ v) Set.univ v :=
    isMinOn_univ_iff.2 fun z ↦ by
      rw [VariationalAnalysis.highOrderProxObj_apply, VariationalAnalysis.highOrderProxObj_apply,
        VariationalAnalysis.charIndicator_of_mem hv_mem, sub_self, norm_zero, Real.rpow_two,
        zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero]
      exact add_nonneg (VariationalAnalysis.charIndicator_nonneg _ z)
        (EReal.coe_nonneg.2 (div_nonneg (Real.rpow_nonneg (norm_nonneg _) 2) (by positivity)))
  refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn ?_ ?_ hmin
  · rw [VariationalAnalysis.highOrderProxObj_apply, VariationalAnalysis.charIndicator_of_mem hv_mem,
      zero_add]
    exact EReal.coe_ne_bot _
  · rw [VariationalAnalysis.highOrderProxObj_apply, VariationalAnalysis.charIndicator_of_mem hv_mem,
      zero_add]
    exact EReal.coe_ne_top _

/-- Non-degenerate nonmonotone `NMPGTrace` witness on `ℝ`: uses a genuinely nonconvex `C^∞`
objective `f(x) = (1 / 4) * (x ^ 2 - 3) ^ 2`, nonsmooth constraint indicator `g = δ_{[0, ∞)}`,
nonmonotone averaging parameter `p_k = 1 / 2 < 1` at every iteration, strict backtracking
`0 < (trace.step 0).backtrackCount` at step `0`, and moving iterates `trace.x 1 ≠ trace.x 0`. -/
theorem nondegenerate_nonmonotone_nmpgTrace_real :
    let params : NMPGParams := {
      γMin := 1 / 2
      γMax := 1
      αMin := 1 / 4
      αMax := 1 / 2
      βMin := 1 / 2
      βMax := 1 / 2
      pMin := 1 / 2
      γMin_pos := by norm_num
      γMin_le_γMax := by norm_num
      αMin_pos := by norm_num
      αMin_le_αMax := by norm_num
      αMax_lt_one := by norm_num
      βMin_pos := by norm_num
      βMin_le_βMax := by norm_num
      βMax_lt_one := by norm_num
      pMin_pos := by norm_num
      pMin_le_one := by norm_num
    }
    let f : ℝ → ℝ := fun x ↦ (1 / 4) * (x ^ 2 - 3) ^ 2
    let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))
    ¬ ConvexOn ℝ Set.univ f ∧
      ∃ trace : NMPGTrace params f g 1,
        0 < (trace.step 0).backtrackCount ∧
        trace.x 1 ≠ trace.x 0 ∧
        (∀ k : ℕ, trace.p (k + 1) = 1 / 2) ∧
        (∀ k : ℕ, trace.x k ∈ Set.Ici (0 : ℝ)) := by
  let params : NMPGParams := {
    γMin := 1 / 2
    γMax := 1
    αMin := 1 / 4
    αMax := 1 / 2
    βMin := 1 / 2
    βMax := 1 / 2
    pMin := 1 / 2
    γMin_pos := by norm_num
    γMin_le_γMax := by norm_num
    αMin_pos := by norm_num
    αMin_le_αMax := by norm_num
    αMax_lt_one := by norm_num
    βMin_pos := by norm_num
    βMin_le_βMax := by norm_num
    βMax_lt_one := by norm_num
    pMin_pos := by norm_num
    pMin_le_one := by norm_num
  }
  let f : ℝ → ℝ := fun x ↦ (1 / 4) * (x ^ 2 - 3) ^ 2
  let g : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))
  have hnonconv : ¬ ConvexOn ℝ Set.univ f := fun hconv ↦ by
    have hineq := hconv.2 (mem_univ (-2 : ℝ)) (mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, f] at hineq
    norm_num at hineq
  have hf_cont : ContDiff ℝ 2 f := by
    have hp : ContDiff ℝ 2 (fun x : ℝ ↦ (x ^ 2 - 3 : ℝ)) :=
      ((contDiff_id.pow 2).sub contDiff_const)
    exact contDiff_const.mul (hp.pow 2)
  have hf_diff : Differentiable ℝ f := hf_cont.differentiable (by decide)
  have hf_lip : LocallyLipschitz (gradient f) :=
    (hf_cont.gradient_right (m := 1) (by norm_num)).locallyLipschitz
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, 0, by simp [g]⟩
  have hg_lsc : LowerSemicontinuous g :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_Ici
  have hg_nonneg : ∀ z : ℝ, (0 : EReal) ≤ g z := VariationalAnalysis.charIndicator_nonneg _
  have hg_thresh : VariationalAnalysis.highOrderProxThreshold g 2 = ⊤ :=
    VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow two_pos hg_nonneg
  have hgrad1 : gradient f 1 = -2 := by
    have hd : HasDerivAt f (-2) 1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 3) (2 * 1) 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 3
      have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 3) ^ 2)
          (2 * ((1 : ℝ) ^ 2 - 3) ^ (2 - 1) * (2 * 1)) 1 := h1.pow 2
      convert h2.const_mul (1 / 4 : ℝ) using 1
      norm_num
    exact hd.hasGradientAt.gradient
  have hx0_mem : (1 : ℝ) ∈ effDom g := by
    dsimp only [g]
    rw [mem_effDom_iff,
      VariationalAnalysis.charIndicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ici 0)]
    exact EReal.coe_ne_top 0
  have hΦ0_val : TauCeti.compositeObj f g 1 = 1 := by
    dsimp only [g]
    rw [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0), EReal.toReal_zero, add_zero]
    dsimp only [f]
    norm_num
  let step0 : NMPGBacktrackAccept params f g 1 (TauCeti.compositeObj f g 1) := {
    backtrackCount := 1
    γ0 := 1
    γ0_ge := by norm_num [params]
    γ0_le := by norm_num [params]
    αTrial := fun _ ↦ 1 / 2
    αTrial_ge := fun _ ↦ by norm_num [params]
    αTrial_le := fun _ ↦ by norm_num [params]
    βTrial := fun _ ↦ 1 / 2
    βTrial_ge := fun _ ↦ by norm_num [params]
    βTrial_le := fun _ ↦ by norm_num [params]
    xTrial := fun j ↦ if j = 0 then 3 else 2
    xTrial_mem := fun j hj ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · simp only [↓reduceIte, nmpgBacktrackGamma_zero, hgrad1]
        have harg : (1 : ℝ) - (1 : ℝ) • (-2 : ℝ) = 3 := by norm_num
        rw [harg]
        exact charIndicator_Ici_prox_self (by norm_num) zero_lt_one
      · simp only [one_ne_zero, ↓reduceIte, nmpgBacktrackGamma_succ, nmpgBacktrackGamma_zero,
          hgrad1]
        have harg : (1 : ℝ) - ((1 / 2 : ℝ) * 1) • (-2 : ℝ) = 2 := by norm_num
        rw [harg]
        exact charIndicator_Ici_prox_self (by norm_num) (by norm_num)
    ls_rejected := fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      rw [hΦ0_val, nmpgDelta_def, nmpgBacktrackGamma_zero]
      simp only [↓reduceIte]
      dsimp only [g]
      rw [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem
        (by norm_num : (3 : ℝ) ∈ Set.Ici 0), EReal.toReal_zero, add_zero]
      dsimp only [f]
      norm_num
    ls_accepted := by
      rw [hΦ0_val, nmpgDelta_def, nmpgBacktrackGamma_succ, nmpgBacktrackGamma_zero]
      simp only [one_ne_zero, ↓reduceIte]
      dsimp only [g]
      rw [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem
        (by norm_num : (2 : ℝ) ∈ Set.Ici 0), EReal.toReal_zero, add_zero]
      dsimp only [f]
      norm_num
    p := 1 / 2
    p_ge := by norm_num [params]
    p_le := by norm_num [params]
  }
  let State := { q : ℝ × ℝ // q.1 ∈ effDom g ∧ TauCeti.compositeObj f g q.1 ≤ q.2 }
  choose buildStep hbuildStep using fun st : State ↦
    exists_nmpgBacktrackAccept_of_locallyLipschitz hf_diff hf_lip hg_prop hg_lsc
      hg_nonneg hg_thresh st.2.1 st.2.2 params.γMin_le_γMax le_rfl params.αMin_le_αMax le_rfl
      params.βMin_le_βMax le_rfl le_rfl params.pMin_le_one
  let build : ℕ → Σ st : State, NMPGBacktrackAccept params f g st.1.1 st.1.2 :=
    Nat.rec
      ⟨⟨(1, TauCeti.compositeObj f g 1), hx0_mem, le_rfl⟩, step0⟩
      fun _ cur ↦
        let stNext : State := ⟨(cur.2.xNext, cur.2.ΦNext),
          cur.2.xNext_mem_effDom.1, sufficient_decrease_step cur.2⟩
        ⟨stNext, buildStep stNext⟩
  let trace : NMPGTrace params f g 1 := {
    x := fun k ↦ (build k).1.1.1
    Φ := fun k ↦ (build k).1.1.2
    step := fun k ↦ (build k).2
    x0_mem := hx0_mem
    x_zero := rfl
    Φ_zero := rfl
    x_succ := fun _ ↦ rfl
    Φ_succ := fun _ ↦ rfl
  }
  refine ⟨hnonconv, trace, ?_, ?_, ?_, ?_⟩
  · change 0 < step0.backtrackCount
    simp [step0]
  · change (2 : ℝ) ≠ 1
    norm_num
  · intro k
    cases k with
    | zero => rfl
    | succ k => exact (hbuildStep _).2
  · intro k
    have hdom : (build k).1.1.1 ∈ effDom (VariationalAnalysis.charIndicator (Set.Ici (0 : ℝ))) :=
      (build k).1.2.1
    rw [mem_effDom_iff, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hdom
    exact hdom

/-- For any positive dictionary dimension `0 < n`, data matrix `Y`, regularization weight
`lambda ≥ 0`, parameter tuple `params`, and feasible starting point `x0 ∈ dlAtomConstraint n l m`,
there exists a nonmonotone spectral `NMPGTrace` with stepsize proposals `projectedSpectralStepsize`,
constant averaging weight `params.pMin`, and all iterates remaining in `dlAtomConstraint n l m`. -/
theorem dictionaryLearning_exists_spectral_nmpgTrace {n l m : ℕ} (hn : 0 < n)
    (Y : EuclideanSpace ℝ (Fin n × Fin m)) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (params : NMPGParams) {x0 : DictionaryLearningSpace n l m}
    (hx0 : x0 ∈ dlAtomConstraint n l m) :
    ∃ trace : NMPGTrace params (dlSmoothObj Y) (dlNonsmoothReg lambda) x0,
      (∀ k : ℕ, trace.x k ∈ dlAtomConstraint n l m) ∧
      (∀ k : ℕ, trace.p (k + 1) = params.pMin) ∧
      ((trace.step 0).γ0 = projectedSpectralStepsize params (dlSmoothObj Y) x0 x0) ∧
      (∀ k : ℕ,
        (trace.step (k + 1)).γ0 =
          projectedSpectralStepsize params (dlSmoothObj Y) (trace.x k) (trace.x (k + 1))) := by
  have hf_diff : Differentiable ℝ (dlSmoothObj (l := l) Y) :=
    (dl_smoothObj_contDiff_one Y).differentiable one_ne_zero
  have hf_lip : LocallyLipschitz (gradient (dlSmoothObj (l := l) Y)) :=
    dl_gradient_locallyLipschitz Y
  have hg_prop := dl_isProperPotential hn l m lambda
  have hg_lsc := dl_lowerSemicontinuous (n := n) (l := l) (m := m) hlambda
  have hg_nonneg := dlNonsmoothReg_nonneg (n := n) (l := l) (m := m) hlambda
  have hg_thresh := dl_highOrderProxThreshold_eq_top (n := n) (l := l) (m := m) hlambda
  have hx0_eff : x0 ∈ effDom (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) := by
    rwa [effDom_dlNonsmoothReg]
  let State := { q : (DictionaryLearningSpace n l m × DictionaryLearningSpace n l m) × ℝ //
    q.1.2 ∈ effDom (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) ∧
      TauCeti.compositeObj (dlSmoothObj Y) (dlNonsmoothReg lambda) q.1.2 ≤ q.2 }
  choose buildStep hbuildStep using fun st : State ↦
    let hIcc := projectedSpectralStepsize_mem_Icc params (dlSmoothObj Y) st.1.1.1 st.1.1.2
    exists_nmpgBacktrackAccept_of_locallyLipschitz hf_diff hf_lip hg_prop hg_lsc hg_nonneg
      hg_thresh st.2.1 st.2.2 hIcc.1 hIcc.2 params.αMin_le_αMax le_rfl params.βMin_le_βMax
      le_rfl le_rfl params.pMin_le_one
  let build : ℕ → Σ st : State,
      NMPGBacktrackAccept params (dlSmoothObj Y) (dlNonsmoothReg lambda) st.1.1.2 st.1.2 :=
    Nat.rec
      (let st0 : State := ⟨((x0, x0), TauCeti.compositeObj (dlSmoothObj Y)
        (dlNonsmoothReg lambda) x0), hx0_eff, le_rfl⟩
      ⟨st0, buildStep st0⟩)
      fun _ cur ↦
        let stNext : State := ⟨((cur.1.1.1.2, cur.2.xNext), cur.2.ΦNext),
          cur.2.xNext_mem_effDom.1, sufficient_decrease_step cur.2⟩
        ⟨stNext, buildStep stNext⟩
  let trace : NMPGTrace params (dlSmoothObj Y) (dlNonsmoothReg lambda) x0 := {
    x := fun k ↦ (build k).1.1.1.2
    Φ := fun k ↦ (build k).1.1.2
    step := fun k ↦ (build k).2
    x0_mem := hx0_eff
    x_zero := rfl
    Φ_zero := rfl
    x_succ := fun _ ↦ rfl
    Φ_succ := fun _ ↦ rfl
  }
  refine ⟨trace, ?_, ?_, ?_, ?_⟩
  · intro k
    have hdom : (build k).1.1.1.2 ∈ effDom (dlNonsmoothReg (n := n) (l := l) (m := m) lambda) :=
      (build k).1.2.1
    simpa only [effDom_dlNonsmoothReg] using hdom
  · intro k
    cases k with
    | zero => exact (hbuildStep _).2
    | succ k => exact (hbuildStep _).2
  · exact (hbuildStep _).1
  · intro k
    exact (hbuildStep _).1

/-- Non-degenerate dictionary learning `NMPGTrace` witness on `DictionaryLearningSpace 2 2 2`:
uses nonzero identity data `Y ≠ 0`, `λ = 1 / 10`, nonmonotone `p_k = 1 / 2 < 1`, and starting point
`dlInitPoint 2 2 2`, with every iterate staying in `dlAtomConstraint 2 2 2`. -/
theorem dictionaryLearning_nonempty_nmpgTrace :
    let params : NMPGParams := {
      γMin := 1 / 2
      γMax := 2
      αMin := 1 / 4
      αMax := 1 / 2
      βMin := 1 / 2
      βMax := 1 / 2
      pMin := 1 / 2
      γMin_pos := by norm_num
      γMin_le_γMax := by norm_num
      αMin_pos := by norm_num
      αMin_le_αMax := by norm_num
      αMax_lt_one := by norm_num
      βMin_pos := by norm_num
      βMin_le_βMax := by norm_num
      βMax_lt_one := by norm_num
      pMin_pos := by norm_num
      pMin_le_one := by norm_num
    }
    let Y : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0
    Y ≠ 0 ∧
      ∃ trace : NMPGTrace params (dlSmoothObj Y) (dlNonsmoothReg (1 / 10)) (dlInitPoint 2 2 2),
        (∀ k : ℕ, trace.x k ∈ dlAtomConstraint 2 2 2) ∧
        (∀ k : ℕ, trace.p (k + 1) = 1 / 2) := by
  let params : NMPGParams := {
    γMin := 1 / 2
    γMax := 2
    αMin := 1 / 4
    αMax := 1 / 2
    βMin := 1 / 2
    βMax := 1 / 2
    pMin := 1 / 2
    γMin_pos := by norm_num
    γMin_le_γMax := by norm_num
    αMin_pos := by norm_num
    αMin_le_αMax := by norm_num
    αMax_lt_one := by norm_num
    βMin_pos := by norm_num
    βMin_le_βMax := by norm_num
    βMax_lt_one := by norm_num
    pMin_pos := by norm_num
    pMin_le_one := by norm_num
  }
  let Y : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0
  have hY : Y ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun M : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ M (0, 0)) h0
    simp [Y] at hval
  obtain ⟨trace, hcon, hp, _, _⟩ := dictionaryLearning_exists_spectral_nmpgTrace
    (n := 2) (l := 2) (m := 2) (by decide) Y (by norm_num : (0 : ℝ) ≤ 1 / 10) params
    (dlInitPoint_mem_dlAtomConstraint (by decide) 2 2)
  exact ⟨hY, trace, hcon, hp⟩

end TraceInhabitation

end Papers.arxiv_2211_04827
end
