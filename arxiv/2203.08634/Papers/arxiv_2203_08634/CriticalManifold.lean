module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08634.Models
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Manifold Geometry, Fold Bifurcations, and Folded Singularities

Formalizes the geometric singular perturbation analysis of the Montbrió–Pazó–Roxin (MPR) critical
manifold `S_0` from Sections 2.3 and 3 of Avitabile, Desroches, and Ermentrout
(`arXiv:2203.08634v1`):
- first and second derivatives `mprPsiDeriv` and `mprPsiSecondDeriv` of `mprPsi`, together with the
  quartic fold polynomial `mprFoldPoly`;
- strict convexity and unique global minimizer `v₀ = -(J * Δ / (16 * π)) ^ (1 / 3)` of
  `mprFoldPoly`, yielding the fold-count dichotomy (`0` folds vs. `2` folds `v_- < v_+ < 0` when
  `1024 * c_r ^ 3 * Δ ^ 2 < 27 * π ^ 2 * J ^ 4`), sheet stability signs, second-derivative signs at
  folds, and negative fold-threshold ordering `η_+ < η_- < 0`;
- derivation of the differentiated reduced slow ODE (`eq:slowSubs`) from the DAE subsystem
  (`eq:slowsub`) and time-reparametrization equivalence with the desingularised reduced system
  (`eq:DRS`), including time-orientation preservation on attracting sheets and reversal on the
  repelling sheet;
- equilibria of `eq:DRS`, linearization Jacobian `drsJacobian` and eigenvalues, classification of
  folded saddles and folded centers in the bistable (`η_+ < ηBar < η_-`), tonic (`0 < ηBar`), and
  four-regime (`I`–`IV`) scenarios, and benchmark non-vacuity for `Δ = 1, J = 15`.

## Main declarations

- `Papers.«arxiv-2203.08634».mprPsiDeriv`, `Papers.«arxiv-2203.08634».mprPsiSecondDeriv`, and
  `Papers.«arxiv-2203.08634».mprFoldPoly`: derivatives of `mprPsi` and the quartic fold polynomial.
- `Papers.«arxiv-2203.08634».hasDerivAt_mprPsi` and
  `Papers.«arxiv-2203.08634».hasDerivAt_mprPsiDeriv`: derivative formulas on `v ≠ 0`.
- `Papers.«arxiv-2203.08634».no_folds_of_small_coupling` and
  `Papers.«arxiv-2203.08634».exists_two_folds_of_large_coupling`: fold-count dichotomy.
- `Papers.«arxiv-2203.08634».mprPsiDeriv_sheet_signs`,
  `Papers.«arxiv-2203.08634».mprPsiSecondDeriv_fold_signs`, and
  `Papers.«arxiv-2203.08634».fold_thresholds_ordered_neg`: sheet stability and fold ordering.
- `Papers.«arxiv-2203.08634».reducedSlowODE_of_DAE`,
  `Papers.«arxiv-2203.08634».reducedSlowODE_of_desingularised`, and
  `Papers.«arxiv-2203.08634».reducedSlowODE_of_desingularised_inv`: slow ODE and DRS reductions.
- `Papers.«arxiv-2203.08634».drsEquilibrium_iff`, `Papers.«arxiv-2203.08634».drsJacobian`,
  `Papers.«arxiv-2203.08634».IsFoldedSaddle`, and `Papers.«arxiv-2203.08634».IsFoldedCenter`: DRS
  equilibria, Jacobian linearization, and folded singularities.
- `Papers.«arxiv-2203.08634».folded_singularity_classification_bistable`,
  `Papers.«arxiv-2203.08634».folded_singularity_classification_tonic`,
  `Papers.«arxiv-2203.08634».folded_singularity_four_regimes`,
  `Papers.«arxiv-2203.08634».paper_benchmark_params_two_folds`, and
  `Papers.«arxiv-2203.08634».paper_benchmark_folded_singularities`: regime classifications and
  benchmark non-vacuity.

## Source correspondence

- `ade_excitability.tex` lines 519–523, 684–695: critical manifold `ψ(v)`, fold locus
  `{ψ'(v) = 0}`, and `0`-fold vs. `2`-fold dichotomy at negative `K`.
- `ade_excitability.tex` lines 699–759: reduced DAE (`eq:slowsub`), differentiated slow ODE
  (`eq:slowSubs`), and desingularised reduced system (`eq:DRS`, footnote 2).
- `ade_excitability.tex` lines 761–795, 829–874: equilibria of `eq:DRS`, Jacobian linearization,
  folded saddles vs. folded centers in bistable/tonic regimes, and Regions `I`–`IV`.

## Formalization notes

In `ade_excitability.tex` line 770, the bottom-left entry of the Jacobian of `eq:DRS` at a
folded singularity `(v_*, 0)` is printed as `-ψ''(v_*) ψ(v_*)`, omitting the `ηBar` term from
`Q' = -ψ'(v)(ηBar + ψ(v))` in `eq:DRS` (line 757). Here `drsJacobian` uses the exact
linearization `-ψ''(v_*)(ηBar + ψ(v_*))`. Under this exact Jacobian,
`folded_singularity_classification_bistable` sharpens `ade_excitability.tex` line 788's
`"when ηBar < 0"` to `-ψ(v_+) < ηBar < -ψ(v_-)` (Regions `I` and `IV` yield folded centers
for `ηBar < 0`, witnessed in `ErrataCounterexamples.lean`), while
`folded_singularity_classification_tonic` (lines 792–795) and `folded_singularity_four_regimes`
(lines 829–874) hold as stated.
-/

namespace Papers.arxiv_2203_08634

open Real

public section

noncomputable section

/-! ### Derivatives of `mprPsi` and quartic fold polynomial -/

/-- First derivative `ψ'(v) = 2 * v + c_r * Δ^2 / (2 * π^2 * v^3) + J * Δ / (2 * π * v^2)` of the
critical manifold function `mprPsi` (`ade_excitability.tex`, line 693). -/
@[expose] def mprPsiDeriv (c_r Δ J v : ℝ) : ℝ :=
  2 * v + c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 3) + J * Δ / (2 * Real.pi * v ^ 2)

/-- Unfolding lemma for `mprPsiDeriv`. -/
theorem mprPsiDeriv_def (c_r Δ J : ℝ) :
    mprPsiDeriv c_r Δ J = fun v ↦
      2 * v + c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 3) + J * Δ / (2 * Real.pi * v ^ 2) :=
  rfl

/-- Evaluation lemma for `mprPsiDeriv`. -/
@[simp]
theorem mprPsiDeriv_apply (c_r Δ J v : ℝ) :
    mprPsiDeriv c_r Δ J v =
      2 * v + c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 3) + J * Δ / (2 * Real.pi * v ^ 2) :=
  rfl

/-- Second derivative `ψ''(v) = 2 - 3 * c_r * Δ^2 / (2 * π^2 * v^4) - J * Δ / (π * v^3)` of the
critical manifold function `mprPsi` (`ade_excitability.tex`, line 770). -/
@[expose] def mprPsiSecondDeriv (c_r Δ J v : ℝ) : ℝ :=
  2 - 3 * c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 4) - J * Δ / (Real.pi * v ^ 3)

/-- Unfolding lemma for `mprPsiSecondDeriv`. -/
theorem mprPsiSecondDeriv_def (c_r Δ J : ℝ) :
    mprPsiSecondDeriv c_r Δ J = fun v ↦
      2 - 3 * c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 4) - J * Δ / (Real.pi * v ^ 3) :=
  rfl

/-- Evaluation lemma for `mprPsiSecondDeriv`. -/
@[simp]
theorem mprPsiSecondDeriv_apply (c_r Δ J v : ℝ) :
    mprPsiSecondDeriv c_r Δ J v =
      2 - 3 * c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 4) - J * Δ / (Real.pi * v ^ 3) :=
  rfl

/-- Quartic numerator polynomial `P(v) = v^3 * ψ'(v)` governing the fold locus `{ψ'(v) = 0}`
(`ade_excitability.tex`, lines 520, 692–693). -/
@[expose] def mprFoldPoly (c_r Δ J v : ℝ) : ℝ :=
  2 * v ^ 4 + (J * Δ / (2 * Real.pi)) * v + c_r * Δ ^ 2 / (2 * Real.pi ^ 2)

/-- Unfolding lemma for `mprFoldPoly`. -/
theorem mprFoldPoly_def (c_r Δ J : ℝ) :
    mprFoldPoly c_r Δ J = fun v ↦
      2 * v ^ 4 + (J * Δ / (2 * Real.pi)) * v + c_r * Δ ^ 2 / (2 * Real.pi ^ 2) :=
  rfl

/-- Evaluation lemma for `mprFoldPoly`. -/
@[simp]
theorem mprFoldPoly_apply (c_r Δ J v : ℝ) :
    mprFoldPoly c_r Δ J v =
      2 * v ^ 4 + (J * Δ / (2 * Real.pi)) * v + c_r * Δ ^ 2 / (2 * Real.pi ^ 2) :=
  rfl

/-- Relation `ψ'(v) = P(v) / v^3` for `v ≠ 0`. -/
theorem mprPsiDeriv_eq_foldPoly_div {c_r Δ J v : ℝ} (hv : v ≠ 0) :
    mprPsiDeriv c_r Δ J v = mprFoldPoly c_r Δ J v / v ^ 3 := by
  simp only [mprPsiDeriv_apply, mprFoldPoly_apply]
  field_simp [Real.pi_ne_zero, hv]
  ring

/-- Equivalence `ψ'(v) = 0 ↔ P(v) = 0` for `v ≠ 0`. -/
theorem mprPsiDeriv_eq_zero_iff_foldPoly {c_r Δ J v : ℝ} (hv : v ≠ 0) :
    mprPsiDeriv c_r Δ J v = 0 ↔ mprFoldPoly c_r Δ J v = 0 := by
  rw [mprPsiDeriv_eq_foldPoly_div hv, div_eq_zero_iff]
  simp [pow_ne_zero 3 hv]

/-- Derivative of `mprPsi c_r Δ J` at any `v ≠ 0`. -/
theorem hasDerivAt_mprPsi {c_r Δ J v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (mprPsi c_r Δ J) (mprPsiDeriv c_r Δ J v) v := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hd2 := (hd1.inv (pow_ne_zero 2 hv)).const_mul (c_r * Δ ^ 2 / (4 * Real.pi ^ 2))
  have hd3 := ((hasDerivAt_id v).inv hv).const_mul (J * Δ / (2 * Real.pi))
  convert (hd1.sub hd2).sub hd3 using 1
  · ext x; simp only [mprPsi_apply, Pi.sub_apply, Pi.inv_apply, id_eq]; ring
  · simp only [mprPsiDeriv_apply, id_eq]; field_simp [Real.pi_ne_zero, hv]; ring

/-- `deriv (mprPsi c_r Δ J) v = mprPsiDeriv c_r Δ J v` for `v ≠ 0`. -/
theorem deriv_mprPsi_eq {c_r Δ J v : ℝ} (hv : v ≠ 0) :
    deriv (mprPsi c_r Δ J) v = mprPsiDeriv c_r Δ J v :=
  (hasDerivAt_mprPsi hv).deriv

/-- Derivative of `mprPsiDeriv c_r Δ J` at any `v ≠ 0`. -/
theorem hasDerivAt_mprPsiDeriv {c_r Δ J v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (mprPsiDeriv c_r Δ J) (mprPsiSecondDeriv c_r Δ J v) v := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 v := by simpa using (hasDerivAt_id v).const_mul 2
  have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * v ^ 2) v := by simpa using hasDerivAt_pow 3 v
  have hd2 := (hp3.inv (pow_ne_zero 3 hv)).const_mul (c_r * Δ ^ 2 / (2 * Real.pi ^ 2))
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hd3 := (hp2.inv (pow_ne_zero 2 hv)).const_mul (J * Δ / (2 * Real.pi))
  convert (hd1.add hd2).add hd3 using 1
  · ext x; simp only [mprPsiDeriv_apply, Pi.add_apply, Pi.inv_apply]; ring
  · simp only [mprPsiSecondDeriv_apply]; field_simp [Real.pi_ne_zero, hv]; ring

/-- `deriv (mprPsiDeriv c_r Δ J) v = mprPsiSecondDeriv c_r Δ J v` for `v ≠ 0`. -/
theorem deriv_mprPsiDeriv_eq {c_r Δ J v : ℝ} (hv : v ≠ 0) :
    deriv (mprPsiDeriv c_r Δ J) v = mprPsiSecondDeriv c_r Δ J v :=
  (hasDerivAt_mprPsiDeriv hv).deriv

/-- At any fold point `ψ'(v) = 0` (`v ≠ 0`), `ψ''(v) = (8 * v^3 + J * Δ / (2 * π)) / v^3`. -/
theorem mprPsiSecondDeriv_at_fold {c_r Δ J v : ℝ} (hv : v ≠ 0)
    (hfold : mprPsiDeriv c_r Δ J v = 0) :
    mprPsiSecondDeriv c_r Δ J v = (8 * v ^ 3 + J * Δ / (2 * Real.pi)) / v ^ 3 := by
  have hp := (mprPsiDeriv_eq_zero_iff_foldPoly hv).mp hfold
  simp only [mprFoldPoly_apply] at hp
  have hcr : c_r * Δ ^ 2 / (2 * Real.pi ^ 2) = -2 * v ^ 4 - (J * Δ / (2 * Real.pi)) * v := by
    linarith
  simp only [mprPsiSecondDeriv_apply]
  rw [show 3 * c_r * Δ ^ 2 / (2 * Real.pi ^ 2 * v ^ 4) =
      3 * (c_r * Δ ^ 2 / (2 * Real.pi ^ 2)) / v ^ 4 by ring, hcr]
  field_simp [Real.pi_ne_zero, hv]
  ring

/-- At any fold point `ψ'(v) = 0` (`v ≠ 0`), `ψ(v) = 2 * v^2 - J * Δ / (4 * π * v)`. -/
theorem mprPsi_at_fold {c_r Δ J v : ℝ} (hv : v ≠ 0)
    (hfold : mprPsiDeriv c_r Δ J v = 0) :
    mprPsi c_r Δ J v = 2 * v ^ 2 - J * Δ / (4 * Real.pi * v) := by
  have hp := (mprPsiDeriv_eq_zero_iff_foldPoly hv).mp hfold
  simp only [mprFoldPoly_apply] at hp
  have hcr : c_r * Δ ^ 2 / (2 * Real.pi ^ 2) = -2 * v ^ 4 - (J * Δ / (2 * Real.pi)) * v := by
    linarith
  simp only [mprPsi_apply]
  rw [show c_r * Δ ^ 2 / (4 * Real.pi ^ 2 * v ^ 2) =
      (c_r * Δ ^ 2 / (2 * Real.pi ^ 2)) / (2 * v ^ 2) by ring, hcr]
  field_simp [Real.pi_ne_zero, hv]
  ring

/-! ### Quartic convexity, fold-count dichotomy, and fold ordering -/

/-- Unique global minimizer `v₀ = -(J * Δ / (16 * π)) ^ (1 / 3)` of `mprFoldPoly c_r Δ J`. -/
@[expose] def mprFoldMinimizer (Δ J : ℝ) : ℝ :=
  -((J * Δ / (16 * Real.pi)) ^ ((1 : ℝ) / 3))

/-- Unfolding lemma for `mprFoldMinimizer`. -/
theorem mprFoldMinimizer_def (Δ J : ℝ) :
    mprFoldMinimizer Δ J = -((J * Δ / (16 * Real.pi)) ^ ((1 : ℝ) / 3)) :=
  rfl

/-- Evaluation lemma for `mprFoldMinimizer`. -/
@[simp]
theorem mprFoldMinimizer_apply (Δ J : ℝ) :
    mprFoldMinimizer Δ J = -((J * Δ / (16 * Real.pi)) ^ ((1 : ℝ) / 3)) :=
  rfl

/-- For `Δ > 0` and `J > 0`, `mprFoldMinimizer Δ J < 0`. -/
theorem mprFoldMinimizer_neg {Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J) :
    mprFoldMinimizer Δ J < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mprFoldMinimizer_apply, neg_lt_zero]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Cube identity `(mprFoldMinimizer Δ J) ^ 3 = -(J * Δ / (16 * π))` for `Δ > 0, J > 0`. -/
theorem mprFoldMinimizer_cube {Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J) :
    (mprFoldMinimizer Δ J) ^ 3 = -(J * Δ / (16 * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : 0 ≤ J * Δ / (16 * Real.pi) := by positivity
  simp only [mprFoldMinimizer_apply]
  have hrpow : ((J * Δ / (16 * Real.pi)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = J * Δ / (16 * Real.pi) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]; norm_num
  rw [show (-((J * Δ / (16 * Real.pi)) ^ ((1 : ℝ) / 3))) ^ 3 =
      -(((J * Δ / (16 * Real.pi)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) by ring, hrpow]

private lemma mprFoldMinimizer_linear_coeff {Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J) :
    J * Δ / (2 * Real.pi) = -8 * (mprFoldMinimizer Δ J) ^ 3 := by
  rw [mprFoldMinimizer_cube hΔ hJ]; ring

/-- Exact sum-of-squares expansion of `P(v) - P(v₀)` around the minimizer `v₀`. -/
theorem mprFoldPoly_sub_minimizer (c_r Δ J v : ℝ) (hΔ : 0 < Δ) (hJ : 0 < J) :
    mprFoldPoly c_r Δ J v - mprFoldPoly c_r Δ J (mprFoldMinimizer Δ J) =
      2 * (v - mprFoldMinimizer Δ J) ^ 2 *
        ((v + mprFoldMinimizer Δ J) ^ 2 + 2 * (mprFoldMinimizer Δ J) ^ 2) := by
  have ha := mprFoldMinimizer_linear_coeff hΔ hJ
  simp only [mprFoldPoly_apply, ha]; ring

/-- `mprFoldMinimizer Δ J` is the unique strict global minimizer of `mprFoldPoly c_r Δ J`. -/
theorem mprFoldPoly_strict_min {c_r Δ J v : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hv : v ≠ mprFoldMinimizer Δ J) :
    mprFoldPoly c_r Δ J (mprFoldMinimizer Δ J) < mprFoldPoly c_r Δ J v := by
  rw [← sub_pos, mprFoldPoly_sub_minimizer c_r Δ J v hΔ hJ]
  have hv₀_ne : mprFoldMinimizer Δ J ≠ 0 := (mprFoldMinimizer_neg hΔ hJ).ne
  have hsq : 0 < (v - mprFoldMinimizer Δ J) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hv)
  positivity

/-- `mprFoldPoly c_r Δ J` is strictly antitone on `(-∞, v₀]`. -/
theorem mprFoldPoly_strictAntiOn_Iic {c_r Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J) :
    StrictAntiOn (mprFoldPoly c_r Δ J) (Set.Iic (mprFoldMinimizer Δ J)) := by
  intro x hx y hy hxy
  set v₀ := mprFoldMinimizer Δ J
  have hv₀ : v₀ < 0 := mprFoldMinimizer_neg hΔ hJ
  have ha := mprFoldMinimizer_linear_coeff hΔ hJ
  have hdiff : mprFoldPoly c_r Δ J y - mprFoldPoly c_r Δ J x =
      (y - x) * (2 * (y + x) * (y ^ 2 + x ^ 2) - 8 * v₀ ^ 3) := by
    simp only [mprFoldPoly_apply, ha]; ring
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hsum : y + x < 2 * v₀ := by linarith [show x ≤ v₀ from hx, show y ≤ v₀ from hy]
  have hsq : 2 * v₀ ^ 2 ≤ y ^ 2 + x ^ 2 := by
    nlinarith [show x ≤ v₀ from hx, show y ≤ v₀ from hy]
  have hfac : 2 * (y + x) * (y ^ 2 + x ^ 2) < 8 * v₀ ^ 3 := by nlinarith [sq_pos_of_neg hv₀]
  rw [← sub_lt_zero, hdiff]; nlinarith

/-- `mprFoldPoly c_r Δ J` is strictly monotone on `[v₀, ∞)`. -/
theorem mprFoldPoly_strictMonoOn_Ici {c_r Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J) :
    StrictMonoOn (mprFoldPoly c_r Δ J) (Set.Ici (mprFoldMinimizer Δ J)) := by
  intro x hx y hy hxy
  set v₀ := mprFoldMinimizer Δ J
  have hv₀ : v₀ < 0 := mprFoldMinimizer_neg hΔ hJ
  have ha := mprFoldMinimizer_linear_coeff hΔ hJ
  have hdiff : mprFoldPoly c_r Δ J y - mprFoldPoly c_r Δ J x =
      (y - x) * (2 * (y + x) * (y ^ 2 + x ^ 2) - 8 * v₀ ^ 3) := by
    simp only [mprFoldPoly_apply, ha]; ring
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hv₀3 : v₀ ^ 3 < 0 := Odd.pow_neg (by decide) hv₀
  have hfac : 8 * v₀ ^ 3 < 2 * (y + x) * (y ^ 2 + x ^ 2) := by
    by_cases hsum : 0 ≤ y + x
    · have : 0 ≤ y ^ 2 + x ^ 2 := by positivity
      nlinarith
    · push Not at hsum
      have hsum_gt : 2 * v₀ < y + x := by linarith [show v₀ ≤ x from hx]
      have hx2 : x ^ 2 ≤ v₀ ^ 2 := by nlinarith [show v₀ ≤ x from hx]
      have hy2 : y ^ 2 < v₀ ^ 2 := by nlinarith [show v₀ ≤ x from hx]
      have hsq_pos : 0 < y ^ 2 + x ^ 2 := by
        by_cases hx0 : x = 0
        · have hy0 : y ≠ 0 := fun h ↦ hxy.ne (hx0.trans h.symm)
          positivity
        · positivity
      nlinarith
  rw [← sub_pos, hdiff]; exact mul_pos hyx (sub_pos.mpr hfac)

/-- `mprFoldPoly c_r Δ J` is strictly convex on `ℝ`. -/
theorem mprFoldPoly_strictConvexOn (c_r Δ J : ℝ) :
    StrictConvexOn ℝ Set.univ (mprFoldPoly c_r Δ J) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  set z := a * x + (1 - a) * y
  have hpoly : a * mprFoldPoly c_r Δ J x + (1 - a) * mprFoldPoly c_r Δ J y -
      mprFoldPoly c_r Δ J z = 2 * (a * x ^ 4 + (1 - a) * y ^ 4 - z ^ 4) := by
    simp only [mprFoldPoly_apply, z]; ring
  have hid : a * x ^ 4 + (1 - a) * y ^ 4 - z ^ 4 =
      a * (x - z) ^ 2 * ((x + z) ^ 2 + 2 * z ^ 2) +
      (1 - a) * (y - z) ^ 2 * ((y + z) ^ 2 + 2 * z ^ 2) := by
    dsimp only [z]; ring
  have h1ma : 0 < 1 - a := by linarith
  have hxz : x - z ≠ 0 := by
    rw [show x - z = (1 - a) * (x - y) by dsimp only [z]; ring]
    exact mul_ne_zero h1ma.ne' (sub_ne_zero.mpr hxy)
  have hyz : y - z ≠ 0 := by
    rw [show y - z = -a * (x - y) by dsimp only [z]; ring]
    exact mul_ne_zero (neg_ne_zero.mpr ha.ne') (sub_ne_zero.mpr hxy)
  have hpos_quartic : 0 < a * x ^ 4 + (1 - a) * y ^ 4 - z ^ 4 := by
    rw [hid]
    have hq1 : 0 ≤ a * (x - z) ^ 2 * ((x + z) ^ 2 + 2 * z ^ 2) := by positivity
    have hq2 : 0 ≤ (1 - a) * (y - z) ^ 2 * ((y + z) ^ 2 + 2 * z ^ 2) := by positivity
    by_cases hz : z = 0
    · by_cases hx : x = 0
      · have hy0 : y ≠ 0 := fun h ↦ hyz (by rw [h, hz, sub_zero])
        have hq2_pos : 0 < (1 - a) * (y - z) ^ 2 * ((y + z) ^ 2 + 2 * z ^ 2) := by
          rw [mul_assoc, show (y - z) ^ 2 * ((y + z) ^ 2 + 2 * z ^ 2) = y ^ 4 by rw [hz]; ring]
          positivity
        linarith
      · have hq1_pos : 0 < a * (x - z) ^ 2 * ((x + z) ^ 2 + 2 * z ^ 2) := by
          rw [mul_assoc, show (x - z) ^ 2 * ((x + z) ^ 2 + 2 * z ^ 2) = x ^ 4 by rw [hz]; ring]
          positivity
        linarith
    · have hxz2 : 0 < (x - z) ^ 2 := sq_pos_of_ne_zero hxz
      have hq1_pos : 0 < a * (x - z) ^ 2 * ((x + z) ^ 2 + 2 * z ^ 2) := by positivity
      linarith
  simp only [smul_eq_mul]
  change mprFoldPoly c_r Δ J z < a * mprFoldPoly c_r Δ J x + (1 - a) * mprFoldPoly c_r Δ J y
  linarith

private lemma sq_add_mul_add_sq_pos_of_ne {x y : ℝ} (hxy : x ≠ y) :
    0 < x ^ 2 + x * y + y ^ 2 := by
  have hid : (2 * x + y) ^ 2 + 3 * y ^ 2 = 4 * (x ^ 2 + x * y + y ^ 2) := by ring
  have h4 : 0 < 4 * (x ^ 2 + x * y + y ^ 2) := by
    rw [← hid]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun h ↦ hxy (h.trans hy.symm)
      rw [hy]
      have h2x : (2 * x + 0) ^ 2 = 4 * x ^ 2 := by ring
      linarith [sq_pos_of_ne_zero hx]
    · linarith [sq_nonneg (2 * x + y), mul_pos (by norm_num : (0 : ℝ) < 3) (sq_pos_of_ne_zero hy)]
  linarith

private lemma mprFoldPoly_minimizer_sign_iff {c_r Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J) :
    (mprFoldPoly c_r Δ J (mprFoldMinimizer Δ J) < 0 ↔
      1024 * c_r ^ 3 * Δ ^ 2 < 27 * Real.pi ^ 2 * J ^ 4) ∧
    (0 < mprFoldPoly c_r Δ J (mprFoldMinimizer Δ J) ↔
      27 * Real.pi ^ 2 * J ^ 4 < 1024 * c_r ^ 3 * Δ ^ 2) := by
  set v₀ := mprFoldMinimizer Δ J
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha := mprFoldMinimizer_linear_coeff hΔ hJ
  have hval : mprFoldPoly c_r Δ J v₀ = c_r * Δ ^ 2 / (2 * Real.pi ^ 2) - 6 * v₀ ^ 4 := by
    simp only [mprFoldPoly_apply, ha]; ring
  have h12 : (6 * v₀ ^ 4) ^ 3 = 27 * J ^ 4 * Δ ^ 4 / (8192 * Real.pi ^ 4) := by
    rw [show (6 * v₀ ^ 4) ^ 3 = 216 * (v₀ ^ 3) ^ 4 by ring, mprFoldMinimizer_cube hΔ hJ]
    field_simp [hpi.ne']; ring
  have hdiff3 : (c_r * Δ ^ 2 / (2 * Real.pi ^ 2)) ^ 3 - (6 * v₀ ^ 4) ^ 3 =
      Δ ^ 4 * (1024 * c_r ^ 3 * Δ ^ 2 - 27 * Real.pi ^ 2 * J ^ 4) / (8192 * Real.pi ^ 6) := by
    rw [h12]; field_simp [hpi.ne']; ring
  have hmono : ∀ x y : ℝ, x < y ↔ x ^ 3 < y ^ 3 := fun x y ↦ by
    constructor
    · intro h
      have hfac := sq_add_mul_add_sq_pos_of_ne h.ne
      linarith [mul_pos (sub_pos.mpr h) hfac,
        show y ^ 3 - x ^ 3 = (y - x) * (x ^ 2 + x * y + y ^ 2) by ring]
    · intro h; by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact lt_irrefl _ h
      · have hfac := sq_add_mul_add_sq_pos_of_ne hgt.ne
        linarith [mul_pos (sub_pos.mpr hgt) hfac,
          show x ^ 3 - y ^ 3 = (x - y) * (y ^ 2 + y * x + x ^ 2) by ring]
  rw [hval]
  have hden : 0 < 8192 * Real.pi ^ 6 := by positivity
  have hΔ4 : 0 < Δ ^ 4 := by positivity
  have hquot_neg : ∀ u : ℝ, Δ ^ 4 * u / (8192 * Real.pi ^ 6) < 0 ↔ u < 0 := fun u ↦
    ⟨fun hq ↦ by
      by_contra hge
      push Not at hge
      linarith [div_nonneg (mul_nonneg hΔ4.le hge) hden.le],
     fun hu ↦ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hΔ4 hu) hden⟩
  have hquot_pos : ∀ u : ℝ, 0 < Δ ^ 4 * u / (8192 * Real.pi ^ 6) ↔ 0 < u := fun u ↦
    ⟨fun hq ↦ by
      by_contra hle
      push Not at hle
      linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hΔ4.le hle) hden.le],
     fun hu ↦ div_pos (mul_pos hΔ4 hu) hden⟩
  exact ⟨by rw [sub_lt_zero, hmono, ← sub_lt_zero, hdiff3, hquot_neg, sub_lt_zero],
    by rw [sub_pos, hmono, ← sub_pos, hdiff3, hquot_pos, sub_pos]⟩

/-- Fold-count dichotomy (zero-fold regime): when `27 * π^2 * J^4 < 1024 * c_r^3 * Δ^2`, the
critical manifold `S_0` has no folds (`ψ'(v) ≠ 0` for all `v ≠ 0`) (`ade_excitability.tex`,
lines 519–521). -/
theorem no_folds_of_small_coupling {c_r Δ J v : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hsmall : 27 * Real.pi ^ 2 * J ^ 4 < 1024 * c_r ^ 3 * Δ ^ 2) (hv : v ≠ 0) :
    mprPsiDeriv c_r Δ J v ≠ 0 := by
  have hp0 := (mprFoldPoly_minimizer_sign_iff hΔ hJ).2.mpr hsmall
  have hpv : 0 < mprFoldPoly c_r Δ J v := by
    by_cases heq : v = mprFoldMinimizer Δ J
    · rwa [heq]
    · exact lt_trans hp0 (mprFoldPoly_strict_min hΔ hJ heq)
  rw [mprPsiDeriv_eq_foldPoly_div hv]
  exact div_ne_zero hpv.ne' (pow_ne_zero 3 hv)

/-- Fold-count dichotomy (two-fold regime): whenever `c_r > 0`, `Δ > 0`, `J > 0`, and
`1024 * c_r^3 * Δ^2 < 27 * π^2 * J^4`, `S_0` has exactly two folds `v_- < v_+ < 0`
(`ade_excitability.tex`, lines 520–523, 691–693). -/
theorem exists_two_folds_of_large_coupling {c_r Δ J : ℝ} (hc : 0 < c_r) (hΔ : 0 < Δ) (hJ : 0 < J)
    (hlarge : 1024 * c_r ^ 3 * Δ ^ 2 < 27 * Real.pi ^ 2 * J ^ 4) :
    ∃ v_minus v_plus : ℝ,
      v_minus < v_plus ∧ v_plus < 0 ∧
      mprPsiDeriv c_r Δ J v_minus = 0 ∧ mprPsiDeriv c_r Δ J v_plus = 0 ∧
      ∀ v : ℝ, v ≠ 0 → mprPsiDeriv c_r Δ J v = 0 → v = v_minus ∨ v = v_plus := by
  set v₀ := mprFoldMinimizer Δ J
  have hv₀_neg := mprFoldMinimizer_neg hΔ hJ
  have hp_v₀ : mprFoldPoly c_r Δ J v₀ < 0 := (mprFoldPoly_minimizer_sign_iff hΔ hJ).1.mpr hlarge
  have hp_zero : 0 < mprFoldPoly c_r Δ J 0 := by simp only [mprFoldPoly_apply]; positivity
  have hcont : Continuous (mprFoldPoly c_r Δ J) := by unfold mprFoldPoly; fun_prop
  obtain ⟨v_plus, hv_plus_Icc, hp_plus⟩ :=
    intermediate_value_Icc hv₀_neg.le hcont.continuousOn ⟨hp_v₀.le, hp_zero.le⟩
  have hv_plus_gt : v₀ < v_plus := lt_of_le_of_ne hv_plus_Icc.1 fun h ↦ by
    rw [h, hp_plus] at hp_v₀; exact lt_irrefl _ hp_v₀
  have hv_plus_lt : v_plus < 0 := lt_of_le_of_ne hv_plus_Icc.2 fun h ↦ by
    have h0 : mprFoldPoly c_r Δ J v_plus = mprFoldPoly c_r Δ J 0 := by rw [h]
    linarith
  set a := J * Δ / (2 * Real.pi)
  set v_left := -(a / 2 + 1)
  have ha_pos : 0 < a := by positivity
  have hv_left_lt_m1 : v_left < -1 := by dsimp only [v_left]; linarith
  have hv_left_neg : v_left < 0 := lt_trans hv_left_lt_m1 (by norm_num)
  have hv_left_cube : v_left ^ 3 < v₀ ^ 3 := by
    have hcube : v₀ ^ 3 = -(a / 8) := by rw [mprFoldMinimizer_cube hΔ hJ]; dsimp only [a]; ring
    have h2 : a / 8 < (a / 2 + 1) ^ 3 := by
      rw [show (a / 2 + 1) ^ 3 = a ^ 3 / 8 + 3 * a ^ 2 / 4 + 3 * a / 2 + 1 by ring]
      nlinarith [sq_nonneg a]
    have h3 : v_left ^ 3 = -((a / 2 + 1) ^ 3) := by dsimp only [v_left]; ring
    linarith
  have hv_left_lt_v₀ : v_left < v₀ := by
    by_contra hle; push Not at hle
    have : v₀ ^ 3 ≤ v_left ^ 3 := by
      nlinarith [sq_nonneg v₀, sq_nonneg v_left,
        mul_nonneg (neg_nonneg.mpr hv₀_neg.le) (neg_nonneg.mpr hv_left_neg.le)]
    linarith
  have hp_left : 0 < mprFoldPoly c_r Δ J v_left := by
    simp only [mprFoldPoly_apply]
    change 0 < 2 * v_left ^ 4 + a * v_left + c_r * Δ ^ 2 / (2 * Real.pi ^ 2)
    have hb_pos : 0 < c_r * Δ ^ 2 / (2 * Real.pi ^ 2) := by positivity
    have hv2_gt : 1 < v_left ^ 2 := by nlinarith
    have hv3_lt : v_left ^ 3 < v_left := by
      linarith [mul_neg_of_neg_of_pos hv_left_neg (by linarith : 0 < v_left ^ 2 - 1),
        show v_left ^ 3 - v_left = v_left * (v_left ^ 2 - 1) by ring]
    have h2v3 : 2 * v_left ^ 3 + a < 0 := by
      calc
        2 * v_left ^ 3 + a < 2 * v_left + a :=
          add_lt_add_left (mul_lt_mul_of_pos_left hv3_lt (by norm_num : (0 : ℝ) < 2)) a
        _ = -2 := by dsimp only [v_left]; ring
        _ < 0 := by norm_num
    rw [show 2 * v_left ^ 4 + a * v_left + c_r * Δ ^ 2 / (2 * Real.pi ^ 2) =
        v_left * (2 * v_left ^ 3 + a) + c_r * Δ ^ 2 / (2 * Real.pi ^ 2) by ring]
    exact add_pos (mul_pos_of_neg_of_neg hv_left_neg h2v3) hb_pos
  obtain ⟨v_minus, hv_minus_Icc, hp_minus⟩ :=
    intermediate_value_Icc' hv_left_lt_v₀.le hcont.continuousOn ⟨hp_v₀.le, hp_left.le⟩
  have hv_minus_lt : v_minus < v₀ := lt_of_le_of_ne hv_minus_Icc.2 fun h ↦ by
    rw [← h, hp_minus] at hp_v₀; exact lt_irrefl _ hp_v₀
  refine ⟨v_minus, v_plus, lt_trans hv_minus_lt hv_plus_gt, hv_plus_lt,
    (mprPsiDeriv_eq_zero_iff_foldPoly (lt_trans hv_minus_lt hv₀_neg).ne).mpr hp_minus,
    (mprPsiDeriv_eq_zero_iff_foldPoly hv_plus_lt.ne).mpr hp_plus, fun v hv hψ' ↦ ?_⟩
  have hpv := (mprPsiDeriv_eq_zero_iff_foldPoly hv).mp hψ'
  by_cases hle : v ≤ v₀
  · exact Or.inl ((mprFoldPoly_strictAntiOn_Iic (c_r := c_r) hΔ hJ).injOn hle hv_minus_lt.le
      (hpv.trans hp_minus.symm))
  · push Not at hle
    exact Or.inr ((mprFoldPoly_strictMonoOn_Ici (c_r := c_r) hΔ hJ).injOn hle.le hv_plus_gt.le
      (hpv.trans hp_plus.symm))

private lemma fold_straddles_minimizer {c_r Δ J v_minus v_plus : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0) :
    v_minus < mprFoldMinimizer Δ J ∧ mprFoldMinimizer Δ J < v_plus := by
  have hp_minus := (mprPsiDeriv_eq_zero_iff_foldPoly (lt_trans hlt hplus_neg).ne).mp hminus
  have hp_plus := (mprPsiDeriv_eq_zero_iff_foldPoly hplus_neg.ne).mp hplus
  constructor
  · by_contra hge; push Not at hge
    linarith [(mprFoldPoly_strictMonoOn_Ici (c_r := c_r) hΔ hJ) hge (le_trans hge hlt.le) hlt]
  · by_contra hle; push Not at hle
    linarith [(mprFoldPoly_strictAntiOn_Iic (c_r := c_r) hΔ hJ) (le_trans hlt.le hle) hle hlt]

/-- Stability sign profile of `ψ'(v)` on the three sheets of `S_0` (`ade_excitability.tex`,
lines 689–693): `ψ'(v) < 0` on the attracting lower (`v < v_-`) and upper (`v_+ < v < 0`)
sheets, and `ψ'(v) > 0` on the repelling middle sheet (`v_- < v < v_+`). -/
theorem mprPsiDeriv_sheet_signs {c_r Δ J v_minus v_plus : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0) :
    (∀ v : ℝ, v < v_minus → mprPsiDeriv c_r Δ J v < 0) ∧
    (∀ v : ℝ, v_minus < v → v < v_plus → 0 < mprPsiDeriv c_r Δ J v) ∧
    (∀ v : ℝ, v_plus < v → v < 0 → mprPsiDeriv c_r Δ J v < 0) := by
  obtain ⟨hmin_lt, hlt_plus⟩ := fold_straddles_minimizer hΔ hJ hlt hplus_neg hminus hplus
  have hp_minus := (mprPsiDeriv_eq_zero_iff_foldPoly (lt_trans hlt hplus_neg).ne).mp hminus
  have hp_plus := (mprPsiDeriv_eq_zero_iff_foldPoly hplus_neg.ne).mp hplus
  refine ⟨fun v hv ↦ ?_, fun v hv1 hv2 ↦ ?_, fun v hv1 hv2 ↦ ?_⟩
  · have hv_neg : v < 0 := lt_trans hv (lt_trans hlt hplus_neg)
    have hanti := mprFoldPoly_strictAntiOn_Iic (c_r := c_r) hΔ hJ
      (lt_trans hv hmin_lt).le hmin_lt.le hv
    rw [mprPsiDeriv_eq_foldPoly_div hv_neg.ne]
    exact div_neg_of_pos_of_neg (by linarith) (Odd.pow_neg (by decide) hv_neg)
  · have hv_neg : v < 0 := lt_trans hv2 hplus_neg
    have hp_neg : mprFoldPoly c_r Δ J v < 0 := by
      by_cases hle : v ≤ mprFoldMinimizer Δ J
      · linarith [mprFoldPoly_strictAntiOn_Iic (c_r := c_r) hΔ hJ hmin_lt.le hle hv1]
      · push Not at hle
        linarith [mprFoldPoly_strictMonoOn_Ici (c_r := c_r) hΔ hJ hle.le hlt_plus.le hv2]
    rw [mprPsiDeriv_eq_foldPoly_div hv_neg.ne]
    exact div_pos_of_neg_of_neg hp_neg (Odd.pow_neg (by decide) hv_neg)
  · have hmono := mprFoldPoly_strictMonoOn_Ici (c_r := c_r) hΔ hJ hlt_plus.le
      (le_trans hlt_plus.le hv1.le) hv1
    rw [mprPsiDeriv_eq_foldPoly_div hv2.ne]
    exact div_neg_of_pos_of_neg (by linarith) (Odd.pow_neg (by decide) hv2)

/-- Second-derivative curvature signs at the two folds: `ψ''(v_-) > 0` and `ψ''(v_+) < 0`. -/
theorem mprPsiSecondDeriv_fold_signs {c_r Δ J v_minus v_plus : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0) :
    0 < mprPsiSecondDeriv c_r Δ J v_minus ∧ mprPsiSecondDeriv c_r Δ J v_plus < 0 := by
  obtain ⟨hmin_lt, hlt_plus⟩ := fold_straddles_minimizer hΔ hJ hlt hplus_neg hminus hplus
  set v₀ := mprFoldMinimizer Δ J
  have ha := mprFoldMinimizer_linear_coeff hΔ hJ
  have hv_minus_neg : v_minus < 0 := lt_trans hlt hplus_neg
  constructor
  · rw [mprPsiSecondDeriv_at_fold hv_minus_neg.ne hminus, ha]
    have hfac := sq_add_mul_add_sq_pos_of_ne hmin_lt.ne
    have hnum : 8 * v_minus ^ 3 + -8 * v₀ ^ 3 < 0 := by
      rw [show 8 * v_minus ^ 3 + -8 * v₀ ^ 3 =
        8 * (v_minus - v₀) * (v_minus ^ 2 + v_minus * v₀ + v₀ ^ 2) by ring]; nlinarith
    exact div_pos_of_neg_of_neg hnum (Odd.pow_neg (by decide) hv_minus_neg)
  · rw [mprPsiSecondDeriv_at_fold hplus_neg.ne hplus, ha]
    have hfac := sq_add_mul_add_sq_pos_of_ne hlt_plus.ne'
    have hnum : 0 < 8 * v_plus ^ 3 + -8 * v₀ ^ 3 := by
      rw [show 8 * v_plus ^ 3 + -8 * v₀ ^ 3 =
        8 * (v_plus - v₀) * (v_plus ^ 2 + v_plus * v₀ + v₀ ^ 2) by ring]; nlinarith
    exact div_neg_of_pos_of_neg hnum (Odd.pow_neg (by decide) hplus_neg)

/-- Ordering of fold thresholds `η_+ := -ψ(v_+)` and `η_- := -ψ(v_-)`: `η_+ < η_- < 0`
(`ade_excitability.tex`, lines 522–523, 830). -/
theorem fold_thresholds_ordered_neg {c_r Δ J v_minus v_plus : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0) :
    -mprPsi c_r Δ J v_plus < -mprPsi c_r Δ J v_minus ∧ -mprPsi c_r Δ J v_minus < 0 := by
  have hv_minus_neg : v_minus < 0 := lt_trans hlt hplus_neg
  have hv_minus_ne : v_minus ≠ 0 := hv_minus_neg.ne
  have hψ_minus_pos : 0 < mprPsi c_r Δ J v_minus := by
    rw [mprPsi_at_fold hv_minus_ne hminus]
    have h1 : 0 < 2 * v_minus ^ 2 := by positivity
    have h2 : J * Δ / (4 * Real.pi * v_minus) < 0 :=
      div_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (by positivity [Real.pi_pos]) hv_minus_neg)
    linarith
  have hsheet := (mprPsiDeriv_sheet_signs hΔ hJ hlt hplus_neg hminus hplus).2.1
  have hcont : ContinuousOn (mprPsi c_r Δ J) (Set.Icc v_minus v_plus) := fun v hv ↦
    (hasDerivAt_mprPsi (lt_of_le_of_lt hv.2 hplus_neg).ne).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (mprPsi c_r Δ J) (Set.Icc v_minus v_plus) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc v_minus v_plus) hcont fun v hv ↦ ?_
    rw [interior_Icc] at hv
    rw [deriv_mprPsi_eq (lt_trans hv.2 hplus_neg).ne]
    exact hsheet v hv.1 hv.2
  have hψ_lt := hmono ⟨le_refl _, hlt.le⟩ ⟨hlt.le, le_refl _⟩ hlt
  exact ⟨by linarith, by linarith⟩

/-! ### Reduced slow ODE and DRS time-reparametrization -/

/-- Differentiating `K(τ) + ψ(v(τ)) = 0` along any differentiable solution of `eq:slowsub` on an
open time set `S` yields a solution of the differentiated reduced ODE `eq:slowSubs`
(`ade_excitability.tex`, lines 707–715). -/
theorem reducedSlowODE_of_DAE {c_r Δ J ηBar : ℝ} {v K Q : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hdae : IsReducedSlowDAESol c_r Δ J ηBar v K Q S)
    (hv_diff : ∀ τ ∈ S, DifferentiableAt ℝ v τ) (hv_ne : ∀ τ ∈ S, v τ ≠ 0) :
    IsReducedSlowODESol c_r Δ J ηBar v Q S := by
  rw [isReducedSlowDAESol_iff] at hdae
  rw [isReducedSlowODESol_iff]
  intro τ hτ
  obtain ⟨hvτ_ne, h0, hdK, hdQ⟩ := hdae τ hτ
  refine ⟨hvτ_ne, deriv v τ, (hv_diff τ hτ).hasDerivAt, ?_, ?_⟩
  · have hd_psi : HasDerivAt (mprPsi c_r Δ J) (deriv (mprPsi c_r Δ J) (v τ)) (v τ) := by
      rw [deriv_mprPsi_eq (hv_ne τ hτ)]; exact hasDerivAt_mprPsi (hv_ne τ hτ)
    have hd_sum := hdK.add (hd_psi.comp τ (hv_diff τ hτ).hasDerivAt)
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[nhds τ] fun u ↦ K u + mprPsi c_r Δ J (v u) := by
      filter_upwards [hS.mem_nhds hτ] with u hu; exact (hdae u hu).2.1.symm
    linarith [(hd_sum.congr_of_eventuallyEq hev).unique (hasDerivAt_const τ (0 : ℝ))]
  · convert hdQ using 1; linarith

/-- Time-reparametrization equivalence (`ade_excitability.tex`, lines 746–759): if `(v_drs, Q_drs)`
solves the desingularised reduced system (`eq:DRS`) on `ℝ` and `σ` satisfies
`dσ/dt = (-ψ'(v_drs(σ(t))))⁻¹` on `S`, then `(v_drs ∘ σ, Q_drs ∘ σ)` solves `eq:slowSubs`. -/
theorem reducedSlowODE_of_desingularised {c_r Δ J ηBar : ℝ}
    {v_drs Q_drs σ : ℝ → ℝ} {S : Set ℝ}
    (hdrs : IsDesingularisedReducedSol c_r Δ J ηBar v_drs Q_drs Set.univ)
    (hv_ne : ∀ t ∈ S, v_drs (σ t) ≠ 0)
    (hψ' : ∀ t ∈ S, mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0)
    (hσ : ∀ t ∈ S, HasDerivAt σ ((-mprPsiDeriv c_r Δ J (v_drs (σ t)))⁻¹) t) :
    IsReducedSlowODESol c_r Δ J ηBar (v_drs ∘ σ) (Q_drs ∘ σ) S := by
  rw [isDesingularisedReducedSol_iff] at hdrs
  rw [isReducedSlowODESol_iff]
  intro t ht
  obtain ⟨_, hdv_drs, hdQ_drs⟩ := hdrs (σ t) trivial
  have hderiv_eq := deriv_mprPsi_eq (c_r := c_r) (Δ := Δ) (J := J) (hv_ne t ht)
  refine ⟨hv_ne t ht, Q_drs (σ t) * (-mprPsiDeriv c_r Δ J (v_drs (σ t)))⁻¹,
    hdv_drs.comp t (hσ t ht), ?_, ?_⟩
  · simp only [Function.comp_apply, hderiv_eq]
    field_simp [hψ' t ht]; exact mul_div_cancel_left₀ _ (hψ' t ht)
  · convert hdQ_drs.comp t (hσ t ht) using 1
    simp only [Function.comp_apply, hderiv_eq]
    field_simp [hψ' t ht]; exact (mul_div_cancel_right₀ _ (hψ' t ht)).symm

/-- Inverse-time formulation of `reducedSlowODE_of_desingularised`: given forward slow-time map
`τ` with `dτ/dσ = -ψ'(v_drs(σ))` and local left inverse `σ` (`τ (σ u) = u` near `t`, continuous
at `t`), `(v_drs ∘ σ, Q_drs ∘ σ)` solves `eq:slowSubs` on `S`. -/
theorem reducedSlowODE_of_desingularised_inv {c_r Δ J ηBar : ℝ}
    {v_drs Q_drs τ σ : ℝ → ℝ} {S : Set ℝ}
    (hdrs : IsDesingularisedReducedSol c_r Δ J ηBar v_drs Q_drs Set.univ)
    (hv_ne : ∀ t ∈ S, v_drs (σ t) ≠ 0)
    (hψ' : ∀ t ∈ S, mprPsiDeriv c_r Δ J (v_drs (σ t)) ≠ 0)
    (hτ : ∀ t ∈ S, HasDerivAt τ (-mprPsiDeriv c_r Δ J (v_drs (σ t))) (σ t))
    (hσ_cont : ∀ t ∈ S, ContinuousAt σ t)
    (hinv : ∀ t ∈ S, ∀ᶠ u in nhds t, τ (σ u) = u) :
    IsReducedSlowODESol c_r Δ J ηBar (v_drs ∘ σ) (Q_drs ∘ σ) S :=
  reducedSlowODE_of_desingularised hdrs hv_ne hψ' fun t ht ↦
    (hτ t ht).of_local_left_inverse (hσ_cont t ht) (neg_ne_zero.mpr (hψ' t ht)) (hinv t ht)

/-- Time orientation under the desingularising rescaling `dτ/dt = -ψ'(v)` (`ade_excitability.tex`,
footnote 2, lines 748–753): orientation is preserved (`dτ/dt > 0`) on the attracting sheets
(`ψ'(v) < 0`) and reversed (`dτ/dt < 0`) on the repelling sheet (`ψ'(v) > 0`). -/
theorem drs_time_orientation_iff {c_r Δ J v : ℝ} :
    (0 < -mprPsiDeriv c_r Δ J v ↔ mprPsiDeriv c_r Δ J v < 0) ∧
    (-mprPsiDeriv c_r Δ J v < 0 ↔ 0 < mprPsiDeriv c_r Δ J v) :=
  ⟨neg_pos, neg_lt_zero⟩

/-! ### Equilibria of DRS, Jacobian linearization, and folded singularities -/

/-- Constant equilibrium characterization for `eq:DRS` (`ade_excitability.tex`, lines 761–764):
`(v_*, Q_*)` is an equilibrium of `IsDesingularisedReducedSol` iff `v_* ≠ 0`, `Q_* = 0`, and
either `ψ'(v_*) = 0` (folded singularity) or `ηBar + ψ(v_*) = 0` (ordinary equilibrium). -/
theorem drsEquilibrium_iff (c_r Δ J ηBar v_star Q_star : ℝ) :
    IsDesingularisedReducedSol c_r Δ J ηBar (fun _ ↦ v_star) (fun _ ↦ Q_star) Set.univ ↔
      v_star ≠ 0 ∧ Q_star = 0 ∧
        (mprPsiDeriv c_r Δ J v_star = 0 ∨ ηBar + mprPsi c_r Δ J v_star = 0) := by
  rw [isDesingularisedReducedSol_iff]
  constructor
  · intro h
    obtain ⟨hv, hdv, hdQ⟩ := h 0 trivial
    have hQ := hdv.unique (hasDerivAt_const 0 v_star)
    have hprod := hdQ.unique (hasDerivAt_const 0 Q_star)
    rw [deriv_mprPsi_eq hv, neg_mul, neg_eq_zero, mul_eq_zero] at hprod
    exact ⟨hv, hQ, hprod⟩
  · rintro ⟨hv, rfl, hprod⟩ σ _
    refine ⟨hv, hasDerivAt_const σ v_star, ?_⟩
    have hzero : -deriv (mprPsi c_r Δ J) v_star * (ηBar + mprPsi c_r Δ J v_star) = 0 := by
      rw [deriv_mprPsi_eq hv, neg_mul, neg_eq_zero, mul_eq_zero]
      exact hprod
    rw [hzero]
    exact hasDerivAt_const σ (0 : ℝ)

/-- Jacobian matrix of the desingularised reduced system (`eq:DRS`, lines 754–759) at a folded
singularity `(v_*, 0)` where `ψ'(v_*) = 0`. -/
@[expose] def drsJacobian (c_r Δ J ηBar v_star : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star)
    | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Unfolding lemma for `drsJacobian`. -/
theorem drsJacobian_def (c_r Δ J ηBar v_star : ℝ) :
    drsJacobian c_r Δ J ηBar v_star = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => -mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star)
      | ⟨1, _⟩, ⟨1, _⟩ => 0 :=
  rfl

/-- Evaluation lemma for `drsJacobian`. -/
@[simp]
theorem drsJacobian_apply (c_r Δ J ηBar v_star : ℝ) (i j : Fin 2) :
    drsJacobian c_r Δ J ηBar v_star i j = match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => -mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star)
      | ⟨1, _⟩, ⟨1, _⟩ => 0 :=
  rfl

/-- Derivative of the desingularised `Q`-component `-deriv ψ(v) * (ηBar + ψ(v))` at a folded
singularity `v_star ≠ 0` where `ψ'(v_star) = 0`, matching `drsJacobian c_r Δ J ηBar v_star 1 0`. -/
theorem hasDerivAt_drs_rhs {c_r Δ J ηBar v_star : ℝ}
    (hv : v_star ≠ 0) (hfold : mprPsiDeriv c_r Δ J v_star = 0) :
    HasDerivAt
      (fun v ↦ -(deriv (mprPsi c_r Δ J) v) * (ηBar + mprPsi c_r Δ J v))
      (drsJacobian c_r Δ J ηBar v_star 1 0) v_star := by
  have hd_eq : (fun v ↦ -(deriv (mprPsi c_r Δ J) v) * (ηBar + mprPsi c_r Δ J v)) =ᶠ[nhds v_star]
      (fun v ↦ -mprPsiDeriv c_r Δ J v * (ηBar + mprPsi c_r Δ J v)) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with v hv_ne
    rw [deriv_mprPsi_eq hv_ne]
  have hd1 := (hasDerivAt_mprPsiDeriv (c_r := c_r) (Δ := Δ) (J := J) hv).neg
  have hd2 := (hasDerivAt_mprPsi (c_r := c_r) (Δ := Δ) (J := J) hv).const_add ηBar
  have hmul : HasDerivAt (fun v ↦ -mprPsiDeriv c_r Δ J v * (ηBar + mprPsi c_r Δ J v))
      (drsJacobian c_r Δ J ηBar v_star 1 0) v_star :=
    (hd1.mul hd2).congr_deriv (by rw [hfold, drsJacobian_apply]; dsimp only; ring)
  exact hmul.congr_of_eventuallyEq hd_eq

/-- Fréchet derivative of the full `eq:DRS` vector field
`p ↦ (p.2, -(deriv ψ p.1) * (ηBar + ψ p.1))` at a fold equilibrium `(v_star, 0)` equals the
linear map represented by `drsJacobian c_r Δ J ηBar v_star`. -/
theorem hasFDerivAt_drsVectorField {c_r Δ J ηBar v_star : ℝ}
    (hv : v_star ≠ 0) (hfold : mprPsiDeriv c_r Δ J v_star = 0) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ (p.2, -(deriv (mprPsi c_r Δ J) p.1) * (ηBar + mprPsi c_r Δ J p.1)))
      (ContinuousLinearMap.prod
        (drsJacobian c_r Δ J ηBar v_star 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          drsJacobian c_r Δ J ηBar v_star 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (drsJacobian c_r Δ J ηBar v_star 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          drsJacobian c_r Δ J ηBar v_star 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (v_star, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2)
      (drsJacobian c_r Δ J ηBar v_star 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        drsJacobian c_r Δ J ηBar v_star 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (v_star, 0) :=
    (hasFDerivAt_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (v_star, 0)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [drsJacobian_apply])
  have h2_raw : HasFDerivAt
      (fun p : ℝ × ℝ ↦ -(deriv (mprPsi c_r Δ J) p.1) * (ηBar + mprPsi c_r Δ J p.1))
      (ContinuousLinearMap.toSpanSingleton ℝ (drsJacobian c_r Δ J ηBar v_star 1 0) ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ) (v_star, 0) := by
    change HasFDerivAt ((fun v ↦ -(deriv (mprPsi c_r Δ J) v) * (ηBar + mprPsi c_r Δ J v)) ∘
        Prod.fst) _ (v_star, 0)
    exact (hasDerivAt_drs_rhs (c_r := c_r) (Δ := Δ) (J := J) (ηBar := ηBar) hv
      hfold).hasFDerivAt.comp (v_star, (0 : ℝ)) hasFDerivAt_fst
  have h2 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ -(deriv (mprPsi c_r Δ J) p.1) * (ηBar + mprPsi c_r Δ J p.1))
      (drsJacobian c_r Δ J ηBar v_star 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        drsJacobian c_r Δ J ηBar v_star 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (v_star, 0) :=
    h2_raw.congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [drsJacobian_apply, mul_comm])
  exact h1.prodMk h2

/-- Determinant of `drsJacobian` at `(v_*, 0)`: `det J = ψ''(v_*) * (ηBar + ψ(v_*))`. -/
theorem drsJacobian_det (c_r Δ J ηBar v_star : ℝ) :
    (drsJacobian c_r Δ J ηBar v_star).det =
      mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star) := by
  rw [Matrix.det_fin_two]; simp only [drsJacobian_apply]; ring

/-- Trace of `drsJacobian` vanishes (`tr J = 0`, Hamiltonian-like linearization). -/
theorem drsJacobian_trace (c_r Δ J ηBar v_star : ℝ) :
    Matrix.trace (drsJacobian c_r Δ J ηBar v_star) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Characteristic equation `det(J - λ I) = 0 ↔ λ^2 = -ψ''(v_*) * (ηBar + ψ(v_*))`
(`ade_excitability.tex`, line 775). -/
theorem drsJacobian_eigenvalue_sq (c_r Δ J ηBar v_star lam : ℝ) :
    Matrix.det (drsJacobian c_r Δ J ηBar v_star - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ↔
      lam ^ 2 = -mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, drsJacobian_apply,
    Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_one, mul_zero]
  constructor <;> intro h <;> linarith [show (0 - lam) * (0 - lam) -
    1 * (-mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star) - 0) =
    lam ^ 2 + mprPsiSecondDeriv c_r Δ J v_star * (ηBar + mprPsi c_r Δ J v_star) by ring]

/-- Folded-saddle singularity predicate (`ade_excitability.tex`, line 778): `v_* ≠ 0`,
`ψ'(v_*) = 0`, and `det J(v_*) < 0` (two real eigenvalues of opposite sign). -/
def IsFoldedSaddle (c_r Δ J ηBar v_star : ℝ) : Prop :=
  v_star ≠ 0 ∧ mprPsiDeriv c_r Δ J v_star = 0 ∧ (drsJacobian c_r Δ J ηBar v_star).det < 0

/-- Unfolding lemma for `IsFoldedSaddle`. -/
theorem isFoldedSaddle_iff (c_r Δ J ηBar v_star : ℝ) :
    IsFoldedSaddle c_r Δ J ηBar v_star ↔
      v_star ≠ 0 ∧ mprPsiDeriv c_r Δ J v_star = 0 ∧ (drsJacobian c_r Δ J ηBar v_star).det < 0 :=
  Iff.rfl

/-- Folded-center singularity predicate (`ade_excitability.tex`, line 778): `v_* ≠ 0`,
`ψ'(v_*) = 0`, and `0 < det J(v_*)` (purely imaginary conjugate eigenvalues). -/
def IsFoldedCenter (c_r Δ J ηBar v_star : ℝ) : Prop :=
  v_star ≠ 0 ∧ mprPsiDeriv c_r Δ J v_star = 0 ∧ 0 < (drsJacobian c_r Δ J ηBar v_star).det

/-- Unfolding lemma for `IsFoldedCenter`. -/
theorem isFoldedCenter_iff (c_r Δ J ηBar v_star : ℝ) :
    IsFoldedCenter c_r Δ J ηBar v_star ↔
      v_star ≠ 0 ∧ mprPsiDeriv c_r Δ J v_star = 0 ∧ 0 < (drsJacobian c_r Δ J ηBar v_star).det :=
  Iff.rfl

/-- Bistable regime (`η_+ < ηBar < η_-`, `ade_excitability.tex`, lines 788–792): both `v_+` and
`v_-` are folded saddles. -/
theorem folded_singularity_classification_bistable {c_r Δ J ηBar v_minus v_plus : ℝ}
    (hΔ : 0 < Δ) (hJ : 0 < J) (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0)
    (hbistable : -mprPsi c_r Δ J v_plus < ηBar ∧ ηBar < -mprPsi c_r Δ J v_minus) :
    IsFoldedSaddle c_r Δ J ηBar v_plus ∧ IsFoldedSaddle c_r Δ J ηBar v_minus := by
  obtain ⟨hψ''_minus, hψ''_plus⟩ :=
    mprPsiSecondDeriv_fold_signs hΔ hJ hlt hplus_neg hminus hplus
  refine ⟨⟨hplus_neg.ne, hplus, ?_⟩, ⟨(lt_trans hlt hplus_neg).ne, hminus, ?_⟩⟩
  · rw [drsJacobian_det]; exact mul_neg_of_neg_of_pos hψ''_plus (by linarith [hbistable.1])
  · rw [drsJacobian_det]; exact mul_neg_of_pos_of_neg hψ''_minus (by linarith [hbistable.2])

/-- Tonic regime (`0 < ηBar`, `ade_excitability.tex`, lines 792–795): `v_+` is a folded saddle and
`v_-` is a folded center. -/
theorem folded_singularity_classification_tonic {c_r Δ J ηBar v_minus v_plus : ℝ}
    (hΔ : 0 < Δ) (hJ : 0 < J) (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0)
    (htonic : 0 < ηBar) :
    IsFoldedSaddle c_r Δ J ηBar v_plus ∧ IsFoldedCenter c_r Δ J ηBar v_minus := by
  obtain ⟨hψ''_minus, hψ''_plus⟩ :=
    mprPsiSecondDeriv_fold_signs hΔ hJ hlt hplus_neg hminus hplus
  obtain ⟨hη_lt, _⟩ := fold_thresholds_ordered_neg hΔ hJ hlt hplus_neg hminus hplus
  refine ⟨⟨hplus_neg.ne, hplus, ?_⟩, ⟨(lt_trans hlt hplus_neg).ne, hminus, ?_⟩⟩
  · rw [drsJacobian_det]; exact mul_neg_of_neg_of_pos hψ''_plus (by linarith)
  · rw [drsJacobian_det]; exact mul_pos hψ''_minus (by linarith)

/-- Four-regime folded-singularity classification (`ade_excitability.tex`, lines 829–874) across
Regions `I` (`ηBar < η_+`), `II` (`η_+ < ηBar < η_0`), `III` (`η_0 < ηBar < η_-`), and `IV`
(`η_- < ηBar`), where `η_0 = (η_+ + η_-) / 2`. -/
theorem folded_singularity_four_regimes {c_r Δ J ηBar v_minus v_plus : ℝ}
    (hΔ : 0 < Δ) (hJ : 0 < J) (hlt : v_minus < v_plus) (hplus_neg : v_plus < 0)
    (hminus : mprPsiDeriv c_r Δ J v_minus = 0) (hplus : mprPsiDeriv c_r Δ J v_plus = 0) :
    let η_plus := -mprPsi c_r Δ J v_plus
    let η_minus := -mprPsi c_r Δ J v_minus
    let η_0 := (η_plus + η_minus) / 2
    (ηBar < η_plus → IsFoldedCenter c_r Δ J ηBar v_plus ∧ IsFoldedSaddle c_r Δ J ηBar v_minus) ∧
    (η_plus < ηBar ∧ ηBar < η_0 →
      IsFoldedSaddle c_r Δ J ηBar v_plus ∧ IsFoldedSaddle c_r Δ J ηBar v_minus) ∧
    (η_0 < ηBar ∧ ηBar < η_minus →
      IsFoldedSaddle c_r Δ J ηBar v_plus ∧ IsFoldedSaddle c_r Δ J ηBar v_minus) ∧
    (η_minus < ηBar →
      IsFoldedSaddle c_r Δ J ηBar v_plus ∧ IsFoldedCenter c_r Δ J ηBar v_minus) := by
  intro η_plus η_minus η_0
  obtain ⟨hψ''_minus, hψ''_plus⟩ :=
    mprPsiSecondDeriv_fold_signs hΔ hJ hlt hplus_neg hminus hplus
  obtain ⟨hη_lt, _⟩ := fold_thresholds_ordered_neg hΔ hJ hlt hplus_neg hminus hplus
  have hv_minus_ne := (lt_trans hlt hplus_neg).ne
  have hη0_gt : η_plus < η_0 := by dsimp only [η_0]; linarith
  have hη0_lt : η_0 < η_minus := by dsimp only [η_0]; linarith
  refine ⟨fun hI ↦ ⟨⟨hplus_neg.ne, hplus, ?_⟩, ⟨hv_minus_ne, hminus, ?_⟩⟩,
    fun hII ↦ folded_singularity_classification_bistable hΔ hJ hlt hplus_neg hminus hplus
      ⟨hII.1, lt_trans hII.2 hη0_lt⟩,
    fun hIII ↦ folded_singularity_classification_bistable hΔ hJ hlt hplus_neg hminus hplus
      ⟨lt_trans hη0_gt hIII.1, hIII.2⟩,
    fun hIV ↦ ⟨⟨hplus_neg.ne, hplus, ?_⟩, ⟨hv_minus_ne, hminus, ?_⟩⟩⟩
  · rw [drsJacobian_det]
    exact mul_pos_of_neg_of_neg hψ''_plus (by dsimp only [η_plus] at hI; linarith)
  · rw [drsJacobian_det]
    exact mul_neg_of_pos_of_neg hψ''_minus (by dsimp only [η_plus, η_minus] at hI hη_lt; linarith)
  · rw [drsJacobian_det]
    exact mul_neg_of_neg_of_pos hψ''_plus (by dsimp only [η_plus, η_minus] at hIV hη_lt; linarith)
  · rw [drsJacobian_det]
    exact mul_pos hψ''_minus (by dsimp only [η_minus] at hIV; linarith)

/-- Non-vacuity benchmark (`ade_excitability.tex`, lines 564, 784): for `Δ = 1, J = 15`, both
`c_r = π^2` (canonical MPR scaling) and `c_r = π` (printed `eq:PsiDef` scaling) satisfy the
two-fold condition `1024 * c_r^3 * Δ^2 < 27 * π^2 * J^4`. -/
theorem paper_benchmark_params_two_folds :
    1024 * (Real.pi ^ 2) ^ 3 * (1 : ℝ) ^ 2 < 27 * Real.pi ^ 2 * (15 : ℝ) ^ 4 ∧
    1024 * (Real.pi) ^ 3 * (1 : ℝ) ^ 2 < 27 * Real.pi ^ 2 * (15 : ℝ) ^ 4 := by
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
  have hpi2_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  have hpi4_lt : Real.pi ^ 4 < 256 := by nlinarith [sq_nonneg Real.pi]
  constructor
  · rw [show 1024 * (Real.pi ^ 2) ^ 3 * (1 : ℝ) ^ 2 = (1024 * Real.pi ^ 4) * Real.pi ^ 2 by ring,
      show 27 * Real.pi ^ 2 * (15 : ℝ) ^ 4 = 1366875 * Real.pi ^ 2 by ring]
    nlinarith
  · rw [show 1024 * (Real.pi) ^ 3 * (1 : ℝ) ^ 2 = (1024 * Real.pi) * Real.pi ^ 2 by ring,
      show 27 * Real.pi ^ 2 * (15 : ℝ) ^ 4 = 1366875 * Real.pi ^ 2 by ring]
    nlinarith

/-- Non-vacuity witness for `Δ = 1, J = 15, c_r = π^2`: two folds `v_- < v_+ < 0` exist with
`η_+ < η_- < 0`, both folds are folded saddles at the midpoint `ηBar = (η_+ + η_-) / 2`, and
`v_+` is a folded saddle while `v_-` is a folded center in the tonic regime `ηBar = 5`. -/
theorem paper_benchmark_folded_singularities :
    ∃ v_minus v_plus : ℝ,
      v_minus < v_plus ∧ v_plus < 0 ∧
      -mprPsi (Real.pi ^ 2) 1 15 v_plus < -mprPsi (Real.pi ^ 2) 1 15 v_minus ∧
      -mprPsi (Real.pi ^ 2) 1 15 v_minus < 0 ∧
      (let η_mid := (-mprPsi (Real.pi ^ 2) 1 15 v_plus - mprPsi (Real.pi ^ 2) 1 15 v_minus) / 2
       IsFoldedSaddle (Real.pi ^ 2) 1 15 η_mid v_plus ∧
       IsFoldedSaddle (Real.pi ^ 2) 1 15 η_mid v_minus) ∧
      (IsFoldedSaddle (Real.pi ^ 2) 1 15 5 v_plus ∧
       IsFoldedCenter (Real.pi ^ 2) 1 15 5 v_minus) := by
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
  obtain ⟨v_minus, v_plus, hlt, hplus_neg, hminus, hplus, _⟩ :=
    exists_two_folds_of_large_coupling hpi2_pos one_pos (by norm_num)
      paper_benchmark_params_two_folds.1
  obtain ⟨hη_lt, hη_neg⟩ :=
    fold_thresholds_ordered_neg one_pos (by norm_num) hlt hplus_neg hminus hplus
  refine ⟨v_minus, v_plus, hlt, hplus_neg, hη_lt, hη_neg, ?_, ?_⟩
  · exact folded_singularity_classification_bistable one_pos (by norm_num) hlt hplus_neg
      hminus hplus ⟨by linarith, by linarith⟩
  · exact folded_singularity_classification_tonic one_pos (by norm_num) hlt hplus_neg
      hminus hplus (by norm_num)

end

end

end Papers.arxiv_2203_08634
