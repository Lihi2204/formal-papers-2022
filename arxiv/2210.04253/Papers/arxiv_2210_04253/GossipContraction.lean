module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import PaperLib.Probability.MarkovChain.FiniteMixing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Gossip Matrix Contraction and Discrete Lyapunov Norms

Algebraic and spectral foundations for the distributed gossip matrix `P` in Dolhare–Borkar,
*A Concentration Bound for Distributed Stochastic Approximation* (`arXiv:2210.04253v1`, Section 2):

1. Stationary projection `Π = 1 * πᵀ` and centered gossip matrix `Q = P - Π` for a primitive
   stochastic matrix `P`, together with orthogonality (`Q * Π = 0`, `Π * Q = 0`) and Schur
   stability (`Q.IsSchurStable`).
2. Unique positive-definite discrete Lyapunov solution `H = steinSeries Q 1` satisfying
   `Qᵀ * H * Q - H = -1`, `H *ᵥ 1 = 1`, `H - 1 ≥ 0`, and spectral condition ratio
   `Λ(H) = λ_max(H) / λ_min(H) = λ_max(H)`.
3. Vector and matrix `H`-norms (`vecHNorm`, `matHNorm`), induced `H`-operator norm (`matHOpNorm`),
   Frobenius / entrywise equivalence bounds, `π`-averaging contraction, and the `H`-contraction
   theorem (`exists_contraction_factor`, repairing Lemma `\ref{contraction}` for `Q = 0`).

## Main declarations

* `stationaryDist`, `stationaryProj`, `gossipResidual`
* `gossipResidual_isSchurStable`, `lyapunovH`, `lyapunovH_posDef`, `lyapunovH_stein`,
  `lyapunovH_sub_one_posSemidef`
* `vecHNorm`, `matHNorm`, `lyapunovMaxEig`, `lyapunovMinEig`, `lyapunovCondRatio`,
  `matHOpNorm`, `gossipContractionFactor`,
  `matHOpNorm_gossipResidual_le_gossipContractionFactor`, `exists_contraction_factor`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Section 2 (lines 80–110):
  - Equations `\eqref{Lia}`: `lyapunovH_stein`.
  - Lemma `\ref{contraction}`: `exists_contraction_factor`.

## Formalization Notes

* Irreducibility (`Matrix.IsIrreducible`) is strengthened to primitivity (`Matrix.IsPrimitive`) so
  `Q = P - Π` is Schur stable and `\eqref{Lia}` admits a positive-definite solution.
* The Loewner comparison `H > I` is stated as `(H - 1).PosSemidef` since `H *ᵥ 1 = 1`.
* Lemma `\ref{contraction}` chooses `α ∈ (0, 1)` strictly positive even when `Q = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

section StationaryAndLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Unique stationary distribution `π : ι → ℝ` of a primitive stochastic matrix `P`. -/
def stationaryDist {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : ι → ℝ :=
  (hPrim.isIrreducible.isUnichain hStoch).stationary

/-- Definitional unfolding of `stationaryDist`. -/
theorem stationaryDist_def {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    stationaryDist hStoch hPrim = (hPrim.isIrreducible.isUnichain hStoch).stationary := rfl

/-- `stationaryDist` is a probability distribution on `ι`. -/
theorem isProbDist_stationaryDist {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : IsProbDist (stationaryDist hStoch hPrim) :=
  (hPrim.isIrreducible.isUnichain hStoch).isProbDist_stationary

/-- `stationaryDist` is stationary for `P`. -/
theorem isStationaryMeasure_stationaryDist {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : IsStationaryMeasure P (stationaryDist hStoch hPrim) :=
  (hPrim.isIrreducible.isUnichain hStoch).isStationaryMeasure_stationary

/-- Rank-one stationary projection matrix `Π = 1 * πᵀ` with rows equal to `π`. -/
def stationaryProj {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : Matrix ι ι ℝ :=
  (hPrim.isIrreducible.isUnichain hStoch).stationaryMatrix

/-- Definitional unfolding of `stationaryProj`. -/
theorem stationaryProj_def {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    stationaryProj hStoch hPrim = (hPrim.isIrreducible.isUnichain hStoch).stationaryMatrix := rfl

@[simp] theorem stationaryProj_apply {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (i j : ι) :
    stationaryProj hStoch hPrim i j = stationaryDist hStoch hPrim j :=
  (hPrim.isIrreducible.isUnichain hStoch).stationaryMatrix_apply i j

/-- Centered gossip matrix `Q = P - Π`. -/
def gossipResidual (P : Matrix ι ι ℝ) (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : Matrix ι ι ℝ := P - stationaryProj hStoch hPrim

/-- Definitional unfolding of `gossipResidual`. -/
theorem gossipResidual_def (P : Matrix ι ι ℝ) (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    gossipResidual P hStoch hPrim = P - stationaryProj hStoch hPrim := rfl

@[simp] theorem gossipResidual_mul_stationaryProj {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    gossipResidual P hStoch hPrim * stationaryProj hStoch hPrim = 0 := by
  let hUni := hPrim.isIrreducible.isUnichain hStoch
  rw [gossipResidual_def, stationaryProj_def, sub_mul, hUni.mul_stationaryMatrix,
    hUni.stationaryMatrix_mul_self, sub_self]

@[simp] theorem stationaryProj_mul_gossipResidual {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    stationaryProj hStoch hPrim * gossipResidual P hStoch hPrim = 0 := by
  let hUni := hPrim.isIrreducible.isUnichain hStoch
  rw [gossipResidual_def, stationaryProj_def, mul_sub, hUni.stationaryMatrix_mul,
    hUni.stationaryMatrix_mul_self, sub_self]

@[simp] theorem stationaryProj_mul_stationaryProj {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    stationaryProj hStoch hPrim * stationaryProj hStoch hPrim = stationaryProj hStoch hPrim :=
  (hPrim.isIrreducible.isUnichain hStoch).stationaryMatrix_mul_self

@[simp] theorem gossipResidual_mulVec_one {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    gossipResidual P hStoch hPrim *ᵥ 1 = 0 := by
  let hUni := hPrim.isIrreducible.isUnichain hStoch
  have hP1 : P *ᵥ (1 : ι → ℝ) = 1 := by ext i; simp [mulVec, dotProduct, hStoch.row_sum i]
  rw [gossipResidual_def, stationaryProj_def, sub_mulVec, hP1,
    hUni.stationaryMatrix_mulVec_one, sub_self]

/-- Powers of `Q = P - Π` satisfy `Q ^ (k + 1) = P ^ (k + 1) - Π`. -/
theorem gossipResidual_pow_succ {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (k : ℕ) :
    gossipResidual P hStoch hPrim ^ (k + 1) = P ^ (k + 1) - stationaryProj hStoch hPrim := by
  induction k with
  | zero => simp [gossipResidual_def]
  | succ k ih =>
    have hUni := hPrim.isIrreducible.isUnichain hStoch
    have hmul : P ^ (k + 1) * stationaryProj hStoch hPrim = stationaryProj hStoch hPrim := by
      simpa only [stationaryProj_def] using hUni.pow_mul_stationaryMatrix (k + 1)
    have hmul2 : stationaryProj hStoch hPrim * P = stationaryProj hStoch hPrim := by
      simpa only [stationaryProj_def] using hUni.stationaryMatrix_mul
    rw [pow_succ, ih, gossipResidual_def, sub_mul, mul_sub, mul_sub, ← pow_succ, hmul, hmul2,
      stationaryProj_mul_stationaryProj]; abel

/-- For a primitive stochastic matrix `P`, the centered residual `Q = P - Π` is Schur stable. -/
theorem gossipResidual_isSchurStable {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : (gossipResidual P hStoch hPrim).IsSchurStable := by
  rw [isSchurStable_iff]
  have hUni := hPrim.isIrreducible.isUnichain hStoch
  have hAp : P.IsAperiodic := ((isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hPrim).2
  have hlim : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryProj hStoch hPrim)) :=
    hUni.tendsto_pow_matrix_of_isAperiodic hAp
  have hshift : Tendsto (fun k : ℕ ↦ P ^ (k + 1) - stationaryProj hStoch hPrim) atTop (𝓝 0) := by
    have h1 := (hlim.comp (tendsto_add_atTop_nat 1)).sub_const (stationaryProj hStoch hPrim)
    rw [sub_self] at h1
    exact h1.congr' (Eventually.of_forall fun k ↦ by simp [Function.comp_apply])
  exact (tendsto_add_atTop_iff_nat 1).mp
    (hshift.congr fun k ↦ (gossipResidual_pow_succ hStoch hPrim k).symm)

/-- Unique positive-definite discrete Lyapunov matrix `H = ∑' k, (Qᵀ)^k * Q^k` solving
`Qᵀ * H * Q - H = -1`. -/
def lyapunovH {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : Matrix ι ι ℝ :=
  Matrix.steinSeries (gossipResidual P hStoch hPrim) 1

/-- Definitional unfolding of `lyapunovH`. -/
theorem lyapunovH_def {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    lyapunovH hStoch hPrim = Matrix.steinSeries (gossipResidual P hStoch hPrim) 1 := rfl

/-- `lyapunovH` is positive definite. -/
theorem lyapunovH_posDef {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : (lyapunovH hStoch hPrim).PosDef :=
  (gossipResidual_isSchurStable hStoch hPrim).posDef_steinSeries PosDef.one

/-- `lyapunovH` solves the discrete Lyapunov equation `Qᵀ * H * Q - H = -1`. -/
theorem lyapunovH_stein {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    (gossipResidual P hStoch hPrim)ᵀ * lyapunovH hStoch hPrim *
      gossipResidual P hStoch hPrim - lyapunovH hStoch hPrim = -1 := by
  have hst := (gossipResidual_isSchurStable hStoch hPrim).steinLinearMap_steinSeries 1
  rw [steinLinearMap_apply, ← lyapunovH_def] at hst
  simpa only [neg_sub] using congrArg Neg.neg hst

/-- `lyapunovH` dominates the identity matrix in the Loewner order: `(H - 1).PosSemidef`. -/
theorem lyapunovH_sub_one_posSemidef {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : (lyapunovH hStoch hPrim - 1).PosSemidef :=
  (gossipResidual_isSchurStable hStoch hPrim).posSemidef_steinSeries_sub_self PosSemidef.one

/-- The all-ones vector is an eigenvector of `H` with eigenvalue `1`: `H *ᵥ 1 = 1`. -/
theorem lyapunovH_mulVec_one {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : lyapunovH hStoch hPrim *ᵥ (1 : ι → ℝ) = 1 := by
  let Q := gossipResidual P hStoch hPrim
  have hHas : HasSum (fun k : ℕ ↦ (Qᵀ ^ k) * 1 * (Q ^ k)) (lyapunovH hStoch hPrim) :=
    (gossipResidual_isSchurStable hStoch hPrim).hasSum_steinSeries 1
  let φ : Matrix ι ι ℝ →+ (ι → ℝ) :=
    { toFun := (· *ᵥ (1 : ι → ℝ)), map_zero' := zero_mulVec _, map_add' := (add_mulVec · · _) }
  have hsum_v := hHas.map φ (by fun_prop : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ (1 : ι → ℝ))
  have hterm : ∀ k : ℕ, ((Qᵀ ^ k) * 1 * (Q ^ k)) *ᵥ (1 : ι → ℝ) = if k = 0 then 1 else 0 := by
    rintro (_ | k)
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Matrix.mul_one]
      have hQk : Q ^ (k + 1) *ᵥ (1 : ι → ℝ) = 0 := by
        rw [pow_succ, ← mulVec_mulVec, gossipResidual_mulVec_one, mulVec_zero]
      rw [← mulVec_mulVec, hQk, mulVec_zero]
  have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ι → ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ι → ℝ)
  exact hsum_v.unique (hsingle.congr_fun hterm)

end StationaryAndLyapunov

section HNormCore

variable {ι κ : Type*} [Fintype ι]

/-- Vector `H`-norm `‖x‖_H = √(xᵀ H x)` on `ι → ℝ`. -/
def vecHNorm (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := √(x ⬝ᵥ (H *ᵥ x))

/-- Definitional unfolding of `vecHNorm`. -/
theorem vecHNorm_def (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    vecHNorm H x = √(x ⬝ᵥ (H *ᵥ x)) := rfl

/-- Matrix `H`-norm `‖G‖_H = √(∑ j, G_{·,j}ᵀ H G_{·,j})` on `Matrix ι κ ℝ`. -/
def matHNorm [Fintype κ] (H : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) : ℝ :=
  √(∑ j : κ, (fun i ↦ G i j) ⬝ᵥ (H *ᵥ fun i ↦ G i j))

/-- Definitional unfolding of `matHNorm`. -/
theorem matHNorm_def [Fintype κ] (H : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    matHNorm H G = √(∑ j : κ, (fun i ↦ G i j) ⬝ᵥ (H *ᵥ fun i ↦ G i j)) := rfl

/-- Vector `H`-norm is nonnegative. -/
theorem vecHNorm_nonneg (H : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ vecHNorm H x := Real.sqrt_nonneg _

/-- Matrix `H`-norm is nonnegative. -/
theorem matHNorm_nonneg [Fintype κ] (H : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) : 0 ≤ matHNorm H G :=
  Real.sqrt_nonneg _

/-- Squared vector `H`-norm for positive-semidefinite `H`. -/
theorem vecHNorm_sq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (x : ι → ℝ) :
    vecHNorm H x ^ 2 = x ⬝ᵥ (H *ᵥ x) :=
  Real.sq_sqrt (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x)

/-- Squared matrix `H`-norm as the columnwise sum of squared vector `H`-norms. -/
theorem matHNorm_sq [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (G : Matrix ι κ ℝ) :
    matHNorm H G ^ 2 = ∑ j : κ, vecHNorm H (fun i ↦ G i j) ^ 2 := by
  have hnn : 0 ≤ ∑ j : κ, (fun i ↦ G i j) ⬝ᵥ (H *ᵥ fun i ↦ G i j) :=
    Finset.sum_nonneg fun j _ ↦ by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg _
  rw [matHNorm_def, Real.sq_sqrt hnn]
  exact Finset.sum_congr rfl fun j _ ↦ (vecHNorm_sq hH (fun i ↦ G i j)).symm

/-- Cauchy–Schwarz inequality for a real positive-semidefinite matrix `H`:
`(x ⬝ᵥ (H *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (H *ᵥ x)) * (y ⬝ᵥ (H *ᵥ y))`. -/
theorem dotProduct_mulVec_sq_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (x y : ι → ℝ) :
    (x ⬝ᵥ (H *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (H *ᵥ x)) * (y ⬝ᵥ (H *ᵥ y)) := by
  have hsymm : y ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (H *ᵥ y) := by
    have h1 : Hᵀ = H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
    rw [dotProduct_mulVec, ← vecMul_transpose, h1, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ (x + t • y) ⬝ᵥ (H *ᵥ (x + t • y)) := fun t ↦ by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (x + t • y)
  have hexp : ∀ t : ℝ, (x + t • y) ⬝ᵥ (H *ᵥ (x + t • y)) =
      x ⬝ᵥ (H *ᵥ x) + 2 * t * (x ⬝ᵥ (H *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (H *ᵥ y)) := fun t ↦ by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm]
    ring
  by_cases hy0 : y ⬝ᵥ (H *ᵥ y) = 0
  · by_cases hxy : x ⬝ᵥ (H *ᵥ y) = 0
    · simp [hxy, hy0]
    · exfalso
      let t : ℝ := -(x ⬝ᵥ (H *ᵥ x) + 1) / (2 * (x ⬝ᵥ (H *ᵥ y)))
      have ht := hquad t
      rw [hexp t, hy0, mul_zero, add_zero] at ht
      have hmul : 2 * t * (x ⬝ᵥ (H *ᵥ y)) = -(x ⬝ᵥ (H *ᵥ x) + 1) := by dsimp [t]; field_simp [hxy]
      linarith
  · have hy_pos : 0 < y ⬝ᵥ (H *ᵥ y) :=
      lt_of_le_of_ne (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg y)
        (Ne.symm hy0)
    let t : ℝ := -(x ⬝ᵥ (H *ᵥ y)) / (y ⬝ᵥ (H *ᵥ y))
    have ht : 0 ≤ x ⬝ᵥ (H *ᵥ x) + 2 * t * (x ⬝ᵥ (H *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (H *ᵥ y)) := by
      rw [← hexp t]; exact hquad t
    have hmul := mul_le_mul_of_nonneg_right ht hy_pos.le
    have hident : (x ⬝ᵥ (H *ᵥ x) + 2 * t * (x ⬝ᵥ (H *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (H *ᵥ y))) *
        (y ⬝ᵥ (H *ᵥ y)) = (x ⬝ᵥ (H *ᵥ x)) * (y ⬝ᵥ (H *ᵥ y)) - (x ⬝ᵥ (H *ᵥ y)) ^ 2 := by
      dsimp [t]; field_simp [hy0]; ring
    linarith

/-- Triangle inequality for `vecHNorm`. -/
theorem vecHNorm_add_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (x y : ι → ℝ) :
    vecHNorm H (x + y) ≤ vecHNorm H x + vecHNorm H y := by
  apply le_of_sq_le_sq _ (add_nonneg (vecHNorm_nonneg H x) (vecHNorm_nonneg H y))
  have hsymm : y ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (H *ᵥ y) := by
    have h1 : Hᵀ = H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
    rw [dotProduct_mulVec, ← vecMul_transpose, h1, dotProduct_comm]
  have habs : |x ⬝ᵥ (H *ᵥ y)| ≤ vecHNorm H x * vecHNorm H y := by
    apply le_of_sq_le_sq _ (mul_nonneg (vecHNorm_nonneg H x) (vecHNorm_nonneg H y))
    rw [sq_abs, mul_pow, vecHNorm_sq hH, vecHNorm_sq hH]
    exact dotProduct_mulVec_sq_le hH x y
  have hcs : x ⬝ᵥ (H *ᵥ y) ≤ vecHNorm H x * vecHNorm H y := (le_abs_self _).trans habs
  rw [vecHNorm_sq hH, add_sq, vecHNorm_sq hH, vecHNorm_sq hH, mulVec_add, dotProduct_add,
    add_dotProduct, add_dotProduct, hsymm]
  linarith

/-- Absolute homogeneity of `vecHNorm`. -/
theorem vecHNorm_smul {H : Matrix ι ι ℝ} (_hH : H.PosSemidef) (c : ℝ) (x : ι → ℝ) :
    vecHNorm H (c • x) = |c| * vecHNorm H x := by
  rw [vecHNorm_def, vecHNorm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `matHNorm`. -/
theorem matHNorm_add_le [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (G₁ G₂ : Matrix ι κ ℝ) :
    matHNorm H (G₁ + G₂) ≤ matHNorm H G₁ + matHNorm H G₂ := by
  have hsq : matHNorm H (G₁ + G₂) ^ 2 ≤ (matHNorm H G₁ + matHNorm H G₂) ^ 2 := by
    rw [matHNorm_sq hH]
    have hcol : ∑ j : κ, vecHNorm H (fun i ↦ (G₁ + G₂) i j) ^ 2 ≤
        ∑ j : κ, (vecHNorm H (fun i ↦ G₁ i j) + vecHNorm H (fun i ↦ G₂ i j)) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (vecHNorm_nonneg _ _)
        (vecHNorm_add_le hH (fun i ↦ G₁ i j) (fun i ↦ G₂ i j)) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
      (fun j ↦ vecHNorm H (fun i ↦ G₁ i j)) (fun j ↦ vecHNorm H (fun i ↦ G₂ i j))
    have hcs_sqrt : ∑ j : κ, vecHNorm H (fun i ↦ G₁ i j) * vecHNorm H (fun i ↦ G₂ i j) ≤
        matHNorm H G₁ * matHNorm H G₂ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (matHNorm_nonneg _ _) (matHNorm_nonneg _ _))
      simpa only [mul_pow, matHNorm_sq hH] using hcs
    calc
      ∑ j : κ, vecHNorm H (fun i ↦ (G₁ + G₂) i j) ^ 2
          ≤ ∑ j : κ, (vecHNorm H (fun i ↦ G₁ i j) + vecHNorm H (fun i ↦ G₂ i j)) ^ 2 := hcol
      _ = ∑ j : κ, vecHNorm H (fun i ↦ G₁ i j) ^ 2 +
            2 * ∑ j : κ, vecHNorm H (fun i ↦ G₁ i j) * vecHNorm H (fun i ↦ G₂ i j) +
            ∑ j : κ, vecHNorm H (fun i ↦ G₂ i j) ^ 2 := by
          have hexp : ∀ j : κ,
              (vecHNorm H (fun i ↦ G₁ i j) + vecHNorm H (fun i ↦ G₂ i j)) ^ 2 =
                vecHNorm H (fun i ↦ G₁ i j) ^ 2 +
                  2 * (vecHNorm H (fun i ↦ G₁ i j) * vecHNorm H (fun i ↦ G₂ i j)) +
                  vecHNorm H (fun i ↦ G₂ i j) ^ 2 := fun j ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ matHNorm H G₁ ^ 2 + 2 * (matHNorm H G₁ * matHNorm H G₂) + matHNorm H G₂ ^ 2 := by
          rw [matHNorm_sq hH, matHNorm_sq hH]; linarith
      _ = (matHNorm H G₁ + matHNorm H G₂) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (add_nonneg (matHNorm_nonneg _ _) (matHNorm_nonneg _ _))

/-- Absolute homogeneity of `matHNorm`. -/
theorem matHNorm_smul [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (c : ℝ)
    (G : Matrix ι κ ℝ) :
    matHNorm H (c • G) = |c| * matHNorm H G := by
  have hsq : matHNorm H (c • G) ^ 2 = (|c| * matHNorm H G) ^ 2 := by
    rw [matHNorm_sq hH, mul_pow, matHNorm_sq hH, sq_abs]
    have hcol : ∀ j : κ, vecHNorm H (fun i ↦ (c • G) i j) ^ 2 =
        c ^ 2 * vecHNorm H (fun i ↦ G i j) ^ 2 := fun j ↦ by
      rw [show (fun i ↦ (c • G) i j) = c • fun i ↦ G i j from rfl,
        vecHNorm_smul hH, mul_pow, sq_abs]
    simp_rw [hcol, ← Finset.mul_sum]
  exact (sq_eq_sq₀ (matHNorm_nonneg _ _) (mul_nonneg (abs_nonneg c) (matHNorm_nonneg _ _))).mp hsq

@[simp] theorem matHNorm_zero [Fintype κ] (H : Matrix ι ι ℝ) : matHNorm H (0 : Matrix ι κ ℝ) = 0 :=
  by simp [matHNorm_def]

@[simp] theorem matHNorm_neg [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (G : Matrix ι κ ℝ) : matHNorm H (-G) = matHNorm H G := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using matHNorm_smul hH (-1) G

theorem matHNorm_sub_le [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (G₁ G₂ : Matrix ι κ ℝ) : matHNorm H (G₁ - G₂) ≤ matHNorm H G₁ + matHNorm H G₂ := by
  simpa only [sub_eq_add_neg, matHNorm_neg hH] using matHNorm_add_le hH G₁ (-G₂)

theorem matHNorm_sub_rev [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (G₁ G₂ : Matrix ι κ ℝ) : matHNorm H (G₁ - G₂) = matHNorm H (G₂ - G₁) := by
  rw [← neg_sub G₂ G₁, matHNorm_neg hH]

/-- Induced `H`-operator norm `‖A‖_H = sSup { vecHNorm H (A *ᵥ x) / vecHNorm H x | x }`. -/
def matHOpNorm (H : Matrix ι ι ℝ) (A : Matrix ι ι ℝ) : ℝ :=
  sSup (Set.range fun x : ι → ℝ ↦ vecHNorm H (A *ᵥ x) / vecHNorm H x)

/-- Definitional unfolding of `matHOpNorm`. -/
theorem matHOpNorm_def (H : Matrix ι ι ℝ) (A : Matrix ι ι ℝ) :
    matHOpNorm H A = sSup (Set.range fun x : ι → ℝ ↦ vecHNorm H (A *ᵥ x) / vecHNorm H x) := rfl

theorem matHOpNorm_nonneg (H : Matrix ι ι ℝ) (A : Matrix ι ι ℝ) : 0 ≤ matHOpNorm H A :=
  Real.sSup_nonneg <| by
    rintro _ ⟨_, rfl⟩; exact div_nonneg (vecHNorm_nonneg _ _) (vecHNorm_nonneg _ _)

theorem matHOpNorm_le (H : Matrix ι ι ℝ) {A : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ι → ℝ, vecHNorm H (A *ᵥ x) ≤ C * vecHNorm H x) : matHOpNorm H A ≤ C := by
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  by_cases hx : vecHNorm H x = 0
  · simpa [hx] using hC
  · exact (div_le_iff₀ (lt_of_le_of_ne (vecHNorm_nonneg H x) (Ne.symm hx))).mpr (h x)

end HNormCore

section SpectralAndContraction
section SpectralDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Largest eigenvalue `λ_max(H)` of a Hermitian matrix `H`. -/
def lyapunovMaxEig {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Definitional unfolding of `lyapunovMaxEig`. -/
theorem lyapunovMaxEig_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    lyapunovMaxEig hH = Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := rfl

/-- Smallest eigenvalue `λ_min(H)` of a Hermitian matrix `H`. -/
def lyapunovMinEig {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Definitional unfolding of `lyapunovMinEig`. -/
theorem lyapunovMinEig_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    lyapunovMinEig hH = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := rfl

/-- Condition number `Λ(H) = λ_max(H) / λ_min(H)`. -/
def lyapunovCondRatio {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : ℝ :=
  lyapunovMaxEig hH / lyapunovMinEig hH

/-- Definitional unfolding of `lyapunovCondRatio`. -/
theorem lyapunovCondRatio_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    lyapunovCondRatio hH = lyapunovMaxEig hH / lyapunovMinEig hH := rfl

omit [Nonempty ι] in
private lemma eigenvalues_le_iff_sub_posSemidef {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ) - H).PosSemidef ↔ ∀ i, hH.eigenvalues i ≤ c := by
  have hspec := hH.spectral_theorem
  let U : unitaryGroup ι ℝ := hH.eigenvectorUnitary
  have hU : (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 := Unitary.coe_mul_star_self U
  have hUi : IsUnit (U : Matrix ι ι ℝ) := Unitary.isUnit_coe
  have hconj : c • (1 : Matrix ι ι ℝ) - H =
      (U : Matrix ι ι ℝ) * diagonal (fun i ↦ c - hH.eigenvalues i) *
        star (U : Matrix ι ι ℝ) := by
    have hdiag : (U : Matrix ι ι ℝ) * diagonal (fun _ : ι ↦ c) * star (U : Matrix ι ι ℝ) =
        c • (1 : Matrix ι ι ℝ) := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hU]
    conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
    simp only [RCLike.ofReal_real_eq_id]
    change _ - (U : Matrix ι ι ℝ) * diagonal hH.eigenvalues * star (U : Matrix ι ι ℝ) = _
    rw [← hdiag, ← sub_mul, ← mul_sub, diagonal_sub]
  rw [hconj, hUi.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  simp [sub_nonneg]

omit [Nonempty ι] in
private lemma le_eigenvalues_iff_sub_posSemidef {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (H - c • (1 : Matrix ι ι ℝ)).PosSemidef ↔ ∀ i, c ≤ hH.eigenvalues i := by
  have hspec := hH.spectral_theorem
  let U : unitaryGroup ι ℝ := hH.eigenvectorUnitary
  have hU : (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 := Unitary.coe_mul_star_self U
  have hUi : IsUnit (U : Matrix ι ι ℝ) := Unitary.isUnit_coe
  have hconj : H - c • (1 : Matrix ι ι ℝ) =
      (U : Matrix ι ι ℝ) * diagonal (fun i ↦ hH.eigenvalues i - c) *
        star (U : Matrix ι ι ℝ) := by
    have hdiag : (U : Matrix ι ι ℝ) * diagonal (fun _ : ι ↦ c) * star (U : Matrix ι ι ℝ) =
        c • (1 : Matrix ι ι ℝ) := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hU]
    conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
    simp only [RCLike.ofReal_real_eq_id]
    change (U : Matrix ι ι ℝ) * diagonal hH.eigenvalues * star (U : Matrix ι ι ℝ) - _ = _
    rw [← hdiag, ← sub_mul, ← mul_sub, diagonal_sub]
  rw [hconj, hUi.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  simp [sub_nonneg]

theorem lyapunovMaxEig_mul_one_sub_posSemidef {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (lyapunovMaxEig hH • (1 : Matrix ι ι ℝ) - H).PosSemidef :=
  (eigenvalues_le_iff_sub_posSemidef hH _).mpr fun i ↦
    Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)

theorem sub_lyapunovMinEig_mul_one_posSemidef {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (H - lyapunovMinEig hH • (1 : Matrix ι ι ℝ)).PosSemidef :=
  (le_eigenvalues_iff_sub_posSemidef hH _).mpr fun i ↦
    Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

theorem dotProduct_mulVec_le_lyapunovMaxEig {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) ≤ lyapunovMaxEig hH * (x ⬝ᵥ x) := by
  have hpsd := (lyapunovMaxEig_mul_one_sub_posSemidef hH).dotProduct_mulVec_nonneg x
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using hpsd

theorem lyapunovMinEig_mul_le_dotProduct_mulVec {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (x : ι → ℝ) :
    lyapunovMinEig hH * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
  have hpsd := (sub_lyapunovMinEig_mul_one_posSemidef hH).dotProduct_mulVec_nonneg x
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using hpsd

theorem lyapunovMinEig_pos {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    0 < lyapunovMinEig hH.isHermitian := by
  rw [lyapunovMinEig_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hH.eigenvalues_pos i

end SpectralDefs

section OpNormBounds

variable {ι κ : Type*} [Fintype ι] [Nonempty ι]

theorem vecHNorm_mulVec_le {H : Matrix ι ι ℝ} (hH : H.PosDef) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    vecHNorm H (A *ᵥ x) ≤ matHOpNorm H A * vecHNorm H x := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0, vecHNorm_def]
  · have hx_pos : 0 < vecHNorm H x :=
      Real.sqrt_pos.mpr (by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx0)
    have hlmin_pos : 0 < lyapunovMinEig hH.isHermitian := lyapunovMinEig_pos hH
    let M : ℝ := ∑ i : ι, vecHNorm H (A *ᵥ Pi.single i 1)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ vecHNorm_nonneg _ _
    let C : ℝ := M / √(lyapunovMinEig hH.isHermitian)
    have hC_nn : 0 ≤ C := div_nonneg hM_nn (Real.sqrt_nonneg _)
    have hC : ∀ z : ι → ℝ, vecHNorm H (A *ᵥ z) ≤ C * vecHNorm H z := fun z ↦ by
      have hexp_z : A *ᵥ z = ∑ i : ι, z i • (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [← Finset.univ_sum_single z]
        rw [mulVec_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show Pi.single i (z i) = z i • (Pi.single i 1 : ι → ℝ) by ext j; simp [Pi.single_apply],
          mulVec_smul]
      have htri : ∀ s : Finset ι, vecHNorm H (∑ i ∈ s, z i • (A *ᵥ Pi.single i 1)) ≤
          ∑ i ∈ s, vecHNorm H (z i • (A *ᵥ Pi.single i 1)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [vecHNorm_def]
        | cons a s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact (vecHNorm_add_le hH.posSemidef _ _).trans (add_le_add le_rfl ih)
      have hzi_le : ∀ i : ι, |z i| ≤ vecHNorm H z / √(lyapunovMinEig hH.isHermitian) := fun i ↦ by
        apply le_of_sq_le_sq _ (div_nonneg (vecHNorm_nonneg H z) (Real.sqrt_nonneg _))
        rw [sq_abs, div_pow, vecHNorm_sq hH.posSemidef, Real.sq_sqrt hlmin_pos.le,
          le_div_iff₀ hlmin_pos]
        have h1 : z i ^ 2 ≤ z ⬝ᵥ z := by
          simpa only [dotProduct, ← sq] using
            Finset.single_le_sum (f := fun j ↦ z j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        exact (mul_le_mul_of_nonneg_right h1 hlmin_pos.le).trans
          ((mul_comm _ _).trans_le (lyapunovMinEig_mul_le_dotProduct_mulVec hH.isHermitian z))
      calc
        vecHNorm H (A *ᵥ z)
            ≤ ∑ i : ι, |z i| * vecHNorm H (A *ᵥ Pi.single i 1) := by
              rw [hexp_z]
              exact (htri Finset.univ).trans_eq
                (Finset.sum_congr rfl fun i _ ↦ vecHNorm_smul hH.posSemidef _ _)
        _ ≤ ∑ i : ι, (vecHNorm H z / √(lyapunovMinEig hH.isHermitian)) *
              vecHNorm H (A *ᵥ Pi.single i 1) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hzi_le i) (vecHNorm_nonneg _ _)
        _ = C * vecHNorm H z := by rw [← Finset.mul_sum]; dsimp [C]; ring
    have hbdd : BddAbove (Set.range fun z : ι → ℝ ↦ vecHNorm H (A *ᵥ z) / vecHNorm H z) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : vecHNorm H z = 0
      · simpa [hz] using hC_nn
      · exact (div_le_iff₀ (lt_of_le_of_ne (vecHNorm_nonneg H z) (Ne.symm hz))).mpr (hC z)
    exact (div_le_iff₀ hx_pos).mp (le_csSup hbdd ⟨x, rfl⟩)

theorem matHNorm_mul_le [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) :
    matHNorm H (A * G) ≤ matHOpNorm H A * matHNorm H G := by
  apply le_of_sq_le_sq _ (mul_nonneg (matHOpNorm_nonneg H A) (matHNorm_nonneg H G))
  rw [matHNorm_sq hH.posSemidef, mul_pow, matHNorm_sq hH.posSemidef, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (fun i ↦ (A * G) i j) = A *ᵥ (fun i ↦ G i j) := by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (vecHNorm_nonneg _ _) (vecHNorm_mulVec_le hH A _) 2

end OpNormBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem lyapunovMinEig_lyapunovH_eq_one {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    lyapunovMinEig (lyapunovH_posDef hStoch hPrim).isHermitian = 1 := by
  have hH := lyapunovH_posDef hStoch hPrim
  have h1 : 1 ≤ lyapunovMinEig hH.isHermitian := by
    rw [lyapunovMinEig_def]
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (le_eigenvalues_iff_sub_posSemidef hH.isHermitian 1).mp
        (by simpa only [one_smul] using lyapunovH_sub_one_posSemidef hStoch hPrim) i
  have h2 : lyapunovMinEig hH.isHermitian ≤ 1 := by
    have hpsd := (sub_lyapunovMinEig_mul_one_posSemidef hH.isHermitian).dotProduct_mulVec_nonneg
      (1 : ι → ℝ)
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, lyapunovH_mulVec_one, sub_nonneg] at hpsd
    have hpos : (0 : ℝ) < (1 : ι → ℝ) ⬝ᵥ 1 := by
      simpa [dotProduct] using (Fintype.card_pos : 0 < Fintype.card ι)
    nlinarith
  exact le_antisymm h2 h1

theorem one_le_lyapunovMaxEig_lyapunovH {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    1 ≤ lyapunovMaxEig (lyapunovH_posDef hStoch hPrim).isHermitian := by
  have hmin := lyapunovMinEig_lyapunovH_eq_one hStoch hPrim
  have ⟨i⟩ := ‹Nonempty ι›
  have hle : lyapunovMinEig (lyapunovH_posDef hStoch hPrim).isHermitian ≤
      lyapunovMaxEig (lyapunovH_posDef hStoch hPrim).isHermitian :=
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.le_sup' _ (Finset.mem_univ i))
  linarith

theorem lyapunovCondRatio_lyapunovH {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian =
      lyapunovMaxEig (lyapunovH_posDef hStoch hPrim).isHermitian := by
  rw [lyapunovCondRatio_def, lyapunovMinEig_lyapunovH_eq_one hStoch hPrim, div_one]

theorem one_le_lyapunovCondRatio_lyapunovH {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    1 ≤ lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian := by
  rw [lyapunovCondRatio_lyapunovH]; exact one_le_lyapunovMaxEig_lyapunovH hStoch hPrim

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

theorem frobenius_norm_le_matHNorm [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (G : Matrix ι κ ℝ) :
    ‖G‖ ≤ matHNorm (lyapunovH hStoch hPrim) G := by
  have hH := lyapunovH_posDef hStoch hPrim
  apply le_of_sq_le_sq _ (matHNorm_nonneg _ G)
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    matHNorm_sq hH.posSemidef, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [vecHNorm_sq hH.posSemidef]
  have hpsd := (lyapunovH_sub_one_posSemidef hStoch hPrim).dotProduct_mulVec_nonneg (fun i ↦ G i j)
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at hpsd
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simpa only [dotProduct, ← sq] using hpsd

theorem matHNorm_le_sqrt_condRatio_mul_frobenius [Fintype κ] {P : Matrix ι ι ℝ}
    (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (G : Matrix ι κ ℝ) :
    matHNorm (lyapunovH hStoch hPrim) G ≤
      √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian) * ‖G‖ := by
  have hH := lyapunovH_posDef hStoch hPrim
  rw [lyapunovCondRatio_lyapunovH hStoch hPrim]
  have hmax_nn : 0 ≤ lyapunovMaxEig hH.isHermitian :=
    zero_le_one.trans (one_le_lyapunovMaxEig_lyapunovH hStoch hPrim)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg G))
  rw [matHNorm_sq hH.posSemidef, mul_pow, Real.sq_sqrt hmax_nn, frobenius_norm_def,
    ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [vecHNorm_sq hH.posSemidef]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simpa only [dotProduct, ← sq] using
    dotProduct_mulVec_le_lyapunovMaxEig hH.isHermitian (fun i ↦ G i j)

theorem matHNorm_le_sqrt_condRatio_mul_entry [Fintype κ] [Nonempty κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (G : Matrix ι κ ℝ) :
    matHNorm (lyapunovH hStoch hPrim) G ≤
      √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) *
        (Finset.univ.sup' Finset.univ_nonempty fun p : ι × κ ↦ |G p.1 p.2|) := by
  let m := Finset.univ.sup' Finset.univ_nonempty fun p : ι × κ ↦ |G p.1 p.2|
  have hm_nn : 0 ≤ m := (abs_nonneg _).trans (Finset.le_sup' (fun p : ι × κ ↦ |G p.1 p.2|)
    (Finset.mem_univ (Classical.arbitrary _, Classical.arbitrary _)))
  have hF : ‖G‖ ≤ √((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * m := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hm_nn)
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs]
    calc
      ∑ i : ι, ∑ j : κ, |G i j| ^ 2
          ≤ ∑ _i : ι, ∑ _j : κ, m ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (abs_nonneg _)
                (Finset.le_sup' (fun p : ι × κ ↦ |G p.1 p.2|) (Finset.mem_univ (i, j))) 2
      _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * m ^ 2 := by simp [mul_assoc]
  have h2 := (matHNorm_le_sqrt_condRatio_mul_frobenius hStoch hPrim G).trans
    (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _))
  have hΛ_nn : 0 ≤ lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian :=
    zero_le_one.trans (one_le_lyapunovCondRatio_lyapunovH hStoch hPrim)
  exact h2.trans_eq (by rw [← mul_assoc, ← Real.sqrt_mul hΛ_nn, mul_assoc])

theorem norm_toLp_stationary_vecMul_le_matHNorm [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (G : Matrix ι κ ℝ) :
    ‖WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* G)‖ ≤
      matHNorm (lyapunovH hStoch hPrim) G := by
  let π := stationaryDist hStoch hPrim
  have hπ_prob : IsProbDist π := isProbDist_stationaryDist hStoch hPrim
  have hpi_norm_sq : ∑ i : ι, π i ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hπ_prob.sum_eq_one
    have h0 : 0 ≤ π i := hπ_prob.nonneg i
    have h1 : π i ≤ 1 := hπ_prob.sum_eq_one ▸
      Finset.single_le_sum (fun j _ ↦ hπ_prob.nonneg j) (Finset.mem_univ i)
    nlinarith
  have hF_sq : ‖WithLp.toLp 2 (π ᵥ* G)‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Finset.sum_comm]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, vecMul, dotProduct]
    calc
      ∑ j : κ, (∑ i : ι, π i * G i j) ^ 2
          ≤ ∑ j : κ, (∑ i : ι, π i ^ 2) * (∑ i : ι, G i j ^ 2) := Finset.sum_le_sum fun j _ ↦ by
            simpa only using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) π (G · j)
      _ ≤ ∑ j : κ, 1 * (∑ i : ι, G i j ^ 2) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right hpi_norm_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ j : κ, ∑ i : ι, G i j ^ 2 := by simp
  exact (le_of_sq_le_sq hF_sq (norm_nonneg _)).trans (frobenius_norm_le_matHNorm hStoch hPrim G)

theorem matHNorm_replicateRow [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (x : EuclideanSpace ℝ κ) :
    matHNorm (lyapunovH hStoch hPrim) (Matrix.of fun (_ : ι) j ↦ x j) =
      √(Fintype.card ι : ℝ) * ‖x‖ := by
  let H := lyapunovH hStoch hPrim
  have hH := lyapunovH_posDef hStoch hPrim
  have hsq : matHNorm H (Matrix.of fun (_ : ι) j ↦ x j) ^ 2 =
      (√(Fintype.card ι : ℝ) * ‖x‖) ^ 2 := by
    rw [matHNorm_sq hH.posSemidef, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ j : κ, vecHNorm H (fun i : ι ↦ (Matrix.of fun (_ : ι) j ↦ x j) i j) ^ 2 =
        ∑ j : κ, (Fintype.card ι : ℝ) * ‖x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change vecHNorm H (fun _ : ι ↦ x j) ^ 2 = (Fintype.card ι : ℝ) * ‖x j‖ ^ 2
      rw [vecHNorm_sq hH.posSemidef,
        show (fun _ : ι ↦ x j) = (x j) • (1 : ι → ℝ) by ext; simp,
        mulVec_smul, dotProduct_smul, smul_dotProduct, lyapunovH_mulVec_one, smul_eq_mul,
        smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hdot : (1 : ι → ℝ) ⬝ᵥ (1 : ι → ℝ) = (Fintype.card ι : ℝ) := by simp [dotProduct]
      rw [hdot]; ring
    rw [hsum, ← Finset.mul_sum]
  exact (sq_eq_sq₀ (matHNorm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

end FrobeniusBounds

/-- Canonical `H`-norm contraction factor
`α(P) = max (1 / 2) √(1 - (lyapunovMaxEig H)⁻¹) ∈ (0, 1)` of `gossipResidual P hStoch hPrim`. -/
def gossipContractionFactor {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : ℝ :=
  max (1 / 2) √(1 - (lyapunovMaxEig (lyapunovH_posDef hStoch hPrim).isHermitian)⁻¹)

theorem gossipContractionFactor_def {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    gossipContractionFactor hStoch hPrim =
      max (1 / 2) √(1 - (lyapunovMaxEig (lyapunovH_posDef hStoch hPrim).isHermitian)⁻¹) := rfl

/-- `gossipContractionFactor hStoch hPrim` lies strictly in `(0, 1)`. -/
theorem gossipContractionFactor_mem_Ioo {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    gossipContractionFactor hStoch hPrim ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [gossipContractionFactor_def]
  have hlmax_pos : 0 < lyapunovMaxEig (lyapunovH_posDef hStoch hPrim).isHermitian :=
    zero_lt_one.trans_le (one_le_lyapunovMaxEig_lyapunovH hStoch hPrim)
  exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num)
      ((Real.sqrt_lt' one_pos).mpr (by linarith [sub_lt_self (1 : ℝ) (inv_pos.mpr hlmax_pos)]))⟩

/-- **Gossip `H`-contraction**: for a primitive stochastic matrix `P` and `Q = P - Π`, with
`H = lyapunovH hStoch hPrim`, the contraction factor `α = gossipContractionFactor hStoch hPrim`
lies in `(0, 1)` and satisfies `‖Q x‖_H ≤ α ‖x‖_H`, `‖Q x - Q y‖_H ≤ α ‖x - y‖_H`, and
`matHOpNorm H Q ≤ α`. -/
theorem matHOpNorm_gossipResidual_le_gossipContractionFactor {P : Matrix ι ι ℝ}
    (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    let α := gossipContractionFactor hStoch hPrim
    (∀ x : ι → ℝ, vecHNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim *ᵥ x) ≤
      α * vecHNorm (lyapunovH hStoch hPrim) x) ∧
    (∀ x y : ι → ℝ, vecHNorm (lyapunovH hStoch hPrim)
      (gossipResidual P hStoch hPrim *ᵥ x - gossipResidual P hStoch hPrim *ᵥ y) ≤
      α * vecHNorm (lyapunovH hStoch hPrim) (x - y)) ∧
    matHOpNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim) ≤ α := by
  intro α
  let Q := gossipResidual P hStoch hPrim
  let H := lyapunovH hStoch hPrim
  have hH := lyapunovH_posDef hStoch hPrim
  let lmax := lyapunovMaxEig hH.isHermitian
  have hlmax_ge : 1 ≤ lmax := one_le_lyapunovMaxEig_lyapunovH hStoch hPrim
  have hlmax_pos : 0 < lmax := zero_lt_one.trans_le hlmax_ge
  have hα_pos : 0 < α := (gossipContractionFactor_mem_Ioo hStoch hPrim).1
  have hvec : ∀ x : ι → ℝ, vecHNorm H (Q *ᵥ x) ≤ α * vecHNorm H x := fun x ↦ by
    apply le_of_sq_le_sq _ (mul_nonneg hα_pos.le (vecHNorm_nonneg H x))
    rw [vecHNorm_sq hH.posSemidef, mul_pow, vecHNorm_sq hH.posSemidef]
    have hstein : (Q *ᵥ x) ⬝ᵥ (H *ᵥ (Q *ᵥ x)) = x ⬝ᵥ (H *ᵥ x) - x ⬝ᵥ x := by
      have hq : x ⬝ᵥ ((Qᵀ * H * Q - H) *ᵥ x) = x ⬝ᵥ ((-1 : Matrix ι ι ℝ) *ᵥ x) := by
        rw [lyapunovH_stein hStoch hPrim]
      rw [sub_mulVec, neg_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
        Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose] at hq
      linarith
    have hx_ge : lmax⁻¹ * (x ⬝ᵥ (H *ᵥ x)) ≤ x ⬝ᵥ x := by
      have hmul := mul_le_mul_of_nonneg_left
        (dotProduct_mulVec_le_lyapunovMaxEig hH.isHermitian x) (inv_nonneg.mpr hlmax_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlmax_pos.ne', one_mul] at hmul
    have hle1 : (Q *ᵥ x) ⬝ᵥ (H *ᵥ (Q *ᵥ x)) ≤ (1 - lmax⁻¹) * (x ⬝ᵥ (H *ᵥ x)) := by
      rw [hstein]; linarith
    have hle2 : 1 - lmax⁻¹ ≤ α ^ 2 := by
      have hnn : 0 ≤ 1 - lmax⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hlmax_ge)
      exact (Real.sq_sqrt hnn).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    have hxH_nn : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
      simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg x
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 hxH_nn)
  refine ⟨hvec, fun x y ↦ ?_, matHOpNorm_le H hα_pos.le hvec⟩
  rw [← mulVec_sub]; exact hvec (x - y)

/-- **Gossip `H`-contraction existence**: for a primitive stochastic matrix `P` and `Q = P - Π`,
with `H = lyapunovH hStoch hPrim`, there exists a contraction factor `α ∈ (0, 1)` such that
`‖Q x‖_H ≤ α ‖x‖_H` for all `x : ι → ℝ` (hence `‖Q x - Q y‖_H ≤ α ‖x - y‖_H`), `matHOpNorm H Q ≤ α`,
and `‖Q G‖_H ≤ α ‖G‖_H` for all matrices `G : Matrix ι κ ℝ`. -/
theorem exists_contraction_factor {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x : ι → ℝ, vecHNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim *ᵥ x) ≤
        α * vecHNorm (lyapunovH hStoch hPrim) x) ∧
      (∀ x y : ι → ℝ, vecHNorm (lyapunovH hStoch hPrim)
        (gossipResidual P hStoch hPrim *ᵥ x - gossipResidual P hStoch hPrim *ᵥ y) ≤
        α * vecHNorm (lyapunovH hStoch hPrim) (x - y)) ∧
      matHOpNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim) ≤ α :=
  ⟨gossipContractionFactor hStoch hPrim, gossipContractionFactor_mem_Ioo hStoch hPrim,
    matHOpNorm_gossipResidual_le_gossipContractionFactor hStoch hPrim⟩

/-- Matrix `H`-contraction corollary of `exists_contraction_factor`:
if `matHOpNorm H Q ≤ α`, then `matHNorm H (Q * G) ≤ α * matHNorm H G`. -/
theorem matHNorm_gossipResidual_mul_le {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) {α : ℝ}
    (hα : matHOpNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim) ≤ α)
    [Fintype κ] (G : Matrix ι κ ℝ) :
    matHNorm (lyapunovH hStoch hPrim) (gossipResidual P hStoch hPrim * G) ≤
      α * matHNorm (lyapunovH hStoch hPrim) G :=
  (matHNorm_mul_le (lyapunovH_posDef hStoch hPrim) _ G).trans
    (mul_le_mul_of_nonneg_right hα (matHNorm_nonneg _ G))

end SpectralAndContraction
end Papers.arxiv_2210_04253
end
