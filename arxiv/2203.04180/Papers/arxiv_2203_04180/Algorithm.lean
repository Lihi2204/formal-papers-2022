module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Millard, Mark Chiew, Jared Tanner,
   Aaron T. Hess, Boris Mailhe, "Tuning-free multi-coil compressed sensing MRI with Parallel
   Variable Density Approximate Message Passing (P-VDAMP)", arXiv:2203.04180 (v1),
   https://arxiv.org/abs/2203.04180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04180.CSURE
public import Papers.arxiv_2203_04180.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Parallel Variable Density Approximate Message Passing (P-VDAMP) Algorithm

Formalizes Algorithm 1 (P-VDAMP), its damped variant, subband divergence averaging via the
complex Wirtinger divergence `complexDivCoord`, both output estimators (data-consistent P-VDAMP
and unbiased P-VDAMP), the mean-variance stopping criterion, the exact reduction of iteration
`k = 0` to the density-compensated zero-filled estimate, and the Wirtinger gradient-descent
derivation of lines 3–4 from the `P^{-1}`-weighted data-consistency objective.

## Main declarations

- `subbandAvg`: subband-wise empirical average `⟨v⟩_sband` constant on each wavelet subband.
- `pvdampResidual`: k-space residual `z_{k,c} = y_c - M_Ω F S_c Ψ^H r̃_k` (Algorithm 1, line 3).
- `pvdampLinearEst`: wavelet-domain linear estimate `r_k` (Algorithm 1, line 4).
- `pvdampVarianceEst`: wavelet-domain aliasing covariance estimate `τ_k` (Algorithm 1, line 5).
- `pvdampStep`: single undamped iteration of P-VDAMP (Algorithm 1, lines 3–9).
- `pvdampDampedStep`: damped iteration with damping factor `0 < ρ ≤ 1` (Section II-D).
- `pvdampRun`: `K_it`-step execution of P-VDAMP initialized at `r̃_0 = 0`.
- `pvdampDataConsistentOutput` / `pvdampUnbiasedOutput`: the two return rules in line 11.
- `pvdampLinearEst_zero`: `r_0 = Ψ x̂_0` at `k = 0`.
- `weightedDataObjective` / `weightedDataGrad` / `weightedDataGrad_eq`: Wirtinger gradient
  calculation on `Φ(w) = ∑_c ‖P^{-1/2}(y_c - M_Ω F S_c Ψ^H w)‖_2^2`.
- `pvdampLinearEst_eq_weightedGradStep`: equivalence of lines 3–4 with unit-step Wirtinger
  gradient descent on `Φ(w)`.

## Source correspondence

Corresponds to Section II-C (`sec:statement_of_alg`, Algorithm 1 `alg:mult_coil_VDAMP`, equation
(8)) and Section II-D (`sec:mc_in_practice`) of `manuscript.tex`
(`arXiv:2203.04180v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_04180

open scoped Matrix ComplexConjugate

universe u v w

section SubbandAveraging

variable {ι : Type u} {β : Type w}

/-- Subband-wise average `⟨v⟩_sband` assigning to index `j` the arithmetic mean of `v` over the
subband `{l | subband l = subband j}`. -/
noncomputable def subbandAvg [Fintype ι] [DecidableEq β] (subband : ι → β) (v : ι → ℂ)
    (j : ι) : ℂ :=
  let s := Finset.univ.filter fun l ↦ subband l = subband j
  (s.card : ℂ)⁻¹ * ∑ l ∈ s, v l

lemma subbandAvg_def [Fintype ι] [DecidableEq β] (subband : ι → β) (v : ι → ℂ) (j : ι) :
    subbandAvg subband v j =
      ((Finset.univ.filter fun l ↦ subband l = subband j).card : ℂ)⁻¹ *
        ∑ l ∈ Finset.univ.filter fun l ↦ subband l = subband j, v l :=
  rfl

/-- `subbandAvg subband v` is constant on each wavelet subband (equation (8)). -/
theorem subbandAvg_constant_on_subband [Fintype ι] [DecidableEq β] (subband : ι → β)
    (v : ι → ℂ) {j₁ j₂ : ι} (h : subband j₁ = subband j₂) :
    subbandAvg subband v j₁ = subbandAvg subband v j₂ := by
  simp only [subbandAvg_def, h]

end SubbandAveraging

section PVDAMPAlgorithm

variable {ι : Type u} {κ : Type v} {β : Type w}

/-- State carried across P-VDAMP iterations (`r̃_k` and optional previous denoised iterate
`ŵ_{k-1}` used when damping `ρ < 1`). -/
structure PVDAMPState (ι : Type u) where
  /-- Onsager-corrected wavelet-domain iterate `r̃_k`. -/
  rTilde : ι → ℂ
  /-- Previous denoised iterate `ŵ_{k-1}` (`none` at `k = 0`). -/
  wHatPrev : Option (ι → ℂ)

/-- Intermediate and output vectors produced at iteration `k` of P-VDAMP (lines 3–9). -/
structure PVDAMPStepResult (ι : Type u) (κ : Type v) where
  /-- Multi-coil k-space residual `z_{k,c} = y_c - M_Ω F S_c Ψ^H r̃_k`. -/
  residual : κ → ι → ℂ
  /-- Linear wavelet-domain estimate `r_k = r̃_k + Ψ ∑_c S_c^H F^H P^{-1} z_{k,c}`. -/
  linearEst : ι → ℂ
  /-- Wavelet-domain aliasing covariance vector `τ_k`. -/
  varianceEst : ι → ℝ
  /-- Denoised wavelet-domain estimate `ŵ_k`. -/
  denoised : ι → ℂ
  /-- Subband-averaged divergence vector `α_k`. -/
  alpha : ι → ℂ
  /-- Onsager scaling vector `c_k = 1 ⊘ (1 - α_k)`. -/
  onsagerScale : ι → ℂ
  /-- Next Onsager-corrected wavelet iterate `r̃_{k+1} = c_k ⊙ (ŵ_k - α_k ⊙ r_k)`. -/
  rTildeNext : ι → ℂ

/-- Multi-coil k-space residual `z_{k,c} = y_c - M_Ω F S_c Ψ^H r̃_k` (Algorithm 1, line 3). -/
def pvdampResidual [Fintype ι] (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ)
    (y : κ → ι → ℂ) (rTilde : ι → ℂ) (c : κ) : ι → ℂ :=
  fun i ↦ y c i - (m i : ℂ) * F.mulVec (fun l ↦ S c l * Ψᴴ.mulVec rTilde l) i

@[simp]
lemma pvdampResidual_apply [Fintype ι] (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ)
    (y : κ → ι → ℂ) (rTilde : ι → ℂ) (c : κ) (i : ι) :
    pvdampResidual F Ψ S m y rTilde c i =
      y c i - (m i : ℂ) * F.mulVec (fun l ↦ S c l * Ψᴴ.mulVec rTilde l) i :=
  rfl

/-- Wavelet-domain density-compensated gradient step
`r_k = r̃_k + Ψ ∑_c S_c^H F^H P^{-1} z_{k,c}` (Algorithm 1, line 4). -/
noncomputable def pvdampLinearEst [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ) (rTilde : ι → ℂ) : ι → ℂ :=
  fun j ↦ rTilde j + Ψ.mulVec (zeroFilledEstimate F S p (pvdampResidual F Ψ S m y rTilde)) j

@[simp]
lemma pvdampLinearEst_apply [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ) (rTilde : ι → ℂ) (j : ι) :
    pvdampLinearEst F Ψ S p m y rTilde j =
      rTilde j + Ψ.mulVec (zeroFilledEstimate F S p (pvdampResidual F Ψ S m y rTilde)) j :=
  rfl

/-- Wavelet-domain aliasing covariance update `τ_k` applied to `z_k` (Algorithm 1, line 5). -/
noncomputable def pvdampVarianceEst [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ) (sigmaEps : ι → κ → κ → ℂ)
    (rTilde : ι → ℂ) : ι → ℝ :=
  aliasingModel Ψ F p m (fun i c ↦ pvdampResidual F Ψ S m y rTilde c i) sigmaEps
    (fun j c ↦ coilSpectralScale Ψ S c j)

/-- Single undamped iteration of P-VDAMP (Algorithm 1, lines 3–9), computing the subband-averaged
divergence `α_k = ⟨∂(g(r_k; τ_k))⟩_sband` via `complexDivCoord` (equation (6)). -/
noncomputable def pvdampStep [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq β]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (subband : ι → β)
    (g : (ι → ℂ) → (ι → ℝ) → (ι → ℂ))
    (rTilde : ι → ℂ) : PVDAMPStepResult ι κ :=
  let z := pvdampResidual F Ψ S m y rTilde
  let r := pvdampLinearEst F Ψ S p m y rTilde
  let tau := pvdampVarianceEst F Ψ S p m y sigmaEps rTilde
  let wHat := g r tau
  let alpha := subbandAvg subband fun l ↦ (complexDivCoord (fun u ↦ g u tau) l r : ℂ)
  let cCoeff : ι → ℂ := fun j ↦ (1 - alpha j)⁻¹
  let rTildeNext : ι → ℂ := fun j ↦ cCoeff j * (wHat j - alpha j * r j)
  { residual := z
    linearEst := r
    varianceEst := tau
    denoised := wHat
    alpha := alpha
    onsagerScale := cCoeff
    rTildeNext := rTildeNext }

/-- Single damped iteration of P-VDAMP with damping factor `ρ ∈ (0, 1]` (Section II-D): for `k = 0`
(`wHatPrev = none`), coincides with Algorithm 1; for `k > 0` (`wHatPrev = some wPrev`), damps
`ŵ_k = ρ g(r_k; τ_k) + (1 - ρ) ŵ_{k-1}` and `α_k = ρ ⟨∂(g(r_k; τ_k))⟩_sband`. -/
noncomputable def pvdampDampedStep [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq β]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (subband : ι → β)
    (g : (ι → ℂ) → (ι → ℝ) → (ι → ℂ))
    (ρ : ℝ) (st : PVDAMPState ι) : PVDAMPStepResult ι κ :=
  let z := pvdampResidual F Ψ S m y st.rTilde
  let r := pvdampLinearEst F Ψ S p m y st.rTilde
  let tau := pvdampVarianceEst F Ψ S p m y sigmaEps st.rTilde
  let wRaw := g r tau
  let wHat : ι → ℂ := match st.wHatPrev with
    | none => wRaw
    | some wPrev => fun j ↦ (ρ : ℂ) * wRaw j + ((1 - ρ : ℝ) : ℂ) * wPrev j
  let alpha : ι → ℂ := match st.wHatPrev with
    | none => subbandAvg subband fun l ↦ (complexDivCoord (fun u ↦ g u tau) l r : ℂ)
    | some _ => subbandAvg subband fun l ↦
        ((ρ * complexDivCoord (fun u ↦ g u tau) l r : ℝ) : ℂ)
  let cCoeff : ι → ℂ := fun j ↦ (1 - alpha j)⁻¹
  let rTildeNext : ι → ℂ := fun j ↦ cCoeff j * (wHat j - alpha j * r j)
  { residual := z
    linearEst := r
    varianceEst := tau
    denoised := wHat
    alpha := alpha
    onsagerScale := cCoeff
    rTildeNext := rTildeNext }

/-- Execute `K` steps of P-VDAMP initialized at `r̃_0 = 0` (Algorithm 1, lines 1–10). -/
noncomputable def pvdampRun [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq β]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (subband : ι → β)
    (g : (ι → ℂ) → (ι → ℝ) → (ι → ℂ))
    (ρ : ℝ) : ℕ → PVDAMPState ι
  | 0 => { rTilde := 0, wHatPrev := none }
  | k + 1 =>
      let prev := pvdampRun F Ψ S p m y sigmaEps subband g ρ k
      let out := pvdampDampedStep F Ψ S p m y sigmaEps subband g ρ prev
      { rTilde := out.rTildeNext, wHatPrev := some out.denoised }

/-- First return option of Algorithm 1 (line 11, data-consistent P-VDAMP):
`x̂ = Ψ^H ŵ_k + ∑_c S_c^H F^H (y_c - M_Ω F S_c Ψ^H ŵ_k)`. -/
def pvdampDataConsistentOutput [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (m : ι → ℝ) (y : κ → ι → ℂ) (wHat : ι → ℂ) : ι → ℂ :=
  fun l ↦ Ψᴴ.mulVec wHat l +
    ∑ c, star (S c l) * Fᴴ.mulVec (pvdampResidual F Ψ S m y wHat c) l

/-- Second return option of Algorithm 1 (line 11, unbiased P-VDAMP): `x̂ = Ψ^H r_k`. -/
def pvdampUnbiasedOutput [Fintype ι] (Ψ : Matrix ι ι ℂ) (r : ι → ℂ) : ι → ℂ :=
  Ψᴴ.mulVec r

/-- Practical stopping criterion (Section II-D): stops when the mean predicted variance increases
(`⟨τ_k⟩ > ⟨τ_{k-1}⟩`) or changes by less than relative tolerance `ε`
(`|⟨τ_k⟩ - ⟨τ_{k-1}⟩| / ⟨τ_{k-1}⟩ < ε`). -/
noncomputable def pvdampStopCriterion [Fintype ι] (τPrev τCurr : ι → ℝ) (ε : ℝ) : Prop :=
  let meanPrev := (Fintype.card ι : ℝ)⁻¹ * ∑ j, τPrev j
  let meanCurr := (Fintype.card ι : ℝ)⁻¹ * ∑ j, τCurr j
  meanCurr > meanPrev ∨ |meanCurr - meanPrev| / meanPrev < ε

/-- At `r̃_0 = 0` (`k = 0`), the k-space residual `z_{0,c}` equals the measurement vector `y_c`. -/
theorem pvdampResidual_zero [Fintype ι] (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ)
    (y : κ → ι → ℂ) (c : κ) :
    pvdampResidual F Ψ S m y 0 c = y c := by
  ext i
  simp [pvdampResidual_apply, Matrix.mulVec, dotProduct]

/-- At `r̃_0 = 0` (`k = 0`), `r_0` reduces to the wavelet transform `Ψ x̂_0` of the
density-compensated zero-filled estimate (Section II-C, equation (2)). -/
theorem pvdampLinearEst_zero [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ) :
    pvdampLinearEst F Ψ S p m y 0 = waveletZeroFilledCoeffs Ψ F S p y := by
  ext j
  have hres : pvdampResidual F Ψ S m y 0 = y := funext (pvdampResidual_zero F Ψ S m y)
  rw [pvdampLinearEst_apply, hres]
  simp [waveletZeroFilledCoeffs_apply, Matrix.mulVec, dotProduct]

/-- At `r̃_0 = 0` (`k = 0`), `τ_0` reduces to the initial aliasing model (equation (3)). -/
theorem pvdampVarianceEst_zero [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ) (sigmaEps : ι → κ → κ → ℂ) :
    pvdampVarianceEst F Ψ S p m y sigmaEps 0 =
      aliasingModel Ψ F p m (fun i c ↦ y c i) sigmaEps
        (fun j c ↦ coilSpectralScale Ψ S c j) := by
  ext j
  have hres : pvdampResidual F Ψ S m y 0 = y := funext (pvdampResidual_zero F Ψ S m y)
  simp only [pvdampVarianceEst, hres]

/-- When `ρ = 1` (zero damping), `pvdampDampedStep` agrees with the undamped `pvdampStep` of
Algorithm 1 on all components (Section II-D). -/
theorem pvdampDampedStep_one_eq_undamped [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq β]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (subband : ι → β)
    (g : (ι → ℂ) → (ι → ℝ) → (ι → ℂ))
    (st : PVDAMPState ι) :
    pvdampDampedStep F Ψ S p m y sigmaEps subband g 1 st =
      pvdampStep F Ψ S p m y sigmaEps subband g st.rTilde := by
  cases h : st.wHatPrev <;>
    simp [pvdampDampedStep, pvdampStep, h]

/-- Weighted data-consistency objective
`Φ(w) = ∑_c ‖P^{-1/2} (y_c - M_Ω F S_c Ψ^H w)‖_2^2` (Section II-C, line 174). -/
noncomputable def weightedDataObjective [Fintype ι] [Fintype κ] (F Ψ : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ) (w : ι → ℂ) : ℝ :=
  ∑ c, ∑ i, (p i)⁻¹ * ‖pvdampResidual F Ψ S m y w c i‖ ^ 2

/-- Wirtinger gradient
`∇_{w̄} Φ(w)_j = (1/2) (∂ Φ(w) / ∂ Re[w_j] + i ∂ Φ(w) / ∂ Im[w_j])`
of the `P^{-1}`-weighted data-consistency objective `Φ(w)`. -/
noncomputable def weightedDataGrad [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ)
    (w : ι → ℂ) (j : ι) : ℂ :=
  ⟨(1 / 2 : ℝ) * deriv (fun x : ℝ ↦
      weightedDataObjective F Ψ S p m y (Function.update w j ⟨x, (w j).im⟩)) (w j).re,
   (1 / 2 : ℝ) * deriv (fun t : ℝ ↦
      weightedDataObjective F Ψ S p m y (Function.update w j ⟨(w j).re, t⟩)) (w j).im⟩

private lemma pvdampResidual_update_add [Fintype ι] [DecidableEq ι]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ) (y : κ → ι → ℂ)
    (w : ι → ℂ) (j : ι) (δ : ℂ) (c : κ) (i : ι) :
    pvdampResidual F Ψ S m y (Function.update w j (w j + δ)) c i =
      pvdampResidual F Ψ S m y w c i -
        δ * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l))) := by
  have hupd : ∀ q : ι, Function.update w j (w j + δ) q =
      w q + if q = j then δ else 0 := by
    intro q
    by_cases hq : q = j
    · subst hq
      simp
    · simp [hq]
  have hinner : ∀ l : ι,
      (∑ q, star (Ψ q l) * Function.update w j (w j + δ) q) =
        (∑ q, star (Ψ q l) * w q) + δ * star (Ψ j l) := by
    intro l
    simp_rw [hupd, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro q _ hqj
      simp [hqj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  calc
    pvdampResidual F Ψ S m y (Function.update w j (w j + δ)) c i
      = y c i - (m i : ℂ) *
          ∑ l, F i l * (S c l * ∑ q, star (Ψ q l) * Function.update w j (w j + δ) q) := rfl
    _ = y c i - (m i : ℂ) *
          ∑ l, F i l * (S c l * ((∑ q, star (Ψ q l) * w q) + δ * star (Ψ j l))) := by
          refine congrArg (y c i - (m i : ℂ) * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
          rw [hinner l]
    _ = (y c i - (m i : ℂ) * ∑ l, F i l * (S c l * ∑ q, star (Ψ q l) * w q)) -
          δ * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l))) := by
          have hsum :
              (∑ l, F i l * (S c l * ((∑ q, star (Ψ q l) * w q) + δ * star (Ψ j l)))) =
                (∑ l, F i l * (S c l * ∑ q, star (Ψ q l) * w q)) +
                  δ * ∑ l, F i l * (S c l * star (Ψ j l)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
          rw [hsum]
          ring
    _ = pvdampResidual F Ψ S m y w c i -
          δ * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l))) := rfl

private lemma hasDerivAt_complex_normSq_sub_real_mul (z₀ a : ℂ) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ‖z₀ - ((x - x₀ : ℝ) : ℂ) * a‖ ^ 2)
      (-2 * (z₀.re * a.re + z₀.im * a.im)) x₀ := by
  have hrew : (fun x : ℝ ↦ ‖z₀ - ((x - x₀ : ℝ) : ℂ) * a‖ ^ 2) =
      fun x : ℝ ↦ (z₀.re - (x - x₀) * a.re) ^ 2 + (z₀.im - (x - x₀) * a.im) ^ 2 := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hrew]
  have hd_sub : HasDerivAt (fun x : ℝ ↦ x - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have hd_re1 : HasDerivAt (fun x : ℝ ↦ z₀.re - (x - x₀) * a.re) (-a.re) x₀ := by
    simpa using (hd_sub.mul_const a.re).const_sub z₀.re
  have hd_im1 : HasDerivAt (fun x : ℝ ↦ z₀.im - (x - x₀) * a.im) (-a.im) x₀ := by
    simpa using (hd_sub.mul_const a.im).const_sub z₀.im
  have hd_re2 : HasDerivAt (fun x : ℝ ↦ (z₀.re - (x - x₀) * a.re) ^ 2)
      (-2 * (z₀.re * a.re)) x₀ := by
    convert (hd_re1.pow 2) using 1
    simp
    ring
  have hd_im2 : HasDerivAt (fun x : ℝ ↦ (z₀.im - (x - x₀) * a.im) ^ 2)
      (-2 * (z₀.im * a.im)) x₀ := by
    convert (hd_im1.pow 2) using 1
    simp
    ring
  convert hd_re2.add hd_im2 using 1
  ring

private lemma hasDerivAt_weightedDataObjective_dir [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p m : ι → ℝ) (y : κ → ι → ℂ)
    (w : ι → ℂ) (j : ι) (u : ℂ) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦
        weightedDataObjective F Ψ S p m y (Function.update w j (w j + ((x - x₀ : ℝ) : ℂ) * u)))
      (∑ c, ∑ i, (p i)⁻¹ * (-2 *
        ((pvdampResidual F Ψ S m y w c i).re *
            (u * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l)))).re +
         (pvdampResidual F Ψ S m y w c i).im *
            (u * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l)))).im))) x₀ := by
  unfold weightedDataObjective
  refine HasDerivAt.fun_sum fun c _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
  have hres : ∀ x : ℝ,
      pvdampResidual F Ψ S m y (Function.update w j (w j + ((x - x₀ : ℝ) : ℂ) * u)) c i =
        pvdampResidual F Ψ S m y w c i -
          ((x - x₀ : ℝ) : ℂ) * (u * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l)))) := by
    intro x
    rw [pvdampResidual_update_add F Ψ S m y w j (((x - x₀ : ℝ) : ℂ) * u) c i]
    ring
  have hterm : (fun x : ℝ ↦
      (p i)⁻¹ * ‖pvdampResidual F Ψ S m y
        (Function.update w j (w j + ((x - x₀ : ℝ) : ℂ) * u)) c i‖ ^ 2) =
      fun x : ℝ ↦ (p i)⁻¹ * ‖pvdampResidual F Ψ S m y w c i -
        ((x - x₀ : ℝ) : ℂ) * (u * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l))))‖ ^ 2 := by
    ext x
    rw [hres x]
  rw [hterm]
  have hd := (hasDerivAt_const x₀ ((p i)⁻¹)).mul
    (hasDerivAt_complex_normSq_sub_real_mul (pvdampResidual F Ψ S m y w c i)
      (u * ((m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l)))) x₀)
  convert hd using 1
  simp

/-- Explicit Wirtinger gradient of the `P^{-1}`-weighted data-consistency objective `Φ(w)` when
`m_i ∈ {0, 1}` and `y_c` is supported on the sampled mask (`M_Ω y_c = y_c`):
`∇_{w̄} Φ(w) = - Ψ ∑_c S_c^H F^H P^{-1} (y_c - M_Ω F S_c Ψ^H w)`. -/
theorem weightedDataGrad_eq [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p : ι → ℝ) {m : ι → ℝ}
    (hm01 : ∀ i, m i = 0 ∨ m i = 1) {y : κ → ι → ℂ}
    (hmy : ∀ c i, (m i : ℂ) * y c i = y c i) (w : ι → ℂ) (j : ι) :
    weightedDataGrad F Ψ S p m y w j =
      - Ψ.mulVec (zeroFilledEstimate F S p (pvdampResidual F Ψ S m y w)) j := by
  let a : κ → ι → ℂ := fun c i ↦ (m i : ℂ) * ∑ l, F i l * (S c l * star (Ψ j l))
  have hre_fn : (fun x : ℝ ↦
      weightedDataObjective F Ψ S p m y (Function.update w j ⟨x, (w j).im⟩)) =
      fun x : ℝ ↦
        weightedDataObjective F Ψ S p m y
          (Function.update w j (w j + ((x - (w j).re : ℝ) : ℂ) * 1)) := by
    ext x
    congr 2
    exact Complex.ext (by simp) (by simp)
  have him_fn : (fun t : ℝ ↦
      weightedDataObjective F Ψ S p m y (Function.update w j ⟨(w j).re, t⟩)) =
      fun t : ℝ ↦
        weightedDataObjective F Ψ S p m y
          (Function.update w j (w j + ((t - (w j).im : ℝ) : ℂ) * Complex.I)) := by
    ext t
    congr 2
    exact Complex.ext (by simp) (by simp)
  have hderiv_re : deriv (fun x : ℝ ↦
      weightedDataObjective F Ψ S p m y (Function.update w j ⟨x, (w j).im⟩)) (w j).re =
      ∑ c, ∑ i, (p i)⁻¹ * (-2 *
        ((pvdampResidual F Ψ S m y w c i).re * (a c i).re +
         (pvdampResidual F Ψ S m y w c i).im * (a c i).im)) := by
    rw [hre_fn]
    simpa [a] using (hasDerivAt_weightedDataObjective_dir F Ψ S p m y w j 1 (w j).re).deriv
  have hderiv_im : deriv (fun t : ℝ ↦
      weightedDataObjective F Ψ S p m y (Function.update w j ⟨(w j).re, t⟩)) (w j).im =
      ∑ c, ∑ i, (p i)⁻¹ * (-2 *
        ((pvdampResidual F Ψ S m y w c i).re * (Complex.I * a c i).re +
         (pvdampResidual F Ψ S m y w c i).im * (Complex.I * a c i).im)) := by
    rw [him_fn]
    simpa [a] using
      (hasDerivAt_weightedDataObjective_dir F Ψ S p m y w j Complex.I (w j).im).deriv
  have hgradC : weightedDataGrad F Ψ S p m y w j =
      - ∑ c, ∑ i, (((p i)⁻¹ : ℝ) : ℂ) * (pvdampResidual F Ψ S m y w c i * star (a c i)) := by
    refine Complex.ext ?_ ?_
    · simp only [weightedDataGrad, hderiv_re, Complex.neg_re, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.conj_re, Complex.conj_im, Complex.star_def, mul_neg]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simp only [weightedDataGrad, hderiv_im, Complex.neg_im, Complex.im_sum,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.conj_re, Complex.conj_im, Complex.star_def, mul_neg]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hm_res : ∀ (c : κ) (i : ι),
      (m i : ℂ) * pvdampResidual F Ψ S m y w c i = pvdampResidual F Ψ S m y w c i := by
    intro c i
    have hm2 : (m i : ℂ) * (m i : ℂ) = (m i : ℂ) := by
      rcases hm01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [pvdampResidual_apply, mul_sub, hmy c i, ← mul_assoc, hm2]
  have hstar_a : ∀ (c : κ) (i : ι),
      star (a c i) = (m i : ℂ) * ∑ l, star (F i l) * (star (S c l) * Ψ j l) := by
    intro c i
    simp only [a, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [starRingEnd_self_apply]
    ring
  have hterm : ∀ (c : κ) (i : ι),
      (((p i)⁻¹ : ℝ) : ℂ) * (pvdampResidual F Ψ S m y w c i * star (a c i)) =
      ∑ l, Ψ j l * (star (S c l) *
        (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
    intro c i
    rw [hstar_a c i]
    calc
      (((p i)⁻¹ : ℝ) : ℂ) * (pvdampResidual F Ψ S m y w c i *
          ((m i : ℂ) * ∑ l, star (F i l) * (star (S c l) * Ψ j l)))
        = (((p i)⁻¹ : ℂ) * ((m i : ℂ) * pvdampResidual F Ψ S m y w c i)) *
            ∑ l, star (F i l) * (star (S c l) * Ψ j l) := by
            push_cast
            ring
      _ = (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i) *
            ∑ l, star (F i l) * (star (S c l) * Ψ j l) := by
            rw [hm_res c i]
      _ = ∑ l, Ψ j l * (star (S c l) *
            (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
  calc
    weightedDataGrad F Ψ S p m y w j
      = - ∑ c, ∑ i, (((p i)⁻¹ : ℝ) : ℂ) * (pvdampResidual F Ψ S m y w c i * star (a c i)) :=
          hgradC
    _ = - ∑ c, ∑ i, ∑ l, Ψ j l * (star (S c l) *
          (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ hterm c i
    _ = - ∑ i, ∑ c, ∑ l, Ψ j l * (star (S c l) *
          (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
          congr 1
          exact Finset.sum_comm
    _ = - ∑ i, ∑ l, ∑ c, Ψ j l * (star (S c l) *
          (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = - ∑ l, ∑ i, ∑ c, Ψ j l * (star (S c l) *
          (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
          congr 1
          exact Finset.sum_comm
    _ = - ∑ l, ∑ c, ∑ i, Ψ j l * (star (S c l) *
          (star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i))) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = - ∑ l, Ψ j l * ∑ c, star (S c l) *
          ∑ i, star (F i l) * (((p i)⁻¹ : ℂ) * pvdampResidual F Ψ S m y w c i) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = - Ψ.mulVec (zeroFilledEstimate F S p (pvdampResidual F Ψ S m y w)) j := rfl

/-- Lines 3–4 of Algorithm 1 compute an exact gradient descent step `r_k = r̃_k - ∇_{w̄} Φ(r̃_k)`
with unit step size on the `P^{-1}`-weighted data-consistency objective (Section II-C). -/
theorem pvdampLinearEst_eq_weightedGradStep [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (p : ι → ℝ) {m : ι → ℝ}
    (hm01 : ∀ i, m i = 0 ∨ m i = 1) {y : κ → ι → ℂ}
    (hmy : ∀ c i, (m i : ℂ) * y c i = y c i) (rTilde : ι → ℂ) (j : ι) :
    pvdampLinearEst F Ψ S p m y rTilde j =
      rTilde j - weightedDataGrad F Ψ S p m y rTilde j := by
  rw [weightedDataGrad_eq F Ψ S p hm01 hmy rTilde j, sub_neg_eq_add, pvdampLinearEst_apply]

end PVDAMPAlgorithm

end Papers.arxiv_2203_04180
