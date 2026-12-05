module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_09386.QuantumFisher

import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spreading Channels, No-Information-Loss Sandwich, and Appendices A–B

This module formalizes the spreading-channel optimality theorem of Section 1 together with
Appendices A and B of Górecki–Riccardi–Maccone, *Quantum metrology of noisy spreading channels*
(`arXiv:2208.09386`, `main.tex`):

* Exact pure-state survival probability Bures expansion (`unitary_survivalProb_bounds`;
  `main.tex:325`).
* Unitary-averaged spreading channel survival probability `spreadingSurvivalProb` and averaged
  pure-state QFI `spreadingAvgQFI`, proving `F_C(ρ_α, {Π₀, Π₁}) = F̄_Q + O(α)` as `α → 0⁺`
  (`spreadingChannel_selfProjection_isBigO`; `main.tex:260–287, 309–329`).
* No-information-loss sandwich theorem showing `F_Q(ρ_α) = F̄_Q + O(α)` and
  `F_C(α) - F_Q(α) = O(α)` (`qfi_sandwich_isBigO`; `main.tex:319–329`).
* Appendix A qubit QFI discontinuity at `α = 0` (`appendixAState`, `appendixASLD`,
  `appendixA_qfi_eq`, `appendixA_tendsto_four`, `appendixA_qfi_at_zero`; `main.tex:674–703`).
* Appendix B uniform phase-randomization symmetrization identity (`symmetrization_integral_eq`,
  `unitary_symmetrization_overlap`; `main.tex:717–729`).
-/

public section

namespace Papers.arxiv_2208_09386

open Cslib.Quantum Filter Finset MeasureTheory Asymptotics
open scoped ComplexOrder Matrix Topology

/-- Helper: spectral factorization `G = U * diagonal (fun j ↦ (λ_j : ℂ)) * Uᴴ`. -/
private lemma isHermitian_spectral_eq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    G = (hG.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j : ι ↦ (hG.eigenvalues j : ℂ)) *
      (hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hG.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  exact h.trans (congrArg (fun d ↦ (hG.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal d *
    (hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) (funext fun j ↦ rfl))

/-- Exact spectral identities for a unit vector `ψ` and Hermitian `G`:
`∑ w_j = 1` and `∑ w_j w_k (λ_j - λ_k)² = 2 Var_ψ(G)`. -/
private lemma spectral_weights_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (∑ j : ι, ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ ψ.ofLp) j‖ ^ 2 = 1) ∧
    (∑ j : ι, ∑ k : ι,
      ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ ψ.ofLp) j‖ ^ 2 *
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ ψ.ofLp) k‖ ^ 2 *
        (hG.eigenvalues j - hG.eigenvalues k) ^ 2 =
      2 * matrixVariance G ψ) := by
  let U : Matrix ι ι ℂ := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  let c : ι → ℂ := Uᴴ *ᵥ ψ.ofLp
  let w : ι → ℝ := fun j ↦ ‖c j‖ ^ 2
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hG.eigenvectorUnitary.2
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hG_spec := isHermitian_spectral_eq' hG
  have hstar_vec : star ψ.ofLp ᵥ* U = star c := by
    dsimp only [c]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hw_sum : ∑ j : ι, w j = 1 := by
    have hnorm : ((∑ j : ι, w j : ℝ) : ℂ) = star c ⬝ᵥ c := by
      simp only [w, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    have hcc : star c ⬝ᵥ c = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
      dsimp only [c]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hU_mul, Matrix.vecMul_one]
    have hψ1 : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
      rw [EuclideanSpace.star_dotProduct_self_eq_norm_sq, hψ, Complex.ofReal_one, one_pow]
    exact_mod_cast (hnorm.trans (hcc.trans hψ1))
  have hG1 : matrixExpect G ψ = ∑ j : ι, w j * hG.eigenvalues j := by
    rw [matrixExpect_eq]
    have hdot : star ψ.ofLp ⬝ᵥ (G *ᵥ ψ.ofLp) =
        ∑ j : ι, ((w j * hG.eigenvalues j : ℝ) : ℂ) := by
      calc
        star ψ.ofLp ⬝ᵥ (G *ᵥ ψ.ofLp)
          = star ψ.ofLp ⬝ᵥ
              ((U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)) * Uᴴ) *ᵥ ψ.ofLp) :=
              congrArg (fun M ↦ star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) hG_spec
        _ = star c ⬝ᵥ (Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)) *ᵥ c) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                hstar_vec]
        _ = ∑ j : ι, ((w j * hG.eigenvalues j : ℝ) : ℂ) := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have : (starRingEnd ℂ) (c j) * ((hG.eigenvalues j : ℂ) * c j) =
                  ((starRingEnd ℂ) (c j) * c j) * (hG.eigenvalues j : ℂ) := by ring
              rw [this, Complex.conj_mul']
              simp [w]
    rw [hdot, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hG2 : matrixExpect (G * G) ψ = ∑ j : ι, w j * (hG.eigenvalues j) ^ 2 := by
    rw [matrixExpect_eq]
    have hG2_spec : G * G =
        U * Matrix.diagonal (fun j ↦ ((hG.eigenvalues j : ℂ) ^ 2)) * Uᴴ := by
      calc
        G * G = (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)) * Uᴴ) :=
            congrArg₂ (· * ·) hG_spec hG_spec
        _ = U * (Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)) *
              ((Uᴴ * U) * Matrix.diagonal (fun j ↦ (hG.eigenvalues j : ℂ)))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ ((hG.eigenvalues j : ℂ) ^ 2)) * Uᴴ := by
              rw [hU_mul', Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 1; congr 1; congr 1; funext j; ring
    have hdot : star ψ.ofLp ⬝ᵥ ((G * G) *ᵥ ψ.ofLp) =
        ∑ j : ι, ((w j * (hG.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
      calc
        star ψ.ofLp ⬝ᵥ ((G * G) *ᵥ ψ.ofLp)
          = star ψ.ofLp ⬝ᵥ
              ((U * Matrix.diagonal (fun j ↦ ((hG.eigenvalues j : ℂ) ^ 2)) * Uᴴ) *ᵥ ψ.ofLp) :=
              congrArg (fun M ↦ star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) hG2_spec
        _ = star c ⬝ᵥ (Matrix.diagonal (fun j ↦ ((hG.eigenvalues j : ℂ) ^ 2)) *ᵥ c) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                hstar_vec]
        _ = ∑ j : ι, ((w j * (hG.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have : (starRingEnd ℂ) (c j) * (((hG.eigenvalues j : ℂ) ^ 2) * c j) =
                  ((starRingEnd ℂ) (c j) * c j) * ((hG.eigenvalues j : ℂ) ^ 2) := by ring
              rw [this, Complex.conj_mul']
              simp [w]
    rw [hdot, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨hw_sum, ?_⟩
  rw [matrixVariance_eq, hG1, hG2]
  have h1 : ∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues j) ^ 2 =
      (∑ j : ι, w j * (hG.eigenvalues j) ^ 2) * (∑ k : ι, w k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ j : ι, ∑ k : ι, w j * w k * (2 * hG.eigenvalues j * hG.eigenvalues k) =
      2 * (∑ j : ι, w j * hG.eigenvalues j) * (∑ k : ι, w k * hG.eigenvalues k) := by
    rw [Finset.mul_sum (a := 2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : ∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues k) ^ 2 =
      (∑ j : ι, w j) * (∑ k : ι, w k * (hG.eigenvalues k) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp :
      ∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues j - hG.eigenvalues k) ^ 2 =
        (∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues j) ^ 2) -
        (∑ j : ι, ∑ k : ι, w j * w k * (2 * hG.eigenvalues j * hG.eigenvalues k)) +
        (∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues k) ^ 2) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, h1, h2, h3, hw_sum]
  ring

/-! ### Spreading channel survival probability and average QFI (`main.tex:309–329`) -/

/-- The unitary-averaged spreading channel survival probability under self-projection onto `|ψ⟩`:
`p₀(α) = ∫ φ, Re(Tr(|ψ⟩⟨ψ| U_{α,φ} |ψ⟩⟨ψ| U_{α,φ}ᴴ)) ∂μ` (`main.tex:309–312`). -/
noncomputable def spreadingSurvivalProb {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    (U : Ω → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (α : ℝ) : ℝ :=
  ∫ φ : Ω,
    (pureState (applyMatrix (U φ) ψ) *
      unitaryPureState hG (applyMatrix (U φ) ψ) α).trace.re ∂μ

/-- Average pure-state QFI `F̄_Q = ∫ φ, 4 Var_{U_φ ψ}(G) ∂μ` over the random direction `φ`
(`main.tex:319`). -/
noncomputable def spreadingAvgQFI {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (G : Matrix ι ι ℂ)
    (U : Ω → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ∫ φ : Ω, 4 * matrixVariance G (applyMatrix (U φ) ψ) ∂μ

/-- Integral formula for `spreadingAvgQFI`. -/
theorem spreadingAvgQFI_eq_integral {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) (G : Matrix ι ι ℂ)
    (U : Ω → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    spreadingAvgQFI μ G U ψ =
      ∫ φ : Ω, 4 * matrixVariance G (applyMatrix (U φ) ψ) ∂μ := by rfl

/-- Helper: a function on `[0, ∞)` with `f 0 = 0` and nonnegative derivative on `[0, ∞)` is
nonnegative on `[0, ∞)`. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' s) s)
    (hnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hnn s (interior_subset hs))
  rw [← hf0]
  exact hmono Set.self_mem_Ici ht ht

/-- Elementary Taylor remainder for `cos`: `|cos x - (1 - x² / 2)| ≤ |x|³ / 6`. -/
private lemma abs_cos_sub_one_sub_sq_div_two_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 3 / 6 := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 3 / 6 := by
    have h0_le : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu ↦ by
      linarith [Real.sin_le hu]
    have h1_le : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu ↦
      nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2))
        (f' := fun s ↦ s - Real.sin s) (by simp)
        (fun s _ ↦ by
          have h := (Real.hasDerivAt_cos s).fun_sub
            ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2))
          convert h using 1; ring)
        h0_le hu
    have hcos_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u) := fun u hu ↦
      nonneg_of_hasDerivAt_nonneg (f := fun v ↦ Real.cos v - (1 - v))
        (f' := fun v ↦ 1 - Real.sin v) (by simp)
        (fun v _ ↦ by
          have h := (Real.hasDerivAt_cos v).fun_sub
            ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v))
          convert h using 1; ring)
        (fun v _ ↦ by linarith [Real.sin_le_one v]) hu
    have hg_le : ∀ s : ℝ, 0 ≤ s → 0 ≤ -s + s ^ 2 / 2 + Real.sin s := fun s hs ↦
      nonneg_of_hasDerivAt_nonneg (f := fun u ↦ -u + u ^ 2 / 2 + Real.sin u)
        (f' := fun u ↦ Real.cos u - (1 - u)) (by simp)
        (fun u _ ↦ by
          have h := (((hasDerivAt_id' u).neg).fun_add
            ((hasDerivAt_pow 2 u).div_const 2)).fun_add (Real.hasDerivAt_sin u)
          convert h using 1; ring)
        hcos_ge hs
    have h3_le : 0 ≤ (1 - t ^ 2 / 2 + t ^ 3 / 6) - Real.cos t :=
      nonneg_of_hasDerivAt_nonneg (f := fun s ↦ (1 - s ^ 2 / 2 + s ^ 3 / 6) - Real.cos s)
        (f' := fun s ↦ -s + s ^ 2 / 2 + Real.sin s) (by simp)
        (fun s _ ↦ by
          have h := (((hasDerivAt_const s (1 : ℝ)).fun_sub
            ((hasDerivAt_pow 2 s).div_const 2)).fun_add
            ((hasDerivAt_pow 3 s).div_const 6)).fun_sub (Real.hasDerivAt_cos s)
          convert h using 1; ring)
        hg_le ht
    have hlo := h1_le t ht
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h := hpos |x| (abs_nonneg x)
  rwa [Real.cos_abs, sq_abs] at h

/-- Elementary Taylor remainder for `sin`: `|sin x - x| ≤ |x|² / 2`. -/
private lemma abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 2 / 2 := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : |Real.sin t - t| ≤ t ^ 2 / 2 := by
    have h1 : Real.sin t ≤ t := Real.sin_le ht
    have hcos_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u) := fun u hu ↦
      nonneg_of_hasDerivAt_nonneg (f := fun v ↦ Real.cos v - (1 - v))
        (f' := fun v ↦ 1 - Real.sin v) (by simp)
        (fun v _ ↦ by
          have h := (Real.hasDerivAt_cos v).fun_sub
            ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v))
          convert h using 1; ring)
        (fun v _ ↦ by linarith [Real.sin_le_one v]) hu
    have h2 : 0 ≤ Real.sin t - t + t ^ 2 / 2 :=
      nonneg_of_hasDerivAt_nonneg (f := fun u ↦ Real.sin u - u + u ^ 2 / 2)
        (f' := fun s ↦ Real.cos s - (1 - s)) (by simp)
        (fun s _ ↦ by
          have h := ((Real.hasDerivAt_sin s).fun_sub (hasDerivAt_id' s)).fun_add
            ((hasDerivAt_pow 2 s).div_const 2)
          convert h using 1; ring)
        hcos_ge ht
    rw [abs_of_nonpos (by linarith)]
    linarith
  rcases le_or_gt 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hpos x hx
  · have h := hpos (-x) (by linarith)
    rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at h
    rwa [← abs_of_neg hx] at h

/-- **Pure-state survival probability Bures expansion** (`main.tex:325`): for every unit vector
`ψ` and Hermitian `G`,
`|p₀(α) - (1 - (1/4) F_Q α²)| ≤ (1/6) (∑_{j,k} |λ_j - λ_k|³) |α|³`
and `|p₀'(α) + (1/2) F_Q α| ≤ (1/2) (∑_{j,k} |λ_j - λ_k|³) α²`,
with constants depending only on the eigenvalues of `G` (uniform in `ψ`). -/
theorem unitary_survivalProb_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (α : ℝ) :
    let B := ∑ j : ι, ∑ k : ι, |hG.eigenvalues j - hG.eigenvalues k| ^ 3
    let F := 4 * matrixVariance G ψ
    (|(pureState ψ * unitaryPureState hG ψ α).trace.re - (1 - F / 4 * α ^ 2)| ≤ B / 6 * |α| ^ 3) ∧
    HasDerivAt (fun t ↦ (pureState ψ * unitaryPureState hG ψ t).trace.re)
      (-∑ j : ι, ∑ k : ι,
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ ψ.ofLp) j‖ ^ 2 *
          ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ ψ.ofLp) k‖ ^ 2 *
          (hG.eigenvalues j - hG.eigenvalues k) *
          Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k))) α ∧
    (|deriv (fun t ↦ (pureState ψ * unitaryPureState hG ψ t).trace.re) α - (-(F / 2) * α)| ≤
      B / 2 * α ^ 2) := by
  intro B F
  let U : Matrix ι ι ℂ := (hG.eigenvectorUnitary : Matrix ι ι ℂ)
  let w : ι → ℝ := fun j ↦ ‖(Uᴴ *ᵥ ψ.ofLp) j‖ ^ 2
  have hw_nonneg (j : ι) : 0 ≤ w j := sq_nonneg _
  obtain ⟨hw_sum, hvar⟩ := spectral_weights_variance hG hψ
  have hw_le_one (j : ι) : w j ≤ 1 := by
    rw [← hw_sum]
    exact Finset.single_le_sum (f := w) (fun i _ ↦ hw_nonneg i) (Finset.mem_univ j)
  have hww_le_one (j k : ι) : w j * w k ≤ 1 := by
    nlinarith [hw_nonneg j, hw_nonneg k, hw_le_one j, hw_le_one k]
  have h1 : |(pureState ψ * unitaryPureState hG ψ α).trace.re - (1 - F / 4 * α ^ 2)| ≤
      B / 6 * |α| ^ 3 := by
    rw [unitary_survivalProb_eq_sum_cos hG ψ α]
    have hmain : 1 - F / 4 * α ^ 2 =
        ∑ j : ι, ∑ k : ι,
          w j * w k * (1 - (α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2) := by
      have hsum1 : ∑ j : ι, ∑ k : ι, w j * w k = 1 := by
        have hw_sum' : ∑ j : ι, w j = 1 := hw_sum
        calc
          ∑ j : ι, ∑ k : ι, w j * w k
            = ∑ j : ι, w j * ∑ k : ι, w k :=
                Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 1 := by simp only [hw_sum', mul_one]
      have hsum2 : ∑ j : ι, ∑ k : ι,
          w j * w k * ((α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2) =
          F / 4 * α ^ 2 := by
        have hfact : ∑ j : ι, ∑ k : ι,
            w j * w k * ((α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2) =
            (α ^ 2 / 2) * ∑ j : ι, ∑ k : ι,
              w j * w k * (hG.eigenvalues j - hG.eigenvalues k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfact, hvar]
        dsimp only [F]
        ring
      have hsplit : ∑ j : ι, ∑ k : ι,
          w j * w k * (1 - (α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2) =
          (∑ j : ι, ∑ k : ι, w j * w k) -
          (∑ j : ι, ∑ k : ι,
            w j * w k * ((α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2)) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit, hsum1, hsum2]
    rw [hmain, ← Finset.sum_sub_distrib]
    have hsub :
        ∑ j : ι, (∑ k : ι, w j * w k * Real.cos (α * (hG.eigenvalues j - hG.eigenvalues k)) -
            ∑ k : ι, w j * w k * (1 - (α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2)) =
        ∑ j : ι, ∑ k : ι, w j * w k *
          (Real.cos (α * (hG.eigenvalues j - hG.eigenvalues k)) -
            (1 - (α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]
    calc
      |∑ j : ι, ∑ k : ι, w j * w k *
          (Real.cos (α * (hG.eigenvalues j - hG.eigenvalues k)) -
            (1 - (α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2))|
        ≤ ∑ j : ι, ∑ k : ι, w j * w k *
            |Real.cos (α * (hG.eigenvalues j - hG.eigenvalues k)) -
              (1 - (α * (hG.eigenvalues j - hG.eigenvalues k)) ^ 2 / 2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nonneg j) (hw_nonneg k))]
      _ ≤ ∑ j : ι, ∑ k : ι,
            1 * (|α * (hG.eigenvalues j - hG.eigenvalues k)| ^ 3 / 6) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have hrem := abs_cos_sub_one_sub_sq_div_two_le (α * (hG.eigenvalues j - hG.eigenvalues k))
          exact mul_le_mul (hww_le_one j k) hrem (abs_nonneg _) zero_le_one
      _ = B / 6 * |α| ^ 3 := by
          dsimp only [B]
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [one_mul, abs_mul, mul_pow]
          ring
  have h2 : HasDerivAt (fun t ↦ (pureState ψ * unitaryPureState hG ψ t).trace.re)
      (-∑ j : ι, ∑ k : ι,
        w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
          Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k))) α := by
    have hfun : (fun t ↦ (pureState ψ * unitaryPureState hG ψ t).trace.re) =
        fun t ↦ ∑ j : ι, ∑ k : ι, w j * w k *
          Real.cos (t * (hG.eigenvalues j - hG.eigenvalues k)) :=
      funext fun t ↦ unitary_survivalProb_eq_sum_cos hG ψ t
    rw [hfun]
    have hsum : HasDerivAt
        (fun t ↦ ∑ j : ι, ∑ k : ι, w j * w k *
          Real.cos (t * (hG.eigenvalues j - hG.eigenvalues k)))
        (∑ j : ι, ∑ k : ι, -(w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
          Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k)))) α := by
      refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (hG.eigenvalues j - hG.eigenvalues k))
          (hG.eigenvalues j - hG.eigenvalues k) α := by
        simpa using (hasDerivAt_id' α).mul_const (hG.eigenvalues j - hG.eigenvalues k)
      have hc := (Real.hasDerivAt_cos (α * (hG.eigenvalues j - hG.eigenvalues k))).comp α hlin
      have hm := hc.const_mul (w j * w k)
      have hder : w j * w k * (-Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k)) *
          (hG.eigenvalues j - hG.eigenvalues k)) =
          -(w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
            Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k))) := by ring
      rwa [hder] at hm
    simpa only [Finset.sum_neg_distrib] using hsum
  have h3 : |deriv (fun t ↦ (pureState ψ * unitaryPureState hG ψ t).trace.re) α - (-(F / 2) * α)| ≤
      B / 2 * α ^ 2 := by
    rw [h2.deriv]
    have hmain : -(F / 2) * α =
        -∑ j : ι, ∑ k : ι,
          w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
            (α * (hG.eigenvalues j - hG.eigenvalues k)) := by
      have hfact : ∑ j : ι, ∑ k : ι,
          w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
            (α * (hG.eigenvalues j - hG.eigenvalues k)) =
          α * ∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues j - hG.eigenvalues k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfact, hvar]
      dsimp only [F]
      ring
    rw [hmain, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    have hsub :
        ∑ j : ι, (∑ k : ι, w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
              (α * (hG.eigenvalues j - hG.eigenvalues k)) -
            ∑ k : ι, w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
              Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k))) =
        ∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
          (α * (hG.eigenvalues j - hG.eigenvalues k) -
            Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]
    calc
      |∑ j : ι, ∑ k : ι, w j * w k * (hG.eigenvalues j - hG.eigenvalues k) *
          (α * (hG.eigenvalues j - hG.eigenvalues k) -
            Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k)))|
        ≤ ∑ j : ι, ∑ k : ι,
            w j * w k * |hG.eigenvalues j - hG.eigenvalues k| *
              |Real.sin (α * (hG.eigenvalues j - hG.eigenvalues k)) -
                α * (hG.eigenvalues j - hG.eigenvalues k)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hw_nonneg j) (hw_nonneg k)),
            abs_sub_comm (α * (hG.eigenvalues j - hG.eigenvalues k))]
      _ ≤ ∑ j : ι, ∑ k : ι,
            1 * |hG.eigenvalues j - hG.eigenvalues k| *
              (|α * (hG.eigenvalues j - hG.eigenvalues k)| ^ 2 / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have hrem := abs_sin_sub_le (α * (hG.eigenvalues j - hG.eigenvalues k))
          have hmul1 : w j * w k * |hG.eigenvalues j - hG.eigenvalues k| ≤
              1 * |hG.eigenvalues j - hG.eigenvalues k| :=
            mul_le_mul_of_nonneg_right (hww_le_one j k) (abs_nonneg _)
          exact mul_le_mul hmul1 hrem (abs_nonneg _) (by positivity)
      _ = B / 2 * α ^ 2 := by
          dsimp only [B]
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [one_mul, abs_mul, mul_pow, sq_abs]
          ring
  exact ⟨h1, h2, h3⟩

/-- **Unitary-averaged spreading channel optimality** (`main.tex:260–287, 309–329`):
for a probability measure `μ`, unitary family `U : Ω → Matrix ι ι ℂ`, Hermitian generator `G`,
and unit input state `ψ` with positive averaged QFI `F̄_Q = spreadingAvgQFI μ G U ψ > 0`,
the binary self-projection Fisher information onto `|ψ⟩` satisfies
`F_C(α) = F̄_Q + O(α)` as `α → 0⁺`. -/
theorem spreadingChannel_selfProjection_isBigO {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    {U : Ω → Matrix ι ι ℂ} (hU_unitary : ∀ φ, U φ ∈ Matrix.unitaryGroup ι ℂ)
    (hU_meas : ∀ i j, Measurable (fun φ ↦ U φ i j))
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (hF_pos : 0 < spreadingAvgQFI μ G U ψ) :
    (fun α ↦ binaryFisherInfo (spreadingSurvivalProb μ hG U ψ) α -
      spreadingAvgQFI μ G U ψ) =O[𝓝[>] (0 : ℝ)] id := by
  let B : ℝ := ∑ j : ι, ∑ k : ι, |hG.eigenvalues j - hG.eigenvalues k| ^ 3
  let B₁ : ℝ := ∑ j : ι, ∑ k : ι, |hG.eigenvalues j - hG.eigenvalues k|
  let pφ : Ω → ℝ → ℝ := fun φ t ↦
    (pureState (applyMatrix (U φ) ψ) * unitaryPureState hG (applyMatrix (U φ) ψ) t).trace.re
  let dpφ : Ω → ℝ → ℝ := fun φ t ↦
    -∑ j : ι, ∑ k : ι,
      ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 *
        (hG.eigenvalues j - hG.eigenvalues k) *
        Real.sin (t * (hG.eigenvalues j - hG.eigenvalues k))
  have hnorm_Uψ (φ : Ω) : ‖applyMatrix (U φ) ψ‖ = 1 := by
    rw [norm_applyMatrix_of_mem_unitaryGroup (hU_unitary φ), hψ]
  have hw_le (φ : Ω) (j : ι) :
      ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 ≤ 1 := by
    have hw_sum := (spectral_weights_variance hG (hnorm_Uψ φ)).1
    rw [← hw_sum]
    exact Finset.single_le_sum
      (f := fun i ↦
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hww_le (φ : Ω) (j k : ι) :
      ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 ≤ 1 := by
    have hnj : 0 ≤
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 :=
      sq_nonneg _
    have hnk : 0 ≤
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 :=
      sq_nonneg _
    nlinarith [hw_le φ j, hw_le φ k]
  have hmeas_c (j : ι) : Measurable (fun φ ↦
      ((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j) := by
    simp only [applyMatrix_ofLp, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun a _ ↦ ?_
    refine measurable_const.mul (Finset.measurable_sum _ fun b _ ↦ ?_)
    exact (hU_meas a b).mul measurable_const
  have hmeas_p (t : ℝ) : Measurable (fun φ ↦ pφ φ t) := by
    have heq : (fun φ ↦ pφ φ t) = fun φ ↦ ∑ j : ι, ∑ k : ι,
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
          ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 *
          Real.cos (t * (hG.eigenvalues j - hG.eigenvalues k)) :=
      funext fun φ ↦ unitary_survivalProb_eq_sum_cos hG (applyMatrix (U φ) ψ) t
    rw [heq]
    refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
    exact (((hmeas_c j).norm.pow_const 2).mul ((hmeas_c k).norm.pow_const 2)).mul measurable_const
  have hmeas_dp (t : ℝ) : Measurable (fun φ ↦ dpφ φ t) := by
    refine Measurable.neg (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_)
    exact ((((hmeas_c j).norm.pow_const 2).mul ((hmeas_c k).norm.pow_const 2)).mul
      measurable_const).mul measurable_const
  have hmeas_F : Measurable (fun φ ↦ 4 * matrixVariance G (applyMatrix (U φ) ψ)) := by
    have heq : (fun φ ↦ 4 * matrixVariance G (applyMatrix (U φ) ψ)) = fun φ ↦
        2 * ∑ j : ι, ∑ k : ι,
          ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
            ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 *
            (hG.eigenvalues j - hG.eigenvalues k) ^ 2 := by
      funext φ
      linarith [(spectral_weights_variance hG (hnorm_Uψ φ)).2]
    rw [heq]
    refine measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_)
    exact (((hmeas_c j).norm.pow_const 2).mul ((hmeas_c k).norm.pow_const 2)).mul measurable_const
  have hint_p (t : ℝ) : Integrable (fun φ ↦ pφ φ t) μ := by
    refine Integrable.of_bound (hmeas_p t).aestronglyMeasurable
      (Fintype.card ι * Fintype.card ι : ℝ) (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [show pφ φ t = _ from unitary_survivalProb_eq_sum_cos hG (applyMatrix (U φ) ψ) t,
      Real.norm_eq_abs]
    calc
      |∑ j : ι, ∑ k : ι,
          ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
            ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 *
            Real.cos (t * (hG.eigenvalues j - hG.eigenvalues k))|
        ≤ ∑ j : ι, ∑ k : ι, (1 : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          nlinarith [hww_le φ j k, Real.abs_cos_le_one (t * (hG.eigenvalues j - hG.eigenvalues k)),
            abs_nonneg (Real.cos (t * (hG.eigenvalues j - hG.eigenvalues k))),
            sq_nonneg ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖,
            sq_nonneg ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖]
      _ = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) := by simp
  have hdp_bound (φ : Ω) (t : ℝ) : ‖dpφ φ t‖ ≤ B₁ := by
    rw [Real.norm_eq_abs]
    dsimp only [dpφ, B₁]
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have h2 : |Real.sin (t * (hG.eigenvalues j - hG.eigenvalues k))| ≤ 1 := Real.abs_sin_le_one _
    calc
      _ ≤ 1 * |hG.eigenvalues j - hG.eigenvalues k| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hww_le φ j k) (abs_nonneg _)) h2
          (abs_nonneg _) (by positivity)
      _ = |hG.eigenvalues j - hG.eigenvalues k| := by ring
  have hint_F : Integrable (fun φ ↦ 4 * matrixVariance G (applyMatrix (U φ) ψ)) μ := by
    let B₂ : ℝ := 2 * ∑ j : ι, ∑ k : ι, (hG.eigenvalues j - hG.eigenvalues k) ^ 2
    refine Integrable.of_bound hmeas_F.aestronglyMeasurable B₂
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    have hvar := (spectral_weights_variance hG (hnorm_Uψ φ)).2
    have hnn : 0 ≤ 4 * matrixVariance G (applyMatrix (U φ) ψ) := by
      have : 0 ≤ ∑ j : ι, ∑ k : ι,
          ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
            ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 *
            (hG.eigenvalues j - hG.eigenvalues k) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : ∑ j : ι, ∑ k : ι,
        ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) j‖ ^ 2 *
          ‖((hG.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (applyMatrix (U φ) ψ).ofLp) k‖ ^ 2 *
          (hG.eigenvalues j - hG.eigenvalues k) ^ 2 ≤
        ∑ j : ι, ∑ k : ι, (hG.eigenvalues j - hG.eigenvalues k) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      nlinarith [hww_le φ j k, sq_nonneg (hG.eigenvalues j - hG.eigenvalues k)]
    dsimp only [B₂]
    linarith
  have hderiv_all (α : ℝ) :
      HasDerivAt (spreadingSurvivalProb μ hG U ψ) (∫ φ, dpφ φ α ∂μ) α := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t φ ↦ pφ φ t) (F' := fun t φ ↦ dpφ φ t) (x₀ := α) (s := Set.univ)
      (bound := fun _ ↦ B₁) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hmeas_p t).aestronglyMeasurable)
      (hint_p α)
      ((hmeas_dp α).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ t _ ↦ hdp_bound φ t)
      (integrable_const B₁)
      (Filter.Eventually.of_forall fun φ t _ ↦ (unitary_survivalProb_bounds hG (hnorm_Uψ φ) t).2.1)
    exact h.2
  have hdiff : ∀ᶠ α in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (spreadingSurvivalProb μ hG U ψ) α :=
    Filter.Eventually.of_forall fun α ↦ (hderiv_all α).differentiableAt
  have hp₀_bigO :
      (fun α ↦ spreadingSurvivalProb μ hG U ψ α -
        (1 - spreadingAvgQFI μ G U ψ / 4 * α ^ 2)) =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 3 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨B / 6, Filter.Eventually.of_forall fun α ↦ ?_⟩
    have hmain : 1 - spreadingAvgQFI μ G U ψ / 4 * α ^ 2 =
        ∫ φ, (1 - (4 * matrixVariance G (applyMatrix (U φ) ψ)) / 4 * α ^ 2) ∂μ := by
      rw [integral_sub (integrable_const 1) ((hint_F.div_const 4).mul_const (α ^ 2)),
        integral_const, probReal_univ, one_smul]
      congr 1
      rw [integral_mul_const, integral_div]
      rfl
    have hsub : spreadingSurvivalProb μ hG U ψ α -
        (1 - spreadingAvgQFI μ G U ψ / 4 * α ^ 2) =
        ∫ φ, (pφ φ α - (1 - (4 * matrixVariance G (applyMatrix (U φ) ψ)) / 4 * α ^ 2)) ∂μ := by
      rw [hmain]
      exact (integral_sub (hint_p α)
        ((integrable_const 1).sub ((hint_F.div_const 4).mul_const (α ^ 2)))).symm
    rw [hsub]
    calc
      ‖∫ φ, (pφ φ α - (1 - (4 * matrixVariance G (applyMatrix (U φ) ψ)) / 4 * α ^ 2)) ∂μ‖
        ≤ ∫ φ, ‖pφ φ α - (1 - (4 * matrixVariance G (applyMatrix (U φ) ψ)) / 4 * α ^ 2)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _φ, B / 6 * |α| ^ 3 ∂μ := by
          refine integral_mono ?_ (integrable_const _) fun φ ↦ ?_
          · exact ((hint_p α).sub
              ((integrable_const 1).sub ((hint_F.div_const 4).mul_const (α ^ 2)))).norm
          · simpa only [Real.norm_eq_abs] using (unitary_survivalProb_bounds hG (hnorm_Uψ φ) α).1
      _ = B / 6 * ‖α ^ 3‖ := by
          rw [integral_const, probReal_univ, one_smul, norm_pow, Real.norm_eq_abs]
  have hdp₀_bigO :
      (fun α ↦ deriv (spreadingSurvivalProb μ hG U ψ) α -
        (-(spreadingAvgQFI μ G U ψ / 2) * α)) =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨B / 2, Filter.Eventually.of_forall fun α ↦ ?_⟩
    have hmain : -(spreadingAvgQFI μ G U ψ / 2) * α =
        ∫ φ, (-((4 * matrixVariance G (applyMatrix (U φ) ψ)) / 2) * α) ∂μ := by
      rw [integral_mul_const, integral_neg, integral_div]
      rfl
    have hint_dp : Integrable (fun φ ↦ dpφ φ α) μ :=
      Integrable.of_bound (hmeas_dp α).aestronglyMeasurable B₁
        (Filter.Eventually.of_forall fun φ ↦ hdp_bound φ α)
    have hsub : deriv (spreadingSurvivalProb μ hG U ψ) α -
        (-(spreadingAvgQFI μ G U ψ / 2) * α) =
        ∫ φ, (dpφ φ α - (-((4 * matrixVariance G (applyMatrix (U φ) ψ)) / 2) * α)) ∂μ := by
      rw [(hderiv_all α).deriv, hmain]
      exact (integral_sub hint_dp ((hint_F.div_const 2).neg.mul_const α)).symm
    rw [hsub]
    calc
      ‖∫ φ, (dpφ φ α - (-((4 * matrixVariance G (applyMatrix (U φ) ψ)) / 2) * α)) ∂μ‖
        ≤ ∫ φ, ‖dpφ φ α - (-((4 * matrixVariance G (applyMatrix (U φ) ψ)) / 2) * α)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _φ, B / 2 * α ^ 2 ∂μ := by
          refine integral_mono ?_ (integrable_const _) fun φ ↦ ?_
          · exact (hint_dp.sub ((hint_F.div_const 2).neg.mul_const α)).norm
          · have hb := unitary_survivalProb_bounds hG (hnorm_Uψ φ) α
            have hderiv_eq : deriv (fun t ↦ pφ φ t) α = dpφ φ α := hb.2.1.deriv
            rw [Real.norm_eq_abs, ← hderiv_eq]
            exact hb.2.2
      _ = B / 2 * ‖α ^ 2‖ := by
          rw [integral_const, probReal_univ, one_smul, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg α)]
  exact binaryFisherInfo_sub_isBigO hF_pos hdiff hp₀_bigO hdp₀_bigO

/-- **No-information-loss sandwich theorem** (`main.tex:319–329`): whenever `F_C(α) ≤ F_Q(α) ≤ F̄_Q`
near `α → 0⁺` and `F_C(α) = F̄_Q + O(α)`, both `F_Q(α) = F̄_Q + O(α)` (so no information is lost
under averaging over `φ`) and `F_C(α) - F_Q(α) = O(α)`. -/
theorem qfi_sandwich_isBigO {F_C F_Q : ℝ → ℝ} {Fbar : ℝ}
    (hlower : ∀ᶠ α in 𝓝[>] (0 : ℝ), F_C α ≤ F_Q α)
    (hupper : ∀ᶠ α in 𝓝[>] (0 : ℝ), F_Q α ≤ Fbar)
    (hFC : (fun α ↦ F_C α - Fbar) =O[𝓝[>] (0 : ℝ)] id) :
    ((fun α ↦ F_Q α - Fbar) =O[𝓝[>] (0 : ℝ)] id) ∧
    ((fun α ↦ F_C α - F_Q α) =O[𝓝[>] (0 : ℝ)] id) := by
  rw [Asymptotics.isBigO_iff] at hFC
  obtain ⟨C, hC⟩ := hFC
  have h1 : (fun α ↦ F_Q α - Fbar) =O[𝓝[>] (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hlower, hupper, hC] with α hl hu hc
    rw [Real.norm_eq_abs] at hc ⊢
    rw [abs_of_nonpos (by linarith)]
    have hc' : Fbar - F_C α ≤ C * ‖id α‖ := by
      have := (abs_le.mp hc).1
      linarith
    linarith
  have h2 : (fun α ↦ F_C α - F_Q α) =O[𝓝[>] (0 : ℝ)] id := by
    have h := (Asymptotics.isBigO_iff.mpr ⟨C, hC⟩).sub h1
    simpa [sub_sub_sub_cancel_right] using h
  exact ⟨h1, h2⟩

/-! ### Appendix A: Discontinuity of QFI at `α = 0` (`main.tex:674–703`) -/

/-- The qubit family `ρ_α = α² |0⟩⟨0| + (1 - α²) |1⟩⟨1|` (`main.tex:682–684`). -/
noncomputable def appendixAState (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((α ^ 2 : ℝ) : ℂ), ((1 - α ^ 2 : ℝ) : ℂ)]

/-- The explicit SLD `L_α = (2/α)|0⟩⟨0| - (2α/(1 - α²))|1⟩⟨1|` for `0 < |α| < 1`
(`main.tex:686–688`). -/
noncomputable def appendixASLD (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((2 / α : ℝ) : ℂ), ((-(2 * α / (1 - α ^ 2)) : ℝ) : ℂ)]

/-- `appendixAState α` is a valid density matrix for `|α| ≤ 1` (`main.tex:683`). -/
theorem isDensityMatrix_appendixAState {α : ℝ} (hα : |α| ≤ 1) :
    IsDensityMatrix (appendixAState α) := by
  have hsq : α ^ 2 ≤ 1 := by nlinarith [abs_le.mp hα]
  refine ⟨?_, ?_⟩
  · rw [appendixAState, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · rw [Complex.nonneg_iff]
      change 0 ≤ ((α ^ 2 : ℝ) : ℂ).re ∧ 0 = ((α ^ 2 : ℝ) : ℂ).im
      rw [Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg α, rfl⟩
    · rw [Complex.nonneg_iff]
      change 0 ≤ ((1 - α ^ 2 : ℝ) : ℂ).re ∧ 0 = ((1 - α ^ 2 : ℝ) : ℂ).im
      rw [Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith, rfl⟩
  · simp [appendixAState, Matrix.trace, Fin.sum_univ_two]

/-- `appendixASLD α` is an exact SLD of `appendixAState` for `α ≠ 0` and `α² ≠ 1`
(`main.tex:686–688`). -/
theorem isSLD_appendixASLD {α : ℝ} (hα0 : α ≠ 0) (hα1 : 1 - α ^ 2 ≠ 0) :
    IsSLD appendixAState (appendixASLD α) α := by
  refine ⟨?_, ?_⟩
  · rw [appendixASLD, Matrix.isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> dsimp only <;> simp [IsSelfAdjoint, Complex.conj_ofReal]
  · rw [hasEntryDerivAt_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · have hfun : (fun t : ℝ ↦ appendixAState t 0 0) = fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) := by
        funext t; simp [appendixAState]
      have hval : ((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α +
          appendixAState α * appendixASLD α)) 0 0 = ((2 * α : ℝ) : ℂ) := by
        simp only [appendixASLD, appendixAState, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
          Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul]
        have hα0c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
        push_cast
        field_simp
        ring
      change HasDerivAt (fun t ↦ appendixAState t 0 0)
        (((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α + appendixAState α * appendixASLD α)) 0 0)
        α
      rw [hfun, hval]
      simpa using (hasDerivAt_pow 2 α).ofReal_comp
    · have hfun : (fun t : ℝ ↦ appendixAState t 0 1) = fun _ ↦ 0 := by
        funext t; simp [appendixAState]
      have hval : ((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α +
          appendixAState α * appendixASLD α)) 0 1 = 0 := by
        simp [appendixASLD, appendixAState, Matrix.diagonal_mul_diagonal]
      change HasDerivAt (fun t ↦ appendixAState t 0 1)
        (((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α + appendixAState α * appendixASLD α)) 0 1)
        α
      rw [hfun, hval]
      exact hasDerivAt_const α 0
    · have hfun : (fun t : ℝ ↦ appendixAState t 1 0) = fun _ ↦ 0 := by
        funext t; simp [appendixAState]
      have hval : ((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α +
          appendixAState α * appendixASLD α)) 1 0 = 0 := by
        simp [appendixASLD, appendixAState, Matrix.diagonal_mul_diagonal]
      change HasDerivAt (fun t ↦ appendixAState t 1 0)
        (((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α + appendixAState α * appendixASLD α)) 1 0)
        α
      rw [hfun, hval]
      exact hasDerivAt_const α 0
    · have hfun : (fun t : ℝ ↦ appendixAState t 1 1) = fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) := by
        funext t; simp [appendixAState]
      have hval : ((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α +
          appendixAState α * appendixASLD α)) 1 1 = ((-(2 * α) : ℝ) : ℂ) := by
        simp only [appendixASLD, appendixAState, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
          Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
          smul_eq_mul]
        have hα1c : (1 - (α : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hα1
        push_cast
        field_simp
        ring
      change HasDerivAt (fun t ↦ appendixAState t 1 1)
        (((2⁻¹ : ℂ) • (appendixASLD α * appendixAState α + appendixAState α * appendixASLD α)) 1 1)
        α
      rw [hfun, hval]
      simpa using ((hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_pow 2 α)).ofReal_comp

/-- **Appendix A QFI formula** (`main.tex:690–692`):
`F_Q(ρ_α) = 4 + 4 α² / (1 - α²)` for `α ≠ 0, 1 - α² ≠ 0`. -/
theorem appendixA_qfi_eq {α : ℝ} (hα0 : α ≠ 0) (hα1 : 1 - α ^ 2 ≠ 0) :
    quantumFisherInfo (appendixAState α) (appendixASLD α) = 4 + 4 * α ^ 2 / (1 - α ^ 2) := by
  rw [quantumFisherInfo_eq]
  unfold appendixAState appendixASLD
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply,
    Matrix.diagonal_apply_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_cast
  field_simp
  ring

/-- **Right-hand limit of Appendix A QFI** (`main.tex:693`): `lim_{α → 0⁺} F_Q(ρ_α) = 4`. -/
theorem appendixA_tendsto_four :
    Tendsto (fun α ↦ quantumFisherInfo (appendixAState α) (appendixASLD α))
      (𝓝[>] (0 : ℝ)) (𝓝 4) := by
  have heq : (fun α ↦ quantumFisherInfo (appendixAState α) (appendixASLD α)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun α ↦ 4 + 4 * α ^ 2 / (1 - α ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with α hα
    exact appendixA_qfi_eq hα.1.ne' (by nlinarith [hα.1, hα.2])
  have hlim : Tendsto (fun α : ℝ ↦ 4 + 4 * α ^ 2 / (1 - α ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ 4 + 4 * α ^ 2 / (1 - α ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' heq.symm

/-- **Appendix A QFI discontinuity at `α = 0`** (`main.tex:693–695`): at `α = 0`, `L = 0` is an
SLD. -/
theorem appendixA_isSLD_zero : IsSLD appendixAState 0 0 := by
  refine ⟨Matrix.isHermitian_zero, ?_⟩
  rw [hasEntryDerivAt_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · have hfun : (fun t : ℝ ↦ appendixAState t 0 0) = fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) := by
      funext t; simp [appendixAState]
    change HasDerivAt (fun t ↦ appendixAState t 0 0)
      (((2⁻¹ : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) * appendixAState 0 +
        appendixAState 0 * (0 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0) 0
    rw [hfun]
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).ofReal_comp
  · have hfun : (fun t : ℝ ↦ appendixAState t 0 1) = fun _ ↦ 0 := by
      funext t; simp [appendixAState]
    change HasDerivAt (fun t ↦ appendixAState t 0 1)
      (((2⁻¹ : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) * appendixAState 0 +
        appendixAState 0 * (0 : Matrix (Fin 2) (Fin 2) ℂ))) 0 1) 0
    rw [hfun]; simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · have hfun : (fun t : ℝ ↦ appendixAState t 1 0) = fun _ ↦ 0 := by
      funext t; simp [appendixAState]
    change HasDerivAt (fun t ↦ appendixAState t 1 0)
      (((2⁻¹ : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) * appendixAState 0 +
        appendixAState 0 * (0 : Matrix (Fin 2) (Fin 2) ℂ))) 1 0) 0
    rw [hfun]; simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · have hfun : (fun t : ℝ ↦ appendixAState t 1 1) = fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) := by
      funext t; simp [appendixAState]
    change HasDerivAt (fun t ↦ appendixAState t 1 1)
      (((2⁻¹ : ℂ) • ((0 : Matrix (Fin 2) (Fin 2) ℂ) * appendixAState 0 +
        appendixAState 0 * (0 : Matrix (Fin 2) (Fin 2) ℂ))) 1 1) 0
    rw [hfun]
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))).ofReal_comp

/-- Every SLD `L` of `appendixAState` at `α = 0` yields `quantumFisherInfo (appendixAState 0) L = 0`
(`main.tex:693–695`). -/
theorem appendixA_qfi_at_zero (L : Matrix (Fin 2) (Fin 2) ℂ) (hL : IsSLD appendixAState L 0) :
    quantumFisherInfo (appendixAState 0) L = 0 := by
  have hzero (i j : Fin 2) :
      ((2⁻¹ : ℂ) • (L * appendixAState 0 + appendixAState 0 * L)) i j = 0 := by
    have h1 := (hasEntryDerivAt_iff.mp hL.hasDerivAt) i j
    have h2 := (hasEntryDerivAt_iff.mp appendixA_isSLD_zero.hasDerivAt) i j
    simpa using h1.unique h2
  have h01 : L 0 1 = 0 := by
    simpa [appendixAState, Matrix.mul_apply, Fin.sum_univ_two] using hzero 0 1
  have h10 : L 1 0 = 0 := by
    simpa [appendixAState, Matrix.mul_apply, Fin.sum_univ_two] using hzero 1 0
  have h11 : L 1 1 = 0 := by
    have h := hzero 1 1
    simp only [appendixAState, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, zero_mul, mul_one, one_mul, zero_add] at h
    linear_combination h
  rw [quantumFisherInfo_eq]
  simp [appendixAState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    h01, h10, h11]

/-! ### Appendix B: Phase-randomization symmetrization (`main.tex:717–729`) -/

/-- **Appendix B symmetrization integral identity** (`main.tex:723–727`): for any `2π`-periodic
function `g : ℝ → ℝ` and any probability distribution `μ` on `ℝ`, averaging `g(θ + φ)`
over uniform `θ ∈ [0, 2π]` and `φ ~ μ` yields the uniform average of `g`, independent of `μ`. -/
theorem symmetrization_integral_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg_per : Function.Periodic g (2 * Real.pi)) :
    ∫ φ : ℝ, ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + φ)) ∂μ =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  have hshift (φ : ℝ) :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + φ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have h1 := intervalIntegral.integral_comp_add_right g φ (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add, add_comm (2 * Real.pi) φ] at h1
    rw [h1]
    simpa [zero_add] using hg_per.intervalIntegral_add_eq φ 0
  simp_rw [hshift]
  rw [integral_const, probReal_univ, one_smul]

/-- Operator-level Appendix B rotation identity (`main.tex:720–727`): for any unitary
representation `U : ℝ → Matrix ι ι ℂ` satisfying `U (θ + φ) = U φ * U θ`, rotating the initial
state and measurement by `U θ` shifts the channel angle `φ ↦ θ + φ`. -/
theorem unitary_symmetrization_overlap {ι : Type*} [Fintype ι]
    {U : ℝ → Matrix ι ι ℂ} (hU_add : ∀ θ φ, U (θ + φ) = U φ * U θ)
    (ψ : EuclideanSpace ℂ ι) (θ φ : ℝ) :
    applyMatrix (U φ) (applyMatrix (U θ) ψ) = applyMatrix (U (θ + φ)) ψ := by
  ext i
  simp only [applyMatrix_ofLp, hU_add θ φ, Matrix.mulVec_mulVec]

end Papers.arxiv_2208_09386
