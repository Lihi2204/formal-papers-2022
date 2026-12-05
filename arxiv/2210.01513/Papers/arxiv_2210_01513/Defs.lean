module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter L. Bartlett, Philip M. Long, Olivier
   Bousquet, "The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting
   Towards Wide Minima", arXiv:2210.01513 (v2), https://arxiv.org/abs/2210.01513. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sharpness-Aware Minimization: Core Definitions and Quadratic Gradient Recurrence

This module defines the discrete-time Sharpness-Aware Minimization (SAM) update on
`EuclideanSpace ℝ (Fin d)`, the diagonal quadratic loss `ℓ(w) = (1/2) wᵀ Λ w`, the induced
gradient-space recurrence `v_{t+1} = (I - η Λ - (η ρ / ‖v_t‖) Λ²) v_t`, the characteristic
scalar quantities `γ_i`, `β_i`, `α_i`, `b`, `μ`, `δ_t`, `s_t`, and `[z]_+`, and the canonical
Euclidean coordinate Hessian matrix `∇² ℓ(w)`.

## Main declarations

* `Papers.«arxiv-2210.01513».samStep`: single SAM update step `w - η ∇ℓ(w + ρ ∇ℓ(w)/‖∇ℓ(w)‖)`.
* `Papers.«arxiv-2210.01513».samIter`: iterate sequence `w_t` produced by `samStep`.
* `Papers.«arxiv-2210.01513».diagCLM`: diagonal continuous linear operator `diag(λ_1, …, λ_d)`
  on `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2210.01513».quadLoss`: diagonal quadratic objective `ℓ(w) = (1/2) wᵀ Λ w`.
* `Papers.«arxiv-2210.01513».samGradStep`, `Papers.«arxiv-2210.01513».samGradIter`: gradient-space
  map and trajectory `v_t = ∇ℓ(w_t) = Λ w_t` for the quadratic loss.
* `Papers.«arxiv-2210.01513».samGamma`, `Papers.«arxiv-2210.01513».samBeta`,
  `Papers.«arxiv-2210.01513».samAlpha`, `Papers.«arxiv-2210.01513».samBallRadius`,
  `Papers.«arxiv-2210.01513».samMu`: critical thresholds and contraction parameters.
* `Papers.«arxiv-2210.01513».samEnergyGap`, `Papers.«arxiv-2210.01513».samLeadSign`,
  `Papers.«arxiv-2210.01513».posPart`: transverse energy defect `δ_t`, leading sign `s_t`, and
  positive part `[z]_+`.
* `Papers.«arxiv-2210.01513».hessianMatrix`: coordinate matrix of `TauCeti.hessianOperator ℓ w`
  in the canonical orthonormal basis of `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

* Equation `\eqref{e:sam}` (`paper.tex:184-187`): `samStep`, `samIter`.
* Equation `\eqref{e:SAM-quadratic}` (`paper.tex:204-209`): `quadLoss`, `gradient_quadLoss`,
  `samStep_quadLoss`.
* Gradient recurrence (`paper.tex:349-368`): `samGradStep`, `samGradIter`,
  `diagCLM_samIter_quadLoss`, `samGradStep_apply_eq_gamma`.
* Characteristic quantities (`paper.tex:279, 389-398, 936-938, 969-973, 1142-1144, 1597`):
  `posPart`, `samGamma`, `samBeta`, `samAlpha`, `samBallRadius`, `samEnergyGap`, `samMu`,
  `samLeadSign`, `hessianMatrix`.
-/

public section

namespace Papers.arxiv_2210_01513

open scoped InnerProductSpace

/-! ### SAM Update and Trajectory -/

section SAMUpdate

variable {d : ℕ}

/-- One iteration of Sharpness-Aware Minimization (SAM) on `EuclideanSpace ℝ (Fin d)` with
objective `ℓ`, step size `η`, and perturbation radius `ρ`:
`w ↦ w - η ∇ℓ(w + (ρ / ‖∇ℓ(w)‖) ∇ℓ(w))`. -/
noncomputable def samStep (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w - η • gradient ℓ (w + (ρ / ‖gradient ℓ w‖) • gradient ℓ w)

/-- Definitional expansion of `samStep`. -/
theorem samStep_def (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    samStep ℓ η ρ w = w - η • gradient ℓ (w + (ρ / ‖gradient ℓ w‖) • gradient ℓ w) := by
  rw [samStep]

/-- Increment of a single SAM step: `samStep ℓ η ρ w - w = -η ∇ℓ(w + (ρ / ‖∇ℓ(w)‖) ∇ℓ(w))`. -/
theorem samStep_sub_self (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    samStep ℓ η ρ w - w = -η • gradient ℓ (w + (ρ / ‖gradient ℓ w‖) • gradient ℓ w) := by
  rw [samStep_def, sub_sub_cancel_left, neg_smul]

@[simp]
theorem samStep_of_gradient_eq_zero {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (η ρ : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : gradient ℓ w = 0) :
    samStep ℓ η ρ w = w := by
  simp [samStep, hw]

/-- Sequence of SAM iterates `w_0, w_1, w_2, …` starting from initialization `w₀`. -/
noncomputable def samIter (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => samStep ℓ η ρ (samIter ℓ η ρ w₀ t)

@[simp]
theorem samIter_zero (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    samIter ℓ η ρ w₀ 0 = w₀ := by
  rw [samIter]

@[simp]
theorem samIter_succ (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    samIter ℓ η ρ w₀ (t + 1) = samStep ℓ η ρ (samIter ℓ η ρ w₀ t) := by
  rw [samIter]

end SAMUpdate

/-! ### Diagonal Operator and Quadratic Loss -/

section QuadraticLoss

variable {d : ℕ}

/-- Continuous linear diagonal operator `diag(λ_1, …, λ_d)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def diagCLM (lam : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam)

/-- Definitional expansion of `diagCLM`. -/
theorem diagCLM_def (lam : Fin d → ℝ) :
    diagCLM lam = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam) := by
  rw [diagCLM]

@[simp]
theorem diagCLM_apply (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagCLM lam w i = lam i * w i := by
  rw [diagCLM_def, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.diagonal]

@[simp]
theorem diagCLM_single (lam : Fin d → ℝ) (i : Fin d) (c : ℝ) :
    diagCLM lam (EuclideanSpace.single i c) = EuclideanSpace.single i (lam i * c) := by
  ext j
  rw [diagCLM_apply]
  simp only [EuclideanSpace.single, PiLp.single_apply]
  split_ifs with h
  · subst h; rfl
  · ring

/-- Norm squared of `diagCLM lam w` as a coordinate sum. -/
theorem norm_diagCLM_sq (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖diagCLM lam w‖ ^ 2 = ∑ i : Fin d, (lam i) ^ 2 * (w i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, diagCLM_apply]
  ring

/-- `diagCLM lam w = 0` iff `w = 0` when all diagonal entries `lam i` are nonzero. -/
theorem diagCLM_eq_zero_iff {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    diagCLM lam w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    have hi : lam i * w i = 0 := by
      simpa using congr_arg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) h
    exact (mul_eq_zero.mp hi).resolve_left (hlam i)
  · rintro rfl
    exact map_zero _

/-- Self-adjointness identity `⟪diagCLM lam u, v⟫ = ∑ i, lam i * u i * v i`. -/
theorem inner_diagCLM_left (lam : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪diagCLM lam u, v⟫_ℝ = ∑ i : Fin d, lam i * u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagCLM_apply]
  ring

/-- Inner product `⟪u, diagCLM lam v⟫ = ∑ i, lam i * u i * v i`. -/
theorem inner_diagCLM_right (lam : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, diagCLM lam v⟫_ℝ = ∑ i : Fin d, lam i * u i * v i := by
  rw [real_inner_comm, inner_diagCLM_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Diagonal quadratic objective `ℓ(w) = (1/2) wᵀ diag(λ_1, …, λ_d) w`. -/
noncomputable def quadLoss (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪w, diagCLM lam w⟫_ℝ

/-- Definitional expansion of `quadLoss`. -/
theorem quadLoss_def (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    quadLoss lam w = (1 / 2 : ℝ) * ⟪w, diagCLM lam w⟫_ℝ := by
  rw [quadLoss]

/-- Coordinate sum representation `quadLoss lam w = (1/2) ∑ i, λ_i w_i²`. -/
theorem quadLoss_eq_sum (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    quadLoss lam w = (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (w i) ^ 2 := by
  rw [quadLoss_def, inner_diagCLM_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem quadLoss_zero (lam : Fin d → ℝ) : quadLoss lam 0 = 0 := by
  simp [quadLoss]

/-- Exact gradient of the diagonal quadratic loss:
`HasGradientAt (quadLoss lam) (diagCLM lam w) w`. -/
theorem hasGradientAt_quadLoss (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadLoss lam) (diagCLM lam w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsym : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪diagCLM lam x, y⟫_ℝ = ⟪x, diagCLM lam y⟫_ℝ := by
    intro x y
    rw [inner_diagCLM_left, inner_diagCLM_right]
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w := hasFDerivAt_id w
  have hlin : HasFDerivAt (diagCLM lam) (diagCLM lam) w := (diagCLM lam).hasFDerivAt
  have hquad := (hid.inner ℝ hlin).const_smul (1 / 2 : ℝ)
  refine hquad.congr_fderiv ?_
  ext u
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul]
  have h1 : ⟪w, diagCLM lam u⟫_ℝ = ⟪diagCLM lam w, u⟫_ℝ := (hsym w u).symm
  have h2 : ⟪u, diagCLM lam w⟫_ℝ = ⟪diagCLM lam w, u⟫_ℝ := real_inner_comm _ _
  linarith

@[simp]
theorem gradient_quadLoss (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (quadLoss lam) w = diagCLM lam w :=
  (hasGradientAt_quadLoss lam w).gradient

/-- Coordinate form of the SAM update on the quadratic loss (`\eqref{e:SAM-quadratic}`). -/
theorem samStep_quadLoss_apply (lam : Fin d → ℝ) (η ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    samStep (quadLoss lam) η ρ w i =
      (1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖diagCLM lam w‖) * w i := by
  rw [samStep_def]
  simp only [gradient_quadLoss, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, diagCLM_apply,
    smul_eq_mul]
  ring

/-- Operator form of the SAM update on the quadratic loss (`\eqref{e:SAM-quadratic}`). -/
theorem samStep_quadLoss (lam : Fin d → ℝ) (η ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    samStep (quadLoss lam) η ρ w =
      diagCLM (fun i ↦ 1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖diagCLM lam w‖) w := by
  ext i
  rw [samStep_quadLoss_apply, diagCLM_apply]

end QuadraticLoss

/-! ### Characteristic Constants and Gradient-Space Dynamics -/

section ParametersAndGradDynamics

variable {d : ℕ}

/-- Positive part `[z]_+ = max z 0` (`paper.tex:279`). -/
def posPart (z : ℝ) : ℝ := max z 0

/-- Definitional expansion of `posPart`. -/
theorem posPart_def (z : ℝ) : posPart z = max z 0 := by
  rw [posPart]

@[simp]
theorem posPart_nonneg (z : ℝ) : 0 ≤ posPart z := le_max_right z 0

theorem le_posPart (z : ℝ) : z ≤ posPart z := le_max_left z 0

@[simp]
theorem posPart_of_nonneg {z : ℝ} (hz : 0 ≤ z) : posPart z = z := max_eq_left hz

@[simp]
theorem posPart_of_nonpos {z : ℝ} (hz : z ≤ 0) : posPart z = 0 := max_eq_right hz

/-- Critical gradient norm `γ_i = η ρ λ_i² / (1 - η λ_i)` at which coordinate `i` of `v_{t+1}`
vanishes (`paper.tex:368, 391`). -/
noncomputable def samGamma (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) : ℝ :=
  η * ρ * (lam i) ^ 2 / (1 - η * lam i)

/-- Definitional expansion of `samGamma`. -/
theorem samGamma_def (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) :
    samGamma lam η ρ i = η * ρ * (lam i) ^ 2 / (1 - η * lam i) := by
  rw [samGamma]

/-- Period-2 gradient magnitude fixed point `β_i = η ρ λ_i² / (2 - η λ_i)` (`paper.tex:392-393`). -/
noncomputable def samBeta (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) : ℝ :=
  η * ρ * (lam i) ^ 2 / (2 - η * lam i)

/-- Definitional expansion of `samBeta`. -/
theorem samBeta_def (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) :
    samBeta lam η ρ i = η * ρ * (lam i) ^ 2 / (2 - η * lam i) := by
  rw [samBeta]

/-- Algebraic relation `β_i = ((1 - η λ_i) / (2 - η λ_i)) γ_i` (`paper.tex:392`). -/
theorem samBeta_eq_mul_samGamma {lam : Fin d → ℝ} {η : ℝ} (ρ : ℝ) {i : Fin d}
    (h1 : 1 - η * lam i ≠ 0) :
    samBeta lam η ρ i = (1 - η * lam i) / (2 - η * lam i) * samGamma lam η ρ i := by
  rw [samBeta_def, samGamma_def]
  field_simp [h1]

/-- Relative coordinate growth threshold
`α_i = ((1 - η λ_1) γ_1 + (1 - η λ_i) γ_i) / ((1 - η λ_1) + (1 - η λ_i))`
(`paper.tex:395-396`). -/
noncomputable def samAlpha [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) : ℝ :=
  ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam i) * samGamma lam η ρ i) /
    ((1 - η * lam 0) + (1 - η * lam i))

/-- Definitional expansion of `samAlpha`. -/
theorem samAlpha_def [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) :
    samAlpha lam η ρ i =
      ((1 - η * lam 0) * samGamma lam η ρ 0 + (1 - η * lam i) * samGamma lam η ρ i) /
        ((1 - η * lam 0) + (1 - η * lam i)) := by
  rw [samAlpha]

/-- Absorbing gradient-ball radius `b = η ρ λ_1²` (`paper.tex:397`). -/
noncomputable def samBallRadius [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) : ℝ :=
  η * ρ * (lam 0) ^ 2

/-- Definitional expansion of `samBallRadius`. -/
theorem samBallRadius_def [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) :
    samBallRadius lam η ρ = η * ρ * (lam 0) ^ 2 := by
  rw [samBallRadius]

/-- Algebraic relation `b = (1 - η λ_1) γ_1` (`paper.tex:397`). -/
theorem samBallRadius_eq_mul_samGamma [NeZero d] {lam : Fin d → ℝ} {η : ℝ} (ρ : ℝ)
    (h1 : 1 - η * lam 0 ≠ 0) :
    samBallRadius lam η ρ = (1 - η * lam 0) * samGamma lam η ρ 0 := by
  rw [samBallRadius_def, samGamma_def, mul_div_cancel₀ _ h1]

/-- Algebraic relation `b = (2 - η λ_1) β_1`. -/
theorem samBallRadius_eq_mul_samBeta [NeZero d] {lam : Fin d → ℝ} {η : ℝ} (ρ : ℝ)
    (h2 : 2 - η * lam 0 ≠ 0) :
    samBallRadius lam η ρ = (2 - η * lam 0) * samBeta lam η ρ 0 := by
  rw [samBallRadius_def, samBeta_def, mul_div_cancel₀ _ h2]

/-- Transverse contraction rate `μ = min {η λ_d, λ_1² / λ_2² - 1}` (`paper.tex:970-972`). -/
noncomputable def samMu (lam : Fin d → ℝ) (hd : 2 ≤ d) (η : ℝ) : ℝ :=
  min (η * lam ⟨d - 1, by omega⟩) ((lam ⟨0, by omega⟩ / lam ⟨1, by omega⟩) ^ 2 - 1)

/-- Definitional expansion of `samMu`. -/
theorem samMu_def (lam : Fin d → ℝ) (hd : 2 ≤ d) (η : ℝ) :
    samMu lam hd η =
      min (η * lam ⟨d - 1, by omega⟩) ((lam ⟨0, by omega⟩ / lam ⟨1, by omega⟩) ^ 2 - 1) := by
  rw [samMu]

/-- Transverse gradient-energy defect `δ_t = 1 - |v_{t,1}| / ‖v_t‖` (`paper.tex:936-938`). -/
noncomputable def samEnergyGap [NeZero d] (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - |v 0| / ‖v‖

/-- Definitional expansion of `samEnergyGap`. -/
theorem samEnergyGap_def [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    samEnergyGap v = 1 - |v 0| / ‖v‖ := by
  rw [samEnergyGap]

/-- Leading-coordinate sign `s_t = sign(v_{t,1})` (`paper.tex:1142-1144`). -/
noncomputable def samLeadSign [NeZero d] (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sign (v 0)

/-- Definitional expansion of `samLeadSign`. -/
theorem samLeadSign_def [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    samLeadSign v = Real.sign (v 0) := by
  rw [samLeadSign]

/-- Single step of the gradient-space SAM map `v ↦ (I - η Λ - (η ρ / ‖v‖) Λ²) v`
for the quadratic loss (`paper.tex:354-356`). -/
noncomputable def samGradStep (lam : Fin d → ℝ) (η ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  diagCLM (fun i ↦ 1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖) v

/-- Definitional expansion of `samGradStep`. -/
theorem samGradStep_def (lam : Fin d → ℝ) (η ρ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    samGradStep lam η ρ v = diagCLM (fun i ↦ 1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖) v := by
  rw [samGradStep]

@[simp]
theorem samGradStep_apply (lam : Fin d → ℝ) (η ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    samGradStep lam η ρ v i = (1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖) * v i := by
  rw [samGradStep_def, diagCLM_apply]

@[simp]
theorem samGradStep_zero (lam : Fin d → ℝ) (η ρ : ℝ) :
    samGradStep lam η ρ 0 = 0 := by
  ext i
  simp

/-- Factored coordinate recurrence `v_{t+1,i} = (1 - η λ_i)(‖v_t‖ - γ_i) v_{t,i} / ‖v_t‖`
(`paper.tex:359-367`). -/
theorem samGradStep_apply_eq_gamma {lam : Fin d → ℝ} {η : ℝ} (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) {i : Fin d} (h1 : 1 - η * lam i ≠ 0) :
    samGradStep lam η ρ v i =
      (1 - η * lam i) * (‖v‖ - samGamma lam η ρ i) * (v i / ‖v‖) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [samGradStep_apply, samGamma_def]
    field_simp [h1, hnv]

/-- Gradient-space trajectory `v_0, v_1, v_2, …` generated by `samGradStep`. -/
noncomputable def samGradIter (lam : Fin d → ℝ) (η ρ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | t + 1 => samGradStep lam η ρ (samGradIter lam η ρ v₀ t)

@[simp]
theorem samGradIter_zero (lam : Fin d → ℝ) (η ρ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    samGradIter lam η ρ v₀ 0 = v₀ := by
  rw [samGradIter]

@[simp]
theorem samGradIter_succ (lam : Fin d → ℝ) (η ρ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    samGradIter lam η ρ v₀ (t + 1) = samGradStep lam η ρ (samGradIter lam η ρ v₀ t) := by
  rw [samGradIter]

/-- Conjugacy `Λ (samStep (quadLoss lam) η ρ w) = samGradStep lam η ρ (Λ w)` between parameter
and gradient updates (`paper.tex:349-356`). -/
theorem diagCLM_samStep_quadLoss (lam : Fin d → ℝ) (η ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    diagCLM lam (samStep (quadLoss lam) η ρ w) = samGradStep lam η ρ (diagCLM lam w) := by
  ext i
  rw [diagCLM_apply, samStep_quadLoss_apply, samGradStep_apply, diagCLM_apply]
  ring

/-- Conjugacy `∇(quadLoss lam)(w_t) = Λ w_t = samGradIter lam η ρ (Λ w_0) t` across all
iterations `t : ℕ`. -/
theorem diagCLM_samIter_quadLoss (lam : Fin d → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    diagCLM lam (samIter (quadLoss lam) η ρ w₀ t) = samGradIter lam η ρ (diagCLM lam w₀) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [samIter_succ, diagCLM_samStep_quadLoss, ih, samGradIter_succ]

end ParametersAndGradDynamics

/-! ### Canonical Coordinate Hessian Matrix -/

section HessianMatrix

variable {d : ℕ}

/-- Matrix representation `∇² ℓ(w)` of `TauCeti.hessianOperator ℓ w` in the canonical orthonormal
basis `e_1, …, e_d` of `EuclideanSpace ℝ (Fin d)` (`paper.tex:1597`). -/
noncomputable def hessianMatrix (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (TauCeti.hessianOperator ℓ w).toLinearMap

/-- Definitional expansion of `hessianMatrix`. -/
theorem hessianMatrix_def (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix ℓ w =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (TauCeti.hessianOperator ℓ w).toLinearMap := by
  rw [hessianMatrix]

/-- Entry `(i, j)` of `hessianMatrix ℓ w` equals `fderiv ℝ (fderiv ℝ ℓ) w (e_j) (e_i)`. -/
theorem hessianMatrix_apply (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix ℓ w i j =
      fderiv ℝ (fderiv ℝ ℓ) w (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  rw [hessianMatrix_def, OrthonormalBasis.toMatrix_hessianOperator_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- Reconstructing `TauCeti.hessianOperator ℓ w` from `hessianMatrix ℓ w` via
`Matrix.toEuclideanCLM`. -/
theorem toEuclideanCLM_hessianMatrix (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix ℓ w) = TauCeti.hessianOperator ℓ w := by
  ext x i
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hx := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  have hlin :
      TauCeti.hessianOperator ℓ w x i =
        ∑ j : Fin d, x j * TauCeti.hessianOperator ℓ w (EuclideanSpace.single j 1) i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_smul]
    change
      (∑ j : Fin d, x.ofLp j • TauCeti.hessianOperator ℓ w (EuclideanSpace.single j 1)).ofLp i = _
    rw [WithLp.ofLp_sum]
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hlin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry :
      hessianMatrix ℓ w i j = TauCeti.hessianOperator ℓ w (EuclideanSpace.single j 1) i := by
    rw [hessianMatrix_def, LinearMap.toMatrix_apply]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [hentry, mul_comm]

end HessianMatrix

end Papers.arxiv_2210_01513
