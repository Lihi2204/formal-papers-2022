module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.StagewiseNewton

import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Instances.Matrix

/-!
# Certainty Equivalence Limit (`μ → 0`) for Algorithm 1

Formalizes the certainty equivalence limit (`method.tex:132`) of Armand Jordana, Bilal Hammoud,
Justin Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic Game Control with
Imperfect State Observation* (`arXiv:2206.11341v1`): under vanishing second-order defect
contractions (`ZeroSecondOrderDefects`, e.g. affine dynamics/observations or exact feasibility) and
invertibility of the `μ = 0` Kalman and LQR matrices, the full `μ`-dependent Algorithm 1
recursions (`pastStressForward`, `futureStressValue`, `couplingStateStep`, `stagewiseNewtonBlocks`,
and `stagewiseNewtonStep`) converge as `μ → 0` to the decoupled certainty-equivalent Kalman
filter/smoother and deterministic LQR/DDP step.

## Main declarations

- `Papers.arxiv_2206_11341.ZeroSecondOrderDefects`,
  `Papers.arxiv_2206_11341.zeroSecondOrderDefects_of_zero_defect`,
  `Papers.arxiv_2206_11341.zeroSecondOrderDefects_of_affine`.
- `Papers.arxiv_2206_11341.pastStressStepCompute_zero_eq_kalman`,
  `Papers.arxiv_2206_11341.pastStressForward_zero_eq_zeroCost`,
  `Papers.arxiv_2206_11341.pastStressBackward_zero_eq_zeroCost`,
  `Papers.arxiv_2206_11341.futureStressStepCompute_zero`,
  `Papers.arxiv_2206_11341.futureStressForward_zero_step`,
  `Papers.arxiv_2206_11341.stagewiseNewtonBlocks_zero_decoupling`.
- `Papers.arxiv_2206_11341.continuousAt_pastStressForward_zero`,
  `Papers.arxiv_2206_11341.continuousAt_futureStress_zero`,
  `Papers.arxiv_2206_11341.tendsto_couplingStateStep_algorithm_zero`,
  `Papers.arxiv_2206_11341.tendsto_stagewiseNewtonBlocks_zero`,
  `Papers.arxiv_2206_11341.tendsto_stagewiseNewtonStep_zero`,
  `Papers.arxiv_2206_11341.tendsto_couplingStateStep_algorithm_zero_of_affine`,
  `Papers.arxiv_2206_11341.tendsto_stagewiseNewtonStep_zero_of_affine`.

## Source correspondence

- `method.tex:132` (Certainty equivalence limit `μ → 0`):
  `ZeroSecondOrderDefects`, `stagewiseNewtonBlocks_zero_decoupling`,
  `tendsto_couplingStateStep_algorithm_zero`, `tendsto_stagewiseNewtonStep_zero`.
-/

public section

open Filter Finset Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2206_11341

section CertaintyEquivalence

variable {nx ny nu : ℕ}

private lemma inv_inv_of_isUnit' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)

private lemma isUnit_inv_of_isUnit' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  rw [isUnit_iff_isUnit_det] at hA ⊢
  rw [det_nonsing_inv]
  exact hA.ringInverse

/-- Vanishing of the second-order dynamics and observation defect contractions in `augCostHessXX`,
`augCostHessXU`, `augCostHessUU`, and `termHessXXAug`. Under this hypothesis (which holds
whenever `f_k, h_k` are affine or the trajectory defects vanish), the stagewise Hessians stay
constant in `μ` and converge cleanly as `μ → 0` (`method.tex:132`). -/
def ZeroSecondOrderDefects (T t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) : Prop :=
  (∀ k < T, ∀ a b : Fin nx,
    stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
        (Pi.single a 1)) = 0) ∧
  (∀ k < T, ∀ (a : Fin nx) (b : Fin nu),
    stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ vecTensor2 (f k) (x k) (u k) a b) = 0) ∧
  (∀ k < T, ∀ a b : Fin nu,
    stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
        (Pi.single a 1)) = 0) ∧
  (∀ k ∈ Finset.Icc 1 t, ∀ a b : Fin nx,
    measDefect h yMeas x k ⬝ᵥ ((R k)⁻¹ *ᵥ
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)) = 0)

/-- Exact state and measurement feasibility (`w_k = 0`, `γ_k = 0`) implies
`ZeroSecondOrderDefects`. -/
theorem zeroSecondOrderDefects_of_zero_defect (T t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hw : ∀ k < T, stateDefect f x u k = 0)
    (hγ : ∀ k ∈ Finset.Icc 1 t, measDefect h yMeas x k = 0) :
    ZeroSecondOrderDefects T t f h yMeas Q R x u :=
  ⟨fun k hk _ _ ↦ by rw [hw k hk, zero_dotProduct],
   fun k hk _ _ ↦ by rw [hw k hk, zero_dotProduct],
   fun k hk _ _ ↦ by rw [hw k hk, zero_dotProduct],
   fun k hk _ _ ↦ by rw [hγ k hk, zero_dotProduct]⟩

private lemma hasFDerivAt_affineMap {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    HasFDerivAt (fun z ↦ M *ᵥ z + b) (LinearMap.toContinuousLinearMap M.mulVecLin) x :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt.add_const b

private lemma sndFDeriv_affineMap_eq_zero {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x v w : Fin p → ℝ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ M *ᵥ y + b) z v) x w = 0 := by
  have h1 : (fun z ↦ fderiv ℝ (fun y ↦ M *ᵥ y + b) z v) = fun _ ↦ M *ᵥ v := by
    ext1 z; rw [(hasFDerivAt_affineMap M b z).fderiv]; rfl
  rw [h1]
  have h0 : HasFDerivAt (fun _ : Fin p → ℝ ↦ M *ᵥ v) (0 : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)) x :=
    hasFDerivAt_const (M *ᵥ v) x
  rw [h0.fderiv]; rfl

/-- Affine stagewise dynamics `f_k` and measurements `h_k` imply `ZeroSecondOrderDefects`. -/
theorem zeroSecondOrderDefects_of_affine (T t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hf : ∀ k < T, ∃ (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
      (c : Fin nx → ℝ), ∀ x' u', f k x' u' = A *ᵥ x' + B *ᵥ u' + c)
    (hh : ∀ k ∈ Finset.Icc 1 t, ∃ (H : Matrix (Fin ny) (Fin nx) ℝ) (d : Fin ny → ℝ),
      ∀ x', h k x' = H *ᵥ x' + d) :
    ZeroSecondOrderDefects T t f h yMeas Q R x u := by
  refine ⟨fun k hk a b ↦ ?_, fun k hk a b ↦ ?_, fun k hk a b ↦ ?_, fun k hk a b ↦ ?_⟩
  · obtain ⟨A, B, c, hfk⟩ := hf k hk
    have hfun : (fun z₂ ↦ f k z₂ (u k)) = fun z₂ ↦ A *ᵥ z₂ + (B *ᵥ u k + c) := by
      ext z₂ i; rw [hfk z₂ (u k)]; simp only [Pi.add_apply]; ring
    rw [hfun, sndFDeriv_affineMap_eq_zero]; simp
  · obtain ⟨A, B, c, hfk⟩ := hf k hk
    rw [vecTensor2_def]
    have h1 : ∀ z₁, fderiv ℝ (fun z₂ ↦ f k z₁ z₂) (u k) (Pi.single b 1) =
        B *ᵥ Pi.single b 1 := fun z₁ ↦ by
      have hfun : (fun z₂ ↦ f k z₁ z₂) = fun z₂ ↦ B *ᵥ z₂ + (A *ᵥ z₁ + c) := by
        ext z₂ i; rw [hfk z₁ z₂]; simp only [Pi.add_apply]; ring
      rw [hfun, (hasFDerivAt_affineMap B (A *ᵥ z₁ + c) (u k)).fderiv]; rfl
    simp_rw [h1]; simp
  · obtain ⟨A, B, c, hfk⟩ := hf k hk
    have hfun : (fun v₂ ↦ f k (x k) v₂) = fun v₂ ↦ B *ᵥ v₂ + (A *ᵥ x k + c) := by
      ext v₂ i; rw [hfk (x k) v₂]; simp only [Pi.add_apply]; ring
    rw [hfun, sndFDeriv_affineMap_eq_zero]; simp
  · obtain ⟨H, d, hhk⟩ := hh k hk
    rw [funext hhk, sndFDeriv_affineMap_eq_zero]; simp

theorem augCostHessXX_eq_of_zeroSecondOrderDefects {T t : ℕ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    {yMeas : ℕ → (Fin ny → ℝ)}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    {k : ℕ} (hk : k < T) (μ : ℝ) :
    augCostHessXX t μ f h ℓ yMeas Q R x u k = selfHess (fun z ↦ ℓ k z (u k)) (x k) := by
  rw [augCostHessXX_def]
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
        (Pi.single a 1)))) = 0 := by
    ext a b; dsimp; rw [hZero.1 k hk a b, mul_zero]
  have hh0 : (if 1 ≤ k ∧ k ≤ t then
      Matrix.of fun a b ↦ μ⁻¹ * (measDefect h yMeas x k ⬝ᵥ ((R k)⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))
      else 0) = 0 := by
    split_ifs with hmem
    · ext a b; dsimp; rw [hZero.2.2.2 k (Finset.mem_Icc.mpr hmem) a b, mul_zero]
    · rfl
  rw [hf0, hh0, add_zero, add_zero]

theorem augCostHessXU_eq_of_zeroSecondOrderDefects {T t : ℕ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    {yMeas : ℕ → (Fin ny → ℝ)}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    {k : ℕ} (hk : k < T) (μ : ℝ) :
    augCostHessXU μ f ℓ Q x u k = crossHess (ℓ k) (x k) (u k) := by
  rw [augCostHessXU_def]
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect f x u k ⬝ᵥ
      ((Q (k + 1))⁻¹ *ᵥ vecTensor2 (f k) (x k) (u k) a b))) = 0 := by
    ext a b; dsimp; rw [hZero.2.1 k hk a b, mul_zero]
  rw [hf0, add_zero]

theorem augCostHessUX_eq_of_zeroSecondOrderDefects {T t : ℕ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    {yMeas : ℕ → (Fin ny → ℝ)}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    {k : ℕ} (hk : k < T) (μ : ℝ) :
    augCostHessUX μ f ℓ Q x u k = (crossHess (ℓ k) (x k) (u k))ᵀ := by
  rw [augCostHessUX_def, augCostHessXU_eq_of_zeroSecondOrderDefects ℓ hZero hk μ]

theorem augCostHessUU_eq_of_zeroSecondOrderDefects {T t : ℕ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    {yMeas : ℕ → (Fin ny → ℝ)}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    {k : ℕ} (hk : k < T) (μ : ℝ) :
    augCostHessUU μ f ℓ Q x u k = selfHess (fun v ↦ ℓ k (x k) v) (u k) := by
  rw [augCostHessUU_def]
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
        (Pi.single a 1)))) = 0 := by
    ext a b; dsimp; rw [hZero.2.2.1 k hk a b, mul_zero]
  rw [hf0, add_zero]

theorem termHessXXAug_eq_of_zeroSecondOrderDefects {T t : ℕ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    (ℓT : (Fin nx → ℝ) → ℝ)
    {yMeas : ℕ → (Fin ny → ℝ)}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u) (μ : ℝ) :
    termHessXXAug T t μ h ℓT yMeas R (x T) = termHessXX ℓT (x T) := by
  rw [termHessXXAug_def]
  have hh0 : (if 1 ≤ T ∧ T ≤ t then
      Matrix.of fun a b ↦ μ⁻¹ * (measDefect h yMeas (fun _ ↦ x T) T ⬝ᵥ ((R T)⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) (x T) (Pi.single a 1)))
      else 0) = 0 := by
    split_ifs with hmem
    · ext a b; dsimp
      have hmeas : measDefect h yMeas (fun _ ↦ x T) T = measDefect h yMeas x T := rfl
      rw [hmeas, hZero.2.2.2 T (Finset.mem_Icc.mpr hmem) a b, mul_zero]
    · rfl
  rw [hh0, add_zero]

/-- At `μ = 0`, one step of `pastStressStepCompute` equals the standard Kalman filter update
independent of the cost function `ℓ` (`method.tex:132`). -/
theorem pastStressStepCompute_zero_eq_kalman (t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (Pk : Matrix (Fin nx) (Fin nx) ℝ) (hPk : IsUnit Pk) (μHatk : Fin nx → ℝ) :
    let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k Pk μHatk
    let fx := dynJacX f x u k
    let hxNext := measJacX h x (k + 1)
    let PBar := Q (k + 1) + fx * Pk * fxᵀ
    let K := PBar * hxNextᵀ * (R (k + 1) + hxNext * PBar * hxNextᵀ)⁻¹
    st.E = Pk⁻¹ + fxᵀ * (Q (k + 1))⁻¹ * fx ∧
      st.PBar = PBar ∧
      st.K = K ∧
      st.PNext = ((1 : Matrix (Fin nx) (Fin nx) ℝ) - K * hxNext) * PBar ∧
      st.μHatNext =
        ((1 : Matrix (Fin nx) (Fin nx) ℝ) - K * hxNext) *ᵥ
          (fx *ᵥ μHatk - stateDefect f x u k) +
        K *ᵥ measDefect h yMeas x (k + 1) := by
  rw [pastStressStepCompute_def]
  dsimp only
  simp [inv_inv_of_isUnit' hPk]

/-- Cost-independence of the `μ = 0` forward past-stress pass: `pastStressForward t 0` coincides
with the zero-cost (`ℓ = 0`) Kalman filter for all `k` (`method.tex:132`). -/
theorem pastStressForward_zero_eq_zeroCost (t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k =
      pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u k := by
  induction k with
  | zero => simp only [pastStressForward_zero]
  | succ k ih =>
    simp only [pastStressForward_succ, ih]
    rw [pastStressStepCompute_def, pastStressStepCompute_def]
    simp

/-- Cost-independence of the `μ = 0` backward past-stress smoother (`method.tex:132`). -/
theorem pastStressBackward_zero_eq_zeroCost (t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (pxt : Fin nx → ℝ) (k : ℕ) :
    pastStressBackward t 0 f h ℓ xHat0 yMeas P Q R x u pxt k =
      pastStressBackward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u pxt k := by
  by_cases hkt : k ≤ t
  · suffices ∀ m ≤ t,
        pastStressBackward t 0 f h ℓ xHat0 yMeas P Q R x u pxt (t - m) =
        pastStressBackward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u pxt (t - m) by
      simpa [show t - (t - k) = k by omega] using this (t - k) (by omega)
    intro m hm
    induction m with
    | zero => simp [pastStressBackward_at_t]
    | succ m ih =>
      set j := t - (m + 1)
      have hjt : j < t := by omega
      have hsucc : j + 1 = t - m := by omega
      rw [pastStressBackward_of_lt hjt, pastStressBackward_of_lt hjt, hsucc, ih (by omega),
        pastStressForward_zero_eq_zeroCost]
      simp only [zero_smul, add_zero]
      congr 2
      rw [pastStressStepCompute_def, pastStressStepCompute_def]
      simp
  · have hlt : t < k := Nat.lt_of_not_le hkt
    rw [pastStressBackward_of_gt hlt, pastStressBackward_of_gt hlt]

/-- At `μ = 0`, one step of `futureStressStepCompute` reduces to the deterministic LQR/DDP
Riccati backward step (`Γ_{k+1} = I`, `method.tex:132`). -/
theorem futureStressStepCompute_zero (t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (VNext : Matrix (Fin nx) (Fin nx) ℝ) (vNext : Fin nx → ℝ) :
    let st := futureStressStepCompute t 0 f h ℓ yMeas Q R x u k VNext vNext
    let fx := dynJacX f x u k
    let fu := dynJacU f x u k
    let wNext := stateDefect f x u k
    st.ΓNext = 1 ∧
      st.Quu = augCostHessUU 0 f ℓ Q x u k + fuᵀ * VNext * fu ∧
      st.Qux = augCostHessUX 0 f ℓ Q x u k + fuᵀ * VNext * fx ∧
      st.Qu = costGradU ℓ x u k + fuᵀ *ᵥ (vNext - VNext *ᵥ wNext) ∧
      st.V = augCostHessXX t 0 f h ℓ yMeas Q R x u k + fxᵀ * VNext * fx + st.Quxᵀ * st.G ∧
      st.v = costGradX ℓ x u k + fxᵀ *ᵥ (vNext - VNext *ᵥ wNext) + st.Quxᵀ *ᵥ st.g := by
  rw [futureStressStepCompute_def]
  dsimp only
  simp [inv_one, Matrix.mul_one, one_mulVec]

/-- At `μ = 0`, the future-stress forward pass rolls out deterministic linearized dynamics
`px_{k+1} = f_k^x px_k + f_k^u pu_k - w_{k+1}` (`method.tex:132`). -/
theorem futureStressForward_zero_step {T t k : ℕ} (htk : t ≤ k)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT pxt : Fin nx → ℝ) :
    let res := futureStressForward T t 0 f h ℓ yMeas Q R x u VT vT pxt
    let st := futureStressBackward T t 0 f h ℓ yMeas Q R x u VT vT k
    res.2 k = st.G *ᵥ res.1 k + st.g ∧
      res.1 (k + 1) =
        dynJacX f x u k *ᵥ res.1 k + dynJacU f x u k *ᵥ res.2 k - stateDefect f x u k := by
  obtain ⟨hpu, hpx⟩ :=
    futureStressForward_step htk 0 f h ℓ yMeas Q R x u VT vT pxt
  refine ⟨hpu, ?_⟩
  simpa only [zero_smul, sub_zero, inv_one, one_mulVec, add_zero] using hpx

/-- **Certainty Equivalence Decoupling at `μ = 0` (`method.tex:132`)**:
At `μ = 0`, `stagewiseNewtonBlocks` decouples into (1) a pure zero-cost Kalman filter/smoother
for `k ≤ t` with `px_t = \hat{\mu}_t(0)` independent of `(ℓ, ℓ_T)`, and (2) a deterministic
LQR/DDP forward-backward control pass for `t ≤ k < T` starting from `px_t = \hat{\mu}_t(0)`. -/
theorem stagewiseNewtonBlocks_zero_decoupling {T t : ℕ}
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hPt : IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u t).1) :
    let blocks := stagewiseNewtonBlocks T t 0 f h ℓ ℓT xHat0 yMeas P Q R x u
    let kalmanT := (pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u t).2
    blocks.1 t = kalmanT ∧
      (∀ k ≤ t, blocks.1 k =
        pastStressBackward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u kalmanT k) ∧
      (∀ k, t ≤ k → k < T →
        let st := futureStressBackward T t 0 f h ℓ yMeas Q R x u
          (termHessXXAug T t 0 h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k
        blocks.2 k = st.G *ᵥ blocks.1 k + st.g ∧
          (if k + 1 ≤ t then
            blocks.1 (k + 1) = (futureStressForward T t 0 f h ℓ yMeas Q R x u
              (termHessXXAug T t 0 h ℓT yMeas R (x T)) (termGradX ℓT (x T)) kalmanT).1 (k + 1)
          else
            blocks.1 (k + 1) =
              dynJacX f x u k *ᵥ blocks.1 k + dynJacU f x u k *ᵥ blocks.2 k -
                stateDefect f x u k)) := by
  set fwdT := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u t
  set VT := termHessXXAug T t 0 h ℓT yMeas R (x T)
  set vT := termGradX ℓT (x T)
  set valT := futureStressValue T t 0 f h ℓ yMeas Q R x u VT vT t
  have hpxt_eq : couplingStateStep 0 fwdT.1 valT.1 fwdT.2 valT.2 =
      (pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u t).2 := by
    rw [couplingStateStep_zero hPt]
    dsimp only [fwdT]
    rw [pastStressForward_zero_eq_zeroCost]
  refine ⟨?_, fun k hkt ↦ ?_, fun k htk hkT ↦ ?_⟩
  · rw [stagewiseNewtonBlocks_def]
    simp only [le_refl, ↓reduceIte, pastStressBackward_at_t]
    exact hpxt_eq
  · rw [stagewiseNewtonBlocks_def]
    simp only [hkt, ↓reduceIte]
    rw [hpxt_eq]
    exact pastStressBackward_zero_eq_zeroCost t f h ℓ xHat0 yMeas P Q R x u _ k
  · have hpxk : (stagewiseNewtonBlocks T t 0 f h ℓ ℓT xHat0 yMeas P Q R x u).1 k =
        (futureStressForward T t 0 f h ℓ yMeas Q R x u VT vT
          (pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u t).2).1 k := by
      rw [stagewiseNewtonBlocks_def]
      dsimp only
      rw [hpxt_eq]
      by_cases hkt : k ≤ t
      · have hkt_eq : k = t := by omega
        subst hkt_eq
        simp [pastStressBackward_at_t, futureStressForward_px_at_t]
      · dsimp only [VT, vT]; simp [hkt]
    have hstep := futureStressForward_zero_step (T := T) htk f h ℓ yMeas Q R x u VT vT
      (pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u t).2
    refine ⟨?_, ?_⟩
    · rw [hpxk, stagewiseNewtonBlocks_def]
      dsimp only
      rw [hpxt_eq]
      exact hstep.1
    · split_ifs with hk1
      · omega
      · rw [hpxk, stagewiseNewtonBlocks_def]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1, hpxt_eq]
        exact hstep.2

private lemma continuousAt_matrix_mul {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {B : ℝ → Matrix (Fin k) (Fin n) ℝ} {μ₀ : ℝ}
    (hA : ContinuousAt A μ₀) (hB : ContinuousAt B μ₀) :
    ContinuousAt (fun μ ↦ A μ * B μ) μ₀ :=
  (Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.comp (hA.prodMk hB)

private lemma continuousAt_matrix_mulVec {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {v : ℝ → Fin n → ℝ} {μ₀ : ℝ}
    (hA : ContinuousAt A μ₀) (hv : ContinuousAt v μ₀) :
    ContinuousAt (fun μ ↦ A μ *ᵥ v μ) μ₀ :=
  (Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp (hA.prodMk hv)

private lemma continuousAt_matrix_inv {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {μ₀ : ℝ}
    (hA : ContinuousAt A μ₀) (hUnit : IsUnit (A μ₀)) :
    ContinuousAt (fun μ ↦ (A μ)⁻¹) μ₀ :=
  ContinuousAt.matrix_inv hA ((isUnit_iff_isUnit_det _).mp hUnit).ne_zero

private lemma continuousAt_pastStressStepCompute_zero (t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ)
    {Pk : ℝ → Matrix (Fin nx) (Fin nx) ℝ} {μHatk : ℝ → Fin nx → ℝ}
    (hPk : ContinuousAt Pk 0) (hμHatk : ContinuousAt μHatk 0)
    (hlxx : ∃ L : Matrix (Fin nx) (Fin nx) ℝ, ∀ μ, augCostHessXX t μ f h ℓ yMeas Q R x u k = L)
    (hPk_unit : IsUnit (Pk 0))
    (hE_unit : IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k (Pk 0) (μHatk 0)).E)
    (hS_unit : IsUnit (R (k + 1) + measJacX h x (k + 1) *
      (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k (Pk 0) (μHatk 0)).PBar *
      (measJacX h x (k + 1))ᵀ)) :
    ContinuousAt
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).E) 0 ∧
    ContinuousAt
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).PBar) 0 ∧
    ContinuousAt
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).K) 0 ∧
    ContinuousAt
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).PNext) 0 ∧
    ContinuousAt
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).μHatNext) 0 := by
  obtain ⟨L, hL⟩ := hlxx
  have hlxx_cont : ContinuousAt (fun μ ↦ augCostHessXX t μ f h ℓ yMeas Q R x u k) 0 := by
    simp_rw [hL]; exact continuousAt_const
  have hPk_inv := continuousAt_matrix_inv hPk hPk_unit
  let Mfun : ℝ → Matrix (Fin nx) (Fin nx) ℝ :=
    fun μ ↦ (Pk μ)⁻¹ - μ • augCostHessXX t μ f h ℓ yMeas Q R x u k
  have hM : ContinuousAt Mfun 0 := hPk_inv.sub (continuousAt_id.smul hlxx_cont)
  have hM_unit : IsUnit (Mfun 0) := by
    dsimp [Mfun]; simpa only [zero_smul, sub_zero] using isUnit_inv_of_isUnit' hPk_unit
  have hM_inv := continuousAt_matrix_inv hM hM_unit
  let Efun : ℝ → Matrix (Fin nx) (Fin nx) ℝ :=
    fun μ ↦ (Pk μ)⁻¹ + (dynJacX f x u k)ᵀ * (Q (k + 1))⁻¹ * dynJacX f x u k -
      μ • augCostHessXX t μ f h ℓ yMeas Q R x u k
  let PBarfun : ℝ → Matrix (Fin nx) (Fin nx) ℝ :=
    fun μ ↦ Q (k + 1) + dynJacX f x u k * (Mfun μ)⁻¹ * (dynJacX f x u k)ᵀ
  let Sfun : ℝ → Matrix (Fin ny) (Fin ny) ℝ :=
    fun μ ↦ R (k + 1) + measJacX h x (k + 1) * PBarfun μ * (measJacX h x (k + 1))ᵀ
  let Kfun : ℝ → Matrix (Fin nx) (Fin ny) ℝ :=
    fun μ ↦ PBarfun μ * (measJacX h x (k + 1))ᵀ * (Sfun μ)⁻¹
  let PNextfun : ℝ → Matrix (Fin nx) (Fin nx) ℝ :=
    fun μ ↦ ((1 : Matrix (Fin nx) (Fin nx) ℝ) - Kfun μ * measJacX h x (k + 1)) * PBarfun μ
  let μHatNextfun : ℝ → Fin nx → ℝ :=
    fun μ ↦
      ((1 : Matrix (Fin nx) (Fin nx) ℝ) - Kfun μ * measJacX h x (k + 1)) *ᵥ
        (dynJacX f x u k *ᵥ μHatk μ - stateDefect f x u k) +
      Kfun μ *ᵥ measDefect h yMeas x (k + 1) +
      μ • (PNextfun μ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (dynJacX f x u k *ᵥ ((Efun μ)⁻¹ *ᵥ
        (augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ μHatk μ + costGradX ℓ x u k)))))
  have hE_eq :
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).E) = Efun :=
    funext fun μ ↦ by rw [pastStressStepCompute_def]
  have hPBar_eq :
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).PBar) =
        PBarfun :=
    funext fun μ ↦ by rw [pastStressStepCompute_def]
  have hK_eq :
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).K) = Kfun :=
    funext fun μ ↦ by rw [pastStressStepCompute_def]
  have hPNext_eq :
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).PNext) =
        PNextfun :=
    funext fun μ ↦ by rw [pastStressStepCompute_def]
  have hμHatNext_eq :
      (fun μ ↦ (pastStressStepCompute t μ f h ℓ yMeas Q R x u k (Pk μ) (μHatk μ)).μHatNext) =
        μHatNextfun :=
    funext fun μ ↦ by rw [pastStressStepCompute_def]
  have hE : ContinuousAt Efun 0 :=
    (hPk_inv.add continuousAt_const).sub (continuousAt_id.smul hlxx_cont)
  have hE_unit' : IsUnit (Efun 0) := by rwa [← congrFun hE_eq 0]
  have hE_inv := continuousAt_matrix_inv hE hE_unit'
  have hPBar : ContinuousAt PBarfun 0 :=
    continuousAt_const.add
      (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hM_inv)
        continuousAt_const)
  have hS : ContinuousAt Sfun 0 :=
    continuousAt_const.add
      (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hPBar)
        continuousAt_const)
  have hS_unit' : IsUnit (Sfun 0) := by
    dsimp [Sfun]
    rw [← congrFun hPBar_eq 0]
    exact hS_unit
  have hS_inv := continuousAt_matrix_inv hS hS_unit'
  have hK : ContinuousAt Kfun 0 :=
    continuousAt_matrix_mul (continuousAt_matrix_mul hPBar continuousAt_const) hS_inv
  have hI_sub : ContinuousAt
      (fun μ ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ) - Kfun μ * measJacX h x (k + 1)) 0 :=
    continuousAt_const.sub (continuousAt_matrix_mul hK continuousAt_const)
  have hPNext : ContinuousAt PNextfun 0 :=
    continuousAt_matrix_mul hI_sub hPBar
  have hμHatNext : ContinuousAt μHatNextfun 0 := by
    refine ((continuousAt_matrix_mulVec hI_sub
      ((continuousAt_matrix_mulVec continuousAt_const hμHatk).sub continuousAt_const)).add
      (continuousAt_matrix_mulVec hK continuousAt_const)).add
      (continuousAt_id.smul (continuousAt_matrix_mulVec hPNext
        (continuousAt_matrix_mulVec continuousAt_const
          (continuousAt_matrix_mulVec continuousAt_const
            (continuousAt_matrix_mulVec hE_inv
              ((continuousAt_matrix_mulVec hlxx_cont hμHatk).add continuousAt_const))))))
  rw [hE_eq, hPBar_eq, hK_eq, hPNext_eq, hμHatNext_eq]
  exact ⟨hE, hPBar, hK, hPNext, hμHatNext⟩

/-- Continuity at `μ = 0` of the actual forward past-stress recursion `pastStressForward`
(`method.tex:132`). -/
theorem continuousAt_pastStressForward_zero {T t : ℕ} (_ht : t ≤ T)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    (hP_zero : ∀ k ≤ t,
      IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k).1)
    (hE_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ)) :
    ∀ k ≤ t,
      ContinuousAt
        (fun μ : ℝ ↦ (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1) 0 ∧
      ContinuousAt
        (fun μ : ℝ ↦ (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).2) 0 := by
  intro k hk
  induction k with
  | zero =>
    simp only [pastStressForward_zero]
    exact ⟨continuousAt_const, continuousAt_const⟩
  | succ k ih =>
    obtain ⟨ihP, ihμ⟩ := ih (Nat.le_of_lt hk)
    have hlxx : ∃ L, ∀ μ, augCostHessXX t μ f h ℓ yMeas Q R x u k = L :=
      ⟨selfHess (fun z ↦ ℓ k z (u k)) (x k),
        fun μ ↦ augCostHessXX_eq_of_zeroSecondOrderDefects ℓ hZero (by omega) μ⟩
    have hstep := continuousAt_pastStressStepCompute_zero t f h ℓ yMeas Q R x u k ihP ihμ hlxx
      (hP_zero k (Nat.le_of_lt hk)) (hE_zero k hk) (hS_zero k hk)
    simp only [pastStressForward_succ]
    exact ⟨hstep.2.2.2.1, hstep.2.2.2.2⟩

private lemma continuousAt_futureStressStepCompute_zero (t : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ)
    {VNext : ℝ → Matrix (Fin nx) (Fin nx) ℝ} {vNext : ℝ → Fin nx → ℝ}
    (hVNext : ContinuousAt VNext 0) (hvNext : ContinuousAt vNext 0)
    (hlxx : ∃ L, ∀ μ, augCostHessXX t μ f h ℓ yMeas Q R x u k = L)
    (hlux : ∃ L, ∀ μ, augCostHessUX μ f ℓ Q x u k = L)
    (hluu : ∃ L, ∀ μ, augCostHessUU μ f ℓ Q x u k = L)
    (hQuu_unit : IsUnit
      (futureStressStepCompute t 0 f h ℓ yMeas Q R x u k (VNext 0) (vNext 0)).Quu) :
    ContinuousAt
      (fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).ΓNext) 0 ∧
    ContinuousAt
      (fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).G) 0 ∧
    ContinuousAt
      (fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).g) 0 ∧
    ContinuousAt
      (fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).V) 0 ∧
    ContinuousAt
      (fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).v) 0 := by
  obtain ⟨Lxx, hLxx⟩ := hlxx
  obtain ⟨Lux, hLux⟩ := hlux
  obtain ⟨Luu, hLuu⟩ := hluu
  have hlxx_c : ContinuousAt (fun μ ↦ augCostHessXX t μ f h ℓ yMeas Q R x u k) 0 := by
    simp_rw [hLxx]; exact continuousAt_const
  have hluu_c : ContinuousAt (fun μ ↦ augCostHessUU μ f ℓ Q x u k) 0 := by
    simp_rw [hLuu]; exact continuousAt_const
  have hlux_c : ContinuousAt (fun μ ↦ augCostHessUX μ f ℓ Q x u k) 0 := by
    simp_rw [hLux]; exact continuousAt_const
  let Γfun : ℝ → Matrix (Fin nx) (Fin nx) ℝ :=
    fun μ ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext μ * Q (k + 1))
  let Quufun : ℝ → Matrix (Fin nu) (Fin nu) ℝ :=
    fun μ ↦ augCostHessUU μ f ℓ Q x u k +
      (dynJacU f x u k)ᵀ * (Γfun μ)⁻¹ * VNext μ * dynJacU f x u k
  let Quxfun : ℝ → Matrix (Fin nu) (Fin nx) ℝ :=
    fun μ ↦ augCostHessUX μ f ℓ Q x u k +
      (dynJacU f x u k)ᵀ * (Γfun μ)⁻¹ * VNext μ * dynJacX f x u k
  let shiftfun : ℝ → Fin nx → ℝ :=
    fun μ ↦ (Γfun μ)⁻¹ *ᵥ (vNext μ - VNext μ *ᵥ stateDefect f x u k)
  let Qufun : ℝ → Fin nu → ℝ :=
    fun μ ↦ costGradU ℓ x u k + (dynJacU f x u k)ᵀ *ᵥ shiftfun μ
  let Gfun : ℝ → Matrix (Fin nu) (Fin nx) ℝ := fun μ ↦ -(Quufun μ)⁻¹ * Quxfun μ
  let gfun : ℝ → Fin nu → ℝ := fun μ ↦ -((Quufun μ)⁻¹ *ᵥ Qufun μ)
  let Vfun : ℝ → Matrix (Fin nx) (Fin nx) ℝ :=
    fun μ ↦ augCostHessXX t μ f h ℓ yMeas Q R x u k +
      (dynJacX f x u k)ᵀ * (Γfun μ)⁻¹ * VNext μ * dynJacX f x u k + (Quxfun μ)ᵀ * Gfun μ
  let vfun : ℝ → Fin nx → ℝ :=
    fun μ ↦ costGradX ℓ x u k + (dynJacX f x u k)ᵀ *ᵥ shiftfun μ + (Quxfun μ)ᵀ *ᵥ gfun μ
  have hΓ_eq :
      (fun μ ↦
        (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).ΓNext) = Γfun :=
    funext fun μ ↦ by rw [futureStressStepCompute_def]
  have hQuu_eq :
      (fun μ ↦
        (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).Quu) = Quufun :=
    funext fun μ ↦ by rw [futureStressStepCompute_def]
  have hG_eq :
      (fun μ ↦
        (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).G) = Gfun :=
    funext fun μ ↦ by rw [futureStressStepCompute_def]
  have hg_eq :
      (fun μ ↦
        (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).g) = gfun :=
    funext fun μ ↦ by rw [futureStressStepCompute_def]
  have hV_eq :
      (fun μ ↦
        (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).V) = Vfun :=
    funext fun μ ↦ by rw [futureStressStepCompute_def]
  have hv_eq :
      (fun μ ↦
        (futureStressStepCompute t μ f h ℓ yMeas Q R x u k (VNext μ) (vNext μ)).v) = vfun :=
    funext fun μ ↦ by rw [futureStressStepCompute_def]
  have hΓ : ContinuousAt Γfun 0 :=
    continuousAt_const.sub
      (continuousAt_id.smul (continuousAt_matrix_mul hVNext continuousAt_const))
  have hΓ_unit : IsUnit (Γfun 0) := by
    dsimp [Γfun]; simp [isUnit_one]
  have hΓ_inv := continuousAt_matrix_inv hΓ hΓ_unit
  have hQuu : ContinuousAt Quufun 0 :=
    hluu_c.add
      (continuousAt_matrix_mul
        (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hΓ_inv) hVNext)
        continuousAt_const)
  have hQuu_unit' : IsUnit (Quufun 0) := by rwa [← congrFun hQuu_eq 0]
  have hQuu_inv := continuousAt_matrix_inv hQuu hQuu_unit'
  have hQux : ContinuousAt Quxfun 0 :=
    hlux_c.add
      (continuousAt_matrix_mul
        (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hΓ_inv) hVNext)
        continuousAt_const)
  have hshift : ContinuousAt shiftfun 0 :=
    continuousAt_matrix_mulVec hΓ_inv
      (hvNext.sub (continuousAt_matrix_mulVec hVNext continuousAt_const))
  have hQu : ContinuousAt Qufun 0 :=
    continuousAt_const.add (continuousAt_matrix_mulVec continuousAt_const hshift)
  have hG : ContinuousAt Gfun 0 := continuousAt_matrix_mul hQuu_inv.neg hQux
  have hg : ContinuousAt gfun 0 := (continuousAt_matrix_mulVec hQuu_inv hQu).neg
  have hQuxT : ContinuousAt (fun μ ↦ (Quxfun μ)ᵀ) 0 :=
    (Continuous.matrix_transpose continuous_id).continuousAt.comp hQux
  have hV : ContinuousAt Vfun 0 :=
    (hlxx_c.add
      (continuousAt_matrix_mul
        (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hΓ_inv) hVNext)
        continuousAt_const)).add (continuousAt_matrix_mul hQuxT hG)
  have hv : ContinuousAt vfun 0 :=
    (continuousAt_const.add (continuousAt_matrix_mulVec continuousAt_const hshift)).add
      (continuousAt_matrix_mulVec hQuxT hg)
  rw [hΓ_eq, hG_eq, hg_eq, hV_eq, hv_eq]
  exact ⟨hΓ, hG, hg, hV, hv⟩

/-- Continuity at `μ = 0` of the future-stress backward value and gain recursions
`futureStressValue` and `futureStressBackward` (`method.tex:132`). -/
theorem continuousAt_futureStress_zero {T t : ℕ}
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    (hQuu_zero : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t 0 f h ℓ yMeas Q R x u
        (termHessXX ℓT (x T)) (termGradX ℓT (x T)) k).Quu) :
    (∀ k, t ≤ k → k ≤ T →
      ContinuousAt (fun μ : ℝ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).1) 0 ∧
      ContinuousAt (fun μ : ℝ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).2) 0) ∧
    (∀ k, t ≤ k → k < T →
      ContinuousAt (fun μ : ℝ ↦ (futureStressBackward T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).G) 0 ∧
      ContinuousAt (fun μ : ℝ ↦ (futureStressBackward T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).g) 0) := by
  have hval : ∀ m ≤ T - t,
      ContinuousAt (fun μ : ℝ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (T - m)).1) 0 ∧
      ContinuousAt (fun μ : ℝ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (T - m)).2) 0 := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, futureStressValue_at_T]
      have hterm : (fun μ : ℝ ↦ termHessXXAug T t μ h ℓT yMeas R (x T)) =
          fun _ ↦ termHessXX ℓT (x T) :=
        funext fun μ ↦ termHessXXAug_eq_of_zeroSecondOrderDefects ℓT hZero μ
      rw [hterm]
      exact ⟨continuousAt_const, continuousAt_const⟩
    | succ m ih =>
      obtain ⟨ihV, ihv⟩ := ih (by omega)
      set k := T - (m + 1)
      have htk : t ≤ k := by omega
      have hkT : k < T := by omega
      have hsucc : k + 1 = T - m := by omega
      have ihV' : ContinuousAt (fun μ : ℝ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).1) 0 := by
        simpa only [hsucc] using ihV
      have ihv' : ContinuousAt (fun μ : ℝ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).2) 0 := by
        simpa only [hsucc] using ihv
      have hTerm0 : termHessXXAug T t 0 h ℓT yMeas R (x T) = termHessXX ℓT (x T) :=
        termHessXXAug_eq_of_zeroSecondOrderDefects ℓT hZero 0
      have hQuu_k : IsUnit (futureStressStepCompute t 0 f h ℓ yMeas Q R x u k
          (futureStressValue T t 0 f h ℓ yMeas Q R x u
            (termHessXXAug T t 0 h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).1
          (futureStressValue T t 0 f h ℓ yMeas Q R x u
            (termHessXXAug T t 0 h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).2).Quu := by
        rw [hTerm0, ← futureStressBackward_def]
        exact hQuu_zero k htk hkT
      have hstep := continuousAt_futureStressStepCompute_zero t f h ℓ yMeas Q R x u k ihV' ihv'
        ⟨_, fun μ ↦ augCostHessXX_eq_of_zeroSecondOrderDefects ℓ hZero hkT μ⟩
        ⟨_, fun μ ↦ augCostHessUX_eq_of_zeroSecondOrderDefects ℓ hZero hkT μ⟩
        ⟨_, fun μ ↦ augCostHessUU_eq_of_zeroSecondOrderDefects ℓ hZero hkT μ⟩
        hQuu_k
      have heqV : (fun μ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).1) =
          fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k
            (futureStressValue T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).1
            (futureStressValue T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).2).V :=
        funext fun μ ↦ by rw [futureStressValue_of_lt hkT, futureStressBackward_def]
      have heqv : (fun μ ↦ (futureStressValue T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).2) =
          fun μ ↦ (futureStressStepCompute t μ f h ℓ yMeas Q R x u k
            (futureStressValue T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).1
            (futureStressValue T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).2).v :=
        funext fun μ ↦ by rw [futureStressValue_of_lt hkT, futureStressBackward_def]
      rw [heqV, heqv]
      exact ⟨hstep.2.2.2.1, hstep.2.2.2.2⟩
  refine ⟨fun k htk hkT ↦ ?_, fun k htk hkT ↦ ?_⟩
  · simpa [show T - (T - k) = k by omega] using hval (T - k) (by omega)
  · have hk1 := hval (T - (k + 1)) (by omega)
    rw [show T - (T - (k + 1)) = k + 1 by omega] at hk1
    have hTerm0 : termHessXXAug T t 0 h ℓT yMeas R (x T) = termHessXX ℓT (x T) :=
      termHessXXAug_eq_of_zeroSecondOrderDefects ℓT hZero 0
    have hQuu_k : IsUnit (futureStressStepCompute t 0 f h ℓ yMeas Q R x u k
        (futureStressValue T t 0 f h ℓ yMeas Q R x u
          (termHessXXAug T t 0 h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).1
        (futureStressValue T t 0 f h ℓ yMeas Q R x u
          (termHessXXAug T t 0 h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).2).Quu := by
      rw [hTerm0, ← futureStressBackward_def]
      exact hQuu_zero k htk hkT
    have hstep := continuousAt_futureStressStepCompute_zero t f h ℓ yMeas Q R x u k hk1.1 hk1.2
      ⟨_, fun μ ↦ augCostHessXX_eq_of_zeroSecondOrderDefects ℓ hZero hkT μ⟩
      ⟨_, fun μ ↦ augCostHessUX_eq_of_zeroSecondOrderDefects ℓ hZero hkT μ⟩
      ⟨_, fun μ ↦ augCostHessUU_eq_of_zeroSecondOrderDefects ℓ hZero hkT μ⟩
      hQuu_k
    simp_rw [futureStressBackward_def]
    exact ⟨hstep.2.1, hstep.2.2.1⟩

/-- **Certainty Equivalence Limit for Algorithm 1 Coupling (`method.tex:132`)**:
Evaluating `couplingStateStep` directly on the actual `μ`-dependent Algorithm 1 `pastStressForward`
and `futureStressValue` recursions converges as `μ → 0` (`𝓝[≠] 0`) to the cost-independent
`μ = 0` Kalman filter estimate `(pastStressForward t 0 f h 0 xHat0 yMeas P Q R x u t).2`. -/
theorem tendsto_couplingStateStep_algorithm_zero {T t : ℕ} (ht : t ≤ T)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    (hP_zero : ∀ k ≤ t,
      IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k).1)
    (hE_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (hQuu_zero : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t 0 f h ℓ yMeas Q R x u
        (termHessXX ℓT (x T)) (termGradX ℓT (x T)) k).Quu) :
    Tendsto
      (fun μ : ℝ ↦ couplingStateStep μ
        (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1
        (futureStressValue T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).1
        (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).2
        (futureStressValue T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).2)
      (𝓝[≠] 0)
      (𝓝 (pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u t).2) := by
  have hpast := continuousAt_pastStressForward_zero ht f h ℓ xHat0 yMeas P Q R x u
    hZero hP_zero hE_zero hS_zero t le_rfl
  have hfut := (continuousAt_futureStress_zero f h ℓ ℓT yMeas Q R x u hZero hQuu_zero).1
    t le_rfl ht
  have htend := tendsto_couplingStateStep_zero hpast.1 (hP_zero t le_rfl) hfut.1 hpast.2 hfut.2
  rw [pastStressForward_zero_eq_zeroCost] at htend
  exact htend.mono_left nhdsWithin_le_nhds

/-- Blockwise certainty equivalence limit as `μ → 0` for `stagewiseNewtonBlocks`. -/
theorem tendsto_stagewiseNewtonBlocks_zero {T t : ℕ} (ht : t ≤ T)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R x u)
    (hP_zero : ∀ k ≤ t,
      IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k).1)
    (hE_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (hQuu_zero : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t 0 f h ℓ yMeas Q R x u
        (termHessXX ℓT (x T)) (termGradX ℓT (x T)) k).Quu) :
    (∀ k ≤ T,
      ContinuousAt (fun μ : ℝ ↦
        (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).1 k) 0) ∧
    (∀ k, t ≤ k → k < T →
      ContinuousAt (fun μ : ℝ ↦
        (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).2 k) 0) := by
  have hpastFwd := continuousAt_pastStressForward_zero ht f h ℓ xHat0 yMeas P Q R x u
    hZero hP_zero hE_zero hS_zero
  have hfutAll := continuousAt_futureStress_zero f h ℓ ℓT yMeas Q R x u hZero hQuu_zero
  let pxt : ℝ → Fin nx → ℝ := fun μ ↦
    couplingStateStep μ
      (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1
      (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).1
      (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).2
      (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).2
  have hpxt_cont : ContinuousAt pxt 0 := by
    have htend := tendsto_couplingStateStep_zero (hpastFwd t le_rfl).1 (hP_zero t le_rfl)
      (hfutAll.1 t le_rfl ht).1 (hpastFwd t le_rfl).2 (hfutAll.1 t le_rfl ht).2
    have heq0 : pxt 0 = (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u t).2 :=
      couplingStateStep_zero (hP_zero t le_rfl) _ _
    rwa [ContinuousAt, heq0]
  have hpastBwd : ∀ m ≤ t,
      ContinuousAt (fun μ ↦ pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u (pxt μ) (t - m))
        0 := by
    intro m hm
    induction m with
    | zero => simpa [pastStressBackward_at_t] using hpxt_cont
    | succ m ih =>
      set k := t - (m + 1)
      have hkt : k < t := by omega
      have hsucc : k + 1 = t - m := by omega
      have hnext := hsucc ▸ ih (Nat.le_of_lt hm)
      have heq_fun : (fun μ ↦ pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u (pxt μ) k) =
          fun μ ↦
            (pastStressStepCompute t μ f h ℓ yMeas Q R x u k
              (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1
              (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).2).E⁻¹ *ᵥ
            ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
              (stateDefect f x u k +
                pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u (pxt μ) (k + 1))) +
              (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1⁻¹ *ᵥ
                (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).2 +
              μ • costGradX ℓ x u k) :=
        funext fun μ ↦ pastStressBackward_of_lt hkt μ f h ℓ xHat0 yMeas P Q R x u (pxt μ)
      rw [heq_fun]
      have hprev := hpastFwd k (Nat.le_of_lt hkt)
      have hlxx : ∃ L, ∀ μ, augCostHessXX t μ f h ℓ yMeas Q R x u k = L :=
        ⟨_, fun μ ↦ augCostHessXX_eq_of_zeroSecondOrderDefects ℓ hZero (by omega) μ⟩
      have hstep := continuousAt_pastStressStepCompute_zero t f h ℓ yMeas Q R x u k
        hprev.1 hprev.2 hlxx (hP_zero k (Nat.le_of_lt hkt)) (hE_zero k hkt) (hS_zero k hkt)
      have hE_inv := continuousAt_matrix_inv hstep.1 (hE_zero k hkt)
      have hP_inv := continuousAt_matrix_inv hprev.1 (hP_zero k (Nat.le_of_lt hkt))
      refine continuousAt_matrix_mulVec hE_inv ?_
      refine ((continuousAt_matrix_mulVec continuousAt_const
        (continuousAt_matrix_mulVec continuousAt_const
          (continuousAt_const.add hnext))).add
        (continuousAt_matrix_mulVec hP_inv hprev.2)).add
        (continuousAt_id.smul continuousAt_const)
  have hfutFwd : ∀ m ≤ T - t,
      ContinuousAt (fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1 (t + m)) 0 ∧
      (t + m < T →
        ContinuousAt (fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).2
          (t + m)) 0) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simpa [futureStressForward_px_at_t] using hpxt_cont, fun hlt ↦ ?_⟩
      rw [show t + 0 = t by omega]
      have heq_pu : (fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).2 t) =
          fun μ ↦
            (futureStressBackward T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).G *ᵥ pxt μ +
            (futureStressBackward T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).g :=
        funext fun μ ↦ by
          have hs := (futureStressForward_step (T := T) (le_refl t) μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1
          simpa [futureStressForward_px_at_t] using hs
      rw [heq_pu]
      have hbg := hfutAll.2 t le_rfl (by omega)
      exact (continuousAt_matrix_mulVec hbg.1 hpxt_cont).add hbg.2
    | succ m ih =>
      obtain ⟨ihx, ihu⟩ := ih (by omega)
      set k := t + m
      have htk : t ≤ k := Nat.le_add_right t m
      have hkT : k < T := by omega
      have ihu' := ihu hkT
      have heq_px : (fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1
            (k + 1)) =
          fun μ ↦
            ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) *
              (futureStressValue T t μ f h ℓ yMeas Q R x u
                (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T))
                (k + 1)).1))⁻¹ *ᵥ
              (dynJacX f x u k *ᵥ
                (futureStressForward T t μ f h ℓ yMeas Q R x u
                  (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1 k +
               dynJacU f x u k *ᵥ
                (futureStressForward T t μ f h ℓ yMeas Q R x u
                  (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).2 k +
               μ • (Q (k + 1) *ᵥ
                (futureStressValue T t μ f h ℓ yMeas Q R x u
                  (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).2) -
               stateDefect f x u k) :=
        funext fun μ ↦
          (futureStressForward_step htk μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).2
      have hvalNext := hfutAll.1 (k + 1) (by omega) (by omega)
      have hΓ' : ContinuousAt (fun μ ↦
          (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) *
            (futureStressValue T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (k + 1)).1)) 0 :=
        continuousAt_const.sub
          (continuousAt_id.smul (continuousAt_matrix_mul continuousAt_const hvalNext.1))
      have hΓ'_inv := continuousAt_matrix_inv hΓ' (by simp [isUnit_one])
      have hpx_succ : ContinuousAt (fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1
          (t + (m + 1))) 0 := by
        rw [show t + (m + 1) = k + 1 by omega, heq_px]
        refine continuousAt_matrix_mulVec hΓ'_inv ?_
        exact (((continuousAt_matrix_mulVec continuousAt_const ihx).add
          (continuousAt_matrix_mulVec continuousAt_const ihu')).add
          (continuousAt_id.smul (continuousAt_matrix_mulVec continuousAt_const hvalNext.2))).sub
          continuousAt_const
      refine ⟨hpx_succ, fun hlt ↦ ?_⟩
      have heq_pu : (fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).2
            (t + (m + 1))) =
          fun μ ↦
            (futureStressBackward T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (t + (m + 1))).G *ᵥ
            (futureStressForward T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1
              (t + (m + 1)) +
            (futureStressBackward T t μ f h ℓ yMeas Q R x u
              (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (t + (m + 1))).g :=
        funext fun μ ↦
          (futureStressForward_step (Nat.le_add_right t (m + 1)) μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1
      rw [heq_pu]
      have hbg := hfutAll.2 (t + (m + 1)) (Nat.le_add_right t (m + 1)) hlt
      exact (continuousAt_matrix_mulVec hbg.1 hpx_succ).add hbg.2
  refine ⟨fun k hkT ↦ ?_, fun k htk hkT ↦ ?_⟩
  · by_cases hkt : k ≤ t
    · have heq : (fun μ ↦ (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).1 k) =
          fun μ ↦ pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u (pxt μ) k :=
        funext fun μ ↦ by rw [stagewiseNewtonBlocks_def]; dsimp only; simp [hkt, pxt]
      rw [heq]
      simpa [show t - (t - k) = k by omega] using hpastBwd (t - k) (by omega)
    · have htk : t ≤ k := by omega
      have heq : (fun μ ↦ (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).1 k) =
          fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).1 k :=
        funext fun μ ↦ by rw [stagewiseNewtonBlocks_def]; dsimp only; simp [hkt, pxt]
      rw [heq]
      simpa [show t + (k - t) = k by omega] using (hfutFwd (k - t) (by omega)).1
  · have heq : (fun μ ↦ (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).2 k) =
        fun μ ↦ (futureStressForward T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) (pxt μ)).2 k :=
      funext fun μ ↦ by rw [stagewiseNewtonBlocks_def]
    rw [heq]
    have hres := (hfutFwd (k - t) (by omega)).2 (by omega)
    simpa [show t + (k - t) = k by omega] using hres

/-- **Certainty Equivalence Limit for Algorithm 1 (`method.tex:132`)**:
The full trajectory step `stagewiseNewtonStep T t μ ... z` converges in `TrajectoryVec` as `μ → 0`
(`𝓝[≠] 0`) to the decoupled Kalman/LQR step `stagewiseNewtonStep T t 0 ... z`. -/
theorem tendsto_stagewiseNewtonStep_zero {T t : ℕ} (ht : t ≤ T)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu)
    (hZero : ZeroSecondOrderDefects T t f h yMeas Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)))
    (hP_zero : ∀ k ≤ t,
      IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R
        (fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0)
        (combineControl t uPast
          (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)) k).1)
    (hE_zero : ∀ k < t,
      let x := fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0
      let u := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_zero : ∀ k < t,
      let x := fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0
      let u := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (hQuu_zero : ∀ k, t ≤ k → k < T →
      let x := fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0
      let u := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      IsUnit (futureStressBackward T t 0 f h ℓ yMeas Q R x u
        (termHessXX ℓT (x T)) (termGradX ℓT (x T)) k).Quu) :
    Tendsto
      (fun μ : ℝ ↦ stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)
      (𝓝[≠] 0)
      (𝓝 (stagewiseNewtonStep T t 0 f h ℓ ℓT xHat0 uPast yMeas P Q R z)) := by
  let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
  let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
    (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
  obtain ⟨hbx, hbu⟩ := tendsto_stagewiseNewtonBlocks_zero ht f h ℓ ℓT xHat0 yMeas P Q R
    x u hZero hP_zero hE_zero hS_zero hQuu_zero
  have hcoord : ContinuousAt
      (fun μ : ℝ ↦ (WithLp.equiv 2 (Fin ((T + 1) * nx + (T - t) * nu) → ℝ))
        (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)) 0 := by
    rw [continuousAt_pi]
    intro idx
    by_cases hlt : idx.val < (T + 1) * nx
    · have hnx : 0 < nx := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
      have hdiv : idx.val / nx < T + 1 := (Nat.div_lt_iff_lt_mul hnx).mpr hlt
      have heq : (fun μ : ℝ ↦ (WithLp.equiv 2 _
            (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)) idx) =
          fun μ ↦ (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).1
            (idx.val / nx) ⟨idx.val % nx, Nat.mod_lt _ hnx⟩ := by
        funext μ
        change (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z).ofLp idx = _
        rw [stagewiseNewtonStep_def]
        dsimp only
        rw [packTraj_apply, dite_eq_left hlt]
      rw [heq]
      exact (continuousAt_pi.mp (hbx (idx.val / nx) (Nat.lt_succ_iff.mp hdiv)))
        ⟨idx.val % nx, Nat.mod_lt _ hnx⟩
    · have hsub : idx.val - (T + 1) * nx < (T - t) * nu := by
        have := idx.isLt; omega
      have hnu : 0 < nu := Nat.pos_of_ne_zero (by rintro rfl; simp at hsub)
      have hdiv : (idx.val - (T + 1) * nx) / nu < T - t := (Nat.div_lt_iff_lt_mul hnu).mpr hsub
      have heq : (fun μ : ℝ ↦ (WithLp.equiv 2 _
            (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)) idx) =
          fun μ ↦ (stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u).2
            (t + (idx.val - (T + 1) * nx) / nu)
            ⟨(idx.val - (T + 1) * nx) % nu, Nat.mod_lt _ hnu⟩ := by
        funext μ
        change (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z).ofLp idx = _
        rw [stagewiseNewtonStep_def]
        dsimp only
        rw [packTraj_apply, dite_eq_right hlt]
      rw [heq]
      exact (continuousAt_pi.mp
        (hbu (t + (idx.val - (T + 1) * nx) / nu) (Nat.le_add_right _ _) (by omega)))
        ⟨(idx.val - (T + 1) * nx) % nu, Nat.mod_lt _ hnu⟩
  have hfull : ContinuousAt
      (fun μ : ℝ ↦ stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) 0 := by
    change ContinuousAt (fun μ ↦ WithLp.toLp 2 ((WithLp.equiv 2 _)
      (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z))) 0
    exact (PiLp.continuous_toLp 2 (fun _ : Fin _ ↦ ℝ)).continuousAt.comp hcoord
  exact hfull.tendsto.mono_left nhdsWithin_le_nhds

/-- Affine-dynamics certainty equivalence limit (`method.tex:132`): specialization of
`tendsto_couplingStateStep_algorithm_zero` when `f_k, h_k` are affine. -/
theorem tendsto_couplingStateStep_algorithm_zero_of_affine {T t : ℕ} (ht : t ≤ T)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hf : ∀ k < T, ∃ (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
      (c : Fin nx → ℝ), ∀ x' u', f k x' u' = A *ᵥ x' + B *ᵥ u' + c)
    (hh : ∀ k ∈ Finset.Icc 1 t, ∃ (H : Matrix (Fin ny) (Fin nx) ℝ) (d : Fin ny → ℝ),
      ∀ x', h k x' = H *ᵥ x' + d)
    (hP_zero : ∀ k ≤ t,
      IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k).1)
    (hE_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_zero : ∀ k < t,
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (hQuu_zero : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t 0 f h ℓ yMeas Q R x u
        (termHessXX ℓT (x T)) (termGradX ℓT (x T)) k).Quu) :
    Tendsto
      (fun μ : ℝ ↦ couplingStateStep μ
        (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1
        (futureStressValue T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).1
        (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).2
        (futureStressValue T t μ f h ℓ yMeas Q R x u
          (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).2)
      (𝓝[≠] 0)
      (𝓝 (pastStressForward t 0 f h (fun _ _ _ ↦ 0) xHat0 yMeas P Q R x u t).2) :=
  tendsto_couplingStateStep_algorithm_zero ht f h ℓ ℓT xHat0 yMeas P Q R x u
    (zeroSecondOrderDefects_of_affine T t f h yMeas Q R x u hf hh)
    hP_zero hE_zero hS_zero hQuu_zero

/-- Affine-dynamics certainty equivalence limit for the full step `stagewiseNewtonStep`
(`method.tex:132`). -/
theorem tendsto_stagewiseNewtonStep_zero_of_affine {T t : ℕ} (ht : t ≤ T)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu)
    (hf : ∀ k < T, ∃ (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
      (c : Fin nx → ℝ), ∀ x' u', f k x' u' = A *ᵥ x' + B *ᵥ u' + c)
    (hh : ∀ k ∈ Finset.Icc 1 t, ∃ (H : Matrix (Fin ny) (Fin nx) ℝ) (d : Fin ny → ℝ),
      ∀ x', h k x' = H *ᵥ x' + d)
    (hP_zero : ∀ k ≤ t,
      IsUnit (pastStressForward t 0 f h ℓ xHat0 yMeas P Q R
        (fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0)
        (combineControl t uPast
          (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)) k).1)
    (hE_zero : ∀ k < t,
      let x := fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0
      let u := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_zero : ∀ k < t,
      let x := fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0
      let u := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      let prev := pastStressForward t 0 f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t 0 f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (hQuu_zero : ∀ k, t ≤ k → k < T →
      let x := fun j ↦ if hj : j < T + 1 then unpackState z ⟨j, hj⟩ else 0
      let u := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      IsUnit (futureStressBackward T t 0 f h ℓ yMeas Q R x u
        (termHessXX ℓT (x T)) (termGradX ℓT (x T)) k).Quu) :
    Tendsto
      (fun μ : ℝ ↦ stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)
      (𝓝[≠] 0)
      (𝓝 (stagewiseNewtonStep T t 0 f h ℓ ℓT xHat0 uPast yMeas P Q R z)) :=
  tendsto_stagewiseNewtonStep_zero ht f h ℓ ℓT xHat0 uPast yMeas P Q R z
    (zeroSecondOrderDefects_of_affine T t f h yMeas Q R _ _ hf hh)
    hP_zero hE_zero hS_zero hQuu_zero

end CertaintyEquivalence

end Papers.arxiv_2206_11341
