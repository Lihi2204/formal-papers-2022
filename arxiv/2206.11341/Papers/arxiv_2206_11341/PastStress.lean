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
public import Papers.arxiv_2206_11341.Derivatives
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stagewise Newton Method: Past-Stress Forward and Backward Passes

Formalizes Proposition 2 (`method.tex:98-120`, Eqs. `(12)`–`(14)`) of Armand Jordana, Bilal
Hammoud, Justin Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic Game
Control with Imperfect State Observation* (`arXiv:2206.11341v1`), proving the information-form
Kalman covariance update via the Woodbury identity and exact equivalence between the past-stress
recursions and the first `t * n_x` rows of the block Newton linear system.
-/

public section

open Filter Finset Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2206_11341

section MatrixHelpers

variable {n m : ℕ}

private lemma inv_mulVec_cancel_left {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (v : Fin n → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA), one_mulVec]

private lemma mul_inv_mulVec_cancel_left {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (v : Fin n → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA), one_mulVec]

private lemma eq_inv_mulVec_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (x b : Fin n → ℝ) : x = A⁻¹ *ᵥ b ↔ A *ᵥ x = b :=
  ⟨fun h ↦ h ▸ mul_inv_mulVec_cancel_left hA b, fun h ↦ by rw [← h, inv_mulVec_cancel_left hA]⟩

private lemma isUnit_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  rw [isUnit_iff_isUnit_det] at hA ⊢
  rw [det_nonsing_inv]
  exact hA.ringInverse

private lemma inv_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)


end MatrixHelpers

section PastStress

variable {nx ny nu : ℕ}

/-- Stagewise quantities `(E_{k+1}, \bar{P}_{k+1}, K_{k+1}, P_{k+1}, \hat{\mu}_{k+1})` computed
at stage `k` of the past-stress forward recursion (`method.tex:108-114`, Eq. `(13)`). -/
structure PastStressStep (nx ny : ℕ) where
  /-- Information matrix `E_{k+1} = P_k⁻¹ + f_k^xᵀ Q_{k+1}⁻¹ f_k^x - μ \bar{\ell}_k^{xx}`. -/
  E : Matrix (Fin nx) (Fin nx) ℝ
  /-- Predicted covariance
  `\bar{P}_{k+1} = Q_{k+1} + f_k^x (P_k⁻¹ - μ \bar{\ell}_k^{xx})⁻¹ f_k^xᵀ`. -/
  PBar : Matrix (Fin nx) (Fin nx) ℝ
  /-- Kalman gain
  `K_{k+1} = \bar{P}_{k+1} h_{k+1}^xᵀ (R_{k+1} + h_{k+1}^x \bar{P}_{k+1} h_{k+1}^xᵀ)⁻¹`. -/
  K : Matrix (Fin nx) (Fin ny) ℝ
  /-- Updated covariance `P_{k+1} = (I - K_{k+1} h_{k+1}^x) \bar{P}_{k+1}`. -/
  PNext : Matrix (Fin nx) (Fin nx) ℝ
  /-- Updated stress mean `\hat{\mu}_{k+1}`. -/
  μHatNext : Fin nx → ℝ

/-- Single-stage forward operator for the past-stress recursion
(`method.tex:108-114`, Eq. `(13)`). -/
noncomputable def pastStressStepCompute (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (Pk : Matrix (Fin nx) (Fin nx) ℝ) (μHatk : Fin nx → ℝ) :
    PastStressStep nx ny :=
  let fx := dynJacX f x u k
  let hxNext := measJacX h x (k + 1)
  let lxx := augCostHessXX t μ f h ℓ yMeas Q R x u k
  let lx := costGradX ℓ x u k
  let wNext := stateDefect f x u k
  let γNext := measDefect h yMeas x (k + 1)
  let E := Pk⁻¹ + fxᵀ * (Q (k + 1))⁻¹ * fx - μ • lxx
  let PBar := Q (k + 1) + fx * (Pk⁻¹ - μ • lxx)⁻¹ * fxᵀ
  let K := PBar * hxNextᵀ * (R (k + 1) + hxNext * PBar * hxNextᵀ)⁻¹
  let PNext := ((1 : Matrix (Fin nx) (Fin nx) ℝ) - K * hxNext) * PBar
  let μHatNext :=
    ((1 : Matrix (Fin nx) (Fin nx) ℝ) - K * hxNext) *ᵥ (fx *ᵥ μHatk - wNext) +
      K *ᵥ γNext +
      μ • (PNext *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (E⁻¹ *ᵥ (lxx *ᵥ μHatk + lx)))))
  { E, PBar, K, PNext, μHatNext }

theorem pastStressStepCompute_def (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (Pk : Matrix (Fin nx) (Fin nx) ℝ) (μHatk : Fin nx → ℝ) :
    pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk =
      let fx := dynJacX f x u k
      let hxNext := measJacX h x (k + 1)
      let lxx := augCostHessXX t μ f h ℓ yMeas Q R x u k
      let lx := costGradX ℓ x u k
      let wNext := stateDefect f x u k
      let γNext := measDefect h yMeas x (k + 1)
      let E := Pk⁻¹ + fxᵀ * (Q (k + 1))⁻¹ * fx - μ • lxx
      let PBar := Q (k + 1) + fx * (Pk⁻¹ - μ • lxx)⁻¹ * fxᵀ
      let K := PBar * hxNextᵀ * (R (k + 1) + hxNext * PBar * hxNextᵀ)⁻¹
      let PNext := ((1 : Matrix (Fin nx) (Fin nx) ℝ) - K * hxNext) * PBar
      { E := E
        PBar := PBar
        K := K
        PNext := PNext
        μHatNext :=
          ((1 : Matrix (Fin nx) (Fin nx) ℝ) - K * hxNext) *ᵥ (fx *ᵥ μHatk - wNext) +
            K *ᵥ γNext +
            μ • (PNext *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (E⁻¹ *ᵥ (lxx *ᵥ μHatk + lx))))) } := by
  rfl

/-- Forward recursion computing `(P_k, \hat{\mu}_k)` for `k = 0, …, t` initialized at
`P_0 = P` and `\hat{\mu}_0 = \hat{x}_0 - x_0` (`method.tex:116-119`, Eq. `(14)`). -/
noncomputable def pastStressForward (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ × (Fin nx → ℝ)
  | 0 => (P, xHat0 - x 0)
  | k + 1 =>
    let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
    let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
    (st.PNext, st.μHatNext)

@[simp]
theorem pastStressForward_zero (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) :
    pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u 0 = (P, xHat0 - x 0) := by
  rfl

@[simp]
theorem pastStressForward_succ (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ) :
    pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u (k + 1) =
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
      (st.PNext, st.μHatNext) := by
  rfl

/-- Backward pass of the past-stress recursion (`method.tex:102`, Eq. `(12)`), computing `px_k`
for `k = t - 1, …, 0` from `px_t`. -/
noncomputable def pastStressBackward (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (pxt : Fin nx → ℝ) : ℕ → Fin nx → ℝ :=
  let rec back : ℕ → Fin nx → ℝ
    | 0 => pxt
    | m + 1 =>
      let k := t - (m + 1)
      let pxNext := back m
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
      st.E⁻¹ *ᵥ ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + pxNext)) +
        prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k)
  fun k ↦ if k ≤ t then back (t - k) else 0

theorem pastStressBackward_at_t (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (pxt : Fin nx → ℝ) :
    pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt t = pxt := by
  simp [pastStressBackward, pastStressBackward.back]

theorem pastStressBackward_of_lt {t k : ℕ} (hkt : k < t) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (pxt : Fin nx → ℝ) :
    let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
    let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
    pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt k =
      st.E⁻¹ *ᵥ ((dynJacX f x u k)ᵀ *ᵥ
          ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k +
            pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt (k + 1))) +
        prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k) := by
  dsimp only [pastStressBackward]
  rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
    show t - k = (t - (k + 1)) + 1 by omega]
  dsimp [pastStressBackward.back]
  rw [show t - ((t - (k + 1)) + 1) = k by omega]

theorem pastStressBackward_of_gt {t k : ℕ} (htk : t < k) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (pxt : Fin nx → ℝ) :
    pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt k = 0 := by
  dsimp only [pastStressBackward]
  rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)]

/-- **Information-form Kalman covariance and gain identities** via Woodbury inversion
(`PaperLib.LinearAlgebra.Matrix.Woodbury`):
- `P_{k+1}⁻¹ = (Q_{k+1} + f_k^x (P_k⁻¹ - μ \bar{\ell}_k^{xx})⁻¹ f_k^xᵀ)⁻¹`
  `+ h_{k+1}^xᵀ R_{k+1}⁻¹ h_{k+1}^x`
  `= Q_{k+1}⁻¹ - Q_{k+1}⁻¹ f_k^x E_{k+1}⁻¹ f_k^xᵀ Q_{k+1}⁻¹ + h_{k+1}^xᵀ R_{k+1}⁻¹ h_{k+1}^x`,
- `K_{k+1} = P_{k+1} h_{k+1}^xᵀ R_{k+1}⁻¹`, and
- `(I - K_{k+1} h_{k+1}^x) = P_{k+1} \bar{P}_{k+1}⁻¹`. -/
theorem pastStress_cov_inv_and_kalmanGain (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (Pk : Matrix (Fin nx) (Fin nx) ℝ) (μHatk : Fin nx → ℝ)
    (hQ : IsUnit (Q (k + 1))) (hR : IsUnit (R (k + 1)))
    (hM : IsUnit (Pk⁻¹ - μ • augCostHessXX t μ f h ℓ yMeas Q R x u k))
    (hE : IsUnit (pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk).E)
    (hS : IsUnit
      (R (k + 1) + measJacX h x (k + 1) *
        (pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk).PBar *
        (measJacX h x (k + 1))ᵀ)) :
    let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk
    let fx := dynJacX f x u k
    let hxNext := measJacX h x (k + 1)
    let lxx := augCostHessXX t μ f h ℓ yMeas Q R x u k
    IsUnit st.PBar ∧
      IsUnit st.PNext ∧
      st.PBar⁻¹ = (Q (k + 1))⁻¹ - (Q (k + 1))⁻¹ * fx * st.E⁻¹ * fxᵀ * (Q (k + 1))⁻¹ ∧
      st.PBar⁻¹ * fx = (Q (k + 1))⁻¹ * fx * st.E⁻¹ * (Pk⁻¹ - μ • lxx) ∧
      st.PNext⁻¹ =
        (Q (k + 1) + fx * (Pk⁻¹ - μ • lxx)⁻¹ * fxᵀ)⁻¹ + hxNextᵀ * (R (k + 1))⁻¹ * hxNext ∧
      st.PNext⁻¹ = (Q (k + 1))⁻¹ - (Q (k + 1))⁻¹ * fx * st.E⁻¹ * fxᵀ * (Q (k + 1))⁻¹ +
        hxNextᵀ * (R (k + 1))⁻¹ * hxNext ∧
      st.K = st.PNext * hxNextᵀ * (R (k + 1))⁻¹ ∧
      (1 : Matrix (Fin nx) (Fin nx) ℝ) - st.K * hxNext = st.PNext * st.PBar⁻¹ := by
  intro st fx hxNext lxx
  set M := Pk⁻¹ - μ • lxx
  have hMinv : IsUnit M⁻¹ := isUnit_inv_of_isUnit hM
  have hMinv_inv : M⁻¹⁻¹ = M := inv_inv_of_isUnit hM
  have hCap1 : M⁻¹⁻¹ + fxᵀ * (Q (k + 1))⁻¹ * fx = st.E := by
    rw [hMinv_inv]; dsimp [st, pastStressStepCompute, M, fx, lxx]; abel
  have hPBar_unit : IsUnit st.PBar := by
    have hiff := Matrix.isUnit_add_mul_mul_iff (A₁ := Q (k + 1)) fx (A₃ := M⁻¹) fxᵀ hQ hMinv
    rw [hCap1] at hiff; exact hiff.mpr hE
  have hPBar_inv :
      st.PBar⁻¹ = (Q (k + 1))⁻¹ - (Q (k + 1))⁻¹ * fx * st.E⁻¹ * fxᵀ * (Q (k + 1))⁻¹ := by
    have hw := Matrix.woodbury_inv_eq_sub_of_isUnit (A₁ := Q (k + 1)) (A₂ := fx) (A₃ := M⁻¹)
      (A₄ := fxᵀ) hQ hMinv hPBar_unit
    rw [hCap1] at hw; exact hw
  have hPBar_inv_fx : st.PBar⁻¹ * fx = (Q (k + 1))⁻¹ * fx * st.E⁻¹ * M := by
    have hw := Matrix.woodbury_inv_mul_eq (A₁ := Q (k + 1)) (A₂ := fx) (A₃ := M⁻¹) (A₄ := fxᵀ)
      hQ hMinv (hCap1.symm ▸ hE)
    rw [hCap1, hMinv_inv] at hw; exact hw
  have hPNext_eq_cap : st.PNext = (st.PBar⁻¹ + hxNextᵀ * (R (k + 1))⁻¹ * hxNext)⁻¹ := by
    have hw := Matrix.woodbury_capacitance_inv_eq_sub (A₁ := R (k + 1)) (A₂ := hxNext)
      (A₃ := st.PBar) (A₄ := hxNextᵀ) hR hPBar_unit hS
    dsimp [st, pastStressStepCompute] at hw ⊢
    rw [hw, sub_mul, one_mul, Matrix.mul_assoc]
  have hCap2_unit : IsUnit (st.PBar⁻¹ + hxNextᵀ * (R (k + 1))⁻¹ * hxNext) :=
    (Matrix.isUnit_add_mul_mul_iff
      (A₁ := R (k + 1)) hxNext (A₃ := st.PBar) hxNextᵀ hR hPBar_unit).mp hS
  have hPNext_unit : IsUnit st.PNext := hPNext_eq_cap ▸ isUnit_inv_of_isUnit hCap2_unit
  have hPNext_inv : st.PNext⁻¹ = st.PBar⁻¹ + hxNextᵀ * (R (k + 1))⁻¹ * hxNext :=
    hPNext_eq_cap ▸ inv_inv_of_isUnit hCap2_unit
  have hK_eq : st.K = st.PNext * hxNextᵀ * (R (k + 1))⁻¹ := by
    have hw := Matrix.mul_woodbury_inv_eq (A₁ := R (k + 1)) (A₂ := hxNext)
      (A₃ := st.PBar) (A₄ := hxNextᵀ) hR hPBar_unit hCap2_unit
    rw [← hPNext_eq_cap] at hw
    have hK_def : st.K = st.PBar * hxNextᵀ * (R (k + 1) + hxNext * st.PBar * hxNextᵀ)⁻¹ := rfl
    rw [hK_def, Matrix.mul_assoc st.PBar, hw]
    simp only [← Matrix.mul_assoc]
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hPBar_unit), Matrix.one_mul]
  have hIK_eq : (1 : Matrix (Fin nx) (Fin nx) ℝ) - st.K * hxNext = st.PNext * st.PBar⁻¹ := by
    calc (1 : Matrix (Fin nx) (Fin nx) ℝ) - st.K * hxNext
        = st.PNext * st.PNext⁻¹ - (st.PNext * hxNextᵀ * (R (k + 1))⁻¹) * hxNext := by
          rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hPNext_unit), hK_eq]
      _ = st.PNext * (st.PNext⁻¹ - hxNextᵀ * (R (k + 1))⁻¹ * hxNext) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc st.PNext, Matrix.mul_assoc st.PNext]
      _ = st.PNext * st.PBar⁻¹ := by rw [hPNext_inv, add_sub_cancel_right]
  exact ⟨hPBar_unit, hPNext_unit, hPBar_inv, hPBar_inv_fx, hPNext_inv,
    by rw [hPNext_inv, hPBar_inv], hK_eq, hIK_eq⟩

private noncomputable def pastBoundaryTerm (_T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (m : ℕ) : Fin nx → ℝ :=
  (if m = 0 then -μ⁻¹ • (P⁻¹ *ᵥ px 0)
    else μ⁻¹ • ((Q m)⁻¹ *ᵥ (dynJacX f x u (m - 1) *ᵥ px (m - 1) +
      (if t ≤ m - 1 then dynJacU f x u (m - 1) *ᵥ pu (m - 1) else 0) - px m))) +
  (if 1 ≤ m ∧ m ≤ t then
    -μ⁻¹ • ((measJacX h x m)ᵀ *ᵥ ((R m)⁻¹ *ᵥ (measJacX h x m *ᵥ px m)))
    else 0) -
  μ⁻¹ • (if m = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
    else (Q m)⁻¹ *ᵥ (x m - f (m - 1) (x (m - 1)) (u (m - 1)))) +
  μ⁻¹ • (if 1 ≤ m ∧ m ≤ t then
    (measJacX h x m)ᵀ *ᵥ ((R m)⁻¹ *ᵥ measDefect h yMeas x m) else 0)

private def pastRecurrenceAt (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (k : ℕ) : Prop :=
  let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
  let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
  px k = st.E⁻¹ *ᵥ ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
    prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k)

/-- Single-stage induction step for Proposition 2. -/
private lemma pastStress_single_stage {T t k : ℕ} (ht : t ≤ T) (hkt : k < t) {μ : ℝ} (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (Pk : Matrix (Fin nx) (Fin nx) ℝ) (μHatk : Fin nx → ℝ)
    (hQ : IsUnit (Q (k + 1))) (hR : IsUnit (R (k + 1)))
    (hM : IsUnit (Pk⁻¹ - μ • augCostHessXX t μ f h ℓ yMeas Q R x u k))
    (hE : IsUnit (pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk).E)
    (hS : IsUnit
      (R (k + 1) + measJacX h x (k + 1) *
        (pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk).PBar *
        (measJacX h x (k + 1))ᵀ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ))
    (hinv_k : pastBoundaryTerm T t μ f h xHat0 yMeas P Q R x u px pu k =
      -μ⁻¹ • (Pk⁻¹ *ᵥ (px k - μHatk))) :
    let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k Pk μHatk
    ((blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
        -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ↔
      px k = st.E⁻¹ *ᵥ
        ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
        Pk⁻¹ *ᵥ μHatk + μ • costGradX ℓ x u k)) ∧
    (px k = st.E⁻¹ *ᵥ
        ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
        Pk⁻¹ *ᵥ μHatk + μ • costGradX ℓ x u k) →
      pastBoundaryTerm T t μ f h xHat0 yMeas P Q R x u px pu (k + 1) =
        -μ⁻¹ • (st.PNext⁻¹ *ᵥ (px (k + 1) - st.μHatNext))) := by
  intro st
  have hkT : k ≠ T := by omega
  have hnot_tk : ¬ t ≤ k := by omega
  set fx := dynJacX f x u k
  set hxNext := measJacX h x (k + 1)
  set lxx := augCostHessXX t μ f h ℓ yMeas Q R x u k
  set lx := costGradX ℓ x u k
  set wNext := stateDefect f x u k
  set γNext := measDefect h yMeas x (k + 1)
  have hsum_k :
      blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k +
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k =
      -μ⁻¹ • (st.E *ᵥ px k - (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (wNext + px (k + 1))) +
        Pk⁻¹ *ᵥ μHatk + μ • lx)) := by
    have hsplit :
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k +
          blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k =
        lxx *ᵥ px k - μ⁻¹ • (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ px k - px (k + 1)))) +
          lx + μ⁻¹ • (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ wNext)) +
          pastBoundaryTerm T t μ f h xHat0 yMeas P Q R x u px pu k := by
      rw [blockHessActionX_def, blockGradX_def]; dsimp [pastBoundaryTerm]
      simp only [hkT, ite_false, hnot_tk, add_zero]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, hinv_k]
    have hE_def : st.E *ᵥ px k =
        Pk⁻¹ *ᵥ px k + fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ px k)) - μ • (lxx *ᵥ px k) := by
      have hEd : st.E = Pk⁻¹ + fxᵀ * (Q (k + 1))⁻¹ * fx - μ • lxx := rfl
      rw [hEd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hE_def]
    simp only [mulVec_add, mulVec_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hμ]
    ring
  have hiff :
      (blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
        -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ↔
      px k = st.E⁻¹ *ᵥ (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (wNext + px (k + 1))) +
        Pk⁻¹ *ᵥ μHatk + μ • lx) := by
    rw [eq_inv_mulVec_iff hE, ← add_eq_zero_iff_eq_neg, hsum_k]
    constructor
    · intro hzero
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr (inv_ne_zero hμ)))
    · intro hEq
      rw [hEq, sub_self, smul_zero]
  refine ⟨hiff, ?_⟩
  intro hpxk
  obtain ⟨_, hPNext_unit, hPBar_inv, hPBar_inv_fx, _, hPNext_inv_exp, hK_eq, hIK_eq⟩ :=
    pastStress_cov_inv_and_kalmanGain t μ f h ℓ yMeas Q R x u k Pk μHatk hQ hR hM hE hS
  have hPNext_μHat :
      st.PNext⁻¹ *ᵥ st.μHatNext =
        (Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (st.E⁻¹ *ᵥ (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ wNext) +
          Pk⁻¹ *ᵥ μHatk + μ • lx))) -
        (Q (k + 1))⁻¹ *ᵥ wNext + hxNextᵀ *ᵥ ((R (k + 1))⁻¹ *ᵥ γNext) := by
    have hμ_def : st.μHatNext =
        ((1 : Matrix (Fin nx) (Fin nx) ℝ) - st.K * hxNext) *ᵥ (fx *ᵥ μHatk - wNext) +
          st.K *ᵥ γNext +
          μ • (st.PNext *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (st.E⁻¹ *ᵥ (lxx *ᵥ μHatk + lx))))) := rfl
    rw [hμ_def, hIK_eq, hK_eq]
    simp only [mulVec_add, mulVec_smul, ← mulVec_mulVec]
    have hPNext_cancel : ∀ v : Fin nx → ℝ, st.PNext⁻¹ *ᵥ (st.PNext *ᵥ v) = v :=
      inv_mulVec_cancel_left hPNext_unit
    repeat rw [hPNext_cancel]
    rw [mulVec_sub, mulVec_mulVec, hPBar_inv_fx, hPBar_inv]
    have h1 : ((Q (k + 1))⁻¹ * fx * st.E⁻¹ * (Pk⁻¹ - μ • lxx)) *ᵥ μHatk =
        (Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (st.E⁻¹ *ᵥ (Pk⁻¹ *ᵥ μHatk))) -
          μ • ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (st.E⁻¹ *ᵥ (lxx *ᵥ μHatk)))) := by
      rw [Matrix.mul_sub, sub_mulVec, Matrix.mul_smul, smul_mulVec]
      simp [Matrix.mul_assoc, ← mulVec_mulVec]
    have h2 : ((Q (k + 1))⁻¹ - (Q (k + 1))⁻¹ * fx * st.E⁻¹ * fxᵀ * (Q (k + 1))⁻¹) *ᵥ wNext =
        (Q (k + 1))⁻¹ *ᵥ wNext -
          (Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (st.E⁻¹ *ᵥ (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ wNext)))) := by
      rw [sub_mulVec]
      repeat rw [← mulVec_mulVec]
    rw [h1, h2]
    dsimp only [fx, hxNext, lxx, lx, wNext, γNext, st]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hPNext_px :
      st.PNext⁻¹ *ᵥ px (k + 1) =
        (Q (k + 1))⁻¹ *ᵥ px (k + 1) -
          (Q (k + 1))⁻¹ *ᵥ (fx *ᵥ (st.E⁻¹ *ᵥ (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ px (k + 1))))) +
          hxNextᵀ *ᵥ ((R (k + 1))⁻¹ *ᵥ (hxNext *ᵥ px (k + 1))) := by
    rw [hPNext_inv_exp, add_mulVec, sub_mulVec]
    repeat rw [← mulVec_mulVec]
  have hdiff_k1 :
      st.PNext⁻¹ *ᵥ (px (k + 1) - st.μHatNext) =
        -((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ px k - px (k + 1) - wNext)) +
          hxNextᵀ *ᵥ ((R (k + 1))⁻¹ *ᵥ (hxNext *ᵥ px (k + 1) - γNext)) := by
    rw [mulVec_sub, hPNext_px, hPNext_μHat, hpxk]
    simp only [mulVec_add, mulVec_sub, mulVec_smul]
    dsimp only [fx, hxNext, lxx, lx, wNext, γNext, st]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dsimp [pastBoundaryTerm]
  have hmeas_k1 : 1 ≤ k + 1 ∧ k + 1 ≤ t := ⟨by omega, hkt⟩
  split_ifs
  rw [add_zero]
  have hwd : x (k + 1) - f k (x k) (u k) = wNext := rfl
  rw [hwd, hdiff_k1]
  simp only [mulVec_sub]
  dsimp only [fx, hxNext, wNext, γNext]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 2 (Past stress recursion, `method.tex:98-120`, Eqs. `(12)`–`(14)`)**:
For `t ≤ T` and `μ ≠ 0`, under nonsingularity of `P`, `Q_{k+1}`, `R_{k+1}`,
`P_k⁻¹ - μ \bar{\ell}_k^{xx}`, `E_{k+1}`, and `R_{k+1} + h_{k+1}^x \bar{P}_{k+1} h_{k+1}^xᵀ`
for `0 ≤ k < t`:
1. the first `t * n_x` rows of the Newton linear system (`blockHessActionX k = -blockGradX k`
   for `0 ≤ k < t`, repairing the `(t - 1) n_x` misprint in `method.tex:99`) are equivalent to
   the backward past-stress recursion `(12)`; and
2. whenever the backward recursion holds for `0 ≤ k < t`, the past-stress boundary terms at
   `k = t` collapse to `-μ⁻¹ • (P_t⁻¹ *ᵥ (px t - \hat{\mu}_t))`. -/
theorem pastStress_iff_newtonHead {T t : ℕ} (ht : t ≤ T) {μ : ℝ} (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hP : IsUnit P)
    (hQ : ∀ k < t, IsUnit (Q (k + 1)))
    (hR : ∀ k < t, IsUnit (R (k + 1)))
    (hM : ∀ k < t,
      IsUnit ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1⁻¹ -
        μ • augCostHessXX t μ f h ℓ yMeas Q R x u k))
    (hE : ∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS : ∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) :
    ((∀ k < t,
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
          -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ↔
      (∀ k < t,
        let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
        let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
        px k = st.E⁻¹ *ᵥ
          ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
          prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k))) ∧
    ((∀ k < t,
        let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
        let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
        px k = st.E⁻¹ *ᵥ
          ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
          prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k)) →
      let fwdT := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t
      (if t = 0 then -μ⁻¹ • (P⁻¹ *ᵥ px 0)
        else μ⁻¹ • ((Q t)⁻¹ *ᵥ (dynJacX f x u (t - 1) *ᵥ px (t - 1) +
          (if t ≤ t - 1 then dynJacU f x u (t - 1) *ᵥ pu (t - 1) else 0) - px t))) +
      (if 1 ≤ t ∧ t ≤ t then
        -μ⁻¹ • ((measJacX h x t)ᵀ *ᵥ ((R t)⁻¹ *ᵥ (measJacX h x t *ᵥ px t)))
        else 0) -
      μ⁻¹ • (if t = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
        else (Q t)⁻¹ *ᵥ (x t - f (t - 1) (x (t - 1)) (u (t - 1)))) +
      μ⁻¹ • (if 1 ≤ t ∧ t ≤ t then
        (measJacX h x t)ᵀ *ᵥ ((R t)⁻¹ *ᵥ measDefect h yMeas x t) else 0) =
      -μ⁻¹ • (fwdT.1⁻¹ *ᵥ (px t - fwdT.2))) := by
  have hind : ∀ m ≤ t,
      IsUnit (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u m).1 ∧
      ((∀ k < m,
          blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
            -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ↔
        (∀ k < m, pastRecurrenceAt t μ f h ℓ xHat0 yMeas P Q R x u px k)) ∧
      ((∀ k < m, pastRecurrenceAt t μ f h ℓ xHat0 yMeas P Q R x u px k) →
        let fwdM := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u m
        pastBoundaryTerm T t μ f h xHat0 yMeas P Q R x u px pu m =
          -μ⁻¹ • (fwdM.1⁻¹ *ᵥ (px m - fwdM.2))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hP, ⟨fun _ k hk ↦ by omega, fun _ k hk ↦ by omega⟩, fun _ ↦ ?_⟩
      dsimp [pastBoundaryTerm]
      simp only [pastStressForward_zero, add_zero, smul_zero, mulVec_sub, smul_sub]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    | succ m ih =>
      intro hmt
      have hm_lt : m < t := by omega
      obtain ⟨_, ih_iff, ih_inv⟩ := ih (by omega)
      set prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u m
      obtain ⟨_, hPNext_unit, _, _, _, _, _, _⟩ :=
        pastStress_cov_inv_and_kalmanGain t μ f h ℓ yMeas Q R x u m prev.1 prev.2
          (hQ m hm_lt) (hR m hm_lt) (hM m hm_lt) (hE m hm_lt) (hS m hm_lt)
      refine ⟨hPNext_unit, ?_, ?_⟩
      · constructor
        · intro hall
          have hback_m := ih_iff.mp fun k hk ↦ hall k (Nat.lt_succ_of_lt hk)
          have hstep := (pastStress_single_stage ht hm_lt hμ f h ℓ ℓT xHat0 yMeas P Q R x u
            prev.1 prev.2 (hQ m hm_lt) (hR m hm_lt) (hM m hm_lt) (hE m hm_lt)
            (hS m hm_lt) px pu (ih_inv hback_m)).1.mp (hall m (Nat.lt_succ_self m))
          intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hback_m k hlt
          · exact hstep
        · intro hback
          have hback_m : ∀ k < m, pastRecurrenceAt t μ f h ℓ xHat0 yMeas P Q R x u px k :=
            fun k hk ↦ hback k (Nat.lt_succ_of_lt hk)
          have hhead_m := ih_iff.mpr hback_m
          have hstep := (pastStress_single_stage ht hm_lt hμ f h ℓ ℓT xHat0 yMeas P Q R x u
            prev.1 prev.2 (hQ m hm_lt) (hR m hm_lt) (hM m hm_lt) (hE m hm_lt)
            (hS m hm_lt) px pu (ih_inv hback_m)).1.mpr (hback m (Nat.lt_succ_self m))
          intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hhead_m k hlt
          · exact hstep
      · intro hback
        have hback_m : ∀ k < m, pastRecurrenceAt t μ f h ℓ xHat0 yMeas P Q R x u px k :=
          fun k hk ↦ hback k (Nat.lt_succ_of_lt hk)
        exact (pastStress_single_stage ht hm_lt hμ f h ℓ ℓT xHat0 yMeas P Q R x u
          prev.1 prev.2 (hQ m hm_lt) (hR m hm_lt) (hM m hm_lt) (hE m hm_lt)
          (hS m hm_lt) px pu (ih_inv hback_m)).2 (hback m (Nat.lt_succ_self m))
  simpa only [pastBoundaryTerm, pastRecurrenceAt] using
    ⟨(hind t (le_refl t)).2.1, (hind t (le_refl t)).2.2⟩

end PastStress

end Papers.arxiv_2206_11341
