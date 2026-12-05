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
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stagewise Newton Method: Future-Stress Backward and Forward Passes

Formalizes Proposition 1 (`method.tex:68-92`, Eqs. `(8)`–`(11)`) of Armand Jordana, Bilal
Hammoud, Justin Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic Game
Control with Imperfect State Observation* (`arXiv:2206.11341v1`), proving symmetry of the
backward value matrices `V_k` and exact equivalence between the future-stress recursions and
the last `(T - t)(n_x + n_u)` rows of the block Newton linear system.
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

private lemma isUnit_one_sub_smul_mul_comm (μ : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - μ • (A * B)) ↔
      IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - μ • (B * A)) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - μ • (A * B) = 1 + ((-μ) • A) * B := by
    simp [sub_eq_add_neg]
  have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) - μ • (B * A) = 1 + B * ((-μ) • A) := by
    simp [sub_eq_add_neg]
  rw [h1, h2]
  exact Matrix.isUnit_one_add_mul_iff ((-μ) • A) B

/-- Shift identity relating `Γ_{k+1} = I - μ V_{k+1} Q_{k+1}` and `I - μ Q_{k+1} V_{k+1}`, plus
symmetry of `Γ_{k+1}⁻¹ * V_{k+1}` when `V_{k+1}` and `Q_{k+1}` are symmetric. -/
private lemma shift_gamma_identity (μ : ℝ) (Qk Vk : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Qk)
    (hΓ : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - μ • (Vk * Qk))) :
    let Γ := (1 : Matrix (Fin n) (Fin n) ℝ) - μ • (Vk * Qk)
    let Γ' := (1 : Matrix (Fin n) (Fin n) ℝ) - μ • (Qk * Vk)
    IsUnit Γ' ∧
      Qk⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℝ) - Γ'⁻¹) = -(μ • (Γ⁻¹ * Vk)) ∧
      Qk⁻¹ * Γ'⁻¹ * (μ • Qk) = μ • Γ⁻¹ ∧
      (Vk.IsSymm → Qk.IsSymm → (Γ⁻¹ * Vk).IsSymm) := by
  intro Γ Γ'
  have hΓ' : IsUnit Γ' := (isUnit_one_sub_smul_mul_comm μ Vk Qk).mp hΓ
  have hpush : Γ'⁻¹ * Qk = Qk * Γ⁻¹ := by
    by_cases hμ : μ = 0
    · simp [Γ, Γ', hμ]
    · have hA : Γ' = 1 + ((-μ) • Qk) * Vk := by simp [Γ', sub_eq_add_neg]
      have hB : Γ = 1 + Vk * ((-μ) • Qk) := by simp [Γ, sub_eq_add_neg]
      have h0 := Matrix.one_add_mul_inv_mul_eq (A₂ := (-μ) • Qk) (A₄ := Vk) (hA ▸ hΓ')
      rw [← hA, ← hB] at h0
      exact smul_right_injective _ (neg_ne_zero.mpr hμ)
        (by simpa [Matrix.mul_smul, Matrix.smul_mul] using h0)
  have hpushV : Vk * Γ'⁻¹ = Γ⁻¹ * Vk := by
    by_cases hμ : μ = 0
    · simp [Γ, Γ', hμ]
    · have hA : Γ = 1 + ((-μ) • Vk) * Qk := by simp [Γ, sub_eq_add_neg]
      have hB : Γ' = 1 + Qk * ((-μ) • Vk) := by simp [Γ', sub_eq_add_neg]
      have h0 := Matrix.one_add_mul_inv_mul_eq (A₂ := (-μ) • Vk) (A₄ := Qk) (hA ▸ hΓ)
      rw [← hA, ← hB] at h0
      exact (smul_right_injective _ (neg_ne_zero.mpr hμ)
        (by simpa [Matrix.mul_smul, Matrix.smul_mul] using h0)).symm
  refine ⟨hΓ', ?_, ?_, ?_⟩
  · have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - Γ'⁻¹ = -(μ • (Γ'⁻¹ * Qk * Vk)) := by
      have hexp : Γ'⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℝ) - μ • (Qk * Vk)) = 1 :=
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hΓ')
      rw [mul_sub, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc] at hexp
      calc (1 : Matrix (Fin n) (Fin n) ℝ) - Γ'⁻¹
          = -(Γ'⁻¹ - 1) := by abel
        _ = -(Γ'⁻¹ - (Γ'⁻¹ - μ • (Γ'⁻¹ * Qk * Vk))) := by rw [hexp]
        _ = -(μ • (Γ'⁻¹ * Qk * Vk)) := by abel
    rw [h1, hpush, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hQ), one_mul]
  · rw [Matrix.mul_smul, Matrix.mul_assoc, hpush, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hQ), one_mul]
  · intro hVsymm hQsymm
    rw [IsSymm, transpose_mul, transpose_nonsing_inv]
    have hΓT : Γᵀ = Γ' := by
      simp [Γ, Γ', transpose_sub, transpose_smul, transpose_mul, hVsymm.eq, hQsymm.eq]
    rw [hΓT, hVsymm.eq, hpushV]

private lemma isSymm_selfHess_of_contDiffAt {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ (2 : ℕ) g x) : (selfHess g x).IsSymm := by
  ext a b
  rw [selfHess_def, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  have hderiv : ∀ v : Fin n → ℝ,
      fderiv ℝ (fun y ↦ fderiv ℝ g y v) x =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) x) := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
  rw [hderiv (Pi.single a 1), hderiv (Pi.single b 1)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single b 1) (Pi.single a 1)

private lemma isSymm_vecSecondDeriv {F : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hF : ContDiffAt ℝ (2 : ℕ) F x) (a b : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single b 1)) x (Pi.single a 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single a 1)) x (Pi.single b 1) := by
  have hsymm := hF.isSymmSndFDerivAt (by simp)
  have hderiv : ∀ v : Fin n → ℝ,
      fderiv ℝ (fun y ↦ fderiv ℝ F y v) x =
        (ContinuousLinearMap.apply ℝ (Fin m → ℝ) v).comp (fderiv ℝ (fderiv ℝ F) x) := fun v ↦
    ((ContinuousLinearMap.apply ℝ (Fin m → ℝ) v).hasFDerivAt.comp x
      ((hF.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
  rw [hderiv (Pi.single b 1), hderiv (Pi.single a 1)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single a 1) (Pi.single b 1)

/-- Under `C²` smoothness in `x_k` of `ℓ_k(·, u_k)`, `f_k(·, u_k)`, and (when `1 ≤ k ≤ t`) `h_k`,
the augmented state Hessian `augCostHessXX` is symmetric. -/
theorem isSymm_augCostHessXX {nx ny nu : ℕ} (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ)
    (hℓ : ContDiffAt ℝ (2 : ℕ) (fun z ↦ ℓ k z (u k)) (x k))
    (hf : ContDiffAt ℝ (2 : ℕ) (fun z ↦ f k z (u k)) (x k))
    (hh : 1 ≤ k ∧ k ≤ t → ContDiffAt ℝ (2 : ℕ) (h k) (x k)) :
    (augCostHessXX t μ f h ℓ yMeas Q R x u k).IsSymm := by
  rw [augCostHessXX_def]
  refine ((isSymm_selfHess_of_contDiffAt hℓ).add ?_).add ?_
  · rw [IsSymm]; ext a b; dsimp [Matrix.transpose_apply, Matrix.of_apply]
    rw [isSymm_vecSecondDeriv hf a b]
  · split_ifs with hk
    · rw [IsSymm]; ext a b; dsimp [Matrix.transpose_apply, Matrix.of_apply]
      rw [isSymm_vecSecondDeriv (hh hk) a b]
    · exact isSymm_zero

/-- Under `C²` smoothness of `ℓ_k(x_k, ·)` and `f_k(x_k, ·)`, `augCostHessUU` is symmetric. -/
theorem isSymm_augCostHessUU {nx nu : ℕ} (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) (k : ℕ)
    (hℓ : ContDiffAt ℝ (2 : ℕ) (fun v ↦ ℓ k (x k) v) (u k))
    (hf : ContDiffAt ℝ (2 : ℕ) (fun v ↦ f k (x k) v) (u k)) :
    (augCostHessUU μ f ℓ Q x u k).IsSymm := by
  rw [augCostHessUU_def]
  refine (isSymm_selfHess_of_contDiffAt hℓ).add ?_
  rw [IsSymm]; ext a b; dsimp [Matrix.transpose_apply, Matrix.of_apply]
  rw [isSymm_vecSecondDeriv hf a b]

/-- Under `C²` smoothness of `ℓ_T` (and `h_T` when `1 ≤ T ≤ t`), `termHessXX` and `termHessXXAug`
are symmetric. -/
theorem isSymm_termHessXX {nx : ℕ} {ℓT : (Fin nx → ℝ) → ℝ} {xT : Fin nx → ℝ}
    (hℓT : ContDiffAt ℝ (2 : ℕ) ℓT xT) :
    (termHessXX ℓT xT).IsSymm :=
  isSymm_selfHess_of_contDiffAt hℓT

theorem isSymm_termHessXXAug {nx ny : ℕ} (T t : ℕ) (μ : ℝ)
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (xT : Fin nx → ℝ)
    (hℓT : ContDiffAt ℝ (2 : ℕ) ℓT xT)
    (hhT : 1 ≤ T ∧ T ≤ t → ContDiffAt ℝ (2 : ℕ) (h T) xT) :
    (termHessXXAug T t μ h ℓT yMeas R xT).IsSymm := by
  rw [termHessXXAug_def]
  refine (isSymm_termHessXX hℓT).add ?_
  split_ifs with hk
  · rw [IsSymm]; ext a b; dsimp [Matrix.transpose_apply, Matrix.of_apply]
    rw [isSymm_vecSecondDeriv (hhT hk) a b]
  · exact isSymm_zero

end MatrixHelpers

/-! ## Proposition 1: Future Stress Recursion -/

section FutureStress

variable {nx ny nu : ℕ}

/-- Stagewise quantities `(Γ_{k+1}, Q_{uu,k}, Q_{ux,k}, Q_{u,k}, G_k, g_k, V_k, v_k)` computed
at stage `k` of the future-stress backward recursion (`method.tex:77-85`, Eq. `(10)`). -/
structure FutureStressStep (nx nu : ℕ) where
  /-- Shift matrix `Γ_{k+1} = I - μ V_{k+1} Q_{k+1}`. -/
  ΓNext : Matrix (Fin nx) (Fin nx) ℝ
  /-- Control-control Q-Hessian `Q_{uu,k}`. -/
  Quu : Matrix (Fin nu) (Fin nu) ℝ
  /-- Control-state Q-Hessian `Q_{ux,k}`. -/
  Qux : Matrix (Fin nu) (Fin nx) ℝ
  /-- Control Q-gradient `Q_{u,k}`. -/
  Qu : Fin nu → ℝ
  /-- Feedback gain `G_k = -Q_{uu,k}⁻¹ Q_{ux,k}`. -/
  G : Matrix (Fin nu) (Fin nx) ℝ
  /-- Feedforward step `g_k = -Q_{uu,k}⁻¹ Q_{u,k}`. -/
  g : Fin nu → ℝ
  /-- Value Hessian `V_k`. -/
  V : Matrix (Fin nx) (Fin nx) ℝ
  /-- Value gradient `v_k`. -/
  v : Fin nx → ℝ

/-- Single-stage backward operator for the future-stress recursion (`method.tex:77-85`). -/
noncomputable def futureStressStepCompute (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (VNext : Matrix (Fin nx) (Fin nx) ℝ) (vNext : Fin nx → ℝ) :
    FutureStressStep nx nu :=
  let ΓNext := (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext * Q (k + 1))
  let fx := dynJacX f x u k
  let fu := dynJacU f x u k
  let wNext := stateDefect f x u k
  let lxx := augCostHessXX t μ f h ℓ yMeas Q R x u k
  let lux := augCostHessUX μ f ℓ Q x u k
  let luu := augCostHessUU μ f ℓ Q x u k
  let lx := costGradX ℓ x u k
  let lu := costGradU ℓ x u k
  let Quu := luu + fuᵀ * ΓNext⁻¹ * VNext * fu
  let Qux := lux + fuᵀ * ΓNext⁻¹ * VNext * fx
  let shiftVec := ΓNext⁻¹ *ᵥ (vNext - VNext *ᵥ wNext)
  let Qu := lu + fuᵀ *ᵥ shiftVec
  let G := -Quu⁻¹ * Qux
  let g := -(Quu⁻¹ *ᵥ Qu)
  let V := lxx + fxᵀ * ΓNext⁻¹ * VNext * fx + Quxᵀ * G
  let v := lx + fxᵀ *ᵥ shiftVec + Quxᵀ *ᵥ g
  { ΓNext, Quu, Qux, Qu, G, g, V, v }

theorem futureStressStepCompute_def (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (VNext : Matrix (Fin nx) (Fin nx) ℝ) (vNext : Fin nx → ℝ) :
    futureStressStepCompute t μ f h ℓ yMeas Q R x u k VNext vNext =
      let ΓNext := (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext * Q (k + 1))
      let fx := dynJacX f x u k
      let fu := dynJacU f x u k
      let wNext := stateDefect f x u k
      let Quu := augCostHessUU μ f ℓ Q x u k + fuᵀ * ΓNext⁻¹ * VNext * fu
      let Qux := augCostHessUX μ f ℓ Q x u k + fuᵀ * ΓNext⁻¹ * VNext * fx
      let shiftVec := ΓNext⁻¹ *ᵥ (vNext - VNext *ᵥ wNext)
      let Qu := costGradU ℓ x u k + fuᵀ *ᵥ shiftVec
      let G := -Quu⁻¹ * Qux
      let g := -(Quu⁻¹ *ᵥ Qu)
      { ΓNext := ΓNext
        Quu := Quu
        Qux := Qux
        Qu := Qu
        G := G
        g := g
        V := augCostHessXX t μ f h ℓ yMeas Q R x u k + fxᵀ * ΓNext⁻¹ * VNext * fx + Quxᵀ * G
        v := costGradX ℓ x u k + fxᵀ *ᵥ shiftVec + Quxᵀ *ᵥ g } := by
  rfl

private lemma isSymm_futureStressStepCompute_V (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (k : ℕ) (VNext : Matrix (Fin nx) (Fin nx) ℝ) (vNext : Fin nx → ℝ)
    (hQ : IsUnit (Q (k + 1))) (hQsymm : (Q (k + 1)).IsSymm)
    (hVsymm : VNext.IsSymm)
    (hΓ : IsUnit (futureStressStepCompute t μ f h ℓ yMeas Q R x u k VNext vNext).ΓNext)
    (hlxx : (augCostHessXX t μ f h ℓ yMeas Q R x u k).IsSymm)
    (hluu : (augCostHessUU μ f ℓ Q x u k).IsSymm) :
    (futureStressStepCompute t μ f h ℓ yMeas Q R x u k VNext vNext).V.IsSymm := by
  obtain ⟨_, _, _, hΓV_symm⟩ := shift_gamma_identity μ (Q (k + 1)) VNext hQ hΓ
  have hS : (((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext * Q (k + 1)))⁻¹ * VNext).IsSymm :=
    hΓV_symm hVsymm hQsymm
  dsimp [futureStressStepCompute]
  refine (hlxx.add ?_).add ?_
  · rw [IsSymm]
    simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
    rw [← Matrix.mul_assoc VNextᵀ, ← transpose_mul, hS.eq, Matrix.mul_assoc]
  · have hQuuSymm : (augCostHessUU μ f ℓ Q x u k +
        (dynJacU f x u k)ᵀ * ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext * Q (k + 1)))⁻¹ *
          VNext * dynJacU f x u k).IsSymm := by
      refine hluu.add ?_
      rw [IsSymm]
      simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
      rw [← Matrix.mul_assoc VNextᵀ, ← transpose_mul, hS.eq, Matrix.mul_assoc]
    rw [IsSymm, transpose_mul]
    simp only [Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_mul,
      transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc] at hQuuSymm ⊢
    rw [hQuuSymm.eq]

/-- Backward recursion computing `(V_{T - m}, v_{T - m})` from `(VT, vT)` (`method.tex:77-89`). -/
noncomputable def futureStressBackwardAux (t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (T : ℕ) (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ × (Fin nx → ℝ)
  | 0 => (VT, vT)
  | m + 1 =>
    let next := futureStressBackwardAux t μ f h ℓ yMeas Q R x u T VT vT m
    let st := futureStressStepCompute t μ f h ℓ yMeas Q R x u (T - (m + 1)) next.1 next.2
    (st.V, st.v)

/-- Value pair `(V_k, v_k)` at stage `k ≤ T` of the future-stress recursion. -/
noncomputable def futureStressValue (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ) (k : ℕ) :
    Matrix (Fin nx) (Fin nx) ℝ × (Fin nx → ℝ) :=
  futureStressBackwardAux t μ f h ℓ yMeas Q R x u T VT vT (T - k)

/-- Stagewise backward data `FutureStressStep` at stage `k < T` (`method.tex:77-85`). -/
noncomputable def futureStressBackward (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ) (k : ℕ) :
    FutureStressStep nx nu :=
  let next := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
  futureStressStepCompute t μ f h ℓ yMeas Q R x u k next.1 next.2

theorem futureStressBackward_def (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ) (k : ℕ) :
    futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k =
      let next := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
      futureStressStepCompute t μ f h ℓ yMeas Q R x u k next.1 next.2 := by rfl

@[simp]
theorem futureStressValue_at_T (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ) :
    futureStressValue T t μ f h ℓ yMeas Q R x u VT vT T = (VT, vT) := by
  simp [futureStressValue, futureStressBackwardAux]

theorem futureStressValue_of_lt {T t k : ℕ} (hkT : k < T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ) :
    futureStressValue T t μ f h ℓ yMeas Q R x u VT vT k =
      let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
      (st.V, st.v) := by
  have hsub : T - k = (T - (k + 1)) + 1 := by omega
  have hTk : T - ((T - (k + 1)) + 1) = k := by omega
  dsimp only [futureStressValue, futureStressBackward]
  rw [hsub]
  dsimp only [futureStressBackwardAux]
  rw [hTk]

/-- Symmetry of `(futureStressValue ... k).1` for all `t ≤ k ≤ T` by backward induction from `T`. -/
theorem isSymm_futureStressValue_fst {T t : ℕ} (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ)
    (hVT : VT.IsSymm)
    (hQ : ∀ j, t ≤ j → j < T → IsUnit (Q (j + 1)) ∧ (Q (j + 1)).IsSymm)
    (hΓ : ∀ j, t ≤ j → j < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT j).ΓNext)
    (hlxx : ∀ j, t ≤ j → j < T → (augCostHessXX t μ f h ℓ yMeas Q R x u j).IsSymm)
    (hluu : ∀ j, t ≤ j → j < T → (augCostHessUU μ f ℓ Q x u j).IsSymm) :
    ∀ k, t ≤ k → k ≤ T → (futureStressValue T t μ f h ℓ yMeas Q R x u VT vT k).1.IsSymm := by
  suffices haux : ∀ m ≤ T - t,
      (futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (T - m)).1.IsSymm by
    intro k htk hkT
    simpa [show T - (T - k) = k by omega] using haux (T - k) (by omega)
  intro m
  induction m with
  | zero => intro _; simp [hVT]
  | succ m ih =>
    intro hm
    set k := T - (m + 1)
    have htk : t ≤ k := by omega
    have hkT : k < T := by omega
    rw [futureStressValue_of_lt hkT]
    dsimp [futureStressBackward]
    refine isSymm_futureStressStepCompute_V t μ f h ℓ yMeas Q R x u k _ _
      (hQ k htk hkT).1 (hQ k htk hkT).2 ?_ (hΓ k htk hkT) (hlxx k htk hkT) (hluu k htk hkT)
    rw [show k + 1 = T - m by omega]
    exact ih (by omega)

/-- Whenever `t < T` or `h_T` has zero second derivative at `x_T` (in particular when `h_T` is
affine), the exact terminal Hessian `termHessXXAug` coincides with `termHessXX ℓT (x T)`
(`method.tex:89`). -/
theorem termHessXXAug_eq_termHessXX {T t : ℕ} (μ : ℝ)
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (xT : Fin nx → ℝ)
    (hcond : t < T ∨ ∀ a b : Fin nx,
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) xT (Pi.single a 1) = 0) :
    termHessXXAug T t μ h ℓT yMeas R xT = termHessXX ℓT xT := by
  rw [termHessXXAug_def]
  rcases hcond with hlt | hh0
  · rw [ite_eq_right_iff.mpr (by omega), add_zero]
  · split_ifs with h1
    · suffices hzero : (Matrix.of fun a b ↦
          μ⁻¹ * (measDefect h yMeas (fun _ ↦ xT) T ⬝ᵥ ((R T)⁻¹ *ᵥ
            fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) xT (Pi.single a 1)))) = 0 by
        rw [hzero, add_zero]
      ext a b; simp [hh0 a b]
    · exact add_zero _

/-- Forward pass of the future-stress recursion (`method.tex:71-74`, Eqs. `(8)`–`(9)`), rolling out
`(px_k, pu_k)` for `k ≥ t` starting from a given state step `px_t` at stage `t`. -/
noncomputable def futureStressForward (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ)
    (pxt : Fin nx → ℝ) : (ℕ → (Fin nx → ℝ)) × (ℕ → (Fin nu → ℝ)) :=
  let rec rollX : ℕ → (Fin nx → ℝ)
    | 0 => pxt
    | m + 1 =>
      let k := t + m
      let pxk := rollX m
      let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
      let puk := st.G *ᵥ pxk + st.g
      let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
      let Γ' := (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1)
      Γ'⁻¹ *ᵥ (dynJacX f x u k *ᵥ pxk + dynJacU f x u k *ᵥ puk +
        μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k)
  let px : ℕ → (Fin nx → ℝ) := fun k ↦ if k < t then 0 else rollX (k - t)
  let pu : ℕ → (Fin nu → ℝ) := fun k ↦
    if k < t then 0
    else
      let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
      st.G *ᵥ px k + st.g
  (px, pu)

theorem futureStressForward_px_at_t (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ)
    (pxt : Fin nx → ℝ) :
    (futureStressForward T t μ f h ℓ yMeas Q R x u VT vT pxt).1 t = pxt := by
  simp [futureStressForward, futureStressForward.rollX]

theorem futureStressForward_step {T t k : ℕ} (htk : t ≤ k) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ)
    (pxt : Fin nx → ℝ) :
    let res := futureStressForward T t μ f h ℓ yMeas Q R x u VT vT pxt
    let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
    let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
    res.2 k = st.G *ᵥ res.1 k + st.g ∧
      res.1 (k + 1) =
        ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1))⁻¹ *ᵥ
          (dynJacX f x u k *ᵥ res.1 k + dynJacU f x u k *ᵥ res.2 k +
            μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k) := by
  have hnot1 : ¬ k < t := Nat.not_lt.mpr htk
  have hnot2 : ¬ k + 1 < t := by omega
  dsimp only [futureStressForward]
  constructor
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), show k + 1 - t = (k - t) + 1 by omega]
    dsimp [futureStressForward.rollX]
    rw [show t + (k - t) = k by omega]

private noncomputable def futureBoundaryTerm (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (k : ℕ) : Fin nx → ℝ :=
  if k = T then termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T + termGradX ℓT (x T)
  else
    augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ px k +
      augCostHessXU μ f ℓ Q x u k *ᵥ pu k -
      μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
        (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k - px (k + 1)))) +
      (costGradX ℓ x u k + μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
        stateDefect f x u k)))

private def futureRecurrenceAt (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ)
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) (k : ℕ) : Prop :=
  let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
  let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
  pu k = st.G *ᵥ px k + st.g ∧
    px (k + 1) =
      ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1))⁻¹ *ᵥ
        (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k +
          μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k)

/-- Core single-stage algebraic lemma for Proposition 1. -/
private lemma futureStress_single_stage {t k : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (yMeas : ℕ → (Fin ny → ℝ))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VNext : Matrix (Fin nx) (Fin nx) ℝ) (vNext : Fin nx → ℝ)
    (hQ : IsUnit (Q (k + 1))) (hQsymm : (Q (k + 1)).IsSymm)
    (hVsymm : VNext.IsSymm)
    (pxk pxNext : Fin nx → ℝ) (puk : Fin nu → ℝ)
    (hΓ : IsUnit (futureStressStepCompute t μ f h ℓ yMeas Q R x u k VNext vNext).ΓNext)
    (hQuu : IsUnit (futureStressStepCompute t μ f h ℓ yMeas Q R x u k VNext vNext).Quu) :
    let st := futureStressStepCompute t μ f h ℓ yMeas Q R x u k VNext vNext
    let fx := dynJacX f x u k
    let fu := dynJacU f x u k
    let wNext := stateDefect f x u k
    let Γ' := (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * VNext)
    ((μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk - pxNext)) + VNext *ᵥ pxNext =
        -(vNext - μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ wNext))) ↔
      pxNext = Γ'⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk + μ • (Q (k + 1) *ᵥ vNext) - wNext)) ∧
    (pxNext = Γ'⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk + μ • (Q (k + 1) *ᵥ vNext) - wNext) →
      ((augCostHessUX μ f ℓ Q x u k *ᵥ pxk + augCostHessUU μ f ℓ Q x u k *ᵥ puk -
          μ⁻¹ • (fuᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk - pxNext))) =
          -blockGradU μ f ℓ Q x u k) ↔
        puk = st.G *ᵥ pxk + st.g) ∧
      (puk = st.G *ᵥ pxk + st.g →
        augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ pxk + augCostHessXU μ f ℓ Q x u k *ᵥ puk -
            μ⁻¹ • (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk - pxNext))) +
            (costGradX ℓ x u k + μ⁻¹ • (fxᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ wNext))) =
          st.V *ᵥ pxk + st.v)) := by
  intro st fx fu wNext Γ'
  obtain ⟨hΓ', hshift1, hshift2, hΓV_symm⟩ := shift_gamma_identity μ (Q (k + 1)) VNext hQ hΓ
  set Γ := st.ΓNext
  have hPartA :
      (μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk - pxNext)) + VNext *ᵥ pxNext =
        -(vNext - μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ wNext))) ↔
      pxNext = Γ'⁻¹ *ᵥ (fx *ᵥ pxk + fu *ᵥ puk + μ • (Q (k + 1) *ᵥ vNext) - wNext) := by
    rw [eq_inv_mulVec_iff hΓ']
    have hΓ'px : Γ' *ᵥ pxNext = pxNext - μ • (Q (k + 1) *ᵥ (VNext *ᵥ pxNext)) := by
      simp [Γ', sub_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec]
    rw [hΓ'px]
    constructor
    · intro hrel
      have hcongr := congr_arg (fun z ↦ μ • (Q (k + 1) *ᵥ z)) hrel
      rw [mulVec_add, mulVec_smul, mul_inv_mulVec_cancel_left hQ,
        mulVec_neg, mulVec_sub, mulVec_smul, mul_inv_mulVec_cancel_left hQ] at hcongr
      simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hμ, one_smul] at hcongr
      ext i; have hi := congr_fun hcongr i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
    · intro hΓ'eq
      have hvec : fx *ᵥ pxk + fu *ᵥ puk - pxNext =
          -(μ • (Q (k + 1) *ᵥ (VNext *ᵥ pxNext))) - μ • (Q (k + 1) *ᵥ vNext) + wNext := by
        ext i; have hi := congr_fun hΓ'eq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
      rw [hvec]
      simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_smul, smul_add, smul_sub, smul_neg,
        smul_smul, inv_mul_cancel₀ hμ, one_smul, inv_mulVec_cancel_left hQ]
      abel
  refine ⟨hPartA, ?_⟩
  intro hpxNext
  set s := fx *ᵥ pxk + fu *ᵥ puk
  have hdiff_expr :
      -(μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ (s - pxNext))) =
        (Γ⁻¹ * VNext) *ᵥ s + Γ⁻¹ *ᵥ (vNext - VNext *ᵥ wNext) -
          μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ wNext) := by
    rw [hpxNext]
    have hsplit : s - Γ'⁻¹ *ᵥ (s + μ • (Q (k + 1) *ᵥ vNext) - wNext) =
        ((1 : Matrix (Fin nx) (Fin nx) ℝ) - Γ'⁻¹) *ᵥ s -
          (Γ'⁻¹ * (μ • Q (k + 1))) *ᵥ vNext + Γ'⁻¹ *ᵥ wNext := by
      rw [← mulVec_mulVec (v := vNext) Γ'⁻¹ (μ • Q (k + 1)), Matrix.smul_mulVec]
      simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_sub]
      abel
    have hinv_1w : (Q (k + 1))⁻¹ *ᵥ (Γ'⁻¹ *ᵥ wNext) =
        (Q (k + 1))⁻¹ *ᵥ wNext -
          ((Q (k + 1))⁻¹ * ((1 : Matrix (Fin nx) (Fin nx) ℝ) - Γ'⁻¹)) *ᵥ wNext := by
      rw [Matrix.mul_sub, sub_mulVec, Matrix.mul_one, ← mulVec_mulVec]
      abel
    have hΓ_def : (1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext * Q (k + 1)) = Γ := rfl
    rw [hsplit, mulVec_add, mulVec_sub,
      mulVec_mulVec (v := s) (Q (k + 1))⁻¹ ((1 : Matrix (Fin nx) (Fin nx) ℝ) - Γ'⁻¹),
      mulVec_mulVec (v := vNext) (Q (k + 1))⁻¹ (Γ'⁻¹ * (μ • Q (k + 1))),
      ← Matrix.mul_assoc (Q (k + 1))⁻¹ Γ'⁻¹ (μ • Q (k + 1)),
      hinv_1w, hshift1, hshift2, hΓ_def]
    simp only [neg_mulVec, smul_mulVec, smul_add, smul_sub, smul_neg,
      smul_smul, inv_mul_cancel₀ hμ, one_smul, mulVec_sub, ← mulVec_mulVec]
    abel
  have hctrl_lhs :
      augCostHessUX μ f ℓ Q x u k *ᵥ pxk + augCostHessUU μ f ℓ Q x u k *ᵥ puk -
          μ⁻¹ • (fuᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (s - pxNext))) +
        blockGradU μ f ℓ Q x u k =
      st.Quu *ᵥ puk + st.Qux *ᵥ pxk + st.Qu := by
    rw [sub_eq_add_neg, ← mulVec_smul, ← mulVec_neg, hdiff_expr]
    have hQuu_def : st.Quu = augCostHessUU μ f ℓ Q x u k + fuᵀ * Γ⁻¹ * VNext * fu := rfl
    have hQux_def : st.Qux = augCostHessUX μ f ℓ Q x u k + fuᵀ * Γ⁻¹ * VNext * fx := rfl
    have hQu_def : st.Qu = costGradU ℓ x u k + fuᵀ *ᵥ (Γ⁻¹ *ᵥ (vNext - VNext *ᵥ wNext)) := rfl
    rw [hQuu_def, hQux_def, hQu_def, add_mulVec, add_mulVec]
    rw [blockGradU_def]; dsimp [s, fu, wNext]
    simp only [Matrix.mul_assoc, mulVec_add, mulVec_sub, mulVec_smul, ← mulVec_mulVec]
    abel
  have hctrl_iff :
      (augCostHessUX μ f ℓ Q x u k *ᵥ pxk + augCostHessUU μ f ℓ Q x u k *ᵥ puk -
          μ⁻¹ • (fuᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (s - pxNext))) =
        -blockGradU μ f ℓ Q x u k) ↔
      puk = st.G *ᵥ pxk + st.g := by
    rw [← add_eq_zero_iff_eq_neg, hctrl_lhs]
    have hGg : st.G *ᵥ pxk + st.g = st.Quu⁻¹ *ᵥ (-(st.Qux *ᵥ pxk + st.Qu)) := by
      have hG_def : st.G = -st.Quu⁻¹ * st.Qux := rfl
      have hg_def : st.g = -(st.Quu⁻¹ *ᵥ st.Qu) := rfl
      rw [hG_def, hg_def, Matrix.neg_mul, neg_mulVec, ← mulVec_mulVec, mulVec_neg, mulVec_add,
        neg_add]
    rw [hGg, eq_inv_mulVec_iff hQuu]
    dsimp only [st]
    simp only [add_assoc, add_eq_zero_iff_eq_neg]
  refine ⟨hctrl_iff, ?_⟩
  intro hpuk
  rw [sub_eq_add_neg _ (μ⁻¹ • _), ← mulVec_smul, ← mulVec_neg, hdiff_expr]
  have hQuxT : st.Quxᵀ = augCostHessXU μ f ℓ Q x u k + fxᵀ * Γ⁻¹ * VNext * fu := by
    dsimp [st, futureStressStepCompute]
    rw [augCostHessUX_def, transpose_add, transpose_transpose]
    congr 1
    simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
    have hS : VNextᵀ * (((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (VNext * Q (k + 1)))⁻¹)ᵀ =
        Γ⁻¹ * VNext := by
      rw [← transpose_mul]; exact (hΓV_symm hVsymm hQsymm).eq
    rw [← Matrix.mul_assoc VNextᵀ, hS, Matrix.mul_assoc]
  have hV_def : st.V =
      augCostHessXX t μ f h ℓ yMeas Q R x u k + fxᵀ * Γ⁻¹ * VNext * fx + st.Quxᵀ * st.G := rfl
  have hv_def : st.v =
      costGradX ℓ x u k + fxᵀ *ᵥ (Γ⁻¹ *ᵥ (vNext - VNext *ᵥ wNext)) + st.Quxᵀ *ᵥ st.g := rfl
  rw [hV_def, hv_def, add_mulVec, add_mulVec, ← mulVec_mulVec pxk st.Quxᵀ st.G]
  have hcollect : st.Quxᵀ *ᵥ (st.G *ᵥ pxk) + st.Quxᵀ *ᵥ st.g = st.Quxᵀ *ᵥ puk := by
    rw [← mulVec_add, ← hpuk]
  have hsum_rearr :
      augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ pxk +
        (fxᵀ * Γ⁻¹ * VNext * fx) *ᵥ pxk + st.Quxᵀ *ᵥ (st.G *ᵥ pxk) +
        (costGradX ℓ x u k + fxᵀ *ᵥ (Γ⁻¹ *ᵥ (vNext - VNext *ᵥ wNext)) + st.Quxᵀ *ᵥ st.g) =
      augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ pxk +
        (fxᵀ * Γ⁻¹ * VNext * fx) *ᵥ pxk +
        (costGradX ℓ x u k + fxᵀ *ᵥ (Γ⁻¹ *ᵥ (vNext - VNext *ᵥ wNext))) +
        (st.Quxᵀ *ᵥ (st.G *ᵥ pxk) + st.Quxᵀ *ᵥ st.g) := by abel
  rw [hsum_rearr, hcollect, hQuxT]
  dsimp [s]
  simp only [Matrix.mul_assoc, add_mulVec, mulVec_add, mulVec_sub, mulVec_smul, ← mulVec_mulVec]
  abel

/-- **Proposition 1 (Future stress recursion, `method.tex:68-92`, Eqs. `(8)`–`(11)`)**:
Starting from terminal `(VT, vT)` with `VT = termHessXXAug T t μ h ℓT yMeas R (x T)` and
`vT = termGradX ℓT (x T)` (which equals `(termHessXX ℓT (x T), termGradX ℓT (x T))` whenever
`t < T` or `h_T` has zero second derivative at `x T` by `termHessXXAug_eq_termHessXX`), under
nonsingularity of `Q_{k+1}`, `Γ_{k+1}`, and `Q_{uu,k}` and symmetry of `Q_{k+1}`,
`augCostHessXX`, `augCostHessUU`, and `VT`, the last `(T - t)(n_x + n_u)` rows of the Newton
linear system (`blockHessActionU = -blockGradU` for `t ≤ k < T` and
`blockHessActionX = -blockGradX` for `t + 1 ≤ k ≤ T`) are equivalent to the forward-pass
equations `(8)`–`(9)`, and when `t < T` reduce the future coupling terms at `k = t` to
`V_t *ᵥ px t + v_t`. -/
theorem futureStress_iff_newtonTail {T t : ℕ} (ht : t ≤ T) {μ : ℝ} (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (VT : Matrix (Fin nx) (Fin nx) ℝ) (vT : Fin nx → ℝ)
    (hVT_eq : VT = termHessXXAug T t μ h ℓT yMeas R (x T))
    (hvT_eq : vT = termGradX ℓT (x T))
    (hVT_symm : VT.IsSymm)
    (hQ : ∀ k, t ≤ k → k < T → IsUnit (Q (k + 1)) ∧ (Q (k + 1)).IsSymm)
    (hlxx : ∀ k, t ≤ k → k < T → (augCostHessXX t μ f h ℓ yMeas Q R x u k).IsSymm)
    (hluu : ∀ k, t ≤ k → k < T → (augCostHessUU μ f ℓ Q x u k).IsSymm)
    (hΓ : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k).ΓNext)
    (hQuu : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k).Quu)
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ)) :
    (((∀ k, t + 1 ≤ k → k ≤ T →
          blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k =
            -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k) ∧
        (∀ k, t ≤ k → k < T →
          blockHessActionU μ f ℓ Q x u px pu k = -blockGradU μ f ℓ Q x u k)) ↔
      (∀ k, t ≤ k → k < T →
        let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
        let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
        pu k = st.G *ᵥ px k + st.g ∧
          px (k + 1) =
            ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1))⁻¹ *ᵥ
              (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k +
                μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k))) ∧
    ((∀ k, t ≤ k → k < T →
        let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
        let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
        pu k = st.G *ᵥ px k + st.g ∧
          px (k + 1) =
            ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1))⁻¹ *ᵥ
              (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k +
                μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k)) →
      let valT := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t
      (if t = T then termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T + termGradX ℓT (x T)
        else
          augCostHessXX t μ f h ℓ yMeas Q R x u t *ᵥ px t +
            augCostHessXU μ f ℓ Q x u t *ᵥ pu t -
            μ⁻¹ • ((dynJacX f x u t)ᵀ *ᵥ ((Q (t + 1))⁻¹ *ᵥ
              (dynJacX f x u t *ᵥ px t + dynJacU f x u t *ᵥ pu t - px (t + 1)))) +
            (costGradX ℓ x u t + μ⁻¹ • ((dynJacX f x u t)ᵀ *ᵥ ((Q (t + 1))⁻¹ *ᵥ
              stateDefect f x u t)))) =
        valT.1 *ᵥ px t + valT.2) := by
  have hV_symm_all :=
    isSymm_futureStressValue_fst μ f h ℓ yMeas Q R x u VT vT hVT_symm hQ hΓ hlxx hluu
  have hX_succ_eq : ∀ (k : ℕ), t ≤ k → k < T →
      ((blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu (k + 1) =
        -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u (k + 1)) ↔
      μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ
          (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k - px (k + 1))) +
        futureBoundaryTerm T t μ f h ℓ ℓT yMeas Q R x u px pu (k + 1) =
        μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) := by
    intro k htk hkT
    have hk1_not_meas : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ t) := by omega
    rw [blockHessActionX_def, blockGradX_def]; dsimp [futureBoundaryTerm]
    simp only [hk1_not_meas, ite_false, htk, ite_true, smul_zero, add_zero]
    by_cases hk1T : k + 1 = T
    · simp only [hk1T, ite_true]
      have hwd : x T - f k (x k) (u k) = stateDefect f x u k := by rw [← hk1T]; rfl
      rw [hwd]
      constructor <;> intro heq <;> ext i <;> have hi := congr_fun heq i <;>
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢ <;> linarith
    · simp only [hk1T, ite_false, show t ≤ k + 1 by omega, ite_true]
      have hwd : x (k + 1) - f k (x k) (u k) = stateDefect f x u k := rfl
      rw [hwd]
      constructor <;> intro heq <;> ext i <;> have hi := congr_fun heq i <;>
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢ <;> linarith
  have hind : ∀ m ≤ T - t,
      (((∀ j, T - m + 1 ≤ j → j ≤ T →
            blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu j =
              -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u j) ∧
          (∀ j, T - m ≤ j → j < T →
            blockHessActionU μ f ℓ Q x u px pu j = -blockGradU μ f ℓ Q x u j)) ↔
        (∀ j, T - m ≤ j → j < T →
          futureRecurrenceAt T t μ f h ℓ yMeas Q R x u VT vT px pu j)) ∧
      ((∀ j, T - m ≤ j → j < T →
          futureRecurrenceAt T t μ f h ℓ yMeas Q R x u VT vT px pu j) →
        let valK := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (T - m)
        futureBoundaryTerm T t μ f h ℓ ℓT yMeas Q R x u px pu (T - m) =
          valK.1 *ᵥ px (T - m) + valK.2) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      refine ⟨⟨fun _ j hj1 hj2 ↦ by omega,
          fun _ ↦ ⟨fun j hj1 hj2 ↦ by omega, fun j hj1 hj2 ↦ by omega⟩⟩,
        fun _ ↦ by simp [futureBoundaryTerm, futureStressValue_at_T, hVT_eq, hvT_eq]⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih_iff, ih_val⟩ := ih (by omega)
      set k := T - (m + 1)
      have htk : t ≤ k := by omega
      have hkT : k < T := by omega
      have hk1 : k + 1 = T - m := by omega
      set nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
      obtain ⟨hPartA, hPartB⟩ := futureStress_single_stage hμ f h ℓ yMeas Q R x u
        nextVal.1 nextVal.2 (hQ k htk hkT).1 (hQ k htk hkT).2
        (hV_symm_all (k + 1) (by omega) (by omega)) (px k) (px (k + 1)) (pu k)
        (hΓ k htk hkT) (hQuu k htk hkT)
      have hX_at_k1 := hX_succ_eq k htk hkT
      have hfwd_split :
          (∀ j, k ≤ j → j < T → futureRecurrenceAt T t μ f h ℓ yMeas Q R x u VT vT px pu j) ↔
          (futureRecurrenceAt T t μ f h ℓ yMeas Q R x u VT vT px pu k ∧
            ∀ j, T - m ≤ j → j < T →
              futureRecurrenceAt T t μ f h ℓ yMeas Q R x u VT vT px pu j) := by
        refine ⟨fun hall ↦ ⟨hall k (le_refl k) hkT, fun j hj1 hj2 ↦ hall j (by omega) hj2⟩, ?_⟩
        rintro ⟨hk_case, htail⟩ j hj1 hj2
        by_cases hjk : j = k
        · subst hjk; exact hk_case
        · exact htail j (by omega) hj2
      refine ⟨?_, ?_⟩
      · rw [hfwd_split]
        constructor
        · rintro ⟨hX_all, hU_all⟩
          have htail_fwd := ih_iff.mp ⟨fun j hj1 hj2 ↦ hX_all j (by omega) hj2,
            fun j hj1 hj2 ↦ hU_all j (by omega) hj2⟩
          have hfut_k1 : futureBoundaryTerm T t μ f h ℓ ℓT yMeas Q R x u px pu (k + 1) =
              nextVal.1 *ᵥ px (k + 1) + nextVal.2 := by
            simpa [hk1, nextVal] using ih_val htail_fwd
          have hXk1 := hX_at_k1.mp (hX_all (k + 1) (by omega) (by omega))
          rw [hfut_k1] at hXk1
          have hrel_k1 :
              μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ
                  (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k - px (k + 1))) +
                nextVal.1 *ᵥ px (k + 1) =
              -(nextVal.2 - μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k)) := by
            ext i; have hi := congr_fun hXk1 i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
          have hpxk1 := hPartA.mp hrel_k1
          exact ⟨⟨(hPartB hpxk1).1.mp (hU_all k (le_refl k) hkT), hpxk1⟩, htail_fwd⟩
        · rintro ⟨⟨hpuk, hpxk1⟩, htail_fwd⟩
          obtain ⟨hX_tail, hU_tail⟩ := ih_iff.mpr htail_fwd
          have hfut_k1 : futureBoundaryTerm T t μ f h ℓ ℓT yMeas Q R x u px pu (k + 1) =
              nextVal.1 *ᵥ px (k + 1) + nextVal.2 := by
            simpa [hk1, nextVal] using ih_val htail_fwd
          have hrel_k1 := hPartA.mpr hpxk1
          have hXk1 :
              blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu (k + 1) =
                -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u (k + 1) := by
            rw [hX_at_k1, hfut_k1]
            ext i; have hi := congr_fun hrel_k1 i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
          have hUk := (hPartB hpxk1).1.mpr hpuk
          refine ⟨fun j hj1 hj2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
          · by_cases hjk1 : j = k + 1
            · subst hjk1; exact hXk1
            · exact hX_tail j (by omega) hj2
          · by_cases hjk : j = k
            · subst hjk; exact hUk
            · exact hU_tail j (by omega) hj2
      · intro hall
        obtain ⟨⟨hpuk, hpxk1⟩, _⟩ := hfwd_split.mp hall
        rw [futureStressValue_of_lt hkT]
        dsimp [futureBoundaryTerm]
        rw [ite_eq_right hkT.ne]
        exact (hPartB hpxk1).2 hpuk
  have hmain := hind (T - t) (le_refl _)
  have hTt : T - (T - t) = t := by omega
  simpa only [hTt, futureBoundaryTerm, futureRecurrenceAt] using hmain

end FutureStress

end Papers.arxiv_2206_11341
