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
public import Papers.arxiv_2206_11341.FutureStress
public import Papers.arxiv_2206_11341.PastStress

import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Instances.Matrix

/-!
# Stagewise Newton Method: Coupling and Algorithm 1

Formalizes Proposition 3 (`method.tex:124-136`, Eq. `(15)`) and Algorithm 1
(`method.tex:139-166`) of Armand Jordana, Bilal Hammoud, Justin Carpentier, and Ludovic
Righetti, *Stagewise Newton Method for Dynamic Game Control with Imperfect State Observation*
(`arXiv:2206.11341v1`), proving that the five-pass stagewise recursion solves the full block Newton
linear system (the `μ → 0` certainty equivalence limit is proved in `CertaintyEquivalence.lean`).

## Main declarations

- `Papers.arxiv_2206_11341.couplingStateStep`,
  `Papers.arxiv_2206_11341.coupling_iff_newtonAtT`,
  `Papers.arxiv_2206_11341.couplingStateStep_zero`,
  `Papers.arxiv_2206_11341.tendsto_couplingStateStep_zero`.
- `Papers.arxiv_2206_11341.StagewiseNonsingular`,
  `Papers.arxiv_2206_11341.StagewiseNonsingular.mu_ne_zero`,
  `Papers.arxiv_2206_11341.stagewiseNewtonBlocks`,
  `Papers.arxiv_2206_11341.stagewiseNewtonStep`,
  `Papers.arxiv_2206_11341.stagewiseNewtonBlocks_satisfies_newtonLinearSystem`,
  `Papers.arxiv_2206_11341.stagewiseNewtonStep_satisfies_newtonLinearSystem`.

## Source correspondence

- `method.tex:124-130` (Proposition 3, Eq. `(15)`): `couplingStateStep`, `coupling_iff_newtonAtT`.
- `method.tex:132` (Coupling algebraic limit):
  `couplingStateStep_zero`, `tendsto_couplingStateStep_zero`.
- `method.tex:139-166` (Algorithm 1):
  `StagewiseNonsingular`, `stagewiseNewtonBlocks`, `stagewiseNewtonStep`,
  `stagewiseNewtonBlocks_satisfies_newtonLinearSystem`,
  `stagewiseNewtonStep_satisfies_newtonLinearSystem`.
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

section Coupling

variable {nx ny nu : ℕ}

/-- Coupled state update `px_t = (P_t⁻¹ - μ V_t)⁻¹ (P_t⁻¹ \hat{\mu}_t + μ v_t)` at stage `t`
(`method.tex:127`, Eq. `(15)`). -/
noncomputable def couplingStateStep (μ : ℝ) (Pt Vt : Matrix (Fin nx) (Fin nx) ℝ)
    (μHatT vt : Fin nx → ℝ) : Fin nx → ℝ :=
  (Pt⁻¹ - μ • Vt)⁻¹ *ᵥ (Pt⁻¹ *ᵥ μHatT + μ • vt)

theorem couplingStateStep_def (μ : ℝ) (Pt Vt : Matrix (Fin nx) (Fin nx) ℝ)
    (μHatT vt : Fin nx → ℝ) :
    couplingStateStep μ Pt Vt μHatT vt = (Pt⁻¹ - μ • Vt)⁻¹ *ᵥ (Pt⁻¹ *ᵥ μHatT + μ • vt) := by
  rfl

/-- **Proposition 3 (Coupling, `method.tex:124-136`, Eq. `(15)`)**:
Given trajectories `(px, pu)` satisfying both the future-stress forward pass (`k ≥ t`) and the
past-stress backward pass (`k < t`), the `t`-th state block equation
`blockHessActionX ... t = -blockGradX ... t` is equivalent (when `P_t⁻¹ - μ V_t` is invertible
and `μ ≠ 0`) to `px_t = (P_t⁻¹ - μ V_t)⁻¹ (P_t⁻¹ \hat{\mu}_t + μ v_t)`. -/
theorem coupling_iff_newtonAtT {T t : ℕ} (ht : t ≤ T) {μ : ℝ} (hμ : μ ≠ 0)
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
    (hP : IsUnit P)
    (hQ_past : ∀ k < t, IsUnit (Q (k + 1)))
    (hR_past : ∀ k < t, IsUnit (R (k + 1)))
    (hM_past : ∀ k < t,
      IsUnit ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1⁻¹ -
        μ • augCostHessXX t μ f h ℓ yMeas Q R x u k))
    (hE_past : ∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2).E)
    (hS_past : ∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ))
    (hQ_fut : ∀ k, t ≤ k → k < T → IsUnit (Q (k + 1)) ∧ (Q (k + 1)).IsSymm)
    (hlxx_fut : ∀ k, t ≤ k → k < T → (augCostHessXX t μ f h ℓ yMeas Q R x u k).IsSymm)
    (hluu_fut : ∀ k, t ≤ k → k < T → (augCostHessUU μ f ℓ Q x u k).IsSymm)
    (hΓ_fut : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k).ΓNext)
    (hQuu_fut : ∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k).Quu)
    (hCoup : IsUnit
      ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1⁻¹ -
        μ • (futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t).1))
    (px : ℕ → (Fin nx → ℝ)) (pu : ℕ → (Fin nu → ℝ))
    (hpast : ∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
      px k = st.E⁻¹ *ᵥ
        ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
          prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k))
    (hfut : ∀ k, t ≤ k → k < T →
      let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
      let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
      pu k = st.G *ᵥ px k + st.g ∧
        px (k + 1) =
          ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1))⁻¹ *ᵥ
            (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k +
              μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k)) :
    (blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu t =
      -blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u t) ↔
    px t = couplingStateStep μ
      (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1
      (futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t).1
      (pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).2
      (futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t).2 := by
  have hfut_b :=
    (futureStress_iff_newtonTail ht hμ f h ℓ ℓT xHat0 yMeas P Q R x u VT vT
      hVT_eq hvT_eq hVT_symm hQ_fut hlxx_fut hluu_fut hΓ_fut hQuu_fut px pu).2 hfut
  have hpast_b :=
    (pastStress_iff_newtonHead ht hμ f h ℓ ℓT xHat0 yMeas P Q R x u hP
      hQ_past hR_past hM_past hE_past hS_past px pu).2 hpast
  set fwdT := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t
  set valT := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t
  have hsplit_t :
      blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu t +
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u t =
      ((if t = T then termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T + termGradX ℓT (x T)
        else
          augCostHessXX t μ f h ℓ yMeas Q R x u t *ᵥ px t +
            augCostHessXU μ f ℓ Q x u t *ᵥ pu t -
            μ⁻¹ • ((dynJacX f x u t)ᵀ *ᵥ ((Q (t + 1))⁻¹ *ᵥ
              (dynJacX f x u t *ᵥ px t + dynJacU f x u t *ᵥ pu t - px (t + 1)))) +
            (costGradX ℓ x u t + μ⁻¹ • ((dynJacX f x u t)ᵀ *ᵥ ((Q (t + 1))⁻¹ *ᵥ
              stateDefect f x u t))))) +
      ((if t = 0 then -μ⁻¹ • (P⁻¹ *ᵥ px 0)
        else μ⁻¹ • ((Q t)⁻¹ *ᵥ (dynJacX f x u (t - 1) *ᵥ px (t - 1) +
          (if t ≤ t - 1 then dynJacU f x u (t - 1) *ᵥ pu (t - 1) else 0) - px t))) +
      (if 1 ≤ t ∧ t ≤ t then
        -μ⁻¹ • ((measJacX h x t)ᵀ *ᵥ ((R t)⁻¹ *ᵥ (measJacX h x t *ᵥ px t)))
        else 0) -
      μ⁻¹ • (if t = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
        else (Q t)⁻¹ *ᵥ (x t - f (t - 1) (x (t - 1)) (u (t - 1)))) +
      μ⁻¹ • (if 1 ≤ t ∧ t ≤ t then
        (measJacX h x t)ᵀ *ᵥ ((R t)⁻¹ *ᵥ measDefect h yMeas x t) else 0)) := by
    rw [blockHessActionX_def, blockGradX_def]
    by_cases htT : t = T
    · subst htT
      by_cases h1t : 1 ≤ t
      · simp only [ite_true, h1t]; abel
      · simp only [ite_true, h1t, false_and, ite_false]; abel
    · by_cases h1t : 1 ≤ t
      · simp only [htT, ite_false, le_refl, ite_true, h1t, and_self]; abel
      · simp only [htT, ite_false, le_refl, ite_true, h1t, false_and]; abel
  have hsum_t :
      blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu t +
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u t =
      -μ⁻¹ • ((fwdT.1⁻¹ - μ • valT.1) *ᵥ px t - (fwdT.1⁻¹ *ᵥ fwdT.2 + μ • valT.2)) := by
    rw [hsplit_t, hfut_b, hpast_b]
    have hscale : valT.1 *ᵥ px t + valT.2 = -μ⁻¹ • (-(μ • (valT.1 *ᵥ px t + valT.2))) := by
      rw [neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [hscale, ← smul_add]
    congr 1
    simp only [sub_mulVec, smul_mulVec, mulVec_sub, smul_add]
    abel
  dsimp [couplingStateStep]
  rw [eq_inv_mulVec_iff hCoup, ← add_eq_zero_iff_eq_neg, hsum_t]
  constructor
  · intro hzero
    have hcongr := congr_arg (fun z ↦ (-μ) • z) hzero
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hμ, one_smul, smul_zero] at hcongr
    exact sub_eq_zero.mp hcongr
  · intro hEq
    rw [hEq, sub_self, smul_zero]

/-- At `μ = 0`, the coupled state update reduces algebraically to the certainty-equivalent
Kalman-smoother step `\hat{\mu}_t` (`method.tex:132`). -/
theorem couplingStateStep_zero {Pt Vt : Matrix (Fin nx) (Fin nx) ℝ} (hPt : IsUnit Pt)
    (μHatT vt : Fin nx → ℝ) :
    couplingStateStep 0 Pt Vt μHatT vt = μHatT := by
  simp [couplingStateStep, inv_inv_of_isUnit hPt, mul_inv_mulVec_cancel_left hPt]

/-- **Certainty equivalence limit (`method.tex:132`)**: as `μ → 0`, the coupled state step
`(P_t(μ)⁻¹ - μ V_t(μ))⁻¹ (P_t(μ)⁻¹ \hat{\mu}_t(μ) + μ v_t(μ))` converges to `\hat{\mu}_t(0)`
whenever `P_t, V_t, \hat{\mu}_t, v_t` are continuous at `0` and `P_t(0)` is invertible. -/
theorem tendsto_couplingStateStep_zero {Pt Vt : ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    {μHatT vt : ℝ → Fin nx → ℝ}
    (hPt : ContinuousAt Pt 0) (hPt_unit : IsUnit (Pt 0))
    (hVt : ContinuousAt Vt 0) (hμHat : ContinuousAt μHatT 0) (hvt : ContinuousAt vt 0) :
    Tendsto (fun μ : ℝ ↦ couplingStateStep μ (Pt μ) (Vt μ) (μHatT μ) (vt μ))
      (𝓝 0) (𝓝 (μHatT 0)) := by
  have hPt_inv : ContinuousAt (fun μ ↦ (Pt μ)⁻¹) 0 :=
    ContinuousAt.matrix_inv hPt ((isUnit_iff_isUnit_det _).mp hPt_unit).ne_zero
  have hLHS_cont : ContinuousAt (fun μ ↦ (Pt μ)⁻¹ - μ • Vt μ) 0 :=
    hPt_inv.sub (continuousAt_id.smul hVt)
  have hLHS_unit : IsUnit (((fun μ ↦ (Pt μ)⁻¹ - μ • Vt μ)) 0) := by
    simpa using isUnit_inv_of_isUnit hPt_unit
  have hLHS_inv : ContinuousAt (fun μ ↦ ((Pt μ)⁻¹ - μ • Vt μ)⁻¹) 0 :=
    ContinuousAt.matrix_inv hLHS_cont ((isUnit_iff_isUnit_det _).mp hLHS_unit).ne_zero
  have hRHS_cont : ContinuousAt (fun μ ↦ (Pt μ)⁻¹ *ᵥ μHatT μ + μ • vt μ) 0 :=
    ((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (hPt_inv.prodMk hμHat)).add (continuousAt_id.smul hvt)
  have hfull : ContinuousAt (fun μ : ℝ ↦ couplingStateStep μ (Pt μ) (Vt μ) (μHatT μ) (vt μ)) 0 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (hLHS_inv.prodMk hRHS_cont)
  simpa [couplingStateStep_zero hPt_unit] using hfull.tendsto

end Coupling

/-! ## Algorithm 1 and Linear-Quadratic One-Step Exactness -/

section StagewiseAlgorithmAndLQ

variable {nx ny nu : ℕ}

/-- Nonsingularity and symmetry conditions under which Algorithm 1 (`alg:newton_step`,
`method.tex:139-166`) is well-defined and solves the global Newton linear system. -/
def StagewiseNonsingular (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) : Prop :=
  μ ≠ 0 ∧
    IsUnit P ∧
    (∀ k < T, IsUnit (Q (k + 1)) ∧ (Q (k + 1)).IsSymm) ∧
    (∀ k < t, IsUnit (R (k + 1))) ∧
    (termHessXXAug T t μ h ℓT yMeas R (x T)).IsSymm ∧
    (∀ k, t ≤ k → k < T → (augCostHessXX t μ f h ℓ yMeas Q R x u k).IsSymm) ∧
    (∀ k, t ≤ k → k < T → (augCostHessUU μ f ℓ Q x u k).IsSymm) ∧
    (∀ k < t,
      IsUnit ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1⁻¹ -
        μ • augCostHessXX t μ f h ℓ yMeas Q R x u k)) ∧
    (∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      IsUnit (pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2).E) ∧
    (∀ k < t,
      let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
      let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
      IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ)) ∧
    (∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).ΓNext) ∧
    (∀ k, t ≤ k → k < T →
      IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).Quu) ∧
    IsUnit ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1⁻¹ -
      μ • (futureStressValue T t μ f h ℓ yMeas Q R x u
        (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).1)

theorem stagewiseNonsingular_iff (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) :
    StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R x u ↔
      μ ≠ 0 ∧
        IsUnit P ∧
        (∀ k < T, IsUnit (Q (k + 1)) ∧ (Q (k + 1)).IsSymm) ∧
        (∀ k < t, IsUnit (R (k + 1))) ∧
        (termHessXXAug T t μ h ℓT yMeas R (x T)).IsSymm ∧
        (∀ k, t ≤ k → k < T → (augCostHessXX t μ f h ℓ yMeas Q R x u k).IsSymm) ∧
        (∀ k, t ≤ k → k < T → (augCostHessUU μ f ℓ Q x u k).IsSymm) ∧
        (∀ k < t,
          IsUnit ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k).1⁻¹ -
            μ • augCostHessXX t μ f h ℓ yMeas Q R x u k)) ∧
        (∀ k < t,
          let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
          IsUnit (pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2).E) ∧
        (∀ k < t,
          let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
          let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
          IsUnit (R (k + 1) + measJacX h x (k + 1) * st.PBar * (measJacX h x (k + 1))ᵀ)) ∧
        (∀ k, t ≤ k → k < T →
          IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).ΓNext) ∧
        (∀ k, t ≤ k → k < T →
          IsUnit (futureStressBackward T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) k).Quu) ∧
        IsUnit ((pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t).1⁻¹ -
          μ • (futureStressValue T t μ f h ℓ yMeas Q R x u
            (termHessXXAug T t μ h ℓT yMeas R (x T)) (termGradX ℓT (x T)) t).1) :=
  Iff.rfl

/-- Nonzero risk-sensitivity parameter `μ ≠ 0` extracted from `StagewiseNonsingular`. -/
theorem StagewiseNonsingular.mu_ne_zero {T t : ℕ} {μ : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    {ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ}
    {ℓT : (Fin nx → ℝ) → ℝ}
    {xHat0 : Fin nx → ℝ} {yMeas : ℕ → (Fin ny → ℝ)}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {x : ℕ → (Fin nx → ℝ)} {u : ℕ → (Fin nu → ℝ)}
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R x u) :
    μ ≠ 0 :=
  hns.1

/-- Executes the five passes of Algorithm 1 (`\label{alg:newton_step}`, `method.tex:139-166`)
and returns the stagewise state and control step sequences `(px_{0:T}, pu_{t:T-1})`. -/
noncomputable def stagewiseNewtonBlocks (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) :
    (ℕ → (Fin nx → ℝ)) × (ℕ → (Fin nu → ℝ)) :=
  let fwdT := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t
  let VT := termHessXXAug T t μ h ℓT yMeas R (x T)
  let vT := termGradX ℓT (x T)
  let valT := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t
  let pxt := couplingStateStep μ fwdT.1 valT.1 fwdT.2 valT.2
  let pxPast := pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt
  let fut := futureStressForward T t μ f h ℓ yMeas Q R x u VT vT pxt
  (fun k ↦ if k ≤ t then pxPast k else fut.1 k, fut.2)

theorem stagewiseNewtonBlocks_def (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) :
    stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u =
      let fwdT := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t
      let VT := termHessXXAug T t μ h ℓT yMeas R (x T)
      let vT := termGradX ℓT (x T)
      let valT := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t
      let pxt := couplingStateStep μ fwdT.1 valT.1 fwdT.2 valT.2
      let pxPast := pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt
      let fut := futureStressForward T t μ f h ℓ yMeas Q R x u VT vT pxt
      (fun k ↦ if k ≤ t then pxPast k else fut.1 k, fut.2) := by rfl

/-- Flattened trajectory step `p = stagewiseNewtonStep ... z ∈ TrajectoryVec T t nx nu` computed
by Algorithm 1 (`\label{alg:newton_step}`, `method.tex:139-166`) at trajectory `z`. -/
noncomputable def stagewiseNewtonStep (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu) : TrajectoryVec T t nx nu :=
  let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
  let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
    (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
  let blocks := stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u
  packTraj (fun k : Fin (T + 1) ↦ blocks.1 k.val) (fun m : Fin (T - t) ↦ blocks.2 (t + m.val))

theorem stagewiseNewtonStep_def (T t : ℕ) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu) :
    stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z =
      let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
      let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
      let blocks := stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u
      packTraj (fun k : Fin (T + 1) ↦ blocks.1 k.val)
        (fun m : Fin (T - t) ↦ blocks.2 (t + m.val)) := by rfl

/-- **Algorithm 1 Equivalence (`\label{alg:newton_step}`, `method.tex:139-169`)**:
Under `StagewiseNonsingular`, the state and control sequences produced by Algorithm 1 satisfy
the global Newton linear system `IsNewtonLinearSystemSolution`. -/
theorem stagewiseNewtonBlocks_satisfies_newtonLinearSystem {T t : ℕ} (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ))
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R x u) :
    let blocks := stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u
    IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R x u blocks.1 blocks.2 := by
  obtain ⟨hμ, hP, hQ_all, hR_past, hVT_symm, hlxx_fut, hluu_fut,
    hM_past, hE_past, hS_past, hΓ_fut, hQuu_fut, hCoup⟩ := hns
  have hQ_past : ∀ k < t, IsUnit (Q (k + 1)) := fun k hk ↦ (hQ_all k (by omega)).1
  have hQ_fut : ∀ k, t ≤ k → k < T → IsUnit (Q (k + 1)) ∧ (Q (k + 1)).IsSymm :=
    fun k _ hkT ↦ hQ_all k hkT
  set fwdT := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u t
  set VT := termHessXXAug T t μ h ℓT yMeas R (x T)
  set vT := termGradX ℓT (x T)
  set valT := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT t
  set pxt := couplingStateStep μ fwdT.1 valT.1 fwdT.2 valT.2
  set pxPast := pastStressBackward t μ f h ℓ xHat0 yMeas P Q R x u pxt
  set fut := futureStressForward T t μ f h ℓ yMeas Q R x u VT vT pxt
  set px : ℕ → Fin nx → ℝ := fun k ↦ if k ≤ t then pxPast k else fut.1 k
  set pu : ℕ → Fin nu → ℝ := fut.2
  have hpx_t : px t = pxt := by simp [px, pxPast, pastStressBackward_at_t]
  have hpx_of_le : ∀ k ≤ t, px k = pxPast k := fun k hk ↦ ite_eq_left_iff.mpr fun h0 ↦ absurd hk h0
  have hpx_of_ge : ∀ k, t ≤ k → px k = fut.1 k := by
    intro k htk
    by_cases hkt : k = t
    · subst hkt; rw [hpx_t, futureStressForward_px_at_t]
    · exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)
  have hpast_sat :
      ∀ k < t,
        let prev := pastStressForward t μ f h ℓ xHat0 yMeas P Q R x u k
        let st := pastStressStepCompute t μ f h ℓ yMeas Q R x u k prev.1 prev.2
        px k = st.E⁻¹ *ᵥ
          ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ (stateDefect f x u k + px (k + 1))) +
            prev.1⁻¹ *ᵥ prev.2 + μ • costGradX ℓ x u k) := by
    intro k hkt
    rw [hpx_of_le k (Nat.le_of_lt hkt), hpx_of_le (k + 1) hkt]
    exact pastStressBackward_of_lt hkt μ f h ℓ xHat0 yMeas P Q R x u pxt
  have hfut_sat :
      ∀ k, t ≤ k → k < T →
        let st := futureStressBackward T t μ f h ℓ yMeas Q R x u VT vT k
        let nextVal := futureStressValue T t μ f h ℓ yMeas Q R x u VT vT (k + 1)
        pu k = st.G *ᵥ px k + st.g ∧
          px (k + 1) =
            ((1 : Matrix (Fin nx) (Fin nx) ℝ) - μ • (Q (k + 1) * nextVal.1))⁻¹ *ᵥ
              (dynJacX f x u k *ᵥ px k + dynJacU f x u k *ᵥ pu k +
                μ • (Q (k + 1) *ᵥ nextVal.2) - stateDefect f x u k) := by
    intro k htk _
    rw [hpx_of_ge k htk, hpx_of_ge (k + 1) (by omega)]
    exact futureStressForward_step htk μ f h ℓ yMeas Q R x u VT vT pxt
  obtain ⟨hX_tail, hU_tail⟩ := (futureStress_iff_newtonTail ht hμ f h ℓ ℓT xHat0 yMeas P Q R x u
    VT vT rfl rfl hVT_symm hQ_fut hlxx_fut hluu_fut hΓ_fut hQuu_fut px pu).1.mpr hfut_sat
  have hX_head := (pastStress_iff_newtonHead ht hμ f h ℓ ℓT xHat0 yMeas P Q R x u hP
    hQ_past hR_past hM_past hE_past hS_past px pu).1.mpr hpast_sat
  have hX_at_t := (coupling_iff_newtonAtT ht hμ f h ℓ ℓT xHat0 yMeas P Q R x u
    VT vT rfl rfl hVT_symm hP hQ_past hR_past hM_past hE_past hS_past
    hQ_fut hlxx_fut hluu_fut hΓ_fut hQuu_fut hCoup px pu hpast_sat hfut_sat).mpr hpx_t
  refine ⟨fun k hkT ↦ ?_, hU_tail⟩
  rcases lt_trichotomy k t with hlt | rfl | hgt
  · exact hX_head k hlt
  · exact hX_at_t
  · exact hX_tail k hgt hkT

/-- Trajectory-vector version of `stagewiseNewtonBlocks_satisfies_newtonLinearSystem`. -/
theorem stagewiseNewtonStep_satisfies_newtonLinearSystem {T t : ℕ} (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (h : ℕ → (Fin nx → ℝ) → Fin ny → ℝ)
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (z : TrajectoryVec T t nx nu)
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0))) :
    let x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
    let u : ℕ → (Fin nu → ℝ) := combineControl t uPast
      (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
    let p := stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z
    let px : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState p ⟨k, hk⟩ else 0
    let pu : ℕ → (Fin nu → ℝ) := fun j ↦
      if hj : j - t < T - t then unpackControl p ⟨j - t, hj⟩ else 0
    IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R x u px pu := by
  dsimp only
  set x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
  set u : ℕ → (Fin nu → ℝ) := combineControl t uPast
    (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
  set blocks := stagewiseNewtonBlocks T t μ f h ℓ ℓT xHat0 yMeas P Q R x u
  have hblocks := stagewiseNewtonBlocks_satisfies_newtonLinearSystem ht μ f h ℓ ℓT xHat0 yMeas
    P Q R x u hns
  have hpx_eq : ∀ k ≤ T,
      (if hk : k < T + 1 then
        unpackState (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) ⟨k, hk⟩
      else 0) = blocks.1 k := by
    intro k hkT
    simp only [Nat.lt_succ_of_le hkT, dite_true, stagewiseNewtonStep, unpackState_packTraj]; rfl
  have hpu_eq : ∀ k, t ≤ k → k < T →
      (if hj : k - t < T - t then
        unpackControl (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) ⟨k - t, hj⟩
      else 0) = blocks.2 k := by
    intro k htk hkT
    simp only [show k - t < T - t by omega, dite_true, stagewiseNewtonStep, unpackControl_packTraj,
      show t + (k - t) = k by omega]; rfl
  refine ⟨fun k hkT ↦ ?_, fun k htk hkT ↦ ?_⟩
  · have hact :
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u
          (fun j ↦ if hj : j < T + 1 then
            unpackState (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) ⟨j, hj⟩
          else 0)
          (fun j ↦ if hj : j - t < T - t then
            unpackControl (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) ⟨j - t, hj⟩
          else 0) k =
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u blocks.1 blocks.2 k := by
      rw [blockHessActionX_def, blockHessActionX_def]
      by_cases hkT' : k = T
      · simp only [hkT', ite_true, hpx_eq T (le_refl T), hpx_eq 0 (Nat.zero_le T),
          hpx_eq (T - 1) (by omega)]
        by_cases hT0 : T = 0
        · subst hT0; simp
        · by_cases htk1 : t ≤ T - 1
          · simp only [htk1, ite_true, hpu_eq (T - 1) htk1 (by omega)]
          · simp [htk1]
      · by_cases htk : t ≤ k
        · simp only [hkT', ite_false, htk, ite_true, hpx_eq k hkT, hpx_eq (k + 1) (by omega),
            hpx_eq 0 (Nat.zero_le T), hpx_eq (k - 1) (by omega), hpu_eq k htk (by omega)]
          by_cases htk1 : t ≤ k - 1
          · simp only [htk1, ite_true, hpu_eq (k - 1) htk1 (by omega)]
          · simp [htk1]
        · simp only [hkT', ite_false, htk, hpx_eq k hkT, hpx_eq (k + 1) (by omega),
            hpx_eq 0 (Nat.zero_le T), hpx_eq (k - 1) (by omega)]
          by_cases htk1 : t ≤ k - 1
          · simp only [htk1, ite_true, hpu_eq (k - 1) htk1 (by omega)]
          · simp [htk1]
    rw [hact]
    exact hblocks.1 k hkT
  · rw [blockHessActionU_def]
    rw [hpx_eq k (by omega), hpu_eq k htk hkT, hpx_eq (k + 1) (by omega)]
    exact hblocks.2 k htk hkT

end StagewiseAlgorithmAndLQ

end Papers.arxiv_2206_11341
