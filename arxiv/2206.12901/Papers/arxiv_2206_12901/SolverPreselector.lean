module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v5, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2206_12901.Defs

/-!
# Solver and Self-Gated Preselector Formulation (nPIML)

Formalization of Step (1) of the noise-aware Physics-Informed Machine Learning (nPIML) framework
(`arXiv:2206.12901`, `method.tex` Sections 2.1–2.2, `ALG1.tex` line 8): dynamical
system PDE predicates (general and linear), real/complex supervised and unsupervised losses with
atomic candidate rows and `Nf + Nr` fused-dataset splitting, composed thresholded self-gated
preselector with continuity and inactive-column insensitivity, order-weighted $L_0$ regularization
with smooth SL0 relaxation (including `η`-monotonicity, `η → 0⁺` limit, and `ContDiffOn`), and
the multi-task learning objective with a Cole-Hopf Burgers non-vacuity witness.
-/

public section

namespace Papers.arxiv_2206_12901

open Filter
open scoped Topology

private lemma halfTanhOne_mem_Ioo_aux (x : ℝ) : halfTanhOne x ∈ Set.Ioo 0 1 := by
  rw [halfTanhOne_apply]
  exact ⟨by linarith [Real.neg_one_lt_tanh x], by linarith [Real.tanh_lt_one x]⟩

private lemma gateInitKappa_pos_aux (p : CanonicalPDE) : 0 < gateInitKappa p := by
  cases p <;> simp <;> norm_num

private lemma gateInitKappa_lt_one_aux (p : CanonicalPDE) : gateInitKappa p < 1 := by
  cases p <;> simp <;> norm_num

private lemma defaultLambda2_pos_aux : 0 < defaultLambda2 := by
  rw [defaultLambda2_def]
  norm_num

/-! ### 1. Dynamical System Form (`eq:dynamical_system`) -/

section DynamicalSystemForm

/-- Pointwise real dynamical-system PDE predicate `∂_t u(x, t) = N_xi (Theta u x t)` on `Ω × I`. -/
@[expose] def SatisfiesDynamicalForm {ι : Type*} (u : ℝ → ℝ → ℝ) (N_xi : (ι → ℝ) → ℝ)
    (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → ι → ℝ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ deriv (fun s ↦ u x s) t = N_xi (Theta u x t)
lemma satisfiesDynamicalForm_def {ι : Type*} (u : ℝ → ℝ → ℝ) (N_xi : (ι → ℝ) → ℝ)
    (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → ι → ℝ) (Ω I : Set ℝ) :
    SatisfiesDynamicalForm u N_xi Theta Ω I = ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ deriv (fun s ↦ u x s) t = N_xi (Theta u x t) :=
  rfl
/-- Characterization of `SatisfiesDynamicalForm`. -/
@[grind =]
theorem satisfiesDynamicalForm_iff {ι : Type*} (u : ℝ → ℝ → ℝ) (N_xi : (ι → ℝ) → ℝ)
    (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → ι → ℝ) (Ω I : Set ℝ) :
    SatisfiesDynamicalForm u N_xi Theta Ω I ↔ ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ deriv (fun s ↦ u x s) t = N_xi (Theta u x t) :=
  Iff.rfl

/-- Pointwise complex dynamical-system PDE predicate `∂_t u(x, t) = N_xi (Theta u x t)`. -/
@[expose] def SatisfiesComplexDynamicalForm {ι : Type*} (u : ℝ → ℝ → ℂ) (N_xi : (ι → ℂ) → ℂ)
    (Theta : (ℝ → ℝ → ℂ) → ℝ → ℝ → ι → ℂ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧ deriv (fun s ↦ u x s) t = N_xi (Theta u x t)
lemma satisfiesComplexDynamicalForm_def {ι : Type*} (u : ℝ → ℝ → ℂ) (N_xi : (ι → ℂ) → ℂ)
    (Theta : (ℝ → ℝ → ℂ) → ℝ → ℝ → ι → ℂ) (Ω I : Set ℝ) :
    SatisfiesComplexDynamicalForm u N_xi Theta Ω I = ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ deriv (fun s ↦ u x s) t = N_xi (Theta u x t) :=
  rfl
/-- Characterization of `SatisfiesComplexDynamicalForm`. -/
@[grind =]
theorem satisfiesComplexDynamicalForm_iff {ι : Type*} (u : ℝ → ℝ → ℂ) (N_xi : (ι → ℂ) → ℂ)
    (Theta : (ℝ → ℝ → ℂ) → ℝ → ℝ → ι → ℂ) (Ω I : Set ℝ) :
    SatisfiesComplexDynamicalForm u N_xi Theta Ω I ↔ ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧ deriv (fun s ↦ u x s) t = N_xi (Theta u x t) :=
  Iff.rfl

/-- Real linear governing form `N_ξ(v) = v ⬝ᵥ ξ` (`method.tex` line 7). -/
@[expose] def LinearDynamicalForm {C : ℕ} (ξ : Fin C → ℝ) (v : Fin C → ℝ) : ℝ := v ⬝ᵥ ξ
lemma linearDynamicalForm_def {C : ℕ} (ξ v : Fin C → ℝ) :
    LinearDynamicalForm ξ v = v ⬝ᵥ ξ := rfl
@[simp, grind =] lemma linearDynamicalForm_apply {C : ℕ} (ξ v : Fin C → ℝ) :
    LinearDynamicalForm ξ v = ∑ j : Fin C, v j * ξ j := rfl

/-- Complex linear governing form `N_ξ(v) = v ⬝ᵥ ξ` (`method.tex` line 7). -/
@[expose] def ComplexLinearDynamicalForm {C : ℕ} (ξ : Fin C → ℂ) (v : Fin C → ℂ) : ℂ := v ⬝ᵥ ξ
lemma complexLinearDynamicalForm_def {C : ℕ} (ξ v : Fin C → ℂ) :
    ComplexLinearDynamicalForm ξ v = v ⬝ᵥ ξ := rfl
@[simp, grind =] lemma complexLinearDynamicalForm_apply {C : ℕ} (ξ v : Fin C → ℂ) :
    ComplexLinearDynamicalForm ξ v = ∑ j : Fin C, v j * ξ j := rfl

/-- Characterization of `SatisfiesDynamicalForm` for a real linear governing function. -/
theorem satisfiesDynamicalForm_linear_iff {C : ℕ} (u : ℝ → ℝ → ℝ) (ξ : Fin C → ℝ)
    (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → Fin C → ℝ) (Ω I : Set ℝ) :
    SatisfiesDynamicalForm u (LinearDynamicalForm ξ) Theta Ω I ↔
      ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        deriv (fun s ↦ u x s) t = Theta u x t ⬝ᵥ ξ :=
  Iff.rfl

/-- Characterization of `SatisfiesComplexDynamicalForm` for a complex linear governing function. -/
theorem satisfiesComplexDynamicalForm_linear_iff {C : ℕ} (u : ℝ → ℝ → ℂ) (ξ : Fin C → ℂ)
    (Theta : (ℝ → ℝ → ℂ) → ℝ → ℝ → Fin C → ℂ) (Ω I : Set ℝ) :
    SatisfiesComplexDynamicalForm u (ComplexLinearDynamicalForm ξ) Theta Ω I ↔
      ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        deriv (fun s ↦ u x s) t = Theta u x t ⬝ᵥ ξ :=
  Iff.rfl

end DynamicalSystemForm

/-! ### 2. Supervised MSE Losses (`eq:loss_sup`) -/

section SupervisedLoss

/-- Real-valued supervised MSE loss over `Nf` labeled observations via `NeuralNetwork.dataLoss`. -/
@[expose] noncomputable def realSupLoss {Nf : ℕ} (uNet : ℝ → ℝ → ℝ)
    (x t uObs : Fin Nf → ℝ) : ℝ :=
  NeuralNetwork.dataLoss (fun i ↦ (x i, t i)) uObs (Function.uncurry uNet)
lemma realSupLoss_def {Nf : ℕ} (uNet : ℝ → ℝ → ℝ) (x t uObs : Fin Nf → ℝ) :
    realSupLoss uNet x t uObs =
      NeuralNetwork.dataLoss (fun i ↦ (x i, t i)) uObs (Function.uncurry uNet) := rfl

/-- Explicit finite-sum MSE formula for `realSupLoss`. -/
theorem realSupLoss_eq_sum {Nf : ℕ} (uNet : ℝ → ℝ → ℝ) (x t uObs : Fin Nf → ℝ) :
    realSupLoss uNet x t uObs =
      (∑ i : Fin Nf, (uNet (x i) (t i) - uObs i) ^ 2) / (Nf : ℝ) := by
  rw [realSupLoss_def, NeuralNetwork.dataLoss_def, Fintype.card_fin]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, sq_abs]

/-- `realSupLoss` is always nonnegative. -/
theorem realSupLoss_nonneg {Nf : ℕ} (uNet : ℝ → ℝ → ℝ) (x t uObs : Fin Nf → ℝ) :
    0 ≤ realSupLoss uNet x t uObs := NeuralNetwork.dataLoss_nonneg _ _ _

/-- Empty-grid guard: `realSupLoss` vanishes identically when `Nf = 0`. -/
theorem realSupLoss_zero_nf (uNet : ℝ → ℝ → ℝ) (x t uObs : Fin 0 → ℝ) :
    realSupLoss uNet x t uObs = 0 := NeuralNetwork.dataLoss_eq_zero_of_isEmpty _ _ _

/-- On a nonempty sample set (`0 < Nf`), `realSupLoss` vanishes iff `uNet` matches `uObs`. -/
theorem realSupLoss_eq_zero_iff {Nf : ℕ} (hNf : 0 < Nf) (uNet : ℝ → ℝ → ℝ)
    (x t uObs : Fin Nf → ℝ) :
    realSupLoss uNet x t uObs = 0 ↔ ∀ i : Fin Nf, uNet (x i) (t i) = uObs i := by
  have : Nonempty (Fin Nf) := ⟨⟨0, hNf⟩⟩
  rw [realSupLoss_def, NeuralNetwork.dataLoss_eq_zero_iff]
  simp only [Function.uncurry_apply_pair]

/-- Complex-valued supervised loss summing real-part and imaginary-part MSEs. -/
@[expose] noncomputable def complexReImSupLoss {Nf : ℕ} (uNet : ℝ → ℝ → ℂ) (x t : Fin Nf → ℝ)
    (uObs : Fin Nf → ℂ) : ℝ :=
  realSupLoss (fun a b ↦ (uNet a b).re) x t (fun i ↦ (uObs i).re) +
    realSupLoss (fun a b ↦ (uNet a b).im) x t (fun i ↦ (uObs i).im)
lemma complexReImSupLoss_def {Nf : ℕ} (uNet : ℝ → ℝ → ℂ) (x t : Fin Nf → ℝ)
    (uObs : Fin Nf → ℂ) :
    complexReImSupLoss uNet x t uObs =
      realSupLoss (fun a b ↦ (uNet a b).re) x t (fun i ↦ (uObs i).re) +
        realSupLoss (fun a b ↦ (uNet a b).im) x t (fun i ↦ (uObs i).im) := rfl

/-- Sum of the real-part and imaginary-part MSEs equals the complex `NeuralNetwork.dataLoss`. -/
theorem complexReImSupLoss_eq_complexSupLoss {Nf : ℕ} (uNet : ℝ → ℝ → ℂ) (x t : Fin Nf → ℝ)
    (uObs : Fin Nf → ℂ) :
    complexReImSupLoss uNet x t uObs =
      NeuralNetwork.dataLoss (fun i ↦ (x i, t i)) uObs (Function.uncurry uNet) := by
  rw [complexReImSupLoss_def, realSupLoss_eq_sum, realSupLoss_eq_sum, NeuralNetwork.dataLoss_def,
    Fintype.card_fin, ← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.uncurry_apply_pair, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

/-- `complexReImSupLoss` is always nonnegative. -/
theorem complexReImSupLoss_nonneg {Nf : ℕ} (uNet : ℝ → ℝ → ℂ) (x t : Fin Nf → ℝ)
    (uObs : Fin Nf → ℂ) : 0 ≤ complexReImSupLoss uNet x t uObs := by
  rw [complexReImSupLoss_eq_complexSupLoss]; exact NeuralNetwork.dataLoss_nonneg _ _ _

/-- Empty-grid guard: `complexReImSupLoss` vanishes identically when `Nf = 0`. -/
theorem complexReImSupLoss_zero_nf (uNet : ℝ → ℝ → ℂ) (x t : Fin 0 → ℝ)
    (uObs : Fin 0 → ℂ) : complexReImSupLoss uNet x t uObs = 0 := by
  rw [complexReImSupLoss_eq_complexSupLoss]; exact NeuralNetwork.dataLoss_eq_zero_of_isEmpty _ _ _

/-- On a nonempty sample set (`0 < Nf`), `complexReImSupLoss` vanishes iff `uNet` matches `uObs`. -/
theorem complexReImSupLoss_eq_zero_iff {Nf : ℕ} (hNf : 0 < Nf) (uNet : ℝ → ℝ → ℂ)
    (x t : Fin Nf → ℝ) (uObs : Fin Nf → ℂ) :
    complexReImSupLoss uNet x t uObs = 0 ↔ ∀ i : Fin Nf, uNet (x i) (t i) = uObs i := by
  have : Nonempty (Fin Nf) := ⟨⟨0, hNf⟩⟩
  rw [complexReImSupLoss_eq_complexSupLoss, NeuralNetwork.dataLoss_eq_zero_iff]
  simp only [Function.uncurry_apply_pair]

end SupervisedLoss

/-! ### 3. Unsupervised Physics Loss & Atomic Library (`eq:loss_unsup`) -/

section UnsupervisedLoss

/-- Atomic candidate library row `[u(x, t), ∂_x u(x, t), ..., ∂_x^d u(x, t), x]`
(`method.tex` lines 28–29). -/
@[expose] noncomputable def atomicCandidateRow (d : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    Fin (d + 2) → ℝ :=
  Fin.lastCases x (fun k : Fin (d + 1) ↦ iteratedDeriv k.1 (fun y ↦ u y t) x)
lemma atomicCandidateRow_def (d : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    atomicCandidateRow d u x t =
      Fin.lastCases x (fun k : Fin (d + 1) ↦ iteratedDeriv k.1 (fun y ↦ u y t) x) := rfl

@[simp, grind =] lemma atomicCandidateRow_last (d : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    atomicCandidateRow d u x t (Fin.last (d + 1)) = x := Fin.lastCases_last

@[simp, grind =] lemma atomicCandidateRow_castSucc (d : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (k : Fin (d + 1)) :
    atomicCandidateRow d u x t (Fin.castSucc k) = iteratedDeriv k.1 (fun y ↦ u y t) x :=
  Fin.lastCases_castSucc k

@[simp, grind =] lemma atomicCandidateRow_zero (d : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    atomicCandidateRow d u x t 0 = u x t := by
  change atomicCandidateRow d u x t (Fin.castSucc 0) = u x t
  rw [atomicCandidateRow_castSucc]; simp [iteratedDeriv_zero]

/-- Derivative-order penalty weights `[1, 1, 2, ..., d, 1]` for `atomicCandidateRow d`
(`method.tex` lines 50–51). -/
@[expose] def atomicCandidateWeights (d : ℕ) : Fin (d + 2) → ℕ :=
  Fin.lastCases (derivativeOrderWeight 0) (fun k : Fin (d + 1) ↦ derivativeOrderWeight k.1)
lemma atomicCandidateWeights_def (d : ℕ) :
    atomicCandidateWeights d =
      Fin.lastCases (derivativeOrderWeight 0) (fun k : Fin (d + 1) ↦ derivativeOrderWeight k.1) :=
  rfl

@[simp, grind =] lemma atomicCandidateWeights_last (d : ℕ) :
    atomicCandidateWeights d (Fin.last (d + 1)) = 1 := Fin.lastCases_last

@[simp, grind =] lemma atomicCandidateWeights_castSucc (d : ℕ) (k : Fin (d + 1)) :
    atomicCandidateWeights d (Fin.castSucc k) = derivativeOrderWeight k.1 :=
  Fin.lastCases_castSucc k

@[simp, grind =] lemma atomicCandidateWeights_zero (d : ℕ) :
    atomicCandidateWeights d 0 = 1 := by
  change atomicCandidateWeights d (Fin.castSucc 0) = 1
  rw [atomicCandidateWeights_castSucc]; simp

/-- Every atomic candidate weight is strictly positive (`≥ 1`). -/
theorem atomicCandidateWeights_pos (d : ℕ) (j : Fin (d + 2)) : 0 < atomicCandidateWeights d j := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp
  · rw [atomicCandidateWeights_castSucc]; cases k.1 <;> simp

/-- Partial time derivative `∂_t F(x, t)` of `F : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def solverTimeDeriv (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ F x s) t
lemma solverTimeDeriv_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    solverTimeDeriv F x t = deriv (fun s ↦ F x s) t := rfl

/-- Unsupervised preselector physics loss `(∑ i, (∂_t F(x_i, t_i) - G (Phi i))^2) / N`. -/
@[expose] noncomputable def unsupLoss {N C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Phi : Fin N → Fin C → ℝ) (x t : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (solverTimeDeriv F (x i) (t i) - G (Phi i)) ^ 2) / (N : ℝ)
lemma unsupLoss_def {N C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Phi : Fin N → Fin C → ℝ) (x t : Fin N → ℝ) :
    unsupLoss F G Phi x t =
      (∑ i : Fin N, (solverTimeDeriv F (x i) (t i) - G (Phi i)) ^ 2) / (N : ℝ) := rfl

/-- Bridge between `unsupLoss` and `NeuralNetwork.physicsLoss` with zero RHS. -/
theorem unsupLoss_eq_physicsLoss {N C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → Fin C → ℝ) (x t : Fin N → ℝ) :
    unsupLoss F G (fun i ↦ Theta F (x i) (t i)) x t =
      NeuralNetwork.physicsLoss
        (fun u p ↦ solverTimeDeriv (Function.curry u) p.1 p.2 -
          G (Theta (Function.curry u) p.1 p.2))
        (fun _ ↦ 0) (fun i ↦ (x i, t i)) (Function.uncurry F) := by
  rw [unsupLoss_def, NeuralNetwork.physicsLoss_def, Fintype.card_fin]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs, sub_zero]; rfl

/-- Alternate bridge between `unsupLoss` and `NeuralNetwork.physicsLoss` with forcing
`G(Theta F)`. -/
theorem unsupLoss_eq_physicsLoss_forcing {N C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → Fin C → ℝ) (x t : Fin N → ℝ) :
    unsupLoss F G (fun i ↦ Theta F (x i) (t i)) x t =
      NeuralNetwork.physicsLoss
        (fun u p ↦ solverTimeDeriv (Function.curry u) p.1 p.2)
        (fun p ↦ G (Theta F p.1 p.2)) (fun i ↦ (x i, t i)) (Function.uncurry F) := by
  rw [unsupLoss_def, NeuralNetwork.physicsLoss_def, Fintype.card_fin]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]; rfl

/-- `unsupLoss` is always nonnegative. -/
theorem unsupLoss_nonneg {N C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Phi : Fin N → Fin C → ℝ) (x t : Fin N → ℝ) : 0 ≤ unsupLoss F G Phi x t :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Empty-grid guard: `unsupLoss` vanishes identically when `N = 0`. -/
theorem unsupLoss_zero_n {C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Phi : Fin 0 → Fin C → ℝ) (x t : Fin 0 → ℝ) : unsupLoss F G Phi x t = 0 := by
  simp [unsupLoss_def]

/-- On a nonempty grid (`0 < N`), `unsupLoss` vanishes iff `∂_t F(x_i, t_i) = G (Phi i)`. -/
theorem unsupLoss_eq_zero_iff {N C : ℕ} (hN : 0 < N) (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Phi : Fin N → Fin C → ℝ) (x t : Fin N → ℝ) :
    unsupLoss F G Phi x t = 0 ↔ ∀ i : Fin N, solverTimeDeriv F (x i) (t i) = G (Phi i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [unsupLoss_def, div_eq_zero_iff, or_iff_left hN0,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero]

/-- Any solution satisfying `SatisfiesDynamicalForm` achieves zero `unsupLoss` on `Ω × I`. -/
theorem unsupLoss_eq_zero_of_dynamicalForm {N C : ℕ} {F : ℝ → ℝ → ℝ} {G : (Fin C → ℝ) → ℝ}
    {Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → Fin C → ℝ} {Ω I : Set ℝ}
    (hDyn : SatisfiesDynamicalForm F G Theta Ω I) {x t : Fin N → ℝ}
    (hx : ∀ i, x i ∈ Ω) (ht : ∀ i, t i ∈ I) :
    unsupLoss F G (fun i ↦ Theta F (x i) (t i)) x t = 0 := by
  rw [unsupLoss_def]
  have hterm : ∀ i : Fin N,
      (solverTimeDeriv F (x i) (t i) - G (Theta F (x i) (t i))) ^ 2 = 0 := fun i ↦ by
    rw [solverTimeDeriv_def, ((satisfiesDynamicalForm_iff F G Theta Ω I).mp hDyn
      (x i) (hx i) (t i) (ht i)).2, sub_self, zero_pow two_ne_zero]
  simp [hterm]

private lemma nat_mul_sum_div_nat {N : ℕ} (f : Fin N → ℝ) :
    (N : ℝ) * ((∑ i : Fin N, f i) / (N : ℝ)) = ∑ i : Fin N, f i := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)

/-- Fused-dataset (`Nf + Nr`) decomposition of real `unsupLoss` (`method.tex` lines 27–31). -/
theorem unsupLoss_append_split {Nf Nr C : ℕ} (F : ℝ → ℝ → ℝ) (G : (Fin C → ℝ) → ℝ)
    (Phi_f : Fin Nf → Fin C → ℝ) (Phi_r : Fin Nr → Fin C → ℝ)
    (x_f t_f : Fin Nf → ℝ) (x_r t_r : Fin Nr → ℝ) :
    (Nf + Nr : ℝ) *
        unsupLoss F G (Fin.append Phi_f Phi_r) (Fin.append x_f x_r) (Fin.append t_f t_r) =
      (Nf : ℝ) * unsupLoss F G Phi_f x_f t_f + (Nr : ℝ) * unsupLoss F G Phi_r x_r t_r := by
  rw [unsupLoss_def, unsupLoss_def, unsupLoss_def, ← Nat.cast_add, nat_mul_sum_div_nat,
    nat_mul_sum_div_nat, nat_mul_sum_div_nat, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Partial time derivative `∂_t F(x, t)` of `F : ℝ → ℝ → ℂ`. -/
@[expose] noncomputable def complexSolverTimeDeriv (F : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ F x s) t
lemma complexSolverTimeDeriv_def (F : ℝ → ℝ → ℂ) (x t : ℝ) :
    complexSolverTimeDeriv F x t = deriv (fun s ↦ F x s) t := rfl

/-- Real and imaginary parts of `complexSolverTimeDeriv` split distributively (`result.tex`
line 75). -/
theorem complexSolverTimeDeriv_re_im {F : ℝ → ℝ → ℂ} {x t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ F x s) t) :
    (complexSolverTimeDeriv F x t).re = solverTimeDeriv (fun a b ↦ (F a b).re) x t ∧
      (complexSolverTimeDeriv F x t).im = solverTimeDeriv (fun a b ↦ (F a b).im) x t := by
  have hd_re : HasDerivAt (fun s ↦ (F x s).re) (deriv (fun s ↦ F x s) t).re t := by
    simpa [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hd_im : HasDerivAt (fun s ↦ (F x s).im) (deriv (fun s ↦ F x s) t).im t := by
    simpa [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  rw [complexSolverTimeDeriv_def, solverTimeDeriv_def, solverTimeDeriv_def]
  exact ⟨hd_re.deriv.symm, hd_im.deriv.symm⟩

/-- Complex unsupervised physics loss `(∑ i, ‖∂_t F(x_i, t_i) - G (Phi i)‖^2) / N`. -/
@[expose] noncomputable def complexUnsupLoss {N C : ℕ} (F : ℝ → ℝ → ℂ) (G : (Fin C → ℂ) → ℂ)
    (Phi : Fin N → Fin C → ℂ) (x t : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ‖complexSolverTimeDeriv F (x i) (t i) - G (Phi i)‖ ^ 2) / (N : ℝ)
lemma complexUnsupLoss_def {N C : ℕ} (F : ℝ → ℝ → ℂ) (G : (Fin C → ℂ) → ℂ)
    (Phi : Fin N → Fin C → ℂ) (x t : Fin N → ℝ) :
    complexUnsupLoss F G Phi x t =
      (∑ i : Fin N, ‖complexSolverTimeDeriv F (x i) (t i) - G (Phi i)‖ ^ 2) / (N : ℝ) := rfl

/-- Exact bridge between `complexUnsupLoss` and `NeuralNetwork.physicsLoss` on `ℂ`-valued maps. -/
theorem complexUnsupLoss_eq_physicsLoss {N C : ℕ} (F : ℝ → ℝ → ℂ) (G : (Fin C → ℂ) → ℂ)
    (Theta : (ℝ → ℝ → ℂ) → ℝ → ℝ → Fin C → ℂ) (x t : Fin N → ℝ) :
    complexUnsupLoss F G (fun i ↦ Theta F (x i) (t i)) x t =
      NeuralNetwork.physicsLoss
        (fun u p ↦ complexSolverTimeDeriv (Function.curry u) p.1 p.2 -
          G (Theta (Function.curry u) p.1 p.2))
        (fun _ ↦ 0) (fun i ↦ (x i, t i)) (Function.uncurry F) := by
  rw [complexUnsupLoss_def, NeuralNetwork.physicsLoss_def, Fintype.card_fin]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsResidual_apply, sub_zero]; rfl

/-- Splitting `complexUnsupLoss` into real-part and imaginary-part squared derivative residuals. -/
theorem complexUnsupLoss_eq_re_add_im {N C : ℕ} {F : ℝ → ℝ → ℂ} (G : (Fin C → ℂ) → ℂ)
    (Phi : Fin N → Fin C → ℂ) (x t : Fin N → ℝ)
    (hdiff : ∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ F (x i) s) (t i)) :
    complexUnsupLoss F G Phi x t =
      (∑ i : Fin N,
          (solverTimeDeriv (fun a b ↦ (F a b).re) (x i) (t i) - (G (Phi i)).re) ^ 2) / (N : ℝ) +
        (∑ i : Fin N,
          (solverTimeDeriv (fun a b ↦ (F a b).im) (x i) (t i) - (G (Phi i)).im) ^ 2) /
          (N : ℝ) := by
  rw [complexUnsupLoss_def, ← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hre, him⟩ := complexSolverTimeDeriv_re_im (hdiff i)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, hre, him]; ring

/-- `complexUnsupLoss` is always nonnegative. -/
theorem complexUnsupLoss_nonneg {N C : ℕ} (F : ℝ → ℝ → ℂ) (G : (Fin C → ℂ) → ℂ)
    (Phi : Fin N → Fin C → ℂ) (x t : Fin N → ℝ) : 0 ≤ complexUnsupLoss F G Phi x t :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Empty-grid guard: `complexUnsupLoss` vanishes identically when `N = 0`. -/
theorem complexUnsupLoss_zero_n {C : ℕ} (F : ℝ → ℝ → ℂ) (G : (Fin C → ℂ) → ℂ)
    (Phi : Fin 0 → Fin C → ℂ) (x t : Fin 0 → ℝ) : complexUnsupLoss F G Phi x t = 0 := by
  simp [complexUnsupLoss_def]

/-- On a nonempty grid (`0 < N`), `complexUnsupLoss` vanishes iff `∂_t F(x_i, t_i) = G (Phi i)`. -/
theorem complexUnsupLoss_eq_zero_iff {N C : ℕ} (hN : 0 < N) (F : ℝ → ℝ → ℂ)
    (G : (Fin C → ℂ) → ℂ) (Phi : Fin N → Fin C → ℂ) (x t : Fin N → ℝ) :
    complexUnsupLoss F G Phi x t = 0 ↔
      ∀ i : Fin N, complexSolverTimeDeriv F (x i) (t i) = G (Phi i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [complexUnsupLoss_def, div_eq_zero_iff, or_iff_left hN0,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Any solution satisfying `SatisfiesComplexDynamicalForm` achieves zero `complexUnsupLoss`. -/
theorem complexUnsupLoss_eq_zero_of_dynamicalForm {N C : ℕ} {F : ℝ → ℝ → ℂ}
    {G : (Fin C → ℂ) → ℂ} {Theta : (ℝ → ℝ → ℂ) → ℝ → ℝ → Fin C → ℂ} {Ω I : Set ℝ}
    (hDyn : SatisfiesComplexDynamicalForm F G Theta Ω I) {x t : Fin N → ℝ}
    (hx : ∀ i, x i ∈ Ω) (ht : ∀ i, t i ∈ I) :
    complexUnsupLoss F G (fun i ↦ Theta F (x i) (t i)) x t = 0 := by
  rw [complexUnsupLoss_def]
  have hterm : ∀ i : Fin N,
      ‖complexSolverTimeDeriv F (x i) (t i) - G (Theta F (x i) (t i))‖ ^ 2 = 0 := fun i ↦ by
    rw [complexSolverTimeDeriv_def, ((satisfiesComplexDynamicalForm_iff F G Theta Ω I).mp hDyn
      (x i) (hx i) (t i) (ht i)).2, sub_self, norm_zero, zero_pow two_ne_zero]
  simp [hterm]

/-- Fused-dataset (`Nf + Nr`) decomposition of `complexUnsupLoss` (`method.tex` lines 27–31). -/
theorem complexUnsupLoss_append_split {Nf Nr C : ℕ} (F : ℝ → ℝ → ℂ) (G : (Fin C → ℂ) → ℂ)
    (Phi_f : Fin Nf → Fin C → ℂ) (Phi_r : Fin Nr → Fin C → ℂ)
    (x_f t_f : Fin Nf → ℝ) (x_r t_r : Fin Nr → ℝ) :
    (Nf + Nr : ℝ) *
        complexUnsupLoss F G (Fin.append Phi_f Phi_r) (Fin.append x_f x_r) (Fin.append t_f t_r) =
      (Nf : ℝ) * complexUnsupLoss F G Phi_f x_f t_f +
        (Nr : ℝ) * complexUnsupLoss F G Phi_r x_r t_r := by
  rw [complexUnsupLoss_def, complexUnsupLoss_def, complexUnsupLoss_def, ← Nat.cast_add,
    nat_mul_sum_div_nat, nat_mul_sum_div_nat, nat_mul_sum_div_nat, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end UnsupervisedLoss

/-! ### 4. Thresholded Self-Gated Preselector (`method.tex` lines 31–44, `ALG1.tex` line 8) -/

section SelfGatedPreselector

/-- Real linear pre-activation `(Phi * W + b)_{i, j} = (∑ k, Phi i k * W k j) + b j`. -/
@[expose] def candLinearRe {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (i : Fin N) (j : Fin C) : ℝ :=
  (∑ k : Fin C, Phi i k * W k j) + b j
lemma candLinearRe_def {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (b : Fin C → ℝ) (i : Fin N) (j : Fin C) :
    candLinearRe Phi W b i j = (∑ k : Fin C, Phi i k * W k j) + b j := rfl
/-- Matrix-multiplication characterization of `candLinearRe`. -/
theorem candLinearRe_eq_mul_add {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (i : Fin N) (j : Fin C) :
    candLinearRe Phi W b i j = (Phi * W) i j + b j := rfl

/-- Real part `Re((Phi * W)_{i, j} + b j)` of the complex pre-gate linear layer. -/
@[expose] def candLinearComplexRe {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (i : Fin N) (j : Fin C) : ℝ :=
  ((∑ k : Fin C, Phi i k * W k j) + b j).re
lemma candLinearComplexRe_def {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (i : Fin N) (j : Fin C) :
    candLinearComplexRe Phi W b i j = ((∑ k : Fin C, Phi i k * W k j) + b j).re := rfl
/-- Matrix-multiplication characterization of `candLinearComplexRe`. -/
theorem candLinearComplexRe_eq_mul_add {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (i : Fin N) (j : Fin C) :
    candLinearComplexRe Phi W b i j = ((Phi * W) i j + b j).re := rfl

/-- Sample-averaged unnormalized candidate importance `𝒜_j = (∑ i, σ (Z i j)) / N`. -/
@[expose] noncomputable def candImportance {N C : ℕ} (σ : ℝ → ℝ) (Z : Fin N → Fin C → ℝ)
    (j : Fin C) : ℝ :=
  (∑ i : Fin N, σ (Z i j)) / (N : ℝ)
lemma candImportance_def {N C : ℕ} (σ : ℝ → ℝ) (Z : Fin N → Fin C → ℝ) (j : Fin C) :
    candImportance σ Z j = (∑ i : Fin N, σ (Z i j)) / (N : ℝ) := rfl

/-- Empty-grid guard: `candImportance` vanishes identically when `N = 0`. -/
theorem candImportance_zero_n {C : ℕ} (σ : ℝ → ℝ) (Z : Fin 0 → Fin C → ℝ) (j : Fin C) :
    candImportance σ Z j = 0 := by simp [candImportance_def]

/-- Thresholded candidate importance `𝒜^𝒯_j = max (A j - T) 0`. -/
@[expose] def threshImportance {C : ℕ} (T : ℝ) (A : Fin C → ℝ) (j : Fin C) : ℝ :=
  max (A j - T) 0
lemma threshImportance_def {C : ℕ} (T : ℝ) (A : Fin C → ℝ) (j : Fin C) :
    threshImportance T A j = max (A j - T) 0 := rfl

/-- `threshImportance` is always nonnegative. -/
theorem threshImportance_nonneg {C : ℕ} (T : ℝ) (A : Fin C → ℝ) (j : Fin C) :
    0 ≤ threshImportance T A j := le_max_right _ _

/-- `threshImportance T A j` is strictly positive iff `T < A j`. -/
theorem threshImportance_pos_iff {C : ℕ} (T : ℝ) (A : Fin C → ℝ) (j : Fin C) :
    0 < threshImportance T A j ↔ T < A j := by
  rw [threshImportance_def, lt_max_iff]; simp [sub_pos]

/-- `threshImportance T A j` equals `0` iff `A j ≤ T`. -/
theorem threshImportance_eq_zero_iff {C : ℕ} (T : ℝ) (A : Fin C → ℝ) (j : Fin C) :
    threshImportance T A j = 0 ↔ A j ≤ T := by
  rw [threshImportance_def, max_eq_right_iff, sub_nonpos]

/-- Broadcast Hadamard self-gating `Phi ⊙ A_T` on real candidate matrices. -/
@[expose] def selfGatedRealFeatures {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    (A_T : Fin C → ℝ) : Matrix (Fin N) (Fin C) ℝ :=
  Matrix.of fun i j ↦ Phi i j * A_T j
lemma selfGatedRealFeatures_def {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ) (A_T : Fin C → ℝ) :
    selfGatedRealFeatures Phi A_T = Matrix.of fun i j ↦ Phi i j * A_T j := rfl
@[simp, grind =] lemma selfGatedRealFeatures_apply {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    (A_T : Fin C → ℝ) (i : Fin N) (j : Fin C) :
    selfGatedRealFeatures Phi A_T i j = Phi i j * A_T j := rfl

/-- Broadcast Hadamard self-gating `Phi ⊙ A_T` on complex candidate matrices. -/
@[expose] def selfGatedComplexFeatures {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (A_T : Fin C → ℝ) : Matrix (Fin N) (Fin C) ℂ :=
  Matrix.of fun i j ↦ Phi i j * (A_T j : ℂ)
lemma selfGatedComplexFeatures_def {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ) (A_T : Fin C → ℝ) :
    selfGatedComplexFeatures Phi A_T = Matrix.of fun i j ↦ Phi i j * (A_T j : ℂ) := rfl
@[simp, grind =] lemma selfGatedComplexFeatures_apply {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (A_T : Fin C → ℝ) (i : Fin N) (j : Fin C) :
    selfGatedComplexFeatures Phi A_T i j = Phi i j * (A_T j : ℂ) := rfl

/-- Composed real self-gated preselector layer `F_{W^b}(Phi)` parameterized by gate `σ`. -/
@[expose] noncomputable def preselectorGateRealWith {N C : ℕ} (σ : ℝ → ℝ)
    (Phi : Matrix (Fin N) (Fin C) ℝ) (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ) :
    Matrix (Fin N) (Fin C) ℝ :=
  selfGatedRealFeatures Phi (threshImportance T (candImportance σ (candLinearRe Phi W b)))
lemma preselectorGateRealWith_def {N C : ℕ} (σ : ℝ → ℝ) (Phi : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ) :
    preselectorGateRealWith σ Phi W b T =
      selfGatedRealFeatures Phi
        (threshImportance T (candImportance σ (candLinearRe Phi W b))) := rfl

/-- Sigmoid-activated real self-gated preselector layer `F_{W^b}(Phi)`. -/
@[expose] noncomputable def preselectorGateReal {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ) : Matrix (Fin N) (Fin C) ℝ :=
  preselectorGateRealWith Real.sigmoid Phi W b T
lemma preselectorGateReal_def {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ) :
    preselectorGateReal Phi W b T = preselectorGateRealWith Real.sigmoid Phi W b T := rfl

/-- Composed real preselector forward pass `F_{θ_s}(Phi)_i = tail(F_{W^b}(Phi)_i)`. -/
@[expose] noncomputable def preselectorForwardRealWith {N C : ℕ} (σ : ℝ → ℝ)
    (tail : (Fin C → ℝ) → ℝ) (Phi : Matrix (Fin N) (Fin C) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (b : Fin C → ℝ) (T : ℝ) (i : Fin N) : ℝ :=
  tail (preselectorGateRealWith σ Phi W b T i)
lemma preselectorForwardRealWith_def {N C : ℕ} (σ : ℝ → ℝ) (tail : (Fin C → ℝ) → ℝ)
    (Phi : Matrix (Fin N) (Fin C) ℝ) (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ)
    (i : Fin N) :
    preselectorForwardRealWith σ tail Phi W b T i =
      tail (preselectorGateRealWith σ Phi W b T i) := rfl

/-- Sigmoid-activated real preselector forward pass. -/
@[expose] noncomputable def preselectorForwardReal {N C : ℕ} (tail : (Fin C → ℝ) → ℝ)
    (Phi : Matrix (Fin N) (Fin C) ℝ) (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ)
    (i : Fin N) : ℝ :=
  preselectorForwardRealWith Real.sigmoid tail Phi W b T i
lemma preselectorForwardReal_def {N C : ℕ} (tail : (Fin C → ℝ) → ℝ)
    (Phi : Matrix (Fin N) (Fin C) ℝ) (W : Matrix (Fin C) (Fin C) ℝ) (b : Fin C → ℝ) (T : ℝ)
    (i : Fin N) :
    preselectorForwardReal tail Phi W b T i =
      preselectorForwardRealWith Real.sigmoid tail Phi W b T i := rfl

/-- Composed complex self-gated preselector layer `F_{W^b}(Phi)` parameterized by gate `σ`. -/
@[expose] noncomputable def preselectorGateComplexWith {N C : ℕ} (σ : ℝ → ℝ)
    (Phi : Matrix (Fin N) (Fin C) ℂ) (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ) :
    Matrix (Fin N) (Fin C) ℂ :=
  selfGatedComplexFeatures Phi
    (threshImportance T (candImportance σ (candLinearComplexRe Phi W b)))
lemma preselectorGateComplexWith_def {N C : ℕ} (σ : ℝ → ℝ) (Phi : Matrix (Fin N) (Fin C) ℂ)
    (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ) :
    preselectorGateComplexWith σ Phi W b T =
      selfGatedComplexFeatures Phi
        (threshImportance T (candImportance σ (candLinearComplexRe Phi W b))) := rfl

/-- Complex self-gated preselector layer using `halfTanhOne` (`result.tex` line 52). -/
@[expose] noncomputable def preselectorGateComplex {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ) : Matrix (Fin N) (Fin C) ℂ :=
  preselectorGateComplexWith halfTanhOne Phi W b T
lemma preselectorGateComplex_def {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ) :
    preselectorGateComplex Phi W b T = preselectorGateComplexWith halfTanhOne Phi W b T := rfl

/-- Composed complex preselector forward pass `F_{θ_s}(Phi)_i = tail(F_{W^b}(Phi)_i)`. -/
@[expose] noncomputable def preselectorForwardComplexWith {N C : ℕ} (σ : ℝ → ℝ)
    (tail : (Fin C → ℂ) → ℂ) (Phi : Matrix (Fin N) (Fin C) ℂ) (W : Matrix (Fin C) (Fin C) ℂ)
    (b : Fin C → ℂ) (T : ℝ) (i : Fin N) : ℂ :=
  tail (preselectorGateComplexWith σ Phi W b T i)
lemma preselectorForwardComplexWith_def {N C : ℕ} (σ : ℝ → ℝ) (tail : (Fin C → ℂ) → ℂ)
    (Phi : Matrix (Fin N) (Fin C) ℂ) (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ)
    (i : Fin N) :
    preselectorForwardComplexWith σ tail Phi W b T i =
      tail (preselectorGateComplexWith σ Phi W b T i) := rfl

/-- Complex preselector forward pass using `halfTanhOne`. -/
@[expose] noncomputable def preselectorForwardComplex {N C : ℕ} (tail : (Fin C → ℂ) → ℂ)
    (Phi : Matrix (Fin N) (Fin C) ℂ) (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ)
    (i : Fin N) : ℂ :=
  preselectorForwardComplexWith halfTanhOne tail Phi W b T i
lemma preselectorForwardComplex_def {N C : ℕ} (tail : (Fin C → ℂ) → ℂ)
    (Phi : Matrix (Fin N) (Fin C) ℂ) (W : Matrix (Fin C) (Fin C) ℂ) (b : Fin C → ℂ) (T : ℝ)
    (i : Fin N) :
    preselectorForwardComplex tail Phi W b T i =
      preselectorForwardComplexWith halfTanhOne tail Phi W b T i := rfl

/-- Joint continuity of `preselectorGateRealWith σ` in `(Phi, W, b, T)` for continuous `σ`. -/
theorem continuous_preselectorGateRealWith {N C : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous fun p : Matrix (Fin N) (Fin C) ℝ × Matrix (Fin C) (Fin C) ℝ × (Fin C → ℝ) × ℝ ↦
      preselectorGateRealWith σ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun
      p : Matrix (Fin N) (Fin C) ℝ × Matrix (Fin C) (Fin C) ℝ × (Fin C → ℝ) × ℝ ↦
    p.1 i j * max (((∑ r : Fin N, σ ((∑ k : Fin C, p.1 r k * p.2.1 k j) + p.2.2.1 j)) /
      (N : ℝ)) - p.2.2.2) 0
  fun_prop

/-- Joint continuity of `preselectorForwardRealWith σ tail` for continuous `σ` and `tail`. -/
theorem continuous_preselectorForwardRealWith {N C : ℕ} {σ : ℝ → ℝ} {tail : (Fin C → ℝ) → ℝ}
    (hσ : Continuous σ) (htail : Continuous tail) :
    Continuous fun p : Matrix (Fin N) (Fin C) ℝ × Matrix (Fin C) (Fin C) ℝ × (Fin C → ℝ) × ℝ ↦
      preselectorForwardRealWith σ tail p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  continuous_pi fun i ↦
    htail.comp ((continuous_apply i).comp (continuous_preselectorGateRealWith hσ))

/-- Joint continuity of `preselectorGateComplexWith σ` in `(Phi, W, b, T)` for continuous `σ`. -/
theorem continuous_preselectorGateComplexWith {N C : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous fun p : Matrix (Fin N) (Fin C) ℂ × Matrix (Fin C) (Fin C) ℂ × (Fin C → ℂ) × ℝ ↦
      preselectorGateComplexWith σ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun
      p : Matrix (Fin N) (Fin C) ℂ × Matrix (Fin C) (Fin C) ℂ × (Fin C → ℂ) × ℝ ↦
    p.1 i j * ((max (((∑ r : Fin N,
      σ (((∑ k : Fin C, p.1 r k * p.2.1 k j) + p.2.2.1 j).re)) / (N : ℝ)) - p.2.2.2) 0 : ℝ) : ℂ)
  fun_prop

/-- Joint continuity of `preselectorForwardComplexWith σ tail` for continuous `σ` and `tail`. -/
theorem continuous_preselectorForwardComplexWith {N C : ℕ} {σ : ℝ → ℝ} {tail : (Fin C → ℂ) → ℂ}
    (hσ : Continuous σ) (htail : Continuous tail) :
    Continuous fun p : Matrix (Fin N) (Fin C) ℂ × Matrix (Fin C) (Fin C) ℂ × (Fin C → ℂ) × ℝ ↦
      preselectorForwardComplexWith σ tail p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  continuous_pi fun i ↦
    htail.comp ((continuous_apply i).comp (continuous_preselectorGateComplexWith hσ))

/-- Threshold initialization `𝒯 = κ * min_j A_j` on a nonempty candidate library (`0 < C`). -/
@[expose] def initThreshold {C : ℕ} (hC : 0 < C) (κ : ℝ) (A : Fin C → ℝ) : ℝ :=
  κ * (Finset.univ : Finset (Fin C)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩) A
lemma initThreshold_def {C : ℕ} (hC : 0 < C) (κ : ℝ) (A : Fin C → ℝ) :
    initThreshold hC κ A =
      κ * (Finset.univ : Finset (Fin C)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩) A := rfl

/-- Algorithm 1 feature importance score `I_j = A_j - T + 1 / C` (`ALG1.tex` line 8). -/
@[expose] noncomputable def algFeatureImportance {C : ℕ} (A : Fin C → ℝ) (T : ℝ)
    (j : Fin C) : ℝ :=
  A j - T + (C : ℝ)⁻¹
lemma algFeatureImportance_def {C : ℕ} (A : Fin C → ℝ) (T : ℝ) (j : Fin C) :
    algFeatureImportance A T j = A j - T + (C : ℝ)⁻¹ := rfl

/-- On a nonempty sample set (`0 < N`), strictly positive `σ` yields `0 < candImportance σ Z j`. -/
theorem candImportance_pos {N C : ℕ} (hN : 0 < N) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x)
    (Z : Fin N → Fin C → ℝ) (j : Fin C) : 0 < candImportance σ Z j := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  rw [candImportance_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ hσ (Z i j)) hne) hNpos

/-- On a nonempty sample set, any `σ : ℝ → (0, 1)` gives `candImportance σ Z j ∈ Set.Ioo 0 1`. -/
theorem candImportance_mem_Ioo {N C : ℕ} (hN : 0 < N) {σ : ℝ → ℝ}
    (hσ : ∀ x, σ x ∈ Set.Ioo 0 1) (Z : Fin N → Fin C → ℝ) (j : Fin C) :
    candImportance σ Z j ∈ Set.Ioo 0 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  refine ⟨candImportance_pos hN (fun x ↦ (hσ x).1) Z j, ?_⟩
  rw [candImportance_def, div_lt_one hNpos]
  calc ∑ i : Fin N, σ (Z i j)
      < ∑ _i : Fin N, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (hσ (Z i j)).2
    _ = N := by simp

/-- Specialization of `candImportance_mem_Ioo` to `Real.sigmoid` (Burgers' PDE gate). -/
theorem candImportance_sigmoid_mem_Ioo {N C : ℕ} (hN : 0 < N) (Z : Fin N → Fin C → ℝ)
    (j : Fin C) : candImportance Real.sigmoid Z j ∈ Set.Ioo 0 1 :=
  candImportance_mem_Ioo hN (fun x ↦ ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩) Z j

/-- Specialization of `candImportance_mem_Ioo` to `halfTanhOne` (KdV, KS, QHO, and NLS gate). -/
theorem candImportance_halfTanhOne_mem_Ioo {N C : ℕ} (hN : 0 < N) (Z : Fin N → Fin C → ℝ)
    (j : Fin C) : candImportance halfTanhOne Z j ∈ Set.Ioo 0 1 :=
  candImportance_mem_Ioo hN halfTanhOne_mem_Ioo_aux Z j

/-- When `0 < N`, `0 < C`, `0 < κ`, and `∀ x, 0 < σ x`, `0 < initThreshold`. -/
theorem initThreshold_pos_of_candImportance {N C : ℕ} (hN : 0 < N) (hC : 0 < C) {κ : ℝ}
    (hκ : 0 < κ) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x) (Z : Fin N → Fin C → ℝ) :
    0 < initThreshold hC κ (candImportance σ Z) := by
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩
  rw [initThreshold_def]
  exact mul_pos hκ ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ candImportance_pos hN hσ Z j)

/-- For `0 < N`, `0 < C`, `κ < 1`, and `∀ x, 0 < σ x`, `initThreshold < candImportance σ Z j`. -/
theorem initThreshold_lt_candImportance {N C : ℕ} (hN : 0 < N) (hC : 0 < C) {κ : ℝ}
    (hκ : κ < 1) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x) (Z : Fin N → Fin C → ℝ) (j : Fin C) :
    initThreshold hC κ (candImportance σ Z) < candImportance σ Z j := by
  rw [initThreshold_def]
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩
  set m : ℝ := Finset.univ.inf' hne (candImportance σ Z)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ candImportance_pos hN hσ Z k
  have hm_le : m ≤ candImportance σ Z j := Finset.inf'_le _ (Finset.mem_univ j)
  nlinarith

/-- Every candidate has strictly positive thresholded importance after threshold initialization. -/
theorem threshImportance_initThreshold_pos {N C : ℕ} (hN : 0 < N) (hC : 0 < C) {κ : ℝ}
    (hκ : κ < 1) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x) (Z : Fin N → Fin C → ℝ) (j : Fin C) :
    0 < threshImportance (initThreshold hC κ (candImportance σ Z)) (candImportance σ Z) j :=
  (threshImportance_pos_iff _ _ _).mpr (initThreshold_lt_candImportance hN hC hκ hσ Z j)

/-- Equivalence between Algorithm 1's test `1 / C < I_j` and positive thresholded importance. -/
theorem inv_card_lt_algFeatureImportance_iff {C : ℕ} (A : Fin C → ℝ) (T : ℝ) (j : Fin C) :
    (C : ℝ)⁻¹ < algFeatureImportance A T j ↔ 0 < threshImportance T A j := by
  rw [algFeatureImportance_def, threshImportance_pos_iff]
  constructor <;> intro h <;> linarith

/-- Every candidate satisfies `1 / C < I_j` after threshold initialization when `κ < 1`. -/
theorem inv_card_lt_algFeatureImportance_initThreshold {N C : ℕ} (hN : 0 < N) (hC : 0 < C)
    {κ : ℝ} (hκ : κ < 1) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x) (Z : Fin N → Fin C → ℝ) (j : Fin C) :
    (C : ℝ)⁻¹ <
      algFeatureImportance (candImportance σ Z) (initThreshold hC κ (candImportance σ Z)) j :=
  (inv_card_lt_algFeatureImportance_iff _ _ _).mpr
    (threshImportance_initThreshold_pos hN hC hκ hσ Z j)

/-- Combined initialization guarantees for every canonical PDE benchmark `p : CanonicalPDE`. -/
theorem initThreshold_canonicalPDE_props {N C : ℕ} (hN : 0 < N) (hC : 0 < C)
    (p : CanonicalPDE) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x) (Z : Fin N → Fin C → ℝ) (j : Fin C) :
    0 < initThreshold hC (gateInitKappa p) (candImportance σ Z) ∧
      initThreshold hC (gateInitKappa p) (candImportance σ Z) < candImportance σ Z j ∧
      0 < threshImportance (initThreshold hC (gateInitKappa p) (candImportance σ Z))
        (candImportance σ Z) j ∧
      (C : ℝ)⁻¹ < algFeatureImportance (candImportance σ Z)
        (initThreshold hC (gateInitKappa p) (candImportance σ Z)) j :=
  ⟨initThreshold_pos_of_candImportance hN hC (gateInitKappa_pos_aux p) hσ Z,
    initThreshold_lt_candImportance hN hC (gateInitKappa_lt_one_aux p) hσ Z j,
    threshImportance_initThreshold_pos hN hC (gateInitKappa_lt_one_aux p) hσ Z j,
    inv_card_lt_algFeatureImportance_initThreshold hN hC (gateInitKappa_lt_one_aux p) hσ Z j⟩

/-- Sharpness counterexample for `κ < 1`: for any `1 ≤ κ`, some candidate is zeroed out. -/
theorem exists_zero_threshImportance_of_one_le_kappa {N C : ℕ} (hN : 0 < N) (hC : 0 < C)
    {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ (σ : ℝ → ℝ) (Z : Fin N → Fin C → ℝ) (j : Fin C),
      (∀ x, 0 < σ x) ∧
      threshImportance (initThreshold hC κ (candImportance σ Z)) (candImportance σ Z) j = 0 := by
  refine ⟨Real.sigmoid, fun _ _ ↦ 0, ⟨0, hC⟩, Real.sigmoid_pos, ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hA : candImportance (N := N) (C := C) Real.sigmoid (fun _ _ ↦ 0) =
      fun _ ↦ Real.sigmoid 0 := by
    funext k
    rw [candImportance_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hNpos.ne']
  rw [hA, initThreshold_def, Finset.inf'_const, threshImportance_eq_zero_iff]
  nlinarith [Real.sigmoid_pos 0]

/-- When `A j ≤ T`, column `j` of the real self-gated feature matrix vanishes identically. -/
theorem selfGatedRealFeatures_col_zero_of_le {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℝ)
    {T : ℝ} {A : Fin C → ℝ} {j : Fin C} (hle : A j ≤ T) :
    ∀ i : Fin N, selfGatedRealFeatures Phi (threshImportance T A) i j = 0 := fun i ↦ by
  rw [selfGatedRealFeatures_apply, (threshImportance_eq_zero_iff T A j).mpr hle, mul_zero]

/-- When `A j ≤ T`, column `j` of the complex self-gated feature matrix vanishes identically. -/
theorem selfGatedComplexFeatures_col_zero_of_le {N C : ℕ} (Phi : Matrix (Fin N) (Fin C) ℂ)
    {T : ℝ} {A : Fin C → ℝ} {j : Fin C} (hle : A j ≤ T) :
    ∀ i : Fin N, selfGatedComplexFeatures Phi (threshImportance T A) i j = 0 := fun i ↦ by
  rw [selfGatedComplexFeatures_apply, (threshImportance_eq_zero_iff T A j).mpr hle,
    Complex.ofReal_zero, mul_zero]

/-- Inactive-column insensitivity (real): `selfGatedRealFeatures` depends only on columns with
`T < A j`. -/
theorem selfGatedRealFeatures_eq_of_eq_on_active {N C : ℕ}
    {Phi₁ Phi₂ : Matrix (Fin N) (Fin C) ℝ} {T : ℝ} {A : Fin C → ℝ}
    (h : ∀ j : Fin C, T < A j → ∀ i : Fin N, Phi₁ i j = Phi₂ i j) :
    selfGatedRealFeatures Phi₁ (threshImportance T A) =
      selfGatedRealFeatures Phi₂ (threshImportance T A) := by
  ext i j
  simp only [selfGatedRealFeatures_apply]
  by_cases hj : T < A j
  · rw [h j hj i]
  · rw [(threshImportance_eq_zero_iff T A j).mpr (not_lt.mp hj), mul_zero, mul_zero]

/-- Inactive-column insensitivity (complex): `selfGatedComplexFeatures` depends only on columns
with `T < A j`. -/
theorem selfGatedComplexFeatures_eq_of_eq_on_active {N C : ℕ}
    {Phi₁ Phi₂ : Matrix (Fin N) (Fin C) ℂ} {T : ℝ} {A : Fin C → ℝ}
    (h : ∀ j : Fin C, T < A j → ∀ i : Fin N, Phi₁ i j = Phi₂ i j) :
    selfGatedComplexFeatures Phi₁ (threshImportance T A) =
      selfGatedComplexFeatures Phi₂ (threshImportance T A) := by
  ext i j
  simp only [selfGatedComplexFeatures_apply]
  by_cases hj : T < A j
  · rw [h j hj i]
  · rw [(threshImportance_eq_zero_iff T A j).mpr (not_lt.mp hj), Complex.ofReal_zero,
      mul_zero, mul_zero]

end SelfGatedPreselector

/-! ### 5. Order-Weighted $L_0$ Regularization & SL0 Relaxation (`eq:reg`, `eq:l0_relaxation`) -/

section SL0Regularization

/-- Coordinate $L_0$ support cardinality `#{j ∈ ι : v j ≠ 0}` over a finite index type. -/
@[expose] noncomputable def l0Norm {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) : ℕ := by
  classical exact (Finset.univ.filter (fun j ↦ v j ≠ 0)).card
lemma l0Norm_def {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α)
    [DecidablePred (fun j : ι ↦ v j ≠ 0)] :
    l0Norm v = (Finset.univ.filter (fun j ↦ v j ≠ 0)).card := by classical simp [l0Norm]

/-- The $L_0$ support cardinality of `0` is `0`. -/
@[simp, grind =] lemma l0Norm_zero {ι α : Type*} [Fintype ι] [Zero α] :
    l0Norm (0 : ι → α) = 0 := by classical simp [l0Norm_def]

/-- The $L_0$ support cardinality is at most `Fintype.card ι`. -/
theorem l0Norm_le_card {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) :
    l0Norm v ≤ Fintype.card ι := by
  classical
  simpa [l0Norm_def] using Finset.card_filter_le (Finset.univ : Finset ι) (fun j ↦ v j ≠ 0)

/-- `l0Norm v = 0` iff `v = 0`. -/
theorem l0Norm_eq_zero_iff {ι α : Type*} [Fintype ι] [Zero α] (v : ι → α) :
    l0Norm v = 0 ↔ v = 0 := by
  classical
  rw [l0Norm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun j ↦ by by_contra hj; exact h (Finset.mem_univ j) hj,
    by rintro rfl j _ hj; exact hj rfl⟩

/-- Any nonzero vector has strictly positive $L_0$ support cardinality. -/
theorem l0Norm_pos_of_ne_zero {ι α : Type*} [Fintype ι] [Zero α] {v : ι → α}
    (hv : v ≠ 0) : 0 < l0Norm v := Nat.pos_of_ne_zero fun h0 ↦ hv ((l0Norm_eq_zero_iff v).mp h0)

/-- Bridge between `l0Norm` on `ι → ℝ` and `EuclideanSpace.l0Norm`. -/
theorem l0Norm_toReal_eq_euclideanSpace_l0Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l0Norm v = EuclideanSpace.l0Norm (WithLp.toLp 2 v) := by
  classical rw [l0Norm_def, EuclideanSpace.l0Norm_def]

/-- Order-weighted $L_0$ preselector regularization (`eq:reg`). -/
@[expose] noncomputable def preselectorReg {C : ℕ} (lam1 lam2 : ℝ) (w A_T : Fin C → ℝ) : ℝ :=
  lam1 * ((l0Norm A_T : ℝ) + lam2 * ∑ j : Fin C, w j * A_T j)
lemma preselectorReg_def {C : ℕ} (lam1 lam2 : ℝ) (w A_T : Fin C → ℝ) :
    preselectorReg lam1 lam2 w A_T =
      lam1 * ((l0Norm A_T : ℝ) + lam2 * ∑ j : Fin C, w j * A_T j) := rfl

/-- Smooth SL0 $L_0$ approximation (`eq:l0_relaxation`) via `unbiasedSampleVariance`. -/
@[expose] noncomputable def sl0L0Approx {C : ℕ} (A_T : Fin C → ℝ) (η : ℝ) : ℝ :=
  (C : ℝ) - ∑ j : Fin C,
    Real.exp (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2))
lemma sl0L0Approx_def {C : ℕ} (A_T : Fin C → ℝ) (η : ℝ) :
    sl0L0Approx A_T η = (C : ℝ) - ∑ j : Fin C, Real.exp
      (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2)) := rfl

/-- Differentiable SL0-relaxed preselector regularization `R_η^{𝒟_s}`. -/
@[expose] noncomputable def sl0PreselectorReg {C : ℕ} (lam1 lam2 η : ℝ) (w A_T : Fin C → ℝ) : ℝ :=
  lam1 * (sl0L0Approx A_T η + lam2 * ∑ j : Fin C, w j * A_T j)
lemma sl0PreselectorReg_def {C : ℕ} (lam1 lam2 η : ℝ) (w A_T : Fin C → ℝ) :
    sl0PreselectorReg lam1 lam2 η w A_T =
      lam1 * (sl0L0Approx A_T η + lam2 * ∑ j : Fin C, w j * A_T j) := rfl

/-- Sum-of-terms identity `sl0L0Approx A_T η = ∑ j, (1 - exp (...))`. -/
theorem sl0L0Approx_eq_sum_one_sub_exp {C : ℕ} (A_T : Fin C → ℝ) (η : ℝ) :
    sl0L0Approx A_T η = ∑ j : Fin C,
      (1 - Real.exp
        (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2))) := by
  rw [sl0L0Approx_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma l0Norm_cast_eq_sum {C : ℕ} (A_T : Fin C → ℝ) :
    (l0Norm A_T : ℝ) = ∑ j : Fin C, if A_T j ≠ 0 then (1 : ℝ) else 0 := by
  classical
  rw [l0Norm_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- `sl0L0Approx A_T η` is unconditionally nonnegative for all `A_T` and `η`. -/
theorem sl0L0Approx_nonneg {C : ℕ} (A_T : Fin C → ℝ) (η : ℝ) : 0 ≤ sl0L0Approx A_T η := by
  rw [sl0L0Approx_eq_sum_one_sub_exp]
  refine Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- `sl0L0Approx A_T η` never exceeds `l0Norm A_T`, unconditionally for all `A_T` and `η`. -/
theorem sl0L0Approx_le_l0Norm {C : ℕ} (A_T : Fin C → ℝ) (η : ℝ) :
    sl0L0Approx A_T η ≤ (l0Norm A_T : ℝ) := by
  rw [sl0L0Approx_eq_sum_one_sub_exp, l0Norm_cast_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : A_T j = 0
  · simp [hj]
  · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
    linarith [Real.exp_pos
      (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2))]

/-- Whenever `A_T ≠ 0`, `sl0L0Approx A_T η` is strictly smaller than `l0Norm A_T` for all `η`. -/
theorem sl0L0Approx_lt_l0Norm_of_ne_zero {C : ℕ} {A_T : Fin C → ℝ} (hA : A_T ≠ 0) (η : ℝ) :
    sl0L0Approx A_T η < (l0Norm A_T : ℝ) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin C, A_T j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (funext hall)
  rw [sl0L0Approx_eq_sum_one_sub_exp, l0Norm_cast_eq_sum]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · by_cases hj : A_T j = 0
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith [Real.exp_pos
        (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2))]
  · simp only [hj₀, ne_eq, not_false_eq_true, ↓reduceIte]
    linarith [Real.exp_pos
      (-((A_T j₀) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2))]

/-- Positive unbiased sample variance forces at least two candidates (`2 ≤ C`) and `A_T ≠ 0`. -/
theorem two_le_of_unbiasedSampleVariance_pos {C : ℕ} {A_T : Fin C → ℝ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) : 2 ≤ C ∧ A_T ≠ 0 := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hsub : Subsingleton (Fin C) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simpa [Fintype.card_fin] using (by omega : C ≤ 1))
    rw [ProbabilityTheory.unbiasedSampleVariance_of_subsingleton] at hV
    exact (lt_irrefl 0 hV).elim
  · rintro rfl
    change 0 < ProbabilityTheory.unbiasedSampleVariance (fun _ : Fin C ↦ (0 : ℝ)) at hV
    rw [ProbabilityTheory.unbiasedSampleVariance_const] at hV
    exact (lt_irrefl 0 hV).elim

/-- When `η ≠ 0` and `0 < unbiasedSampleVariance A_T`, `sl0L0Approx A_T η` is strictly positive. -/
theorem sl0L0Approx_pos {C : ℕ} {A_T : Fin C → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) : 0 < sl0L0Approx A_T η := by
  obtain ⟨_, hA⟩ := two_le_of_unbiasedSampleVariance_pos hV
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin C, A_T j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (funext hall)
  rw [sl0L0Approx_eq_sum_one_sub_exp]
  refine Finset.sum_pos' (fun j _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    ⟨j₀, Finset.mem_univ j₀, ?_⟩
  have hden : 0 < 2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2 := by positivity
  have hnum : -((A_T j₀) ^ 2) < 0 := neg_neg_iff_pos.mpr (sq_pos_of_ne_zero hj₀)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hnum hden))

/-- Strict interior enclosure `0 < sl0L0Approx A_T η < l0Norm A_T`. -/
theorem sl0L0Approx_lt_l0Norm_of_pos {C : ℕ} {A_T : Fin C → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) :
    0 < sl0L0Approx A_T η ∧ sl0L0Approx A_T η < (l0Norm A_T : ℝ) :=
  ⟨sl0L0Approx_pos hη hV,
    sl0L0Approx_lt_l0Norm_of_ne_zero (two_le_of_unbiasedSampleVariance_pos hV).2 η⟩

/-- Degeneracy guard: when `unbiasedSampleVariance A_T = 0`, `sl0L0Approx A_T η = 0`. -/
theorem sl0L0Approx_eq_zero_of_unbiasedVariance_eq_zero {C : ℕ} {A_T : Fin C → ℝ}
    (hV : ProbabilityTheory.unbiasedSampleVariance A_T = 0) (η : ℝ) :
    sl0L0Approx A_T η = 0 := by rw [sl0L0Approx_eq_sum_one_sub_exp, hV]; simp

/-- Monotonicity in `η > 0` (`method.tex` line 55): smaller `η` yields closer (larger) SL0
approximation to `l0Norm A_T`. -/
theorem sl0L0Approx_anti_on_pos {C : ℕ} (A_T : Fin C → ℝ) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    sl0L0Approx A_T η₂ ≤ sl0L0Approx A_T η₁ := by
  set V : ℝ := ProbabilityTheory.unbiasedSampleVariance A_T
  rcases eq_or_lt_of_le (ProbabilityTheory.unbiasedSampleVariance_nonneg A_T) with hV0 | hVpos
  · rw [sl0L0Approx_eq_zero_of_unbiasedVariance_eq_zero hV0.symm,
      sl0L0Approx_eq_zero_of_unbiasedVariance_eq_zero hV0.symm]
  · rw [sl0L0Approx_eq_sum_one_sub_exp, sl0L0Approx_eq_sum_one_sub_exp]
    have hd1 : 0 < 2 * (η₁ * V) ^ 2 := by positivity
    have hmul : η₁ * V ≤ η₂ * V := mul_le_mul_of_nonneg_right hle hVpos.le
    have hsq : (η₁ * V) ^ 2 ≤ (η₂ * V) ^ 2 := by nlinarith [mul_pos hη₁ hVpos]
    have hdle : 2 * (η₁ * V) ^ 2 ≤ 2 * (η₂ * V) ^ 2 := by linarith
    refine Finset.sum_le_sum fun j _ ↦ sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hd1 hdle

/-- Strict antitonicity of `sl0L0Approx A_T` on `(0, ∞)` when `0 < unbiasedSampleVariance A_T`. -/
theorem sl0L0Approx_strictAnti_on_pos {C : ℕ} {A_T : Fin C → ℝ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hlt : η₁ < η₂) :
    sl0L0Approx A_T η₂ < sl0L0Approx A_T η₁ := by
  obtain ⟨_, hA⟩ := two_le_of_unbiasedSampleVariance_pos hV
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin C, A_T j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (funext hall)
  set V : ℝ := ProbabilityTheory.unbiasedSampleVariance A_T
  have hd1 : 0 < 2 * (η₁ * V) ^ 2 := by positivity
  have hmul : η₁ * V < η₂ * V := mul_lt_mul_of_pos_right hlt hV
  have hsq : (η₁ * V) ^ 2 < (η₂ * V) ^ 2 := by nlinarith [mul_pos hη₁ hV]
  have hdlt : 2 * (η₁ * V) ^ 2 < 2 * (η₂ * V) ^ 2 := by linarith
  rw [sl0L0Approx_eq_sum_one_sub_exp, sl0L0Approx_eq_sum_one_sub_exp]
  refine Finset.sum_lt_sum (fun j _ ↦ sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1)
    ⟨j₀, Finset.mem_univ j₀, sub_lt_sub_left (Real.exp_lt_exp.mpr ?_) 1⟩
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hd1 hdlt.le
  · rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hj₀) hd1 hdlt

/-- Exact SL0 convergence (`method.tex` line 55): `sl0L0Approx A_T η → l0Norm A_T` as `η → 0⁺`. -/
theorem tendsto_sl0L0Approx_nhdsWithin_zero {C : ℕ} {A_T : Fin C → ℝ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) :
    Tendsto (sl0L0Approx A_T) (𝓝[>] 0) (𝓝 (l0Norm A_T : ℝ)) := by
  have hfun : sl0L0Approx A_T = fun η ↦ ∑ j : Fin C, (1 - Real.exp
      (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2))) :=
    funext (sl0L0Approx_eq_sum_one_sub_exp A_T)
  rw [hfun, l0Norm_cast_eq_sum]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hj : A_T j = 0
  · simp [hj]
  · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
    set V : ℝ := ProbabilityTheory.unbiasedSampleVariance A_T
    set c : ℝ := (A_T j) ^ 2 / (2 * V ^ 2)
    have hc : 0 < c := div_pos (sq_pos_of_ne_zero hj) (by positivity)
    have hsq_tend : Tendsto (fun η : ℝ ↦ η ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_inf.mpr ⟨(continuous_pow 2).continuousWithinAt.tendsto.trans (by simp),
        tendsto_principal.mpr (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ sq_pos_of_pos hη)⟩
    have harg_tend : Tendsto (fun η : ℝ ↦ -c * (η ^ 2)⁻¹) (𝓝[>] 0) atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr
        (tendsto_inv_nhdsGT_zero.comp hsq_tend)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp harg_tend)
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ ?_)
    have hη0 : η ≠ 0 := ne_of_gt hη
    have hV0 : V ≠ 0 := hV.ne'
    have harg : -c * (η ^ 2)⁻¹ = -(A_T j ^ 2) / (2 * (η * V) ^ 2) := by
      dsimp only [c]; field_simp [hη0, hV0]
    exact congrArg (fun x ↦ 1 - Real.exp x) harg

/-- Exact SL0 regularization limit as `η → 0⁺`. -/
theorem tendsto_sl0PreselectorReg_nhdsWithin_zero {C : ℕ} (lam1 lam2 : ℝ)
    {w A_T : Fin C → ℝ} (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) :
    Tendsto (fun η ↦ sl0PreselectorReg lam1 lam2 η w A_T) (𝓝[>] 0)
      (𝓝 (preselectorReg lam1 lam2 w A_T)) := by
  have hfun : (fun η ↦ sl0PreselectorReg lam1 lam2 η w A_T) =
      fun η ↦ lam1 * (sl0L0Approx A_T η + lam2 * ∑ j : Fin C, w j * A_T j) :=
    funext fun η ↦ sl0PreselectorReg_def lam1 lam2 η w A_T
  rw [hfun, preselectorReg_def]
  exact ((tendsto_sl0L0Approx_nhdsWithin_zero hV).add tendsto_const_nhds).const_mul lam1

/-- Small-library guard: when `C ≤ 1`, `unbiasedSampleVariance` vanishes so `sl0L0Approx = 0`. -/
theorem sl0L0Approx_eq_zero_of_card_le_one {C : ℕ} (hC : C ≤ 1) (A_T : Fin C → ℝ) (η : ℝ) :
    sl0L0Approx A_T η = 0 := by
  have hsub : Subsingleton (Fin C) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa [Fintype.card_fin] using hC)
  exact sl0L0Approx_eq_zero_of_unbiasedVariance_eq_zero
    (ProbabilityTheory.unbiasedSampleVariance_of_subsingleton A_T) η

/-- Concrete degeneracy witness on `Fin 3`: constant `1` has `l0Norm = 3` but `sl0L0Approx = 0`. -/
theorem sl0L0Approx_const_one_finThree_eq_zero :
    let A_T : Fin 3 → ℝ := fun _ ↦ 1
    l0Norm A_T = 3 ∧ ProbabilityTheory.unbiasedSampleVariance A_T = 0 ∧
      ∀ η : ℝ, sl0L0Approx A_T η = 0 := by
  intro A_T
  have hl0 : l0Norm A_T = 3 := by classical rw [l0Norm_def]; simp [A_T]
  have hV : ProbabilityTheory.unbiasedSampleVariance A_T = 0 :=
    ProbabilityTheory.unbiasedSampleVariance_const (1 : ℝ)
  exact ⟨hl0, hV, sl0L0Approx_eq_zero_of_unbiasedVariance_eq_zero hV⟩

/-- Smoothness (`ContDiffOn`) of `η ↦ sl0L0Approx A_T η` on `{0}ᶜ` for every order `k`. -/
theorem contDiffOn_sl0L0Approx {C : ℕ} {A_T : Fin C → ℝ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (sl0L0Approx A_T) {0}ᶜ := by
  have hfun : sl0L0Approx A_T = fun η ↦ (C : ℝ) - ∑ j : Fin C,
      Real.exp (-((A_T j) ^ 2) / (2 * (η * ProbabilityTheory.unbiasedSampleVariance A_T) ^ 2)) :=
    funext (sl0L0Approx_def A_T)
  rw [hfun]
  refine contDiffOn_const.sub (ContDiffOn.sum fun j _ ↦ ContDiffOn.exp ?_)
  refine contDiffOn_const.div
    (contDiffOn_const.mul ((contDiffOn_id.mul contDiffOn_const).pow 2)) fun η hη ↦ ?_
  have hη0 : η ≠ 0 := hη; positivity

/-- Continuity of `η ↦ sl0L0Approx A_T η` on `{0}ᶜ` whenever `0 < unbiasedSampleVariance A_T`. -/
theorem continuousOn_sl0L0Approx {C : ℕ} {A_T : Fin C → ℝ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) :
    ContinuousOn (sl0L0Approx A_T) {0}ᶜ :=
  (contDiffOn_sl0L0Approx (k := 0) hV).continuousOn

/-- Smoothness (`ContDiffOn`) of `η ↦ sl0PreselectorReg lam1 lam2 η w A_T` on `{0}ᶜ`. -/
theorem contDiffOn_sl0PreselectorReg {C : ℕ} (lam1 lam2 : ℝ) {w A_T : Fin C → ℝ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance A_T) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun η ↦ sl0PreselectorReg lam1 lam2 η w A_T) {0}ᶜ := by
  have hfun : (fun η ↦ sl0PreselectorReg lam1 lam2 η w A_T) =
      fun η ↦ lam1 * (sl0L0Approx A_T η + lam2 * ∑ j : Fin C, w j * A_T j) :=
    funext fun η ↦ sl0PreselectorReg_def lam1 lam2 η w A_T
  rw [hfun]; exact contDiffOn_const.mul ((contDiffOn_sl0L0Approx hV).add contDiffOn_const)

end SL0Regularization

/-! ### 6. Multi-Task Objective (`eq:loss_mtl`) and Non-Vacuity Witness -/

section MultiTaskObjective

/-- General multi-task learning objective `MT supLoss (unsupLoss + regLoss)` (`eq:loss_mtl`). -/
@[expose] def multiTaskLoss (MT : ℝ → ℝ → ℝ) (supLoss unsupLoss regLoss : ℝ) : ℝ :=
  MT supLoss (unsupLoss + regLoss)
lemma multiTaskLoss_def (MT : ℝ → ℝ → ℝ) (supLoss unsupLoss regLoss : ℝ) :
    multiTaskLoss MT supLoss unsupLoss regLoss = MT supLoss (unsupLoss + regLoss) := rfl

/-- Weighted-sum specialization `w₁ * supLoss + w₂ * (unsupLoss + regLoss)`. -/
@[expose] def weightedMultiTaskLoss (w₁ w₂ supLoss unsupLoss regLoss : ℝ) : ℝ :=
  multiTaskLoss (fun a b ↦ w₁ * a + w₂ * b) supLoss unsupLoss regLoss
lemma weightedMultiTaskLoss_def (w₁ w₂ supLoss unsupLoss regLoss : ℝ) :
    weightedMultiTaskLoss w₁ w₂ supLoss unsupLoss regLoss =
      multiTaskLoss (fun a b ↦ w₁ * a + w₂ * b) supLoss unsupLoss regLoss := rfl
@[simp, grind =] lemma weightedMultiTaskLoss_eq (w₁ w₂ supLoss unsupLoss regLoss : ℝ) :
    weightedMultiTaskLoss w₁ w₂ supLoss unsupLoss regLoss =
      w₁ * supLoss + w₂ * (unsupLoss + regLoss) := rfl

/-- `weightedMultiTaskLoss` is nonnegative when weights and loss terms are nonnegative. -/
theorem weightedMultiTaskLoss_nonneg {w₁ w₂ supLoss unsupLoss regLoss : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsup : 0 ≤ supLoss) (hunsup : 0 ≤ unsupLoss)
    (hreg : 0 ≤ regLoss) :
    0 ≤ weightedMultiTaskLoss w₁ w₂ supLoss unsupLoss regLoss := by
  rw [weightedMultiTaskLoss_eq]
  exact add_nonneg (mul_nonneg hw₁ hsup) (mul_nonneg hw₂ (add_nonneg hunsup hreg))

/-- With strictly positive weights and nonnegative terms, `weightedMultiTaskLoss = 0` iff all
three loss terms vanish. -/
theorem weightedMultiTaskLoss_eq_zero_iff {w₁ w₂ supLoss unsupLoss regLoss : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsup : 0 ≤ supLoss) (hunsup : 0 ≤ unsupLoss)
    (hreg : 0 ≤ regLoss) :
    weightedMultiTaskLoss w₁ w₂ supLoss unsupLoss regLoss = 0 ↔
      supLoss = 0 ∧ unsupLoss = 0 ∧ regLoss = 0 := by
  rw [weightedMultiTaskLoss_eq,
    add_eq_zero_iff_of_nonneg (mul_nonneg hw₁.le hsup)
      (mul_nonneg hw₂.le (add_nonneg hunsup hreg)),
    mul_eq_zero, mul_eq_zero, or_iff_right hw₁.ne', or_iff_right hw₂.ne',
    add_eq_zero_iff_of_nonneg hunsup hreg]

private lemma hasDerivAt_sigmoid_deriv (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sigmoid y * (1 - Real.sigmoid y))
      (Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)) z := by
  have hs := Real.hasDerivAt_sigmoid z
  convert hs.mul (hs.const_sub (1 : ℝ)) using 1; ring

private lemma burgersWave_hasDerivAt_t (ν x t : ℝ) :
    HasDerivAt (fun s ↦ -2 * ν * Real.sigmoid (x + ν * s))
      (-2 * ν ^ 2 * (Real.sigmoid (x + ν * t) * (1 - Real.sigmoid (x + ν * t)))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x + ν * s) ν t :=
    (((hasDerivAt_id' t).const_mul ν).const_add x).congr_deriv (by ring)
  exact (((Real.hasDerivAt_sigmoid (x + ν * t)).comp t hlin).const_mul (-2 * ν)).congr_deriv
    (by ring)

private lemma burgersWave_deriv_x (ν x t : ℝ) :
    deriv (fun y ↦ -2 * ν * Real.sigmoid (y + ν * t)) x =
      -2 * ν * (Real.sigmoid (x + ν * t) * (1 - Real.sigmoid (x + ν * t))) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y + ν * t) 1 x := (hasDerivAt_id' x).add_const (ν * t)
  exact ((((Real.hasDerivAt_sigmoid (x + ν * t)).comp x hlin).const_mul
    (-2 * ν)).congr_deriv (by ring)).deriv

private lemma burgersWave_deriv_xx (ν x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ -2 * ν * Real.sigmoid (z + ν * t)) y) x =
      -2 * ν * (Real.sigmoid (x + ν * t) * (1 - Real.sigmoid (x + ν * t)) *
        (1 - 2 * Real.sigmoid (x + ν * t))) := by
  have hfun : (fun y ↦ deriv (fun z ↦ -2 * ν * Real.sigmoid (z + ν * t)) y) =
      fun y ↦ -2 * ν * (Real.sigmoid (y + ν * t) * (1 - Real.sigmoid (y + ν * t))) :=
    funext fun y ↦ burgersWave_deriv_x ν y t
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ y + ν * t) 1 x := (hasDerivAt_id' x).add_const (ν * t)
  exact ((((hasDerivAt_sigmoid_deriv (x + ν * t)).comp x hlin).const_mul
    (-2 * ν)).congr_deriv (by ring)).deriv

private lemma abs_sigmoid_mul_one_sub_le (s : ℝ) :
    |Real.sigmoid s * (1 - Real.sigmoid s)| ≤ 1 := by
  rw [abs_of_pos (mul_pos (Real.sigmoid_pos s) (sub_pos.mpr (Real.sigmoid_lt_one s)))]
  nlinarith [Real.sigmoid_pos s, Real.sigmoid_lt_one s]

private lemma abs_one_sub_two_sigmoid_le (s : ℝ) : |1 - 2 * Real.sigmoid s| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Real.sigmoid_lt_one s], by linarith [Real.sigmoid_pos s]⟩

/-- Intended-domain non-vacuity witness for Burgers' PDE (`ν = 0.01 / π` on `[-1, 1] × [0, 1]`)
with a Cole-Hopf traveling wave, `C = 3` candidates `[u, u_x, u_{xx}]`, and `σ = Real.sigmoid`. -/
theorem exists_nontrivial_burgersSolverPreselector_witness :
    ∃ (u : ℝ → ℝ → ℝ) (N_xi : (Fin 3 → ℝ) → ℝ)
      (Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → Fin 3 → ℝ)
      (x t : Fin 2 → ℝ) (uObs : Fin 2 → ℝ)
      (Phi : Matrix (Fin 2) (Fin 3) ℝ)
      (W : Matrix (Fin 3) (Fin 3) ℝ) (b w : Fin 3 → ℝ),
      SatisfiesDynamicalForm u N_xi Theta (Set.Icc (-1) 1) (Set.Icc 0 1) ∧
      (∀ i : Fin 2, x i ∈ Set.Icc (-1) 1 ∧ t i ∈ Set.Icc 0 1) ∧
      Phi = Matrix.of (fun i ↦ Theta u (x i) (t i)) ∧
      (∀ j : Fin 3, Phi 1 j ≠ 0) ∧
      let Z := candLinearRe Phi W b
      let A := candImportance Real.sigmoid Z
      let T := initThreshold (by norm_num : 0 < 3) (gateInitKappa .burgers) A
      let A_T := threshImportance T A
      0 < ProbabilityTheory.unbiasedSampleVariance A_T ∧
      l0Norm A_T = 3 ∧
      Tendsto (sl0L0Approx A_T) (𝓝[>] 0) (𝓝 (l0Norm A_T : ℝ)) ∧
      (∀ j : Fin 3, (3 : ℝ)⁻¹ < algFeatureImportance A T j) ∧
      realSupLoss u x t uObs = 0 ∧
      unsupLoss u N_xi Phi x t = 0 ∧
      weightedMultiTaskLoss 1 1 (realSupLoss u x t uObs) (unsupLoss u N_xi Phi x t)
        (preselectorReg 0 defaultLambda2 w A_T) = 0 ∧
      0 < weightedMultiTaskLoss 1 1 (realSupLoss u x t uObs) (unsupLoss u N_xi Phi x t)
        (sl0PreselectorReg 0.01 defaultLambda2 1 w A_T) := by
  let ν : ℝ := 0.01 / Real.pi
  have hν_pos : 0 < ν := div_pos (by norm_num) Real.pi_pos
  have hν_lt : ν < 0.01 := div_lt_self (by norm_num) (by linarith [Real.two_le_pi])
  let u : ℝ → ℝ → ℝ := fun a s ↦ -2 * ν * Real.sigmoid (a + ν * s)
  let N_xi : (Fin 3 → ℝ) → ℝ := fun c ↦ -c 0 * c 1 + ν * c 2
  let Theta : (ℝ → ℝ → ℝ) → ℝ → ℝ → Fin 3 → ℝ := fun v a s ↦
    ![v a s, deriv (fun y ↦ v y s) a, deriv (fun y ↦ deriv (fun z ↦ v z s) y) a]
  let x : Fin 2 → ℝ := ![0, 1 / 2]
  let t : Fin 2 → ℝ := ![0, 1 / 2]
  let uObs : Fin 2 → ℝ := fun i ↦ u (x i) (t i)
  let Phi : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i ↦ Theta u (x i) (t i)
  let W : Matrix (Fin 3) (Fin 3) ℝ := 1
  let b : Fin 3 → ℝ := ![0, 1, 2]
  let w : Fin 3 → ℝ := ![1, 1, 2]
  have hDyn : SatisfiesDynamicalForm u N_xi Theta (Set.Icc (-1) 1) (Set.Icc 0 1) := by
    intro a _ s _
    have ht := burgersWave_hasDerivAt_t ν a s
    refine ⟨ht.differentiableAt, ?_⟩
    rw [ht.deriv]; dsimp only [N_xi, Theta]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [burgersWave_deriv_x ν a s, burgersWave_deriv_xx ν a s]; dsimp only [u]; ring
  have hpts : ∀ i : Fin 2, x i ∈ Set.Icc (-1) 1 ∧ t i ∈ Set.Icc 0 1 := fun i ↦ by
    fin_cases i <;> simp [x, t]; norm_num
  have hPhi_ne : ∀ j : Fin 3, Phi 1 j ≠ 0 := by
    have hs1 : 0 < x 1 + ν * t 1 := by
      rw [show x 1 = 1 / 2 by simp [x], show t 1 = 1 / 2 by simp [t]]; positivity
    have hsig1 : 1 / 2 < Real.sigmoid (x 1 + ν * t 1) := by
      simpa [Real.sigmoid_zero] using Real.sigmoid_strictMono hs1
    have hsig_pos : 0 < Real.sigmoid (x 1 + ν * t 1) := Real.sigmoid_pos _
    have hsig_lt : Real.sigmoid (x 1 + ν * t 1) < 1 := Real.sigmoid_lt_one _
    have h12 : 1 - 2 * Real.sigmoid (x 1 + ν * t 1) ≠ 0 := by linarith
    intro j; fin_cases j
    · change u (x 1) (t 1) ≠ 0; dsimp only [u]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hν_pos.ne') hsig_pos.ne'
    · change deriv (fun y ↦ u y (t 1)) (x 1) ≠ 0; dsimp only [u]; rw [burgersWave_deriv_x]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hν_pos.ne')
        (mul_ne_zero hsig_pos.ne' (sub_ne_zero.mpr hsig_lt.ne'))
    · change deriv (fun y ↦ deriv (fun z ↦ u z (t 1)) y) (x 1) ≠ 0
      dsimp only [u]; rw [burgersWave_deriv_xx]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hν_pos.ne')
        (mul_ne_zero (mul_ne_zero hsig_pos.ne' (sub_ne_zero.mpr hsig_lt.ne')) h12)
  let Z := candLinearRe Phi W b
  let A := candImportance Real.sigmoid Z
  let T := initThreshold (by norm_num : 0 < 3) (gateInitKappa .burgers) A
  let A_T := threshImportance T A
  have hPhi_bound : ∀ i : Fin 2, ∀ j : Fin 3, |Phi i j| ≤ 0.02 := fun i j ↦ by
    have hsig0 := Real.sigmoid_pos (x i + ν * t i)
    have hsig1 := Real.sigmoid_lt_one (x i + ν * t i)
    fin_cases j
    · change |u (x i) (t i)| ≤ 0.02; dsimp only [u]
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos hν_pos,
        abs_of_pos hsig0]
      nlinarith
    · change |deriv (fun y ↦ u y (t i)) (x i)| ≤ 0.02; dsimp only [u]
      rw [burgersWave_deriv_x, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
        abs_of_pos hν_pos]
      nlinarith [abs_sigmoid_mul_one_sub_le (x i + ν * t i)]
    · change |deriv (fun y ↦ deriv (fun z ↦ u z (t i)) y) (x i)| ≤ 0.02; dsimp only [u]
      rw [burgersWave_deriv_xx, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos hν_pos]
      have hmul : |Real.sigmoid (x i + ν * t i) * (1 - Real.sigmoid (x i + ν * t i))| *
          |1 - 2 * Real.sigmoid (x i + ν * t i)| ≤ 1 :=
        (mul_le_mul_of_nonneg_right (abs_sigmoid_mul_one_sub_le _) (abs_nonneg _)).trans
          (by simpa only [one_mul] using abs_one_sub_two_sigmoid_le (x i + ν * t i))
      nlinarith
  have hZ01 : ∀ i : Fin 2, Z i 0 < Z i 1 := fun i ↦ by
    have hZ_eq : ∀ j : Fin 3, Z i j = Phi i j + b j := fun j ↦ by
      change ((Phi * (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j + b j) = Phi i j + b j
      rw [Matrix.mul_one]
    rw [hZ_eq 0, hZ_eq 1, show b 0 = 0 by simp [b], show b 1 = 1 by simp [b]]
    linarith [(abs_le.mp (hPhi_bound i 0)).2, (abs_le.mp (hPhi_bound i 1)).1]
  have hA01 : A 0 < A 1 := by
    change candImportance Real.sigmoid Z 0 < candImportance Real.sigmoid Z 1
    rw [candImportance_def, candImportance_def]
    refine div_lt_div_of_pos_right ?_ (by norm_num)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      Real.sigmoid_strictMono (hZ01 i)
  have hAT_pos : ∀ j : Fin 3, 0 < A_T j := fun j ↦
    threshImportance_initThreshold_pos (by norm_num) (by norm_num)
      (gateInitKappa_lt_one_aux .burgers) Real.sigmoid_pos Z j
  have hV_pos : 0 < ProbabilityTheory.unbiasedSampleVariance A_T := by
    have hAT01 : A_T 0 ≠ A_T 1 := by
      have h0 := initThreshold_lt_candImportance (by norm_num) (by norm_num)
        (gateInitKappa_lt_one_aux .burgers) Real.sigmoid_pos Z 0
      have h1 := initThreshold_lt_candImportance (by norm_num) (by norm_num)
        (gateInitKappa_lt_one_aux .burgers) Real.sigmoid_pos Z 1
      dsimp only [A_T]
      rw [threshImportance_def, threshImportance_def, max_eq_left (sub_pos.mpr h0).le,
        max_eq_left (sub_pos.mpr h1).le]
      linarith
    refine lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleVariance_nonneg A_T) fun h0 ↦ ?_
    exact hAT01 ((ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff (by norm_num) A_T).mp
      h0.symm 0 1)
  have hl0_eq : l0Norm A_T = 3 := by
    classical rw [l0Norm_def]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ A_T j ≠ 0) = Finset.univ := by
      ext j; simp [(hAT_pos j).ne']
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hsup0 : realSupLoss u x t uObs = 0 :=
    (realSupLoss_eq_zero_iff (by norm_num) u x t uObs).mpr fun _ ↦ rfl
  have hunsup0 : unsupLoss u N_xi Phi x t = 0 := by
    have hPhi_eq : Phi = fun i ↦ Theta u (x i) (t i) := rfl
    rw [hPhi_eq]
    exact unsupLoss_eq_zero_of_dynamicalForm hDyn (fun i ↦ (hpts i).1) (fun i ↦ (hpts i).2)
  have hreg_pos : 0 < sl0PreselectorReg 0.01 defaultLambda2 1 w A_T := by
    rw [sl0PreselectorReg_def]
    have hsl0 : 0 < sl0L0Approx A_T 1 := sl0L0Approx_pos one_ne_zero hV_pos
    have hsum_nn : 0 ≤ ∑ j : Fin 3, w j * A_T j := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by fin_cases j <;> norm_num [w]) (hAT_pos j).le
    have hlam2 : 0 ≤ defaultLambda2 := defaultLambda2_pos_aux.le
    positivity
  refine ⟨u, N_xi, Theta, x, t, uObs, Phi, W, b, w, hDyn, hpts, rfl, hPhi_ne,
    hV_pos, hl0_eq, tendsto_sl0L0Approx_nhdsWithin_zero hV_pos, ?_, hsup0, hunsup0, ?_, ?_⟩
  · exact fun j ↦ inv_card_lt_algFeatureImportance_initThreshold (by norm_num) (by norm_num)
      (gateInitKappa_lt_one_aux .burgers) Real.sigmoid_pos Z j
  · rw [weightedMultiTaskLoss_eq, hsup0, hunsup0, preselectorReg_def]; simp
  · rw [weightedMultiTaskLoss_eq, hsup0, hunsup0]; linarith

end MultiTaskObjective

end Papers.arxiv_2206_12901
