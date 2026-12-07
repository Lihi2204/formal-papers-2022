/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12945.Defs

import PaperLib.Analysis.ODE.Caratheodory

/-!
# Inverse Hölder Regularity, Autonomous Hartman–Grobman, and Nonuniform Dichotomy Corollaries

Higher regularity of the inverse linearization homeomorphism `G(t, ·)` and autonomous / nonuniform
corollaries for Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of homeomorphisms in the
Hartman-Grobman theorem and a conjecture on its sharpness"* (`arXiv:2201.12945`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2201_12945.IsNonuniformPerturbation`: standing hypotheses for a nonuniform
  exponential dichotomy `(K, α, ε)` with damped weights `μ(t) exp(-ε |t|)`, `r(t) exp(-ε |t|)`.
* `Papers.arxiv_2201_12945.picardG`, `Papers.arxiv_2201_12945.tendsto_picardG_dispG`:
  Picard successive approximations `g_m(t, (τ, ξ))` converging geometrically to `dispG`.
* `Papers.arxiv_2201_12945.theorem_2_1_nonuniform`,
  `Papers.arxiv_2201_12945.theorem_2_4_nonuniform`:
  global and local topological conjugacies under nonuniform exponential dichotomy.
* `Papers.arxiv_2201_12945.theorem_2_2_nonuniform_inverse_holder`,
  `Papers.arxiv_2201_12945.theorem_2_2_inverse_holder`,
  `Papers.arxiv_2201_12945.theorem_2_2_local_inverse_holder`: global and local Hölder continuity
  of the inverse conjugacy `conjG` (Theorem 2.11 Step 1–2).

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Theorem 2.11: `theorem_2_2_inverse_holder`, `theorem_2_2_local_inverse_holder`.
* Corollary 2.14: `theorem_2_1_nonuniform`, `theorem_2_4_nonuniform`,
  `theorem_2_2_nonuniform_inverse_holder`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2201_12945

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Op (n : ℕ) := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

section NonuniformLinearization

/-- Standing hypotheses in the nonuniform exponential dichotomy setting (Corollary 2.14). -/
def IsNonuniformPerturbation {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r μ : ℝ → ℝ) (K α ε θ M_μ : ℝ) : Prop :=
  Continuous A ∧ ODE.HasNonuniformExpDichotomy A P K α ε ∧ Continuous (Function.uncurry f) ∧
  LocallyIntegrable r volume ∧ (∀ t : ℝ, 0 ≤ r t) ∧ (∀ t : ℝ, 0 ≤ μ t) ∧
  (∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
    ‖f t x - f t y‖ ≤ r t * Real.exp (-ε * |t|) * ‖x - y‖) ∧
  (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖f t x‖ ≤ μ t * Real.exp (-ε * |t|)) ∧
  (∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) ∧
  (∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s)) ∧
  (∀ t : ℝ, ODE.expKernelOp α μ t ≤ M_μ) ∧ (∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) ∧ θ < K⁻¹

/-- Definitional unfolding of `IsNonuniformPerturbation`. -/
theorem isNonuniformPerturbation_def {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r μ : ℝ → ℝ) (K α ε θ M_μ : ℝ) : IsNonuniformPerturbation A P f r μ K α ε θ M_μ ↔
      Continuous A ∧ ODE.HasNonuniformExpDichotomy A P K α ε ∧ Continuous (Function.uncurry f) ∧
      LocallyIntegrable r volume ∧ (∀ t : ℝ, 0 ≤ r t) ∧ (∀ t : ℝ, 0 ≤ μ t) ∧
      (∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
        ‖f t x - f t y‖ ≤ r t * Real.exp (-ε * |t|) * ‖x - y‖) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖f t x‖ ≤ μ t * Real.exp (-ε * |t|)) ∧
      (∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) ∧
      (∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s)) ∧
      (∀ t : ℝ, ODE.expKernelOp α μ t ≤ M_μ) ∧ (∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) ∧ θ < K⁻¹ :=
  Iff.rfl

/-- Specialization of `IsGlobalPerturbation` to `IsNonuniformPerturbation` with `ε = 0`. -/
theorem IsGlobalPerturbation.toNonuniform {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ} (hG : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s)) :
    IsNonuniformPerturbation A P f r μ K α 0 θ M_μ := by
  rcases hG with ⟨hA, hD, hf_cont, hr_loc, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int, hμ_op, hr_op, hθ⟩
  refine ⟨hA, hD.toNonuniform, hf_cont, hr_loc, hr₀, hμ₀, ?_, ?_,
    hμ_int, hr_int, hμ_op, hr_op, hθ⟩
  · intro t x y; simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hf_lip t x y
  · intro t x; simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hf_bdd t x

/-- Exact Picard iterates `g_m(t, (τ, ξ))` for the Green fixed-point equation of `dispG`
(Lemma 3.2). -/
@[expose] def picardG {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  | 0, _, _, _ => 0
  | m + 1, t, τ, ξ =>
      ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + picardG A P f m s τ ξ)) t

@[simp] theorem picardG_zero {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : picardG A P f 0 t τ ξ = 0 := rfl

@[simp] theorem picardG_succ {n : ℕ}
    (A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℕ) (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : picardG A P f (m + 1) t τ ξ =
      ODE.nonautGreenOp A P (fun s ↦ f s (solY A s τ ξ + picardG A P f m s τ ξ)) t := rfl

private lemma locallyIntegrable_mul_exp_neg_abs {r : ℝ → ℝ}
    (hr_loc : LocallyIntegrable r volume) (ε : ℝ) :
    LocallyIntegrable (fun s : ℝ ↦ r s * Real.exp (-ε * |s|)) volume := by
  rw [show (fun s : ℝ ↦ r s * Real.exp (-ε * |s|)) = fun s ↦ Real.exp (-ε * |s|) • r s from
    funext fun s ↦ by rw [smul_eq_mul, mul_comm]]
  exact hr_loc.continuous_smul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
private lemma mul_lt_one_of_pos_of_lt_inv {K θ : ℝ} (hK : 0 < K) (hθ : θ < K⁻¹) : K * θ < 1 :=
  (mul_lt_mul_of_pos_left hθ hK).trans_eq (mul_inv_cancel₀ hK.ne')
private lemma solY_continuous_left {n : ℕ} {A : ℝ → Op n} (hA : Continuous A)
    (τ : ℝ) (ξ : Vec n) : Continuous (fun s : ℝ ↦ solY A s τ ξ) := by
  have hcont : Continuous (fun s : ℝ ↦ (TauCeti.linearPropagator A s τ) ξ) :=
    ((TauCeti.continuous_linearPropagator hA).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  simpa only [solY_def] using hcont
private lemma solY_continuous_right {n : ℕ} {A : ℝ → Op n} (s τ : ℝ) :
    Continuous (fun ξ : Vec n ↦ solY A s τ ξ) := by
  simpa only [solY_def] using (TauCeti.linearPropagator A s τ).continuous
private lemma solY_cocycle {n : ℕ} {A : ℝ → Op n} (hA : Continuous A)
    (s t₀ τ : ℝ) (ξ : Vec n) : solY A s τ ξ = solY A s t₀ (solY A t₀ τ ξ) := by
  simp only [solY_def, ← mul_apply_eq_comp,
    TauCeti.linearPropagator_mul_linearPropagator hA s t₀ τ]
private lemma picardG_cocycle {n : ℕ} {A P : ℝ → Op n} (hA : Continuous A)
    (f : ℝ → Vec n → Vec n) : ∀ (m : ℕ) (t t₀ τ : ℝ) (ξ : Vec n),
      picardG A P f m t τ ξ = picardG A P f m t t₀ (solY A t₀ τ ξ)
  | 0, _, _, _, _ => rfl
  | m + 1, t, t₀, τ, ξ => by
      simp only [picardG_succ]
      congr 1 with s
      rw [solY_cocycle hA s t₀ τ ξ, picardG_cocycle hA f m s t₀ τ ξ]
private lemma exp_nonuniform_mul_damped_eq {α ε : ℝ} (b : ℝ → ℝ) (t s : ℝ) :
    Real.exp (-α * |t - s| + ε * |s|) * (b s * Real.exp (-ε * |s|)) =
      Real.exp (-α * |t - s|) * b s := by
  rw [Real.exp_add, show Real.exp (-α * |t - s|) * Real.exp (ε * |s|) *
      (b s * Real.exp (-ε * |s|)) = Real.exp (-α * |t - s|) *
      (Real.exp (ε * |s|) * Real.exp (-ε * |s|)) * b s by ring,
    ← Real.exp_add, show ε * |s| + -ε * |s| = 0 by ring, Real.exp_zero, mul_one]
private lemma integrable_damped_kernel_of_expKernelOp {α ε : ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hb : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b s)) :
    Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * (b s * Real.exp (-ε * |s|))) := by
  simpa only [exp_nonuniform_mul_damped_eq] using hb
/-- Damped nonuniform exponential convolution integral reduces to `ODE.expKernelOp`. -/
lemma integral_damped_kernel_eq_expKernelOp {α ε : ℝ} (b : ℝ → ℝ) (t : ℝ) :
    (∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) * (b s * Real.exp (-ε * |s|))) =
      ODE.expKernelOp α b t := by
  rw [ODE.expKernelOp_def]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ exp_nonuniform_mul_damped_eq b t s)
private lemma norm_nonautGreenOp_bdd_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    {x : ℝ → Vec n} (hx : Continuous x) (t : ℝ) :
    ‖ODE.nonautGreenOp A P (fun s ↦ f s (x s)) t‖ ≤ K * M_μ := by
  rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, hμ_op, _, _⟩
  refine (ODE.norm_nonautGreenOp_le hA hD (hf_cont.comp (continuous_id.prodMk hx))
    (fun s ↦ hf_bdd s _) (integrable_damped_kernel_of_expKernelOp (hμ_int t))).trans ?_
  rw [integral_damped_kernel_eq_expKernelOp]
  exact mul_le_mul_of_nonneg_left (hμ_op t) hD.K_pos.le
private lemma norm_nonautGreenOp_lip_sub_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    {x₁ x₂ : ℝ → Vec n} (hx₁ : Continuous x₁) (hx₂ : Continuous x₂) {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ s : ℝ, ‖x₁ s - x₂ s‖ ≤ C) (t : ℝ) :
    ‖ODE.nonautGreenOp A P (fun s ↦ f s (x₁ s)) t -
      ODE.nonautGreenOp A P (fun s ↦ f s (x₂ s)) t‖ ≤ K * (C * θ) := by
  rcases hP with ⟨hA, hD, hf_cont, _, hr₀, _, hf_lip, hf_bdd, hμ_int, hr_int, _, hr_op, _⟩
  let φ₁ : ℝ → Vec n := fun s ↦ f s (x₁ s); let φ₂ : ℝ → Vec n := fun s ↦ f s (x₂ s)
  have hφ₁ : Continuous φ₁ := hf_cont.comp (continuous_id.prodMk hx₁)
  have hφ₂ : Continuous φ₂ := hf_cont.comp (continuous_id.prodMk hx₂)
  have hint₁ := ODE.integrable_nonautGreenKernel_apply hA hD hφ₁ (fun s ↦ hf_bdd s _) t
    (integrable_damped_kernel_of_expKernelOp (hμ_int t))
  have hint₂ := ODE.integrable_nonautGreenKernel_apply hA hD hφ₂ (fun s ↦ hf_bdd s _) t
    (integrable_damped_kernel_of_expKernelOp (hμ_int t))
  have hφ_diff (s : ℝ) : ‖(φ₁ - φ₂) s‖ ≤ (C * r s) * Real.exp (-ε * |s|) :=
    (hf_lip s _ _).trans ((mul_le_mul_of_nonneg_left (hdiff s)
      (mul_nonneg (hr₀ s) (Real.exp_nonneg _))).trans_eq (by ring))
  rw [← ODE.nonautGreenOp_sub hint₁ hint₂]
  refine (ODE.norm_nonautGreenOp_le hA hD (hφ₁.sub hφ₂) hφ_diff
    (integrable_damped_kernel_of_expKernelOp
      (((hr_int t).const_mul C).congr (Eventually.of_forall fun s ↦ by ring)))).trans ?_
  rw [integral_damped_kernel_eq_expKernelOp, ODE.expKernelOp_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr_op t) hC) hD.K_pos.le
private lemma continuous_nonautGreenOp_param {n : ℕ} {A P : ℝ → Op n} (hA : Continuous A)
    {K α ε : ℝ} (hD : ODE.HasNonuniformExpDichotomy A P K α ε) {Φ : Vec n → ℝ → Vec n}
    (hΦ_cont : ∀ s : ℝ, Continuous (fun y ↦ Φ y s)) (hΦ_cont_s : ∀ y : Vec n, Continuous (Φ y))
    {μ : ℝ → ℝ} (hΦ_le : ∀ y : Vec n, ∀ s : ℝ, ‖Φ y s‖ ≤ μ s * Real.exp (-ε * |s|))
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) (t : ℝ) :
    Continuous (fun y ↦ ODE.nonautGreenOp A P (Φ y) t) := by
  refine continuous_iff_seqContinuous.mpr fun y_seq y hy ↦ ?_
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun s : ℝ ↦ ODE.nonautGreenKernel A P t s (Φ (y_seq k) s)) volume := fun k ↦
    (ODE.integrable_nonautGreenKernel_apply hA hD (hΦ_cont_s (y_seq k))
      (fun s ↦ hΦ_le (y_seq k) s) t
      (integrable_damped_kernel_of_expKernelOp (hμ_int t))).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ s : ℝ,
      ‖ODE.nonautGreenKernel A P t s (Φ (y_seq k) s)‖ ≤ K * (Real.exp (-α * |t - s|) * μ s) :=
    fun k ↦ Eventually.of_forall fun s ↦ ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (ODE.norm_nonautGreenKernel_le hD t s) (hΦ_le (y_seq k) s) (norm_nonneg _)
        (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))).trans_eq
      (by rw [mul_assoc K, exp_nonuniform_mul_damped_eq])
  have hlim : ∀ᵐ s : ℝ, Tendsto (fun k : ℕ ↦ ODE.nonautGreenKernel A P t s (Φ (y_seq k) s))
      atTop (𝓝 (ODE.nonautGreenKernel A P t s (Φ y s))) := Eventually.of_forall fun s ↦
    (ODE.nonautGreenKernel A P t s).continuous.continuousAt.tendsto.comp
      ((hΦ_cont s).continuousAt.tendsto.comp hy)
  dsimp only [Function.comp_def, ODE.nonautGreenOp_def]
  exact tendsto_integral_of_dominated_convergence _ hmeas ((hμ_int t).const_mul K) hbound hlim
private lemma continuous_picardG {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ) :
    ∀ (m : ℕ) (τ : ℝ) (ξ : Vec n), Continuous (fun t : ℝ ↦ picardG A P f m t τ ξ)
  | 0, _, _ => continuous_const
  | m + 1, τ, ξ => by
    have ih := continuous_picardG hP m τ ξ
    rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _, _⟩
    exact continuous_iff_continuousAt.mpr fun t ↦ (ODE.hasDerivAt_nonautGreenOp hA hD
      (hf_cont.comp (continuous_id.prodMk ((solY_continuous_left hA τ ξ).add ih)))
      (fun s ↦ hf_bdd s _)
      (fun r' ↦ integrable_damped_kernel_of_expKernelOp (hμ_int r')) t).continuousAt
private lemma continuous_picardG_space {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ) :
    ∀ (m : ℕ) (t τ : ℝ), Continuous (fun ξ : Vec n ↦ picardG A P f m t τ ξ)
  | 0, _, _ => continuous_const
  | m + 1, t, τ => by
    have ih_space := continuous_picardG_space hP m; have ih_time := continuous_picardG hP m
    rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _, _⟩
    refine continuous_nonautGreenOp_param hA hD
      (fun s ↦ (hf_cont.comp (continuous_const.prodMk continuous_id)).comp
        ((solY_continuous_right s τ).add (ih_space s τ)))
      (fun ξ ↦ hf_cont.comp (continuous_id.prodMk
        ((solY_continuous_left hA τ ξ).add (ih_time τ ξ)))) (fun ξ s ↦ hf_bdd s _) hμ_int t
private lemma norm_picardG_succ_sub_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (τ : ℝ) (ξ : Vec n) : ∀ (m : ℕ) (t : ℝ),
      ‖picardG A P f (m + 1) t τ ξ - picardG A P f m t τ ξ‖ ≤ (K * θ) ^ m * (K * M_μ)
  | 0, t => by simpa only [picardG_succ, picardG_zero, add_zero, sub_zero, pow_zero, one_mul]
      using norm_nonautGreenOp_bdd_le hP (solY_continuous_left hP.1 τ ξ) t
  | m + 1, t => by
    have ih := norm_picardG_succ_sub_le hP τ ξ m
    refine (norm_nonautGreenOp_lip_sub_le hP
      ((solY_continuous_left hP.1 τ ξ).add (continuous_picardG hP (m + 1) τ ξ))
      ((solY_continuous_left hP.1 τ ξ).add (continuous_picardG hP m τ ξ))
      ((norm_nonneg _).trans (ih 0)) (fun s ↦ by
        simp only [Pi.add_apply, add_sub_add_left_eq_sub]; exact ih s) t).trans_eq
      (by rw [pow_succ]; ring)
private lemma geom_partial_sum_le {q C : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hC : 0 ≤ C) (m : ℕ) :
    (∑ k ∈ Finset.range m, q ^ k * C) ≤ C / (1 - q) := by
  rw [← Finset.sum_mul, geom_sum_eq (ne_of_lt hq₁),
    show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by rw [← neg_div_neg_eq]; ring_nf,
    div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq₁).le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq₀ m)) hC
private lemma norm_picardG_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (τ : ℝ) (ξ : Vec n) (m : ℕ) (t : ℝ) : ‖picardG A P f m t τ ξ‖ ≤ K * M_μ / (1 - K * θ) := by
  have hP' := hP; rcases hP' with ⟨_, hD, _, _, hr₀, hμ₀, _, _, _, _, hμ_op, hr_op, hθ⟩
  have hsum : ‖picardG A P f m t τ ξ‖ ≤ ∑ k ∈ Finset.range m, (K * θ) ^ k * (K * M_μ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        exact (norm_le_insert' _ _).trans (add_le_add ih (norm_picardG_succ_sub_le hP τ ξ m t))
  exact hsum.trans (geom_partial_sum_le
    (mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0)))
    (mul_lt_one_of_pos_of_lt_inv hD.K_pos hθ)
    (mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hμ₀) 0).trans (hμ_op 0))) m)

/-- Uniqueness of bounded continuous fixed points of the Green integral equation under
`IsNonuniformPerturbation`. -/
lemma unique_isGreenFixedPoint {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) {Z₁ Z₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hZ₁ : IsGreenFixedPoint A P f τ ξ Z₁) (hZ₂ : IsGreenFixedPoint A P f τ ξ Z₂) : Z₁ = Z₂ := by
  have hP' := hP; rcases hP' with ⟨hA, hD, _, _, hr₀, _, _, _, _, _, _, hr_op, hθ⟩
  rcases hZ₁ with ⟨hZ₁_cont, ⟨B₁, hB₁⟩, hZ₁_eq⟩; rcases hZ₂ with ⟨hZ₂_cont, ⟨B₂, hB₂⟩, hZ₂_eq⟩
  have hKθ_nn : 0 ≤ K * θ :=
    mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0))
  have h_iter (m : ℕ) (t : ℝ) : ‖Z₁ t - Z₂ t‖ ≤ (K * θ) ^ m * (|B₁| + |B₂|) := by
    induction m generalizing t with
    | zero =>
        rw [pow_zero, one_mul]
        exact (norm_sub_le _ _).trans
          ((add_le_add (hB₁ t) (hB₂ t)).trans (add_le_add (le_abs_self _) (le_abs_self _)))
    | succ m ih =>
        rw [hZ₁_eq t, hZ₂_eq t]
        refine (norm_nonautGreenOp_lip_sub_le hP
          ((solY_continuous_left hA τ ξ).add hZ₁_cont)
          ((solY_continuous_left hA τ ξ).add hZ₂_cont) (C := (K * θ) ^ m * (|B₁| + |B₂|))
          (mul_nonneg (pow_nonneg hKθ_nn m) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (fun s ↦ by simp only [Pi.add_apply, add_sub_add_left_eq_sub]; exact ih s) t).trans_eq
          (by rw [pow_succ]; ring)
  funext t; have htend : Tendsto (fun m : ℕ ↦ (K * θ) ^ m * (|B₁| + |B₂|)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hKθ_nn
      (mul_lt_one_of_pos_of_lt_inv hD.K_pos hθ)).mul_const (|B₁| + |B₂|)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (ge_of_tendsto htend (Eventually.of_forall fun m ↦ h_iter m t)) (norm_nonneg _)))
private lemma exists_isGreenFixedPoint_and_tendsto {n : ℕ} {A P : ℝ → Op n}
    {f : ℝ → Vec n → Vec n} {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ}
    (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ) (τ : ℝ) (ξ : Vec n) :
    IsGreenFixedPoint A P f τ ξ (fun t ↦ dispG A P f t τ ξ) ∧
      ∀ t : ℝ, Tendsto (fun m : ℕ ↦ picardG A P f m t τ ξ) atTop (𝓝 (dispG A P f t τ ξ)) := by
  classical
  have hP' := hP
  rcases hP' with ⟨hA, hD, _, _, hr₀, hμ₀, _, _, _, _, hμ_op, hr_op, hθ⟩
  have hKθ_nn : 0 ≤ K * θ :=
    mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0))
  have hKθ_lt : K * θ < 1 := mul_lt_one_of_pos_of_lt_inv hD.K_pos hθ; have hKM_nn : 0 ≤ K * M_μ :=
    mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hμ₀) 0).trans (hμ_op 0))
  let g_bcf (m : ℕ) : BoundedContinuousFunction ℝ (Vec n) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun s ↦ picardG A P f m s τ ξ)
      (continuous_picardG hP m τ ξ) (K * M_μ / (1 - K * θ)) (norm_picardG_le hP τ ξ m)
  have hcauchy : CauchySeq g_bcf := by
    refine cauchySeq_of_le_geometric (K * θ) (K * M_μ) hKθ_lt fun m ↦ ?_
    rw [BoundedContinuousFunction.dist_le (mul_nonneg hKM_nn (pow_nonneg hKθ_nn m))]
    intro s; rw [dist_comm, dist_eq_norm]
    exact (norm_picardG_succ_sub_le hP τ ξ m s).trans_eq (mul_comm _ _)
  obtain ⟨Z, hZ_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hZ_unif : TendstoUniformly (fun m ↦ ⇑(g_bcf m)) (⇑Z) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hZ_tendsto
  have hZ_fp : IsGreenFixedPoint A P f τ ξ (⇑Z) := by
    refine ⟨Z.continuous, ⟨‖Z‖, fun s ↦ Z.norm_coe_le_norm s⟩, fun s ↦ ?_⟩
    have hlim_rhs : Tendsto (fun m : ℕ ↦ picardG A P f (m + 1) s τ ξ) atTop
        (𝓝 (ODE.nonautGreenOp A P (fun u ↦ f u (solY A u τ ξ + Z u)) s)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ; have hKθ1_pos : 0 < K * θ + 1 := by linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_iff_dist_tendsto_zero.mp hZ_tendsto))
        (δ / (K * θ + 1)) (div_pos hδ hKθ1_pos)
      refine ⟨N, fun m hm ↦ ?_⟩; have hCm_lt : dist (g_bcf m) Z < δ / (K * θ + 1) := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg : 0 ≤ dist (g_bcf m) Z)]
          using hN m hm
      rw [picardG_succ, dist_eq_norm]; have hstep1 : ‖ODE.nonautGreenOp A P
          (fun u ↦ f u (solY A u τ ξ + picardG A P f m u τ ξ)) s -
          ODE.nonautGreenOp A P (fun u ↦ f u (solY A u τ ξ + Z u)) s‖ ≤
          (K * θ + 1) * dist (g_bcf m) Z := ((norm_nonautGreenOp_lip_sub_le hP
          ((solY_continuous_left hA τ ξ).add (continuous_picardG hP m τ ξ))
          ((solY_continuous_left hA τ ξ).add Z.continuous) dist_nonneg (fun u ↦ by
            rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, ← dist_eq_norm]
            exact (BoundedContinuousFunction.dist_coe_le_dist u :
              dist (g_bcf m u) (Z u) ≤ dist (g_bcf m) Z)) s)).trans
          (by nlinarith [show 0 ≤ dist (g_bcf m) Z from dist_nonneg])
      exact hstep1.trans_lt
        ((mul_lt_mul_of_pos_left hCm_lt hKθ1_pos).trans_eq (mul_div_cancel₀ δ hKθ1_pos.ne'))
    exact tendsto_nhds_unique ((hZ_unif.tendsto_at s).comp (tendsto_add_atTop_nat 1)) hlim_rhs
  have hex : ∃ W, IsGreenFixedPoint A P f τ ξ W := ⟨⇑Z, hZ_fp⟩
  have hdisp_eq : (fun t ↦ dispG A P f t τ ξ) = ⇑Z := by
    funext t; rw [dispG_def, dite_eq_left hex]
    exact congrFun (unique_isGreenFixedPoint hP τ ξ hex.choose_spec hZ_fp) t
  refine ⟨by rwa [hdisp_eq], fun t ↦ ?_⟩; rw [congrFun hdisp_eq t]
  simpa only [g_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
    hZ_unif.tendsto_at t

/-- Convergence of the Picard iterates `picardG A P f m t τ ξ → dispG A P f t τ ξ`
(Lemma 3.2). -/
theorem tendsto_picardG_dispG {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun m : ℕ ↦ picardG A P f m t τ ξ) atTop (𝓝 (dispG A P f t τ ξ)) :=
  (exists_isGreenFixedPoint_and_tendsto hP τ ξ).2 t

/-- The canonical Green displacement `t ↦ dispG A P f t τ ξ` satisfies `IsGreenFixedPoint`. -/
lemma isGreenFixedPoint_dispG {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    IsGreenFixedPoint A P f τ ξ (fun t ↦ dispG A P f t τ ξ) :=
  (exists_isGreenFixedPoint_and_tendsto hP τ ξ).1
private lemma norm_picardG_sub_dispG_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t τ : ℝ) (ξ : Vec n) (M₀ : ℕ) :
    ‖picardG A P f M₀ t τ ξ - dispG A P f t τ ξ‖ ≤ (K * θ) ^ M₀ * (K * M_μ / (1 - K * θ)) := by
  have hP' := hP; rcases hP' with ⟨_, hD, _, _, hr₀, hμ₀, _, _, _, _, hμ_op, hr_op, hθ⟩
  have hKθ_nn : 0 ≤ K * θ :=
    mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0))
  refine le_of_tendsto (tendsto_const_nhds.sub (tendsto_picardG_dispG hP t τ ξ)).norm
    (eventually_atTop.mpr ⟨M₀, fun k hk ↦ ?_⟩); obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsum : ‖picardG A P f M₀ t τ ξ - picardG A P f (M₀ + d) t τ ξ‖ ≤
      (K * θ) ^ M₀ * ∑ j ∈ Finset.range d, (K * θ) ^ j * (K * M_μ) := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ, mul_add, ← Nat.add_assoc]
        calc ‖picardG A P f M₀ t τ ξ - picardG A P f (M₀ + d + 1) t τ ξ‖
            ≤ ‖picardG A P f M₀ t τ ξ - picardG A P f (M₀ + d) t τ ξ‖ +
                ‖picardG A P f (M₀ + d) t τ ξ - picardG A P f (M₀ + d + 1) t τ ξ‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (K * θ) ^ M₀ * ∑ j ∈ Finset.range d, (K * θ) ^ j * (K * M_μ) +
                (K * θ) ^ (M₀ + d) * (K * M_μ) := by
              refine add_le_add (ih (Nat.le_add_right M₀ d)) ?_
              rw [norm_sub_rev]; exact norm_picardG_succ_sub_le hP τ ξ (M₀ + d) t
          _ = (K * θ) ^ M₀ * ∑ j ∈ Finset.range d, (K * θ) ^ j * (K * M_μ) +
                (K * θ) ^ M₀ * ((K * θ) ^ d * (K * M_μ)) := by rw [pow_add]; ring
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (geom_partial_sum_le hKθ_nn (mul_lt_one_of_pos_of_lt_inv hD.K_pos hθ)
      (mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hμ₀) 0).trans (hμ_op 0))) d)
    (pow_nonneg hKθ_nn _))
private lemma norm_dispG_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t τ : ℝ) (ξ : Vec n) : ‖dispG A P f t τ ξ‖ ≤ K * M_μ := by
  have hfp := isGreenFixedPoint_dispG hP τ ξ; have hfp_t := hfp.2.2 t; dsimp only at hfp_t
  rw [hfp_t]; exact norm_nonautGreenOp_bdd_le hP ((solY_continuous_left hP.1 τ ξ).add hfp.1) t
private lemma dispG_cocycle {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t t₀ τ : ℝ) (ξ : Vec n) : dispG A P f t τ ξ = dispG A P f t t₀ (solY A t₀ τ ξ) := by
  have h1 := isGreenFixedPoint_dispG hP τ ξ
  have h1_eq : ∀ s, dispG A P f s τ ξ =
      ODE.nonautGreenOp A P (fun u ↦ f u (solY A u τ ξ + dispG A P f u τ ξ)) s := h1.2.2
  exact congrFun (unique_isGreenFixedPoint hP t₀ (solY A t₀ τ ξ)
    ⟨h1.1, h1.2.1, fun s ↦ by rw [h1_eq s]; congr 1 with u; rw [solY_cocycle hP.1 u t₀ τ ξ]⟩
    (isGreenFixedPoint_dispG hP t₀ (solY A t₀ τ ξ))) t
private lemma hasDerivAt_dispG {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t₀ : ℝ) (ξ : Vec n) (t : ℝ) : HasDerivAt (fun s ↦ dispG A P f s t₀ ξ)
      (A t (dispG A P f t t₀ ξ) + f t (solY A t t₀ ξ + dispG A P f t t₀ ξ)) t := by
  have hfp := isGreenFixedPoint_dispG hP t₀ ξ
  rcases hP with ⟨hA, hD, hf_cont, _, _, _, _, hf_bdd, hμ_int, _, _, _, _⟩
  let φ : ℝ → Vec n := fun s ↦ f s (solY A s t₀ ξ + dispG A P f s t₀ ξ)
  have hφ_cont : Continuous φ :=
    hf_cont.comp (continuous_id.prodMk ((solY_continuous_left hA t₀ ξ).add hfp.1))
  have hfun : (fun s ↦ dispG A P f s t₀ ξ) = ODE.nonautGreenOp A P φ := funext hfp.2.2
  rw [hfun]; simpa only [← hfun, φ] using ODE.hasDerivAt_nonautGreenOp hA hD hφ_cont
    (fun s ↦ hf_bdd s _) (fun r' ↦ integrable_damped_kernel_of_expKernelOp (hμ_int r')) t
private lemma norm_dispH_le {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t τ : ℝ) (ξ : Vec n) :
    ‖dispH A P f (fun s ↦ r s * Real.exp (-ε * |s|)) t τ ξ‖ ≤ K * M_μ := by
  have hP' := hP; rcases hP' with ⟨hA, _, hf_cont, hr_loc, hr₀, _, hf_lip, _, _, _, _, _, _⟩
  rw [dispH_def, norm_neg]; exact norm_nonautGreenOp_bdd_le hP
    (ODE.continuous_nonautSemilinearSol hA hf_cont (locallyIntegrable_mul_exp_neg_abs hr_loc ε)
      (fun s ↦ mul_nonneg (hr₀ s) (Real.exp_nonneg _)) hf_lip τ ξ) t
private lemma hasDerivAt_dispH {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (t₀ : ℝ) (ξ : Vec n) (t : ℝ) :
    HasDerivAt (fun s ↦ dispH A P f (fun u ↦ r u * Real.exp (-ε * |u|)) s t₀ ξ)
      (A t (dispH A P f (fun u ↦ r u * Real.exp (-ε * |u|)) t t₀ ξ) -
        f t (solX A f (fun u ↦ r u * Real.exp (-ε * |u|)) t t₀ ξ)) t := by
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, hf_bdd, hμ_int, _, _, _, _⟩
  let r_tilde : ℝ → ℝ := fun s ↦ r s * Real.exp (-ε * |s|)
  let φ : ℝ → Vec n := fun s ↦ f s (solX A f r_tilde s t₀ ξ)
  have hφ_cont : Continuous φ := hf_cont.comp (continuous_id.prodMk
    (ODE.continuous_nonautSemilinearSol hA hf_cont (locallyIntegrable_mul_exp_neg_abs hr_loc ε)
      (fun s ↦ mul_nonneg (hr₀ s) (Real.exp_nonneg _)) hf_lip t₀ ξ))
  have hfun : (fun s ↦ dispH A P f r_tilde s t₀ ξ) = -ODE.nonautGreenOp A P φ :=
    funext fun s ↦ dispH_def A P f r_tilde s t₀ ξ
  rw [hfun]; refine (ODE.hasDerivAt_nonautGreenOp hA hD hφ_cont (fun s ↦ hf_bdd s _)
    (fun r' ↦ integrable_damped_kernel_of_expKernelOp (hμ_int r')) t).neg.congr_deriv ?_
  dsimp only [φ, r_tilde]; rw [dispH_def, map_neg, neg_add, sub_eq_add_neg]
private lemma exists_Icc_nhds_subset {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ a b : ℝ, a < t₀ ∧ t₀ < b ∧ Icc a b ⊆ I := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  refine ⟨t₀ - δ / 2, t₀ + δ / 2, by linarith, by linarith, fun s hs ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩

private lemma eqOn_solX_of_hasDerivAt_Icc {n : ℕ} {A : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r_tilde : ℝ → ℝ} (hA : Continuous A) (hf_cont : Continuous (Function.uncurry f))
    (hr_loc : LocallyIntegrable r_tilde volume) (hr₀ : ∀ s : ℝ, 0 ≤ r_tilde s)
    (hf_lip : ∀ s : ℝ, ∀ x y : Vec n, ‖f s x - f s y‖ ≤ r_tilde s * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x : ℝ → Vec n}
    (hx_deriv : ∀ s ∈ Icc a b, HasDerivAt x (A s (x s) + f s (x s)) s) :
    EqOn x (fun s ↦ solX A f r_tilde s t₀ (x t₀)) (Icc a b) := by
  let y : ℝ → Vec n := fun s ↦ solX A f r_tilde s t₀ (x t₀)
  have hy_deriv := ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t₀ (x t₀)
  have hy_init : y t₀ = x t₀ := ODE.nonautSemilinearSol_init A f r_tilde t₀ (x t₀)
  have hx_cont : ContinuousOn x (Icc a b) :=
    fun s hs ↦ (hx_deriv s hs).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (Icc a b) :=
    (ODE.continuous_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t₀ (x t₀)).continuousOn
  let k : ℝ → ℝ := fun s ↦ ‖A s‖ + r_tilde s; let u : ℝ → ℝ := fun s ↦ ‖x s - y s‖
  have hk_int : IntegrableOn k (Icc a b) :=
    (hA.norm.locallyIntegrable.add hr_loc).integrableOn_isCompact isCompact_Icc
  have hu_cont : ContinuousOn u (Icc a b) := (hx_cont.sub hy_cont).norm
  have hdiff_int : IntervalIntegrable
      (fun τ ↦ A τ (x τ - y τ) + (f τ (x τ) - f τ (y τ))) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc (ht₀.1.trans ht₀.2)
      ((hA.continuousOn.clm_apply (hx_cont.sub hy_cont)).add
        ((hf_cont.comp_continuousOn (continuousOn_id.prodMk hx_cont)).sub
          (hf_cont.comp_continuousOn (continuousOn_id.prodMk hy_cont))))
  have hderiv_sub : ∀ s ∈ Icc a b, HasDerivAt (fun τ ↦ x τ - y τ)
      (A s (x s - y s) + (f s (x s) - f s (y s))) s :=
    fun s hs ↦ ((hx_deriv s hs).sub (hy_deriv s)).congr_deriv (by rw [map_sub]; abel)
  have hku_int : IntegrableOn (fun τ ↦ k τ * u τ) (Icc a b) := by
    obtain ⟨M_u, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    refine (hk_int.mul_const (max M_u 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hu_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ'
    have h1 : ‖u τ‖ ≤ max M_u 0 := (hMu τ hτ').trans (le_max_left M_u 0)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (hr₀ τ)) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left h1 (add_nonneg (norm_nonneg _) (hr₀ τ))
  have h_norm_int_le {p q : ℝ} (hpq : p ≤ q) (hsub : Icc p q ⊆ Icc a b) :
      ‖∫ τ in p..q, (A τ (x τ - y τ) + (f τ (x τ) - f τ (y τ)))‖ ≤ ∫ τ in p..q, k τ * u τ :=
    (intervalIntegral.norm_integral_le_integral_norm hpq).trans
      (intervalIntegral.integral_mono_on hpq
        ((hdiff_int.mono_set (by rwa [uIcc_of_le hpq, uIcc_of_le (ht₀.1.trans ht₀.2)])).norm)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr (hku_int.mono_set hsub))
        fun τ _ ↦ ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
          (hf_lip τ _ _))).trans_eq (by dsimp only [k]; ring))
  have hk_nn : ∀ᵐ τ ∂volume.restrict (Icc a b), 0 ≤ k τ :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun τ _ ↦ add_nonneg (norm_nonneg _) (hr₀ τ))
  intro s hs; rcases le_total t₀ s with hts | hst
  · have hu_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hu_cont.mono (Icc_subset_Icc_left ht₀.1)) (hk_int.mono_set (Icc_subset_Icc_left ht₀.1))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1) hk_nn) (fun t ht ↦ by
        have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ hderiv_sub τ (hsub (by rwa [uIcc_of_le ht.1] at hτ)))
          (hdiff_int.mono_set (by rwa [uIcc_of_le ht.1, uIcc_of_le (ht₀.1.trans ht₀.2)]))
        rw [show x t₀ - y t₀ = 0 by rw [hy_init, sub_self], sub_zero] at hftc
        rw [zero_add]; dsimp only [u]; rw [← hftc]; exact h_norm_int_le ht.1 hsub) s ⟨hts, hs.2⟩
    rw [zero_mul] at hu_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu_le (norm_nonneg _)))
  · have hu_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
      (hu_cont.mono (Icc_subset_Icc_right ht₀.2)) (hk_int.mono_set (Icc_subset_Icc_right ht₀.2))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₀.2) hk_nn) (fun t ht ↦ by
        have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ hderiv_sub τ (hsub (by rwa [uIcc_of_le ht.2] at hτ)))
          (hdiff_int.mono_set (by rwa [uIcc_of_le ht.2, uIcc_of_le (ht₀.1.trans ht₀.2)]))
        rw [show x t₀ - y t₀ = 0 by rw [hy_init, sub_self], zero_sub] at hftc
        rw [zero_add]; dsimp only [u]; rw [← neg_eq_iff_eq_neg.mpr hftc, norm_neg]
        exact h_norm_int_le ht.2 hsub) s ⟨hs.1, hst⟩; rw [zero_mul] at hu_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu_le (norm_nonneg _)))
private lemma eqOn_solY_of_hasDerivAt_Icc {n : ℕ} {A : ℝ → Op n} (hA : Continuous A)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {y : ℝ → Vec n}
    (hy_deriv : ∀ s ∈ Icc a b, HasDerivAt y (A s (y s)) s) :
    EqOn y (fun s ↦ solY A s t₀ (y t₀)) (Icc a b) := by
  let f₀ : ℝ → Vec n → Vec n := fun _ _ ↦ 0
  have h1 := eqOn_solX_of_hasDerivAt_Icc (f := f₀) hA continuous_const
    (locallyIntegrable_const (0 : ℝ)) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp [f₀]) ht₀
    (fun s hs ↦ by simpa only [f₀, add_zero] using hy_deriv s hs)
  intro s hs; refine (h1 hs).trans ?_; dsimp only; rw [solX_def, solY_def]
  exact (ODE.eq_nonautSemilinearSol_of_hasDerivAt (f := f₀) hA continuous_const
    (locallyIntegrable_const (0 : ℝ)) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp [f₀]) (t₀ := t₀)
    (x₀ := y t₀) (x := fun τ ↦ TauCeti.linearPropagator A τ t₀ (y t₀))
    (by simp [TauCeti.linearPropagator_self hA t₀]) (fun τ ↦ by
      simpa only [f₀, add_zero] using TauCeti.hasDerivAt_linearPropagator_apply hA t₀ (y t₀) τ)
    s).symm

/-- **Global topological conjugacy under nonuniform exponential dichotomy** (Theorem 2.5
and Corollary 2.14). -/
theorem theorem_2_1_nonuniform {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ} (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ) :
    isTopConjugate (fun t x ↦ A t x + f t x) (fun t y ↦ A t y)
      (conjH A P f (fun s ↦ r s * Real.exp (-ε * |s|))) (conjG A P f) := by
  have hP' := hP; rcases hP' with
    ⟨hA, hD, hf_cont, hr_loc, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int, hr_int, hμ_op, hr_op, hθ⟩
  let r_tilde : ℝ → ℝ := fun s ↦ r s * Real.exp (-ε * |s|)
  have hr_tilde_loc := locallyIntegrable_mul_exp_neg_abs hr_loc ε
  have hr_tilde_nn : ∀ s : ℝ, 0 ≤ r_tilde s := fun s ↦ mul_nonneg (hr₀ s) (Real.exp_nonneg _)
  have hKθ_nn : 0 ≤ K * θ :=
    mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0))
  have hKθ_lt : K * θ < 1 := mul_lt_one_of_pos_of_lt_inv hD.K_pos hθ; have hKM_nn : 0 ≤ K * M_μ :=
    mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hμ₀) 0).trans (hμ_op 0))
  have hH_sol : ∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → Vec n,
      (∀ t ∈ I, HasDerivAt x (A t (x t) + f t (x t)) t) → ∀ t ∈ I,
      HasDerivAt (fun s ↦ conjH A P f r_tilde s (x s)) (A t (conjH A P f r_tilde t (x t))) t := by
    intro I hI x hx t₀ ht₀; obtain ⟨a, b, ha, hb, hsub⟩ := exists_Icc_nhds_subset hI ht₀
    have ht₀_mem : t₀ ∈ Icc a b := ⟨ha.le, hb.le⟩
    have hx_eq := eqOn_solX_of_hasDerivAt_Icc hA hf_cont hr_tilde_loc hr_tilde_nn hf_lip
      ht₀_mem (fun s hs ↦ hx s (hsub hs))
    let z : ℝ → Vec n := fun s ↦ solX A f r_tilde s t₀ (x t₀) + dispH A P f r_tilde s t₀ (x t₀)
    have hz_deriv : HasDerivAt z (A t₀ (z t₀)) t₀ :=
      ((ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_tilde_loc hr_tilde_nn hf_lip
        t₀ (x t₀) t₀).add (hasDerivAt_dispH hP t₀ (x t₀) t₀)).congr_deriv (by
          dsimp only [z, r_tilde]
          rw [dispH_def, solX_def, ODE.nonautSemilinearSol_init, map_add, map_neg]; abel)
    have hev : (fun s ↦ conjH A P f r_tilde s (x s)) =ᶠ[𝓝 t₀] z := by
      filter_upwards [Icc_mem_nhds ha hb] with s hs
      have hfun_eq : (fun u ↦ f u (solX A f r_tilde u s (solX A f r_tilde s t₀ (x t₀)))) =
          fun u ↦ f u (solX A f r_tilde u t₀ (x t₀)) := funext fun u ↦ by
        rw [solX_def, solX_def, solX_def,
          ODE.nonautSemilinearSol_comp hA hf_cont hr_tilde_loc hr_tilde_nn hf_lip]
      dsimp only [z]; rw [conjH_def, hx_eq hs, dispH_def, dispH_def, hfun_eq]
    have hx₀_eq : x t₀ = solX A f r_tilde t₀ t₀ (x t₀) := hx_eq ht₀_mem
    have hz_t₀ : z t₀ = conjH A P f r_tilde t₀ (x t₀) := by
      dsimp only [z]; rw [conjH_def, ← hx₀_eq]
    exact (hz_deriv.congr_of_eventuallyEq hev).congr_deriv (by rw [hz_t₀])
  have hG_sol : ∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → Vec n, (∀ t ∈ I, HasDerivAt y (A t (y t)) t) →
      ∀ t ∈ I, HasDerivAt (fun s ↦ conjG A P f s (y s))
        (A t (conjG A P f t (y t)) + f t (conjG A P f t (y t))) t := by
    intro I hI y hy t₀ ht₀; obtain ⟨a, b, ha, hb, hsub⟩ := exists_Icc_nhds_subset hI ht₀
    have ht₀_mem : t₀ ∈ Icc a b := ⟨ha.le, hb.le⟩
    have hy_eq := eqOn_solY_of_hasDerivAt_Icc hA ht₀_mem (fun s hs ↦ hy s (hsub hs))
    let w : ℝ → Vec n := fun s ↦ solY A s t₀ (y t₀) + dispG A P f s t₀ (y t₀)
    have hw_deriv : HasDerivAt w (A t₀ (w t₀) + f t₀ (w t₀)) t₀ := by
      have hd1 : HasDerivAt (fun s ↦ solY A s t₀ (y t₀)) (A t₀ (solY A t₀ t₀ (y t₀))) t₀ := by
        simpa only [solY_def] using TauCeti.hasDerivAt_linearPropagator_apply hA t₀ (y t₀) t₀
      exact (hd1.add (hasDerivAt_dispG hP t₀ (y t₀) t₀)).congr_deriv
        (by dsimp only [w]; rw [map_add]; abel)
    have hev : (fun s ↦ conjG A P f s (y s)) =ᶠ[𝓝 t₀] w := by
      filter_upwards [Icc_mem_nhds ha hb] with s hs
      dsimp only [w]; rw [conjG_def, hy_eq hs, dispG_cocycle hP s s t₀ (y t₀)]
    have h0 : y t₀ = solY A t₀ t₀ (y t₀) := hy_eq ht₀_mem
    have hw_t₀ : w t₀ = conjG A P f t₀ (y t₀) := by dsimp only [w]; rw [conjG_def, ← h0]
    exact (hw_deriv.congr_of_eventuallyEq hev).congr_deriv (by rw [hw_t₀])
  have hHG : ∀ (t₀ : ℝ) (y₀ : Vec n), conjH A P f r_tilde t₀ (conjG A P f t₀ y₀) = y₀ := by
    intro t₀ y₀; let y : ℝ → Vec n := fun s ↦ solY A s t₀ y₀
    have hy : ∀ s : ℝ, HasDerivAt y (A s (y s)) s := fun s ↦ by
      simpa only [y, solY_def] using TauCeti.hasDerivAt_linearPropagator_apply hA t₀ y₀ s
    let x : ℝ → Vec n := fun s ↦ conjG A P f s (y s)
    let y_bar : ℝ → Vec n := fun s ↦ conjH A P f r_tilde s (x s)
    have hJ_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ y_bar u - y u) (A s (y_bar s - y s)) s :=
      fun s ↦ ((hH_sol univ isOpen_univ x
        (fun u _ ↦ hG_sol univ isOpen_univ y (fun v _ ↦ hy v) u (mem_univ u))
        s (mem_univ s)).sub (hy s)).congr_deriv (by rw [map_sub])
    have hJ_bdd : ∀ s : ℝ, ‖y_bar s - y s‖ ≤ 2 * (K * M_μ) := fun s ↦ by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (y_bar s) (x s) (y s)
      rw [show y_bar s - x s = dispH A P f r_tilde s s (x s) by
            simp only [y_bar, conjH_def, add_sub_cancel_left],
          show x s - y s = dispG A P f s s (y s) by
            simp only [x, conjG_def, add_sub_cancel_left]] at h1
      linarith [norm_dispH_le hP s s (x s), norm_dispG_le hP s s (y s)]
    have heq := sub_eq_zero.mp
      (ODE.eq_zero_of_hasNonuniformExpDichotomy_of_bdd hA hD hJ_deriv ⟨_, hJ_bdd⟩ t₀)
    have hy₀ : y t₀ = y₀ := by simp [y, solY_def, TauCeti.linearPropagator_self hA t₀]
    simpa only [y_bar, x, hy₀] using heq
  have hGH : ∀ (t₀ : ℝ) (x₀ : Vec n), conjG A P f t₀ (conjH A P f r_tilde t₀ x₀) = x₀ := by
    intro t₀ x₀; let x : ℝ → Vec n := fun s ↦ solX A f r_tilde s t₀ x₀
    have hx := ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_tilde_loc hr_tilde_nn hf_lip t₀ x₀
    have hx₀ : x t₀ = x₀ := ODE.nonautSemilinearSol_init A f r_tilde t₀ x₀
    let y : ℝ → Vec n := fun s ↦ conjH A P f r_tilde s (x s)
    let x_bar : ℝ → Vec n := fun s ↦ conjG A P f s (y s)
    let Z : ℝ → Vec n := fun s ↦ x_bar s - x s
    have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (A s (Z s) + (f s (x s + Z s) - f s (x s))) s :=
      fun s ↦ ((hG_sol univ isOpen_univ y
        (fun u _ ↦ hH_sol univ isOpen_univ x (fun v _ ↦ hx v) u (mem_univ u))
        s (mem_univ s)).sub (hx s)).congr_deriv
        (by dsimp only [Z]; rw [add_sub_cancel, map_sub]; abel)
    have hZ_bdd : ∀ s : ℝ, ‖Z s‖ ≤ 2 * (K * M_μ) := fun s ↦ by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (x_bar s) (y s) (x s)
      rw [show x_bar s - y s = dispG A P f s s (y s) by
            simp only [x_bar, conjG_def, add_sub_cancel_left],
          show y s - x s = dispH A P f r_tilde s s (x s) by
            simp only [y, conjH_def, add_sub_cancel_left]] at h1
      dsimp only [Z]; linarith [norm_dispG_le hP s s (y s), norm_dispH_le hP s s (x s)]
    let B : ℝ := 2 * (K * M_μ)
    have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx s).continuousAt
    have hZ_cont : Continuous Z :=
      continuous_iff_continuousAt.mpr fun s ↦ (hZ_deriv s).continuousAt
    let ψ : ℝ → Vec n := fun s ↦ f s (x s + Z s) - f s (x s); have hψ_cont : Continuous ψ :=
      (hf_cont.comp (continuous_id.prodMk (hx_cont.add hZ_cont))).sub
        (hf_cont.comp (continuous_id.prodMk hx_cont))
    have hψ_bound (C : ℝ) (hZC : ∀ u : ℝ, ‖Z u‖ ≤ C) (u : ℝ) :
        ‖ψ u‖ ≤ (C * r u) * Real.exp (-ε * |u|) := by
      have h1 : ‖ψ u‖ ≤ r u * Real.exp (-ε * |u|) * ‖Z u‖ := by
        dsimp only [ψ]; simpa only [add_sub_cancel_left] using hf_lip u (x u + Z u) (x u)
      exact (h1.trans (mul_le_mul_of_nonneg_left (hZC u)
        (mul_nonneg (hr₀ u) (Real.exp_nonneg _)))).trans_eq (by ring)
    have hZ_green (s : ℝ) : Z s = ODE.nonautGreenOp A P ψ s :=
      ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd hA hD hψ_cont (hψ_bound B hZ_bdd)
        (fun r' ↦ integrable_damped_kernel_of_expKernelOp
          (((hr_int r').const_mul B).congr (Eventually.of_forall fun u ↦ by ring))) (fun r' ↦ by
          rw [integral_damped_kernel_eq_expKernelOp, ODE.expKernelOp_const_mul]
          exact mul_le_mul_of_nonneg_left (hr_op r') ((norm_nonneg _).trans (hZ_bdd 0)))
        hZ_deriv ⟨B, hZ_bdd⟩ s
    have hZ_iter (m : ℕ) (s : ℝ) : ‖Z s‖ ≤ (K * θ) ^ m * B := by
      induction m generalizing s with
      | zero => rw [pow_zero, one_mul]; exact hZ_bdd s
      | succ m ih =>
          let C_m : ℝ := (K * θ) ^ m * B; rw [hZ_green s]
          refine (ODE.norm_nonautGreenOp_le hA hD hψ_cont (hψ_bound C_m ih)
            (integrable_damped_kernel_of_expKernelOp
              (((hr_int s).const_mul C_m).congr (Eventually.of_forall fun u ↦ by ring)))).trans ?_
          rw [integral_damped_kernel_eq_expKernelOp, ODE.expKernelOp_const_mul]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hr_op s) (by positivity)) hD.K_pos.le).trans_eq
            (by dsimp only [C_m]; rw [pow_succ]; ring)
    have htend : Tendsto (fun m : ℕ ↦ (K * θ) ^ m * B) atTop (𝓝 0) := by simpa only [zero_mul]
      using (tendsto_pow_atTop_nhds_zero_of_lt_one hKθ_nn hKθ_lt).mul_const B
    have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (ge_of_tendsto htend (Eventually.of_forall fun m ↦ hZ_iter m t₀)) (norm_nonneg _)))
    simpa only [x_bar, y, hx₀] using heq
  have hH_cont : ∀ t : ℝ, Continuous (conjH A P f r_tilde t) := by
    intro t; have hfun : dispH A P f r_tilde t t =
        fun x ↦ -ODE.nonautGreenOp A P (fun s ↦ f s (solX A f r_tilde s t x)) t :=
      funext fun x ↦ dispH_def A P f r_tilde t t x; refine continuous_id.add ?_; rw [hfun]
    refine (continuous_nonautGreenOp_param hA hD (fun s ↦ ?_)
      (fun x ↦ hf_cont.comp (continuous_id.prodMk
        (ODE.continuous_nonautSemilinearSol hA hf_cont hr_tilde_loc hr_tilde_nn hf_lip t x)))
      (fun x s ↦ hf_bdd s _) hμ_int t).neg
    have hsol_cont : Continuous (fun x : Vec n ↦ solX A f r_tilde s t x) := by
      refine continuous_iff_seqContinuous.mpr fun x_seq x hx ↦ ?_
      rw [Metric.tendsto_nhds]; intro η hη
      let C_s : ℝ := Real.exp |∫ u in t..s, (‖A u‖ + r_tilde u)|
      have hCs_pos : 0 < C_s := Real.exp_pos _
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx) (η / C_s) (by positivity)
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      dsimp only [Function.comp_def]; rw [dist_eq_norm, solX_def, solX_def]
      exact ((ODE.norm_nonautSemilinearSol_sub_le hA hf_cont hr_tilde_loc hr_tilde_nn hf_lip
        s t (x_seq k) x).trans_lt
        (mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using hN k hk) hCs_pos)).trans_eq
        (div_mul_cancel₀ η hCs_pos.ne')
    exact (hf_cont.comp (continuous_const.prodMk continuous_id)).comp hsol_cont
  have hG_cont : ∀ t : ℝ, Continuous (conjG A P f t) := by
    intro t; refine continuous_id.add (continuous_iff_seqContinuous.mpr fun y_seq y hy ↦ ?_)
    rw [Metric.tendsto_nhds]; intro η hη
    have htend_err : Tendsto (fun m : ℕ ↦ (K * θ) ^ m * (K * M_μ / (1 - K * θ))) atTop (𝓝 0) :=
      by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hKθ_nn hKθ_lt).mul_const (K * M_μ / (1 - K * θ))
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend_err) (η / 3) (by positivity)
    have hM₀_lt : (K * θ) ^ M₀ * (K * M_μ / (1 - K * θ)) < η / 3 := by
      have hnn : 0 ≤ (K * θ) ^ M₀ * (K * M_μ / (1 - K * θ)) :=
        mul_nonneg (pow_nonneg hKθ_nn _) (div_nonneg hKM_nn (sub_pos.mpr hKθ_lt).le)
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hM₀ M₀ le_rfl
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      ((continuous_picardG_space hP M₀ t t).continuousAt.tendsto.comp hy)) (η / 3) (by positivity)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    dsimp only [Function.comp_def]; rw [dist_eq_norm]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      (dispG A P f t t (y_seq k)) (picardG A P f M₀ t t (y_seq k)) (dispG A P f t t y)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (picardG A P f M₀ t t (y_seq k)) (picardG A P f M₀ t t y) (dispG A P f t t y)
    have hb1 : ‖dispG A P f t t (y_seq k) - picardG A P f M₀ t t (y_seq k)‖ < η / 3 := by
      rw [norm_sub_rev]; exact (norm_picardG_sub_dispG_le hP t t (y_seq k) M₀).trans_lt hM₀_lt
    have hb2 : ‖picardG A P f M₀ t t (y_seq k) - picardG A P f M₀ t t y‖ < η / 3 := by
      simpa only [Function.comp_def, dist_eq_norm] using hN k hk
    have hb3 : ‖picardG A P f M₀ t t y - dispG A P f t t y‖ < η / 3 :=
      (norm_picardG_sub_dispG_le hP t t y M₀).trans_lt hM₀_lt; linarith
  rw [isTopConjugate_iff, ODE.isNonautonomousTopologicalConjugacy_iff]
  refine ⟨fun t ↦ ⟨hH_cont t, hG_cont t, hGH t, hHG t⟩,
    ⟨K * M_μ, K * M_μ, fun t x ↦ ?_, fun t y ↦ ?_⟩, hH_sol, hG_sol⟩
  · simpa only [conjH_def, add_sub_cancel_left] using norm_dispH_le hP t t x
  · simpa only [conjG_def, add_sub_cancel_left] using norm_dispG_le hP t t y

/-- **Local topological conjugacy on `Metric.closedBall 0 δ` under nonuniform exponential
dichotomy** via radial ball extension `ODE.radialBallExtend δ f` (Theorem 2.7
and Corollary 2.14). -/
theorem theorem_2_4_nonuniform {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ} {K α ε θ : ℝ}
    (hA : Continuous A) (hD : ODE.HasNonuniformExpDichotomy A P K α ε)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Metric.closedBall 0 δ))
    (hf₀ : ∀ t : ℝ, f t 0 = 0) (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖f t x - f t y‖ ≤ 2 * r t * Real.exp (-ε * |t|) * ‖x - y‖)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hr_op : ∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) (hθ : 2 * θ < K⁻¹) :
    isLocalTopConjugate δ (fun t x ↦ A t x + f t x) (fun t y ↦ A t y)
      (conjH A P (ODE.radialBallExtend δ f) (fun s ↦ 2 * (r s * Real.exp (-ε * |s|))))
      (conjG A P (ODE.radialBallExtend δ f)) := by
  let f_ext := ODE.radialBallExtend δ f
  let r_tilde : ℝ → ℝ := fun t ↦ 2 * r t * Real.exp (-ε * |t|)
  have hr_tilde₀ : ∀ t : ℝ, 0 ≤ r_tilde t :=
    fun t ↦ mul_nonneg (mul_nonneg zero_le_two (hr₀ t)) (Real.exp_nonneg _)
  have hP_ext : IsNonuniformPerturbation A P f_ext (fun t ↦ 2 * r t) (fun t ↦ 2 * r t * δ)
      K α ε (2 * θ) (2 * θ * δ) := by
    refine ⟨hA, hD, ODE.continuous_radialBallExtend hδ.le hf_cont, hr_loc.smul (2 : ℝ),
      fun t ↦ mul_nonneg zero_le_two (hr₀ t),
      fun t ↦ mul_nonneg (mul_nonneg zero_le_two (hr₀ t)) hδ.le,
      fun t x y ↦ ?_, fun t x ↦ ?_,
      fun t ↦ ((hr_int t).mul_const (2 * δ)).congr (Eventually.of_forall fun s ↦ by ring),
      fun t ↦ ((hr_int t).const_mul 2).congr (Eventually.of_forall fun s ↦ by ring),
      fun t ↦ ?_, fun t ↦ ?_, hθ⟩
    · exact ODE.norm_radialBallExtend_sub_le_of_inner hδ.le hr_tilde₀ hf_lip t x y
    · exact (ODE.norm_radialBallExtend_le_of_zero hδ.le hr_tilde₀ hf₀ hf_lip t x).trans_eq
        (by dsimp only [r_tilde]; ring)
    · rw [show (fun s : ℝ ↦ 2 * r s * δ) = fun s ↦ (2 * δ) * r s from funext fun s ↦ by ring,
        ODE.expKernelOp_const_mul]
      exact (mul_le_mul_of_nonneg_left (hr_op t) (by linarith)).trans_eq (by ring)
    · rw [ODE.expKernelOp_const_mul]; exact mul_le_mul_of_nonneg_left (hr_op t) zero_le_two
  have hglob :=
    (isTopConjugate_iff.mp (theorem_2_1_nonuniform hP_ext)).toLocal (Metric.closedBall 0 δ)
  rw [show (fun s : ℝ ↦ 2 * r s * Real.exp (-ε * |s|)) = fun s ↦ 2 * (r s * Real.exp (-ε * |s|))
    from funext fun s ↦ by ring] at hglob
  rw [ODE.isLocalNonautonomousTopologicalConjugacy_iff] at hglob
  rw [isLocalTopConjugate_iff, ODE.isLocalNonautonomousTopologicalConjugacy_iff]
  refine ⟨hglob.1, hglob.2.1, fun I hI x hx ↦ ?_, fun I hI y hy t ht ↦ ?_⟩
  · refine hglob.2.2.1 I hI x fun t ht ↦ ⟨(hx t ht).1, ?_⟩; dsimp only [f_ext]
    rw [ODE.radialBallExtend_of_norm_le f
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hx t ht).1)]
    exact (hx t ht).2
  · have hd := hglob.2.2.2 I hI y hy t ht; dsimp only [f_ext] at hd
    rwa [ODE.radialBallExtend_of_norm_le f
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hy t ht).1)] at hd
end NonuniformLinearization

section InverseHolderRegularity
private lemma norm_solY_sub_le {n : ℕ} {A : ℝ → Op n} (hA : Continuous A) {M : ℝ}
    (hM : ∀ t : ℝ, ‖A t‖ ≤ M) (s t : ℝ) (ξ ξ_bar : Vec n) :
    ‖solY A s t ξ - solY A s t ξ_bar‖ ≤ ‖ξ - ξ_bar‖ * Real.exp (M * |s - t|) := by
  let f₀ : ℝ → Vec n → Vec n := fun _ _ ↦ 0
  have heq (z : Vec n) : solY A s t z = ODE.nonautSemilinearSol A f₀ (fun _ ↦ 0) s t z := by
    rw [solY_def]; exact ODE.eq_nonautSemilinearSol_of_hasDerivAt hA continuous_const
      (locallyIntegrable_const (0 : ℝ)) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp [f₀]) (t₀ := t)
      (x₀ := z) (x := fun τ ↦ TauCeti.linearPropagator A τ t z)
      (by simp [TauCeti.linearPropagator_self hA t]) (fun τ ↦ by
        simpa only [f₀, add_zero] using TauCeti.hasDerivAt_linearPropagator_apply hA t z τ) s
  rw [heq ξ, heq ξ_bar]; refine (ODE.norm_nonautSemilinearSol_sub_le hA continuous_const
    (locallyIntegrable_const (0 : ℝ)) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp [f₀]) s t ξ
    ξ_bar).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  simp only [add_zero]
  have hint_bound {p q : ℝ} (hpq : p ≤ q) : (∫ u in p..q, ‖A u‖) ≤ M * (q - p) :=
    (intervalIntegral.integral_mono_on hpq (hA.norm.intervalIntegrable p q)
      intervalIntegrable_const fun u _ ↦ hM u).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hts fun _ _ ↦ norm_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr hts)]; exact hint_bound hts
  · rw [intervalIntegral.integral_symm s t, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _),
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact hint_bound hst
private lemma exists_holder_params {K α M C_μ C_r θ : ℝ} (hK : 0 < K) (hα : 0 < α) (hM : 0 < M)
    (hCμ : 0 ≤ C_μ) {r : ℝ → ℝ} (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hr_op : ∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) (hθ : θ < K⁻¹)
    (hr_unit : ∀ t : ℝ, (∫ s in t..(t + 1), r s) ≤ C_r) :
    ∃ (β lam : ℝ), 0 < β ∧ β < 1 ∧ β ≤ α / (M + C_μ + |M - α| + α) ∧
      β ≤ (M + C_μ) / (M + C_μ + |M - α| + α) ∧ M * β ≤ α / 2 ∧ 1 ≤ lam ∧
      ∀ t : ℝ, 8 * K * C_μ / (1 - Real.exp (-α)) + K * θ +
        lam * (K * ODE.expKernelOp (α - M * β) r t) ≤ lam := by
  have hKθ_nn : 0 ≤ K * θ :=
    mul_nonneg hK.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0))
  have hKθ_lt : K * θ < 1 := mul_lt_one_of_pos_of_lt_inv hK hθ
  let ρ : ℝ := (3 + K * θ) / 4; have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  let B_r : ℝ := 2 * (1 - Real.exp (-(α / 4)))⁻¹ * C_r; have hα4 : 0 < α / 4 := by linarith
  have hBr_bound : ∀ t, ODE.expKernelOp (α / 4) r t ≤ B_r :=
    coppel_expKernelOp_bound hα4 hr_loc hr₀ hr_unit
  have hBr_nn : 0 ≤ B_r := (ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hBr_bound 0)
  let R : ℝ := max 1 ((4 / α) * Real.log (4 * K * (B_r + 1) / (1 - K * θ)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_tail : K * B_r * Real.exp (-(α / 4) * R) ≤ (1 - K * θ) / 4 := by
    have h2 : Real.log (4 * K * (B_r + 1) / (1 - K * θ)) ≤ (α / 4) * R := by
      have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ)
        ((4 / α) * Real.log (4 * K * (B_r + 1) / (1 - K * θ)))) hα4.le
      have hcancel : (α / 4) * ((4 / α) * Real.log (4 * K * (B_r + 1) / (1 - K * θ))) =
          Real.log (4 * K * (B_r + 1) / (1 - K * θ)) := by field_simp [hα.ne']
      linarith
    have h4 : 4 * K * (B_r + 1) ≤ (1 - K * θ) * Real.exp ((α / 4) * R) :=
      ((div_le_iff₀ (sub_pos.mpr hKθ_lt)).mp ((Real.log_le_iff_le_exp
        (div_pos (by positivity) (sub_pos.mpr hKθ_lt))).mp h2)).trans_eq (mul_comm _ _)
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg (-(α / 4) * R))
    have hexp_cancel : Real.exp ((α / 4) * R) * Real.exp (-(α / 4) * R) = 1 := by
      rw [← Real.exp_add, show (α / 4) * R + -(α / 4) * R = 0 by ring, Real.exp_zero]
    rw [mul_assoc (1 - K * θ), hexp_cancel, mul_one] at h5
    have : 4 * (K * B_r * Real.exp (-(α / 4) * R)) ≤
        4 * K * (B_r + 1) * Real.exp (-(α / 4) * R) := by
      nlinarith [Real.exp_nonneg (-(α / 4) * R), show K * B_r ≤ K * (B_r + 1) by linarith]
    linarith
  let denom_c : ℝ := 2 * K * θ + (1 - K * θ) / 2
  have hdenom_pos : 0 < denom_c := by dsimp only [denom_c]; linarith
  let c_ratio : ℝ := (1 + K * θ) / denom_c
  have hc_gt_one : 1 < c_ratio := by rw [one_lt_div hdenom_pos]; dsimp only [denom_c]; linarith
  have hlog_pos : 0 < Real.log c_ratio := Real.log_pos hc_gt_one
  let D : ℝ := M + C_μ + |M - α| + α
  have hD_pos : 0 < D := by have := abs_nonneg (M - α); dsimp only [D]; linarith
  let β : ℝ := min (min (1 / 2) (min (α / D) ((M + C_μ) / D)))
    (min (α / (2 * M)) (Real.log c_ratio / (M * R)))
  have hβ_pos : 0 < β := lt_min (lt_min (by norm_num)
    (lt_min (div_pos hα hD_pos) (div_pos (by linarith) hD_pos)))
    (lt_min (div_pos hα (by positivity)) (div_pos hlog_pos (by positivity)))
  have hβ_lt_one : β < 1 := by
    have : β ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hβ_le_α2M : β ≤ α / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le_log : β ≤ Real.log c_ratio / (M * R) := (min_le_right _ _).trans (min_le_right _ _)
  have hMβ_le : M * β ≤ α / 2 :=
    (mul_le_mul_of_nonneg_left hβ_le_α2M hM.le).trans_eq (by field_simp [hM.ne'])
  have hMβR_le : M * β * R ≤ Real.log c_ratio :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le_log hM.le) hR_pos.le).trans_eq
      (by field_simp [hM.ne', hR_pos.ne'])
  have hKθ_exp_le : (K * θ) * Real.exp (M * β * R) ≤ (1 + K * θ) / 2 := by
    have hexp_le : Real.exp (M * β * R) ≤ c_ratio :=
      (Real.le_log_iff_exp_le (lt_trans zero_lt_one hc_gt_one)).mp hMβR_le
    refine ((mul_le_mul_of_nonneg_left hexp_le hKθ_nn).trans_eq
      (show (K * θ) * c_ratio = (2 * K * θ * c_ratio) / 2 by ring)).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp only [denom_c]; linarith : 2 * K * θ ≤ denom_c)
      (le_trans zero_le_one hc_gt_one.le)) zero_le_two).trans_eq ?_
    dsimp only [c_ratio]; rw [mul_div_cancel₀ _ hdenom_pos.ne']
  have h_shift_bound : ∀ t : ℝ, K * ODE.expKernelOp (α - M * β) r t ≤ ρ := by
    intro t; have hαMβ_pos : 0 < α - M * β := by linarith
    have hint_α := ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hα hr_loc
      (Eventually.of_forall hr₀) hr_unit t
    have hint_α4 := ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hα4 hr_loc
      (Eventually.of_forall hr₀) hr_unit t
    have hint_β := ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hαMβ_pos hr_loc
      (Eventually.of_forall hr₀) hr_unit t
    have hdom : ∀ s : ℝ, Real.exp (-(α - M * β) * |t - s|) * r s ≤
        Real.exp (M * β * R) * (Real.exp (-α * |t - s|) * r s) +
          Real.exp (-(α / 4) * R) * (Real.exp (-(α / 4) * |t - s|) * r s) := by
      intro s; rcases le_or_gt |t - s| R with hleR | hgtR
      · have h1 : Real.exp (-(α - M * β) * |t - s|) ≤
            Real.exp (M * β * R) * Real.exp (-α * |t - s|) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hleR (mul_nonneg hM.le hβ_pos.le); linarith
        linarith [mul_le_mul_of_nonneg_right h1 (hr₀ s), mul_nonneg
          (Real.exp_nonneg (-(α / 4) * R))
          (mul_nonneg (Real.exp_nonneg (-(α / 4) * |t - s|)) (hr₀ s))]
      · have h1 : Real.exp (-(α - M * β) * |t - s|) ≤
            Real.exp (-(α / 4) * R) * Real.exp (-(α / 4) * |t - s|) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [abs_nonneg (t - s)]
        linarith [mul_le_mul_of_nonneg_right h1 (hr₀ s), mul_nonneg
          (Real.exp_nonneg (M * β * R)) (mul_nonneg (Real.exp_nonneg (-α * |t - s|)) (hr₀ s))]
    have hint_le : ODE.expKernelOp (α - M * β) r t ≤
        Real.exp (M * β * R) * ODE.expKernelOp α r t +
          Real.exp (-(α / 4) * R) * ODE.expKernelOp (α / 4) r t := by
      rw [ODE.expKernelOp_def, ODE.expKernelOp_def, ODE.expKernelOp_def, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (hint_α.const_mul _) (hint_α4.const_mul _)]
      exact integral_mono hint_β ((hint_α.const_mul _).add (hint_α4.const_mul _)) hdom
    have hmul : K * ODE.expKernelOp (α - M * β) r t ≤
        (K * ODE.expKernelOp α r t) * Real.exp (M * β * R) +
          K * ODE.expKernelOp (α / 4) r t * Real.exp (-(α / 4) * R) :=
      (mul_le_mul_of_nonneg_left hint_le hK.le).trans_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr_op t) hK.le)
      (Real.exp_nonneg (M * β * R))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBr_bound t) hK.le)
      (Real.exp_nonneg (-(α / 4) * R)); dsimp only [ρ]; linarith
  let C₀ : ℝ := 8 * K * C_μ / (1 - Real.exp (-α)) + K * θ; let lam : ℝ := max 1 (C₀ / (1 - ρ))
  refine ⟨β, lam, hβ_pos, hβ_lt_one,
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hMβ_le, le_max_left _ _, fun t ↦ ?_⟩
  have hC₀_le : C₀ ≤ lam * (1 - ρ) :=
    (div_le_iff₀ (sub_pos.mpr hρ_lt)).mp (le_max_right (1 : ℝ) (C₀ / (1 - ρ)))
  have h2 : lam * (K * ODE.expKernelOp (α - M * β) r t) ≤ lam * ρ :=
    mul_le_mul_of_nonneg_left (h_shift_bound t) (le_trans zero_le_one (le_max_left 1 _))
  linarith
private lemma norm_nonautGreenOp_split_at_tau {n : ℕ} {A P : ℝ → Op n} (hA : Continuous A)
    {K α ε : ℝ} (hD : ODE.HasNonuniformExpDichotomy A P K α ε) {φ : ℝ → Vec n} {μ₁ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ₁ s) {t τ : ℝ} (hτ : 0 ≤ τ)
    (hμ₁_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s| + ε * |s|) * μ₁ s)) :
    ‖ODE.nonautGreenOp A P φ t‖ ≤ (∫ s in Iic (t - τ), ‖ODE.nonautGreenKernel A P t s (φ s)‖) +
      (∫ s in Ioc (t - τ) (t + τ), ‖ODE.nonautGreenKernel A P t s (φ s)‖) +
      (∫ s in Ioi (t + τ), ‖ODE.nonautGreenKernel A P t s (φ s)‖) := by
  have hint := (ODE.integrable_nonautGreenKernel_apply hA hD hφ hφ_le t hμ₁_int).norm
  have hle : t - τ ≤ t + τ := by linarith
  have hunion : (Iic (t - τ) ∪ Ioc (t - τ) (t + τ)) ∪ Ioi (t + τ) = univ := by
    rw [Iic_union_Ioc_eq_Iic hle, Iic_union_Ioi]
  rw [ODE.nonautGreenOp_def]; refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union (by rw [Iic_union_Ioc_eq_Iic hle]; exact Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
private lemma norm_picardG_sub_le_holder {n : ℕ} {A P : ℝ → Op n} {f : ℝ → Vec n → Vec n}
    {r μ : ℝ → ℝ} {K α ε θ M_μ M C_μ C_r β lam : ℝ}
    (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ) (hM : ∀ t : ℝ, ‖A t‖ ≤ M)
    (hM_pos : 0 < M) (hCμ : 0 ≤ C_μ) (hμ_unit : ∀ t : ℝ, (∫ s in t..(t + 1), μ s) ≤ C_μ)
    (hCr : 0 ≤ C_r) (hr_unit : ∀ t : ℝ, (∫ s in t..(t + 1), r s) ≤ C_r)
    (hβ_pos : 0 < β) (hβ_lt_one : β < 1) (hβ_le_αD : β ≤ α / (M + C_μ + |M - α| + α))
    (hβ_le_MCD : β ≤ (M + C_μ) / (M + C_μ + |M - α| + α)) (hMβ_le : M * β ≤ α / 2)
    (hlam_ge : 1 ≤ lam) (hlam_contr : ∀ t : ℝ, 8 * K * C_μ / (1 - Real.exp (-α)) + K * θ +
      lam * (K * ODE.expKernelOp (α - M * β) r t) ≤ lam) :
    ∀ (m : ℕ) (t : ℝ) (ξ ξ_bar : Vec n), ‖ξ - ξ_bar‖ ≤ 1 →
      ‖picardG A P f m t t ξ - picardG A P f m t t ξ_bar‖ ≤ lam * ‖ξ - ξ_bar‖ ^ β
  | 0, t, ξ, ξ_bar, _ => by
      simp only [picardG_zero, sub_self, norm_zero]
      exact mul_nonneg (le_trans zero_le_one hlam_ge) (Real.rpow_nonneg (norm_nonneg _) _)
  | m + 1, t, ξ, ξ_bar, hd_le => by
    have ih := norm_picardG_sub_le_holder hP hM hM_pos hCμ hμ_unit hCr hr_unit
      hβ_pos hβ_lt_one hβ_le_αD hβ_le_MCD hMβ_le hlam_ge hlam_contr m
    have hcont1 := continuous_picardG hP m t ξ; have hcont2 := continuous_picardG hP m t ξ_bar
    rcases hP with
      ⟨hA, hD, hf_cont, hr_loc, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int, hr_int, _, hr_op, _⟩
    by_cases hd0 : ‖ξ - ξ_bar‖ = 0
    · have hξ : ξ = ξ_bar := sub_eq_zero.mp (norm_eq_zero.mp hd0); subst hξ
      simp only [sub_self, norm_zero, Real.zero_rpow hβ_pos.ne', mul_zero, le_refl]
    · set d : ℝ := ‖ξ - ξ_bar‖
      have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      let D : ℝ := M + C_μ + |M - α| + α; have hD_pos : 0 < D := by
        have := abs_nonneg (M - α); have := hD.alpha_pos; dsimp only [D]; linarith
      let τ : ℝ := (1 / D) * Real.log (1 / d); have hτ_nn : 0 ≤ τ :=
        mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hd_pos).mpr hd_le))
      have hexp_Dτ : Real.exp (-D * τ) = d := by
        have harg : -D * τ = -Real.log (1 / d) := by dsimp only [τ]; field_simp [hD_pos.ne']
        rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one]
      let φ₁ : ℝ → Vec n := fun s ↦ f s (solY A s t ξ + picardG A P f m s t ξ)
      let φ₂ : ℝ → Vec n := fun s ↦ f s (solY A s t ξ_bar + picardG A P f m s t ξ_bar)
      have hφ₁_cont : Continuous φ₁ := hf_cont.comp
        (continuous_id.prodMk ((solY_continuous_left hA t ξ).add hcont1))
      have hφ₂_cont : Continuous φ₂ := hf_cont.comp
        (continuous_id.prodMk ((solY_continuous_left hA t ξ_bar).add hcont2))
      have hint₁ := ODE.integrable_nonautGreenKernel_apply hA hD hφ₁_cont (fun s ↦ hf_bdd s _) t
        (integrable_damped_kernel_of_expKernelOp (hμ_int t))
      have hint₂ := ODE.integrable_nonautGreenKernel_apply hA hD hφ₂_cont (fun s ↦ hf_bdd s _) t
        (integrable_damped_kernel_of_expKernelOp (hμ_int t))
      have hφ_bdd (s : ℝ) : ‖(φ₁ - φ₂) s‖ ≤ (2 * μ s) * Real.exp (-ε * |s|) :=
        ((norm_sub_le _ _).trans (add_le_add (hf_bdd s _) (hf_bdd s _))).trans_eq (by ring)
      rw [picardG_succ, picardG_succ, ← ODE.nonautGreenOp_sub hint₁ hint₂]
      have hsplit := norm_nonautGreenOp_split_at_tau hA hD (hφ₁_cont.sub hφ₂_cont) hφ_bdd hτ_nn
        (integrable_damped_kernel_of_expKernelOp
          (((hμ_int t).const_mul 2).congr (Eventually.of_forall fun s ↦ by ring)))
      have hker_int : Integrable (fun s : ℝ ↦
          ‖ODE.nonautGreenKernel A P t s ((φ₁ - φ₂) s)‖) := ((hint₁.sub hint₂).congr
        (Eventually.of_forall fun s ↦ by simp only [Pi.sub_apply, map_sub])).norm
      have hμ_loc : LocallyIntegrable μ volume := by
        have hc : Continuous (fun s : ℝ ↦ Real.exp (α * |0 - s|)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id).abs)
        refine ((hμ_int 0).locallyIntegrable.continuous_smul hc).congr (Eventually.of_forall
          fun s ↦ ?_); dsimp only; rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add,
          show α * |0 - s| + -α * |0 - s| = 0 by ring, Real.exp_zero, one_mul]
      have h_rpow_mon {a b : ℝ} (hab : a ≤ b) : d ^ b ≤ d ^ a :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le hab
      have h_tail_bound {S : Set ℝ} (hS : MeasurableSet S) (t₀ : ℝ)
          (habs : ∀ s ∈ S, |t - s| = |t₀ - s| + τ) :
          (∫ s in S, ‖ODE.nonautGreenKernel A P t s ((φ₁ - φ₂) s)‖) ≤
            4 * K * C_μ / (1 - Real.exp (-α)) * d ^ β := by
        have hdom_int : Integrable (fun s : ℝ ↦ (2 * K * Real.exp (-α * τ)) *
            (Real.exp (-α * |t₀ - s|) * μ s)) := (hμ_int t₀).const_mul _
        have h_set : (∫ s in S, ‖ODE.nonautGreenKernel A P t s ((φ₁ - φ₂) s)‖) ≤
            (2 * K * Real.exp (-α * τ)) * ODE.expKernelOp α μ t₀ := by
          refine (setIntegral_mono_on hker_int.integrableOn hdom_int.integrableOn hS
            fun s hs ↦ ?_).trans ((setIntegral_le_integral hdom_int (Eventually.of_forall fun s ↦
              mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hD.K_pos.le) (Real.exp_nonneg _))
                (mul_nonneg (Real.exp_nonneg _) (hμ₀ s)))).trans_eq ?_)
          · refine ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (ODE.norm_nonautGreenKernel_le hD t s) (hφ_bdd s) (norm_nonneg _)
                (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))).trans_eq ?_
            rw [show K * Real.exp (-α * |t - s| + ε * |s|) * ((2 * μ s) * Real.exp (-ε * |s|)) =
                2 * K * (Real.exp (-α * |t - s| + ε * |s|) * (μ s * Real.exp (-ε * |s|))) by ring,
              exp_nonuniform_mul_damped_eq μ, habs s hs,
              show -α * (|t₀ - s| + τ) = -α * τ + -α * |t₀ - s| by ring, Real.exp_add]; ring
          · rw [ODE.expKernelOp_def, integral_const_mul]
        have hexp_d : Real.exp (-α * τ) = d ^ (α / D) := by
          rw [Real.rpow_def_of_pos hd_pos, ← hexp_Dτ, Real.log_exp]
          congr 1; field_simp [hD_pos.ne']
        have hden_pos : 0 < 1 - Real.exp (-α) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hD.alpha_pos]))
        refine (h_set.trans (mul_le_mul_of_nonneg_left
          (coppel_expKernelOp_bound hD.alpha_pos hμ_loc hμ₀ hμ_unit t₀)
          (mul_nonneg (mul_nonneg zero_le_two hD.K_pos.le) (Real.exp_nonneg _)))).trans ?_
        rw [show (2 * K * Real.exp (-α * τ)) * (2 * (1 - Real.exp (-α))⁻¹ * C_μ) =
            4 * K * C_μ / (1 - Real.exp (-α)) * d ^ (α / D) by rw [hexp_d, div_eq_mul_inv]; ring]
        exact mul_le_mul_of_nonneg_left (h_rpow_mon hβ_le_αD)
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD.K_pos.le) hCμ) hden_pos.le)
      have h_left := h_tail_bound measurableSet_Iic (t - τ) fun s (hs : s ≤ t - τ) ↦ by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
      have h_right := h_tail_bound measurableSet_Ioi (t + τ) fun s (hs : t + τ < s) ↦ by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      have h_mid : (∫ s in Ioc (t - τ) (t + τ), ‖ODE.nonautGreenKernel A P t s ((φ₁ - φ₂) s)‖) ≤
          (K * θ + lam * (K * ODE.expKernelOp (α - M * β) r t)) * d ^ β := by
        let c₁ : ℝ := K * d * Real.exp ((|M - α| + α) * τ); let c₂ : ℝ := lam * d ^ β * K
        have hc₁_nn : 0 ≤ c₁ := mul_nonneg (mul_nonneg hD.K_pos.le hd_pos.le) (Real.exp_nonneg _)
        have hc₂_nn : 0 ≤ c₂ := mul_nonneg (mul_nonneg (le_trans zero_le_one hlam_ge)
          (Real.rpow_nonneg hd_pos.le _)) hD.K_pos.le
        have hαMβ_pos : 0 < α - M * β := by linarith [hD.alpha_pos, hMβ_le]
        have hint_r_β := ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral
          hαMβ_pos hr_loc (Eventually.of_forall hr₀) hr_unit t
        have hdom_int : Integrable (fun s : ℝ ↦ c₁ * (Real.exp (-α * |t - s|) * r s) +
            c₂ * (Real.exp (-(α - M * β) * |t - s|) * r s)) :=
          ((hr_int t).const_mul c₁).add (hint_r_β.const_mul c₂)
        have h_set : (∫ s in Ioc (t - τ) (t + τ), ‖ODE.nonautGreenKernel A P t s ((φ₁ - φ₂) s)‖) ≤
            c₁ * ODE.expKernelOp α r t + c₂ * ODE.expKernelOp (α - M * β) r t := by
          refine (setIntegral_mono_on hker_int.integrableOn hdom_int.integrableOn
            measurableSet_Ioc fun s hs ↦ ?_).trans ((setIntegral_le_integral hdom_int
            (Eventually.of_forall fun s ↦ add_nonneg (mul_nonneg hc₁_nn
              (mul_nonneg (Real.exp_nonneg _) (hr₀ s))) (mul_nonneg hc₂_nn
              (mul_nonneg (Real.exp_nonneg _) (hr₀ s))))).trans_eq ?_)
          · have hts_le : |t - s| ≤ τ := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
            have hsol_le : ‖solY A s t ξ - solY A s t ξ_bar‖ ≤ d * Real.exp (M * |t - s|) := by
              simpa only [abs_sub_comm s t] using norm_solY_sub_le hA hM s t ξ ξ_bar
            have hsol_le_one : ‖solY A s t ξ - solY A s t ξ_bar‖ ≤ 1 := by
              have h1 : d * Real.exp (M * τ) = d ^ ((C_μ + |M - α| + α) / D) := by
                rw [Real.rpow_def_of_pos hd_pos, ← hexp_Dτ, Real.log_exp, ← Real.exp_add]; congr 1
                calc -D * τ + M * τ = -(C_μ + |M - α| + α) * τ := by dsimp only [D]; ring
                  _ = -D * τ * ((C_μ + |M - α| + α) / D) := by field_simp [hD_pos.ne']
              exact (hsol_le.trans (by gcongr)).trans ((h1.le.trans (h_rpow_mon (div_nonneg (by
                have := abs_nonneg (M - α); have := hD.alpha_pos; linarith) hD_pos.le))).trans_eq
                (Real.rpow_zero d))
            have hg_le : ‖picardG A P f m s t ξ - picardG A P f m s t ξ_bar‖ ≤
                lam * d ^ β * Real.exp (M * β * |t - s|) := by
              rw [picardG_cocycle hA f m s s t ξ, picardG_cocycle hA f m s s t ξ_bar]
              refine ((ih s _ _ hsol_le_one).trans
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hsol_le hβ_pos.le)
                  (le_trans zero_le_one hlam_ge))).trans_eq ?_
              rw [Real.mul_rpow hd_pos.le (Real.exp_nonneg _), ← Real.exp_mul]; ring_nf
            have hterm1 : Real.exp (-α * |t - s|) * (d * Real.exp (M * |t - s|)) ≤
                d * Real.exp ((|M - α| + α) * τ) * Real.exp (-α * |t - s|) := by
              have hexp2 : Real.exp ((M - α) * |t - s|) ≤
                  Real.exp ((|M - α| + α) * τ) * Real.exp (-α * |t - s|) := by
                rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
                have h1 := mul_le_mul_of_nonneg_right (le_abs_self (M - α)) (abs_nonneg (t - s))
                have h2 := mul_le_mul_of_nonneg_left hts_le (abs_nonneg (M - α))
                have h3 := mul_le_mul_of_nonneg_left hts_le hD.alpha_pos.le; linarith
              rw [show Real.exp (-α * |t - s|) * (d * Real.exp (M * |t - s|)) =
                  d * Real.exp ((M - α) * |t - s|) by
                rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring]
              exact (mul_le_mul_of_nonneg_left hexp2 hd_pos.le).trans_eq (by ring)
            have hlip_s : ‖(φ₁ - φ₂) s‖ ≤ r s * Real.exp (-ε * |s|) *
                (‖solY A s t ξ - solY A s t ξ_bar‖ +
                  ‖picardG A P f m s t ξ - picardG A P f m s t ξ_bar‖) := by
              dsimp only [φ₁, φ₂, Pi.sub_apply]
              refine (hf_lip s _ _).trans (mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (hr₀ s) (Real.exp_nonneg _)))
              rw [show (solY A s t ξ + picardG A P f m s t ξ) -
                  (solY A s t ξ_bar + picardG A P f m s t ξ_bar) =
                (solY A s t ξ - solY A s t ξ_bar) +
                  (picardG A P f m s t ξ - picardG A P f m s t ξ_bar) by abel]
              exact norm_add_le _ _
            have hker_le : ‖ODE.nonautGreenKernel A P t s ((φ₁ - φ₂) s)‖ ≤
                K * Real.exp (-α * |t - s|) * r s *
                  (d * Real.exp (M * |t - s|) + lam * d ^ β * Real.exp (M * β * |t - s|)) := by
              refine ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (ODE.norm_nonautGreenKernel_le hD t s) hlip_s (norm_nonneg _)
                  (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))).trans ?_
              rw [show K * Real.exp (-α * |t - s| + ε * |s|) * (r s * Real.exp (-ε * |s|) *
                  (‖solY A s t ξ - solY A s t ξ_bar‖ +
                    ‖picardG A P f m s t ξ - picardG A P f m s t ξ_bar‖)) =
                  K * (Real.exp (-α * |t - s| + ε * |s|) * (r s * Real.exp (-ε * |s|))) *
                    (‖solY A s t ξ - solY A s t ξ_bar‖ +
                      ‖picardG A P f m s t ξ - picardG A P f m s t ξ_bar‖) by ring,
                exp_nonuniform_mul_damped_eq r, ← mul_assoc K (Real.exp (-α * |t - s|)) (r s)]
              exact mul_le_mul_of_nonneg_left (add_le_add hsol_le hg_le)
                (mul_nonneg (mul_nonneg hD.K_pos.le (Real.exp_nonneg (-α * |t - s|))) (hr₀ s))
            have hsplit_eq : K * Real.exp (-α * |t - s|) * r s *
                (d * Real.exp (M * |t - s|) + lam * d ^ β * Real.exp (M * β * |t - s|)) =
                K * r s * (Real.exp (-α * |t - s|) * (d * Real.exp (M * |t - s|))) +
                  c₂ * (Real.exp (-(α - M * β) * |t - s|) * r s) := by
              rw [show Real.exp (-(α - M * β) * |t - s|) =
                Real.exp (-α * |t - s|) * Real.exp (M * β * |t - s|) by
                  rw [← Real.exp_add]; congr 1; ring]; dsimp only [c₂]; ring
            rw [hsplit_eq] at hker_le; exact hker_le.trans (add_le_add
              ((mul_le_mul_of_nonneg_left hterm1 (mul_nonneg hD.K_pos.le (hr₀ s))).trans_eq
                (by dsimp only [c₁]; ring)) le_rfl)
          · rw [integral_add ((hr_int t).const_mul c₁) (hint_r_β.const_mul c₂),
              integral_const_mul, integral_const_mul, ODE.expKernelOp_def, ODE.expKernelOp_def]
        have hc₁_d : c₁ = K * d ^ ((M + C_μ) / D) := by
          dsimp only [c₁]
          rw [Real.rpow_def_of_pos hd_pos, ← hexp_Dτ, Real.log_exp, mul_assoc K, ← Real.exp_add]
          congr 2
          calc -D * τ + (|M - α| + α) * τ = -(M + C_μ) * τ := by dsimp only [D]; ring
            _ = -D * τ * ((M + C_μ) / D) := by field_simp [hD_pos.ne']
        have hKθ_nn : 0 ≤ K * θ :=
          mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0))
        refine (h_set.trans
          (add_le_add (mul_le_mul_of_nonneg_left (hr_op t) hc₁_nn) le_rfl)).trans ?_
        rw [hc₁_d]; have h1 : K * θ * d ^ ((M + C_μ) / D) +
            lam * (K * ODE.expKernelOp (α - M * β) r t) * d ^ β ≤
            K * θ * d ^ β + lam * (K * ODE.expKernelOp (α - M * β) r t) * d ^ β :=
          add_le_add (mul_le_mul_of_nonneg_left (h_rpow_mon hβ_le_MCD) hKθ_nn) le_rfl
        dsimp only [c₂]; linarith
      refine (hsplit.trans (add_le_add (add_le_add h_left h_mid) h_right)).trans ?_
      rw [show 4 * K * C_μ / (1 - Real.exp (-α)) * d ^ β +
          (K * θ + lam * (K * ODE.expKernelOp (α - M * β) r t)) * d ^ β +
          4 * K * C_μ / (1 - Real.exp (-α)) * d ^ β =
        (8 * K * C_μ / (1 - Real.exp (-α)) + K * θ +
          lam * (K * ODE.expKernelOp (α - M * β) r t)) * d ^ β by ring]
      exact mul_le_mul_of_nonneg_right (hlam_contr t) (Real.rpow_nonneg hd_pos.le _)

private lemma unit_integral_le_of_expKernelOp {α B : ℝ} (hα : 0 < α) {b : ℝ → ℝ}
    (hb₀ : ∀ t : ℝ, 0 ≤ b t)
    (hb_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * b s))
    (hb_op : ∀ t : ℝ, ODE.expKernelOp α b t ≤ B) (t : ℝ) :
    (∫ s in t..(t + 1), b s) ≤ Real.exp α * B := by
  have hmeas : AEStronglyMeasurable b (volume.restrict (Ioc t (t + 1))) := by
    have hrew : b = fun s : ℝ ↦ Real.exp (α * |t - s|) * (Real.exp (-α * |t - s|) * b s) := by
      ext s
      rw [← mul_assoc, ← Real.exp_add, show α * |t - s| + -α * |t - s| = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hrew]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).aestronglyMeasurable.mul
      (hb_int t).aestronglyMeasurable.restrict
  have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp α * (Real.exp (-α * |t - s|) * b s))
      (Ioc t (t + 1)) :=
    ((hb_int t).const_mul (Real.exp α)).integrableOn
  have hle_ae : ∀ᵐ s ∂(volume.restrict (Ioc t (t + 1))),
      ‖b s‖ ≤ Real.exp α * (Real.exp (-α * |t - s|) * b s) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (hb₀ s)]
    have h1 : |t - s| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    have hexp : 1 ≤ Real.exp α * Real.exp (-α * |t - s|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [hα.le]
    calc b s = 1 * b s := (one_mul _).symm
      _ ≤ (Real.exp α * Real.exp (-α * |t - s|)) * b s :=
        mul_le_mul_of_nonneg_right hexp (hb₀ s)
      _ = Real.exp α * (Real.exp (-α * |t - s|) * b s) := mul_assoc _ _ _
  have hb_int_Ioc : IntegrableOn b (Ioc t (t + 1)) := hdom.mono' hmeas hle_ae
  have hmono : (∫ s in Ioc t (t + 1), b s) ≤
      ∫ s in Ioc t (t + 1), Real.exp α * (Real.exp (-α * |t - s|) * b s) :=
    setIntegral_mono_ae_restrict hb_int_Ioc hdom
      (hle_ae.mono fun s hs ↦ (Real.norm_of_nonneg (hb₀ s)) ▸ hs)
  have hfull : (∫ s in Ioc t (t + 1), Real.exp α * (Real.exp (-α * |t - s|) * b s)) ≤
      Real.exp α * B := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hb_int t)
      (.of_forall fun s ↦ mul_nonneg (Real.exp_nonneg _) (hb₀ s))).trans ?_)
      (Real.exp_nonneg _)
    rw [← ODE.expKernelOp_def]
    exact hb_op t
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact hmono.trans hfull

/-- **Inverse Hölder regularity in the nonuniform exponential dichotomy setting** (Theorem 2.11
Step 1–2 and Corollary 2.14), assuming the linear coefficient bound `∀ t, ‖A t‖ ≤ M`. -/
theorem theorem_2_2_nonuniform_inverse_holder {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α ε θ M_μ M : ℝ}
    (hP : IsNonuniformPerturbation A P f r μ K α ε θ M_μ)
    (hM : ∀ t : ℝ, ‖A t‖ ≤ M) :
    ∃ (q β : ℝ), 0 < q ∧ 0 < β ∧ β < 1 ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)), ‖y - y_bar‖ ≤ 1 →
        ‖conjG A P f t y - conjG A P f t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖conjG A P f t y - conjG A P f t y_bar‖ ≤ ‖y - y_bar‖ + q * ‖y - y_bar‖ ^ β) := by
  have hP' := hP
  rcases hP' with ⟨_, hD, _, hr_loc, hr₀, hμ₀, _, _, hμ_int, hr_int, hμ_op, hr_op, hθ⟩
  let M' : ℝ := max M 1
  have hM_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM' : ∀ t : ℝ, ‖A t‖ ≤ M' := fun t ↦ (hM t).trans (le_max_left _ _)
  have hMμ_nn : 0 ≤ M_μ := (ODE.expKernelOp_nonneg (.of_forall hμ₀) 0).trans (hμ_op 0)
  have hθ_nn : 0 ≤ θ := (ODE.expKernelOp_nonneg (.of_forall hr₀) 0).trans (hr_op 0)
  let C_μ : ℝ := Real.exp α * M_μ
  let C_r : ℝ := Real.exp α * θ
  have hCμ : 0 ≤ C_μ := mul_nonneg (Real.exp_nonneg _) hMμ_nn
  have hCr : 0 ≤ C_r := mul_nonneg (Real.exp_nonneg _) hθ_nn
  have hμ_unit : ∀ t : ℝ, (∫ s in t..(t + 1), μ s) ≤ C_μ :=
    unit_integral_le_of_expKernelOp hD.alpha_pos hμ₀ hμ_int hμ_op
  have hr_unit : ∀ t : ℝ, (∫ s in t..(t + 1), r s) ≤ C_r :=
    unit_integral_le_of_expKernelOp hD.alpha_pos hr₀ hr_int hr_op
  obtain ⟨β, lam, hβ_pos, hβ_lt_one, hβ_le_αD, hβ_le_MCD, hMβ_le, hlam_ge, hlam_contr⟩ :=
    exists_holder_params hD.K_pos hD.alpha_pos hM_pos hCμ hr_loc hr₀ hr_op hθ hr_unit
  have hpic := norm_picardG_sub_le_holder hP hM' hM_pos hCμ hμ_unit hCr hr_unit
    hβ_pos hβ_lt_one hβ_le_αD hβ_le_MCD hMβ_le hlam_ge hlam_contr
  have hdisp_le_one (t : ℝ) (y y_bar : Vec n) (hy : ‖y - y_bar‖ ≤ 1) :
      ‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ lam * ‖y - y_bar‖ ^ β :=
    le_of_tendsto ((tendsto_picardG_dispG hP t t y).sub (tendsto_picardG_dispG hP t t y_bar)).norm
      (Eventually.of_forall fun m ↦ hpic m t y y_bar hy)
  have hKM_nn : 0 ≤ K * M_μ := mul_nonneg hD.K_pos.le hMμ_nn
  let q : ℝ := max (1 + lam) (2 * (K * M_μ))
  have hq_pos : 0 < q := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hdisp_all (t : ℝ) (y y_bar : Vec n) :
      ‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β := by
    rcases le_or_gt ‖y - y_bar‖ 1 with hle1 | hgt1
    · exact (hdisp_le_one t y y_bar hle1).trans
        (mul_le_mul_of_nonneg_right ((by linarith : lam ≤ 1 + lam).trans (le_max_left _ _))
          (Real.rpow_nonneg (norm_nonneg _) _))
    · refine ((norm_sub_le _ _).trans (add_le_add (norm_dispG_le hP t t y)
        (norm_dispG_le hP t t y_bar))).trans ?_
      rw [show K * M_μ + K * M_μ = (2 * (K * M_μ)) * 1 by ring]
      exact mul_le_mul (le_max_right _ _)
        (Real.one_le_rpow hgt1.le hβ_pos.le) zero_le_one hq_pos.le
  refine ⟨q, β, hq_pos, hβ_pos, hβ_lt_one, fun t y y_bar hy ↦ ?_, hdisp_all, fun t y y_bar ↦ ?_⟩
  · have hrpow_ge : ‖y - y_bar‖ ≤ ‖y - y_bar‖ ^ β := by
      rcases eq_or_lt_of_le (norm_nonneg (y - y_bar)) with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow hβ_pos.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hy hβ_lt_one.le
    rw [show conjG A P f t y - conjG A P f t y_bar = (y - y_bar) +
      (dispG A P f t t y - dispG A P f t t y_bar) by simp only [conjG_def]; abel_nf]
    refine ((norm_add_le _ _).trans (add_le_add hrpow_ge (hdisp_le_one t y y_bar hy))).trans ?_
    rw [show ‖y - y_bar‖ ^ β + lam * ‖y - y_bar‖ ^ β = (1 + lam) * ‖y - y_bar‖ ^ β by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [show conjG A P f t y - conjG A P f t y_bar =
      (y - y_bar) + (dispG A P f t t y - dispG A P f t t y_bar) by simp only [conjG_def]; abel_nf]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hdisp_all t y y_bar))

/-- **Inverse Hölder regularity in Theorem 2.11** (Step 1–2), assuming the linear coefficient
bound `∀ t, ‖A t‖ ≤ M`. -/
theorem theorem_2_2_inverse_holder {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ M : ℝ} (hG : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hM : ∀ t : ℝ, ‖A t‖ ≤ M) :
    ∃ (q β : ℝ), 0 < q ∧ 0 < β ∧ β < 1 ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)), ‖y - y_bar‖ ≤ 1 →
        ‖conjG A P f t y - conjG A P f t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖conjG A P f t y - conjG A P f t y_bar‖ ≤ ‖y - y_bar‖ + q * ‖y - y_bar‖ ^ β) :=
  theorem_2_2_nonuniform_inverse_holder (hG.toNonuniform hr_int) hM

/-- **Local inverse Hölder regularity** (Theorem 2.11 applied to the local
linearization of Theorem 2.7 via `ODE.radialBallExtend δ f`). -/
theorem theorem_2_2_local_inverse_holder {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ} {K α θ M : ℝ} (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Metric.closedBall 0 δ))
    (hf₀ : ∀ t : ℝ, f t 0 = 0) (hr_loc : LocallyIntegrable r volume) (hr₀ : ∀ t : ℝ, 0 ≤ r t)
    (hf_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖f t x - f t y‖ ≤ 2 * r t * ‖x - y‖)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hr_op : ∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) (hθ : 2 * θ < K⁻¹)
    (hM : ∀ t : ℝ, ‖A t‖ ≤ M) :
    ∃ (q β : ℝ), 0 < q ∧ 0 < β ∧ β < 1 ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)), ‖y - y_bar‖ ≤ 1 →
        ‖conjG A P (ODE.radialBallExtend δ f) t y -
          conjG A P (ODE.radialBallExtend δ f) t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖dispG A P (ODE.radialBallExtend δ f) t t y -
          dispG A P (ODE.radialBallExtend δ f) t t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) := by
  have hr2_nn : ∀ t : ℝ, 0 ≤ 2 * r t := fun t ↦ mul_nonneg zero_le_two (hr₀ t)
  have hG_ext : IsGlobalPerturbation A P (ODE.radialBallExtend δ f)
      (fun t ↦ 2 * r t) (fun t ↦ 2 * r t * δ) K α (2 * θ) (2 * θ * δ) := by
    refine ⟨hA, hD, ODE.continuous_radialBallExtend hδ.le hf_cont, hr_loc.smul (2 : ℝ),
      hr2_nn, fun t ↦ mul_nonneg (hr2_nn t) hδ.le,
      ODE.norm_radialBallExtend_sub_le_of_inner hδ.le hr2_nn hf_lip,
      ODE.norm_radialBallExtend_le_of_zero hδ.le hr2_nn hf₀ hf_lip,
      fun t ↦ ((hr_int t).mul_const (2 * δ)).congr (Eventually.of_forall fun s ↦ by ring),
      fun t ↦ ?_, fun t ↦ ?_, hθ⟩
    · rw [show (fun s : ℝ ↦ 2 * r s * δ) = fun s ↦ (2 * δ) * r s from funext fun s ↦ by ring,
        ODE.expKernelOp_const_mul]
      exact (mul_le_mul_of_nonneg_left (hr_op t) (by linarith)).trans_eq (by ring)
    · rw [ODE.expKernelOp_const_mul]; exact mul_le_mul_of_nonneg_left (hr_op t) zero_le_two
  obtain ⟨q, β, hq, hβ0, hβ1, h1, h2, _⟩ := theorem_2_2_inverse_holder hG_ext
    (fun t ↦ ((hr_int t).const_mul 2).congr (Eventually.of_forall fun s ↦ by ring)) hM
  exact ⟨q, β, hq, hβ0, hβ1, h1, h2⟩
end InverseHolderRegularity

end Papers.arxiv_2201_12945
