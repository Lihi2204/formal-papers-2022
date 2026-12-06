module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04804.ContinuousDichotomy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Semilinear ODE Flow, Joint `C¹` Regularity, and Unit-Interval Grönwall Estimates

Global semilinear flow `φ(t, s; x)` for `x' = A(t) x + f(t, x)` on `[1, ∞)` under the polynomial
`C^{1,1}` perturbation class `\eqref{1950}`–`\eqref{1952}`, variation-of-constants formulas
`\eqref{def-phi}` and `\eqref{dphi}`, spatial Fréchet differentiability, joint `C¹` regularity on
`[1, ∞) × X`, unit-interval `[n, n + 1]` Grönwall bounds `\eqref{910x}`, `\eqref{Df-Df}`,
`\eqref{Dx-Inv}`, `\eqref{bx1}`, time-one discretization estimates `\eqref{eq: def gn cont case}`–
`\eqref{Dfm}`, and quadratic remainder bounds (`main.tex:1101-1105, 1293-1465, 1516-1524,
1613-1627`) from Section 4 of Backes, Dragičević, and Zhang (`arXiv:2210.04804v1`), over an
arbitrary real Banach space `X`.

## Main declarations

* `IsSemilinearODESolOnIciOne`, `IsContPolyC11Perturbation`, `semilinearFlow`, `semilinearVarOp`,
  `contTimeOnePerturbation`, `semilinearFlow_eq_duhamel`, `semilinearVarOp_eq_duhamel`.
* `hasFDerivAt_semilinearFlow`, `fderiv_semilinearFlow`, `contDiffOn_contLinearEvol_{fst,snd}`,
  `contDiffOn_semilinearFlow_{fst,snd}`.
* `contFlowUnitBound`, `contFlowDerivLipConst`, `contTimeOneDerivConst`, `contTimeOneLipConst`,
  `norm_fderiv_semilinearFlow_le_on_unit`, `norm_fderiv_semilinearFlow_sub_le_on_unit`,
  `norm_fderiv_contTimeOnePerturbation_le`, `norm_fderiv_contTimeOnePerturbation_sub_le`,
  `norm_semilinearFlow_sub_contLinearEvol_le_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04804

open Dynamics Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Interval NNReal

/-! ### 1. Semilinear ODE solutions and polynomial `C^{1,1}` perturbations -/

section Defs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma opNorm_comp₃_le (T U V : X →L[ℝ] X) : ‖T.comp (U.comp V)‖ ≤ ‖T‖ * ‖U‖ * ‖V‖ :=
  ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm

private lemma continuousOn_add_fun {A D : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hD : ContinuousOn D (Ici 1)) : ContinuousOn (fun q ↦ A q + D q) (Ici 1) := hA.add hD

private lemma norm_sub_fderiv_le_of_ball {F : X → X} {L : X → (X →L[ℝ] X)} {L₀ : X →L[ℝ] X}
    {x y : X} {C : ℝ} (hF : ∀ z ∈ closedBall x ‖y - x‖, HasFDerivAt F (L z) z)
    (hL : ∀ z ∈ closedBall x ‖y - x‖, ‖L z - L₀‖ ≤ C) :
    ‖F y - F x - L₀ (y - x)‖ ≤ C * ‖y - x‖ := by
  let g (z : X) : X := F z - L₀ z
  have hg (z : X) (hz : z ∈ closedBall x ‖y - x‖) : HasFDerivAt g (L z - L₀) z :=
    (hF z hz).sub L₀.hasFDerivAt
  have hmvt := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hg z hz).differentiableAt) (fun z hz ↦ by rw [(hg z hz).fderiv]; exact hL z hz)
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr le_rfl)
  rwa [show g y - g x = F y - F x - L₀ (y - x) by simp only [g, map_sub]; abel] at hmvt

/-- Predicate that `x : ℝ → X` solves `x' = A(t) x + f(t, x)` on `[1, ∞)` (`\eqref{NDE}`). -/
def IsSemilinearODESolOnIciOne (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (x : ℝ → X) : Prop :=
  ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 1) t

lemma isSemilinearODESolOnIciOne_def (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (x : ℝ → X) :
    IsSemilinearODESolOnIciOne A f x =
      (∀ t : ℝ, 1 ≤ t → HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 1) t) := by rfl

@[simp] lemma isSemilinearODESolOnIciOne_iff {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {x : ℝ → X} :
    IsSemilinearODESolOnIciOne A f x ↔
      ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 1) t := by rfl

/-- Polynomial `C^{1,1}` perturbation class `\eqref{1950}`–`\eqref{1952}` on `[1, ∞) × X`. -/
def IsContPolyC11Perturbation (ε η L : ℝ) (f : ℝ → X → X) : Prop :=
  0 < η ∧ 0 < L ∧ ContDiffOn ℝ 1 (Function.uncurry f) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
    (∀ t : ℝ, 1 ≤ t → f t 0 = 0 ∧ fderiv ℝ (f t) 0 = 0) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖fderiv ℝ (f t) x‖ ≤ η / t ^ (1 + 4 * ε)) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ x y : X,
      ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ (L / t ^ (1 + 5 * ε)) * ‖x - y‖)

lemma isContPolyC11Perturbation_def (ε η L : ℝ) (f : ℝ → X → X) :
    IsContPolyC11Perturbation ε η L f =
      (0 < η ∧ 0 < L ∧ ContDiffOn ℝ 1 (Function.uncurry f) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
        (∀ t : ℝ, 1 ≤ t → f t 0 = 0 ∧ fderiv ℝ (f t) 0 = 0) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖fderiv ℝ (f t) x‖ ≤ η / t ^ (1 + 4 * ε)) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x y : X,
          ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ (L / t ^ (1 + 5 * ε)) * ‖x - y‖)) := by rfl

@[simp] lemma isContPolyC11Perturbation_iff {ε η L : ℝ} {f : ℝ → X → X} :
    IsContPolyC11Perturbation ε η L f ↔
      0 < η ∧ 0 < L ∧ ContDiffOn ℝ 1 (Function.uncurry f) (Ici (1 : ℝ) ×ˢ (univ : Set X)) ∧
        (∀ t : ℝ, 1 ≤ t → f t 0 = 0 ∧ fderiv ℝ (f t) 0 = 0) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖fderiv ℝ (f t) x‖ ≤ η / t ^ (1 + 4 * ε)) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x y : X,
          ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ (L / t ^ (1 + 5 * ε)) * ‖x - y‖) := by rfl

/-- For fixed `t ≥ 1`, `f t : X → X` is `C¹` on `X`. -/
lemma IsContPolyC11Perturbation.contDiff_apply {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) {t : ℝ} (ht : 1 ≤ t) : ContDiff ℝ 1 (f t) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    hf.2.2.1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, trivial⟩

/-- Joint continuity of `(t, x) ↦ D_x f(t, x)` on `[1, ∞) × X`. -/
lemma IsContPolyC11Perturbation.continuousOn_fderiv {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) :
    ContinuousOn (fun p : ℝ × X ↦ fderiv ℝ (f p.1) p.2) (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  have hcomp := ((ContinuousLinearMap.compL ℝ X (ℝ × X) X).flip
    (ContinuousLinearMap.inr ℝ ℝ X)).continuous.comp_continuousOn
    (hf.2.2.1.continuousOn_fderivWithin ((uniqueDiffOn_Ici 1).prod uniqueDiffOn_univ) le_rfl)
  refine hcomp.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
  have h1 := (hf.2.2.1.differentiableOn one_ne_zero (t, x) ⟨ht, trivial⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : X ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ X) univ x :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasFDerivWithinAt
  exact (hasFDerivWithinAt_univ.mp (h1.comp x h2 fun _ _ ↦ ⟨ht, trivial⟩)).fderiv

/-- Lipschitz bound `‖f t x - f t y‖ ≤ (η / t ^ (1 + 4 * ε)) * ‖x - y‖` for `t ≥ 1`. -/
lemma IsContPolyC11Perturbation.norm_sub_le {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) {t : ℝ} (ht : 1 ≤ t) (x y : X) :
    ‖f t x - f t y‖ ≤ (η / t ^ (1 + 4 * ε)) * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.contDiff_apply ht).differentiable one_ne_zero z)
    (fun z _ ↦ hf.2.2.2.2.1 t ht z) (mem_univ y) (mem_univ x)

/-- Uniform Lipschitz bound `‖f t x - f t y‖ ≤ η * ‖x - y‖` for `t ≥ 1` and `ε ≥ 0`. -/
lemma IsContPolyC11Perturbation.norm_sub_le_eta {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) (hε : 0 ≤ ε) {t : ℝ} (ht : 1 ≤ t) (x y : X) :
    ‖f t x - f t y‖ ≤ η * ‖x - y‖ :=
  (hf.norm_sub_le ht x y).trans (mul_le_mul_of_nonneg_right
    (div_le_self hf.1.le (Real.one_le_rpow ht (by linarith))) (norm_nonneg _))

/-- Linear growth bound `‖f t x‖ ≤ (η / t ^ (1 + 4 * ε)) * ‖x‖` for `t ≥ 1`. -/
lemma IsContPolyC11Perturbation.norm_le_mul {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    ‖f t x‖ ≤ (η / t ^ (1 + 4 * ε)) * ‖x‖ := by
  simpa only [(hf.2.2.2.1 t ht).1, sub_zero] using hf.norm_sub_le ht x 0

private lemma IsContPolyC11Perturbation.norm_taylor_sub_le {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) {t : ℝ} (ht : 1 ≤ t) (x y : X) :
    ‖f t y - f t x - fderiv ℝ (f t) x (y - x)‖ ≤ (L / t ^ (1 + 5 * ε)) * ‖y - x‖ ^ 2 := by
  have hC : 0 ≤ L / t ^ (1 + 5 * ε) :=
    div_nonneg hf.2.1.le (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _).le
  simpa only [sq, mul_assoc] using norm_sub_fderiv_le_of_ball (F := f t) (L := fderiv ℝ (f t))
    (L₀ := fderiv ℝ (f t) x) (C := (L / t ^ (1 + 5 * ε)) * ‖y - x‖)
    (fun z _ ↦ ((hf.contDiff_apply ht).differentiable one_ne_zero z).hasFDerivAt)
    (fun z hz ↦ (hf.2.2.2.2.2 t ht z x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hC))

/-- Quadratic bound `‖f t x‖ ≤ (L / t ^ (1 + 5 * ε)) * ‖x‖ ^ 2` for `t ≥ 1`. -/
lemma IsContPolyC11Perturbation.norm_le_sq {ε η L : ℝ} {f : ℝ → X → X}
    (hf : IsContPolyC11Perturbation ε η L f) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    ‖f t x‖ ≤ (L / t ^ (1 + 5 * ε)) * ‖x‖ ^ 2 := by
  simpa only [(hf.2.2.2.1 t ht).1, (hf.2.2.2.1 t ht).2, zero_apply, sub_zero] using
    hf.norm_taylor_sub_le ht 0 x

/-- Semilinear flow `φ(t, s; x)` of `x' = A(t) x + f(t, x)` on `[1, ∞)` (`\eqref{def-phi}`). -/
noncomputable def semilinearFlow (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (t s : ℝ) (x : X) : X :=
  @Classical.epsilon (ℝ → X) ⟨fun _ ↦ x⟩
    (fun u ↦ u s = x ∧ IsSemilinearODESolOnIciOne A f u) t

lemma semilinearFlow_def (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (t s : ℝ) (x : X) :
    semilinearFlow A f t s x = @Classical.epsilon (ℝ → X) ⟨fun _ ↦ x⟩
      (fun u ↦ u s = x ∧ IsSemilinearODESolOnIciOne A f u) t := by rfl

/-- Variational propagator `Φ(t, s; x)` along `semilinearFlow A f · s x` (`\eqref{dphi}`). -/
noncomputable def semilinearVarOp (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (t s : ℝ) (x : X) :
    X →L[ℝ] X :=
  contLinearEvol (fun r ↦ A r + fderiv ℝ (f r) (semilinearFlow A f r s x)) t s

lemma semilinearVarOp_def (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (t s : ℝ) (x : X) :
    semilinearVarOp A f t s x =
      contLinearEvol (fun r ↦ A r + fderiv ℝ (f r) (semilinearFlow A f r s x)) t s := by rfl

/-- Time-one perturbation `g_n(x) = φ(n + 1, n; x) - T(n + 1, n) x`
(`\eqref{eq: def gn cont case}`). -/
noncomputable def contTimeOnePerturbation (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X)
    (n : ℕ+) (x : X) : X :=
  semilinearFlow A f ((n : ℝ) + 1) (n : ℝ) x - contLinearEvol A ((n : ℝ) + 1) (n : ℝ) x

lemma contTimeOnePerturbation_def (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X) (n : ℕ+) (x : X) :
    contTimeOnePerturbation A f n x =
      semilinearFlow A f ((n : ℝ) + 1) (n : ℝ) x -
        contLinearEvol A ((n : ℝ) + 1) (n : ℝ) x := by rfl

@[simp] lemma contTimeOnePerturbation_apply (A : ℝ → (X →L[ℝ] X)) (f : ℝ → X → X)
    (n : ℕ+) (x : X) :
    contTimeOnePerturbation A f n x =
      semilinearFlow A f ((n : ℝ) + 1) (n : ℝ) x -
        contLinearEvol A ((n : ℝ) + 1) (n : ℝ) x := by rfl

end Defs

/-! ### 2. Global existence, uniqueness, and Duhamel identity for `semilinearFlow` -/

section FlowExistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma uIcc_subset_Icc_of_mem {c d s τ : ℝ} (hs : s ∈ Icc c d) (hτ : τ ∈ Icc c d) :
    uIcc s τ ⊆ Icc c d := by
  have hcd := uIcc_of_le (hs.1.trans hs.2)
  rw [← hcd]; exact uIcc_subset_uIcc (by rwa [hcd]) (by rwa [hcd])

private lemma abs_sub_le_sub_of_mem_Icc {c d s τ : ℝ} (hs : s ∈ Icc c d) (hτ : τ ∈ Icc c d) :
    |τ - s| ≤ d - c :=
  abs_sub_le_iff.mpr ⟨by linarith [hτ.2, hs.1], by linarith [hτ.1, hs.2]⟩

private lemma continuousOn_evol_fst {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (s : ℝ) :
    ContinuousOn (fun r ↦ contLinearEvol A r s) (Ici 1) :=
  fun _ hr ↦ (contLinearEvol_hasDerivAt_fst hA hr s).continuousAt.continuousWithinAt

private lemma continuousOn_evol_snd {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (t : ℝ) :
    ContinuousOn (fun r ↦ contLinearEvol A t r) (Ici 1) :=
  fun _ hr ↦ (contLinearEvol_hasDerivAt_snd hA t hr).continuousAt.continuousWithinAt

private lemma gronwall_two_sided {φ : ℝ → ℝ} {c d s : ℝ} (δ : ℝ) {L : ℝ} (hs : s ∈ Icc c d)
    (hφ_cont : ContinuousOn φ (Icc c d)) (hφ_nn : ∀ τ ∈ Icc c d, 0 ≤ φ τ)
    (hL : 0 ≤ L) (hineq : ∀ τ ∈ Icc c d, φ τ ≤ δ + L * |∫ r in s..τ, φ r|) :
    ∀ τ ∈ Icc c d, φ τ ≤ δ * Real.exp (L * |τ - s|) := by
  intro τ hτ; rcases le_total s τ with hsτ | hτs
  · rw [abs_of_nonneg (sub_nonneg.mpr hsτ)]
    have hsub : Icc s τ ⊆ Icc c d := Icc_subset_Icc hs.1 hτ.2
    refine TauCeti.le_mul_exp_of_le_add_mul_integral (hφ_cont.mono hsub) hL (fun r hr ↦ ?_) τ
      ⟨hsτ, le_rfl⟩
    have hnn : 0 ≤ ∫ u in s..r, φ u :=
      intervalIntegral.integral_nonneg hr.1 fun u hu ↦ hφ_nn u (hsub ⟨hu.1, hu.2.trans hr.2⟩)
    simpa only [abs_of_nonneg hnn] using hineq r (hsub hr)
  · rw [abs_of_nonpos (sub_nonpos.mpr hτs), neg_sub]
    have hle := TauCeti.le_mul_exp_of_le_add_mul_integral (φ := fun u ↦ φ (-u)) (a := -s) (b := -τ)
      (c := δ) (K := L) (hφ_cont.comp continuous_neg.continuousOn fun u hu ↦
        ⟨by linarith [hτ.1, hu.2], by linarith [hu.1, hs.2]⟩)
      hL (fun u hu ↦ ?_) (-τ) ⟨neg_le_neg hτs, le_rfl⟩
    · simpa only [neg_neg, neg_sub_neg] using hle
    · have hmu : -u ∈ Icc c d := ⟨by linarith [hτ.1, hu.2], by linarith [hu.1, hs.2]⟩
      have heq : ∫ r in s..(-u), φ r = -∫ r in (-s)..u, φ (-r) := by
        rw [intervalIntegral.integral_comp_neg (a := -s) (b := u) (f := φ), neg_neg]
        exact intervalIntegral.integral_symm (-u) s
      have hnn : 0 ≤ ∫ r in (-s)..u, φ (-r) := intervalIntegral.integral_nonneg hu.1 fun r hr ↦
        hφ_nn (-r) ⟨by linarith [hτ.1, hr.2, hu.2], by linarith [hu.1, hr.1, hs.2]⟩
      have h1 := hineq (-u) hmu; rwa [heq, abs_neg, abs_of_nonneg hnn] at h1

private lemma norm_integral_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {φ : ℝ → ℝ} {s σ C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hφ : ContinuousOn φ (uIcc s σ)) (hae : ∀ r ∈ Ι s σ, ‖g r‖ ≤ C₀ + L * φ r) :
    ‖∫ r in s..σ, g r‖ ≤ C₀ * |σ - s| + L * |∫ r in s..σ, φ r| := by
  have hintC : IntervalIntegrable (fun _ : ℝ ↦ C₀) volume s σ := intervalIntegrable_const
  have hintL : IntervalIntegrable (fun r : ℝ ↦ L * φ r) volume s σ :=
    hφ.intervalIntegrable.const_mul L
  have h1 := intervalIntegral.norm_integral_le_abs_of_norm_le
    ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall hae)) (hintC.add hintL)
  rw [intervalIntegral.integral_add hintC hintL, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h1
  exact h1.trans ((abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul, abs_of_nonneg hC₀, mul_comm]) (by rw [abs_mul, abs_of_nonneg hL])))

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} {c d t s : ℝ} (ht : t ∈ Icc c d)
    (hs : s ∈ Icc c d) (hg : ∀ r ∈ Icc c d, HasDerivWithinAt g (g' r) (Icc c d) r)
    (hg' : ContinuousOn g' (Icc c d)) : ∫ r in s..t, g' r = g t - g s := by
  have hle (a b : ℝ) (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) (hab : a ≤ b) :
      ∫ r in a..b, g' r = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun r hr ↦ (hg r ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc ha.1 hb.2))
      (fun r hr ↦ (hg r ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩).hasDerivAt
        (Icc_mem_nhds (ha.1.trans_lt hr.1) (hr.2.trans_le hb.2)))
      (hg'.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2)).intervalIntegrable
  rcases le_total s t with hst | hts
  · exact hle s t hs ht hst
  · rw [intervalIntegral.integral_symm, hle t s ht hs hts, neg_sub]

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hg : ∀ r : ℝ, 1 ≤ r → HasDerivWithinAt g (g' r) (Ici 1) r)
    (hg' : ContinuousOn g' (Ici 1)) : ∫ r in s..t, g' r = g t - g s :=
  integral_eq_sub_of_hasDerivWithinAt_Icc (c := 1) (d := max s t) ⟨ht, le_max_right s t⟩
    ⟨hs, le_max_left s t⟩ (fun r hr ↦ (hg r hr.1).mono fun _ h ↦ h.1) (hg'.mono fun _ h ↦ h.1)

private theorem exists_global_nonaut_ode {v : ℝ → X → X}
    (hv_cont : Continuous (Function.uncurry v)) {k : ℝ} (hk : 0 < k)
    (hv_lip : ∀ r : ℝ, ∀ y z : X, ‖v r y - v r z‖ ≤ k * ‖y - z‖)
    (hv_zero : ∀ r : ℝ, v r 0 = 0) (s : ℝ) (x : X) :
    ∃ γ : ℝ → X, γ s = x ∧ ∀ t : ℝ, HasDerivAt γ (v t (γ t)) t := by
  let curve (u : ℝ →ᵇ X) (t : ℝ) : X := x + Real.cosh (2 * k * (t - s)) • u t
  have hvc (u : ℝ →ᵇ X) : Continuous (fun r ↦ v r (curve u r)) :=
    hv_cont.comp (continuous_id.prodMk
      (continuous_const.add ((Real.continuous_cosh.comp (by fun_prop)).smul u.continuous)))
  let pMap (u : ℝ →ᵇ X) (t : ℝ) : X :=
    (Real.cosh (2 * k * (t - s)))⁻¹ • ∫ r in s..t, v r (curve u r)
  have hcosh_bd (F : ℝ → X) {C : ℝ} (hC : 0 ≤ C) (t : ℝ)
      (hpt : ∀ r : ℝ, ‖F (r + s)‖ ≤ k * C * Real.cosh (2 * k * r)) :
      ‖(Real.cosh (2 * k * (t - s)))⁻¹ • ∫ r in s..t, F r‖ ≤ C / 2 := by
    have hcosh : 0 < Real.cosh (2 * k * (t - s)) := Real.cosh_pos _
    have hshift : ∫ r in s..t, F r = ∫ r in (0 : ℝ)..(t - s), F (r + s) := by
      simpa only [zero_add, sub_add_cancel] using
        (intervalIntegral.integral_comp_add_right F s (a := 0) (b := t - s)).symm
    have hint := TauCeti.norm_intervalIntegral_le_cosh (k := 2 * k) (C := k * C)
      (by positivity) (by positivity) (t - s) (.of_forall hpt)
    rw [← hshift, abs_of_pos (by positivity)] at hint
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcosh), inv_mul_le_iff₀ hcosh]
    exact hint.trans_eq (by field_simp [hk.ne'])
  let P (u : ℝ →ᵇ X) : ℝ →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup (pMap u)
    ((Continuous.inv₀ (by fun_prop) fun t ↦ (Real.cosh_pos _).ne').smul
      (intervalIntegral.continuous_primitive (fun a b ↦ (hvc u).intervalIntegrable a b) s))
    ((‖x‖ + ‖u‖) / 2) fun t ↦ hcosh_bd _ (by positivity) t fun r ↦ by
      have h0 : ‖v (r + s) (curve u (r + s))‖ ≤ k * ‖curve u (r + s)‖ := by
        simpa only [hv_zero (r + s), sub_zero] using hv_lip (r + s) (curve u (r + s)) 0
      have hc : ‖curve u (r + s)‖ ≤ (‖x‖ + ‖u‖) * Real.cosh (2 * k * r) := by
        refine (norm_add_le _ _).trans ?_
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le, add_mul]
        exact add_le_add (le_mul_of_one_le_right (norm_nonneg x) (Real.one_le_cosh _))
          ((mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.cosh_pos _).le).trans_eq
            (mul_comm _ _))
      exact (h0.trans (mul_le_mul_of_nonneg_left hc hk.le)).trans_eq (mul_assoc _ _ _).symm
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have hdiff := hcosh_bd (fun r ↦ v r (curve u₁ r) - v r (curve u₂ r)) dist_nonneg t fun r ↦ by
      refine (hv_lip _ _ _).trans ?_
      rw [show curve u₁ (r + s) - curve u₂ (r + s) =
          Real.cosh (2 * k * r) • (u₁ (r + s) - u₂ (r + s)) by simp [curve, smul_sub],
        norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (u₁.dist_coe_le_dist _)
        (Real.cosh_pos _).le) hk.le).trans_eq (by ring)
    rw [intervalIntegral.integral_sub ((hvc u₁).intervalIntegrable _ _)
      ((hvc u₂).intervalIntegrable _ _), smul_sub] at hdiff
    rw [dist_eq_norm]; exact hdiff.trans_eq (by ring)
  let uStar : ℝ →ᵇ X := hcontr.fixedPoint P
  have hint_eq (t : ℝ) : curve uStar t = x + ∫ r in s..t, v r (curve uStar r) := by
    have hpt : pMap uStar t = uStar t := congrArg (· t) hcontr.fixedPoint_isFixedPt
    dsimp only [curve]; rw [← hpt]; dsimp only [pMap]; rw [smul_inv_smul₀ (Real.cosh_pos _).ne']
  exact ⟨curve uStar, by simpa using hint_eq s, fun t ↦
    ((intervalIntegral.integral_hasDerivAt_right ((hvc uStar).intervalIntegrable _ _)
      ((hvc uStar).stronglyMeasurableAtFilter _ _) (hvc uStar).continuousAt).const_add
      x).congr_of_eventuallyEq (.of_forall hint_eq)⟩

omit [CompleteSpace X] in
private lemma exists_lip_semilinear_on_Icc {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f) (N : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ∈ Icc 1 N, ∀ y z : X,
      ‖A r y + f r y - (A r z + f r z)‖ ≤ K * ‖y - z‖ := by
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.mono fun _ (hr : _ ∈ Icc 1 N) ↦ hr.1)
  refine ⟨max MA 0 + η, by linarith [le_max_right MA 0, hf.1], fun r hr y z ↦ ?_⟩
  rw [add_sub_add_comm, ← map_sub]
  have h1 : ‖A r (y - z)‖ ≤ max MA 0 * ‖y - z‖ := ((A r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hMA r hr).trans (le_max_left _ _)) (norm_nonneg _))
  exact (norm_add_le _ _).trans
    ((add_le_add h1 (hf.norm_sub_le_eta hε hr.1 y z)).trans_eq (add_mul _ _ _).symm)

private lemma eqOn_Icc_semilinear {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {N s : ℝ} (hs : s ∈ Icc 1 N) {u₁ u₂ : ℝ → X} (hinit : u₁ s = u₂ s)
    (hu₁ : ∀ t ∈ Icc 1 N, HasDerivWithinAt u₁ (A t (u₁ t) + f t (u₁ t)) (Icc 1 N) t)
    (hu₂ : ∀ t ∈ Icc 1 N, HasDerivWithinAt u₂ (A t (u₂ t) + f t (u₂ t)) (Icc 1 N) t) :
    EqOn u₁ u₂ (Icc 1 N) := by
  obtain ⟨K, hK, hlip⟩ := exists_lip_semilinear_on_Icc hA hε hf N
  have hc1 : ContinuousOn u₁ (Icc 1 N) := fun t ht ↦ (hu₁ t ht).continuousWithinAt
  have hc2 : ContinuousOn u₂ (Icc 1 N) := fun t ht ↦ (hu₂ t ht).continuousWithinAt
  have hcf (u : ℝ → X) (hc : ContinuousOn u (Icc 1 N)) :
      ContinuousOn (fun r ↦ A r (u r) + f r (u r)) (Icc 1 N) :=
    ((hA.mono fun _ (h : _ ∈ Icc 1 N) ↦ h.1).clm_apply hc).add
      (hf.2.2.1.continuousOn.comp (continuousOn_id.prodMk hc) fun _ h ↦ ⟨h.1, trivial⟩)
  have hgr := gronwall_two_sided (0 : ℝ) hs (hc1.sub hc2).norm (fun _ _ ↦ norm_nonneg _) hK.le
    fun τ hτ ↦ by
      have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hτ hs
        (fun r hr ↦ (hu₁ r hr).sub (hu₂ r hr)) ((hcf u₁ hc1).sub (hcf u₂ hc2))
      rw [show (u₁ - u₂) τ = ∫ r in s..τ, (A r (u₁ r) + f r (u₁ r) - (A r (u₂ r) + f r (u₂ r)))
        by simp [hint, hinit] ]
      simpa only [zero_mul, zero_add, Pi.sub_apply] using norm_integral_add_le
        (fun r ↦ A r (u₁ r) + f r (u₁ r) - (A r (u₂ r) + f r (u₂ r))) le_rfl hK.le
        ((hc1.sub hc2).norm.mono (uIcc_subset_Icc_of_mem hs hτ)) fun r hr ↦ by
          rw [zero_add]; exact hlip r (uIcc_subset_Icc_of_mem hs hτ (uIoc_subset_uIcc hr)) _ _
  intro t ht; exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hgr t ht))

private lemma exists_isSemilinearODESolOnIciOne {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {ε η L : ℝ} (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε)
    (hf : IsContPolyC11Perturbation ε η L f) {s : ℝ} (hs : 1 ≤ s) (x : X) :
    ∃ u : ℝ → X, u s = x ∧ IsSemilinearODESolOnIciOne A f u := by
  have hloc (N : ℝ) (hN : s ≤ N) : ∃ γ : ℝ → X, γ s = x ∧
      ∀ t ∈ Icc 1 N, HasDerivWithinAt γ (A t (γ t) + f t (γ t)) (Icc 1 N) t := by
    let cl (r : ℝ) : ℝ := min (max r 1) N
    have hcl_m (r : ℝ) : cl r ∈ Icc 1 N :=
      ⟨le_min (le_max_right r 1) (hs.trans hN), min_le_right _ _⟩
    have hcl_c : Continuous cl := (continuous_id.max continuous_const).min continuous_const
    obtain ⟨K, hK, hlip⟩ := exists_lip_semilinear_on_Icc hA hε hf N
    let v (r : ℝ) (y : X) : X := A (cl r) y + f (cl r) y
    have hvc : Continuous (Function.uncurry v) :=
      ((hA.comp_continuous (hcl_c.comp continuous_fst) fun p ↦ (hcl_m p.1).1).clm_apply
        continuous_snd).add (hf.2.2.1.continuousOn.comp_continuous
        ((hcl_c.comp continuous_fst).prodMk continuous_snd) fun p ↦ ⟨(hcl_m p.1).1, trivial⟩)
    obtain ⟨γ, hγs, hγd⟩ := exists_global_nonaut_ode hvc hK (fun r y z ↦ hlip (cl r) (hcl_m r) y z)
      (fun r ↦ by simp [v, (hf.2.2.2.1 (cl r) (hcl_m r).1).1]) s x
    exact ⟨γ, hγs, fun t ht ↦ by simpa only [v, cl, max_eq_left ht.1, min_eq_left ht.2] using
      (hγd t).hasDerivWithinAt⟩
  choose γ hγs hγd using hloc
  refine ⟨fun t ↦ γ (max t s) (le_max_right t s) t, hγs _ _, fun t ht ↦ ?_⟩
  let N := max t s + 1
  have hsN : s ≤ N := (le_max_right t s).trans (by linarith)
  have htN : t < N := (le_max_left t s).trans_lt (by linarith)
  have hu_eq (τ : ℝ) (hτ : τ ∈ Icc 1 N) : γ (max τ s) (le_max_right τ s) τ = γ N hsN τ :=
    eqOn_Icc_semilinear hA hε hf ⟨hs, le_max_right τ s⟩ ((hγs _ _).trans (hγs _ _).symm)
      (hγd _ _) (fun r hr ↦ (hγd N hsN r ⟨hr.1, hr.2.trans (max_le hτ.2 hsN)⟩).mono
        (Icc_subset_Icc_right (max_le hτ.2 hsN))) ⟨hτ.1, le_max_left τ s⟩
  have hmem : Icc 1 N ∈ 𝓝[Ici (1 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio N, isOpen_Iio, htN, fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
  have hd := (hγd N hsN t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin hmem
  rw [← hu_eq t ⟨ht, htN.le⟩] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem hu_eq) (hu_eq t ⟨ht, htN.le⟩)

/-- Every trajectory `t ↦ semilinearFlow A f t s x` solves `x' = A(t) x + f(t, x)` on `[1, ∞)`. -/
theorem isSemilinearODESolOnIciOne_semilinearFlow {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {ε η L : ℝ} (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε)
    (hf : IsContPolyC11Perturbation ε η L f) {s : ℝ} (hs : 1 ≤ s) (x : X) :
    IsSemilinearODESolOnIciOne A f (fun t ↦ semilinearFlow A f t s x) := by
  have : Nonempty (ℝ → X) := ⟨fun _ ↦ x⟩
  exact (Classical.epsilon_spec (exists_isSemilinearODESolOnIciOne hA hε hf hs x)).2

/-- Diagonal identity `φ(t, t; x) = x` for `t ≥ 1`. -/
theorem semilinearFlow_self {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t : ℝ} (ht : 1 ≤ t) (x : X) : semilinearFlow A f t t x = x := by
  have : Nonempty (ℝ → X) := ⟨fun _ ↦ x⟩
  exact (Classical.epsilon_spec (exists_isSemilinearODESolOnIciOne hA hε hf ht x)).1

/-- Uniqueness on `[1, ∞)`: any solution of `x' = A(t) x + f(t, x)` equals `φ(t, s; x(s))`. -/
theorem IsSemilinearODESolOnIciOne.eq_semilinearFlow {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {ε η L : ℝ} (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε)
    (hf : IsContPolyC11Perturbation ε η L f) {x : ℝ → X}
    (hx : IsSemilinearODESolOnIciOne A f x) {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    x t = semilinearFlow A f t s (x s) :=
  eqOn_Icc_semilinear hA hε hf (N := max s t) ⟨hs, le_max_left s t⟩
    (semilinearFlow_self hA hε hf hs (x s)).symm (fun r hr ↦ (hx r hr.1).mono fun _ h ↦ h.1)
    (fun r hr ↦ (isSemilinearODESolOnIciOne_semilinearFlow hA hε hf hs (x s) r hr.1).mono
      fun _ h ↦ h.1) ⟨ht, le_max_right s t⟩

/-- Zero preservation `φ(t, s; 0) = 0` for `t, s ≥ 1`. -/
theorem semilinearFlow_zero {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) : semilinearFlow A f t s 0 = 0 := by
  have hzero : IsSemilinearODESolOnIciOne A f (fun _ ↦ 0) := fun r hr ↦ by
    simpa only [map_zero, (hf.2.2.2.1 r hr).1, add_zero] using
      hasDerivWithinAt_const r (Ici 1) (0 : X)
  exact (hzero.eq_semilinearFlow hA hε hf ht hs).symm

/-- Cocycle identity `φ(t, r; φ(r, s; x)) = φ(t, s; x)` for `t, r, s ≥ 1`. -/
theorem semilinearFlow_comp {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t r s : ℝ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hs : 1 ≤ s) (x : X) :
    semilinearFlow A f t r (semilinearFlow A f r s x) = semilinearFlow A f t s x :=
  ((isSemilinearODESolOnIciOne_semilinearFlow hA hε hf hs x).eq_semilinearFlow
    hA hε hf ht hr).symm

/-- Variation-of-constants formula `\eqref{def-phi}` for `t, s ≥ 1`. -/
theorem semilinearFlow_eq_duhamel {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : X) :
    semilinearFlow A f t s x = contLinearEvol A t s x +
      ∫ r in s..t, contLinearEvol A t r (f r (semilinearFlow A f r s x)) := by
  have hsol := isSemilinearODESolOnIciOne_semilinearFlow hA hε hf hs x
  have hcg' := (continuousOn_evol_snd hA t).clm_apply (hf.2.2.1.continuousOn.comp
    (continuousOn_id.prodMk fun r hr ↦ (hsol r hr).continuousWithinAt) fun _ hr ↦ ⟨hr, trivial⟩)
  have hd (r : ℝ) (hr : 1 ≤ r) : HasDerivWithinAt
      (fun τ ↦ contLinearEvol A t τ (semilinearFlow A f τ s x))
      (contLinearEvol A t r (f r (semilinearFlow A f r s x))) (Ici 1) r := by
    simpa only [neg_apply, ContinuousLinearMap.comp_apply, map_add, neg_add_cancel_left] using
      ((contLinearEvol_hasDerivAt_snd hA t hr).hasDerivWithinAt (s := Ici 1)).clm_apply (hsol r hr)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici_one ht hs hd hcg'
  rw [contLinearEvol_self_apply hA t, semilinearFlow_self hA hε hf hs x] at hint
  exact eq_add_of_sub_eq' hint.symm

end FlowExistence

/-! ### 3. Variational operator, spatial Fréchet derivative, and joint `C¹` regularity -/

section Smoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuousOn_flow_Ici {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {s : ℝ} (hs : 1 ≤ s) (x : X) : ContinuousOn (fun r ↦ semilinearFlow A f r s x) (Ici 1) :=
  fun r hr ↦ (isSemilinearODESolOnIciOne_semilinearFlow hA hε hf hs x r hr).continuousWithinAt

private lemma continuousOn_varD {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {s : ℝ} (hs : 1 ≤ s) (x : X) :
    ContinuousOn (fun r ↦ fderiv ℝ (f r) (semilinearFlow A f r s x)) (Ici 1) :=
  hf.continuousOn_fderiv.comp
    (continuousOn_id.prodMk (continuousOn_flow_Ici hA hε hf hs x)) fun _ hr ↦ ⟨hr, trivial⟩

private lemma intervalIntegrable_duhamelFlow {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {s : ℝ} (hs : 1 ≤ s) (w : X) {σ a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun r ↦ contLinearEvol A σ r (f r (semilinearFlow A f r s w)))
      volume a b :=
  (((continuousOn_evol_snd hA σ).clm_apply (hf.2.2.1.continuousOn.comp
    (continuousOn_id.prodMk (continuousOn_flow_Ici hA hε hf hs w))
    fun _ hr ↦ ⟨hr, trivial⟩)).mono
    fun _ (hr : _ ∈ uIcc a b) ↦ (le_min ha hb).trans hr.1).intervalIntegrable

private lemma intervalIntegrable_duhamelOp {A D : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hD : ContinuousOn D (Ici 1)) (t s : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun r ↦ (contLinearEvol A t r).comp
      ((D r).comp (contLinearEvol (fun q ↦ A q + D q) r s))) volume a b := by
  have hsub : uIcc a b ⊆ Ici 1 := fun _ hr ↦ (le_min ha hb).trans hr.1
  exact (((ContinuousLinearMap.compL ℝ X X X).continuous.comp_continuousOn
    ((continuousOn_evol_snd hA t).mono hsub)).clm_apply
    (((ContinuousLinearMap.compL ℝ X X X).continuous.comp_continuousOn (hD.mono hsub)).clm_apply
      ((continuousOn_evol_fst (continuousOn_add_fun hA hD) s).mono hsub))).intervalIntegrable

private lemma intervalIntegrable_duhamelVarOp {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (t : ℝ) {s a b : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : X) :
    IntervalIntegrable (fun r ↦ (contLinearEvol A t r).comp
      ((fderiv ℝ (f r) (semilinearFlow A f r s x)).comp (semilinearVarOp A f r s x)))
      volume a b :=
  intervalIntegrable_duhamelOp hA (continuousOn_varD hA hε hf hs x) t s ha hb

private lemma exists_bound_contLinearEvol_on_Icc {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) {c d : ℝ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc c d, ∀ r ∈ Icc c d, ‖contLinearEvol A τ r‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun τ ↦ contLinearEvol A τ 1)
    (continuous_iff_continuousAt.mpr fun τ ↦
      ((isLinearODEEvol_contLinearEvol hA).hasDerivAt_fst τ 1).continuousAt).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r ↦ contLinearEvol A 1 r)
    (continuous_iff_continuousAt.mpr fun r ↦ ((isLinearODEEvol_contLinearEvol hA).hasDerivAt_snd
      (continuous_clampIciOne hA) 1 r).continuousAt).continuousOn
  refine ⟨max M₁ 0 * max M₂ 0, by positivity, fun τ hτ r hr ↦ ?_⟩
  rw [← contLinearEvol_comp hA τ 1 r]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    ((hM₁ τ hτ).trans (le_max_left _ _)) ((hM₂ r hr).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

private lemma semilinearFlow_lipschitzOn_Icc {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {c d : ℝ} (hc1 : 1 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc c d, ∀ τ ∈ Icc c d, ∀ y z : X,
      ‖semilinearFlow A f τ s y - semilinearFlow A f τ s z‖ ≤ C * ‖y - z‖ := by
  obtain ⟨MT, hMT_nn, hMT⟩ := exists_bound_contLinearEvol_on_Icc hA (c := c) (d := d)
  have hη : 0 < η := hf.1
  refine ⟨MT * Real.exp (MT * η * max (d - c) 0), by positivity, fun s hs τ hτ y z ↦ ?_⟩
  have hsub : Icc c d ⊆ Ici 1 := fun _ hr ↦ hc1.trans hr.1
  have hc_y := (continuousOn_flow_Ici hA hε hf (hsub hs) y).mono hsub
  have hc_z := (continuousOn_flow_Ici hA hε hf (hsub hs) z).mono hsub
  have hgr := gronwall_two_sided (MT * ‖y - z‖) hs (hc_y.sub hc_z).norm (fun _ _ ↦ norm_nonneg _)
    (by positivity : 0 ≤ MT * η) (fun σ hσ ↦ ?_) τ hτ
  · have hdist := (abs_sub_le_sub_of_mem_Icc hs hτ).trans (le_max_left (d - c) 0)
    exact (hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hdist (by positivity))) (by positivity))).trans_eq (by ring)
  · have hsub_u := uIcc_subset_Icc_of_mem hs hσ; dsimp only [Pi.sub_apply]
    rw [semilinearFlow_eq_duhamel hA hε hf (hsub hσ) (hsub hs) y,
      semilinearFlow_eq_duhamel hA hε hf (hsub hσ) (hsub hs) z, add_sub_add_comm, ← map_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_duhamelFlow hA hε hf (hsub hs) y (hsub hs) (hsub hσ))
        (intervalIntegrable_duhamelFlow hA hε hf (hsub hs) z (hsub hs) (hsub hσ))]
    refine (norm_add_le _ _).trans (add_le_add (((contLinearEvol A σ s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hMT σ hσ s hs) (norm_nonneg _))) ?_)
    simpa only [zero_mul, zero_add, Pi.sub_apply] using norm_integral_add_le
      (fun r ↦ contLinearEvol A σ r (f r (semilinearFlow A f r s y)) -
        contLinearEvol A σ r (f r (semilinearFlow A f r s z))) le_rfl (mul_nonneg hMT_nn hη.le)
      ((hc_y.sub hc_z).norm.mono hsub_u) fun r hr ↦ by
        have hrm := hsub_u (uIoc_subset_uIcc hr)
        rw [← map_sub, zero_add]; dsimp only [Pi.sub_apply]
        exact (((contLinearEvol A σ r).le_opNorm _).trans (mul_le_mul (hMT σ hσ r hrm)
          (hf.norm_sub_le_eta hε (hsub hrm) _ _) (norm_nonneg _) hMT_nn)).trans_eq (by ring)

private lemma contLinearEvol_add_eq_duhamel {A D : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) (hD : ContinuousOn D (Ici 1)) {t s : ℝ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) :
    contLinearEvol (fun r ↦ A r + D r) t s = contLinearEvol A t s +
      ∫ r in s..t, (contLinearEvol A t r).comp
        ((D r).comp (contLinearEvol (fun q ↦ A q + D q) r s)) := by
  have hAD := continuousOn_add_fun hA hD
  have hcg' : ContinuousOn (fun r ↦ (contLinearEvol A t r).comp
      ((D r).comp (contLinearEvol (fun q ↦ A q + D q) r s))) (Ici 1) :=
    ((ContinuousLinearMap.compL ℝ X X X).continuous.comp_continuousOn
      (continuousOn_evol_snd hA t)).clm_apply
      (((ContinuousLinearMap.compL ℝ X X X).continuous.comp_continuousOn hD).clm_apply
        (continuousOn_evol_fst hAD s))
  have hd (r : ℝ) (hr : 1 ≤ r) : HasDerivWithinAt
      (fun τ ↦ (contLinearEvol A t τ).comp (contLinearEvol (fun q ↦ A q + D q) τ s))
      ((contLinearEvol A t r).comp ((D r).comp (contLinearEvol (fun q ↦ A q + D q) r s)))
      (Ici 1) r :=
    (((contLinearEvol_hasDerivAt_snd hA t hr).clm_comp
      (contLinearEvol_hasDerivAt_fst hAD hr s)).congr_deriv
        (by ext v; simp [ContinuousLinearMap.comp_apply])).hasDerivWithinAt
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici_one ht hs hd hcg'
  rw [contLinearEvol_self hA t, ContinuousLinearMap.id_comp, contLinearEvol_self hAD s,
    ContinuousLinearMap.comp_id] at hint
  exact eq_add_of_sub_eq' hint.symm

/-- Variation-of-constants equation `\eqref{dphi}` for the variational propagator `Φ(t, s; x)`. -/
theorem semilinearVarOp_eq_duhamel {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : X) :
    semilinearVarOp A f t s x = contLinearEvol A t s +
      ∫ r in s..t, (contLinearEvol A t r).comp
        ((fderiv ℝ (f r) (semilinearFlow A f r s x)).comp (semilinearVarOp A f r s x)) :=
  contLinearEvol_add_eq_duhamel hA (continuousOn_varD hA hε hf hs x) ht hs

private lemma varEvol_norm_le_on_Icc {A D : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hD : ContinuousOn D (Ici 1)) {c d s M0 Lη : ℝ} (hc1 : 1 ≤ c) (hs : s ∈ Icc c d)
    (hLη : 0 ≤ Lη) (hT : ∀ τ ∈ Icc c d, ∀ r ∈ Icc c d, ‖contLinearEvol A τ r‖ ≤ M0)
    (hTD : ∀ τ ∈ Icc c d, ∀ r ∈ Icc c d, ‖contLinearEvol A τ r‖ * ‖D r‖ ≤ Lη) :
    ∀ τ ∈ Icc c d, ‖contLinearEvol (fun r ↦ A r + D r) τ s‖ ≤ M0 * Real.exp (Lη * |τ - s|) := by
  have hsub : Icc c d ⊆ Ici 1 := fun _ hr ↦ hc1.trans hr.1
  have hcE := (continuousOn_evol_fst (continuousOn_add_fun hA hD) s).mono hsub
  refine gronwall_two_sided M0 hs hcE.norm (fun _ _ ↦ norm_nonneg _) hLη fun τ hτ ↦ ?_
  rw [contLinearEvol_add_eq_duhamel hA hD (hsub hτ) (hsub hs)]
  refine (norm_add_le _ _).trans (add_le_add (hT τ hτ s hs) ?_)
  simpa only [zero_mul, zero_add] using norm_integral_add_le (fun r ↦
      (contLinearEvol A τ r).comp ((D r).comp (contLinearEvol (fun q ↦ A q + D q) r s)))
    le_rfl hLη (hcE.norm.mono (uIcc_subset_Icc_of_mem hs hτ)) fun r hr ↦ by
      have hrm := uIcc_subset_Icc_of_mem hs hτ (uIoc_subset_uIcc hr); rw [zero_add]
      exact (opNorm_comp₃_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (hTD τ hτ r hrm) (norm_nonneg _))

private lemma varEvol_sub_norm_le_on_Icc {A D₁ D₂ : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hD₁ : ContinuousOn D₁ (Ici 1)) (hD₂ : ContinuousOn D₂ (Ici 1)) {c d s Δ Lη : ℝ}
    (hc1 : 1 ≤ c) (hs : s ∈ Icc c d) (hΔ : 0 ≤ Δ) (hLη : 0 ≤ Lη)
    (hTD₁ : ∀ τ ∈ Icc c d, ∀ r ∈ Icc c d, ‖contLinearEvol A τ r‖ * ‖D₁ r‖ ≤ Lη)
    (hdiff : ∀ τ ∈ Icc c d, ∀ r ∈ Icc c d,
      ‖contLinearEvol A τ r‖ * ‖D₁ r - D₂ r‖ *
        ‖contLinearEvol (fun q ↦ A q + D₂ q) r s‖ ≤ Δ) :
    ∀ τ ∈ Icc c d, ‖contLinearEvol (fun r ↦ A r + D₁ r) τ s -
        contLinearEvol (fun r ↦ A r + D₂ r) τ s‖ ≤ (Δ * (d - c)) * Real.exp (Lη * |τ - s|) := by
  have hsub : Icc c d ⊆ Ici 1 := fun _ hr ↦ hc1.trans hr.1
  let E₁ (r : ℝ) := contLinearEvol (fun q ↦ A q + D₁ q) r s
  let E₂ (r : ℝ) := contLinearEvol (fun q ↦ A q + D₂ q) r s
  have hc₁ : ContinuousOn E₁ (Icc c d) :=
    (continuousOn_evol_fst (continuousOn_add_fun hA hD₁) s).mono hsub
  have hc₂ : ContinuousOn E₂ (Icc c d) :=
    (continuousOn_evol_fst (continuousOn_add_fun hA hD₂) s).mono hsub
  refine gronwall_two_sided (Δ * (d - c)) hs (hc₁.sub hc₂).norm (fun _ _ ↦ norm_nonneg _) hLη
    fun τ hτ ↦ ?_
  have hsub_u := uIcc_subset_Icc_of_mem hs hτ; let T := contLinearEvol A τ; change ‖E₁ τ - E₂ τ‖ ≤ _
  let g (r : ℝ) := (T r).comp ((D₁ r).comp (E₁ r)) - (T r).comp ((D₂ r).comp (E₂ r))
  rw [show E₁ τ - E₂ τ = ∫ r in s..τ, g r by
    dsimp only [E₁, E₂, T, g]
    rw [contLinearEvol_add_eq_duhamel hA hD₁ (hsub hτ) (hsub hs),
      contLinearEvol_add_eq_duhamel hA hD₂ (hsub hτ) (hsub hs), add_sub_add_left_eq_sub,
      intervalIntegral.integral_sub (intervalIntegrable_duhamelOp hA hD₁ τ s (hsub hs) (hsub hτ))
        (intervalIntegrable_duhamelOp hA hD₂ τ s (hsub hs) (hsub hτ)) ] ]
  refine (norm_integral_add_le g hΔ hLη ((hc₁.sub hc₂).norm.mono hsub_u) fun r hr ↦ ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left (abs_sub_le_sub_of_mem_Icc hs hτ) hΔ) le_rfl)
  have hrm := hsub_u (uIoc_subset_uIcc hr)
  rw [show g r = (T r).comp ((D₁ r - D₂ r).comp (E₂ r)) + (T r).comp ((D₁ r).comp (E₁ r - E₂ r)) by
    ext v; simp [g, ContinuousLinearMap.comp_apply] ]
  exact (norm_add_le _ _).trans (add_le_add ((opNorm_comp₃_le _ _ _).trans (hdiff τ hτ r hrm))
    ((opNorm_comp₃_le _ _ _).trans (mul_le_mul_of_nonneg_right (hTD₁ τ hτ r hrm) (norm_nonneg _))))

/-- Spatial Fréchet derivative of the semilinear flow (`\eqref{dphi}`). -/
theorem hasFDerivAt_semilinearFlow {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : X) :
    HasFDerivAt (fun y ↦ semilinearFlow A f t s y) (semilinearVarOp A f t s x) x := by
  let c := min s t; let d := max s t; have hc1 : 1 ≤ c := le_min hs ht
  have hsub : Icc c d ⊆ Ici 1 := fun _ hr ↦ hc1.trans hr.1
  obtain ⟨MT, hMT_nn, hMT⟩ := exists_bound_contLinearEvol_on_Icc hA (c := c) (d := d)
  obtain ⟨Clip, hClip_nn, hClip⟩ := semilinearFlow_lipschitzOn_Icc hA hε hf hc1 (d := d)
  have hη : 0 < η := hf.1; have hL : 0 < L := hf.2.1
  have hcd_nn : 0 ≤ d - c := sub_nonneg.mpr min_le_max
  let C := MT * (d - c) * L * Clip ^ 2 * Real.exp (MT * η * (d - c))
  have hC_nn : 0 ≤ C := by positivity
  have hquad (h : X) : ‖semilinearFlow A f t s (x + h) - semilinearFlow A f t s x -
      semilinearVarOp A f t s x h‖ ≤ C * ‖h‖ ^ 2 := by
    let φ := semilinearFlow A f; let Φ := semilinearVarOp A f; let T := contLinearEvol A
    let R (τ : ℝ) : X := φ τ s (x + h) - φ τ s x - Φ τ s x h
    have hc_Φ : ContinuousOn (fun τ ↦ Φ τ s x) (Icc c d) :=
      (continuousOn_evol_fst (continuousOn_add_fun hA (continuousOn_varD hA hε hf hs x)) s).mono
        hsub
    have hc_R : ContinuousOn R (Icc c d) := (((continuousOn_flow_Ici hA hε hf hs (x + h)).mono
      hsub).sub ((continuousOn_flow_Ici hA hε hf hs x).mono hsub)).sub
      (hc_Φ.clm_apply continuousOn_const)
    have hgr := gronwall_two_sided (MT * L * Clip ^ 2 * ‖h‖ ^ 2 * (d - c)) left_mem_uIcc
      hc_R.norm (fun _ _ ↦ norm_nonneg _) (by positivity : 0 ≤ MT * η) (fun σ hσ ↦ ?_)
      t right_mem_uIcc
    · have hdist := abs_sub_le_sub_of_mem_Icc (c := c) (d := d) left_mem_uIcc right_mem_uIcc
      exact (hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hdist (by positivity))) (by positivity))).trans_eq
        (by dsimp only [C]; ring)
    · have hsub_u := uIcc_subset_Icc_of_mem (c := c) (d := d) left_mem_uIcc hσ
      have hint_op := intervalIntegrable_duhamelVarOp hA hε hf σ hs hs (hsub hσ) x
      have hint_v : IntervalIntegrable
          (fun r ↦ T σ r (fderiv ℝ (f r) (φ r s x) (Φ r s x h))) volume s σ :=
        ((((continuousOn_evol_snd hA σ).mono hsub).clm_apply
          (((continuousOn_varD hA hε hf hs x).mono hsub).clm_apply
            (hc_Φ.clm_apply continuousOn_const))).mono hsub_u).intervalIntegrable
      have hΦh : Φ σ s x h = T σ s h +
          ∫ r in s..σ, T σ r (fderiv ℝ (f r) (φ r s x) (Φ r s x h)) := by
        simpa only [add_apply, ContinuousLinearMap.intervalIntegral_apply hint_op h,
          ContinuousLinearMap.comp_apply] using
          congrArg (fun U : X →L[ℝ] X ↦ U h) (semilinearVarOp_eq_duhamel hA hε hf (hsub hσ) hs x)
      let g (r : ℝ) : X := T σ r (f r (φ r s (x + h))) - T σ r (f r (φ r s x)) -
        T σ r (fderiv ℝ (f r) (φ r s x) (Φ r s x h))
      have hint_f (w : X) := intervalIntegrable_duhamelFlow hA hε hf hs w (σ := σ) hs (hsub hσ)
      rw [show R σ = ∫ r in s..σ, g r by
        dsimp only [R, g, φ, Φ, T]
        rw [semilinearFlow_eq_duhamel hA hε hf (hsub hσ) hs (x + h),
          semilinearFlow_eq_duhamel hA hε hf (hsub hσ) hs x, hΦh, map_add,
          intervalIntegral.integral_sub ((hint_f (x + h)).sub (hint_f x)) hint_v,
          intervalIntegral.integral_sub (hint_f (x + h)) (hint_f x)]; abel]
      have h1 := norm_integral_add_le g (by positivity : 0 ≤ MT * L * Clip ^ 2 * ‖h‖ ^ 2)
        (by positivity : 0 ≤ MT * η) (hc_R.norm.mono hsub_u) fun r hr ↦ by
        have hrm := hsub_u (uIoc_subset_uIcc hr)
        rw [show g r = T σ r (f r (φ r s (x + h)) - f r (φ r s x) -
            fderiv ℝ (f r) (φ r s x) (φ r s (x + h) - φ r s x)) +
            T σ r (fderiv ℝ (f r) (φ r s x) (R r)) by
          dsimp only [g, R]; simp only [map_sub]; abel]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hlip_h : ‖φ r s (x + h) - φ r s x‖ ≤ Clip * ‖h‖ := by
            simpa only [add_sub_cancel_left] using hClip s left_mem_uIcc r hrm (x + h) x
          have hT1 := (hf.norm_taylor_sub_le (hsub hrm) (φ r s x) (φ r s (x + h))).trans
            (mul_le_mul_of_nonneg_right
              (div_le_self hL.le (Real.one_le_rpow (hsub hrm) (by linarith))) (sq_nonneg _))
          exact (((T σ r).le_opNorm _).trans (mul_le_mul (hMT σ hσ r hrm)
            (hT1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip_h 2)
              hL.le)) (norm_nonneg _) hMT_nn)).trans_eq (by ring)
        · have hfd : ‖fderiv ℝ (f r) (φ r s x)‖ ≤ η := (hf.2.2.2.2.1 r (hsub hrm) _).trans
            (div_le_self hη.le (Real.one_le_rpow (hsub hrm) (by linarith)))
          exact (((T σ r).le_opNorm _).trans (mul_le_mul (hMT σ hσ r hrm)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))) (norm_nonneg _) hMT_nn)).trans_eq
            (by ring)
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left
        (abs_sub_le_sub_of_mem_Icc (c := c) (d := d) left_mem_uIcc hσ) (by positivity)) le_rfl)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε₀ hε₀
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds (0 : X) (div_pos hε₀ (by linarith : 0 < C + 1))) fun h hh ↦ ?_
  rw [mem_ball_zero_iff] at hh
  calc _ ≤ (C * ‖h‖) * ‖h‖ := (hquad h).trans_eq (by ring)
    _ ≤ ((C + 1) * (ε₀ / (C + 1))) * ‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hh.le (norm_nonneg _) (by linarith)) (norm_nonneg _)
    _ = ε₀ * ‖h‖ := by rw [mul_div_cancel₀ _ (by linarith)]

/-- Explicit formula `fderiv ℝ (semilinearFlow A f t s) x = semilinearVarOp A f t s x`. -/
theorem fderiv_semilinearFlow {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : X) :
    fderiv ℝ (fun y ↦ semilinearFlow A f t s y) x = semilinearVarOp A f t s x :=
  (hasFDerivAt_semilinearFlow hA hε hf ht hs x).fderiv

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma continuousOn_of_cont_fst_lip_snd {E : Type*} [NormedAddCommGroup E] {F : ℝ × X → E}
    (hcont : ∀ x₀ : X, ContinuousOn (fun t ↦ F (t, x₀)) (Ici 1))
    (hlip : ∀ N : ℝ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 1 N, ∀ x y : X, ‖F (t, x) - F (t, y)‖ ≤ C * ‖x - y‖) :
    ContinuousOn F (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩; have ht₀' : 1 ≤ t₀ := ht₀
  rw [Metric.continuousWithinAt_iff]; intro δ hδ
  obtain ⟨C, hC_nn, hC⟩ := hlip (t₀ + 1) (by linarith)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousWithinAt_iff.mp (hcont x₀ t₀ ht₀')
    (δ / 2) (half_pos hδ)
  refine ⟨min (min 1 ρ) (δ / (2 * (C + 1))), by positivity, fun ⟨t, x⟩ ⟨ht, _⟩ hdist ↦ ?_⟩
  have h1 : max (dist t t₀) (dist x x₀) < min (min 1 ρ) (δ / (2 * (C + 1))) :=
    Prod.dist_eq.symm.trans_lt hdist
  have ht1 : |t - t₀| < 1 := by
    simpa only [Real.dist_eq] using (le_max_left _ _).trans_lt
      (h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have htρ : dist t t₀ < ρ :=
    (le_max_left _ _).trans_lt (h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hx : ‖x - x₀‖ < δ / (2 * (C + 1)) := by
    simpa only [dist_eq_norm] using (le_max_right _ _).trans_lt (h1.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  calc ‖F (t, x) - F (t₀, x₀)‖ ≤ ‖F (t, x) - F (t, x₀)‖ + ‖F (t, x₀) - F (t₀, x₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < C * (δ / (2 * (C + 1))) + δ / 2 := add_lt_add_of_le_of_lt
        ((hC t ⟨ht, by linarith [(abs_lt.mp ht1).2]⟩ x x₀).trans
          (mul_le_mul_of_nonneg_left hx.le hC_nn))
        (by simpa only [dist_eq_norm] using hρ_sub ht htρ)
    _ ≤ (C + 1) * (δ / (2 * (C + 1))) + δ / 2 := by gcongr; linarith
    _ = δ := by field_simp [show C + 1 ≠ 0 by linarith]; ring

omit [CompleteSpace X] in
private lemma contDiffOn_one_of_partials_Ici_one {F : ℝ × X → X} {vt : ℝ × X → X}
    {Lx : ℝ × X → (X →L[ℝ] X)}
    (hvt : ∀ t : ℝ, 1 ≤ t → ∀ x : X, HasDerivWithinAt (fun τ ↦ F (τ, x)) (vt (t, x)) (Ici 1) t)
    (hvt_cont : ContinuousOn vt (Ici (1 : ℝ) ×ˢ (univ : Set X)))
    (hLx : ∀ t : ℝ, 1 ≤ t → ∀ x : X, HasFDerivAt (fun y ↦ F (t, y)) (Lx (t, x)) x)
    (hLx_cont : ContinuousOn Lx (Ici (1 : ℝ) ×ˢ (univ : Set X))) :
    ContDiffOn ℝ 1 F (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  let D (p : ℝ × X) : (ℝ × X) →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ ℝ X).smulRight (vt p) + (Lx p).comp (ContinuousLinearMap.snd ℝ ℝ X)
  have hD_cont : ContinuousOn D (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × X) X
      (ContinuousLinearMap.fst ℝ ℝ X)).continuous.comp_continuousOn hvt_cont).add
      (((ContinuousLinearMap.compL ℝ (ℝ × X) X X).flip
        (ContinuousLinearMap.snd ℝ ℝ X)).continuous.comp_continuousOn hLx_cont)
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Ici 1).prod uniqueDiffOn_univ)]
  refine ⟨by simp, D, contDiffOn_zero.mpr hD_cont, fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hvt t ht x)) (half_pos hc))
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.continuousWithinAt_iff.mp
    (hLx_cont (t, x) ⟨ht, trivial⟩) (c / 2) (half_pos hc)
  refine Filter.eventually_of_mem
    (Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun _ hp ↦ hp⟩)
    fun ⟨τ, y⟩ ⟨hdist, hτ, _⟩ ↦ ?_
  have hm : max (dist τ t) (dist y x) < min δ₁ δ₂ := Prod.dist_eq.symm.trans_lt hdist
  have hτ₁ : dist τ t < δ₁ := (le_max_left _ _).trans_lt (hm.trans_le (min_le_left _ _))
  have hτ₂ : dist τ t < δ₂ := (le_max_left _ _).trans_lt (hm.trans_le (min_le_right _ _))
  have hy₂ : dist y x < δ₂ := (le_max_right _ _).trans_lt (hm.trans_le (min_le_right _ _))
  have hterm2 := norm_sub_fderiv_le_of_ball (F := fun z ↦ F (τ, z)) (L := fun z ↦ Lx (τ, z))
    (L₀ := Lx (t, x)) (x := x) (y := y) (C := c / 2) (fun z _ ↦ hLx τ hτ z) fun z hz ↦ by
      rw [← dist_eq_norm]
      have hz' : dist z x ≤ dist y x := by
        simpa only [dist_eq_norm] using mem_closedBall_iff_norm.mp hz
      exact (hδ₂_sub (x := (τ, z)) ⟨hτ, trivial⟩ (by
        rw [Prod.dist_eq]; exact max_lt hτ₂ (hz'.trans_lt hy₂))).le
  rw [show F (τ, y) - F (t, x) - D (t, x) ((τ, y) - (t, x)) =
      (F (τ, x) - F (t, x) - (τ - t) • vt (t, x)) + (F (τ, y) - F (τ, x) - Lx (t, x) (y - x)) by
    simp only [D, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub]; abel]
  calc _ ≤ (c / 2) * ‖τ - t‖ + (c / 2) * ‖y - x‖ :=
        (norm_add_le _ _).trans (add_le_add (hδ₁_sub ⟨hτ₁, hτ⟩) hterm2)
    _ ≤ (c / 2) * ‖(τ, y) - (t, x)‖ + (c / 2) * ‖(τ, y) - (t, x)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hc).le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (half_pos hc).le)
    _ = c * ‖(τ, y) - (t, x)‖ := by ring

/-- Joint `C¹` smoothness of `(t, x) ↦ T(t, 1) x` on `[1, ∞) × X`. -/
theorem contDiffOn_contLinearEvol_fst {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) :
    ContDiffOn ℝ 1 (fun p : ℝ × X ↦ contLinearEvol A p.1 1 p.2)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  have hT : ContinuousOn (fun p : ℝ × X ↦ contLinearEvol A p.1 1)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    (continuousOn_evol_fst hA 1).comp continuousOn_fst fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦ hp.1
  refine contDiffOn_one_of_partials_Ici_one (vt := fun p ↦ A p.1 (contLinearEvol A p.1 1 p.2))
    (Lx := fun p ↦ contLinearEvol A p.1 1)
    (fun t ht x ↦ by simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      ((contLinearEvol_hasDerivAt_fst hA ht 1).clm_apply (hasDerivAt_const t x)).hasDerivWithinAt)
    ((hA.comp continuousOn_fst fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦ hp.1).clm_apply
      (hT.clm_apply continuousOn_snd)) (fun t _ _ ↦ (contLinearEvol A t 1).hasFDerivAt) hT

/-- Joint `C¹` smoothness of `(t, x) ↦ T(1, t) x` on `[1, ∞) × X`. -/
theorem contDiffOn_contLinearEvol_snd {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) :
    ContDiffOn ℝ 1 (fun p : ℝ × X ↦ contLinearEvol A 1 p.1 p.2)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  have hT : ContinuousOn (fun p : ℝ × X ↦ contLinearEvol A 1 p.1)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    (continuousOn_evol_snd hA 1).comp continuousOn_fst fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦ hp.1
  refine contDiffOn_one_of_partials_Ici_one (vt := fun p ↦ -(contLinearEvol A 1 p.1 (A p.1 p.2)))
    (Lx := fun p ↦ contLinearEvol A 1 p.1)
    (fun t ht x ↦ by simpa only [neg_apply, ContinuousLinearMap.comp_apply, map_zero, add_zero]
      using ((contLinearEvol_hasDerivAt_snd hA 1 ht).clm_apply
        (hasDerivAt_const t x)).hasDerivWithinAt)
    (hT.clm_apply ((hA.comp continuousOn_fst fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦
      hp.1).clm_apply continuousOn_snd)).neg (fun t _ _ ↦ (contLinearEvol A 1 t).hasFDerivAt) hT

private lemma varEvol_lipschitzOn_Icc {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    {N : ℝ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc 1 N, ∀ σ ∈ Icc 1 N, ∀ z₁ z₂ : X,
      ‖contLinearEvol (fun r ↦ A r + fderiv ℝ (f r) (semilinearFlow A f r 1 z₁)) τ σ -
        contLinearEvol (fun r ↦ A r + fderiv ℝ (f r) (semilinearFlow A f r 1 z₂)) τ σ‖ ≤
        C * ‖z₁ - z₂‖ := by
  obtain ⟨MT, hMT_nn, hMT⟩ := exists_bound_contLinearEvol_on_Icc hA (c := 1) (d := N)
  obtain ⟨Clip, hClip_nn, hClip⟩ := semilinearFlow_lipschitzOn_Icc hA hε hf le_rfl (d := N)
  have hη : 0 < η := hf.1; have hL : 0 < L := hf.2.1; have hN1 : 0 ≤ N - 1 := sub_nonneg.mpr hN
  let MΦ := MT * Real.exp (MT * η * (N - 1))
  refine ⟨MT * L * Clip * MΦ * (N - 1) * Real.exp (MT * η * (N - 1)), by positivity,
    fun τ hτ σ hσ z₁ z₂ ↦ ?_⟩
  have hTD (z : X) : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N,
      ‖contLinearEvol A r₁ r₂‖ * ‖fderiv ℝ (f r₂) (semilinearFlow A f r₂ 1 z)‖ ≤ MT * η :=
    fun r₁ hr₁ r₂ hr₂ ↦ mul_le_mul (hMT r₁ hr₁ r₂ hr₂)
      ((hf.2.2.2.2.1 r₂ hr₂.1 _).trans (div_le_self hη.le (Real.one_le_rpow hr₂.1 (by linarith))))
      (norm_nonneg _) hMT_nn
  have hE₂ (r : ℝ) (hr : r ∈ Icc 1 N) :
      ‖contLinearEvol (fun q ↦ A q + fderiv ℝ (f q) (semilinearFlow A f q 1 z₂)) r σ‖ ≤ MΦ :=
    (varEvol_norm_le_on_Icc hA (continuousOn_varD hA hε hf le_rfl z₂) le_rfl hσ (by positivity)
      hMT (hTD z₂) r hr).trans (by
        have := abs_sub_le_sub_of_mem_Icc hσ hr; dsimp only [MΦ]; gcongr)
  have hsub := varEvol_sub_norm_le_on_Icc hA (continuousOn_varD hA hε hf le_rfl z₁)
    (continuousOn_varD hA hε hf le_rfl z₂) le_rfl hσ
    (by positivity : 0 ≤ MT * L * Clip * MΦ * ‖z₁ - z₂‖) (by positivity) (hTD z₁)
    (fun r₁ hr₁ r₂ hr₂ ↦ by
      have hDd : ‖fderiv ℝ (f r₂) (semilinearFlow A f r₂ 1 z₁) -
          fderiv ℝ (f r₂) (semilinearFlow A f r₂ 1 z₂)‖ ≤ L * (Clip * ‖z₁ - z₂‖) :=
        (hf.2.2.2.2.2 r₂ hr₂.1 _ _).trans (mul_le_mul
          (div_le_self hL.le (Real.one_le_rpow hr₂.1 (by linarith)))
          (hClip 1 ⟨le_rfl, hN⟩ r₂ hr₂ z₁ z₂) (norm_nonneg _) hL.le)
      exact (mul_le_mul (mul_le_mul (hMT r₁ hr₁ r₂ hr₂) hDd (norm_nonneg _) hMT_nn) (hE₂ r₂ hr₂)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)) τ hτ
  have := abs_sub_le_sub_of_mem_Icc hσ hτ
  calc _ ≤ MT * L * Clip * MΦ * ‖z₁ - z₂‖ * (N - 1) * Real.exp (MT * η * |τ - σ|) := hsub
    _ ≤ MT * L * Clip * MΦ * ‖z₁ - z₂‖ * (N - 1) * Real.exp (MT * η * (N - 1)) := by gcongr
    _ = MT * L * Clip * MΦ * (N - 1) * Real.exp (MT * η * (N - 1)) * ‖z₁ - z₂‖ := by ring

/-- Joint `C¹` smoothness of `(t, x) ↦ φ(t, 1; x)` on `[1, ∞) × X`. -/
theorem contDiffOn_semilinearFlow_fst {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f) :
    ContDiffOn ℝ 1 (fun p : ℝ × X ↦ semilinearFlow A f p.1 1 p.2)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  have hφ_cont : ContinuousOn (fun p : ℝ × X ↦ semilinearFlow A f p.1 1 p.2)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    continuousOn_of_cont_fst_lip_snd (fun x₀ ↦ continuousOn_flow_Ici hA hε hf le_rfl x₀)
      fun N hN ↦ by
        obtain ⟨C, hC_nn, hC⟩ := semilinearFlow_lipschitzOn_Icc hA hε hf le_rfl (d := N)
        exact ⟨C, hC_nn, fun t ht x y ↦ hC 1 ⟨le_rfl, hN⟩ t ht x y⟩
  have hΦ_cont : ContinuousOn (fun p : ℝ × X ↦ semilinearVarOp A f p.1 1 p.2)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    continuousOn_of_cont_fst_lip_snd
      (fun x₀ ↦ continuousOn_evol_fst
        (continuousOn_add_fun hA (continuousOn_varD hA hε hf le_rfl x₀)) 1)
      fun N hN ↦ by
        obtain ⟨C, hC_nn, hC⟩ := varEvol_lipschitzOn_Icc hA hε hf hN
        exact ⟨C, hC_nn, fun t ht x y ↦ hC t ht 1 ⟨le_rfl, hN⟩ x y⟩
  refine contDiffOn_one_of_partials_Ici_one
    (vt := fun p ↦ A p.1 (semilinearFlow A f p.1 1 p.2) + f p.1 (semilinearFlow A f p.1 1 p.2))
    (Lx := fun p ↦ semilinearVarOp A f p.1 1 p.2)
    (fun t ht x ↦ isSemilinearODESolOnIciOne_semilinearFlow hA hε hf le_rfl x t ht)
    (((hA.comp continuousOn_fst fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦ hp.1).clm_apply
      hφ_cont).add (hf.2.2.1.continuousOn.comp (continuousOn_fst.prodMk hφ_cont)
      fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦ ⟨hp.1, trivial⟩))
    (fun t ht x ↦ hasFDerivAt_semilinearFlow hA hε hf ht le_rfl x) hΦ_cont

/-- Joint `C¹` smoothness of `(t, x) ↦ φ(1, t; x)` on `[1, ∞) × X`. -/
theorem contDiffOn_semilinearFlow_snd {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f) :
    ContDiffOn ℝ 1 (fun p : ℝ × X ↦ semilinearFlow A f 1 p.1 p.2)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) := by
  let φ := semilinearFlow A f; let Φ := semilinearVarOp A f
  have hφ_cont : ContinuousOn (fun p : ℝ × X ↦ φ 1 p.1 p.2) (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    continuousOn_of_cont_fst_lip_snd (fun x₀ t₀ ht₀ ↦ by
      have ht₀' : 1 ≤ t₀ := ht₀; rw [Metric.continuousWithinAt_iff]; intro δ hδ
      obtain ⟨C, hC_nn, hC⟩ := semilinearFlow_lipschitzOn_Icc hA hε hf le_rfl (d := t₀ + 1)
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousWithinAt_iff.mp
        (continuousOn_flow_Ici hA hε hf ht₀' x₀ t₀ ht₀') (δ / (C + 1)) (by positivity)
      refine ⟨min 1 ρ, lt_min zero_lt_one hρ, fun t ht hdist ↦ ?_⟩
      have ht1 : |t - t₀| < 1 := by
        simpa only [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
      have hu : ‖x₀ - φ t t₀ x₀‖ < δ / (C + 1) := by
        rw [norm_sub_rev]; simpa only [dist_eq_norm, semilinearFlow_self hA hε hf ht₀' x₀] using
          hρ_sub ht (hdist.trans_le (min_le_right _ _))
      rw [dist_eq_norm]; dsimp only [φ]; rw [← semilinearFlow_comp hA hε hf le_rfl ht ht₀' x₀]
      calc _ ≤ C * ‖x₀ - φ t t₀ x₀‖ :=
            hC t ⟨ht, by linarith [(abs_lt.mp ht1).2]⟩ 1 ⟨le_rfl, by linarith⟩ x₀ _
        _ < (C + 1) * (δ / (C + 1)) := (mul_le_mul_of_nonneg_right (by linarith)
            (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hu (by linarith))
        _ = δ := mul_div_cancel₀ _ (by linarith)) fun N hN ↦ by
      obtain ⟨C, hC_nn, hC⟩ := semilinearFlow_lipschitzOn_Icc hA hε hf le_rfl (d := N)
      exact ⟨C, hC_nn, fun t ht x y ↦ hC t ht 1 ⟨le_rfl, hN⟩ x y⟩
  have hE_cont : ContinuousOn (fun p : ℝ × X ↦
      contLinearEvol (fun r ↦ A r + fderiv ℝ (f r) (φ r 1 p.2)) 1 p.1)
      (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    continuousOn_of_cont_fst_lip_snd (fun z₀ ↦ continuousOn_evol_snd
      (continuousOn_add_fun hA (continuousOn_varD hA hε hf le_rfl z₀)) 1) fun N hN ↦ by
        obtain ⟨C, hC_nn, hC⟩ := varEvol_lipschitzOn_Icc hA hε hf hN
        exact ⟨C, hC_nn, fun t ht z₁ z₂ ↦ hC 1 ⟨le_rfl, hN⟩ t ht z₁ z₂⟩
  have hΦ_cont : ContinuousOn (fun p : ℝ × X ↦ Φ 1 p.1 p.2) (Ici (1 : ℝ) ×ˢ (univ : Set X)) :=
    (hE_cont.comp (continuousOn_fst.prodMk hφ_cont)
      fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦ ⟨hp.1, trivial⟩).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      dsimp only [Function.comp_def, Φ, semilinearVarOp]
      rw [contLinearEvol_def, contLinearEvol_def]; congr 1; funext r
      simp only [clampIciOne_apply, φ, semilinearFlow_comp hA hε hf (le_max_right r 1) le_rfl ht x]
  have hvt (t : ℝ) (ht : 1 ≤ t) (x : X) :
      HasDerivWithinAt (fun τ ↦ φ 1 τ x) (-(Φ 1 t x (A t x + f t x))) (Ici 1) t := by
    let u (τ : ℝ) : X := φ τ t x
    have hu_eq : u t = x := semilinearFlow_self hA hε hf ht x
    have hu_d : HasDerivWithinAt u (A t x + f t x) (Ici 1) t := by
      simpa only [u, φ, hu_eq] using isSemilinearODESolOnIciOne_semilinearFlow hA hε hf ht x t ht
    have hlin : HasDerivWithinAt (fun τ ↦ -(Φ 1 t x (u τ - x))) (-(Φ 1 t x (A t x + f t x)))
        (Ici 1) t := ((Φ 1 t x).hasFDerivAt.comp_hasDerivWithinAt t (hu_d.sub_const x)).neg
    have hrem : HasDerivWithinAt (fun τ ↦ -(φ 1 τ (u τ) - φ 1 τ x - Φ 1 t x (u τ - x))) 0
        (Ici 1) t := by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
      let Mv : ℝ := ‖A t x + f t x‖ + 1; have hMv : 0 < Mv := by positivity
      have h2 : ∀ᶠ τ in 𝓝[Ici (1 : ℝ)] t, ‖u τ - x‖ ≤ Mv * ‖τ - t‖ := by
        filter_upwards [Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hu_d)
          zero_lt_one] with τ hτ
        rw [hu_eq] at hτ
        have htri := norm_add_le (u τ - x - (τ - t) • (A t x + f t x)) ((τ - t) • (A t x + f t x))
        rw [sub_add_cancel, norm_smul] at htri
        calc ‖u τ - x‖ ≤ 1 * ‖τ - t‖ + ‖τ - t‖ * ‖A t x + f t x‖ := htri.trans (by gcongr)
          _ = Mv * ‖τ - t‖ := by dsimp only [Mv]; ring
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.mp
        (hΦ_cont (t, x) ⟨ht, trivial⟩) (c / Mv) (by positivity)
      have h3 : ∀ᶠ τ in 𝓝[Ici (1 : ℝ)] t, dist τ t < δ :=
        Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun _ h ↦ h.1⟩
      have h4 : ∀ᶠ τ in 𝓝[Ici (1 : ℝ)] t, ‖u τ - x‖ < δ := by
        filter_upwards [hu_d.continuousWithinAt.eventually (Metric.ball_mem_nhds (u t) hδ)]
          with τ hτ
        simpa only [Metric.mem_ball, hu_eq, dist_eq_norm] using hτ
      filter_upwards [h2, h3, h4, self_mem_nhdsWithin] with τ hτ2 hτδ huδ hτ_mem
      have hmvt := norm_sub_fderiv_le_of_ball (F := fun y ↦ φ 1 τ y) (L := fun y ↦ Φ 1 τ y)
        (L₀ := Φ 1 t x) (x := x) (y := u τ) (C := c / Mv)
        (fun z _ ↦ hasFDerivAt_semilinearFlow hA hε hf le_rfl hτ_mem z) fun z hz ↦ by
          rw [← dist_eq_norm]
          have hz' : dist z x ≤ ‖u τ - x‖ := by
            simpa only [dist_eq_norm] using mem_closedBall_iff_norm.mp hz
          exact (hδ_sub (x := (τ, z)) ⟨hτ_mem, trivial⟩ (by
            rw [Prod.dist_eq]; exact max_lt hτδ (hz'.trans_lt huδ))).le
      rw [show -(φ 1 τ (u τ) - φ 1 τ x - Φ 1 t x (u τ - x)) -
          (-(φ 1 t (u t) - φ 1 t x - Φ 1 t x (u t - x))) - (τ - t) • (0 : X) =
          -(φ 1 τ (u τ) - φ 1 τ x - Φ 1 t x (u τ - x)) by
        simp only [hu_eq, sub_self, map_zero, sub_zero, neg_zero, smul_zero], norm_neg]
      exact (hmvt.trans (mul_le_mul_of_nonneg_left hτ2 (by positivity))).trans_eq
        (by field_simp [hMv.ne'])
    have hsum := (hrem.add hlin).const_add (φ 1 t x); rw [zero_add] at hsum
    exact hsum.congr (fun τ hτ ↦ by
      dsimp only [Pi.add_apply, u, φ]; rw [semilinearFlow_comp hA hε hf le_rfl hτ ht x]; abel)
      (by simp [hu_eq])
  exact contDiffOn_one_of_partials_Ici_one (vt := fun p ↦ -(Φ 1 p.1 p.2 (A p.1 p.2 + f p.1 p.2)))
    (Lx := fun p ↦ Φ 1 p.1 p.2) hvt
    ((hΦ_cont.clm_apply (((hA.comp continuousOn_fst fun p (hp : p ∈ Ici (1 : ℝ) ×ˢ univ) ↦
      hp.1).clm_apply continuousOn_snd).add hf.2.2.1.continuousOn)).neg)
    (fun t ht x ↦ hasFDerivAt_semilinearFlow hA hε hf le_rfl ht x) hΦ_cont

end Smoothness

/-! ### 4. Unit-interval Grönwall estimates and time-one discretization bounds -/

section UnitIntervalBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Explicit unit-interval derivative bound constant `M_hat` (`\eqref{910x}`, `\eqref{Dx-Inv}`). -/
noncomputable def contFlowUnitBound (K a ε η : ℝ) : ℝ :=
  K * (2 : ℝ) ^ (a + ε) * Real.exp (K * η * (2 : ℝ) ^ (a + ε))

lemma contFlowUnitBound_def (K a ε η : ℝ) :
    contFlowUnitBound K a ε η = K * (2 : ℝ) ^ (a + ε) * Real.exp (K * η * (2 : ℝ) ^ (a + ε)) := by
  rfl

lemma contFlowUnitBound_pos {K : ℝ} (hK : 0 < K) (a ε η : ℝ) : 0 < contFlowUnitBound K a ε η := by
  rw [contFlowUnitBound_def]; positivity

/-- Explicit unit-interval derivative-Lipschitz constant `M_check` (`\eqref{Df-Df}`). -/
noncomputable def contFlowDerivLipConst (K a ε η L : ℝ) : ℝ :=
  K * L * (2 : ℝ) ^ (a + ε) * (contFlowUnitBound K a ε η) ^ 2 *
    Real.exp (K * η * (2 : ℝ) ^ (a + ε))

lemma contFlowDerivLipConst_def (K a ε η L : ℝ) :
    contFlowDerivLipConst K a ε η L = K * L * (2 : ℝ) ^ (a + ε) *
      (contFlowUnitBound K a ε η) ^ 2 * Real.exp (K * η * (2 : ℝ) ^ (a + ε)) := by rfl

lemma contFlowDerivLipConst_pos {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (a ε η : ℝ) :
    0 < contFlowDerivLipConst K a ε η L := by
  rw [contFlowDerivLipConst_def]; have := contFlowUnitBound_pos hK a ε η; positivity

/-- `η`-independent multiplier `C_disc_c` for the time-one perturbation derivative bound. -/
noncomputable def contTimeOneDerivConst (K a ε : ℝ) : ℝ :=
  K * (2 : ℝ) ^ (a + 1 + 3 * ε) * contFlowUnitBound K a ε 1

lemma contTimeOneDerivConst_def (K a ε : ℝ) :
    contTimeOneDerivConst K a ε = K * (2 : ℝ) ^ (a + 1 + 3 * ε) * contFlowUnitBound K a ε 1 := by
  rfl

lemma contTimeOneDerivConst_pos {K : ℝ} (hK : 0 < K) (a ε : ℝ) :
    0 < contTimeOneDerivConst K a ε := by
  rw [contTimeOneDerivConst_def]; have := contFlowUnitBound_pos hK a ε 1; positivity

/-- `η`-independent Lipschitz constant `L_disc` for `Dg_n` when `η ≤ 1`. -/
noncomputable def contTimeOneLipConst (K a ε L : ℝ) : ℝ :=
  K * (2 : ℝ) ^ (a + 1 + 3 * ε) *
    (contFlowDerivLipConst K a ε 1 L + L * (contFlowUnitBound K a ε 1) ^ 2)

lemma contTimeOneLipConst_def (K a ε L : ℝ) :
    contTimeOneLipConst K a ε L = K * (2 : ℝ) ^ (a + 1 + 3 * ε) *
      (contFlowDerivLipConst K a ε 1 L + L * (contFlowUnitBound K a ε 1) ^ 2) := by rfl

lemma contTimeOneLipConst_pos {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (a ε : ℝ) :
    0 < contTimeOneLipConst K a ε L := by
  rw [contTimeOneLipConst_def]
  have := contFlowUnitBound_pos hK a ε 1; have := contFlowDerivLipConst_pos hK hL a ε 1; positivity

private lemma norm_contLinearEvol_on_unit {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) (n : ℕ+) {t s : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    ‖contLinearEvol A t s‖ ≤ K * (2 : ℝ) ^ (a + ε) * (n : ℝ) ^ ε := by
  obtain ⟨hK, hlam, hle, hε, _, _, _, hbg⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have ha : 0 < a := hlam.trans_le hle; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hdir (u v : ℝ) (hu : u ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hv : v ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
      K * (u / v) ^ a * u ^ ε ≤ K * (2 : ℝ) ^ (a + ε) * (n : ℝ) ^ ε := by
    have hv_pos : 0 < v := hn_pos.trans_le hv.1; have hu_nn : 0 ≤ u := hn_pos.le.trans hu.1
    have h1 : (u / v) ^ a ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow (div_nonneg hu_nn hv_pos.le)
      ((div_le_iff₀ hv_pos).mpr (by linarith [hu.2, hv.1, hn1])) ha.le
    have h2 : u ^ ε ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
      rw [← Real.mul_rpow (by norm_num) hn_pos.le]
      exact Real.rpow_le_rpow hu_nn (by linarith [hu.2, hn1]) hε
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 hK.le) h2 (by positivity)
      (by positivity)).trans_eq (by rw [Real.rpow_add two_pos]; ring)
  rcases le_total s t with hst | hts
  · have hnn : 0 ≤ K * (t / s) ^ a := by
      have : 0 ≤ t / s := div_nonneg (hn_pos.le.trans ht.1) (hn_pos.le.trans hs.1); positivity
    exact ((hbg t s (hn1.trans hs.1) hst).1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hn_pos.le.trans hs.1) hst hε) hnn)).trans (hdir t s ht hs)
  · exact (hbg s t (hn1.trans ht.1) hts).2.trans (hdir s t hs ht)

private lemma rpow_ratio_unit_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ+) {r : ℝ} (hr : (n : ℝ) ≤ r)
    (k : ℝ) (hk : 0 ≤ k) :
    (n : ℝ) ^ (k * ε) / r ^ (1 + (k + 2) * ε) ≤
      (2 : ℝ) ^ (1 + 2 * ε) / ((n : ℝ) + 1) ^ (1 + 2 * ε) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hr_pos : 0 < r := hn_pos.trans_le hr
  have h1 : (n : ℝ) ^ (1 + 2 * ε) * (n : ℝ) ^ (k * ε) ≤ r ^ (1 + (k + 2) * ε) := by
    rw [← Real.rpow_add hn_pos, show 1 + 2 * ε + k * ε = 1 + (k + 2) * ε by ring]
    exact Real.rpow_le_rpow hn_pos.le hr (by nlinarith)
  have h2 : (n : ℝ) ^ (k * ε) / r ^ (1 + (k + 2) * ε) ≤ 1 / (n : ℝ) ^ (1 + 2 * ε) := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hr_pos _) (Real.rpow_pos_of_pos hn_pos _), one_mul]
    linarith [mul_comm ((n : ℝ) ^ (k * ε)) ((n : ℝ) ^ (1 + 2 * ε))]
  refine h2.trans ?_
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (by positivity) _),
    one_mul, ← Real.mul_rpow (by norm_num) hn_pos.le]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

private lemma rpow_unit_le_one (n : ℕ+) {r : ℝ} (hr : (n : ℝ) ≤ r) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) : (n : ℝ) ^ p / r ^ q ≤ 1 := by
  have hr1 : 1 ≤ r := (Nat.one_le_cast.mpr n.pos).trans hr
  exact (div_le_one (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr1) _)).mpr
    ((Real.rpow_le_rpow (by positivity) hr hp).trans (Real.rpow_le_rpow_of_exponent_le hr1 hpq))

private lemma rpow_three_eps_div_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ+) {r : ℝ} (hr : (n : ℝ) ≤ r) :
    (n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε / r ^ (1 + 5 * ε) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr n.pos)
  rw [show (n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε = (n : ℝ) ^ (3 * ε) by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring]
  exact rpow_unit_le_one n hr (by linarith) (by linarith)

private lemma norm_evol_mul_fderiv_on_unit {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hr₂ : r₂ ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (y : X) :
    ‖contLinearEvol A r₁ r₂‖ * ‖fderiv ℝ (f r₂) y‖ ≤ K * η * (2 : ℝ) ^ (a + ε) := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos; have hη : 0 < η := hf.1
  have hrat := rpow_unit_le_one n hr₂.1 hε (by linarith : ε ≤ 1 + 4 * ε)
  exact (((mul_le_mul (norm_contLinearEvol_on_unit hdich n hr₁ hr₂)
    (hf.2.2.2.2.1 r₂ (hn1.trans hr₂.1) y) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_left hrat (by positivity))).trans_eq (mul_one _)

variable [CompleteSpace X]

/-- Unified two-sided unit-interval derivative bound (`\eqref{910x}` and `\eqref{Dx-Inv}`). -/
theorem norm_fderiv_semilinearFlow_le_on_unit {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) {t s : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (x : X) :
    ‖fderiv ℝ (fun y ↦ semilinearFlow A f t s y) x‖ ≤
      contFlowUnitBound K a ε η * (n : ℝ) ^ ε := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos; have hη : 0 < η := hf.1
  rw [fderiv_semilinearFlow hA hε hf (hn1.trans ht.1) (hn1.trans hs.1) x]
  have h1 := varEvol_norm_le_on_Icc hA (continuousOn_varD hA hε hf (hn1.trans hs.1) x) hn1 hs
    (by positivity : 0 ≤ K * η * (2 : ℝ) ^ (a + ε))
    (fun r₁ hr₁ r₂ hr₂ ↦ norm_contLinearEvol_on_unit hdich n hr₁ hr₂)
    (fun r₁ hr₁ r₂ hr₂ ↦ norm_evol_mul_fderiv_on_unit hdich hf n hr₁ hr₂ _) t ht
  have hdist : |t - s| ≤ 1 := by simpa using abs_sub_le_sub_of_mem_Icc hs ht
  exact (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hdist (by positivity))) (by positivity))).trans_eq
    (by rw [contFlowUnitBound_def, mul_one]; ring)

/-- Unit-interval Lipschitz bound `‖φ(t, s; x) - φ(t, s; y)‖ ≤ M_hat * n ^ ε * ‖x - y‖`. -/
theorem norm_semilinearFlow_sub_le_on_unit {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) {t s : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (x y : X) :
    ‖semilinearFlow A f t s x - semilinearFlow A f t s y‖ ≤
      contFlowUnitBound K a ε η * (n : ℝ) ^ ε * ‖x - y‖ := by
  obtain ⟨_, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_semilinearFlow hA hε hf
      (hn1.trans ht.1) (hn1.trans hs.1) z).differentiableAt)
    (fun z _ ↦ norm_fderiv_semilinearFlow_le_on_unit hA hdich hf n ht hs z)
    (mem_univ y) (mem_univ x)

/-- Unit-interval linear growth bound `\eqref{bx1}`: `‖φ(t, s; x)‖ ≤ M_hat * n ^ ε * ‖x‖`. -/
theorem norm_semilinearFlow_le_on_unit {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) {t s : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (x : X) :
    ‖semilinearFlow A f t s x‖ ≤ contFlowUnitBound K a ε η * (n : ℝ) ^ ε * ‖x‖ := by
  obtain ⟨_, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  simpa only [semilinearFlow_zero hA hε hf (hn1.trans ht.1) (hn1.trans hs.1), sub_zero] using
    norm_semilinearFlow_sub_le_on_unit hA hdich hf n ht hs x 0

/-- Derivative Lipschitz bound `\eqref{Df-Df}` on `[n, n + 1]`. -/
theorem norm_fderiv_semilinearFlow_sub_le_on_unit {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (x y : X) :
    ‖fderiv ℝ (fun z ↦ semilinearFlow A f t (n : ℝ) z) x -
        fderiv ℝ (fun z ↦ semilinearFlow A f t (n : ℝ) z) y‖ ≤
      contFlowDerivLipConst K a ε η L * ‖x - y‖ := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hn_mem : (n : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hη : 0 < η := hf.1; have hL : 0 < L := hf.2.1
  let M := contFlowUnitBound K a ε η; have hM : 0 < M := contFlowUnitBound_pos hK a ε η
  let C₀ := K * L * (2 : ℝ) ^ (a + ε) * M ^ 2 * ‖x - y‖
  rw [fderiv_semilinearFlow hA hε hf (hn1.trans ht.1) hn1 x,
    fderiv_semilinearFlow hA hε hf (hn1.trans ht.1) hn1 y]
  have hsub := varEvol_sub_norm_le_on_Icc hA (continuousOn_varD hA hε hf hn1 x)
    (continuousOn_varD hA hε hf hn1 y) hn1 hn_mem (by positivity : 0 ≤ C₀)
    (by positivity : 0 ≤ K * η * (2 : ℝ) ^ (a + ε))
    (fun r₁ hr₁ r₂ hr₂ ↦ norm_evol_mul_fderiv_on_unit hdich hf n hr₁ hr₂ _)
    (fun r₁ hr₁ r₂ hr₂ ↦ by
      have hr₂_pos : 0 < r₂ := hn_pos.trans_le hr₂.1
      have hΦy : ‖semilinearVarOp A f r₂ (n : ℝ) y‖ ≤ M * (n : ℝ) ^ ε := by
        rw [← fderiv_semilinearFlow hA hε hf (hn1.trans hr₂.1) hn1 y]
        exact norm_fderiv_semilinearFlow_le_on_unit hA hdich hf n hr₂ hn_mem y
      have hrat := rpow_three_eps_div_le hε n hr₂.1
      calc _ ≤ C₀ * ((n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε / r₂ ^ (1 + 5 * ε)) :=
            (mul_le_mul (mul_le_mul (norm_contLinearEvol_on_unit hdich n hr₁ hr₂)
              ((hf.2.2.2.2.2 r₂ (hn1.trans hr₂.1) _ _).trans (mul_le_mul_of_nonneg_left
                (norm_semilinearFlow_sub_le_on_unit hA hdich hf n hr₂ hn_mem x y)
                (div_nonneg hL.le (Real.rpow_pos_of_pos hr₂_pos _).le)))
              (norm_nonneg _) (by positivity)) hΦy (norm_nonneg _) (by positivity)).trans_eq
              (by dsimp only [C₀]; ring)
        _ ≤ C₀ * 1 := by gcongr
        _ = C₀ := mul_one _) t ht
  have hdist : |t - (n : ℝ)| ≤ 1 := by simpa using abs_sub_le_sub_of_mem_Icc hn_mem ht
  rw [add_sub_cancel_left, mul_one] at hsub
  calc _ ≤ C₀ * Real.exp (K * η * (2 : ℝ) ^ (a + ε) * |t - (n : ℝ)|) := hsub
    _ ≤ C₀ * Real.exp (K * η * (2 : ℝ) ^ (a + ε) * 1) := by gcongr
    _ = contFlowDerivLipConst K a ε η L * ‖x - y‖ := by
        dsimp only [C₀, M]; rw [contFlowDerivLipConst_def, mul_one]; ring

/-- Integral formula `\eqref{Dfm}` for the Fréchet derivative of `contTimeOnePerturbation A f n`. -/
theorem fderiv_contTimeOnePerturbation_eq_integral {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {ε η L : ℝ} (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) (x : X) :
    fderiv ℝ (contTimeOnePerturbation A f n) x =
      ∫ r in (n : ℝ)..((n : ℝ) + 1), (contLinearEvol A ((n : ℝ) + 1) r).comp
        ((fderiv ℝ (f r) (semilinearFlow A f r (n : ℝ) x)).comp
          (semilinearVarOp A f r (n : ℝ) x)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have h1 : HasFDerivAt (contTimeOnePerturbation A f n)
      (semilinearVarOp A f ((n : ℝ) + 1) (n : ℝ) x - contLinearEvol A ((n : ℝ) + 1) (n : ℝ)) x :=
    (hasFDerivAt_semilinearFlow hA hε hf (by linarith) hn1 x).sub
      (contLinearEvol A ((n : ℝ) + 1) (n : ℝ)).hasFDerivAt
  rw [h1.fderiv, semilinearVarOp_eq_duhamel hA hε hf (by linarith) hn1 x, add_sub_cancel_left]

/-- Every time-one perturbation `g_n` is `C¹` on `X`. -/
theorem contDiff_contTimeOnePerturbation {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (n : ℕ+) : ContDiff ℝ 1 (contTimeOnePerturbation A f n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ semilinearVarOp A f ((n : ℝ) + 1) (n : ℝ) x -
      contLinearEvol A ((n : ℝ) + 1) (n : ℝ), ?_, fun x ↦
    (hasFDerivAt_semilinearFlow hA hε hf (by linarith) hn1 x).sub
      (contLinearEvol A ((n : ℝ) + 1) (n : ℝ)).hasFDerivAt⟩
  obtain ⟨C, hC_nn, hC⟩ := varEvol_lipschitzOn_Icc hA hε hf (N := (n : ℝ) + 1) (by linarith)
  have hφn : Continuous (fun x ↦ semilinearFlow A f 1 (n : ℝ) x) :=
    (contDiffOn_semilinearFlow_snd hA hε hf).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hn1, trivial⟩
  have hlip : Continuous (fun z : X ↦ contLinearEvol
      (fun r ↦ A r + fderiv ℝ (f r) (semilinearFlow A f r 1 z)) ((n : ℝ) + 1) (n : ℝ)) :=
    (LipschitzWith.of_dist_le_mul (K := (⟨C, hC_nn⟩ : ℝ≥0)) fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hC ((n : ℝ) + 1) ⟨by linarith, le_rfl⟩ (n : ℝ) ⟨hn1, by linarith⟩ z₁ z₂).continuous
  exact ((hlip.comp hφn).congr fun x ↦ by
    dsimp only [Function.comp_def, semilinearVarOp]
    rw [contLinearEvol_def, contLinearEvol_def]; congr 1; funext r
    simp only [clampIciOne_apply,
      semilinearFlow_comp hA hε hf (le_max_right r 1) le_rfl hn1 x]).sub continuous_const

/-- Origin value `g_n(0) = 0`. -/
theorem contTimeOnePerturbation_zero {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (n : ℕ+) : contTimeOnePerturbation A f n 0 = 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  rw [contTimeOnePerturbation_apply, semilinearFlow_zero hA hε hf (by linarith) hn1,
    map_zero, sub_self]

/-- Origin derivative `Dg_n(0) = 0`. -/
theorem fderiv_contTimeOnePerturbation_zero {A : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X} {ε η L : ℝ}
    (hA : ContinuousOn A (Ici 1)) (hε : 0 ≤ ε) (hf : IsContPolyC11Perturbation ε η L f)
    (n : ℕ+) : fderiv ℝ (contTimeOnePerturbation A f n) 0 = 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  rw [fderiv_contTimeOnePerturbation_eq_integral hA hε hf n 0]
  have h0 (r : ℝ) (hr : r ∈ uIcc (n : ℝ) ((n : ℝ) + 1)) :
      (contLinearEvol A ((n : ℝ) + 1) r).comp
        ((fderiv ℝ (f r) (semilinearFlow A f r (n : ℝ) 0)).comp
          (semilinearVarOp A f r (n : ℝ) 0)) = 0 := by
    rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hr
    rw [semilinearFlow_zero hA hε hf (hn1.trans hr.1) hn1, (hf.2.2.2.1 r (hn1.trans hr.1)).2,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

private lemma norm_semilinearVarOp_le_one {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (hη1 : η ≤ 1) (n : ℕ+) {r : ℝ}
    (hr : r ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (x : X) :
    ‖semilinearVarOp A f r (n : ℝ) x‖ ≤ contFlowUnitBound K a ε 1 * (n : ℝ) ^ ε := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hM : contFlowUnitBound K a ε η ≤ contFlowUnitBound K a ε 1 := by
    rw [contFlowUnitBound_def, contFlowUnitBound_def]; gcongr
  rw [← fderiv_semilinearFlow hA hε hf (hn1.trans hr.1) hn1 x]
  exact (norm_fderiv_semilinearFlow_le_on_unit hA hdich hf n hr ⟨le_rfl, by linarith⟩ x).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))

/-- Derivative bound for `g_n` (`main.tex:1378-1380`) when `η ≤ 1`. -/
theorem norm_fderiv_contTimeOnePerturbation_le {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (hη1 : η ≤ 1) (n : ℕ+) (x : X) :
    ‖fderiv ℝ (contTimeOnePerturbation A f n) x‖ ≤
      (contTimeOneDerivConst K a ε * η) / ((n : ℝ) + 1) ^ (1 + 2 * ε) := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hη : 0 < η := hf.1; have hle_n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  let M₁ := contFlowUnitBound K a ε 1; have hM₁ : 0 < M₁ := contFlowUnitBound_pos hK a ε 1
  have h2pow : (2 : ℝ) ^ (a + ε) * (2 : ℝ) ^ (1 + 2 * ε) = (2 : ℝ) ^ (a + 1 + 3 * ε) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [fderiv_contTimeOnePerturbation_eq_integral hA hε hf n x]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      (contTimeOneDerivConst K a ε * η) / ((n : ℝ) + 1) ^ (1 + 2 * ε)) fun r hr ↦ ?_).trans_eq
    (by simp)
  rw [uIoc_of_le hle_n] at hr
  have hrm : r ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨hr.1.le, hr.2⟩
  have hr_pos : 0 < r := hn_pos.trans_le hr.1.le
  have hrat : (n : ℝ) ^ ε * (n : ℝ) ^ ε / r ^ (1 + 4 * ε) ≤
      (2 : ℝ) ^ (1 + 2 * ε) / ((n : ℝ) + 1) ^ (1 + 2 * ε) := by
    rw [show (n : ℝ) ^ ε * (n : ℝ) ^ ε = (n : ℝ) ^ ((2 : ℝ) * ε) by
      rw [← Real.rpow_add hn_pos]; congr 1; ring]
    simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using
      rpow_ratio_unit_le hε n hr.1.le 2 (by norm_num)
  calc _ ≤ K * (2 : ℝ) ^ (a + ε) * M₁ * η * ((n : ℝ) ^ ε * (n : ℝ) ^ ε / r ^ (1 + 4 * ε)) :=
        (opNorm_comp₃_le _ _ _).trans ((mul_le_mul (mul_le_mul
          (norm_contLinearEvol_on_unit hdich n ⟨hle_n, le_rfl⟩ hrm)
          (hf.2.2.2.2.1 r (hn1.trans hr.1.le) _) (norm_nonneg _) (by positivity))
          (norm_semilinearVarOp_le_one hA hdich hf hη1 n hrm x)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    _ ≤ K * (2 : ℝ) ^ (a + ε) * M₁ * η * ((2 : ℝ) ^ (1 + 2 * ε) / ((n : ℝ) + 1) ^ (1 + 2 * ε)) := by
        gcongr
    _ = (contTimeOneDerivConst K a ε * η) / ((n : ℝ) + 1) ^ (1 + 2 * ε) := by
        dsimp only [M₁]; rw [contTimeOneDerivConst_def, ← h2pow]; ring

/-- Derivative Lipschitz bound for `g_n` (`main.tex:1456-1462`) when `η ≤ 1`. -/
theorem norm_fderiv_contTimeOnePerturbation_sub_le {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (hη1 : η ≤ 1) (n : ℕ+) (x y : X) :
    ‖fderiv ℝ (contTimeOnePerturbation A f n) x -
        fderiv ℝ (contTimeOnePerturbation A f n) y‖ ≤
      (contTimeOneLipConst K a ε L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖ := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hle_n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hL : 0 < L := hf.2.1
  let M₁ := contFlowUnitBound K a ε 1; have hM₁ : 0 < M₁ := contFlowUnitBound_pos hK a ε 1
  let M₂ := contFlowDerivLipConst K a ε 1 L
  have hM₂ : 0 < M₂ := contFlowDerivLipConst_pos hK hL a ε 1
  let q := ((n : ℝ) + 1) ^ (1 + 2 * ε)
  have hMhat_le : contFlowUnitBound K a ε η ≤ M₁ := by
    dsimp only [M₁]; rw [contFlowUnitBound_def, contFlowUnitBound_def]; gcongr
  have hMchk_le : contFlowDerivLipConst K a ε η L ≤ M₂ := by
    dsimp only [M₂]; rw [contFlowDerivLipConst_def, contFlowDerivLipConst_def]
    have := contFlowUnitBound_pos hK a ε η; gcongr
  rw [fderiv_contTimeOnePerturbation_eq_integral hA hε hf n x,
    fderiv_contTimeOnePerturbation_eq_integral hA hε hf n y, ← intervalIntegral.integral_sub
      (intervalIntegrable_duhamelVarOp hA hε hf ((n : ℝ) + 1) hn1 hn1 (by linarith) x)
      (intervalIntegrable_duhamelVarOp hA hε hf ((n : ℝ) + 1) hn1 hn1 (by linarith) y)]
  have h2pow : (2 : ℝ) ^ (a + ε) * (2 : ℝ) ^ (1 + 2 * ε) = (2 : ℝ) ^ (a + 1 + 3 * ε) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      (contTimeOneLipConst K a ε L / q) * ‖x - y‖) fun r hr ↦ ?_).trans_eq (by simp [q])
  rw [uIoc_of_le hle_n] at hr
  have hrm : r ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨hr.1.le, hr.2⟩
  have hr1 : 1 ≤ r := hn1.trans hr.1.le; have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let T := contLinearEvol A ((n : ℝ) + 1) r
  let Dx := fderiv ℝ (f r) (semilinearFlow A f r (n : ℝ) x)
  let Dy := fderiv ℝ (f r) (semilinearFlow A f r (n : ℝ) y)
  let Φx := semilinearVarOp A f r (n : ℝ) x; let Φy := semilinearVarOp A f r (n : ℝ) y
  change ‖T.comp (Dx.comp Φx) - T.comp (Dy.comp Φy)‖ ≤ _
  rw [show T.comp (Dx.comp Φx) - T.comp (Dy.comp Φy) =
      T.comp (Dx.comp (Φx - Φy)) + T.comp ((Dx - Dy).comp Φy) by
    ext v; simp [ContinuousLinearMap.comp_apply] ]
  have h1 : ‖T.comp (Dx.comp (Φx - Φy))‖ ≤ (K * (2 : ℝ) ^ (a + 1 + 3 * ε) * M₂ / q) * ‖x - y‖ := by
    have hΦdiff : ‖Φx - Φy‖ ≤ M₂ * ‖x - y‖ := by
      dsimp only [Φx, Φy]
      rw [← fderiv_semilinearFlow hA hε hf hr1 hn1 x, ← fderiv_semilinearFlow hA hε hf hr1 hn1 y]
      exact (norm_fderiv_semilinearFlow_sub_le_on_unit hA hdich hf n hrm x y).trans
        (mul_le_mul_of_nonneg_right hMchk_le (norm_nonneg _))
    have hrat : (n : ℝ) ^ ε / r ^ (1 + 4 * ε) ≤ (2 : ℝ) ^ (1 + 2 * ε) / q := by
      refine (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : ε ≤ 2 * ε))
        (Real.rpow_pos_of_pos hr_pos _).le).trans ?_
      simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using
        rpow_ratio_unit_le hε n hr.1.le 2 (by norm_num)
    calc _ ≤ K * (2 : ℝ) ^ (a + ε) * M₂ * ((n : ℝ) ^ ε / r ^ (1 + 4 * ε)) * ‖x - y‖ :=
          (opNorm_comp₃_le _ _ _).trans ((mul_le_mul (mul_le_mul
            (norm_contLinearEvol_on_unit hdich n ⟨hle_n, le_rfl⟩ hrm)
            ((hf.2.2.2.2.1 r hr1 _).trans (div_le_div_of_nonneg_right hη1
              (Real.rpow_pos_of_pos hr_pos _).le)) (norm_nonneg _) (by positivity)) hΦdiff
            (norm_nonneg _) (by positivity)).trans_eq (by ring))
      _ ≤ K * (2 : ℝ) ^ (a + ε) * M₂ * ((2 : ℝ) ^ (1 + 2 * ε) / q) * ‖x - y‖ := by gcongr
      _ = (K * (2 : ℝ) ^ (a + 1 + 3 * ε) * M₂ / q) * ‖x - y‖ := by rw [← h2pow]; ring
  have h2 : ‖T.comp ((Dx - Dy).comp Φy)‖ ≤
      (K * (2 : ℝ) ^ (a + 1 + 3 * ε) * (L * M₁ ^ 2) / q) * ‖x - y‖ := by
    have hφdiff := (norm_semilinearFlow_sub_le_on_unit hA hdich hf n hrm ⟨le_rfl, hle_n⟩ x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMhat_le (by positivity))
        (norm_nonneg _))
    have hrat : (n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε / r ^ (1 + 5 * ε) ≤
        (2 : ℝ) ^ (1 + 2 * ε) / q := by
      rw [show (n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε = (n : ℝ) ^ ((3 : ℝ) * ε) by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring]
      simpa only [show (3 : ℝ) + 2 = 5 by norm_num] using
        rpow_ratio_unit_le hε n hr.1.le 3 (by norm_num)
    calc _ ≤ K * (2 : ℝ) ^ (a + ε) * (L * M₁ ^ 2) *
            ((n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε / r ^ (1 + 5 * ε)) * ‖x - y‖ :=
          (opNorm_comp₃_le _ _ _).trans ((mul_le_mul (mul_le_mul
            (norm_contLinearEvol_on_unit hdich n ⟨hle_n, le_rfl⟩ hrm)
            ((hf.2.2.2.2.2 r hr1 _ _).trans (mul_le_mul_of_nonneg_left hφdiff
              (div_nonneg hL.le (Real.rpow_pos_of_pos hr_pos _).le))) (norm_nonneg _)
            (by positivity)) (norm_semilinearVarOp_le_one hA hdich hf hη1 n hrm y)
            (norm_nonneg _) (by positivity)).trans_eq (by ring))
      _ ≤ K * (2 : ℝ) ^ (a + ε) * (L * M₁ ^ 2) * ((2 : ℝ) ^ (1 + 2 * ε) / q) * ‖x - y‖ := by gcongr
      _ = (K * (2 : ℝ) ^ (a + 1 + 3 * ε) * (L * M₁ ^ 2) / q) * ‖x - y‖ := by rw [← h2pow]; ring
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq
    (by dsimp only [M₁, M₂]; rw [contTimeOneLipConst_def]; ring)

/-- Quadratic remainder bound on `[n, n + 1]` (`main.tex:1616-1626`). -/
theorem norm_semilinearFlow_sub_contLinearEvol_le_sq {A P : ℝ → (X →L[ℝ] X)} {f : ℝ → X → X}
    {K a lam ε η L : ℝ} (hA : ContinuousOn A (Ici 1))
    (hdich : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    (hf : IsContPolyC11Perturbation ε η L f) (n : ℕ+) {t s : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (x : X) :
    ‖semilinearFlow A f t s x - contLinearEvol A t s x‖ ≤
      (K * L * (2 : ℝ) ^ (a + ε) * (contFlowUnitBound K a ε η) ^ 2) * ‖x‖ ^ 2 := by
  obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp hdich
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hL : 0 < L := hf.2.1; have hM := contFlowUnitBound_pos hK a ε η
  let Cq := (K * L * (2 : ℝ) ^ (a + ε) * (contFlowUnitBound K a ε η) ^ 2) * ‖x‖ ^ 2
  rw [semilinearFlow_eq_duhamel hA hε hf (hn1.trans ht.1) (hn1.trans hs.1) x, add_sub_cancel_left]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Cq) fun r hr ↦ by
    have hrm := uIcc_subset_Icc_of_mem hs ht (uIoc_subset_uIcc hr)
    have hr_pos : 0 < r := hn_pos.trans_le hrm.1
    have hrat := rpow_three_eps_div_le hε n hrm.1
    calc _ ≤ Cq * ((n : ℝ) ^ ε * (n : ℝ) ^ ε * (n : ℝ) ^ ε / r ^ (1 + 5 * ε)) :=
          ((contLinearEvol A t r).le_opNorm _).trans ((mul_le_mul
            (norm_contLinearEvol_on_unit hdich n ht hrm)
            ((hf.norm_le_sq (hn1.trans hrm.1) _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (norm_semilinearFlow_le_on_unit hA hdich hf n hrm hs x) 2)
              (div_nonneg hL.le (Real.rpow_pos_of_pos hr_pos _).le)))
            (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [Cq]; ring))
      _ ≤ Cq * 1 := by gcongr
      _ = Cq := mul_one _
  have hdist : |t - s| ≤ 1 := by simpa using abs_sub_le_sub_of_mem_Icc hs ht
  exact h1.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (mul_one _))

end UnitIntervalBounds

end Papers.arxiv_2210_04804
