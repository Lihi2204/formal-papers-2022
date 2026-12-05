module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.CondatVuKernels
public import Papers.arxiv_2203_00252.MeritExamples

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bregman Dual Condat–Vũ Algorithm with Line Search (Section 6)

Formalizes Section 6 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), proved under standard Lean
axioms:

* Algorithm `(e-ls)` (`IsLineSearchStep`), constant-parameter equivalence with Bregman dual
  Condat–Vũ `(e-bcv-dual)` (`isLineSearchStep_const_iff_dualCVStep`), and backtracking exit
  condition `(e-ls-cond)` (`LineSearchExitCond`).
* Backtracking sequence model `IsLineSearchSeq`, sufficient stepsize condition
  `lineSearchExitCond_of_step_le`, finite backtracking termination
  `exists_minimal_backtracking_step`, and parameter lower bounds `(e-ls-param-lbnd)`
  `lineSearchTauMin` (`lineSearch_param_lbnd`, guarding `A = 0`).
* Equality-constrained Lagrangian `eqLagrangian` and repaired one-iteration analysis `(e-ls-conv-i)`
  (`lineSearch_one_iter`, holding unconditionally for `1 ≤ k` and at `k = 0` under
  `A (x 0) = b`).
* Weighted ergodic average `weightedErgodicAvg`, `O(1/k)` ergodic rates `(e-ls-conv)`–
  `(e-ls-conv-1/k)` (`lineSearch_ergodic_le_of_feasible` from `1..k` and `lineSearch_ergodic_le`
  unconditionally from `2..k`), saddle-point specialization, and restricted merit-function bounds.
* Repaired Fejér monotonicity `lineSearch_fejer` (with true drop term
  `(1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2`), telescoping sum bounds, and residual convergence
  `zBar (k + 1) - z k → 0` and `x (k + 1) - x k → 0`.
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set Topology
open TauCeti (IsDualNormPair fenchelConjugate)
open VariationalAnalysis (InGamma0 charIndicator halfNormSq)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section PrivateHelpers

private lemma halfNormSq_conv_diff_ls {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] :
    effDom (halfNormSq : G → EReal) = univ ∧
      ConvexOn ℝ (effDom (halfNormSq : G → EReal)) (fun u ↦ ((halfNormSq : G → EReal) u).toReal) ∧
      (∀ u ∈ interior (effDom (halfNormSq : G → EReal)),
        DifferentiableAt ℝ (fun w ↦ ((halfNormSq : G → EReal) w).toReal) u) ∧
      (∀ u : G, gradient (fun w ↦ ((halfNormSq : G → EReal) w).toReal) u = u) := by
  have hdom : effDom (halfNormSq : G → EReal) = univ := by
    ext u; simp [mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have htoReal : (fun w : G ↦ ((halfNormSq : G → EReal) w).toReal) =
      fun w : G ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    ext w; simp [VariationalAnalysis.toReal_halfNormSq, one_div]
  have hgrad : ∀ u : G, HasGradientAt (fun w : G ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) u u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hasFDerivAt_half_norm_sq u using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  refine ⟨hdom, ?_, fun u _ ↦ by rw [htoReal]; exact (hgrad u).differentiableAt,
    fun u ↦ by rw [htoReal]; exact (hgrad u).gradient⟩
  rw [hdom, htoReal]
  exact (convexOn_univ_iff_bregmanDivergence_nonneg (fun z ↦ (hgrad z).differentiableAt)).2
    fun u v ↦ by rw [bregmanDivergence_half_norm_sq]; positivity

private lemma convexOn_tangent_le_ls {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh : ConvexOn ℝ D h) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) (hd : DifferentiableAt ℝ h x) : h x + ⟪gradient h x, y - x⟫_ℝ ≤ h y := by
  let g : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hg : HasDerivAt g ⟪gradient h x, y - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt g (fderiv ℝ h x (y - x)) 0 := hf'.comp_hasDerivAt 0 hline
    rwa [hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hcomp
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤ h y - h x := fun t ht ↦ by
    have hm := hh.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hm
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero, smul_eq_mul] at hm ⊢
    rw [div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    hg.hasDerivWithinAt) (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)]

private lemma inner_three_point_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a b c : F) :
    ⟪a - b, b - c⟫_ℝ = (1 / 2 : ℝ) * (‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2) := by
  have hac : a - c = (a - b) + (b - c) := by abel
  rw [hac, norm_add_sq_real]; ring

private lemma tendsto_zero_of_dualNorm_sq_ls {E : Type*} [NormedAddCommGroup E] {p : E → ℝ}
    {cp c : ℝ} (hcp : 0 < cp) (hp_le : ∀ u, cp * ‖u‖ ≤ p u) (hc : 0 < c) {u : ℕ → E}
    {d : ℕ → ℝ} (hle : ∀ k, c * (p (u k)) ^ 2 ≤ d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hd.const_mul (c * cp ^ 2)⁻¹) (fun _ ↦ sq_nonneg _) fun k ↦ by
        have hp_sq : cp ^ 2 * ‖u k‖ ^ 2 ≤ (p (u k)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (hp_le (u k)) 2
        rw [le_inv_mul_iff₀ (by positivity)]; nlinarith [hle k]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end PrivateHelpers

/-! ### Algorithm Definitions and Constant-Parameter Equivalence -/

section LineSearchDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Previous-iterate lookup `0 ↦ init`, `k + 1 ↦ seq k`, matching `z^{(-1)} = z^{(0)}` and
`τ_{-1}, σ_{-1}` conventions. -/
def histPrev {α : Type*} (init : α) (seq : ℕ → α) : ℕ → α
  | 0 => init
  | k + 1 => seq k

@[simp] theorem histPrev_zero {α : Type*} (init : α) (seq : ℕ → α) :
    histPrev init seq 0 = init := (rfl)

@[simp] theorem histPrev_succ {α : Type*} (init : α) (seq : ℕ → α) (k : ℕ) :
    histPrev init seq (k + 1) = seq k := (rfl)

/-- Backtracking exit condition controlling non-monotone curvature and linear coupling error. -/
def LineSearchExitCond (φP : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (δ τk σk : ℝ)
    (x_k x_next : E) (zBar_next z_next : F) : Prop :=
  ⟪z_next - zBar_next, A (x_next - x_k)⟫_ℝ + h x_next - h x_k -
      ⟪gradient h x_k, x_next - x_k⟫_ℝ ≤
    (δ ^ 2 / τk) * bregmanDist φP x_next x_k + (1 / (2 * σk)) * ‖zBar_next - z_next‖ ^ 2

theorem lineSearchExitCond_def (φP : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (δ τk σk : ℝ)
    (x_k x_next : E) (zBar_next z_next : F) :
    LineSearchExitCond φP h A δ τk σk x_k x_next zBar_next z_next ↔
      ⟪z_next - zBar_next, A (x_next - x_k)⟫_ℝ + h x_next - h x_k -
          ⟪gradient h x_k, x_next - x_k⟫_ℝ ≤
        (δ ^ 2 / τk) * bregmanDist φP x_next x_k + (1 / (2 * σk)) * ‖zBar_next - z_next‖ ^ 2 :=
  (Iff.rfl)

@[simp, grind =] theorem lineSearchExitCond_iff {φP : E → EReal} {h : E → ℝ} {A : E →L[ℝ] F}
    {δ τk σk : ℝ} {x_k x_next : E} {zBar_next z_next : F} :
    LineSearchExitCond φP h A δ τk σk x_k x_next zBar_next z_next ↔
      ⟪z_next - zBar_next, A (x_next - x_k)⟫_ℝ + h x_next - h x_k -
          ⟪gradient h x_k, x_next - x_k⟫_ℝ ≤
        (δ ^ 2 / τk) * bregmanDist φP x_next x_k + (1 / (2 * σk)) * ‖zBar_next - z_next‖ ^ 2 :=
  (Iff.rfl)

section LineSearchStepDefs

variable [CompleteSpace F]

/-- One step of the Bregman dual Condat–Vũ method with variable extrapolation and stepsizes
for `minimize f(x) + h(x)` subject to `A x = b`. -/
def IsLineSearchStep (φP : E → EReal) (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (b : F)
    (θk τk σk : ℝ) (zPrev_k z_k : F) (x_k : E) (zBar_next : F) (x_next : E)
    (z_next : F) : Prop :=
  zBar_next = z_k + θk • (z_k - zPrev_k) ∧
    IsBregmanProx φP (fun u ↦ (τk : EReal) * f u) x_k
      (τk • (adjoint A zBar_next + gradient h x_k)) x_next ∧
    z_next = z_k + σk • (A x_next - b)

theorem isLineSearchStep_def (φP : E → EReal) (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (b : F) (θk τk σk : ℝ) (zPrev_k z_k : F) (x_k : E) (zBar_next : F) (x_next : E)
    (z_next : F) :
    IsLineSearchStep φP f h A b θk τk σk zPrev_k z_k x_k zBar_next x_next z_next ↔
      zBar_next = z_k + θk • (z_k - zPrev_k) ∧
        IsBregmanProx φP (fun u ↦ (τk : EReal) * f u) x_k
          (τk • (adjoint A zBar_next + gradient h x_k)) x_next ∧
        z_next = z_k + σk • (A x_next - b) :=
  (Iff.rfl)

@[simp, grind =] theorem isLineSearchStep_iff {φP : E → EReal} {f : E → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {b : F} {θk τk σk : ℝ} {zPrev_k z_k : F} {x_k : E} {zBar_next : F}
    {x_next : E} {z_next : F} :
    IsLineSearchStep φP f h A b θk τk σk zPrev_k z_k x_k zBar_next x_next z_next ↔
      zBar_next = z_k + θk • (z_k - zPrev_k) ∧
        IsBregmanProx φP (fun u ↦ (τk : EReal) * f u) x_k
          (τk • (adjoint A zBar_next + gradient h x_k)) x_next ∧
        z_next = z_k + σk • (A x_next - b) :=
  (Iff.rfl)

/-- Closed-form Euclidean Bregman proximal operator for `(charIndicator {b})⋆`. -/
theorem isBregmanProx_halfNormSq_fenchelConjugate_singleton_iff (σ : ℝ)
    (b z₀ a z₁ : F) :
    IsBregmanProx halfNormSq
        (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) (charIndicator ({b} : Set F)) v)
        z₀ (-(σ • a)) z₁ ↔ z₁ = z₀ + σ • (a - b) := by
  obtain ⟨hdom, hconv, hdiff, hgrad⟩ := halfNormSq_conv_diff_ls (G := F)
  have hfn : (fun v : F ↦
        (σ : EReal) * fenchelConjugate (innerₗ F) (charIndicator ({b} : Set F)) v) =
      fun v ↦ ((σ * ⟪b, v⟫_ℝ : ℝ) : EReal) := by
    ext v; rw [fenchelConjugate_charIndicator_singleton, ← EReal.coe_mul]
  have hepi : Convex ℝ {p : F × ℝ | ((σ : EReal) * fenchelConjugate (innerₗ F)
      (charIndicator ({b} : Set F)) p.1) ≤ (p.2 : EReal)} :=
    fun ⟨u, r⟩ hu ⟨v, s⟩ hv c d hc hd hcd ↦ by
      simp only [mem_ofPred_eq, fenchelConjugate_charIndicator_singleton, ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at hu hv ⊢
      change σ * ⟪b, c • u + d • v⟫_ℝ ≤ c * r + d * s
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith [mul_le_mul_of_nonneg_left hu hc, mul_le_mul_of_nonneg_left hv hd]
  have hbot : ∀ v, (σ : EReal) * fenchelConjugate (innerₗ F) (charIndicator ({b} : Set F)) v ≠
      ⊥ := fun v ↦ by rw [congrFun hfn v]; exact EReal.coe_ne_bot _
  rw [isBregmanProx_iff_mem_subdifferential hconv hdiff hbot hepi
    (by rw [hdom, interior_univ]; trivial) (-(σ • a)) z₁, hdom, interior_univ]
  have hsub_iff : (z₀ - z₁ + σ • a) ∈ TauCeti.subdifferential (innerₗ F)
      (fun v : F ↦ ((σ * ⟪b, v⟫_ℝ : ℝ) : EReal)) z₁ ↔ z₁ = z₀ + σ • (a - b) := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨fun ⟨_, _, hle⟩ ↦ ?_, fun hz₁ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun v ↦ ?_⟩⟩
    · have h0 : ∀ w : F, ⟪z₀ - z₁ + σ • a - σ • b, w⟫_ℝ ≤ 0 := fun w ↦ by
        have hv := hle (z₁ + w)
        simp only [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply] at hv
        rw [show z₁ + w - z₁ = w by abel, inner_add_right, inner_add_right, mul_add,
          real_inner_comm (z₀ - z₁) w, real_inner_comm (σ • a) w, real_inner_smul_left] at hv
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        linarith
      have hnorm : ‖z₀ - z₁ + σ • a - σ • b‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]; exact h0 _
      have hvec : z₀ - z₁ + σ • a - σ • b = 0 :=
        norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (z₀ - z₁ + σ • a - σ • b)])
          (norm_nonneg _))
      have hdiff_eq : z₁ - (z₀ + σ • (a - b)) = -(z₀ - z₁ + σ • a - σ • b) := by
        rw [smul_sub]; abel
      exact eq_of_sub_eq_zero (by rw [hdiff_eq, hvec, neg_zero])
    · rw [hz₁, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
      have hdiff_v : z₀ - (z₀ + σ • (a - b)) + σ • a = σ • b := by rw [smul_sub]; abel
      rw [hdiff_v, real_inner_smul_right, inner_sub_left, real_inner_comm b v,
        real_inner_comm (z₀ + σ • (a - b)) b]
      linarith
  rw [hfn, hgrad z₀, hgrad z₁, sub_neg_eq_add]
  simpa using hsub_iff

/-- Constant-parameter equivalence: with `θk = 1`, `τk = τ`, `σk = σ`, and
`z_k = zPrev_k + σ • (A x_k - b)`, one step of the line-search method coincides with
`IsBregmanDualCVStep` on `φD = halfNormSq`, `g = charIndicator {b}`. -/
theorem isLineSearchStep_const_iff_dualCVStep {φP : E → EReal}
    {f : E → EReal} {h : E → ℝ} {A : E →L[ℝ] F} {b : F} {τ σ : ℝ}
    {zPrev_k z_k : F} {x_k : E} {zBar_next : F} {x_next : E} {z_next : F}
    (hz_k : z_k = zPrev_k + σ • (A x_k - b)) :
    IsLineSearchStep φP f h A b 1 τ σ zPrev_k z_k x_k zBar_next x_next z_next ↔
      zBar_next = 2 • z_k - zPrev_k ∧
        IsBregmanDualCVStep φP halfNormSq f (charIndicator ({b} : Set F)) h A τ σ
          x_k zPrev_k x_next z_k ∧
        z_next = z_k + σ • (A x_next - b) := by
  rw [isLineSearchStep_iff, isBregmanDualCVStep_iff,
    isBregmanProx_halfNormSq_fenchelConjugate_singleton_iff σ b zPrev_k (A x_k) z_k]
  simp only [one_smul]
  constructor
  · rintro ⟨hzBar, hx, hz⟩
    have h2 : z_k + (z_k - zPrev_k) = 2 • z_k - zPrev_k := by rw [two_smul]; abel
    rw [h2] at hzBar
    exact ⟨hzBar, ⟨hz_k, by rwa [hzBar] at hx⟩, hz⟩
  · rintro ⟨hzBar, ⟨_, hx⟩, hz⟩
    have h2 : 2 • z_k - zPrev_k = z_k + (z_k - zPrev_k) := by rw [two_smul]; abel
    exact ⟨by rwa [h2] at hzBar, by rwa [← hzBar] at hx, hz⟩

/-- Accepted backtracking line-search sequence for `minimize f(x) + h(x)` subject to `A x = b`,
starting from `x 0 ∈ interior (effDom φP) ∩ D` and `z^{(-1)} = z 0`, with initial stepsizes
`τInit, σInit > 0` and trial multipliers `1 ≤ θBar k`. -/
def IsLineSearchSeq (φP : E → EReal) (f : E → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F)
    (b : F) (δ τInit σInit : ℝ) (θBar θ τ σ : ℕ → ℝ) (x : ℕ → E) (zBar z : ℕ → F) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ 0 < τInit ∧ 0 < σInit ∧
    x 0 ∈ interior (effDom φP) ∩ D ∧
    ∀ k : ℕ, 1 ≤ θBar k ∧
      IsLineSearchStep φP f h A b (θ k) (τ k) (σ k)
        (histPrev (z 0) z k) (z k) (x k) (zBar (k + 1)) (x (k + 1)) (z (k + 1)) ∧
      LineSearchExitCond φP h A δ (τ k) (σ k) (x k) (x (k + 1)) (zBar (k + 1)) (z (k + 1)) ∧
      ((θ k = θBar k ∧ τ k = θ k * histPrev τInit τ k ∧ σ k = θ k * histPrev σInit σ k) ∨
        ∃ m : ℕ, θ k = (2 : ℝ) ^ (-((m + 1) : ℤ)) * θBar k ∧
          τ k = θ k * histPrev τInit τ k ∧ σ k = θ k * histPrev σInit σ k ∧
          ∃ zB xT zT,
            IsLineSearchStep φP f h A b (2 * θ k) (2 * τ k) (2 * σ k)
              (histPrev (z 0) z k) (z k) (x k) zB xT zT ∧
            ¬ LineSearchExitCond φP h A δ (2 * τ k) (2 * σ k) (x k) xT zB zT)

theorem isLineSearchSeq_def (φP : E → EReal) (f : E → EReal) (D : Set E) (h : E → ℝ)
    (A : E →L[ℝ] F) (b : F) (δ τInit σInit : ℝ) (θBar θ τ σ : ℕ → ℝ) (x : ℕ → E)
    (zBar z : ℕ → F) :
    IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z ↔
      0 < δ ∧ δ ≤ 1 ∧ 0 < τInit ∧ 0 < σInit ∧ x 0 ∈ interior (effDom φP) ∩ D ∧
        ∀ k : ℕ, 1 ≤ θBar k ∧
          IsLineSearchStep φP f h A b (θ k) (τ k) (σ k)
            (histPrev (z 0) z k) (z k) (x k) (zBar (k + 1)) (x (k + 1)) (z (k + 1)) ∧
          LineSearchExitCond φP h A δ (τ k) (σ k) (x k) (x (k + 1)) (zBar (k + 1)) (z (k + 1)) ∧
          ((θ k = θBar k ∧ τ k = θ k * histPrev τInit τ k ∧ σ k = θ k * histPrev σInit σ k) ∨
            ∃ m : ℕ, θ k = (2 : ℝ) ^ (-((m + 1) : ℤ)) * θBar k ∧
              τ k = θ k * histPrev τInit τ k ∧ σ k = θ k * histPrev σInit σ k ∧
              ∃ zB xT zT,
                IsLineSearchStep φP f h A b (2 * θ k) (2 * τ k) (2 * σ k)
                  (histPrev (z 0) z k) (z k) (x k) zB xT zT ∧
                ¬ LineSearchExitCond φP h A δ (2 * τ k) (2 * σ k) (x k) xT zB zT) :=
  (Iff.rfl)

end LineSearchStepDefs

end LineSearchDefs

/-! ### Backtracking Termination and Parameter Lower Bounds -/

section ParameterBoundsAndTermination

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Sufficient stepsize condition ensuring `LineSearchExitCond` holds for any `δ : ℝ`,
handling both `δ^2 - τk * L > 0` and the `δ^2 - τk * L = 0`, `A = 0` boundary. -/
theorem lineSearchExitCond_of_step_le {φP : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ}
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {δ τk σk : ℝ} (hτk : 0 < τk) (hσk : 0 < σk)
    (hcond : τk * σk * (dualPairOpNorm p norm A) ^ 2 + τk * L ≤ δ ^ 2)
    {x_k x_next : E} (hx_k : x_k ∈ interior (effDom φP)) (hx_next : x_next ∈ effDom φP)
    (zBar_next z_next : F) :
    LineSearchExitCond φP h A δ τk σk x_k x_next zBar_next z_next := by
  rw [lineSearchExitCond_iff]
  have hh_lip := (isRelativelySmooth_iff.1 hL).2 x_next hx_next x_k hx_k
  have hP_nn : 0 ≤ bregmanDist φP x_next x_k :=
    (mul_nonneg (by positivity) (sq_nonneg _)).trans
      ((isBregmanStrongConvex_iff.1 hP) x_next hx_next x_k hx_k)
  set δ₁ : ℝ := δ ^ 2 - τk * L
  have hδ₁_nn : 0 ≤ δ₁ := by
    nlinarith [mul_nonneg hτk.le hσk.le, sq_nonneg (dualPairOpNorm p norm A)]
  rcases eq_or_lt_of_le hδ₁_nn with hδ₁_zero | hδ₁_pos
  · have hA_sq : τk * σk * (dualPairOpNorm p norm A) ^ 2 ≤ 0 := by linarith
    have hnormA : dualPairOpNorm p norm A = 0 := by
      have h1 : (dualPairOpNorm p norm A) ^ 2 ≤ 0 := by nlinarith [mul_pos hτk hσk]
      exact sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _))
    have hinner0 : ⟪z_next - zBar_next, A (x_next - x_k)⟫_ℝ = 0 := by
      have hpos := inner_le_dualPairOpNorm hbdd (x_next - x_k) (z_next - zBar_next)
      have hneg := inner_le_dualPairOpNorm hbdd (x_next - x_k) (-(z_next - zBar_next))
      rw [hnormA, zero_mul, zero_mul] at hpos
      rw [inner_neg_left, norm_neg, hnormA, zero_mul, zero_mul] at hneg
      linarith
    have hL_eq : L = δ ^ 2 / τk := by
      have : τk * L = δ ^ 2 := by linarith
      field_simp [hτk.ne']; linarith
    rw [hL_eq] at hh_lip
    rw [hinner0, zero_add]
    linarith [(by positivity : (0 : ℝ) ≤ 1 / (2 * σk) * ‖zBar_next - z_next‖ ^ 2)]
  · have hF_dom : effDom (halfNormSq : F → EReal) = univ := (halfNormSq_conv_diff_ls (G := F)).1
    have hdel := abs_inner_le_weighted_bregmanDist hp TauCeti.isDualNormPair_norm hbdd hP
      (isBregmanStrongConvex_halfNormSq (E := F)) hτk hσk hδ₁_pos zero_lt_one
      (by linarith : σk * τk * (dualPairOpNorm p norm A) ^ 2 ≤ δ₁ * 1) hx_next hx_k
      (hF_dom ▸ mem_univ z_next) (by rw [hF_dom, interior_univ]; exact mem_univ zBar_next)
    have habs := (abs_le.1 (hdel.1.trans hdel.2)).2
    rw [bregmanDist_halfNormSq] at habs
    have hcomb : ⟪z_next - zBar_next, A (x_next - x_k)⟫_ℝ ≤
        (δ ^ 2 / τk - L) * bregmanDist φP x_next x_k +
          (1 / (2 * σk)) * ‖zBar_next - z_next‖ ^ 2 := by
      have h1 : δ₁ / τk = δ ^ 2 / τk - L := by dsimp only [δ₁]; field_simp [hτk.ne']
      have h2 : 1 / σk * (1 / 2 * ‖z_next - zBar_next‖ ^ 2) =
          (1 / (2 * σk)) * ‖zBar_next - z_next‖ ^ 2 := by rw [norm_sub_rev]; ring
      rw [h1, h2] at habs
      exact habs
    linarith

/-- Finite termination of backtracking search: for positive `δ, τPrev, σPrev` and `1 ≤ θBar`,
if trial steps exist at each dyadic scaling `2^(-i) * θBar`, there is a smallest `i : ℕ` where
`LineSearchExitCond` succeeds. -/
theorem exists_minimal_backtracking_step {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τPrev σPrev θBar : ℝ} (hδ : 0 < δ) (hτPrev : 0 < τPrev) (hσPrev : 0 < σPrev)
    (hθBar : 1 ≤ θBar) {x_k : E} (hx_k : x_k ∈ interior (effDom φP)) (zPrev_k z_k : F)
    (htrial : ∀ i : ℕ, let θi := (2 : ℝ) ^ (-(i : ℤ)) * θBar
      ∃ zB xT zT, IsLineSearchStep φP f h A b θi (θi * τPrev) (θi * σPrev)
        zPrev_k z_k x_k zB xT zT) :
    ∃ i : ℕ, let θi := (2 : ℝ) ^ (-(i : ℤ)) * θBar
      (∃ zB xT zT, IsLineSearchStep φP f h A b θi (θi * τPrev) (θi * σPrev)
          zPrev_k z_k x_k zB xT zT ∧
        LineSearchExitCond φP h A δ (θi * τPrev) (θi * σPrev) x_k xT zB zT) ∧
      (∀ m : ℕ, m < i →
        let θm := (2 : ℝ) ^ (-(m : ℤ)) * θBar
        ∀ zB xT zT, IsLineSearchStep φP f h A b θm (θm * τPrev) (θm * σPrev)
            zPrev_k z_k x_k zB xT zT →
          ¬ LineSearchExitCond φP h A δ (θm * τPrev) (θm * σPrev) x_k xT zB zT) := by
  classical
  let P : ℕ → Prop := fun i ↦
    let θi := (2 : ℝ) ^ (-(i : ℤ)) * θBar
    ∃ zB xT zT, IsLineSearchStep φP f h A b θi (θi * τPrev) (θi * σPrev)
        zPrev_k z_k x_k zB xT zT ∧
      LineSearchExitCond φP h A δ (θi * τPrev) (θi * σPrev) x_k xT zB zT
  have hpow0 : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (-(i : ℤ))) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact ht.congr fun i ↦ by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hcond_tend : Tendsto (fun i : ℕ ↦
      ((2 : ℝ) ^ (-(i : ℤ)) * θBar * τPrev) * ((2 : ℝ) ^ (-(i : ℤ)) * θBar * σPrev) *
          (dualPairOpNorm p norm A) ^ 2 +
        ((2 : ℝ) ^ (-(i : ℤ)) * θBar * τPrev) * L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (-(i : ℤ)) * θBar * τPrev) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hpow0.mul_const θBar).mul_const τPrev
    have h2 : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (-(i : ℤ)) * θBar * σPrev) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hpow0.mul_const θBar).mul_const σPrev
    simpa only [zero_mul, add_zero] using
      ((h1.mul h2).mul_const ((dualPairOpNorm p norm A) ^ 2)).add (h1.mul_const L)
  have hex : ∃ i : ℕ, P i := by
    obtain ⟨N, hN⟩ := (hcond_tend.eventually (ge_mem_nhds (sq_pos_of_pos hδ))).exists
    refine ⟨N, ?_⟩
    obtain ⟨zB, xT, zT, hstep⟩ := htrial N
    have hθ_pos : 0 < (2 : ℝ) ^ (-(N : ℤ)) * θBar := by positivity
    have hxT_dom : xT ∈ effDom φP :=
      interior_subset ((isBregmanProx_iff.1 (isLineSearchStep_iff.1 hstep).2.1).1.2)
    exact ⟨zB, xT, zT, hstep, lineSearchExitCond_of_step_le hp hP hL hbdd
      (mul_pos hθ_pos hτPrev) (mul_pos hθ_pos hσPrev) hN hx_k hxT_dom zB zT⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm zB xT zT hstep hec ↦ ?_⟩
  exact Nat.find_min hex hm ⟨zB, xT, zT, hstep, hec⟩

/-- Explicit theoretical stepsize lower bound guarding the `normA = 0` boundary:
`min τInit ((-L + sqrt(L^2 + 4 δ^2 β normA^2)) / (4 β normA^2))` when `normA ≠ 0`, and
`min τInit (δ^2 / (2 L))` (or `τInit` if `L ≤ 0`) when `normA = 0`. -/
def lineSearchTauMin (τInit β normA L δ : ℝ) : ℝ :=
  if normA = 0 then (if 0 < L then min τInit (δ ^ 2 / (2 * L)) else τInit)
  else min τInit
    ((-L + Real.sqrt (L ^ 2 + 4 * δ ^ 2 * β * normA ^ 2)) / (4 * β * normA ^ 2))

theorem lineSearchTauMin_def (τInit β normA L δ : ℝ) :
    lineSearchTauMin τInit β normA L δ =
      if normA = 0 then (if 0 < L then min τInit (δ ^ 2 / (2 * L)) else τInit)
      else min τInit
        ((-L + Real.sqrt (L ^ 2 + 4 * δ ^ 2 * β * normA ^ 2)) / (4 * β * normA ^ 2)) := (rfl)

theorem lineSearchTauMin_eq_printed {τInit β normA L δ : ℝ} (hA : normA ≠ 0) :
    lineSearchTauMin τInit β normA L δ =
      min τInit
        ((-L + Real.sqrt (L ^ 2 + 4 * δ ^ 2 * β * normA ^ 2)) / (4 * β * normA ^ 2)) := by
  simp [lineSearchTauMin, hA]

theorem lineSearchTauMin_le_left (τInit β normA L δ : ℝ) :
    lineSearchTauMin τInit β normA L δ ≤ τInit := by
  dsimp only [lineSearchTauMin]; split_ifs
  · exact min_le_left _ _
  · exact le_rfl
  · exact min_le_left _ _

theorem lineSearchTauMin_pos {τInit β normA L δ : ℝ} (hτ : 0 < τInit) (hβ : 0 < β)
    (hL : 0 ≤ L) (hδ : 0 < δ) : 0 < lineSearchTauMin τInit β normA L δ := by
  dsimp only [lineSearchTauMin]; split_ifs with hA hL_pos
  · exact lt_min hτ (div_pos (sq_pos_of_pos hδ) (by positivity))
  · exact hτ
  · refine lt_min hτ (div_pos ?_ (by positivity))
    have hpos : 0 < 4 * δ ^ 2 * β * normA ^ 2 := by positivity
    have hlt : L ^ 2 < L ^ 2 + 4 * δ ^ 2 * β * normA ^ 2 := by linarith
    have hsqrt : L < Real.sqrt (L ^ 2 + 4 * δ ^ 2 * β * normA ^ 2) :=
      (Real.sqrt_sq hL).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg L) hlt)
    linarith

/-- Induction theorem proving positive stepsize ratio invariance and the explicit lower bounds
`lineSearchTauMin ≤ τ k` and `β * lineSearchTauMin ≤ σ k` for every accepted line-search
sequence. -/
theorem lineSearch_param_lbnd {φP f : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z) :
    let β := σInit / τInit
    let τMin := lineSearchTauMin τInit β (dualPairOpNorm p norm A) L δ
    ∀ k : ℕ, 0 < τ k ∧ 0 < σ k ∧ σ k = β * τ k ∧ τMin ≤ τ k ∧ β * τMin ≤ σ k := by
  obtain ⟨hδ, _, hτInit, hσInit, hx0, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  intro β τMin
  have hβ_pos : 0 < β := div_pos hσInit hτInit
  have hpos_ratio : ∀ k : ℕ, 0 < τ k ∧ 0 < σ k ∧ σ k = β * τ k := by
    intro k; induction k with
    | zero =>
      obtain ⟨hθBar, _, _, hbr⟩ := hstep_all 0
      have hθ_pos : 0 < θ 0 := by
        rcases hbr with ⟨heq, _⟩ | ⟨m, heq, _⟩
        · linarith
        · rw [heq]; positivity
      rcases hbr with ⟨_, hτ0, hσ0⟩ | ⟨m, _, hτ0, hσ0, _⟩ <;>
        · simp only [histPrev_zero] at hτ0 hσ0
          refine ⟨by nlinarith, by nlinarith, ?_⟩
          rw [hσ0, hτ0]; dsimp only [β]; field_simp [hτInit.ne']
    | succ m ih =>
      obtain ⟨hθBar, _, _, hbr⟩ := hstep_all (m + 1)
      have hθ_pos : 0 < θ (m + 1) := by
        rcases hbr with ⟨heq, _⟩ | ⟨j, heq, _⟩
        · linarith
        · rw [heq]; positivity
      rcases hbr with ⟨_, hτm, hσm⟩ | ⟨j, _, hτm, hσm, _⟩ <;>
        · simp only [histPrev_succ] at hτm hσm
          rw [hτm, hσm]
          refine ⟨mul_pos hθ_pos ih.1, mul_pos hθ_pos ih.2.1, ?_⟩
          rw [ih.2.2]; ring
  have hx_int : ∀ k : ℕ, x k ∈ interior (effDom φP) := fun k ↦ by
    cases k with
    | zero => exact hx0.1
    | succ m => exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
  have hback_lbnd : ∀ k : ℕ, ∀ zB xT zT,
      IsLineSearchStep φP f h A b (2 * θ k) (2 * τ k) (2 * σ k)
        (histPrev (z 0) z k) (z k) (x k) zB xT zT →
      ¬ LineSearchExitCond φP h A δ (2 * τ k) (2 * σ k) (x k) xT zB zT →
      τMin ≤ τ k := fun k zB xT zT htr hnot ↦ by
    have hτk_pos := (hpos_ratio k).1; have hσk_pos := (hpos_ratio k).2.1
    have hσk_eq := (hpos_ratio k).2.2
    have hxT_dom : xT ∈ effDom φP :=
      interior_subset (isBregmanProx_iff.1 (isLineSearchStep_iff.1 htr).2.1).1.2
    have hgt : δ ^ 2 < (2 * τ k) * (2 * σ k) * (dualPairOpNorm p norm A) ^ 2 +
        (2 * τ k) * L := by
      by_contra hle; push Not at hle
      exact hnot (lineSearchExitCond_of_step_le hp hP hL hbdd (by positivity)
        (by positivity) hle (hx_int k) hxT_dom zB zT)
    have ht_pos : 0 < 2 * τ k := by positivity
    rw [hσk_eq] at hgt
    by_cases hA : dualPairOpNorm p norm A = 0
    · rw [hA, zero_pow two_ne_zero, mul_zero, zero_add] at hgt
      have hL_pos : 0 < L := by
        by_contra hLn; have hLeq : L = 0 := le_antisymm (not_lt.1 hLn) hL_nn
        rw [hLeq, mul_zero] at hgt; linarith [sq_pos_of_pos hδ]
      have hmin : τMin ≤ δ ^ 2 / (2 * L) := by
        simp only [τMin, lineSearchTauMin, hA, hL_pos, ↓reduceIte]; exact min_le_right _ _
      have hdiv : δ ^ 2 / (2 * L) < τ k := by rw [div_lt_iff₀ (by positivity)]; linarith
      exact hmin.trans hdiv.le
    · set normA := dualPairOpNorm p norm A
      set a := β * normA ^ 2
      have ha_pos : 0 < a := by
        have hnA : 0 < normA := lt_of_le_of_ne (dualPairOpNorm_nonneg p norm A) (Ne.symm hA)
        positivity
      set r := (-L + Real.sqrt (L ^ 2 + 4 * a * δ ^ 2)) / (2 * a)
      have hr_pos : 0 < r := by
        have hpos4 : 0 < 4 * a * δ ^ 2 := by positivity
        have hlt : L < Real.sqrt (L ^ 2 + 4 * a * δ ^ 2) :=
          (Real.sqrt_sq hL_nn).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith))
        exact div_pos (by linarith) (by positivity)
      have hr_eq : a * r ^ 2 + L * r = δ ^ 2 := by
        have hsq : Real.sqrt (L ^ 2 + 4 * a * δ ^ 2) ^ 2 = L ^ 2 + 4 * a * δ ^ 2 :=
          Real.sq_sqrt (by positivity)
        have har : r * (2 * a) = -L + Real.sqrt (L ^ 2 + 4 * a * δ ^ 2) :=
          div_mul_cancel₀ _ (by positivity)
        have hquad : (r * (2 * a) + L) ^ 2 = L ^ 2 + 4 * a * δ ^ 2 := by
          rw [har, neg_add_cancel_comm, hsq]
        exact mul_left_cancel₀ (by positivity : (4 * a) ≠ 0) (by linarith)
      have hgt' : δ ^ 2 < a * (2 * τ k) ^ 2 + L * (2 * τ k) := by dsimp only [a]; linarith
      have hfact : 0 < (2 * τ k - r) * (a * (2 * τ k + r) + L) := by nlinarith [hr_eq, hgt']
      have hden : 0 < a * (2 * τ k + r) + L := by positivity
      have hr_lt : r < 2 * τ k := by
        have hsub := pos_of_mul_pos_left hfact hden.le; linarith
      have hr2 : r / 2 =
          (-L + Real.sqrt (L ^ 2 + 4 * δ ^ 2 * β * normA ^ 2)) / (4 * β * normA ^ 2) := by
        dsimp only [r, a]; field_simp [ha_pos.ne', hβ_pos.ne']; ring_nf
      have hmin : τMin ≤ r / 2 := by
        have hprint : τMin = min τInit (r / 2) := by
          dsimp only [τMin]; rw [lineSearchTauMin_eq_printed hA, ← hr2]
        exact hprint ▸ min_le_right _ _
      exact hmin.trans (by linarith)
  have hτ_lbnd : ∀ k : ℕ, τMin ≤ τ k := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨hθBar, _, _, hbr⟩ := hstep_all 0
      rcases hbr with ⟨hθ0, hτ0, _⟩ | ⟨_, _, hτ0, _, zB, xT, zT, htr, hnot⟩
      · simp only [histPrev_zero] at hτ0
        have h1 : τInit ≤ τ 0 := by rw [hτ0, hθ0]; exact le_mul_of_one_le_left hτInit.le hθBar
        exact (lineSearchTauMin_le_left ..).trans h1
      · exact hback_lbnd 0 zB xT zT htr hnot
    | succ m ih =>
      obtain ⟨hθBar, _, _, hbr⟩ := hstep_all (m + 1)
      rcases hbr with ⟨hθm, hτm, _⟩ | ⟨_, _, hτm, _, zB, xT, zT, htr, hnot⟩
      · simp only [histPrev_succ] at hτm
        have hm_pos := (hpos_ratio m).1
        have h1 : τ m ≤ τ (m + 1) := by rw [hτm, hθm]; exact le_mul_of_one_le_left hm_pos.le hθBar
        exact ih.trans h1
      · exact hback_lbnd (m + 1) zB xT zT htr hnot
  exact fun k ↦ ⟨(hpos_ratio k).1, (hpos_ratio k).2.1, (hpos_ratio k).2.2, hτ_lbnd k, by
    rw [(hpos_ratio k).2.2]; exact mul_le_mul_of_nonneg_left (hτ_lbnd k) hβ_pos.le⟩

end ParameterBoundsAndTermination

/-! ### Equality-Constrained Lagrangian and One-Iteration Analysis -/

section EqLagrangianBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Equality-constrained Lagrangian `(f x).toReal + h x + ⟪z, A x - b⟫_ℝ`. -/
def eqLagrangian (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) (z : F) : ℝ :=
  (f x).toReal + h x + ⟪z, A x - b⟫_ℝ

theorem eqLagrangian_def (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) (z : F) :
    eqLagrangian f h A b x z = (f x).toReal + h x + ⟪z, A x - b⟫_ℝ := (rfl)

@[simp, grind =] theorem eqLagrangian_apply (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (b : F)
    (x : E) (z : F) :
    eqLagrangian f h A b x z = (f x).toReal + h x + ⟪z, A x - b⟫_ℝ := (rfl)

/-- Agreement of `eqLagrangian` with `lagrangian` specialized to `g = charIndicator {b}`. -/
theorem lagrangian_charIndicator_singleton (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (b : F)
    (x : E) (z : F) :
    lagrangian f (charIndicator ({b} : Set F)) h A x z = eqLagrangian f h A b x z := by
  rw [lagrangian_apply, eqLagrangian_apply, fenchelConjugate_charIndicator_singleton,
    EReal.toReal_coe, inner_sub_right, real_inner_comm b z]; ring

/-- Left convexity of `eqLagrangian` on `effDom f ∩ D` whenever `f` has convex epigraph and `h`
is convex on `D`. -/
theorem eqLagrangian_convex_left {f : E → EReal} {D : Set E} {h : E → ℝ} (A : E →L[ℝ] F) (b : F)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (z : F) :
    ConvexOn ℝ (effDom f ∩ D) (fun x ↦ eqLagrangian f h A b x z) := by
  have hc := lagrangian_convex_left (g := charIndicator ({b} : Set F)) A hf_bot hf_conv hh_conv z
  simpa only [lagrangian_charIndicator_singleton] using hc

/-- Right concavity of `eqLagrangian` on `univ` (affine in `z`). -/
theorem eqLagrangian_concave_right (f : E → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) :
    ConcaveOn ℝ univ (fun z ↦ eqLagrangian f h A b x z) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ c d _ _ hcd ↦ ?_⟩
  simp only [eqLagrangian_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
  linarith [show (c + d) * ((f x).toReal + h x) = (f x).toReal + h x by rw [hcd, one_mul]]

end EqLagrangianBasic

section OneIteration

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Nonnegativity of `eqLagrangian f h A b x₁ zStar - eqLagrangian f h A b xStar z₁` at any
optimal pair `(xStar, zStar)` for `g = charIndicator {b}`. -/
theorem eqLagrangian_sub_nonneg_of_isOptimalPair {f : E → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} {b : F} (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f (charIndicator ({b} : Set F)) D h A xStar zStar)
    {x : E} (hx : x ∈ effDom f ∩ D) (z : F) :
    0 ≤ eqLagrangian f h A b x zStar - eqLagrangian f h A b xStar z := by
  obtain ⟨hxS_D, hsub_f, hsub_g⟩ := isOptimalPair_iff.1 hopt
  have hAxS : A xStar = b := by
    simp only [TauCeti.mem_subdifferential_iff, fenchelConjugate_charIndicator_singleton] at hsub_g
    have h0 : ∀ w : F, ⟪A xStar - b, w⟫_ℝ ≤ 0 := fun w ↦ by
      have hw := hsub_g.2.2 (zStar + w)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
        show zStar + w - zStar = w by abel, inner_add_right, real_inner_comm (A xStar) w] at hw
      rw [inner_sub_left]; linarith
    have hn : ‖A xStar - b‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; exact h0 _
    exact eq_of_sub_eq_zero (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (A xStar - b)])
      (norm_nonneg _)))
  have hf_inc := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_f
    (mem_effDom_iff.1 hx.1)
  rw [innerₗ_apply_apply, inner_neg_right, inner_add_right, adjoint_inner_right,
    real_inner_comm (gradient h xStar) (x - xStar), real_inner_comm zStar (A (x - xStar)),
    map_sub, inner_sub_right] at hf_inc
  have hh_tang := convexOn_tangent_le_ls hh_conv hxS_D hx.2 (hh_diff xStar hxS_D)
  rw [eqLagrangian_apply, eqLagrangian_apply, hAxS, sub_self, inner_zero_right, add_zero,
    show ⟪zStar, A x - b⟫_ℝ = ⟪zStar, A x⟫_ℝ - ⟪zStar, A xStar⟫_ℝ by
      rw [hAxS, inner_sub_right]]
  linarith

/-- **Repaired one-iteration analysis** for the line-search algorithm: holds unconditionally for
all `1 ≤ k`, and at `k = 0` under initial primal feasibility `A (x 0) = b`. -/
theorem lineSearch_one_iter {φP f : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {k : ℕ} (hk : 1 ≤ k ∨ A (x 0) = b) {x' : E} (hx' : x' ∈ effDom f ∩ effDom φP) (z' : F) :
    eqLagrangian f h A b (x (k + 1)) z' - eqLagrangian f h A b x' (zBar (k + 1)) ≤
      (τ k)⁻¹ * (bregmanDist φP x' (x k) - bregmanDist φP x' (x (k + 1)) -
          (1 - δ ^ 2) * bregmanDist φP (x (k + 1)) (x k)) +
        (1 / (2 * σ k)) * (‖z' - z k‖ ^ 2 - ‖z' - z (k + 1)‖ ^ 2 - ‖zBar (k + 1) - z k‖ ^ 2) := by
  obtain ⟨hδ, _, hτInit, hσInit, hx0, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  obtain ⟨_, hstep_k, hexit_k, hbr_k⟩ := hstep_all k
  obtain ⟨hzBar_k, hprox_k, hz_k⟩ := isLineSearchStep_iff.1 hstep_k
  have hpos_k := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq k
  have hτk := hpos_k.1; have hσk := hpos_k.2.1
  have hdom : effDom φP ⊆ D := (isRelativelySmooth_iff.1 hL).1
  have hxk_int : x k ∈ interior (effDom φP) := by
    cases k with
    | zero => exact hx0.1
    | succ m => exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
  have hp_div : (f (x (k + 1))).toReal - (f x').toReal ≤
      (τ k)⁻¹ * (bregmanDist φP x' (x k) - bregmanDist φP x' (x (k + 1)) -
          bregmanDist φP (x (k + 1)) (x k)) +
        ⟪adjoint A (zBar (k + 1)), x' - x (k + 1)⟫_ℝ +
        ⟪gradient h (x k), x' - x (k + 1)⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left (bregmanProx_smul_three_point hφP_conv hφP_diff hf_bot
      hf_conv hτk hxk_int hprox_k hx') (inv_nonneg.2 hτk.le)
    rw [← mul_assoc, inv_mul_cancel₀ hτk.ne', one_mul, mul_add, real_inner_smul_left,
      ← mul_assoc, inv_mul_cancel₀ hτk.ne', one_mul, inner_add_left] at hm; linarith
  have hh_tang := convexOn_tangent_le_ls hh_conv (hdom (interior_subset hxk_int)) (hdom hx'.2)
    (hh_diff (x k) (hdom (interior_subset hxk_int)))
  have hh_grad_diff : ⟪gradient h (x k), x' - x (k + 1)⟫_ℝ =
      ⟪gradient h (x k), x' - x k⟫_ℝ - ⟪gradient h (x k), x (k + 1) - x k⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hd_curr : ⟪z' - z (k + 1), A (x (k + 1)) - b⟫_ℝ =
      (1 / (2 * σ k)) * (‖z' - z k‖ ^ 2 - ‖z' - z (k + 1)‖ ^ 2 - ‖z (k + 1) - z k‖ ^ 2) := by
    have hdiff : z (k + 1) - z k = σ k • (A (x (k + 1)) - b) := by rw [hz_k]; abel
    have hAx : A (x (k + 1)) - b = (σ k)⁻¹ • (z (k + 1) - z k) := by
      rw [hdiff, smul_smul, inv_mul_cancel₀ hσk.ne', one_smul]
    rw [hAx, real_inner_smul_right, inner_three_point_norm_sq z' (z (k + 1)) (z k)]
    field_simp [hσk.ne']
  have hd_prev : ⟪z (k + 1) - zBar (k + 1), A (x k) - b⟫_ℝ =
      (1 / (2 * σ k)) *
        (‖z (k + 1) - z k‖ ^ 2 - ‖z (k + 1) - zBar (k + 1)‖ ^ 2 - ‖zBar (k + 1) - z k‖ ^ 2) := by
    cases k with
    | zero =>
      rcases hk with hk1 | hAx0
      · omega
      · simp only [histPrev_zero, sub_self, smul_zero, add_zero] at hzBar_k
        simp [hAx0, hzBar_k]
    | succ m =>
      have hm_step := (isLineSearchStep_iff.1 (hstep_all m).2.1).2.2
      have hpos_m := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq m
      have hσm := hpos_m.2.1
      have hσ_rel : σ (m + 1) = θ (m + 1) * σ m := by
        rcases hbr_k with ⟨_, _, hσk'⟩ | ⟨_, _, _, hσk', _⟩ <;> simpa [histPrev_succ] using hσk'
      have hz_diff : z (m + 1) - z m = σ m • (A (x (m + 1)) - b) := by rw [hm_step]; abel
      simp only [histPrev_succ] at hzBar_k
      have hzBar_diff : zBar (m + 1 + 1) - z (m + 1) = θ (m + 1) • (z (m + 1) - z m) :=
        sub_eq_of_eq_add' hzBar_k
      have hAx : A (x (m + 1)) - b = (σ (m + 1))⁻¹ • (zBar (m + 1 + 1) - z (m + 1)) := by
        rw [hzBar_diff, hz_diff, smul_smul, smul_smul, hσ_rel]
        have hθ_ne : θ (m + 1) ≠ 0 := by
          intro h0; have : σ (m + 1) = 0 := by rw [hσ_rel, h0, zero_mul]
          linarith
        have hid : (θ (m + 1) * σ m)⁻¹ * θ (m + 1) * σ m = 1 := by
          rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hθ_ne hσm.ne')]
        rw [hid, one_smul]
      rw [hAx, real_inner_smul_right,
        inner_three_point_norm_sq (z (m + 1 + 1)) (zBar (m + 1 + 1)) (z (m + 1))]
      field_simp [hσk.ne']
  have hcross : ⟪z', A (x (k + 1)) - b⟫_ℝ - ⟪zBar (k + 1), A x' - b⟫_ℝ +
      ⟪adjoint A (zBar (k + 1)), x' - x (k + 1)⟫_ℝ =
      ⟪z (k + 1) - zBar (k + 1), A (x (k + 1) - x k)⟫_ℝ +
        ⟪z' - z (k + 1), A (x (k + 1)) - b⟫_ℝ + ⟪z (k + 1) - zBar (k + 1), A (x k) - b⟫_ℝ := by
    rw [adjoint_inner_left]
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  have hexit := lineSearchExitCond_iff.1 hexit_k
  have hd_sum : ⟪z' - z (k + 1), A (x (k + 1)) - b⟫_ℝ +
      ⟪z (k + 1) - zBar (k + 1), A (x k) - b⟫_ℝ +
      (1 / (2 * σ k)) * ‖zBar (k + 1) - z (k + 1)‖ ^ 2 =
      (1 / (2 * σ k)) * (‖z' - z k‖ ^ 2 - ‖z' - z (k + 1)‖ ^ 2 - ‖zBar (k + 1) - z k‖ ^ 2) := by
    rw [hd_curr, hd_prev, norm_sub_rev (zBar (k + 1)) (z (k + 1))]; ring
  have hsplit_tau : (τ k)⁻¹ * (bregmanDist φP x' (x k) - bregmanDist φP x' (x (k + 1)) -
      bregmanDist φP (x (k + 1)) (x k)) + (δ ^ 2 / τ k) * bregmanDist φP (x (k + 1)) (x k) =
      (τ k)⁻¹ * (bregmanDist φP x' (x k) - bregmanDist φP x' (x (k + 1)) -
        (1 - δ ^ 2) * bregmanDist φP (x (k + 1)) (x k)) := by ring
  rw [eqLagrangian_apply, eqLagrangian_apply]
  linarith

end OneIteration

/-! ### Weighted Ergodic `O(1/k)` Convergence -/

section ErgodicConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Weighted ergodic average `(∑ i ∈ Icc s k, w (i - 1))⁻¹ • ∑ i ∈ Icc s k, w (i - 1) • u i`. -/
def weightedErgodicAvg {V : Type*} [AddCommMonoid V] [Module ℝ V] (w : ℕ → ℝ) (u : ℕ → V)
    (s k : ℕ) : V :=
  (∑ i ∈ Finset.Icc s k, w (i - 1))⁻¹ • ∑ i ∈ Finset.Icc s k, w (i - 1) • u i

theorem weightedErgodicAvg_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (w : ℕ → ℝ)
    (u : ℕ → V) (s k : ℕ) :
    weightedErgodicAvg w u s k =
      (∑ i ∈ Finset.Icc s k, w (i - 1))⁻¹ • ∑ i ∈ Finset.Icc s k, w (i - 1) • u i := (rfl)

@[simp, grind =] theorem weightedErgodicAvg_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (w : ℕ → ℝ) (u : ℕ → V) (s k : ℕ) :
    weightedErgodicAvg w u s k =
      (∑ i ∈ Finset.Icc s k, w (i - 1))⁻¹ • ∑ i ∈ Finset.Icc s k, w (i - 1) • u i := (rfl)

private lemma weighted_sum_eqLagrangian_bound {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {s k : ℕ} (hs_pos : 1 ≤ s) (hsk : s ≤ k) (hinit : s = 1 → A (x 0) = b)
    {x' : E} (hx' : x' ∈ effDom f ∩ effDom φP) (z' : F) :
    let β := σInit / τInit
    let W := ∑ i ∈ Finset.Icc s k, τ (i - 1)
    0 < W ∧
      eqLagrangian f h A b (weightedErgodicAvg τ x s k) z' -
          eqLagrangian f h A b x' (weightedErgodicAvg τ zBar s k) ≤
        W⁻¹ * (bregmanDist φP x' (x (s - 1)) + (1 / (2 * β)) * ‖z' - z (s - 1)‖ ^ 2) := by
  obtain ⟨hδ, hδ_le, hτInit, hσInit, hx0, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  intro β W
  have hpar := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ (hpar (i - 1)).1)
    ⟨s, Finset.mem_Icc.2 ⟨le_rfl, hsk⟩⟩
  have hwt_nn : ∀ i ∈ Finset.Icc s k, 0 ≤ W⁻¹ * τ (i - 1) := fun i _ ↦
    mul_nonneg (inv_nonneg.2 hW_pos.le) (hpar (i - 1)).1.le
  have hwt_sum : ∑ i ∈ Finset.Icc s k, (W⁻¹ * τ (i - 1)) = 1 := by
    rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne'
  have hx_mem : ∀ i ∈ Finset.Icc s k, x i ∈ effDom f ∩ D := fun i hi ↦ by
    have hi1 : 1 ≤ i := hs_pos.trans (Finset.mem_Icc.1 hi).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    have hpr := isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1
    have hf_m : x (m + 1) ∈ effDom f := by
      rw [mem_effDom_iff]; intro htop
      have hd := mem_effDom_iff.1 hpr.1.1
      rw [htop, EReal.coe_mul_top_of_pos (hpar m).1] at hd; exact hd rfl
    exact ⟨hf_m, (isRelativelySmooth_iff.1 hL).1 (interior_subset hpr.1.2)⟩
  have hjx : eqLagrangian f h A b (weightedErgodicAvg τ x s k) z' ≤
      W⁻¹ * ∑ i ∈ Finset.Icc s k, τ (i - 1) * eqLagrangian f h A b (x i) z' := by
    have hj := (eqLagrangian_convex_left A b hf_bot hf_conv hh_conv z').map_sum_le
      hwt_nn hwt_sum hx_mem
    rw [weightedErgodicAvg_apply, Finset.smul_sum]
    simpa only [smul_eq_mul, mul_smul, ← Finset.mul_sum, mul_assoc] using hj
  have hjz : W⁻¹ * ∑ i ∈ Finset.Icc s k, τ (i - 1) * eqLagrangian f h A b x' (zBar i) ≤
      eqLagrangian f h A b x' (weightedErgodicAvg τ zBar s k) := by
    have hj := (eqLagrangian_concave_right f h A b x').le_map_sum (p := zBar)
      hwt_nn hwt_sum (fun _ _ ↦ mem_univ _)
    rw [weightedErgodicAvg_apply, Finset.smul_sum]
    simpa only [smul_eq_mul, mul_smul, ← Finset.mul_sum, mul_assoc] using hj
  have h1_step : ∀ j : ℕ, s - 1 ≤ j →
      τ j * (eqLagrangian f h A b (x (j + 1)) z' - eqLagrangian f h A b x' (zBar (j + 1))) ≤
        (bregmanDist φP x' (x j) + (1 / (2 * β)) * ‖z' - z j‖ ^ 2) -
          (bregmanDist φP x' (x (j + 1)) + (1 / (2 * β)) * ‖z' - z (j + 1)‖ ^ 2) := fun j hj ↦ by
    have hj_ok : 1 ≤ j ∨ A (x 0) = b := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
      · have hs1 : s = 1 := by omega
        exact .inr (hinit hs1)
      · exact .inl hpos
    have hτj := (hpar j).1; have hσj := (hpar j).2.1; have hratio := (hpar j).2.2
    have hxj_int : x j ∈ interior (effDom φP) := by
      cases j with
      | zero => exact hx0.1
      | succ m => exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
    have hxs_int : x (j + 1) ∈ interior (effDom φP) :=
      (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all j).2.1).2.1).1.2
    have hP_nn : 0 ≤ bregmanDist φP (x (j + 1)) (x j) :=
      (mul_nonneg (by positivity) (sq_nonneg _)).trans
        ((isBregmanStrongConvex_iff.1 hP) (x (j + 1)) (interior_subset hxs_int) (x j) hxj_int)
    have h1d : 0 ≤ (1 - δ ^ 2) * bregmanDist φP (x (j + 1)) (x j) :=
      mul_nonneg (by nlinarith) hP_nn
    have h1 := mul_le_mul_of_nonneg_left
      (lineSearch_one_iter hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot hf_conv hh_conv hh_diff
        hseq hj_ok hx' z') hτj.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτj.ne', one_mul] at h1
    have h2 : τ j * (1 / (2 * σ j)) = 1 / (2 * β) := by
      dsimp only [β]; rw [hratio.1]; field_simp [hτj.ne', hσInit.ne', hτInit.ne']
    have hβ_pos : 0 < β := div_pos hσInit hτInit
    have hdrop : 0 ≤ (1 / (2 * β)) * ‖zBar (j + 1) - z j‖ ^ 2 := by positivity
    rw [← mul_assoc, h2] at h1
    have hsplit_β : (1 / (2 * β)) *
        (‖z' - z j‖ ^ 2 - ‖z' - z (j + 1)‖ ^ 2 - ‖zBar (j + 1) - z j‖ ^ 2) =
        (1 / (2 * β)) * ‖z' - z j‖ ^ 2 - (1 / (2 * β)) * ‖z' - z (j + 1)‖ ^ 2 -
          (1 / (2 * β)) * ‖zBar (j + 1) - z j‖ ^ 2 := by ring
    linarith
  let V : ℕ → ℝ := fun j ↦ bregmanDist φP x' (x j) + (1 / (2 * β)) * ‖z' - z j‖ ^ 2
  have hsum_le : ∀ m : ℕ, s - 1 ≤ m →
      ∑ i ∈ Finset.Icc s (m + 1),
          τ (i - 1) * (eqLagrangian f h A b (x i) z' - eqLagrangian f h A b x' (zBar i)) ≤
        V (s - 1) - V (m + 1) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      have hss : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
      rw [hss, Finset.Icc_self, Finset.sum_singleton]
      have h1 := h1_step (s - 1) le_rfl
      dsimp only [V]; simpa [hss] using h1
    | succ m hm ih =>
      have hsle : s ≤ m + 1 + 1 := by omega
      rw [Finset.sum_Icc_succ_top hsle]
      have h1 := h1_step (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1 ⊢
      linarith
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_add_of_le' (hs_pos.trans hsk)
  have htel := hsum_le k0 (by omega)
  have hVk_nn : 0 ≤ V (k0 + 1) := by
    have hxk1_int : x (k0 + 1) ∈ interior (effDom φP) :=
      (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all k0).2.1).2.1).1.2
    have hP_nn : 0 ≤ bregmanDist φP x' (x (k0 + 1)) :=
      (mul_nonneg (by positivity) (sq_nonneg _)).trans
        ((isBregmanStrongConvex_iff.1 hP) x' hx'.2 (x (k0 + 1)) hxk1_int)
    have hβ_pos : 0 < β := div_pos hσInit hτInit
    dsimp only [V]; positivity
  have hcomb : W⁻¹ * ∑ i ∈ Finset.Icc s (k0 + 1),
      τ (i - 1) * (eqLagrangian f h A b (x i) z' - eqLagrangian f h A b x' (zBar i)) ≤
      W⁻¹ * V (s - 1) :=
    mul_le_mul_of_nonneg_left (htel.trans (by linarith)) (inv_nonneg.2 hW_pos.le)
  have hrew : W⁻¹ * ∑ i ∈ Finset.Icc s (k0 + 1),
        τ (i - 1) * (eqLagrangian f h A b (x i) z' - eqLagrangian f h A b x' (zBar i)) =
      W⁻¹ * ∑ i ∈ Finset.Icc s (k0 + 1), τ (i - 1) * eqLagrangian f h A b (x i) z' -
        W⁻¹ * ∑ i ∈ Finset.Icc s (k0 + 1), τ (i - 1) * eqLagrangian f h A b x' (zBar i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
  exact ⟨hW_pos, by linarith⟩

/-- Feasible-start `O(1/k)` ergodic convergence (`i ∈ Icc 1 k`, `A (x 0) = b`) matching both the
exact cumulative-stepsize bound and the `1 / (k * τMin)` rate. -/
theorem lineSearch_ergodic_le_of_feasible {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    (hAx0 : A (x 0) = b) {k : ℕ} (hk : 1 ≤ k) {x' : E} (hx' : x' ∈ effDom f ∩ effDom φP)
    (z' : F) :
    let β := σInit / τInit
    let τMin := lineSearchTauMin τInit β (dualPairOpNorm p norm A) L δ
    let W := ∑ i ∈ Finset.Icc 1 k, τ (i - 1)
    eqLagrangian f h A b (weightedErgodicAvg τ x 1 k) z' -
        eqLagrangian f h A b x' (weightedErgodicAvg τ zBar 1 k) ≤
      W⁻¹ * (bregmanDist φP x' (x 0) + (1 / (2 * β)) * ‖z' - z 0‖ ^ 2) ∧
    W⁻¹ * (bregmanDist φP x' (x 0) + (1 / (2 * β)) * ‖z' - z 0‖ ^ 2) ≤
      ((k : ℝ) * τMin)⁻¹ * (bregmanDist φP x' (x 0) + (1 / (2 * β)) * ‖z' - z 0‖ ^ 2) := by
  obtain ⟨hδ, _, hτInit, hσInit, hx0, _⟩ := (isLineSearchSeq_def ..).1 hseq
  intro β τMin W
  have hbd := weighted_sum_eqLagrangian_bound hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot
    hf_conv hh_conv hh_diff hseq le_rfl hk (fun _ ↦ hAx0) hx' z'
  refine ⟨hbd.2, ?_⟩
  have hpar := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
  have hτMin_pos := lineSearchTauMin_pos (normA := dualPairOpNorm p norm A) hτInit
    (div_pos hσInit hτInit) hL_nn hδ
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hW_ge : (k : ℝ) * τMin ≤ W := by
    calc (k : ℝ) * τMin = ∑ _i ∈ Finset.Icc 1 k, τMin := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Icc 1 k, τ (i - 1) := Finset.sum_le_sum fun i _ ↦ (hpar (i - 1)).2.2.2.1
  have hinv_le : W⁻¹ ≤ ((k : ℝ) * τMin)⁻¹ := inv_anti₀ (mul_pos hk_pos hτMin_pos) hW_ge
  have hV_nn : 0 ≤ bregmanDist φP x' (x 0) + (1 / (2 * β)) * ‖z' - z 0‖ ^ 2 := by
    have hP0 := (mul_nonneg (by positivity) (sq_nonneg _)).trans
      ((isBregmanStrongConvex_iff.1 hP) x' hx'.2 (x 0) hx0.1)
    have hβ_pos : 0 < β := div_pos hσInit hτInit
    positivity
  exact mul_le_mul_of_nonneg_right hinv_le hV_nn

/-- Unconditional `O(1/k)` ergodic convergence (`i ∈ Icc 2 k`, no assumption on `A (x 0)`). -/
theorem lineSearch_ergodic_le {φP f : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {k : ℕ} (hk : 2 ≤ k) {x' : E} (hx' : x' ∈ effDom f ∩ effDom φP) (z' : F) :
    let β := σInit / τInit
    let τMin := lineSearchTauMin τInit β (dualPairOpNorm p norm A) L δ
    let W := ∑ i ∈ Finset.Icc 2 k, τ (i - 1)
    eqLagrangian f h A b (weightedErgodicAvg τ x 2 k) z' -
        eqLagrangian f h A b x' (weightedErgodicAvg τ zBar 2 k) ≤
      W⁻¹ * (bregmanDist φP x' (x 1) + (1 / (2 * β)) * ‖z' - z 1‖ ^ 2) ∧
    W⁻¹ * (bregmanDist φP x' (x 1) + (1 / (2 * β)) * ‖z' - z 1‖ ^ 2) ≤
      (((k - 1 : ℕ) : ℝ) * τMin)⁻¹ *
        (bregmanDist φP x' (x 1) + (1 / (2 * β)) * ‖z' - z 1‖ ^ 2) := by
  obtain ⟨hδ, _, hτInit, hσInit, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  intro β τMin W
  have hbd := weighted_sum_eqLagrangian_bound hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot
    hf_conv hh_conv hh_diff hseq (by norm_num) hk (fun h ↦ by omega) hx' z'
  refine ⟨hbd.2, ?_⟩
  have hpar := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
  have hτMin_pos := lineSearchTauMin_pos (normA := dualPairOpNorm p norm A) hτInit
    (div_pos hσInit hτInit) hL_nn hδ
  have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hW_ge : ((k - 1 : ℕ) : ℝ) * τMin ≤ W := by
    calc ((k - 1 : ℕ) : ℝ) * τMin = ∑ _i ∈ Finset.Icc 2 k, τMin := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
      _ ≤ ∑ i ∈ Finset.Icc 2 k, τ (i - 1) := Finset.sum_le_sum fun i _ ↦ (hpar (i - 1)).2.2.2.1
  have hinv_le : W⁻¹ ≤ (((k - 1 : ℕ) : ℝ) * τMin)⁻¹ :=
    inv_anti₀ (mul_pos hk1_pos hτMin_pos) hW_ge
  have hV_nn : 0 ≤ bregmanDist φP x' (x 1) + (1 / (2 * β)) * ‖z' - z 1‖ ^ 2 := by
    have hx1_int := (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all 0).2.1).2.1).1.2
    have hP1 := (mul_nonneg (by positivity) (sq_nonneg _)).trans
      ((isBregmanStrongConvex_iff.1 hP) x' hx'.2 (x 1) hx1_int)
    have hβ_pos : 0 < β := div_pos hσInit hτInit
    positivity
  exact mul_le_mul_of_nonneg_right hinv_le hV_nn

/-- Saddle-point specialization of `lineSearch_ergodic_le_of_feasible` (at `(xStar, zStar)`,
noting the source `h(z⋆)` typo is `h(x⋆)`). -/
theorem lineSearch_ergodic_saddle_le_of_feasible {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    (hAx0 : A (x 0) = b) {k : ℕ} (hk : 1 ≤ k) {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f (charIndicator ({b} : Set F)) D h A xStar zStar)
    (hxStar : xStar ∈ effDom φP) :
    let β := σInit / τInit
    let W := ∑ i ∈ Finset.Icc 1 k, τ (i - 1)
    0 ≤ eqLagrangian f h A b (weightedErgodicAvg τ x 1 k) zStar -
          eqLagrangian f h A b xStar (weightedErgodicAvg τ zBar 1 k) ∧
      eqLagrangian f h A b (weightedErgodicAvg τ x 1 k) zStar -
          eqLagrangian f h A b xStar (weightedErgodicAvg τ zBar 1 k) ≤
        W⁻¹ * (bregmanDist φP xStar (x 0) + (1 / (2 * β)) * ‖zStar - z 0‖ ^ 2) := by
  obtain ⟨_, _, _, _, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  have hpar := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
  have hx_avg_mem : weightedErgodicAvg τ x 1 k ∈ effDom f ∩ D := by
    have hW_pos : 0 < ∑ i ∈ Finset.Icc 1 k, τ (i - 1) :=
      Finset.sum_pos (fun i _ ↦ (hpar (i - 1)).1) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
    have hdom_f : Convex ℝ (effDom f) := by
      simpa [effDom_def] using TauCeti.convex_setOf_ne_top hf_conv
    have hx_mem : ∀ i ∈ Finset.Icc 1 k, x i ∈ effDom f ∧ x i ∈ D := fun i hi ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hi).1
      have hpr := isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1
      have hfm : x (m + 1) ∈ effDom f := by
        rw [mem_effDom_iff]; intro ht; have hd := mem_effDom_iff.1 hpr.1.1
        rw [ht, EReal.coe_mul_top_of_pos (hpar m).1] at hd; exact hd rfl
      exact ⟨hfm, (isRelativelySmooth_iff.1 hL).1 (interior_subset hpr.1.2)⟩
    have hsum_w : ∑ i ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 k, τ (j - 1))⁻¹ * τ (i - 1) = 1 := by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne'
    have hnn : ∀ i ∈ Finset.Icc 1 k,
        0 ≤ (∑ j ∈ Finset.Icc 1 k, τ (j - 1))⁻¹ * τ (i - 1) := fun i _ ↦
      mul_nonneg (inv_nonneg.2 hW_pos.le) (hpar (i - 1)).1.le
    rw [weightedErgodicAvg_apply, Finset.smul_sum]
    simp_rw [smul_smul]
    exact ⟨hdom_f.sum_mem hnn hsum_w fun i hi ↦ (hx_mem i hi).1,
      hh_conv.1.sum_mem hnn hsum_w fun i hi ↦ (hx_mem i hi).2⟩
  have hxS_dom := mem_effDom_iff.2
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (isOptimalPair_iff.1 hopt).2.1)
  have hnonneg := eqLagrangian_sub_nonneg_of_isOptimalPair hh_conv hh_diff hopt hx_avg_mem
    (weightedErgodicAvg τ zBar 1 k)
  exact ⟨hnonneg, (lineSearch_ergodic_le_of_feasible hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot
    hf_conv hh_conv hh_diff hseq hAx0 hk ⟨hxS_dom, hxStar⟩ zStar).1⟩

private lemma weightedErgodicAvg_mem_dom_ls {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hh_conv : ConvexOn ℝ D h)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) : weightedErgodicAvg τ x s k ∈ effDom f ∩ D := by
  obtain ⟨_, _, _, _, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  have hpar := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
  set W := ∑ i ∈ Finset.Icc s k, τ (i - 1)
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ (hpar (i - 1)).1)
    ⟨s, Finset.mem_Icc.2 ⟨le_rfl, hsk⟩⟩
  have hdom_f : Convex ℝ (effDom f) := by
    simpa [effDom_def] using TauCeti.convex_setOf_ne_top hf_conv
  have hx_mem : ∀ i ∈ Finset.Icc s k, x i ∈ effDom f ∧ x i ∈ D := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hs.trans (Finset.mem_Icc.1 hi).1)
    have hpr := isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1
    refine ⟨?_, (isRelativelySmooth_iff.1 hL).1 (interior_subset hpr.1.2)⟩
    rw [mem_effDom_iff]; intro ht; have hd := mem_effDom_iff.1 hpr.1.1
    rw [ht, EReal.coe_mul_top_of_pos (hpar m).1] at hd; exact hd rfl
  rw [weightedErgodicAvg_apply, Finset.smul_sum]; simp_rw [smul_smul]
  exact ⟨hdom_f.sum_mem (fun i _ ↦ mul_nonneg (inv_nonneg.2 hW_pos.le) (hpar (i - 1)).1.le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne') fun i hi ↦ (hx_mem i hi).1,
    hh_conv.1.sum_mem (fun i _ ↦ mul_nonneg (inv_nonneg.2 hW_pos.le) (hpar (i - 1)).1.le)
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne') fun i hi ↦ (hx_mem i hi).2⟩

private lemma meritFun_closedBall_le_ls {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφP_cont : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hinit : s = 1 → A (x 0) = b)
    (hxs_int : x (s - 1) ∈ interior (effDom φP)) {X : Set E} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hX_sub : X ⊆ effDom f ∩ effDom φP) {γ : ℝ} (hγ : 0 ≤ γ) :
    let β := σInit / τInit
    let W := ∑ i ∈ Finset.Icc s k, τ (i - 1)
    let M := sSup ((fun x' ↦ bregmanDist φP x' (x (s - 1))) '' X) +
      (1 / (2 * β)) * (γ + ‖z (s - 1)‖) ^ 2
    meritFun f (charIndicator ({b} : Set F)) D h A X (Metric.closedBall (0 : F) γ)
        (weightedErgodicAvg τ x s k) (weightedErgodicAvg τ zBar s k) ≤
      (((W⁻¹ * M : ℝ)) : EReal) ∧ 0 ≤ M := by
  obtain ⟨_, _, hτInit, hσInit, _, _⟩ := (isLineSearchSeq_def ..).1 hseq; intro β W M
  have hX_cont : ContinuousOn (fun x' ↦ bregmanDist φP x' (x (s - 1))) X :=
    ((hφP_cont.mono (hX_sub.trans inter_subset_right)).sub
      (by fun_prop : Continuous fun x' : E ↦ (φP (x (s - 1))).toReal +
        ⟪gradient (fun w ↦ (φP w).toReal) (x (s - 1)), x' - x (s - 1)⟫_ℝ).continuousOn).congr
      fun x' _ ↦ by
        dsimp only [Pi.sub_apply]; rw [bregmanDist_eq_inner (hφP_diff _ hxs_int) x']; ring
  have hX_bdd : BddAbove ((fun x' ↦ bregmanDist φP x' (x (s - 1))) '' X) :=
    (hX_comp.image_of_continuousOn hX_cont).bddAbove
  have hbd : ∀ x' ∈ effDom f ∩ effDom φP, ∀ z' : F,
      0 < W ∧
        eqLagrangian f h A b (weightedErgodicAvg τ x s k) z' -
            eqLagrangian f h A b x' (weightedErgodicAvg τ zBar s k) ≤
          W⁻¹ * (bregmanDist φP x' (x (s - 1)) + (1 / (2 * β)) * ‖z' - z (s - 1)‖ ^ 2) :=
    fun x' hx' z' ↦
      weighted_sum_eqLagrangian_bound hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot
        hf_conv hh_conv hh_diff hseq hs hsk hinit hx' z'
  have hW_pos : 0 < W := by obtain ⟨x₀, hx₀⟩ := hX_ne; exact (hbd x₀ (hX_sub hx₀) 0).1
  have havg_mem := weightedErgodicAvg_mem_dom_ls hp hP hL_nn hL hbdd hf_conv hh_conv hseq hs hsk
  have hz_dom (w : F) :
      w ∈ effDom (fenchelConjugate (innerₗ F) (charIndicator ({b} : Set F))) := by
    rw [mem_effDom_iff, fenchelConjugate_charIndicator_singleton]; exact EReal.coe_ne_top _
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hx0_D : x₀ ∈ effDom f ∩ D := ⟨(hX_sub hx₀).1, (isRelativelySmooth_iff.1 hL).1 (hX_sub hx₀).2⟩
  set S := ⨆ z' ∈ Metric.closedBall (0 : F) γ,
    erealLagrangian f (charIndicator ({b} : Set F)) D h A (weightedErgodicAvg τ x s k) z'
  set I := ⨅ x' ∈ X, erealLagrangian f (charIndicator ({b} : Set F)) D h A x'
    (weightedErgodicAvg τ zBar s k)
  have hS_bot : S ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1
    (((erealLagrangian_of_mem_mem havg_mem (hz_dom 0)).symm.trans_le (le_biSup (fun z' ↦
      erealLagrangian f (charIndicator ({b} : Set F)) D h A (weightedErgodicAvg τ x s k) z')
      (by simp [hγ]))).trans_eq hb))
  have hI_top : I ≠ ⊤ := fun ht ↦ EReal.coe_ne_top _ (top_le_iff.1 (((biInf_le (fun x' ↦
    erealLagrangian f (charIndicator ({b} : Set F)) D h A x' (weightedErgodicAvg τ zBar s k))
    hx₀).trans_eq (erealLagrangian_of_mem_mem hx0_D (hz_dom _))).trans_eq' ht))
  have hS_le : ∀ x' ∈ X, S ≤ erealLagrangian f (charIndicator ({b} : Set F)) D h A x'
      (weightedErgodicAvg τ zBar s k) + (((W⁻¹ * M : ℝ) : EReal)) := fun x' hx' ↦
    iSup₂_le fun z' hz' ↦ by
      have hx'_D : x' ∈ effDom f ∩ D :=
        ⟨(hX_sub hx').1, (isRelativelySmooth_iff.1 hL).1 (hX_sub hx').2⟩
      rw [erealLagrangian_of_mem_mem havg_mem (hz_dom z'),
        erealLagrangian_of_mem_mem hx'_D (hz_dom _), ← EReal.coe_add, EReal.coe_le_coe_iff,
        lagrangian_charIndicator_singleton, lagrangian_charIndicator_singleton]
      have herg := (hbd x' (hX_sub hx') z').2
      have hdx := le_csSup hX_bdd ⟨x', hx', rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hz'
      have hsq : ‖z' - z (s - 1)‖ ^ 2 ≤ (γ + ‖z (s - 1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_le z' (z (s - 1))]) 2
      have hβ_pos : 0 < β := div_pos hσInit hτInit
      have hM_le : W⁻¹ * (bregmanDist φP x' (x (s - 1)) +
          (1 / (2 * β)) * ‖z' - z (s - 1)‖ ^ 2) ≤ W⁻¹ * M :=
        mul_le_mul_of_nonneg_left (by dsimp only [M]; gcongr) (inv_nonneg.2 hW_pos.le)
      linarith
  have hS_top : S ≠ ⊤ := fun hSt ↦ EReal.coe_ne_top _ (top_le_iff.1
    (by have h0 := hS_le x₀ hx₀
        rwa [hSt, erealLagrangian_of_mem_mem hx0_D (hz_dom _), ← EReal.coe_add] at h0))
  have hI_ge : ((S.toReal - W⁻¹ * M : ℝ) : EReal) ≤ I := le_iInf₂ fun x' hx' ↦ by
    have hSx := hS_le x' hx'
    have hx'_D : x' ∈ effDom f ∩ D :=
      ⟨(hX_sub hx').1, (isRelativelySmooth_iff.1 hL).1 (hX_sub hx').2⟩
    rw [← EReal.coe_toReal hS_top hS_bot, erealLagrangian_of_mem_mem hx'_D (hz_dom _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hSx
    rw [erealLagrangian_of_mem_mem hx'_D (hz_dom _), EReal.coe_le_coe_iff]; linarith
  have hI_bot : I ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hI_ge.trans_eq hb))
  refine ⟨?_, ?_⟩
  · rw [meritFun_apply]
    change S - I ≤ _
    rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hI_top hI_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hI_top hI_bot, EReal.coe_le_coe_iff] at hI_ge; linarith
  · have hP0 := (mul_nonneg (by positivity) (sq_nonneg _)).trans
      ((isBregmanStrongConvex_iff.1 hP) x₀ (hX_sub hx₀).2 (x (s - 1)) hxs_int)
    have hβ_pos : 0 < β := div_pos hσInit hτInit
    dsimp only [M]; linarith [le_csSup hX_bdd ⟨x₀, hx₀, rfl⟩,
      show 0 ≤ (1 / (2 * β)) * (γ + ‖z (s - 1)‖) ^ 2 by positivity]

/-- Restricted merit-function `O(1/k)` convergence on `X × Metric.closedBall 0 γ` for
`IsLineSearchSeq` under `A (x 0) = b`. -/
theorem lineSearch_meritFun_le_of_feasible {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφP_cont : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    (hAx0 : A (x 0) = b) {k : ℕ} (hk : 1 ≤ k) {X : Set E} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hX_sub : X ⊆ effDom f ∩ effDom φP) {γ : ℝ} (hγ : 0 ≤ γ) :
    let β := σInit / τInit
    let τMin := lineSearchTauMin τInit β (dualPairOpNorm p norm A) L δ
    let W := ∑ i ∈ Finset.Icc 1 k, τ (i - 1)
    let M := sSup ((fun x' ↦ bregmanDist φP x' (x 0)) '' X) + (1 / (2 * β)) * (γ + ‖z 0‖) ^ 2
    meritFun f (charIndicator ({b} : Set F)) D h A X (Metric.closedBall (0 : F) γ)
        (weightedErgodicAvg τ x 1 k) (weightedErgodicAvg τ zBar 1 k) ≤
      (((W⁻¹ * M : ℝ)) : EReal) ∧
    (((W⁻¹ * M : ℝ)) : EReal) ≤ (((((k : ℝ) * τMin)⁻¹ * M : ℝ)) : EReal) := by
  obtain ⟨hδ, _, hτInit, hσInit, hx0, _⟩ := (isLineSearchSeq_def ..).1 hseq; intro β τMin W M
  have hcb := meritFun_closedBall_le_ls hp hP hL_nn hL hbdd hφP_conv hφP_diff hφP_cont hf_bot
    hf_conv hh_conv hh_diff hseq le_rfl hk (fun _ ↦ hAx0) hx0.1 hX_ne hX_comp hX_sub hγ
  refine ⟨hcb.1, EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right (inv_anti₀
    (mul_pos (by exact_mod_cast hk) (lineSearchTauMin_pos hτInit (div_pos hσInit hτInit) hL_nn hδ))
    ((by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] :
      (k : ℝ) * τMin = ∑ _i ∈ Finset.Icc 1 k, τMin).trans_le
      (Finset.sum_le_sum fun i _ ↦ (lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
        (i - 1)).2.2.2.1))) hcb.2)⟩

/-- Unconditional saddle-point `O(1/k)` ergodic bound (`i ∈ Icc 2 k`, `2 ≤ k`). -/
theorem lineSearch_ergodic_saddle_le {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {k : ℕ} (hk : 2 ≤ k) {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f (charIndicator ({b} : Set F)) D h A xStar zStar)
    (hxStar : xStar ∈ effDom φP) :
    let β := σInit / τInit
    let W := ∑ i ∈ Finset.Icc 2 k, τ (i - 1)
    0 ≤ eqLagrangian f h A b (weightedErgodicAvg τ x 2 k) zStar -
          eqLagrangian f h A b xStar (weightedErgodicAvg τ zBar 2 k) ∧
      eqLagrangian f h A b (weightedErgodicAvg τ x 2 k) zStar -
          eqLagrangian f h A b xStar (weightedErgodicAvg τ zBar 2 k) ≤
        W⁻¹ * (bregmanDist φP xStar (x 1) + (1 / (2 * β)) * ‖zStar - z 1‖ ^ 2) :=
  ⟨eqLagrangian_sub_nonneg_of_isOptimalPair hh_conv hh_diff hopt
      (weightedErgodicAvg_mem_dom_ls hp hP hL_nn hL hbdd hf_conv hh_conv hseq (by omega) hk)
      (weightedErgodicAvg τ zBar 2 k),
    (lineSearch_ergodic_le hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot hf_conv hh_conv hh_diff
      hseq hk ⟨mem_effDom_iff.2 (TauCeti.ne_top_of_mem_subdifferential (innerₗ E)
        (isOptimalPair_iff.1 hopt).2.1), hxStar⟩ zStar).1⟩

/-- Unconditional restricted merit-function `O(1/k)` convergence (`i ∈ Icc 2 k`, `2 ≤ k`). -/
theorem lineSearch_meritFun_le {φP f : E → EReal} {D : Set E} {h : E → ℝ}
    {p pStar : E → ℝ} (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p)
    {L : ℝ} (hL_nn : 0 ≤ L) (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφP_cont : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {k : ℕ} (hk : 2 ≤ k) {X : Set E} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (hX_sub : X ⊆ effDom f ∩ effDom φP) {γ : ℝ} (hγ : 0 ≤ γ) :
    let β := σInit / τInit
    let τMin := lineSearchTauMin τInit β (dualPairOpNorm p norm A) L δ
    let W := ∑ i ∈ Finset.Icc 2 k, τ (i - 1)
    let M := sSup ((fun x' ↦ bregmanDist φP x' (x 1)) '' X) + (1 / (2 * β)) * (γ + ‖z 1‖) ^ 2
    meritFun f (charIndicator ({b} : Set F)) D h A X (Metric.closedBall (0 : F) γ)
        (weightedErgodicAvg τ x 2 k) (weightedErgodicAvg τ zBar 2 k) ≤
      (((W⁻¹ * M : ℝ)) : EReal) ∧
    (((W⁻¹ * M : ℝ)) : EReal) ≤ ((((((k - 1 : ℕ) : ℝ) * τMin)⁻¹ * M : ℝ)) : EReal) := by
  obtain ⟨hδ, _, hτInit, hσInit, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq; intro β τMin W M
  have hx1_int := (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all 0).2.1).2.1).1.2
  have hcb := meritFun_closedBall_le_ls hp hP hL_nn hL hbdd hφP_conv hφP_diff hφP_cont hf_bot
    hf_conv hh_conv hh_diff hseq (by norm_num) hk (fun h ↦ by omega) hx1_int hX_ne hX_comp
    hX_sub hγ
  refine ⟨hcb.1, EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right (inv_anti₀
    (mul_pos (by exact_mod_cast (by omega : 1 ≤ k - 1))
      (lineSearchTauMin_pos hτInit (div_pos hσInit hτInit) hL_nn hδ))
    ((by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2 :
      ((k - 1 : ℕ) : ℝ) * τMin = ∑ _i ∈ Finset.Icc 2 k, τMin).trans_le
      (Finset.sum_le_sum fun i _ ↦ (lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
        (i - 1)).2.2.2.1))) hcb.2)⟩

end ErgodicConvergence

/-! ### Fejér Monotonicity and Residual Convergence -/

section FejerAndResiduals

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Repaired Fejér monotonicity** around any optimal pair `(xStar, zStar)` (`xStar ∈ effDom φP`),
holding for `1 ≤ k ∨ A (x 0) = b` with true drop term `(1 / (2 * β)) * ‖zBar (k + 1) - z k‖^2`
(rather than the printed `‖z (k + 1) - z k‖^2`). -/
theorem lineSearch_fejer {φP f : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f (charIndicator ({b} : Set F)) D h A xStar zStar)
    (hxStar : xStar ∈ effDom φP) {k : ℕ} (hk : 1 ≤ k ∨ A (x 0) = b) :
    let β := σInit / τInit
    bregmanDist φP xStar (x (k + 1)) + (1 / (2 * β)) * ‖zStar - z (k + 1)‖ ^ 2 ≤
      bregmanDist φP xStar (x k) + (1 / (2 * β)) * ‖zStar - z k‖ ^ 2 -
        ((1 - δ ^ 2) * bregmanDist φP (x (k + 1)) (x k) +
          (1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2) := by
  obtain ⟨_, _, hτInit, hσInit, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  intro β
  have hpar := lineSearch_param_lbnd hp hP hL_nn hL hbdd hseq
  have hτk := (hpar k).1; have hratio := (hpar k).2.2
  have hxS_dom := mem_effDom_iff.2
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (isOptimalPair_iff.1 hopt).2.1)
  have hpr := isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all k).2.1).2.1
  have hfk1 : x (k + 1) ∈ effDom f := by
    rw [mem_effDom_iff]; intro ht; have hd := mem_effDom_iff.1 hpr.1.1
    rw [ht, EReal.coe_mul_top_of_pos hτk] at hd; exact hd rfl
  have hnonneg := eqLagrangian_sub_nonneg_of_isOptimalPair hh_conv hh_diff hopt
    ⟨hfk1, (isRelativelySmooth_iff.1 hL).1 (interior_subset hpr.1.2)⟩ (zBar (k + 1))
  have hτ_nn : 0 ≤ τ k * (eqLagrangian f h A b (x (k + 1)) zStar -
      eqLagrangian f h A b xStar (zBar (k + 1))) := mul_nonneg hτk.le hnonneg
  have h1 := mul_le_mul_of_nonneg_left
    (lineSearch_one_iter hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot hf_conv hh_conv hh_diff
      hseq hk ⟨hxS_dom, hxStar⟩ zStar) hτk.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτk.ne', one_mul] at h1
  have h2 : τ k * (1 / (2 * σ k)) = 1 / (2 * β) := by
    dsimp only [β]; rw [hratio.1]; field_simp [hτk.ne', hσInit.ne', hτInit.ne']
  rw [← mul_assoc, h2] at h1
  have hsplit_β : (1 / (2 * β)) *
      (‖zStar - z k‖ ^ 2 - ‖zStar - z (k + 1)‖ ^ 2 - ‖zBar (k + 1) - z k‖ ^ 2) =
      (1 / (2 * β)) * ‖zStar - z k‖ ^ 2 - (1 / (2 * β)) * ‖zStar - z (k + 1)‖ ^ 2 -
        (1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2 := by ring
  linarith

/-- Unconditional telescoping residual sum bound from `i = 1..k` (or `i = 0..k` when
`A (x 0) = b`) using the true Lyapunov energy with `z k` (correcting the printed `z̄^{(0)}`). -/
theorem lineSearch_sum_residual_le {φP f : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f (charIndicator ({b} : Set F)) D h A xStar zStar)
    (hxStar : xStar ∈ effDom φP) {s : ℕ} (hs : 1 ≤ s ∨ A (x 0) = b) (k : ℕ) :
    let β := σInit / τInit
    ∑ i ∈ Finset.Icc s (s + k),
        ((1 - δ ^ 2) * bregmanDist φP (x (i + 1)) (x i) +
          (1 / (2 * β)) * ‖zBar (i + 1) - z i‖ ^ 2) ≤
      bregmanDist φP xStar (x s) + (1 / (2 * β)) * ‖zStar - z s‖ ^ 2 := by
  obtain ⟨_, _, hτInit, hσInit, _, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  intro β
  let V : ℕ → ℝ := fun j ↦ bregmanDist φP xStar (x j) + (1 / (2 * β)) * ‖zStar - z j‖ ^ 2
  let R : ℕ → ℝ := fun i ↦
    (1 - δ ^ 2) * bregmanDist φP (x (i + 1)) (x i) + (1 / (2 * β)) * ‖zBar (i + 1) - z i‖ ^ 2
  have hstep_V : ∀ i : ℕ, s ≤ i → R i ≤ V i - V (i + 1) := fun i hi ↦ by
    have hi_ok : 1 ≤ i ∨ A (x 0) = b := by
      rcases hs with hs1 | hAx0
      · exact .inl (hs1.trans hi)
      · exact .inr hAx0
    have hf := lineSearch_fejer hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot hf_conv hh_conv
      hh_diff hseq hopt hxStar hi_ok
    dsimp only [V, R]; linarith
  have htel : ∑ i ∈ Finset.Icc s (s + k), R i ≤ V s - V (s + k + 1) := by
    induction k with
    | zero =>
      rw [add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hstep_V s le_rfl
    | succ m ih =>
      rw [show s + (m + 1) = (s + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
      have h1 := hstep_V (s + m + 1) (by omega)
      linarith
  have hVk_nn : 0 ≤ V (s + k + 1) := by
    have hxk1 := (isBregmanProx_iff.1 (isLineSearchStep_iff.1
      (hstep_all (s + k)).2.1).2.1).1.2
    have hP_nn := (mul_nonneg (by positivity) (sq_nonneg _)).trans
      ((isBregmanStrongConvex_iff.1 hP) xStar hxStar _ hxk1)
    have hβ_pos : 0 < β := div_pos hσInit hτInit
    dsimp only [V]; positivity
  exact htel.trans (by linarith)

/-- Residual convergence for all `0 < δ ≤ 1`: `zBar (k + 1) - z k → 0`, and when `δ < 1`,
additionally `bregmanDist φP (x (k + 1)) (x k) → 0` and `x (k + 1) - x k → 0`. -/
theorem lineSearch_tendsto_residuals {φP f : E → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    (hp : IsDualNormPair p pStar) (hP : IsBregmanStrongConvex φP p) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : IsRelativelySmooth φP D h L) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * ‖v‖ * p u)
    {b : F} {δ τInit σInit : ℝ} {θBar θ τ σ : ℕ → ℝ} {x : ℕ → E} {zBar z : ℕ → F}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hh_conv : ConvexOn ℝ D h) (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u)
    (hseq : IsLineSearchSeq φP f D h A b δ τInit σInit θBar θ τ σ x zBar z)
    {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f (charIndicator ({b} : Set F)) D h A xStar zStar)
    (hxStar : xStar ∈ effDom φP) :
    Tendsto (fun k ↦ zBar (k + 1) - z k) atTop (𝓝 0) ∧
      (δ < 1 → Tendsto (fun k ↦ bregmanDist φP (x (k + 1)) (x k)) atTop (𝓝 0)) ∧
      (δ < 1 → (∃ cp : ℝ, 0 < cp ∧ ∀ u : E, cp * ‖u‖ ≤ p u) →
        Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) := by
  obtain ⟨hδ, hδ_le, hτInit, hσInit, hx0, hstep_all⟩ := (isLineSearchSeq_def ..).1 hseq
  let β := σInit / τInit
  have hβ_pos : 0 < β := div_pos hσInit hτInit
  let R : ℕ → ℝ := fun i ↦
    (1 - δ ^ 2) * bregmanDist φP (x (i + 1)) (x i) + (1 / (2 * β)) * ‖zBar (i + 1) - z i‖ ^ 2
  have hR_nn : ∀ i : ℕ, 0 ≤ R i := fun i ↦ by
    have hxi_int : x i ∈ interior (effDom φP) := by
      cases i with
      | zero => exact hx0.1
      | succ m => exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
    have hxs_int := (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all i).2.1).2.1).1.2
    have hPi := (mul_nonneg (by positivity) (sq_nonneg _)).trans
      ((isBregmanStrongConvex_iff.1 hP) (x (i + 1)) (interior_subset hxs_int) (x i) hxi_int)
    have h1d : 0 ≤ 1 - δ ^ 2 := by nlinarith
    dsimp only [R]; positivity
  have hheq : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), R (j + 1) = ∑ i ∈ Finset.Icc 1 (1 + n), R i := fun n ↦ by
    induction n with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ, ih, show 1 + (p + 1) = (1 + p) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), show p + 1 + 1 = 1 + p + 1 by omega]
  have hsum_shift : Summable (fun j : ℕ ↦ R (j + 1)) := by
    refine summable_of_sum_range_le
      (c := bregmanDist φP xStar (x 1) + (1 / (2 * β)) * ‖zStar - z 1‖ ^ 2)
      (fun j ↦ hR_nn (j + 1)) fun n ↦ ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hx1 := (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all 0).2.1).2.1).1.2
      have hP1 := (mul_nonneg (by positivity) (sq_nonneg _)).trans
        ((isBregmanStrongConvex_iff.1 hP) xStar hxStar (x 1) hx1)
      positivity
    | succ m =>
      have hbd := lineSearch_sum_residual_le hp hP hL_nn hL hbdd hφP_conv hφP_diff hf_bot hf_conv
        hh_conv hh_diff hseq hopt hxStar (s := 1) (.inl le_rfl) m
      exact (hheq m).symm ▸ hbd
  have hR_0 : Tendsto R atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hsum_shift.tendsto_atTop_zero
  have hz_0 : Tendsto (fun k ↦ zBar (k + 1) - z k) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖zBar (k + 1) - z k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hR_0.const_mul (2 * β)) (fun _ ↦ sq_nonneg _) fun k ↦ by
          have h1d : 0 ≤ (1 - δ ^ 2) * bregmanDist φP (x (k + 1)) (x k) := by
            have hk_int : x k ∈ interior (effDom φP) := by
              cases k with
              | zero => exact hx0.1
              | succ m =>
                exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
            have hs_int := (isBregmanProx_iff.1 (isLineSearchStep_iff.1
              (hstep_all k).2.1).2.1).1.2
            have hPk := (mul_nonneg (by positivity) (sq_nonneg _)).trans
              ((isBregmanStrongConvex_iff.1 hP) (x (k + 1)) (interior_subset hs_int) (x k) hk_int)
            exact mul_nonneg (by nlinarith) hPk
          have hle : (1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2 ≤ R k := by dsimp only [R]; linarith
          calc ‖zBar (k + 1) - z k‖ ^ 2 = (2 * β) * ((1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2) :=
                by field_simp [hβ_pos.ne']
            _ ≤ 2 * β * R k := mul_le_mul_of_nonneg_left hle (by positivity)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hbreg_0 : δ < 1 → Tendsto (fun k ↦ bregmanDist φP (x (k + 1)) (x k)) atTop (𝓝 0) :=
    fun hlt ↦ by
      have hpos : 0 < 1 - δ ^ 2 := by nlinarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hR_0.const_mul (1 - δ ^ 2)⁻¹) (fun k ↦ ?_) fun k ↦ ?_
      · have hk_int : x k ∈ interior (effDom φP) := by
          cases k with
          | zero => exact hx0.1
          | succ m =>
            exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
        have hs_int := (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all k).2.1).2.1).1.2
        exact (mul_nonneg (by positivity) (sq_nonneg _)).trans
          ((isBregmanStrongConvex_iff.1 hP) (x (k + 1)) (interior_subset hs_int) (x k) hk_int)
      · have hle : (1 - δ ^ 2) * bregmanDist φP (x (k + 1)) (x k) ≤ R k := by
          have hnn : 0 ≤ (1 / (2 * β)) * ‖zBar (k + 1) - z k‖ ^ 2 := by positivity
          dsimp only [R]; linarith
        rw [le_inv_mul_iff₀ hpos]; linarith
  refine ⟨hz_0, hbreg_0, fun hlt ⟨cp, hcp, hcp_le⟩ ↦ ?_⟩
  refine tendsto_zero_of_dualNorm_sq_ls hcp hcp_le (by norm_num : (0 : ℝ) < 1 / 2)
    (fun k ↦ ?_) (hbreg_0 hlt)
  have hk_int : x k ∈ interior (effDom φP) := by
    cases k with
    | zero => exact hx0.1
    | succ m => exact (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all m).2.1).2.1).1.2
  have hs_int := (isBregmanProx_iff.1 (isLineSearchStep_iff.1 (hstep_all k).2.1).2.1).1.2
  exact (isBregmanStrongConvex_iff.1 hP) (x (k + 1)) (interior_subset hs_int) (x k) hk_int

end FejerAndResiduals

end Papers.arxiv_2203_00252

end

end
