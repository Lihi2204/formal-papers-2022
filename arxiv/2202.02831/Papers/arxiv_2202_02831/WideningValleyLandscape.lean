module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v3), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2202_02831.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Widening Valley Landscape and PGD Dynamics

This module formalizes the widening valley loss landscape, coupled PGD and Anti-PGD dynamics,
and Theorem 3.1 Part 1 (PGD divergence lower bound, exit from `D_α`, and zero-noise phase
transition) of `arXiv:2202.02831v3`.

## Main declarations

* `WVSpace`, `wideningValleyLoss`: the widening valley loss `L(u, v) = (1 / 2) * v ^ 2 * ‖u‖ ^ 2`.
* `wideningValley_gradient_eq`, `wideningValley_hessianOperator_apply`,
  `wideningValley_hessian_trace_eq`, `wideningValley_laplacian_eq`: exact differential calculus
  for the widening valley.
* `noiseU`, `noiseV`, `wvPgdIterates`, `wvAntiPgdIterates`, `wvPgdClampedIterates`: coordinate
  projections and exact and clamped coupled dynamics.
* `wvPgdClamped_second_moment_ge`, `wvPgdClamped_liminf_ge`, `wvPgd_exits_domain`,
  `wvPgd_phase_transition_zero`: Theorem 3.1 Part 1 (PGD lower bound and exit from `D_α`).

## Source correspondence

Corresponds to Section 3 (`sec:widevalley`, Eqs. `eq:def_wv`, `eq:gradientHessianWV`,
`eq:trace_of_hessian_wv`, Theorem `thm:main_tube` item 1) and Appendix C.2
(`app:proof_of_main_result`) of `arXiv:2202.02831v3`.

## Formalization Notes

See `Papers/arxiv_2202_02831/ErrataCounterexamples.lean` and `README.md#formalization-notes`
for documented typographical errata in the `(2, 2)` entry of the Hessian (`paper.tex:376`) and
the factor of `2` and dimension threshold `4 / α ^ 4` in the PGD lower bound (`paper.tex:421`,
`appendix.tex:436,441,449`).
-/

open MeasureTheory ProbabilityTheory Topology Filter
open scoped InnerProductSpace RealInnerProductSpace Laplacian Gradient BigOperators

namespace Papers.arxiv_2202_02831

public section

/-! ### 1. Widening Valley Landscape -/

/-- The widening valley parameter space `ℝ^d × ℝ` with the Euclidean `ℓ²`-product inner product. -/
@[nolint defsWithUnderscore]
abbrev WVSpace (d : ℕ) := WithLp 2 (Euc d × ℝ)

/-- The widening valley loss `L(u, v) = (1 / 2) * v ^ 2 * ‖u‖ ^ 2` (`eq:def_wv`). -/
@[nolint defsWithUnderscore]
noncomputable def wideningValleyLoss {d : ℕ} (w : WVSpace d) : ℝ :=
  (1 / 2 : ℝ) * w.ofLp.2 ^ 2 * ‖w.ofLp.1‖ ^ 2

theorem wideningValleyLoss_def {d : ℕ} :
    @wideningValleyLoss d = fun w ↦ (1 / 2 : ℝ) * w.ofLp.2 ^ 2 * ‖w.ofLp.1‖ ^ 2 := by rfl

@[simp] theorem wideningValleyLoss_apply {d : ℕ} (w : WVSpace d) :
    wideningValleyLoss w = (1 / 2 : ℝ) * w.ofLp.2 ^ 2 * ‖w.ofLp.1‖ ^ 2 := by rfl

theorem wideningValleyLoss_nonneg {d : ℕ} (w : WVSpace d) : 0 ≤ wideningValleyLoss w := by
  rw [wideningValleyLoss_apply]; positivity

theorem wideningValleyLoss_eq_zero_of_v_eq_zero {d : ℕ} (u : Euc d) :
    wideningValleyLoss (WithLp.toLp 2 (u, (0 : ℝ))) = 0 := by simp [wideningValleyLoss_apply]

private theorem hasFDerivAt_norm_sq_euc {d : ℕ} (x : Euc d) :
    HasFDerivAt (fun y : Euc d ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
  simpa [fderiv_norm_sq_apply] using
    ((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) x).hasFDerivAt

private theorem hasFDerivAt_wideningValleyLoss {d : ℕ} (w : WVSpace d) :
    HasFDerivAt wideningValleyLoss
      ((InnerProductSpace.toDual ℝ (WVSpace d))
        (WithLp.toLp 2 (w.ofLp.2 ^ 2 • w.ofLp.1, ‖w.ofLp.1‖ ^ 2 * w.ofLp.2))) w := by
  let p1 : WVSpace d →L[ℝ] Euc d :=
    (ContinuousLinearMap.fst ℝ (Euc d) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Euc d × ℝ)).toContinuousLinearMap
  let p2 : WVSpace d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Euc d) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Euc d × ℝ)).toContinuousLinearMap
  have h1 : HasFDerivAt (fun x : WVSpace d ↦ ‖p1 x‖ ^ 2) ((2 • innerSL ℝ (p1 w)).comp p1) w :=
    (hasFDerivAt_norm_sq_euc (p1 w)).comp w p1.hasFDerivAt
  have h2 : HasFDerivAt (fun x : WVSpace d ↦ (p2 x) ^ 2) ((2 * p2 w) • p2) w :=
    (by simpa using hasDerivAt_pow 2 (p2 w) : HasDerivAt (fun t : ℝ ↦ t ^ 2) _ _).comp_hasFDerivAt
      w p2.hasFDerivAt
  have hmul : HasFDerivAt (fun x : WVSpace d ↦ (1 / 2 : ℝ) * ((p2 x) ^ 2 * ‖p1 x‖ ^ 2))
      ((1 / 2 : ℝ) • ((p2 w) ^ 2 • ((2 • innerSL ℝ (p1 w)).comp p1) +
        ‖p1 w‖ ^ 2 • ((2 * p2 w) • p2))) w := (h2.mul h1).const_mul (1 / 2 : ℝ)
  have heq : (fun x : WVSpace d ↦ (1 / 2 : ℝ) * ((p2 x) ^ 2 * ‖p1 x‖ ^ 2)) =
      wideningValleyLoss := by
    funext x; change (1 / 2 : ℝ) * (x.ofLp.2 ^ 2 * ‖x.ofLp.1‖ ^ 2) = wideningValleyLoss x
    rw [wideningValleyLoss_apply, mul_assoc]
  rw [heq] at hmul
  convert hmul using 1
  ext dw
  simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change w.ofLp.2 ^ 2 * ⟪w.ofLp.1, dw.ofLp.1⟫_ℝ + dw.ofLp.2 * (‖w.ofLp.1‖ ^ 2 * w.ofLp.2) =
    (1 / 2 : ℝ) * (w.ofLp.2 ^ 2 * (2 * ⟪w.ofLp.1, dw.ofLp.1⟫_ℝ) +
      ‖w.ofLp.1‖ ^ 2 * (2 * w.ofLp.2 * dw.ofLp.2))
  ring

/-- Exact gradient of the widening valley loss (`eq:gradientHessianWV`):
`∇ L(u, v) = (v ^ 2 • u, ‖u‖ ^ 2 * v)`. -/
theorem wideningValley_gradient_eq {d : ℕ} (w : WVSpace d) :
    ∇ wideningValleyLoss w =
      WithLp.toLp 2 (w.ofLp.2 ^ 2 • w.ofLp.1, ‖w.ofLp.1‖ ^ 2 * w.ofLp.2) := by
  simpa using (hasFDerivAt_wideningValleyLoss w).hasGradientAt.gradient

/-- Exact Hessian operator of the widening valley loss (`eq:gradientHessianWV`, with the true
`(2, 2)` block `‖u‖ ^ 2`). -/
theorem wideningValley_hessianOperator_apply {d : ℕ} (w : WVSpace d) (du : Euc d) (dv : ℝ) :
    TauCeti.hessianOperator wideningValleyLoss w (WithLp.toLp 2 (du, dv)) =
      WithLp.toLp 2
        (w.ofLp.2 ^ 2 • du + (2 * w.ofLp.2 * dv) • w.ofLp.1,
          2 * w.ofLp.2 * ⟪w.ofLp.1, du⟫_ℝ + ‖w.ofLp.1‖ ^ 2 * dv) := by
  let p1 : WVSpace d →L[ℝ] Euc d :=
    (ContinuousLinearMap.fst ℝ (Euc d) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Euc d × ℝ)).toContinuousLinearMap
  let p2 : WVSpace d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Euc d) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Euc d × ℝ)).toContinuousLinearMap
  let toLpL : (Euc d × ℝ) →L[ℝ] WVSpace d :=
    (WithLp.linearEquiv 2 ℝ (Euc d × ℝ)).symm.toContinuousLinearMap
  have hp1_sq : HasFDerivAt (fun x : WVSpace d ↦ ‖p1 x‖ ^ 2) ((2 • innerSL ℝ (p1 w)).comp p1) w :=
    (hasFDerivAt_norm_sq_euc (p1 w)).comp w p1.hasFDerivAt
  have hp2_sq : HasFDerivAt (fun x : WVSpace d ↦ (p2 x) ^ 2) ((2 * p2 w) • p2) w :=
    (by simpa using hasDerivAt_pow 2 (p2 w) : HasDerivAt (fun t : ℝ ↦ t ^ 2) _ _).comp_hasFDerivAt
      w p2.hasFDerivAt
  have hgrad : HasFDerivAt (∇ wideningValleyLoss)
      (toLpL.comp (((p2 w) ^ 2 • p1 + ((2 * p2 w) • p2).smulRight (p1 w)).prod
        (‖p1 w‖ ^ 2 • p2 + p2 w • ((2 • innerSL ℝ (p1 w)).comp p1)))) w := by
    have hfun : (∇ wideningValleyLoss : WVSpace d → WVSpace d) =
        fun x ↦ toLpL ((p2 x) ^ 2 • p1 x, ‖p1 x‖ ^ 2 * p2 x) := by
      funext x; rw [wideningValley_gradient_eq]; rfl
    rw [hfun]
    exact toLpL.hasFDerivAt.comp w ((hp2_sq.smul p1.hasFDerivAt).prodMk (hp1_sq.mul p2.hasFDerivAt))
  rw [← TauCeti.fderiv_gradient wideningValleyLoss w, hgrad.fderiv]
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · simp [toLpL, p1, p2]
  · simp [toLpL, p1, p2]; ring

/-- Trace of the Hessian operator of the widening valley loss (`eq:trace_of_hessian_wv`):
`Tr(∇^2 L(u, v)) = d * v ^ 2 + ‖u‖ ^ 2`. -/
theorem wideningValley_hessian_trace_eq {d : ℕ} (w : WVSpace d) :
    LinearMap.trace ℝ (WVSpace d) (TauCeti.hessianOperator wideningValleyLoss w).toLinearMap =
      (d : ℝ) * w.ofLp.2 ^ 2 + ‖w.ofLp.1‖ ^ 2 := by
  let e : WVSpace d ≃ₗ[ℝ] (Euc d × ℝ) := WithLp.linearEquiv 2 ℝ (Euc d × ℝ)
  let bProd : Module.Basis (Fin d ⊕ Unit) ℝ (Euc d × ℝ) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)
  let b : Module.Basis (Fin d ⊕ Unit) ℝ (WVSpace d) := bProd.map e.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  have hL : ∀ i : Fin d,
      LinearMap.toMatrix b b (TauCeti.hessianOperator wideningValleyLoss w).toLinearMap
        (Sum.inl i) (Sum.inl i) = w.ofLp.2 ^ 2 := fun i ↦ by
    rw [LinearMap.toMatrix_apply,
      show b (Sum.inl i) = WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) by
        simp [b, bProd, e, EuclideanSpace.basisFun_apply]]
    change (b.repr (TauCeti.hessianOperator wideningValleyLoss w
      (WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))))) (Sum.inl i) = w.ofLp.2 ^ 2
    rw [wideningValley_hessianOperator_apply]; simp [b, bProd, e, EuclideanSpace.basisFun_repr]
  have hR : LinearMap.toMatrix b b (TauCeti.hessianOperator wideningValleyLoss w).toLinearMap
      (Sum.inr ()) (Sum.inr ()) = ‖w.ofLp.1‖ ^ 2 := by
    rw [LinearMap.toMatrix_apply,
      show b (Sum.inr ()) = WithLp.toLp 2 ((0 : Euc d), (1 : ℝ)) by simp [b, bProd, e]]
    change (b.repr (TauCeti.hessianOperator wideningValleyLoss w
      (WithLp.toLp 2 ((0 : Euc d), (1 : ℝ))))) (Sum.inr ()) = ‖w.ofLp.1‖ ^ 2
    rw [wideningValley_hessianOperator_apply]; simp [b, bProd, e]
  simp [hL, hR]

/-- Laplacian of the widening valley loss (`eq:trace_of_hessian_wv`):
`Δ L(u, v) = d * v ^ 2 + ‖u‖ ^ 2`. -/
theorem wideningValley_laplacian_eq {d : ℕ} (w : WVSpace d) :
    Δ wideningValleyLoss w = (d : ℝ) * w.ofLp.2 ^ 2 + ‖w.ofLp.1‖ ^ 2 := by
  rw [laplacian_eq_trace_hessianOperator, wideningValley_hessian_trace_eq]

/-- Gradient descent initialized on the flat valley `v = 0` remains fixed at `(u₀, 0)` forever. -/
theorem wideningValley_gd_fixed_of_v_eq_zero {d : ℕ} (η : ℝ) (u₀ : Euc d) (n : ℕ) :
    gdIterates wideningValleyLoss η (WithLp.toLp 2 (u₀, (0 : ℝ))) n =
      WithLp.toLp 2 (u₀, (0 : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [gdIterates_succ, ih, wideningValley_gradient_eq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, mul_zero]
    apply WithLp.ofLp_injective (p := 2); ext <;> simp

/-! ### 2. Coupled PGD and Anti-PGD Widening Valley Dynamics -/

/-- Projection of `(d + 1)`-dimensional noise to the `u ∈ ℝ^d` coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def noiseU {d : ℕ} (ξ : Euc (d + 1)) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ ξ i.castSucc)

@[simp] theorem noiseU_apply {d : ℕ} (ξ : Euc (d + 1)) (i : Fin d) :
    noiseU ξ i = ξ i.castSucc := by rfl

/-- Projection of `(d + 1)`-dimensional noise to the scalar `v ∈ ℝ` coordinate. -/
@[nolint defsWithUnderscore]
def noiseV {d : ℕ} (ξ : Euc (d + 1)) : ℝ := ξ (Fin.last d)

@[simp] theorem noiseV_apply {d : ℕ} (ξ : Euc (d + 1)) : noiseV ξ = ξ (Fin.last d) := by rfl

/-- Measurability of the `u`-coordinate noise projection `noiseU`. -/
theorem measurable_noiseU {d : ℕ} : Measurable (noiseU (d := d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (EuclideanSpace.proj i.castSucc).continuous.measurable)

/-- Measurability of the `v`-coordinate noise projection `noiseV`. -/
theorem measurable_noiseV {d : ℕ} : Measurable (noiseV (d := d)) :=
  (EuclideanSpace.proj (Fin.last d)).continuous.measurable

/-- The `u`-projection of symmetric Bernoulli noise on `ℝ^{d+1}` is symmetric Bernoulli noise on
`ℝ^d`. -/
theorem noiseU_isSymmetricBernoulliNoise {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    IsSymmetricBernoulliNoise μ σ (fun n ω ↦ noiseU (ξ n ω)) where
  measurable_coord n i := hξ.measurable_coord n i.castSucc
  iIndep := hξ.iIndep.precomp fun _ _ h ↦
    let ⟨h1, h2⟩ := Prod.mk.inj h
    Prod.ext h1 (Fin.castSucc_injective d h2)
  map_coord n i := hξ.map_coord n i.castSucc

theorem noiseV_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {σ : ℝ}
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    Measurable (fun ω ↦ noiseV (ξ n ω)) := hξ.measurable_coord n (Fin.last d)

theorem noiseV_ae_abs {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {σ : ℝ}
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∀ᵐ ω ∂μ, |noiseV (ξ n ω)| = |σ| := hξ.ae_coord_abs n (Fin.last d)

theorem noiseV_ae_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {σ : ℝ}
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∀ᵐ ω ∂μ, (noiseV (ξ n ω)) ^ 2 = σ ^ 2 := hξ.ae_coord_sq n (Fin.last d)

theorem noiseV_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {σ : ℝ} {ξ : ℕ → Ω → Euc (d + 1)}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∫ ω, noiseV (ξ n ω) ∂μ = 0 := hξ.integral_coord_eq_zero n (Fin.last d)

theorem noiseV_integral_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc (d + 1)}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∫ ω, (noiseV (ξ n ω)) ^ 2 ∂μ = σ ^ 2 := hξ.integral_coord_sq n (Fin.last d)

/-- The pair `(noiseU (ξ n), noiseV (ξ n))` is independent of the past noise `(ξ 0, ..., ξ (n-1))`.
-/
theorem indepFun_past_noiseUV {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {σ : ℝ}
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    IndepFun (fun ω (k : Fin n) ↦ ξ k.1 ω) (fun ω ↦ (noiseU (ξ n ω), noiseV (ξ n ω))) μ :=
  (hξ.indepFun_past_vec n).comp measurable_id (measurable_noiseU.prodMk measurable_noiseV)

/-- The scalar noise `noiseV (ξ n)` is independent of the past noise together with `noiseU (ξ n)`.
-/
theorem indepFun_past_and_noiseU_noiseV {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc (d + 1)}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    IndepFun (fun ω ↦ ((fun k : Fin n ↦ ξ k.1 ω), noiseU (ξ n ω)))
      (fun ω ↦ noiseV (ξ n ω)) μ := by
  let S : Finset (ℕ × Fin (d + 1)) :=
    ((Finset.range n) ×ˢ Finset.univ) ∪ (Finset.univ.image fun i : Fin d ↦ (n, i.castSucc))
  let T : Finset (ℕ × Fin (d + 1)) := {(n, Fin.last d)}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro p hpS hpT
    simp only [T, Finset.mem_singleton] at hpT; subst hpT
    simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true, Finset.mem_image, Prod.mk.injEq, true_and] at hpS
    rcases hpS with hlt | ⟨i, hi⟩
    · exact Nat.lt_irrefl n hlt
    · exact Fin.castSucc_ne_last i hi
  have hind := hξ.iIndep.indepFun_finset S T hST (fun p ↦ hξ.measurable_coord p.1 p.2)
  let fPast : (S → ℝ) → (Fin n → Euc (d + 1)) × Euc d := fun g ↦
    (fun k ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm fun j ↦
      g ⟨(k.1, j), Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr k.2, Finset.mem_univ j⟩)⟩,
     (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      g ⟨(n, i.castSucc), Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩)
  let fFut : (T → ℝ) → ℝ := fun g ↦ g ⟨(n, Fin.last d), Finset.mem_singleton_self _⟩
  have hfPast : Measurable fPast :=
    (measurable_pi_iff.mpr fun _ ↦
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).prodMk
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hfFut : Measurable fFut := measurable_pi_apply _
  exact hind.comp hfPast hfFut

/-- Exact zero-indexed PGD iterates on the widening valley (`eq:eq_tube_w`, `eq:eq_tube_v`). -/
@[nolint defsWithUnderscore]
noncomputable def wvPgdIterates {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) :
    ℕ → Euc d × ℝ
  | 0 => (u₀, 0)
  | k + 1 =>
    let p := wvPgdIterates η u₀ ξ k
    ((1 - η * p.2 ^ 2) • p.1 + noiseU (ξ k), (1 - η * ‖p.1‖ ^ 2) * p.2 + noiseV (ξ k))

@[simp] theorem wvPgdIterates_zero {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) :
    wvPgdIterates η u₀ ξ 0 = (u₀, 0) := by rfl

@[simp] theorem wvPgdIterates_succ {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) (k : ℕ) :
    wvPgdIterates η u₀ ξ (k + 1) =
      ((1 - η * (wvPgdIterates η u₀ ξ k).2 ^ 2) • (wvPgdIterates η u₀ ξ k).1 + noiseU (ξ k),
        (1 - η * ‖(wvPgdIterates η u₀ ξ k).1‖ ^ 2) * (wvPgdIterates η u₀ ξ k).2 +
          noiseV (ξ k)) := by rfl

/-- Exact identification of `wvPgdIterates` with `pgdIterates₀ wideningValleyLoss`. -/
theorem wvPgdIterates_eq_pgdIterates₀ {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) (k : ℕ) :
    WithLp.toLp 2 (wvPgdIterates η u₀ ξ k) =
      pgdIterates₀ wideningValleyLoss η (WithLp.toLp 2 (u₀, (0 : ℝ)))
        (fun j ↦ WithLp.toLp 2 (noiseU (ξ j), noiseV (ξ j))) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pgdIterates₀_succ, ← ih, wvPgdIterates_succ, wideningValley_gradient_eq]
    apply WithLp.ofLp_injective (p := 2); apply Prod.ext
    · simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.fst_add, Prod.fst_sub, Prod.smul_fst]; rw [sub_smul, one_smul, mul_smul]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring

/-- Exact zero-indexed Anti-PGD iterates on the widening valley. -/
@[nolint defsWithUnderscore]
noncomputable def wvAntiPgdIterates {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) :
    ℕ → Euc d × ℝ
  | 0 => (u₀, 0)
  | k + 1 =>
    let p := wvAntiPgdIterates η u₀ ξ k
    let ε := antiNoiseIncrement ξ k
    ((1 - η * p.2 ^ 2) • p.1 + noiseU ε, (1 - η * ‖p.1‖ ^ 2) * p.2 + noiseV ε)

@[simp] theorem wvAntiPgdIterates_zero {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) :
    wvAntiPgdIterates η u₀ ξ 0 = (u₀, 0) := by rfl

@[simp] theorem wvAntiPgdIterates_succ {d : ℕ} (η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) (k : ℕ) :
    wvAntiPgdIterates η u₀ ξ (k + 1) =
      ((1 - η * (wvAntiPgdIterates η u₀ ξ k).2 ^ 2) • (wvAntiPgdIterates η u₀ ξ k).1 +
          noiseU (antiNoiseIncrement ξ k),
        (1 - η * ‖(wvAntiPgdIterates η u₀ ξ k).1‖ ^ 2) * (wvAntiPgdIterates η u₀ ξ k).2 +
          noiseV (antiNoiseIncrement ξ k)) := by rfl

/-- The `u`-projection commutes with taking anticorrelated noise increments. -/
theorem noiseU_antiNoiseIncrement {d : ℕ} (ξ : ℕ → Euc (d + 1)) (k : ℕ) :
    noiseU (antiNoiseIncrement ξ k) = antiNoiseIncrement (fun j ↦ noiseU (ξ j)) k := by
  cases k with
  | zero => simp
  | succ k => ext i; simp [antiNoiseIncrement_succ, noiseU_apply]

/-- The `v`-projection commutes with taking anticorrelated noise increments. -/
theorem noiseV_antiNoiseIncrement {d : ℕ} (ξ : ℕ → Euc (d + 1)) (k : ℕ) :
    noiseV (antiNoiseIncrement ξ k) = antiNoiseIncrement (fun j ↦ noiseV (ξ j)) k := by
  cases k with
  | zero => simp
  | succ k => simp [antiNoiseIncrement_succ, noiseV_apply]

/-- Exact identification of `wvAntiPgdIterates` with `antiPgdIterates₀ wideningValleyLoss`. -/
theorem wvAntiPgdIterates_eq_antiPgdIterates₀ {d : ℕ} (η : ℝ) (u₀ : Euc d)
    (ξ : ℕ → Euc (d + 1)) (k : ℕ) :
    WithLp.toLp 2 (wvAntiPgdIterates η u₀ ξ k) =
      antiPgdIterates₀ wideningValleyLoss η (WithLp.toLp 2 (u₀, (0 : ℝ)))
        (fun j ↦ WithLp.toLp 2 (noiseU (ξ j), noiseV (ξ j))) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hε : WithLp.toLp 2 (noiseU (antiNoiseIncrement ξ k), noiseV (antiNoiseIncrement ξ k)) =
        antiNoiseIncrement (fun j ↦ WithLp.toLp 2 (noiseU (ξ j), noiseV (ξ j))) k := by
      cases k with
      | zero => simp
      | succ k =>
        apply WithLp.ofLp_injective (p := 2); apply Prod.ext
        · ext i; simp [antiNoiseIncrement_succ, noiseU_apply]
        · simp [antiNoiseIncrement_succ, noiseV_apply]
    simp only [antiPgdIterates₀_succ, ← ih, ← hε, wvAntiPgdIterates_succ,
      wideningValley_gradient_eq]
    apply WithLp.ofLp_injective (p := 2); apply Prod.ext
    · simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.fst_add, Prod.fst_sub, Prod.smul_fst]; rw [sub_smul, one_smul, mul_smul]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring

/-- PGD iterates with the `v`-contraction factor clamped to the operating domain `D_α` range
`[1 / 2, 1 - α ^ 2 / 2]`. -/
@[nolint defsWithUnderscore]
noncomputable def wvPgdClampedIterates {d : ℕ} (α η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) :
    ℕ → Euc d × ℝ
  | 0 => (u₀, 0)
  | k + 1 =>
    let p := wvPgdClampedIterates α η u₀ ξ k
    let r := max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2) (1 - η * ‖p.1‖ ^ 2))
    ((1 - η * p.2 ^ 2) • p.1 + noiseU (ξ k), r * p.2 + noiseV (ξ k))

@[simp] theorem wvPgdClampedIterates_zero {d : ℕ} (α η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) :
    wvPgdClampedIterates α η u₀ ξ 0 = (u₀, 0) := by rfl

@[simp] theorem wvPgdClampedIterates_succ {d : ℕ} (α η : ℝ) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1))
    (k : ℕ) :
    wvPgdClampedIterates α η u₀ ξ (k + 1) =
      ((1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2) • (wvPgdClampedIterates α η u₀ ξ k).1 +
          noiseU (ξ k),
        max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2)
          (1 - η * ‖(wvPgdClampedIterates α η u₀ ξ k).1‖ ^ 2)) *
          (wvPgdClampedIterates α η u₀ ξ k).2 + noiseV (ξ k)) := by rfl

/-- Whenever the exact PGD iterates stay inside the closed domain `‖u_j‖ ^ 2 ∈ [α D, D / α]` for
all `j < k`, the clamped and exact PGD iterates coincide at step `k`. -/
theorem wvPgdClampedIterates_eq_wvPgdIterates_of_mem_domain {d : ℕ} {α D η : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (u₀ : Euc d) (ξ : ℕ → Euc (d + 1)) (k : ℕ)
    (hmem : ∀ j < k, ‖(wvPgdIterates η u₀ ξ j).1‖ ^ 2 ∈ Set.Icc (α * D) (D / α)) :
    wvPgdClampedIterates α η u₀ ξ k = wvPgdIterates η u₀ ξ k := by
  subst hη
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)
    have hmemk := hmem k (Nat.lt_succ_self k)
    have hα0 : 0 < α := hα.1; have hpos : 0 ≤ α / (2 * D) := by positivity
    have hlo : (1 / 2 : ℝ) ≤ 1 - α / (2 * D) * ‖(wvPgdIterates (α / (2 * D)) u₀ ξ k).1‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hmemk.2 hpos
      have hsimp : α / (2 * D) * (D / α) = 1 / 2 := by field_simp [hD.ne', hα0.ne']
      linarith
    have hhi : 1 - α / (2 * D) * ‖(wvPgdIterates (α / (2 * D)) u₀ ξ k).1‖ ^ 2 ≤ 1 - α ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hmemk.1 hpos
      have hsimp : α / (2 * D) * (α * D) = α ^ 2 / 2 := by field_simp [hD.ne']
      linarith
    simp only [wvPgdClampedIterates_succ, wvPgdIterates_succ, hprev,
      min_eq_right hhi, max_eq_right hlo]

/-! ### 3. Theorem 3.1 Part 1: PGD Lower Bound and Exit from `D_α` -/

private theorem wvPgdClampedIterates_factor {d : ℕ} (α η : ℝ) (u₀ : Euc d) (k : ℕ) :
    ∃ F : (Fin k → Euc (d + 1)) → Euc d × ℝ, Measurable F ∧
      ∀ ξ : ℕ → Euc (d + 1), wvPgdClampedIterates α η u₀ ξ k = F (fun j ↦ ξ j.1) := by
  induction k with
  | zero => exact ⟨fun _ ↦ (u₀, 0), measurable_const, fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨F, hFm, hFeq⟩
    let G : (Fin (k + 1) → Euc (d + 1)) → Euc d × ℝ := fun x ↦
      let p := F (fun j ↦ x j.castSucc)
      let r := max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2) (1 - η * ‖p.1‖ ^ 2))
      ((1 - η * p.2 ^ 2) • p.1 + noiseU (x (Fin.last k)), r * p.2 + noiseV (x (Fin.last k)))
    refine ⟨G, ?_, fun ξ ↦ by rw [wvPgdClampedIterates_succ, hFeq ξ]; simp [G]⟩
    have hprev : Measurable (fun x : Fin (k + 1) → Euc (d + 1) ↦ F (fun j ↦ x j.castSucc)) :=
      hFm.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc)
    have hp1 := measurable_fst.comp hprev; have hp2 := measurable_snd.comp hprev
    have hlast : Measurable (fun x : Fin (k + 1) → Euc (d + 1) ↦ x (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    have hr : Measurable (fun x : Fin (k + 1) → Euc (d + 1) ↦
        max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2) (1 - η * ‖(F (fun j ↦ x j.castSucc)).1‖ ^ 2))) :=
      measurable_const.max (measurable_const.min
        (measurable_const.sub (measurable_const.mul (hp1.norm.pow_const 2))))
    exact (((measurable_const.sub (measurable_const.mul (hp2.pow_const 2))).smul hp1).add
      (measurable_noiseU.comp hlast)).prodMk ((hr.mul hp2).add (measurable_noiseV.comp hlast))

/-- Pointwise uniform bound `|v_k| ≤ 2 * |σ| / α ^ 2` for clamped PGD iterates. -/
theorem wvPgdClamped_v_abs_le_pointwise {d : ℕ} {α η σ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1))
    (hξv : ∀ j, |noiseV (ξ j)| = |σ|) (k : ℕ) :
    |(wvPgdClampedIterates α η u₀ ξ k).2| ≤ 2 * |σ| / α ^ 2 := by
  have hα0 : 0 < α := hα.1; have hα1 : α < 1 := hα.2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - α ^ 2 / 2 := by nlinarith
  induction k with
  | zero => simp only [wvPgdClampedIterates_zero, abs_zero]; positivity
  | succ k ih =>
    rw [wvPgdClampedIterates_succ]
    set r := max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2)
      (1 - η * ‖(wvPgdClampedIterates α η u₀ ξ k).1‖ ^ 2))
    have hr0 : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
    have hr1 : r ≤ 1 - α ^ 2 / 2 := max_le hhalf (min_le_left _ _)
    calc
      |r * (wvPgdClampedIterates α η u₀ ξ k).2 + noiseV (ξ k)|
          ≤ |r * (wvPgdClampedIterates α η u₀ ξ k).2| + |noiseV (ξ k)| := abs_add_le _ _
      _ = r * |(wvPgdClampedIterates α η u₀ ξ k).2| + |σ| := by
        rw [abs_mul, abs_of_nonneg hr0, hξv k]
      _ ≤ (1 - α ^ 2 / 2) * (2 * |σ| / α ^ 2) + |σ| := by gcongr
      _ = 2 * |σ| / α ^ 2 := by field_simp [pow_ne_zero 2 hα0.ne']; ring

/-- Almost-sure uniform bound `|v_k| ≤ 2 * |σ| / α ^ 2` for clamped PGD. -/
theorem wvPgdClamped_v_abs_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {α η σ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (u₀ : Euc d) :
    ∀ᵐ ω ∂μ, ∀ k, |(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2| ≤ 2 * |σ| / α ^ 2 := by
  filter_upwards [ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j] with ω hω k
  exact wvPgdClamped_v_abs_le_pointwise hα u₀ (fun j ↦ ξ j ω) hω k

private theorem wvPgdClamped_coeff_bounds {d : ℕ} {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1))
    (hξv : ∀ j, |noiseV (ξ j)| = |σ|) (k : ℕ) :
    1 - 2 * σ ^ 2 / (α ^ 3 * D) ≤ 1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ∧
      0 ≤ 1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ∧
      1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ≤ 1 := by
  have hα0 : 0 < α := hα.1; have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hvsq : (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ≤ 4 * σ ^ 2 / α ^ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (wvPgdClamped_v_abs_le_pointwise hα u₀ ξ hξv k (η := η)) 2
    rw [sq_abs] at h1
    calc
      (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ≤ (2 * |σ| / α ^ 2) ^ 2 := h1
      _ = 4 * σ ^ 2 / α ^ 4 := by rw [div_pow, mul_pow, sq_abs]; ring
  have hmul : η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ≤ 2 * σ ^ 2 / (α ^ 3 * D) := by
    calc
      η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2 ≤ η * (4 * σ ^ 2 / α ^ 4) :=
        mul_le_mul_of_nonneg_left hvsq hη0
      _ = 2 * σ ^ 2 / (α ^ 3 * D) := by rw [hη]; field_simp [hD.ne', hα0.ne']; ring
  have hle1 : 2 * σ ^ 2 / (α ^ 3 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact ⟨by linarith, by linarith, by nlinarith [sq_nonneg (wvPgdClampedIterates α η u₀ ξ k).2]⟩

private theorem wvPgdClamped_u_norm_bound {d : ℕ} {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2) (u₀ : Euc d) (ξ : ℕ → Euc (d + 1))
    (hξv : ∀ j, |noiseV (ξ j)| = |σ|) (hξu : ∀ j, ‖noiseU (ξ j)‖ ^ 2 = (d : ℝ) * σ ^ 2) (k : ℕ) :
    ‖(wvPgdClampedIterates α η u₀ ξ k).1‖ ≤ ‖u₀‖ + (k : ℝ) * (Real.sqrt d * |σ|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wvPgdClampedIterates_succ]; simp only [Nat.cast_add, Nat.cast_one]
    have hc := wvPgdClamped_coeff_bounds hD hα hη hσ_hi u₀ ξ hξv k
    have hnu : ‖noiseU (ξ k)‖ = Real.sqrt d * |σ| := by
      have hsq : ‖noiseU (ξ k)‖ ^ 2 = (Real.sqrt d * |σ|) ^ 2 := by
        rw [hξu k, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs]
      nlinarith [norm_nonneg (noiseU (ξ k)), mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (abs_nonneg σ),
        sq_nonneg (‖noiseU (ξ k)‖ - Real.sqrt d * |σ|)]
    calc
      ‖(1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2) •
            (wvPgdClampedIterates α η u₀ ξ k).1 + noiseU (ξ k)‖
          ≤ ‖(1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2) •
              (wvPgdClampedIterates α η u₀ ξ k).1‖ + ‖noiseU (ξ k)‖ := norm_add_le _ _
      _ = (1 - η * (wvPgdClampedIterates α η u₀ ξ k).2 ^ 2) *
            ‖(wvPgdClampedIterates α η u₀ ξ k).1‖ + Real.sqrt d * |σ| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.2.1, hnu]
      _ ≤ 1 * (‖u₀‖ + (k : ℝ) * (Real.sqrt d * |σ|)) + Real.sqrt d * |σ| := by
        linarith [mul_le_mul_of_nonneg_right hc.2.2
          (norm_nonneg (wvPgdClampedIterates α η u₀ ξ k).1)]
      _ = ‖u₀‖ + ((k : ℝ) + 1) * (Real.sqrt d * |σ|) := by ring

/-- Pythagorean expectation identity for adding independent `u`-coordinate Bernoulli noise. -/
theorem integral_add_noiseU_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ C : ℝ} {ξ : ℕ → Ω → Euc (d + 1)}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) {k : ℕ} {X : Ω → Euc d}
    (hXm : Measurable X) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C)
    (hXind : IndepFun X (fun ω ↦ noiseU (ξ k ω)) μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ ∧
      ∫ ω, ‖X ω + noiseU (ξ k ω)‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) + (d : ℝ) * σ ^ 2 := by
  have hξU := noiseU_isSymmetricBernoulliNoise hξ
  have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable C hXb
  have hXsq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    Integrable.of_bound (hXm.norm.pow_const 2).aestronglyMeasurable (C ^ 2) (by
      filter_upwards [hXb] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hnu : Integrable (fun ω ↦ ‖noiseU (ξ k ω)‖ ^ 2) μ :=
    Integrable.of_bound ((hξU.measurable_vec k).norm.pow_const 2).aestronglyMeasurable
      ((d : ℝ) * σ ^ 2) (by
      filter_upwards [hξU.ae_norm_sq k] with ω hω
      rw [Real.norm_eq_abs, hω, abs_of_nonneg (by positivity)])
  have hcross : Integrable (fun ω ↦ 2 * ⟪X ω, noiseU (ξ k ω)⟫_ℝ) μ :=
    Integrable.of_bound (measurable_const.mul (continuous_inner.measurable.comp
      (hXm.prodMk (hξU.measurable_vec k)))).aestronglyMeasurable (2 * C * (Real.sqrt d * |σ|)) (by
      filter_upwards [hXb, hξU.ae_norm k] with ω hω hnorm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcs := abs_real_inner_le_norm (X ω) (noiseU (ξ k ω)); rw [hnorm] at hcs
      nlinarith [mul_le_mul_of_nonneg_right hω
        (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (abs_nonneg σ))])
  have hzero : ∫ ω, 2 * ⟪X ω, noiseU (ξ k ω)⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, hξU.integral_inner_eq_zero_of_indepFun hXm hXint hXind, mul_zero]
  refine ⟨hXsq, ?_⟩
  simp_rw [show ∀ ω, ‖X ω + noiseU (ξ k ω)‖ ^ 2 =
    ‖X ω‖ ^ 2 + ‖noiseU (ξ k ω)‖ ^ 2 + 2 * ⟪X ω, noiseU (ξ k ω)⟫_ℝ from fun ω ↦ by
      rw [norm_add_sq_real]; ring]
  have hXnu : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + ‖noiseU (ξ k ω)‖ ^ 2) μ := hXsq.add hnu
  rw [integral_add hXnu hcross, integral_add hXsq hnu, hzero, add_zero,
    hξU.integral_norm_sq k]

/-- Vanishing expectation for a scalar random variable multiplied by independent `noiseV (ξ m)`. -/
theorem integral_mul_noiseV_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ c : ℝ} {ξ : ℕ → Ω → Euc (d + 1)}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) {m : ℕ} {B : Ω → ℝ}
    (hBm : Measurable B) (hBind : IndepFun B (fun ω ↦ noiseV (ξ m ω)) μ) :
    ∫ ω, c * (B ω * noiseV (ξ m ω)) ∂μ = 0 := by
  rw [integral_const_mul]
  have hmul := hBind.integral_mul_eq_mul_integral hBm.aestronglyMeasurable
    (noiseV_measurable hξ m).aestronglyMeasurable
  change c * ∫ ω, (B * (fun ω ↦ noiseV (ξ m ω))) ω ∂μ = 0
  rw [hmul, noiseV_integral_eq_zero hξ m, mul_zero, mul_zero]

/-- One-step measurability, integrability, and second-moment recursion for clamped PGD iterates. -/
theorem wvPgdClamped_step_identity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2) (u₀ : Euc d)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (k : ℕ) :
    let u : Ω → Euc d := fun ω ↦ (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1
    let v : Ω → ℝ := fun ω ↦ (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2
    let X : Ω → Euc d := fun ω ↦ (1 - η * v ω ^ 2) • u ω
    Measurable u ∧ Measurable v ∧ Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ ∧ Integrable (fun ω ↦ (d : ℝ) * v ω ^ 2) μ ∧
      ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) (k + 1)).1‖ ^ 2 ∂μ =
        (∫ ω, ‖X ω‖ ^ 2 ∂μ) + (d : ℝ) * σ ^ 2 := by
  intro u v X
  have hae_good := (ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j).and
    (ae_all_iff.mpr fun j ↦ (noiseU_isSymmetricBernoulliNoise hξ).ae_norm_sq j)
  rcases wvPgdClampedIterates_factor α η u₀ k with ⟨F, hFm, hFeq⟩
  have hpk_meas : Measurable (fun ω ↦ wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k) := by
    rw [show (fun ω ↦ wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k) =
      F ∘ (fun ω (j : Fin k) ↦ ξ j.1 ω) by funext ω; exact hFeq (fun j ↦ ξ j ω)]
    exact hFm.comp (measurable_pi_iff.mpr fun j ↦ hξ.measurable_vec j.1)
  have hu_meas : Measurable u := measurable_fst.comp hpk_meas
  have hv_meas : Measurable v := measurable_snd.comp hpk_meas
  have hX_meas : Measurable X :=
    (measurable_const.sub (measurable_const.mul (hv_meas.pow_const 2))).smul hu_meas
  have hX_bound : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖u₀‖ + (k : ℝ) * (Real.sqrt d * |σ|) := by
    filter_upwards [hae_good] with ω ⟨hv, hu⟩
    have hc := wvPgdClamped_coeff_bounds hD hα hη hσ_hi u₀ (fun j ↦ ξ j ω) hv k
    have hub := wvPgdClamped_u_norm_bound hD hα hη hσ_hi u₀ (fun j ↦ ξ j ω) hv hu k
    dsimp only [X, u, v]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.2.1]
    exact (mul_le_mul_of_nonneg_right hc.2.2 (norm_nonneg _)).trans (by linarith)
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
    Integrable.of_bound (hu_meas.norm.pow_const 2).aestronglyMeasurable
      ((‖u₀‖ + (k : ℝ) * (Real.sqrt d * |σ|)) ^ 2) (by
      filter_upwards [hae_good] with ω ⟨hv, hu⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (wvPgdClamped_u_norm_bound hD hα hη hσ_hi u₀ (fun j ↦ ξ j ω) hv hu k) 2)
  have hv_sq_int : Integrable (fun ω ↦ (d : ℝ) * v ω ^ 2) μ :=
    Integrable.of_bound (measurable_const.mul (hv_meas.pow_const 2)).aestronglyMeasurable
      ((d : ℝ) * (2 * |σ| / α ^ 2) ^ 2) (by
      filter_upwards [hae_good] with ω ⟨hv, _⟩
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (wvPgdClamped_v_abs_le_pointwise hα u₀ (fun j ↦ ξ j ω) hv k (η := η)) 2
      rw [sq_abs] at h1; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
  have hX_ind : IndepFun X (fun ω ↦ noiseU (ξ k ω)) μ := by
    let gX : (Fin k → Euc (d + 1)) → Euc d := fun x ↦ (1 - η * (F x).2 ^ 2) • (F x).1
    have hgX : Measurable gX :=
      (measurable_const.sub (measurable_const.mul ((measurable_snd.comp hFm).pow_const 2))).smul
        (measurable_fst.comp hFm)
    rw [show X = gX ∘ (fun ω (j : Fin k) ↦ ξ j.1 ω) by funext ω; simp [X, u, v, gX, hFeq]]
    exact (hξ.indepFun_past_vec k).comp hgX measurable_noiseU
  rcases integral_add_noiseU_sq hξ hX_meas hX_bound hX_ind with ⟨hX_sq_int, hint_eq⟩
  exact ⟨hu_meas, hv_meas, hu_sq_int, hX_sq_int, hv_sq_int, by simpa [wvPgdClampedIterates_succ, X,
    u, v] using hint_eq⟩

/-- Exact geometric lower bound for the expected squared norm of clamped PGD iterates. -/
theorem wvPgdClamped_second_moment_ge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (k : ℕ) :
    let ρ : ℝ := 1 - 2 * σ ^ 2 / (α ^ 3 * D)
    ρ ^ (2 * k) * D + ((1 - ρ ^ (2 * k)) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2) ≤
      ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ := by
  intro ρ
  have hα0 : 0 < α := hα.1
  have hρ0 : 0 ≤ ρ := by
    have hle : 2 * σ ^ 2 / (α ^ 3 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by
    have hpos : 0 < 2 * σ ^ 2 / (α ^ 3 * D) := by positivity
    dsimp only [ρ]; linarith
  have h1mρ2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hae_v := ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j
  induction k with
  | zero => simp [hu₀]
  | succ k ih =>
    rcases wvPgdClamped_step_identity hD hα hη hσ_hi u₀ hξ k with
      ⟨_, _, hu_sq_int, hX_sq_int, _, hint_eq⟩
    have hX_ge : ∫ ω, ρ ^ 2 * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤
        ∫ ω, ‖(1 - η * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2) •
          (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ := by
      refine integral_mono_ae (hu_sq_int.const_mul (ρ ^ 2)) hX_sq_int ?_
      filter_upwards [hae_v] with ω hv
      have hc := wvPgdClamped_coeff_bounds hD hα hη hσ_hi u₀ (fun j ↦ ξ j ω) hv k
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0 hc.1 2) (sq_nonneg _)
    rw [integral_const_mul] at hX_ge
    have halg : ρ ^ 2 * (ρ ^ (2 * k) * D +
        ((1 - ρ ^ (2 * k)) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2)) + (d : ℝ) * σ ^ 2 =
        ρ ^ (2 * (k + 1)) * D +
          ((1 - ρ ^ (2 * (k + 1))) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2) := by
      rw [show ρ ^ (2 * (k + 1)) = ρ ^ 2 * ρ ^ (2 * k) by rw [mul_add, mul_one, pow_add, mul_comm]]
      field_simp [h1mρ2]; ring
    linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)]

/-- Uniform upper bound on the expected squared norm of clamped PGD iterates, ensuring
`IsCoboundedUnder` for `Filter.liminf` on `ℝ`. -/
theorem wvPgdClamped_second_moment_le_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    ∃ M : ℝ, ∀ k, ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤ M := by
  have hα0 : 0 < α := hα.1; have hα1 : α < 1 := hα.2
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hησ_le : η * σ ^ 2 ≤ 1 := by
    have hα4 : α ^ 4 ≤ 1 := pow_le_one₀ hα0.le hα1.le
    have h1 : η * σ ^ 2 ≤ (α / (2 * D)) * (α ^ 3 * D / 2) := by
      rw [hη]; exact mul_le_mul_of_nonneg_left hσ_hi (by positivity)
    rw [show (α / (2 * D)) * (α ^ 3 * D / 2) = α ^ 4 / 4 by field_simp [hD.ne']; ring] at h1
    linarith
  have hae_good := (ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j).and
    (ae_all_iff.mpr fun j ↦ (noiseU_isSymmetricBernoulliNoise hξ).ae_norm_sq j)
  let M : ℝ := max (D + (d : ℝ) * σ ^ 2) ((d : ℝ) / η)
  refine ⟨M, fun k ↦ ?_⟩
  induction k with
  | zero =>
    simp only [wvPgdClampedIterates_zero, hu₀, integral_const, probReal_univ, one_smul]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)
  | succ k ih =>
    cases k with
    | zero =>
      rcases wvPgdClamped_step_identity hD hα hη hσ_hi u₀ hξ 0 with ⟨_, _, _, _, _, hint_eq⟩
      simp only [wvPgdClampedIterates_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero, one_smul, hu₀, integral_const, probReal_univ] at hint_eq
      rw [hint_eq]; exact le_max_left _ _
    | succ m =>
      set k := m + 1
      rcases wvPgdClamped_step_identity hD hα hη hσ_hi u₀ hξ k with
        ⟨huk_meas, _, huk_sq_int, hX_sq_int, _, hint_eq⟩
      rcases wvPgdClampedIterates_factor α η u₀ m with ⟨Fm, hFmm, hFmeq⟩
      let A : Ω → ℝ := fun ω ↦
        max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2)
          (1 - η * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) m).1‖ ^ 2)) *
          (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) m).2
      have hA_ind : IndepFun (fun ω ↦ A ω * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2)
          (fun ω ↦ noiseV (ξ m ω)) μ := by
        let g : ((Fin m → Euc (d + 1)) × Euc d) → ℝ := fun pair ↦
          let pm := Fm pair.1
          (max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2) (1 - η * ‖pm.1‖ ^ 2)) * pm.2) *
            ‖(1 - η * pm.2 ^ 2) • pm.1 + pair.2‖ ^ 2
        have hg : Measurable g := by
          have hpm : Measurable (fun pair : (Fin m → Euc (d + 1)) × Euc d ↦ Fm pair.1) :=
            hFmm.comp measurable_fst
          have hp1 := measurable_fst.comp hpm; have hp2 := measurable_snd.comp hpm
          exact ((measurable_const.max (measurable_const.min
            (measurable_const.sub (measurable_const.mul (hp1.norm.pow_const 2))))).mul hp2).mul
            ((((measurable_const.sub (measurable_const.mul (hp2.pow_const 2))).smul hp1).add
              measurable_snd).norm.pow_const 2)
        rw [show (fun ω ↦ A ω * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2) =
            g ∘ (fun ω ↦ ((fun j : Fin m ↦ ξ j.1 ω), noiseU (ξ m ω))) by
          funext ω; simp [g, A, k, wvPgdClampedIterates_succ, hFmeq]]
        exact (indepFun_past_and_noiseU_noiseV hξ m).comp hg measurable_id
      have hA_meas : Measurable A := by
        have hpm : Measurable (fun ω ↦ wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) m) := by
          rw [show (fun ω ↦ wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) m) =
            Fm ∘ (fun ω (j : Fin m) ↦ ξ j.1 ω) by funext ω; exact hFmeq (fun j ↦ ξ j ω)]
          exact hFmm.comp (measurable_pi_iff.mpr fun j ↦ hξ.measurable_vec j.1)
        exact (measurable_const.max (measurable_const.min (measurable_const.sub
          (measurable_const.mul ((measurable_fst.comp hpm).norm.pow_const 2))))).mul
          (measurable_snd.comp hpm)
      have hAuV_int : Integrable (fun ω ↦
          (2 * η) * ((A ω * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2) *
            noiseV (ξ m ω))) μ :=
        Integrable.of_bound (measurable_const.mul ((hA_meas.mul (huk_meas.norm.pow_const 2)).mul
            (noiseV_measurable hξ m))).aestronglyMeasurable
          ((2 * η) * ((2 * |σ| / α ^ 2) *
            (‖u₀‖ + (k : ℝ) * (Real.sqrt d * |σ|)) ^ 2 * |σ|)) (by
        filter_upwards [hae_good] with ω ⟨hv, hu⟩
        have hvb := wvPgdClamped_v_abs_le_pointwise hα u₀ (fun j ↦ ξ j ω) hv m (η := η)
        have hA_le : |A ω| ≤ 2 * |σ| / α ^ 2 := by
          have hr0 : 0 ≤ max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2)
              (1 - η * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) m).1‖ ^ 2)) :=
            le_trans (by norm_num) (le_max_left _ _)
          have hr1 : max (1 / 2 : ℝ) (min (1 - α ^ 2 / 2)
              (1 - η * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) m).1‖ ^ 2)) ≤ 1 :=
            le_trans (max_le (by nlinarith) (min_le_left _ _)) (by nlinarith)
          dsimp only [A]; rw [abs_mul, abs_of_nonneg hr0]
          exact (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)).trans (by linarith)
        have hub2 := pow_le_pow_left₀ (norm_nonneg _)
          (wvPgdClamped_u_norm_bound hD hα hη hσ_hi u₀ (fun j ↦ ξ j ω) hv hu k) 2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η),
          abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖), hv m]
        gcongr)
      have hAuV_zero := integral_mul_noiseV_zero hξ (c := 2 * η)
        (hA_meas.mul (huk_meas.norm.pow_const 2)) hA_ind
      have hX_le : ∫ ω, ‖(1 - η * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2) •
          (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤
          (1 - η * σ ^ 2) * ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ := by
        have hmono : ∫ ω, ‖(1 - η * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2) •
            (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤
            ∫ ω, ((1 - η * σ ^ 2) * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 -
              (2 * η) * ((A ω * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2) *
                noiseV (ξ m ω))) ∂μ := by
          refine integral_mono_ae hX_sq_int ((huk_sq_int.const_mul (1 - η * σ ^ 2)).sub hAuV_int) ?_
          filter_upwards [hae_good, noiseV_ae_sq hξ m] with ω ⟨hv, _⟩ hvm2
          have hc := wvPgdClamped_coeff_bounds hD hα hη hσ_hi u₀ (fun j ↦ ξ j ω) hv k
          have hvk_eq : (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 =
              A ω + noiseV (ξ m ω) := by simp [k, wvPgdClampedIterates_succ, A]
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hsqle : (1 - η * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2) ^ 2 ≤
              1 - η * σ ^ 2 - 2 * η * A ω * noiseV (ξ m ω) := by
            have h1 : (1 - η * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2) ^ 2 ≤
                1 - η * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2 := by
              nlinarith [hc.2.1, hc.2.2]
            rw [hvk_eq] at h1 ⊢; nlinarith [sq_nonneg (A ω), hvm2]
          nlinarith [mul_le_mul_of_nonneg_right hsqle
            (sq_nonneg ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖)]
        change ∫ ω, (2 * η) *
            ((A ω * ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2) *
              noiseV (ξ m ω)) ∂μ = 0 at hAuV_zero
        rw [integral_sub (huk_sq_int.const_mul (1 - η * σ ^ 2)) hAuV_int,
          integral_const_mul, hAuV_zero, sub_zero] at hmono
        exact hmono
      have h1 : (d : ℝ) * σ ^ 2 ≤ η * σ ^ 2 * M := by
        have := mul_le_mul_of_nonneg_left (le_max_right (D + (d : ℝ) * σ ^ 2) ((d : ℝ) / η))
          (by positivity : 0 ≤ η * σ ^ 2)
        have hsimp : η * σ ^ 2 * ((d : ℝ) / η) = (d : ℝ) * σ ^ 2 := by field_simp [hη_pos.ne']
        linarith
      linarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * σ ^ 2)]

/-- **Theorem 3.1 Part 1 — Asymptotic PGD lower bound** (`thm:main_tube` item 1,
`eq:thm_wv_PGD`): the liminf of `𝔼[‖u_k‖ ^ 2]` for the clamped PGD dynamics is at least
`d * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2)`. -/
theorem wvPgdClamped_liminf_ge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    (d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2) ≤
      Filter.liminf (fun k ↦ ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ)
        Filter.atTop := by
  have hα0 : 0 < α := hα.1
  set ρ : ℝ := 1 - 2 * σ ^ 2 / (α ^ 3 * D)
  have hρ0 : 0 ≤ ρ := by
    have hle : 2 * σ ^ 2 / (α ^ 3 * D) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by
    have hpos : 0 < 2 * σ ^ 2 / (α ^ 3 * D) := by positivity
    dsimp only [ρ]; linarith
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hdenom_pos : 0 < 4 * D * α ^ 3 - 4 * σ ^ 2 := by nlinarith
  have hlim_eq : (d : ℝ) * σ ^ 2 / (1 - ρ ^ 2) =
      (d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2) := by
    have h1 : 1 - ρ ^ 2 = 4 * σ ^ 2 * (α ^ 3 * D - σ ^ 2) / (α ^ 6 * D ^ 2) := by
      dsimp only [ρ]; field_simp [hD.ne', hα0.ne']; ring
    rw [div_eq_div_iff h1mρ2.ne' hdenom_pos.ne', h1]; field_simp [hD.ne', hα0.ne']
  let L : ℕ → ℝ := fun k ↦
    ρ ^ (2 * k) * D + ((1 - ρ ^ (2 * k)) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2)
  have hL_tendsto : Tendsto L atTop
      (𝓝 ((d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2))) := by
    have hpow2 : Tendsto (fun k : ℕ ↦ ρ ^ (2 * k)) atTop (𝓝 0) := by
      simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) (by nlinarith)
    have h1 := ((hpow2.mul_const D).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hpow2).div_const (1 - ρ ^ 2)).mul_const
        ((d : ℝ) * σ ^ 2)))
    have hval : (0 : ℝ) * D + (1 - 0) / (1 - ρ ^ 2) * ((d : ℝ) * σ ^ 2) =
        (d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2) := by
      rw [zero_mul, zero_add, sub_zero, one_div, inv_mul_eq_div, hlim_eq]
    rw [hval] at h1; exact h1
  rcases wvPgdClamped_second_moment_le_const hD hα hη hσ_pos hσ_hi hu₀ hξ with ⟨M, hM⟩
  have hle := Filter.liminf_le_liminf
    (Eventually.of_forall fun k ↦ wvPgdClamped_second_moment_ge hD hα hη hσ_pos hσ_hi hu₀ hξ k)
    hL_tendsto.isBoundedUnder_ge (Filter.isCoboundedUnder_ge_of_le atTop hM)
  rwa [hL_tendsto.liminf_eq] at hle

/-- Strict lower bound `D / α < liminf 𝔼[‖u_k‖ ^ 2]` whenever `4 / α ^ 4 ≤ d`. -/
theorem wvPgdClamped_liminf_gt {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2) (hd : (4 : ℝ) / α ^ 4 ≤ d)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    D / α < Filter.liminf
      (fun k ↦ ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ) Filter.atTop := by
  have hα0 : 0 < α := hα.1
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have hdenom_pos : 0 < 4 * D * α ^ 3 - 4 * σ ^ 2 := by nlinarith
  have hlt1 : (d : ℝ) * D * α ^ 3 / 4 <
      (d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hdenom_pos]
    nlinarith [show 0 < (d : ℝ) * D * α ^ 3 by positivity]
  have hle2 : D / α ≤ (d : ℝ) * D * α ^ 3 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D * α ^ 3 / 4)
    have hsimp : (4 : ℝ) / α ^ 4 * (D * α ^ 3 / 4) = D / α := by field_simp [hα0.ne']
    linarith
  exact lt_of_le_of_lt hle2 (lt_of_lt_of_le hlt1
    (wvPgdClamped_liminf_ge hD hα hη hσ_pos hσ_hi hu₀ hξ))

/-- **Theorem 3.1 Part 1 — Exit from `D_α` for the exact unclamped PGD dynamics**
(`thm:main_tube` item 1): whenever `4 / α ^ 4 ≤ d`, the exact PGD iterates cannot stay almost
surely inside `D_α = {‖u‖ ^ 2 ∈ (α D, D / α)}` for all `k : ℕ`. -/
theorem wvPgd_exits_domain {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2) (hd : (4 : ℝ) / α ^ 4 ≤ d)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    ¬ (∀ k, ∀ᵐ ω ∂μ,
      ‖(wvPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∈ Set.Ioo (α * D) (D / α)) := by
  intro hstay
  have hall := ae_all_iff.mpr hstay
  have hle_all : ∀ k,
      ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤ D / α := fun k ↦ by
    have hae : ∀ᵐ ω ∂μ, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ≤ D / α := by
      filter_upwards [hall] with ω hω
      rw [wvPgdClampedIterates_eq_wvPgdIterates_of_mem_domain hD hα hη u₀
        (fun j ↦ ξ j ω) k (fun j _ ↦ ⟨(hω j).1.le, (hω j).2.le⟩)]
      exact (hω k).2.le
    rcases wvPgdClamped_step_identity hD hα hη hσ_hi u₀ hξ k with ⟨_, _, hu_int, _, _, _⟩
    calc
      ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ
          ≤ ∫ _ : Ω, (D / α) ∂μ := integral_mono_ae hu_int (integrable_const _) hae
      _ = D / α := by rw [integral_const, probReal_univ, one_smul]
  have hconst : Tendsto (fun _ : ℕ ↦ D / α) atTop (𝓝 (D / α)) := tendsto_const_nhds
  have hlim_le : Filter.liminf
      (fun k ↦ ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ) Filter.atTop ≤
      D / α := by
    have h := Filter.liminf_le_liminf (Eventually.of_forall hle_all)
      (Filter.isBoundedUnder_of ⟨0, fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _⟩)
      hconst.isCoboundedUnder_ge
    rwa [hconst.liminf_eq] at h
  exact not_lt_of_ge hlim_le (wvPgdClamped_liminf_gt hD hα hη hσ_pos hσ_hi hd hu₀ hξ)

/-- **Phase transition remark**: when `σ = 0`, PGD stays identically at `(u₀, 0)` with
`‖u_k‖ ^ 2 = D` almost surely for all `k`. -/
theorem wvPgd_phase_transition_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {η D : ℝ} {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ 0 ξ) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖(wvPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 = D := by
  have hall : ∀ᵐ ω ∂μ, ∀ j (i : Fin (d + 1)), ξ j ω i = 0 :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ by
      filter_upwards [hξ.ae_coord_eq_or_neg j i] with ω hω
      rcases hω with h | h <;> simpa using h
  filter_upwards [hall] with ω hω
  have hfixed : ∀ n, wvPgdIterates η u₀ (fun j ↦ ξ j ω) n = (u₀, 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [wvPgdIterates_succ, ih]
      have hU0 : noiseU (ξ n ω) = 0 := by ext i; simp [noiseU_apply, hω n i.castSucc]
      simp [hU0, hω n (Fin.last d)]
  rw [hfixed k, hu₀]

end

end Papers.arxiv_2202_02831
