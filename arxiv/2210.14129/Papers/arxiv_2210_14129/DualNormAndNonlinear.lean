module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, Ignacio Muga,
   "A Deep Fourier Residual Method for solving PDEs using Neural Networks", arXiv:2210.14129v1,
   https://arxiv.org/abs/2210.14129v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14129.Defs
public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dual Norms, Linear and Nonlinear Residual Estimates, and Parseval Series

This module formalizes the abstract functional-analytic results of Sections 2, 3.1, 3.1.1, 3.2,
and Appendix C of Jamie M. Taylor, David Pardo, and Ignacio Muga, *A Deep Fourier Residual Method
for solving PDEs using Neural Networks* (`arXiv:2210.14129v1`), proved under standard Lean axioms.

## Contents

* **Section 2**: Dirichlet boundary enforcement by the cutoff ansatz, and the Bessel/Parseval
  interpretation of the VPINN loss against orthonormal test functions.
* **Section 3.1**: Equivalence of the operator norm on `V*` with `dualNormSup`, attainment of the
  dual norm on a real Hilbert space via the Riesz representer, bounded invertibility and unique
  solvability under inf-sup stability, and the two-sided linear residual-error equivalence.
* **Section 3.1.1 & Appendix C**: Gâteaux Taylor remainder estimate, local lower and upper
  residual-error bounds (Appendix C Lemmas 1–2), Proposition 3.1 (`propNonlinearEstimate`), global
  affine specialization, and an infinite-dimensional nonlinear non-vacuity witness on `ℓ²(ℕ, ℝ)`.
* **Section 3.2**: Proposition 3.2 (`propDualNormSeries`), expressing the dual norm on a real
  Hilbert space as a generalized Parseval series in any countable orthogonal basis.
-/

public section

namespace Papers.arxiv_2210_14129

open scoped InnerProductSpace NNReal

/-! ### Section 2: Cutoff ansatz and VPINN Bessel/Parseval properties -/

/-- If `φ₁` vanishes on `Γ_D` and `φ₂` agrees with `u₀` on `Γ_D`, then the cutoff ansatz
`u = φ₁ ũ + φ₂` enforces the Dirichlet boundary condition `u = u₀` on `Γ_D`. -/
theorem cutoffAnsatz_eq_on_dirichlet {α : Type*} {Γ_D : Set α}
    {φ₁ φ₂ uTilde u₀ : α → ℝ}
    (hφ₁ : ∀ x ∈ Γ_D, φ₁ x = 0) (hφ₂ : ∀ x ∈ Γ_D, φ₂ x = u₀ x) :
    ∀ x ∈ Γ_D, cutoffAnsatz φ₁ φ₂ uTilde x = u₀ x := by
  intro x hx
  simp [cutoffAnsatz_apply, hφ₁ x hx, hφ₂ x hx]

/-- If `R_u ∈ V*` is represented by `L_u ∈ V` via `R_u v = ⟪L_u, v⟫_ℝ`, then the VPINN loss
equals `∑ k, ⟪L_u, v k⟫_ℝ ^ 2`. -/
theorem vpinnLoss_eq_sum_inner_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} (R_u : StrongDual ℝ V) (L_u : V) (hrep : ∀ v : V, R_u v = ⟪L_u, v⟫_ℝ)
    (v : Fin K → V) :
    vpinnLoss R_u v = ∑ k : Fin K, ⟪L_u, v k⟫_ℝ ^ 2 := by
  rw [vpinnLoss_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hrep (v k), sq_abs]

/-- Bessel inequality for the VPINN loss: when `R_u` is represented by `L_u` and `(v_k)` is
orthonormal, `vpinnLoss R_u v ≤ ‖L_u‖ ^ 2`. -/
theorem vpinnLoss_le_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} (R_u : StrongDual ℝ V) (L_u : V) (hrep : ∀ v : V, R_u v = ⟪L_u, v⟫_ℝ)
    (v : Fin K → V) (hv : Orthonormal ℝ v) :
    vpinnLoss R_u v ≤ ‖L_u‖ ^ 2 := by
  rw [vpinnLoss_eq_sum_inner_sq R_u L_u hrep v]
  have hbes := hv.sum_inner_products_le (s := Finset.univ) (x := L_u)
  refine (le_of_eq ?_).trans hbes
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- Parseval limit for the VPINN loss: when `(e_k)` is a Hilbert basis of `V` and `R_u` is
represented by `L_u`, the series `∑_k |R_u (e_k)|²` converges to `‖L_u‖²`. -/
theorem vpinnLoss_hasSum_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R_u : StrongDual ℝ V) (L_u : V) (hrep : ∀ v : V, R_u v = ⟪L_u, v⟫_ℝ)
    (e : HilbertBasis ℕ ℝ V) :
    HasSum (fun k : ℕ => |R_u (e k)| ^ 2) (‖L_u‖ ^ 2) := by
  have h := e.hasSum_inner_mul_inner L_u L_u
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun k => ?_
  rw [hrep (e k), sq_abs, real_inner_comm (e k) L_u, sq]

/-! ### Section 3.1: Dual norms, inf-sup stability, and linear residual-error equivalence -/

/-- On a nontrivial real normed space `V`, the operator norm of `f : StrongDual ℝ V` equals the
supremum `dualNormSup f = sup_{v ≠ 0} |f v| / ‖v‖`. -/
theorem norm_eq_dualNormSup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (f : StrongDual ℝ V) :
    ‖f‖ = dualNormSup f := by
  rw [dualNormSup_def]
  set S : Set ℝ := {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |f v| / ‖v‖}
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hne : S.Nonempty := ⟨|f v₀| / ‖v₀‖, v₀, hv₀, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨‖f‖, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [div_le_iff₀ hv_pos]
    simpa [Real.norm_eq_abs] using f.le_opNorm v
  apply le_antisymm
  · have hnonneg : 0 ≤ sSup S := by
      have h0 : 0 ≤ |f v₀| / ‖v₀‖ := div_nonneg (abs_nonneg _) (norm_nonneg _)
      exact h0.trans (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
    refine ContinuousLinearMap.opNorm_le_bound f hnonneg fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle : |f v| / ‖v‖ ≤ sSup S := le_csSup hbdd ⟨v, hv, rfl⟩
      rw [Real.norm_eq_abs]
      exact (div_le_iff₀ hv_pos).mp hle
  · refine csSup_le hne ?_
    rintro r ⟨v, hv, rfl⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [div_le_iff₀ hv_pos]
    simpa [Real.norm_eq_abs] using f.le_opNorm v

/-- On a real Hilbert space, every nonzero continuous linear functional attains its dual norm at
its Riesz representer. -/
theorem exists_dualNorm_attained {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f : StrongDual ℝ V} (hf : f ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ |f v| / ‖v‖ = ‖f‖ := by
  let v : V := (InnerProductSpace.toDual ℝ V).symm f
  have hv_norm : ‖v‖ = ‖f‖ := by
    simp [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hf
    have : ‖f‖ = 0 := by rw [← hv_norm, h0, norm_zero]
    exact norm_eq_zero.mp this
  refine ⟨v, hv_ne, ?_⟩
  have hfv : f v = ‖v‖ ^ 2 := by
    have h1 : f v = ⟪v, v⟫_ℝ := by
      simpa [v] using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := V) (x := v) (y := f)).symm
    rw [h1, real_inner_self_eq_norm_sq]
  rw [hfv, abs_of_nonneg (sq_nonneg ‖v‖), sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hv_ne),
    hv_norm]

/-- Continuity `|B u v| ≤ M ‖u‖ ‖v‖` of a bilinear form with `0 ≤ M` implies `‖B u‖ ≤ M ‖u‖` for
all `u`. -/
theorem norm_op_le_of_isBilinearContinuous {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] StrongDual ℝ V} {M : ℝ} (hM : 0 ≤ M)
    (hcont : IsBilinearContinuous (fun u v => B u v) M) (u : U) :
    ‖B u‖ ≤ M * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (B u) (mul_nonneg hM (norm_nonneg u)) fun v => ?_
  rw [Real.norm_eq_abs]
  exact (isBilinearContinuous_iff _ _).mp hcont u v

/-- On a nontrivial normed test space `V`, inf-sup stability `IsInfSupStable B γ` is equivalent to
the explicit dual-norm supremum lower bound `γ ‖u‖ ≤ dualNormSup (B u)` for all `u ≠ 0`. -/
theorem isInfSupStable_iff_forall_le_dualNormSup {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (B : U →L[ℝ] StrongDual ℝ V) (γ : ℝ) :
    IsInfSupStable B γ ↔ ∀ u : U, u ≠ 0 → γ * ‖u‖ ≤ dualNormSup (B u) := by
  rw [isInfSupStable_iff]
  constructor
  · intro h u _
    rw [← norm_eq_dualNormSup]
    exact h u
  · intro h u
    by_cases hu : u = 0
    · simp [hu]
    · rw [norm_eq_dualNormSup]
      exact h u hu

/-- Inf-sup stability with `γ > 0` implies that `B` is injective and boundedly invertible on its
range, with `‖u‖ ≤ γ⁻¹ ‖B u‖` for all `u`. -/
theorem linear_bounded_invertible_on_range {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] StrongDual ℝ V} {γ : ℝ} (hγ : 0 < γ) (hinf : IsInfSupStable B γ) :
    Function.Injective B ∧ ∀ u : U, ‖u‖ ≤ γ⁻¹ * ‖B u‖ := by
  have hbound : ∀ u : U, ‖u‖ ≤ γ⁻¹ * ‖B u‖ := fun u => by
    have h1 : γ * ‖u‖ ≤ ‖B u‖ := (isInfSupStable_iff B γ).mp hinf u
    calc
      ‖u‖ = γ⁻¹ * (γ * ‖u‖) := by rw [inv_mul_cancel_left₀ (ne_of_gt hγ)]
      _ ≤ γ⁻¹ * ‖B u‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hγ))
  refine ⟨?_, hbound⟩
  intro u₁ u₂ heq
  have hsub : B (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
  have h0 : ‖u₁ - u₂‖ ≤ 0 := by
    simpa [hsub] using hbound (u₁ - u₂)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- If `B` is inf-sup stable with `γ > 0` and surjective, then `linearResidual B f u* = 0` has a
unique solution `u* ∈ U` for every `f ∈ V*`. -/
theorem linear_existsUnique_of_surjective {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] StrongDual ℝ V} {γ : ℝ} (hγ : 0 < γ) (hinf : IsInfSupStable B γ)
    (hsurj : Function.Surjective B) (f : StrongDual ℝ V) :
    ∃! uStar : U, linearResidual B f uStar = 0 := by
  obtain ⟨uStar, huStar⟩ := hsurj f
  refine ⟨uStar, ?_, ?_⟩
  · simp [linearResidual_apply, huStar]
  · intro u hu
    have hBu : B u = f := sub_eq_zero.mp (by simpa [linearResidual_apply] using hu)
    exact (linear_bounded_invertible_on_range hγ hinf).1 (hBu.trans huStar.symm)

/-- Two-sided linear residual-error equivalence: under bilinear continuity with constant `M > 0`
and inf-sup stability with constant `γ > 0`, any solution `u*` of `linearResidual B f u* = 0`
satisfies `(1 / M) ‖R(u)‖ ≤ ‖u - u*‖ ≤ (1 / γ) ‖R(u)‖` for every `u ∈ U`. -/
theorem linear_residual_error_equiv {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] StrongDual ℝ V} {f : StrongDual ℝ V} {uStar : U} {M γ : ℝ}
    (hM : 0 < M) (hγ : 0 < γ)
    (hcont : IsBilinearContinuous (fun u v => B u v) M)
    (hinf : IsInfSupStable B γ)
    (hsol : linearResidual B f uStar = 0) (u : U) :
    (1 / M) * ‖linearResidual B f u‖ ≤ ‖u - uStar‖ ∧
      ‖u - uStar‖ ≤ (1 / γ) * ‖linearResidual B f u‖ := by
  have hf : B uStar = f := sub_eq_zero.mp (by simpa [linearResidual_apply] using hsol)
  have hres : linearResidual B f u = B (u - uStar) := by
    rw [linearResidual_apply, ← hf, map_sub]
  rw [hres]
  constructor
  · have hup : ‖B (u - uStar)‖ ≤ M * ‖u - uStar‖ :=
      norm_op_le_of_isBilinearContinuous (le_of_lt hM) hcont (u - uStar)
    calc
      (1 / M) * ‖B (u - uStar)‖ ≤ (1 / M) * (M * ‖u - uStar‖) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      _ = ‖u - uStar‖ := by field_simp [ne_of_gt hM]
  · have hlo : γ * ‖u - uStar‖ ≤ ‖B (u - uStar)‖ :=
      (isInfSupStable_iff B γ).mp hinf (u - uStar)
    calc
      ‖u - uStar‖ = (1 / γ) * (γ * ‖u - uStar‖) := by field_simp [ne_of_gt hγ]
      _ ≤ (1 / γ) * ‖B (u - uStar)‖ := mul_le_mul_of_nonneg_left hlo (by positivity)

/-! ### Section 3.1.1 & Appendix C: Nonlinear residual-error equivalence -/

/-- Taylor remainder estimate along a line segment: if `R` is Gâteaux differentiable on
`ball u* r₀` and its Gâteaux derivative satisfies `‖DR(u) - DR(u*)‖ ≤ L ‖u - u*‖` on the ball,
then `‖R u - R u* - DR(u*)(u - u*)‖ ≤ L ‖u - u*‖²` for every `u ∈ ball u* r₀`. -/
theorem nonlinear_taylor_remainder_le {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : U → StrongDual ℝ V} {uStar : U} {r₀ L : ℝ}
    (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdiff : ∀ u ∈ Metric.ball uStar r₀, GateauxDifferentiableAt ℝ R u)
    (hlip : ∀ u ∈ Metric.ball uStar r₀,
      ‖gateauxDeriv ℝ R u - gateauxDeriv ℝ R uStar‖ ≤ L * ‖u - uStar‖)
    {u : U} (hu : u ∈ Metric.ball uStar r₀) :
    ‖R u - R uStar - gateauxDeriv ℝ R uStar (u - uStar)‖ ≤ L * ‖u - uStar‖ ^ 2 := by
  have hconv : Convex ℝ (Metric.ball uStar r₀) := convex_ball uStar r₀
  have huStar : uStar ∈ Metric.ball uStar r₀ := Metric.mem_ball_self hr₀
  have hseg_sub : segment ℝ uStar u ⊆ Metric.ball uStar r₀ := hconv.segment_subset huStar hu
  have hmv := hconv.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_sub_le
    (f := R) (f' := gateauxDeriv ℝ R) (M := gateauxDeriv ℝ R uStar)
    (C := L * ‖u - uStar‖) huStar hu
    (fun z hz => (hdiff z (hseg_sub hz)).hasGateauxDerivAt.hasGateauxDerivWithinAt _)
    (fun z hz => by
      have hz_mem : z ∈ Metric.ball uStar r₀ := hseg_sub hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image' ℝ uStar u).subset hz
      have hnorm_le : ‖uStar + t • (u - uStar) - uStar‖ ≤ ‖u - uStar‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      exact (hlip _ hz_mem).trans (mul_le_mul_of_nonneg_left hnorm_le hL))
  simpa [sq, mul_assoc] using hmv

/-- Local lower bound on the nonlinear residual norm (Appendix C, Lemma 1): for every `ε > 0`,
there exists `δ₁ > 0` such that `(γ / (1 + ε)) ‖u - u*‖ ≤ ‖R u‖` whenever `‖u - u*‖ < δ₁`. -/
theorem nonlinear_residual_lower_bound {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : U → StrongDual ℝ V} {uStar : U} {r₀ γ L ε : ℝ}
    (hr₀ : 0 < r₀) (hγ : 0 < γ) (hL : 0 ≤ L) (hε : 0 < ε)
    (hsol : R uStar = 0)
    (hdiff : ∀ u ∈ Metric.ball uStar r₀, GateauxDifferentiableAt ℝ R u)
    (hcoer : ∀ w : U, γ * ‖w‖ ≤ ‖gateauxDeriv ℝ R uStar w‖)
    (hlip : ∀ u ∈ Metric.ball uStar r₀,
      ‖gateauxDeriv ℝ R u - gateauxDeriv ℝ R uStar‖ ≤ L * ‖u - uStar‖) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ u : U, ‖u - uStar‖ < δ₁ →
      (γ / (1 + ε)) * ‖u - uStar‖ ≤ ‖R u‖ := by
  by_cases hL0 : L = 0
  · refine ⟨r₀, hr₀, fun u hu => ?_⟩
    have hmem : u ∈ Metric.ball uStar r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hrem := nonlinear_taylor_remainder_le hr₀ hL hdiff hlip hmem
    rw [hL0, zero_mul, hsol, sub_zero] at hrem
    have heq : R u = gateauxDeriv ℝ R uStar (u - uStar) :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hrem (norm_nonneg _)))
    rw [heq]
    have hdiv : γ / (1 + ε) ≤ γ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)).trans (hcoer (u - uStar))
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    refine ⟨min r₀ (γ * ε / ((1 + ε) * L)), lt_min hr₀ (by positivity), fun u hu => ?_⟩
    have hu_r₀ : ‖u - uStar‖ < r₀ := lt_of_lt_of_le hu (min_le_left _ _)
    have hu_lip : ‖u - uStar‖ < γ * ε / ((1 + ε) * L) := lt_of_lt_of_le hu (min_le_right _ _)
    have hmem : u ∈ Metric.ball uStar r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu_r₀
    set rem : StrongDual ℝ V := R u - R uStar - gateauxDeriv ℝ R uStar (u - uStar)
    have hrem : ‖rem‖ ≤ L * ‖u - uStar‖ ^ 2 :=
      nonlinear_taylor_remainder_le hr₀ hL hdiff hlip hmem
    have hrem_lin : L * ‖u - uStar‖ ^ 2 ≤ (γ * ε / (1 + ε)) * ‖u - uStar‖ := by
      have h1 : L * ‖u - uStar‖ ≤ γ * ε / (1 + ε) := by
        have hmul : L * ‖u - uStar‖ < L * (γ * ε / ((1 + ε) * L)) :=
          mul_lt_mul_of_pos_left hu_lip hLpos
        have hsimp : L * (γ * ε / ((1 + ε) * L)) = γ * ε / (1 + ε) := by
          field_simp [ne_of_gt hLpos, show (1 + ε : ℝ) ≠ 0 by linarith]
        exact le_of_lt (hmul.trans_eq hsimp)
      calc
        L * ‖u - uStar‖ ^ 2 = (L * ‖u - uStar‖) * ‖u - uStar‖ := by ring
        _ ≤ (γ * ε / (1 + ε)) * ‖u - uStar‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hsplit : gateauxDeriv ℝ R uStar (u - uStar) = R u - rem := by
      simp [rem, hsol]
    have htri : ‖gateauxDeriv ℝ R uStar (u - uStar)‖ - ‖rem‖ ≤ ‖R u‖ := by
      have hle : ‖gateauxDeriv ℝ R uStar (u - uStar)‖ ≤ ‖R u‖ + ‖rem‖ := by
        rw [hsplit]
        exact norm_sub_le (R u) rem
      linarith
    have hcoer_u : γ * ‖u - uStar‖ ≤ ‖gateauxDeriv ℝ R uStar (u - uStar)‖ := hcoer (u - uStar)
    have hcomb : (γ / (1 + ε)) * ‖u - uStar‖ =
        γ * ‖u - uStar‖ - (γ * ε / (1 + ε)) * ‖u - uStar‖ := by
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
      ring
    linarith [hrem.trans hrem_lin]

/-- Local upper bound on the nonlinear residual norm (Appendix C, Lemma 2): for every `0 < ε < 1`,
there exists `δ₂ > 0` such that `‖R u‖ ≤ (M / (1 - ε)) ‖u - u*‖` whenever `‖u - u*‖ < δ₂`. -/
theorem nonlinear_residual_upper_bound {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : U → StrongDual ℝ V} {uStar : U} {r₀ M L ε : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hL : 0 ≤ L) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hsol : R uStar = 0)
    (hdiff : ∀ u ∈ Metric.ball uStar r₀, GateauxDifferentiableAt ℝ R u)
    (hbd : ‖gateauxDeriv ℝ R uStar‖ ≤ M)
    (hlip : ∀ u ∈ Metric.ball uStar r₀,
      ‖gateauxDeriv ℝ R u - gateauxDeriv ℝ R uStar‖ ≤ L * ‖u - uStar‖) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ u : U, ‖u - uStar‖ < δ₂ →
      ‖R u‖ ≤ (M / (1 - ε)) * ‖u - uStar‖ := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε₁
  by_cases hL0 : L = 0
  · refine ⟨r₀, hr₀, fun u hu => ?_⟩
    have hmem : u ∈ Metric.ball uStar r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hrem := nonlinear_taylor_remainder_le hr₀ hL hdiff hlip hmem
    rw [hL0, zero_mul, hsol, sub_zero] at hrem
    have heq : R u = gateauxDeriv ℝ R uStar (u - uStar) :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hrem (norm_nonneg _)))
    rw [heq]
    have hlin : ‖gateauxDeriv ℝ R uStar (u - uStar)‖ ≤ M * ‖u - uStar‖ :=
      ((gateauxDeriv ℝ R uStar).le_opNorm (u - uStar)).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    have hMle : M ≤ M / (1 - ε) := by
      rw [le_div_iff₀ h1m]
      nlinarith
    exact hlin.trans (mul_le_mul_of_nonneg_right hMle (norm_nonneg _))
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    refine ⟨min r₀ (M * ε / ((1 - ε) * L)), lt_min hr₀ (by positivity), fun u hu => ?_⟩
    have hu_r₀ : ‖u - uStar‖ < r₀ := lt_of_lt_of_le hu (min_le_left _ _)
    have hu_lip : ‖u - uStar‖ < M * ε / ((1 - ε) * L) := lt_of_lt_of_le hu (min_le_right _ _)
    have hmem : u ∈ Metric.ball uStar r₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu_r₀
    set rem : StrongDual ℝ V := R u - R uStar - gateauxDeriv ℝ R uStar (u - uStar)
    have hrem : ‖rem‖ ≤ L * ‖u - uStar‖ ^ 2 :=
      nonlinear_taylor_remainder_le hr₀ hL hdiff hlip hmem
    have hrem_lin : L * ‖u - uStar‖ ^ 2 ≤ (M * ε / (1 - ε)) * ‖u - uStar‖ := by
      have h1 : L * ‖u - uStar‖ ≤ M * ε / (1 - ε) := by
        have hmul : L * ‖u - uStar‖ < L * (M * ε / ((1 - ε) * L)) :=
          mul_lt_mul_of_pos_left hu_lip hLpos
        have hsimp : L * (M * ε / ((1 - ε) * L)) = M * ε / (1 - ε) := by
          field_simp [ne_of_gt hLpos, ne_of_gt h1m]
        exact le_of_lt (hmul.trans_eq hsimp)
      calc
        L * ‖u - uStar‖ ^ 2 = (L * ‖u - uStar‖) * ‖u - uStar‖ := by ring
        _ ≤ (M * ε / (1 - ε)) * ‖u - uStar‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hsplit : R u = gateauxDeriv ℝ R uStar (u - uStar) + rem := by
      simp [rem, hsol]
    have hlin : ‖gateauxDeriv ℝ R uStar (u - uStar)‖ ≤ M * ‖u - uStar‖ :=
      ((gateauxDeriv ℝ R uStar).le_opNorm (u - uStar)).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    have htri : ‖R u‖ ≤ ‖gateauxDeriv ℝ R uStar (u - uStar)‖ + ‖rem‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hcomb : M * ‖u - uStar‖ + (M * ε / (1 - ε)) * ‖u - uStar‖ =
        (M / (1 - ε)) * ‖u - uStar‖ := by
      field_simp [ne_of_gt h1m]
      ring
    linarith [hrem.trans hrem_lin]

/-- Local two-sided residual-error equivalence for nonlinear operators (Proposition 3.1):
if `R u* = 0`, `R` is Gâteaux differentiable on `ball u* r₀`, `DR(u*)` is bounded below by
`γ > 0` and above by `M > 0`, and `DR` is Lipschitz on `ball u* r₀`, then for every `0 < ε < 1`
there exists `δ > 0` such that `((1 - ε) / M) ‖R u‖ ≤ ‖u - u*‖ ≤ ((1 + ε) / γ) ‖R u‖`
whenever `‖u - u*‖ < δ`. -/
theorem propNonlinearEstimate {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : U → StrongDual ℝ V} {uStar : U} {r₀ γ M ε : ℝ} {L : ℝ≥0}
    (hr₀ : 0 < r₀) (hγ : 0 < γ) (hM : 0 < M) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hsol : R uStar = 0)
    (hdiff : ∀ u ∈ Metric.ball uStar r₀, GateauxDifferentiableAt ℝ R u)
    (hcoer : ∀ w : U, γ * ‖w‖ ≤ ‖gateauxDeriv ℝ R uStar w‖)
    (hbd : ‖gateauxDeriv ℝ R uStar‖ ≤ M)
    (hlip : LipschitzOnWith L (gateauxDeriv ℝ R) (Metric.ball uStar r₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : U, ‖u - uStar‖ < δ →
      ((1 - ε) / M) * ‖R u‖ ≤ ‖u - uStar‖ ∧ ‖u - uStar‖ ≤ ((1 + ε) / γ) * ‖R u‖ := by
  have hlip_pt : ∀ u ∈ Metric.ball uStar r₀,
      ‖gateauxDeriv ℝ R u - gateauxDeriv ℝ R uStar‖ ≤ (L : ℝ) * ‖u - uStar‖ := by
    intro u hu
    have h := hlip.dist_le_mul u hu uStar (Metric.mem_ball_self hr₀)
    simpa [dist_eq_norm] using h
  obtain ⟨δ₁, hδ₁, hlo⟩ :=
    nonlinear_residual_lower_bound hr₀ hγ L.coe_nonneg hε₀ hsol hdiff hcoer hlip_pt
  obtain ⟨δ₂, hδ₂, hup⟩ :=
    nonlinear_residual_upper_bound hr₀ hM L.coe_nonneg hε₀ hε₁ hsol hdiff hbd hlip_pt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => ?_⟩
  have hlo_u := hlo u (lt_of_lt_of_le hu (min_le_left _ _))
  have hup_u := hup u (lt_of_lt_of_le hu (min_le_right _ _))
  have h1m : 0 < 1 - ε := sub_pos.mpr hε₁
  have h1p : 0 < 1 + ε := by linarith
  constructor
  · calc
      ((1 - ε) / M) * ‖R u‖ ≤ ((1 - ε) / M) * ((M / (1 - ε)) * ‖u - uStar‖) :=
        mul_le_mul_of_nonneg_left hup_u (by positivity)
      _ = ‖u - uStar‖ := by field_simp [ne_of_gt hM, ne_of_gt h1m]
  · calc
      ‖u - uStar‖ = ((1 + ε) / γ) * ((γ / (1 + ε)) * ‖u - uStar‖) := by
        field_simp [ne_of_gt hγ, ne_of_gt h1p]
      _ ≤ ((1 + ε) / γ) * ‖R u‖ := mul_le_mul_of_nonneg_left hlo_u (by positivity)

/-- Companion to `propNonlinearEstimate` on a nontrivial space `U`, setting the upper constant
automatically to `M = ‖gateauxDeriv ℝ R u*‖` (which is positive by coercivity). -/
theorem propNonlinearEstimate_opNorm {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Nontrivial U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : U → StrongDual ℝ V} {uStar : U} {r₀ γ ε : ℝ} {L : ℝ≥0}
    (hr₀ : 0 < r₀) (hγ : 0 < γ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hsol : R uStar = 0)
    (hdiff : ∀ u ∈ Metric.ball uStar r₀, GateauxDifferentiableAt ℝ R u)
    (hcoer : ∀ w : U, γ * ‖w‖ ≤ ‖gateauxDeriv ℝ R uStar w‖)
    (hlip : LipschitzOnWith L (gateauxDeriv ℝ R) (Metric.ball uStar r₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : U, ‖u - uStar‖ < δ →
      ((1 - ε) / ‖gateauxDeriv ℝ R uStar‖) * ‖R u‖ ≤ ‖u - uStar‖ ∧
        ‖u - uStar‖ ≤ ((1 + ε) / γ) * ‖R u‖ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : U)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hM_pos : 0 < ‖gateauxDeriv ℝ R uStar‖ := by
    have h1 : γ * ‖w‖ ≤ ‖gateauxDeriv ℝ R uStar‖ * ‖w‖ :=
      (hcoer w).trans ((gateauxDeriv ℝ R uStar).le_opNorm w)
    have h2 : γ ≤ ‖gateauxDeriv ℝ R uStar‖ := le_of_mul_le_mul_right h1 hw_pos
    exact lt_of_lt_of_le hγ h2
  exact propNonlinearEstimate hr₀ hγ hM_pos hε₀ hε₁ hsol hdiff hcoer le_rfl hlip

/-- The Gâteaux derivative of the affine linear residual `u ↦ B u - f` is `B` at every point. -/
theorem gateauxDeriv_linearResidual {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    gateauxDeriv ℝ (linearResidual B f) u = B := by
  have hfun : linearResidual B f = fun y => B y - f := funext (linearResidual_apply B f)
  rw [hfun]
  have h : HasGateauxDerivAt (fun y => B y - f) (B - 0) u :=
    (B.hasGateauxDerivAt (x := u)).sub (hasGateauxDerivAt_const f u)
  simpa using h.gateauxDeriv

/-- Global specialization of Proposition 3.1 for an affine residual `R u = B u - f`: the estimate
holds globally (`δ = +∞`, i.e., for all `u : U`). -/
theorem propNonlinearEstimate_global_of_affine {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] StrongDual ℝ V} {f : StrongDual ℝ V} {uStar : U} {M γ ε : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hε₀ : 0 ≤ ε)
    (hcont : IsBilinearContinuous (fun u v => B u v) M)
    (hinf : IsInfSupStable B γ)
    (hsol : linearResidual B f uStar = 0) (u : U) :
    ((1 - ε) / M) * ‖linearResidual B f u‖ ≤ ‖u - uStar‖ ∧
      ‖u - uStar‖ ≤ ((1 + ε) / γ) * ‖linearResidual B f u‖ := by
  obtain ⟨hlo, hup⟩ := linear_residual_error_equiv hM hγ hcont hinf hsol u
  constructor
  · have h1 : (1 - ε) / M ≤ 1 / M := div_le_div_of_nonneg_right (by linarith) (le_of_lt hM)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans hlo
  · have h2 : 1 / γ ≤ (1 + ε) / γ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hγ)
    exact hup.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

private noncomputable def nonlinearWitnessMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₀ : H) (u : H) : StrongDual ℝ H :=
  InnerProductSpace.toDualMap ℝ H (u + (⟪e₀, u⟫_ℝ ^ 2) • e₀)

private noncomputable def nonlinearWitnessDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₀ : H) (u : H) : H →L[ℝ] StrongDual ℝ H :=
  (InnerProductSpace.toDualMap ℝ H).toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ H +
      ((2 * ⟪e₀, u⟫_ℝ) • (InnerProductSpace.toDualMap ℝ H e₀)).smulRight e₀)

private theorem nonlinearWitnessDeriv_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₀ u w : H) :
    nonlinearWitnessDeriv e₀ u w =
      InnerProductSpace.toDualMap ℝ H (w + (2 * ⟪e₀, u⟫_ℝ * ⟪e₀, w⟫_ℝ) • e₀) := by
  simp only [nonlinearWitnessDeriv, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDualMap_apply_apply, mul_assoc]

private theorem hasGateauxDerivAt_nonlinearWitness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₀ u : H) :
    HasGateauxDerivAt (nonlinearWitnessMap e₀) (nonlinearWitnessDeriv e₀ u) u := by
  have hbase : HasGateauxDerivAt (fun z : H => z + (⟪e₀, z⟫_ℝ ^ 2) • e₀)
      (ContinuousLinearMap.id ℝ H +
        ((2 * ⟪e₀, u⟫_ℝ) • (InnerProductSpace.toDualMap ℝ H e₀)).smulRight e₀) u := by
    rw [hasGateauxDerivAt_iff]
    intro w
    have hline : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    have hinner : HasDerivAt (fun t : ℝ => ⟪e₀, u + t • w⟫_ℝ) ⟪e₀, w⟫_ℝ 0 := by
      have hfun : (fun t : ℝ => ⟪e₀, u + t • w⟫_ℝ) =
          fun t : ℝ => ⟪e₀, u⟫_ℝ + t * ⟪e₀, w⟫_ℝ := by
        ext t
        rw [inner_add_right, inner_smul_right]
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪e₀, w⟫_ℝ).const_add ⟪e₀, u⟫_ℝ
    have hsq : HasDerivAt (fun t : ℝ => ⟪e₀, u + t • w⟫_ℝ ^ 2)
        (2 * ⟪e₀, u⟫_ℝ * ⟪e₀, w⟫_ℝ) 0 := by
      have h := hinner.mul hinner
      have hfun : (fun t : ℝ => ⟪e₀, u + t • w⟫_ℝ ^ 2) =
          fun t : ℝ => ⟪e₀, u + t • w⟫_ℝ * ⟪e₀, u + t • w⟫_ℝ := by
        ext t; exact sq _
      rw [hfun]
      convert h using 1
      simp only [zero_smul, add_zero]
      ring
    have hvec : HasDerivAt (fun t : ℝ => (u + t • w) + (⟪e₀, u + t • w⟫_ℝ ^ 2) • e₀)
        (w + (2 * ⟪e₀, u⟫_ℝ * ⟪e₀, w⟫_ℝ) • e₀) 0 :=
      hline.add (hsq.smul_const e₀)
    have hder : (ContinuousLinearMap.id ℝ H +
        ((2 * ⟪e₀, u⟫_ℝ) • (InnerProductSpace.toDualMap ℝ H e₀)).smulRight e₀) w =
        w + (2 * ⟪e₀, u⟫_ℝ * ⟪e₀, w⟫_ℝ) • e₀ := by
      simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDualMap_apply_apply, mul_assoc]
    rw [hder]
    exact hvec
  let T : H →L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDualMap ℝ H).toContinuousLinearMap
  exact ContinuousLinearMap.comp_hasGateauxDerivAt T hbase

/-- Non-vacuity of `propNonlinearEstimate` on the infinite-dimensional Hilbert space `ℓ²(ℕ, ℝ)`:
there exists a genuinely nonlinear (non-additive) residual operator `R : ℓ²(ℕ, ℝ) → (ℓ²(ℕ, ℝ))*`
satisfying all hypotheses of `propNonlinearEstimate` at `u* = 0` with `r₀ = γ = M = 1` and
Lipschitz constant `L = 2`. -/
theorem propNonlinearEstimate_nonvacuous :
    let H := lp (fun _ : ℕ => ℝ) 2
    ∃ R : H → StrongDual ℝ H,
      R 0 = 0 ∧
      (¬ ∀ u v : H, R (u + v) = R u + R v) ∧
      (∀ u ∈ Metric.ball (0 : H) 1, GateauxDifferentiableAt ℝ R u) ∧
      (∀ w : H, (1 : ℝ) * ‖w‖ ≤ ‖gateauxDeriv ℝ R 0 w‖) ∧
      ‖gateauxDeriv ℝ R 0‖ ≤ (1 : ℝ) ∧
      LipschitzOnWith (2 : ℝ≥0) (gateauxDeriv ℝ R) (Metric.ball (0 : H) 1) := by
  intro H
  let e₀ : H := lp.single 2 (0 : ℕ) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [show e₀ = lp.single 2 (0 : ℕ) (1 : ℝ) from rfl,
      lp.norm_single (E := fun _ : ℕ => ℝ) (by norm_num : (0 : ENNReal) < 2) (0 : ℕ) (1 : ℝ),
      norm_one]
  refine ⟨nonlinearWitnessMap e₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nonlinearWitnessMap]
  · intro hadd
    have h1 := hadd e₀ (-e₀)
    have hlhs : nonlinearWitnessMap e₀ (e₀ + -e₀) = 0 := by
      simp [nonlinearWitnessMap]
    have hpos : nonlinearWitnessMap e₀ e₀ = InnerProductSpace.toDualMap ℝ H ((2 : ℝ) • e₀) := by
      simp [nonlinearWitnessMap, he₀, two_smul]
    have hneg : nonlinearWitnessMap e₀ (-e₀) = 0 := by
      simp [nonlinearWitnessMap, inner_neg_right, he₀]
    rw [hlhs, hpos, hneg, add_zero] at h1
    have hzero : (2 : ℝ) • e₀ = 0 :=
      (InnerProductSpace.toDualMap ℝ H).injective (by rw [← h1, map_zero])
    have hnorm := congrArg norm hzero
    simp [norm_smul, he₀] at hnorm
  · intro u _
    exact (hasGateauxDerivAt_nonlinearWitness e₀ u).gateauxDifferentiableAt
  · intro w
    rw [(hasGateauxDerivAt_nonlinearWitness e₀ 0).gateauxDeriv, nonlinearWitnessDeriv_apply]
    simp only [inner_zero_right, mul_zero, zero_mul, zero_smul, add_zero,
      LinearIsometry.norm_map, one_mul, le_refl]
  · rw [(hasGateauxDerivAt_nonlinearWitness e₀ 0).gateauxDeriv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [nonlinearWitnessDeriv_apply]
    simp only [inner_zero_right, mul_zero, zero_mul, zero_smul, add_zero,
      LinearIsometry.norm_map, one_mul, le_refl]
  · refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    rw [(hasGateauxDerivAt_nonlinearWitness e₀ u).gateauxDeriv,
      (hasGateauxDerivAt_nonlinearWitness e₀ v).gateauxDeriv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have happly : (nonlinearWitnessDeriv e₀ u - nonlinearWitnessDeriv e₀ v) w =
        InnerProductSpace.toDualMap ℝ H ((2 * ⟪e₀, u - v⟫_ℝ * ⟪e₀, w⟫_ℝ) • e₀) := by
      rw [FunLike.coe_sub, Pi.sub_apply, nonlinearWitnessDeriv_apply,
        nonlinearWitnessDeriv_apply, ← map_sub]
      congr 1
      rw [inner_sub_right]
      module
    rw [happly, LinearIsometry.norm_map, norm_smul, he₀, mul_one, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs1 : |⟪e₀, u - v⟫_ℝ| ≤ ‖u - v‖ := by
      simpa [he₀] using abs_real_inner_le_norm e₀ (u - v)
    have hcs2 : |⟪e₀, w⟫_ℝ| ≤ ‖w‖ := by
      simpa [he₀] using abs_real_inner_le_norm e₀ w
    calc
      2 * |⟪e₀, u - v⟫_ℝ| * |⟪e₀, w⟫_ℝ| ≤ 2 * ‖u - v‖ * ‖w‖ := by
        gcongr
      _ = ((2 : ℝ≥0) : ℝ) * ‖u - v‖ * ‖w‖ := by norm_num

/-- Concrete infinite-dimensional nonlinear witness directly instantiating Appendix C Lemmas 1–2
(`nonlinear_residual_lower_bound` and `nonlinear_residual_upper_bound`) at `ε = 1 / 2` on
`ℓ²(ℕ, ℝ)`. -/
theorem nonlinear_residual_bounds_witness :
    let H := lp (fun _ : ℕ => ℝ) 2
    ∃ (R : H → StrongDual ℝ H) (δ₁ δ₂ : ℝ),
      R 0 = 0 ∧
      (¬ ∀ u v : H, R (u + v) = R u + R v) ∧
      0 < δ₁ ∧ 0 < δ₂ ∧
      (∀ u : H, ‖u‖ < δ₁ → (2 / 3 : ℝ) * ‖u‖ ≤ ‖R u‖) ∧
      (∀ u : H, ‖u‖ < δ₂ → ‖R u‖ ≤ 2 * ‖u‖) := by
  intro H
  obtain ⟨R, hsol, hnonlin, hdiff, hcoer, hbd, hlip⟩ := propNonlinearEstimate_nonvacuous
  have hlip_pt : ∀ u ∈ Metric.ball (0 : H) 1,
      ‖gateauxDeriv ℝ R u - gateauxDeriv ℝ R 0‖ ≤ (2 : ℝ) * ‖u - 0‖ := by
    intro u hu
    have h := hlip.dist_le_mul u hu 0 (Metric.mem_ball_self zero_lt_one)
    simpa [dist_eq_norm] using h
  obtain ⟨δ₁, hδ₁, hlo⟩ :=
    nonlinear_residual_lower_bound (r₀ := 1) (γ := 1) (L := 2) (ε := 1 / 2)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) hsol hdiff hcoer hlip_pt
  obtain ⟨δ₂, hδ₂, hup⟩ :=
    nonlinear_residual_upper_bound (r₀ := 1) (M := 1) (L := 2) (ε := 1 / 2)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) hsol hdiff hbd hlip_pt
  refine ⟨R, δ₁, δ₂, hsol, hnonlin, hδ₁, hδ₂, ?_, ?_⟩
  · intro u hu
    have h := hlo u (by simpa using hu)
    rw [sub_zero] at h
    norm_num at h
    linarith
  · intro u hu
    have h := hup u (by simpa using hu)
    rw [sub_zero] at h
    norm_num at h
    linarith

/-! ### Section 3.2: Dual norm via generalized Parseval series -/

/-- Generalized Parseval series for the squared dual norm (Proposition 3.2): if `(φ_k)` is a
countable orthogonal basis of a real Hilbert space `V` with `λ_k = ‖φ_k‖²`, then
`∑_k λ_k⁻¹ f(φ_k)²` converges to `‖f‖²` for every `f ∈ V*`. -/
theorem propDualNormSeries_hasSum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (φ : ℕ → V) (h_ne : ∀ k : ℕ, φ k ≠ 0)
    (h_orth : Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0)
    (h_span : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤)
    (f : StrongDual ℝ V) :
    HasSum (fun k : ℕ => (‖φ k‖ ^ 2)⁻¹ * (f (φ k)) ^ 2) (‖f‖ ^ 2) := by
  let eFun : ℕ → V := fun k => (‖φ k‖⁻¹) • φ k
  have he_orth : Orthonormal ℝ eFun := by
    rw [orthonormal_iff_ite]
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have hpos : 0 < ‖φ j‖ := norm_pos_iff.mpr (h_ne j)
      simp only [eFun, ↓reduceIte, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hpos]
    · simp only [eFun, hjk, ↓reduceIte, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h_orth hjk, mul_zero]
  have he_span : ⊤ ≤ (Submodule.span ℝ (Set.range eFun)).topologicalClosure := by
    rw [← h_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro v ⟨k, rfl⟩
    have hk : ‖φ k‖ ≠ 0 := norm_ne_zero_iff.mpr (h_ne k)
    have hmem : eFun k ∈ Submodule.span ℝ (Set.range eFun) :=
      Submodule.subset_span ⟨k, rfl⟩
    have heq : φ k = ‖φ k‖ • eFun k := by
      simp [eFun, smul_smul, mul_inv_cancel₀ hk]
    rw [heq]
    exact Submodule.smul_mem _ _ hmem
  let b : HilbertBasis ℕ ℝ V := HilbertBasis.mk he_orth he_span
  let u_f : V := (InnerProductSpace.toDual ℝ V).symm f
  have hsum := b.hasSum_inner_mul_inner u_f u_f
  have hnorm : ⟪u_f, u_f⟫_ℝ = ‖f‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    have hu : ‖u_f‖ = ‖f‖ := by
      simp [u_f]
    rw [hu]
  rw [hnorm] at hsum
  refine hsum.congr_fun fun k => ?_
  have hbk : b k = eFun k := congrFun (HilbertBasis.coe_mk he_orth he_span) k
  have hinner : ⟪u_f, eFun k⟫_ℝ = ‖φ k‖⁻¹ * f (φ k) := by
    have h1 : ⟪u_f, eFun k⟫_ℝ = f (eFun k) := by
      simp [u_f]
    rw [h1, show eFun k = ‖φ k‖⁻¹ • φ k from rfl, map_smul, smul_eq_mul]
  rw [hbk, real_inner_comm u_f (eFun k), hinner]
  ring

/-- Dual norm series representation (Proposition 3.2, eq. (14)): for any countable orthogonal
basis `(φ_k)` of a real Hilbert space `V` with `λ_k = ‖φ_k‖²` and any `f ∈ V*`,
`‖f‖ = √(∑' k, λ_k⁻¹ f(φ_k)²)`. -/
theorem propDualNormSeries {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (φ : ℕ → V) (h_ne : ∀ k : ℕ, φ k ≠ 0)
    (h_orth : Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0)
    (h_span : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤)
    (f : StrongDual ℝ V) :
    ‖f‖ = Real.sqrt (∑' k : ℕ, (‖φ k‖ ^ 2)⁻¹ * (f (φ k)) ^ 2) := by
  rw [(propDualNormSeries_hasSum φ h_ne h_orth h_span f).tsum_eq,
    Real.sqrt_sq (norm_nonneg f)]

/-- Concrete infinite-dimensional witness for Proposition 3.2 (`propDualNormSeries` and
`propDualNormSeries_hasSum`) on `ℓ²(ℕ, ℝ)` with an orthogonal, non-orthonormal basis `φ`
satisfying `‖φ k‖ = k + 1` and a functional `f` of dual norm `5`. -/
theorem propDualNormSeries_witness :
    let H := lp (fun _ : ℕ => ℝ) 2
    ∃ (φ : ℕ → H) (f : StrongDual ℝ H),
      (∀ k : ℕ, ‖φ k‖ = (k : ℝ) + 1) ∧
      (Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0) ∧
      (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ ∧
      ‖f‖ = 5 ∧
      f (φ 0) = 3 ∧
      f (φ 1) = 8 ∧
      (∀ k : ℕ, 2 ≤ k → f (φ k) = 0) ∧
      HasSum (fun k : ℕ => (‖φ k‖ ^ 2)⁻¹ * (f (φ k)) ^ 2) (5 ^ 2) ∧
      ‖f‖ = Real.sqrt (∑' k : ℕ, (‖φ k‖ ^ 2)⁻¹ * (f (φ k)) ^ 2) := by
  intro H
  let e : HilbertBasis ℕ ℝ H := { repr := LinearIsometryEquiv.refl ℝ H }
  let φ : ℕ → H := fun k => ((k : ℝ) + 1) • e k
  have hφ_norm : ∀ k : ℕ, ‖φ k‖ = (k : ℝ) + 1 := fun k => by
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp only [φ, norm_smul, Real.norm_of_nonneg hk, e.orthonormal.1 k, mul_one]
  have hφ_ne : ∀ k : ℕ, φ k ≠ 0 := fun k => by
    rw [← norm_ne_zero_iff, hφ_norm k]
    positivity
  have hφ_orth : Pairwise fun j k => ⟪φ j, φ k⟫_ℝ = 0 := fun j k hjk => by
    simp only [φ, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      e.orthonormal.2 hjk, mul_zero]
  have hφ_span : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← e.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro v ⟨k, rfl⟩
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hmem : φ k ∈ Submodule.span ℝ (Set.range φ) := Submodule.subset_span ⟨k, rfl⟩
    have heq : e k = ((k : ℝ) + 1)⁻¹ • φ k := by
      simp [φ, smul_smul, inv_mul_cancel₀ hk]
    rw [heq]
    exact Submodule.smul_mem _ _ hmem
  let u : H := (3 : ℝ) • e 0 + (4 : ℝ) • e 1
  let f : StrongDual ℝ H := InnerProductSpace.toDualMap ℝ H u
  have he01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 Nat.zero_ne_one
  have he10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 Nat.one_ne_zero
  have he00 : ⟪e 0, e 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow]
  have he11 : ⟪e 1, e 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 1, one_pow]
  have hf_norm : ‖f‖ = 5 := by
    have hfu : ‖f‖ = ‖u‖ := LinearIsometry.norm_map (InnerProductSpace.toDualMap ℝ H) u
    have hu_sq : ‖u‖ ^ 2 = 5 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he00, he01, he10, he11]
      norm_num
    have hu5 : ‖u‖ = 5 := by
      rw [← Real.sqrt_sq (norm_nonneg u), hu_sq, Real.sqrt_sq (by norm_num)]
    rw [hfu, hu5]
  have hf_eval : ∀ k : ℕ, f (φ k) = ((k : ℝ) + 1) * (3 * ⟪e 0, e k⟫_ℝ + 4 * ⟪e 1, e k⟫_ℝ) := by
    intro k
    simp only [f, u, φ, InnerProductSpace.toDualMap_apply_apply, inner_add_left,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hf0 : f (φ 0) = 3 := by
    rw [hf_eval 0, he00, he10]
    norm_num
  have hf1 : f (φ 1) = 8 := by
    rw [hf_eval 1, he01, he11]
    norm_num
  have hf_ge2 : ∀ k : ℕ, 2 ≤ k → f (φ k) = 0 := fun k hk => by
    rw [hf_eval k, e.orthonormal.2 (by omega : (0 : ℕ) ≠ k),
      e.orthonormal.2 (by omega : (1 : ℕ) ≠ k)]
    ring
  have hhasSum := propDualNormSeries_hasSum φ hφ_ne hφ_orth hφ_span f
  have hseries := propDualNormSeries φ hφ_ne hφ_orth hφ_span f
  rw [hf_norm] at hhasSum
  exact ⟨φ, f, hφ_norm, hφ_orth, hφ_span, hf_norm, hf0, hf1, hf_ge2, hhasSum, hseries⟩

end Papers.arxiv_2210_14129
