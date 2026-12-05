module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09709.Kernel

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Concrete Non-Degenerate Witnesses for MSVGD in Arbitrary Dimension

Non-degenerate arbitrary-dimension `d : ℕ` witnesses for `IsMirrorMap` and `IsKernelBounded`:

1. Euclidean quadratic mirror map `isMirrorMap_halfNormSq` on `ℝ^d`.
2. Probability simplex negative-entropy / log-sum-exp mirror map
   `probabilitySimplexSub`, `simplexNegEntropy`, `simplexLogSumExp`,
   `interior_probabilitySimplexSub`, `isMirrorMap_simplexNegEntropy` on `ℝ^d` (`K = 1`).
3. Bounded smooth rational RKHS `isKernelBounded_rationalOuter` (`B₁ = 1, B₂ = 2`) and its
   `1/d`-rescaled version `rescaledRationalFeature`,
   `isKernelBounded_rescaledRationalOuter` (`B₁ = 1, B₂ = 2/d`).

## Main declarations

* `isMirrorMap_halfNormSq`
* `probabilitySimplexSub`, `simplexNegEntropy`, `simplexLogSumExp`,
  `interior_probabilitySimplexSub`, `isMirrorMap_simplexNegEntropy`
* `isKernelBounded_rationalOuter`, `rescaledRationalFeature`,
  `isKernelBounded_rescaledRationalOuter`

## Source correspondence

* Section `\label{sec:prelimi}` and `\label{asp:mirrormap}`
  (`arxiv.tex`):
  `isMirrorMap_halfNormSq`, `probabilitySimplexSub`, `simplexNegEntropy`,
  `simplexLogSumExp`, `isMirrorMap_simplexNegEntropy`.
* Assumption `\label{Al-ker-bound}` and dimension-dependence discussion
  (`arxiv.tex`):
  `isKernelBounded_rationalOuter`, `rescaledRationalFeature`,
  `isKernelBounded_rescaledRationalOuter`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open Set InnerProductSpace
open scoped Gradient BigOperators

section Witnesses

/-- Concrete Euclidean mirror map: `Ω = ℝ^d`, `Ψ(θ) = ‖θ‖² / 2`, `Ψ*(x) = ‖x‖² / 2`, `K = 1`. -/
theorem isMirrorMap_halfNormSq (d : ℕ) :
    IsMirrorMap (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
      (fun θ ↦ ‖θ‖ ^ 2 / 2) (fun x ↦ ‖x‖ ^ 2 / 2) 1 := by
  have hgrad : gradient (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2 / 2) = id := by
    ext θ
    have h := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 θ
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 / 2 * ‖y‖ ^ 2 + 0) =
        fun y ↦ ‖y‖ ^ 2 / 2 := by ext y; ring
    rw [hfun, one_smul] at h; rw [h.gradient]; rfl
  have hsmooth : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2 / 2) :=
    (contDiff_norm_sq ℝ).div_const 2
  have hsc : StrongConvexOn (interior (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) 1
      (fun θ ↦ ‖θ‖ ^ 2 / 2) := by
    rw [interior_univ, strongConvexOn_iff_convex]
    have hzero : (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2 / 2 - 1 / 2 * ‖θ‖ ^ 2) =
        fun _ ↦ 0 := by ext θ; ring
    rw [hzero]; exact convexOn_const 0 convex_univ
  rw [isMirrorMap_iff]
  refine ⟨convex_univ, ?_, zero_lt_one, hsc, hsmooth.contDiffOn, hsmooth,
    fun θ _ ↦ by simp [hgrad], fun x ↦ by simp [interior_univ, hgrad]⟩
  rw [interior_univ]; exact Set.univ_nonempty

/-! ### `d`-dimensional probability simplex mirror map -/

/-- The `d`-dimensional probability sub-simplex `{θ ∈ ℝ^d | (∀ i, 0 ≤ θ_i) ∧ ∑ i, θ_i ≤ 1}`. -/
def probabilitySimplexSub (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i ≤ 1}

theorem probabilitySimplexSub_def (d : ℕ) :
    probabilitySimplexSub d = {θ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i ≤ 1} := by rfl

@[simp, grind =]
theorem mem_probabilitySimplexSub_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ probabilitySimplexSub d ↔ (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i ≤ 1 := by rfl

/-- Negative-entropy potential `Ψ(θ) = ∑ i, θ_i log θ_i + (1 - ∑ i, θ_i) log(1 - ∑ i, θ_i)` on
`probabilitySimplexSub d`. -/
def simplexNegEntropy (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, θ i * Real.log (θ i)) + (1 - ∑ i : Fin d, θ i) * Real.log (1 - ∑ i : Fin d, θ i)

theorem simplexNegEntropy_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    simplexNegEntropy d θ = (∑ i : Fin d, θ i * Real.log (θ i)) +
      (1 - ∑ i : Fin d, θ i) * Real.log (1 - ∑ i : Fin d, θ i) := by rfl

/-- Conjugate log-sum-exp potential `Ψ*(x) = log(1 + ∑ i, exp(x_i))` on `ℝ^d`. -/
def simplexLogSumExp (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + ∑ i : Fin d, Real.exp (x i))

theorem simplexLogSumExp_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexLogSumExp d x = Real.log (1 + ∑ i : Fin d, Real.exp (x i)) := by rfl

/-- The interior of `probabilitySimplexSub d` consists of strictly positive coordinates with sum
strictly less than `1`. -/
theorem interior_probabilitySimplexSub (d : ℕ) :
    interior (probabilitySimplexSub d) = {θ | (∀ i, 0 < θ i) ∧ ∑ i, θ i < 1} := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {θ | (∀ i, 0 < θ i) ∧ ∑ i, θ i < 1}
  have hcoord_cont : ∀ i : Fin d, Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ i) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).continuous
  have hU_open : IsOpen U := by
    have h1 : IsOpen {θ : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < θ i} := by
      rw [show {θ : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < θ i} = ⋂ i : Fin d, {θ | 0 < θ i} by
        ext θ; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcoord_cont i)
    have h2 : IsOpen {θ : EuclideanSpace ℝ (Fin d) | ∑ i, θ i < 1} := by
      have hsum : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∑ i, θ i) := by
        convert (∑ i : Fin d, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).continuous using 1
        ext θ; simp
      exact isOpen_lt hsum continuous_const
    exact h1.inter h2
  refine Set.Subset.antisymm ?_
    (interior_maximal (fun _ hθ ↦ ⟨fun i ↦ (hθ.1 i).le, hθ.2.le⟩) hU_open)
  intro θ hθ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun i ↦ i.elim0, by simp⟩
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hθ
    obtain ⟨ε, hε, hball⟩ := hθ
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have hminus : ∀ i : Fin d, θ - (ε / 2) • e i ∈ probabilitySimplexSub d := fun i ↦ hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        e.orthonormal.1 i, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
    have hcoord : ∀ i : Fin d, 0 < θ i := fun i ↦ by
      have hi := (hminus i).1 i
      have hei : (e i) i = 1 := by simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hei, mul_one] at hi; linarith
    let i₀ : Fin d := ⟨0, hd⟩
    have hplus : θ + (ε / 2) • e i₀ ∈ probabilitySimplexSub d := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        e.orthonormal.1 i₀, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
    have hsum : ∑ j : Fin d, θ j < 1 := by
      have hs := hplus.2
      have hse : ∑ j : Fin d, (ε / 2) * (e i₀) j = ε / 2 := by
        simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hse] at hs
      linarith
    exact ⟨hcoord, hsum⟩

private theorem convexOn_mul_log_sub_half_sq :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ t * Real.log t - 1 / 2 * t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log t - 1 / 2 * t ^ 2
  have hg1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (Real.log t + 1 - t) t := fun t ht ↦
    (Real.hasDerivAt_mul_log ht.1.ne').sub (by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring)
  have hg2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ Real.log u + 1 - u) (t⁻¹ - 1) t :=
    fun t ht ↦ ((Real.hasDerivAt_log ht.1.ne').add_const (1 : ℝ)).fun_sub (hasDerivAt_id' t)
  have hderiv_eq : Set.EqOn (deriv g) (fun u ↦ Real.log u + 1 - u) (Set.Ioo 0 1) :=
    fun t ht ↦ (hg1 t ht).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ioo 0 1)
    (fun t ht ↦ (hg1 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg1 t (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
    ?_ ?_
  · intro t ht; have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using ht
    exact ((hg2 t ht').congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht')
      hderiv_eq)).differentiableAt.differentiableWithinAt
  · intro t ht; have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using ht
    have hd := (hg2 t ht').congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht') hderiv_eq)
    rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv]
    linarith [(one_le_inv₀ ht'.1).mpr ht'.2.le]

private theorem gradient_apply_eq_fderiv_basis {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (gradient f x).ofLp i = fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  have h1 := EuclideanSpace.inner_basisFun_real (ι := Fin d) (gradient f x) i
  have h2 : ⟪gradient f x, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    rw [← toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))]; simp [toDual_gradient]
  exact h1.symm.trans h2

private theorem gradient_simplexNegEntropy {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : (∀ i, 0 < θ i) ∧ ∑ i, θ i < 1) :
    gradient (simplexNegEntropy d) θ =
      WithLp.toLp 2 (fun i ↦ Real.log (θ i / (1 - ∑ j, θ j))) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let c : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j
  set t₀ : ℝ := 1 - ∑ j : Fin d, θ j
  have ht₀ : 0 < t₀ := sub_pos.mpr hθ.2
  have hterm : ∀ j : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * Real.log (y j))
      ((Real.log (θ j) + 1) • c j) θ := fun j ↦ by
    change HasFDerivAt ((fun t : ℝ ↦ t * Real.log t) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
      ((Real.log (θ j) + 1) • c j) θ
    exact (Real.hasDerivAt_mul_log (hθ.1 j).ne').comp_hasFDerivAt θ
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 θ j)
  have hsum_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j, y j * Real.log (y j))
      (∑ j : Fin d, (Real.log (θ j) + 1) • c j) θ :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hsub_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ∑ j, y j)
      (0 - ∑ j : Fin d, c j) θ :=
    (hasFDerivAt_const (1 : ℝ) θ).fun_sub
      (HasFDerivAt.fun_sum fun j _ ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 θ j)
  have hrem_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 - ∑ j, y j) * Real.log (1 - ∑ j, y j))
      ((Real.log t₀ + 1) • (0 - ∑ j : Fin d, c j)) θ := by
    change HasFDerivAt ((fun t : ℝ ↦ t * Real.log t) ∘
      fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ∑ j, y j)
      ((Real.log t₀ + 1) • (0 - ∑ j : Fin d, c j)) θ
    exact (Real.hasDerivAt_mul_log ht₀.ne').comp_hasFDerivAt θ hsub_fd
  have htot : HasFDerivAt (simplexNegEntropy d)
      ((∑ j : Fin d, (Real.log (θ j) + 1) • c j) +
        (Real.log t₀ + 1) • (0 - ∑ j : Fin d, c j)) θ := hsum_fd.fun_add hrem_fd
  apply PiLp.ext; intro i
  rw [PiLp.toLp_apply, gradient_apply_eq_fderiv_basis, htot.fderiv]
  have hce : ∀ j : Fin d, c j (e i) = if j = i then 1 else 0 := fun j ↦ by
    simp [c, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hsum_c : (∑ j : Fin d, c j) (e i) = 1 := by simp [hce]
  have hsum_term : (∑ j : Fin d, (Real.log (θ j) + 1) • c j) (e i) = Real.log (θ i) + 1 := by
    simp [hce]
  simp only [add_apply, smul_apply, zero_sub, smul_eq_mul]
  rw [hsum_term, neg_apply, hsum_c, Real.log_div (hθ.1 i).ne' ht₀.ne']; ring

private theorem gradient_simplexLogSumExp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (simplexLogSumExp d) x =
      WithLp.toLp 2 (fun i ↦ Real.exp (x i) / (1 + ∑ j : Fin d, Real.exp (x j))) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let c : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j
  set Z : ℝ := 1 + ∑ j : Fin d, Real.exp (x j)
  have hZ : 0 < Z := by
    have : 0 ≤ ∑ j : Fin d, Real.exp (x j) := Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (x j)).le
    linarith
  have hexp : ∀ j : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (y j))
      (Real.exp (x j) • c j) x := fun j ↦ by
    change HasFDerivAt (Real.exp ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
      (Real.exp (x j) • c j) x
    exact (Real.hasDerivAt_exp (x j)).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j)
  have hden : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ∑ j, Real.exp (y j))
      (0 + ∑ j : Fin d, Real.exp (x j) • c j) x :=
    (hasFDerivAt_const (1 : ℝ) x).fun_add (HasFDerivAt.fun_sum fun j _ ↦ hexp j)
  have htot : HasFDerivAt (simplexLogSumExp d)
      (Z⁻¹ • (0 + ∑ j : Fin d, Real.exp (x j) • c j)) x := by
    change HasFDerivAt (Real.log ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ∑ j, Real.exp (y j))
      (Z⁻¹ • (0 + ∑ j : Fin d, Real.exp (x j) • c j)) x
    exact (Real.hasDerivAt_log hZ.ne').comp_hasFDerivAt x hden
  apply PiLp.ext; intro i
  rw [PiLp.toLp_apply, gradient_apply_eq_fderiv_basis, htot.fderiv]
  have hce : ∀ j : Fin d, c j (e i) = if j = i then 1 else 0 := fun j ↦ by
    simp [c, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hsum_term : (∑ j : Fin d, Real.exp (x j) • c j) (e i) = Real.exp (x i) := by simp [hce]
  simp only [smul_apply, zero_add, smul_eq_mul]
  rw [hsum_term]; ring

/-- The negative-entropy mirror map `(simplexNegEntropy d, simplexLogSumExp d)` on
`probabilitySimplexSub d` satisfies `IsMirrorMap` with strong convexity constant `K = 1` in every
dimension `d : ℕ`. -/
theorem isMirrorMap_simplexNegEntropy (d : ℕ) :
    IsMirrorMap (probabilitySimplexSub d) (simplexNegEntropy d) (simplexLogSumExp d) 1 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {θ | (∀ i, 0 < θ i) ∧ ∑ i, θ i < 1}
  have hint : interior (probabilitySimplexSub d) = U := interior_probabilitySimplexSub d
  have hconv_Ω : Convex ℝ (probabilitySimplexSub d) := fun θ₁ h₁ θ₂ h₂ a b ha hb _ ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)), by
      calc ∑ i : Fin d, (a • θ₁ + b • θ₂) i
          = a * (∑ i, θ₁ i) + b * (∑ i, θ₂ i) := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha)
            (mul_le_mul_of_nonneg_left h₂.2 hb)
        _ = 1 := by linarith⟩
  have hconv_U : Convex ℝ U := hint ▸ hconv_Ω.interior
  have hnonempty : (interior (probabilitySimplexSub d)).Nonempty := by
    rw [hint]; refine ⟨WithLp.toLp 2 (fun _ ↦ ((d : ℝ) + 1)⁻¹), fun _ ↦ by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (div_lt_one (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr (by linarith)
  have hsc : StrongConvexOn (interior (probabilitySimplexSub d)) 1 (simplexNegEntropy d) := by
    rw [hint, strongConvexOn_iff_convex]
    have hsum_conv : ConvexOn ℝ U (fun θ : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, (θ i * Real.log (θ i) - 1 / 2 * (θ i) ^ 2)) := by
      refine ⟨hconv_U, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ convexOn_mul_log_sub_half_sq.2
        ⟨h₁.1 i, (Finset.single_le_sum (fun j _ ↦ (h₁.1 j).le) (Finset.mem_univ i)).trans_lt h₁.2⟩
        ⟨h₂.1 i, (Finset.single_le_sum (fun j _ ↦ (h₂.1 j).le) (Finset.mem_univ i)).trans_lt h₂.2⟩
        ha hb hab
    have hrem_conv : ConvexOn ℝ U (fun θ ↦ (1 - ∑ i, θ i) * Real.log (1 - ∑ i, θ i)) := by
      refine ⟨hconv_U, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
      have haff : 1 - ∑ i : Fin d, (a • θ₁ + b • θ₂) i =
          a * (1 - ∑ i, θ₁ i) + b * (1 - ∑ i, θ₂ i) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]; linear_combination -(1 : ℝ) * hab
      simpa only [smul_eq_mul, ← haff] using Real.convexOn_mul_log.2
        (sub_pos.mpr h₁.2).le (sub_pos.mpr h₂.2).le ha hb hab
    have hfun : (fun θ : EuclideanSpace ℝ (Fin d) ↦ simplexNegEntropy d θ - 1 / 2 * ‖θ‖ ^ 2) =
        (fun θ : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, (θ i * Real.log (θ i) - 1 / 2 * (θ i) ^ 2)) +
        (fun θ ↦ (1 - ∑ i, θ i) * Real.log (1 - ∑ i, θ i)) := by
      ext θ; simp only [simplexNegEntropy, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Pi.add_apply, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hfun]; exact hsum_conv.add hrem_conv
  have hc_coord : ∀ i : Fin d, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff
  have hΨ_smooth : ContDiffOn ℝ 2 (simplexNegEntropy d) (interior (probabilitySimplexSub d)) := by
    rw [hint]; intro θ hθ
    have hc_sum : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i, y i * Real.log (y i))
        θ := ContDiffAt.sum fun i _ ↦ (hc_coord i).contDiffAt.mul ((hc_coord i).contDiffAt.log
      (hθ.1 i).ne')
    have hsub_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ∑ i, y i) :=
      contDiff_const.sub (ContDiff.sum fun i _ ↦ hc_coord i)
    exact (hc_sum.add (hsub_cd.contDiffAt.mul
      (hsub_cd.contDiffAt.log (sub_pos.mpr hθ.2).ne'))).contDiffWithinAt
  have hΨs_smooth : ContDiff ℝ 2 (simplexLogSumExp d) := by
    refine (contDiff_const.add (ContDiff.sum fun i _ ↦
      (hc_coord i).exp)).log fun x ↦ ?_
    have : 0 ≤ ∑ i : Fin d, Real.exp (x i) := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (x i)).le
    linarith
  rw [isMirrorMap_iff]
  refine ⟨hconv_Ω, hnonempty, zero_lt_one, hsc, hΨ_smooth, hΨs_smooth, ?_, ?_⟩
  · intro θ hθ; rw [hint] at hθ
    set t₀ : ℝ := 1 - ∑ j : Fin d, θ j; have ht₀ : 0 < t₀ := sub_pos.mpr hθ.2
    rw [gradient_simplexNegEntropy hθ, gradient_simplexLogSumExp]
    apply PiLp.ext; intro i
    have hexp_j : ∀ j : Fin d, Real.exp (Real.log (θ j / t₀)) = θ j / t₀ := fun j ↦
      Real.exp_log (div_pos (hθ.1 j) ht₀)
    have hden : 1 + ∑ j : Fin d, Real.exp (Real.log (θ j / t₀)) = 1 / t₀ := by
      simp_rw [hexp_j, ← Finset.sum_div]
      have hnum : t₀ + ∑ j : Fin d, θ j = 1 := sub_add_cancel 1 _
      field_simp [ht₀.ne']; linarith
    dsimp only; rw [hden, hexp_j i]; field_simp [ht₀.ne']
  · intro x
    set Z : ℝ := 1 + ∑ j : Fin d, Real.exp (x j)
    have hZ : 0 < Z := by
      have : 0 ≤ ∑ j : Fin d, Real.exp (x j) := Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (x j)).le
      linarith
    have hmem : gradient (simplexLogSumExp d) x ∈ U := by
      rw [gradient_simplexLogSumExp]
      refine ⟨fun i ↦ div_pos (Real.exp_pos (x i)) hZ, ?_⟩
      simp only [← Finset.sum_div]; exact (div_lt_one hZ).mpr (by linarith)
    refine ⟨hint ▸ hmem, ?_⟩
    rw [gradient_simplexNegEntropy hmem, gradient_simplexLogSumExp]
    apply PiLp.ext; intro i; simp only [← Finset.sum_div]
    have hrem : 1 - (∑ j : Fin d, Real.exp (x j)) / Z = 1 / Z := by
      have hZ_sub : Z - ∑ j : Fin d, Real.exp (x j) = 1 := add_sub_cancel_right 1 _
      field_simp [hZ.ne']; linarith
    rw [hrem, show Real.exp (x i) / Z / (1 / Z) = Real.exp (x i) by field_simp [hZ.ne'],
      Real.log_exp]

/-! ### Rational and rescaled rational RKHS witnesses -/

private theorem isKernelBounded_of_outerKernel {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {B₂ : ℝ} (hB₂ : 0 < B₂)
    (hφ_smooth : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 1) (hφ_le : ∀ θ, |φ θ| ≤ 1)
    (hderiv : ∀ θ (k : Fin d), |fderiv ℝ φ θ (EuclideanSpace.basisFun (Fin d) ℝ k)| ≤ B₂)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsKernelBounded (RKHS.OfKernel (RKHS.outerKernel ℝ φ)) Ω 1 B₂ := by
  let Kmat := RKHS.outerKernel ℝ φ
  let H₀ := RKHS.OfKernel Kmat
  have hscalar : ∀ θ θ' : EuclideanSpace ℝ (Fin d), scalarKernel H₀ θ θ' = φ θ * φ θ' := by
    intro θ θ'
    have hk : RKHS.kernel (RKHS.OfKernel Kmat) = Kmat := RKHS.OfKernel.kernel_ofKernel
    have h1 : scalarKernel H₀ θ θ' = RKHS.kernel H₀ θ θ' 1 := by
      rw [scalarKernel_def, kerFeature_def, RKHS.kerFun_apply]
    rw [h1, hk]; simp [Kmat, RKHS.outerKernel_apply, mul_comm]
  have hker_eq : ∀ θ : EuclideanSpace ℝ (Fin d), kerFeature H₀ θ = φ θ • kerFeature H₀ 0 := by
    intro θ
    have hnorm0 : ‖kerFeature H₀ θ - φ θ • kerFeature H₀ 0‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, ← scalarKernel_eq_inner, ← scalarKernel_eq_inner,
        ← scalarKernel_eq_inner, ← scalarKernel_eq_inner, hscalar, hscalar, hscalar, hscalar, hφ0]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (kerFeature H₀ θ -
      φ θ • kerFeature H₀ 0)]))
  have hker_fun : kerFeature H₀ = fun θ ↦ φ θ • kerFeature H₀ 0 := funext hker_eq
  have hker0_norm : ‖kerFeature H₀ 0‖ ^ 2 = 1 := by
    rw [← scalarKernel_self (H₀ := H₀), hscalar, hφ0, one_mul]
  rw [isKernelBounded_iff]
  refine ⟨zero_lt_one, hB₂, hker_fun ▸ (hφ_smooth.smul contDiff_const).contDiffOn, ?_, ?_⟩
  · intro θ _; rw [hscalar, ← sq]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ_le θ) 2
  · intro θ _ i j
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have hfd : ∀ k : Fin d,
        fderiv ℝ (kerFeature H₀) θ (e k) = (fderiv ℝ φ θ (e k)) • kerFeature H₀ 0 := fun k ↦ by
      have hd : HasFDerivAt (fun y ↦ φ y • kerFeature H₀ 0)
          ((fderiv ℝ φ θ).smulRight (kerFeature H₀ 0)) θ :=
        (hφ_smooth.differentiable one_ne_zero θ).hasFDerivAt.smul_const (kerFeature H₀ 0)
      have hfd' : fderiv ℝ (kerFeature H₀) θ = (fderiv ℝ φ θ).smulRight (kerFeature H₀ 0) :=
        congrArg (fderiv ℝ · θ) hker_fun ▸ hd.fderiv
      rw [hfd']; simp
    rw [hfd i, hfd j, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hker0_norm, mul_one]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul (hderiv θ i) (hderiv θ j) (abs_nonneg _) hB₂.le).trans_eq (sq B₂).symm))

private theorem abs_fderiv_inv_one_add_norm_sq_le {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2)⁻¹) θ
      (EuclideanSpace.basisFun (Fin d) ℝ k)| ≤ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hpos : 0 < 1 + ‖θ‖ ^ 2 := by positivity
  have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ θ) θ := by
    simpa [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_add (1 : ℝ)
  have hd_inv : HasFDerivAt (Inv.inv : ℝ → ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖θ‖ ^ 2) ^ 2)⁻¹)) (1 + ‖θ‖ ^ 2) :=
    hasFDerivAt_inv hpos.ne'
  have hd_comp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖θ‖ ^ 2) ^ 2)⁻¹)).comp
        ((2 : ℝ) • innerSL ℝ θ)) θ := hd_inv.comp θ hd_sq
  rw [hd_comp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, abs_mul]
  have hcs : |⟪θ, e k⟫_ℝ| ≤ ‖θ‖ := by simpa [e.orthonormal.1 k] using abs_real_inner_le_norm θ (e k)
  have hden : 0 < (1 + ‖θ‖ ^ 2) ^ 2 := sq_pos_of_pos hpos
  rw [abs_neg, abs_of_pos (inv_pos.mpr hden), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnum : ‖θ‖ ≤ (1 + ‖θ‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖θ‖ - 1), sq_nonneg (‖θ‖ ^ 2)]
  have hle : 2 * |⟪θ, e k⟫_ℝ| * ((1 + ‖θ‖ ^ 2) ^ 2)⁻¹ ≤
      2 * (1 + ‖θ‖ ^ 2) ^ 2 * ((1 + ‖θ‖ ^ 2) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden.le)
  have hsimp : 2 * (1 + ‖θ‖ ^ 2) ^ 2 * ((1 + ‖θ‖ ^ 2) ^ 2)⁻¹ = 2 := by field_simp [hden.ne']
  linarith

/-- Concrete smooth bounded scalar RKHS witness on `ℝ^d` generated by the rational feature
`φ(θ) = (1 + ‖θ‖²)⁻¹` via `RKHS.OfKernel (RKHS.outerKernel ℝ φ)`. It satisfies `IsKernelBounded`
on every domain `Ω` with `B₁ = 1` and `B₂ = 2`. -/
theorem isKernelBounded_rationalOuter (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsKernelBounded
      (RKHS.OfKernel (RKHS.outerKernel ℝ (fun θ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖θ‖ ^ 2)⁻¹)))
      Ω 1 2 :=
  isKernelBounded_of_outerKernel (by norm_num)
    ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun _ ↦ by positivity) (by simp)
    (fun θ ↦ by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖θ‖]))
    abs_fderiv_inv_one_add_norm_sq_le Ω

/-- Dimension-rescaled rational feature `θ ↦ (1 + ‖d⁻¹ • θ‖²)⁻¹` on `ℝ^d`. -/
def rescaledRationalFeature (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖(d : ℝ)⁻¹ • θ‖ ^ 2)⁻¹

theorem rescaledRationalFeature_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    rescaledRationalFeature d θ = (1 + ‖(d : ℝ)⁻¹ • θ‖ ^ 2)⁻¹ := by rfl

/-- Rescaling the rational feature by `1 / d` for `0 < d` yields a scalar RKHS satisfying
`IsKernelBounded` on every domain `Ω` with `B₁ = 1` and `B₂ = 2 / d`. -/
theorem isKernelBounded_rescaledRationalOuter {d : ℕ} (hd : 0 < d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsKernelBounded
      (RKHS.OfKernel (RKHS.outerKernel ℝ (rescaledRationalFeature d))) Ω 1 (2 / d) := by
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 + ‖y‖ ^ 2)⁻¹
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hφ₀_smooth : ContDiff ℝ 1 φ₀ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun _ ↦ by positivity
  have hcomp : rescaledRationalFeature d = φ₀ ∘ L := by rfl
  refine isKernelBounded_of_outerKernel (by positivity)
    (hcomp ▸ hφ₀_smooth.comp L.contDiff) (by simp [rescaledRationalFeature])
    (fun θ ↦ by
      rw [rescaledRationalFeature, abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖(d : ℝ)⁻¹ • θ‖]))
    (fun θ k ↦ ?_) Ω
  rw [hcomp, fderiv_comp θ (hφ₀_smooth.differentiable one_ne_zero (L θ)) L.differentiableAt,
    L.fderiv, ContinuousLinearMap.comp_apply]
  simp only [L, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hd_pos)]
  calc (d : ℝ)⁻¹ * |fderiv ℝ φ₀ ((d : ℝ)⁻¹ • θ) (EuclideanSpace.basisFun (Fin d) ℝ k)|
      ≤ (d : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left
        (abs_fderiv_inv_one_add_norm_sq_le _ k) (inv_nonneg.mpr hd_pos.le)
    _ = 2 / d := by ring

end Witnesses

end Papers.arxiv_2206_09709

end
