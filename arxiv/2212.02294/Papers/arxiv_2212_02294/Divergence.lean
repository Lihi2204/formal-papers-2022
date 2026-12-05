module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Permenter, "Log-domain interior-point
   methods for convex quadratic programming", arXiv:2212.02294,
   https://arxiv.org/abs/2212.02294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02294.CentralPath
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Star.Real

/-!
# Log-Domain Divergence, Strong Convexity, and Euclidean Norm Bounds

This module formalizes the log-domain divergence and its foundational properties from
Section 2 and Section 3.1
of Frank Permenter, *Log-domain interior-point methods for convex quadratic programming*,
`arXiv:2212.02294` (submitted 2022-12-05):

- `Papers.arxiv_2212_02294.euclNorm`, `Papers.arxiv_2212_02294.divergence`,
  `Papers.arxiv_2212_02294.centeredDivergence`: the Euclidean norm and the log-domain divergence
  $h(u, v) = \langle e^u, e^{-v}\rangle + \langle e^{-u}, e^v\rangle - 2m$ and
  $h_\mu(v) = h(\hat v(\mu), v)$ (Definition 2.3).
- `Papers.arxiv_2212_02294.divergence_comm`, `Papers.arxiv_2212_02294.divergence_nonneg`,
  `Papers.arxiv_2212_02294.divergence_eq_zero_iff`,
  `Papers.arxiv_2212_02294.divergence_eq_sum_cosh`: symmetry, nonnegativity, definiteness, and
  hyperbolic-cosine representation ((a)–(b)).
- `Papers.arxiv_2212_02294.centeredDivergenceGrad`,
  `Papers.arxiv_2212_02294.centeredDivergenceHessian`,
  `Papers.arxiv_2212_02294.hasFDerivAt_centeredDivergence`,
  `Papers.arxiv_2212_02294.hasFDerivAt_centeredDivergenceGrad`,
  `Papers.arxiv_2212_02294.posSemidef_half_centeredDivergenceHessian_sub_one`,
  `Papers.arxiv_2212_02294.strongConvexOn_centeredDivergence`,
  `Papers.arxiv_2212_02294.centeredDivergence_ge_taylor_strongConvex`: gradient, Hessian bound
  $\frac{1}{2}\nabla^2 h_\mu(v) \succeq I$, and $2$-strong convexity of $h_\mu$
  ((c)).
- `Papers.arxiv_2212_02294.quadScaling`, `Papers.arxiv_2212_02294.quadScalingInv`,
  `Papers.arxiv_2212_02294.norm_sq_le_divergence_le_quadScaling`: Euclidean norm bounds
  $\|v_1 - v_2\|_2^2 \le h(v_1, v_2) \le q(\|v_1 - v_2\|_2)$.

All results are proved under standard Lean axioms.

## Formalization Notes

None in these results.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set Filter
open scoped BigOperators Topology

section Divergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Euclidean (`ℓ₂`) norm on `κ → ℝ` via `EuclideanSpace ℝ κ`. -/
noncomputable def euclNorm (v : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

/-- Squared Euclidean (`ℓ₂`) norm on `κ → ℝ`. -/
theorem euclNorm_sq (v : κ → ℝ) : euclNorm v ^ 2 = ∑ i : κ, v i ^ 2 := by
  simp [euclNorm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem euclNorm_nonneg (v : κ → ℝ) : 0 ≤ euclNorm v :=
  norm_nonneg _

theorem piNorm_sq_le_euclNorm_sq (v : κ → ℝ) : ‖v‖ ^ 2 ≤ euclNorm v ^ 2 := by
  rw [euclNorm_sq]
  have h1 : ‖v‖ ≤ Real.sqrt (∑ i : κ, v i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    calc
      ‖v i‖ = Real.sqrt (v i ^ 2) := by rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (∑ j : κ, v j ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
  calc
    ‖v‖ ^ 2 ≤ (Real.sqrt (∑ i : κ, v i ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg v) h1 2
    _ = ∑ i : κ, v i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))

/-- Log-domain divergence `h(u, v) := ⟪e^u, e^{-v}⟫ + ⟪e^{-u}, e^v⟫ - 2m` (Definition 2.3). -/
noncomputable def divergence (u v : κ → ℝ) : ℝ :=
  vecExp u ⬝ᵥ vecExp (-v) + vecExp (-u) ⬝ᵥ vecExp v - 2 * (Fintype.card κ : ℝ)

/-- Centered divergence `h_μ(v) := h(v̂(μ), v)` (Definition 2.3). -/
noncomputable def centeredDivergence
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) : ℝ :=
  divergence (centeredPoint hreg μ) v

theorem centeredDivergence_def
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) :
    centeredDivergence hreg μ v = divergence (centeredPoint hreg μ) v := rfl

theorem divergence_eq_sum_exp (u v : κ → ℝ) :
    divergence u v = ∑ i : κ, (Real.exp (u i - v i) + Real.exp (v i - u i) - 2) := by
  simp only [divergence, dotProduct, vecExp_apply, Pi.neg_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : ∑ i : κ, Real.exp (u i) * Real.exp (-v i) = ∑ i : κ, Real.exp (u i - v i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add, sub_eq_add_neg]
  have h2 : ∑ i : κ, Real.exp (-u i) * Real.exp (v i) = ∑ i : κ, Real.exp (v i - u i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add, add_comm, sub_eq_add_neg]
  rw [h1, h2, ← Finset.sum_add_distrib]
  ring

/-- Lemma 2.1(b) identity:
`h(u, v) = -2m + ∑_i 2 cosh(v_i - u_i)`. -/
theorem divergence_eq_sum_cosh (u v : κ → ℝ) :
    divergence u v = -2 * (Fintype.card κ : ℝ) + ∑ i : κ, 2 * Real.cosh (v i - u i) := by
  rw [divergence_eq_sum_exp]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.cosh_eq]
  have hsum : ∑ i : κ, (Real.exp (u i - v i) + Real.exp (v i - u i)) =
      ∑ i : κ, 2 * ((Real.exp (v i - u i) + Real.exp (-(v i - u i))) / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg : -(v i - u i) = u i - v i := by ring
    rw [hneg]
    ring
  rw [hsum]
  ring

/-- Lemma 2.1(a): symmetry `h(u, v) = h(v, u)`. -/
theorem divergence_comm (u v : κ → ℝ) : divergence u v = divergence v u := by
  simp only [divergence, dotProduct_comm, add_comm]

private lemma exp_add_exp_neg_sub_two_eq_sq (t : ℝ) :
    Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add, add_halves]
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [sq (Real.exp (t / 2) - Real.exp (-(t / 2)))]

private lemma exp_add_exp_neg_sub_two_nonneg (t : ℝ) :
    0 ≤ Real.exp t + Real.exp (-t) - 2 := by
  rw [exp_add_exp_neg_sub_two_eq_sq]
  exact sq_nonneg _

/-- Lemma 2.1(a): nonnegativity `h(u, v) ≥ 0`. -/
theorem divergence_nonneg (u v : κ → ℝ) : 0 ≤ divergence u v := by
  rw [divergence_eq_sum_exp]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hneg : v i - u i = -(u i - v i) := by ring
  rw [hneg]
  exact exp_add_exp_neg_sub_two_nonneg (u i - v i)

/-- Lemma 2.1(b): definiteness `h(u, v) = 0 ↔ u = v`. -/
theorem divergence_eq_zero_iff (u v : κ → ℝ) : divergence u v = 0 ↔ u = v := by
  have hsum_eq : divergence u v =
      ∑ i : κ, (Real.exp (u i - v i) + Real.exp (-(u i - v i)) - 2) := by
    rw [divergence_eq_sum_exp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg : v i - u i = -(u i - v i) := by ring
    rw [hneg]
  rw [hsum_eq, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ exp_add_exp_neg_sub_two_nonneg (u i - v i))]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [exp_add_exp_neg_sub_two_eq_sq, sq_eq_zero_iff, sub_eq_zero, Real.exp_eq_exp] at hi
    linarith
  · rintro rfl i _
    simp only [sub_self, neg_zero, Real.exp_zero]
    norm_num

/-- Gradient of the centered divergence `∇ h_μ(v) = e^{v - v̂(μ)} - e^{v̂(μ) - v}`. -/
noncomputable def centeredDivergenceGrad
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) : κ → ℝ :=
  vecExp (v - centeredPoint hreg μ) - vecExp (centeredPoint hreg μ - v)

/-- Hessian matrix of the centered divergence `∇² h_μ(v) = diag(2 cosh(v_i - v̂(μ)_i))`. -/
noncomputable def centeredDivergenceHessian [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (fun i ↦ 2 * Real.cosh (v i - centeredPoint hreg μ i))

/-- Fréchet derivative of `h_μ` at `v`, given by `dv ↦ ⟪∇ h_μ(v), dv⟫`. -/
theorem hasFDerivAt_centeredDivergence
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) :
    HasFDerivAt (centeredDivergence hreg μ)
      (∑ i : κ, centeredDivergenceGrad hreg μ v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i) v := by
  let u := centeredPoint hreg μ
  have heq : centeredDivergence hreg μ = fun w : κ → ℝ ↦
      ∑ i : κ, (Real.exp (u i - w i) + Real.exp (w i - u i) - 2) := by
    ext w
    exact divergence_eq_sum_exp u w
  rw [heq]
  have h_each (i : κ) : HasFDerivAt
      (fun w : κ → ℝ ↦ Real.exp (u i - w i) + Real.exp (w i - u i) - 2)
      (centeredDivergenceGrad hreg μ v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i) v := by
    let p : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i
    have hp : HasFDerivAt (fun w : κ → ℝ ↦ w i) p v := p.hasFDerivAt
    have h1 : HasFDerivAt (fun w : κ → ℝ ↦ Real.exp (u i - w i))
        (Real.exp (u i - v i) • (-p)) v :=
      (hp.const_sub (u i)).exp
    have h2 : HasFDerivAt (fun w : κ → ℝ ↦ Real.exp (w i - u i))
        (Real.exp (v i - u i) • p) v :=
      (hp.sub_const (u i)).exp
    have h3 := (h1.add h2).sub_const 2
    convert h3 using 1
    ext dv
    simp only [centeredDivergenceGrad, vecExp_apply, Pi.sub_apply, add_apply, smul_apply,
      neg_apply, smul_eq_mul, u]
    ring
  exact HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h_each i

/-- Fréchet derivative of `∇ h_μ` at `v` is the linear map defined by `∇² h_μ(v)`. -/
theorem hasFDerivAt_centeredDivergenceGrad [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) :
    HasFDerivAt (centeredDivergenceGrad hreg μ)
      (Matrix.mulVecLin (centeredDivergenceHessian hreg μ v)).toContinuousLinearMap v := by
  let u := centeredPoint hreg μ
  rw [hasFDerivAt_pi']
  intro i
  let p : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i
  have hp : HasFDerivAt (fun w : κ → ℝ ↦ w i) p v := p.hasFDerivAt
  have h1 : HasFDerivAt (fun w : κ → ℝ ↦ Real.exp (w i - u i))
      (Real.exp (v i - u i) • p) v :=
    (hp.sub_const (u i)).exp
  have h2 : HasFDerivAt (fun w : κ → ℝ ↦ Real.exp (u i - w i))
      (Real.exp (u i - v i) • (-p)) v :=
    (hp.const_sub (u i)).exp
  have h3 : HasFDerivAt (fun w : κ → ℝ ↦ centeredDivergenceGrad hreg μ w i)
      (Real.exp (v i - u i) • p - Real.exp (u i - v i) • (-p)) v := by
    have hfun : (fun w : κ → ℝ ↦ centeredDivergenceGrad hreg μ w i) =
        fun w ↦ Real.exp (w i - u i) - Real.exp (u i - w i) := by
      ext w
      simp [centeredDivergenceGrad, vecExp_apply, u]
    rw [hfun]
    exact h1.sub h2
  convert h3 using 1
  ext dv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, centeredDivergenceHessian,
    Matrix.mulVec_diagonal, sub_apply, smul_apply, neg_apply, smul_eq_mul, Real.cosh_eq, p, u]
  have hneg : -(v i - centeredPoint hreg μ i) = centeredPoint hreg μ i - v i := by ring
  rw [hneg]
  ring

/-- Lemma 2.1(c): `\frac{1}{2} ∇² h_μ(v) ⪰ I` for all `v ∈ ℝ^m`. -/
theorem posSemidef_half_centeredDivergenceHessian_sub_one [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v : κ → ℝ) :
    ((1 / 2 : ℝ) • centeredDivergenceHessian hreg μ v - 1).PosSemidef := by
  have hdiag : (1 / 2 : ℝ) • centeredDivergenceHessian hreg μ v - 1 =
      Matrix.diagonal (fun i ↦ Real.cosh (v i - centeredPoint hreg μ i) - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [centeredDivergenceHessian, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
      ring
    · simp only [centeredDivergenceHessian, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, smul_zero, sub_zero]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  linarith [Real.one_le_cosh (v i - centeredPoint hreg μ i)]

private lemma scalar_strongConvex_bound (s δ : ℝ) :
    (Real.exp s + Real.exp (-s) - 2) + (Real.exp s - Real.exp (-s)) * δ + δ ^ 2 ≤
      Real.exp (s + δ) + Real.exp (-(s + δ)) - 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp t - Real.exp (-t) - 2 * t) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t := by
      have hm : HasDerivAt (fun r : ℝ ↦ r * r) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hsq_eq : (fun r : ℝ ↦ r * r) = fun r : ℝ ↦ r ^ 2 := funext fun r ↦ (sq r).symm
      rw [hsq_eq] at hm
      exact hm.congr_deriv (by ring)
    exact (((h1.add h2).sub_const 2).sub h3).congr_deriv (by ring)
  have hg'_deriv : ∀ t : ℝ,
      HasDerivAt (fun r ↦ Real.exp r - Real.exp (-r) - 2 * r)
        (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t :=
      ((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hmono : Monotone (deriv g) :=
    monotone_of_deriv_nonneg (fun t ↦ (hg'_deriv t).differentiableAt.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun r ↦ (hg_deriv r).deriv)))
      fun t ↦ by
        have : deriv (deriv g) t = Real.exp t + Real.exp (-t) - 2 := by
          have heq : deriv g = fun r ↦ Real.exp r - Real.exp (-r) - 2 * r :=
            funext fun r ↦ (hg_deriv r).deriv
          rw [heq, (hg'_deriv t).deriv]
        rw [this]
        exact exp_add_exp_neg_sub_two_nonneg t
  have hmain : (Real.exp s - Real.exp (-s) - 2 * s) * δ ≤ g (s + δ) - g s := by
    rcases lt_trichotomy δ 0 with hneg | rfl | hpos
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun r ↦ Real.exp r - Real.exp (-r) - 2 * r) (by linarith : s + δ < s)
        (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hg_deriv r)
      have hc_le : deriv g c ≤ deriv g s := hmono hc_mem.2.le
      rw [(hg_deriv s).deriv, (hg_deriv c).deriv] at hc_le
      have hne : s - (s + δ) ≠ 0 := by linarith
      rw [eq_div_iff hne] at hc_eq
      nlinarith
    · simp
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun r ↦ Real.exp r - Real.exp (-r) - 2 * r) (by linarith : s < s + δ)
        (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hg_deriv r)
      have hc_ge : deriv g s ≤ deriv g c := hmono hc_mem.1.le
      rw [(hg_deriv s).deriv, (hg_deriv c).deriv] at hc_ge
      rw [eq_div_iff (by linarith : s + δ - s ≠ 0)] at hc_eq
      nlinarith
  dsimp [g] at hmain
  linarith

/-- Second-order strong-convexity expansion ((c)):
`h_μ(v + d) ≥ h_μ(v) + ⟪e^{v - v̂(μ)} - e^{v̂(μ) - v}, d⟫ + ‖d‖₂²`. -/
theorem centeredDivergence_ge_taylor_strongConvex
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) (v d : κ → ℝ) :
    centeredDivergence hreg μ v +
        (vecExp (v - centeredPoint hreg μ) - vecExp (centeredPoint hreg μ - v)) ⬝ᵥ d +
        euclNorm d ^ 2 ≤
      centeredDivergence hreg μ (v + d) := by
  simp only [centeredDivergence, divergence_eq_sum_exp, dotProduct, Pi.sub_apply, Pi.add_apply,
    vecExp_apply, euclNorm_sq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := scalar_strongConvex_bound (v i - centeredPoint hreg μ i) (d i)
  have he1 : centeredPoint hreg μ i - v i = -(v i - centeredPoint hreg μ i) := by ring
  have he2 : v i + d i - centeredPoint hreg μ i =
      (v i - centeredPoint hreg μ i) + d i := by ring
  have he3 : centeredPoint hreg μ i - (v i + d i) =
      -((v i - centeredPoint hreg μ i) + d i) := by ring
  rw [he1, he2, he3]
  linarith

/-- Lemma 2.1(c): `h_μ` is `2`-strongly convex on `EuclideanSpace ℝ κ`
(equivalently, `\frac{1}{2} ∇² h_μ(v) ⪰ I`). -/
theorem strongConvexOn_centeredDivergence
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (μ : ℝ) :
    StrongConvexOn Set.univ (2 : ℝ)
      (fun v : EuclideanSpace ℝ κ ↦ centeredDivergence hreg μ v.ofLp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ κ := a • x + b • y
  have h1 := centeredDivergence_ge_taylor_strongConvex hreg μ z.ofLp (x.ofLp - z.ofLp)
  have h2 := centeredDivergence_ge_taylor_strongConvex hreg μ z.ofLp (y.ofLp - z.ofLp)
  have hxz : z.ofLp + (x.ofLp - z.ofLp) = x.ofLp := add_sub_cancel _ _
  have hyz : z.ofLp + (y.ofLp - z.ofLp) = y.ofLp := add_sub_cancel _ _
  rw [hxz] at h1
  rw [hyz] at h2
  have hlin : a * ((vecExp (z.ofLp - centeredPoint hreg μ) -
      vecExp (centeredPoint hreg μ - z.ofLp)) ⬝ᵥ (x.ofLp - z.ofLp)) +
      b * ((vecExp (z.ofLp - centeredPoint hreg μ) -
      vecExp (centeredPoint hreg μ - z.ofLp)) ⬝ᵥ (y.ofLp - z.ofLp)) = 0 := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzi : z.ofLp i = a * x.ofLp i + b * y.ofLp i := by simp [z]
    have hcomb : a * (x.ofLp i - z.ofLp i) + b * (y.ofLp i - z.ofLp i) = 0 := by
      rw [hzi]
      calc
        a * (x.ofLp i - (a * x.ofLp i + b * y.ofLp i)) +
            b * (y.ofLp i - (a * x.ofLp i + b * y.ofLp i)) =
            (1 - (a + b)) * (a * x.ofLp i + b * y.ofLp i) := by ring
        _ = 0 := by rw [hab]; ring
    calc
      a * ((vecExp (z.ofLp - centeredPoint hreg μ) i -
          vecExp (centeredPoint hreg μ - z.ofLp) i) * (x.ofLp i - z.ofLp i)) +
        b * ((vecExp (z.ofLp - centeredPoint hreg μ) i -
          vecExp (centeredPoint hreg μ - z.ofLp) i) * (y.ofLp i - z.ofLp i)) =
        (vecExp (z.ofLp - centeredPoint hreg μ) i -
          vecExp (centeredPoint hreg μ - z.ofLp) i) *
        (a * (x.ofLp i - z.ofLp i) + b * (y.ofLp i - z.ofLp i)) := by ring
      _ = 0 := by rw [hcomb, mul_zero]
  have hnorm_id : a * euclNorm (x.ofLp - z.ofLp) ^ 2 + b * euclNorm (y.ofLp - z.ofLp) ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
    simp only [euclNorm_sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Pi.sub_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzi : z.ofLp i = a * x.ofLp i + b * y.ofLp i := by simp [z]
    have hsub : (x - y).ofLp i = x.ofLp i - y.ofLp i := rfl
    rw [hzi, hsub]
    calc
      a * (x.ofLp i - (a * x.ofLp i + b * y.ofLp i)) ^ 2 +
          b * (y.ofLp i - (a * x.ofLp i + b * y.ofLp i)) ^ 2 =
        a * ((1 - a) * x.ofLp i - b * y.ofLp i) ^ 2 +
          b * ((1 - b) * y.ofLp i - a * x.ofLp i) ^ 2 := by ring
      _ = a * (b * x.ofLp i - b * y.ofLp i) ^ 2 +
          b * (a * y.ofLp i - a * x.ofLp i) ^ 2 := by
        have ha1 : 1 - a = b := by linarith
        have hb1 : 1 - b = a := by linarith
        rw [ha1, hb1]
      _ = (a + b) * (a * b * (x.ofLp i - y.ofLp i) ^ 2) := by ring
      _ = a * b * (x.ofLp i - y.ofLp i) ^ 2 := by rw [hab, one_mul]
  have hcomb1 := mul_le_mul_of_nonneg_left h1 ha
  have hcomb2 := mul_le_mul_of_nonneg_left h2 hb
  have hhz : (a + b) * centeredDivergence hreg μ z.ofLp = centeredDivergence hreg μ z.ofLp := by
    rw [hab, one_mul]
  change centeredDivergence hreg μ z.ofLp ≤
    a * centeredDivergence hreg μ x.ofLp + b * centeredDivergence hreg μ y.ofLp -
      a * b * (2 / 2 * ‖x - y‖ ^ 2)
  nlinarith

/-- Quadratic-scaling comparison function `q(t) := 2(cosh(t) - 1)` from Section 3.1. -/
noncomputable def quadScaling (t : ℝ) : ℝ :=
  2 * (Real.cosh t - 1)

/-- Nonnegative inverse `q⁻¹(y) := log(1 + y/2 + √((1 + y/2)² - 1))` for `y ≥ 0`. -/
noncomputable def quadScalingInv (y : ℝ) : ℝ :=
  Real.log (1 + y / 2 + Real.sqrt ((1 + y / 2) ^ 2 - 1))

theorem quadScaling_eq_exp (t : ℝ) :
    quadScaling t = Real.exp t + Real.exp (-t) - 2 := by
  simp only [quadScaling, Real.cosh_eq]
  ring

theorem quadScaling_nonneg (t : ℝ) : 0 ≤ quadScaling t := by
  rw [quadScaling_eq_exp]
  exact exp_add_exp_neg_sub_two_nonneg t

theorem quadScalingInv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ quadScalingInv y := by
  apply Real.log_nonneg
  have h1 : 0 ≤ Real.sqrt ((1 + y / 2) ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

theorem quadScaling_quadScalingInv {y : ℝ} (hy : 0 ≤ y) :
    quadScaling (quadScalingInv y) = y := by
  rw [quadScaling_eq_exp]
  let x : ℝ := 1 + y / 2
  have hx_ge : 1 ≤ x := by dsimp [x]; linarith
  have hrad_nn : 0 ≤ x ^ 2 - 1 := by nlinarith
  let r : ℝ := Real.sqrt (x ^ 2 - 1)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hrad_nn
  let u : ℝ := x + r
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_inv : u⁻¹ = x - r := by
    rw [inv_eq_iff_eq_inv]
    apply eq_inv_of_mul_eq_one_left
    dsimp [u]
    nlinarith
  have hinv_eq : quadScalingInv y = Real.log u := rfl
  rw [hinv_eq, Real.exp_neg, Real.exp_log hu_pos, hu_inv]
  dsimp [u, x]
  ring

theorem quadScalingInv_quadScaling {t : ℝ} (ht : 0 ≤ t) :
    quadScalingInv (quadScaling t) = t := by
  simp only [quadScaling, quadScalingInv]
  have hx : 1 + 2 * (Real.cosh t - 1) / 2 = (Real.exp t + Real.exp (-t)) / 2 := by
    rw [Real.cosh_eq]
    ring
  have hrad : ((Real.exp t + Real.exp (-t)) / 2) ^ 2 - 1 =
      ((Real.exp t - Real.exp (-t)) / 2) ^ 2 := by
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination hexp
  have hdiff_nn : 0 ≤ (Real.exp t - Real.exp (-t)) / 2 := by
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hx, hrad, Real.sqrt_sq hdiff_nn]
  have hsum : (Real.exp t + Real.exp (-t)) / 2 + (Real.exp t - Real.exp (-t)) / 2 = Real.exp t := by
    ring
  rw [hsum, Real.log_exp]

theorem strictMonoOn_quadScaling : StrictMonoOn quadScaling (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [quadScaling]
  have hcosh : Real.cosh a < Real.cosh b := by
    have habs : |a| < |b| := by
      rwa [abs_of_nonneg ha, abs_of_nonneg hb]
    exact Real.cosh_lt_cosh.mpr habs
  linarith

theorem strictMonoOn_quadScalingInv : StrictMonoOn quadScalingInv (Set.Ici 0) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have h1 : quadScaling (quadScalingInv b) ≤ quadScaling (quadScalingInv a) :=
    strictMonoOn_quadScaling.monotoneOn (quadScalingInv_nonneg hb) (quadScalingInv_nonneg ha) hle
  rw [quadScaling_quadScalingInv hb, quadScaling_quadScalingInv ha] at h1
  linarith

private lemma exp_sub_one_ge_sq (t : ℝ) : t ^ 2 ≤ Real.exp t + Real.exp (-t) - 2 := by
  have h := scalar_strongConvex_bound 0 t
  simp only [zero_add, neg_zero, Real.exp_zero] at h
  linarith

private lemma hasDerivAt_sqrt_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Filter.Tendsto (fun v : ℝ ↦ 1 / (Real.sqrt v + Real.sqrt u))
      (nhdsWithin u {u}ᶜ) (𝓝 (1 / (2 * Real.sqrt u))) := by
    have h1 : Filter.Tendsto (fun v : ℝ ↦ Real.sqrt v + Real.sqrt u)
        (𝓝 u) (𝓝 (Real.sqrt u + Real.sqrt u)) :=
      Real.continuous_sqrt.continuousAt.tendsto.add tendsto_const_nhds
    have h2 : Real.sqrt u + Real.sqrt u ≠ 0 := by positivity
    have h3 : (1 / (Real.sqrt u + Real.sqrt u)) = 1 / (2 * Real.sqrt u) := by ring
    rw [← h3]
    exact (tendsto_const_nhds.div h1 h2).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds hu)] with v hv_ne hv_pos
  simp only [slope_def_field]
  have hdiff : v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
    nlinarith [Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu.le]
  have hsum_ne : Real.sqrt v + Real.sqrt u ≠ 0 := by positivity
  have hsub_ne : v - u ≠ 0 := sub_ne_zero.mpr hv_ne
  rw [div_eq_div_iff hsum_ne hsub_ne]
  linarith

private lemma quadScaling_add_sq_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    quadScaling x + quadScaling y ≤ quadScaling (Real.sqrt (x ^ 2 + y ^ 2)) := by
  have h_tcosh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let ψ : ℝ → ℝ := fun r ↦ r * Real.cosh r - Real.sinh r
    have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (r * Real.sinh r) r := by
      intro r
      have hd : HasDerivAt ψ (1 * Real.cosh r + r * Real.sinh r - Real.cosh r) r :=
        ((hasDerivAt_id r).mul (Real.hasDerivAt_cosh r)).sub (Real.hasDerivAt_sinh r)
      exact hd.congr_deriv (by ring)
    have hmono : MonotoneOn ψ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun r _ ↦ (hψ_deriv r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hψ_deriv r).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          rw [(hψ_deriv r).deriv]
          exact mul_nonneg hr.le (Real.sinh_nonneg_iff.mpr hr.le))
    have h0 : ψ 0 ≤ ψ t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [ψ] at h0
    simp only [zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  have h_sinh_div : ∀ {u w : ℝ}, 0 < u → u ≤ w → Real.sinh u / u ≤ Real.sinh w / w := by
    intro u w hu huw
    rcases eq_or_lt_of_le huw with rfl | hlt
    · exact le_rfl
    · let ρ : ℝ → ℝ := fun r ↦ Real.sinh r / r
      have hρ_deriv : ∀ r ∈ Set.Icc u w,
          HasDerivAt ρ ((r * Real.cosh r - Real.sinh r) / r ^ 2) r := by
        intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le hu hr.1
        exact ((Real.hasDerivAt_sinh r).div (hasDerivAt_id r) hr_pos.ne').congr_deriv
          (by simp only [id_eq]; ring)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ρ
        (fun r ↦ (r * Real.cosh r - Real.sinh r) / r ^ 2) hlt
        (fun r hr ↦ (hρ_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ hρ_deriv r (Set.Ioo_subset_Icc_self hr))
      have hc_pos : 0 < c := lt_trans hu hc_mem.1
      have hc_nn : 0 ≤ (c * Real.cosh c - Real.sinh c) / c ^ 2 :=
        div_nonneg (sub_nonneg.mpr (h_tcosh c hc_pos.le)) (sq_nonneg c)
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq
      nlinarith [sub_pos.mpr hlt]
  let g : ℝ → ℝ := fun r ↦ quadScaling (Real.sqrt (x ^ 2 + r ^ 2)) - quadScaling x - quadScaling r
  have hg_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt g (2 * r * (Real.sinh (Real.sqrt (x ^ 2 + r ^ 2)) / Real.sqrt (x ^ 2 + r ^ 2) -
        Real.sinh r / r)) r := by
    intro r hr
    have hsum_pos : 0 < x ^ 2 + r ^ 2 := by positivity
    have hsq_deriv : HasDerivAt (fun s : ℝ ↦ x ^ 2 + s ^ 2) (2 * r) r := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * s) (1 * r + r * 1) r :=
        (hasDerivAt_id r).mul (hasDerivAt_id r)
      have hsq_eq : (fun s : ℝ ↦ s * s) = fun s : ℝ ↦ s ^ 2 := funext fun s ↦ (sq s).symm
      rw [hsq_eq] at hm
      exact (hm.const_add (x ^ 2)).congr_deriv (by ring)
    have hsqrt_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (x ^ 2 + s ^ 2))
        ((2 * r) / (2 * Real.sqrt (x ^ 2 + r ^ 2))) r :=
      ((hasDerivAt_sqrt_pos hsum_pos).comp r hsq_deriv).congr_deriv (by ring)
    have hq_deriv : ∀ z : ℝ, HasDerivAt quadScaling (2 * Real.sinh z) z := by
      intro z
      exact (((Real.hasDerivAt_cosh z).sub_const 1).const_mul 2).congr_deriv (by ring)
    have h1 := (hq_deriv (Real.sqrt (x ^ 2 + r ^ 2))).comp r hsqrt_deriv
    have h2 := hq_deriv r
    refine ((h1.sub_const (quadScaling x)).sub h2).congr_deriv ?_
    have hsqrt_ne : Real.sqrt (x ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
    field_simp [hr.ne', hsqrt_ne]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [quadScaling, Real.sqrt_sq hx]
  · have hg_cont : ContinuousOn g (Set.Icc 0 y) := by
      intro r _
      have h1 : ContinuousAt (fun s : ℝ ↦ Real.sqrt (x ^ 2 + s ^ 2)) r :=
        Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.add (continuousAt_id.pow 2))
      have hq_cont : Continuous quadScaling :=
        continuous_const.mul (Real.continuous_cosh.sub continuous_const)
      exact ((hq_cont.continuousAt.comp h1).sub continuousAt_const |>.sub
        (hq_cont.continuousAt)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun r ↦ 2 * r * (Real.sinh (Real.sqrt (x ^ 2 + r ^ 2)) / Real.sqrt (x ^ 2 + r ^ 2) -
        Real.sinh r / r)) hy_pos hg_cont
      (fun r hr ↦ hg_deriv r hr.1)
    have hc_pos : 0 < c := hc_mem.1
    have hc_le_sqrt : c ≤ Real.sqrt (x ^ 2 + c ^ 2) := by
      have hsq_le : c ^ 2 ≤ x ^ 2 + c ^ 2 := by nlinarith
      exact (Real.sqrt_sq hc_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
    have hslope_nn : 0 ≤ 2 * c *
        (Real.sinh (Real.sqrt (x ^ 2 + c ^ 2)) / Real.sqrt (x ^ 2 + c ^ 2) -
          Real.sinh c / c) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (h_sinh_div hc_pos hc_le_sqrt))
    rw [eq_div_iff (sub_ne_zero.mpr hy_pos.ne')] at hc_eq
    have hg0 : g 0 = 0 := by simp [g, quadScaling, Real.sqrt_sq hx]
    dsimp [g] at hc_eq hg0
    rw [hg0, sub_zero] at hc_eq
    nlinarith

/-- Lemma 3.2: `‖v₁ - v₂‖₂² ≤ h(v₁, v₂) ≤ q(‖v₁ - v₂‖₂)`. -/
theorem norm_sq_le_divergence_le_quadScaling (v₁ v₂ : κ → ℝ) :
    euclNorm (v₁ - v₂) ^ 2 ≤ divergence v₁ v₂ ∧
      divergence v₁ v₂ ≤ quadScaling (euclNorm (v₁ - v₂)) := by
  classical
  constructor
  · rw [euclNorm_sq, divergence_eq_sum_exp]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := exp_sub_one_ge_sq (v₁ i - v₂ i)
    have hneg : -(v₁ i - v₂ i) = v₂ i - v₁ i := by ring
    rw [hneg] at h1
    simpa [Pi.sub_apply] using h1
  · have hcoord : divergence v₁ v₂ = ∑ i : κ, quadScaling (|v₁ i - v₂ i|) := by
      rw [divergence_eq_sum_exp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total 0 (v₁ i - v₂ i) with hle | hle
      · rw [abs_of_nonneg hle, quadScaling_eq_exp]
        have hneg : -(v₁ i - v₂ i) = v₂ i - v₁ i := by ring
        rw [hneg]
      · rw [abs_of_nonpos hle, quadScaling_eq_exp]
        have hneg1 : -(v₁ i - v₂ i) = v₂ i - v₁ i := by ring
        have hneg2 : -(v₂ i - v₁ i) = v₁ i - v₂ i := by ring
        rw [hneg1, hneg2, add_comm (Real.exp (v₂ i - v₁ i))]
    rw [hcoord]
    have hfin : ∀ s : Finset κ,
        ∑ i ∈ s, quadScaling (|v₁ i - v₂ i|) ≤
          quadScaling (Real.sqrt (∑ i ∈ s, (v₁ i - v₂ i) ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp [quadScaling]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have h1 : quadScaling (|v₁ x - v₂ x|) + ∑ i ∈ s, quadScaling (|v₁ i - v₂ i|) ≤
            quadScaling (|v₁ x - v₂ x|) +
              quadScaling (Real.sqrt (∑ i ∈ s, (v₁ i - v₂ i) ^ 2)) :=
          add_le_add_right ih (quadScaling (|v₁ x - v₂ x|))
        have h2 := quadScaling_add_sq_ge (abs_nonneg (v₁ x - v₂ x))
          (Real.sqrt_nonneg (∑ i ∈ s, (v₁ i - v₂ i) ^ 2))
        have hsq_eq : |v₁ x - v₂ x| ^ 2 + (Real.sqrt (∑ i ∈ s, (v₁ i - v₂ i) ^ 2)) ^ 2 =
            (v₁ x - v₂ x) ^ 2 + ∑ i ∈ s, (v₁ i - v₂ i) ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        rw [hsq_eq] at h2
        exact h1.trans h2
    have hroot : Real.sqrt (∑ i : κ, (v₁ i - v₂ i) ^ 2) = euclNorm (v₁ - v₂) := by
      rw [← euclNorm_sq, Real.sqrt_sq (euclNorm_nonneg _)]
      rfl
    calc
      ∑ i : κ, quadScaling (|v₁ i - v₂ i|) ≤
          quadScaling (Real.sqrt (∑ i : κ, (v₁ i - v₂ i) ^ 2)) := hfin Finset.univ
      _ = quadScaling (euclNorm (v₁ - v₂)) := by rw [hroot]

end Divergence

end Papers.arxiv_2212_02294
