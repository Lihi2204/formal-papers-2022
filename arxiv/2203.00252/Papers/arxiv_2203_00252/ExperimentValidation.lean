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

public import Papers.arxiv_2203_00252.BregmanPD3O
public import Papers.arxiv_2203_00252.CondatVuConvergence
public import Papers.arxiv_2203_00252.CondatVuKernels
public import Papers.arxiv_2203_00252.Experiment
public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Analysis.PDE.SimplexViscosity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Relative Entropy Kernel, Simplex Pinsker, and Closed-Form Proxes (Section 8)

Formalizes Section 8 validation for Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`):
* Negative entropy kernel `negEntropyKernel`, `InGamma0`, relative entropy Bregman formula,
  simplex Pinsker 1-strong convexity (`isBregmanStrongConvexOn_negEntropyKernel_l1`), and
  localized relative `L₁`-smoothness (`expH_isRelativelySmoothOn_simplex`).
* Counterexample `negEntropyKernel_not_isBregmanStrongConvex` (`n = 1` at `(4, 1)`).
* Simplex-localized entropic Condat–Vũ invariance and `O(1/k)` ergodic convergence.
* Closed-form proxes `entropicSimplexProx`, `Optimization.projLinfBall`,
  `PDE.simplexHyperplaneProj`, and `(e-setup)` steps.
-/

public section
noncomputable section

open Filter Set Topology
open TauCeti (IsDualNormPair fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 charIndicator halfNormSq proximalOp)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

section NegEntropyAndPinsker

/-- Negative entropy Bregman kernel `∑ i, (x i * log (x i) - x i)` on `{x | ∀ i, 0 ≤ x i}`,
extended by `+∞` elsewhere. -/
def negEntropyKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical exact if ∀ i : Fin n, 0 ≤ x i then
    ((∑ i : Fin n, (x i * Real.log (x i) - x i) : ℝ) : EReal) else ⊤

theorem negEntropyKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    negEntropyKernel n x = (by classical exact if ∀ i : Fin n, 0 ≤ x i then
      ((∑ i : Fin n, (x i * Real.log (x i) - x i) : ℝ) : EReal) else ⊤) := (rfl)

@[simp, grind =] theorem negEntropyKernel_of_nonneg {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ x i) :
    negEntropyKernel n x = ((∑ i : Fin n, (x i * Real.log (x i) - x i) : ℝ) : EReal) := by
  classical simp [negEntropyKernel, hx]

@[simp, grind =] theorem negEntropyKernel_of_not_nonneg {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ¬ ∀ i : Fin n, 0 ≤ x i) : negEntropyKernel n x = ⊤ := by
  classical simp [negEntropyKernel, hx]

theorem negEntropyKernel_ne_bot (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    negEntropyKernel n x ≠ ⊥ := by
  by_cases hx : ∀ i : Fin n, 0 ≤ x i
  · rw [negEntropyKernel_of_nonneg hx]; exact EReal.coe_ne_bot _
  · rw [negEntropyKernel_of_not_nonneg hx]; simp

@[simp] theorem effDom_negEntropyKernel (n : ℕ) :
    effDom (negEntropyKernel n) = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} := by
  ext x; rw [mem_effDom_iff, mem_ofPred_eq]
  by_cases hx : ∀ i : Fin n, 0 ≤ x i
  · rw [negEntropyKernel_of_nonneg hx]; exact iff_of_true (EReal.coe_ne_top _) hx
  · rw [negEntropyKernel_of_not_nonneg hx]; simp [hx]

theorem interior_effDom_negEntropyKernel (n : ℕ) :
    interior (effDom (negEntropyKernel n)) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} := by
  rw [effDom_negEntropyKernel]
  refine Subset.antisymm (fun x hx i ↦ ?_) (interior_maximal (fun _ hx i ↦ (hx i).le) ?_)
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
        (by simp)]; simp
    have hnorm : ‖(r / 2) • EuclideanSpace.single i (1 : ℝ)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (norm_nonneg _), hsq,
        Real.sqrt_one, mul_one]; linarith
    have hnn := (hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hnorm :
      x - (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x r)) i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true,
      mul_one] at hnn; linarith
  · rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioi 0 by ext x; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous

theorem inGamma0_negEntropyKernel (n : ℕ) : InGamma0 (negEntropyKernel n) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i}
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin n, (x i * Real.log (x i) - x i)
  have hcont : Continuous φ₀ := by
    have hs : ∀ s : Finset (Fin n), Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, (x i * Real.log (x i) - x i) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons i s hi ih =>
        rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ Finset.cons i s hi,
            (x j * Real.log (x j) - x j)) = fun x ↦ (x i * Real.log (x i) - x i) +
            ∑ j ∈ s, (x j * Real.log (x j) - x j) from funext fun x ↦ Finset.sum_cons hi]
        exact ((Real.continuous_mul_log.comp (EuclideanSpace.proj i).continuous).sub
          (EuclideanSpace.proj i).continuous).add ih
    exact hs Finset.univ
  have hlsc : LowerSemicontinuous (negEntropyKernel n) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; cases y with
    | bot =>
      rw [show negEntropyKernel n ⁻¹' Iic ⊥ = ∅ by ext x; simp [negEntropyKernel_ne_bot n x]]
      exact isClosed_empty
    | top => rw [show negEntropyKernel n ⁻¹' Iic ⊤ = univ by ext x; simp]; exact isClosed_univ
    | coe r =>
      have hnn : IsClosed S := by
        rw [show S = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ici 0 by
          ext x; simp [S]]
        exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (EuclideanSpace.proj i).continuous
      have heq : negEntropyKernel n ⁻¹' Iic (r : EReal) = S ∩ {x | φ₀ x ≤ r} := by
        ext x; rw [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
        by_cases hx : ∀ i : Fin n, 0 ≤ x i
        · rw [negEntropyKernel_of_nonneg hx, EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
        · simp [hx]
      rw [heq]; exact hnn.inter (isClosed_le hcont continuous_const)
  have hconv_on : ConvexOn ℝ S φ₀ := ⟨fun x hx y hy a b ha hb _ i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    fun x hx y hy a b ha hb hab ↦ by
      simp only [φ₀, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        have hm := Real.convexOn_mul_log.2 (hx i) (hy i) ha hb hab
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢; linarith⟩
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      negEntropyKernel n p.1 ≤ (p.2 : EReal)} := by
    classical
    have heq : negEntropyKernel n = fun x ↦ if x ∈ S then (φ₀ x : EReal) else ⊤ := by
      ext x; by_cases hx : x ∈ S
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), negEntropyKernel_of_nonneg hx]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), negEntropyKernel_of_not_nonneg hx]
    rw [heq]; exact TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv_on
  refine ⟨⟨negEntropyKernel_ne_bot n, 0, ?_⟩, hlsc, hepi⟩
  rw [negEntropyKernel_of_nonneg (fun _ ↦ le_rfl)]; exact EReal.coe_ne_top _

theorem hasGradientAt_negEntropyKernel_toReal {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, 0 < y i) :
    HasGradientAt (fun x ↦ (negEntropyKernel n x).toReal)
      (WithLp.toLp 2 fun i : Fin n ↦ Real.log (y i)) y := by
  let eproj (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hdi : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log (y i)) (y i) := fun i ↦ by
    simpa [add_sub_cancel_right] using
      (Real.hasDerivAt_mul_log (hy i).ne').fun_sub (hasDerivAt_id (y i))
  have hf := (HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    (hdi i).comp_hasFDerivAt y (eproj i).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦
        (Finset.sum_apply z Finset.univ (fun i x ↦ x i * Real.log (x i) - x i)).symm)
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (x i * Real.log (x i) - x i))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 fun i : Fin n ↦ Real.log (y i))) y := by
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change Real.log (y i) * v i = v i * Real.log (y i); ring
  rw [hasGradientAt_iff_hasFDerivAt]; refine hsum.congr_of_eventuallyEq ?_
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} := by
    rw [← interior_effDom_negEntropyKernel]; exact isOpen_interior
  filter_upwards [hopen.mem_nhds hy] with x hx
  rw [negEntropyKernel_of_nonneg (fun i ↦ (hx i).le), EReal.toReal_coe]

/-- Exact relative entropy formula for `bregmanDist (negEntropyKernel n) x y`. -/
theorem bregmanDist_negEntropyKernel {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ x i) (hy : ∀ i : Fin n, 0 < y i) :
    bregmanDist (negEntropyKernel n) x y =
      ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i) := by
  have hg := hasGradientAt_negEntropyKernel_toReal hy
  rw [bregmanDist_eq_inner hg.differentiableAt x, hg.gradient, negEntropyKernel_of_nonneg hx,
    negEntropyKernel_of_nonneg (fun i ↦ (hy i).le), EReal.toReal_coe, EReal.toReal_coe,
    PiLp.inner_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (x i * Real.log (x i) - x i) - (y i * Real.log (y i) - y i) -
      (x i - y i) * Real.log (y i) = x i * Real.log (x i / y i) - x i + y i
  by_cases hxi : x i = 0
  · simp [hxi]
  · rw [Real.log_div hxi (hy i).ne']; ring

private lemma nonneg_of_deriv_sign {f f' : ℝ → ℝ} (hf : ∀ t ∈ Ioi (0 : ℝ), ContinuousAt f t)
    (hfd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t) (hf1 : f 1 = 0)
    (hle1 : ∀ t ∈ Ioo (0 : ℝ) 1, f' t ≤ 0) (hge1 : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ f' t) :
    ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦ by
  rcases le_total t 1 with ht1 | ht1
  · exact hf1 ▸ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
      (fun s hs ↦ (hf s hs.1).continuousWithinAt)
      (fun s hs ↦ (hfd s (by rw [interior_Ioc] at hs; exact hs.1)).hasDerivWithinAt)
      (fun s hs ↦ by rw [interior_Ioc] at hs; exact hle1 s hs) ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  · exact hf1 ▸ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun s hs ↦ (hf s (lt_of_lt_of_le zero_lt_one hs)).continuousWithinAt)
      (fun s hs ↦ (hfd s (by rw [interior_Ici] at hs; exact lt_trans zero_lt_one hs))
        |>.hasDerivWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; exact hge1 s hs) le_rfl ht1 ht1

private lemma scalar_kl_pinsker {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    3 * (p - q) ^ 2 ≤ (2 * p + 4 * q) * (p * Real.log (p / q) - p + q) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp; nlinarith [sq_nonneg q]
  · let g : ℝ → ℝ := fun t ↦ (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
    let g1 : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * (t - 1)
    let g2 : ℝ → ℝ := fun t ↦ 4 * Real.log t + 4 / t - 4
    have hg_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g1 t) t := fun t ht ↦ by
      have h1 := ((hasDerivAt_id t).const_mul 2).add_const 4
      have h2 := ((Real.hasDerivAt_mul_log ht.ne').fun_sub (hasDerivAt_id t)).add_const 1
      have h3 : HasDerivAt (fun x : ℝ ↦ 3 * (x - 1) ^ 2) (3 * (2 * (t - 1) ^ 1 * 1)) t :=
        (((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3
      exact ((h1.fun_mul h2).fun_sub h3).congr_deriv (by dsimp [g1]; ring)
    have hg1_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g1 (g2 t) t := fun t ht ↦ by
      have h1 := ((hasDerivAt_id t).const_mul 4).add_const 4
      have h3 := ((hasDerivAt_id t).sub_const 1).const_mul 8
      exact ((h1.fun_mul (Real.hasDerivAt_log ht.ne')).fun_sub h3).congr_deriv
        (by dsimp [g2]; field_simp [ht.ne']; ring)
    have hg2_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g2 (4 * (t - 1) / t ^ 2) t := fun t ht ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ 4 / s) (-4 / t ^ 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_mul 4
      exact (((Real.hasDerivAt_log ht.ne').const_mul 4).fun_add h2 |>.sub_const 4).congr_deriv
        (by field_simp [ht.ne']; ring)
    have hg2_nn := nonneg_of_deriv_sign (fun t ht ↦ (hg2_d t ht).continuousAt) hg2_d (by simp [g2])
      (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (sq_nonneg t))
      (fun t ht ↦ div_nonneg (by linarith [mem_Ioi.1 ht]) (sq_nonneg t))
    have hg1_mon : MonotoneOn g1 (Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun s hs ↦ (hg1_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg1_d s (by rw [interior_Ioi] at hs; exact hs)).hasDerivWithinAt)
      (fun s hs ↦ by rw [interior_Ioi] at hs; exact hg2_nn s hs)
    have hg_nn := nonneg_of_deriv_sign (fun t ht ↦ (hg_d t ht).continuousAt) hg_d (by simp [g])
      (fun t ht ↦ (by simp [g1] : g1 1 = 0) ▸ hg1_mon ht.1 zero_lt_one ht.2.le)
      (fun t ht ↦ (by simp [g1] : g1 1 = 0) ▸
        hg1_mon zero_lt_one (lt_trans zero_lt_one ht) (mem_Ioi.1 ht).le)
    have hgt := mul_nonneg (sq_nonneg q) (hg_nn (p / q) (div_pos hp_pos hq))
    have hid : q ^ 2 * g (p / q) =
        (2 * p + 4 * q) * (p * Real.log (p / q) - p + q) - 3 * (p - q) ^ 2 := by
      dsimp only [g]; field_simp [hq.ne']
    linarith

/-- Pinsker 1-strong convexity of `negEntropyKernel n` on `Convex.simplexHyperplane (Fin n)` with
respect to `EuclideanSpace.l1Norm`. -/
theorem isBregmanStrongConvexOn_negEntropyKernel_l1 (n : ℕ) :
    IsBregmanStrongConvexOn (Convex.simplexHyperplane (Fin n)) (negEntropyKernel n)
      EuclideanSpace.l1Norm := by
  rw [isBregmanStrongConvexOn_iff]; intro x ⟨hx_sum, hx_dom⟩ y ⟨hy_sum, hy_int⟩
  rw [effDom_negEntropyKernel] at hx_dom; rw [interior_effDom_negEntropyKernel] at hy_int
  rw [Convex.mem_simplexHyperplane_iff] at hx_sum hy_sum
  rw [bregmanDist_negEntropyKernel hx_dom hy_int, EuclideanSpace.l1Norm_def]
  let w : Fin n → ℝ := fun i ↦ (2 * x i + 4 * y i) / 3
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i ↦ by dsimp [w]; linarith [hx_dom i, hy_int i]
  let a : Fin n → ℝ := fun i ↦ |x i - y i| / Real.sqrt (w i)
  let b : Fin n → ℝ := fun i ↦ Real.sqrt (w i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hsum_ab : ∑ i : Fin n, a i * b i = ∑ i : Fin n, |(x - y) i| := Finset.sum_congr rfl
    fun i _ ↦ by dsimp [a, b]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (hw_pos i)).ne']
  have hsum_b : ∑ i : Fin n, b i ^ 2 = 2 := by
    have hsq : ∀ i : Fin n, b i ^ 2 = w i := fun i ↦ Real.sq_sqrt (hw_pos i).le
    simp only [hsq, w, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, hy_sum]
    norm_num
  have hsum_a : ∑ i : Fin n, a i ^ 2 ≤ ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i) :=
    Finset.sum_le_sum fun i _ ↦ by
      dsimp [a]; rw [div_pow, sq_abs, Real.sq_sqrt (hw_pos i).le, div_le_iff₀ (hw_pos i)]
      have hkl := scalar_kl_pinsker (hx_dom i) (hy_int i)
      linarith [show (x i * Real.log (x i / y i) - x i + y i) * w i =
        ((2 * x i + 4 * y i) * (x i * Real.log (x i / y i) - x i + y i)) / 3 by dsimp [w]; ring]
  rw [hsum_ab, hsum_b] at hcs; linarith [mul_le_mul_of_nonneg_right hsum_a zero_le_two]

/-- Localized 1-strong convexity of `negEntropyKernel n` on `Convex.simplexHyperplane (Fin n)` with
respect to the Euclidean norm. -/
theorem isBregmanStrongConvexOn_negEntropyKernel_norm (n : ℕ) :
    IsBregmanStrongConvexOn (Convex.simplexHyperplane (Fin n)) (negEntropyKernel n) norm := by
  rw [isBregmanStrongConvexOn_iff]; intro x hx y hy
  have hl1 := isBregmanStrongConvexOn_iff.1
    (isBregmanStrongConvexOn_negEntropyKernel_l1 n) x hx y hy
  linarith [pow_le_pow_left₀ (norm_nonneg _) (EuclideanSpace.norm_le_l1Norm (x - y)) 2]

/-- Localized relative smoothness of `expH` with respect to `negEntropyKernel n` on
`Convex.simplexHyperplane (Fin n)` with constant `entryMaxGram C`. -/
theorem expH_isRelativelySmoothOn_simplex {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsRelativelySmoothOn (Convex.simplexHyperplane (Fin n)) (negEntropyKernel n) univ
      (expH (Matrix.toEuclideanLin C).toContinuousLinearMap b) (entryMaxGram C) := by
  rw [isRelativelySmoothOn_iff]; refine ⟨subset_univ _, fun x hx x' hx' ↦ ?_⟩
  have hsc := mul_le_mul_of_nonneg_left (isBregmanStrongConvexOn_iff.1
    (isBregmanStrongConvexOn_negEntropyKernel_l1 n) x hx x' hx') (entryMaxGram_nonneg C)
  linarith [expH_l1_quad_upper C b x x']

/-- On `effDom (negEntropyKernel n)`, the composite objective
`expF n x + expG (n - 1) lam (diffOp n x) + (expH Cop b x : EReal)` has effective domain
`Convex.probSimplex (Fin n)` and equals `λ ‖diffOp n x‖₁ + (1 / 2) ‖Cop x - b‖²`. -/
theorem expObjective_eq_on_probSimplex {n m : ℕ} (lam : ℝ)
    (Cop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    (effDom (negEntropyKernel n) ∩
      effDom (fun x ↦ expF n x + expG (n - 1) lam (diffOp n x) + (expH Cop b x : EReal)) =
      Convex.probSimplex (Fin n)) ∧
    ∀ x ∈ Convex.probSimplex (Fin n),
      expF n x + expG (n - 1) lam (diffOp n x) + (expH Cop b x : EReal) =
        ((lam * EuclideanSpace.l1Norm (diffOp n x) +
          (1 / 2 : ℝ) * ‖Cop x - b‖ ^ 2 : ℝ) : EReal) := by
  have hval : ∀ x ∈ Convex.probSimplex (Fin n),
      expF n x + expG (n - 1) lam (diffOp n x) + (expH Cop b x : EReal) =
        ((lam * EuclideanSpace.l1Norm (diffOp n x) +
          (1 / 2 : ℝ) * ‖Cop x - b‖ ^ 2 : ℝ) : EReal) := fun x hx ↦ by
    rw [expF_apply,
      VariationalAnalysis.charIndicator_of_mem (Convex.probSimplex_subset_simplexHyperplane _ hx),
      zero_add, expG_apply, expH_apply, ← EReal.coe_add]
  refine ⟨?_, hval⟩
  ext x
  simp only [mem_inter_iff, mem_effDom_iff, effDom_negEntropyKernel, mem_ofPred_eq,
    Convex.mem_probSimplex_iff]
  refine ⟨fun ⟨hx_nn, hx_ne_top⟩ ↦ ⟨hx_nn, ?_⟩, fun ⟨hx_nn, hx_sum⟩ ↦ ⟨hx_nn, ?_⟩⟩
  · by_contra hsum
    have hnot : x ∉ Convex.simplexHyperplane (Fin n) := by
      rwa [Convex.mem_simplexHyperplane_iff]
    rw [expF_apply, VariationalAnalysis.charIndicator_of_notMem hnot, expG_apply,
      EReal.top_add_coe, EReal.top_add_coe] at hx_ne_top
    exact hx_ne_top rfl
  · rw [hval x (Convex.mem_probSimplex_iff.2 ⟨hx_nn, hx_sum⟩)]
    exact EReal.coe_ne_top _

end NegEntropyAndPinsker

section ErrataCounterexample

/-- Concrete counterexample at `n = 1` showing `negEntropyKernel 1` is NOT globally
1-strongly convex with respect to `EuclideanSpace.l1Norm` or `norm`: at `(4, 1)`, the quadratic
gap is `9 / 2` while the Bregman distance is `8 * log 2 - 3 < 9 / 2`. -/
theorem negEntropyKernel_not_isBregmanStrongConvex :
    ¬ IsBregmanStrongConvex (negEntropyKernel 1) EuclideanSpace.l1Norm ∧
      ¬ IsBregmanStrongConvex (negEntropyKernel 1) norm := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 4)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hx : x ∈ effDom (negEntropyKernel 1) := by
    rw [effDom_negEntropyKernel]; intro _; norm_num [x]
  have hy : y ∈ interior (effDom (negEntropyKernel 1)) := by
    rw [interior_effDom_negEntropyKernel]; intro _; norm_num [y]
  have hd : bregmanDist (negEntropyKernel 1) x y = 8 * Real.log 2 - 3 := by
    rw [bregmanDist_negEntropyKernel (fun _ ↦ by norm_num [x]) (fun _ ↦ by norm_num [y])]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, div_one, x, y]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
  have hlt : bregmanDist (negEntropyKernel 1) x y < 9 / 2 := by
    rw [hd]; linarith [Real.log_two_lt_d9]
  have hl1 : (1 / 2 : ℝ) * (EuclideanSpace.l1Norm (x - y)) ^ 2 = 9 / 2 := by
    simp [EuclideanSpace.l1Norm_def, x, y]; norm_num
  have hl2 : (1 / 2 : ℝ) * ‖x - y‖ ^ 2 = 9 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, y]; norm_num
  exact ⟨fun h ↦ by linarith [isBregmanStrongConvex_iff.1 h x hx y hy],
    fun h ↦ by linarith [isBregmanStrongConvex_iff.1 h x hx y hy]⟩

end ErrataCounterexample

section SimplexLocalizedPrimalCV

private lemma negEntropyKernel_conv_diff (n : ℕ) :
    ConvexOn ℝ (effDom (negEntropyKernel n)) (fun u ↦ (negEntropyKernel n u).toReal) ∧
      ∀ u ∈ interior (effDom (negEntropyKernel n)),
        DifferentiableAt ℝ (fun w ↦ (negEntropyKernel n w).toReal) u := by
  have hφ := inGamma0_negEntropyKernel n
  exact ⟨by simpa [effDom_def] using TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot,
    fun u hu ↦ (hasGradientAt_negEntropyKernel_toReal
      (by rwa [interior_effDom_negEntropyKernel] at hu)).differentiableAt⟩

private lemma halfNormSq_conv_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    (effDom (halfNormSq : E → EReal) = univ) ∧
      ConvexOn ℝ (effDom (halfNormSq : E → EReal)) (fun u ↦ ((halfNormSq : E → EReal) u).toReal) ∧
      (∀ u ∈ interior (effDom (halfNormSq : E → EReal)),
        DifferentiableAt ℝ (fun w ↦ ((halfNormSq : E → EReal) w).toReal) u) ∧
      (∀ u : E, gradient (fun w ↦ ((halfNormSq : E → EReal) w).toReal) u = u) := by
  have hdom : effDom (halfNormSq : E → EReal) = univ := by
    ext u; simp [mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have htoReal : (fun w : E ↦ ((halfNormSq : E → EReal) w).toReal) =
      fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    ext w; simp [VariationalAnalysis.toReal_halfNormSq, one_div]
  have hgrad : ∀ u : E, HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) u u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hasFDerivAt_half_norm_sq u using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  refine ⟨hdom, ?_, fun u _ ↦ by rw [htoReal]; exact (hgrad u).differentiableAt,
    fun u ↦ by rw [htoReal]; exact (hgrad u).gradient⟩
  rw [hdom, htoReal]
  exact (convexOn_univ_iff_bregmanDivergence_nonneg (fun z ↦ (hgrad z).differentiableAt)).2
    fun u v ↦ by rw [bregmanDivergence_half_norm_sq]; positivity

/-- All iterates of the entropic Bregman primal Condat–Vũ method for the simplex problem stay in
`Convex.probSimplex (Fin n)`. -/
theorem bregmanPrimalCVSeq_exp_mem_unitSimplex {n : ℕ} {lam τ σ : ℝ} (hτ : 0 < τ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin (n - 1))}
    (hseq : IsBregmanPrimalCVSeq (negEntropyKernel n) halfNormSq (expF n) (expG (n - 1) lam)
      univ h (diffOp n) τ σ xSeq zSeq) :
    (∀ k : ℕ, 1 ≤ k → xSeq k ∈ Convex.probSimplex (Fin n) ∧ ∀ i : Fin n, 0 < xSeq k i) ∧
      (xSeq 0 ∈ Convex.probSimplex (Fin n) → ∀ k : ℕ, xSeq k ∈ Convex.probSimplex (Fin n)) := by
  have hstep : ∀ k : ℕ,
      xSeq (k + 1) ∈ Convex.probSimplex (Fin n) ∧ ∀ i : Fin n, 0 < xSeq (k + 1) i :=
    fun k ↦ by
      have hp := (isBregmanPrimalCVStep_iff.1 ((isBregmanPrimalCVSeq_iff.1 hseq).2.2 k)).1
      rw [isBregmanProx_iff, interior_effDom_negEntropyKernel] at hp
      have hmem_dom : xSeq (k + 1) ∈ effDom (expF n) := by
        rw [mem_effDom_iff]; intro htop; have hdom := mem_effDom_iff.1 hp.1.1
        rw [htop, EReal.coe_mul_top_of_pos hτ] at hdom; exact hdom rfl
      rw [effDom_expF, Convex.mem_simplexHyperplane_iff] at hmem_dom
      exact ⟨Convex.mem_probSimplex_iff.2 ⟨fun i ↦ (hp.1.2 i).le, hmem_dom⟩, hp.1.2⟩
  refine ⟨fun k hk ↦ ?_, fun hx0 k ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hstep m
  · cases k with | zero => exact hx0 | succ m => exact (hstep m).1

private lemma inner_diffOp_le_amgm {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x x' : EuclideanSpace ℝ (Fin n)} {z z' : EuclideanSpace ℝ (Fin (n - 1))} :
    |⟪z - z', diffOp n (x - x')⟫_ℝ| ≤
      (σ * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 / 2) *
          (EuclideanSpace.l1Norm (x - x')) ^ 2 +
        (1 / (2 * σ)) * ‖z - z'‖ ^ 2 := by
  have hbdd := dualPairOpNorm_bounded (isDualNormPair_l1_linf n) TauCeti.isDualNormPair_norm
    (diffOp n)
  have habs : |⟪z - z', diffOp n (x - x')⟫_ℝ| ≤
      dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n) * ‖z - z'‖ *
        EuclideanSpace.l1Norm (x - x') := by
    rw [abs_le]; refine ⟨?_, inner_le_dualPairOpNorm hbdd (x - x') (z - z')⟩
    have hneg := inner_le_dualPairOpNorm hbdd (x - x') (-(z - z'))
    rw [inner_neg_left, norm_neg] at hneg; linarith
  let a : ℝ :=
    Real.sqrt σ * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n) *
      EuclideanSpace.l1Norm (x - x'))
  let b : ℝ := (1 / Real.sqrt σ) * ‖z - z'‖
  have hab : a * b =
      dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n) * ‖z - z'‖ *
        EuclideanSpace.l1Norm (x - x') := by
    dsimp [a, b]; rw [mul_assoc (Real.sqrt σ), mul_left_comm (Real.sqrt σ),
      ← mul_assoc (Real.sqrt σ), mul_one_div_cancel (Real.sqrt_pos.2 hσ).ne', one_mul]; ring
  nlinarith [sq_nonneg (a - b), show (1 / 2 : ℝ) * a ^ 2 =
      (σ * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 / 2) *
        (EuclideanSpace.l1Norm (x - x')) ^ 2 by
      dsimp [a]; rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le]; ring,
    show (1 / 2 : ℝ) * b ^ 2 = (1 / (2 * σ)) * ‖z - z'‖ ^ 2 by
      dsimp [b]; rw [mul_pow, _root_.one_div_pow, Real.sq_sqrt hσ.le]; ring]

/-- Simplex-localized `O(1/k)` ergodic convergence rate for the entropic Bregman primal
Condat–Vũ algorithm applied to the simplex experiment problem. -/
theorem bregmanPrimalCVSeq_exp_ergodic_le {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam τ σ : ℝ} (hlam : 0 ≤ lam)
    (hstep : CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp n) (entryMaxGram C) τ σ)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {zSeq : ℕ → EuclideanSpace ℝ (Fin (n - 1))}
    (hseq : IsBregmanPrimalCVSeq (negEntropyKernel n) halfNormSq (expF n) (expG (n - 1) lam)
      univ (expH (Matrix.toEuclideanLin C).toContinuousLinearMap b) (diffOp n) τ σ xSeq zSeq)
    (hx0 : xSeq 0 ∈ Convex.probSimplex (Fin n)) {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Convex.probSimplex (Fin n))
    {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : z ∈ effDom (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (n - 1))))
      (expG (n - 1) lam))) :
    lagrangian (expF n) (expG (n - 1) lam)
        (expH (Matrix.toEuclideanLin C).toContinuousLinearMap b) (diffOp n)
        ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z -
      lagrangian (expF n) (expG (n - 1) lam)
        (expH (Matrix.toEuclideanLin C).toContinuousLinearMap b) (diffOp n)
        x ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≤
      (2 / (k : ℝ)) * (τ⁻¹ * bregmanDist (negEntropyKernel n) x (xSeq 0) +
        (1 / (2 * σ)) * ‖z - zSeq 0‖ ^ 2) := by
  let Cop := (Matrix.toEuclideanLin C).toContinuousLinearMap
  let h := expH Cop b; let φP := negEntropyKernel n
  let φD : EuclideanSpace ℝ (Fin (n - 1)) → EReal := halfNormSq
  let f := expF n; let g := expG (n - 1) lam; let A := diffOp n
  obtain ⟨hτ, hσ, hcond⟩ := condatVuStepCond_iff.1 hstep
  have hn1 : 1 ≤ n := by
    by_contra hn0; have hn_zero : n = 0 := by omega
    subst hn_zero; have hsum := (Convex.mem_probSimplex_iff.1 hx).2; simp at hsum
  obtain ⟨hφP_conv, hφP_diff⟩ := negEntropyKernel_conv_diff n
  obtain ⟨hφD_dom, hφD_conv, hφD_diff, _⟩ :=
    halfNormSq_conv_diff (E := EuclideanSpace ℝ (Fin (n - 1)))
  have hf_in := inGamma0_expF hn1; have hgs_in := (inGamma0_expG (n - 1) hlam).fenchelConjugate
  have hsim := (bregmanPrimalCVSeq_exp_mem_unitSimplex hτ hseq).2 hx0
  have hint_seq := (isUnifiedBregmanCVSeq_mem_interior
    ((isUnifiedBregmanCVSeq_primal_iff ..).2 hseq)).1
  have heff_seq := (isUnifiedBregmanCVSeq_mem_interior
    ((isUnifiedBregmanCVSeq_primal_iff ..).2 hseq)).2 hτ hσ
  have hx_dom : x ∈ effDom f ∩ effDom φP := ⟨by
      rw [effDom_expF, Convex.mem_simplexHyperplane_iff]; exact (Convex.mem_probSimplex_iff.1 hx).2,
    by rw [effDom_negEntropyKernel]; exact (Convex.mem_probSimplex_iff.1 hx).1⟩
  have hz_dom : z ∈ effDom (fenchelConjugate (innerₗ _) g) ∩ effDom φD := by
    rw [hφD_dom]; exact ⟨hz, mem_univ _⟩
  have h1step : ∀ j : ℕ, lagrangian f g h A (xSeq (j + 1)) z -
      lagrangian f g h A x (zSeq (j + 1)) ≤ pdDistMinus φP φD A τ σ x z (xSeq j) (zSeq j) -
        pdDistMinus φP φD A τ σ x z (xSeq (j + 1)) (zSeq (j + 1)) := fun j ↦ by
    obtain ⟨hp_step, hd_step⟩ :=
      isBregmanPrimalCVStep_iff.1 ((isBregmanPrimalCVSeq_iff.1 hseq).2.2 j)
    have hp_div : (f (xSeq (j + 1))).toReal - (f x).toReal ≤
        τ⁻¹ * (bregmanDist φP x (xSeq j) - bregmanDist φP (xSeq (j + 1)) (xSeq j) -
          bregmanDist φP x (xSeq (j + 1))) +
          ⟪ContinuousLinearMap.adjoint A (zSeq j), x - xSeq (j + 1)⟫_ℝ +
          ⟪gradient h (xSeq j), x - xSeq (j + 1)⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left (bregmanProx_smul_three_point hφP_conv hφP_diff
        hf_in.ne_bot hf_in.convex_epigraph hτ (hint_seq j).1 hp_step hx_dom) (inv_nonneg.2 hτ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, mul_add, real_inner_smul_left,
        ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, inner_add_left] at hm; linarith
    have hd_div : (fenchelConjugate (innerₗ _) g (zSeq (j + 1))).toReal -
        (fenchelConjugate (innerₗ _) g z).toReal ≤
        σ⁻¹ * (bregmanDist φD z (zSeq j) - bregmanDist φD (zSeq (j + 1)) (zSeq j) -
          bregmanDist φD z (zSeq (j + 1))) - ⟪A (2 • xSeq (j + 1) - xSeq j), z - zSeq (j +
            1)⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left (bregmanProx_smul_three_point hφD_conv hφD_diff
        hgs_in.ne_bot hgs_in.convex_epigraph hσ (hint_seq j).2 hd_step hz_dom) (inv_nonneg.2 hσ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_add, inner_neg_left,
        real_inner_smul_left, mul_neg, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul,
        ← sub_eq_add_neg] at hm; exact hm
    have htan : h (xSeq (j + 1)) - h x + ⟪gradient h (xSeq j), x - xSeq (j + 1)⟫_ℝ ≤
        h (xSeq (j + 1)) - h (xSeq j) - ⟪gradient h (xSeq j), xSeq (j + 1) - xSeq j⟫_ℝ := by
      have hup : 0 ≤ h x - h (xSeq j) - ⟪gradient h (xSeq j), x - xSeq j⟫_ℝ := by
        rw [expH_bregman_eq]; positivity
      rw [show ⟪gradient h (xSeq j), x - xSeq (j + 1)⟫_ℝ = ⟪gradient h (xSeq j), x - xSeq j⟫_ℝ -
        ⟪gradient h (xSeq j), xSeq (j + 1) - xSeq j⟫_ℝ by rw [← inner_sub_right]; congr 1; abel]
      linarith
    have hcross : ⟪ContinuousLinearMap.adjoint A (zSeq j), x - xSeq (j + 1)⟫_ℝ -
        ⟪A (2 • xSeq (j + 1) - xSeq j), z - zSeq (j + 1)⟫_ℝ +
        ⟪z, A (xSeq (j + 1))⟫_ℝ - ⟪zSeq (j + 1), A x⟫_ℝ =
        -⟪z - zSeq j, A (x - xSeq j)⟫_ℝ + ⟪z - zSeq (j + 1), A (x - xSeq (j + 1))⟫_ℝ +
          ⟪zSeq (j + 1) - zSeq j, A (xSeq (j + 1) - xSeq j)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (z - zSeq (j + 1)) (A (2 • xSeq (j + 1) - xSeq j)), two_smul]
      simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_right]; ring
    have hd_pcv_nn : 0 ≤ pdDistPrimalCV φP φD h A τ σ (xSeq (j + 1)) (zSeq (j + 1))
        (xSeq j) (zSeq j) := by
      have hsc := isBregmanStrongConvexOn_iff.1 (isBregmanStrongConvexOn_negEntropyKernel_l1 n)
        (xSeq (j + 1)) ⟨Convex.mem_simplexHyperplane_iff.2
            (Convex.mem_probSimplex_iff.1 (hsim (j + 1))).2, interior_subset (hint_seq (j + 1)).1⟩
        (xSeq j) ⟨Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 (hsim j)).2,
          (hint_seq j).1⟩
      have hcoeff : σ * (dualPairOpNorm EuclideanSpace.l1Norm norm A) ^ 2 / 2 + entryMaxGram C / 2 ≤
          1 / (2 * τ) := by rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)]; linarith
      have hsc' := mul_le_mul_of_nonneg_left hsc (inv_nonneg.2 hτ.le)
      have hquad := mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg (EuclideanSpace.l1Norm (xSeq (j + 1) - xSeq j)))
      rw [pdDistPrimalCV_def, pdDistMinus_def, bregmanDist_halfNormSq]
      linarith [expH_l1_quad_upper C b (xSeq (j + 1)) (xSeq j),
        inner_diffOp_le_amgm hσ (x := xSeq (j + 1)) (x' := xSeq j) (z := zSeq (j + 1)) (z' :=
          zSeq j),
        le_abs_self ⟪zSeq (j + 1) - zSeq j, A (xSeq (j + 1) - xSeq j)⟫_ℝ,
        show (1 / (2 * τ)) * (EuclideanSpace.l1Norm (xSeq (j + 1) - xSeq j)) ^ 2 =
          τ⁻¹ * ((1 / 2 : ℝ) * (EuclideanSpace.l1Norm (xSeq (j + 1) - xSeq j)) ^ 2) by ring,
        show σ⁻¹ * ((1 / 2 : ℝ) * ‖zSeq (j + 1) - zSeq j‖ ^ 2) =
          (1 / (2 * σ)) * ‖zSeq (j + 1) - zSeq j‖ ^ 2 by ring]
    rw [lagrangian_apply, lagrangian_apply, pdDistMinus_def, pdDistMinus_def]
    rw [pdDistPrimalCV_def, pdDistMinus_def] at hd_pcv_nn; linarith
  set D : ℕ → ℝ := fun j ↦ pdDistMinus φP φD A τ σ x z (xSeq j) (zSeq j)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hjensen_x : lagrangian f g h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A (xSeq i) z := by
    have hj := (lagrangian_convex_left (g := g) A hf_in.ne_bot hf_in.convex_epigraph
      (convexOn_expH Cop b) z).map_sum_le (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w
        (fun i hi ↦ ⟨(heff_seq i (Finset.mem_Icc.1 hi).1).1.1, mem_univ _⟩)
    rw [← Finset.smul_sum] at hj; simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hjensen_z : (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A x (zSeq i) ≤
      lagrangian f g h A x ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) := by
    have hj := (lagrangian_concave_right (f := f) (h := h) A ⟨0, by simp [expG_apply]⟩
      x).le_map_sum (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w
        (fun i hi ↦ (heff_seq i (Finset.mem_Icc.1 hi).1).2.1)
    rw [← Finset.smul_sum (r := (k : ℝ)⁻¹) (f := zSeq)] at hj
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hsum_le : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m,
      (lagrangian f g h A (xSeq i) z - lagrangian f g h A x (zSeq i)) ≤ D 0 - D m := fun m ↦ by
    induction m with | zero => simp | succ p ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]; linarith [ih, h1step p]
  have hpm : ∀ j : ℕ, |⟪z - zSeq j, A (x - xSeq j)⟫_ℝ| ≤
      τ⁻¹ * bregmanDist φP x (xSeq j) + (1 / (2 * σ)) * ‖z - zSeq j‖ ^ 2 := fun j ↦ by
    have hsc := mul_le_mul_of_nonneg_left (isBregmanStrongConvexOn_iff.1
      (isBregmanStrongConvexOn_negEntropyKernel_l1 n) x
      ⟨Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 hx).2, hx_dom.2⟩
      (xSeq j) ⟨Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 (hsim j)).2,
        (hint_seq j).1⟩) (inv_nonneg.2 hτ.le)
    have hmul : σ * (dualPairOpNorm EuclideanSpace.l1Norm norm A) ^ 2 / 2 ≤ 1 / (2 * τ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)]
      linarith [hstep.mul_opNorm_sq_le_one (entryMaxGram_nonneg C)]
    have h1 := mul_le_mul_of_nonneg_right hmul (sq_nonneg (EuclideanSpace.l1Norm (x - xSeq j)))
    linarith [inner_diffOp_le_amgm hσ (x := x) (x' := xSeq j) (z := z) (z' := zSeq j),
      show (1 / (2 * τ)) * (EuclideanSpace.l1Norm (x - xSeq j)) ^ 2 =
        τ⁻¹ * ((1 / 2 : ℝ) * (EuclideanSpace.l1Norm (x - xSeq j)) ^ 2) by ring]
  have hDk_nn : 0 ≤ D k := by
    dsimp [D]; rw [pdDistMinus_def, bregmanDist_halfNormSq]; linarith [(abs_le.1 (hpm k)).2,
      show σ⁻¹ * ((1 / 2 : ℝ) * ‖z - zSeq k‖ ^ 2) = (1 / (2 * σ)) * ‖z - zSeq k‖ ^ 2 by ring]
  have hD0_le : D 0 ≤ 2 * (τ⁻¹ * bregmanDist φP x (xSeq 0) +
      (1 / (2 * σ)) * ‖z - zSeq 0‖ ^ 2) := by
    dsimp [D]; rw [pdDistMinus_def, bregmanDist_halfNormSq]; linarith [(abs_le.1 (hpm 0)).1,
      show σ⁻¹ * ((1 / 2 : ℝ) * ‖z - zSeq 0‖ ^ 2) = (1 / (2 * σ)) * ‖z - zSeq 0‖ ^ 2 by ring]
  have hdiff_sum : (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A (xSeq i) z -
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A x (zSeq i) = (k : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 k, (lagrangian f g h A (xSeq i) z - lagrangian f g h A x (zSeq i)) := by
    rw [Finset.sum_sub_distrib, mul_sub]
  linarith [mul_le_mul_of_nonneg_left ((hsum_le k).trans (by linarith : D 0 - D k ≤ D 0)
      |>.trans hD0_le) (inv_nonneg.2 hk_pos.le),
    show (k : ℝ)⁻¹ * (2 * (τ⁻¹ * bregmanDist φP x (xSeq 0) + (1 / (2 * σ)) * ‖z - zSeq 0‖ ^ 2)) =
      (2 / (k : ℝ)) * (τ⁻¹ * bregmanDist φP x (xSeq 0) + (1 / (2 * σ)) * ‖z - zSeq 0‖ ^ 2) by ring]

end SimplexLocalizedPrimalCV

section ClosedFormProxesAndSetup

/-- Closed-form entropic Bregman proximal update on the unit simplex. -/
def entropicSimplexProx {n : ℕ} (y a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (y i * Real.exp (-a i)) / ∑ j : Fin n, y j * Real.exp (-a j)

theorem entropicSimplexProx_def {n : ℕ} (y a : EuclideanSpace ℝ (Fin n)) :
    entropicSimplexProx y a = WithLp.toLp 2 fun i : Fin n ↦
      (y i * Real.exp (-a i)) / ∑ j : Fin n, y j * Real.exp (-a j) := (rfl)

@[simp, grind =] theorem entropicSimplexProx_apply {n : ℕ} (y a : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    entropicSimplexProx y a i = (y i * Real.exp (-a i)) / ∑ j : Fin n, y j * Real.exp (-a j) :=
  (rfl)

theorem entropicSimplexProx_mem_unitSimplex {n : ℕ} (hn : 1 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ i : Fin n, 0 < y i) (a : EuclideanSpace ℝ (Fin n)) :
    entropicSimplexProx y a ∈ Convex.probSimplex (Fin n) ∧
      ∀ i : Fin n, 0 < entropicSimplexProx y a i := by
  have hS : 0 < ∑ j : Fin n, y j * Real.exp (-a j) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hy j) (Real.exp_pos _)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : ∀ i : Fin n, 0 < entropicSimplexProx y a i := fun i ↦ by
    rw [entropicSimplexProx_apply]; exact div_pos (mul_pos (hy i) (Real.exp_pos _)) hS
  refine ⟨Convex.mem_probSimplex_iff.2 ⟨fun i ↦ (hpos i).le, ?_⟩, hpos⟩
  simp only [entropicSimplexProx_apply, ← Finset.sum_div]; exact div_self hS.ne'

private lemma inner_single_one {n : ℕ} (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), w⟫_ℝ = w i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm]) (by simp)]; simp

private lemma coe_mul_expF_eq (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (fun u : EuclideanSpace ℝ (Fin n) ↦ (τ : EReal) * expF n u) = expF n := by
  ext u; by_cases hu : u ∈ Convex.simplexHyperplane (Fin n)
  · simp [expF_apply, VariationalAnalysis.charIndicator_of_mem hu]
  · simp [expF_apply, VariationalAnalysis.charIndicator_of_notMem hu, EReal.coe_mul_top_of_pos hτ]

/-- Closed-form characterization of the entropic Bregman proximal operator for `expF n`. -/
theorem isBregmanProx_negEntropyKernel_expF_iff {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ i : Fin n, 0 < y i)
    (a xHat : EuclideanSpace ℝ (Fin n)) :
    IsBregmanProx (negEntropyKernel n) (fun u ↦ (τ : EReal) * expF n u) y a xHat ↔
      xHat = entropicSimplexProx y a := by
  obtain ⟨hφ_conv, hφ_diff⟩ := negEntropyKernel_conv_diff n
  have hf_in := inGamma0_expF hn
  rw [coe_mul_expF_eq n hτ, isBregmanProx_iff_mem_subdifferential hφ_conv hφ_diff hf_in.ne_bot
    hf_in.convex_epigraph (by rw [interior_effDom_negEntropyKernel]; exact hy) a xHat,
    interior_effDom_negEntropyKernel, expF_def,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  have hgrad_y : gradient (fun z ↦ (negEntropyKernel n z).toReal) y =
      WithLp.toLp 2 fun i : Fin n ↦ Real.log (y i) :=
    (hasGradientAt_negEntropyKernel_toReal hy).gradient
  constructor
  · rintro ⟨hxpos, hxs, hnormal⟩
    have hxgrad : gradient (fun z ↦ (negEntropyKernel n z).toReal) xHat =
        WithLp.toLp 2 fun i : Fin n ↦ Real.log (xHat i) :=
      (hasGradientAt_negEntropyKernel_toReal hxpos).gradient
    have hdiff_eval : ∀ i j : Fin n,
        (Real.log (y i) - Real.log (xHat i) - a i) -
          (Real.log (y j) - Real.log (xHat j) - a j) ≤ 0 := fun i j ↦ by
      have hmem : xHat + EuclideanSpace.single i 1 - EuclideanSpace.single j 1 ∈
          Convex.simplexHyperplane (Fin n) := by
        rw [Convex.mem_simplexHyperplane_iff]
        simp only [PiLp.add_apply, PiLp.sub_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Convex.mem_simplexHyperplane_iff.1 hxs,
          Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp),
          Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp)]; simp
      have hle := hnormal _ hmem
      rw [innerₗ_apply_apply, hgrad_y, hxgrad,
        show xHat + EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) - xHat =
          EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) by abel,
        inner_sub_left, inner_single_one, inner_single_one] at hle
      simpa [PiLp.sub_apply] using hle
    let i₀ : Fin n := ⟨0, hn⟩; let c : ℝ := Real.log (y i₀) - Real.log (xHat i₀) - a i₀
    have hexp : ∀ i : Fin n, xHat i = Real.exp (-c) * (y i * Real.exp (-a i)) := fun i ↦ by
      have hlog : Real.log (xHat i) = Real.log (y i) - a i - c := by
        linarith [hdiff_eval i i₀, hdiff_eval i₀ i]
      rw [← Real.exp_log (hxpos i), hlog,
        show Real.log (y i) - a i - c = (-c) + (Real.log (y i) + -a i) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (hy i)]
    have hsum_exp : Real.exp (-c) * ∑ j : Fin n, y j * Real.exp (-a j) = 1 := by
      rw [Finset.mul_sum]; convert Convex.mem_simplexHyperplane_iff.1 hxs using 2 with i
      exact (hexp i).symm
    ext i; rw [entropicSimplexProx_apply, hexp i, eq_inv_of_mul_eq_one_left hsum_exp,
      inv_mul_eq_div]
  · rintro rfl
    obtain ⟨hsimp, hpos⟩ := entropicSimplexProx_mem_unitSimplex hn hy a
    have hxgrad : gradient (fun z ↦ (negEntropyKernel n z).toReal) (entropicSimplexProx y a) =
        WithLp.toLp 2 fun i : Fin n ↦ Real.log (entropicSimplexProx y a i) :=
      (hasGradientAt_negEntropyKernel_toReal hpos).gradient
    refine ⟨hpos, Convex.mem_simplexHyperplane_iff.2 (Convex.mem_probSimplex_iff.1 hsimp).2,
      fun x hx ↦ ?_⟩
    let S : ℝ := ∑ j : Fin n, y j * Real.exp (-a j)
    have hS : 0 < S := Finset.sum_pos (fun j _ ↦ mul_pos (hy j) (Real.exp_pos _))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [innerₗ_apply_apply, hgrad_y, hxgrad, PiLp.inner_apply]
    have hterm : ∀ i : Fin n, ⟪(x - entropicSimplexProx y a) i,
          (WithLp.toLp 2 (fun l ↦ Real.log (y l)) -
            WithLp.toLp 2 (fun l ↦ Real.log (entropicSimplexProx y a l)) - a) i⟫_ℝ =
        Real.log S * (x i - entropicSimplexProx y a i) := fun i ↦ by
      change (Real.log (y i) - Real.log ((y i * Real.exp (-a i)) / S) - a i) *
          (x i - entropicSimplexProx y a i) = _
      rw [Real.log_div (mul_pos (hy i) (Real.exp_pos _)).ne' hS.ne',
        Real.log_mul (hy i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Convex.mem_simplexHyperplane_iff.1 hx, (Convex.mem_probSimplex_iff.1 hsimp).2]
    ring_nf; exact le_rfl

private lemma projLinfBall_apply {k : ℕ} (lam : ℝ) (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    Optimization.projLinfBall lam z i = max (-lam) (min lam (z i)) :=
  Optimization.projBox_apply _ _ z i

private lemma norm_sq_le_zero_of_variational {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u c z₁ : E}
    (h1 : ⟪u - c, z₁ - c⟫_ℝ ≤ 0) (h2 : ⟪u - z₁, c - z₁⟫_ℝ ≤ 0) : z₁ = c := by
  have hnorm : ‖c - z₁‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hl : c - z₁ = (u - z₁) - (u - c) := by abel
    have hid : ⟪c - z₁, c - z₁⟫_ℝ = ⟪u - z₁, c - z₁⟫_ℝ + ⟪u - c, z₁ - c⟫_ℝ := by
      nth_rw 1 [hl]; rw [inner_sub_left, sub_eq_add_neg, ← inner_neg_right, neg_sub]
    linarith
  exact (eq_of_sub_eq_zero (norm_eq_zero.1 (le_antisymm
    (by nlinarith [norm_nonneg (c - z₁)]) (norm_nonneg _)))).symm

/-- Closed-form Euclidean Bregman proximal operator for the conjugate of the `ℓ₁` penalty. -/
theorem isBregmanProx_halfNormSq_fenchelConjugate_expG_iff {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {σ : ℝ} (hσ : 0 < σ) (z₀ w z₁ : EuclideanSpace ℝ (Fin k)) :
    IsBregmanProx halfNormSq (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ _) (expG k lam) v)
        z₀ (-(σ • w)) z₁ ↔ z₁ = Optimization.projLinfBall lam (z₀ + σ • w) := by
  let B : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ i : Fin k, |z i| ≤ lam}
  have hconj := fenchelConjugate_expG k lam
  have hmul_eq : (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ _) (expG k lam) v) =
      charIndicator B := by
    rw [hconj]; ext v; by_cases hv : v ∈ B
    · rw [VariationalAnalysis.charIndicator_of_mem hv, mul_zero]
    · rw [VariationalAnalysis.charIndicator_of_notMem hv, EReal.coe_mul_top_of_pos hσ]
  obtain ⟨hdom, hconv, hdiff, hgrad⟩ := halfNormSq_conv_diff (E := EuclideanSpace ℝ (Fin k))
  have hB_in := (inGamma0_expG k hlam).fenchelConjugate; rw [hconj] at hB_in
  rw [hmul_eq, isBregmanProx_iff_mem_subdifferential hconv hdiff hB_in.ne_bot hB_in.convex_epigraph
    (by rw [hdom, interior_univ]; trivial) (-(σ • w)) z₁, hdom, interior_univ,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  simp only [mem_univ, true_and, hgrad, sub_neg_eq_add]
  let u := z₀ + σ • w; let c := Optimization.projLinfBall lam u
  have hc_mem : c ∈ B := fun i ↦ by
    dsimp [c]; rw [projLinfBall_apply]; exact abs_le.2 ⟨le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
  have hc_var : ∀ z ∈ B, ⟪u - c, z - c⟫_ℝ ≤ 0 := fun z hz ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
    change (z i - c i) * (u i - c i) ≤ 0
    have hzi := abs_le.1 (hz i); dsimp [c]; rw [projLinfBall_apply]
    rcases lt_or_ge lam (u i) with hgt | hle
    · rw [min_eq_left hgt.le, max_eq_right (by linarith)]; nlinarith
    · rcases lt_or_ge (u i) (-lam) with hlt | hge
      · rw [min_eq_right hle, max_eq_left hlt.le]; nlinarith
      · rw [min_eq_right hle, max_eq_right hge]; simp
  constructor
  · rintro ⟨hz1B, hvar⟩; have h2 := hvar c hc_mem
    rw [innerₗ_apply_apply, real_inner_comm, show z₀ - z₁ + σ • w = u - z₁ by dsimp [u]; abel] at h2
    exact norm_sq_le_zero_of_variational (hc_var z₁ hz1B) h2
  · rintro rfl; refine ⟨hc_mem, fun z hz ↦ ?_⟩
    rw [innerₗ_apply_apply, real_inner_comm, show z₀ - c + σ • w = u - c by dsimp [u]; abel]
    exact hc_var z hz

/-- Closed-form Euclidean proximal operator `prox_{σ g⋆}` of the conjugate of `expG k lam`. -/
theorem proximalOp_fenchelConjugate_expG {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {σ : ℝ≥0} (hσ : 0 < σ) (z : EuclideanSpace ℝ (Fin k)) :
    proximalOp (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin k))) (expG k lam)) σ z =
      Optimization.projLinfBall lam z := by
  have h1 := (isBregmanProx_halfNormSq_smul_iff (inGamma0_expG k hlam).fenchelConjugate hσ z 0
    (Optimization.projLinfBall lam z)).1
  have h2 := (isBregmanProx_halfNormSq_fenchelConjugate_expG_iff hlam (NNReal.coe_pos.2 hσ) z 0
    (Optimization.projLinfBall lam z)).2 (by simp)
  rw [smul_zero, sub_zero] at h1; exact (h1 (by simpa using h2)).symm

/-- Closed-form Euclidean Bregman proximal operator for `expF n`. -/
theorem isBregmanProx_halfNormSq_expF_iff {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (y a xHat : EuclideanSpace ℝ (Fin n)) :
    IsBregmanProx halfNormSq (fun u ↦ (τ : EReal) * expF n u) y a xHat ↔
      xHat = PDE.simplexHyperplaneProj (y - a) := by
  obtain ⟨hdom, hconv, hdiff, hgrad⟩ := halfNormSq_conv_diff (E := EuclideanSpace ℝ (Fin n))
  have hf_in := inGamma0_expF hn
  rw [coe_mul_expF_eq n hτ, isBregmanProx_iff_mem_subdifferential hconv hdiff hf_in.ne_bot
    hf_in.convex_epigraph (by rw [hdom, interior_univ]; trivial) a xHat, hdom, interior_univ,
    expF_def, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  simp only [mem_univ, true_and, hgrad]
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  let u := y - a; let c := PDE.simplexHyperplaneProj u
  have hc_mem : c ∈ Convex.simplexHyperplane (Fin n) := PDE.simplexHyperplaneProj_mem u
  have hc_var : ∀ z ∈ Convex.simplexHyperplane (Fin n), ⟪u - c, z - c⟫_ℝ = 0 := fun z hz ↦ by
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin n, ⟪(u - c) i, (z - c) i⟫_ℝ =
        ((∑ j : Fin n, u j - 1) / (n : ℝ)) * (z i - c i) := fun i ↦ by
      change (z i - c i) * (u i - c i) = _
      dsimp only [c]; rw [PDE.simplexHyperplaneProj_apply, Fintype.card_fin]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Convex.mem_simplexHyperplane_iff.1 hz, Convex.mem_simplexHyperplane_iff.1 hc_mem]; ring
  constructor
  · rintro ⟨hxH, hvar⟩; have h2 := hvar c hc_mem
    rw [innerₗ_apply_apply, real_inner_comm, show y - xHat - a = u - xHat by dsimp [u]; abel] at h2
    exact norm_sq_le_zero_of_variational (hc_var xHat hxH).le h2
  · rintro rfl; refine ⟨hc_mem, fun z hz ↦ ?_⟩
    rw [innerₗ_apply_apply, real_inner_comm, show y - c - a = u - c by dsimp [u]; abel, hc_var z hz]

/-- Exact Condat–Vũ stepsize choice with equality for `3 ≤ n` and positive `L₁ = entryMaxGram C`. -/
theorem condatVuStepCond_expSetup {m n : ℕ} (hn : 3 ≤ n) (C : Matrix (Fin m) (Fin n) ℝ)
    (hL : 0 < entryMaxGram C) :
    CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp n) (entryMaxGram C)
        (1 / (2 * entryMaxGram C)) (entryMaxGram C / 2) ∧
      (entryMaxGram C / 2) * (1 / (2 * entryMaxGram C)) *
          (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 +
        (1 / (2 * entryMaxGram C)) * entryMaxGram C = 1 := by
  have heq : (entryMaxGram C / 2) * (1 / (2 * entryMaxGram C)) *
      (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 +
      (1 / (2 * entryMaxGram C)) * entryMaxGram C = 1 := by
    rw [dualPairOpNorm_l1_norm_diffOp hn, Real.sq_sqrt (by norm_num)]; field_simp [hL.ne']; ring
  exact ⟨condatVuStepCond_iff.2 ⟨by positivity, by positivity, heq.le⟩, heq⟩

/-- Exact Bregman PD3O stepsize choice for positive `L₂ = spectralSq C`. -/
theorem bregmanPD3OStepCond_expSetup {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hL : 0 < spectralSq C) :
    BregmanPD3OStepCond norm (diffOp n) (spectralSq C) (1 / spectralSq C) (spectralSq C / 4) := by
  rw [bregmanPD3OStepCond_iff, dualPairOpNorm_eq_norm]
  refine ⟨by positivity, by positivity, ?_, le_rfl⟩
  have hnorm_sq : ‖diffOp n‖ ^ 2 ≤ 4 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_diffOp_le_two n) 2,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hmul := mul_le_mul_of_nonneg_left hnorm_sq
    (by positivity : 0 ≤ (spectralSq C / 4) * (1 / spectralSq C))
  have hid : (spectralSq C / 4) * (1 / spectralSq C) * 4 = 1 := by field_simp [hL.ne']
  linarith

end ClosedFormProxesAndSetup

end Papers.arxiv_2203_00252

end

end
