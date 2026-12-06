/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chau, Ben Weinkove, "Instantaneous
   convexity breaking for the quasi-static droplet model", arXiv:2210.12281 (v1),
   https://arxiv.org/abs/2210.12281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Flat-Boundary Harmonic Half-Ball Gradient Barrier

Formalizes the quadratic harmonic barrier and flat-boundary normal derivative estimate supporting
Chau and Weinkove, *Instantaneous convexity breaking for the quasi-static droplet model*
(`arXiv:2210.12281v1`, `main.tex`, Section 3, line 274).

Using the quadratic harmonic barrier
`φ p = M * ((p 0 - x) ^ 2 / R ^ 2 + 4 * p 1 / R - p 1 ^ 2 / R ^ 2)` on the upper half-ball
`H = ball (x, 0) R ∩ {p | 0 < p 1}`, any nonnegative bounded harmonic function `w` on `H`
continuous up to `closure H` and vanishing on the flat boundary `[x - R, x + R] × {0}` whose
gradient `grad_w` on `H` extends continuously within `H` to `(x, 0)` satisfies
`grad_w (x, 0) 0 = 0`, `0 ≤ grad_w (x, 0) 1 ≤ 4 * M / R`, and `‖grad_w (x, 0)‖ ≤ 4 * M / R`.

## Main declarations

* `Papers.arxiv_2210_12281.harmonic_halfBall_normal_deriv_eq_and_bound`: componentwise
  tangential vanishing (`grad_w (x, 0) 0 = 0`) and normal derivative bound
  (`0 ≤ grad_w (x, 0) 1 ≤ 4 * M / R`).
* `Papers.arxiv_2210_12281.harmonic_halfBall_normal_deriv_bound`: Euclidean norm bound
  `‖grad_w (x, 0)‖ ≤ 4 * M / R`.

## Source correspondence

* `main.tex`, Section 3 (line 274): flat-boundary harmonic
  gradient estimate used for uniform boundary gradient control along the flat bottom segment.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12281

open Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian RealInnerProductSpace

private lemma coord_proj_continuous (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coord_proj_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have h : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) = L := rfl
  rw [h]
  exact L.contDiff

section HalfBallBarrier

private lemma halfBall_closure_and_interior (x R : ℝ) (hR : 0 < R) :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
    let H : Set (EuclideanSpace ℝ (Fin 2)) := ball p₀ R ∩ {p | 0 < p 1}
    closure H = closedBall p₀ R ∩ {p | 0 ≤ p 1} ∧ interior (closure H) = H := by
  intro p₀ H
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_one : e₁ 1 = 1 := by simp [e₁]
  have hcl : closure H = closedBall p₀ R ∩ {p | 0 ≤ p 1} := by
    refine Subset.antisymm ?_ ?_
    · exact closure_minimal
        (fun _ hp ↦ ⟨ball_subset_closedBall hp.1, show (0 : ℝ) ≤ _ from hp.2.le⟩)
        (isClosed_closedBall.inter (isClosed_le continuous_const (coord_proj_continuous 1)))
    · intro p ⟨hp_cb, hp_nonneg⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let q : EuclideanSpace ℝ (Fin 2) := p₀ + (R / 2) • e₁
      let t : ℝ := min (1 / 2) (ε / (2 * (‖q - p‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let pt : EuclideanSpace ℝ (Fin 2) := (1 - t) • p + t • q
      refine ⟨pt, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hdiff : pt - p₀ = (1 - t) • (p - p₀) + t • (q - p₀) := by
          rw [show pt - p₀ = ((1 - t) • p + t • q) - ((1 - t) • p₀ + t • p₀) by
            rw [← add_smul, sub_add_cancel, one_smul]]
          rw [smul_sub, smul_sub]; abel
        have hpn : ‖p - p₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hp_cb
        have hqn : ‖q - p₀‖ = R / 2 := by
          simp only [q, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hR).le,
            he₁_norm, mul_one]
        have hle := hdiff ▸ norm_add_le ((1 - t) • (p - p₀)) (t • (q - p₀))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht_pos.le, hqn] at hle
        nlinarith
      · have hq1 : q 1 = R / 2 := by simp [q, p₀, e₁, PiLp.add_apply, PiLp.smul_apply]
        have hpt1 : pt 1 = (1 - t) * p 1 + t * q 1 := by simp [pt, PiLp.add_apply, PiLp.smul_apply]
        change 0 < pt 1; rw [hpt1, hq1]; have : 0 ≤ p 1 := hp_nonneg; nlinarith
      · have hsub : p - pt = t • (p - q) := by
          rw [show p - pt = (1 : ℝ) • p - ((1 - t) • p + t • q) by simp [pt]]
          rw [sub_add_eq_sub_sub, ← sub_smul, show (1 - (1 - t) : ℝ) = t by ring, smul_sub]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev p q]
        have ht_le : t ≤ ε / (2 * (‖q - p‖ + 1)) := min_le_right _ _
        have h1 : t * ‖q - p‖ ≤ ε / (2 * (‖q - p‖ + 1)) * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        have h2 : ε / (2 * (‖q - p‖ + 1)) * ‖q - p‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (q - p)]
        exact h1.trans_lt h2
  have hint : interior (closure H) = H := by
    refine Subset.antisymm ?_ (interior_maximal subset_closure
      (isOpen_ball.inter (isOpen_lt continuous_const (coord_proj_continuous 1))))
    intro p hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hsub : ball p δ ⊆ closedBall p₀ R ∩ {w | 0 ≤ w 1} :=
      hball.trans (interior_subset.trans hcl.subset)
    have hp1_pos : 0 < p 1 := by
      have hmem : p - (δ / 2) • e₁ ∈ ball p δ := by
        rw [mem_ball, dist_eq_norm, show p - (δ / 2) • e₁ - p = -((δ / 2) • e₁) by abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]
        linarith
      have h0 : 0 ≤ (p - (δ / 2) • e₁) 1 := (hsub hmem).2
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₁_one, mul_one] at h0
      linarith
    have hp_ball : p ∈ ball p₀ R := by
      rw [mem_ball, dist_eq_norm]
      rcases eq_or_ne p p₀ with rfl | hne
      · simpa using hR
      · have hpn : 0 < ‖p - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hmul : δ / (2 * ‖p - p₀‖) * ‖p - p₀‖ = δ / 2 := by field_simp [hpn.ne']
        let w := p + (δ / (2 * ‖p - p₀‖)) • (p - p₀)
        have hw_mem : w ∈ ball p δ := by
          rw [mem_ball, dist_eq_norm, show w - p = (δ / (2 * ‖p - p₀‖)) • (p - p₀) by simp [w],
            norm_smul, Real.norm_of_nonneg (by positivity), hmul]
          linarith
        have hw_cb : ‖w - p₀‖ ≤ R := by
          simpa [mem_closedBall, dist_eq_norm] using (hsub hw_mem).1
        have hw_eq : w - p₀ = (1 + δ / (2 * ‖p - p₀‖)) • (p - p₀) := by
          simp only [w]; rw [add_sub_right_comm, add_smul, one_smul]
        rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, hmul] at hw_cb
        linarith
    exact ⟨hp_ball, hp1_pos⟩
  exact ⟨hcl, hint⟩

private lemma halfBall_quadratic_barrier_le {x R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_cont : ContinuousOn w (closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1})))
    (hw_cd : ContDiffOn ℝ 2 w (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}))
    (hw_harm : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, Δ w p = 0)
    (hw_bdry : ∀ s ∈ Icc (x - R) (x + R), w (WithLp.toLp 2 ![s, 0]) = 0)
    (hw_bdd : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, 0 ≤ w p ∧ w p ≤ M) :
    ∀ p ∈ closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}),
      w p ≤ M * ((p 0 - x) ^ 2 / R ^ 2 + 4 * p 1 / R - p 1 ^ 2 / R ^ 2) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := ball p₀ R ∩ {p | 0 < p 1}
  obtain ⟨hcl, hint⟩ := halfBall_closure_and_interior x R hR
  have hH_open : IsOpen H :=
    isOpen_ball.inter (isOpen_lt continuous_const (coord_proj_continuous 1))
  have hw_cl_bdd : ∀ p ∈ closure H, 0 ≤ w p ∧ w p ≤ M := fun p hp ↦ by
    have hlim : Tendsto w (𝓝[H] p) (𝓝 (w p)) :=
      (hw_cont p hp).mono_left (nhdsWithin_mono p subset_closure)
    have hne : NeBot (𝓝[H] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
    exact isClosed_Icc.mem_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun q hq ↦ hw_bdd q hq)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ M * ((p 0 - x) ^ 2 / R ^ 2 + 4 * p 1 / R - p 1 ^ 2 / R ^ 2)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have hp0 := coord_proj_contDiff 0
    have hp1 := coord_proj_contDiff 1
    exact contDiff_const.mul
      ((((((hp0.sub contDiff_const).pow 2).div_const (R ^ 2)).add
        ((contDiff_const.mul hp1).div_const R))).sub ((hp1.pow 2).div_const (R ^ 2)))
  have hφ_harm : ∀ p : EuclideanSpace ℝ (Fin 2), Δ φ p = 0 := fun p ↦ by
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    have hfd : ∀ q, fderiv ℝ φ q =
        (2 * M / R ^ 2 * (L₀ q - x)) • L₀ + (4 * M / R - 2 * M / R ^ 2 * L₁ q) • L₁ := fun q ↦ by
      have h0 := L₀.hasFDerivAt (x := q)
      have h1 := L₁.hasFDerivAt (x := q)
      have ha0 : HasFDerivAt (fun y ↦ (L₀ y - x) ^ 2 / R ^ 2)
          ((2 * (L₀ q - x) / R ^ 2) • L₀) q := by
        refine (((h0.sub_const x).pow 2).const_mul (R ^ 2)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [div_eq_inv_mul]) |>.congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      have ha1 : HasFDerivAt (fun y ↦ 4 * L₁ y / R) ((4 / R) • L₁) q := by
        refine ((h1.const_mul 4).const_mul R⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [div_eq_inv_mul]) |>.congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      have ha2 : HasFDerivAt (fun y ↦ (L₁ y) ^ 2 / R ^ 2) ((2 * L₁ q / R ^ 2) • L₁) q := by
        refine ((h1.pow 2).const_mul (R ^ 2)⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [div_eq_inv_mul]) |>.congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      refine (((ha0.add ha1).sub ha2).const_mul M).fderiv.trans ?_
      ext v; simp [smul_eq_mul]; ring
    have hd₀ : fderiv ℝ (fun q ↦ fderiv ℝ φ q e₀) p e₀ = 2 * M / R ^ 2 := by
      have hfun : (fun q ↦ fderiv ℝ φ q e₀) = fun q ↦ 2 * M / R ^ 2 * (L₀ q - x) := by
        funext q; rw [hfd q]; simp [e₀, L₀, L₁]
      rw [hfun, (((L₀.hasFDerivAt (x := p)).sub_const x).const_mul (2 * M / R ^ 2)).fderiv]
      simp [e₀, L₀]
    have hd₁ : fderiv ℝ (fun q ↦ fderiv ℝ φ q e₁) p e₁ = -(2 * M / R ^ 2) := by
      have hfun : (fun q ↦ fderiv ℝ φ q e₁) = fun q ↦ 4 * M / R - 2 * M / R ^ 2 * L₁ q := by
        funext q; rw [hfd q]; simp [e₁, L₀, L₁]
      rw [hfun]
      have hd : HasFDerivAt (fun q ↦ 4 * M / R - 2 * M / R ^ 2 * L₁ q)
          (-(2 * M / R ^ 2) • L₁) p := by
        refine ((hasFDerivAt_const (4 * M / R) p).sub
          ((L₁.hasFDerivAt (x := p)).const_mul (2 * M / R ^ 2))).congr_fderiv ?_
        ext v; simp [smul_eq_mul]
      rw [hd.fderiv]; simp [e₁, L₁]
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ φ) p :=
      (hφ_cd.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hlap :=
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff2
    rw [Fin.sum_univ_two] at hlap
    have hb0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 = e₀ := by ext i; simp [e₀]
    have hb1 : EuclideanSpace.basisFun (Fin 2) ℝ 1 = e₁ := by ext i; simp [e₁]
    rw [hb0, hb1, hd₀, hd₁] at hlap
    linarith
  have hK : IsCompact (closure H) := by
    rw [hcl]
    exact (isCompact_closedBall p₀ R).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_le continuous_const (coord_proj_continuous 1)))
      inter_subset_left
  refine fun p hp ↦ TauCeti.le_of_laplacian_le_of_le_frontier hK hw_cont
    hφ_cd.continuous.continuousOn
    (fun q hq ↦ hw_cd.contDiffAt (hH_open.mem_nhds (by rwa [hint] at hq)))
    (fun _ _ ↦ hφ_cd.contDiffAt.of_le (by simp))
    (fun q hq ↦ by rw [hφ_harm q, hw_harm q (by rwa [hint] at hq)])
    (fun q hq ↦ ?_) hp
  have hq_cl : q ∈ closedBall p₀ R ∩ {w | 0 ≤ w 1} := by
    have : q ∈ closure (closure H) := frontier_subset_closure hq
    rwa [closure_closure, hcl] at this
  have hq_notH : q ∉ H := by
    have : q ∉ interior (closure H) := hq.2
    rwa [hint] at this
  have hq_norm_le : ‖q - p₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hq_cl.1
  by_cases hq1 : q 1 = 0
  · have hq_eq : q = WithLp.toLp 2 ![q 0, 0] := by ext i; fin_cases i <;> simp [hq1]
    have hdx_le : |q 0 - x| ≤ R := by
      have hle := PiLp.norm_apply_le (q - p₀) (0 : Fin 2)
      simp only [PiLp.sub_apply, p₀, Matrix.cons_val_zero, Real.norm_eq_abs] at hle
      exact hle.trans hq_norm_le
    rw [hq_eq, hw_bdry (q 0) (by have := abs_le.mp hdx_le; exact ⟨by linarith, by linarith⟩)]
    dsimp only [φ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    positivity
  · have hq1_pos : 0 < q 1 := lt_of_le_of_ne hq_cl.2 (Ne.symm hq1)
    have hq_eq_R : ‖q - p₀‖ = R := by
      by_contra hne
      exact hq_notH ⟨by rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_ne hq_norm_le hne, hq1_pos⟩
    have hsq_sum : (q 0 - x) ^ 2 + q 1 ^ 2 = R ^ 2 := by
      have hsq : ‖q - p₀‖ ^ 2 = R ^ 2 := by rw [hq_eq_R]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [p₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
    have ht_le1 : q 1 / R ≤ 1 := by
      rw [div_le_one hR]
      have hle := PiLp.norm_apply_le (q - p₀) (1 : Fin 2)
      simp only [PiLp.sub_apply, p₀, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_zero, Real.norm_eq_abs, abs_of_pos hq1_pos] at hle
      linarith
    have h1 : (q 0 - x) ^ 2 / R ^ 2 = 1 - (q 1 / R) ^ 2 := by
      have : (q 0 - x) ^ 2 = R ^ 2 - q 1 ^ 2 := by linarith
      rw [this, sub_div, div_self (pow_ne_zero 2 hR.ne'), div_pow]
    have h2 : φ q = M * (1 + 2 * (q 1 / R) * (2 - q 1 / R)) := by
      dsimp only [φ]; rw [h1]; field_simp [hR.ne']; ring
    have hφ_ge_M : M ≤ φ q := by
      rw [h2]
      have : 0 ≤ 2 * (q 1 / R) * (2 - q 1 / R) := by
        have ht_ge0 : 0 ≤ q 1 / R := div_nonneg hq1_pos.le hR.le
        nlinarith
      nlinarith
    exact (hw_cl_bdd q (hcl.symm ▸ hq_cl)).2.trans hφ_ge_M

private lemma halfBall_line_hasDerivAt {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {H : Set (EuclideanSpace ℝ (Fin 2))} (hH_open : IsOpen H) (hw_cd : ContDiffOn ℝ 2 w H)
    (hgrad_eq : ∀ p ∈ H, grad_w p = gradient w p) {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hα : ∀ s, HasDerivAt α v s) {s : ℝ} (hsH : α s ∈ H) :
    HasDerivAt (w ∘ α) (⟪grad_w (α s), v⟫_ℝ) s := by
  have hw_diff : DifferentiableAt ℝ w (α s) :=
    (hw_cd.contDiffAt (hH_open.mem_nhds hsH)).differentiableAt (by decide)
  rw [hgrad_eq (α s) hsH]
  exact (hasGradientAt_iff_hasFDerivAt.mp hw_diff.hasGradientAt).comp_hasDerivAt s (hα s)

private lemma harmonic_halfBall_deriv_one_bound {x R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw_cont : ContinuousOn w (closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1})))
    (hw_cd : ContDiffOn ℝ 2 w (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}))
    (hw_bdry : ∀ s ∈ Icc (x - R) (x + R), w (WithLp.toLp 2 ![s, 0]) = 0)
    (hw_bdd : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, 0 ≤ w p ∧ w p ≤ M)
    (hw_bar : ∀ p ∈ closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}),
      w p ≤ M * ((p 0 - x) ^ 2 / R ^ 2 + 4 * p 1 / R - p 1 ^ 2 / R ^ 2))
    (hgrad_cont : ContinuousWithinAt grad_w
      (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}) (WithLp.toLp 2 ![x, 0]))
    (hgrad_eq : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, grad_w p = gradient w p) :
    0 ≤ grad_w (WithLp.toLp 2 ![x, 0]) 1 ∧ grad_w (WithLp.toLp 2 ![x, 0]) 1 ≤ 4 * M / R := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := ball p₀ R ∩ {p | 0 < p 1}
  obtain ⟨hcl, -⟩ := halfBall_closure_and_interior x R hR
  have hH_open : IsOpen H :=
    isOpen_ball.inter (isOpen_lt continuous_const (coord_proj_continuous 1))
  have hp₀_cl : p₀ ∈ closure H := by rw [hcl]; exact ⟨mem_closedBall_self hR.le, by simp [p₀]⟩
  have hw_p₀ : w p₀ = 0 := hw_bdry x ⟨by linarith, by linarith⟩
  have hv_mem_H : ∀ t ∈ Ioo 0 R, WithLp.toLp 2 ![x, t] ∈ H := fun t ht ↦ by
    refine ⟨?_, by simp [ht.1]⟩
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 ![x, t] - p₀‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p₀, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x, t] - p₀), ht.1, ht.2]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![x, s]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (WithLp.toLp 2 ![0, 1]) s := fun s ↦ by
    have heq : γ = fun u ↦ p₀ + u • WithLp.toLp 2 ![0, 1] := by
      funext u; ext i; fin_cases i <;> simp [γ, p₀, PiLp.add_apply, PiLp.smul_apply]
    rw [heq]; simpa using ((hasDerivAt_id s).smul_const (WithLp.toLp 2 ![0, 1])).const_add p₀
  have hstep : ∀ t ∈ Ioo 0 R, ∃ ξ ∈ Ioo 0 t,
      0 ≤ grad_w (γ ξ) 1 ∧ grad_w (γ ξ) 1 ≤ 4 * M / R := fun t ht ↦ by
    have hcont : ContinuousOn (w ∘ γ) (Icc 0 t) :=
      hw_cont.comp (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simpa [γ] using hp₀_cl
        · exact subset_closure (hv_mem_H s ⟨hs_pos, hs.2.trans_lt ht.2⟩)
    have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (w ∘ γ) (grad_w (γ s) 1) s := fun s hs ↦ by
      have hd := halfBall_line_hasDerivAt hH_open hw_cd hgrad_eq hγ_deriv
        (hv_mem_H s ⟨hs.1, hs.2.trans ht.2⟩)
      exact hd.congr_deriv (by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (w ∘ γ) (fun s ↦ grad_w (γ s) 1)
      ht.1 hcont hderiv
    have hwt_pos : 0 ≤ w (γ t) := (hw_bdd (γ t) (hv_mem_H t ht)).1
    have hwt_le : w (γ t) ≤ 4 * M * t / R := by
      have h1 := hw_bar (γ t) (subset_closure (hv_mem_H t ht))
      have hφ_t : M * (((γ t) 0 - x) ^ 2 / R ^ 2 + 4 * (γ t) 1 / R - (γ t) 1 ^ 2 / R ^ 2) =
          4 * M * t / R - M * (t ^ 2 / R ^ 2) := by dsimp only [γ]; simp; ring
      rw [hφ_t] at h1
      have : 0 ≤ M * (t ^ 2 / R ^ 2) := by positivity
      linarith
    have hγ0 : w (γ 0) = 0 := by simpa [γ] using hw_p₀
    rw [Function.comp_apply, Function.comp_apply, hγ0, sub_zero, sub_zero] at hξ_eq
    refine ⟨ξ, hξ_mem, by rw [hξ_eq]; exact div_nonneg hwt_pos ht.1.le, ?_⟩
    rw [hξ_eq, div_le_iff₀ ht.1]
    have : 4 * M / R * t = 4 * M * t / R := by ring
    linarith
  choose ξ hξ_mem hξ_lo hξ_hi using fun n : ℕ ↦ hstep (R / (n + 2))
    ⟨div_pos hR (by positivity), div_lt_self hR (by norm_cast; omega)⟩
  have htend_H : Tendsto (fun n : ℕ ↦ γ (ξ n)) atTop (𝓝[H] p₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦
      hv_mem_H (ξ n) ⟨(hξ_mem n).1, (hξ_mem n).2.trans (div_lt_self hR (by norm_cast; omega))⟩⟩
    have hξ_tend : Tendsto ξ atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (hξ_mem n).1.le) (fun n ↦ (hξ_mem n).2.le) (by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hγ0 : γ 0 = p₀ := rfl
    change Tendsto (γ ∘ ξ) atTop (𝓝 p₀)
    rw [← hγ0]
    exact (hγ_deriv 0).continuousAt.tendsto.comp hξ_tend
  have hgrad_tend : Tendsto (fun n : ℕ ↦ grad_w (γ (ξ n)) 1) atTop (𝓝 (grad_w p₀ 1)) :=
    ((coord_proj_continuous 1).continuousAt.tendsto.comp hgrad_cont).comp htend_H
  exact isClosed_Icc.mem_of_tendsto hgrad_tend
    (Eventually.of_forall fun n ↦ ⟨hξ_lo n, hξ_hi n⟩)

private lemma harmonic_halfBall_deriv_zero_eq {x R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw_cont : ContinuousOn w (closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1})))
    (hw_cd : ContDiffOn ℝ 2 w (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}))
    (hw_bdry : ∀ s ∈ Icc (x - R) (x + R), w (WithLp.toLp 2 ![s, 0]) = 0)
    (hgrad_cont : ContinuousWithinAt grad_w
      (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}) (WithLp.toLp 2 ![x, 0]))
    (hgrad_eq : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, grad_w p = gradient w p) :
    grad_w (WithLp.toLp 2 ![x, 0]) 0 = 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := ball p₀ R ∩ {p | 0 < p 1}
  obtain ⟨hcl, -⟩ := halfBall_closure_and_interior x R hR
  have hH_open : IsOpen H :=
    isOpen_ball.inter (isOpen_lt continuous_const (coord_proj_continuous 1))
  have hp₀_cl : p₀ ∈ closure H := by rw [hcl]; exact ⟨mem_closedBall_self hR.le, by simp [p₀]⟩
  rw [← sub_zero (grad_w p₀ 0), ← abs_eq_zero]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_abs]
  have hcont0 : ContinuousWithinAt (fun p ↦ grad_w p 0) H p₀ :=
    (coord_proj_continuous 0).continuousAt.comp_continuousWithinAt hgrad_cont
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hcont0 ε hε
  let h : ℝ := min (R / 4) (δ / 2)
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have hw_x0 : w (WithLp.toLp 2 ![x, 0]) = 0 := hw_bdry x ⟨by linarith, by linarith⟩
  have hw_xh0 : w (WithLp.toLp 2 ![x + h, 0]) = 0 :=
    hw_bdry (x + h) ⟨by linarith [min_le_left (R / 4) (δ / 2)],
      by linarith [min_le_left (R / 4) (δ / 2)]⟩
  have h_in_H : ∀ y ∈ Ioo 0 (min (R / 4) (δ / 2)),
      ∀ s ∈ Icc x (x + h), WithLp.toLp 2 ![s, y] ∈ H ∧ dist (WithLp.toLp 2 ![s, y]) p₀ < δ := by
    intro y hy s hs
    have hsx : |s - x| ≤ h := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdist_sq : ‖WithLp.toLp 2 ![s, y] - p₀‖ ^ 2 = (s - x) ^ 2 + y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p₀, Real.norm_eq_abs, sq_abs]
    have hR_lt : dist (WithLp.toLp 2 ![s, y]) p₀ < R := by
      rw [dist_eq_norm]
      have h1 : (s - x) ^ 2 ≤ (R / 4) ^ 2 := by
        simpa [sq_abs] using
          sq_le_sq' (by linarith [abs_nonneg (s - x)]) (hsx.trans (min_le_left _ _))
      have h2 : y ^ 2 < (R / 4) ^ 2 :=
        sq_lt_sq' (by linarith [hy.1]) (hy.2.trans_le (min_le_left _ _))
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s, y] - p₀)]
    have hδ_lt : dist (WithLp.toLp 2 ![s, y]) p₀ < δ := by
      rw [dist_eq_norm]
      have h1 : (s - x) ^ 2 ≤ (δ / 2) ^ 2 := by
        simpa [sq_abs] using
          sq_le_sq' (by linarith [abs_nonneg (s - x)]) (hsx.trans (min_le_right _ _))
      have h2 : y ^ 2 < (δ / 2) ^ 2 :=
        sq_lt_sq' (by linarith [hy.1]) (hy.2.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s, y] - p₀)]
    exact ⟨⟨hR_lt, by simp [hy.1]⟩, hδ_lt⟩
  have hdiff_bound : ∀ y ∈ Ioo 0 (min (R / 4) (δ / 2)),
      |(w (WithLp.toLp 2 ![x + h, y]) - w (WithLp.toLp 2 ![x, y])) / h - grad_w p₀ 0| < ε := by
    intro y hy
    let α : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, y]
    have hα_deriv : ∀ s : ℝ, HasDerivAt α (WithLp.toLp 2 ![1, 0]) s := fun s ↦ by
      have heq : α = fun u ↦ WithLp.toLp 2 ![0, y] + u • WithLp.toLp 2 ![1, 0] := by
        funext u; ext i; fin_cases i <;> simp [α, PiLp.add_apply, PiLp.smul_apply]
      rw [heq]
      simpa using ((hasDerivAt_id s).smul_const (WithLp.toLp 2 ![1, 0])).const_add
        (WithLp.toLp 2 ![0, y])
    have hcont_α : ContinuousOn (w ∘ α) (Icc x (x + h)) :=
      hw_cont.comp (fun s _ ↦ (hα_deriv s).continuousAt.continuousWithinAt)
        fun s hs ↦ subset_closure (h_in_H y hy s hs).1
    have hderiv_α : ∀ s ∈ Ioo x (x + h), HasDerivAt (w ∘ α) (grad_w (α s) 0) s := fun s hs ↦ by
      have hd := halfBall_line_hasDerivAt hH_open hw_cd hgrad_eq hα_deriv
        (h_in_H y hy s (Ioo_subset_Icc_self hs)).1
      exact hd.congr_deriv (by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (w ∘ α) (fun s ↦ grad_w (α s) 0)
      (by linarith : x < x + h) hcont_α hderiv_α
    have hξ_info := h_in_H y hy ξ (Ioo_subset_Icc_self hξ_mem)
    have hbound := hδ_prop hξ_info.1 hξ_info.2
    rw [Real.dist_eq] at hbound
    simpa [α, add_sub_cancel_left, hξ_eq] using hbound
  have hlim_zero : Tendsto
      (fun y : ℝ ↦ (w (WithLp.toLp 2 ![x + h, y]) - w (WithLp.toLp 2 ![x, y])) / h - grad_w p₀ 0)
      (𝓝[>] 0) (𝓝 (0 - grad_w p₀ 0)) := by
    have hline_cont : ∀ s : ℝ, Continuous (fun u : ℝ ↦ WithLp.toLp 2 ![s, u]) := fun s ↦ by
      have heq : (fun u : ℝ ↦ WithLp.toLp 2 ![s, u]) =
          fun u ↦ WithLp.toLp 2 ![s, 0] + u • WithLp.toLp 2 ![0, 1] := by
        funext u; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]
      rw [heq]; fun_prop
    have hmap_tend : ∀ s ∈ Icc x (x + h), Tendsto (fun y : ℝ ↦ WithLp.toLp 2 ![s, y])
        (𝓝[>] 0) (𝓝[closure H] (WithLp.toLp 2 ![s, 0])) := fun s hs ↦ by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hline_cont s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hh_pos] with y hy
      exact subset_closure (h_in_H y hy s hs).1
    have hc1 : ContinuousWithinAt (fun y : ℝ ↦ w (WithLp.toLp 2 ![x + h, y])) (Ioi 0) 0 := by
      refine (hw_cont _ ?_).tendsto.comp (hmap_tend (x + h) ⟨by linarith, le_rfl⟩)
      rw [hcl]; refine ⟨?_, by simp⟩
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 ![x + h, 0] - p₀‖ ^ 2 = h ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p₀, Real.norm_eq_abs, sq_abs]
      have hhR : h ≤ R / 4 := min_le_left _ _
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x + h, 0] - p₀)]
    have hc2 : ContinuousWithinAt (fun y : ℝ ↦ w (WithLp.toLp 2 ![x, y])) (Ioi 0) 0 :=
      (hw_cont _ hp₀_cl).tendsto.comp (hmap_tend x ⟨le_rfl, by linarith⟩)
    have htend1 : Tendsto (fun y : ℝ ↦ w (WithLp.toLp 2 ![x + h, y])) (𝓝[>] 0) (𝓝 0) := by
      simpa [hw_xh0] using hc1.tendsto
    have htend2 : Tendsto (fun y : ℝ ↦ w (WithLp.toLp 2 ![x, y])) (𝓝[>] 0) (𝓝 0) := by
      simpa [hw_x0] using hc2.tendsto
    simpa using ((htend1.sub htend2).div_const h).sub tendsto_const_nhds
  have hmem_Icc : 0 - grad_w p₀ 0 ∈ Icc (-ε) ε :=
    isClosed_Icc.mem_of_tendsto hlim_zero
      (by filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : 0 < R / 4)
          (by positivity : 0 < δ / 2))] with y hy
          exact abs_le.mp (hdiff_bound y hy).le)
  rw [abs_le]
  exact ⟨by linarith [hmem_Icc.2], by linarith [hmem_Icc.1]⟩

/-- Half-ball normal derivative bound (component form): a nonnegative bounded harmonic function
`w` on `H = ball (x, 0) R ∩ {p | 0 < p 1}` vanishing on `[x - R, x + R] × {0}`, whose gradient
`grad_w` on `H` is continuous at `(x, 0)` within `H`, satisfies `grad_w (x, 0) 0 = 0` and
`0 ≤ grad_w (x, 0) 1 ≤ 4 * M / R`. -/
theorem harmonic_halfBall_normal_deriv_eq_and_bound {x R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw_cont : ContinuousOn w (closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1})))
    (hw_cd : ContDiffOn ℝ 2 w (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}))
    (hw_harm : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, Δ w p = 0)
    (hw_bdry : ∀ s ∈ Icc (x - R) (x + R), w (WithLp.toLp 2 ![s, 0]) = 0)
    (hw_bdd : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, 0 ≤ w p ∧ w p ≤ M)
    (hgrad_cont : ContinuousWithinAt grad_w
      (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}) (WithLp.toLp 2 ![x, 0]))
    (hgrad_eq : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, grad_w p = gradient w p) :
    grad_w (WithLp.toLp 2 ![x, 0]) 0 = 0 ∧
      0 ≤ grad_w (WithLp.toLp 2 ![x, 0]) 1 ∧
      grad_w (WithLp.toLp 2 ![x, 0]) 1 ≤ 4 * M / R := by
  have hbar := halfBall_quadratic_barrier_le hR hM hw_cont hw_cd hw_harm hw_bdry hw_bdd
  have h1 := harmonic_halfBall_deriv_one_bound hR hM hw_cont hw_cd hw_bdry hw_bdd hbar hgrad_cont
    hgrad_eq
  have h0 := harmonic_halfBall_deriv_zero_eq hR hw_cont hw_cd hw_bdry hgrad_cont hgrad_eq
  exact ⟨h0, h1.1, h1.2⟩

/-- Flat-boundary harmonic half-ball gradient barrier: under the hypotheses of
`harmonic_halfBall_normal_deriv_eq_and_bound`, `‖grad_w (WithLp.toLp 2 ![x, 0])‖ ≤ 4 * M / R`. -/
theorem harmonic_halfBall_normal_deriv_bound {x R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {grad_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw_cont : ContinuousOn w (closure (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1})))
    (hw_cd : ContDiffOn ℝ 2 w (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}))
    (hw_harm : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, Δ w p = 0)
    (hw_bdry : ∀ s ∈ Icc (x - R) (x + R), w (WithLp.toLp 2 ![s, 0]) = 0)
    (hw_bdd : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, 0 ≤ w p ∧ w p ≤ M)
    (hgrad_cont : ContinuousWithinAt grad_w
      (ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}) (WithLp.toLp 2 ![x, 0]))
    (hgrad_eq : ∀ p ∈ ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1}, grad_w p = gradient w p) :
    ‖grad_w (WithLp.toLp 2 ![x, 0])‖ ≤ 4 * M / R := by
  obtain ⟨h0, h1_nonneg, h1_le⟩ := harmonic_halfBall_normal_deriv_eq_and_bound hR hM hw_cont hw_cd
    hw_harm hw_bdry hw_bdd hgrad_cont hgrad_eq
  have hnorm_sq : ‖grad_w (WithLp.toLp 2 ![x, 0])‖ ^ 2 =
      (grad_w (WithLp.toLp 2 ![x, 0]) 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.norm_eq_abs, zero_add]
    rw [sq_abs]
  have hsq_le : ‖grad_w (WithLp.toLp 2 ![x, 0])‖ ^ 2 ≤ (4 * M / R) ^ 2 := by
    rw [hnorm_sq]; exact sq_le_sq' (by linarith) h1_le
  have h4mr : 0 ≤ 4 * M / R := div_nonneg (by linarith) hR.le
  nlinarith [norm_nonneg (grad_w (WithLp.toLp 2 ![x, 0]))]

end HalfBallBarrier

end Papers.arxiv_2210_12281

end
