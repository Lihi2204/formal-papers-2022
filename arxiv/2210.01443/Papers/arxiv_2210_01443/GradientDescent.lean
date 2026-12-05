module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.OuterOptimization

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Empirical Risk Gradient Bounds, Lipschitz Continuity, and Block-Slice Engine

Single-subnetwork and parallel-network weight-gradient bounds and Lipschitz continuity, generic
block-slice empirical-risk gradient engine, and repaired empirical-risk gradient norm and Lipschitz
bounds under standard Lean axioms for Kohler and Krzyżak
(`arXiv:2210.01443`, `main.tex`). Companion counterexamples to the
literal printed statements of Lemmas 2–3 live in `Papers/arxiv_2210_01443/Counterexamples.lean`;
interaction-model analogues (Section 3.3) live in
`Papers/arxiv_2210_01443/InteractionGradient.lean`; and outer-weight ridge Polyak–Łojasiewicz
and slicewise convexity bridges live in `Papers/arxiv_2210_01443/OuterRidgeBridges.lean`.

## Main declarations

* **Block-slice and generic empirical-risk gradient engines**:
  `abs_sub_le_of_norm_gradient_le_convex`, `sq_sub_apply_le_norm_sq`,
  `norm_sq_gradient_sum_blockSlice`, `norm_sq_gradient_sum_blockSlice_sub`, `genRegEmpRisk`,
  `genRegEmpRisk_le_of_bounds`, `genRegEmpRisk_sub_le_of_bounds`, `abs_le_of_sq_sub_le`,
  `gradient_zero_of_isEmpty`, `abs_parallelDNN_le`.
* **Subnetwork & parallel-DNN weight-gradient calculus**:
  `exists_const_norm_gradient_parallelSubNet_le`, `exists_const_abs_parallelSubNet_sub_le`,
  `exists_const_norm_gradient_parallelSubNet_sub_le`,
  `exists_const_norm_gradient_parallelDNN_le`, `exists_const_norm_gradient_parallelDNN_sub_le`.
* **Repaired Lemmas 2 and 3**:
  `exists_const_norm_gradient_regEmpRisk_le`,
  `exists_const_norm_gradient_regEmpRisk_le_of_norm_sq`,
  `exists_const_norm_gradient_regEmpRisk_sub_le`.

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{le2}` (lines 1037–1064): `exists_const_norm_gradient_regEmpRisk_le`,
    `exists_const_norm_gradient_regEmpRisk_le_of_norm_sq`.
  - `\label{le3}` (lines 1075–1108): `exists_const_norm_gradient_regEmpRisk_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric Set Topology WithLp

/-! ### 0. Gradient Calculus and Block-Slice Helpers -/

section GradientHelpers

variable {ι : Type*} [Fintype ι]

private lemma hasGradientAt_eval [DecidableEq ι] (idx : ι) (w : EuclideanSpace ℝ ι) :
    HasGradientAt (fun u : EuclideanSpace ℝ ι ↦ u idx) (EuclideanSpace.single idx 1) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single idx 1) =
      EuclideanSpace.proj (𝕜 := ℝ) idx := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt

private lemma hasGradientAt_add_fun {f g : EuclideanSpace ℝ ι → ℝ} {f' g' w : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun u ↦ f u + g u) (f' + g') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact HasFDerivAt.fun_add hf hg

private lemma hasGradientAt_const_mul_fun {f : EuclideanSpace ℝ ι → ℝ} {f' w : EuclideanSpace ℝ ι}
    (c : ℝ) (hf : HasGradientAt f f' w) : HasGradientAt (fun u ↦ c * f u) (c • f') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; simpa [map_smul] using hf.const_mul c

private lemma hasGradientAt_mul_fun {f g : EuclideanSpace ℝ ι → ℝ} {f' g' w : EuclideanSpace ℝ ι}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun u ↦ f u * g u) (g w • f' + f w • g') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (g w • f' + f w • g') =
      f w • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g' +
        g w • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) f' := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
  rw [heq]; exact HasFDerivAt.fun_mul hf hg

private lemma hasGradientAt_sum_fun {κ : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℝ ι → ℝ) (f' : κ → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι)
    (hf : ∀ k ∈ s, HasGradientAt (f k) (f' k) w) :
    HasGradientAt (fun u ↦ ∑ k ∈ s, f k u) (∑ k ∈ s, f' k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const (F := EuclideanSpace ℝ ι) (c := (0 : ℝ)) (x := w)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hasGradientAt_add_fun (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasGradientAt_comp_real {σ : ℝ → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {σ' : ℝ} {f' w : EuclideanSpace ℝ ι}
    (hσ : HasDerivAt σ σ' (f w)) (hf : HasGradientAt f f' w) :
    HasGradientAt (fun u ↦ σ (f u)) (σ' • f') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (σ' • f') =
      (ContinuousLinearMap.toSpanSingleton ℝ σ').comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) f') := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  rw [heq]; exact hσ.hasFDerivAt.comp w hf

/-- Convex mean-value Lipschitz bound from a uniform gradient norm bound on `S`. -/
theorem abs_sub_le_of_norm_gradient_le_convex {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f) {S : Set (EuclideanSpace ℝ ι)} (hS : Convex ℝ S) {C : ℝ}
    (hC : ∀ u ∈ S, ‖gradient f u‖ ≤ C) {u₁ u₂ : EuclideanSpace ℝ ι} (hu₁ : u₁ ∈ S)
    (hu₂ : u₂ ∈ S) : |f u₁ - f u₂| ≤ C * ‖u₁ - u₂‖ := by
  let g : ℝ → ℝ := fun t ↦ f (u₂ + t • (u₁ - u₂))
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (inner ℝ (gradient f (u₂ + t • (u₁ - u₂))) (u₁ - u₂)) t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ u₂ + s • (u₁ - u₂)) (u₁ - u₂) t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const (u₁ - u₂)).const_add u₂
    rw [inner_gradient_left]
    exact (hf (u₂ + t • (u₁ - u₂))).hasFDerivAt.comp_hasDerivAt t hpath
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖inner ℝ (gradient f (u₂ + t • (u₁ - u₂))) (u₁ - u₂)‖ ≤ C * ‖u₁ - u₂‖ := fun t ht ↦ by
    have hmem : u₂ + t • (u₁ - u₂) ∈ S := by
      have heq : u₂ + t • (u₁ - u₂) = (1 - t) • u₂ + t • u₁ := by
        ext p; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
      rw [heq]; exact hS hu₂ hu₁ (by linarith [ht.2]) ht.1 (by ring)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ hmem) (norm_nonneg _))
  simpa [g, Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound

/-- Each squared coordinate difference is bounded by `‖u - v‖ ^ 2`. -/
theorem sq_sub_apply_le_norm_sq (u v : EuclideanSpace ℝ ι) (idx : ι) :
    (u idx - v idx) ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have h : |u idx - v idx| ≤ ‖u - v‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) idx
  simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr h

end GradientHelpers

section BlockSliceHelpers

private def blockEmbed {κ ι J : Type*} [DecidableEq κ] (e : κ × ι ≃ J) (k : κ)
    (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ J :=
  toLp 2 fun j ↦ if (e.symm j).1 = k then g (e.symm j).2 else 0

private lemma blockEmbed_apply {κ ι J : Type*} [DecidableEq κ] (e : κ × ι ≃ J) (k : κ)
    (g : EuclideanSpace ℝ ι) (j : J) :
    blockEmbed e k g j = if (e.symm j).1 = k then g (e.symm j).2 else 0 := rfl

private lemma inner_blockEmbed {κ ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq κ] (e : κ × ι ≃ J)
    (slice : κ → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι)
    (hslice : ∀ k w i, slice k w i = w (e (k, i))) (k : κ)
    (g : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ J) :
    inner ℝ (blockEmbed e k g) v = inner ℝ g (slice k v) := by
  by_cases hι : IsEmpty ι
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    have _ : IsEmpty J := ⟨fun j ↦ hι.false (e.symm j).2⟩; simp
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    let _ : Fintype κ := Fintype.ofInjective (fun k' ↦ e (k', i₀)) fun a b hab ↦ by
      simpa using e.injective hab
    rw [PiLp.inner_apply, PiLp.inner_apply, ← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ k' : κ,
        ∑ i : ι, v (e (k', i)) * blockEmbed e k g (e (k', i)) =
          if k' = k then ∑ i : ι, slice k v i * g i else 0 := fun k' ↦ by
      by_cases hk : k' = k
      · subst hk; simp [blockEmbed_apply, hslice]
      · simp [blockEmbed_apply, hk]
    simp [hterm]

private lemma hasGradientAt_comp_blockSlice {κ ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq κ] (e : κ × ι ≃ J)
    (slice : κ → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι)
    (hslice : ∀ k w i, slice k w i = w (e (k, i))) (k : κ)
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι} {w : EuclideanSpace ℝ J}
    (hf : HasGradientAt f g (slice k w)) :
    HasGradientAt (fun u ↦ f (slice k u)) (blockEmbed e k g) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ J) (blockEmbed e k g) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).comp (slice k) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, inner_blockEmbed e slice hslice]
  rw [heq]; exact hf.comp w (slice k).hasFDerivAt

private lemma norm_sq_sum_blockEmbed {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
    [DecidableEq κ] (e : κ × ι ≃ J) (g : κ → EuclideanSpace ℝ ι) :
    ‖∑ k : κ, blockEmbed e k (g k)‖ ^ 2 = ∑ k : κ, ‖g k‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : (∑ k' : κ, blockEmbed e k' (g k')) (e (k, i)) = g k i := by
    simp [WithLp.ofLp_sum, Finset.sum_apply, blockEmbed_apply]
  rw [hval]

private lemma gradient_sum_blockSlice {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
    [DecidableEq κ] (e : κ × ι ≃ J)
    (slice : κ → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι)
    (hslice : ∀ k w i, slice k w i = w (e (k, i)))
    (f : κ → EuclideanSpace ℝ ι → ℝ) (hf : ∀ k, Differentiable ℝ (f k))
    (w : EuclideanSpace ℝ J) :
    gradient (fun u ↦ ∑ k : κ, f k (slice k u)) w =
      ∑ k : κ, blockEmbed e k (gradient (f k) (slice k w)) := by
  refine (hasGradientAt_sum_fun Finset.univ (fun k u ↦ f k (slice k u))
    (fun k ↦ blockEmbed e k (gradient (f k) (slice k w))) w fun k _ ↦ ?_).gradient
  exact hasGradientAt_comp_blockSlice e slice hslice k (hf k (slice k w)).hasGradientAt

/-- Squared gradient norm decomposes orthogonally across block-slice sums. -/
theorem norm_sq_gradient_sum_blockSlice {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
    (e : κ × ι ≃ J)
    (slice : κ → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι)
    (hslice : ∀ k w i, slice k w i = w (e (k, i)))
    (f : κ → EuclideanSpace ℝ ι → ℝ) (hf : ∀ k, Differentiable ℝ (f k))
    (w : EuclideanSpace ℝ J) :
    ‖gradient (fun u ↦ ∑ k : κ, f k (slice k u)) w‖ ^ 2 =
      ∑ k : κ, ‖gradient (f k) (slice k w)‖ ^ 2 := by
  classical
  rw [gradient_sum_blockSlice e slice hslice f hf w, norm_sq_sum_blockEmbed]

/-- Squared gradient-difference norm decomposes orthogonally across block-slice sums. -/
theorem norm_sq_gradient_sum_blockSlice_sub {κ ι J : Type*} [Fintype κ] [Fintype ι]
    [Fintype J] (e : κ × ι ≃ J)
    (slice : κ → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι)
    (hslice : ∀ k w i, slice k w i = w (e (k, i)))
    (f : κ → EuclideanSpace ℝ ι → ℝ) (hf : ∀ k, Differentiable ℝ (f k))
    (w₁ w₂ : EuclideanSpace ℝ J) :
    ‖gradient (fun u ↦ ∑ k : κ, f k (slice k u)) w₁ -
        gradient (fun u ↦ ∑ k : κ, f k (slice k u)) w₂‖ ^ 2 =
      ∑ k : κ, ‖gradient (f k) (slice k w₁) - gradient (f k) (slice k w₂)‖ ^ 2 := by
  classical
  rw [gradient_sum_blockSlice e slice hslice f hf w₁,
    gradient_sum_blockSlice e slice hslice f hf w₂, ← Finset.sum_sub_distrib]
  have hsub : ∀ k : κ, blockEmbed e k (gradient (f k) (slice k w₁)) -
      blockEmbed e k (gradient (f k) (slice k w₂)) =
      blockEmbed e k (gradient (f k) (slice k w₁) - gradient (f k) (slice k w₂)) := fun k ↦ by
    ext j; by_cases h : (e.symm j).1 = k <;> simp [blockEmbed_apply, h]
  simp_rw [hsub]; exact norm_sq_sum_blockEmbed e _

end BlockSliceHelpers

/-! ### 1. Single-Subnetwork and Parallel-DNN Weight-Gradient Bounds -/

section SubNetGradientBounds

private def layerGradConst (d r : ℕ) (M₀ M₁ : ℝ) : ℕ → ℝ
  | 0 => M₁ * ((d : ℝ) + 1) + 1
  | l + 1 => (M₁ + 1) * ((r : ℝ) * M₀ + 1 + ((r : ℝ) + 1) * layerGradConst d r M₀ M₁ l)

private lemma layerGradConst_pos {d r : ℕ} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (l : ℕ) :
    0 < layerGradConst d r M₀ M₁ l := by
  induction l with
  | zero => dsimp [layerGradConst]; positivity
  | succ l ih => dsimp [layerGradConst]; positivity

private lemma layerGradConst_le_succ {d r : ℕ} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (l : ℕ) : layerGradConst d r M₀ M₁ l ≤ layerGradConst d r M₀ M₁ (l + 1) := by
  set A := layerGradConst d r M₀ M₁ l
  have hpos : 0 ≤ A := (layerGradConst_pos (d := d) (r := r) hM₀ hM₁ l).le
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : A ≤ (r : ℝ) * M₀ + 1 + ((r : ℝ) + 1) * A := by
    nlinarith [mul_nonneg hr hpos, mul_nonneg hr hM₀]
  have hZ : 0 ≤ (r : ℝ) * M₀ + 1 + ((r : ℝ) + 1) * A := by positivity
  exact h1.trans (by dsimp [layerGradConst]; nlinarith)

private lemma differentiable_parallelLayerAct_single {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {d r L : ℕ} (l : ℕ) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun u : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ u 0 l i x) := by
  induction l generalizing i with
  | zero =>
    refine hσ.comp (Differentiable.add (Differentiable.fun_sum fun j _ ↦ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ)
        (ParallelDNNIdx.input (K := 1) (d := d) (r := r) (L := L) 0 i 0)).differentiable)
    exact ((EuclideanSpace.proj (𝕜 := ℝ)
      (ParallelDNNIdx.input (K := 1) (d := d) (r := r) (L := L) 0 i j.succ)).differentiable
      ).mul_const (x j)
  | succ l ih =>
    by_cases hl : l < L - 1
    · simp only [parallelLayerAct_succ_of_lt _ _ _ hl]
      refine hσ.comp (Differentiable.add (Differentiable.fun_sum fun j _ ↦ ?_)
        (EuclideanSpace.proj (𝕜 := ℝ)
          (ParallelDNNIdx.hidden (K := 1) (d := d) (r := r) ⟨l, hl⟩ 0 i 0)).differentiable)
      exact (EuclideanSpace.proj (𝕜 := ℝ)
        (ParallelDNNIdx.hidden (K := 1) (d := d) (r := r) ⟨l, hl⟩ 0 i j.succ)).differentiable.mul
        (ih j)
    · simp only [parallelLayerAct_succ_of_ge _ _ _ (not_lt.mp hl)]; exact ih i

private lemma hasGradientAt_layer0_preact {d r L : ℕ} (i : Fin r)
    (x : EuclideanSpace ℝ (Fin d)) (u : ParallelDNNWeights 1 d r L) :
    HasGradientAt (fun w : ParallelDNNWeights 1 d r L ↦
        (∑ j : Fin d, w (.input 0 i j.succ) * x j) + w (.input 0 i 0))
      ((∑ j : Fin d, x j • EuclideanSpace.single (.input 0 i j.succ) 1) +
        EuclideanSpace.single (.input 0 i 0) 1) u := by
  refine hasGradientAt_add_fun (hasGradientAt_sum_fun Finset.univ _ _ u fun j _ ↦ ?_)
    (hasGradientAt_eval (.input 0 i 0) u)
  simpa [mul_comm] using
    hasGradientAt_const_mul_fun (x j) (hasGradientAt_eval (.input 0 i j.succ) u)

private lemma hasGradientAt_layer_preact {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {d r L l : ℕ}
    (hl : l < L - 1) (i : Fin r) (x : EuclideanSpace ℝ (Fin d))
    (u : ParallelDNNWeights 1 d r L) :
    HasGradientAt (fun w : ParallelDNNWeights 1 d r L ↦
        (∑ j : Fin r, w (.hidden ⟨l, hl⟩ 0 i j.succ) * parallelLayerAct σ w 0 l j x) +
          w (.hidden ⟨l, hl⟩ 0 i 0))
      ((∑ j : Fin r,
          (parallelLayerAct σ u 0 l j x • EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i j.succ) 1 +
            u (.hidden ⟨l, hl⟩ 0 i j.succ) •
              gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l j x) u)) +
        EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i 0) 1) u := by
  refine hasGradientAt_add_fun (hasGradientAt_sum_fun Finset.univ _ _ u fun j _ ↦ ?_)
    (hasGradientAt_eval (.hidden ⟨l, hl⟩ 0 i 0) u)
  exact hasGradientAt_mul_fun (hasGradientAt_eval (.hidden ⟨l, hl⟩ 0 i j.succ) u)
    (differentiable_parallelLayerAct_single hσ l j x u).hasGradientAt

private lemma gradient_parallelLayerAct_zero {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {d r L : ℕ}
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) (u : ParallelDNNWeights 1 d r L) :
    gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 0 i x) u =
      deriv σ ((∑ j : Fin d, u (.input 0 i j.succ) * x j) + u (.input 0 i 0)) •
        ((∑ j : Fin d, x j • EuclideanSpace.single (.input 0 i j.succ) 1) +
          EuclideanSpace.single (.input 0 i 0) 1) :=
  (hasGradientAt_comp_real (hσ _).hasDerivAt (hasGradientAt_layer0_preact i x u)).gradient

private lemma gradient_parallelLayerAct_succ_of_lt {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {d r L l : ℕ} (hl : l < L - 1) (i : Fin r) (x : EuclideanSpace ℝ (Fin d))
    (u : ParallelDNNWeights 1 d r L) :
    gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 (l + 1) i x) u =
      deriv σ ((∑ j : Fin r, u (.hidden ⟨l, hl⟩ 0 i j.succ) * parallelLayerAct σ u 0 l j x) +
          u (.hidden ⟨l, hl⟩ 0 i 0)) •
        ((∑ j : Fin r,
            (parallelLayerAct σ u 0 l j x • EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i j.succ) 1 +
              u (.hidden ⟨l, hl⟩ 0 i j.succ) •
                gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l j x) u)) +
          EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i 0) 1) := by
  simp_rw [parallelLayerAct_succ_of_lt _ _ _ hl]
  exact (hasGradientAt_comp_real (hσ _).hasDerivAt
    (hasGradientAt_layer_preact hσ hl i x u)).gradient

private lemma norm_layer0_vec_le {d r L : ℕ} {α : ℝ} (hα : 1 ≤ α) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ α) (i : Fin r) :
    ‖(∑ j : Fin d, x j • EuclideanSpace.single
        (ParallelDNNIdx.input (K := 1) (d := d) (r := r) (L := L) 0 i j.succ) (1 : ℝ)) +
      EuclideanSpace.single (.input 0 i 0) (1 : ℝ)‖ ≤ ((d : ℝ) + 1) * α := by
  have hsum : ‖∑ j : Fin d, x j • EuclideanSpace.single
      (ParallelDNNIdx.input (K := 1) (d := d) (r := r) (L := L) 0 i j.succ) (1 : ℝ)‖ ≤
      (d : ℝ) * α :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
      simpa [norm_smul, PiLp.norm_single] using hx j).trans_eq (by simp)
  have h1 : ‖EuclideanSpace.single
      (ParallelDNNIdx.input (K := 1) (d := d) (r := r) (L := L) 0 i 0) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  exact (norm_add_le _ _).trans (by nlinarith)

private lemma norm_layer_lin_grad_le {σ : ℝ → ℝ} {M₀ : ℝ} (hσ_bdd : ∀ t, |σ t| ≤ M₀)
    {d r L l : ℕ} (hl : l < L - 1) {B α A : ℝ} (hB : 1 ≤ B) (hα : 1 ≤ α)
    {x : EuclideanSpace ℝ (Fin d)} {u : ParallelDNNWeights 1 d r L}
    (hu : ∀ (l' : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u (.hidden l' 0 i j)| ≤ B)
    (hih : ∀ j : Fin r,
      ‖gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l j x) u‖ ≤
        A * B ^ l * α) (i : Fin r) :
    ‖(∑ j : Fin r,
        (parallelLayerAct σ u 0 l j x •
            EuclideanSpace.single (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i j.succ)
              (1 : ℝ) +
          u (.hidden ⟨l, hl⟩ 0 i j.succ) •
            gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l j x) u)) +
      EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i 0) (1 : ℝ)‖ ≤
      ((r : ℝ) * M₀ + 1 + (r : ℝ) * A) * B ^ (l + 1) * α := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hσ_bdd 0)
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ j : Fin r,
      (parallelLayerAct σ u 0 l j x •
          EuclideanSpace.single (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i j.succ)
            (1 : ℝ) +
        u (.hidden ⟨l, hl⟩ 0 i j.succ) •
          gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l j x) u)‖ ≤
      (r : ℝ) * (M₀ + A * B ^ (l + 1) * α) := by
    calc ‖∑ j : Fin r, _‖
        ≤ ∑ j : Fin r, ‖parallelLayerAct σ u 0 l j x •
              EuclideanSpace.single (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i j.succ)
                (1 : ℝ) +
            u (.hidden ⟨l, hl⟩ 0 i j.succ) •
              gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l j x) u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin r, (M₀ + A * B ^ (l + 1) * α) := by
          refine Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · simpa [norm_smul, PiLp.norm_single] using abs_parallelLayerAct_le hσ_bdd u 0 l j x
          · rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul (hu ⟨l, hl⟩ i j.succ) (hih j) (norm_nonneg _)
              (by linarith)).trans_eq (by rw [pow_succ]; ring)
      _ = (r : ℝ) * (M₀ + A * B ^ (l + 1) * α) := by simp; ring
  have h1 : ‖EuclideanSpace.single (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i 0)
      (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hprod : 1 ≤ B ^ (l + 1) * α := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hα
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hM₀]

private lemma norm_gradient_parallelLayerAct_le {σ : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hσ_diff : Differentiable ℝ σ) (hσ_bdd : ∀ t, |σ t| ≤ M₀)
    (hσ_deriv : ∀ t, |deriv σ t| ≤ M₁) {d r L : ℕ} {B α : ℝ} (hB : 1 ≤ B) (hα : 1 ≤ α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, |x j| ≤ α)
    {u : ParallelDNNWeights 1 d r L}
    (hu : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u (.hidden l 0 i j)| ≤ B) :
    ∀ (l : ℕ) (i : Fin r),
      ‖gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l i x) u‖ ≤
        layerGradConst d r M₀ M₁ l * B ^ l * α := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hσ_bdd 0)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hσ_deriv 0)
  intro l; induction l with
  | zero =>
    intro i; rw [gradient_parallelLayerAct_zero hσ_diff, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hσ_deriv _) (norm_layer0_vec_le (L := L) hα hx i)
      (norm_nonneg _) hM₁).trans ?_
    simp only [layerGradConst, pow_zero, mul_one]; nlinarith
  | succ l ih =>
    intro i; by_cases hl : l < L - 1
    · rw [gradient_parallelLayerAct_succ_of_lt hσ_diff hl, norm_smul, Real.norm_eq_abs]
      have hA := (layerGradConst_pos (d := d) (r := r) hM₀ hM₁ l).le
      have hlin := norm_layer_lin_grad_le hσ_bdd hl hB hα hu ih i
      have hcoef : M₁ * ((r : ℝ) * M₀ + 1 + (r : ℝ) * layerGradConst d r M₀ M₁ l) ≤
          layerGradConst d r M₀ M₁ (l + 1) := by
        dsimp [layerGradConst]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hfac : 0 ≤ B ^ (l + 1) * α := by positivity
      refine (mul_le_mul (hσ_deriv _) hlin (norm_nonneg _) hM₁).trans ?_
      calc M₁ * (((r : ℝ) * M₀ + 1 + (r : ℝ) * layerGradConst d r M₀ M₁ l) * B ^ (l + 1) * α)
          = M₁ * ((r : ℝ) * M₀ + 1 + (r : ℝ) * layerGradConst d r M₀ M₁ l) *
              (B ^ (l + 1) * α) := by ring
        _ ≤ layerGradConst d r M₀ M₁ (l + 1) * (B ^ (l + 1) * α) :=
            mul_le_mul_of_nonneg_right hcoef hfac
        _ = _ := by ring
    · simp_rw [parallelLayerAct_succ_of_ge _ _ _ (not_lt.mp hl)]
      have hpow : B ^ l ≤ B ^ (l + 1) := by rw [pow_succ]; nlinarith [one_le_pow₀ hB (n := l)]
      exact (ih i).trans (mul_le_mul_of_nonneg_right (mul_le_mul (layerGradConst_le_succ hM₀ hM₁ l)
        hpow (pow_nonneg (by linarith) _) (layerGradConst_pos hM₀ hM₁ (l + 1)).le) (by linarith))

private lemma hiddenBox_convex (d r L : ℕ) (B : ℝ) :
    Convex ℝ {u : ParallelDNNWeights 1 d r L |
      ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u (.hidden l 0 i j)| ≤ B} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab l i j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * u₁ (.hidden l 0 i j) + b * u₂ (.hidden l 0 i j)|
      ≤ a * |u₁ (.hidden l 0 i j)| + b * |u₂ (.hidden l 0 i j)| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left (hu₁ l i j) ha)
          (mul_le_mul_of_nonneg_left (hu₂ l i j) hb)
    _ = B := by linear_combination B * hab

private lemma abs_parallelLayerAct_sub_le {σ : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hσ_diff : Differentiable ℝ σ) (hσ_bdd : ∀ t, |σ t| ≤ M₀)
    (hσ_deriv : ∀ t, |deriv σ t| ≤ M₁) {d r L : ℕ} {B α : ℝ} (hB : 1 ≤ B) (hα : 1 ≤ α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, |x j| ≤ α)
    {u₁ u₂ : ParallelDNNWeights 1 d r L}
    (hu₁ : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₁ (.hidden l 0 i j)| ≤ B)
    (hu₂ : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₂ (.hidden l 0 i j)| ≤ B)
    (l : ℕ) (i : Fin r) :
    |parallelLayerAct σ u₁ 0 l i x - parallelLayerAct σ u₂ 0 l i x| ≤
      layerGradConst d r M₀ M₁ l * B ^ l * α * ‖u₁ - u₂‖ :=
  abs_sub_le_of_norm_gradient_le_convex (differentiable_parallelLayerAct_single hσ_diff l i x)
    (hiddenBox_convex d r L B)
    (fun _ hu ↦ norm_gradient_parallelLayerAct_le hσ_diff hσ_bdd hσ_deriv hB hα hx hu l i)
    hu₁ hu₂

private def layerLipConst (d r : ℕ) (M₀ M₁ L₂ : ℝ) : ℕ → ℝ
  | 0 => L₂ * ((d : ℝ) + 1) ^ 2 + 1
  | l + 1 =>
    layerLipConst d r M₀ M₁ L₂ l +
      L₂ * ((r : ℝ) * M₀ + 1 + (r : ℝ) * layerGradConst d r M₀ M₁ l) ^ 2 +
      M₁ * (r : ℝ) * (2 * layerGradConst d r M₀ M₁ l + layerLipConst d r M₀ M₁ L₂ l)

private lemma layerLipConst_pos {d r : ℕ} {M₀ M₁ L₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hL₂ : 0 ≤ L₂) (l : ℕ) : 0 < layerLipConst d r M₀ M₁ L₂ l := by
  induction l with
  | zero => dsimp [layerLipConst]; positivity
  | succ l ih =>
    have hA := (layerGradConst_pos (d := d) (r := r) hM₀ hM₁ l).le
    dsimp [layerLipConst]; positivity

private lemma layerLipConst_le_succ {d r : ℕ} {M₀ M₁ L₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hL₂ : 0 ≤ L₂) (l : ℕ) :
    layerLipConst d r M₀ M₁ L₂ l ≤ layerLipConst d r M₀ M₁ L₂ (l + 1) := by
  have hA := (layerGradConst_pos (d := d) (r := r) hM₀ hM₁ l).le
  have hD := (layerLipConst_pos (d := d) (r := r) hM₀ hM₁ hL₂ l).le
  have h1 : 0 ≤ L₂ * ((r : ℝ) * M₀ + 1 + (r : ℝ) * layerGradConst d r M₀ M₁ l) ^ 2 := by
    positivity
  have h2 :
      0 ≤ M₁ * (r : ℝ) * (2 * layerGradConst d r M₀ M₁ l + layerLipConst d r M₀ M₁ L₂ l) := by
    positivity
  dsimp [layerLipConst]; linarith

private lemma abs_layer_preact_sub_le {σ : ℝ → ℝ} {M₀ M₁ : ℝ}
    (hσ_diff : Differentiable ℝ σ) (hσ_bdd : ∀ t, |σ t| ≤ M₀)
    (hσ_deriv : ∀ t, |deriv σ t| ≤ M₁) {d r L l : ℕ} (hl : l < L - 1)
    {B α : ℝ} (hB : 1 ≤ B) (hα : 1 ≤ α) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, |x j| ≤ α) {u₁ u₂ : ParallelDNNWeights 1 d r L}
    (hu₁ : ∀ (l' : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₁ (.hidden l' 0 i j)| ≤ B)
    (hu₂ : ∀ (l' : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₂ (.hidden l' 0 i j)| ≤ B)
    (i : Fin r) :
    |((∑ j : Fin r, u₁ (.hidden ⟨l, hl⟩ 0 i j.succ) * parallelLayerAct σ u₁ 0 l j x) +
        u₁ (.hidden ⟨l, hl⟩ 0 i 0)) -
      ((∑ j : Fin r, u₂ (.hidden ⟨l, hl⟩ 0 i j.succ) * parallelLayerAct σ u₂ 0 l j x) +
        u₂ (.hidden ⟨l, hl⟩ 0 i 0))| ≤
      ((r : ℝ) * M₀ + 1 + (r : ℝ) * layerGradConst d r M₀ M₁ l) * B ^ (l + 1) * α * ‖u₁ - u₂‖ := by
  refine abs_sub_le_of_norm_gradient_le_convex
    (fun u ↦ (hasGradientAt_layer_preact hσ_diff hl i x u).differentiableAt)
    (hiddenBox_convex d r L B) (fun u hu ↦ ?_) hu₁ hu₂
  rw [(hasGradientAt_layer_preact hσ_diff hl i x u).gradient]
  exact norm_layer_lin_grad_le hσ_bdd hl hB hα hu
    (fun j ↦ norm_gradient_parallelLayerAct_le hσ_diff hσ_bdd hσ_deriv hB hα hx hu l j) i

private lemma norm_bilinear_grad_diff_le {ι : Type*} [Fintype ι]
    {a₁ a₂ c₁ c₂ C₁ C₂ B D : ℝ} {e g₁ g₂ d : EuclideanSpace ℝ ι}
    (he : ‖e‖ = 1) (ha : |a₁ - a₂| ≤ C₁ * ‖d‖) (hc_sub : |c₁ - c₂| ≤ ‖d‖)
    (hg₁ : ‖g₁‖ ≤ C₂) (hc₂ : |c₂| ≤ B) (hg_sub : ‖g₁ - g₂‖ ≤ D * ‖d‖) :
    ‖(a₁ • e + c₁ • g₁) - (a₂ • e + c₂ • g₂)‖ ≤ (C₁ + C₂ + B * D) * ‖d‖ := by
  rw [show (a₁ • e + c₁ • g₁) - (a₂ • e + c₂ • g₂) =
      (a₁ - a₂) • e + ((c₁ - c₂) • g₁ + c₂ • (g₁ - g₂)) by rw [sub_smul, sub_smul, smul_sub]; abel]
  have h1 : ‖(a₁ - a₂) • e‖ ≤ C₁ * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]; exact ha
  have h2 : ‖(c₁ - c₂) • g₁‖ ≤ C₂ * ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm C₂]
    exact mul_le_mul hc_sub hg₁ (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖c₂ • (g₁ - g₂)‖ ≤ B * D * ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hc₂ hg_sub (norm_nonneg _) ((abs_nonneg _).trans hc₂)
  linarith [norm_add_le ((a₁ - a₂) • e) ((c₁ - c₂) • g₁ + c₂ • (g₁ - g₂)),
    norm_add_le ((c₁ - c₂) • g₁) (c₂ • (g₁ - g₂))]

private lemma norm_gradient_parallelLayerAct_sub_le {σ : ℝ → ℝ} {M₀ M₁ L₂ : ℝ}
    (hσ_diff : Differentiable ℝ σ) (hσ_bdd : ∀ t, |σ t| ≤ M₀)
    (hσ_deriv : ∀ t, |deriv σ t| ≤ M₁)
    (hσ_lip : ∀ s t, |deriv σ s - deriv σ t| ≤ L₂ * |s - t|)
    {d r L : ℕ} {B α : ℝ} (hB : 1 ≤ B) (hα : 1 ≤ α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, |x j| ≤ α)
    {u₁ u₂ : ParallelDNNWeights 1 d r L}
    (hu₁ : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₁ (.hidden l 0 i j)| ≤ B)
    (hu₂ : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₂ (.hidden l 0 i j)| ≤ B) :
    ∀ (l : ℕ) (i : Fin r),
      ‖gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l i x) u₁ -
          gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w 0 l i x) u₂‖ ≤
        layerLipConst d r M₀ M₁ L₂ l * B ^ (2 * l) * α ^ 2 * ‖u₁ - u₂‖ := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hσ_bdd 0)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hσ_deriv 0)
  have hL₂ : 0 ≤ L₂ := by have h01 := hσ_lip 0 1; norm_num at h01; exact (abs_nonneg _).trans h01
  have hcoord : ∀ idx, |u₁ idx - u₂ idx| ≤ ‖u₁ - u₂‖ := fun idx ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u₁ - u₂) idx
  intro l; induction l with
  | zero =>
    intro i
    rw [gradient_parallelLayerAct_zero hσ_diff, gradient_parallelLayerAct_zero hσ_diff,
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hv₀ := norm_layer0_vec_le (L := L) hα hx i
    have hz_sub : |((∑ j : Fin d, u₁ (.input 0 i j.succ) * x j) + u₁ (.input 0 i 0)) -
        ((∑ j : Fin d, u₂ (.input 0 i j.succ) * x j) + u₂ (.input 0 i 0))| ≤
        ((d : ℝ) + 1) * α * ‖u₁ - u₂‖ := by
      refine abs_sub_le_of_norm_gradient_le_convex
        (fun u ↦ (hasGradientAt_layer0_preact i x u).differentiableAt) convex_univ
        (fun u _ ↦ ?_) (mem_univ _) (mem_univ _)
      rw [(hasGradientAt_layer0_preact i x u).gradient]; exact hv₀
    have hprod := mul_le_mul ((hσ_lip _ _).trans (mul_le_mul_of_nonneg_left hz_sub hL₂)) hv₀
      (norm_nonneg _) (by positivity)
    simp only [layerLipConst, mul_zero, pow_zero, mul_one]
    nlinarith [sq_nonneg α, norm_nonneg (u₁ - u₂)]
  | succ l ih =>
    intro i; by_cases hl : l < L - 1
    · rw [gradient_parallelLayerAct_succ_of_lt hσ_diff hl,
        gradient_parallelLayerAct_succ_of_lt hσ_diff hl]
      set z₁ := (∑ j : Fin r, u₁ (.hidden ⟨l, hl⟩ 0 i j.succ) * parallelLayerAct σ u₁ 0 l j x) +
        u₁ (.hidden ⟨l, hl⟩ 0 i 0)
      set z₂ := (∑ j : Fin r, u₂ (.hidden ⟨l, hl⟩ 0 i j.succ) * parallelLayerAct σ u₂ 0 l j x) +
        u₂ (.hidden ⟨l, hl⟩ 0 i 0)
      set g₁ := (∑ j : Fin r,
        (parallelLayerAct σ u₁ 0 l j x •
            EuclideanSpace.single (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i j.succ) 1 +
          u₁ (.hidden ⟨l, hl⟩ 0 i j.succ) •
            gradient (fun w' : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w' 0 l j x) u₁)) +
        EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i 0) 1
      set g₂ := (∑ j : Fin r,
        (parallelLayerAct σ u₂ 0 l j x •
            EuclideanSpace.single (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i j.succ) 1 +
          u₂ (.hidden ⟨l, hl⟩ 0 i j.succ) •
            gradient (fun w' : ParallelDNNWeights 1 d r L ↦ parallelLayerAct σ w' 0 l j x) u₂)) +
        EuclideanSpace.single (.hidden ⟨l, hl⟩ 0 i 0) 1
      rw [show deriv σ z₁ • g₁ - deriv σ z₂ • g₂ =
        (deriv σ z₁ - deriv σ z₂) • g₁ + deriv σ z₂ • (g₁ - g₂) by rw [sub_smul, smul_sub]; abel]
      set A := layerGradConst d r M₀ M₁ l
      set D := layerLipConst d r M₀ M₁ L₂ l
      set Z := (r : ℝ) * M₀ + 1 + (r : ℝ) * A
      have hA : 0 ≤ A := (layerGradConst_pos hM₀ hM₁ l).le
      have hD : 0 ≤ D := (layerLipConst_pos hM₀ hM₁ hL₂ l).le
      have hZ : 0 ≤ Z := by positivity
      have hg₁ : ‖g₁‖ ≤ Z * B ^ (l + 1) * α :=
        norm_layer_lin_grad_le hσ_bdd hl hB hα hu₁
          (fun j ↦ norm_gradient_parallelLayerAct_le hσ_diff hσ_bdd hσ_deriv hB hα hx hu₁ l j) i
      have hz_sub : |z₁ - z₂| ≤ Z * B ^ (l + 1) * α * ‖u₁ - u₂‖ :=
        abs_layer_preact_sub_le hσ_diff hσ_bdd hσ_deriv hl hB hα hx hu₁ hu₂ i
      have hg_sub : ‖g₁ - g₂‖ ≤ (r : ℝ) * (2 * A + D) * B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by
        dsimp only [g₁, g₂]; rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hfacA : A * B ^ l * α ≤ A * B ^ (2 * (l + 1)) * α ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hA)
            (by nlinarith) (by linarith) (by positivity)
        have hB2 : B * B ^ (2 * l) ≤ B ^ (2 * (l + 1)) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ hB (by omega)
        have hsum_le : ∑ _j : Fin r, ((2 * A + D) * B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖) =
            (r : ℝ) * (2 * A + D) * B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by simp [mul_assoc]
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hsum_le
        have he : ‖EuclideanSpace.single
            (ParallelDNNIdx.hidden (K := 1) (d := d) ⟨l, hl⟩ 0 i j.succ) (1 : ℝ)‖ = 1 := by
          simp [PiLp.norm_single]
        have hb := norm_bilinear_grad_diff_le (d := u₁ - u₂) (C₁ := A * B ^ l * α)
          (C₂ := A * B ^ l * α) (B := B) (D := D * B ^ (2 * l) * α ^ 2) he
          (abs_parallelLayerAct_sub_le hσ_diff hσ_bdd hσ_deriv hB hα hx hu₁ hu₂ l j) (hcoord _)
          (norm_gradient_parallelLayerAct_le hσ_diff hσ_bdd hσ_deriv hB hα hx hu₁ l j)
          (hu₂ ⟨l, hl⟩ i j.succ) (ih j)
        have hterm3 : B * (D * B ^ (2 * l) * α ^ 2) ≤ D * B ^ (2 * (l + 1)) * α ^ 2 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 hD) (sq_nonneg _)).trans_eq'
            (by ring)
        exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hterm1 : ‖(deriv σ z₁ - deriv σ z₂) • g₁‖ ≤
          L₂ * Z ^ 2 * B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := mul_le_mul ((hσ_lip _ _).trans (mul_le_mul_of_nonneg_left hz_sub hL₂)) hg₁
          (norm_nonneg _) (by positivity)
        have hBpow : B ^ (l + 1) * B ^ (l + 1) = B ^ (2 * (l + 1)) := by rw [← pow_add, two_mul]
        calc |deriv σ z₁ - deriv σ z₂| * ‖g₁‖
            ≤ L₂ * (Z * B ^ (l + 1) * α * ‖u₁ - u₂‖) * (Z * B ^ (l + 1) * α) := h1
          _ = L₂ * Z ^ 2 * (B ^ (l + 1) * B ^ (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by ring
          _ = L₂ * Z ^ 2 * B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by rw [hBpow]
      have hterm2 : ‖deriv σ z₂ • (g₁ - g₂)‖ ≤
          M₁ * (r : ℝ) * (2 * A + D) * B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hσ_deriv _) hg_sub (norm_nonneg _) hM₁).trans_eq (by ring)
      have hcoef : L₂ * Z ^ 2 + M₁ * (r : ℝ) * (2 * A + D) ≤
          layerLipConst d r M₀ M₁ L₂ (l + 1) := by dsimp only [layerLipConst, Z, A, D]; linarith
      have hfac : 0 ≤ B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖ := by positivity
      exact (norm_add_le _ _).trans ((by linarith : ‖_‖ + ‖_‖ ≤
        (L₂ * Z ^ 2 + M₁ * (r : ℝ) * (2 * A + D)) * (B ^ (2 * (l + 1)) * α ^ 2 * ‖u₁ - u₂‖)).trans
        ((mul_le_mul_of_nonneg_right hcoef hfac).trans_eq (by ring)))
    · simp_rw [parallelLayerAct_succ_of_ge _ _ _ (not_lt.mp hl)]
      have hpow : B ^ (2 * l) ≤ B ^ (2 * (l + 1)) := pow_le_pow_right₀ hB (by omega)
      exact (ih i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (layerLipConst_le_succ hM₀ hM₁ hL₂ l) hpow (pow_nonneg (by linarith) _)
          (layerLipConst_pos hM₀ hM₁ hL₂ (l + 1)).le) (sq_nonneg α)) (norm_nonneg _))

/-- Single-subnetwork weight-gradient norm bound: for `K = 1` and any bounded differentiable `σ`
with `|σ| ≤ M₀` and `|deriv σ| ≤ M₁`, there exists `C₁ > 0` depending only on `(d, r, L, M₀, M₁)`
such that `‖gradient (u ↦ parallelSubNet σ u 0 x) w‖ ≤ C₁ * B ^ (L - 1) * α` whenever hidden
weights are bounded by `B ≥ 1` and input coordinates by `α ≥ 1`. -/
theorem exists_const_norm_gradient_parallelSubNet_le (d r L : ℕ) (M₀ M₁ : ℝ) :
    ∃ C₁ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → ∀ {B α : ℝ}, 1 ≤ B → 1 ≤ α →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {w : ParallelDNNWeights 1 d r L},
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |w (.hidden l 0 i j)| ≤ B) →
      ‖gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ u 0 x) w‖ ≤
        C₁ * B ^ (L - 1) * α := by
  refine ⟨layerGradConst d r (max M₀ 0) (max M₁ 0) (L - 1),
    layerGradConst_pos (le_max_right _ _) (le_max_right _ _) (L - 1),
    fun {σ} hσ_diff hσ_bdd hσ_deriv {B α} hB hα {x} hx {w} hw ↦ ?_⟩
  by_cases hr : 0 < r
  · simp_rw [parallelSubNet_of_pos _ _ _ hr]
    exact norm_gradient_parallelLayerAct_le hσ_diff (fun t ↦ (hσ_bdd t).trans (le_max_left _ _))
      (fun t ↦ (hσ_deriv t).trans (le_max_left _ _)) hB hα hx hw (L - 1) ⟨0, hr⟩
  · have hzero : (fun u : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ u 0 x) = fun _ ↦ 0 := by
      funext u; simp [parallelSubNet_def, hr]
    rw [hzero, gradient_fun_const, norm_zero]
    have hpos :=
      layerGradConst_pos (d := d) (r := r) (le_max_right M₀ 0) (le_max_right M₁ 0) (L - 1)
    positivity

/-- Single-subnetwork Lipschitz continuity in weights on the hidden-weight box `|u.hidden| ≤ B`. -/
theorem exists_const_abs_parallelSubNet_sub_le (d r L : ℕ) (M₀ M₁ : ℝ) :
    ∃ C₁ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → ∀ {B α : ℝ}, 1 ≤ B → 1 ≤ α →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {u₁ u₂ : ParallelDNNWeights 1 d r L},
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₁ (.hidden l 0 i j)| ≤ B) →
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₂ (.hidden l 0 i j)| ≤ B) →
      |parallelSubNet σ u₁ 0 x - parallelSubNet σ u₂ 0 x| ≤ C₁ * B ^ (L - 1) * α * ‖u₁ - u₂‖ := by
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_const_norm_gradient_parallelSubNet_le d r L M₀ M₁
  refine ⟨C₁, hC₁, fun {σ} hσ_diff hσ_bdd hσ_deriv {B α} hB hα {x} hx {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  exact abs_sub_le_of_norm_gradient_le_convex (differentiable_parallelSubNet_weights hσ_diff 0 x)
    (hiddenBox_convex d r L B) (fun _ hu ↦ hgrad hσ_diff hσ_bdd hσ_deriv hB hα hx hu) hu₁ hu₂

/-- Single-subnetwork weight-gradient Lipschitz bound: when `deriv σ` is additionally
`L₂`-Lipschitz, there exists `C₂ > 0` depending only on `(d, r, L, M₀, M₁, L₂)` such that
`‖gradient (u ↦ parallelSubNet σ u 0 x) u₁ - gradient (u ↦ parallelSubNet σ u 0 x) u₂‖ ≤
C₂ * B ^ (2 * L - 2) * α ^ 2 * ‖u₁ - u₂‖`. -/
theorem exists_const_norm_gradient_parallelSubNet_sub_le (d r L : ℕ) (M₀ M₁ L₂ : ℝ) :
    ∃ C₂ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → (∀ s t : ℝ, |deriv σ s - deriv σ t| ≤ L₂ * |s - t|) →
      ∀ {B α : ℝ}, 1 ≤ B → 1 ≤ α → ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {u₁ u₂ : ParallelDNNWeights 1 d r L},
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₁ (.hidden l 0 i j)| ≤ B) →
      (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₂ (.hidden l 0 i j)| ≤ B) →
      ‖gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ u 0 x) u₁ -
          gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ u 0 x) u₂‖ ≤
        C₂ * B ^ (2 * L - 2) * α ^ 2 * ‖u₁ - u₂‖ := by
  refine ⟨layerLipConst d r (max M₀ 0) (max M₁ 0) (max L₂ 0) (L - 1),
    layerLipConst_pos (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (L - 1),
    fun {σ} hσ_diff hσ_bdd hσ_deriv hσ_lip {B α} hB hα {x} hx {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  by_cases hr : 0 < r
  · simp_rw [parallelSubNet_of_pos _ _ _ hr, show 2 * L - 2 = 2 * (L - 1) by omega]
    exact norm_gradient_parallelLayerAct_sub_le hσ_diff
      (fun t ↦ (hσ_bdd t).trans (le_max_left _ _))
      (fun t ↦ (hσ_deriv t).trans (le_max_left _ _))
      (fun s t ↦ (hσ_lip s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      hB hα hx hu₁ hu₂ (L - 1) ⟨0, hr⟩
  · have hzero : (fun u : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ u 0 x) = fun _ ↦ 0 := by
      funext u; simp [parallelSubNet_def, hr]
    rw [hzero, gradient_fun_const, gradient_fun_const, sub_self, norm_zero]
    have hpos := layerLipConst_pos (d := d) (r := r) (le_max_right M₀ 0) (le_max_right M₁ 0)
      (le_max_right L₂ 0) (L - 1)
    positivity

private lemma parallelDNN_eq_sum_subNetSlice (σ : ℝ → ℝ) {K d r L : ℕ}
    (w : ParallelDNNWeights K d r L) (x : EuclideanSpace ℝ (Fin d)) :
    parallelDNN σ w x = ∑ k : Fin K, parallelDNN σ (subNetSlice k w) x := by
  rw [parallelDNN_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [parallelDNN_def, Fin.sum_univ_one, subNetSlice_apply, parallelSubNet_subNetSlice]; rfl

private lemma gradient_parallelDNN_single {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {d r L : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (u : ParallelDNNWeights 1 d r L) :
    gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelDNN σ w x) u =
      parallelSubNet σ u 0 x • EuclideanSpace.single (.outer 0) 1 +
        u (.outer 0) •
          gradient (fun w : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ w 0 x) u := by
  have heq : (fun w : ParallelDNNWeights 1 d r L ↦ parallelDNN σ w x) =
      fun w ↦ w (.outer 0) * parallelSubNet σ w 0 x := by
    funext w; rw [parallelDNN_def, Fin.sum_univ_one]
  rw [heq]
  exact (hasGradientAt_mul_fun (hasGradientAt_eval (.outer 0) u)
    (differentiable_parallelSubNet_weights hσ 0 x u).hasGradientAt).gradient

/-- Weight-gradient norm bound for a `K`-subnetwork parallel DNN:
`‖gradient (u ↦ parallelDNN σ u x) w‖ ≤ C₃ * √K * γ * B ^ (L - 1) * α`. -/
theorem exists_const_norm_gradient_parallelDNN_le (d r L : ℕ) (M₀ M₁ : ℝ) :
    ∃ C₃ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → ∀ {K : ℕ} {γ B α : ℝ}, 1 ≤ γ → 1 ≤ B → 1 ≤ α →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {w : ParallelDNNWeights K d r L}, (∀ k : Fin K, |w (.outer k)| ≤ γ) →
      (∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)), |w (.hidden l k i j)| ≤ B) →
      ‖gradient (fun u : ParallelDNNWeights K d r L ↦ parallelDNN σ u x) w‖ ≤
        C₃ * Real.sqrt (K : ℝ) * γ * B ^ (L - 1) * α := by
  obtain ⟨C₁, hC₁, hsub⟩ := exists_const_norm_gradient_parallelSubNet_le d r L M₀ M₁
  refine ⟨max M₀ 0 + C₁, by linarith [le_max_right M₀ 0],
    fun {σ} hσ_diff hσ_bdd hσ_deriv {K} {γ B α} hγ hB hα {x} hx {w} hw_out hw_hid ↦ ?_⟩
  have hM₀' : ∀ t, |σ t| ≤ max M₀ 0 := fun t ↦ (hσ_bdd t).trans (le_max_left _ _)
  have hsingle : ∀ k : Fin K,
      ‖gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelDNN σ u x) (subNetSlice k w)‖ ≤
        (max M₀ 0 + C₁) * γ * B ^ (L - 1) * α := fun k ↦ by
    rw [gradient_parallelDNN_single hσ_diff]
    have h1 : ‖parallelSubNet σ (subNetSlice k w) 0 x •
        EuclideanSpace.single (ParallelDNNIdx.outer (K := 1) (d := d) (r := r) (L := L) 0)
          (1 : ℝ)‖ ≤ max M₀ 0 := by
      simpa [norm_smul, PiLp.norm_single] using
        abs_parallelSubNet_le (le_max_right M₀ 0) hM₀' (subNetSlice k w) 0 x
    have h2 : ‖subNetSlice k w (.outer 0) •
        gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelSubNet σ u 0 x)
          (subNetSlice k w)‖ ≤ C₁ * γ * B ^ (L - 1) * α := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hw_out k)
        (hsub hσ_diff hσ_bdd hσ_deriv hB hα hx (fun l i j ↦ hw_hid l k i j))
        (norm_nonneg _) (by linarith)).trans_eq (by ring)
    have hprod : 1 ≤ γ * B ^ (L - 1) * α :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hγ (one_le_pow₀ hB)) hα
    exact (norm_add_le _ _).trans (by nlinarith [le_max_right M₀ 0])
  rw [show (fun u : ParallelDNNWeights K d r L ↦ parallelDNN σ u x) =
      fun u ↦ ∑ k : Fin K, parallelDNN σ (subNetSlice k u) x from
    funext fun u ↦ parallelDNN_eq_sum_subNetSlice σ u x]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_gradient_sum_blockSlice (subNetProdEquiv K d r L) subNetSlice
    (fun k u idx ↦ subNetSlice_apply k u idx)
    (fun _ u ↦ parallelDNN σ u x) (fun _ ↦ differentiable_parallelDNN_weights hσ_diff x)]
  refine (Finset.sum_le_sum fun k _ ↦
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (hsingle k)).trans_eq ?_
  simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; ring

/-- Block-orthogonal weight-gradient Lipschitz bound for `parallelDNN` with NO `√K` factor:
`‖gradient (u ↦ parallelDNN σ u x) w₁ - gradient (u ↦ parallelDNN σ u x) w₂‖ ≤
C₄ * γ * B ^ (2 * L - 2) * α ^ 2 * ‖w₁ - w₂‖`. -/
theorem exists_const_norm_gradient_parallelDNN_sub_le (d r L : ℕ) (M₀ M₁ L₂ : ℝ) :
    ∃ C₄ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → (∀ s t : ℝ, |deriv σ s - deriv σ t| ≤ L₂ * |s - t|) →
      ∀ {K : ℕ} {γ B α : ℝ}, 1 ≤ γ → 1 ≤ B → 1 ≤ α →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {w₁ w₂ : ParallelDNNWeights K d r L},
      (∀ k : Fin K, |w₁ (.outer k)| ≤ γ) → (∀ k : Fin K, |w₂ (.outer k)| ≤ γ) →
      (∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)), |w₁ (.hidden l k i j)| ≤ B) →
      (∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)), |w₂ (.hidden l k i j)| ≤ B) →
      ‖gradient (fun u : ParallelDNNWeights K d r L ↦ parallelDNN σ u x) w₁ -
          gradient (fun u : ParallelDNNWeights K d r L ↦ parallelDNN σ u x) w₂‖ ≤
        C₄ * γ * B ^ (2 * L - 2) * α ^ 2 * ‖w₁ - w₂‖ := by
  obtain ⟨C₁, hC₁, hgrad1⟩ := exists_const_norm_gradient_parallelSubNet_le d r L M₀ M₁
  obtain ⟨C₂, hC₂, hlip1⟩ := exists_const_norm_gradient_parallelSubNet_sub_le d r L M₀ M₁ L₂
  refine ⟨2 * C₁ + C₂, by positivity,
    fun {σ} hσ_diff hσ_bdd hσ_deriv hσ_lip {K} {γ B α} hγ hB hα {x} hx {w₁ w₂}
      hw₁_out hw₂_out hw₁_hid hw₂_hid ↦ ?_⟩
  have hsingle : ∀ k : Fin K,
      ‖gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelDNN σ u x) (subNetSlice k w₁) -
          gradient (fun u : ParallelDNNWeights 1 d r L ↦ parallelDNN σ u x) (subNetSlice k w₂)‖ ≤
        (2 * C₁ + C₂) * γ * B ^ (2 * L - 2) * α ^ 2 * ‖subNetSlice k (w₁ - w₂)‖ := fun k ↦ by
    set u₁ := subNetSlice k w₁; set u₂ := subNetSlice k w₂
    have hu₁_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₁ (.hidden l 0 i j)| ≤ B :=
      fun l i j ↦ hw₁_hid l k i j
    have hu₂_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)), |u₂ (.hidden l 0 i j)| ≤ B :=
      fun l i j ↦ hw₂_hid l k i j
    rw [gradient_parallelDNN_single hσ_diff, gradient_parallelDNN_single hσ_diff,
      map_sub (subNetSlice k) w₁ w₂]
    have hfac : C₁ * B ^ (L - 1) * α ≤ C₁ * γ * B ^ (2 * L - 2) * α ^ 2 := by
      have h1 : C₁ * B ^ (L - 1) ≤ C₁ * γ * B ^ (2 * L - 2) := by
        have hb : C₁ * B ^ (L - 1) ≤ C₁ * B ^ (2 * L - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hC₁.le
        exact hb.trans (le_mul_of_one_le_right (by positivity) hγ |>.trans_eq (by ring))
      exact mul_le_mul h1 (by nlinarith) (by linarith) (by positivity)
    have hlip_val : |parallelSubNet σ u₁ 0 x - parallelSubNet σ u₂ 0 x| ≤
        C₁ * B ^ (L - 1) * α * ‖u₁ - u₂‖ :=
      abs_sub_le_of_norm_gradient_le_convex (differentiable_parallelSubNet_weights hσ_diff 0 x)
        (hiddenBox_convex d r L B)
        (fun _ hu ↦ hgrad1 hσ_diff hσ_bdd hσ_deriv hB hα hx hu) hu₁_hid hu₂_hid
    have hcoord : |u₁ (.outer 0) - u₂ (.outer 0)| ≤ ‖u₁ - u₂‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u₁ - u₂) (.outer 0)
    have he : ‖EuclideanSpace.single
        (ParallelDNNIdx.outer (K := 1) (d := d) (r := r) (L := L) 0) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    have hb := norm_bilinear_grad_diff_le (d := u₁ - u₂)
      (C₁ := C₁ * B ^ (L - 1) * α) (C₂ := C₁ * B ^ (L - 1) * α)
      (B := γ) (D := C₂ * B ^ (2 * L - 2) * α ^ 2) he hlip_val hcoord
      (hgrad1 hσ_diff hσ_bdd hσ_deriv hB hα hx hu₁_hid) (hw₂_out k)
      (hlip1 hσ_diff hσ_bdd hσ_deriv hσ_lip hB hα hx hu₁_hid hu₂_hid)
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [show (fun u : ParallelDNNWeights K d r L ↦ parallelDNN σ u x) =
      fun u ↦ ∑ k : Fin K, parallelDNN σ (subNetSlice k u) x from
    funext fun u ↦ parallelDNN_eq_sum_subNetSlice σ u x]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_gradient_sum_blockSlice_sub (subNetProdEquiv K d r L) subNetSlice
    (fun k u idx ↦ subNetSlice_apply k u idx)
    (fun _ u ↦ parallelDNN σ u x) (fun _ ↦ differentiable_parallelDNN_weights hσ_diff x)]
  refine (Finset.sum_le_sum fun k _ ↦
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (hsingle k)).trans_eq ?_
  simp_rw [mul_pow, ← Finset.mul_sum]; rw [← norm_sq_parallelDNNWeights (w₁ - w₂)]

end SubNetGradientBounds

/-! ### 2. Generic Empirical-Risk Gradient Engine and Repaired Lemmas 2 & 3 -/

section GenericRiskEngine

/-- Generic outer-regularized empirical `L₂` risk over an arbitrary Euclidean parameter space. -/
@[expose] def genRegEmpRisk {J : Type*} [Fintype J] (isOuter : J → Bool) {n : ℕ} (c3 : ℝ)
    (f : Fin n → EuclideanSpace ℝ J → ℝ) (Y : Fin n → ℝ) (w : EuclideanSpace ℝ J) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, (Y i - f i w) ^ 2) + c3 * ‖projOuter isOuter w‖ ^ 2

/-- Definitional expansion of `genRegEmpRisk`. -/
theorem genRegEmpRisk_def {J : Type*} [Fintype J] (isOuter : J → Bool) {n : ℕ} (c3 : ℝ)
    (f : Fin n → EuclideanSpace ℝ J → ℝ) (Y : Fin n → ℝ) (w : EuclideanSpace ℝ J) :
    genRegEmpRisk isOuter c3 f Y w =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (Y i - f i w) ^ 2) + c3 * ‖projOuter isOuter w‖ ^ 2 := rfl

private lemma inner_projOuter_left {J : Type*} [Fintype J] (isOuter : J → Bool)
    (u v : EuclideanSpace ℝ J) :
    inner ℝ (projOuter isOuter u) v = inner ℝ (projOuter isOuter u) (projOuter isOuter v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : isOuter j <;> simp [projOuter_apply, h]

private lemma gradient_genRegEmpRisk {J : Type*} [Fintype J] (isOuter : J → Bool)
    {n : ℕ} (c3 : ℝ) {f : Fin n → EuclideanSpace ℝ J → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (Y : Fin n → ℝ) (w : EuclideanSpace ℝ J) :
    gradient (genRegEmpRisk isOuter c3 f Y) w =
      (-(2 * (n : ℝ)⁻¹)) • (∑ i : Fin n, (Y i - f i w) • gradient (f i) w) +
        (2 * c3) • projOuter isOuter w := by
  classical
  have hemp : HasGradientAt (fun u : EuclideanSpace ℝ J ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - f i u) ^ 2)
      ((-(2 * (n : ℝ)⁻¹)) • ∑ i : Fin n, (Y i - f i w) • gradient (f i) w) w := by
    have hsum : HasGradientAt (fun u : EuclideanSpace ℝ J ↦ ∑ i : Fin n, (Y i - f i u) ^ 2)
        (∑ i : Fin n, (-2 * (Y i - f i w)) • gradient (f i) w) w := by
      refine hasGradientAt_sum_fun Finset.univ _ _ w fun i _ ↦ ?_
      have hsub : HasGradientAt (fun u ↦ Y i - f i u) ((-1 : ℝ) • gradient (f i) w) w := by
        rw [show (fun u ↦ Y i - f i u) = fun u ↦ Y i + (-1 : ℝ) * f i u by funext u; ring]
        simpa using hasGradientAt_add_fun
          (hasGradientAt_const (F := EuclideanSpace ℝ J) (c := Y i) (x := w))
          (hasGradientAt_const_mul_fun (-1) (hf i w).hasGradientAt)
      have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (Y i - f i w)) (Y i - f i w) := by
        simpa [pow_one] using hasDerivAt_pow 2 _
      simpa [smul_smul, mul_assoc] using hasGradientAt_comp_real hsq hsub
    convert hasGradientAt_const_mul_fun (n : ℝ)⁻¹ hsum using 1
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  have hpen : HasGradientAt (fun u : EuclideanSpace ℝ J ↦ c3 * ‖projOuter isOuter u‖ ^ 2)
      ((2 * c3) • projOuter isOuter w) w := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hdiff_eq : ∀ d : EuclideanSpace ℝ J,
        c3 * ‖projOuter isOuter (w + d)‖ ^ 2 - c3 * ‖projOuter isOuter w‖ ^ 2 -
          inner ℝ ((2 * c3) • projOuter isOuter w) d = c3 * ‖projOuter isOuter d‖ ^ 2 := fun d ↦ by
      rw [projOuter_add, norm_add_sq_real, real_inner_smul_left, inner_projOuter_left isOuter w d]
      ring
    simp_rw [hdiff_eq, Asymptotics.isLittleO_iff]
    intro ε hε
    by_cases hc0 : c3 = 0
    · refine Filter.Eventually.of_forall fun d ↦ ?_
      rw [hc0, zero_mul, norm_zero]; positivity
    · have hcp : 0 < |c3| := abs_pos.mpr hc0
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ J) (div_pos hε hcp)] with d hd
      have hdn : ‖d‖ ≤ ε / |c3| := (mem_ball_zero_iff.mp hd).le
      calc ‖c3 * ‖projOuter isOuter d‖ ^ 2‖ = |c3| * ‖projOuter isOuter d‖ ^ 2 := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖projOuter isOuter d‖))]
        _ ≤ |c3| * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_left (norm_projOuter_sq_le isOuter d) hcp.le
        _ = (|c3| * ‖d‖) * ‖d‖ := by ring
        _ ≤ (|c3| * (ε / |c3|)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn hcp.le) (norm_nonneg _)
        _ = ε * ‖d‖ := by rw [mul_div_cancel₀ ε hcp.ne']
  exact (hasGradientAt_add_fun hemp hpen).gradient

private lemma sqrt_max_one_eq (x : ℝ) : Real.sqrt (max x 1) = max (Real.sqrt x) 1 := by
  by_cases h1 : x ≤ 1
  · rw [max_eq_right h1, max_eq_right (Real.sqrt_le_sqrt h1 |>.trans_eq Real.sqrt_one),
      Real.sqrt_one]
  · push Not at h1
    rw [max_eq_left h1.le, max_eq_left (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1.le))]

private lemma genRegEmpRisk_res_Q_le {J : Type*} [Fintype J] (isOuter : J → Bool) {n : ℕ}
    {c3 : ℝ} (hc3 : 0 ≤ c3) (f : Fin n → EuclideanSpace ℝ J → ℝ) (Y : Fin n → ℝ)
    {w v : EuclideanSpace ℝ J} {S K_r γStar M₀ t_n L_n C_q : ℝ} (hS : 1 ≤ S) (hK : 1 ≤ K_r)
    (hγ : 1 ≤ γStar) (hM₀ : 0 ≤ M₀) (hLn : 0 < L_n) (hLnt : L_n ≤ t_n) (hCq : 0 ≤ C_q)
    (hFw : ∀ i, |f i w| ≤ S * K_r * γStar * M₀)
    (hFv : ∀ i, |f i v| ≤ S * K_r * (γStar + C_q *
      Real.sqrt ((t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1)) * M₀) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, |Y i - f i w|) ≤ (1 + (2 + C_q) * M₀) * S * K_r * γStar *
      Real.sqrt ((t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1) := by
  set Q := (t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1
  have htL : 1 ≤ t_n / L_n := (one_le_div hLn).mpr hLnt
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le htL (le_max_right _ 1)
  have hsQ1 : 1 ≤ Real.sqrt Q := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hQ1)
  have hSKγ : 1 ≤ S * K_r * γStar :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS hK) hγ
  by_cases hn : n = 0
  · subst hn; simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcs : (∑ i : Fin n, |Y i - f i v|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (Y i - f i v) ^ 2 := by
      simpa [one_mul, one_pow, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |Y i - f i v|)
    have hv_res : (n : ℝ)⁻¹ * (∑ i : Fin n, |Y i - f i v|) ≤
        Real.sqrt (genRegEmpRisk isOuter c3 f Y v) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [genRegEmpRisk, mul_pow]
      have h1 : ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, |Y i - f i v|) ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - f i v) ^ 2 :=
        (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
      linarith [mul_nonneg hc3 (sq_nonneg ‖projOuter isOuter v‖)]
    have hsqrt_Fv : Real.sqrt (genRegEmpRisk isOuter c3 f Y v) ≤ Real.sqrt Q :=
      Real.sqrt_le_sqrt ((le_max_left _ 1).trans
        (le_mul_of_one_le_left (le_trans zero_le_one (le_max_right _ 1)) htL))
    have h1 : Real.sqrt (genRegEmpRisk isOuter c3 f Y v) ≤ S * K_r * γStar * Real.sqrt Q :=
      hsqrt_Fv.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hSKγ)
    have hFvFw : S * K_r * (γStar + C_q * Real.sqrt Q) * M₀ + S * K_r * γStar * M₀ ≤
        (2 + C_q) * M₀ * S * K_r * γStar * Real.sqrt Q := by
      have hγQ : 2 * γStar + C_q * Real.sqrt Q ≤ (2 + C_q) * γStar * Real.sqrt Q := by
        have a1 : γStar ≤ γStar * Real.sqrt Q := le_mul_of_one_le_right (by linarith) hsQ1
        have a2 : Real.sqrt Q ≤ γStar * Real.sqrt Q := le_mul_of_one_le_left (Real.sqrt_nonneg _) hγ
        nlinarith
      calc S * K_r * (γStar + C_q * Real.sqrt Q) * M₀ + S * K_r * γStar * M₀
          = S * K_r * (2 * γStar + C_q * Real.sqrt Q) * M₀ := by ring
        _ ≤ S * K_r * ((2 + C_q) * γStar * Real.sqrt Q) * M₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγQ (by positivity)) hM₀
        _ = (2 + C_q) * M₀ * S * K_r * γStar * Real.sqrt Q := by ring
    have hpt : ∀ i : Fin n, |Y i - f i w| ≤
        |Y i - f i v| + (S * K_r * (γStar + C_q * Real.sqrt Q) * M₀ + S * K_r * γStar * M₀) :=
      fun i ↦ by
        have htri : |Y i - f i w| ≤ |Y i - f i v| + |f i v - f i w| := by
          rw [show Y i - f i w = (Y i - f i v) + (f i v - f i w) by ring]; exact abs_add_le _ _
        have hvw : |f i v - f i w| ≤ |f i v| + |f i w| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (f i v) (-f i w)
        linarith [hFv i, hFw i]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, |Y i - f i w|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (|Y i - f i v| +
            (S * K_r * (γStar + C_q * Real.sqrt Q) * M₀ + S * K_r * γStar * M₀)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, |Y i - f i v|) +
          (S * K_r * (γStar + C_q * Real.sqrt Q) * M₀ + S * K_r * γStar * M₀) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ ≤ S * K_r * γStar * Real.sqrt Q + (2 + C_q) * M₀ * S * K_r * γStar * Real.sqrt Q :=
          add_le_add (hv_res.trans h1) hFvFw
      _ = (1 + (2 + C_q) * M₀) * S * K_r * γStar * Real.sqrt Q := by ring

/-- Generic empirical-risk gradient norm bound under predictor value and gradient bounds. -/
theorem genRegEmpRisk_le_of_bounds {J : Type*} [Fintype J] (isOuter : J → Bool)
    {n L : ℕ} {c3 S K_r M₀ γStar B α t_n L_n C₃ : ℝ} (hc3 : 0 ≤ c3) (hS : 1 ≤ S)
    (hK : 1 ≤ K_r) (hM₀ : 0 ≤ M₀) (hγ : 1 ≤ γStar) (hB : 1 ≤ B) (hα : 1 ≤ α)
    (hLn : 0 < L_n) (hLnt : L_n ≤ t_n) (hC₃ : 0 ≤ C₃)
    {f : Fin n → EuclideanSpace ℝ J → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (Y : Fin n → ℝ) {w v : EuclideanSpace ℝ J}
    (hFw : ∀ i, |f i w| ≤ S * K_r * γStar * M₀)
    (hFv : ∀ i, |f i v| ≤ S * K_r * (γStar + 2 *
      Real.sqrt ((t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1)) * M₀)
    (hgrad : ∀ i, ‖gradient (f i) w‖ ≤ C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α)
    (hproj : ‖projOuter isOuter w‖ ≤ Real.sqrt (S * K_r) * γStar) :
    ‖gradient (genRegEmpRisk isOuter c3 f Y) w‖ ≤
      (2 * (1 + 4 * M₀) * C₃ + 2 * c3 + 1) * S ^ 2 * K_r ^ ((3 : ℝ) / 2) * B ^ (2 * L) *
        γStar ^ 2 * α ^ 2 *
        Real.sqrt ((t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1) := by
  set Q := (t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le ((one_le_div hLn).mpr hLnt) (le_max_right _ 1)
  have hsQ1 : 1 ≤ Real.sqrt Q := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hQ1)
  have hres : (n : ℝ)⁻¹ * (∑ i : Fin n, |Y i - f i w|) ≤
      (1 + 4 * M₀) * S * K_r * γStar * Real.sqrt Q := by
    have hq := genRegEmpRisk_res_Q_le isOuter hc3 f Y hS hK hγ hM₀ hLn hLnt
      (show (0 : ℝ) ≤ 2 by norm_num) hFw hFv
    exact hq.trans_eq (by ring)
  have hgrad_gen : ‖gradient (genRegEmpRisk isOuter c3 f Y) w‖ ≤
      2 * ((1 + 4 * M₀) * S * K_r * γStar * Real.sqrt Q) *
          (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) +
        2 * c3 * (Real.sqrt (S * K_r) * γStar) := by
    rw [gradient_genRegEmpRisk isOuter c3 hf Y w]
    have hemp : ‖(-(2 * (n : ℝ)⁻¹)) • ∑ i : Fin n, (Y i - f i w) • gradient (f i) w‖ ≤
        2 * ((1 + 4 * M₀) * S * K_r * γStar * Real.sqrt Q) *
          (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have hsum : ‖∑ i : Fin n, (Y i - f i w) • gradient (f i) w‖ ≤
          (∑ i : Fin n, |Y i - f i w|) * (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hgrad i) (abs_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (n : ℝ)⁻¹ by positivity)
      have h2 := mul_le_mul_of_nonneg_right hres
        (show 0 ≤ C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α by positivity)
      linarith
    have hpen : ‖(2 * c3) • projOuter isOuter w‖ ≤ 2 * c3 * (Real.sqrt (S * K_r) * γStar) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hproj (by positivity)
    exact (norm_add_le _ _).trans (add_le_add hemp hpen)
  have hK_rpow : K_r * Real.sqrt K_r = K_r ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  have hsS : Real.sqrt S ≤ S := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S by linarith), Real.sqrt_nonneg S]
  have hsSK : Real.sqrt (S * K_r) = Real.sqrt S * Real.sqrt K_r := Real.sqrt_mul (by linarith) _
  set RHS := S ^ 2 * K_r ^ ((3 : ℝ) / 2) * B ^ (2 * L) * γStar ^ 2 * α ^ 2 * Real.sqrt Q
  have hdom1 : ((1 + 4 * M₀) * S * K_r * γStar * Real.sqrt Q) *
      (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) ≤ (1 + 4 * M₀) * C₃ * RHS := by
    have hSK2 : S * Real.sqrt (S * K_r) * K_r ≤ S ^ 2 * K_r ^ ((3 : ℝ) / 2) := by
      rw [hsSK, ← hK_rpow]
      have hS2 : S * Real.sqrt S ≤ S ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hS2 (by positivity)).trans_eq' (by ring)
    rw [show ((1 + 4 * M₀) * S * K_r * γStar * Real.sqrt Q) *
        (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) =
        (1 + 4 * M₀) * C₃ *
          ((S * Real.sqrt (S * K_r) * K_r) * B ^ (L - 1) * γStar ^ 2 * α * Real.sqrt Q) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (by positivity)
    refine mul_le_mul ?_ (show α ≤ α ^ 2 by nlinarith) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hSK2 (pow_le_pow_right₀ hB (by omega)) (by positivity) (by positivity))
      (sq_nonneg _)
  have hdom2 : Real.sqrt (S * K_r) * γStar ≤ RHS := by
    have hsK_le : Real.sqrt K_r ≤ K_r ^ ((3 : ℝ) / 2) := by
      rw [← hK_rpow]; nlinarith [Real.sqrt_nonneg K_r]
    have h1 : Real.sqrt (S * K_r) * γStar ≤ S ^ 2 * K_r ^ ((3 : ℝ) / 2) * γStar ^ 2 := by
      rw [hsSK]
      exact mul_le_mul (mul_le_mul (hsS.trans (by nlinarith)) hsK_le (Real.sqrt_nonneg _)
        (by positivity)) (by nlinarith) (by linarith) (by positivity)
    have h2 : 1 ≤ B ^ (2 * L) * α ^ 2 * Real.sqrt Q :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (by nlinarith)) hsQ1
    exact (le_mul_of_one_le_right (by positivity) h2).trans' h1 |>.trans_eq (by dsimp [RHS]; ring)
  have hRnn : 0 ≤ RHS := by positivity
  have h2d : 2 * (((1 + 4 * M₀) * S * K_r * γStar * Real.sqrt Q) *
      (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α)) ≤ 2 * ((1 + 4 * M₀) * C₃ * RHS) :=
    mul_le_mul_of_nonneg_left hdom1 zero_le_two
  have h2c : 2 * c3 * (Real.sqrt (S * K_r) * γStar) ≤ 2 * c3 * RHS :=
    mul_le_mul_of_nonneg_left hdom2 (by positivity)
  have hlast : 2 * ((1 + 4 * M₀) * C₃ * RHS) + 2 * c3 * RHS ≤
      (2 * (1 + 4 * M₀) * C₃ + 2 * c3 + 1) * RHS := by linarith
  exact (hgrad_gen.trans (by linarith)).trans (hlast.trans_eq (by dsimp [RHS]; ring))

/-- Generic empirical-risk gradient Lipschitz bound under predictor and gradient-Lipschitz
bounds. -/
theorem genRegEmpRisk_sub_le_of_bounds {J : Type*} [Fintype J] (isOuter : J → Bool)
    {n L : ℕ} {c3 S K_r M₀ γStar B α t_n L_n C₃ C₄ : ℝ} (hc3 : 0 ≤ c3) (hS : 1 ≤ S)
    (hK : 1 ≤ K_r) (hM₀ : 0 ≤ M₀) (hγ : 1 ≤ γStar) (hB : 1 ≤ B) (hα : 1 ≤ α)
    (hLn : 0 < L_n) (hLnt : L_n ≤ t_n) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    {f : Fin n → EuclideanSpace ℝ J → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (Y : Fin n → ℝ) {w₁ w₂ v : EuclideanSpace ℝ J}
    (hFw₂ : ∀ i, |f i w₂| ≤ S * K_r * γStar * M₀)
    (hFv : ∀ i, |f i v| ≤ S * K_r * (γStar + 3 *
      Real.sqrt ((t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1)) * M₀)
    (hf_lip : ∀ i, |f i w₁ - f i w₂| ≤
      (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) * ‖w₁ - w₂‖)
    (hgrad : ∀ i, ‖gradient (f i) w₁‖ ≤ C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α)
    (hhlip : ∀ i, ‖gradient (f i) w₁ - gradient (f i) w₂‖ ≤
      C₄ * γStar * B ^ (2 * L - 2) * α ^ 2 * ‖w₁ - w₂‖) :
    ‖gradient (genRegEmpRisk isOuter c3 f Y) w₁ - gradient (genRegEmpRisk isOuter c3 f Y) w₂‖ ≤
      (2 * C₃ ^ 2 + 2 * (1 + 5 * M₀) * C₄ + 2 * c3 + 1) * S *
        max (Real.sqrt (genRegEmpRisk isOuter c3 f Y v)) 1 * γStar ^ 2 * B ^ (3 * L - 1) *
        α ^ 3 * K_r ^ ((3 : ℝ) / 2) * Real.sqrt (t_n / L_n) * ‖w₁ - w₂‖ := by
  set Q := (t_n / L_n) * max (genRegEmpRisk isOuter c3 f Y v) 1
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le ((one_le_div hLn).mpr hLnt) (le_max_right _ 1)
  have hsQ1 : 1 ≤ Real.sqrt Q := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hQ1)
  have hsqrtQ_eq : Real.sqrt Q =
      max (Real.sqrt (genRegEmpRisk isOuter c3 f Y v)) 1 * Real.sqrt (t_n / L_n) := by
    dsimp [Q]
    rw [Real.sqrt_mul (div_nonneg (lt_of_lt_of_le hLn hLnt).le hLn.le), sqrt_max_one_eq, mul_comm]
  have hres : (n : ℝ)⁻¹ * (∑ i : Fin n, |Y i - f i w₂|) ≤
      (1 + 5 * M₀) * S * K_r * γStar * Real.sqrt Q := by
    have hq := genRegEmpRisk_res_Q_le isOuter hc3 f Y hS hK hγ hM₀ hLn hLnt
      (show (0 : ℝ) ≤ 3 by norm_num) hFw₂ hFv
    exact hq.trans_eq (by ring)
  set G := C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α
  set H := C₄ * γStar * B ^ (2 * L - 2) * α ^ 2
  set Res := (1 + 5 * M₀) * S * K_r * γStar * Real.sqrt Q
  have hG_nn : 0 ≤ G := by positivity
  have hH_nn : 0 ≤ H := by positivity
  have hg : ‖gradient (genRegEmpRisk isOuter c3 f Y) w₁ -
      gradient (genRegEmpRisk isOuter c3 f Y) w₂‖ ≤
      (2 * G ^ 2 + 2 * Res * H + 2 * c3) * ‖w₁ - w₂‖ := by
    rw [gradient_genRegEmpRisk isOuter c3 hf Y w₁, gradient_genRegEmpRisk isOuter c3 hf Y w₂]
    set E₁ := (-(2 * (n : ℝ)⁻¹)) • ∑ i : Fin n, (Y i - f i w₁) • gradient (f i) w₁
    set E₂ := (-(2 * (n : ℝ)⁻¹)) • ∑ i : Fin n, (Y i - f i w₂) • gradient (f i) w₂
    set P₁ := (2 * c3) • projOuter isOuter w₁
    set P₂ := (2 * c3) • projOuter isOuter w₂
    rw [show (E₁ + P₁) - (E₂ + P₂) = (E₁ - E₂) + (P₁ - P₂) by abel]
    have hP : ‖P₁ - P₂‖ ≤ 2 * c3 * ‖w₁ - w₂‖ := by
      rw [show P₁ - P₂ = (2 * c3) • projOuter isOuter (w₁ - w₂) by
        dsimp [P₁, P₂]; rw [← smul_sub, ← projOuter_sub]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_projOuter_le isOuter (w₁ - w₂)) (by positivity)
    have hE : ‖E₁ - E₂‖ ≤ (2 * G ^ 2 + 2 * Res * H) * ‖w₁ - w₂‖ := by
      have hrew : E₁ - E₂ = (-(2 * (n : ℝ)⁻¹)) • ∑ i : Fin n,
          (((Y i - f i w₁) - (Y i - f i w₂)) • gradient (f i) w₁ +
            (Y i - f i w₂) • (gradient (f i) w₁ - gradient (f i) w₂)) := by
        dsimp [E₁, E₂]; rw [← smul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; module
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have hterm : ∀ i : Fin n,
          ‖((Y i - f i w₁) - (Y i - f i w₂)) • gradient (f i) w₁ +
            (Y i - f i w₂) • (gradient (f i) w₁ - gradient (f i) w₂)‖ ≤
          G ^ 2 * ‖w₁ - w₂‖ + |Y i - f i w₂| * (H * ‖w₁ - w₂‖) := fun i ↦ by
        have h1 : ‖((Y i - f i w₁) - (Y i - f i w₂)) • gradient (f i) w₁‖ ≤ G ^ 2 * ‖w₁ - w₂‖ := by
          rw [show (Y i - f i w₁) - (Y i - f i w₂) = f i w₂ - f i w₁ by ring,
            norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact (mul_le_mul (hf_lip i) (hgrad i) (norm_nonneg _)
            (mul_nonneg hG_nn (norm_nonneg _))).trans_eq (by ring)
        have h2 : ‖(Y i - f i w₂) • (gradient (f i) w₁ - gradient (f i) w₂)‖ ≤
            |Y i - f i w₂| * (H * ‖w₁ - w₂‖) := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hhlip i) (abs_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      have havg : 2 * (n : ℝ)⁻¹ * ∑ _i : Fin n, (G ^ 2 * ‖w₁ - w₂‖) ≤ 2 * G ^ 2 * ‖w₁ - w₂‖ := by
        by_cases hn : n = 0
        · subst hn
          simp only [CharP.cast_eq_zero, inv_zero, mul_zero, Finset.univ_eq_empty,
            Finset.sum_const, Finset.card_empty, zero_nsmul]
          positivity
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_assoc 2 (n : ℝ)⁻¹ n, inv_mul_cancel₀ hn_pos.ne', mul_one, mul_assoc]
      calc 2 * (n : ℝ)⁻¹ * ‖∑ i : Fin n, _‖
          ≤ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, (G ^ 2 * ‖w₁ - w₂‖ + |Y i - f i w₂| * (H * ‖w₁ - w₂‖)) :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)) (by positivity)
        _ = 2 * (n : ℝ)⁻¹ * ∑ _i : Fin n, (G ^ 2 * ‖w₁ - w₂‖) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |Y i - f i w₂|) * (H * ‖w₁ - w₂‖) := by
            rw [Finset.sum_add_distrib, mul_add]; congr 1; rw [← Finset.sum_mul]; ring
        _ ≤ 2 * G ^ 2 * ‖w₁ - w₂‖ + 2 * Res * (H * ‖w₁ - w₂‖) :=
            add_le_add havg (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = (2 * G ^ 2 + 2 * Res * H) * ‖w₁ - w₂‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  set M := S * K_r ^ ((3 : ℝ) / 2) * γStar ^ 2 * B ^ (3 * L - 1) * α ^ 3 * Real.sqrt Q
  have hK_le : K_r ≤ K_r ^ ((3 : ℝ) / 2) := by
    have hK_rpow : K_r * Real.sqrt K_r = K_r ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    rw [← hK_rpow]
    exact le_mul_of_one_le_right (by linarith)
      (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hK))
  have hdom_Q : S * K_r * γStar ^ 2 * B ^ (2 * L - 2) * α ^ 2 * Real.sqrt Q ≤ M := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine mul_le_mul ?_ (pow_le_pow_right₀ hα (by omega)) (sq_nonneg _) (by positivity)
    refine mul_le_mul ?_ (pow_le_pow_right₀ hB (by omega)) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by linarith)) (sq_nonneg _)
  have hdom_1 : S * K_r * γStar ^ 2 * B ^ (2 * L - 2) * α ^ 2 ≤ M :=
    (le_mul_of_one_le_right (by positivity) hsQ1).trans hdom_Q
  have h1_le_M : 1 ≤ M := by
    have hbase : (1 : ℝ) ≤ (S * K_r * γStar ^ (2 : ℕ)) * (B ^ (2 * L - 2) * α ^ (2 : ℕ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hS hK) (one_le_pow₀ hγ))
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hα))
    exact (hbase.trans_eq (by ring)).trans hdom_1
  have hG_sq : G ^ 2 = C₃ ^ 2 * (S * K_r * γStar ^ 2 * B ^ (2 * L - 2) * α ^ 2) := by
    have hSKsq : Real.sqrt (S * K_r) ^ 2 = S * K_r := Real.sq_sqrt (by positivity)
    have hBsq : (B ^ (L - 1)) ^ 2 = B ^ (2 * L - 2) := by rw [← pow_mul]; congr 1; omega
    dsimp [G]; calc (C₃ * Real.sqrt (S * K_r) * γStar * B ^ (L - 1) * α) ^ 2
        = C₃ ^ 2 * (Real.sqrt (S * K_r) ^ 2 * γStar ^ 2 * (B ^ (L - 1)) ^ 2 * α ^ 2) := by ring
      _ = C₃ ^ 2 * (S * K_r * γStar ^ 2 * B ^ (2 * L - 2) * α ^ 2) := by rw [hSKsq, hBsq]
  have hcoef : 2 * G ^ 2 + 2 * Res * H + 2 * c3 ≤
      (2 * C₃ ^ 2 + 2 * (1 + 5 * M₀) * C₄ + 2 * c3 + 1) * M := by
    have hResH : 2 * Res * H =
        2 * (1 + 5 * M₀) * C₄ * (S * K_r * γStar ^ 2 * B ^ (2 * L - 2) * α ^ 2 * Real.sqrt Q) := by
      dsimp [Res, H]; ring
    have a1 := mul_le_mul_of_nonneg_left hdom_1 (show 0 ≤ 2 * C₃ ^ 2 by positivity)
    have a2 := mul_le_mul_of_nonneg_left hdom_Q (show 0 ≤ 2 * (1 + 5 * M₀) * C₄ by positivity)
    have a3 : 2 * c3 ≤ 2 * c3 * M := le_mul_of_one_le_right (by positivity) h1_le_M
    have hMnn : 0 ≤ M := by positivity
    linarith [hG_sq, hResH]
  refine hg.trans ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq ?_)
  dsimp [M]; rw [hsqrtQ_eq]; ring

private lemma norm_sq_projOuter_parallel {K d r L : ℕ} (w : ParallelDNNWeights K d r L) :
    ‖projOuter parallelOuterMask w‖ ^ 2 = ∑ k : Fin K, (w (.outer k)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (parallelDNNIdxEquiv K d r L).symm.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin K × Fin r × Fin (d + 1),
      (projOuter parallelOuterMask w ((parallelDNNIdxEquiv K d r L).symm (.inl x))) ^ 2 = 0 :=
    Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
      change (projOuter parallelOuterMask w (.input k i j)) ^ 2 = 0; simp [projOuter_apply]
  have h2 : ∑ x : Fin (L - 1) × Fin K × Fin r × Fin (r + 1),
      (projOuter parallelOuterMask w ((parallelDNNIdxEquiv K d r L).symm (.inr (.inl x)))) ^ 2 =
      0 := Finset.sum_eq_zero fun ⟨l, k, i, j⟩ _ ↦ by
    change (projOuter parallelOuterMask w (.hidden l k i j)) ^ 2 = 0; simp [projOuter_apply]
  have h3 : ∑ k : Fin K,
      (projOuter parallelOuterMask w ((parallelDNNIdxEquiv K d r L).symm (.inr (.inr k)))) ^ 2 =
      ∑ k : Fin K, (w (.outer k)) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    change (projOuter parallelOuterMask w (.outer k)) ^ 2 = _; simp [projOuter_apply]
  rw [h1, h2, h3, zero_add, zero_add]

private lemma regEmpRisk_eq_genRegEmpRisk (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : ParallelDNNWeights K d r L) :
    regEmpRisk σ c3 X Y w =
      genRegEmpRisk parallelOuterMask c3 (fun i u ↦ parallelDNN σ u (X i)) Y w := by
  by_cases hn : n = 0
  · subst hn; rw [regEmpRisk_zero_samples, genRegEmpRisk, norm_sq_projOuter_parallel]; simp
  · rw [regEmpRisk_of_ne_zero σ hn, genRegEmpRisk, norm_sq_projOuter_parallel]

/-- Uniform value bound on `parallelDNN` under bounded activation and outer weights. -/
theorem abs_parallelDNN_le {σ : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hσ : ∀ t, |σ t| ≤ M₀)
    {K d r L : ℕ} {γ : ℝ} {w : ParallelDNNWeights K d r L}
    (hw : ∀ k : Fin K, |w (.outer k)| ≤ γ) (x : EuclideanSpace ℝ (Fin d)) :
    |parallelDNN σ w x| ≤ (K : ℝ) * γ * M₀ := by
  rw [parallelDNN_def]
  calc |∑ k : Fin K, w (.outer k) * parallelSubNet σ w k x|
      ≤ ∑ k : Fin K, |w (.outer k) * parallelSubNet σ w k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, γ * M₀ := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw k) (abs_parallelSubNet_le hM₀ hσ w k x) (abs_nonneg _)
          ((abs_nonneg _).trans (hw k))
    _ = (K : ℝ) * γ * M₀ := by simp [mul_assoc]

private lemma norm_projOuter_parallel_le {K d r L : ℕ} {γ : ℝ}
    {w : ParallelDNNWeights K d r L} (hγ : 0 ≤ γ) (hw : ∀ k : Fin K, |w (.outer k)| ≤ γ) :
    ‖projOuter parallelOuterMask w‖ ≤ Real.sqrt (1 * (K : ℝ)) * γ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_projOuter_parallel]
  refine (Finset.sum_le_sum fun k _ ↦ by
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) hγ |>.mpr (hw k)).trans_eq ?_
  simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]

private lemma abs_parallelDNN_sub_le_of_box {σ : ℝ → ℝ} (hσ_diff : Differentiable ℝ σ)
    {K d r L : ℕ} {γ B α C₃ : ℝ}
    (hgrad : ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ParallelDNNWeights K d r L),
      (∀ j, |x j| ≤ α) → (∀ k, |u (.outer k)| ≤ γ) →
      (∀ l k i j, |u (.hidden l k i j)| ≤ B) →
      ‖gradient (fun w ↦ parallelDNN σ w x) u‖ ≤ C₃ * Real.sqrt (1 * (K : ℝ)) * γ * B ^ (L - 1) * α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, |x j| ≤ α) {w₁ w₂ : ParallelDNNWeights K d r L}
    (hw₁_out : ∀ k, |w₁ (.outer k)| ≤ γ) (hw₂_out : ∀ k, |w₂ (.outer k)| ≤ γ)
    (hw₁_hid : ∀ l k i j, |w₁ (.hidden l k i j)| ≤ B)
    (hw₂_hid : ∀ l k i j, |w₂ (.hidden l k i j)| ≤ B) :
    |parallelDNN σ w₁ x - parallelDNN σ w₂ x| ≤
      (C₃ * Real.sqrt (1 * (K : ℝ)) * γ * B ^ (L - 1) * α) * ‖w₁ - w₂‖ := by
  let Sbox : Set (ParallelDNNWeights K d r L) :=
    {u | (∀ k, |u (.outer k)| ≤ γ) ∧ ∀ l k i' j', |u (.hidden l k i' j')| ≤ B}
  have hconv : Convex ℝ Sbox := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    refine ⟨fun k ↦ ?_, fun l k i' j' ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * u₁ (.outer k) + b * u₂ (.outer k)|
          ≤ |a * u₁ (.outer k)| + |b * u₂ (.outer k)| := abs_add_le _ _
        _ = a * |u₁ (.outer k)| + b * |u₂ (.outer k)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * γ + b * γ := add_le_add (mul_le_mul_of_nonneg_left (hu₁.1 k) ha)
          (mul_le_mul_of_nonneg_left (hu₂.1 k) hb)
        _ = γ := by linear_combination γ * hab
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * u₁ (.hidden l k i' j') + b * u₂ (.hidden l k i' j')|
          ≤ |a * u₁ (.hidden l k i' j')| + |b * u₂ (.hidden l k i' j')| := abs_add_le _ _
        _ = a * |u₁ (.hidden l k i' j')| + b * |u₂ (.hidden l k i' j')| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hu₁.2 l k i' j') ha)
          (mul_le_mul_of_nonneg_left (hu₂.2 l k i' j') hb)
        _ = B := by linear_combination B * hab
  exact abs_sub_le_of_norm_gradient_le_convex (differentiable_parallelDNN_weights hσ_diff x) hconv
    (fun _ hu ↦ hgrad x _ hx hu.1 hu.2) ⟨hw₁_out, hw₁_hid⟩ ⟨hw₂_out, hw₂_hid⟩

/-- Triangle-inequality bound on `|y|` from `|x| ≤ γ` and `(x - y)^2 ≤ c^2 * Q`. -/
theorem abs_le_of_sq_sub_le {x y γ c Q : ℝ} (hc : 0 ≤ c)
    (hx : |x| ≤ γ) (hsq : (x - y) ^ 2 ≤ c ^ 2 * Q) : |y| ≤ γ + c * Real.sqrt Q := by
  have h1 : |x - y| ≤ c * Real.sqrt Q := by
    rw [← Real.sqrt_sq_eq_abs]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have h2 : |y| ≤ |x - y| + |x| := by
    simpa [sub_zero, abs_sub_comm] using abs_sub_le y x 0
  linarith

/-- Any function on a Euclidean space over an empty index type has zero gradient. -/
theorem gradient_zero_of_isEmpty {ι : Type*} [Fintype ι] (he : ∀ _ : ι, False)
    (f : EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι) : gradient f w = 0 := by
  ext idx; exact (he idx).elim

private lemma parallelDNNIdx_zero_empty {d r L : ℕ} : ParallelDNNIdx 0 d r L → False
  | .input k _ _ => Fin.elim0 k
  | .hidden _ k _ _ => Fin.elim0 k
  | .outer k => Fin.elim0 k

end GenericRiskEngine

section RegEmpRiskBounds

/-- Repaired Lemma 2: under the explicit input-domain bound `|X i j| ≤ α_n`,
there exists a positive constant `c10 > 0` depending only on `(d, r, L, σ, c3)` that bounds
`‖gradient (regEmpRisk σ c3 X Y) w‖` uniformly across all sample sizes `n`, widths `K`, and radii.
-/
theorem exists_const_norm_gradient_regEmpRisk_le {σ : ℝ → ℝ}
    (hσ_bdd : ∃ M₀ : ℝ, ∀ t : ℝ, |σ t| ≤ M₀) (hσ_diff : Differentiable ℝ σ)
    (hσ_deriv : ∃ M₁ : ℝ, ∀ t : ℝ, |deriv σ t| ≤ M₁) (d r L : ℕ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    ∃ c10 > 0, ∀ {K n : ℕ} {α_n t_n L_n γStar Bn : ℝ},
      1 ≤ α_n → 0 < L_n → L_n ≤ t_n → 1 ≤ γStar → 1 ≤ Bn →
      ∀ {X : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ (i : Fin n) (j : Fin d), |X i j| ≤ α_n) →
      ∀ (Y : Fin n → ℝ) {w v : ParallelDNNWeights K d r L},
      (∀ k : Fin K, |w (.outer k)| ≤ γStar) →
      (∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)),
        |w (.hidden l k i j)| ≤ Bn) →
      (∀ idx : ParallelDNNIdx K d r L,
        (w idx - v idx) ^ 2 ≤ (2 * t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1) →
      ‖gradient (regEmpRisk σ c3 X Y) w‖ ≤
        c10 * (K : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γStar ^ 2 * α_n ^ 2 *
          Real.sqrt ((t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1) := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := hσ_bdd; obtain ⟨M₁_raw, hM₁_raw⟩ := hσ_deriv
  let M₀ := max M₀_raw 0; let M₁ := max M₁_raw 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ t, |σ t| ≤ M₀ := fun t ↦ (hM₀_raw t).trans (le_max_left _ _)
  have hM₁ : ∀ t, |deriv σ t| ≤ M₁ := fun t ↦ (hM₁_raw t).trans (le_max_left _ _)
  obtain ⟨C₃, hC₃, hgrad_dnn⟩ := exists_const_norm_gradient_parallelDNN_le d r L M₀ M₁
  refine ⟨2 * (1 + 4 * M₀) * C₃ + 2 * c3 + 1, by positivity,
    fun {K n} {α_n t_n L_n γStar Bn} hα hLn hLnt hγ hB {X} hX Y {w v} hw_out hw_hid hdist ↦ ?_⟩
  by_cases hK0 : K = 0
  · subst hK0; rw [gradient_zero_of_isEmpty parallelDNNIdx_zero_empty, norm_zero]
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; simp
  · have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hK0)
    have hfn : (regEmpRisk σ c3 X Y : ParallelDNNWeights K d r L → ℝ) =
        genRegEmpRisk parallelOuterMask c3
          (fun i (u : ParallelDNNWeights K d r L) ↦ parallelDNN σ u (X i)) Y :=
      funext fun u ↦ regEmpRisk_eq_genRegEmpRisk σ c3 X Y u
    let Q := (t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1
    have hQ : 0 ≤ Q := mul_nonneg (div_pos (lt_of_lt_of_le hLn hLnt) hLn).le
      (le_trans zero_le_one (le_max_right _ 1))
    have hv_out : ∀ k : Fin K, |v (.outer k)| ≤ γStar + 2 * Real.sqrt Q := fun k ↦
      abs_le_of_sq_sub_le (by norm_num) (hw_out k) ((hdist (.outer k)).trans (by
        have h2 : 2 * t_n / L_n * max (regEmpRisk σ c3 X Y v) 1 = 2 * Q := by dsimp [Q]; ring
        linarith))
    have hg := genRegEmpRisk_le_of_bounds parallelOuterMask hc3 le_rfl hK1 hM₀_nn hγ hB hα
      hLn hLnt hC₃.le (fun i ↦ differentiable_parallelDNN_weights hσ_diff (X i)) Y
      (w := w) (v := v)
      (fun i ↦ by simpa using abs_parallelDNN_le hM₀_nn hM₀ hw_out (X i))
      (fun i ↦ by
        have h1 := abs_parallelDNN_le hM₀_nn hM₀ hv_out (X i)
        simpa [one_mul, Q, regEmpRisk_eq_genRegEmpRisk] using h1)
      (fun i ↦ by simpa using hgrad_dnn hσ_diff hM₀ hM₁ hγ hB hα (hX i) hw_out hw_hid)
      (norm_projOuter_parallel_le (by linarith) hw_out)
    rw [← hfn] at hg
    simpa only [one_pow, mul_one] using hg

/-- Euclidean-norm corollary of repaired Lemma 2, replacing coordinatewise
`(w idx - v idx) ^ 2 ≤ ...` with `‖w - v‖ ^ 2 ≤ ...`. -/
theorem exists_const_norm_gradient_regEmpRisk_le_of_norm_sq {σ : ℝ → ℝ}
    (hσ_bdd : ∃ M₀ : ℝ, ∀ t : ℝ, |σ t| ≤ M₀) (hσ_diff : Differentiable ℝ σ)
    (hσ_deriv : ∃ M₁ : ℝ, ∀ t : ℝ, |deriv σ t| ≤ M₁) (d r L : ℕ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    ∃ c10 > 0, ∀ {K n : ℕ} {α_n t_n L_n γStar Bn : ℝ},
      1 ≤ α_n → 0 < L_n → L_n ≤ t_n → 1 ≤ γStar → 1 ≤ Bn →
      ∀ {X : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ (i : Fin n) (j : Fin d), |X i j| ≤ α_n) →
      ∀ (Y : Fin n → ℝ) {w v : ParallelDNNWeights K d r L},
      (∀ k : Fin K, |w (.outer k)| ≤ γStar) →
      (∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)),
        |w (.hidden l k i j)| ≤ Bn) →
      ‖w - v‖ ^ 2 ≤ (2 * t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1 →
      ‖gradient (regEmpRisk σ c3 X Y) w‖ ≤
        c10 * (K : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γStar ^ 2 * α_n ^ 2 *
          Real.sqrt ((t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1) := by
  obtain ⟨c10, hc10, hle2⟩ :=
    exists_const_norm_gradient_regEmpRisk_le hσ_bdd hσ_diff hσ_deriv d r L hc3
  exact ⟨c10, hc10, fun {K n} {α_n t_n L_n γStar Bn} hα hLn hLnt hγ hB {X} hX Y {w v}
    hw_out hw_hid hnorm ↦ hle2 hα hLn hLnt hγ hB hX Y hw_out hw_hid fun idx ↦
      (sq_sub_apply_le_norm_sq w v idx).trans hnorm⟩

/-- Repaired Lemma 3: under the explicit input-domain bound `|X i j| ≤ α_n` and
repaired coordinatewise magnitude bounds `max |w₁| |w₂| ≤ γStar, Bn`, there exists `c11 > 0`
depending only on `(d, r, L, σ, c3)` bounding the gradient Lipschitz constant of `regEmpRisk`. -/
theorem exists_const_norm_gradient_regEmpRisk_sub_le {σ : ℝ → ℝ}
    (hσ_bdd : ∃ M₀ : ℝ, ∀ t : ℝ, |σ t| ≤ M₀) (hσ_diff : Differentiable ℝ σ)
    (hσ_deriv : ∃ M₁ : ℝ, ∀ t : ℝ, |deriv σ t| ≤ M₁)
    (hσ_lip : ∃ L₂ : ℝ, ∀ s t : ℝ, |deriv σ s - deriv σ t| ≤ L₂ * |s - t|)
    (d r L : ℕ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    ∃ c11 > 0, ∀ {K n : ℕ} {α_n t_n L_n γStar Bn : ℝ},
      1 ≤ α_n → 0 < L_n → L_n ≤ t_n → 1 ≤ γStar → 1 ≤ Bn →
      ∀ {X : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ (i : Fin n) (j : Fin d), |X i j| ≤ α_n) →
      ∀ (Y : Fin n → ℝ) {w₁ w₂ v : ParallelDNNWeights K d r L},
      (∀ k : Fin K, max |w₁ (.outer k)| |w₂ (.outer k)| ≤ γStar) →
      (∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)),
        max |w₁ (.hidden l k i j)| |w₂ (.hidden l k i j)| ≤ Bn) →
      ‖w₂ - v‖ ^ 2 ≤ 8 * (t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1 →
      ‖gradient (regEmpRisk σ c3 X Y) w₁ - gradient (regEmpRisk σ c3 X Y) w₂‖ ≤
        c11 * max (Real.sqrt (regEmpRisk σ c3 X Y v)) 1 * γStar ^ 2 * Bn ^ (3 * L - 1) *
          α_n ^ 3 * (K : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (t_n / L_n) * ‖w₁ - w₂‖ := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := hσ_bdd; obtain ⟨M₁_raw, hM₁_raw⟩ := hσ_deriv
  obtain ⟨L₂_raw, hL₂_raw⟩ := hσ_lip
  let M₀ := max M₀_raw 0; let M₁ := max M₁_raw 0; let L₂ := max L₂_raw 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ t, |σ t| ≤ M₀ := fun t ↦ (hM₀_raw t).trans (le_max_left _ _)
  have hM₁ : ∀ t, |deriv σ t| ≤ M₁ := fun t ↦ (hM₁_raw t).trans (le_max_left _ _)
  have hL₂ : ∀ s t, |deriv σ s - deriv σ t| ≤ L₂ * |s - t| := fun s t ↦
    (hL₂_raw s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨C₃, hC₃, hgrad_dnn⟩ := exists_const_norm_gradient_parallelDNN_le d r L M₀ M₁
  obtain ⟨C₄, hC₄, hlip_dnn⟩ := exists_const_norm_gradient_parallelDNN_sub_le d r L M₀ M₁ L₂
  refine ⟨2 * C₃ ^ 2 + 2 * (1 + 5 * M₀) * C₄ + 2 * c3 + 1, by positivity,
    fun {K n} {α_n t_n L_n γStar Bn} hα hLn hLnt hγ hB {X} hX Y {w₁ w₂ v}
      hw_out hw_hid hdist ↦ ?_⟩
  by_cases hK0 : K = 0
  · subst hK0
    rw [gradient_zero_of_isEmpty parallelDNNIdx_zero_empty _ w₁,
      gradient_zero_of_isEmpty parallelDNNIdx_zero_empty _ w₂, sub_self, norm_zero,
      Nat.cast_zero, Real.zero_rpow (by norm_num)]; simp
  · have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hK0)
    have hw₁_out : ∀ k, |w₁ (.outer k)| ≤ γStar := fun k ↦ (le_max_left _ _).trans (hw_out k)
    have hw₂_out : ∀ k, |w₂ (.outer k)| ≤ γStar := fun k ↦ (le_max_right _ _).trans (hw_out k)
    have hw₁_hid : ∀ l k i j, |w₁ (.hidden l k i j)| ≤ Bn :=
      fun l k i j ↦ (le_max_left _ _).trans (hw_hid l k i j)
    have hw₂_hid : ∀ l k i j, |w₂ (.hidden l k i j)| ≤ Bn :=
      fun l k i j ↦ (le_max_right _ _).trans (hw_hid l k i j)
    set Q := (t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1
    have hQ : 0 ≤ Q := mul_nonneg (div_pos (lt_of_lt_of_le hLn hLnt) hLn).le
      (le_trans zero_le_one (le_max_right _ 1))
    have hv_out : ∀ k : Fin K, |v (.outer k)| ≤ γStar + 3 * Real.sqrt Q := fun k ↦
      abs_le_of_sq_sub_le (by norm_num) (hw₂_out k)
        (((sq_sub_apply_le_norm_sq w₂ v (.outer k)).trans hdist).trans (by
          have h8 : 8 * (t_n / L_n) * max (regEmpRisk σ c3 X Y v) 1 = 8 * Q := by dsimp [Q]; ring
          linarith))
    have hbox_lip : ∀ i : Fin n, |parallelDNN σ w₁ (X i) - parallelDNN σ w₂ (X i)| ≤
        (C₃ * Real.sqrt (1 * (K : ℝ)) * γStar * Bn ^ (L - 1) * α_n) * ‖w₁ - w₂‖ := fun i ↦
      abs_parallelDNN_sub_le_of_box hσ_diff
        (fun x u hx hu1 hu2 ↦ by simpa using hgrad_dnn hσ_diff hM₀ hM₁ hγ hB hα hx hu1 hu2)
        (hX i) hw₁_out hw₂_out hw₁_hid hw₂_hid
    have hfn : (regEmpRisk σ c3 X Y : ParallelDNNWeights K d r L → ℝ) =
        genRegEmpRisk parallelOuterMask c3
          (fun i (u : ParallelDNNWeights K d r L) ↦ parallelDNN σ u (X i)) Y :=
      funext fun u ↦ regEmpRisk_eq_genRegEmpRisk σ c3 X Y u
    have hg := genRegEmpRisk_sub_le_of_bounds parallelOuterMask hc3 le_rfl hK1 hM₀_nn hγ hB hα
      hLn hLnt hC₃.le hC₄.le (fun i ↦ differentiable_parallelDNN_weights hσ_diff (X i)) Y
      (w₁ := w₁) (w₂ := w₂) (v := v)
      (fun i ↦ by simpa using abs_parallelDNN_le hM₀_nn hM₀ hw₂_out (X i))
      (fun i ↦ by
        have h1 := abs_parallelDNN_le hM₀_nn hM₀ hv_out (X i)
        simpa [one_mul, Q, regEmpRisk_eq_genRegEmpRisk] using h1)
      hbox_lip
      (fun i ↦ by simpa using hgrad_dnn hσ_diff hM₀ hM₁ hγ hB hα (hX i) hw₁_out hw₁_hid)
      (fun i ↦ hlip_dnn hσ_diff hM₀ hM₁ hL₂ hγ hB hα (hX i) hw₁_out hw₂_out hw₁_hid hw₂_hid)
    rw [← hfn] at hg
    simpa only [mul_one] using hg

end RegEmpRiskBounds

end Papers.arxiv_2210_01443

end
