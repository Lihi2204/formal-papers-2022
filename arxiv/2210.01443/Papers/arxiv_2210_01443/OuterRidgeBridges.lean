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

public import Papers.arxiv_2210_01443.GradientDescent
public import Papers.arxiv_2210_01443.InteractionDefs

/-!
# Outer-Weight Ridge Polyak–Łojasiewicz and Convexity Bridges

Outer-weight ridge Polyak–Łojasiewicz and slicewise convexity bridges (Section 4.2 Step 5) for
both `regEmpRisk` and `interactionRegEmpRisk` under standard Lean axioms for Kohler and Krzyżak
(`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `liftParallelOuter`, `extractParallelOuter`,
  `regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk`,
  `regEmpRisk_outer_polyak_lojasiewicz`, `regEmpRisk_outer_convex_le`.
* `interactionOuterEquiv`, `liftInteractionOuter`, `extractInteractionOuter`,
  `interactionOuterBasis`, `interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk`,
  `interactionRegEmpRisk_outer_polyak_lojasiewicz`, `interactionRegEmpRisk_outer_convex_le`.

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), Section 4.2 Step 5
  (lines 1762–1825): `regEmpRisk_outer_polyak_lojasiewicz`, `regEmpRisk_outer_convex_le`,
  `interactionRegEmpRisk_outer_polyak_lojasiewicz`, `interactionRegEmpRisk_outer_convex_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric Set Topology WithLp

section OuterRidgeBridges

private lemma inner_gradient_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {w : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f w)
    (idx : ι) :
    HasDerivAt (fun s : ℝ ↦ f (w + s • EuclideanSpace.single idx 1)) (gradient f w idx) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • EuclideanSpace.single idx (1 : ℝ))
      (EuclideanSpace.single idx 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single idx (1 : ℝ))).const_add w
  have heq : inner ℝ (gradient f w) (EuclideanSpace.single idx 1) = gradient f w idx := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  rw [← heq, inner_gradient_left]
  exact (show HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • EuclideanSpace.single idx 1) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hline

private lemma ridgeLeastSquaresRisk_convex_le {α : Type*} {K n : ℕ}
    (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) {c3 : ℝ} (hc3 : 0 ≤ c3)
    (a b : EuclideanSpace ℝ (Fin K)) :
    ridgeLeastSquaresRisk B x y c3 a - ridgeLeastSquaresRisk B x y c3 b ≤
      inner ℝ (gradient (ridgeLeastSquaresRisk B x y c3) a) (a - b) := by
  have hsub : ridgeLeastSquaresRisk B x y c3 b - ridgeLeastSquaresRisk B x y c3 a -
      inner ℝ (gradient (ridgeLeastSquaresRisk B x y c3) a) (b - a) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin K, (b k - a k) * B k (x i)) ^ 2 +
        c3 * ∑ k : Fin K, (b k - a k) ^ 2 := by
    rw [ridgeLeastSquaresRisk_eq_inv_mul_sum, ridgeLeastSquaresRisk_eq_inv_mul_sum,
      PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, gradient_ridgeLeastSquaresRisk_apply, PiLp.sub_apply]
    have h1 : ∑ k : Fin K, (b k - a k) * (2 * (n : ℝ)⁻¹ *
          ∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) * B k (x i) + 2 * c3 * a k) =
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) *
          (∑ k : Fin K, (b k - a k) * B k (x i)) +
          2 * c3 * ∑ k : Fin K, (b k - a k) * a k := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [h1]
    have hquad_i : ∀ i : Fin n,
        ((∑ k : Fin K, b k * B k (x i)) - y i) ^ 2 -
          ((∑ k : Fin K, a k * B k (x i)) - y i) ^ 2 -
          2 * (((∑ j : Fin K, a j * B j (x i)) - y i) *
            (∑ k : Fin K, (b k - a k) * B k (x i))) =
          (∑ k : Fin K, (b k - a k) * B k (x i)) ^ 2 := fun i ↦ by
      have hdiff : ((∑ k : Fin K, b k * B k (x i)) - y i) -
          ((∑ k : Fin K, a k * B k (x i)) - y i) =
          ∑ k : Fin K, (b k - a k) * B k (x i) := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hdiff]; ring
    have hquad_k : ∀ k : Fin K, (b k) ^ 2 - (a k) ^ 2 - 2 * ((b k - a k) * a k) =
        (b k - a k) ^ 2 := fun k ↦ by ring
    have hsum_i :
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ k : Fin K, b k * B k (x i)) - y i) ^ 2 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ k : Fin K, a k * B k (x i)) - y i) ^ 2 -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) *
            (∑ k : Fin K, (b k - a k) * B k (x i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin K, (b k - a k) * B k (x i)) ^ 2 := by
      have hmid :
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) *
            (∑ k : Fin K, (b k - a k) * B k (x i)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (((∑ j : Fin K, a j * B j (x i)) - y i) *
            (∑ k : Fin K, (b k - a k) * B k (x i))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmid]
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, hquad_i]
    have hsum_k :
        c3 * ∑ k : Fin K, b k ^ 2 - c3 * ∑ k : Fin K, a k ^ 2 -
          2 * c3 * ∑ k : Fin K, (b k - a k) * a k =
        c3 * ∑ k : Fin K, (b k - a k) ^ 2 := by
      have hmid :
          2 * c3 * ∑ k : Fin K, (b k - a k) * a k =
          c3 * ∑ k : Fin K, 2 * ((b k - a k) * a k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmid]
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, hquad_k]
    linarith [hsum_i, hsum_k]
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin K, (b k - a k) * B k (x i)) ^ 2 +
      c3 * ∑ k : Fin K, (b k - a k) ^ 2 :=
    add_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hc3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hneg : inner ℝ (gradient (ridgeLeastSquaresRisk B x y c3) a) (a - b) =
      -inner ℝ (gradient (ridgeLeastSquaresRisk B x y c3) a) (b - a) := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- Embeds an outer weight vector `a : EuclideanSpace ℝ (Fin K)` into `ParallelDNNWeights K d r L`
with zero input and hidden coordinates. -/
def liftParallelOuter {K d r L : ℕ} (a : EuclideanSpace ℝ (Fin K)) :
    ParallelDNNWeights K d r L :=
  (EuclideanSpace.equiv (ParallelDNNIdx K d r L) ℝ).symm fun
    | .outer k => a k
    | _ => 0

/-- Extracts the outer weight coordinates of `w : ParallelDNNWeights K d r L`. -/
def extractParallelOuter {K d r L : ℕ} (w : ParallelDNNWeights K d r L) :
    EuclideanSpace ℝ (Fin K) :=
  (EuclideanSpace.equiv (Fin K) ℝ).symm fun k ↦ w (.outer k)

@[simp]
theorem liftParallelOuter_outer {K d r L : ℕ} (a : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    liftParallelOuter (d := d) (r := r) (L := L) a (.outer k) = a k := rfl

@[simp]
theorem extractParallelOuter_apply {K d r L : ℕ} (w : ParallelDNNWeights K d r L) (k : Fin K) :
    extractParallelOuter w k = w (.outer k) := rfl

private lemma replaceOuter_liftParallelOuter_subNet_eq {σ : ℝ → ℝ} {K d r L : ℕ}
    (w : ParallelDNNWeights K d r L) (a : EuclideanSpace ℝ (Fin K)) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    parallelSubNet σ (replaceOuter parallelOuterMask w (liftParallelOuter a)) k x =
      parallelSubNet σ w k x :=
  parallelSubNet_congr σ (fun _ _ ↦ by simp [replaceOuter_apply])
    (fun _ _ _ ↦ by simp [replaceOuter_apply]) x

/-- Outer-weight ridge equivalence for `regEmpRisk`: holding inner weights fixed at `w` and
varying the outer weights via `a` equals `ridgeLeastSquaresRisk` on the subnetwork basis
`fun k x ↦ parallelSubNet σ w k x`. -/
theorem regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : ParallelDNNWeights K d r L) (a : EuclideanSpace ℝ (Fin K)) :
    regEmpRisk σ c3 X Y (replaceOuter parallelOuterMask w (liftParallelOuter a)) =
      ridgeLeastSquaresRisk (fun k x ↦ parallelSubNet σ w k x) X Y c3 a := by
  have hdnn : ∀ i : Fin n,
      parallelDNN σ (replaceOuter parallelOuterMask w (liftParallelOuter a)) (X i) =
        ∑ k : Fin K, a k * parallelSubNet σ w k (X i) := fun i ↦ by
    rw [parallelDNN_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [replaceOuter_apply, parallelOuterMask_outer, ↓reduceIte, liftParallelOuter_outer,
      replaceOuter_liftParallelOuter_subNet_eq]
  by_cases hn : n = 0
  · subst hn
    simp only [regEmpRisk_zero_samples, ridgeLeastSquaresRisk_zero_samples, replaceOuter_apply,
      parallelOuterMask_outer, ↓reduceIte, liftParallelOuter_outer]
  · simp only [regEmpRisk_of_ne_zero σ hn, ridgeLeastSquaresRisk_eq_inv_mul_sum, hdnn,
      replaceOuter_apply, parallelOuterMask_outer, ↓reduceIte, liftParallelOuter_outer]
    congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma parallelOuter_grad_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {K d r L n : ℕ}
    (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : ParallelDNNWeights K d r L) (k : Fin K) :
    gradient (ridgeLeastSquaresRisk (fun j x ↦ parallelSubNet σ w j x) X Y c3)
        (extractParallelOuter w) k =
      gradient (regEmpRisk σ c3 X Y) w (.outer k) := by
  let F_r := ridgeLeastSquaresRisk (fun j x ↦ parallelSubNet σ w j x) X Y c3
  have hcurve : ∀ s : ℝ,
      F_r (extractParallelOuter w + s • EuclideanSpace.single k 1) =
        regEmpRisk σ c3 X Y (w + s • EuclideanSpace.single (.outer k) 1) := fun s ↦ by
    dsimp only [F_r]
    rw [← regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
    congr 1; ext idx; cases idx with
    | input _ _ _ => simp [replaceOuter_apply]
    | hidden _ _ _ _ => simp [replaceOuter_apply]
    | outer j => simp [replaceOuter_apply]
  have hd_left := inner_gradient_single
    (differentiable_ridgeLeastSquaresRisk (fun j x ↦ parallelSubNet σ w j x) X Y c3
      (extractParallelOuter w)) k
  have hd_right := inner_gradient_single
    (differentiable_regEmpRisk hσ c3 X Y w) (.outer k)
  rw [funext hcurve] at hd_left
  exact hd_left.unique hd_right

private lemma replaceOuter_eq_lift_extract_parallel {K d r L : ℕ}
    (w aStar : ParallelDNNWeights K d r L) :
    replaceOuter parallelOuterMask w aStar =
      replaceOuter parallelOuterMask w (liftParallelOuter (extractParallelOuter aStar)) := by
  ext idx; cases idx <;> simp [replaceOuter_apply]

/-- Outer-weight Polyak–Łojasiewicz inequality for `regEmpRisk` (Section 4.2 Step 5):
for any `0 < c3` and any `w, aStar : ParallelDNNWeights K d r L`,
`4 * c3 * (regEmpRisk σ c3 X Y w - regEmpRisk σ c3 X Y (replaceOuter parallelOuterMask w aStar)) ≤
  ‖projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)‖ ^ 2`. -/
theorem regEmpRisk_outer_polyak_lojasiewicz {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {K d r L n : ℕ}
    {c3 : ℝ} (hc3 : 0 < c3) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w aStar : ParallelDNNWeights K d r L) :
    4 * c3 * (regEmpRisk σ c3 X Y w -
        regEmpRisk σ c3 X Y (replaceOuter parallelOuterMask w aStar)) ≤
      ‖projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)‖ ^ 2 := by
  let B : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ parallelSubNet σ w k x
  obtain ⟨⟨aOpt, haOpt_min, _⟩, hpl⟩ := exists_isMinOn_ridgeLeastSquaresRisk B X Y hc3
  have hw_eq : regEmpRisk σ c3 X Y w =
      ridgeLeastSquaresRisk B X Y c3 (extractParallelOuter w) := by
    rw [← regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
    congr 1; ext idx; cases idx <;> simp [replaceOuter_apply]
  have haStar_eq : regEmpRisk σ c3 X Y (replaceOuter parallelOuterMask w aStar) =
      ridgeLeastSquaresRisk B X Y c3 (extractParallelOuter aStar) := by
    rw [replaceOuter_eq_lift_extract_parallel, regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
  have hnorm_eq : ‖projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)‖ ^ 2 =
      ‖gradient (ridgeLeastSquaresRisk B X Y c3) (extractParallelOuter w)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← (parallelDNNIdxEquiv K d r L).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ x : Fin K × Fin r × Fin (d + 1),
        (projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)
          ((parallelDNNIdxEquiv K d r L).symm (.inl x))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
        change (projOuter parallelOuterMask _ (.input k i j)) ^ 2 = 0; simp [projOuter_apply]
    have h2 : ∑ x : Fin (L - 1) × Fin K × Fin r × Fin (r + 1),
        (projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)
          ((parallelDNNIdxEquiv K d r L).symm (.inr (.inl x)))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ⟨l, k, i, j⟩ _ ↦ by
        change (projOuter parallelOuterMask _ (.hidden l k i j)) ^ 2 = 0; simp [projOuter_apply]
    have h3 : ∑ k : Fin K,
        (projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)
          ((parallelDNNIdxEquiv K d r L).symm (.inr (.inr k)))) ^ 2 =
        ∑ k : Fin K, (gradient (ridgeLeastSquaresRisk B X Y c3) (extractParallelOuter w) k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        change (projOuter parallelOuterMask _ (.outer k)) ^ 2 = _
        simp only [projOuter_apply, parallelOuterMask_outer, ↓reduceIte]
        rw [parallelOuter_grad_eq hσ c3 X Y w k]
    rw [h1, h2, h3, zero_add, zero_add]
  have hopt_le := haOpt_min (extractParallelOuter aStar)
  have hpl_w := hpl aOpt haOpt_min (extractParallelOuter w)
  rw [hw_eq, haStar_eq, hnorm_eq]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hopt_le (ridgeLeastSquaresRisk B X Y c3
    (extractParallelOuter w))) (by linarith : 0 ≤ 4 * c3)]

/-- Slicewise outer-weight convexity inequality for `regEmpRisk` matching
`gdIter_outer_convex_telescope`. -/
theorem regEmpRisk_outer_convex_le {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {K d r L n : ℕ}
    {c3 : ℝ} (hc3 : 0 ≤ c3) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w aStar : ParallelDNNWeights K d r L) :
    regEmpRisk σ c3 X Y w - regEmpRisk σ c3 X Y (replaceOuter parallelOuterMask w aStar) ≤
      inner ℝ (projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w))
        (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar) := by
  let B : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ parallelSubNet σ w k x
  have hw_eq : regEmpRisk σ c3 X Y w =
      ridgeLeastSquaresRisk B X Y c3 (extractParallelOuter w) := by
    rw [← regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
    congr 1; ext idx; cases idx <;> simp [replaceOuter_apply]
  have haStar_eq : regEmpRisk σ c3 X Y (replaceOuter parallelOuterMask w aStar) =
      ridgeLeastSquaresRisk B X Y c3 (extractParallelOuter aStar) := by
    rw [replaceOuter_eq_lift_extract_parallel, regEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
  have hinner_eq :
      inner ℝ (projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w))
          (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar) =
        inner ℝ (gradient (ridgeLeastSquaresRisk B X Y c3) (extractParallelOuter w))
          (extractParallelOuter w - extractParallelOuter aStar) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← (parallelDNNIdxEquiv K d r L).symm.sum_comp,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have h1 : ∑ x : Fin K × Fin r × Fin (d + 1),
        (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar)
          ((parallelDNNIdxEquiv K d r L).symm (.inl x)) *
          projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)
            ((parallelDNNIdxEquiv K d r L).symm (.inl x)) = 0 :=
      Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
        change (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar) (.input k i j) *
          projOuter parallelOuterMask _ (.input k i j) = 0
        simp [projOuter_apply]
    have h2 : ∑ x : Fin (L - 1) × Fin K × Fin r × Fin (r + 1),
        (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar)
          ((parallelDNNIdxEquiv K d r L).symm (.inr (.inl x))) *
          projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)
            ((parallelDNNIdxEquiv K d r L).symm (.inr (.inl x))) = 0 :=
      Finset.sum_eq_zero fun ⟨l, k, i, j⟩ _ ↦ by
        change (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar)
            (.hidden l k i j) *
          projOuter parallelOuterMask _ (.hidden l k i j) = 0
        simp [projOuter_apply]
    have h3 : ∑ k : Fin K,
        (projOuter parallelOuterMask w - projOuter parallelOuterMask aStar)
          ((parallelDNNIdxEquiv K d r L).symm (.inr (.inr k))) *
          projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w)
            ((parallelDNNIdxEquiv K d r L).symm (.inr (.inr k))) =
        ∑ k : Fin K, (extractParallelOuter w k - extractParallelOuter aStar k) *
          (gradient (ridgeLeastSquaresRisk B X Y c3) (extractParallelOuter w) k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        change (projOuter parallelOuterMask w (.outer k) -
            projOuter parallelOuterMask aStar (.outer k)) *
          projOuter parallelOuterMask (gradient (regEmpRisk σ c3 X Y) w) (.outer k) = _
        simp only [projOuter_apply, parallelOuterMask_outer, ↓reduceIte]
        rw [parallelOuter_grad_eq hσ c3 X Y w k]; rfl
    rw [h1, h2, h3, zero_add, zero_add]
    simp_rw [PiLp.sub_apply]
  rw [hw_eq, haStar_eq, hinner_eq]
  exact ridgeLeastSquaresRisk_convex_le B X Y hc3 (extractParallelOuter w)
    (extractParallelOuter aStar)

/-- Canonical bijection between `Fin (d.choose dStar * K)` and the interaction model's outer
coordinate index pairs `({S : Finset (Fin d) // S.card = dStar} × Fin K)`. -/
def interactionOuterEquiv (d dStar K : ℕ) :
    Fin (d.choose dStar * K) ≃ {S : Finset (Fin d) // S.card = dStar} × Fin K :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Embeds a flattened outer weight vector `a : EuclideanSpace ℝ (Fin (d.choose dStar * K))` into
`InteractionDNNWeights K d dStar r L` with zero input and hidden coordinates. -/
def liftInteractionOuter {K d dStar r L : ℕ}
    (a : EuclideanSpace ℝ (Fin (d.choose dStar * K))) :
    InteractionDNNWeights K d dStar r L :=
  (EuclideanSpace.equiv (InteractionDNNIdx K d dStar r L) ℝ).symm fun
    | .mk I (.outer k) => a ((interactionOuterEquiv d dStar K).symm (I, k))
    | _ => 0

/-- Extracts and flattens the outer weight coordinates of `w : InteractionDNNWeights K d dStar r L`.
-/
def extractInteractionOuter {K d dStar r L : ℕ} (w : InteractionDNNWeights K d dStar r L) :
    EuclideanSpace ℝ (Fin (d.choose dStar * K)) :=
  (EuclideanSpace.equiv (Fin (d.choose dStar * K)) ℝ).symm fun m ↦
    w (.mk (interactionOuterEquiv d dStar K m).1 (.outer (interactionOuterEquiv d dStar K m).2))

@[simp]
theorem liftInteractionOuter_outer {K d dStar r L : ℕ}
    (a : EuclideanSpace ℝ (Fin (d.choose dStar * K)))
    (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K) :
    liftInteractionOuter (r := r) (L := L) a (.mk I (.outer k)) =
      a ((interactionOuterEquiv d dStar K).symm (I, k)) := rfl

@[simp]
theorem extractInteractionOuter_apply {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (m : Fin (d.choose dStar * K)) :
    extractInteractionOuter w m =
      w (.mk (interactionOuterEquiv d dStar K m).1
        (.outer (interactionOuterEquiv d dStar K m).2)) := rfl

/-- Projected subnetwork basis `(I, k) ↦ f_{w_I, k, 1}^{(L)}(x_I)` indexed by
`Fin (d.choose dStar * K)` for fixing inner weights in the interaction-model outer ridge problem.
-/
def interactionOuterBasis (σ : ℝ → ℝ) {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (m : Fin (d.choose dStar * K))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let p := interactionOuterEquiv d dStar K m
  parallelSubNet σ (interactionSlice p.1 w) p.2 (coordSubspaceProj p.1 x)

/-- Definitional expansion of `interactionOuterBasis`. -/
theorem interactionOuterBasis_def (σ : ℝ → ℝ) {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (m : Fin (d.choose dStar * K))
    (x : EuclideanSpace ℝ (Fin d)) :
    interactionOuterBasis σ w m x =
      let p := interactionOuterEquiv d dStar K m
      parallelSubNet σ (interactionSlice p.1 w) p.2 (coordSubspaceProj p.1 x) := rfl

private lemma replaceOuter_liftInteractionOuter_subNet_eq {σ : ℝ → ℝ} {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (a : EuclideanSpace ℝ (Fin (d.choose dStar * K)))
    (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K) (x : EuclideanSpace ℝ (Fin dStar)) :
    parallelSubNet σ
        (interactionSlice I (replaceOuter interactionOuterMask w (liftInteractionOuter a))) k x =
      parallelSubNet σ (interactionSlice I w) k x :=
  parallelSubNet_congr σ (fun _ _ ↦ by simp [replaceOuter_apply])
    (fun _ _ _ ↦ by simp [replaceOuter_apply]) x

/-- Outer-weight ridge equivalence for `interactionRegEmpRisk`: holding inner weights fixed at `w`
and varying outer weights via `a` equals `ridgeLeastSquaresRisk` on the projected subnetwork basis
`interactionOuterBasis σ w`. -/
theorem interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk (σ : ℝ → ℝ)
    {K d dStar r L n : ℕ} (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L)
    (a : EuclideanSpace ℝ (Fin (d.choose dStar * K))) :
    interactionRegEmpRisk σ c3 X Y
        (replaceOuter interactionOuterMask w (liftInteractionOuter a)) =
      ridgeLeastSquaresRisk (interactionOuterBasis σ w) X Y c3 a := by
  let e := interactionOuterEquiv d dStar K
  have hsum_out (u : EuclideanSpace ℝ (Fin (d.choose dStar * K))) :
      ∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K, (u (e.symm (I, k))) ^ 2 =
        ∑ m : Fin (d.choose dStar * K), (u m) ^ 2 := by
    rw [← Fintype.sum_prod_type', e.symm.sum_comp (fun m ↦ (u m) ^ 2)]
  have hdnn : ∀ i : Fin n,
      interactionDNN σ (replaceOuter interactionOuterMask w (liftInteractionOuter a)) (X i) =
        ∑ m : Fin (d.choose dStar * K), a m * interactionOuterBasis σ w m (X i) := fun i ↦ by
    rw [← e.symm.sum_comp (fun m ↦ a m * interactionOuterBasis σ w m (X i)),
      Fintype.sum_prod_type, interactionDNN_def]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [parallelDNN_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [interactionSlice_apply, replaceOuter_apply, interactionOuterMask_mk,
      parallelOuterMask_outer, ↓reduceIte, liftInteractionOuter_outer,
      replaceOuter_liftInteractionOuter_subNet_eq]
    dsimp [interactionOuterBasis]
    rw [e.apply_symm_apply]
  have hpen :
      ∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K,
        (interactionSlice I (replaceOuter interactionOuterMask w (liftInteractionOuter a))
          (.outer k)) ^ 2 = ∑ m : Fin (d.choose dStar * K), (a m) ^ 2 := by
    calc ∑ I, ∑ k, (interactionSlice I (replaceOuter interactionOuterMask w
            (liftInteractionOuter a)) (.outer k)) ^ 2
        = ∑ I, ∑ k, (a (e.symm (I, k))) ^ 2 := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [interactionSlice_apply, replaceOuter_apply, interactionOuterMask_mk,
            parallelOuterMask_outer, ↓reduceIte, liftInteractionOuter_outer]
          rfl
      _ = ∑ m : Fin (d.choose dStar * K), (a m) ^ 2 := hsum_out a
  by_cases hn : n = 0
  · subst hn
    simp only [interactionRegEmpRisk_zero_samples, ridgeLeastSquaresRisk_zero_samples]
    change c3 * ∑ I, ∑ k, (interactionSlice I (replaceOuter interactionOuterMask w
      (liftInteractionOuter a)) (.outer k)) ^ 2 = c3 * ∑ m, a m ^ 2
    rw [hpen]
  · rw [interactionRegEmpRisk_of_ne_zero σ hn, ridgeLeastSquaresRisk_eq_inv_mul_sum]
    change (n : ℝ)⁻¹ * ∑ i : Fin n,
        (Y i - interactionDNN σ (replaceOuter interactionOuterMask w (liftInteractionOuter a))
          (X i)) ^ 2 + c3 * ∑ I, ∑ k, (interactionSlice I (replaceOuter interactionOuterMask w
          (liftInteractionOuter a)) (.outer k)) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ m : Fin (d.choose dStar * K),
        a m * interactionOuterBasis σ w m (X i) - Y i) ^ 2 + c3 * ∑ m, a m ^ 2
    rw [hpen]; congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hdnn i]; ring

private lemma interactionOuter_grad_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {K d dStar r L n : ℕ}
    (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L) (m : Fin (d.choose dStar * K)) :
    gradient (ridgeLeastSquaresRisk (interactionOuterBasis σ w) X Y c3)
        (extractInteractionOuter w) m =
      gradient (interactionRegEmpRisk σ c3 X Y) w
        (.mk (interactionOuterEquiv d dStar K m).1
          (.outer (interactionOuterEquiv d dStar K m).2)) := by
  let e := interactionOuterEquiv d dStar K
  let F_r := ridgeLeastSquaresRisk (interactionOuterBasis σ w) X Y c3
  let p_idx : InteractionDNNIdx K d dStar r L := .mk (e m).1 (.outer (e m).2)
  have hcurve : ∀ s : ℝ,
      F_r (extractInteractionOuter w + s • EuclideanSpace.single m 1) =
        interactionRegEmpRisk σ c3 X Y (w + s • EuclideanSpace.single p_idx 1) := fun s ↦ by
    dsimp only [F_r]
    rw [← interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
    congr 1; ext ⟨I, idx⟩; cases idx with
    | input _ _ _ => simp [replaceOuter_apply, p_idx]
    | hidden _ _ _ _ => simp [replaceOuter_apply, p_idx]
    | outer k =>
      simp only [replaceOuter_apply, interactionOuterMask_mk, parallelOuterMask_outer, ↓reduceIte,
        liftInteractionOuter_outer, PiLp.add_apply, PiLp.smul_apply, extractInteractionOuter_apply,
        PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, p_idx]
      have hiff : (interactionOuterEquiv d dStar K).symm (I, k) = m ↔
          I = (e m).1 ∧ k = (e m).2 := by
        change e.symm (I, k) = m ↔ _
        rw [Equiv.symm_apply_eq]; exact Prod.ext_iff
      by_cases hm : I = (e m).1 ∧ k = (e m).2
      · have h1 : (interactionOuterEquiv d dStar K).symm (I, k) = m := hiff.mpr hm
        have h2 : (InteractionDNNIdx.mk I (.outer k) : InteractionDNNIdx K d dStar r L) =
            .mk (e m).1 (.outer (e m).2) := by
          rw [hm.1, hm.2]
        simp [e, h1, h2]
      · have h1 : (interactionOuterEquiv d dStar K).symm (I, k) ≠ m := fun h ↦ hm (hiff.mp h)
        have h2 : (InteractionDNNIdx.mk I (.outer k) : InteractionDNNIdx K d dStar r L) ≠
            .mk (e m).1 (.outer (e m).2) := by
          intro h; cases h; exact hm ⟨rfl, rfl⟩
        simp [e, h1, h2]
  have hd_left := inner_gradient_single
    (differentiable_ridgeLeastSquaresRisk (interactionOuterBasis σ w) X Y c3
      (extractInteractionOuter w)) m
  have hd_right := inner_gradient_single
    (differentiable_interactionRegEmpRisk hσ c3 X Y w) p_idx
  rw [funext hcurve] at hd_left
  exact hd_left.unique hd_right

private lemma replaceOuter_eq_lift_extract_interaction {K d dStar r L : ℕ}
    (w aStar : InteractionDNNWeights K d dStar r L) :
    replaceOuter interactionOuterMask w aStar =
      replaceOuter interactionOuterMask w
        (liftInteractionOuter (extractInteractionOuter aStar)) := by
  ext ⟨I, idx⟩; cases idx with
  | input _ _ _ => simp [replaceOuter_apply]
  | hidden _ _ _ _ => simp [replaceOuter_apply]
  | outer k =>
    simp only [replaceOuter_apply, interactionOuterMask_mk, parallelOuterMask_outer, ↓reduceIte,
      liftInteractionOuter_outer, extractInteractionOuter_apply]
    have hp := (interactionOuterEquiv d dStar K).apply_symm_apply (I, k)
    rw [Prod.ext_iff] at hp
    rw [hp.1, hp.2]

private lemma replaceOuter_liftInteractionOuter_self {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) :
    replaceOuter interactionOuterMask w (liftInteractionOuter (extractInteractionOuter w)) = w := by
  rw [← replaceOuter_eq_lift_extract_interaction w w, replaceOuter_self]

/-- Outer-weight Polyak–Łojasiewicz inequality for `interactionRegEmpRisk` (Section 3.3 / Step 5):
for any `0 < c3` and any `w, aStar : InteractionDNNWeights K d dStar r L`,
`4 * c3 * (interactionRegEmpRisk σ c3 X Y w -
  interactionRegEmpRisk σ c3 X Y (replaceOuter interactionOuterMask w aStar)) ≤
  ‖projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)‖ ^ 2`. -/
theorem interactionRegEmpRisk_outer_polyak_lojasiewicz {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d dStar r L n : ℕ} {c3 : ℝ} (hc3 : 0 < c3)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w aStar : InteractionDNNWeights K d dStar r L) :
    4 * c3 * (interactionRegEmpRisk σ c3 X Y w -
        interactionRegEmpRisk σ c3 X Y (replaceOuter interactionOuterMask w aStar)) ≤
      ‖projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)‖ ^ 2 := by
  let B := interactionOuterBasis σ w
  obtain ⟨⟨aOpt, haOpt_min, _⟩, hpl⟩ := exists_isMinOn_ridgeLeastSquaresRisk B X Y hc3
  have hw_eq : interactionRegEmpRisk σ c3 X Y w =
      ridgeLeastSquaresRisk B X Y c3 (extractInteractionOuter w) := by
    rw [← interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk,
      replaceOuter_liftInteractionOuter_self]
  have haStar_eq : interactionRegEmpRisk σ c3 X Y (replaceOuter interactionOuterMask w aStar) =
      ridgeLeastSquaresRisk B X Y c3 (extractInteractionOuter aStar) := by
    rw [replaceOuter_eq_lift_extract_interaction,
      interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
  have hnorm_eq :
      ‖projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)‖ ^ 2 =
        ‖gradient (ridgeLeastSquaresRisk B X Y c3) (extractInteractionOuter w)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← (interactionDNNIdxEquiv K d dStar r L).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ idx : ParallelDNNIdx K dStar r L,
          (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
            (.mk I idx)) ^ 2 =
          ∑ k : Fin K, (gradient (interactionRegEmpRisk σ c3 X Y) w (.mk I (.outer k))) ^ 2 := by
      intro I
      rw [← (parallelDNNIdxEquiv K dStar r L).symm.sum_comp, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      have h1 : ∑ x : Fin K × Fin r × Fin (dStar + 1),
          (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
            (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inl x)))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
          change (projOuter interactionOuterMask _ (.mk I (.input k i j))) ^ 2 = 0
          simp [projOuter_apply]
      have h2 : ∑ x : Fin (L - 1) × Fin K × Fin r × Fin (r + 1),
          (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
            (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inl x))))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun ⟨l, k, i, j⟩ _ ↦ by
          change (projOuter interactionOuterMask _ (.mk I (.hidden l k i j))) ^ 2 = 0
          simp [projOuter_apply]
      have h3 : ∑ k : Fin K,
          (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
            (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inr k))))) ^ 2 =
          ∑ k : Fin K, (gradient (interactionRegEmpRisk σ c3 X Y) w (.mk I (.outer k))) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          change (projOuter interactionOuterMask _ (.mk I (.outer k))) ^ 2 = _
          simp [projOuter_apply]
      rw [h1, h2, h3, zero_add, zero_add]
    have hsum : ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ idx : ParallelDNNIdx K dStar r L,
          (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
            ((interactionDNNIdxEquiv K d dStar r L).symm (I, idx))) ^ 2 =
        ∑ m : Fin (d.choose dStar * K),
          (gradient (ridgeLeastSquaresRisk B X Y c3) (extractInteractionOuter w) m) ^ 2 := by
      simp_rw [show ∀ I idx, (interactionDNNIdxEquiv K d dStar r L).symm (I, idx) = .mk I idx
          from fun _ _ ↦ rfl, hsplit, ← Fintype.sum_prod_type']
      rw [← (interactionOuterEquiv d dStar K).sum_comp]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [interactionOuter_grad_eq hσ c3 X Y w m]
    exact hsum
  have hopt_le := haOpt_min (extractInteractionOuter aStar)
  have hpl_w := hpl aOpt haOpt_min (extractInteractionOuter w)
  rw [hw_eq, haStar_eq, hnorm_eq]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hopt_le (ridgeLeastSquaresRisk B X Y c3
    (extractInteractionOuter w))) (by linarith : 0 ≤ 4 * c3)]

/-- Slicewise outer-weight convexity inequality for `interactionRegEmpRisk` matching
`gdIter_outer_convex_telescope`. -/
theorem interactionRegEmpRisk_outer_convex_le {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d dStar r L n : ℕ} {c3 : ℝ} (hc3 : 0 ≤ c3)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w aStar : InteractionDNNWeights K d dStar r L) :
    interactionRegEmpRisk σ c3 X Y w -
        interactionRegEmpRisk σ c3 X Y (replaceOuter interactionOuterMask w aStar) ≤
      inner ℝ (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w))
        (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar) := by
  let B := interactionOuterBasis σ w
  have hw_eq : interactionRegEmpRisk σ c3 X Y w =
      ridgeLeastSquaresRisk B X Y c3 (extractInteractionOuter w) := by
    rw [← interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk,
      replaceOuter_liftInteractionOuter_self]
  have haStar_eq : interactionRegEmpRisk σ c3 X Y (replaceOuter interactionOuterMask w aStar) =
      ridgeLeastSquaresRisk B X Y c3 (extractInteractionOuter aStar) := by
    rw [replaceOuter_eq_lift_extract_interaction,
      interactionRegEmpRisk_replaceOuter_eq_ridgeLeastSquaresRisk]
  have hinner_eq :
      inner ℝ (projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w))
          (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar) =
        inner ℝ (gradient (ridgeLeastSquaresRisk B X Y c3) (extractInteractionOuter w))
          (extractInteractionOuter w - extractInteractionOuter aStar) := by
    rw [PiLp.inner_apply, PiLp.inner_apply,
      ← (interactionDNNIdxEquiv K d dStar r L).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hsplit : ∀ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ idx : ParallelDNNIdx K dStar r L,
          (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar) (.mk I idx) *
            projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
              (.mk I idx) =
          ∑ k : Fin K, (w (.mk I (.outer k)) - aStar (.mk I (.outer k))) *
            gradient (interactionRegEmpRisk σ c3 X Y) w (.mk I (.outer k)) := by
      intro I
      rw [← (parallelDNNIdxEquiv K dStar r L).symm.sum_comp, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      have h1 : ∑ x : Fin K × Fin r × Fin (dStar + 1),
          (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar)
              (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inl x))) *
            projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
              (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inl x))) = 0 :=
        Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
          change (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar)
              (.mk I (.input k i j)) *
            projOuter interactionOuterMask _ (.mk I (.input k i j)) = 0
          simp [projOuter_apply]
      have h2 : ∑ x : Fin (L - 1) × Fin K × Fin r × Fin (r + 1),
          (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar)
              (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inl x)))) *
            projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
              (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inl x)))) = 0 :=
        Finset.sum_eq_zero fun ⟨l, k, i, j⟩ _ ↦ by
          change (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar)
              (.mk I (.hidden l k i j)) *
            projOuter interactionOuterMask _ (.mk I (.hidden l k i j)) = 0
          simp [projOuter_apply]
      have h3 : ∑ k : Fin K,
          (projOuter interactionOuterMask w - projOuter interactionOuterMask aStar)
              (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inr k)))) *
            projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
              (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inr k)))) =
          ∑ k : Fin K, (w (.mk I (.outer k)) - aStar (.mk I (.outer k))) *
            gradient (interactionRegEmpRisk σ c3 X Y) w (.mk I (.outer k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          change (projOuter interactionOuterMask w (.mk I (.outer k)) -
              projOuter interactionOuterMask aStar (.mk I (.outer k))) *
              projOuter interactionOuterMask (gradient (interactionRegEmpRisk σ c3 X Y) w)
                (.mk I (.outer k)) = _
          simp [projOuter_apply]
      rw [h1, h2, h3, zero_add, zero_add]
    simp_rw [show ∀ I idx, (interactionDNNIdxEquiv K d dStar r L).symm (I, idx) = .mk I idx
        from fun _ _ ↦ rfl, hsplit, ← Fintype.sum_prod_type']
    rw [← (interactionOuterEquiv d dStar K).sum_comp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [interactionOuter_grad_eq hσ c3 X Y w m]; rfl
  rw [hw_eq, haStar_eq, hinner_eq]
  exact ridgeLeastSquaresRisk_convex_le B X Y hc3 (extractInteractionOuter w)
    (extractInteractionOuter aStar)

end OuterRidgeBridges

end Papers.arxiv_2210_01443

end
