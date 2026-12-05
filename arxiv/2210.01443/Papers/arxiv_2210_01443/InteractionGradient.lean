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
# Interaction-Model Gradient Norm and Lipschitz Bounds

Interaction-model gradient norm and Lipschitz bounds (Section 3.3) under standard Lean axioms for
Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`). Companion
counterexamples to literal Lemmas 2–3 live in `Papers/arxiv_2210_01443/Counterexamples.lean`, and
outer-weight ridge bridges live in `Papers/arxiv_2210_01443/OuterRidgeBridges.lean`.

## Main declarations

* `exists_const_norm_gradient_interactionDNN_le`
* `exists_const_norm_gradient_interactionDNN_sub_le`
* `exists_const_norm_gradient_interactionRegEmpRisk_le`
* `exists_const_norm_gradient_interactionRegEmpRisk_le_of_norm_sq`
* `exists_const_norm_gradient_interactionRegEmpRisk_sub_le`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se3sub3}`
  (lines 794–919): `exists_const_norm_gradient_interactionRegEmpRisk_le`,
  `exists_const_norm_gradient_interactionRegEmpRisk_le_of_norm_sq`,
  `exists_const_norm_gradient_interactionRegEmpRisk_sub_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric Set Topology WithLp

section InteractionBounds

private lemma interactionDNN_eq_sum_slice (σ : ℝ → ℝ) {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (x : EuclideanSpace ℝ (Fin d)) :
    interactionDNN σ w x =
      ∑ I : {S : Finset (Fin d) // S.card = dStar},
        parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x) := rfl

/-- Weight-gradient norm bound for the interaction-model network `interactionDNN` (Section 3.3):
`‖gradient (w ↦ interactionDNN σ w x) w‖ ≤ C₃ * √(Nat.choose d d* * K) * γ * B^{L-1} * α`. -/
theorem exists_const_norm_gradient_interactionDNN_le (d dStar r L : ℕ) (M₀ M₁ : ℝ) :
    ∃ C₃ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → ∀ {K : ℕ} {γ B α : ℝ}, 1 ≤ γ → 1 ≤ B → 1 ≤ α →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {w : InteractionDNNWeights K d dStar r L},
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I w (.outer k)| ≤ γ) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)), |interactionSlice I w (.hidden l k i j)| ≤ B) →
      ‖gradient (fun u : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ u x) w‖ ≤
        C₃ * Real.sqrt ((d.choose dStar : ℝ) * (K : ℝ)) * γ * B ^ (L - 1) * α := by
  obtain ⟨C₃, hC₃, hgrad⟩ := exists_const_norm_gradient_parallelDNN_le dStar r L M₀ M₁
  refine ⟨C₃, hC₃, fun {σ} hσ_diff hσ_bdd hσ_deriv {K} {γ B α} hγ hB hα {x} hx {w}
      hw_out hw_hid ↦ ?_⟩
  rw [show (fun u : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ u x) =
      fun u ↦ ∑ I : {S : Finset (Fin d) // S.card = dStar},
        parallelDNN σ (interactionSlice I u) (coordSubspaceProj I x) from
    funext fun u ↦ interactionDNN_eq_sum_slice σ u x]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_gradient_sum_blockSlice (interactionDNNIdxEquiv K d dStar r L).symm
    interactionSlice (fun _ _ _ ↦ rfl)
    (fun I u ↦ parallelDNN σ u (coordSubspaceProj I x))
    (fun I ↦ differentiable_parallelDNN_weights hσ_diff (coordSubspaceProj I x))]
  have hsingle : ∀ I : {S : Finset (Fin d) // S.card = dStar},
      ‖gradient (fun u ↦ parallelDNN σ u (coordSubspaceProj I x)) (interactionSlice I w)‖ ^ 2 ≤
        (C₃ * Real.sqrt (K : ℝ) * γ * B ^ (L - 1) * α) ^ 2 := fun I ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ?_
    exact hgrad hσ_diff hσ_bdd hσ_deriv hγ hB hα
      (fun j ↦ hx (I.1.orderEmbOfFin I.2 j)) (hw_out I) (hw_hid I)
  refine (Finset.sum_le_sum fun I _ ↦ hsingle I).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_interactionSubsets, nsmul_eq_mul]
  have h1 : (C₃ * Real.sqrt (K : ℝ) * γ * B ^ (L - 1) * α) ^ 2 =
      C₃ ^ 2 * (K : ℝ) * γ ^ 2 * (B ^ (L - 1)) ^ 2 * α ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  have h2 : (C₃ * Real.sqrt ((d.choose dStar : ℝ) * (K : ℝ)) * γ * B ^ (L - 1) * α) ^ 2 =
      C₃ ^ 2 * ((d.choose dStar : ℝ) * (K : ℝ)) * γ ^ 2 * (B ^ (L - 1)) ^ 2 * α ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [h1, h2]; ring

/-- Block-orthogonal weight-gradient Lipschitz bound for `interactionDNN` with no
`√(choose d d* * K)` factor:
`‖gradient (w ↦ interactionDNN σ w x) w₁ - gradient (w ↦ interactionDNN σ w x) w₂‖ ≤
C₄ * γ * B ^ (2 * L - 2) * α ^ 2 * ‖w₁ - w₂‖`. -/
theorem exists_const_norm_gradient_interactionDNN_sub_le (d dStar r L : ℕ) (M₀ M₁ L₂ : ℝ) :
    ∃ C₄ > 0, ∀ {σ : ℝ → ℝ}, Differentiable ℝ σ → (∀ t : ℝ, |σ t| ≤ M₀) →
      (∀ t : ℝ, |deriv σ t| ≤ M₁) → (∀ s t : ℝ, |deriv σ s - deriv σ t| ≤ L₂ * |s - t|) →
      ∀ {K : ℕ} {γ B α : ℝ}, 1 ≤ γ → 1 ≤ B → 1 ≤ α →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, (∀ j : Fin d, |x j| ≤ α) →
      ∀ {w₁ w₂ : InteractionDNNWeights K d dStar r L},
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I w₁ (.outer k)| ≤ γ) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I w₂ (.outer k)| ≤ γ) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)), |interactionSlice I w₁ (.hidden l k i j)| ≤ B) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)), |interactionSlice I w₂ (.hidden l k i j)| ≤ B) →
      ‖gradient (fun u : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ u x) w₁ -
          gradient (fun u : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ u x) w₂‖ ≤
        C₄ * γ * B ^ (2 * L - 2) * α ^ 2 * ‖w₁ - w₂‖ := by
  obtain ⟨C₄, hC₄, hlip⟩ := exists_const_norm_gradient_parallelDNN_sub_le dStar r L M₀ M₁ L₂
  refine ⟨C₄, hC₄, fun {σ} hσ_diff hσ_bdd hσ_deriv hσ_lip {K} {γ B α} hγ hB hα {x} hx
      {w₁ w₂} hw₁_out hw₂_out hw₁_hid hw₂_hid ↦ ?_⟩
  rw [show (fun u : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ u x) =
      fun u ↦ ∑ I : {S : Finset (Fin d) // S.card = dStar},
        parallelDNN σ (interactionSlice I u) (coordSubspaceProj I x) from
    funext fun u ↦ interactionDNN_eq_sum_slice σ u x]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_gradient_sum_blockSlice_sub (interactionDNNIdxEquiv K d dStar r L).symm
    interactionSlice (fun _ _ _ ↦ rfl)
    (fun I u ↦ parallelDNN σ u (coordSubspaceProj I x))
    (fun I ↦ differentiable_parallelDNN_weights hσ_diff (coordSubspaceProj I x))]
  have hsingle : ∀ I : {S : Finset (Fin d) // S.card = dStar},
      ‖gradient (fun u ↦ parallelDNN σ u (coordSubspaceProj I x)) (interactionSlice I w₁) -
          gradient (fun u ↦ parallelDNN σ u (coordSubspaceProj I x)) (interactionSlice I w₂)‖ ^ 2 ≤
        (C₄ * γ * B ^ (2 * L - 2) * α ^ 2 * ‖interactionSlice I (w₁ - w₂)‖) ^ 2 := fun I ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ?_
    rw [map_sub (interactionSlice I) w₁ w₂]
    exact hlip hσ_diff hσ_bdd hσ_deriv hσ_lip hγ hB hα
      (fun j ↦ hx (I.1.orderEmbOfFin I.2 j)) (hw₁_out I) (hw₂_out I) (hw₁_hid I) (hw₂_hid I)
  refine (Finset.sum_le_sum fun I _ ↦ hsingle I).trans_eq ?_
  simp_rw [mul_pow, ← Finset.mul_sum]; rw [← norm_sq_interactionDNNWeights (w₁ - w₂)]

private lemma norm_sq_projOuter_interaction {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) :
    ‖projOuter interactionOuterMask w‖ ^ 2 =
      ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin K, (interactionSlice I w (.outer k)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (interactionDNNIdxEquiv K d dStar r L).symm.sum_comp,
    Fintype.sum_prod_type]
  simp_rw [show ∀ I idx, (interactionDNNIdxEquiv K d dStar r L).symm (I, idx) = .mk I idx
    from fun _ _ ↦ rfl]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← (parallelDNNIdxEquiv K dStar r L).symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have h1 : ∑ x : Fin K × Fin r × Fin (dStar + 1),
      (projOuter interactionOuterMask w (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inl x)))) ^
        2 = 0 :=
    Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
      change (projOuter interactionOuterMask w (.mk I (.input k i j))) ^ 2 = 0
      simp [projOuter_apply]
  have h2 : ∑ x : Fin (L - 1) × Fin K × Fin r × Fin (r + 1),
      (projOuter interactionOuterMask w
          (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inl x))))) ^
        2 = 0 :=
    Finset.sum_eq_zero fun ⟨l, k, i, j⟩ _ ↦ by
      change (projOuter interactionOuterMask w (.mk I (.hidden l k i j))) ^ 2 = 0
      simp [projOuter_apply]
  have h3 : ∑ k : Fin K,
      (projOuter interactionOuterMask w
          (.mk I ((parallelDNNIdxEquiv K dStar r L).symm (.inr (.inr k))))) ^
        2 = ∑ k : Fin K, (interactionSlice I w (.outer k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      change (projOuter interactionOuterMask w (.mk I (.outer k))) ^ 2 = _
      simp [projOuter_apply, interactionSlice_apply]
  rw [h1, h2, h3, zero_add, zero_add]

private lemma interactionRegEmpRisk_eq_genRegEmpRisk (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L) :
    interactionRegEmpRisk σ c3 X Y w =
      genRegEmpRisk interactionOuterMask c3 (fun i u ↦ interactionDNN σ u (X i)) Y w := by
  by_cases hn : n = 0
  · subst hn
    rw [interactionRegEmpRisk_zero_samples, genRegEmpRisk_def, norm_sq_projOuter_interaction]
    simp
  · rw [interactionRegEmpRisk_of_ne_zero σ hn, genRegEmpRisk_def, norm_sq_projOuter_interaction]
    rfl

private lemma abs_interactionDNN_le {σ : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hσ : ∀ t, |σ t| ≤ M₀)
    {K d dStar r L : ℕ} {γ : ℝ} {w : InteractionDNNWeights K d dStar r L}
    (hw : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
      |interactionSlice I w (.outer k)| ≤ γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |interactionDNN σ w x| ≤ (d.choose dStar : ℝ) * (K : ℝ) * γ * M₀ := by
  rw [interactionDNN_def]
  calc |∑ I : {S : Finset (Fin d) // S.card = dStar},
          parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x)|
      ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
          |parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I : {S : Finset (Fin d) // S.card = dStar}, (K : ℝ) * γ * M₀ :=
        Finset.sum_le_sum fun I _ ↦ abs_parallelDNN_le hM₀ hσ (hw I) (coordSubspaceProj I x)
    _ = (d.choose dStar : ℝ) * (K : ℝ) * γ * M₀ := by
        rw [Finset.sum_const, Finset.card_univ, card_interactionSubsets, nsmul_eq_mul, mul_assoc]
        ring

private lemma norm_projOuter_interaction_le {K d dStar r L : ℕ} {γ : ℝ}
    {w : InteractionDNNWeights K d dStar r L} (hγ : 0 ≤ γ)
    (hw : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
      |interactionSlice I w (.outer k)| ≤ γ) :
    ‖projOuter interactionOuterMask w‖ ≤ Real.sqrt ((d.choose dStar : ℝ) * (K : ℝ)) * γ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_projOuter_interaction]
  refine (Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun k _ ↦ by
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) hγ |>.mpr (hw I k)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_interactionSubsets, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma abs_interactionDNN_sub_le_of_box {σ : ℝ → ℝ} (hσ_diff : Differentiable ℝ σ)
    {K d dStar r L : ℕ} {γ B α C₃ : ℝ}
    (hgrad : ∀ (x : EuclideanSpace ℝ (Fin d)) (u : InteractionDNNWeights K d dStar r L),
      (∀ j, |x j| ≤ α) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I u (.outer k)| ≤ γ) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)), |interactionSlice I u (.hidden l k i j)| ≤ B) →
      ‖gradient (fun w ↦ interactionDNN σ w x) u‖ ≤
        C₃ * Real.sqrt ((d.choose dStar : ℝ) * (K : ℝ)) * γ * B ^ (L - 1) * α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, |x j| ≤ α)
    {w₁ w₂ : InteractionDNNWeights K d dStar r L}
    (hw₁_out : ∀ I k, |interactionSlice I w₁ (.outer k)| ≤ γ)
    (hw₂_out : ∀ I k, |interactionSlice I w₂ (.outer k)| ≤ γ)
    (hw₁_hid : ∀ I l k i j, |interactionSlice I w₁ (.hidden l k i j)| ≤ B)
    (hw₂_hid : ∀ I l k i j, |interactionSlice I w₂ (.hidden l k i j)| ≤ B) :
    |interactionDNN σ w₁ x - interactionDNN σ w₂ x| ≤
      (C₃ * Real.sqrt ((d.choose dStar : ℝ) * (K : ℝ)) * γ * B ^ (L - 1) * α) * ‖w₁ - w₂‖ := by
  let Sbox : Set (InteractionDNNWeights K d dStar r L) :=
    {u | (∀ I k, |interactionSlice I u (.outer k)| ≤ γ) ∧
      ∀ I l k i j, |interactionSlice I u (.hidden l k i j)| ≤ B}
  have hconv : Convex ℝ Sbox := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    refine ⟨fun I k ↦ ?_, fun I l k i j ↦ ?_⟩
    · simp only [interactionSlice_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * u₁ (.mk I (.outer k)) + b * u₂ (.mk I (.outer k))|
          ≤ |a * u₁ (.mk I (.outer k))| + |b * u₂ (.mk I (.outer k))| := abs_add_le _ _
        _ = a * |interactionSlice I u₁ (.outer k)| +
              b * |interactionSlice I u₂ (.outer k)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl
        _ ≤ a * γ + b * γ := add_le_add (mul_le_mul_of_nonneg_left (hu₁.1 I k) ha)
          (mul_le_mul_of_nonneg_left (hu₂.1 I k) hb)
        _ = γ := by linear_combination γ * hab
    · simp only [interactionSlice_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * u₁ (.mk I (.hidden l k i j)) + b * u₂ (.mk I (.hidden l k i j))|
          ≤ |a * u₁ (.mk I (.hidden l k i j))| + |b * u₂ (.mk I (.hidden l k i j))| :=
          abs_add_le _ _
        _ = a * |interactionSlice I u₁ (.hidden l k i j)| +
              b * |interactionSlice I u₂ (.hidden l k i j)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl
        _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hu₁.2 I l k i j) ha)
          (mul_le_mul_of_nonneg_left (hu₂.2 I l k i j) hb)
        _ = B := by linear_combination B * hab
  exact abs_sub_le_of_norm_gradient_le_convex
    (differentiable_interactionDNN_weights hσ_diff x) hconv
    (fun _ hu ↦ hgrad x _ hx hu.1 hu.2) ⟨hw₁_out, hw₁_hid⟩ ⟨hw₂_out, hw₂_hid⟩

private lemma interactionDNNIdx_empty_of_zero {K d dStar r L : ℕ}
    (h : K = 0 ∨ d < dStar) : InteractionDNNIdx K d dStar r L → False
  | .mk I idx => by
    rcases h with rfl | hlt
    · cases idx with
      | input k _ _ => exact Fin.elim0 k
      | hidden _ k _ _ => exact Fin.elim0 k
      | outer k => exact Fin.elim0 k
    · have hle : I.1.card ≤ d := by simpa using Finset.card_le_univ I.1
      have heq := I.2
      omega

/-- Interaction-model analogue of Lemma 2 (`\label{le2}`, Section 3.3): under the input bound
`|X i j| ≤ α_n`, there exists `c10 > 0` depending only on `(d, dStar, r, L, σ, c3)` bounding
`‖gradient (interactionRegEmpRisk σ c3 X Y) w‖`. -/
theorem exists_const_norm_gradient_interactionRegEmpRisk_le {σ : ℝ → ℝ}
    (hσ_bdd : ∃ M₀ : ℝ, ∀ t : ℝ, |σ t| ≤ M₀) (hσ_diff : Differentiable ℝ σ)
    (hσ_deriv : ∃ M₁ : ℝ, ∀ t : ℝ, |deriv σ t| ≤ M₁) (d dStar r L : ℕ) {c3 : ℝ}
    (hc3 : 0 ≤ c3) :
    ∃ c10 > 0, ∀ {K n : ℕ} {α_n t_n L_n γStar Bn : ℝ},
      1 ≤ α_n → 0 < L_n → L_n ≤ t_n → 1 ≤ γStar → 1 ≤ Bn →
      ∀ {X : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ (i : Fin n) (j : Fin d), |X i j| ≤ α_n) →
      ∀ (Y : Fin n → ℝ) {w v : InteractionDNNWeights K d dStar r L},
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I w (.outer k)| ≤ γStar) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)), |interactionSlice I w (.hidden l k i j)| ≤ Bn) →
      (∀ idx : InteractionDNNIdx K d dStar r L,
        (w idx - v idx) ^ 2 ≤
          (2 * t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1) →
      ‖gradient (interactionRegEmpRisk σ c3 X Y) w‖ ≤
        c10 * (K : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γStar ^ 2 * α_n ^ 2 *
          Real.sqrt ((t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1) := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := hσ_bdd; obtain ⟨M₁_raw, hM₁_raw⟩ := hσ_deriv
  let M₀ := max M₀_raw 0; let M₁ := max M₁_raw 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ t, |σ t| ≤ M₀ := fun t ↦ (hM₀_raw t).trans (le_max_left _ _)
  have hM₁ : ∀ t, |deriv σ t| ≤ M₁ := fun t ↦ (hM₁_raw t).trans (le_max_left _ _)
  obtain ⟨C₃, hC₃, hgrad_dnn⟩ := exists_const_norm_gradient_interactionDNN_le d dStar r L M₀ M₁
  let S : ℝ := (d.choose dStar : ℝ)
  refine ⟨(2 * (1 + 4 * M₀) * C₃ + 2 * c3 + 1) * max S 1 ^ 2, by positivity,
    fun {K n} {α_n t_n L_n γStar Bn} hα hLn hLnt hγ hB {X} hX Y {w v} hw_out hw_hid hdist ↦ ?_⟩
  by_cases hE : K = 0 ∨ d < dStar
  · rw [gradient_zero_of_isEmpty (interactionDNNIdx_empty_of_zero hE), norm_zero]; positivity
  · push Not at hE; rcases hE with ⟨hK0, hdd⟩
    have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hK0)
    have hS1 : 1 ≤ S := by dsimp [S]; exact_mod_cast Nat.choose_pos hdd
    have hS_max : max S 1 = S := max_eq_left hS1
    have hfn : (interactionRegEmpRisk σ c3 X Y : InteractionDNNWeights K d dStar r L → ℝ) =
        genRegEmpRisk interactionOuterMask c3
          (fun i (u : InteractionDNNWeights K d dStar r L) ↦ interactionDNN σ u (X i)) Y :=
      funext fun u ↦ interactionRegEmpRisk_eq_genRegEmpRisk σ c3 X Y u
    let Q := (t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1
    have hQ : 0 ≤ Q := mul_nonneg (div_pos (lt_of_lt_of_le hLn hLnt) hLn).le
      (le_trans zero_le_one (le_max_right _ 1))
    have hv_out : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I v (.outer k)| ≤ γStar + 2 * Real.sqrt Q := fun I k ↦
      abs_le_of_sq_sub_le (by norm_num) (hw_out I k) ((hdist (.mk I (.outer k))).trans (by
        have h2 : 2 * t_n / L_n * max (interactionRegEmpRisk σ c3 X Y v) 1 = 2 * Q := by
          dsimp [Q]; ring
        linarith))
    have hg := genRegEmpRisk_le_of_bounds interactionOuterMask hc3 hS1 hK1 hM₀_nn hγ hB hα
      hLn hLnt hC₃.le (fun i ↦ differentiable_interactionDNN_weights hσ_diff (X i)) Y
      (w := w) (v := v)
      (fun i ↦ abs_interactionDNN_le hM₀_nn hM₀ hw_out (X i))
      (fun i ↦ by
        have h1 := abs_interactionDNN_le hM₀_nn hM₀ hv_out (X i)
        simpa [Q, interactionRegEmpRisk_eq_genRegEmpRisk] using h1)
      (fun i ↦ hgrad_dnn hσ_diff hM₀ hM₁ hγ hB hα (hX i) hw_out hw_hid)
      (norm_projOuter_interaction_le (by linarith) hw_out)
    rw [← hfn] at hg
    refine hg.trans_eq ?_; rw [hS_max]

/-- Euclidean-norm corollary of `exists_const_norm_gradient_interactionRegEmpRisk_le`. -/
theorem exists_const_norm_gradient_interactionRegEmpRisk_le_of_norm_sq {σ : ℝ → ℝ}
    (hσ_bdd : ∃ M₀ : ℝ, ∀ t : ℝ, |σ t| ≤ M₀) (hσ_diff : Differentiable ℝ σ)
    (hσ_deriv : ∃ M₁ : ℝ, ∀ t : ℝ, |deriv σ t| ≤ M₁) (d dStar r L : ℕ) {c3 : ℝ}
    (hc3 : 0 ≤ c3) :
    ∃ c10 > 0, ∀ {K n : ℕ} {α_n t_n L_n γStar Bn : ℝ},
      1 ≤ α_n → 0 < L_n → L_n ≤ t_n → 1 ≤ γStar → 1 ≤ Bn →
      ∀ {X : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ (i : Fin n) (j : Fin d), |X i j| ≤ α_n) →
      ∀ (Y : Fin n → ℝ) {w v : InteractionDNNWeights K d dStar r L},
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I w (.outer k)| ≤ γStar) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)), |interactionSlice I w (.hidden l k i j)| ≤ Bn) →
      ‖w - v‖ ^ 2 ≤ (2 * t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1 →
      ‖gradient (interactionRegEmpRisk σ c3 X Y) w‖ ≤
        c10 * (K : ℝ) ^ ((3 : ℝ) / 2) * Bn ^ (2 * L) * γStar ^ 2 * α_n ^ 2 *
          Real.sqrt ((t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1) := by
  obtain ⟨c10, hc10, hle2⟩ :=
    exists_const_norm_gradient_interactionRegEmpRisk_le hσ_bdd hσ_diff hσ_deriv d dStar r L hc3
  exact ⟨c10, hc10, fun {K n} {α_n t_n L_n γStar Bn} hα hLn hLnt hγ hB {X} hX Y {w v}
    hw_out hw_hid hnorm ↦ hle2 hα hLn hLnt hγ hB hX Y hw_out hw_hid fun idx ↦
      (sq_sub_apply_le_norm_sq w v idx).trans hnorm⟩

/-- Interaction-model analogue of Lemma 3 (`\label{le3}`, Section 3.3): under the input bound
`|X i j| ≤ α_n` and coordinatewise `max |w₁| |w₂| ≤ γStar, Bn`, there exists `c11 > 0` depending
only on `(d, dStar, r, L, σ, c3)` bounding the gradient Lipschitz constant of
`interactionRegEmpRisk`. -/
theorem exists_const_norm_gradient_interactionRegEmpRisk_sub_le {σ : ℝ → ℝ}
    (hσ_bdd : ∃ M₀ : ℝ, ∀ t : ℝ, |σ t| ≤ M₀) (hσ_diff : Differentiable ℝ σ)
    (hσ_deriv : ∃ M₁ : ℝ, ∀ t : ℝ, |deriv σ t| ≤ M₁)
    (hσ_lip : ∃ L₂ : ℝ, ∀ s t : ℝ, |deriv σ s - deriv σ t| ≤ L₂ * |s - t|)
    (d dStar r L : ℕ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    ∃ c11 > 0, ∀ {K n : ℕ} {α_n t_n L_n γStar Bn : ℝ},
      1 ≤ α_n → 0 < L_n → L_n ≤ t_n → 1 ≤ γStar → 1 ≤ Bn →
      ∀ {X : Fin n → EuclideanSpace ℝ (Fin d)}, (∀ (i : Fin n) (j : Fin d), |X i j| ≤ α_n) →
      ∀ (Y : Fin n → ℝ) {w₁ w₂ v : InteractionDNNWeights K d dStar r L},
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        max |interactionSlice I w₁ (.outer k)| |interactionSlice I w₂ (.outer k)| ≤ γStar) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
        (j : Fin (r + 1)),
        max |interactionSlice I w₁ (.hidden l k i j)|
          |interactionSlice I w₂ (.hidden l k i j)| ≤ Bn) →
      ‖w₂ - v‖ ^ 2 ≤ 8 * (t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1 →
      ‖gradient (interactionRegEmpRisk σ c3 X Y) w₁ -
          gradient (interactionRegEmpRisk σ c3 X Y) w₂‖ ≤
        c11 * max (Real.sqrt (interactionRegEmpRisk σ c3 X Y v)) 1 * γStar ^ 2 *
          Bn ^ (3 * L - 1) * α_n ^ 3 * (K : ℝ) ^ ((3 : ℝ) / 2) *
          Real.sqrt (t_n / L_n) * ‖w₁ - w₂‖ := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := hσ_bdd; obtain ⟨M₁_raw, hM₁_raw⟩ := hσ_deriv
  obtain ⟨L₂_raw, hL₂_raw⟩ := hσ_lip
  let M₀ := max M₀_raw 0; let M₁ := max M₁_raw 0; let L₂ := max L₂_raw 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ t, |σ t| ≤ M₀ := fun t ↦ (hM₀_raw t).trans (le_max_left _ _)
  have hM₁ : ∀ t, |deriv σ t| ≤ M₁ := fun t ↦ (hM₁_raw t).trans (le_max_left _ _)
  have hL₂ : ∀ s t, |deriv σ s - deriv σ t| ≤ L₂ * |s - t| := fun s t ↦
    (hL₂_raw s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨C₃, hC₃, hgrad_dnn⟩ := exists_const_norm_gradient_interactionDNN_le d dStar r L M₀ M₁
  obtain ⟨C₄, hC₄, hlip_dnn⟩ :=
    exists_const_norm_gradient_interactionDNN_sub_le d dStar r L M₀ M₁ L₂
  let S : ℝ := (d.choose dStar : ℝ)
  refine ⟨(2 * C₃ ^ 2 + 2 * (1 + 5 * M₀) * C₄ + 2 * c3 + 1) * max S 1, by positivity,
    fun {K n} {α_n t_n L_n γStar Bn} hα hLn hLnt hγ hB {X} hX Y {w₁ w₂ v}
      hw_out hw_hid hdist ↦ ?_⟩
  by_cases hE : K = 0 ∨ d < dStar
  · rw [gradient_zero_of_isEmpty (interactionDNNIdx_empty_of_zero hE) _ w₁,
      gradient_zero_of_isEmpty (interactionDNNIdx_empty_of_zero hE) _ w₂, sub_self, norm_zero]
    positivity
  · push Not at hE; rcases hE with ⟨hK0, hdd⟩
    have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hK0)
    have hS1 : 1 ≤ S := by dsimp [S]; exact_mod_cast Nat.choose_pos hdd
    have hS_max : max S 1 = S := max_eq_left hS1
    have hw₁_out : ∀ I k, |interactionSlice I w₁ (.outer k)| ≤ γStar :=
      fun I k ↦ (le_max_left _ _).trans (hw_out I k)
    have hw₂_out : ∀ I k, |interactionSlice I w₂ (.outer k)| ≤ γStar :=
      fun I k ↦ (le_max_right _ _).trans (hw_out I k)
    have hw₁_hid : ∀ I l k i j, |interactionSlice I w₁ (.hidden l k i j)| ≤ Bn :=
      fun I l k i j ↦ (le_max_left _ _).trans (hw_hid I l k i j)
    have hw₂_hid : ∀ I l k i j, |interactionSlice I w₂ (.hidden l k i j)| ≤ Bn :=
      fun I l k i j ↦ (le_max_right _ _).trans (hw_hid I l k i j)
    set Q := (t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1
    have hQ : 0 ≤ Q := mul_nonneg (div_pos (lt_of_lt_of_le hLn hLnt) hLn).le
      (le_trans zero_le_one (le_max_right _ 1))
    have hv_out : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        |interactionSlice I v (.outer k)| ≤ γStar + 3 * Real.sqrt Q := fun I k ↦
      abs_le_of_sq_sub_le (by norm_num) (hw₂_out I k)
        (((sq_sub_apply_le_norm_sq w₂ v (.mk I (.outer k))).trans hdist).trans (by
          have h8 : 8 * (t_n / L_n) * max (interactionRegEmpRisk σ c3 X Y v) 1 = 8 * Q := by
            dsimp [Q]; ring
          linarith))
    have hbox_lip : ∀ i : Fin n, |interactionDNN σ w₁ (X i) - interactionDNN σ w₂ (X i)| ≤
        (C₃ * Real.sqrt (S * (K : ℝ)) * γStar * Bn ^ (L - 1) * α_n) * ‖w₁ - w₂‖ := fun i ↦
      abs_interactionDNN_sub_le_of_box hσ_diff
        (fun x u hx hu1 hu2 ↦ hgrad_dnn hσ_diff hM₀ hM₁ hγ hB hα hx hu1 hu2)
        (hX i) hw₁_out hw₂_out hw₁_hid hw₂_hid
    have hfn : (interactionRegEmpRisk σ c3 X Y : InteractionDNNWeights K d dStar r L → ℝ) =
        genRegEmpRisk interactionOuterMask c3
          (fun i (u : InteractionDNNWeights K d dStar r L) ↦ interactionDNN σ u (X i)) Y :=
      funext fun u ↦ interactionRegEmpRisk_eq_genRegEmpRisk σ c3 X Y u
    have hg := genRegEmpRisk_sub_le_of_bounds interactionOuterMask hc3 hS1 hK1 hM₀_nn hγ hB hα
      hLn hLnt hC₃.le hC₄.le (fun i ↦ differentiable_interactionDNN_weights hσ_diff (X i)) Y
      (w₁ := w₁) (w₂ := w₂) (v := v)
      (fun i ↦ abs_interactionDNN_le hM₀_nn hM₀ hw₂_out (X i))
      (fun i ↦ by
        have h1 := abs_interactionDNN_le hM₀_nn hM₀ hv_out (X i)
        simpa [Q, interactionRegEmpRisk_eq_genRegEmpRisk] using h1)
      hbox_lip
      (fun i ↦ hgrad_dnn hσ_diff hM₀ hM₁ hγ hB hα (hX i) hw₁_out hw₁_hid)
      (fun i ↦ hlip_dnn hσ_diff hM₀ hM₁ hL₂ hγ hB hα (hX i) hw₁_out hw₂_out hw₁_hid hw₂_hid)
    rw [← hfn] at hg
    refine hg.trans_eq ?_; rw [hS_max]

end InteractionBounds

end Papers.arxiv_2210_01443

end
