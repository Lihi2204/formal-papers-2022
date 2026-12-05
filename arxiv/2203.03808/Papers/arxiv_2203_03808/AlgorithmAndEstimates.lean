module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2203_03808.Objective
public import Papers.arxiv_2203_03808.ScalarSchedule

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Scale-Invariant NNLS+ Algorithm, Estimates, and Probability Space

Formalization under standard Lean axioms of the canonical i.i.d. uniform coordinate-sampling
probability space, the Scale-Invariant Non-negative Least Squares with Non-negative Data (SI-NNLS+)
primal-dual iterates, and the primal and dual estimate sequences with their deterministic optimality
properties:

1. **Canonical i.i.d. uniform coordinate-sampling probability space**: `uniformCoordMeasure`,
   `iidCoordMeasure`, prefix-measurability predicate `DependsOnPrefix`, finite-dimensional prefix
   integrability `DependsOnPrefix.integrable`, conditional expectation identity
   `integral_eval_coord_of_dependsOnPrefix` for sampling step `k` independent of the prefix
   `0, ..., k - 1`, and single-coordinate expectation `integral_iidCoordMeasure_eval`.
2. **SI-NNLS+ iterates and primal-dual estimate sequences**: simultaneous structural recursion for
   `primalLinSlope`, `primalIter`, `primalAvg`, `dualIter`, `dualExtrap`, and `dualAvg`, together
   with `phiEst`, `phiEstCoord`, `psiEst`, `upperEst`, `lowerEst`, and `gapEst`, coordinatewise
   separability `phiEst_eq_sum_phiEstCoord`, single-coordinate update invariance
   `primalIter_apply_of_ne` and `exists_primalIter_eq_add_single`, conceptual box minimization and
   $1$-strong convexity `phiEst_primalIter_add_half_lambdaNormSq_le`, exact quadratic maximization
   `psiEst_eq_sub_half_norm_sq`, deterministic upper-bound validity `lagrangian_le_upperEst`, and
   incremental estimate bounds `psiEst_sub_le`, `psiEst_sub_le_stepSeq`, `phiEst_sub_ge`, and
   `cumStepSeq_one_mul_gapEst_one`.

## Main declarations

- Probability space and prefix dependence: `uniformCoordMeasure`, `iidCoordMeasure`,
  `DependsOnPrefix`, `DependsOnPrefix.integrable`, `integral_eval_coord_of_dependsOnPrefix`,
  `integral_iidCoordMeasure_eval`.
- SI-NNLS+ iterates and estimate sequences: `primalLinSlope`, `primalIter`, `primalAvg`,
  `dualIter`, `dualExtrap`, `dualAvg`, `phiEst`, `phiEstCoord`, `psiEst`, `upperEst`, `lowerEst`,
  `gapEst`.
- Deterministic optimality and incremental bounds: `phiEst_eq_sum_phiEstCoord`,
  `primalIter_apply_of_ne`, `exists_primalIter_eq_add_single`,
  `phiEst_primalIter_add_half_lambdaNormSq_le`, `psiEst_eq_sub_half_norm_sq`,
  `lagrangian_le_upperEst`, `psiEst_sub_le`, `psiEst_sub_le_stepSeq`, `phiEst_sub_ge`,
  `cumStepSeq_one_mul_gapEst_one`.

## Source correspondence

- `analysis.tex`: , ,
  , , ,
  , , , ,
  , , ,
  , , .
- `appendices.tex`: ,
  , , .

## Formalization Notes

See `Papers/arxiv_2203_03808/Convergence.lean` and `README.md#formalization-notes`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Canonical i.i.d. uniform coordinate-sampling probability space -/

section ProbabilitySpace

/-- Uniform probability measure on `Fin n` assigning mass `n⁻¹` to each coordinate index. -/
noncomputable def uniformCoordMeasure (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin n))

lemma uniformCoordMeasure_def (n : ℕ) :
    uniformCoordMeasure n = Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by rfl

@[simp]
lemma uniformCoordMeasure_singleton {n : ℕ} (j : Fin n) :
    uniformCoordMeasure n {j} = (n : ℝ≥0∞)⁻¹ := by simp [uniformCoordMeasure_def]

/-- For nonempty coordinate dimension `n > 0` (`[NeZero n]`), `uniformCoordMeasure n` is a
probability measure. -/
instance instIsProbabilityMeasureUniformCoordMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformCoordMeasure n) := by
  constructor
  rw [uniformCoordMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.card_univ, Fintype.card_fin]
  have hcard : ({x ∈ (Finset.univ : Finset (Fin n)) | True} : Finset (Fin n)).card = n := by
    simp
  rw [hcard]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- Canonical i.i.d. uniform coordinate-sampling measure on infinite trajectories `ℕ → Fin n`. -/
noncomputable def iidCoordMeasure (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformCoordMeasure n)

lemma iidCoordMeasure_def (n : ℕ) :
    iidCoordMeasure n = Measure.infinitePi (fun _ : ℕ ↦ uniformCoordMeasure n) := by rfl

/-- For nonempty coordinate dimension `n > 0` (`[NeZero n]`), `iidCoordMeasure n` is a probability
measure on `ℕ → Fin n`. -/
instance instIsProbabilityMeasureIidCoordMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (iidCoordMeasure n) := by
  rw [iidCoordMeasure_def]; infer_instance

/-- Predicate expressing that `f : (ℕ → Fin n) → α` depends only on coordinates `0, ..., k - 1`. -/
def DependsOnPrefix {n : ℕ} (k : ℕ) {α : Type*} (f : (ℕ → Fin n) → α) : Prop :=
  ∀ ξ₁ ξ₂, (∀ i < k, ξ₁ i = ξ₂ i) → f ξ₁ = f ξ₂

lemma dependsOnPrefix_def {n : ℕ} (k : ℕ) {α : Type*} (f : (ℕ → Fin n) → α) :
    DependsOnPrefix k f = ∀ ξ₁ ξ₂, (∀ i < k, ξ₁ i = ξ₂ i) → f ξ₁ = f ξ₂ := by rfl

@[simp, grind =]
lemma dependsOnPrefix_iff {n k : ℕ} {α : Type*} {f : (ℕ → Fin n) → α} :
    DependsOnPrefix k f ↔ ∀ ξ₁ ξ₂, (∀ i < k, ξ₁ i = ξ₂ i) → f ξ₁ = f ξ₂ := by rfl

/-- Constant functions depend on any prefix length `k`. -/
theorem dependsOnPrefix_const {n : ℕ} (k : ℕ) {α : Type*} (c : α) :
    DependsOnPrefix k (fun _ : ℕ → Fin n ↦ c) := fun _ _ _ ↦ rfl

/-- Monotonicity of `DependsOnPrefix` in the prefix length. -/
theorem DependsOnPrefix.mono {n k₁ k₂ : ℕ} {α : Type*} {f : (ℕ → Fin n) → α}
    (hle : k₁ ≤ k₂) (hf : DependsOnPrefix k₁ f) : DependsOnPrefix k₂ f :=
  fun ξ₁ ξ₂ h ↦ hf ξ₁ ξ₂ fun i hi ↦ h i (lt_of_lt_of_le hi hle)

/-- Coordinate evaluation `ξ ↦ ξ i` depends on prefix `k` whenever `i < k`. -/
theorem dependsOnPrefix_eval {n i k : ℕ} (hik : i < k) :
    DependsOnPrefix k (fun ξ : ℕ → Fin n ↦ ξ i) := fun _ _ h ↦ h i hik

/-- Post-composition preserves `DependsOnPrefix`. -/
theorem DependsOnPrefix.comp {n k : ℕ} {α β : Type*} (g : α → β) {f : (ℕ → Fin n) → α}
    (hf : DependsOnPrefix k f) : DependsOnPrefix k (fun ξ ↦ g (f ξ)) :=
  fun ξ₁ ξ₂ h ↦ congrArg g (hf ξ₁ ξ₂ h)

/-- Binary pointwise operations preserve `DependsOnPrefix`. -/
theorem DependsOnPrefix.comp₂ {n k : ℕ} {α β γ : Type*} (op : α → β → γ)
    {f : (ℕ → Fin n) → α} {g : (ℕ → Fin n) → β}
    (hf : DependsOnPrefix k f) (hg : DependsOnPrefix k g) :
    DependsOnPrefix k (fun ξ ↦ op (f ξ) (g ξ)) := by
  intro ξ₁ ξ₂ h; dsimp only; rw [hf ξ₁ ξ₂ h, hg ξ₁ ξ₂ h]

/-- Pointwise addition preserves `DependsOnPrefix`. -/
theorem DependsOnPrefix.add {n k : ℕ} {α : Type*} [Add α] {f g : (ℕ → Fin n) → α}
    (hf : DependsOnPrefix k f) (hg : DependsOnPrefix k g) :
    DependsOnPrefix k (fun ξ ↦ f ξ + g ξ) := hf.comp₂ (· + ·) hg

/-- Pointwise subtraction preserves `DependsOnPrefix`. -/
theorem DependsOnPrefix.sub {n k : ℕ} {α : Type*} [Sub α] {f g : (ℕ → Fin n) → α}
    (hf : DependsOnPrefix k f) (hg : DependsOnPrefix k g) :
    DependsOnPrefix k (fun ξ ↦ f ξ - g ξ) := hf.comp₂ (· - ·) hg

/-- Finite sums preserve `DependsOnPrefix`. -/
theorem DependsOnPrefix.finset_sum {n k : ℕ} {ι α : Type*} [AddCommMonoid α] (s : Finset ι)
    {f : ι → (ℕ → Fin n) → α} (hf : ∀ i ∈ s, DependsOnPrefix k (f i)) :
    DependsOnPrefix k (fun ξ ↦ ∑ i ∈ s, f i ξ) :=
  fun ξ₁ ξ₂ h ↦ Finset.sum_congr rfl fun i hi ↦ hf i hi ξ₁ ξ₂ h

private def extendPrefix {n : ℕ} [NeZero n] (k : ℕ)
    (w : ∀ _ : Finset.range k, Fin n) : ℕ → Fin n :=
  fun i ↦ if hi : i ∈ Finset.range k then w ⟨i, hi⟩ else 0

private lemma extendPrefix_restrict_eq {n : ℕ} [NeZero n] {k : ℕ} {α : Type*}
    {f : (ℕ → Fin n) → α} (hf : DependsOnPrefix k f) (ξ : ℕ → Fin n) :
    f (extendPrefix k ((Finset.range k).restrict ξ)) = f ξ :=
  hf _ _ fun i hi ↦ by simp [extendPrefix, Finset.mem_range.mpr hi]

private lemma pi_uniformCoordMeasure_real_singleton {n : ℕ} [NeZero n] (k : ℕ)
    (w : ∀ _ : Finset.range k, Fin n) :
    (Measure.pi (fun _ : Finset.range k ↦ uniformCoordMeasure n)).real {w} =
      ((n : ℝ)⁻¹) ^ k := by
  have hset : ({w} : Set (∀ _ : Finset.range k, Fin n)) =
      Set.univ.pi (fun i ↦ {w i}) := (Set.univ_pi_singleton w).symm
  rw [measureReal_def, hset, Measure.pi_pi]
  simp [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Any normed-group-valued function on `ℕ → Fin n` depending only on a finite prefix `k` is
Bochner integrable with respect to `iidCoordMeasure n` when `n > 0` (`[NeZero n]`). -/
theorem DependsOnPrefix.integrable {n k : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    {f : (ℕ → Fin n) → E} (hf : DependsOnPrefix k f) :
    Integrable f (iidCoordMeasure n) := by
  let g : (∀ _ : Finset.range k, Fin n) → E := fun w ↦ f (extendPrefix k w)
  have hg : Integrable g (Measure.pi (fun _ : Finset.range k ↦ uniformCoordMeasure n)) :=
    Integrable.of_finite
  rw [← Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ uniformCoordMeasure n)
    (I := Finset.range k)] at hg
  have hcomp : Integrable (g ∘ (Finset.range k).restrict) (iidCoordMeasure n) := by
    rw [iidCoordMeasure_def]
    exact hg.comp_measurable (Finset.measurable_restrict (Finset.range k))
  have heq : g ∘ (Finset.range k).restrict = f := funext (extendPrefix_restrict_eq hf)
  rwa [heq] at hcomp

private lemma integral_eq_sum_extendPrefix {n k : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (ℕ → Fin n) → E} (hf : DependsOnPrefix k f) :
    ∫ ξ, f ξ ∂(iidCoordMeasure n) =
      ((n : ℝ)⁻¹) ^ k • ∑ w : (∀ _ : Finset.range k, Fin n), f (extendPrefix k w) := by
  let g : (∀ _ : Finset.range k, Fin n) → E := fun w ↦ f (extendPrefix k w)
  have hg_int : Integrable g (Measure.pi (fun _ : Finset.range k ↦ uniformCoordMeasure n)) :=
    Integrable.of_finite
  calc
    ∫ ξ, f ξ ∂(iidCoordMeasure n)
      = ∫ ξ, g ((Finset.range k).restrict ξ) ∂(iidCoordMeasure n) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (extendPrefix_restrict_eq hf ξ).symm)
    _ = ∫ w, g w ∂(Measure.pi (fun _ : Finset.range k ↦ uniformCoordMeasure n)) := by
        rw [iidCoordMeasure_def]
        exact integral_restrict_infinitePi (μ := fun _ : ℕ ↦ uniformCoordMeasure n)
          hg_int.aestronglyMeasurable
    _ = ∑ w : (∀ _ : Finset.range k, Fin n),
          (Measure.pi (fun _ : Finset.range k ↦ uniformCoordMeasure n)).real {w} • g w :=
        integral_fintype hg_int
    _ = ((n : ℝ)⁻¹) ^ k • ∑ w : (∀ _ : Finset.range k, Fin n), f (extendPrefix k w) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [pi_uniformCoordMeasure_real_singleton]

private def prefixSplitEquiv (n k : ℕ) :
    (∀ _ : Finset.range (k + 1), Fin n) ≃ (∀ _ : Finset.range k, Fin n) × Fin n where
  toFun w' := (fun i ↦ w' ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩,
    w' ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
  invFun p i := if hi : i.1 < k then p.1 ⟨i.1, Finset.mem_range.mpr hi⟩ else p.2
  left_inv w' := by
    ext ⟨i, hi⟩; simp only [Finset.mem_range] at hi
    by_cases hik : i < k
    · simp [hik]
    · have hik_eq : i = k := by omega
      subst hik_eq; simp
  right_inv := fun ⟨w, j⟩ ↦ by
    ext1
    · ext ⟨i, hi⟩; simp [Finset.mem_range.mp hi]
    · simp

/-- Conditional expectation / tower identity at coordinate `k`: if for every `j : Fin n`,
`ξ ↦ H ξ j` depends only on coordinates `0, ..., k - 1`, then evaluating at the independent
uniform coordinate `ξ k` averages uniformly over `j : Fin n` inside the integral. -/
theorem integral_eval_coord_of_dependsOnPrefix {n k : ℕ} [NeZero n]
    {H : (ℕ → Fin n) → Fin n → ℝ} (hH : ∀ j, DependsOnPrefix k (fun ξ ↦ H ξ j)) :
    ∫ ξ, H ξ (ξ k) ∂(iidCoordMeasure n) =
      ∫ ξ, ((n : ℝ)⁻¹ * ∑ j : Fin n, H ξ j) ∂(iidCoordMeasure n) := by
  have hdep_lhs : DependsOnPrefix (k + 1) (fun ξ ↦ H ξ (ξ k)) := by
    intro ξ₁ ξ₂ h; dsimp only; rw [h k (Nat.lt_succ_self k)]
    exact hH (ξ₂ k) ξ₁ ξ₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
  have hdep_rhs : DependsOnPrefix k (fun ξ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, H ξ j) :=
    (DependsOnPrefix.finset_sum Finset.univ fun j _ ↦ hH j).comp ((n : ℝ)⁻¹ * ·)
  rw [integral_eq_sum_extendPrefix hdep_lhs, integral_eq_sum_extendPrefix hdep_rhs]
  simp only [smul_eq_mul]
  let F : (∀ _ : Finset.range k, Fin n) × Fin n → ℝ := fun p ↦
    H (extendPrefix (k + 1) ((prefixSplitEquiv n k).symm p))
      (extendPrefix (k + 1) ((prefixSplitEquiv n k).symm p) k)
  have hbij : ∑ w' : (∀ _ : Finset.range (k + 1), Fin n),
      H (extendPrefix (k + 1) w') (extendPrefix (k + 1) w' k) =
      ∑ p : (∀ _ : Finset.range k, Fin n) × Fin n, F p :=
    (Fintype.sum_equiv (prefixSplitEquiv n k).symm F
      (fun w' ↦ H (extendPrefix (k + 1) w') (extendPrefix (k + 1) w' k)) fun _ ↦ rfl).symm
  rw [hbij, Fintype.sum_prod_type, pow_succ, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let w' := (prefixSplitEquiv n k).symm (w, j)
  have hlast : extendPrefix (k + 1) w' k = j := by
    simp [extendPrefix, Finset.mem_range.mpr (Nat.lt_succ_self k), w', prefixSplitEquiv]
  change H (extendPrefix (k + 1) w') (extendPrefix (k + 1) w' k) = H (extendPrefix k w) j
  rw [hlast]
  refine hH j _ _ fun i hi ↦ ?_
  simp [extendPrefix, Finset.mem_range.mpr (Nat.lt_succ_of_lt hi), Finset.mem_range.mpr hi, hi, w',
    prefixSplitEquiv]

/-- Expectation of a function of a single sampled coordinate `ξ k` under `iidCoordMeasure n`. -/
theorem integral_iidCoordMeasure_eval {n : ℕ} [NeZero n] (k : ℕ) (g : Fin n → ℝ) :
    ∫ ξ, g (ξ k) ∂(iidCoordMeasure n) = (n : ℝ)⁻¹ * ∑ j : Fin n, g j := by
  rw [integral_eval_coord_of_dependsOnPrefix (fun j ↦ dependsOnPrefix_const k (g j)),
    integral_const]
  simp

end ProbabilitySpace

/-! ### SI-NNLS+ iterates, estimate sequences, and deterministic optimality properties -/

section IteratesAndEstimates

/-- Adjoint identity `⟪A x, y⟫_ℝ = ⟪x, Aᵀ y⟫_ℝ` in `EuclideanSpace`. -/
lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def boxMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ max 0 (min (x₀ j - (colNormSq A j)⁻¹ * p j) (colNormSq A j)⁻¹)

private lemma boxMinimizer_mem_optBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ p : EuclideanSpace ℝ (Fin n)) : boxMinimizer A x₀ p ∈ optBox A := fun j ↦
  ⟨le_max_left 0 _, max_le (inv_nonneg.mpr (colNormSq_nonneg A j)) (min_le_right _ _)⟩

private lemma scalar_box_strong_convex {d x0 p U u : ℝ} (hd : 0 < d) (hU : U = d⁻¹)
    (hu0 : 0 ≤ u) (huU : u ≤ U) :
    p * max 0 (min (x0 - d⁻¹ * p) U) +
        (1 / 2 : ℝ) * d * (max 0 (min (x0 - d⁻¹ * p) U) - x0) ^ 2 +
        (1 / 2 : ℝ) * d * (u - max 0 (min (x0 - d⁻¹ * p) U)) ^ 2 ≤
      p * u + (1 / 2 : ℝ) * d * (u - x0) ^ 2 := by
  let c := x0 - d⁻¹ * p
  let s := max 0 (min c U)
  have hU_nn : 0 ≤ U := hU ▸ inv_nonneg.mpr hd.le
  have hprod : 0 ≤ (s - c) * (u - s) := by
    change 0 ≤ (max 0 (min c U) - c) * (u - max 0 (min c U))
    rcases lt_trichotomy c 0 with hc_neg | hc0 | hc_pos
    · rw [min_eq_left (hc_neg.le.trans hU_nn), max_eq_left hc_neg.le]; nlinarith
    · rw [hc0, min_eq_left hU_nn, max_self]; ring_nf; exact le_rfl
    · by_cases hcU : c ≤ U
      · rw [min_eq_left hcU, max_eq_right hc_pos.le]; ring_nf; exact le_rfl
      · push Not at hcU
        rw [min_eq_right hcU.le, max_eq_right hU_nn]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hid : (p * u + (1 / 2 : ℝ) * d * (u - x0) ^ 2) -
      (p * s + (1 / 2 : ℝ) * d * (s - x0) ^ 2 + (1 / 2 : ℝ) * d * (u - s) ^ 2) =
      d * ((s - c) * (u - s)) := by dsimp only [c]; field_simp [hd.ne']; ring
  have hnn : 0 ≤ d * ((s - c) * (u - s)) := mul_nonneg hd.le hprod
  dsimp only [s, c] at hid hnn; linarith

private abbrev SINNLSStateTuple (m n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)

private noncomputable def sinnlsState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) : ℕ → SINNLSStateTuple m n
  | 0 => (0, x₀, 0, y₀, yBar₀)
  | 1 =>
    let p₁ := stepSeq n 1 • (Aᵀ.toEuclideanLin yBar₀ - onesVec n)
    let x₁ := boxMinimizer A x₀ p₁
    let w₁ := stepSeq n 1 • x₁
    let y₁ := A.toEuclideanLin ((cumStepSeq n 1)⁻¹ • w₁)
    (p₁, x₁, w₁, y₁, y₁ + (stepSeq n 1 / stepSeq n 2) • (y₁ - y₀))
  | k + 2 =>
    let prev := sinnlsState A x₀ y₀ yBar₀ ξ (k + 1)
    let jk := ξ (k + 2)
    let pNext := prev.1 + EuclideanSpace.single jk
      ((n : ℝ) * stepSeq n (k + 2) * (Aᵀ.toEuclideanLin prev.2.2.2.2 - onesVec n) jk)
    let xNext := boxMinimizer A x₀ pNext
    let wNext := prev.2.2.1 + stepSeq n (k + 2) • ((n : ℝ) • xNext - ((n : ℝ) - 1) • prev.2.1)
    let yNext := A.toEuclideanLin ((cumStepSeq n (k + 2))⁻¹ • wNext)
    (pNext, xNext, wNext, yNext, yNext + (stepSeq n (k + 2) / stepSeq n (k + 3)) •
      (yNext - prev.2.2.2.1))

section Definitions

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
  (y₀ yBar₀ : EuclideanSpace ℝ (Fin m)) (ξ : ℕ → Fin n)

/-- Accumulated linear slope vector `p_k ∈ ℝ^n` in `φ_k(x) = ⟪p_k, x⟫_ℝ + φ_0(x)`. -/
noncomputable def primalLinSlope (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (sinnlsState A x₀ y₀ yBar₀ ξ k).1

/-- Primal iterate `x_k = arg min_{x ∈ 𝒳} φ_k(x)` of SI-NNLS+. -/
noncomputable def primalIter (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (sinnlsState A x₀ y₀ yBar₀ ξ k).2.1

/-- Averaged primal output vector `x̃_k = A_k⁻¹ ∑_{i=1}^k a_i^k x_i` (with `x̃_0 = x₀`). -/
noncomputable def primalAvg (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if k = 0 then x₀ else (cumStepSeq n k)⁻¹ • (sinnlsState A x₀ y₀ yBar₀ ξ k).2.2.1

/-- Dual iterate `y_k = A x̃_k` (for `k ≥ 1`, with `y_0 = y₀`) maximizing `ψ_k`. -/
noncomputable def dualIter (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (sinnlsState A x₀ y₀ yBar₀ ξ k).2.2.2.1

/-- Extrapolated dual iterate `ȳ_k = y_k + (a_k / a_{k+1}) (y_k - y_{k-1})` (with `ȳ_0 = yBar₀`). -/
noncomputable def dualExtrap (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (sinnlsState A x₀ y₀ yBar₀ ξ k).2.2.2.2

/-- Averaged dual vector `ỹ_k = A_k⁻¹ ∑_{i=1}^k a_i y_i` (with `ỹ_0 = y₀`). -/
noncomputable def dualAvg (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  if k = 0 then y₀ else
    (cumStepSeq n k)⁻¹ • ∑ i ∈ Finset.Icc 1 k, stepSeq n i • dualIter A x₀ y₀ yBar₀ ξ i

/-- Dual estimate sequence `φ_k(x) = ⟪p_k, x⟫_ℝ + φ_0(x)`. -/
noncomputable def phiEst (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪primalLinSlope A x₀ y₀ yBar₀ ξ k, x⟫_ℝ + phiZero A x₀ x

lemma phiEst_def (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    phiEst A x₀ y₀ yBar₀ ξ k x = ⟪primalLinSlope A x₀ y₀ yBar₀ ξ k, x⟫_ℝ + phiZero A x₀ x := by rfl

/-- Coordinate summand `φ_{k,j}(t) = p_{k,j} t + (1 / 2) ‖A_{:j}‖_2^2 (t - x_{0,j})^2` of
`phiEst`. -/
noncomputable def phiEstCoord (k : ℕ) (j : Fin n) (t : ℝ) : ℝ :=
  primalLinSlope A x₀ y₀ yBar₀ ξ k j * t + (1 / 2 : ℝ) * colNormSq A j * (t - x₀ j) ^ 2

lemma phiEstCoord_def (k : ℕ) (j : Fin n) (t : ℝ) :
    phiEstCoord A x₀ y₀ yBar₀ ξ k j t =
      primalLinSlope A x₀ y₀ yBar₀ ξ k j * t + (1 / 2 : ℝ) * colNormSq A j * (t - x₀ j) ^ 2 := by
  rfl

/-- Primal estimate sequence `ψ_k(v) = ∑_{i=1}^k a_i^k ℒ(x_i, v)` (with `ψ_0 = 0`). -/
noncomputable def psiEst (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, primalWeight n k i * lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) v

lemma psiEst_def (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    psiEst A x₀ y₀ yBar₀ ξ k v =
      ∑ i ∈ Finset.Icc 1 k, primalWeight n k i * lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) v := by
  rfl

/-- Upper Lagrangian estimate `U_k(v) = A_k⁻¹ ψ_k(y_k) - (1 / 2) ‖v - y_k‖_2^2`. -/
noncomputable def upperEst (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (cumStepSeq n k)⁻¹ * psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
    (1 / 2 : ℝ) * ‖v - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2

lemma upperEst_def (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    upperEst A x₀ y₀ yBar₀ ξ k v =
      (cumStepSeq n k)⁻¹ * psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
        (1 / 2 : ℝ) * ‖v - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 := by rfl

/-- Lower Lagrangian estimate `L_k(u)` constructed from `φ_k(x_k)`, the `Λ`-norm quadratic term,
and the dual extrapolation error sum. -/
noncomputable def lowerEst (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (cumStepSeq n k)⁻¹ *
    (phiEst A x₀ y₀ yBar₀ ξ k (primalIter A x₀ y₀ yBar₀ ξ k) +
      (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) - phiZero A x₀ u +
      ∑ i ∈ Finset.Icc 1 k, stepSeq n i *
        ⟪A.toEuclideanLin u,
          dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ -
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 k, stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2)

lemma lowerEst_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    lowerEst A x₀ y₀ yBar₀ ξ k u = (cumStepSeq n k)⁻¹ *
      (phiEst A x₀ y₀ yBar₀ ξ k (primalIter A x₀ y₀ yBar₀ ξ k) +
        (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) - phiZero A x₀ u +
        ∑ i ∈ Finset.Icc 1 k, stepSeq n i *
          ⟪A.toEuclideanLin u,
            dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 k, stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2) := by
  rfl

/-- Primal-dual gap estimate `G_k(u, v) = U_k(v) - L_k(u)`. -/
noncomputable def gapEst (k : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  upperEst A x₀ y₀ yBar₀ ξ k v - lowerEst A x₀ y₀ yBar₀ ξ k u

lemma gapEst_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    gapEst A x₀ y₀ yBar₀ ξ k u v =
      upperEst A x₀ y₀ yBar₀ ξ k v - lowerEst A x₀ y₀ yBar₀ ξ k u := by rfl

@[simp, grind =]
theorem primalLinSlope_zero : primalLinSlope A x₀ y₀ yBar₀ ξ 0 = 0 := by rfl

@[simp, grind =]
theorem primalIter_zero : primalIter A x₀ y₀ yBar₀ ξ 0 = x₀ := by rfl

@[simp, grind =]
theorem primalAvg_zero : primalAvg A x₀ y₀ yBar₀ ξ 0 = x₀ := by simp [primalAvg]

@[simp, grind =]
theorem dualIter_zero : dualIter A x₀ y₀ yBar₀ ξ 0 = y₀ := by rfl

@[simp, grind =]
theorem dualExtrap_zero : dualExtrap A x₀ y₀ yBar₀ ξ 0 = yBar₀ := by rfl

@[simp, grind =]
theorem dualAvg_zero : dualAvg A x₀ y₀ yBar₀ ξ 0 = y₀ := by simp [dualAvg]

/-- First-step linear slope `p_1 = a_1 (Aᵀ ȳ_0 - 1)`. -/
theorem primalLinSlope_one :
    primalLinSlope A x₀ y₀ yBar₀ ξ 1 = stepSeq n 1 • (Aᵀ.toEuclideanLin yBar₀ - onesVec n) := by
  rfl

/-- Single-coordinate linear slope update at step `k ≥ 2`. -/
theorem primalLinSlope_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    primalLinSlope A x₀ y₀ yBar₀ ξ k =
      primalLinSlope A x₀ y₀ yBar₀ ξ (k - 1) +
        EuclideanSpace.single (ξ k) ((n : ℝ) * stepSeq n k *
          (Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n) (ξ k)) := by
  rcases k with _ | _ | d
  · omega
  · omega
  · rfl

/-- Coordinatewise closed-form box projection formula for `primalIter` for all `k ≥ 1`. -/
theorem primalIter_apply_of_one_le {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    primalIter A x₀ y₀ yBar₀ ξ k j =
      max 0 (min (x₀ j - (colNormSq A j)⁻¹ * primalLinSlope A x₀ y₀ yBar₀ ξ k j)
        (colNormSq A j)⁻¹) := by
  rcases k with _ | _ | d
  · omega
  · rfl
  · rfl

private lemma sinnlsState_wSum_eq :
    ∀ k : ℕ, (sinnlsState A x₀ y₀ yBar₀ ξ k).2.2.1 =
      ∑ i ∈ Finset.Icc 1 k, primalWeight n k i • primalIter A x₀ y₀ yBar₀ ξ i
  | 0 => by
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    rw [hempty, Finset.sum_empty]; rfl
  | 1 => by rw [Finset.Icc_self, Finset.sum_singleton, primalWeight_one_one]; rfl
  | d + 2 => by
    have ih := sinnlsState_wSum_eq (d + 1)
    have hsub := sum_primalWeight_smul_Icc_sub n (k := d + 2) (by omega)
      (primalIter A x₀ y₀ yBar₀ ξ)
    change ∑ i ∈ Finset.Icc 1 (d + 2), primalWeight n (d + 2) i • primalIter A x₀ y₀ yBar₀ ξ i -
        ∑ i ∈ Finset.Icc 1 (d + 1), primalWeight n (d + 1) i • primalIter A x₀ y₀ yBar₀ ξ i =
        stepSeq n (d + 2) • ((n : ℝ) • primalIter A x₀ y₀ yBar₀ ξ (d + 2) -
          ((n : ℝ) - 1) • primalIter A x₀ y₀ yBar₀ ξ (d + 1)) at hsub
    change (sinnlsState A x₀ y₀ yBar₀ ξ (d + 1)).2.2.1 +
        stepSeq n (d + 2) • ((n : ℝ) • primalIter A x₀ y₀ yBar₀ ξ (d + 2) -
          ((n : ℝ) - 1) • primalIter A x₀ y₀ yBar₀ ξ (d + 1)) =
      ∑ i ∈ Finset.Icc 1 (d + 2), primalWeight n (d + 2) i • primalIter A x₀ y₀ yBar₀ ξ i
    rw [ih]
    exact (eq_add_of_sub_eq' hsub).symm

/-- Weighted-sum representation `x̃_k = A_k⁻¹ ∑_{i=1}^k a_i^k x_i` for all `k ≥ 1`. -/
theorem primalAvg_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    primalAvg A x₀ y₀ yBar₀ ξ k =
      (cumStepSeq n k)⁻¹ • ∑ i ∈ Finset.Icc 1 k,
        primalWeight n k i • primalIter A x₀ y₀ yBar₀ ξ i := by
  have hk0 : k ≠ 0 := by omega
  rw [primalAvg, ite_eq_right_iff.mpr fun h ↦ False.elim (hk0 h), sinnlsState_wSum_eq]

/-- At `k = 1`, the averaged primal iterate `primalAvg` coincides with `primalIter`. -/
@[simp]
theorem primalAvg_one : primalAvg A x₀ y₀ yBar₀ ξ 1 = primalIter A x₀ y₀ yBar₀ ξ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have ha1 : stepSeq n 1 ≠ 0 := by
      rw [stepSeq_one_eq]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
    rw [primalAvg_eq_sum A x₀ y₀ yBar₀ ξ le_rfl, Finset.Icc_self, Finset.sum_singleton,
      cumStepSeq_one, ← stepSeq_one, primalWeight_one_one, smul_smul, inv_mul_cancel₀ ha1, one_smul]

/-- Recursive update formula for `primalAvg` for `n ≥ 2` and `k ≥ 2`. -/
theorem primalAvg_of_two_le (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    primalAvg A x₀ y₀ yBar₀ ξ k =
      (cumStepSeq n k)⁻¹ • (cumStepSeq n (k - 1) • primalAvg A x₀ y₀ yBar₀ ξ (k - 1) +
        stepSeq n k • ((n : ℝ) • primalIter A x₀ y₀ yBar₀ ξ k -
          ((n : ℝ) - 1) • primalIter A x₀ y₀ yBar₀ ξ (k - 1))) := by
  have hAk1 : cumStepSeq n (k - 1) ≠ 0 := cumStepSeq_ne_zero hn (by omega)
  rw [primalAvg_eq_sum A x₀ y₀ yBar₀ ξ (by omega),
    primalAvg_eq_sum A x₀ y₀ yBar₀ ξ (k := k - 1) (by omega), smul_smul, mul_inv_cancel₀ hAk1,
    one_smul]
  congr 1
  exact eq_add_of_sub_eq' (sum_primalWeight_smul_Icc_sub n hk (primalIter A x₀ y₀ yBar₀ ξ))

/-- For all `k ≥ 1`, the dual iterate satisfies `y_k = A x̃_k`. -/
theorem dualIter_eq_toEuclideanLin_primalAvg {k : ℕ} (hk : 1 ≤ k) :
    dualIter A x₀ y₀ yBar₀ ξ k = A.toEuclideanLin (primalAvg A x₀ y₀ yBar₀ ξ k) := by
  rcases k with _ | _ | d
  · omega
  · simp [dualIter, primalAvg, sinnlsState]
  · simp [dualIter, primalAvg, sinnlsState]

/-- Dual extrapolation formula `ȳ_k = y_k + (a_k / a_{k+1}) (y_k - y_{k-1})` for all `k ≥ 1`. -/
theorem dualExtrap_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    dualExtrap A x₀ y₀ yBar₀ ξ k =
      dualIter A x₀ y₀ yBar₀ ξ k +
        (stepSeq n k / stepSeq n (k + 1)) •
          (dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)) := by
  rcases k with _ | _ | d
  · omega
  · rfl
  · rfl

/-- Averaged dual formula `ỹ_k = A_k⁻¹ ∑_{i=1}^k a_i y_i` for `k ≥ 1`. -/
theorem dualAvg_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    dualAvg A x₀ y₀ yBar₀ ξ k =
      (cumStepSeq n k)⁻¹ • ∑ i ∈ Finset.Icc 1 k, stepSeq n i • dualIter A x₀ y₀ yBar₀ ξ i := by
  have hk0 : k ≠ 0 := by omega
  rw [dualAvg, ite_eq_right_iff.mpr fun h ↦ False.elim (hk0 h)]

@[simp]
theorem phiEst_zero (x : EuclideanSpace ℝ (Fin n)) :
    phiEst A x₀ y₀ yBar₀ ξ 0 x = phiZero A x₀ x := by simp [phiEst_def]

theorem phiEst_one (x : EuclideanSpace ℝ (Fin n)) :
    phiEst A x₀ y₀ yBar₀ ξ 1 x =
      stepSeq n 1 * ⟪Aᵀ.toEuclideanLin yBar₀ - onesVec n, x⟫_ℝ + phiZero A x₀ x := by
  rw [phiEst_def, primalLinSlope_one, real_inner_smul_left]

/-- Recursive formula for `phiEst` at step `k ≥ 2`:
`φ_k(x) = φ_{k-1}(x) + n a_k ⟪Aᵀ ȳ_{k-1} - 1, x_{j_k} e_{j_k}⟫_ℝ`. -/
theorem phiEst_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    phiEst A x₀ y₀ yBar₀ ξ k x =
      phiEst A x₀ y₀ yBar₀ ξ (k - 1) x +
        (n : ℝ) * stepSeq n k *
          ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
            EuclideanSpace.single (ξ k) (x (ξ k))⟫_ℝ := by
  rw [phiEst_def, phiEst_def, primalLinSlope_of_two_le A x₀ y₀ yBar₀ ξ hk, inner_add_left]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, conj_trivial]
  ring

/-- Non-recursive sum expansion of `phiEst` for `k ≥ 1`. -/
theorem phiEst_eq_phiEst_one_add_sum {k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    phiEst A x₀ y₀ yBar₀ ξ k x =
      phiEst A x₀ y₀ yBar₀ ξ 1 x +
        ∑ i ∈ Finset.Icc 2 k, (n : ℝ) * stepSeq n i *
          ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)) - onesVec n,
            EuclideanSpace.single (ξ i) (x (ξ i))⟫_ℝ := by
  induction k with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [phiEst_of_two_le A x₀ y₀ yBar₀ ξ (by omega), Nat.add_sub_cancel, ih hd,
        Finset.sum_Icc_succ_top (by omega), add_assoc]
      simp

@[simp]
theorem psiEst_zero (v : EuclideanSpace ℝ (Fin m)) :
    psiEst A x₀ y₀ yBar₀ ξ 0 v = 0 := by simp [psiEst_def]

/-- Coordinate separability of `phiEst`: `φ_k(x) = ∑ j, φ_{k,j}(x_j)`. -/
theorem phiEst_eq_sum_phiEstCoord (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    phiEst A x₀ y₀ yBar₀ ξ k x = ∑ j : Fin n, phiEstCoord A x₀ y₀ yBar₀ ξ k j (x j) := by
  rw [phiEst_def, phiZero_def, lambdaNormSq_def, Finset.mul_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, phiEstCoord_def,
    WithLp.ofLp_sub, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinatewise recursion for `phiEstCoord` at step `k ≥ 2`. -/
theorem phiEstCoord_of_two_le {k : ℕ} (hk : 2 ≤ k) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    phiEstCoord A x₀ y₀ yBar₀ ξ k j (x j) =
      phiEstCoord A x₀ y₀ yBar₀ ξ (k - 1) j (x j) +
        if j = ξ k then
          (n : ℝ) * stepSeq n k *
            ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
              EuclideanSpace.single (ξ k) (x (ξ k))⟫_ℝ
        else 0 := by
  rw [phiEstCoord_def, phiEstCoord_def, primalLinSlope_of_two_le A x₀ y₀ yBar₀ ξ hk]
  simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.single_apply,
    EuclideanSpace.inner_single_right, conj_trivial]
  split_ifs with hj
  · subst hj; ring
  · ring

/-- Single-coordinate invariance: for `k ≥ 2` and `j ≠ ξ k`, coordinate `j` of `primalIter` is
unchanged from step `k - 1` to step `k`. -/
theorem primalIter_apply_of_ne {k : ℕ} (hk : 2 ≤ k) {j : Fin n} (hj : j ≠ ξ k) :
    primalIter A x₀ y₀ yBar₀ ξ k j = primalIter A x₀ y₀ yBar₀ ξ (k - 1) j := by
  rw [primalIter_apply_of_one_le A x₀ y₀ yBar₀ ξ (by omega),
    primalIter_apply_of_one_le A x₀ y₀ yBar₀ ξ (k := k - 1) (by omega),
    primalLinSlope_of_two_le A x₀ y₀ yBar₀ ξ hk]
  simp [hj]

/-- Explicit single-coordinate increment `x_k - x_{k-1} = (x_{k,j_k} - x_{k-1,j_k}) e_{j_k}` for
all `k ≥ 2`. -/
theorem primalIter_sub_eq_single {k : ℕ} (hk : 2 ≤ k) :
    primalIter A x₀ y₀ yBar₀ ξ k - primalIter A x₀ y₀ yBar₀ ξ (k - 1) =
      EuclideanSpace.single (ξ k)
        (primalIter A x₀ y₀ yBar₀ ξ k (ξ k) - primalIter A x₀ y₀ yBar₀ ξ (k - 1) (ξ k)) := by
  ext j
  simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.single_apply]
  split_ifs with hj
  · subst hj; rfl
  · rw [primalIter_apply_of_ne A x₀ y₀ yBar₀ ξ hk hj, sub_self]

/-- Single-coordinate update representation `x_k = x_{k-1} + γ e_{j_k}` for `k ≥ 2`. -/
theorem exists_primalIter_eq_add_single {k : ℕ} (hk : 2 ≤ k) :
    ∃ γ : ℝ, primalIter A x₀ y₀ yBar₀ ξ k =
      primalIter A x₀ y₀ yBar₀ ξ (k - 1) + EuclideanSpace.single (ξ k) γ :=
  ⟨primalIter A x₀ y₀ yBar₀ ξ k (ξ k) - primalIter A x₀ y₀ yBar₀ ξ (k - 1) (ξ k),
    eq_add_of_sub_eq' (primalIter_sub_eq_single A x₀ y₀ yBar₀ ξ hk)⟩

/-- Every iterate `primalIter ... k` (`k ≥ 1`) belongs to `optBox A`. -/
theorem primalIter_mem_optBox {k : ℕ} (hk : 1 ≤ k) :
    primalIter A x₀ y₀ yBar₀ ξ k ∈ optBox A := by
  rcases k with _ | _ | d
  · omega
  · exact boxMinimizer_mem_optBox A x₀ _
  · exact boxMinimizer_mem_optBox A x₀ _

/-- Strong convexity optimality inequality for `phiEst` on `optBox A` (`k ≥ 1`):
`φ_k(x_k) + (1 / 2) ‖u - x_k‖_Λ^2 ≤ φ_k(u)` for every `u ∈ optBox A`. -/
theorem phiEst_primalIter_add_half_lambdaNormSq_le {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ optBox A) :
    phiEst A x₀ y₀ yBar₀ ξ k (primalIter A x₀ y₀ yBar₀ ξ k) +
      (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) ≤
      phiEst A x₀ y₀ yBar₀ ξ k u := by
  rw [phiEst_eq_sum_phiEstCoord, phiEst_eq_sum_phiEstCoord, lambdaNormSq_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [phiEstCoord_def, phiEstCoord_def, primalIter_apply_of_one_le A x₀ y₀ yBar₀ ξ hk]
  linarith [scalar_box_strong_convex (hA.colNormSq_pos j) rfl (hu j).1 (hu j).2
    (x0 := x₀ j) (p := primalLinSlope A x₀ y₀ yBar₀ ξ k j)]

/-- `primalIter ... k` minimizes `phiEst ... k` over `optBox A` for all `k ≥ 1`. -/
theorem phiEst_primalIter_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    {k : ℕ} (hk : 1 ≤ k) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ optBox A) :
    phiEst A x₀ y₀ yBar₀ ξ k (primalIter A x₀ y₀ yBar₀ ξ k) ≤ phiEst A x₀ y₀ yBar₀ ξ k u := by
  linarith [phiEst_primalIter_add_half_lambdaNormSq_le x₀ y₀ yBar₀ ξ hA hk hu,
    lambdaNormSq_nonneg A (u - primalIter A x₀ y₀ yBar₀ ξ k)]

/-- Uniqueness of the conceptual primal iterate on `optBox A` (`k ≥ 1`). -/
theorem eq_primalIter_of_isMinOn {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    {k : ℕ} (hk : 1 ≤ k) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ optBox A)
    (hmin : IsMinOn (phiEst A x₀ y₀ yBar₀ ξ k) (optBox A) u) :
    u = primalIter A x₀ y₀ yBar₀ ξ k := by
  have hle : phiEst A x₀ y₀ yBar₀ ξ k u ≤
      phiEst A x₀ y₀ yBar₀ ξ k (primalIter A x₀ y₀ yBar₀ ξ k) :=
    hmin (primalIter_mem_optBox A x₀ y₀ yBar₀ ξ hk)
  have hsc := phiEst_primalIter_add_half_lambdaNormSq_le x₀ y₀ yBar₀ ξ hA hk hu
  have hlam_nonpos : lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) ≤ 0 := by linarith
  have hlam_eq : lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) = 0 :=
    le_antisymm hlam_nonpos (lambdaNormSq_nonneg A _)
  rw [lambdaNormSq_def] at hlam_eq
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at hlam_eq
  ext j
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (colNormSq_nonneg A i) (sq_nonneg _)).mp hlam_eq j (Finset.mem_univ j)
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left (hA.colNormSq_pos j).ne')]

/-- For `n ≥ 2` and `k ≥ 1`, the convex combination `primalAvg ... k` belongs to `optBox A`. -/
theorem primalAvg_mem_optBox (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    primalAvg A x₀ y₀ yBar₀ ξ k ∈ optBox A := by
  have hAk_pos : 0 < cumStepSeq n k := cumStepSeq_pos hn hk
  rw [primalAvg_eq_sum A x₀ y₀ yBar₀ ξ hk]
  simpa [Finset.smul_sum, smul_smul] using (convex_optBox A).sum_mem
    (t := Finset.Icc 1 k) (w := fun i ↦ (cumStepSeq n k)⁻¹ * primalWeight n k i)
    (z := primalIter A x₀ y₀ yBar₀ ξ)
    (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hAk_pos.le) (primalWeight_nonneg hn k i))
    (by rw [← Finset.mul_sum, sum_primalWeight_Icc, inv_mul_cancel₀ hAk_pos.ne'])
    (fun i hi ↦ primalIter_mem_optBox A x₀ y₀ yBar₀ ξ (Finset.mem_Icc.mp hi).1)

/-- Exact proportionality `ψ_k(v) = A_k ℒ(x̃_k, v)` for `n ≥ 2` and `k ≥ 1`. -/
theorem psiEst_eq_cumStepSeq_mul_lagrangian (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (v : EuclideanSpace ℝ (Fin m)) :
    psiEst A x₀ y₀ yBar₀ ξ k v =
      cumStepSeq n k * lagrangian A (primalAvg A x₀ y₀ yBar₀ ξ k) v := by
  have hAk : cumStepSeq n k ≠ 0 := cumStepSeq_ne_zero hn hk
  have hwsum : ∑ i ∈ Finset.Icc 1 k, primalWeight n k i • primalIter A x₀ y₀ yBar₀ ξ i =
      cumStepSeq n k • primalAvg A x₀ y₀ yBar₀ ξ k := by
    rw [primalAvg_eq_sum A x₀ y₀ yBar₀ ξ hk, smul_smul, mul_inv_cancel₀ hAk, one_smul]
  have hlin1 : ∑ i ∈ Finset.Icc 1 k,
      primalWeight n k i * ⟪A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ i), v⟫_ℝ =
      cumStepSeq n k * ⟪A.toEuclideanLin (primalAvg A x₀ y₀ yBar₀ ξ k), v⟫_ℝ := by
    rw [← real_inner_smul_left, ← map_smul, ← hwsum, map_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
  have hlin2 : ∑ i ∈ Finset.Icc 1 k,
      primalWeight n k i * ⟪onesVec n, primalIter A x₀ y₀ yBar₀ ξ i⟫_ℝ =
      cumStepSeq n k * ⟪onesVec n, primalAvg A x₀ y₀ yBar₀ ξ k⟫_ℝ := by
    rw [← real_inner_smul_right, ← hwsum, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
  have hquad : ∑ i ∈ Finset.Icc 1 k, primalWeight n k i * ((1 / 2 : ℝ) * ‖v‖ ^ 2) =
      cumStepSeq n k * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    rw [← Finset.sum_mul, sum_primalWeight_Icc]
  have hsplit : psiEst A x₀ y₀ yBar₀ ξ k v =
      (∑ i ∈ Finset.Icc 1 k,
        primalWeight n k i * ⟪A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ i), v⟫_ℝ) -
      (∑ i ∈ Finset.Icc 1 k, primalWeight n k i * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) -
      (∑ i ∈ Finset.Icc 1 k,
        primalWeight n k i * ⟪onesVec n, primalIter A x₀ y₀ yBar₀ ξ i⟫_ℝ) := by
    rw [psiEst_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [lagrangian_def]; ring
  rw [hsplit, hlin1, hquad, hlin2, lagrangian_def]; ring

/-- Algorithmic telescoping representation of `psiEst` in terms of `stepSeq` for `k ≥ 2`. -/
theorem psiEst_eq_stepSeq_sum {k : ℕ} (hk : 2 ≤ k) (v : EuclideanSpace ℝ (Fin m)) :
    psiEst A x₀ y₀ yBar₀ ξ k v =
      stepSeq n 1 * ⟪Aᵀ.toEuclideanLin v - onesVec n, primalIter A x₀ y₀ yBar₀ ξ 1⟫_ℝ +
        (∑ i ∈ Finset.Icc 2 k, stepSeq n i *
          ⟪Aᵀ.toEuclideanLin v - onesVec n,
            (n : ℝ) • primalIter A x₀ y₀ yBar₀ ξ i -
              ((n : ℝ) - 1) • primalIter A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ) -
        (cumStepSeq n k / 2) * ‖v‖ ^ 2 := by
  have hlag : ∀ x, lagrangian A x v =
      ⟪Aᵀ.toEuclideanLin v - onesVec n, x⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2 := fun x ↦ by
    rw [lagrangian_def, inner_toEuclideanLin_transpose, real_inner_comm (Aᵀ.toEuclideanLin v) x,
      inner_sub_left]; ring
  simp_rw [psiEst_def, hlag]
  have hsub : ∑ i ∈ Finset.Icc 1 k, primalWeight n k i *
      (⟪Aᵀ.toEuclideanLin v - onesVec n, primalIter A x₀ y₀ yBar₀ ξ i⟫_ℝ -
        (1 / 2 : ℝ) * ‖v‖ ^ 2) =
      (∑ i ∈ Finset.Icc 1 k, primalWeight n k i *
        ⟪Aᵀ.toEuclideanLin v - onesVec n, primalIter A x₀ y₀ yBar₀ ξ i⟫_ℝ) -
      (cumStepSeq n k / 2) * ‖v‖ ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_primalWeight_Icc]; ring
  rw [hsub, sum_primalWeight_mul_Icc n hk]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]

/-- Exact `A_k`-strong concavity quadratic decomposition of `psiEst` around `dualIter`
for `n ≥ 2` and `k ≥ 1`: `ψ_k(y) = ψ_k(y_k) - (A_k / 2) ‖y - y_k‖_2^2`. -/
theorem psiEst_eq_sub_half_norm_sq (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (y : EuclideanSpace ℝ (Fin m)) :
    psiEst A x₀ y₀ yBar₀ ξ k y =
      psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
        (cumStepSeq n k / 2) * ‖y - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 := by
  rw [psiEst_eq_cumStepSeq_mul_lagrangian A x₀ y₀ yBar₀ ξ hn hk,
    psiEst_eq_cumStepSeq_mul_lagrangian A x₀ y₀ yBar₀ ξ hn hk,
    dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ hk, lagrangian_self_eq_scaledObj]
  have hslack := scaledObj_sub_lagrangian A (primalAvg A x₀ y₀ yBar₀ ξ k) y
  rw [norm_sub_rev] at hslack
  linarith [congrArg (cumStepSeq n k * ·) hslack]

/-- Strong concavity upper bound
`ψ_k(y) ≤ ψ_k(y_k) - (A_k / 2) ‖y - y_k‖_2^2` (`n ≥ 2`, `k ≥ 1`). -/
theorem psiEst_le_sub_half_norm_sq (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (y : EuclideanSpace ℝ (Fin m)) :
    psiEst A x₀ y₀ yBar₀ ξ k y ≤
      psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
        (cumStepSeq n k / 2) * ‖y - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 :=
  (psiEst_eq_sub_half_norm_sq A x₀ y₀ yBar₀ ξ hn hk y).le

/-- Uniqueness of the conceptual dual iterate maximizing `psiEst` (`n ≥ 2`, `k ≥ 1`). -/
theorem eq_dualIter_of_psiEst_max (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {y : EuclideanSpace ℝ (Fin m)}
    (hmax : ∀ z, psiEst A x₀ y₀ yBar₀ ξ k z ≤ psiEst A x₀ y₀ yBar₀ ξ k y) :
    y = dualIter A x₀ y₀ yBar₀ ξ k := by
  have hAk : 0 < cumStepSeq n k := cumStepSeq_pos hn hk
  have h1 := hmax (dualIter A x₀ y₀ yBar₀ ξ k)
  rw [psiEst_eq_sub_half_norm_sq A x₀ y₀ yBar₀ ξ hn hk y] at h1
  have hnorm0 : ‖y - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith : (cumStepSeq n k / 2) * ‖_‖ ^ 2 ≤ 0) (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Exact identity `ℒ(x̃_k, y) = U_k(y)` for `n ≥ 2` and `k ≥ 1`. -/
theorem lagrangian_eq_upperEst (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (y : EuclideanSpace ℝ (Fin m)) :
    lagrangian A (primalAvg A x₀ y₀ yBar₀ ξ k) y = upperEst A x₀ y₀ yBar₀ ξ k y := by
  have hAk : cumStepSeq n k ≠ 0 := cumStepSeq_ne_zero hn hk
  have hid := psiEst_eq_sub_half_norm_sq A x₀ y₀ yBar₀ ξ hn hk y
  rw [psiEst_eq_cumStepSeq_mul_lagrangian A x₀ y₀ yBar₀ ξ hn hk y] at hid
  have hmul := congrArg ((cumStepSeq n k)⁻¹ * ·) hid
  rw [← mul_assoc, inv_mul_cancel₀ hAk, one_mul, mul_sub] at hmul
  rw [upperEst_def, hmul]
  congr 1; field_simp [hAk]

/-- Upper Lagrangian bound `ℒ(x̃_k, y) ≤ U_k(y)` for all `y ∈ ℝ^m`, `n ≥ 2`, and `k ≥ 1`. -/
theorem lagrangian_le_upperEst (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (y : EuclideanSpace ℝ (Fin m)) :
    lagrangian A (primalAvg A x₀ y₀ yBar₀ ξ k) y ≤ upperEst A x₀ y₀ yBar₀ ξ k y :=
  (lagrangian_eq_upperEst A x₀ y₀ yBar₀ ξ hn hk y).le

/-- Incremental bound on `ψ_k(y_k) - ψ_{k-1}(y_{k-1})` for `n ≥ 2` and `k ≥ 1`. -/
theorem psiEst_sub_le (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
        psiEst A x₀ y₀ yBar₀ ξ (k - 1) (dualIter A x₀ y₀ yBar₀ ξ (k - 1)) ≤
      primalWeight n k k * lagrangian A (primalIter A x₀ y₀ yBar₀ ξ k)
          (dualIter A x₀ y₀ yBar₀ ξ k) +
        (∑ i ∈ Finset.Icc 1 (k - 1), (primalWeight n k i - primalWeight n (k - 1) i) *
          lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k)) -
        (cumStepSeq n (k - 1) / 2) *
          ‖dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [psiEst_def, Finset.Icc_self]
  · have hchange : psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
        psiEst A x₀ y₀ yBar₀ ξ (k - 1) (dualIter A x₀ y₀ yBar₀ ξ k) =
        primalWeight n k k * lagrangian A (primalIter A x₀ y₀ yBar₀ ξ k)
          (dualIter A x₀ y₀ yBar₀ ξ k) +
        ∑ i ∈ Finset.Icc 1 (k - 1), (primalWeight n k i - primalWeight n (k - 1) i) *
          lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k) := by
      rw [psiEst_def, psiEst_def]
      have htop := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega)
        (fun i ↦ primalWeight n k i *
          lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k))
      rw [Nat.sub_add_cancel (by omega)] at htop
      have hdiff : ∑ i ∈ Finset.Icc 1 (k - 1), (primalWeight n k i - primalWeight n (k - 1) i) *
            lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k) =
          (∑ i ∈ Finset.Icc 1 (k - 1), primalWeight n k i *
            lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k)) -
          ∑ i ∈ Finset.Icc 1 (k - 1), primalWeight n (k - 1) i *
            lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    linarith [psiEst_le_sub_half_norm_sq A x₀ y₀ yBar₀ ξ hn (k := k - 1) (by omega)
      (dualIter A x₀ y₀ yBar₀ ξ k)]

/-- Simplified incremental bound on `ψ_k(y_k) - ψ_{k-1}(y_{k-1})` in terms of `stepSeq` for
`n ≥ 2` and `k ≥ 2`. -/
theorem psiEst_sub_le_stepSeq (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
        psiEst A x₀ y₀ yBar₀ ξ (k - 1) (dualIter A x₀ y₀ yBar₀ ξ (k - 1)) ≤
      stepSeq n k * ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ k) - onesVec n,
          (n : ℝ) • primalIter A x₀ y₀ yBar₀ ξ k -
            ((n : ℝ) - 1) • primalIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ -
        (stepSeq n k / 2) * ‖dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 -
        (cumStepSeq n (k - 1) / 2) *
          ‖dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2 := by
  have h1 := psiEst_sub_le A x₀ y₀ yBar₀ ξ hn (k := k) (by omega)
  have h2 := primalWeight_self_mul_add_sum_sub n hk
    (fun i ↦ lagrangian A (primalIter A x₀ y₀ yBar₀ ξ i) (dualIter A x₀ y₀ yBar₀ ξ k))
  have h3 : stepSeq n k *
      ((n : ℝ) * lagrangian A (primalIter A x₀ y₀ yBar₀ ξ k) (dualIter A x₀ y₀ yBar₀ ξ k) -
        ((n : ℝ) - 1) *
          lagrangian A (primalIter A x₀ y₀ yBar₀ ξ (k - 1)) (dualIter A x₀ y₀ yBar₀ ξ k)) =
      stepSeq n k * ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ k) - onesVec n,
          (n : ℝ) • primalIter A x₀ y₀ yBar₀ ξ k -
            ((n : ℝ) - 1) • primalIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ -
        (stepSeq n k / 2) * ‖dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 := by
    rw [lagrangian_def, lagrangian_def, inner_toEuclideanLin_transpose,
      inner_toEuclideanLin_transpose, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (primalIter A x₀ y₀ yBar₀ ξ k) (Aᵀ.toEuclideanLin _),
      real_inner_comm (primalIter A x₀ y₀ yBar₀ ξ (k - 1)) (Aᵀ.toEuclideanLin _),
      real_inner_comm (primalIter A x₀ y₀ yBar₀ ξ k) (onesVec n),
      real_inner_comm (primalIter A x₀ y₀ yBar₀ ξ (k - 1)) (onesVec n)]
    ring
  linarith

/-- Incremental lower bound on `φ_k(x_k) - φ_{k-1}(x_{k-1})` for `k ≥ 2`. -/
theorem phiEst_sub_ge {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    {k : ℕ} (hk : 2 ≤ k) :
    stepSeq n k * ((n : ℝ) *
        ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
          EuclideanSpace.single (ξ k) (primalIter A x₀ y₀ yBar₀ ξ k (ξ k))⟫_ℝ) +
      (1 / 2 : ℝ) * lambdaNormSq A
        (primalIter A x₀ y₀ yBar₀ ξ k - primalIter A x₀ y₀ yBar₀ ξ (k - 1)) ≤
      phiEst A x₀ y₀ yBar₀ ξ k (primalIter A x₀ y₀ yBar₀ ξ k) -
        phiEst A x₀ y₀ yBar₀ ξ (k - 1) (primalIter A x₀ y₀ yBar₀ ξ (k - 1)) := by
  have hstep := phiEst_of_two_le A x₀ y₀ yBar₀ ξ hk (primalIter A x₀ y₀ yBar₀ ξ k)
  have hsc := phiEst_primalIter_add_half_lambdaNormSq_le x₀ y₀ yBar₀ ξ hA (k := k - 1) (by omega)
    (primalIter_mem_optBox A x₀ y₀ yBar₀ ξ (k := k) (by omega))
  linarith

/-- Initial scaled gap identity `A_1 G_1(u, v)` under `ȳ_0 = y_0` and `n ≥ 1`. -/
theorem cumStepSeq_one_mul_gapEst_one (hn : 1 ≤ n) (hyBar : yBar₀ = y₀)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    cumStepSeq n 1 * gapEst A x₀ y₀ yBar₀ ξ 1 u v =
      stepSeq n 1 * ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ 1 - y₀),
          primalIter A x₀ y₀ yBar₀ ξ 1 - u⟫_ℝ +
        phiZero A x₀ u - phiZero A x₀ (primalIter A x₀ y₀ yBar₀ ξ 1) -
        (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ 1) -
        (cumStepSeq n 1 / 2) * ‖v - dualIter A x₀ y₀ yBar₀ ξ 1‖ ^ 2 := by
  have ha1 : stepSeq n 1 ≠ 0 := by
    rw [stepSeq_one_eq]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
  have hA1 : cumStepSeq n 1 = stepSeq n 1 := by rw [cumStepSeq_one, ← stepSeq_one]
  have hA1_ne : cumStepSeq n 1 ≠ 0 := hA1 ▸ ha1
  rw [gapEst_def, upperEst_def, lowerEst_def]
  field_simp [hA1_ne]
  subst hyBar
  rw [hA1, psiEst_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, primalWeight_one_one, phiEst_one, dualExtrap_zero, lagrangian_def,
    inner_toEuclideanLin_transpose A (primalIter A x₀ yBar₀ yBar₀ ξ 1),
    inner_toEuclideanLin_transpose A u, map_sub]
  simp only [inner_sub_left, inner_sub_right]
  simp_rw [real_inner_comm (primalIter A x₀ yBar₀ yBar₀ ξ 1), real_inner_comm u]
  ring

end Definitions

section PrefixLemmas

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
  (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))

private lemma dependsOnPrefix_sinnlsState :
    ∀ k : ℕ, DependsOnPrefix (k + 1) (fun ξ ↦ sinnlsState A x₀ y₀ yBar₀ ξ k)
  | 0 => dependsOnPrefix_const 1 _
  | 1 => dependsOnPrefix_const 2 _
  | d + 2 => by
    intro ξ₁ ξ₂ h
    have ih := dependsOnPrefix_sinnlsState (d + 1) ξ₁ ξ₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    dsimp only at ih
    have hjk : ξ₁ (d + 2) = ξ₂ (d + 2) := h (d + 2) (Nat.lt_succ_self (d + 2))
    dsimp only [sinnlsState]; rw [ih, hjk]

/-- `primalLinSlope` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_primalLinSlope (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ primalLinSlope A x₀ y₀ yBar₀ ξ k) :=
  (dependsOnPrefix_sinnlsState A x₀ y₀ yBar₀ k).comp Prod.fst

/-- `primalIter` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_primalIter (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ primalIter A x₀ y₀ yBar₀ ξ k) :=
  (dependsOnPrefix_sinnlsState A x₀ y₀ yBar₀ k).comp (fun s ↦ s.2.1)

/-- `primalAvg` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_primalAvg (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ primalAvg A x₀ y₀ yBar₀ ξ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro _ _ _; simp
  · have hk0 : k ≠ 0 := hk.ne'
    intro ξ₁ ξ₂ h
    have hs := dependsOnPrefix_sinnlsState A x₀ y₀ yBar₀ k ξ₁ ξ₂ h
    dsimp only at hs; dsimp only [primalAvg]
    rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hk0 hc),
      ite_eq_right_iff.mpr fun hc ↦ False.elim (hk0 hc), hs]

/-- `dualIter` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_dualIter (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ dualIter A x₀ y₀ yBar₀ ξ k) :=
  (dependsOnPrefix_sinnlsState A x₀ y₀ yBar₀ k).comp (fun s ↦ s.2.2.2.1)

/-- `dualExtrap` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_dualExtrap (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ dualExtrap A x₀ y₀ yBar₀ ξ k) :=
  (dependsOnPrefix_sinnlsState A x₀ y₀ yBar₀ k).comp (fun s ↦ s.2.2.2.2)

/-- `dualAvg` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_dualAvg (k : ℕ) :
    DependsOnPrefix (k + 1) (fun ξ ↦ dualAvg A x₀ y₀ yBar₀ ξ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro _ _ _; simp
  · have hsum : DependsOnPrefix (k + 1)
        (fun ξ ↦ ∑ i ∈ Finset.Icc 1 k, stepSeq n i • dualIter A x₀ y₀ yBar₀ ξ i) :=
      DependsOnPrefix.finset_sum _ fun i hi ↦
        ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ i).mono
          (by rw [Finset.mem_Icc] at hi; omega)).comp (stepSeq n i • ·)
    intro ξ₁ ξ₂ h
    have hs := hsum ξ₁ ξ₂ h; dsimp only at hs ⊢
    rw [dualAvg_of_one_le A x₀ y₀ yBar₀ ξ₁ hk, dualAvg_of_one_le A x₀ y₀ yBar₀ ξ₂ hk, hs]

/-- `phiEst` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_phiEst (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    DependsOnPrefix (k + 1) (fun ξ ↦ phiEst A x₀ y₀ yBar₀ ξ k x) :=
  (dependsOnPrefix_primalLinSlope A x₀ y₀ yBar₀ k).comp (fun p ↦ ⟪p, x⟫_ℝ + phiZero A x₀ x)

/-- `psiEst` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_psiEst (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    DependsOnPrefix (k + 1) (fun ξ ↦ psiEst A x₀ y₀ yBar₀ ξ k v) :=
  DependsOnPrefix.finset_sum _ fun i hi ↦
    ((dependsOnPrefix_primalIter A x₀ y₀ yBar₀ i).mono
      (by rw [Finset.mem_Icc] at hi; omega)).comp (fun x ↦ primalWeight n k i * lagrangian A x v)

/-- `upperEst` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_upperEst (k : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    DependsOnPrefix (k + 1) (fun ξ ↦ upperEst A x₀ y₀ yBar₀ ξ k v) :=
  DependsOnPrefix.comp₂
    (fun s y ↦ (cumStepSeq n k)⁻¹ * s - (1 / 2 : ℝ) * ‖v - y‖ ^ 2)
    (DependsOnPrefix.finset_sum _ fun i hi ↦
      DependsOnPrefix.comp₂ (fun x y ↦ primalWeight n k i * lagrangian A x y)
        ((dependsOnPrefix_primalIter A x₀ y₀ yBar₀ i).mono (by rw [Finset.mem_Icc] at hi; omega))
        (dependsOnPrefix_dualIter A x₀ y₀ yBar₀ k))
    (dependsOnPrefix_dualIter A x₀ y₀ yBar₀ k)

/-- `lowerEst` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_lowerEst (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    DependsOnPrefix (k + 1) (fun ξ ↦ lowerEst A x₀ y₀ yBar₀ ξ k u) := by
  have hphi := DependsOnPrefix.comp₂ (fun p x ↦ ⟪p, x⟫_ℝ + phiZero A x₀ x)
    (dependsOnPrefix_primalLinSlope A x₀ y₀ yBar₀ k) (dependsOnPrefix_primalIter A x₀ y₀ yBar₀ k)
  have hlam := (dependsOnPrefix_primalIter A x₀ y₀ yBar₀ k).comp
    (fun x ↦ (1 / 2 : ℝ) * lambdaNormSq A (u - x))
  have hs1 := DependsOnPrefix.finset_sum (Finset.Icc 1 k) fun i hi ↦
    DependsOnPrefix.comp₂ (fun y yb ↦ stepSeq n i * ⟪A.toEuclideanLin u, y - yb⟫_ℝ)
      ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ i).mono
        (k₁ := i + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega))
      ((dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (i - 1)).mono
        (k₁ := i - 1 + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega))
  have hs2 := (DependsOnPrefix.finset_sum (Finset.Icc 1 k) fun i hi ↦
    ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ i).mono
      (k₁ := i + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega)).comp
      (fun y ↦ stepSeq n i * ‖y‖ ^ 2)).comp ((1 / 2 : ℝ) * ·)
  exact (((hphi.add hlam).sub (dependsOnPrefix_const _ _)).add hs1 |>.sub hs2).comp
    ((cumStepSeq n k)⁻¹ * ·)

/-- `gapEst` at iteration `k` depends only on coordinates `0, ..., k`. -/
theorem dependsOnPrefix_gapEst (k : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    DependsOnPrefix (k + 1) (fun ξ ↦ gapEst A x₀ y₀ yBar₀ ξ k u v) :=
  (dependsOnPrefix_upperEst A x₀ y₀ yBar₀ k v).sub (dependsOnPrefix_lowerEst A x₀ y₀ yBar₀ k u)

end PrefixLemmas

end IteratesAndEstimates

end Papers.arxiv_2203_03808
