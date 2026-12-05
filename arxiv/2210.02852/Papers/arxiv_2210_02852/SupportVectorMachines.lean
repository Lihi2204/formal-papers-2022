module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Surat Chauhan, Debdas Ghosh, Qamrul
   Hasan Ansari, "Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
   Applications to Interval Optimization", arXiv:2210.02852, https://arxiv.org/abs/2210.02852.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02852.OptimalityConditions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval-Valued Support Vector Machines (`arXiv:2210.02852`)

This module formalizes Section 6 ("Application to Support Vector Machines") of Ram Surat
Chauhan, Debdas Ghosh, and Qamrul Hasan Ansari,
*Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications to
Interval Optimization* (`arXiv:2210.02852v1`), under standard Lean axioms.

## Main declarations

* Interval SVM formulation: `svmObjective`, `svmConstraint`, `svmConstraint_eq`,
  `svmSupportVectors`, `svmBiasSet`, `svmIntervalScore`, `svmSignClassifier`.
* Objective and constraint convexity and `gH`-Hadamard calculus:
  `isConvexIVFOn_svmObjective`, `hasGHHadamardDerivAt_svmObjective`,
  `pure_inner_eq_sum_smul`, `convexOn_snd_svmConstraint`, `neg_svmConstraintLinearForm_eq`,
  `erratum_svm_constraint_nonconvex_and_offAxis_deriv`,
  `hasGHHadamardDerivAt_svmConstraint_zero_weight`,
  `isConvexIVFOn_svmConstraint_of_degenerate`,
  `hasGHHadamardDerivAt_svmConstraint_of_degenerate`.
* KKT stationarity equivalence, direct sufficiency, bias recovery, and classifier soundness:
  `svm_kkt_stationarity_iff`, `svm_efficient_of_kkt_equations`,
  `svmConstraint_eq_zero_of_pos_mul`, `mem_svmBiasSet_of_complementarity`,
  `svmSignClassifier_eq_label_of_feasible`, `exists_nondegenerate_interval_svm_solution`,
  `erratum_svm_upper_complementarity_not_sufficient`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Section 6:
  * `\label{svmadjust}` (lines 1191–1198) -> `svmObjective`, `svmConstraint`, `svmConstraint_eq`
  * Lines 1199–1202 -> `isConvexIVFOn_svmObjective`, `hasGHHadamardDerivAt_svmObjective`,
    `convexOn_snd_svmConstraint`, `erratum_svm_constraint_nonconvex_and_offAxis_deriv`,
    `hasGHHadamardDerivAt_svmConstraint_zero_weight`,
    `isConvexIVFOn_svmConstraint_of_degenerate`,
    `hasGHHadamardDerivAt_svmConstraint_of_degenerate`
  * `\label{kkt1}`, and lines 1207–1212 -> `svm_kkt_stationarity_iff`,
    `svmSupportVectors`
  * `\label{final_equations}` (lines 1214–1223) -> `svm_efficient_of_kkt_equations`,
    `erratum_svm_upper_complementarity_not_sufficient`
  * `\label{bias_set}` and lines 1224–1230 -> `svmBiasSet`, `mem_svmBiasSet_of_complementarity`,
    `svmIntervalScore`, `svmSignClassifier`, `svmSignClassifier_eq_label_of_feasible`,
    `exists_nondegenerate_interval_svm_solution`

## Formalization Notes

* Lines 1199–1201 claim that for interval-valued data `X_i ∈ I(ℝ)^n`, every margin constraint
  `G_i(w, b) = [1, 1] ⊖_{gH} y_i ⊙ (w^⊤ ⊙ X_i ⊕ b)` is convex and globally `gH`-Hadamard
  differentiable with derivative `-(d_w ⊙ (y_i ⊙ X_i) ⊕ d_b y_i)`. While the upper endpoint
  `(w, b) ↦ (G_i(w, b)).snd` (which completely determines feasibility `G_i(w, b) ≤ᵢ 0`) is always
  convex (`convexOn_snd_svmConstraint`), for non-degenerate intervals `X_{ij}` the lower endpoint
  is concave so `G_i` is not `IsConvexIVFOn`, and at nonzero multi-coordinate weights `w₀` its
  `gH`-directional derivative differs from `-(d_w ⊙ (y_i ⊙ X_i) ⊕ d_b y_i)`
  (`erratum_svm_constraint_nonconvex_and_offAxis_deriv`). Both global convexity and the stated
  derivative formula hold whenever `X_i` is degenerate or at `w₀ = 0`, and the simplified KKT
  system `\label{final_equations}` with exact interval complementarity `u_i ⊙ G_i(w, b) = 0`
  remains unconditionally sufficient for global efficiency on all interval datasets
  (`svm_efficient_of_kkt_equations`). Moreover, on non-degenerate interval support vectors with
  `w^* ≠ 0`, `G_i(w^*, b^*)` has positive width so exact equality `u_i ⊙ G_i(w^*, b^*) = 0` is
  not necessary (`exists_nondegenerate_interval_svm_solution`), while relaxing
  complementarity to `u_i * (G_i(w, b)).snd = 0` (`0 ∈ u_i ⊙ G_i(w, b)`) is not sufficient in
  general (`erratum_svm_upper_complementarity_not_sufficient`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

/-! ### Interval SVM formulation -/

/-- Quadratic margin objective `F(w, b) = pure ((1 / 2) * ‖w‖ ^ 2)` of the interval-valued support
vector machine on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
noncomputable def svmObjective {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) : NonemptyInterval ℝ :=
  NonemptyInterval.pure ((1 / 2 : ℝ) * ‖p.1‖ ^ 2)

theorem svmObjective_def {n : ℕ} :
    svmObjective (n := n) = fun p ↦ NonemptyInterval.pure ((1 / 2 : ℝ) * ‖p.1‖ ^ 2) := by rfl

@[simp]
theorem svmObjective_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    svmObjective p = NonemptyInterval.pure ((1 / 2 : ℝ) * ‖p.1‖ ^ 2) := by rfl

/-- Margin constraint `G_i(w, b) = [1, 1] ⊖_{gH} y_i • ((∑ j, w_j • X_{ij}) + pure b)` for the
`i`-th interval-valued training observation `(X i, y i)`. -/
noncomputable def svmConstraint {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y : Fin m → ℝ) (i : Fin m) (p : EuclideanSpace ℝ (Fin n) × ℝ) : NonemptyInterval ℝ :=
  markovSub (NonemptyInterval.pure 1)
    (y i • ((∑ j : Fin n, p.1 j • X i j) + NonemptyInterval.pure p.2))

theorem svmConstraint_def {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    svmConstraint X y i =
      fun p ↦ markovSub (NonemptyInterval.pure 1)
        (y i • ((∑ j : Fin n, p.1 j • X i j) + NonemptyInterval.pure p.2)) := by rfl

@[simp]
theorem svmConstraint_apply {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y : Fin m → ℝ) (i : Fin m) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    svmConstraint X y i p =
      markovSub (NonemptyInterval.pure 1)
        (y i • ((∑ j : Fin n, p.1 j • X i j) + NonemptyInterval.pure p.2)) := by rfl

/-- Index set `{i | u i ≠ 0}` of support vectors associated with a multiplier vector `u`. -/
def svmSupportVectors {m : ℕ} (u : Fin m → ℝ) : Set (Fin m) :=
  {i : Fin m | u i ≠ 0}

theorem svmSupportVectors_def {m : ℕ} (u : Fin m → ℝ) :
    svmSupportVectors u = {i : Fin m | u i ≠ 0} := by rfl

@[simp]
theorem mem_svmSupportVectors_iff {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    i ∈ svmSupportVectors u ↔ u i ≠ 0 := by rfl

/-- Set of candidate bias values `⋂_{i : u_i > 0} {b | G_i(w, b) = 0}` associated with `w` and
multipliers `u`. -/
def svmBiasSet {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ) (y u : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  ⋂ (i : Fin m) (_ : 0 < u i), {b : ℝ | svmConstraint X y i (w, b) = 0}

theorem svmBiasSet_def {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ) (y u : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    svmBiasSet X y u w = ⋂ (i : Fin m) (_ : 0 < u i), {b : ℝ | svmConstraint X y i (w, b) = 0} := by
  rfl

@[simp]
theorem mem_svmBiasSet_iff {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ) (y u : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    b ∈ svmBiasSet X y u w ↔ ∀ i : Fin m, 0 < u i → svmConstraint X y i (w, b) = 0 := by
  simp [svmBiasSet]

/-- Affine interval score `(∑ j, w_j • x_j) + pure b` of an interval feature vector `x`. -/
noncomputable def svmIntervalScore {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  (∑ j : Fin n, w j • x j) + NonemptyInterval.pure b

theorem svmIntervalScore_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    svmIntervalScore w b = fun x ↦ (∑ j : Fin n, w j • x j) + NonemptyInterval.pure b := by rfl

@[simp]
theorem svmIntervalScore_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin n → NonemptyInterval ℝ) :
    svmIntervalScore w b x = (∑ j : Fin n, w j • x j) + NonemptyInterval.pure b := by rfl

/-- Sign classifier `sign(w^⊤ x + b)` on interval feature vectors `x`: returns `1` when the score
interval lies strictly above `0`, `-1` when it lies strictly below `0`, and `0` when `0` belongs to
the score interval. -/
noncomputable def svmSignClassifier {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin n → NonemptyInterval ℝ) : ℝ :=
  if 0 < (svmIntervalScore w b x).fst then 1
  else if (svmIntervalScore w b x).snd < 0 then -1
  else 0

theorem svmSignClassifier_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin n → NonemptyInterval ℝ) :
    svmSignClassifier w b x =
      if 0 < (svmIntervalScore w b x).fst then 1
      else if (svmIntervalScore w b x).snd < 0 then -1
      else 0 := by rfl

/-! ### Algebraic decomposition and calculus of `svmObjective` and `svmConstraint` -/

private lemma markovSub_pure_left (r : ℝ) (a : NonemptyInterval ℝ) :
    markovSub (NonemptyInterval.pure r) a = NonemptyInterval.pure r + (-a) := by
  have hle : r - a.snd ≤ r - a.fst := by linarith [a.fst_le_snd]
  ext
  · rw [fst_markovSub]
    change min (r - a.fst) (r - a.snd) = (NonemptyInterval.pure r + -a).fst
    rw [min_eq_right hle]; simp [sub_eq_add_neg]
  · rw [snd_markovSub]
    change max (r - a.fst) (r - a.snd) = (NonemptyInterval.pure r + -a).snd
    rw [max_eq_left hle]; simp [sub_eq_add_neg]

private lemma neg_sum_eq {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    -(∑ i ∈ s, f i) = ∑ i ∈ s, -f i := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
    ext <;> simp <;> ring

private lemma sum_pure_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, NonemptyInterval.pure (f i) : NonemptyInterval ℝ) =
      NonemptyInterval.pure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ih]
    ext <;> simp

/-- Explicit Minkowski-sum representation of the interval SVM margin constraint:
`svmConstraint X y i (w, b) = pure (1 - y i * b) + ∑ j, w j • ((-y i) • X i j)`. -/
theorem svmConstraint_eq {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y : Fin m → ℝ) (i : Fin m) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    svmConstraint X y i p =
      NonemptyInterval.pure (1 - y i * p.2) + ∑ j : Fin n, p.1 j • ((-y i) • X i j) := by
  rw [svmConstraint_apply, markovSub_pure_left, smul_add_real, smul_sum,
    NonemptyInterval.smul_pure]
  have hneg_add : ∀ a b : NonemptyInterval ℝ, -(a + b) = (-b) + (-a) := by
    intro a b; ext <;> simp
  rw [hneg_add, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · ext <;> simp <;> ring
  · rw [neg_sum_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul_real, ← NonemptyInterval.neg_smul, ← mul_smul_real]
    congr 1; ring

/-- Equivalence between the negated linear interval form `-(∑ j, d_w j • (y_i • X_{ij}) +
pure (d_b * y_i))` and `∑ j, d_w j • ((-y_i) • X_{ij}) + pure (-y_i * d_b)`. -/
theorem neg_svmConstraintLinearForm_eq {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y : Fin m → ℝ) (i : Fin m) (d : EuclideanSpace ℝ (Fin n) × ℝ) :
    -(∑ j : Fin n, d.1 j • (y i • X i j) + NonemptyInterval.pure (d.2 * y i)) =
      ∑ j : Fin n, d.1 j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d.2) := by
  have hneg_add : ∀ a b : NonemptyInterval ℝ, -(a + b) = (-a) + (-b) := by
    intro a b; ext <;> simp <;> ring
  rw [hneg_add, neg_sum_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← NonemptyInterval.smul_neg, ← NonemptyInterval.neg_smul]
  · ext <;> simp <;> ring

/-- Coordinate-sum representation of the inner-product interval `pure ⟪w₀, d_w⟫_ℝ`. -/
theorem pure_inner_eq_sum_smul {n : ℕ} (w₀ d_w : EuclideanSpace ℝ (Fin n)) :
    NonemptyInterval.pure (@inner ℝ _ _ w₀ d_w) =
      ∑ j : Fin n, d_w j • NonemptyInterval.pure (w₀ j) := by
  have hinner : @inner ℝ _ _ w₀ d_w = ∑ j : Fin n, d_w j * w₀ j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hinner, ← sum_pure_eq]
  exact Finset.sum_congr rfl fun j _ ↦ (NonemptyInterval.smul_pure (d_w j) (w₀ j)).symm

/-- The quadratic margin objective `svmObjective` is convex on the ambient space `univ`. -/
theorem isConvexIVFOn_svmObjective {n : ℕ} :
    IsConvexIVFOn (svmObjective (n := n)) univ := by
  rw [isConvexIVFOn_iff_endpoints]
  have hconv : ConvexOn ℝ univ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have htri : ‖a • p₁.1 + b • p₂.1‖ ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
      calc ‖a • p₁.1 + b • p₂.1‖
          ≤ ‖a • p₁.1‖ + ‖b • p₂.1‖ := norm_add_le _ _
        _ = a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
            rw [_root_.norm_smul, _root_.norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq1 : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 :=
      pow_le_pow_left₀ (_root_.norm_nonneg _) htri 2
    have hsq2 : (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 := by
      have hdiff : a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 - (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 =
          a * b * (‖p₁.1‖ - ‖p₂.1‖) ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖p₁.1‖ - ‖p₂.1‖)]
    linarith
  exact ⟨hconv, hconv⟩

/-- The quadratic margin objective `svmObjective` has `gH`-Hadamard derivative
`d ↦ pure ⟪p₀.1, d.1⟫_ℝ` at every `(w₀, b₀)`. -/
theorem hasGHHadamardDerivAt_svmObjective {n : ℕ} (p₀ : EuclideanSpace ℝ (Fin n) × ℝ) :
    HasGHHadamardDerivAt svmObjective
      (fun d ↦ NonemptyInterval.pure (@inner ℝ _ _ p₀.1 d.1)) p₀ := by
  rw [hasGHHadamardDerivAt_def]
  let φ : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ p₀.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  refine ⟨?_, fun v ↦ ?_⟩
  · have heq : (fun d : EuclideanSpace ℝ (Fin n) × ℝ ↦
        NonemptyInterval.pure (@inner ℝ _ _ p₀.1 d.1)) =
        (fun d ↦ φ.toLinearMap d • NonemptyInterval.pure 1) :=
      funext fun d ↦ by rw [NonemptyInterval.smul_pure, mul_one]; rfl
    rw [heq]
    exact isLinearIVF_linearMap_smul φ.toLinearMap (NonemptyInterval.pure 1)
  · rw [hasGHHadamardLimAt_def]
    have hcont : Continuous
        (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
          NonemptyInterval.pure (@inner ℝ _ _ p₀.1 q.2.1 + (1 / 2 : ℝ) * q.1 * ‖q.2.1‖ ^ 2)) := by
      have hc1 : Continuous
          (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ @inner ℝ _ _ p₀.1 q.2.1) :=
        φ.continuous.comp _root_.continuous_snd
      have hc2 : Continuous
          (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ (1 / 2 : ℝ) * q.1 * ‖q.2.1‖ ^ 2) :=
        (continuous_const.mul _root_.continuous_fst).mul
          (((_root_.continuous_fst.comp _root_.continuous_snd).norm).pow 2)
      exact NonemptyInterval.continuous_pure.comp (hc1.add hc2)
    have hlim : Tendsto
        (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
          NonemptyInterval.pure (@inner ℝ _ _ p₀.1 q.2.1 + (1 / 2 : ℝ) * q.1 * ‖q.2.1‖ ^ 2))
        (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (NonemptyInterval.pure (@inner ℝ _ _ p₀.1 v.1))) := by
      have ht : Tendsto
          (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            NonemptyInterval.pure (@inner ℝ _ _ p₀.1 q.2.1 + (1 / 2 : ℝ) * q.1 * ‖q.2.1‖ ^ 2))
          (𝓝[>] 0 ×ˢ 𝓝 v)
          (𝓝 (NonemptyInterval.pure (@inner ℝ _ _ p₀.1 v.1 + (1 / 2 : ℝ) * 0 * ‖v.1‖ ^ 2))) :=
        (hcont.tendsto (0, v)).comp
          ((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd)
      simpa using ht
    refine hlim.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with q hq
    have htne : q.1 ≠ 0 := hq.1.ne'
    simp only [svmObjective_apply, Prod.fst_add, Prod.smul_fst, markovSub_pure,
      NonemptyInterval.smul_pure]
    congr 1
    rw [norm_add_sq_real, inner_smul_right, _root_.norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [htne]; ring

/-- For every interval dataset `X` and label vector `y`, the upper endpoint
`p ↦ (svmConstraint X y i p).snd` is convex on `univ`. -/
theorem convexOn_snd_svmConstraint {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (svmConstraint X y i p).snd) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (svmConstraint X y i p).snd) =
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 1 - y i * p.2) +
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (∑ j : Fin n,
          (((EuclideanSpace.proj j).toLinearMap.comp
            (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) p) • ((-y i) • X i j)).snd) := by
    ext p; rw [svmConstraint_eq, snd_add]; rfl
  rw [heq]
  refine ConvexOn.add ?_ (convexOn_snd_sum_linearMap_smul Finset.univ _ _)
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; linarith

/-- Counterexamples for non-degenerate interval SVM constraints: (1) for `X_{0,0} = [0, 1]` and
`y_0 = -1`, `svmConstraint X y 0` is not `IsConvexIVFOn` on `univ`; (2) for `n = 2`,
`X_{0,0} = X_{0,1} = [0, 1]`, and `y_0 = -1`, at `p₀ = (e₀, 0)` in direction `d = (-2 e₀ + e₁, 0)`
the `gH`-directional derivative of `svmConstraint X y 0` is `[-1, 0]`, whereas the linear formula
`-(∑ j, d_w j • (y_0 • X_{0,j}) + pure (d_b * y_0))` evaluates to `[-2, 1]`. -/
theorem erratum_svm_constraint_nonconvex_and_offAxis_deriv :
    (∃ (X : Fin 1 → Fin 1 → NonemptyInterval ℝ) (y : Fin 1 → ℝ),
      (∀ i, y i = 1 ∨ y i = -1) ∧ ¬ IsConvexIVFOn (svmConstraint X y 0) univ) ∧
    (∃ (X : Fin 1 → Fin 2 → NonemptyInterval ℝ) (y : Fin 1 → ℝ)
      (p₀ d : EuclideanSpace ℝ (Fin 2) × ℝ),
      (∀ i, y i = 1 ∨ y i = -1) ∧
      HasGHDirDerivAt (svmConstraint X y 0) ⟨(-1, 0), by norm_num⟩ p₀ d ∧
      -(∑ j : Fin 2, d.1 j • (y 0 • X 0 j) + NonemptyInterval.pure (d.2 * y 0)) =
        ⟨(-2, 1), by norm_num⟩) := by
  constructor
  · let I01 : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
    let X₁ : Fin 1 → Fin 1 → NonemptyInterval ℝ := fun _ _ ↦ I01
    let y₁ : Fin 1 → ℝ := fun _ ↦ -1
    refine ⟨X₁, y₁, fun _ ↦ .inr rfl, ?_⟩
    rw [isConvexIVFOn_iff_endpoints]
    rintro ⟨hfst, _⟩
    let p₁ : EuclideanSpace ℝ (Fin 1) × ℝ := (-EuclideanSpace.single 0 1, 0)
    let p₂ : EuclideanSpace ℝ (Fin 1) × ℝ := (EuclideanSpace.single 0 1, 0)
    have hmid := hfst.2 (mem_univ p₁) (mem_univ p₂)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hsum : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = 0 := by
      ext j
      · fin_cases j; simp [p₁, p₂]
      · simp [p₁, p₂]
    rw [hsum] at hmid
    have h0 : (svmConstraint X₁ y₁ 0 0).fst = 1 := by
      rw [svmConstraint_eq]; simp [X₁, y₁, I01]
    have h1 : (svmConstraint X₁ y₁ 0 p₁).fst = 0 := by
      rw [svmConstraint_eq, Fin.sum_univ_one]
      have hp1 : p₁.1 0 = -1 := by simp [p₁, EuclideanSpace.single]
      have hyI : (-y₁ 0) • X₁ 0 0 = I01 := by simp [X₁, y₁, one_smul]
      rw [hp1, hyI, smul_of_nonpos (by norm_num)]
      simp [p₁, y₁, I01]
    have h2 : (svmConstraint X₁ y₁ 0 p₂).fst = 1 := by
      rw [svmConstraint_eq, Fin.sum_univ_one]
      have hp2 : p₂.1 0 = 1 := by simp [p₂, EuclideanSpace.single]
      have hyI : (-y₁ 0) • X₁ 0 0 = I01 := by simp [X₁, y₁, one_smul]
      rw [hp2, hyI, one_smul]
      simp [p₂, y₁, I01]
    dsimp only at hmid
    rw [h0, h1, h2] at hmid
    norm_num [smul_eq_mul] at hmid
  · let I01 : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
    let X : Fin 1 → Fin 2 → NonemptyInterval ℝ := fun _ _ ↦ I01
    let y : Fin 1 → ℝ := fun _ ↦ -1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let p₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (e₀, 0)
    let d : EuclideanSpace ℝ (Fin 2) × ℝ := (-(2 : ℝ) • e₀ + e₁, 0)
    have hyI : (-y 0) • I01 = I01 := by simp [y, one_smul]
    refine ⟨X, y, p₀, d, fun _ ↦ .inr rfl, ?_, ?_⟩
    · rw [hasGHDirDerivAt_def]
      have hconst : Tendsto (fun _ : ℝ ↦ (⟨(-1, 0), by norm_num⟩ : NonemptyInterval ℝ))
          (𝓝[>] 0) (𝓝 ⟨(-1, 0), by norm_num⟩) := tendsto_const_nhds
      refine hconst.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      have h12t : 0 ≤ 1 - 2 * t := by linarith [ht.2]
      have hp₀ : svmConstraint X y 0 p₀ = ⟨(1, 2), by norm_num⟩ := by
        rw [svmConstraint_eq, Fin.sum_univ_two]
        dsimp only [X]
        rw [hyI]
        have hp00 : p₀.1 0 = 1 := by simp [p₀, e₀, EuclideanSpace.single]
        have hp01 : p₀.1 1 = 0 := by simp [p₀, e₀, EuclideanSpace.single]
        rw [hp00, hp01, one_smul, NonemptyInterval.zero_smul]
        ext <;> simp [p₀, y, I01]; norm_num
      have hpt : svmConstraint X y 0 (p₀ + t • d) = ⟨(1, 2 - t), by linarith⟩ := by
        rw [svmConstraint_eq, Fin.sum_univ_two]
        dsimp only [X]
        rw [hyI]
        have hc0 : (p₀ + t • d).1 0 = 1 - 2 * t := by
          simp [p₀, d, e₀, e₁, EuclideanSpace.single]; ring
        have hc1 : (p₀ + t • d).1 1 = t := by simp [p₀, d, e₀, e₁, EuclideanSpace.single]
        have hb0 : (p₀ + t • d).2 = 0 := by simp [p₀, d]
        rw [hc0, hc1, hb0, smul_of_nonneg h12t, smul_of_nonneg ht0]
        ext <;> simp [y, I01]; ring
      rw [hp₀, hpt, smul_of_nonneg (inv_nonneg.mpr ht0)]
      have hle : 2 - t - 2 ≤ (1 : ℝ) - 1 := by linarith
      ext
      · change _ = t⁻¹ * min ((1 : ℝ) - 1) (2 - t - 2)
        rw [min_eq_right hle]; field_simp [ht.1.ne']; ring
      · change _ = t⁻¹ * max ((1 : ℝ) - 1) (2 - t - 2)
        rw [max_eq_left hle]; norm_num
    · rw [neg_svmConstraintLinearForm_eq, Fin.sum_univ_two]
      dsimp only [X]
      rw [hyI]
      have hd0 : d.1 0 = -2 := by simp [d, e₀, e₁, EuclideanSpace.single]
      have hd1 : d.1 1 = 1 := by simp [d, e₀, e₁, EuclideanSpace.single]
      have hdb : d.2 = 0 := rfl
      rw [hd0, hd1, hdb, smul_of_nonpos (by norm_num), one_smul]
      ext <;> simp [y, I01]

private lemma continuous_svmConstraintLinearForm {m n : ℕ}
    (X : Fin m → Fin n → NonemptyInterval ℝ) (y : Fin m → ℝ) (i : Fin m) :
    Continuous (fun d : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ j : Fin n, d.1 j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d.2)) := by
  have hsum_cont : Continuous
      (fun d : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∑ j : Fin n, d.1 j • ((-y i) • X i j)) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => exact continuous_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have hcj : Continuous
          (fun d : EuclideanSpace ℝ (Fin n) × ℝ ↦ d.1 j • ((-y i) • X i j)) :=
        NonemptyInterval.continuous_smul.comp
          (((EuclideanSpace.proj j).continuous.comp _root_.continuous_fst).prodMk
            continuous_const)
      exact NonemptyInterval.continuous_add.comp (hcj.prodMk ih)
  have hp_cont : Continuous
      (fun d : EuclideanSpace ℝ (Fin n) × ℝ ↦ NonemptyInterval.pure (-y i * d.2)) :=
    NonemptyInterval.continuous_pure.comp (continuous_const.mul _root_.continuous_snd)
  exact NonemptyInterval.continuous_add.comp (hsum_cont.prodMk hp_cont)

/-- At zero weight `w₀ = 0`, `svmConstraint X y i` is `gH`-Hadamard differentiable for every
interval dataset `X`, with derivative `d ↦ ∑ j, d.1 j • ((-y i) • X i j) + pure (-y i * d.2)`. -/
theorem hasGHHadamardDerivAt_svmConstraint_zero_weight {m n : ℕ}
    (X : Fin m → Fin n → NonemptyInterval ℝ) (y : Fin m → ℝ) (i : Fin m) (b₀ : ℝ) :
    HasGHHadamardDerivAt (svmConstraint X y i)
      (fun d ↦ ∑ j : Fin n, d.1 j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d.2))
      (0, b₀) := by
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) → NonemptyInterval ℝ :=
    fun d ↦ ∑ j : Fin n, d.1 j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d.2)
  have hL_eq : L = fun d ↦
      ∑ o : Option (Fin n),
        (match o with
          | none => (-y i) • LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ
          | some j => (EuclideanSpace.proj j).toLinearMap.comp
              (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) d •
        (match o with
          | none => NonemptyInterval.pure 1
          | some j => (-y i) • X i j) := by
    ext d <;> simp [L, Fintype.sum_option, add_comm]
  have hL_lin : IsLinearIVF L := by
    rw [hL_eq]; exact isLinearIVF_sum_linearMap_smul Finset.univ _ _
  have hL_cont : Continuous L := continuous_svmConstraintLinearForm X y i
  rw [hasGHHadamardDerivAt_def]
  refine ⟨hL_lin, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have ht_lim : Tendsto (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ L q.2)
      (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (L v)) :=
    (hL_cont.tendsto v).comp tendsto_snd
  refine ht_lim.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with q hq
  have ht : 0 < q.1 := hq.1
  have hp0 : svmConstraint X y i (0, b₀) = NonemptyInterval.pure (1 - y i * b₀) := by
    rw [svmConstraint_eq]; simp
  have hpq : svmConstraint X y i ((0, b₀) + q.1 • q.2) =
      NonemptyInterval.pure (1 - y i * b₀) + q.1 • L q.2 := by
    rw [svmConstraint_eq, ← hL_lin.map_smul q.2 q.1]
    dsimp [L]
    have hpure : NonemptyInterval.pure (1 - y i * (b₀ + q.1 * q.2.2)) =
        NonemptyInterval.pure (1 - y i * b₀) + NonemptyInterval.pure (-y i * (q.1 * q.2.2)) := by
      ext <;> simp <;> ring
    simp only [zero_add, hpure, add_assoc]
    exact congrArg₂ (· + ·) rfl (add_comm _ _)
  rw [hp0, hpq]
  have hsub : markovSub (NonemptyInterval.pure (1 - y i * b₀) + q.1 • L q.2)
      (NonemptyInterval.pure (1 - y i * b₀)) = q.1 • L q.2 := by
    have h := add_markovSub_add_left (NonemptyInterval.pure (1 - y i * b₀)) (q.1 • L q.2) 0
    rwa [add_zero, markovSub_zero] at h
  rw [hsub, ← mul_smul_real, inv_mul_cancel₀ ht.ne', one_smul]

private lemma svmConstraint_eq_pure_of_degenerate {m n : ℕ}
    (X : Fin m → Fin n → NonemptyInterval ℝ) (y : Fin m → ℝ) (i : Fin m)
    (hDeg : ∀ j : Fin n, (X i j).fst = (X i j).snd) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    svmConstraint X y i p =
      NonemptyInterval.pure ((1 - y i * p.2) + ∑ j : Fin n, p.1 j * (-y i * (X i j).fst)) := by
  have hpure : ∀ j : Fin n, X i j = NonemptyInterval.pure (X i j).fst :=
    fun j ↦ NonemptyInterval.ext (Prod.ext rfl (hDeg j).symm)
  rw [svmConstraint_eq]
  have hsum : (∑ j : Fin n, p.1 j • ((-y i) • X i j)) =
      NonemptyInterval.pure (∑ j : Fin n, p.1 j * (-y i * (X i j).fst)) := by
    rw [← sum_pure_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hpure j]
    rw [NonemptyInterval.smul_pure, NonemptyInterval.smul_pure]
  rw [hsum]; ext <;> simp

/-- When all interval features of observation `i` are degenerate, `svmConstraint X y i` is a convex
interval-valued function on `univ`. -/
theorem isConvexIVFOn_svmConstraint_of_degenerate {m n : ℕ}
    (X : Fin m → Fin n → NonemptyInterval ℝ) (y : Fin m → ℝ) (i : Fin m)
    (hDeg : ∀ j : Fin n, (X i j).fst = (X i j).snd) :
    IsConvexIVFOn (svmConstraint X y i) univ := by
  rw [isConvexIVFOn_iff_endpoints]
  have hconv := convexOn_snd_svmConstraint X y i
  have hfsteq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (svmConstraint X y i p).fst) =
      (fun p ↦ (svmConstraint X y i p).snd) := by
    ext p; rw [svmConstraint_eq_pure_of_degenerate X y i hDeg p]; rfl
  rw [hfsteq]; exact ⟨hconv, hconv⟩

/-- When all interval features of observation `i` are degenerate, `svmConstraint X y i` is
`gH`-Hadamard differentiable at every `(w₀, b₀)` with derivative
`d ↦ ∑ j, d.1 j • ((-y i) • X i j) + pure (-y i * d.2)`. -/
theorem hasGHHadamardDerivAt_svmConstraint_of_degenerate {m n : ℕ}
    (X : Fin m → Fin n → NonemptyInterval ℝ) (y : Fin m → ℝ) (i : Fin m)
    (hDeg : ∀ j : Fin n, (X i j).fst = (X i j).snd)
    (p₀ : EuclideanSpace ℝ (Fin n) × ℝ) :
    HasGHHadamardDerivAt (svmConstraint X y i)
      (fun d ↦ ∑ j : Fin n, d.1 j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d.2)) p₀ := by
  have hpure : ∀ j : Fin n, X i j = NonemptyInterval.pure (X i j).fst :=
    fun j ↦ NonemptyInterval.ext (Prod.ext rfl (hDeg j).symm)
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) → NonemptyInterval ℝ :=
    fun d ↦ ∑ j : Fin n, d.1 j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d.2)
  have hL_pure : ∀ d, L d =
      NonemptyInterval.pure ((∑ j : Fin n, d.1 j * (-y i * (X i j).fst)) + (-y i * d.2)) := by
    intro d; dsimp [L]
    have hsum : (∑ j : Fin n, d.1 j • ((-y i) • X i j)) =
        NonemptyInterval.pure (∑ j : Fin n, d.1 j * (-y i * (X i j).fst)) := by
      rw [← sum_pure_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [hpure j]
      rw [NonemptyInterval.smul_pure, NonemptyInterval.smul_pure]
    rw [hsum]; ext <;> simp
  have h0 := hasGHHadamardDerivAt_svmConstraint_zero_weight X y i 0
  rw [hasGHHadamardDerivAt_def] at h0 ⊢
  refine ⟨h0.1, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have hL_cont : Continuous L := continuous_svmConstraintLinearForm X y i
  have ht_lim : Tendsto (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ L q.2)
      (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (L v)) :=
    (hL_cont.tendsto v).comp tendsto_snd
  refine ht_lim.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with q hq
  have htne : q.1 ≠ 0 := hq.1.ne'
  rw [svmConstraint_eq_pure_of_degenerate X y i hDeg,
    svmConstraint_eq_pure_of_degenerate X y i hDeg,
    markovSub_pure, NonemptyInterval.smul_pure, hL_pure]
  congr 1
  have hsum_diff : (∑ j : Fin n, (p₀ + q.1 • q.2).1 j * (-y i * (X i j).fst)) -
      ∑ j : Fin n, p₀.1 j * (-y i * (X i j).fst) =
      q.1 * ∑ j : Fin n, q.2.1 j * (-y i * (X i j).fst) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hb_eq : (p₀ + q.1 • q.2).2 = p₀.2 + q.1 * q.2.2 := rfl
  have hdiff :
      ((1 - y i * (p₀ + q.1 • q.2).2) +
        ∑ j : Fin n, (p₀ + q.1 • q.2).1 j * (-y i * (X i j).fst)) -
      ((1 - y i * p₀.2) + ∑ j : Fin n, p₀.1 j * (-y i * (X i j).fst)) =
      q.1 * ((∑ j : Fin n, q.2.1 j * (-y i * (X i j).fst)) + (-y i * q.2.2)) := by
    rw [hb_eq]; linarith [hsum_diff]
  rw [hdiff, inv_mul_cancel_left₀ htne]

/-! ### KKT stationarity simplification, direct sufficiency, and classifier soundness -/

private lemma mem_add_iff_exists (a b : NonemptyInterval ℝ) (x : ℝ) :
    x ∈ a + b ↔ ∃ u ∈ a, ∃ v ∈ b, u + v = x := by
  constructor
  · intro hx
    have hfst : a.fst + b.fst ≤ x := hx.1
    have hsnd : x ≤ a.snd + b.snd := hx.2
    let u : ℝ := min a.snd (x - b.fst)
    refine ⟨u, ⟨le_min a.fst_le_snd (by linarith), min_le_left _ _⟩, x - u, ⟨?_, ?_⟩, by ring⟩
    · linarith [min_le_right a.snd (x - b.fst)]
    · rcases le_total a.snd (x - b.fst) with h | h
      · linarith [min_eq_left h]
      · linarith [min_eq_right h, b.fst_le_snd]
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨add_le_add hu.1 hv.1, add_le_add hu.2 hv.2⟩

private lemma mem_sum_iff_exists {ι : Type*} (s : Finset ι) (A : ι → NonemptyInterval ℝ) (x : ℝ) :
    x ∈ ∑ i ∈ s, A i ↔ ∃ ξ : ι → ℝ, (∀ i ∈ s, ξ i ∈ A i) ∧ ∑ i ∈ s, ξ i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff]
    refine ⟨fun hx ↦ ⟨fun _ ↦ 0, fun _ ↦ trivial, ?_⟩, fun ⟨_, _, h⟩ ↦ ?_⟩
    · have h1 : 0 ≤ x := hx.1
      have h2 : x ≤ 0 := hx.2
      linarith
    · subst h; exact ⟨le_rfl, le_rfl⟩
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, mem_add_iff_exists]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨ξ, hξ_mem, rfl⟩ := (ih v).mp hv
      refine ⟨fun i ↦ if i = a then u else ξ i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · simpa using hu
        · have hia : i ≠ a := fun h ↦ hat (h ▸ hit)
          simpa [hia] using hξ_mem i hit
      · rw [Finset.sum_insert hat]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun i hit ↦ ?_
        have hia : i ≠ a := fun h ↦ hat (h ▸ hit)
        simp [hia]
    · rintro ⟨ξ, hξ_mem, rfl⟩
      rw [Finset.sum_insert hat]
      refine ⟨ξ a, hξ_mem a (Finset.mem_insert_self a t), ∑ i ∈ t, ξ i, ?_, rfl⟩
      exact (ih _).mpr ⟨ξ, fun i hit ↦ hξ_mem i (Finset.mem_insert_of_mem hit), rfl⟩

/-- Equivalence between the directional KKT stationarity condition
`∀ d_w d_b, 0 ∈ pure ⟪w₀, d_w⟫_ℝ + ∑ i, u i • (∑ j, d_w j • ((-y i) • X i j) + pure (-y i * d_b))`
and the decoupled coordinatewise inclusion `∀ j, 0 ∈ pure (w₀ j) + ∑ i, (-u i * y i) • X i j`
together with `∑ i, u i * y i = 0`. -/
theorem svm_kkt_stationarity_iff {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y u : Fin m → ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ (d_w : EuclideanSpace ℝ (Fin n)) (d_b : ℝ),
      (0 : ℝ) ∈ NonemptyInterval.pure (@inner ℝ _ _ w₀ d_w) +
        ∑ i : Fin m,
          u i • (∑ j : Fin n, d_w j • ((-y i) • X i j) + NonemptyInterval.pure (-y i * d_b))) ↔
    (∀ j : Fin n, (0 : ℝ) ∈ NonemptyInterval.pure (w₀ j) + ∑ i : Fin m, (-u i * y i) • X i j) ∧
      ∑ i : Fin m, u i * y i = 0 := by
  constructor
  · intro H
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := H (EuclideanSpace.single j 1) 0
      have hinner : @inner ℝ _ _ w₀ (EuclideanSpace.single j (1 : ℝ)) = w₀ j := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hinner] at hj
      convert hj using 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsingle : (∑ k : Fin n,
          (EuclideanSpace.single j (1 : ℝ)) k • ((-y i) • X i k)) = (-y i) • X i j := by
        rw [Finset.sum_eq_single j]
        · simp [EuclideanSpace.single, one_smul]
        · intro k _ hkj; simp [EuclideanSpace.single, hkj]
        · intro hjmem; exact absurd (Finset.mem_univ j) hjmem
      have hp0 : NonemptyInterval.pure (-y i * (0 : ℝ)) = 0 := by ext <;> simp
      rw [hsingle, hp0, add_zero, ← mul_smul_real]
      congr 1; ring
    · have hb := H 0 1
      have h0 : @inner ℝ _ _ w₀ (0 : EuclideanSpace ℝ (Fin n)) = 0 := inner_zero_right w₀
      have hsum : (∑ i : Fin m,
          u i • (∑ j : Fin n, (0 : EuclideanSpace ℝ (Fin n)) j • ((-y i) • X i j) +
            NonemptyInterval.pure (-y i * (1 : ℝ)))) =
          NonemptyInterval.pure (-(∑ i : Fin m, u i * y i)) := by
        calc _ = ∑ i : Fin m, NonemptyInterval.pure (-(u i * y i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [PiLp.zero_apply, NonemptyInterval.zero_smul, Finset.sum_const_zero,
                zero_add, mul_one, NonemptyInterval.smul_pure]
              congr 1; ring
          _ = NonemptyInterval.pure (-(∑ i : Fin m, u i * y i)) := by
              rw [sum_pure_eq, Finset.sum_neg_distrib]
      have hp0 : (NonemptyInterval.pure (0 : ℝ) : NonemptyInterval ℝ) = 0 := rfl
      rw [h0, hp0, zero_add, hsum] at hb
      have hb1 : -(∑ i : Fin m, u i * y i) ≤ 0 := hb.1
      have hb2 : 0 ≤ -(∑ i : Fin m, u i * y i) := hb.2
      linarith
  · rintro ⟨hw, hb⟩ d_w d_b
    have hex : ∀ j : Fin n, ∃ ξ : Fin m → ℝ,
        (∀ i : Fin m, ξ i ∈ (-y i) • X i j) ∧ ∑ i : Fin m, u i * ξ i = -w₀ j := by
      intro j
      obtain ⟨wval, hwval, s, hs, hws⟩ := (mem_add_iff_exists _ _ 0).mp (hw j)
      have hw_eq : wval = w₀ j := le_antisymm hwval.2 hwval.1
      have hs_eq : s = -w₀ j := by linarith
      rw [hs_eq] at hs
      obtain ⟨η, hη_mem, hη_sum⟩ := (mem_sum_iff_exists Finset.univ _ (-w₀ j)).mp hs
      have hξ : ∀ i : Fin m, ∃ z ∈ (-y i) • X i j, u i * z = η i := by
        intro i
        have hi := hη_mem i (Finset.mem_univ i)
        have hmul : (-u i * y i) • X i j = u i • ((-y i) • X i j) := by
          rw [← mul_smul_real]; congr 1; ring
        rwa [hmul, mem_smul_iff] at hi
      choose ξ hξ_in hξ_mul using hξ
      exact ⟨ξ, hξ_in, by simpa [hξ_mul] using hη_sum⟩
    choose ξ hξ_mem hξ_sum using hex
    refine (mem_add_iff_exists _ _ 0).mpr ⟨@inner ℝ _ _ w₀ d_w, ⟨le_rfl, le_rfl⟩,
      -@inner ℝ _ _ w₀ d_w, ?_, add_neg_cancel _⟩
    refine (mem_sum_iff_exists Finset.univ _ _).mpr
      ⟨fun i ↦ u i * ((∑ j : Fin n, d_w j * ξ j i) + (-y i * d_b)), ?_, ?_⟩
    · intro i _
      refine smul_mem_smul ?_
      refine (mem_add_iff_exists _ _ _).mpr ⟨∑ j : Fin n, d_w j * ξ j i, ?_,
        -y i * d_b, ⟨le_rfl, le_rfl⟩, rfl⟩
      exact (mem_sum_iff_exists Finset.univ _ _).mpr
        ⟨fun j ↦ d_w j * ξ j i, fun j _ ↦ smul_mem_smul (hξ_mem j i), rfl⟩
    · have hinner : @inner ℝ _ _ w₀ d_w = ∑ j : Fin n, d_w j * w₀ j := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
      calc ∑ i : Fin m, u i * ((∑ j : Fin n, d_w j * ξ j i) + (-y i * d_b))
          = (∑ i : Fin m, ∑ j : Fin n, d_w j * (u i * ξ j i)) -
              d_b * (∑ i : Fin m, u i * y i) := by
              simp only [mul_add, Finset.sum_add_distrib]
              have h1 : (∑ i : Fin m, u i * ∑ j : Fin n, d_w j * ξ j i) =
                  ∑ i : Fin m, ∑ j : Fin n, d_w j * (u i * ξ j i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              have h2 : (∑ i : Fin m, u i * (-y i * d_b)) =
                  -(d_b * ∑ i : Fin m, u i * y i) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [h1, h2, sub_eq_add_neg]
        _ = (∑ j : Fin n, d_w j * ∑ i : Fin m, u i * ξ j i) - d_b * 0 := by
              rw [Finset.sum_comm, hb]; congr 1
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = -@inner ℝ _ _ w₀ d_w := by
              rw [mul_zero, sub_zero, hinner, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hξ_sum j, mul_neg]

/-- Direct convex KKT sufficiency for the interval-valued SVM: for any interval dataset `X` and
labels `y`, any feasible `(w₀, b₀)` admitting nonnegative multipliers `u` that satisfy
`∀ j, 0 ∈ pure (w₀ j) + ∑ i, (-u i * y i) • X i j`, `∑ i, u i * y i = 0`, and
`∀ i, u i • svmConstraint X y i (w₀, b₀) = 0` is a global efficient solution of the interval SVM
IOP. -/
theorem svm_efficient_of_kkt_equations {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y u : Fin m → ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ)
    (hFeas : (w₀, b₀) ∈ iopFeasibleSet univ (svmConstraint X y))
    (hu : ∀ i : Fin m, 0 ≤ u i)
    (hw : ∀ j : Fin n, (0 : ℝ) ∈ NonemptyInterval.pure (w₀ j) + ∑ i : Fin m, (-u i * y i) • X i j)
    (hb : ∑ i : Fin m, u i * y i = 0)
    (hComp : ∀ i : Fin m, u i • svmConstraint X y i (w₀, b₀) = 0) :
    IsEfficientOn svmObjective (iopFeasibleSet univ (svmConstraint X y)) (w₀, b₀) := by
  have hex : ∀ j : Fin n, ∃ ξ : Fin m → ℝ,
      (∀ i : Fin m, ξ i ∈ (-y i) • X i j) ∧ ∑ i : Fin m, u i * ξ i = -w₀ j := by
    intro j
    obtain ⟨wval, hwval, s, hs, hws⟩ := (mem_add_iff_exists _ _ 0).mp (hw j)
    have hw_eq : wval = w₀ j := le_antisymm hwval.2 hwval.1
    have hs_eq : s = -w₀ j := by linarith
    rw [hs_eq] at hs
    obtain ⟨η, hη_mem, hη_sum⟩ := (mem_sum_iff_exists Finset.univ _ (-w₀ j)).mp hs
    have hξ : ∀ i : Fin m, ∃ z ∈ (-y i) • X i j, u i * z = η i := by
      intro i
      have hi := hη_mem i (Finset.mem_univ i)
      have hmul : (-u i * y i) • X i j = u i • ((-y i) • X i j) := by
        rw [← mul_smul_real]; congr 1; ring
      rwa [hmul, mem_smul_iff] at hi
    choose ξ hξ_in hξ_mul using hξ
    exact ⟨ξ, hξ_in, by simpa [hξ_mul] using hη_sum⟩
  choose ξ hξ_mem hξ_sum using hex
  have hsel_mem : ∀ (p : EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin m),
      (1 - y i * p.2) + ∑ j : Fin n, p.1 j * ξ j i ∈ svmConstraint X y i p := by
    intro p i; rw [svmConstraint_eq]
    refine (mem_add_iff_exists _ _ _).mpr ⟨1 - y i * p.2, ⟨le_rfl, le_rfl⟩,
      ∑ j : Fin n, p.1 j * ξ j i, ?_, rfl⟩
    exact (mem_sum_iff_exists Finset.univ _ _).mpr
      ⟨fun j ↦ p.1 j * ξ j i, fun j _ ↦ smul_mem_smul (hξ_mem j i), rfl⟩
  rw [isEfficientOn_def]
  refine ⟨hFeas, fun p hp ↦ ?_⟩
  have hp' := (mem_iopFeasibleSet_iff _ _ _).mp hp
  have hact0 : ∀ i : Fin m,
      u i * ((1 - y i * b₀) + ∑ j : Fin n, w₀ j * ξ j i) = 0 := by
    intro i
    have hm := smul_mem_smul (c := u i) (hsel_mem (w₀, b₀) i)
    rw [hComp i] at hm
    exact le_antisymm hm.2 hm.1
  have hfeas_le : ∀ i : Fin m,
      u i * ((1 - y i * p.2) + ∑ j : Fin n, p.1 j * ξ j i) ≤ 0 := by
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos (hu i) ((hsel_mem p i).2.trans (hp'.2 i).2)
  have hdiff_le : ∀ i : Fin m,
      u i * ((∑ j : Fin n, (p.1 j - w₀ j) * ξ j i) - y i * (p.2 - b₀)) ≤ 0 := by
    intro i
    have hid : u i * ((∑ j : Fin n, (p.1 j - w₀ j) * ξ j i) - y i * (p.2 - b₀)) =
        u i * ((1 - y i * p.2) + ∑ j : Fin n, p.1 j * ξ j i) -
        u i * ((1 - y i * b₀) + ∑ j : Fin n, w₀ j * ξ j i) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    linarith [hact0 i, hfeas_le i]
  have hsum_nonpos :
      ∑ i : Fin m, u i * ((∑ j : Fin n, (p.1 j - w₀ j) * ξ j i) - y i * (p.2 - b₀)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hdiff_le i
  have hinner_ge : 0 ≤ @inner ℝ _ _ w₀ (p.1 - w₀) := by
    have hinner : @inner ℝ _ _ w₀ (p.1 - w₀) = ∑ j : Fin n, (p.1 j - w₀ j) * w₀ j := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hcalc :
        ∑ i : Fin m, u i * ((∑ j : Fin n, (p.1 j - w₀ j) * ξ j i) - y i * (p.2 - b₀)) =
          -@inner ℝ _ _ w₀ (p.1 - w₀) := by
      calc _ = (∑ i : Fin m, ∑ j : Fin n, (p.1 j - w₀ j) * (u i * ξ j i)) -
                (p.2 - b₀) * ∑ i : Fin m, u i * y i := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
              · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ j : Fin n, (p.1 j - w₀ j) * ∑ i : Fin m, u i * ξ j i) - (p.2 - b₀) * 0 := by
              rw [Finset.sum_comm, hb]; congr 1
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = -@inner ℝ _ _ w₀ (p.1 - w₀) := by
              rw [mul_zero, sub_zero, hinner, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hξ_sum j, mul_neg]
    linarith
  have hnorm_ge : ‖w₀‖ ^ 2 ≤ ‖p.1‖ ^ 2 := by
    have hdecomp : p.1 = w₀ + (p.1 - w₀) := (add_sub_cancel w₀ p.1).symm
    have hsq : ‖p.1‖ ^ 2 = ‖w₀‖ ^ 2 + 2 * @inner ℝ _ _ w₀ (p.1 - w₀) + ‖p.1 - w₀‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      exact norm_add_sq_real w₀ (p.1 - w₀)
    nlinarith [sq_nonneg ‖p.1 - w₀‖]
  rw [svmObjective_apply, svmObjective_apply, compStrictLe_pure_iff]
  linarith

/-- Whenever `0 < u i` and `u i • svmConstraint X y i (w, b) = 0`, the `i`-th margin constraint is
active with `svmConstraint X y i (w, b) = 0`. -/
theorem svmConstraint_eq_zero_of_pos_mul {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y u : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) {i : Fin m}
    (hui : 0 < u i) (hComp : u i • svmConstraint X y i (w, b) = 0) :
    svmConstraint X y i (w, b) = 0 := by
  have hinv := congrArg (fun a : NonemptyInterval ℝ ↦ (u i)⁻¹ • a) hComp
  rwa [← mul_smul_real, inv_mul_cancel₀ hui.ne', one_smul, NonemptyInterval.smul_zero] at hinv

/-- Every bias `b₀` satisfying complementarity `∀ i, u i • svmConstraint X y i (w₀, b₀) = 0`
belongs to the candidate bias set `svmBiasSet X y u w₀`. -/
theorem mem_svmBiasSet_of_complementarity {m n : ℕ} (X : Fin m → Fin n → NonemptyInterval ℝ)
    (y u : Fin m → ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ)
    (hComp : ∀ i : Fin m, u i • svmConstraint X y i (w₀, b₀) = 0) :
    b₀ ∈ svmBiasSet X y u w₀ := by
  rw [mem_svmBiasSet_iff]
  exact fun i hui ↦ svmConstraint_eq_zero_of_pos_mul X y u w₀ b₀ hui (hComp i)

/-- Every feasible hyperplane `(w, b)` of the interval SVM correctly classifies every interval
training point `(X i, y i)` with binary label `y i ∈ {1, -1}`. -/
theorem svmSignClassifier_eq_label_of_feasible {m n : ℕ}
    (X : Fin m → Fin n → NonemptyInterval ℝ) (y : Fin m → ℝ)
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hFeas : (w, b) ∈ iopFeasibleSet univ (svmConstraint X y))
    {i : Fin m} (hy : y i = 1 ∨ y i = -1) :
    svmSignClassifier w b (X i) = y i := by
  have hi : compLe (svmConstraint X y i (w, b)) 0 :=
    ((mem_iopFeasibleSet_iff _ _ _).mp hFeas).2 i
  rw [svmConstraint_apply, ← svmIntervalScore_apply, ← compLe_iff_markovSub_compLe_zero] at hi
  dsimp only at hi
  rw [svmSignClassifier_def]
  rcases hy with hy1 | hyn1
  · rw [hy1, one_smul] at hi
    have h1 : 1 ≤ (svmIntervalScore w b (X i)).fst := hi.1
    have hpos : 0 < (svmIntervalScore w b (X i)).fst := by linarith
    split_ifs
    exact hy1.symm
  · rw [hyn1, NonemptyInterval.neg_one_smul] at hi
    have hsnd_neg : (svmIntervalScore w b (X i)).snd < 0 := by
      have h1 : 1 ≤ -(svmIntervalScore w b (X i)).snd := hi.1
      linarith
    have hle := (svmIntervalScore w b (X i)).fst_le_snd
    have hn1 : ¬ 0 < (svmIntervalScore w b (X i)).fst := by linarith
    simp only [hn1, hsnd_neg, ↓reduceIte, hyn1]

/-- Concrete 1D two-class non-degenerate interval SVM benchmark (`X_0 = [1, 2], y_0 = 1` and
`X_1 = [-2, -1], y_1 = -1`): `(w₀, b₀) = (e₀, 0)` with multipliers `u = (1/2, 1/2)` is globally
efficient, separates both interval samples, and satisfies the upper-active KKT system with
`0 ∈ u_i • G_i(w₀, b₀)`, whereas no feasible pair `(w, b)` and `u ≥ 0` satisfies both coordinate
stationarity and exact equality `u_i • G_i(w, b) = 0`. -/
theorem exists_nondegenerate_interval_svm_solution :
    let X : Fin 2 → Fin 1 → NonemptyInterval ℝ :=
      ![fun _ ↦ ⟨(1, 2), by norm_num⟩, fun _ ↦ ⟨(-2, -1), by norm_num⟩]
    let y : Fin 2 → ℝ := ![1, -1]
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsEfficientOn svmObjective (iopFeasibleSet univ (svmConstraint X y)) (w₀, 0) ∧
    (∀ i : Fin 2, svmSignClassifier w₀ 0 (X i) = y i) ∧
    (∀ j : Fin 1,
      (0 : ℝ) ∈ NonemptyInterval.pure (w₀ j) + ∑ i : Fin 2, (-u i * y i) • X i j) ∧
    (∑ i : Fin 2, u i * y i = 0) ∧
    (∀ i : Fin 2, (0 : ℝ) ∈ u i • svmConstraint X y i (w₀, 0)) ∧
    ¬ ∃ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (u' : Fin 2 → ℝ),
      (w, b) ∈ iopFeasibleSet univ (svmConstraint X y) ∧
      (∀ i, 0 ≤ u' i) ∧
      (∀ j : Fin 1,
        (0 : ℝ) ∈ NonemptyInterval.pure (w j) + ∑ i : Fin 2, (-u' i * y i) • X i j) ∧
      (∀ i : Fin 2, u' i • svmConstraint X y i (w, b) = 0) := by
  intro X y w₀ u
  let Cneg : NonemptyInterval ℝ := ⟨(-2, -1), by norm_num⟩
  have hyX0 : (-y 0) • X 0 0 = Cneg := by
    have hy0 : -y 0 = -1 := by simp [y]
    rw [hy0, smul_of_nonpos (by norm_num)]; ext <;> simp [X, Cneg]
  have hyX1 : (-y 1) • X 1 0 = Cneg := by
    have hy1 : -y 1 = 1 := by simp [y]
    rw [hy1, one_smul]; rfl
  have hw0_val : w₀ 0 = 1 := by simp [w₀, EuclideanSpace.single]
  have hFeas0 : (w₀, (0 : ℝ)) ∈ iopFeasibleSet univ (svmConstraint X y) := by
    rw [mem_iopFeasibleSet_iff]
    refine ⟨trivial, fun i ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [svmConstraint_eq, Fin.sum_univ_one, hyX0, hw0_val, one_smul]
      simp [y, Cneg, compLe_def]
    · rw [svmConstraint_eq, Fin.sum_univ_one, hyX1, hw0_val, one_smul]
      simp [y, Cneg, compLe_def]
  have hw_ge_one : ∀ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
      (w, b) ∈ iopFeasibleSet univ (svmConstraint X y) → 1 ≤ w 0 := by
    intro w b hfeas
    rw [mem_iopFeasibleSet_iff] at hfeas
    have h0 := (hfeas.2 0).2
    have h1 := (hfeas.2 1).2
    rw [svmConstraint_eq, Fin.sum_univ_one, hyX0, snd_add] at h0
    rw [svmConstraint_eq, Fin.sum_univ_one, hyX1, snd_add] at h1
    have h0' : (1 - 1 * b) + (w 0 • Cneg).snd ≤ 0 := h0
    have h1' : (1 - (-1) * b) + (w 0 • Cneg).snd ≤ 0 := h1
    rcases le_total 0 (w 0) with hw_nn | hw_np
    · rw [smul_of_nonneg hw_nn] at h0' h1'
      change (1 - 1 * b) + w 0 * (-1) ≤ 0 at h0'
      change (1 - (-1) * b) + w 0 * (-1) ≤ 0 at h1'
      linarith
    · rw [smul_of_nonpos hw_np] at h0' h1'
      change (1 - 1 * b) + w 0 * (-2) ≤ 0 at h0'
      change (1 - (-1) * b) + w 0 * (-2) ≤ 0 at h1'
      linarith
  have hEff : IsEfficientOn svmObjective (iopFeasibleSet univ (svmConstraint X y)) (w₀, 0) := by
    rw [isEfficientOn_def]
    refine ⟨hFeas0, fun p hp ↦ ?_⟩
    have hw1 : 1 ≤ p.1 0 := hw_ge_one p.1 p.2 hp
    have hnorm_p : ‖p.1‖ ^ 2 = (p.1 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hnorm_w0 : ‖w₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hw0_val]; norm_num
    rw [svmObjective_apply, svmObjective_apply, compStrictLe_pure_iff, hnorm_p, hnorm_w0]
    nlinarith
  refine ⟨hEff, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine svmSignClassifier_eq_label_of_feasible X y hFeas0 ?_
    fin_cases i <;> simp [y]
  · intro j
    fin_cases j
    simp only [Fin.zero_eta]
    rw [Fin.sum_univ_two, hw0_val]
    have h0 : (-u 0 * y 0) • X 0 0 = ⟨(-1, -1 / 2), by norm_num⟩ := by
      have hc : -u 0 * y 0 = -1 / 2 := by simp [u, y]; ring
      rw [hc, smul_of_nonpos (by norm_num)]; ext <;> simp [X]
    have h1 : (-u 1 * y 1) • X 1 0 = ⟨(-1, -1 / 2), by norm_num⟩ := by
      have hc : -u 1 * y 1 = 1 / 2 := by simp [u, y]
      rw [hc, smul_of_nonneg (by norm_num)]; ext <;> simp [X]; norm_num
    rw [h0, h1]
    refine ⟨?_, ?_⟩
    · change 1 + (-1 + -1) ≤ (0 : ℝ); norm_num
    · change (0 : ℝ) ≤ 1 + (-1 / 2 + -1 / 2); norm_num
  · rw [Fin.sum_univ_two]; simp [u, y]
  · intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [svmConstraint_eq, Fin.sum_univ_one, hyX0, hw0_val, one_smul]
      have hu0 : u 0 = 1 / 2 := rfl
      rw [hu0, smul_of_nonneg (by norm_num)]; simp [y, Cneg]; norm_num
    · rw [svmConstraint_eq, Fin.sum_univ_one, hyX1, hw0_val, one_smul]
      have hu1 : u 1 = 1 / 2 := rfl
      rw [hu1, smul_of_nonneg (by norm_num)]; simp [y, Cneg]; norm_num
  · rintro ⟨w, b, u', hfeas, hu', hstat, hcomp⟩
    have hw1 : 1 ≤ w 0 := hw_ge_one w b hfeas
    have hu'_zero : ∀ i : Fin 2, u' i = 0 := by
      intro i
      fin_cases i <;> dsimp only
      · by_contra hne
        have hpos : 0 < u' 0 := lt_of_le_of_ne (hu' 0) (Ne.symm hne)
        have hGi := svmConstraint_eq_zero_of_pos_mul X y u' w b hpos (hcomp 0)
        have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) hGi
        have hsnd := congrArg (fun a : NonemptyInterval ℝ ↦ a.snd) hGi
        rw [svmConstraint_eq, Fin.sum_univ_one, hyX0, smul_of_nonneg (by linarith)] at hfst hsnd
        change (1 - 1 * b) + w 0 * (-2) = 0 at hfst
        change (1 - 1 * b) + w 0 * (-1) = 0 at hsnd
        linarith
      · by_contra hne
        have hpos : 0 < u' 1 := lt_of_le_of_ne (hu' 1) (Ne.symm hne)
        have hGi := svmConstraint_eq_zero_of_pos_mul X y u' w b hpos (hcomp 1)
        have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) hGi
        have hsnd := congrArg (fun a : NonemptyInterval ℝ ↦ a.snd) hGi
        rw [svmConstraint_eq, Fin.sum_univ_one, hyX1, smul_of_nonneg (by linarith)] at hfst hsnd
        change (1 - (-1) * b) + w 0 * (-2) = 0 at hfst
        change (1 - (-1) * b) + w 0 * (-1) = 0 at hsnd
        linarith
    have hs := hstat 0
    rw [Fin.sum_univ_two, hu'_zero 0, hu'_zero 1] at hs
    simp only [neg_zero, zero_mul, NonemptyInterval.zero_smul, add_zero] at hs
    have hw_le : w 0 ≤ 0 := hs.1
    linarith

/-- Relaxing exact interval complementarity `u i • svmConstraint X y i (w₀, b₀) = 0` in the SVM KKT
system to upper-endpoint complementarity
`u i * (svmConstraint X y i (w₀, b₀)).snd = 0` (equivalently
`0 ∈ u i • svmConstraint X y i (w₀, b₀)` for feasible points) is not sufficient for global
efficiency in general (`m = 2, n = 2`). -/
theorem erratum_svm_upper_complementarity_not_sufficient :
    ∃ (X : Fin 2 → Fin 2 → NonemptyInterval ℝ) (y u : Fin 2 → ℝ)
      (w₀ : EuclideanSpace ℝ (Fin 2)) (b₀ : ℝ),
      (∀ i : Fin 2, y i = 1 ∨ y i = -1) ∧
      (w₀, b₀) ∈ iopFeasibleSet univ (svmConstraint X y) ∧
      (∀ i : Fin 2, 0 ≤ u i) ∧
      (∀ j : Fin 2, (0 : ℝ) ∈ NonemptyInterval.pure (w₀ j) + ∑ i : Fin 2, (-u i * y i) • X i j) ∧
      ∑ i : Fin 2, u i * y i = 0 ∧
      (∀ i : Fin 2, u i * (svmConstraint X y i (w₀, b₀)).snd = 0) ∧
      (∀ i : Fin 2, (0 : ℝ) ∈ u i • svmConstraint X y i (w₀, b₀)) ∧
      ¬ IsEfficientOn svmObjective (iopFeasibleSet univ (svmConstraint X y)) (w₀, b₀) := by
  let Ipos : NonemptyInterval ℝ := ⟨(0, 10), by norm_num⟩
  let Ineg : NonemptyInterval ℝ := ⟨(-10, 0), by norm_num⟩
  let X : Fin 2 → Fin 2 → NonemptyInterval ℝ := fun i j ↦
    if i = 0 then (if j = 0 then NonemptyInterval.pure 1 else Ipos)
    else (if j = 0 then NonemptyInterval.pure (-1) else Ineg)
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let w₀ : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have hyX0 : ∀ i : Fin 2, (-y i) • X i 0 = NonemptyInterval.pure (-1) := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, y, X, ↓reduceIte]
      rw [smul_of_nonpos (by norm_num)]; ext <;> norm_num
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, ↓reduceIte, y, X]
      norm_num
  have hyX1 : ∀ i : Fin 2, (-y i) • X i 1 = Ineg := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.one_eq_zero_iff, ↓reduceIte, y, X]
      rw [smul_of_nonpos (by norm_num)]; ext <;> simp [Ipos, Ineg]
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, y, X]
      norm_num
  have hw00 : w₀ 0 = 1 := by simp [w₀, e₀, e₁, EuclideanSpace.single]
  have hw01 : w₀ 1 = 1 := by simp [w₀, e₀, e₁, EuclideanSpace.single]
  have hG_w0 : ∀ i : Fin 2, svmConstraint X y i (w₀, 0) = Ineg := by
    intro i
    rw [svmConstraint_eq, Fin.sum_univ_two, hyX0 i, hyX1 i, hw00, hw01, one_smul, one_smul]
    ext <;> simp [Ineg]
  have hFeas0 : (w₀, (0 : ℝ)) ∈ iopFeasibleSet univ (svmConstraint X y) := by
    rw [mem_iopFeasibleSet_iff]
    refine ⟨trivial, fun i ↦ ?_⟩
    rw [hG_w0 i, compLe_def]; simp [Ineg]
  refine ⟨X, y, u, w₀, 0, ?_, hFeas0, fun _ ↦ by norm_num [u], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [y]
  · intro j
    fin_cases j
    · simp only [Fin.zero_eta]
      rw [Fin.sum_univ_two, hw00]
      have h0 : (-u 0 * y 0) • X 0 0 = NonemptyInterval.pure (-1 / 2) := by
        have hc : -u 0 * y 0 = -1 / 2 := by simp [u, y]; ring
        rw [hc]; simp only [X, ↓reduceIte, NonemptyInterval.smul_pure, mul_one]
      have h1 : (-u 1 * y 1) • X 1 0 = NonemptyInterval.pure (-1 / 2) := by
        have hc : -u 1 * y 1 = 1 / 2 := by simp [u, y]
        rw [hc, smul_of_nonneg (by norm_num)]; ext <;> simp [X] <;> norm_num
      rw [h0, h1]
      refine ⟨?_, ?_⟩
      · change 1 + (-1 / 2 + -1 / 2) ≤ (0 : ℝ); norm_num
      · change (0 : ℝ) ≤ 1 + (-1 / 2 + -1 / 2); norm_num
    · simp only [Fin.mk_one]
      rw [Fin.sum_univ_two, hw01]
      have h0 : (-u 0 * y 0) • X 0 1 = ⟨(-5, 0), by norm_num⟩ := by
        have hc : -u 0 * y 0 = -1 / 2 := by simp [u, y]; ring
        rw [hc, smul_of_nonpos (by norm_num)]
        ext <;> simp [X, Ipos]; norm_num
      have h1 : (-u 1 * y 1) • X 1 1 = ⟨(-5, 0), by norm_num⟩ := by
        have hc : -u 1 * y 1 = 1 / 2 := by simp [u, y]
        rw [hc, smul_of_nonneg (by norm_num)]
        ext <;> simp [X, Ineg]; norm_num
      rw [h0, h1]
      refine ⟨?_, ?_⟩
      · change 1 + (-5 + -5) ≤ (0 : ℝ); norm_num
      · change (0 : ℝ) ≤ 1 + (0 + 0); norm_num
  · rw [Fin.sum_univ_two]; simp [u, y]
  · intro i; rw [hG_w0 i]; simp [Ineg]
  · intro i
    rw [hG_w0 i]
    have hu_nn : (0 : ℝ) ≤ u i := by norm_num [u]
    rw [smul_of_nonneg hu_nn]
    refine ⟨?_, ?_⟩ <;> simp [u, Ineg]
  · intro hEff
    rw [isEfficientOn_def] at hEff
    have he00 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
    have he01 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
    have hFeas1 : (e₀, (0 : ℝ)) ∈ iopFeasibleSet univ (svmConstraint X y) := by
      rw [mem_iopFeasibleSet_iff]
      refine ⟨trivial, fun i ↦ ?_⟩
      rw [svmConstraint_eq, Fin.sum_univ_two, hyX0 i, hyX1 i, he00, he01, one_smul,
        NonemptyInterval.zero_smul]
      rw [compLe_def]; simp
    have hnorm_e0 : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, he00, he01]; norm_num
    have hnorm_w0 : ‖w₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hw00, hw01]; norm_num
    refine hEff.2 (e₀, 0) hFeas1 ?_
    rw [svmObjective_apply, svmObjective_apply, compStrictLe_pure_iff, hnorm_e0, hnorm_w0]
    norm_num

end Papers.arxiv_2210_02852
