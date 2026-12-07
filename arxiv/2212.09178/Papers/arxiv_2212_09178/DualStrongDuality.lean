module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v6),
   https://arxiv.org/abs/2212.09178v6. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.DualNormAndConjugate

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Primal-Dual Equivalence and Strong Duality for Matrix SVR

Formalizes Proposition 4.8 of Anton Malandii and Stan Uryasev, *Support Vector Regression: Risk
Quadrangle Framework* (`arXiv:2212.09178v6`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.primalMatrixSVRObj_eq_mul_stochNuSVRObj`:
  equates the matrix primal SVR objective with `C` times `stochNuSVRObj` at `λ = C⁻¹` on the
  empirical sample measure.
* `Papers.arxiv_2212_09178.dualKernelSVRObj_le_primalMatrixSVRObj`:
  weak duality `d(μ) ≤ p(w, b)` for all dual feasible `μ ∈ dualSVRFeasibleSet l C α`.
* `Papers.arxiv_2212_09178.strongDuality_primalMatrixSVRObj`:
  strong duality (`d★ = p★`), primal-dual optimality, Lagrangian saddle point, and KKT weight
  recovery `w* = X̂ᵀ μ*` via Sion's minimax theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v6`):
* Section 4.5.
* Appendix A.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Matrix

section Proposition42AndStrongDuality

variable {l n : ℕ}

private lemma inner_toLp_row_eq_mulVec (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin l) :
    ⟪w, WithLp.toLp 2 (Xmat i)⟫ = Xmat.mulVec w.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.mulVec]

private lemma sum_mul_mulVec_eq_inner (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (μ : Fin l → ℝ) :
    ∑ i : Fin l, μ i * Xmat.mulVec w.ofLp i =
      ⟪w, WithLp.toLp 2 (Xmatᵀ.mulVec μ)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc
    ∑ i : Fin l, μ i * ∑ j : Fin n, Xmat i j * w.ofLp j
        = ∑ i : Fin l, ∑ j : Fin n, μ i * (Xmat i j * w.ofLp j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin l, μ i * (Xmat i j * w.ofLp j) := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin l, Xmat i j * μ i) * w.ofLp j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_sq_transpose_mulVec (Xmat : Matrix (Fin l) (Fin n) ℝ) (μ : Fin l → ℝ) :
    ‖WithLp.toLp 2 (Xmatᵀ.mulVec μ)‖ ^ 2 =
      ∑ i : Fin l, μ i * (Xmat * Xmatᵀ).mulVec μ i := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ j : Fin n, (∑ k : Fin l, Xmat k j * μ k) * (∑ i : Fin l, Xmat i j * μ i)
        = ∑ j : Fin n, ∑ i : Fin l, (∑ k : Fin l, Xmat k j * μ k) * (Xmat i j * μ i) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i : Fin l, ∑ j : Fin n, ∑ k : Fin l, μ i * ((Xmat i j * Xmat k j) * μ k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin l, ∑ k : Fin l, ∑ j : Fin n, μ i * ((Xmat i j * Xmat k j) * μ k) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin l, μ i * ∑ k : Fin l, (∑ j : Fin n, Xmat i j * Xmat k j) * μ k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma dualCVaRNorm_le_of_mem_dualSVRFeasibleSet [NeZero l] {C α : ℝ}
    (hα : α ∈ Set.Ico 0 1) {μ : Fin l → ℝ} (hμ : μ ∈ dualSVRFeasibleSet l C α) :
    dualCVaRNorm l α μ ≤ C * (1 - α) := by
  rw [mem_dualSVRFeasibleSet_iff] at hμ
  rw [dualCVaRNorm_eq_max]
  refine max_le hμ.1 ?_
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hl1α_nn : 0 ≤ (l : ℝ) * (1 - α) := mul_nonneg hl_pos.le (sub_nonneg.mpr hα.2.le)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin l ↦ |μ i|) ≤ C / (l : ℝ) :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hμ.2.1 i
  calc
    (l : ℝ) * (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin l ↦ |μ i|)
        ≤ (l : ℝ) * (1 - α) * (C / (l : ℝ)) := mul_le_mul_of_nonneg_left hsup hl1α_nn
    _ = C * (1 - α) := by field_simp [hl_pos.ne']

private noncomputable def svrLagrangian (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) (μ : Fin l → ℝ) : ℝ :=
  (∑ i : Fin l, μ i * (y i - Xmat.mulVec p.1.ofLp i - p.2)) + (1 / 2 : ℝ) * ‖p.1‖ ^ 2

private lemma lagrangian_eq_dualKernelSVRObj_add (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (y : Fin l → ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) {μ : Fin l → ℝ}
    (hsum : ∑ i : Fin l, μ i = 0) :
    svrLagrangian Xmat y (w, b) μ =
      dualKernelSVRObj (Xmat * Xmatᵀ) y μ +
        (1 / 2 : ℝ) * ‖w - WithLp.toLp 2 (Xmatᵀ.mulVec μ)‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Xmatᵀ.mulVec μ)
  have hsplit : ∑ i : Fin l, μ i * (y i - Xmat.mulVec w.ofLp i - b) =
      (∑ i : Fin l, μ i * y i) - (∑ i : Fin l, μ i * Xmat.mulVec w.ofLp i) -
        b * (∑ i : Fin l, μ i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  dsimp only [svrLagrangian]
  rw [hsplit, hsum, mul_zero, sub_zero, sum_mul_mulVec_eq_inner]
  have hsq : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real w u
  have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin l, μ i * (Xmat * Xmatᵀ).mulVec μ i :=
    norm_sq_transpose_mulVec Xmat μ
  rw [dualKernelSVRObj_apply, ← hu_sq]
  linarith

/-- **Primal equivalence with Section 2 stochastic `ν`-SVR**: for `C > 0` and `[NeZero l]`, the
matrix primal objective equals `C` times `stochNuSVRObj` at `λ = C⁻¹` on the empirical measure. -/
theorem primalMatrixSVRObj_eq_mul_stochNuSVRObj [NeZero l] {C : ℝ} (hC : 0 < C)
    (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    primalMatrixSVRObj Xmat y C α w b =
      C * stochNuSVRObj (empiricalSampleMeasure (fun i ↦ WithLp.toLp 2 (Xmat i)) y)
        Prod.fst Prod.snd α C⁻¹ w b := by
  let x : Fin l → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Xmat i)
  have _ : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (NeZero.pos l)
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ |p.2 - (⟪w, p.1⟫ + b)|
  have hf_meas : Measurable f := Continuous.measurable (by fun_prop)
  have hxy_meas : Measurable (fun i : Fin l ↦ (x i, y i)) := measurable_of_finite _
  have hmap : (empiricalSampleMeasure x y).map f =
      (uniformOn (Set.univ : Set (Fin l))).map
        (fun i : Fin l ↦ |y i - Xmat.mulVec w.ofLp i - b|) := by
    rw [empiricalSampleMeasure_def, ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      MeasureTheory.ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
      Measure.map_map hf_meas hxy_meas]
    congr 1
    ext i
    simp [f, x, inner_toLp_row_eq_mulVec, sub_sub]
  have hcvar : cvarNorm (empiricalSampleMeasure x y) α (linearResidual Prod.fst Prod.snd w b) =
      (1 - α) * empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) := by
    rw [cvarNorm_apply, empiricalScaledCVaRNorm_apply, rvExpectedShortfall_apply,
      rvExpectedShortfall_apply]
    have hfun : (fun ω : EuclideanSpace ℝ (Fin n) × ℝ ↦ |linearResidual Prod.fst Prod.snd w b ω|) =
        f := by
      ext p; simp [f]
    rw [hfun, hmap]
  rw [stochNuSVRObj_apply, hcvar, primalMatrixSVRObj_apply, mul_add, ← mul_assoc,
    ← mul_assoc (C : ℝ) (C⁻¹ / 2), mul_div_assoc', mul_inv_cancel₀ hC.ne', one_div]

/-- **Proposition 4.8 (Weak Duality)**: every dual feasible `μ ∈ dualSVRFeasibleSet l C α`
bounds the primal objective from below for all `(w, b)`. -/
theorem dualKernelSVRObj_le_primalMatrixSVRObj [NeZero l] {C α : ℝ}
    (hα : α ∈ Set.Ico 0 1) (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) {μ : Fin l → ℝ}
    (hμ : μ ∈ dualSVRFeasibleSet l C α) :
    dualKernelSVRObj (Xmat * Xmatᵀ) y μ ≤ primalMatrixSVRObj Xmat y C α w b := by
  have hsum : ∑ i : Fin l, μ i = 0 := (mem_dualSVRFeasibleSet_iff.mp hμ).2.2
  have hnorm : dualCVaRNorm l α μ ≤ C * (1 - α) :=
    dualCVaRNorm_le_of_mem_dualSVRFeasibleSet hα hμ
  let z : Fin l → ℝ := fun i ↦ y i - Xmat.mulVec w.ofLp i - b
  have hz_nn : 0 ≤ empiricalScaledCVaRNorm α z := empiricalScaledCVaRNorm_nonneg hα z
  have hlag : dualKernelSVRObj (Xmat * Xmatᵀ) y μ ≤ svrLagrangian Xmat y (w, b) μ := by
    rw [lagrangian_eq_dualKernelSVRObj_add Xmat y w b hsum]
    exact le_add_of_nonneg_right (by positivity)
  have hdot : ∑ i : Fin l, μ i * z i ≤ C * (1 - α) * empiricalScaledCVaRNorm α z := by
    calc
      ∑ i : Fin l, μ i * z i ≤ |∑ i : Fin l, μ i * z i| := le_abs_self _
      _ ≤ dualCVaRNorm l α μ * empiricalScaledCVaRNorm α z :=
        abs_sum_mul_le_dualCVaRNorm_mul_empiricalScaledCVaRNorm hα μ z
      _ ≤ C * (1 - α) * empiricalScaledCVaRNorm α z := mul_le_mul_of_nonneg_right hnorm hz_nn
  exact hlag.trans (by dsimp [svrLagrangian]; rw [primalMatrixSVRObj_apply]; linarith)

private lemma continuous_finset_sup' {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x; rw [Finset.sup'_cons]
    rw [heq]
    exact hfa.max hfs

private lemma continuous_dualCVaRNorm (l : ℕ) (α : ℝ) : Continuous (dualCVaRNorm l α) := by
  by_cases h : (Finset.univ : Finset (Fin l)).Nonempty
  · have heq : dualCVaRNorm l α = fun μ ↦
        max (∑ i : Fin l, |μ i|) ((l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |μ i|)) := by
      ext μ; simp [dualCVaRNorm_apply, h]
    rw [heq]
    have h1 : Continuous (fun μ : Fin l → ℝ ↦ ∑ i : Fin l, |μ i|) := by fun_prop
    have h2 : Continuous (fun μ : Fin l → ℝ ↦ Finset.univ.sup' h (fun i ↦ |μ i|)) :=
      continuous_finset_sup' Finset.univ h (fun i (μ : Fin l → ℝ) ↦ |μ i|) fun i _ ↦
        (continuous_apply i).abs
    exact h1.max (continuous_const.mul h2)
  · have heq : dualCVaRNorm l α = fun _ ↦ (0 : ℝ) := by ext μ; simp [dualCVaRNorm_apply, h]
    rw [heq]; exact continuous_const

private lemma convex_dualCVaRBall (l : ℕ) (C α : ℝ) :
    Convex ℝ {μ : Fin l → ℝ | dualCVaRNorm l α μ ≤ C * (1 - α)} := by
  intro μ hμ ν hν a b ha hb hab
  rw [Set.mem_ofPred_eq] at hμ hν ⊢
  calc
    dualCVaRNorm l α (a • μ + b • ν)
        ≤ dualCVaRNorm l α (a • μ) + dualCVaRNorm l α (b • ν) := dualCVaRNorm_add_le l α _ _
    _ = |a| * dualCVaRNorm l α μ + |b| * dualCVaRNorm l α ν := by
      rw [dualCVaRNorm_smul, dualCVaRNorm_smul]
    _ = a * dualCVaRNorm l α μ + b * dualCVaRNorm l α ν := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (C * (1 - α)) + b * (C * (1 - α)) :=
      add_le_add (mul_le_mul_of_nonneg_left hμ ha) (mul_le_mul_of_nonneg_left hν hb)
    _ = C * (1 - α) := by rw [← add_mul, hab, one_mul]

private lemma isCompact_dualCVaRBall [NeZero l] {C α : ℝ} (hC : 0 < C) (hα : α ∈ Set.Ico 0 1) :
    IsCompact {μ : Fin l → ℝ | dualCVaRNorm l α μ ≤ C * (1 - α)} := by
  have hclosed : IsClosed {μ : Fin l → ℝ | dualCVaRNorm l α μ ≤ C * (1 - α)} :=
    isClosed_Iic.preimage (continuous_dualCVaRNorm l α)
  have hκ_nn : 0 ≤ C * (1 - α) := mul_nonneg hC.le (sub_nonneg.mpr hα.2.le)
  have hsub : {μ : Fin l → ℝ | dualCVaRNorm l α μ ≤ C * (1 - α)} ⊆
      Metric.closedBall (0 : Fin l → ℝ) (C * (1 - α)) := by
    intro μ hμ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hκ_nn]
    intro i
    rw [Real.norm_eq_abs]
    calc
      |μ i| ≤ ∑ j : Fin l, |μ j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (μ j)) (Finset.mem_univ i)
      _ ≤ dualCVaRNorm l α μ := by rw [dualCVaRNorm_eq_max]; exact le_max_left _ _
      _ ≤ C * (1 - α) := hμ
  exact (isCompact_closedBall (0 : Fin l → ℝ) (C * (1 - α))).of_isClosed_subset hclosed hsub

private lemma empiricalScaledCVaRNorm_lipschitz [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (z₁ z₂ : Fin l → ℝ) :
    |empiricalScaledCVaRNorm α z₁ - empiricalScaledCVaRNorm α z₂| ≤ ‖z₁ - z₂‖ := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) := inferInstance
  have hle : ∀ u v : Fin l → ℝ,
      empiricalScaledCVaRNorm α u - empiricalScaledCVaRNorm α v ≤ ‖u - v‖ := by
    intro u v
    obtain ⟨Q, hQ, hQ_int⟩ :=
      (isGreatest_cvarDualMeasureSet (P := uniformOn (Set.univ : Set (Fin l)))
        (X := fun i : Fin l ↦ |u i|) Integrable.of_finite hα).1
    dsimp only at hQ_int
    have _ : IsProbabilityMeasure Q := (mem_cvarDualMeasureSet_iff.mp hQ).1
    have hQv : ∫ i : Fin l, |v i| ∂Q ≤ empiricalScaledCVaRNorm α v := by
      rw [empiricalScaledCVaRNorm_apply]
      exact integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet Integrable.of_finite hα hQ
    have hdiff : ∫ i : Fin l, |u i| ∂Q - ∫ i : Fin l, |v i| ∂Q ≤ ‖u - v‖ := by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      calc
        ∫ i : Fin l, (|u i| - |v i|) ∂Q ≤ ∫ _i : Fin l, ‖u - v‖ ∂Q := by
          refine integral_mono Integrable.of_finite (integrable_const _) fun i ↦ ?_
          calc
            |u i| - |v i| ≤ |u i - v i| := abs_sub_abs_le_abs_sub _ _
            _ = ‖(u - v) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
        _ = ‖u - v‖ := by rw [integral_const, probReal_univ, one_smul]
    rw [empiricalScaledCVaRNorm_apply, ← hQ_int]
    linarith
  exact abs_le.mpr ⟨by linarith [hle z₂ z₁, norm_sub_rev z₁ z₂], hle z₁ z₂⟩

private lemma continuous_primalMatrixSVRObj [NeZero l] {C α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      primalMatrixSVRObj Xmat y C α p.1 p.2) := by
  have hres : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fun i : Fin l ↦ y i - Xmat.mulVec p.1.ofLp i - p.2) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hnorm_cont : Continuous (empiricalScaledCVaRNorm (l := l) α) := by
    refine Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun z' hz' ↦ ?_⟩
    rw [Real.dist_eq]
    exact (empiricalScaledCVaRNorm_lipschitz hα z' z).trans_lt (by simpa [dist_eq_norm] using hz')
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      C * (1 - α) * empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec p.1.ofLp i - p.2)) :=
    continuous_const.mul (hnorm_cont.comp hres)
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) := by
    fun_prop
  simp_rw [primalMatrixSVRObj_apply]
  exact h1.add h2

private lemma exists_isMinOn_primalMatrixSVRObj [NeZero l] {C α : ℝ} (hC : 0 < C)
    (hα : α ∈ Set.Ico 0 1) (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) :
    ∃ (wStar : EuclideanSpace ℝ (Fin n)) (bStar : ℝ),
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ primalMatrixSVRObj Xmat y C α p.1 p.2)
        Set.univ (wStar, bStar) := by
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ primalMatrixSVRObj Xmat y C α p.1 p.2
  have hf_cont : Continuous f := continuous_primalMatrixSVRObj hα Xmat y
  let M₀ : ℝ := f (0, 0)
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | f p ≤ M₀}
  have hS_ne : S.Nonempty := ⟨(0, 0), show f (0, 0) ≤ M₀ from le_rfl⟩
  have hS_closed : IsClosed S := isClosed_Iic.preimage hf_cont
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hκ_pos : 0 < C * (1 - α) := mul_pos hC h1α_pos
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp [M₀, f]
    rw [primalMatrixSVRObj_apply]
    exact add_nonneg (mul_nonneg hκ_pos.le (empiricalScaledCVaRNorm_nonneg hα _)) (by positivity)
  let Rw : ℝ := Real.sqrt (2 * M₀)
  let Mx : ℝ := ∑ j : Fin n, |Xmat 0 j|
  let Rb : ℝ := |y 0| + Mx * Rw + (l : ℝ) * (M₀ / (C * (1 - α)))
  let R : ℝ := max Rw Rb
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ) R := by
    rintro ⟨w, b⟩ hwb
    change primalMatrixSVRObj Xmat y C α w b ≤ M₀ at hwb
    rw [primalMatrixSVRObj_apply] at hwb
    have hres_nn : 0 ≤ C * (1 - α) * empiricalScaledCVaRNorm α
        (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) :=
      mul_nonneg hκ_pos.le (empiricalScaledCVaRNorm_nonneg hα _)
    have hw_sq : ‖w‖ ^ 2 ≤ 2 * M₀ := by linarith
    have hw_le : ‖w‖ ≤ Rw := (Real.le_sqrt (norm_nonneg w) (by positivity)).mpr hw_sq
    have hcvar_le : empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) ≤
        M₀ / (C * (1 - α)) := by
      rw [le_div_iff₀' hκ_pos]
      have hw_sq_nn : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by positivity
      linarith
    have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) := inferInstance
    have havg : (l : ℝ)⁻¹ * ∑ i : Fin l, |y i - Xmat.mulVec w.ofLp i - b| ≤
        empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) := by
      have h_int :
          ∫ i : Fin l, |y i - Xmat.mulVec w.ofLp i - b| ∂uniformOn (Set.univ : Set (Fin l)) =
            (l : ℝ)⁻¹ * ∑ i : Fin l, |y i - Xmat.mulVec w.ofLp i - b| := by
        rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
      rw [← h_int, empiricalScaledCVaRNorm_apply]
      exact integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet Integrable.of_finite hα
        (uniformOn_mem_cvarDualMeasureSet hα)
    have hz0 : |y 0 - Xmat.mulVec w.ofLp 0 - b| ≤ (l : ℝ) * (M₀ / (C * (1 - α))) := by
      have hsingle : |y 0 - Xmat.mulVec w.ofLp 0 - b| ≤
          ∑ i : Fin l, |y i - Xmat.mulVec w.ofLp i - b| :=
        Finset.single_le_sum (f := fun i : Fin l ↦ |y i - Xmat.mulVec w.ofLp i - b|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (0 : Fin l))
      have hsum_le : ∑ i : Fin l, |y i - Xmat.mulVec w.ofLp i - b| ≤
          (l : ℝ) * empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) :=
        (inv_mul_le_iff₀ hl_pos).mp havg
      exact hsingle.trans (hsum_le.trans (mul_le_mul_of_nonneg_left hcvar_le hl_pos.le))
    have hXw0 : |Xmat.mulVec w.ofLp 0| ≤ Mx * Rw := by
      calc
        |Xmat.mulVec w.ofLp 0| = |∑ j : Fin n, Xmat 0 j * w.ofLp j| := rfl
        _ ≤ ∑ j : Fin n, |Xmat 0 j * w.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |Xmat 0 j| * |w.ofLp j| := by simp only [abs_mul]
        _ ≤ ∑ j : Fin n, |Xmat 0 j| * Rw := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (PiLp.norm_apply_le w j).trans hw_le
        _ = Mx * Rw := by rw [← Finset.sum_mul]
    have hb_le : |b| ≤ Rb := by
      have h1 : |b| = |y 0 - Xmat.mulVec w.ofLp 0 - (y 0 - Xmat.mulVec w.ofLp 0 - b)| := by
        ring_nf
      rw [h1]
      calc
        |y 0 - Xmat.mulVec w.ofLp 0 - (y 0 - Xmat.mulVec w.ofLp 0 - b)|
            ≤ |y 0 - Xmat.mulVec w.ofLp 0| + |y 0 - Xmat.mulVec w.ofLp 0 - b| :=
          abs_sub (y 0 - Xmat.mulVec w.ofLp 0) (y 0 - Xmat.mulVec w.ofLp 0 - b)
        _ ≤ (|y 0| + |Xmat.mulVec w.ofLp 0|) + |y 0 - Xmat.mulVec w.ofLp 0 - b| :=
          add_le_add_left (abs_sub (y 0) (Xmat.mulVec w.ofLp 0)) _
        _ ≤ Rb := by dsimp [Rb]; linarith
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hw_le.trans (le_max_left Rw Rb),
      by rw [Real.norm_eq_abs]; exact hb_le.trans (le_max_right Rw Rb)⟩
  have hS_comp : IsCompact S := (isCompact_closedBall _ R).of_isClosed_subset hS_closed hS_sub
  obtain ⟨⟨wStar, bStar⟩, _, hmin⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
  refine ⟨wStar, bStar, fun p _ ↦ ?_⟩
  by_cases hp : p ∈ S
  · exact hmin hp
  · have hM_lt : M₀ < f p := not_le.mp hp
    exact ((hmin (show f (0, 0) ≤ M₀ from le_rfl)).trans_lt hM_lt).le

private lemma sup_lagrangian_eq_primal [NeZero l] {C α : ℝ} (hC : 0 < C) (hα : α ∈ Set.Ico 0 1)
    (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (⨆ μ ∈ {μ : Fin l → ℝ | dualCVaRNorm l α μ ≤ C * (1 - α)},
      (svrLagrangian Xmat y (w, b) μ : EReal)) =
      (primalMatrixSVRObj Xmat y C α w b : EReal) := by
  let z : Fin l → ℝ := fun i ↦ y i - Xmat.mulVec w.ofLp i - b
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hκ_pos : 0 < C * (1 - α) := mul_pos hC h1α_pos
  have hz_nn : 0 ≤ empiricalScaledCVaRNorm α z := empiricalScaledCVaRNorm_nonneg hα z
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ hμ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hdot : ∑ i : Fin l, μ i * z i ≤ C * (1 - α) * empiricalScaledCVaRNorm α z := by
      calc
        ∑ i : Fin l, μ i * z i ≤ |∑ i : Fin l, μ i * z i| := le_abs_self _
        _ ≤ dualCVaRNorm l α μ * empiricalScaledCVaRNorm α z :=
          abs_sum_mul_le_dualCVaRNorm_mul_empiricalScaledCVaRNorm hα μ z
        _ ≤ C * (1 - α) * empiricalScaledCVaRNorm α z := mul_le_mul_of_nonneg_right hμ hz_nn
    dsimp [svrLagrangian]
    rw [primalMatrixSVRObj_apply]
    linarith
  · let P := uniformOn (Set.univ : Set (Fin l))
    have _ : IsProbabilityMeasure P := inferInstance
    obtain ⟨Q, hQ, hQ_int⟩ :=
      (isGreatest_cvarDualMeasureSet (P := P) (X := fun i : Fin l ↦ |z i|)
        Integrable.of_finite hα).1
    dsimp only at hQ_int
    have _ : IsProbabilityMeasure Q := (mem_cvarDualMeasureSet_iff.mp hQ).1
    have hQ_le : Q ≤ ENNReal.ofReal ((1 - α)⁻¹) • P :=
      (mem_cvarDualMeasureSet_iff_le_smul.mp hQ).2
    let μ : Fin l → ℝ := fun i ↦ C * (1 - α) * Q.real {i} * (if 0 ≤ z i then 1 else -1)
    have hμ_abs : ∀ i, |μ i| = C * (1 - α) * Q.real {i} := fun i ↦ by
      have hq_nn : 0 ≤ Q.real {i} := measureReal_nonneg
      dsimp [μ]
      rw [abs_mul, abs_mul, abs_of_nonneg hκ_pos.le, abs_of_nonneg hq_nn]
      split_ifs <;> norm_num
    have hQ_sum : ∑ i : Fin l, Q.real {i} = 1 := by
      have hint1 := integral_fintype (μ := Q) (f := fun _ : Fin l ↦ (1 : ℝ)) Integrable.of_finite
      simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hint1
      exact hint1.symm
    have hQ_real : ∀ i, Q.real {i} ≤ (1 - α)⁻¹ * (l : ℝ)⁻¹ := fun i ↦ by
      have hs : Q {i} ≤ ENNReal.ofReal ((1 - α)⁻¹) * P {i} := by
        simpa [smul_apply, smul_eq_mul] using hQ_le {i}
      have hP_lt : (ENNReal.ofReal ((1 - α)⁻¹) * P {i}) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P {i})
      have htoReal := ENNReal.toReal_mono hP_lt hs
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr h1α_pos.le),
        ← Measure.real_def, ← Measure.real_def, uniformOn_fin_real_univ_singleton i] at htoReal
      exact htoReal
    have hμ_mem : μ ∈ {μ : Fin l → ℝ | dualCVaRNorm l α μ ≤ C * (1 - α)} := by
      rw [Set.mem_ofPred_eq, dualCVaRNorm_eq_max]
      refine max_le ?_ ?_
      · simp only [hμ_abs, ← Finset.mul_sum, hQ_sum, mul_one, le_refl]
      · have hsup :
            Finset.univ.sup' Finset.univ_nonempty (fun i : Fin l ↦ |μ i|) ≤ C / (l : ℝ) := by
          refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
          rw [hμ_abs]
          calc
            C * (1 - α) * Q.real {i} ≤ C * (1 - α) * ((1 - α)⁻¹ * (l : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (hQ_real i) hκ_pos.le
            _ = C / (l : ℝ) := by
              rw [mul_assoc, mul_inv_cancel_left₀ h1α_pos.ne', div_eq_mul_inv]
        calc
          (l : ℝ) * (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin l ↦ |μ i|)
              ≤ (l : ℝ) * (1 - α) * (C / (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hsup (mul_nonneg hl_pos.le h1α_pos.le)
          _ = C * (1 - α) := by field_simp [hl_pos.ne']
    have hμ_dot : ∑ i : Fin l, μ i * z i = C * (1 - α) * empiricalScaledCVaRNorm α z := by
      have hQ_eval : ∫ i : Fin l, |z i| ∂Q = ∑ i : Fin l, Q.real {i} * |z i| :=
        integral_fintype Integrable.of_finite
      rw [empiricalScaledCVaRNorm_apply, ← hQ_int, hQ_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [μ]
      split_ifs with hzi
      · rw [abs_of_nonneg hzi]; ring
      · rw [abs_of_neg (not_le.mp hzi)]; ring
    have heq : svrLagrangian Xmat y (w, b) μ = primalMatrixSVRObj Xmat y C α w b := by
      dsimp [svrLagrangian]
      rw [hμ_dot, primalMatrixSVRObj_apply]
    exact (EReal.coe_eq_coe_iff.mpr heq).symm.trans_le (le_iSup₂_of_le μ hμ_mem le_rfl)

private lemma continuousOn_svrLagrangian_fst (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (y μ : Fin l → ℝ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ svrLagrangian Xmat y p μ) Set.univ := by
  refine Continuous.continuousOn ?_
  dsimp only [svrLagrangian]
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma convexOn_svrLagrangian_fst (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (y μ : Fin l → ℝ) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ svrLagrangian Xmat y p μ) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, svrLagrangian]
  have hmv : ∀ i, Xmat.mulVec (a • p₁.1 + b • p₂.1).ofLp i =
      a * Xmat.mulVec p₁.1.ofLp i + b * Xmat.mulVec p₂.1.ofLp i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : ∑ i : Fin l, μ i * (y i - Xmat.mulVec (a • p₁.1 + b • p₂.1).ofLp i -
        (a * p₁.2 + b * p₂.2)) =
      a * ∑ i : Fin l, μ i * (y i - Xmat.mulVec p₁.1.ofLp i - p₁.2) +
        b * ∑ i : Fin l, μ i * (y i - Xmat.mulVec p₂.1.ofLp i - p₂.2) := by
    simp_rw [hmv, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy : y i = (a + b) * y i := by rw [hab, one_mul]
    calc
      μ i * (y i - (a * Xmat.mulVec p₁.1.ofLp i + b * Xmat.mulVec p₂.1.ofLp i) -
          (a * p₁.2 + b * p₂.2))
          = μ i * ((a + b) * y i - (a * Xmat.mulVec p₁.1.ofLp i + b * Xmat.mulVec p₂.1.ofLp i) -
              (a * p₁.2 + b * p₂.2)) := by rw [← hy]
      _ = a * (μ i * (y i - Xmat.mulVec p₁.1.ofLp i - p₁.2)) +
            b * (μ i * (y i - Xmat.mulVec p₂.1.ofLp i - p₂.2)) := by ring
  have hquad : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 := by
    have htri : ‖a • p₁.1 + b • p₂.1‖ ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ :=
      (norm_add_le _ _).trans
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq1 : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 - (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 =
        a * b * (‖p₁.1‖ - ‖p₂.1‖) ^ 2 := by
      rw [show a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 =
          (a + b) * (a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2) by rw [hab, one_mul]]
      ring
    have hnonneg : 0 ≤ a * b * (‖p₁.1‖ - ‖p₂.1‖) ^ 2 := by positivity
    linarith
  calc
    (∑ i : Fin l, μ i * (y i - Xmat.mulVec (a • p₁.1 + b • p₂.1).ofLp i - (a * p₁.2 + b * p₂.2))) +
        (1 / 2 : ℝ) * ‖a • p₁.1 + b • p₂.1‖ ^ 2
        ≤ (a * ∑ i : Fin l, μ i * (y i - Xmat.mulVec p₁.1.ofLp i - p₁.2) +
            b * ∑ i : Fin l, μ i * (y i - Xmat.mulVec p₂.1.ofLp i - p₂.2)) +
            (1 / 2 : ℝ) * (a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2) := by
          rw [hlin]
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℝ) ≤ 1 / 2)) _
    _ = a * ((∑ i : Fin l, μ i * (y i - Xmat.mulVec p₁.1.ofLp i - p₁.2)) +
          (1 / 2 : ℝ) * ‖p₁.1‖ ^ 2) +
          b * ((∑ i : Fin l, μ i * (y i - Xmat.mulVec p₂.1.ofLp i - p₂.2)) +
            (1 / 2 : ℝ) * ‖p₂.1‖ ^ 2) := by ring

private lemma continuousOn_svrLagrangian_snd (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (y : Fin l → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) (B : Set (Fin l → ℝ)) :
    ContinuousOn (fun μ : Fin l → ℝ ↦ svrLagrangian Xmat y p μ) B := by
  refine Continuous.continuousOn ?_
  dsimp only [svrLagrangian]
  fun_prop

private lemma concaveOn_svrLagrangian_snd (Xmat : Matrix (Fin l) (Fin n) ℝ)
    (y : Fin l → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) {B : Set (Fin l → ℝ)}
    (hB : Convex ℝ B) :
    ConcaveOn ℝ B (fun μ : Fin l → ℝ ↦ svrLagrangian Xmat y p μ) := by
  refine ⟨hB, fun μ₁ _ μ₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, svrLagrangian, Pi.add_apply, Pi.smul_apply]
  have hq : (1 / 2 : ℝ) * ‖p.1‖ ^ 2 = (a + b) * ((1 / 2 : ℝ) * ‖p.1‖ ^ 2) := by
    rw [hab, one_mul]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Proposition 4.8 (Strong Duality and Primal-Dual Recovery)**: for `[NeZero l]`, `0 < C`,
and `α ∈ [0, 1)`, the primal and dual SVR problems attain equal optimal values `d★ = p★`, form a
saddle point of the Lagrangian on `univ × {μ | dualCVaRNorm l α μ ≤ C (1 - α)}`, and satisfy the
KKT primal weight recovery formula `w* = X̂ᵀ μ*`. -/
theorem strongDuality_primalMatrixSVRObj [NeZero l] {C α : ℝ} (hC : 0 < C)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) :
    ∃ (wStar : EuclideanSpace ℝ (Fin n)) (bStar : ℝ) (μStar : Fin l → ℝ),
      μStar ∈ dualSVRFeasibleSet l C α ∧
      IsMaxOn (dualKernelSVRObj (Xmat * Xmatᵀ) y) (dualSVRFeasibleSet l C α) μStar ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ primalMatrixSVRObj Xmat y C α p.1 p.2)
        Set.univ (wStar, bStar) ∧
      dualKernelSVRObj (Xmat * Xmatᵀ) y μStar = primalMatrixSVRObj Xmat y C α wStar bStar ∧
      wStar = WithLp.toLp 2 (Xmatᵀ.mulVec μStar) ∧
      (∀ μ : Fin l → ℝ, dualCVaRNorm l α μ ≤ C * (1 - α) →
        (∑ i : Fin l, μ i * (y i - Xmat.mulVec wStar.ofLp i - bStar)) +
            (1 / 2 : ℝ) * ‖wStar‖ ^ 2 ≤
          (∑ i : Fin l, μStar i * (y i - Xmat.mulVec wStar.ofLp i - bStar)) +
            (1 / 2 : ℝ) * ‖wStar‖ ^ 2) ∧
      (∀ (w : EuclideanSpace ℝ (Fin n)) (b : ℝ),
        (∑ i : Fin l, μStar i * (y i - Xmat.mulVec wStar.ofLp i - bStar)) +
            (1 / 2 : ℝ) * ‖wStar‖ ^ 2 ≤
          (∑ i : Fin l, μStar i * (y i - Xmat.mulVec w.ofLp i - b)) +
            (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
  let B : Set (Fin l → ℝ) := {μ | dualCVaRNorm l α μ ≤ C * (1 - α)}
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hκ_pos : 0 < C * (1 - α) := mul_pos hC h1α_pos
  have hB_ne : B.Nonempty := ⟨0, by simp [B, hκ_pos.le]⟩
  have hB_conv : Convex ℝ B := convex_dualCVaRBall l C α
  have hB_comp : IsCompact B := isCompact_dualCVaRBall hC hα
  obtain ⟨μStar, hμStar_B, hSion⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      hB_ne hB_conv hB_comp
      (fun μ _ ↦ continuousOn_svrLagrangian_fst Xmat y μ)
      (fun μ _ ↦ convexOn_svrLagrangian_fst Xmat y μ)
      (fun p _ ↦ continuousOn_svrLagrangian_snd Xmat y p B)
      (fun p _ ↦ concaveOn_svrLagrangian_snd Xmat y p hB_conv)
  obtain ⟨wStar, bStar, hwStar_min⟩ := exists_isMinOn_primalMatrixSVRObj hC hα Xmat y
  have hRHS : (⨅ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      ⨆ μ ∈ B, (svrLagrangian Xmat y p μ : EReal)) =
      (primalMatrixSVRObj Xmat y C α wStar bStar : EReal) := by
    have hsup_eq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
        (⨆ μ ∈ B, (svrLagrangian Xmat y p μ : EReal)) =
          (primalMatrixSVRObj Xmat y C α p.1 p.2 : EReal) := fun p ↦
      sup_lagrangian_eq_primal hC hα Xmat y p.1 p.2
    simp_rw [hsup_eq]
    refine le_antisymm (iInf₂_le (wStar, bStar) (Set.mem_univ _)) (le_iInf₂ fun p _ ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr (hwStar_min (Set.mem_univ p))
  have hLHS_ge : (0 : EReal) ≤ ⨅ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      (svrLagrangian Xmat y p μStar : EReal) := by
    rw [hSion, hRHS, EReal.coe_nonneg, primalMatrixSVRObj_apply]
    exact add_nonneg (mul_nonneg hκ_pos.le (empiricalScaledCVaRNorm_nonneg hα _)) (by positivity)
  have hsum_zero : ∑ i : Fin l, μStar i = 0 := by
    by_contra hne
    let b0 : ℝ := ((∑ i : Fin l, μStar i * y i) + 1) / (∑ i : Fin l, μStar i)
    have hval : svrLagrangian Xmat y (0, b0) μStar = -1 := by
      dsimp [svrLagrangian]
      simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp [b0]
      field_simp [hne]
      ring
    have hle := hLHS_ge.trans (iInf₂_le (0, b0) (Set.mem_univ _))
    rw [hval] at hle
    exact absurd (EReal.coe_le_coe_iff.mp hle) (by norm_num)
  have hμStar_feas : μStar ∈ dualSVRFeasibleSet l C α := by
    rw [mem_dualSVRFeasibleSet_iff]
    rw [Set.mem_ofPred_eq, dualCVaRNorm_eq_max] at hμStar_B
    refine ⟨(le_max_left _ _).trans hμStar_B, fun i ↦ ?_, hsum_zero⟩
    have hi : (l : ℝ) * (1 - α) * |μStar i| ≤ C * (1 - α) := by
      have h1 := mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin l ↦ |μStar j|) (Finset.mem_univ i))
        (mul_nonneg hl_pos.le h1α_pos.le)
      exact h1.trans ((le_max_right _ _).trans hμStar_B)
    exact (le_div_iff₀' hl_pos).mpr (le_of_mul_le_mul_right (by linarith) h1α_pos)
  have hLHS_eq : (⨅ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      (svrLagrangian Xmat y p μStar : EReal)) =
      (dualKernelSVRObj (Xmat * Xmatᵀ) y μStar : EReal) := by
    refine le_antisymm ?_ ?_
    · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Xmatᵀ.mulVec μStar)
      have hu : svrLagrangian Xmat y (u, 0) μStar = dualKernelSVRObj (Xmat * Xmatᵀ) y μStar := by
        rw [lagrangian_eq_dualKernelSVRObj_add Xmat y u 0 hsum_zero]
        simp [u]
      exact (iInf₂_le (u, 0) (Set.mem_univ _)).trans_eq (EReal.coe_eq_coe_iff.mpr hu)
    · refine le_iInf₂ fun p _ ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [lagrangian_eq_dualKernelSVRObj_add Xmat y p.1 p.2 hsum_zero]
      exact le_add_of_nonneg_right (by positivity)
  have hstrong : dualKernelSVRObj (Xmat * Xmatᵀ) y μStar =
      primalMatrixSVRObj Xmat y C α wStar bStar := by
    rw [← EReal.coe_eq_coe_iff, ← hLHS_eq, hSion, hRHS]
  have hμStar_max :
      IsMaxOn (dualKernelSVRObj (Xmat * Xmatᵀ) y) (dualSVRFeasibleSet l C α) μStar := by
    intro μ hμ
    exact (dualKernelSVRObj_le_primalMatrixSVRObj hα Xmat y wStar bStar hμ).trans_eq hstrong.symm
  have hw_rec : wStar = WithLp.toLp 2 (Xmatᵀ.mulVec μStar) := by
    have h1 : svrLagrangian Xmat y (wStar, bStar) μStar ≤
        primalMatrixSVRObj Xmat y C α wStar bStar := by
      have hsup_le :=
        le_iSup₂ (f := fun μ (_ : μ ∈ B) ↦ (svrLagrangian Xmat y (wStar, bStar) μ : EReal))
          μStar hμStar_B
      rw [sup_lagrangian_eq_primal hC hα Xmat y wStar bStar, EReal.coe_le_coe_iff] at hsup_le
      exact hsup_le
    rw [lagrangian_eq_dualKernelSVRObj_add Xmat y wStar bStar hsum_zero, hstrong] at h1
    have hnorm0 : ‖wStar - WithLp.toLp 2 (Xmatᵀ.mulVec μStar)‖ ^ 2 ≤ 0 := by linarith
    have hnorm_eq : ‖wStar - WithLp.toLp 2 (Xmatᵀ.mulVec μStar)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)
  have hL_star : svrLagrangian Xmat y (wStar, bStar) μStar =
      primalMatrixSVRObj Xmat y C α wStar bStar := by
    rw [lagrangian_eq_dualKernelSVRObj_add Xmat y wStar bStar hsum_zero, ← hw_rec, sub_self,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, hstrong]
  refine ⟨wStar, bStar, μStar, hμStar_feas, hμStar_max, hwStar_min, hstrong, hw_rec, ?_, ?_⟩
  · intro μ hμ
    have hsup :=
      le_iSup₂ (f := fun μ (_ : μ ∈ B) ↦ (svrLagrangian Xmat y (wStar, bStar) μ : EReal)) μ hμ
    rw [sup_lagrangian_eq_primal hC hα Xmat y wStar bStar, EReal.coe_le_coe_iff] at hsup
    exact hsup.trans_eq hL_star.symm
  · intro w b
    have hinf : dualKernelSVRObj (Xmat * Xmatᵀ) y μStar ≤ svrLagrangian Xmat y (w, b) μStar := by
      rw [lagrangian_eq_dualKernelSVRObj_add Xmat y w b hsum_zero]
      exact le_add_of_nonneg_right (by positivity)
    exact (hL_star.trans hstrong.symm).le.trans hinf

end Proposition42AndStrongDuality

end Papers.arxiv_2212_09178
