module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.WeightedSobolev

import Papers.arxiv_2208_02891.AnovaSpace
import Papers.arxiv_2208_02891.Stability
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Jacobi Projection Hilbert API and Uniform Expansion (`arXiv:2208.02891`)

This module supplies the complex Hilbert-projection identities and uniform Weierstrass expansion
API on `[-1, 1]^d` used in Section 6 (Theorem 3) of `arXiv:2208.02891`
under standard Lean axioms:

1. Complex `L²(prodJacobiMeasure d α)` Hilbert-projection identities for `jacobiCoeff` and
   `jacobiProj`: real/imaginary decomposition, Bessel contraction
   `weightedL2NormComplex_jacobiProj_le`, Parseval tail
   `weightedL2NormSqComplex_sub_jacobiProj_eq`, and `ℓ¹`-tail control
   `weightedL2NormComplex_sub_jacobiProj_le_tsum`.
2. Strict positivity of `Polynomial.jacobiMeasure α α` on nonempty open subintervals of `(-1, 1)`,
   pointwise equality on `[-1, 1]^d` from `prodJacobiMeasure`-a.e. equality
   (`eqOn_Icc_of_ae_eq_prodJacobiMeasure`), and uniform Weierstrass M-test convergence
   (`eq_tsum_jacobiCoeff_on_Icc`, `norm_sub_jacobiProj_le_tsum_on_Icc`).

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 1288–1422):
  Hilbert projection and uniform expansion properties used in `\label{th:quality}`.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators InnerProductSpace Nat
open MeasureTheory Polynomial

noncomputable section

/-! ### 1. Complex Hilbert-Projection Identities and Parseval Tail -/

section HilbertProjection

private lemma memLp_re_im {d : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) :
    MemLp (fun x ↦ (f x).re) 2 (prodJacobiMeasure d α) ∧
      MemLp (fun x ↦ (f x).im) 2 (prodJacobiMeasure d α) :=
  ⟨Complex.reCLM.comp_memLp' hf, Complex.imCLM.comp_memLp' hf⟩

private lemma integrable_mul_anovaProdPoly {d : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (prodJacobiMeasure d α)) (k : Fin d → ℕ) :
    Integrable (fun x ↦ f x * ((anovaProdPoly d α k x : ℝ) : ℂ))
      (prodJacobiMeasure d α) := by
  have hk : MemLp (fun x ↦ ((anovaProdPoly d α k x : ℝ) : ℂ)) 2 (prodJacobiMeasure d α) :=
    (memLp_two_anovaProdPoly hα k).ofReal
  exact (hf.integrable_mul hk).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Real/imaginary decomposition of `jacobiCoeff`. -/
theorem jacobiCoeff_eq_re_add_im {d : ℕ} {α : ℝ} (hα : -1 < α) {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) (k : Fin d → ℕ) :
    jacobiCoeff α f k =
      (jacobiCoeffReal α (fun x ↦ (f x).re) k : ℂ) +
        Complex.I * (jacobiCoeffReal α (fun x ↦ (f x).im) k : ℂ) := by
  have hint := integrable_mul_anovaProdPoly hα hf k
  have hre : (jacobiCoeff α f k).re = jacobiCoeffReal α (fun x ↦ (f x).re) k := by
    rw [jacobiCoeff_def, jacobiCoeffReal_def, weightedL2Inner_def,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.reCLM_apply]
  have him : (jacobiCoeff α f k).im = jacobiCoeffReal α (fun x ↦ (f x).im) k := by
    rw [jacobiCoeff_def, jacobiCoeffReal_def, weightedL2Inner_def,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.imCLM_apply]
  apply Complex.ext <;> simp [hre, him]

/-- Real/imaginary decomposition of `jacobiProj`. -/
theorem jacobiProj_eq_re_add_im {d N m : ℕ} {α : ℝ} (hα : -1 < α) {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) (x : Fin d → ℝ) :
    jacobiProj N m α f x =
      (jacobiProjReal N m α (fun y ↦ (f y).re) x : ℂ) +
        Complex.I * (jacobiProjReal N m α (fun y ↦ (f y).im) x : ℂ) := by
  rw [jacobiProj_def, jacobiProjReal_def, jacobiProjReal_def]
  simp_rw [jacobiCoeff_eq_re_add_im hα hf]
  push_cast
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Real/imaginary decomposition of `weightedL2NormSqComplex`. -/
theorem weightedL2NormSqComplex_eq_add {d : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) :
    weightedL2NormSqComplex d α f =
      weightedL2NormSq d α (fun x ↦ (f x).re) +
        weightedL2NormSq d α (fun x ↦ (f x).im) := by
  have ⟨hre, him⟩ := memLp_re_im hf
  have hre_int : Integrable (fun x ↦ (f x).re ^ 2) (prodJacobiMeasure d α) :=
    (hre.integrable_mul hre).congr (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  have him_int : Integrable (fun x ↦ (f x).im ^ 2) (prodJacobiMeasure d α) :=
    (him.integrable_mul him).congr (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  rw [weightedL2NormSqComplex_def, weightedL2NormSq_def, weightedL2NormSq_def,
    ← integral_add hre_int him_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- `MemLp` of `jacobiProj N m α f` on `prodJacobiMeasure d α`. -/
theorem memLp_two_jacobiProj {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    (f : (Fin d → ℝ) → ℂ) : MemLp (jacobiProj N m α f) 2 (prodJacobiMeasure d α) := by
  rw [show jacobiProj N m α f = fun x ↦ ∑ k ∈ KNmdFinset d N m,
      jacobiCoeff α f k * ((anovaProdPoly d α k x : ℝ) : ℂ) from
    funext (jacobiProj_def N m α f)]
  refine MeasureTheory.memLp_finsetSum _ fun k _ ↦ ?_
  exact (memLp_two_anovaProdPoly hα k).ofReal.const_mul _

/-- Linearity under subtraction for `jacobiCoeff`. -/
theorem jacobiCoeff_sub {d : ℕ} {α : ℝ} (hα : -1 < α) {f g : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) (hg : MemLp g 2 (prodJacobiMeasure d α))
    (k : Fin d → ℕ) :
    jacobiCoeff α (fun x ↦ f x - g x) k = jacobiCoeff α f k - jacobiCoeff α g k := by
  rw [jacobiCoeff_def, jacobiCoeff_def, jacobiCoeff_def,
    ← integral_sub (integrable_mul_anovaProdPoly hα hf k) (integrable_mul_anovaProdPoly hα hg k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Linearity under subtraction for `jacobiProj`. -/
theorem jacobiProj_sub {d N m : ℕ} {α : ℝ} (hα : -1 < α) {f g : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) (hg : MemLp g 2 (prodJacobiMeasure d α))
    (x : Fin d → ℝ) :
    jacobiProj N m α (fun y ↦ f y - g y) x = jacobiProj N m α f x - jacobiProj N m α g x := by
  rw [jacobiProj_def, jacobiProj_def, jacobiProj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jacobiCoeff_sub hα hf hg k, sub_mul]

private lemma weightedL2NormComplex_eq_norm_toLp {d : ℕ} {α : ℝ} {h : (Fin d → ℝ) → ℂ}
    (hh : MemLp h 2 (prodJacobiMeasure d α)) :
    weightedL2NormComplex d α h = ‖hh.toLp h‖ := by
  let u := hh.toLp h
  have hre_norm : ‖u‖ ^ 2 = (inner ℂ u u).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u]
    norm_cast
  have hint_in : Integrable (fun x ↦ inner ℂ (u x) (u x)) (prodJacobiMeasure d α) :=
    MeasureTheory.L2.integrable_inner u u
  have hsq : weightedL2NormSqComplex d α h = ‖u‖ ^ 2 := by
    rw [hre_norm, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_in, weightedL2NormSqComplex_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hx]
    norm_cast
  rw [weightedL2NormComplex_def, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `weightedL2NormComplex`. -/
theorem weightedL2NormComplex_add_le {d : ℕ} {α : ℝ} {f g : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) (hg : MemLp g 2 (prodJacobiMeasure d α)) :
    weightedL2NormComplex d α (fun x ↦ f x + g x) ≤
      weightedL2NormComplex d α f + weightedL2NormComplex d α g := by
  change weightedL2NormComplex d α (f + g) ≤ _
  rw [weightedL2NormComplex_eq_norm_toLp (hf.add hg), weightedL2NormComplex_eq_norm_toLp hf,
    weightedL2NormComplex_eq_norm_toLp hg, MemLp.toLp_add hf hg]
  exact norm_add_le _ _

/-- Subtraction triangle inequality for `weightedL2NormComplex`. -/
theorem weightedL2NormComplex_sub_le {d : ℕ} {α : ℝ} {f g : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) (hg : MemLp g 2 (prodJacobiMeasure d α)) :
    weightedL2NormComplex d α (fun x ↦ f x - g x) ≤
      weightedL2NormComplex d α f + weightedL2NormComplex d α g := by
  have hneg : weightedL2NormComplex d α (-g) = weightedL2NormComplex d α g := by
    simp [weightedL2NormComplex_def, weightedL2NormSqComplex_def]
  rw [show (fun x ↦ f x - g x) = fun x ↦ f x + (-g) x from funext fun x ↦ sub_eq_add_neg _ _]
  exact (weightedL2NormComplex_add_le hf hg.neg).trans_eq (by rw [hneg])

/-- Parseval identity for real-valued functions in `L²(prodJacobiMeasure d α)`. -/
private lemma hasSum_sq_jacobiCoeffReal {d : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (prodJacobiMeasure d α)) :
    HasSum (fun k : Fin d → ℕ ↦ jacobiCoeffReal α f k ^ 2) (weightedL2NormSq d α f) := by
  let b := anovaHilbertBasis (d := d) hα
  let v : Lp ℝ 2 (prodJacobiMeasure d α) := hf.toLp f
  have hsum := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr v)
  have hp : (2 : ENNReal).toReal = 2 := by norm_num
  have hnorm_v : ‖b.repr v‖ ^ (2 : ENNReal).toReal = weightedL2NormSq d α f := by
    rw [hp, Real.rpow_two, b.repr.norm_map v, ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def, weightedL2NormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ k : Fin d → ℕ,
      ‖(b.repr v) k‖ ^ (2 : ENNReal).toReal = jacobiCoeffReal α f k ^ 2 := by
    intro k
    rw [hp, Real.rpow_two, b.repr_apply_apply, anovaHilbertBasis_apply,
      MeasureTheory.L2.inner_def, Real.norm_eq_abs, sq_abs, jacobiCoeffReal_def,
      weightedL2Inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_anovaProdPoly_anovaBasisVec hα k, hf.coeFn_toLp] with x hbk hvx
    rw [hbk, hvx, RCLike.inner_apply]; simp
  rw [hnorm_v] at hsum
  exact hsum.congr_fun fun k ↦ (hcoord k).symm

/-- Parseval identity for complex-valued functions in `L²(prodJacobiMeasure d α)`. -/
theorem hasSum_norm_sq_jacobiCoeff {d : ℕ} {α : ℝ} (hα : -1 < α) {f : (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 (prodJacobiMeasure d α)) :
    HasSum (fun k : Fin d → ℕ ↦ ‖jacobiCoeff α f k‖ ^ 2)
      (weightedL2NormSqComplex d α f) := by
  have ⟨hre, him⟩ := memLp_re_im hf
  have h1 := hasSum_sq_jacobiCoeffReal hα hre
  have h2 := hasSum_sq_jacobiCoeffReal hα him
  have hadd := h1.add h2
  rw [← weightedL2NormSqComplex_eq_add hf] at hadd
  refine hadd.congr_fun fun k ↦ ?_
  rw [jacobiCoeff_eq_re_add_im hα hf k, Complex.sq_norm, Complex.normSq_apply]
  have hcre : ((jacobiCoeffReal α (fun x ↦ (f x).re) k : ℂ) +
      Complex.I * (jacobiCoeffReal α (fun x ↦ (f x).im) k : ℂ)).re =
      jacobiCoeffReal α (fun x ↦ (f x).re) k := by simp
  have hcim : ((jacobiCoeffReal α (fun x ↦ (f x).re) k : ℂ) +
      Complex.I * (jacobiCoeffReal α (fun x ↦ (f x).im) k : ℂ)).im =
      jacobiCoeffReal α (fun x ↦ (f x).im) k := by simp
  rw [hcre, hcim, sq, sq]

private lemma jacobiCoeff_jacobiProj {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    (f : (Fin d → ℝ) → ℂ) (k₀ : Fin d → ℕ) :
    jacobiCoeff α (jacobiProj N m α f) k₀ =
      if k₀ ∈ KNmdFinset d N m then jacobiCoeff α f k₀ else 0 := by
  rw [jacobiCoeff_def]
  have hrew : (fun x : Fin d → ℝ ↦ jacobiProj N m α f x * ((anovaProdPoly d α k₀ x : ℝ) : ℂ)) =
      fun x ↦ ∑ k ∈ KNmdFinset d N m,
        jacobiCoeff α f k * (((anovaProdPoly d α k x * anovaProdPoly d α k₀ x : ℝ) : ℂ)) := by
    ext x
    rw [jacobiProj_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  have hint : ∀ k ∈ KNmdFinset d N m, Integrable (fun x : Fin d → ℝ ↦
      jacobiCoeff α f k * (((anovaProdPoly d α k x * anovaProdPoly d α k₀ x : ℝ) : ℂ)))
      (prodJacobiMeasure d α) := fun k _ ↦
    (((memLp_two_anovaProdPoly hα k).ofReal.integrable_mul
      (memLp_two_anovaProdPoly hα k₀).ofReal).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply])).const_mul _
  rw [hrew, integral_finsetSum _ hint]
  have hterm : ∀ k ∈ KNmdFinset d N m,
      (∫ x, jacobiCoeff α f k * (((anovaProdPoly d α k x * anovaProdPoly d α k₀ x : ℝ) : ℂ))
        ∂(prodJacobiMeasure d α)) =
        if k = k₀ then jacobiCoeff α f k else 0 := fun k _ ↦ by
    rw [integral_const_mul, integral_complex_ofReal, ← weightedL2Inner_def,
      weightedL2Inner_anovaProdPoly hα k k₀]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Bessel contraction for `jacobiProj` in `weightedL2NormComplex`. -/
theorem weightedL2NormComplex_jacobiProj_le {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (prodJacobiMeasure d α)) :
    weightedL2NormComplex d α (jacobiProj N m α f) ≤ weightedL2NormComplex d α f := by
  rw [weightedL2NormComplex_def, weightedL2NormComplex_def]
  refine Real.sqrt_le_sqrt ?_
  have hp_proj := hasSum_norm_sq_jacobiCoeff hα (memLp_two_jacobiProj (N := N) (m := m) hα f)
  have hp_full := hasSum_norm_sq_jacobiCoeff hα hf
  rw [← hp_proj.tsum_eq, ← hp_full.tsum_eq]
  refine hp_proj.summable.tsum_le_tsum (fun k ↦ ?_) hp_full.summable
  rw [jacobiCoeff_jacobiProj hα f k]
  split_ifs
  · exact le_rfl
  · simp

/-- Parseval tail formula for `f - jacobiProj N m α f`. -/
theorem weightedL2NormSqComplex_sub_jacobiProj_eq {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (prodJacobiMeasure d α)) :
    weightedL2NormSqComplex d α (fun x ↦ f x - jacobiProj N m α f x) =
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, ‖jacobiCoeff α f k.1‖ ^ 2 := by
  have hp_err := hasSum_norm_sq_jacobiCoeff hα
    (hf.sub (memLp_two_jacobiProj (N := N) (m := m) hα f))
  change HasSum (fun k : Fin d → ℕ ↦ ‖jacobiCoeff α (fun x ↦ f x - jacobiProj N m α f x) k‖ ^ 2)
    (weightedL2NormSqComplex d α (fun x ↦ f x - jacobiProj N m α f x)) at hp_err
  have hsub_eq : (fun k : Fin d → ℕ ↦
      ‖jacobiCoeff α (fun x ↦ f x - jacobiProj N m α f x) k‖ ^ 2) =
      fun k ↦ if k ∉ KNmdFinset d N m then ‖jacobiCoeff α f k‖ ^ 2 else 0 := by
    ext k
    rw [jacobiCoeff_sub hα hf (memLp_two_jacobiProj (N := N) (m := m) hα f) k,
      jacobiCoeff_jacobiProj hα f k]
    by_cases hk : k ∈ KNmdFinset d N m <;> simp [hk]
  rw [hsub_eq] at hp_err
  rw [← hp_err.tsum_eq]
  have h_ind : (fun k ↦ if k ∉ KNmdFinset d N m then ‖jacobiCoeff α f k‖ ^ 2 else 0) =
      Set.indicator {k : Fin d → ℕ | k ∉ KNmdFinset d N m} (fun k ↦ ‖jacobiCoeff α f k‖ ^ 2) := by
    ext k
    by_cases hk : k ∈ KNmdFinset d N m
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hk h), Set.indicator_of_notMem (not_not.mpr hk)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Set.indicator_of_mem hk]
  rw [h_ind]
  exact (tsum_subtype {k : Fin d → ℕ | k ∉ KNmdFinset d N m}
    (fun k ↦ ‖jacobiCoeff α f k‖ ^ 2)).symm

private lemma sqrt_tsum_sq_le_tsum {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) : Real.sqrt (∑' i, a i ^ 2) ≤ ∑' i, a i := by
  have ha2 : Summable (fun i ↦ a i ^ 2) := by
    refine (hsum.mul_left (∑' j, a j)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_
    rw [sq, mul_comm (∑' j, a j)]
    exact mul_le_mul_of_nonneg_left (hsum.le_tsum i fun j _ ↦ ha j) (ha i)
  have hsq_le : ∑' i, a i ^ 2 ≤ (∑' i, a i) ^ 2 := by
    rw [sq, ← tsum_mul_left]
    refine ha2.tsum_le_tsum (fun i ↦ ?_) (hsum.mul_left _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hsum.le_tsum i fun j _ ↦ ha j) (ha i)
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (tsum_nonneg ha))

/-- `ℓ¹`-to-`L²` bound on the Jacobi projection error `f - jacobiProj N m α f`. -/
theorem weightedL2NormComplex_sub_jacobiProj_le_tsum {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (prodJacobiMeasure d α))
    (hsum : Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m} ↦
      ‖jacobiCoeff α f k.1‖)) :
    weightedL2NormComplex d α (fun x ↦ f x - jacobiProj N m α f x) ≤
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, ‖jacobiCoeff α f k.1‖ := by
  rw [weightedL2NormComplex_def, weightedL2NormSqComplex_sub_jacobiProj_eq hα hf]
  exact sqrt_tsum_sq_le_tsum (fun _ ↦ norm_nonneg _) hsum

end HilbertProjection

/-! ### 2. Pointwise Equality on `[-1, 1]^d` and Uniform M-Test Expansion -/

section UniformExpansion

private def unitBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1

private lemma mem_unitBox_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitBox d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [unitBox, Set.mem_univ_pi]

/-- Strict positivity of `Polynomial.jacobiMeasure α α` on nonempty open subintervals of
`(-1, 1)`. -/
theorem jacobiMeasure_Ioo_pos {α a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < Polynomial.jacobiMeasure α α (Set.Ioo a b) := by
  rw [Polynomial.jacobiMeasure_def, MeasureTheory.withDensity_apply _ measurableSet_Ioo]
  have hmeas_real : Measurable (Polynomial.jacobiWeight α α) := by
    have hfun : Polynomial.jacobiWeight α α = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ α := by
      ext x; exact Polynomial.jacobiWeight_def α α x
    rw [hfun]
    exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
      ((continuous_const.add continuous_id).measurable.pow_const α)
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Polynomial.jacobiWeight α α x)) :=
    hmeas_real.ennreal_ofReal
  rw [MeasureTheory.setLIntegral_pos_iff hmeas]
  have hsub : Set.Ioo a b ⊆ Function.support
      (fun x : ℝ ↦ ENNReal.ofReal (Polynomial.jacobiWeight α α x)) ∩ Set.Ioo a b := by
    intro x hx
    refine ⟨?_, hx⟩
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    have hw_pos := Polynomial.jacobiWeight_pos α α hx_Ioo
    simp [Function.mem_support, hw_pos]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hsub_Ioc : Set.Ioo a b ⊆ Set.Ioc (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Ioc, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- If a function continuous on `[-1, 1]^d` vanishes `prodJacobiMeasure d α`-a.e., it vanishes
everywhere on `[-1, 1]^d`. -/
theorem eqOn_Icc_of_ae_eq_prodJacobiMeasure {d : ℕ} {α : ℝ} (hα : -1 < α)
    {g : (Fin d → ℝ) → ℂ}
    (hg_cont : ContinuousOn g (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1))
    (hg_ae : g =ᵐ[prodJacobiMeasure d α] 0)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) : g x = 0 := by
  by_contra hne
  have hx_mem : x ∈ unitBox d := mem_unitBox_iff.mpr hx
  have hnhds : {y : Fin d → ℝ | g y ≠ 0} ∈ nhdsWithin x (unitBox d) :=
    (hg_cont x hx_mem).eventually_ne hne
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε_pos, hball⟩ := hnhds
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
  let lo : Fin d → ℝ := fun i ↦ max (-1) (x i - δ)
  let hi : Fin d → ℝ := fun i ↦ min 1 (x i + δ)
  let U : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (lo i) (hi i)
  have hU_sub : U ⊆ {y : Fin d → ℝ | g y ≠ 0} := by
    intro y hy
    have hy_box : y ∈ unitBox d := mem_unitBox_iff.mpr fun i ↦ by
      have hyi := hy i (Set.mem_univ i)
      exact ⟨(le_max_left (-1) _).trans hyi.1.le, hyi.2.le.trans (min_le_left 1 _)⟩
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro i
      have hyi := hy i (Set.mem_univ i)
      have hlo : x i - δ < y i := (le_max_right (-1) _).trans_lt hyi.1
      have hhi : y i < x i + δ := hyi.2.trans_le (min_le_right 1 _)
      rw [Real.dist_eq, abs_lt]
      refine ⟨by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)],
        by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]⟩
    exact hball ⟨hy_ball, hy_box⟩
  have hU_pos : 0 < prodJacobiMeasure d α U := by
    let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
      fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
    rw [prodJacobiMeasure_def, Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hlo_ge : -1 ≤ lo i := le_max_left _ _
    have hhi_le : hi i ≤ 1 := min_le_left _ _
    have hlohi : lo i < hi i := by
      dsimp [lo, hi]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by norm_num, by linarith [(hx i).1]⟩, ⟨by linarith [(hx i).2], by linarith⟩⟩
    exact (jacobiMeasure_Ioo_pos hlo_ge hlohi hhi_le).ne'
  have hzero : prodJacobiMeasure d α {y : Fin d → ℝ | g y ≠ 0} = 0 :=
    ae_iff.mp hg_ae
  have hle0 := (measure_mono hU_sub).trans_eq hzero
  exact absurd (hU_pos.trans_le hle0) (lt_irrefl 0)

/-- `MemLp 2` for continuous functions under `prodJacobiMeasure d α`. -/
theorem memLp_two_of_continuous {d : ℕ} {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) :
    MemLp h 2 (prodJacobiMeasure d α) := by
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  have hcomp_box : IsCompact (unitBox d) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp_box.bddAbove_image hh_cont.norm.continuousOn
  refine MemLp.of_bound hh_cont.aestronglyMeasurable (max M₀ 0) ?_
  filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα] with x hx
  exact (hM₀ ⟨x, fun i _ ↦ hx i, rfl⟩).trans (le_max_left M₀ 0)

/-- Pointwise uniform series expansion on `[-1, 1]^d` under the Weierstrass M-test. -/
theorem eq_tsum_jacobiCoeff_on_Icc {d : ℕ} {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h)
    {B : (Fin d → ℕ) → ℝ} (hB_sum : Summable B)
    (hB_bd : ∀ (k : Fin d → ℕ) (x : Fin d → ℝ), (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      ‖jacobiCoeff α h k * ((anovaProdPoly d α k x : ℝ) : ℂ)‖ ≤ B k) :
    ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      h x = ∑' k : Fin d → ℕ, jacobiCoeff α h k * ((anovaProdPoly d α k x : ℝ) : ℂ) := by
  classical
  let μ := prodJacobiMeasure d α
  let _ : IsFiniteMeasure μ := isFiniteMeasure_prodJacobiMeasure d hα
  let box := unitBox d
  let term : (Fin d → ℕ) → (Fin d → ℝ) → ℂ :=
    fun k x ↦ jacobiCoeff α h k * ((anovaProdPoly d α k x : ℝ) : ℂ)
  let s : (Fin d → ℝ) → ℂ := fun x ↦ ∑' k, term k x
  have hterm_cont : ∀ k : Fin d → ℕ, Continuous (term k) := fun k ↦ by
    have hp : Continuous (anovaProdPoly d α k) := by
      simp_rw [show anovaProdPoly d α k = fun x ↦ ∏ i : Fin d, (pTilde α (k i)).eval (x i)
        from funext (anovaProdPoly_def d α k)]
      fun_prop
    exact continuous_const.mul (Complex.continuous_ofReal.comp hp)
  have htend : TendstoUniformlyOn (fun F x ↦ ∑ k ∈ F, term k x) s Filter.atTop box :=
    tendstoUniformlyOn_tsum hB_sum fun k x hx ↦ hB_bd k x fun i ↦ hx i (Set.mem_univ i)
  have hs_cont : ContinuousOn s box :=
    htend.continuousOn (Filter.Eventually.of_forall fun F ↦
      (continuous_finsetSum F fun k _ ↦ hterm_cont k).continuousOn).frequently
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let s_box : (Fin d → ℝ) → ℂ := box.indicator s
  have hs_box_meas : AEStronglyMeasurable s_box μ :=
    (aestronglyMeasurable_indicator_iff hbox_meas).mpr (hs_cont.aestronglyMeasurable hbox_meas)
  have hs_box_bd : ∀ᵐ x ∂μ, ‖s_box x‖ ≤ ∑' k, B k := by
    filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα] with x hx
    have hxm : x ∈ box := fun i _ ↦ hx i
    simp only [s_box, Set.indicator_of_mem hxm, s]
    have hsum_k : Summable (fun k ↦ ‖term k x‖) :=
      hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hB_bd k x hx
    exact (norm_tsum_le_tsum_norm hsum_k).trans
      (hsum_k.tsum_le_tsum (fun k ↦ hB_bd k x hx) hB_sum)
  have hs_mem : MemLp s_box 2 μ := MemLp.of_bound hs_box_meas (∑' k, B k) hs_box_bd
  have hh_mem : MemLp h 2 μ := memLp_two_of_continuous hα hh_cont
  have hcoeff_eq : ∀ k₀ : Fin d → ℕ, jacobiCoeff α s_box k₀ = jacobiCoeff α h k₀ := by
    intro k₀
    have hp_cont : Continuous (anovaProdPoly d α k₀) := by
      simp_rw [show anovaProdPoly d α k₀ = fun x ↦ ∏ i : Fin d, (pTilde α (k₀ i)).eval (x i)
        from funext (anovaProdPoly_def d α k₀)]
      fun_prop
    have hcomp_box : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨M_k, hM_k⟩ := hcomp_box.bddAbove_image hp_cont.abs.continuousOn
    let C_k : ℝ := max M_k 1
    have hC_k_pos : 0 < C_k := by positivity
    have hΦ_bd : ∀ x ∈ box, |anovaProdPoly d α k₀ x| ≤ C_k := fun x hx ↦
      (hM_k ⟨x, hx, rfl⟩).trans (le_max_left M_k 1)
    have hF_eval : ∀ (F : Finset (Fin d → ℕ)), k₀ ∈ F →
        ∫ x, (∑ k ∈ F, term k x) * ((anovaProdPoly d α k₀ x : ℝ) : ℂ) ∂μ =
          jacobiCoeff α h k₀ := fun F hkF ↦ by
      have hrew : (fun x ↦ (∑ k ∈ F, term k x) * ((anovaProdPoly d α k₀ x : ℝ) : ℂ)) =
          fun x ↦ ∑ k ∈ F, jacobiCoeff α h k *
            (((anovaProdPoly d α k x * anovaProdPoly d α k₀ x : ℝ) : ℂ)) := by
        ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [term]; push_cast; ring
      have hint : ∀ k ∈ F, Integrable (fun x ↦ jacobiCoeff α h k *
          (((anovaProdPoly d α k x * anovaProdPoly d α k₀ x : ℝ) : ℂ))) μ := fun k _ ↦
        (((memLp_two_anovaProdPoly hα k).ofReal.integrable_mul
          (memLp_two_anovaProdPoly hα k₀).ofReal).congr
          (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply])).const_mul _
      rw [hrew, integral_finsetSum F hint]
      have hterm : ∀ k ∈ F,
          (∫ x, jacobiCoeff α h k * (((anovaProdPoly d α k x * anovaProdPoly d α k₀ x : ℝ) : ℂ))
            ∂μ) = if k = k₀ then jacobiCoeff α h k else 0 := fun k _ ↦ by
        rw [integral_const_mul, integral_complex_ofReal, ← weightedL2Inner_def,
          weightedL2Inner_anovaProdPoly hα k k₀]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hkF hnot
    have hdiff_zero : ∀ ε > 0, ‖jacobiCoeff α s_box k₀ - jacobiCoeff α h k₀‖ ≤ ε := by
      intro ε hε
      let c_mass : ℝ := μ.real Set.univ * C_k + 1
      have hcm_pos : 0 < c_mass := by positivity
      let δ : ℝ := ε / c_mass
      have hδ_pos : 0 < δ := div_pos hε hcm_pos
      have hF_unif := (Metric.tendstoUniformlyOn_iff.mp htend) δ hδ_pos
      obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp hF_unif
      let F : Finset (Fin d → ℕ) := F₀ ∪ {k₀}
      have hF_sup : F₀ ⊆ F := Finset.subset_union_left
      have hF_bd := hF₀ F hF_sup
      have hF_mem : MemLp (fun x ↦ ∑ k ∈ F, term k x) 2 μ :=
        MeasureTheory.memLp_finsetSum F fun k _ ↦ (memLp_two_anovaProdPoly hα k).ofReal.const_mul _
      rw [← hF_eval F (Finset.mem_union_right _ (Finset.mem_singleton_self k₀)), jacobiCoeff_def,
        ← integral_sub (integrable_mul_anovaProdPoly hα hs_mem k₀)
          (integrable_mul_anovaProdPoly hα hF_mem k₀)]
      have hint_sub : Integrable (fun x ↦ s_box x * ((anovaProdPoly d α k₀ x : ℝ) : ℂ) -
          (∑ k ∈ F, term k x) * ((anovaProdPoly d α k₀ x : ℝ) : ℂ)) μ :=
        (integrable_mul_anovaProdPoly hα hs_mem k₀).sub
          (integrable_mul_anovaProdPoly hα hF_mem k₀)
      have hnorm_le : ‖∫ x, (s_box x * ((anovaProdPoly d α k₀ x : ℝ) : ℂ) -
            (∑ k ∈ F, term k x) * ((anovaProdPoly d α k₀ x : ℝ) : ℂ)) ∂μ‖ ≤
          ∫ _x, (δ * C_k : ℝ) ∂μ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_ae hint_sub.norm (integrable_const _) ?_
        filter_upwards [ae_mem_Icc_prodJacobiMeasure d hα] with x hx
        have hxm : x ∈ box := fun i _ ↦ hx i
        have hdist : ‖s x - ∑ k ∈ F, term k x‖ ≤ δ := by
          simpa only [dist_eq_norm] using (hF_bd x hxm).le
        dsimp only [s_box]
        rw [Set.indicator_of_mem hxm, show s x * ((anovaProdPoly d α k₀ x : ℝ) : ℂ) -
            (∑ k ∈ F, term k x) * ((anovaProdPoly d α k₀ x : ℝ) : ℂ) =
            (s x - ∑ k ∈ F, term k x) * ((anovaProdPoly d α k₀ x : ℝ) : ℂ) by ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hdist (hΦ_bd x hxm) (abs_nonneg _) (by positivity)
      rw [integral_const, smul_eq_mul] at hnorm_le
      refine hnorm_le.trans ?_
      dsimp [δ, c_mass]
      calc μ.real Set.univ * (ε / (μ.real Set.univ * C_k + 1) * C_k)
          = ε * ((μ.real Set.univ * C_k) / (μ.real Set.univ * C_k + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hcm_pos).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    have hnorm0 : ‖jacobiCoeff α s_box k₀ - jacobiCoeff α h k₀‖ = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hdiff_zero ε hε)
        (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hdiff_zero_sq : weightedL2NormSqComplex d α (fun x ↦ h x - s_box x) = 0 := by
    have hp := hasSum_norm_sq_jacobiCoeff hα (hh_mem.sub hs_mem)
    change HasSum (fun k : Fin d → ℕ ↦ ‖jacobiCoeff α (fun x ↦ h x - s_box x) k‖ ^ 2)
      (weightedL2NormSqComplex d α (fun x ↦ h x - s_box x)) at hp
    have hterm0 : (fun k ↦ ‖jacobiCoeff α (fun x ↦ h x - s_box x) k‖ ^ 2) = fun _ ↦ 0 := by
      ext k; rw [jacobiCoeff_sub hα hh_mem hs_mem k, hcoeff_eq k, sub_self, norm_zero, sq, mul_zero]
    rw [hterm0] at hp
    exact hp.tsum_eq.symm.trans tsum_zero
  have hae_zero : (fun x ↦ h x - s_box x) =ᵐ[μ] 0 := by
    have hint_sq : Integrable (fun x ↦ ‖h x - s_box x‖ ^ 2) μ :=
      ((hh_mem.sub hs_mem).norm.integrable_mul (hh_mem.sub hs_mem).norm).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
    rw [weightedL2NormSqComplex_def,
      MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq] at hdiff_zero_sq
    filter_upwards [hdiff_zero_sq] with x hx
    simpa [sq_eq_zero_iff] using hx
  have hae_s : (fun x ↦ h x - s x) =ᵐ[μ] 0 := by
    filter_upwards [hae_zero, ae_mem_Icc_prodJacobiMeasure d hα] with x hx1 hx2
    have hxm : x ∈ box := fun i _ ↦ hx2 i
    simpa [s_box, Set.indicator_of_mem hxm] using hx1
  intro x hx
  have hcont_diff : ContinuousOn (fun y ↦ h y - s y) box := hh_cont.continuousOn.sub hs_cont
  have hzero := eqOn_Icc_of_ae_eq_prodJacobiMeasure hα hcont_diff hae_s hx
  exact sub_eq_zero.mp hzero

/-- Pointwise projection tail bound on `[-1, 1]^d` under the Weierstrass M-test. -/
theorem norm_sub_jacobiProj_le_tsum_on_Icc {d N m : ℕ} {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h)
    {B : (Fin d → ℕ) → ℝ} (hB_sum : Summable B)
    (hB_bd : ∀ (k : Fin d → ℕ) (x : Fin d → ℝ), (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      ‖jacobiCoeff α h k * ((anovaProdPoly d α k x : ℝ) : ℂ)‖ ≤ B k)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ‖h x - jacobiProj N m α h x‖ ≤
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m},
        ‖jacobiCoeff α h k.1 * ((anovaProdPoly d α k.1 x : ℝ) : ℂ)‖ := by
  classical
  let term : (Fin d → ℕ) → ℂ := fun k ↦ jacobiCoeff α h k * ((anovaProdPoly d α k x : ℝ) : ℂ)
  have hsum_term : Summable term :=
    (hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hB_bd k x hx).of_norm
  have hexp : h x = ∑' k : Fin d → ℕ, term k :=
    eq_tsum_jacobiCoeff_on_Icc hα hh_cont hB_sum hB_bd x hx
  have hadd := hsum_term.sum_add_tsum_compl (s := KNmdFinset d N m)
  rw [← jacobiProj_def N m α h x] at hadd
  let S : Set (Fin d → ℕ) := (KNmdFinset d N m : Set (Fin d → ℕ))
  have hcompl : (∑' k : ↥(Sᶜ), term k.1) =
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, term k.1 := by rfl
  change jacobiProj N m α h x + ∑' k : ↥(Sᶜ), term k.1 = ∑' k : Fin d → ℕ, term k at hadd
  rw [hcompl] at hadd
  have hdiff : h x - jacobiProj N m α h x =
      ∑' k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m}, term k.1 := by
    rw [hexp, ← hadd]; ring
  rw [hdiff]
  have hsum_sub : Summable (fun k : {k : Fin d → ℕ // k ∉ KNmdFinset d N m} ↦ ‖term k.1‖) :=
    (hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hB_bd k x hx).subtype _
  exact norm_tsum_le_tsum_norm hsum_sub

end UniformExpansion

end

end Papers.arxiv_2208_02891
