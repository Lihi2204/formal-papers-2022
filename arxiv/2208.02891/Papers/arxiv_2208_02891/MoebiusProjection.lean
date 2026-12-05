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

import Papers.arxiv_2208_02891.AnovaSpace
import Papers.arxiv_2208_02891.JacobiProjectionAPI
import Papers.arxiv_2208_02891.Stability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate Marginal Expectation and Möbius ANOVA Projection (`arXiv:2208.02891`)

This module constructs the coordinate marginal expectation `marginalProj` and the Möbius ANOVA
truncation operator `moebiusProj` on `[-1, 1]^d` with respect to `prodJacobiProbMeasure d α`.
They provide the `L^∞`-stable projection onto `{k : |supp k| ≤ m}` used in the `L^∞` part of
Theorem 3 (`\label{th:quality}`, Section 6) to bridge the sub-order orthogonality gap noted in
`Papers/arxiv_2208_02891/README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2208_02891.marginalProj`: coordinate marginal expectation `E_u`.
* `Papers.arxiv_2208_02891.continuous_marginalProj`, `norm_marginalProj_le`,
  `jacobiCoeff_marginalProj`: continuity, `L^∞` contraction, and Jacobi coefficient filter.
* `Papers.arxiv_2208_02891.moebiusProj`: Möbius ANOVA truncation `Q_m` onto `|supp k| ≤ m`.
* `Papers.arxiv_2208_02891.continuous_moebiusProj`, `norm_moebiusProj_le`,
  `jacobiCoeff_moebiusProj`, `jacobiProj_moebiusProj`: continuity, `(4 : ℝ)^d` `L^∞` bound,
  coefficient characterization, and exact preservation of `jacobiProj`.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators Nat
open MeasureTheory Polynomial

noncomputable section

private lemma continuous_merge {d : ℕ} (u : Finset (Fin d)) :
    Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ if i ∈ u then q.1 i else q.2 i) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ u
  · simp only [hi, ↓reduceIte]; exact (continuous_apply i).comp continuous_fst
  · simp only [hi, ↓reduceIte]; exact (continuous_apply i).comp continuous_snd

/-- Coordinate marginal expectation operator `E_u` against `prodJacobiProbMeasure d α`. -/
def marginalProj {d : ℕ} (u : Finset (Fin d)) (α : ℝ) (h : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, h (fun i ↦ if i ∈ u then x i else y i) ∂(prodJacobiProbMeasure d α)

/-- Unfolding equation for `marginalProj`. -/
theorem marginalProj_def {d : ℕ} (u : Finset (Fin d)) (α : ℝ) (h : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    marginalProj u α h x =
      ∫ y : Fin d → ℝ, h (fun i ↦ if i ∈ u then x i else y i) ∂(prodJacobiProbMeasure d α) := by
  unfold marginalProj; rfl

/-- Continuity of `marginalProj u α h` for continuous globally-bounded `h`. -/
theorem continuous_marginalProj {d : ℕ} (u : Finset (Fin d)) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ} (hh_bd : ∀ z, ‖h z‖ ≤ M) :
    Continuous (marginalProj u α h) := by
  let _ : IsProbabilityMeasure (prodJacobiProbMeasure d α) :=
    isProbabilityMeasure_prodJacobiProbMeasure d hα
  rw [show marginalProj u α h = _ from funext (marginalProj_def u α h)]
  refine MeasureTheory.continuous_of_dominated
    (F := fun (x y : Fin d → ℝ) ↦ h (fun i ↦ if i ∈ u then x i else y i)) (bound := fun _ ↦ M)
    (fun x ↦ (hh_cont.comp (continuous_pi fun i ↦ by
      by_cases hi : i ∈ u <;> simp only [hi, ↓reduceIte]
      · exact continuous_const
      · exact continuous_apply i)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ hh_bd _)
    (integrable_const M) (Filter.Eventually.of_forall fun y ↦ ?_)
  refine hh_cont.comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i ∈ u
  · simp [hi, continuous_apply i]
  · simp [hi, continuous_const]

/-- `L^∞` contraction of `marginalProj` on `[-1, 1]^d`. -/
theorem norm_marginalProj_le {d : ℕ} (u : Finset (Fin d)) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ}
    (hh_bd : ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) → ‖h z‖ ≤ M)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ‖marginalProj u α h x‖ ≤ M := by
  let _ : IsProbabilityMeasure (prodJacobiProbMeasure d α) :=
    isProbabilityMeasure_prodJacobiProbMeasure d hα
  rw [marginalProj_def]
  have hint : Integrable (fun y : Fin d → ℝ ↦ h (fun i ↦ if i ∈ u then x i else y i))
      (prodJacobiProbMeasure d α) := by
    have hcont : Continuous (fun y : Fin d → ℝ ↦ h (fun i ↦ if i ∈ u then x i else y i)) :=
      hh_cont.comp (continuous_pi fun i ↦ by
        by_cases hi : i ∈ u <;> simp only [hi, ↓reduceIte]
        · exact continuous_const
        · exact continuous_apply i)
    refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_mem_Icc_prodJacobiProbMeasure d hα] with y hy
    exact hh_bd _ fun i ↦ by by_cases hi : i ∈ u <;> simp [hi, hx i, hy i]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y, ‖h (fun i ↦ if i ∈ u then x i else y i)‖ ∂(prodJacobiProbMeasure d α)
      ≤ ∫ _y, M ∂(prodJacobiProbMeasure d α) := by
        refine integral_mono_ae hint.norm (integrable_const M) ?_
        filter_upwards [ae_mem_Icc_prodJacobiProbMeasure d hα] with y hy
        exact hh_bd _ fun i ↦ by by_cases hi : i ∈ u <;> simp [hi, hx i, hy i]
    _ = M := by simp [probReal_univ]

private lemma map_merge_prodJacobiProbMeasure {d : ℕ} (u : Finset (Fin d)) {α : ℝ} (hα : -1 < α) :
    ((prodJacobiProbMeasure d α).prod (prodJacobiProbMeasure d α)).map
        (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ if i ∈ u then q.1 i else q.2 i) =
      prodJacobiProbMeasure d α := by
  let ν := symmJacobiProbMeasure α
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_symmJacobiProbMeasure hα
  let _ : IsProbabilityMeasure (prodJacobiProbMeasure d α) :=
    isProbabilityMeasure_prodJacobiProbMeasure d hα
  symm
  rw [prodJacobiProbMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      fun i ↦ if i ∈ u then q.1 i else q.2 i) := (continuous_merge u).measurable
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hm hpi_meas]
  let A : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ if i ∈ u then s i else Set.univ
  let B : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ if i ∈ u then Set.univ else s i
  have hpre : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      fun i ↦ if i ∈ u then q.1 i else q.2 i) ⁻¹' (Set.univ.pi s) = A ×ˢ B := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, A, B]
    constructor
    · intro hxy
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hi : i ∈ u <;> simp [hi]
      · simpa [hi] using hxy i
      · simpa [hi] using hxy i
    · rintro ⟨hx, hy⟩ i
      by_cases hi : i ∈ u <;> [simpa [hi] using hx i; simpa [hi] using hy i]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ u <;> simp [hi, measure_univ]

/-- Jacobi coefficient characterization of `marginalProj`: keeps coefficients with
`Function.coeffSupp k ⊆ u` and annihilates all others. -/
theorem jacobiCoeff_marginalProj {d : ℕ} (u : Finset (Fin d)) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ} (hh_bd : ∀ z, ‖h z‖ ≤ M)
    (k : Fin d → ℕ) :
    jacobiCoeff α (marginalProj u α h) k =
      if Function.coeffSupp k ⊆ u then jacobiCoeff α h k else 0 := by
  classical
  let μ := Polynomial.jacobiMeasure α α
  let _ : IsFiniteMeasure μ := Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  let ν := symmJacobiProbMeasure α
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_symmJacobiProbMeasure hα
  let _ : IsProbabilityMeasure (prodJacobiProbMeasure d α) :=
    isProbabilityMeasure_prodJacobiProbMeasure d hα
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  have hh_mem : MemLp h 2 (prodJacobiMeasure d α) := memLp_two_of_continuous hα hh_cont
  by_cases hk : Function.coeffSupp k ⊆ u
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hk hc, jacobiCoeff_def, jacobiCoeff_def]
    have hΦ_merge : ∀ x y : Fin d → ℝ,
        anovaProdPoly d α k x = anovaProdPoly d α k (fun i ↦ if i ∈ u then x i else y i) := by
      intro x y
      rw [anovaProdPoly_def, anovaProdPoly_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ u
      · simp [hi]
      · have hki : k i = 0 := by
          by_contra hne; exact hi (hk ((Function.mem_coeffSupp_iff k i).mpr hne))
        simp [hi, hki, pTilde_eval, Polynomial.jacobiPoly_zero]
    let Φc : (Fin d → ℝ) → ℂ := fun x ↦ ((anovaProdPoly d α k x : ℝ) : ℂ)
    have hint_F : Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        h (fun i ↦ if i ∈ u then q.1 i else q.2 i) * Φc q.1)
        ((prodJacobiProbMeasure d α).prod (prodJacobiProbMeasure d α)) := by
      have hΦ_mem : MemLp (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ Φc q.1) 2
          ((prodJacobiProbMeasure d α).prod (prodJacobiProbMeasure d α)) := by
        have hcomp : MemLp Φc 2 (prodJacobiProbMeasure d α) := by
          have h1 : MemLp (anovaProdPoly d α k) 2 (prodJacobiMeasure d α) :=
            memLp_two_anovaProdPoly hα k
          rw [prodJacobiProbMeasure_eq_smul d hα]
          exact (h1.smul_measure ENNReal.ofReal_lt_top.ne).ofReal
        exact hcomp.comp_measurePreserving measurePreserving_fst
      have hmerge_mem : MemLp (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
          h (fun i ↦ if i ∈ u then q.1 i else q.2 i)) 2
          ((prodJacobiProbMeasure d α).prod (prodJacobiProbMeasure d α)) :=
        MemLp.of_bound (hh_cont.comp (continuous_merge u)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun q ↦ hh_bd _)
      exact (hΦ_mem.integrable_mul hmerge_mem).congr
        (Filter.Eventually.of_forall fun q ↦ by simp [Pi.mul_apply, mul_comm])
    have hsmul_int : ∀ F : (Fin d → ℝ) → ℂ,
        ∫ x, F x ∂(prodJacobiMeasure d α) =
          (hAlpha α 0) ^ d * ∫ x, F x ∂(prodJacobiProbMeasure d α) := fun F ↦ by
      have hh0 : 0 < hAlpha α 0 := hAlpha_pos hα 0
      rw [prodJacobiProbMeasure_eq_smul d hα, integral_smul_measure, Complex.real_smul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hh0 d).le)]
      have hne : ((hAlpha α 0 : ℂ) ^ d) ≠ 0 :=
        pow_ne_zero d (Complex.ofReal_ne_zero.mpr hh0.ne')
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hsmul_int, hsmul_int]
    congr 1
    have hpull : (fun x ↦ marginalProj u α h x * Φc x) = fun x ↦
        ∫ y, h (fun i ↦ if i ∈ u then x i else y i) * Φc x ∂(prodJacobiProbMeasure d α) := by
      ext x; rw [marginalProj_def, integral_mul_const]
    rw [hpull, ← MeasureTheory.integral_prod _ hint_F]
    have heq_int : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        h (fun i ↦ if i ∈ u then q.1 i else q.2 i) * Φc q.1) =
        fun q ↦ h (fun i ↦ if i ∈ u then q.1 i else q.2 i) *
          Φc (fun i ↦ if i ∈ u then q.1 i else q.2 i) := by
      ext ⟨x, y⟩; simp [Φc, ← hΦ_merge x y]
    rw [heq_int]
    have hm_merge : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        fun i ↦ if i ∈ u then q.1 i else q.2 i) := (continuous_merge u).measurable
    have hprod_int : Integrable (fun z : Fin d → ℝ ↦ h z * Φc z) (prodJacobiProbMeasure d α) := by
      have h1 : Integrable (fun z : Fin d → ℝ ↦ h z * Φc z) (prodJacobiMeasure d α) :=
        ((hh_mem.integrable_mul (memLp_two_anovaProdPoly hα k).ofReal).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl))
      rw [prodJacobiProbMeasure_eq_smul d hα]
      exact h1.smul_measure ENNReal.ofReal_lt_top.ne
    have hprod_aesm : AEStronglyMeasurable (fun z : Fin d → ℝ ↦ h z * Φc z)
        (((prodJacobiProbMeasure d α).prod (prodJacobiProbMeasure d α)).map
          (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ if i ∈ u then q.1 i else q.2 i)) := by
      rw [map_merge_prodJacobiProbMeasure u hα]; exact hprod_int.aestronglyMeasurable
    rw [← MeasureTheory.integral_map hm_merge.aemeasurable hprod_aesm,
      map_merge_prodJacobiProbMeasure u hα]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk]
    obtain ⟨j₀, hj₀_k, hj₀_u⟩ := Finset.not_subset.mp hk
    have hk0 : k j₀ ≠ 0 := (Function.mem_coeffSupp_iff k j₀).mp hj₀_k
    cases d with
    | zero => exact Fin.elim0 j₀
    | succ n =>
      let mp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ μ) j₀
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀
      have hm_cont := continuous_marginalProj u hα hh_cont hh_bd
      let mg := marginalProj u α h
      have hmg_const : ∀ x₁ x₂ : Fin (n + 1) → ℝ, (∀ i ≠ j₀, x₁ i = x₂ i) →
          mg x₁ = mg x₂ := fun x₁ x₂ hne ↦ by
        dsimp [mg]; rw [marginalProj_def, marginalProj_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        refine congrArg h (funext fun i ↦ ?_)
        by_cases hi : i ∈ u
        · have hin : i ≠ j₀ := fun heq ↦ hj₀_u (heq ▸ hi)
          simp [hi, hne i hin]
        · simp [hi]
      rw [jacobiCoeff_def, prodJacobiMeasure_def]
      have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = j₀.insertNth p.1 p.2 :=
        fun _ ↦ rfl
      have hrew : ∫ z : ℝ × (Fin n → ℝ),
            mg (e.symm z) * ((anovaProdPoly (n + 1) α k (e.symm z) : ℝ) : ℂ)
            ∂(μ.prod (Measure.pi fun _ : Fin n ↦ μ)) =
          ∫ z : ℝ × (Fin n → ℝ),
            (((pTilde α (k j₀)).eval z.1 : ℝ) : ℂ) *
              (mg (j₀.insertNth 0 z.2) *
                ((∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (z.2 i) : ℝ) : ℂ))
            ∂(μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [he_symm]
        have hmg_eq : mg (j₀.insertNth z.1 z.2) = mg (j₀.insertNth 0 z.2) :=
          hmg_const _ _ fun i hi ↦ by
            obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove]
        have hprod_eq : anovaProdPoly (n + 1) α k (j₀.insertNth z.1 z.2) =
            (pTilde α (k j₀)).eval z.1 *
              ∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (z.2 i) := by
          rw [anovaProdPoly_def, Fin.prod_univ_succAbove _ j₀]
          simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [hmg_eq, hprod_eq]; push_cast; ring
      have hint_prod : Integrable (fun z : ℝ × (Fin n → ℝ) ↦
          (((pTilde α (k j₀)).eval z.1 : ℝ) : ℂ) *
            (mg (j₀.insertNth 0 z.2) *
              ((∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (z.2 i) : ℝ) : ℂ)))
          (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
        have h1 : Integrable (fun t : ℝ ↦ (((pTilde α (k j₀)).eval t : ℝ) : ℂ)) μ :=
          (Polynomial.integrable_of_continuousOn_jacobiMeasure hα hα
            ((pTilde α (k j₀)).continuous.continuousOn)).ofReal
        have hmg_bd : ∀ z, ‖mg z‖ ≤ M := fun z ↦ by
          dsimp [mg]; rw [marginalProj_def]
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ y, ‖h (fun i ↦ if i ∈ u then z i else y i)‖ ∂(prodJacobiProbMeasure (n + 1) α)
              ≤ ∫ _y, M ∂(prodJacobiProbMeasure (n + 1) α) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const M) (Filter.Eventually.of_forall fun _ ↦ hh_bd _)
            _ = M := by simp [probReal_univ]
        have h2 : Integrable (fun w : Fin n → ℝ ↦
            mg (j₀.insertNth 0 w) *
              ((∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (w i) : ℝ) : ℂ))
            (Measure.pi fun _ : Fin n ↦ μ) := by
          have hp_int : Integrable (fun w : Fin n → ℝ ↦
              |∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (w i)|)
              (Measure.pi fun _ : Fin n ↦ μ) := by
            have heq_abs : (fun w : Fin n → ℝ ↦
                |∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (w i)|) =
                fun w ↦ ∏ i : Fin n, |(pTilde α (k (j₀.succAbove i))).eval (w i)| := by
              ext w; exact Finset.abs_prod Finset.univ _
            rw [heq_abs]
            exact Integrable.fintype_prod fun i ↦
              Polynomial.integrable_of_continuousOn_jacobiMeasure hα hα
                ((pTilde α (k (j₀.succAbove i))).continuous.abs.continuousOn)
          have hcont2 : Continuous (fun w : Fin n → ℝ ↦
              mg (j₀.insertNth 0 w) *
                ((∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (w i) : ℝ) : ℂ)) :=
            (hm_cont.comp (by fun_prop)).mul (by fun_prop)
          refine (hp_int.const_mul (max M 0)).mono' hcont2.aestronglyMeasurable
            (Filter.Eventually.of_forall fun w ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul ((hmg_bd _).trans (le_max_left M 0)) le_rfl (abs_nonneg _)
            (le_max_right M 0)
        exact h1.mul_prod h2
      have hconv : (fun x : Fin (n + 1) → ℝ ↦ mg x * ((anovaProdPoly (n + 1) α k x : ℝ) : ℂ)) =
          fun x ↦ (fun z : ℝ × (Fin n → ℝ) ↦
            mg (e.symm z) * ((anovaProdPoly (n + 1) α k (e.symm z) : ℝ) : ℂ))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀ x) := by
        ext x; simp [e]
      change ∫ x : Fin (n + 1) → ℝ,
          mg x * ((anovaProdPoly (n + 1) α k x : ℝ) : ℂ) ∂(Measure.pi fun _ ↦ μ) = 0
      rw [hconv, mp.integral_comp' (g := fun z : ℝ × (Fin n → ℝ) ↦
          mg (e.symm z) * ((anovaProdPoly (n + 1) α k (e.symm z) : ℝ) : ℂ)),
        hrew, MeasureTheory.integral_prod _ hint_prod]
      have hinner : (∫ t : ℝ, (((pTilde α (k j₀)).eval t : ℝ) : ℂ) ∂μ) = 0 := by
        rw [integral_complex_ofReal]
        have h1d := Polynomial.integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hα (k j₀) 0
        have hp0 : (pTilde α 0).eval = fun _ ↦ (Real.sqrt (hAlpha α 0))⁻¹ := by
          ext t; simp [pTilde_eval, Polynomial.jacobiPoly_zero]
        have h0_eq : (∫ t : ℝ, (pTilde α (k j₀)).eval t ∂μ) =
            Real.sqrt (hAlpha α 0) *
              ∫ t : ℝ, (Polynomial.orthonormalJacobiPoly α α (k j₀)).eval t *
                (Polynomial.orthonormalJacobiPoly α α 0).eval t ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          have hsq_pos : Real.sqrt (hAlpha α 0) ≠ 0 :=
            (Real.sqrt_pos.mpr (hAlpha_pos hα 0)).ne'
          simp only [← pTilde_def, congrFun hp0 t]
          field_simp [hsq_pos]
        rw [h0_eq, h1d, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, mul_zero, Complex.ofReal_zero]
      have hprod_split : ∫ x : ℝ, ∫ y : Fin n → ℝ, (((pTilde α (k j₀)).eval x : ℝ) : ℂ) *
            (mg (j₀.insertNth 0 y) *
              ((∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (y i) : ℝ) : ℂ))
            ∂(Measure.pi fun _ ↦ μ) ∂μ =
          (∫ x : ℝ, (((pTilde α (k j₀)).eval x : ℝ) : ℂ) ∂μ) *
            ∫ y : Fin n → ℝ, mg (j₀.insertNth 0 y) *
              ((∏ i : Fin n, (pTilde α (k (j₀.succAbove i))).eval (y i) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ μ) := by
        simp_rw [integral_const_mul, integral_mul_const]
      rw [hprod_split, hinner, zero_mul]

/-- Möbius ANOVA truncation operator `Q_m` projecting onto `{k : |supp k| ≤ m}`. -/
def moebiusProj (d m : ℕ) (α : ℝ) (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  if d ≤ m then h x
  else ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m),
    (((-1 : ℤ) ^ (m - u.card) *
        (((d - m - 1 + (m - u.card)).choose (m - u.card) : ℕ) : ℤ) : ℤ) : ℂ) *
      marginalProj u α h x

/-- Unfolding equation for `moebiusProj`. -/
theorem moebiusProj_def (d m : ℕ) (α : ℝ) (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    moebiusProj d m α h x = if d ≤ m then h x else
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m),
        (((-1 : ℤ) ^ (m - u.card) *
            (((d - m - 1 + (m - u.card)).choose (m - u.card) : ℕ) : ℤ) : ℤ) : ℂ) *
          marginalProj u α h x := by
  unfold moebiusProj; rfl

/-- Continuity of `moebiusProj d m α h` for continuous globally-bounded `h`. -/
theorem continuous_moebiusProj (d m : ℕ) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ} (hh_bd : ∀ z, ‖h z‖ ≤ M) :
    Continuous (moebiusProj d m α h) := by
  rw [show moebiusProj d m α h = _ from funext (moebiusProj_def d m α h)]
  by_cases hdm : d ≤ m
  · simp [hdm, hh_cont]
  · simp only [hdm, ↓reduceIte]
    exact continuous_finsetSum _ fun u _ ↦
      continuous_const.mul (continuous_marginalProj u hα hh_cont hh_bd)

/-- `L^∞` bound on `moebiusProj d m α h` with factor `(4 : ℝ) ^ d` depending only on `d`. -/
theorem norm_moebiusProj_le (d m : ℕ) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ} (hM : 0 ≤ M)
    (hh_bd : ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) → ‖h z‖ ≤ M)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ‖moebiusProj d m α h x‖ ≤ (4 : ℝ) ^ d * M := by
  rw [moebiusProj_def]
  by_cases hdm : d ≤ m
  · simp only [hdm, ↓reduceIte]
    exact (hh_bd x hx).trans (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))
  · simp only [hdm, ↓reduceIte]
    have hterm : ∀ u ∈ Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m),
        ‖(((-1 : ℤ) ^ (m - u.card) *
            (((d - m - 1 + (m - u.card)).choose (m - u.card) : ℕ) : ℤ) : ℤ) : ℂ) *
          marginalProj u α h x‖ ≤ (2 : ℝ) ^ d * M := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [norm_mul, Complex.norm_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hch : (((d - m - 1 + (m - u.card)).choose (m - u.card) : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
        have h1 : (d - m - 1 + (m - u.card)).choose (m - u.card) ≤
            2 ^ (d - m - 1 + (m - u.card)) := Nat.choose_le_two_pow _ _
        have h2 : d - m - 1 + (m - u.card) ≤ d := by omega
        exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
      exact mul_le_mul hch (norm_marginalProj_le u hα hh_cont hh_bd hx)
        (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m)).card : ℝ) ≤
        (2 : ℝ) ^ d := by
      have hc := Finset.card_filter_le (Finset.univ : Finset (Finset (Fin d)))
        (fun u ↦ u.card ≤ m)
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hc
      exact_mod_cast hc
    calc ((Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m)).card : ℝ) * ((2 : ℝ) ^ d * M)
        ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * M) := by gcongr
      _ = (4 : ℝ) ^ d * M := by rw [← mul_assoc, ← mul_pow]; norm_num

private lemma sum_alternating_choose_eq_one (r₁ t : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
      (-1 : ℝ) ^ (t - j) * ((r₁ + 1 + t).choose j : ℝ) *
        ((r₁ + (t - j)).choose (t - j) : ℝ) = 1 := by
  let f : ℕ → ℝ := fun l ↦
    (-1 : ℝ) ^ l * ((r₁ + 1 + t).choose (t - l) : ℝ) * ((r₁ + l).choose l : ℝ)
  have href : ∑ j ∈ Finset.range (t + 1),
        (-1 : ℝ) ^ (t - j) * ((r₁ + 1 + t).choose j : ℝ) *
          ((r₁ + (t - j)).choose (t - j) : ℝ) =
      ∑ j ∈ Finset.range (t + 1), f (t + 1 - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : t - (t - j) = j := by omega
    dsimp [f]; simp only [h2]
  rw [href, Finset.sum_range_reflect f (t + 1)]
  have hterm : ∀ l ∈ Finset.range (t + 1),
      f l = Ring.choose (-((r₁ + 1 : ℕ) : ℝ)) l * Ring.choose ((r₁ + 1 + t : ℕ) : ℝ) (t - l) := by
    intro l _
    dsimp [f]
    have hneg := Ring.choose_neg ((r₁ + 1 : ℕ) : ℝ) l
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
    have h1 : ((r₁ + 1 : ℕ) : ℝ) + (l : ℝ) - 1 = ((r₁ + l : ℕ) : ℝ) := by push_cast; ring
    rw [h1, Ring.choose_natCast] at hneg
    rw [Ring.choose_natCast]
    have hneg' := congrArg ((-1 : ℝ) ^ l * ·) hneg
    have hsq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← mul_assoc ((-1 : ℝ) ^ l), hsq, one_mul] at hneg'
    calc (-1 : ℝ) ^ l * ((r₁ + 1 + t).choose (t - l) : ℝ) * ((r₁ + l).choose l : ℝ)
        = (-1 : ℝ) ^ l * ((r₁ + 1 + t).choose (t - l) : ℝ) *
            ((-1 : ℝ) ^ l * Ring.choose (-((r₁ + 1 : ℕ) : ℝ)) l) := by rw [← hneg']
      _ = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * Ring.choose (-((r₁ + 1 : ℕ) : ℝ)) l *
            ((r₁ + 1 + t).choose (t - l) : ℝ) := by ring
      _ = Ring.choose (-((r₁ + 1 : ℕ) : ℝ)) l * ((r₁ + 1 + t).choose (t - l) : ℝ) := by
            rw [hsq, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose (-((r₁ + 1 : ℕ) : ℝ)) a * Ring.choose ((r₁ + 1 + t : ℕ) : ℝ) b),
    ← Ring.add_choose_eq t (Commute.all (-((r₁ + 1 : ℕ) : ℝ)) ((r₁ + 1 + t : ℕ) : ℝ))]
  have hsum_cast : -((r₁ + 1 : ℕ) : ℝ) + ((r₁ + 1 + t : ℕ) : ℝ) = (t : ℝ) := by
    push_cast; ring
  rw [hsum_cast, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Jacobi coefficient characterization of `moebiusProj d m α h`. -/
theorem jacobiCoeff_moebiusProj (d m : ℕ) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ} (hh_bd : ∀ z, ‖h z‖ ≤ M)
    (k : Fin d → ℕ) :
    jacobiCoeff α (moebiusProj d m α h) k =
      if (Function.coeffSupp k).card ≤ m then jacobiCoeff α h k else 0 := by
  classical
  let _ : IsFiniteMeasure (prodJacobiMeasure d α) := isFiniteMeasure_prodJacobiMeasure d hα
  by_cases hdm : d ≤ m
  · have hk_le : (Function.coeffSupp k).card ≤ m :=
      (Finset.card_le_univ _).trans (by simpa [Fintype.card_fin] using hdm)
    have hmeq : moebiusProj d m α h = h := funext fun x ↦ by
      rw [moebiusProj_def, ite_eq_left_iff.mpr fun hc ↦ absurd hdm hc]
    rw [hmeq, ite_eq_left_iff.mpr fun hc ↦ absurd hk_le hc]
  · let U_m := Finset.univ.filter (fun u : Finset (Fin d) ↦ u.card ≤ m)
    let c : Finset (Fin d) → ℂ := fun u ↦
      (((-1 : ℤ) ^ (m - u.card) *
          (((d - m - 1 + (m - u.card)).choose (m - u.card) : ℕ) : ℤ) : ℤ) : ℂ)
    have hrew : moebiusProj d m α h = fun x ↦ ∑ u ∈ U_m, c u * marginalProj u α h x := by
      ext x; rw [moebiusProj_def]; simp [hdm, U_m, c]
    have hint_u : ∀ u ∈ U_m, Integrable (fun x ↦
        (c u * marginalProj u α h x) * ((anovaProdPoly d α k x : ℝ) : ℂ))
        (prodJacobiMeasure d α) := fun u _ ↦
      (((memLp_two_of_continuous hα (continuous_marginalProj u hα hh_cont hh_bd)).const_mul
          (c u)).integrable_mul (memLp_two_anovaProdPoly hα k).ofReal).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [jacobiCoeff_def, hrew]
    have hfun_sum : (fun x ↦ (∑ u ∈ U_m, c u * marginalProj u α h x) *
        ((anovaProdPoly d α k x : ℝ) : ℂ)) =
        fun x ↦ ∑ u ∈ U_m, (c u * marginalProj u α h x) * ((anovaProdPoly d α k x : ℝ) : ℂ) := by
      ext x; rw [Finset.sum_mul]
    rw [hfun_sum, integral_finsetSum U_m hint_u]
    have hterm_u : ∀ u ∈ U_m,
        ∫ x, (c u * marginalProj u α h x) * ((anovaProdPoly d α k x : ℝ) : ℂ)
          ∂(prodJacobiMeasure d α) =
          if Function.coeffSupp k ⊆ u then c u * jacobiCoeff α h k else 0 := fun u _ ↦ by
      have hmul_assoc : (fun x ↦ (c u * marginalProj u α h x) *
          ((anovaProdPoly d α k x : ℝ) : ℂ)) =
          fun x ↦ c u * (marginalProj u α h x * ((anovaProdPoly d α k x : ℝ) : ℂ)) := by
        ext x; ring
      rw [hmul_assoc, integral_const_mul, ← jacobiCoeff_def,
        jacobiCoeff_marginalProj u hα hh_cont hh_bd k]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm_u]
    by_cases hk : (Function.coeffSupp k).card ≤ m
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hk hc]
      let v := Function.coeffSupp k
      let V := U_m.filter (fun u : Finset (Fin d) ↦ v ⊆ u)
      have hv_le : v.card ≤ m := hk
      have hsum_V : (∑ u ∈ U_m, if v ⊆ u then c u * jacobiCoeff α h k else 0) =
          (∑ u ∈ V, c u) * jacobiCoeff α h k := by
        have hV : ∑ u ∈ V, c u = ∑ u ∈ U_m, if v ⊆ u then c u else 0 := Finset.sum_filter _ _
        rw [hV, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      rw [hsum_V]
      have hcoeff_one : ∑ u ∈ V, c u = 1 := by
        let r₁ : ℕ := d - m - 1
        let t : ℕ := m - v.card
        have hr₁_eq : d - v.card = r₁ + 1 + t := by dsimp [r₁, t]; omega
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := V) (t := Finset.range (t + 1)) (g := fun u : Finset (Fin d) ↦ u.card - v.card)
          (fun u hu ↦ by
            simp only [V, U_m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have hvc : v.card ≤ u.card := Finset.card_le_card hu.2
            exact Finset.mem_range.mpr (by dsimp [t]; omega)) c
        rw [← hfib]
        have hcard_j : ∀ j ∈ Finset.range (t + 1),
            (V.filter fun u ↦ u.card - v.card = j).card = (r₁ + 1 + t).choose j := by
          intro j hj
          have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hbij : (V.filter fun u ↦ u.card - v.card = j).card =
              ((Finset.univ \ v).powersetCard j).card := by
            refine Finset.card_bij (fun u _ ↦ u \ v) ?_ ?_ ?_
            · intro u hu
              rw [Finset.mem_filter] at hu
              simp only [V, U_m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ u) le_rfl, ?_⟩
              rw [Finset.card_sdiff_of_subset hu.1.2, hu.2]
            · intro u₁ hu₁ u₂ hu₂ heq
              rw [Finset.mem_filter] at hu₁ hu₂
              simp only [V, U_m, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              rw [← Finset.union_sdiff_of_subset hu₁.1.2, ← Finset.union_sdiff_of_subset hu₂.1.2,
                heq]
            · intro w hw
              rw [Finset.mem_powersetCard] at hw
              have hdisj : Disjoint v w := disjoint_sdiff_self_right.mono_right hw.1
              refine ⟨v ∪ w, ?_, ?_⟩
              · simp only [V, U_m, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [Finset.card_union_of_disjoint hdisj, hw.2]
                refine ⟨⟨by dsimp [t] at hjt; omega, Finset.subset_union_left⟩, by omega⟩
              · exact Finset.union_sdiff_cancel_left hdisj
          rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ v),
            Finset.card_univ, Fintype.card_fin, hr₁_eq]
        have hsum_j : ∑ j ∈ Finset.range (t + 1), ∑ u ∈ V with u.card - v.card = j, c u =
            ((∑ j ∈ Finset.range (t + 1),
              (-1 : ℝ) ^ (t - j) * ((r₁ + 1 + t).choose j : ℝ) *
                ((r₁ + (t - j)).choose (t - j) : ℝ) : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hconst : ∀ u ∈ V.filter (fun u ↦ u.card - v.card = j),
              c u = ((-1 : ℝ) ^ (t - j) * ((r₁ + (t - j)).choose (t - j) : ℝ) : ℂ) := by
            intro u hu
            rw [Finset.mem_filter] at hu
            simp only [V, U_m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have hvc : v.card ≤ u.card := Finset.card_le_card hu.1.2
            have hm_eq : m - u.card = t - j := by dsimp [t]; omega
            dsimp [c, r₁]; rw [hm_eq]; push_cast; rfl
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_j j hj]
          push_cast; ring
        rw [hsum_j, sum_alternating_choose_eq_one r₁ t, Complex.ofReal_one]
      rw [hcoeff_one, one_mul]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      simp only [U_m, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ite_eq_right_iff.mpr fun hsub ↦ absurd ?_ hk
      exact (Finset.card_le_card hsub).trans hu

/-- Exact preservation of `jacobiProj` under `moebiusProj`. -/
theorem jacobiProj_moebiusProj (d N m : ℕ) {α : ℝ} (hα : -1 < α)
    {h : (Fin d → ℝ) → ℂ} (hh_cont : Continuous h) {M : ℝ} (hh_bd : ∀ z, ‖h z‖ ≤ M)
    (x : Fin d → ℝ) :
    jacobiProj N m α (moebiusProj d m α h) x = jacobiProj N m α h x := by
  rw [jacobiProj_def, jacobiProj_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_KNmdFinset_iff] at hk
  rw [jacobiCoeff_moebiusProj d m hα hh_cont hh_bd k,
    ite_eq_left_iff.mpr fun hc ↦ absurd hk.1 hc]

end

end Papers.arxiv_2208_02891
