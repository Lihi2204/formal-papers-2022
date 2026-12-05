module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11473.StudentizedJacobian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Normalization Integral and Base Density on the Studentized Domain

This module formalizes in Lean with standard axioms the exact evaluation of the normalization
integral $I_{n-2} = \int_{\mathbf{B}_{n-2}} g_{n-2}(t)^{-1/2}\,dt$ and the normalization of the
base density $\tilde{g}(t) = I_{n-2}^{-1} g_{n-2}(t)^{-1/2}$ on $\mathbf{B}_{n-2}$ (Lemma 2).

## Main declarations
* `Papers.arxiv_2207_11473.studentizedBaseConst`,
  `Papers.arxiv_2207_11473.studentizedBaseConst_def`,
  `Papers.arxiv_2207_11473.studentizedBaseConst_pos`: the normalization constant
  $I_{n-2} = \frac{2\pi^{(n-1)/2}}{n!\,\Gamma((n-1)/2)}$.
* `Papers.arxiv_2207_11473.studentizedBaseDensity`,
  `Papers.arxiv_2207_11473.studentizedBaseDensity_def`: the normalized base density $\tilde{g}$.
* `Papers.arxiv_2207_11473.lemma2_integral_studentizedDomain`: integrability and exact integral
  evaluation $\int_{\mathbf{B}_{n-2}} g_{n-2}(t)^{-1/2}\,dt = I_{n-2}$ (Lemma 2).
* `Papers.arxiv_2207_11473.integral_studentizedBaseDensity_eq_one`: integrability and unit
  integral of $\tilde{g}$ on $\mathbf{B}_{n-2}$.

## Source correspondence
`main.tex`:
* Section 4, Lemma 2 and $\tilde{g}$, lines 444--457: `studentizedBaseConst`,
  `studentizedBaseDensity`, `lemma2_integral_studentizedDomain`,
  `integral_studentizedBaseDensity_eq_one`.

## Formalization Notes
None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2207_11473

/-! ### Lemma 2: Normalization Integral `I_{n-2}` and Base Density `g̃` -/

/-- The normalization constant $I_{n-2} = \frac{2\pi^{(n-1)/2}}{n!\,\Gamma((n-1)/2)}$ of Lemma 2. -/
def studentizedBaseConst (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) - 1) / 2) /
    ((Nat.factorial n : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2))

/-- Definitional unfolding of `studentizedBaseConst`. -/
theorem studentizedBaseConst_def (n : ℕ) :
    studentizedBaseConst n =
      2 * Real.pi ^ (((n : ℝ) - 1) / 2) /
        ((Nat.factorial n : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2)) := by
  unfold studentizedBaseConst; rfl

/-- Positivity of `studentizedBaseConst n` for `3 ≤ n`. -/
theorem studentizedBaseConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < studentizedBaseConst n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [studentizedBaseConst_def]
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)) (mul_pos hf hg)

/-- The normalized base density $\tilde{g}(t) = I_{n-2}^{-1} g_{n-2}(t)^{-1/2}$ on
$\mathbf{B}_{n-2}$. -/
def studentizedBaseDensity (n : ℕ) (t : Fin (n - 2) → ℝ) : ℝ :=
  (studentizedBaseConst n)⁻¹ * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `studentizedBaseDensity`. -/
theorem studentizedBaseDensity_def (n : ℕ) (t : Fin (n - 2) → ℝ) :
    studentizedBaseDensity n t =
      (studentizedBaseConst n)⁻¹ * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) := by
  unfold studentizedBaseDensity; rfl

private lemma bijOn_studentizedTransform1Inv_chamber {n : ℕ} (hn : 3 ≤ n) :
    Set.BijOn (studentizedTransform1Inv (n := n))
      (studentizedStrictDomain n ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ))) (orderedStrictChamber n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, w₁, w₂⟩ ⟨ht, _, hw₂⟩
    rw [orderedStrictChamber_def]
    have hres := sphereResidual_pos_of_mem_studentizedStrictDomain ht (n - 2) le_rfl
    have hlam : StrictMono (lambdaTilde t) := (strictMono_lambdaTilde_iff hn hres.le).mpr ht
    intro i j hij
    rw [studentizedTransform1Inv_def]
    linarith [mul_lt_mul_of_pos_left (hlam hij) hw₂]
  · rintro ⟨t₁, w₁₁, w₂₁⟩ ⟨ht₁, _, hw₂₁⟩ ⟨t₂, w₁₂, w₂₂⟩ ⟨ht₂, _, hw₂₂⟩ heq
    have hres₁ := (sphereResidual_pos_of_mem_studentizedStrictDomain ht₁ (n - 2) le_rfl).le
    have hres₂ := (sphereResidual_pos_of_mem_studentizedStrictDomain ht₂ (n - 2) le_rfl).le
    rw [← studentizedTransform1_studentizedTransform1Inv hn hres₁ hw₂₁,
      ← studentizedTransform1_studentizedTransform1Inv hn hres₂ hw₂₂, heq]
  · intro x hx
    rw [orderedStrictChamber_def] at hx
    have hstd : 0 < unbiasedSampleStdDev x := by
      rw [unbiasedSampleStdDev_def]
      refine Real.sqrt_pos.mpr (lt_of_le_of_ne (unbiasedSampleVariance_nonneg x) fun hzero ↦ ?_)
      have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr zero_lt_one
      exact (hx h01).ne
        (((unbiasedSampleVariance_eq_zero_iff (by simp; omega) x).mp hzero.symm) _ _)
    have hinv := studentizedTransform1Inv_studentizedTransform1 hn hx.monotone hstd
    have hres := sphereResidual_studentizedTransform1_nonneg hn hstd
    have hlam : StrictMono (lambdaTilde (studentizedTransform1 x).1) := fun i j hij ↦ by
      have hlt := hx hij; rw [← hinv, studentizedTransform1Inv_def] at hlt
      have heq2 : (studentizedTransform1 x).2.2 = unbiasedSampleStdDev x := by
        simp [studentizedTransform1_def]
      rw [heq2] at hlt
      exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hlt) hstd.le
    refine ⟨studentizedTransform1 x, ⟨(strictMono_lambdaTilde_iff hn hres).mp hlam, trivial, ?_⟩,
      hinv⟩
    simpa [studentizedTransform1_def] using hstd

private lemma sum_sq_studentizedTransform1Inv {n : ℕ} (hn : 3 ≤ n)
    {t : Fin (n - 2) → ℝ} (hres : 0 ≤ sphereResidual (n - 2) t) (w₁ w₂ : ℝ) :
    ∑ i : Fin n, studentizedTransform1Inv (t, w₁, w₂) i ^ 2 =
      (n : ℝ) * w₁ ^ 2 + ((n : ℝ) - 1) * w₂ ^ 2 := by
  have h1 : ∀ i : Fin n, studentizedTransform1Inv (t, w₁, w₂) i ^ 2 =
      w₁ ^ 2 + 2 * w₁ * w₂ * lambdaTilde t i + w₂ ^ 2 * lambdaTilde t i ^ 2 := fun i ↦ by
    rw [studentizedTransform1Inv_def]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lambdaTilde_eq_zero hn t,
    mul_zero, add_zero, sum_sq_lambdaTilde_eq_of_nonneg hn hres, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma volume_studentizedDomain_diff_strict_null {n : ℕ} (hn : 3 ≤ n) :
    volume (studentizedDomain n \ studentizedStrictDomain n) = 0 := by
  let A : Set (Fin (n - 2) → ℝ) := studentizedDomain n \ studentizedStrictDomain n
  let u₃ : ℝ := Real.sqrt n / ((n : ℝ) - 1)
  let l₃ : ℝ := Real.sqrt n / (2 * ((n : ℝ) - 1))
  have heq : (A ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc l₃ u₃)) ⊆
      studentizedRange n \ studentizedStrictRange n := by
    rintro ⟨t, w₁, w₃⟩ ⟨ht, hw₁, hw₃⟩
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hw1_pos : 0 < w₁ := by linarith [hw₁.1]
    have hl3_pos : 0 < l₃ := div_pos hsq_pos (by linarith)
    have hw3_pos : 0 < w₃ := hl3_pos.trans_le hw₃.1
    refine ⟨?_, fun hS ↦ ht.2 ?_⟩
    · rw [studentizedRange_def]
      refine ⟨hw1_pos, hw3_pos, hw₃.2.trans (div_le_self hsq_pos.le (by linarith)), fun idx ↦ ?_⟩
      have ht' := ht.1; rw [studentizedDomain_def] at ht'; have hidx := ht' idx
      split_ifs with h0
      · simp only [ite_eq_left h0] at hidx ⊢
        refine ⟨max_le hidx.1 ?_, hidx.2⟩
        have hsqrt_le : -Real.sqrt n / (((n : ℝ) - 1) * w₃) ≤ -1 := by
          rw [div_le_iff₀ (mul_pos hn1_pos hw3_pos), neg_one_mul, neg_le_neg_iff]
          exact (mul_le_mul_of_nonneg_left hw₃.2 hn1_pos.le).trans
            (le_of_eq (mul_div_cancel₀ _ hn1_pos.ne'))
        exact hsqrt_le.trans hidx.1
      · simp only [ite_eq_right h0] at hidx ⊢; exact hidx
    · rw [studentizedStrictRange_def] at hS; rw [studentizedStrictDomain_def]; intro idx
      have h := hS.2.2.2 idx
      split_ifs with h0
      · simp only [ite_eq_left h0] at h ⊢; exact ⟨(le_max_left (-1 : ℝ) _).trans_lt h.1, h.2⟩
      · simp only [ite_eq_right h0] at h ⊢; exact h
  have hprod_zero := measure_mono_null heq (volume_studentizedRange_diff_strict_eq_zero hn)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc] at hprod_zero
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have h1 : ENNReal.ofReal (2 - 1) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  have h2 : ENNReal.ofReal (u₃ - l₃) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr
      (div_lt_div_of_pos_left hsq_pos hn1_pos (by linarith)))
  exact (mul_eq_zero.mp hprod_zero).resolve_right (mul_ne_zero h1 h2)

/-- **Lemma 2** (`arXiv:2207.11473`, Section 4): $g_{n-2}^{-1/2}$ is integrable on
$\mathbf{B}_{n-2}$ and integrates to $I_{n-2} = \frac{2\pi^{(n-1)/2}}{n!\,\Gamma((n-1)/2)}$
(`3 ≤ n`). -/
theorem lemma2_integral_studentizedDomain {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun t : Fin (n - 2) → ℝ ↦ (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)))
      (studentizedDomain n) volume ∧
    ∫ t in studentizedDomain n, (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) =
      studentizedBaseConst n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let fGauss : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-(∑ i : Fin n, x i ^ 2) / 2)
  have hf_full : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (fGauss x) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)) := by
    have hprod : (fun x : Fin n → ℝ ↦ ENNReal.ofReal (fGauss x)) =
        fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)) *
          ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (x i)) := by
      ext x
      rw [← ENNReal.ofReal_mul (by positivity), prod_gaussianPDFReal_zero_one, Fintype.card_fin]
      congr 1; have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [← mul_assoc, ← Real.rpow_add h2π, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    simp_rw [hprod, lintegral_const_mul _ (measurable_prod_gaussianPDFReal (Fin n)).ennreal_ofReal]
    have hprob : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (x i)) = 1 := by
      have hwith : (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) Set.univ = 1 :=
        measure_univ
      rw [pi_gaussianReal_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, ← volume_pi] at hwith
      exact hwith
    rw [hprob, mul_one]
  have h_chamber_symm : (Nat.factorial n : ℝ≥0∞) *
      ∫⁻ x in orderedStrictChamber n, ENNReal.ofReal (fGauss x) =
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (fGauss x) := by
    classical
    let C : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦ {x | StrictMono (x ∘ σ)}
    have hC_meas : ∀ σ, MeasurableSet (C σ) := fun σ ↦
      measurableSet_setOf_strictMono.preimage
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
    have hdis : Pairwise (Function.onFun Disjoint C) := fun σ τ hστ ↦
      disjoint_left.mpr fun x hxσ hxτ ↦ hστ <| by
        have heq := Tuple.unique_monotone hxσ.monotone hxτ.monotone
        have hinj : Function.Injective x := hxσ.injective.of_comp_right σ.surjective
        exact DFunLike.ext _ _ fun i ↦ hinj (congrFun heq i)
    have hcover : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∈ ⋃ σ, C σ := by
      have hne : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
        refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h ↦ (h hij).elim
        · have hgraph : volume {x : Fin n → ℝ | x i = x j} = 0 := by
            obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
            let e : (Fin (m + 1) → ℝ) ≃ᵐ (Fin n → ℝ) :=
              MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr hm.symm)
            have hmp := volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr hm.symm)
            have hpre : e ⁻¹' {x : Fin n → ℝ | x i = x j} =
                {u : Fin (m + 1) → ℝ | u (finCongr hm i) = u (finCongr hm j)} := by
              ext u; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
            have hmset : MeasurableSet {x : Fin n → ℝ | x i = x j} :=
              measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
            rw [← hmp.measure_preimage hmset.nullMeasurableSet, hpre]
            obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq
              (show finCongr hm j ≠ finCongr hm i from fun h ↦ hij ((finCongr hm).injective h).symm)
            let i' := finCongr hm i
            have heq : {u : Fin (m + 1) → ℝ | u i' = u (finCongr hm j)} =
                {u : Fin (m + 1) → ℝ | u i' = (fun y : Fin m → ℝ ↦ y j') (i'.removeNth u)} := by
              ext u; simp only [Set.mem_ofPred_eq, Fin.removeNth_apply]; rw [hj']
            rw [heq]
            let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm
            have hmp2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i').symm
            have hpre2 : e2 ⁻¹' {u | u i' = (fun y : Fin m → ℝ ↦ y j') (i'.removeNth u)} =
                {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} := by
              ext ⟨r, y⟩; simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply,
                i'.removeNth_insertNth]
            have hmset2 : MeasurableSet {u : Fin (m + 1) → ℝ |
                u i' = (fun y : Fin m → ℝ ↦ y j') (i'.removeNth u)} :=
              measurableSet_eq_fun (measurable_pi_apply i') (measurable_pi_apply (i'.succAbove j'))
            have hm2 : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'} :=
              measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
            rw [← hmp2.measure_preimage hmset2.nullMeasurableSet, hpre2, Measure.volume_eq_prod,
              Measure.prod_apply_symm hm2]
            simp_rw [show ∀ y : Fin m → ℝ,
                ((fun r : ℝ ↦ (r, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 j'}) = {y j'}
              from fun _ ↦ by ext r; simp, Real.volume_singleton, lintegral_zero]
          have hsub : {x : Fin n → ℝ | ¬(i ≠ j → x i ≠ x j)} ⊆ {x : Fin n → ℝ | x i = x j} :=
            fun x hx ↦ by push Not at hx; exact hx.2
          exact ae_iff.mpr (measure_mono_null hsub hgraph)
      filter_upwards [hne] with x hx
      exact Set.mem_iUnion.mpr ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
        ((Function.injective_iff_pairwise_ne.mpr hx).comp (Tuple.sort x).injective)⟩
    have hsplit : (volume : Measure (Fin n → ℝ)) = Measure.sum fun σ ↦ volume.restrict (C σ) := by
      rw [← Measure.restrict_iUnion hdis hC_meas, Measure.restrict_eq_self_of_ae_mem hcover]
    have hσ_eq : ∀ σ : Equiv.Perm (Fin n),
        ∫⁻ x in C σ, ENNReal.ofReal (fGauss x) =
          ∫⁻ x in orderedStrictChamber n, ENNReal.ofReal (fGauss x) := fun σ ↦ by
      let eσ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ).symm
      have hmpσ := (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ).symm
      have heσ_apply : ∀ (x : Fin n → ℝ) (i : Fin n), eσ x i = x (σ i) := fun x i ↦
        Equiv.piCongrLeft_symm_apply (fun _ ↦ ℝ) σ x i
      have hpre : eσ ⁻¹' orderedStrictChamber n = C σ := by
        ext x; simp only [Set.mem_preimage, orderedStrictChamber_def, C, Set.mem_ofPred_eq]
        have hx : eσ x = x ∘ σ := funext (heσ_apply x)
        rw [hx]
      have hfσ : ∀ x : Fin n → ℝ, fGauss (eσ x) = fGauss x := fun x ↦ by
        simp only [fGauss, heσ_apply]
        congr 2; exact congrArg Neg.neg (Equiv.sum_comp σ (fun i ↦ x i ^ 2))
      rw [← hpre, ← hmpσ.setLIntegral_comp_preimage_emb eσ.measurableEmbedding _
        (orderedStrictChamber n)]
      exact lintegral_congr fun x ↦ congrArg ENNReal.ofReal (hfσ x).symm
    conv_rhs => rw [hsplit, lintegral_sum_measure, tsum_fintype]
    rw [Finset.sum_congr rfl fun σ _ ↦ hσ_eq σ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  let B₀ : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ) :=
    studentizedStrictDomain n ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  let S₁ : Set (Fin n → ℝ) := packStudentizedCoord '' B₀
  let Φ₁ : (Fin n → ℝ) → (Fin n → ℝ) := studentizedTransform1Inv ∘ unpackStudentizedCoord hn
  have hB₀_meas : MeasurableSet B₀ :=
    (measurableSet_studentizedStrictDomain n).prod (MeasurableSet.univ.prod measurableSet_Ioi)
  have hS₁_meas : MeasurableSet S₁ := by
    have hpre : S₁ = (packStudentizedCoordCLE hn).symm ⁻¹' B₀ := by
      ext y; simp only [S₁, Set.mem_image, Set.mem_preimage, packStudentizedCoordCLE_symm_apply]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rwa [unpackStudentizedCoord_packStudentizedCoord hn]
      · intro hy
        exact ⟨unpackStudentizedCoord hn y, hy, packStudentizedCoord_unpackStudentizedCoord hn y⟩
    rw [hpre]; exact hB₀_meas.preimage (packStudentizedCoordCLE hn).symm.continuous.measurable
  have hΦ₁_image : Φ₁ '' S₁ = orderedStrictChamber n := by
    ext x; simp only [Set.mem_image, S₁, Φ₁, Function.comp_apply]
    constructor
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      rw [unpackStudentizedCoord_packStudentizedCoord hn]
      exact (bijOn_studentizedTransform1Inv_chamber hn).mapsTo hp
    · intro hx
      obtain ⟨p, hp, rfl⟩ := (bijOn_studentizedTransform1Inv_chamber hn).surjOn hx
      exact ⟨packStudentizedCoord p, ⟨p, hp, rfl⟩,
        by rw [unpackStudentizedCoord_packStudentizedCoord hn]⟩
  have hΦ₁_inj : Set.InjOn Φ₁ S₁ := by
    rintro y₁ ⟨p₁, hp₁, rfl⟩ y₂ ⟨p₂, hp₂, rfl⟩ heq
    dsimp only [Φ₁, Function.comp_apply] at heq
    rw [unpackStudentizedCoord_packStudentizedCoord hn,
      unpackStudentizedCoord_packStudentizedCoord hn] at heq
    rw [(bijOn_studentizedTransform1Inv_chamber hn).injOn hp₁ hp₂ heq]
  have hΦ₁_fderiv : ∀ y ∈ S₁, HasFDerivWithinAt Φ₁ (fderiv ℝ Φ₁ y) S₁ y := by
    rintro y ⟨p, hp, rfl⟩
    have hg : 0 < sphereResidual (n - 2)
        (unpackStudentizedCoord hn (packStudentizedCoord p)).1 := by
      rw [unpackStudentizedCoord_packStudentizedCoord hn]
      exact sphereResidual_pos_of_mem_studentizedStrictDomain hp.1 (n - 2) le_rfl
    obtain ⟨L, hL, _⟩ := hasFDerivAt_studentizedTransform1Inv_unpack hn hg
    rw [hL.fderiv]; exact hL.hasFDerivWithinAt
  have h_pack_emb : MeasurableEmbedding (packStudentizedCoord (n := n)) := by
    convert (packStudentizedCoordCLE hn).toHomeomorph.measurableEmbedding
    exact funext fun p ↦ (packStudentizedCoordCLE_apply hn p).symm
  have h_mp := measurePreserving_packStudentizedCoord hn
  have h_chamber_cov :
      ∫⁻ x in orderedStrictChamber n, ENNReal.ofReal (fGauss x) =
        ∫⁻ p in B₀, ENNReal.ofReal (studentizedJacobian1 n p *
          Real.exp (-((n : ℝ) * p.2.1 ^ 2 + ((n : ℝ) - 1) * p.2.2 ^ 2) / 2)) := by
    rw [← hΦ₁_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS₁_meas hΦ₁_fderiv
      hΦ₁_inj _, ← h_mp.setLIntegral_comp_emb h_pack_emb _ B₀]
    refine setLIntegral_congr_fun hB₀_meas fun ⟨t, w₁, w₂⟩ hp ↦ ?_
    have hg : 0 < sphereResidual (n - 2)
        (unpackStudentizedCoord hn (packStudentizedCoord (t, w₁, w₂))).1 := by
      rw [unpackStudentizedCoord_packStudentizedCoord hn]
      exact sphereResidual_pos_of_mem_studentizedStrictDomain hp.1 (n - 2) le_rfl
    obtain ⟨L, hL, hdet⟩ := hasFDerivAt_studentizedTransform1Inv_unpack hn hg
    rw [hL.fderiv, ContinuousLinearMap.det, hdet, unpackStudentizedCoord_packStudentizedCoord hn]
    simp only [Φ₁, Function.comp_apply, unpackStudentizedCoord_packStudentizedCoord hn, fGauss]
    have hres_nn := (sphereResidual_pos_of_mem_studentizedStrictDomain hp.1 (n - 2) le_rfl).le
    rw [sum_sq_studentizedTransform1Inv hn hres_nn, ← ENNReal.ofReal_mul (by
      rw [studentizedJacobian1_def]; positivity)]
  have h_tonelli :
      ∫⁻ p in B₀, ENNReal.ofReal (studentizedJacobian1 n p *
          Real.exp (-((n : ℝ) * p.2.1 ^ 2 + ((n : ℝ) - 1) * p.2.2 ^ 2) / 2)) =
        ENNReal.ofReal (Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)) *
          (∫⁻ t in studentizedDomain n,
            ENNReal.ofReal ((sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)))) *
          (∫⁻ w₁ : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w₁ ^ 2))) *
          (∫⁻ w₂ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (w₂ ^ ((n - 2 : ℕ) : ℝ) *
              Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2))) := by
    have hB_set : (studentizedStrictDomain n : Set (Fin (n - 2) → ℝ)) =ᵐ[volume]
        studentizedDomain n := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, volume_studentizedDomain_diff_strict_null hn⟩
      rw [Set.sdiff_eq_empty.mpr (studentizedStrictDomain_subset_studentizedDomain n),
        measure_empty]
    let f₁ : (Fin (n - 2) → ℝ) → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal ((sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)))
    let f₂ : ℝ → ℝ≥0∞ := fun w₁ ↦ ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w₁ ^ 2))
    let f₃ : ℝ → ℝ≥0∞ := fun w₂ ↦
      ENNReal.ofReal (|w₂| ^ (n - 2) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2))
    have hf₁_m : Measurable f₁ :=
      ((continuous_sphereResidual (n - 2)).measurable.pow_const _).ennreal_ofReal
    have hf₂_m : Measurable f₂ :=
      (measurable_const.mul (measurable_id.pow_const 2)).exp.ennreal_ofReal
    have hf₃_m : Measurable f₃ :=
      ((continuous_abs.measurable.pow_const (n - 2)).mul
        ((measurable_const.mul (measurable_id.pow_const 2)).exp)).ennreal_ofReal
    have hf23_m : Measurable (fun q : ℝ × ℝ ↦ f₂ q.1 * f₃ q.2) :=
      (hf₂_m.comp measurable_fst).mul (hf₃_m.comp measurable_snd)
    have hsplit_fn : ∀ p ∈ B₀,
        ENNReal.ofReal (studentizedJacobian1 n p *
          Real.exp (-((n : ℝ) * p.2.1 ^ 2 + ((n : ℝ) - 1) * p.2.2 ^ 2) / 2)) =
        ENNReal.ofReal (Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)) *
          (f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2)) := by
      rintro ⟨t, w₁, w₂⟩ ⟨ht, _, _⟩
      dsimp only [f₁, f₂, f₃]
      have hres_nn := (sphereResidual_pos_of_mem_studentizedStrictDomain ht (n - 2) le_rfl).le
      have hc_nn : 0 ≤ Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn1_pos.le _)
      have hrpow_nn : 0 ≤ (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg hres_nn _
      rw [studentizedJacobian1_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hrpow_nn, ← ENNReal.ofReal_mul hc_nn]
      congr 1
      have hexp : Real.exp (-((n : ℝ) * w₁ ^ 2 + ((n : ℝ) - 1) * w₂ ^ 2) / 2) =
          Real.exp (-((n : ℝ) / 2) * w₁ ^ 2) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [setLIntegral_congr_fun hB₀_meas hsplit_fn,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hprod1 : ∫⁻ p in B₀, f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) =
        (∫⁻ t in studentizedDomain n, f₁ t) *
          ((∫⁻ w₁ : ℝ, f₂ w₁) * ∫⁻ w₂ in Set.Ioi (0 : ℝ), f₃ w₂) := by
      change ∫⁻ p in studentizedStrictDomain n ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
          f₁ p.1 * (fun q : ℝ × ℝ ↦ f₂ q.1 * f₃ q.2) p.2 = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_mul hf₁_m.aemeasurable hf23_m.aemeasurable,
        ← Measure.restrict_congr_set hB_set]
      congr 1
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_mul hf₂_m.aemeasurable hf₃_m.aemeasurable]
    have hw2_congr : ∫⁻ w₂ in Set.Ioi (0 : ℝ), f₃ w₂ =
        ∫⁻ w₂ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (w₂ ^ ((n - 2 : ℕ) : ℝ) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w₂ hw₂ ↦ ?_
      dsimp only [f₃]; rw [abs_of_pos hw₂, Real.rpow_natCast]
    rw [hprod1, hw2_congr]; ring
  have hw1_eval : ∫⁻ w₁ : ℝ, ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * w₁ ^ 2)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / n)) := by
    have hint : Integrable (fun w₁ : ℝ ↦ Real.exp (-((n : ℝ) / 2) * w₁ ^ 2)) :=
      integrable_exp_neg_mul_sq (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_gaussian]
    congr 2; field_simp
  have hw2_eval : ∫⁻ w₂ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (w₂ ^ ((n - 2 : ℕ) : ℝ) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2)) =
      ENNReal.ofReal (2 ^ (((n : ℝ) - 3) / 2) / ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2)) := by
    have h1le : (1 : ℝ) ≤ (n - 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 2)
    have hint : IntegrableOn
        (fun w₂ : ℝ ↦ w₂ ^ ((n - 2 : ℕ) : ℝ) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2))
        (Set.Ioi 0) volume :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by linarith) (by linarith)
    have hnn : ∀ᵐ w₂ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ w₂ ^ ((n - 2 : ℕ) : ℝ) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun w₂ hw₂ ↦
        mul_nonneg (Real.rpow_nonneg hw₂.le _) (Real.exp_pos _).le
    have hfun_eq : (fun w₂ : ℝ ↦ w₂ ^ ((n - 2 : ℕ) : ℝ) *
          Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ 2)) =
        fun w₂ ↦ w₂ ^ ((n - 2 : ℕ) : ℝ) * Real.exp (-(((n : ℝ) - 1) / 2) * w₂ ^ (2 : ℝ)) := by
      ext w₂; rw [Real.rpow_two]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hfun_eq,
      integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) (by linarith)]
    congr 1
    have hcast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
    have h2 : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) = (2 : ℝ) ^ (((n : ℝ) - 3) / 2) * 2 := by
      rw [← Real.rpow_add_one two_ne_zero]; congr 1; ring
    rw [hcast]
    congr 1
    rw [show -((n : ℝ) - 1) / 2 = -(((n : ℝ) - 1) / 2) by ring,
      Real.rpow_neg (by linarith), Real.div_rpow (by linarith) zero_le_two, inv_div, h2]
    ring
  have hI_eq : ∫⁻ t in studentizedDomain n,
        ENNReal.ofReal ((sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (studentizedBaseConst n) := by
    let c : ℝ := Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
      Real.sqrt (2 * Real.pi / n) * (2 ^ (((n : ℝ) - 3) / 2) /
        ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2))
    have hc_pos : 0 < c := by
      dsimp only [c]
      have hg : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have h_lhs : ((Nat.factorial n : ℝ≥0∞) * ENNReal.ofReal c) *
        ∫⁻ t in studentizedDomain n,
          ENNReal.ofReal ((sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))) =
        ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)) := by
      rw [← hf_full, ← h_chamber_symm, h_chamber_cov, h_tonelli, hw1_eval, hw2_eval]
      have hc_split : ENNReal.ofReal c =
          ENNReal.ofReal (Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)) *
            ENNReal.ofReal (Real.sqrt (2 * Real.pi / n)) *
            ENNReal.ofReal (2 ^ (((n : ℝ) - 3) / 2) / ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
              Real.Gamma (((n : ℝ) - 1) / 2)) := by
        dsimp only [c]
        have hg : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      rw [hc_split]; ring
    have h_c_prod : (Nat.factorial n : ℝ) * c * studentizedBaseConst n =
        (2 * Real.pi) ^ ((n : ℝ) / 2) := by
      dsimp only [c]; rw [studentizedBaseConst_def]
      have hn1_ne : ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hn1_pos _).ne'
      have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hg_ne : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hsq_n : Real.sqrt n * Real.sqrt (2 * Real.pi / n) = Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
      have h2π : Real.sqrt (2 * Real.pi) * 2 ^ (((n : ℝ) - 3) / 2) *
          (2 * Real.pi ^ (((n : ℝ) - 1) / 2)) = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow zero_le_two Real.pi_pos.le,
          Real.mul_rpow zero_le_two Real.pi_pos.le]
        have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) * 2 =
            (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_add two_pos,
            show (1 / 2 : ℝ) + ((n : ℝ) - 3) / 2 = (n : ℝ) / 2 - 1 by ring,
            ← Real.rpow_add_one two_ne_zero, sub_add_cancel]
        have hpi : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (((n : ℝ) - 1) / 2) =
            Real.pi ^ ((n : ℝ) / 2) := by rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
        calc (2 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) *
              (2 * Real.pi ^ (((n : ℝ) - 1) / 2))
            = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 3) / 2) * 2) *
                (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (((n : ℝ) - 1) / 2)) := by ring
          _ = (2 : ℝ) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by rw [h2, hpi]
      calc (Nat.factorial n : ℝ) * (Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) *
              Real.sqrt (2 * Real.pi / n) * (2 ^ (((n : ℝ) - 3) / 2) /
                ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2))) *
            (2 * Real.pi ^ (((n : ℝ) - 1) / 2) /
              ((Nat.factorial n : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2)))
          = (Real.sqrt n * Real.sqrt (2 * Real.pi / n)) * 2 ^ (((n : ℝ) - 3) / 2) *
              (2 * Real.pi ^ (((n : ℝ) - 1) / 2)) := by field_simp [hn1_ne, hfac_ne, hg_ne]
        _ = (2 * Real.pi) ^ ((n : ℝ) / 2) := by rw [hsq_n, h2π]
    have h_fc_ne0 : (Nat.factorial n : ℝ≥0∞) * ENNReal.ofReal c ≠ 0 := by
      refine mul_ne_zero ?_ (ENNReal.ofReal_ne_zero_iff.mpr hc_pos)
      exact_mod_cast (Nat.factorial_pos n).ne'
    have h_fc_top : (Nat.factorial n : ℝ≥0∞) * ENNReal.ofReal c ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have h_rhs : ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)) =
        ((Nat.factorial n : ℝ≥0∞) * ENNReal.ofReal c) *
          ENNReal.ofReal (studentizedBaseConst n) := by
      rw [← h_c_prod, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hc_pos.le),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [h_rhs] at h_lhs
    exact (ENNReal.mul_right_inj h_fc_ne0 h_fc_top).mp h_lhs
  have hm_dom : MeasurableSet (studentizedDomain n) := measurableSet_studentizedDomain n
  have hint_g : IntegrableOn (fun t : Fin (n - 2) → ℝ ↦ (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)))
      (studentizedDomain n) volume := by
    refine ⟨((continuous_sphereResidual (n - 2)).measurable.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h_norm : ∫⁻ t in studentizedDomain n, ENNReal.ofReal ‖(sphereResidual (n - 2) t) ^
          (-(1 / 2 : ℝ))‖ =
        ∫⁻ t in studentizedDomain n,
          ENNReal.ofReal ((sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))) := by
      refine setLIntegral_congr_fun hm_dom fun t ht ↦ ?_
      have hres := sphereResidual_nonneg_of_mem_studentizedDomain ht (k := n - 2) le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hres _)]
    rw [h_norm, hI_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hint_g, ?_⟩
  have hnn : ∀ᵐ t ∂(volume.restrict (studentizedDomain n)),
      0 ≤ (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) :=
    (ae_restrict_mem hm_dom).mono fun t ht ↦
      Real.rpow_nonneg (sphereResidual_nonneg_of_mem_studentizedDomain ht (k := n - 2) le_rfl) _
  have hboch : ENNReal.ofReal
      (∫ t in studentizedDomain n, (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (studentizedBaseConst n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g hnn, hI_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (studentizedBaseConst_pos hn).le).mp hboch

/-- The normalized base function `studentizedBaseDensity n` integrates to `1` on
`studentizedDomain n` (`3 ≤ n`). -/
theorem integral_studentizedBaseDensity_eq_one {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (studentizedBaseDensity n) (studentizedDomain n) volume ∧
    ∫ t in studentizedDomain n, studentizedBaseDensity n t = 1 := by
  obtain ⟨hint, heq⟩ := lemma2_integral_studentizedDomain hn
  have heq_fn : studentizedBaseDensity n = fun t ↦
      (studentizedBaseConst n)⁻¹ * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) :=
    funext (studentizedBaseDensity_def n)
  rw [heq_fn]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, heq, inv_mul_cancel₀ (studentizedBaseConst_pos hn).ne']

end Papers.arxiv_2207_11473
