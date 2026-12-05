module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.SurrogateGradient

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Per-Step Hoeffding Concentration for Surrogate Predictions (`AsyncDrop`)

This module formalizes in Lean with standard Lean axioms a per-step Hoeffding tail bound on the
active-weighted surrogate prediction discrepancy $N_{r,t}^\perp |\tilde{u}_{r,t}^{(i)} - u_t^{(i)}|$
conditioned on column $r$ of the multi-client Bernoulli dropout mask $\mathbf{M}_t$, supporting
the perturbation stability analysis in Appendix D.6 of arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.prob_filterActiveInd_mul_abs_tildePred_sub_gt_le`: per-step Hoeffding
  tail bound for $N_r^\perp |\tilde{u}_r^{(i)} - u^{(i)}|$ on the $R$-ball around initialization.

## Source correspondence

* Appendix D.6 (`AsyncDrop.tex`, lines 1540–1579): concentration support for perturbation stability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

private lemma sum_sq_filter_relu_le' {n m p d : ℕ} (hmpos : 0 < m) (hppos : 0 < p)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)} {κ R : ℝ} (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2) :
    ∑ r' : Fin m, ∑ i : Fin n, (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 ≤
      4 * (n : ℝ) * κ ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hc_bound : ∀ (r' : Fin m) (i : Fin n),
      (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 ≤
        ((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2 := by
    intro r' i
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin p ↦ a r' j * relu ⟪X i j, W r'⟫)
    have hcard : ((Finset.univ : Finset (Fin p)).card : ℝ) = p := by simp
    rw [hcard] at hcs
    calc
      (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2
        ≤ (p : ℝ) * ∑ j : Fin p, (a r' j * relu ⟪X i j, W r'⟫) ^ 2 := hcs
      _ ≤ (p : ℝ) * ∑ j : Fin p, ((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i j, W r'⟫ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg p)
          rw [mul_pow, ha.sq_eq r' j, one_div]
          exact mul_le_mul_of_nonneg_left (relu_sq_le_sq _) (inv_nonneg.mpr (by positivity))
      _ = ((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1; field_simp [hp_ne, hm_ne]
  have hpert : ∀ (r' : Fin m) (i : Fin n) (j : Fin p),
      ⟪X i j, W r'⟫ ^ 2 ≤ 2 * ⟪X i j, W₀ r'⟫ ^ 2 + 2 * R ^ 2 := by
    intro r' i j
    have hsplit_in : ⟪X i j, W r'⟫ = ⟪X i j, W₀ r'⟫ + ⟪X i j, W r' - W₀ r'⟫ := by
      rw [inner_sub_right]; ring
    have hbd : |⟪X i j, W r' - W₀ r'⟫| ≤ R :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hX i j)).trans (hW r'))
    have hsq_bd : ⟪X i j, W r' - W₀ r'⟫ ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
    rw [hsplit_in]
    nlinarith [sq_nonneg (⟪X i j, W₀ r'⟫ - ⟪X i j, W r' - W₀ r'⟫)]
  calc
    ∑ r' : Fin m, ∑ i : Fin n, (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2
      ≤ ∑ r' : Fin m, ∑ i : Fin n, (((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2) :=
          Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun i _ ↦ hc_bound r' i
    _ = ((m : ℝ) * p)⁻¹ * ∑ r' : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2 := by
          simp_rw [← Finset.mul_sum]
    _ ≤ ((m : ℝ) * p)⁻¹ * ∑ r' : Fin m, ∑ i : Fin n, ∑ j : Fin p,
          (2 * ⟪X i j, W₀ r'⟫ ^ 2 + 2 * R ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hpert r' i j) (inv_nonneg.mpr (by positivity))
    _ = ((m : ℝ) * p)⁻¹ *
          (2 * (∑ r' : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r'⟫ ^ 2) +
            2 * m * n * p * R ^ 2) := by
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
    _ ≤ ((m : ℝ) * p)⁻¹ * (4 * m * n * p * κ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
    _ = 4 * (n : ℝ) * κ ^ 2 := by field_simp [hp_ne, hm_ne]

private lemma measurePreserving_colFlatten (k S : ℕ) (ξ : I) :
    MeasurePreserving (fun (C : Fin k → Fin S → ℝ) (q : Fin k × Fin S) ↦ C q.1 q.2)
      (Measure.pi fun _ : Fin k ↦ colMaskMeasure S ξ)
      (Measure.pi fun _ : Fin k × Fin S ↦ Ber((1 : ℝ), 0, ξ)) := by
  have hm : Measurable (fun (C : Fin k → Fin S → ℝ) (q : Fin k × Fin S) ↦ C q.1 q.2) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (C : Fin k → Fin S → ℝ) (q : Fin k × Fin S) ↦ C q.1 q.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun r : Fin k ↦ Set.univ.pi fun t : Fin S ↦ s (r, t)) := by
    ext C; simp [Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp only [colMaskMeasure_def, Measure.pi_pi, Fintype.prod_prod_type]

private lemma ae_bernoulli_eq_zero_or_one (ξ : I) :
    ∀ᵐ x ∂Ber((1 : ℝ), 0, ξ), x = 0 ∨ x = 1 := by
  have hmeas01 : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton (1 : ℝ)).insert 0
  have he1 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ) = 1 := by
    rw [bernoulliMeasure_apply ξ hmeas01]; simp
  have h0 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ)ᶜ = 0 := by
    rw [measure_compl hmeas01 (measure_ne_top _ _), measure_univ, he1, tsub_self]
  rw [ae_iff]
  have hset : {x : ℝ | ¬ (x = 0 ∨ x = 1)} = ({0, 1} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
  rwa [hset]

private lemma ae_pi_bernoulli_eq_zero_or_one {ι : Type*} [Fintype ι] (ξ : I) (q : ι) :
    ∀ᵐ Z ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, ξ)), Z q = 0 ∨ Z q = 1 := by
  have hlaw : HasLaw (fun Z : ι → ℝ ↦ Z q) Ber((1 : ℝ), 0, ξ)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℝ), 0, ξ)) :=
    ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  exact (hlaw.ae_iff (p := fun x : ℝ ↦ x = 0 ∨ x = 1) (by measurability)).mpr
    (ae_bernoulli_eq_zero_or_one ξ)

private lemma prob_filterActiveInd_mul_abs_tildePred_sub_gt_le_succ {n S k p d : ℕ} (ξ : I)
    (hp : 0 < p) {a : Fin (k + 1) → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {W₀ W : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} {κ R Brow t : ℝ}
    (hBrow : 0 ≤ Brow) (hW : ∀ r' : Fin (k + 1), ‖W r' - W₀ r'‖ ≤ R)
    (hinner : ∑ r' : Fin (k + 1), ∑ i' : Fin n, ∑ j : Fin p, ⟪X i' j, W₀ r'⟫ ^ 2 ≤
      2 * (k + 1 : ℕ) * n * p * κ ^ 2 - (k + 1 : ℕ) * n * p * R ^ 2)
    (hrow : ∀ r' : Fin (k + 1), ‖W₀ r'‖ ^ 2 ≤ Brow)
    (ht : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt (k + 1 : ℕ) ≤ t)
    (r : Fin (k + 1)) (i : Fin n) :
    (stepMaskMeasure S (k + 1) ξ).real
        {M | t ≤ filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|} ≤
      2 * Real.exp (-(t - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt (k + 1 : ℕ)) ^ 2 /
        (8 * n * κ ^ 2)) := by
  have hm_pos : 0 < k + 1 := Nat.succ_pos k
  set bias : ℝ := (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt (k + 1 : ℕ)
  set u : ℝ := t - bias
  have hu0 : 0 ≤ u := sub_nonneg.mpr ht
  set c : Fin (k + 1) → ℝ := fun r' ↦ ∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫
  have hcr_bd : |c r| ≤ (Real.sqrt (k + 1 : ℕ))⁻¹ * (Real.sqrt Brow + R) := by
    have he := abs_epsHat_le ha hX W r i
    have hWr : ‖W r‖ ≤ Real.sqrt Brow + R := by
      have h0 : ‖W₀ r‖ ≤ Real.sqrt Brow := by
        rw [Real.le_sqrt (norm_nonneg _) hBrow]
        exact hrow r
      have htri : ‖W r‖ ≤ ‖W₀ r‖ + ‖W r - W₀ r‖ := by
        simpa using norm_add_le (W₀ r) (W r - W₀ r)
      linarith [hW r]
    refine he.trans (mul_le_mul_of_nonneg_left hWr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hcsq_le : ∑ r'' : Fin k, (c (r.succAbove r'')) ^ 2 ≤ 4 * (n : ℝ) * κ ^ 2 := by
    have hsum_all := sum_sq_filter_relu_le' hm_pos hp ha hX hW hinner
    have hsingle_r : ∑ r' : Fin (k + 1), (c r') ^ 2 ≤ 4 * (n : ℝ) * κ ^ 2 := by
      refine (Finset.sum_le_sum fun r' _ ↦ ?_).trans hsum_all
      exact Finset.single_le_sum
        (f := fun i' : Fin n ↦ (∑ j : Fin p, a r' j * relu ⟪X i' j, W r'⟫) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsplit_r := Fin.sum_univ_succAbove (fun r' ↦ (c r') ^ 2) r
    have hnonneg : 0 ≤ (c r) ^ 2 := sq_nonneg _
    linarith
  set μ_r : Measure (Fin S → ℝ) := colMaskMeasure S ξ
  set μ_rest : Measure (Fin k → Fin S → ℝ) := Measure.pi fun _ : Fin k ↦ colMaskMeasure S ξ
  set μ_pi : Measure (Fin (k + 1) → Fin S → ℝ) :=
    Measure.pi fun _ : Fin (k + 1) ↦ colMaskMeasure S ξ
  let colToMat : (Fin (k + 1) → Fin S → ℝ) → (Fin S → Fin (k + 1) → ℝ) := fun C s r' ↦ C r' s
  have hm_ctm : Measurable colToMat :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun r' ↦
      (measurable_pi_apply s).comp (measurable_pi_apply r')
  have hstep_eq : stepMaskMeasure S (k + 1) ξ = μ_pi.map colToMat := rfl
  set E : Set (Fin S → Fin (k + 1) → ℝ) :=
    {M | t ≤ filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|}
  have hm_lhs : Measurable (fun M : Fin S → Fin (k + 1) → ℝ ↦
      filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|) := by
    have hm_tp : Measurable (fun M : Fin S → Fin (k + 1) → ℝ ↦ tildePred M a X W r i) := by
      have heq : (fun M : Fin S → Fin (k + 1) → ℝ ↦ tildePred M a X W r i) =
          fun M ↦ ∑ r' : Fin (k + 1), ∑ j : Fin p,
            mixingCoeff M r r' * a r' j * relu ⟪X i j, W r'⟫ :=
        funext fun M ↦ tildePred_eq_sum_mixingCoeff M a X W r i
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun r' _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_mixingCoeff r r').mul_const _).mul_const _
    exact (measurable_filterActiveInd r).mul (continuous_abs.measurable.comp (hm_tp.sub_const _))
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hm_lhs
  rw [hstep_eq, map_measureReal_apply hm_ctm hE_meas]
  let hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ colMaskMeasure S ξ) r).symm
  let ins : (Fin S → ℝ) × (Fin k → Fin S → ℝ) → Fin (k + 1) → Fin S → ℝ :=
    fun q ↦ r.insertNth q.1 q.2
  have hmp_eq : μ_pi = (μ_r.prod μ_rest).map ins := hmp.map_eq.symm
  have hm_ins : Measurable ins := hmp.measurable
  rw [hmp_eq, map_measureReal_apply hm_ins (hE_meas.preimage hm_ctm)]
  set E_prod : Set ((Fin S → ℝ) × (Fin k → Fin S → ℝ)) := ins ⁻¹' (colToMat ⁻¹' E)
  have hE_prod_meas : MeasurableSet E_prod := (hE_meas.preimage hm_ctm).preimage hm_ins
  have hint_prod : Integrable (E_prod.indicator (fun _ ↦ (1 : ℝ))) (μ_r.prod μ_rest) :=
    Integrable.of_bound
      ((measurable_indicator_const_iff (1 : ℝ)).mpr hE_prod_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ by by_cases hq : q ∈ E_prod <;> simp [hq])
  have hprod_ind : (μ_r.prod μ_rest).real E_prod =
      ∫ col_r : Fin S → ℝ, μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod} ∂μ_r := by
    have hL : (μ_r.prod μ_rest).real E_prod =
        ∫ q, E_prod.indicator (fun _ ↦ (1 : ℝ)) q ∂(μ_r.prod μ_rest) := by
      simp [integral_indicator hE_prod_meas, smul_eq_mul]
    rw [hL, integral_prod _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun col_r ↦ ?_)
    have hsect : MeasurableSet {C_rest : Fin k → Fin S → ℝ | (col_r, C_rest) ∈ E_prod} :=
      hE_prod_meas.preimage (measurable_const.prodMk measurable_id)
    have heq_ind : (fun C_rest ↦ E_prod.indicator (fun _ ↦ (1 : ℝ)) (col_r, C_rest)) =
        ({C_rest : Fin k → Fin S → ℝ | (col_r, C_rest) ∈ E_prod}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext C_rest; by_cases hq : (col_r, C_rest) ∈ E_prod <;> simp [hq]
    dsimp only
    rw [heq_ind]
    simp [integral_indicator hsect, smul_eq_mul]
  have hint_sect : Integrable (fun col_r : Fin S → ℝ ↦
      μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod}) μ_r := by
    have h1 := hint_prod.integral_prod_left
    have heq_f :
        (fun col_r : Fin S → ℝ ↦ ∫ C_rest, E_prod.indicator (fun _ ↦ (1 : ℝ)) (col_r, C_rest)
          ∂μ_rest) =
        fun col_r ↦ μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod} := by
      funext col_r
      have hsect : MeasurableSet {C_rest : Fin k → Fin S → ℝ | (col_r, C_rest) ∈ E_prod} :=
        hE_prod_meas.preimage (measurable_const.prodMk measurable_id)
      have heq_ind : (fun C_rest ↦ E_prod.indicator (fun _ ↦ (1 : ℝ)) (col_r, C_rest)) =
          ({C_rest : Fin k → Fin S → ℝ | (col_r, C_rest) ∈ E_prod}).indicator
            (fun _ ↦ (1 : ℝ)) := by
        funext C_rest; by_cases hq : (col_r, C_rest) ∈ E_prod <;> simp [hq]
      rw [heq_ind]
      simp [integral_indicator hsect, smul_eq_mul]
    rwa [heq_f] at h1
  have hae_col_bin : ∀ᵐ col_r ∂μ_r, ∀ s : Fin S, col_r s = 0 ∨ col_r s = 1 := by
    have hae_s : ∀ s : Fin S, ∀ᵐ col_r ∂μ_r, col_r s = 0 ∨ col_r s = 1 := fun s ↦ by
      have hev : HasLaw (fun v : Fin S → ℝ ↦ v s) Ber((1 : ℝ), 0, ξ) μ_r :=
        ⟨(measurable_pi_apply s).aemeasurable,
          (measurePreserving_eval (fun _ : Fin S ↦ Ber((1 : ℝ), 0, ξ)) s).map_eq⟩
      have hmeas01 : MeasurableSet ({0, 1} : Set ℝ) := by measurability
      have he1 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ) = 1 := by
        rw [bernoulliMeasure_apply ξ hmeas01]; simp
      have hae_ber : ∀ᵐ x ∂Ber((1 : ℝ), 0, ξ), x = 0 ∨ x = 1 := by
        have h0 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ)ᶜ = 0 := by
          rw [measure_compl hmeas01 (measure_ne_top _ _), measure_univ, he1, tsub_self]
        rw [ae_iff]
        convert h0 using 2
        ext x; simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact (hev.ae_iff (p := fun x : ℝ ↦ x = 0 ∨ x = 1) (by measurability)).mpr hae_ber
    exact ae_all_iff.mpr hae_s
  have hae_rest_bin : ∀ᵐ C_rest ∂μ_rest, ∀ (r'' : Fin k) (s : Fin S),
      C_rest r'' s = 0 ∨ C_rest r'' s = 1 := by
    have hae_q : ∀ q : Fin k × Fin S, ∀ᵐ C_rest ∂μ_rest,
        C_rest q.1 q.2 = 0 ∨ C_rest q.1 q.2 = 1 := fun q ↦ by
      have hmp_flat := measurePreserving_colFlatten k S ξ
      have hev : HasLaw (fun C : Fin k → Fin S → ℝ ↦ C q.1 q.2) Ber((1 : ℝ), 0, ξ) μ_rest :=
        ((measurePreserving_eval (fun _ : Fin k × Fin S ↦ Ber((1 : ℝ), 0, ξ)) q).comp
          hmp_flat).hasLaw
      have hmeas01 : MeasurableSet ({0, 1} : Set ℝ) := by measurability
      have he1 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ) = 1 := by
        rw [bernoulliMeasure_apply ξ hmeas01]; simp
      have hae_ber : ∀ᵐ x ∂Ber((1 : ℝ), 0, ξ), x = 0 ∨ x = 1 := by
        have h0 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ)ᶜ = 0 := by
          rw [measure_compl hmeas01 (measure_ne_top _ _), measure_univ, he1, tsub_self]
        rw [ae_iff]
        convert h0 using 2
        ext x; simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact (hev.ae_iff (p := fun x : ℝ ↦ x = 0 ∨ x = 1) (by measurability)).mpr hae_ber
    simpa [Prod.forall] using ae_all_iff.mpr hae_q
  let colW : (Fin S → ℝ) → Fin S → ℝ :=
    fun col_r s ↦ (min (∑ s' : Fin S, col_r s') 1 / max (∑ s' : Fin S, col_r s') 1) * col_r s
  have hcol_bound : ∀ᵐ col_r ∂μ_r,
      μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod} ≤
        2 * Real.exp (-u ^ 2 / (8 * n * κ ^ 2)) := by
    filter_upwards [hae_col_bin] with col_r hcol_r
    have hcol_sq : ∑ s : Fin S, (colW col_r s) ^ 2 ≤ 1 := by
      by_cases hzero : ∀ s : Fin S, col_r s = 0
      · have hsum0 : ∑ s : Fin S, col_r s = 0 := Finset.sum_eq_zero fun s _ ↦ hzero s
        have hcw0 : ∀ s : Fin S, colW col_r s = 0 := fun s ↦ by
          dsimp [colW]; rw [hsum0]; simp
        simp [hcw0]
      · push Not at hzero
        rcases hzero with ⟨s₀, hs₀⟩
        have hs1 : col_r s₀ = 1 := (hcol_r s₀).resolve_left hs₀
        have hge1 : 1 ≤ ∑ s : Fin S, col_r s := calc
          (1 : ℝ) = col_r s₀ := hs1.symm
          _ ≤ ∑ s : Fin S, col_r s := Finset.single_le_sum
              (fun s _ ↦ by rcases hcol_r s with h | h <;> linarith) (Finset.mem_univ s₀)
        have hcw_eq : ∀ s : Fin S, colW col_r s = (∑ s' : Fin S, col_r s')⁻¹ * col_r s := fun s ↦ by
          dsimp [colW]
          rw [min_eq_right hge1, max_eq_left hge1, one_div]
        have hsq_sum : ∑ s : Fin S, (colW col_r s) ^ 2 = (∑ s' : Fin S, col_r s')⁻¹ := by
          simp_rw [hcw_eq, mul_pow]
          have hcol_s2 : ∀ s : Fin S, col_r s ^ 2 = col_r s := fun s ↦ by
            rcases hcol_r s with h | h <;> simp [h]
          simp_rw [hcol_s2, ← Finset.mul_sum, sq, mul_assoc,
            inv_mul_cancel₀ (by linarith : ∑ s' : Fin S, col_r s' ≠ 0), mul_one]
        rw [hsq_sum]
        exact inv_le_one_of_one_le₀ hge1
    set μ_flat : Measure (Fin k × Fin S → ℝ) :=
      Measure.pi fun _ : Fin k × Fin S ↦ Ber((1 : ℝ), 0, ξ)
    have hmp_flat := measurePreserving_colFlatten k S ξ
    let α : Fin k × Fin S → ℝ := fun q ↦ colW col_r q.2 * c (r.succAbove q.1)
    let S_off : (Fin k → Fin S → ℝ) → ℝ := fun C_rest ↦
      ∑ q : Fin k × Fin S, α q * (C_rest q.1 q.2 - (ξ : ℝ))
    have hsect_sub : {C_rest : Fin k → Fin S → ℝ | (col_r, C_rest) ∈ E_prod} ∩
          {C_rest | ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} ⊆
        {C_rest | u ≤ |S_off C_rest|} := by
      intro C_rest ⟨hC, hCbin⟩
      simp only [Set.mem_ofPred_eq] at hC ⊢
      let M : Fin S → Fin (k + 1) → ℝ := colToMat (ins (col_r, C_rest))
      have hM_bin : IsBinaryMask M := fun s r' ↦ by
        dsimp [M, colToMat, ins]
        by_cases hr' : r' = r
        · subst hr'; simpa using hcol_r s
        · obtain ⟨r'', rfl⟩ := Fin.exists_succAbove_eq hr'
          simpa using hCbin r'' s
      have hM_r : ∀ s : Fin S, M s r = col_r s := fun s ↦ by
        dsimp [M, colToMat, ins]; simp
      have hM_succ : ∀ (r'' : Fin k) (s : Fin S), M s (r.succAbove r'') = C_rest r'' s := by
        intro r'' s; dsimp [M, colToMat, ins]; simp
      have hprod_eq : filterActiveInd M r * (tildePred M a X W r i - predVec (ξ : ℝ) a X W i) =
          centeredMix (ξ : ℝ) r r M * c r + S_off C_rest := by
        have hlin : filterActiveInd M r * (tildePred M a X W r i - predVec (ξ : ℝ) a X W i) =
            ∑ r' : Fin (k + 1), centeredMix (ξ : ℝ) r r' M * c r' := by
          have hsub : tildePred M a X W r i - predVec (ξ : ℝ) a X W i =
              ∑ r' : Fin (k + 1), (mixingCoeff M r r' - (ξ : ℝ)) * c r' := by
            rw [tildePred_eq_sum_mixingCoeff, predVec_apply, scaledCnnOutput_eq_sum,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            dsimp [c]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsub, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r' _ ↦ by rw [centeredMix_def]; ring
        rw [hlin, Fin.sum_univ_succAbove _ r]
        congr 1
        dsimp [S_off]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r'' _ ↦ ?_
        have hcm : centeredMix (ξ : ℝ) r (r.succAbove r'') M =
            ∑ s : Fin S, colW col_r s * (C_rest r'' s - (ξ : ℝ)) := by
          have hws : ∑ s : Fin S, colW col_r s = filterActiveInd M r := by
            have h1 : ∑ s : Fin S, colW col_r s =
                (filterActiveInd M r / filterNormalizer M r) * filterCount M r := by
              simp only [colW, filterActiveInd_def, filterNormalizer_def, filterCount_def, hM_r,
                Finset.mul_sum]
            rw [h1, filterActiveInd_div_filterNormalizer_mul_filterCount hM_bin r]
          have hmul : filterActiveInd M r * mixingCoeff M r (r.succAbove r'') =
              mixingCoeff M r (r.succAbove r'') := by
            rcases filterActiveInd_eq_zero_or_one hM_bin r with h0 | h1
            · rw [mixingCoeff_eq_zero_of_filterActiveInd_eq_zero M _ h0, h0, mul_zero]
            · rw [h1, one_mul]
          calc
            centeredMix (ξ : ℝ) r (r.succAbove r'') M
              = filterActiveInd M r * mixingCoeff M r (r.succAbove r'') -
                  filterActiveInd M r * (ξ : ℝ) := by rw [centeredMix_def, mul_sub]
            _ = mixingCoeff M r (r.succAbove r'') - filterActiveInd M r * (ξ : ℝ) := by rw [hmul]
            _ = (∑ s : Fin S, colW col_r s * M s (r.succAbove r'')) -
                  (∑ s : Fin S, colW col_r s) * (ξ : ℝ) := by
                  rw [hws, mixingCoeff_def]
                  congr 1
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun s _ ↦ by
                    dsimp [colW]; simp only [filterActiveInd_def, filterNormalizer_def,
                      filterCount_def, hM_r]; ring
            _ = ∑ s : Fin S, colW col_r s * (C_rest r'' s - (ξ : ℝ)) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun s _ ↦ by rw [hM_succ]; ring
        rw [hcm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by dsimp [α]; ring
      have hdiag_bd : |centeredMix (ξ : ℝ) r r M * c r| ≤ bias := by
        have hcm_bd : |centeredMix (ξ : ℝ) r r M| ≤ 1 - (ξ : ℝ) := by
          rcases filterActiveInd_eq_zero_or_one hM_bin r with h0 | h1
          · rw [centeredMix_def, h0, zero_mul, abs_zero]; exact sub_nonneg.mpr ξ.2.2
          · rw [centeredMix_def, mixingCoeff_self_of_filterActiveInd_eq_one hM_bin h1, h1, one_mul,
              abs_of_nonneg (sub_nonneg.mpr ξ.2.2)]
        rw [abs_mul]
        calc
          |centeredMix (ξ : ℝ) r r M| * |c r|
            ≤ (1 - (ξ : ℝ)) * ((Real.sqrt (k + 1 : ℕ))⁻¹ * (Real.sqrt Brow + R)) :=
                mul_le_mul hcm_bd hcr_bd (abs_nonneg _) (sub_nonneg.mpr ξ.2.2)
          _ = bias := by dsimp [bias]; ring
      have hC_ineq :
          t ≤ filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i| := hC
      have hfac_eq : filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i| =
          |filterActiveInd M r * (tildePred M a X W r i - predVec (ξ : ℝ) a X W i)| := by
        rw [abs_mul, abs_of_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM_bin r)]
      rw [hfac_eq, hprod_eq] at hC_ineq
      have htri := abs_add_le (centeredMix (ξ : ℝ) r r M * c r) (S_off C_rest)
      linarith
    have hbin_full : μ_rest {C_rest : Fin k → Fin S → ℝ |
        ¬ ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} = 0 :=
      ae_iff.mp hae_rest_bin
    have hprob_mono : μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod} ≤
        μ_rest.real {C_rest | u ≤ |S_off C_rest|} := by
      have hsub1 : {C_rest : Fin k → Fin S → ℝ | (col_r, C_rest) ∈ E_prod} ⊆
          {C_rest | (col_r, C_rest) ∈ E_prod} ∩
              {C_rest | ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} ∪
            {C_rest | ¬ ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} := by
        intro C_rest hC
        by_cases hbin : ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1
        · exact Or.inl ⟨hC, hbin⟩
        · exact Or.inr hbin
      have h0_real : μ_rest.real {C_rest : Fin k → Fin S → ℝ |
          ¬ ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} = 0 := by
        rw [measureReal_eq_zero_iff]; exact hbin_full
      calc
        μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod}
          ≤ μ_rest.real ({C_rest | (col_r, C_rest) ∈ E_prod} ∩
              {C_rest | ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} ∪
              {C_rest | ¬ ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1}) :=
              measureReal_mono hsub1
        _ ≤ μ_rest.real ({C_rest | (col_r, C_rest) ∈ E_prod} ∩
              {C_rest | ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1}) +
            μ_rest.real {C_rest : Fin k → Fin S → ℝ |
              ¬ ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1} :=
              measureReal_union_le _ _
        _ = μ_rest.real ({C_rest | (col_r, C_rest) ∈ E_prod} ∩
              {C_rest | ∀ (r'' : Fin k) (s : Fin S), C_rest r'' s = 0 ∨ C_rest r'' s = 1}) := by
              rw [h0_real, add_zero]
        _ ≤ μ_rest.real {C_rest | u ≤ |S_off C_rest|} := measureReal_mono hsect_sub
    have hflat_eq : μ_rest.real {C_rest | u ≤ |S_off C_rest|} =
        μ_flat.real {Z : Fin k × Fin S → ℝ | u ≤ |∑ q : Fin k × Fin S, α q * (Z q - (ξ : ℝ))|} := by
      have hm_set : MeasurableSet {Z : Fin k × Fin S → ℝ |
          u ≤ |∑ q : Fin k × Fin S, α q * (Z q - (ξ : ℝ))|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp
          (Finset.measurable_sum Finset.univ fun q _ ↦
            ((measurable_pi_apply q).sub_const _).const_mul _))
      dsimp only [μ_flat]
      rw [← hmp_flat.map_eq, map_measureReal_apply hmp_flat.measurable hm_set]
      rfl
    have hsubg_sum : (∑ q : Fin k × Fin S, α q ^ 2) ≤ 4 * (n : ℝ) * κ ^ 2 := calc
      ∑ q : Fin k × Fin S, α q ^ 2
        = (∑ s : Fin S, (colW col_r s) ^ 2) * ∑ r'' : Fin k, (c (r.succAbove r'')) ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r'' _ ↦ by dsimp [α]; ring
      _ ≤ 1 * (4 * (n : ℝ) * κ ^ 2) :=
          mul_le_mul hcol_sq hcsq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      _ = 4 * (n : ℝ) * κ ^ 2 := one_mul _
    by_cases hsum0 : (∑ q : Fin k × Fin S, α q ^ 2) = 0
    · have hα0 : ∀ q : Fin k × Fin S, α q = 0 := fun q ↦ by
        have hq_sq := Finset.single_le_sum (f := fun q' : Fin k × Fin S ↦ α q' ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
        rw [hsum0] at hq_sq
        exact sq_eq_zero_iff.mp (le_antisymm hq_sq (sq_nonneg _))
      have hZ0 : ∀ Z : Fin k × Fin S → ℝ, ∑ q : Fin k × Fin S, α q * (Z q - (ξ : ℝ)) = 0 :=
        fun Z ↦ Finset.sum_eq_zero fun q _ ↦ by rw [hα0 q, zero_mul]
      rcases hu0.eq_or_lt with hu_eq0 | hu_pos
      · rw [← hu_eq0]
        calc
          μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod} ≤ 1 := measureReal_le_one
          _ ≤ 2 * Real.exp (-0 ^ 2 / (8 * (n : ℝ) * κ ^ 2)) := by norm_num
      · have hempty : {Z : Fin k × Fin S → ℝ |
            u ≤ |∑ q : Fin k × Fin S, α q * (Z q - (ξ : ℝ))|} = ∅ := by
          ext Z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          rw [hZ0 Z, abs_zero]
          exact hu_pos
        rw [hflat_eq, hempty, measureReal_empty] at hprob_mono
        exact hprob_mono.trans (by positivity)
    · have hsum_pos : 0 < ∑ q : Fin k × Fin S, α q ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
      let Y : Fin k × Fin S → (Fin k × Fin S → ℝ) → ℝ :=
        fun q Z ↦ α q * (Z q - (ξ : ℝ))
      have hindep : iIndepFun Y μ_flat :=
        (iIndepFun_pi (X := fun _ : Fin k × Fin S ↦ (id : ℝ → ℝ))
          fun _ ↦ aemeasurable_id).comp (fun q x ↦ α q * (x - (ξ : ℝ)))
          fun q ↦ (measurable_id.sub_const _).const_mul _
      have hY_subG :
          ∀ q : Fin k × Fin S, HasSubgaussianMGF (Y q) ⟨α q ^ 2, sq_nonneg _⟩ μ_flat := by
        intro q
        have hlaw_q : HasLaw (fun Z : Fin k × Fin S → ℝ ↦ Z q) Ber((1 : ℝ), 0, ξ) μ_flat :=
          ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
        have hm_Yq : AEMeasurable (Y q) μ_flat := by
          have hm : Measurable (fun Z : Fin k × Fin S → ℝ ↦ α q * (Z q - (ξ : ℝ))) :=
            measurable_const.mul ((measurable_pi_apply q).sub measurable_const)
          exact hm.aemeasurable
        have hae_Z : ∀ᵐ Z ∂μ_flat, Z q = 0 ∨ Z q = 1 :=
          ae_pi_bernoulli_eq_zero_or_one ξ q
        have hae_Y : ∀ᵐ Z ∂μ_flat, Y q Z ∈ Set.Icc (-|α q|) |α q| := by
          filter_upwards [hae_Z] with Z hZ
          have hZq : |Z q - (ξ : ℝ)| ≤ 1 := by
            rcases hZ with hZ0 | hZ0 <;> rw [abs_le] <;> constructor <;>
              linarith only [ξ.2.1, ξ.2.2, hZ0]
          have hYq : |Y q Z| ≤ |α q| := by
            dsimp [Y]; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hZq
          exact abs_le.mp hYq
        have hmean : μ_flat[Y q] = 0 := by
          have hi : Integrable (fun Z : Fin k × Fin S → ℝ ↦ Z q) μ_flat :=
            hlaw_q.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 ξ id)
          change ∫ Z, α q * (Z q - (ξ : ℝ)) ∂μ_flat = 0
          rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const,
            smul_eq_mul, probReal_univ, one_mul, hlaw_q.integral_eq,
            integral_id_bernoulliMeasure, sub_self, mul_zero]
        have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm_Yq hae_Y hmean
        have hparam : (‖|α q| - (-|α q|)‖₊ / 2 : ℝ≥0) ^ 2 = ⟨α q ^ 2, sq_nonneg _⟩ := by
          ext
          simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
          rw [show |α q| - -|α q| = 2 * |α q| by ring, abs_of_nonneg (by positivity)]
          ring_nf
          exact sq_abs _
        rwa [hparam] at hsg
      have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
        (s := Finset.univ) (fun q _ ↦ hY_subG q) hu0
      have hindep_neg : iIndepFun (fun q Z ↦ -Y q Z) μ_flat :=
        hindep.comp (fun _ ↦ (- ·)) fun _ ↦ measurable_neg
      have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
        (s := Finset.univ) (fun q _ ↦ (hY_subG q).neg) hu0
      have hsub_union : {Z : Fin k × Fin S → ℝ |
            u ≤ |∑ q : Fin k × Fin S, α q * (Z q - (ξ : ℝ))|} ⊆
          {Z | u ≤ ∑ q : Fin k × Fin S, Y q Z} ∪ {Z | u ≤ ∑ q : Fin k × Fin S, -Y q Z} := by
        intro Z hZ
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hZ ⊢
        rw [Finset.sum_neg_distrib]
        rcases le_abs.mp hZ with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by linarith only [h2])
      have hexp_le : -u ^ 2 / (2 * ↑(∑ q : Fin k × Fin S, (⟨α q ^ 2, sq_nonneg _⟩ : ℝ≥0))) ≤
          -u ^ 2 / (8 * (n : ℝ) * κ ^ 2) := by
        have hcoe : (↑(∑ q : Fin k × Fin S, (⟨α q ^ 2, sq_nonneg _⟩ : ℝ≥0)) : ℝ) =
            ∑ q : Fin k × Fin S, α q ^ 2 :=
          NNReal.coe_sum Finset.univ (fun q : Fin k × Fin S ↦ (⟨α q ^ 2, sq_nonneg _⟩ : ℝ≥0))
        rw [hcoe]
        have h2sum : 2 * ∑ q : Fin k × Fin S, α q ^ 2 ≤ 8 * (n : ℝ) * κ ^ 2 := by
          linarith only [hsubg_sum]
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) h2sum
      calc
        μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod}
          ≤ μ_flat.real {Z | u ≤ |∑ q : Fin k × Fin S, α q * (Z q - (ξ : ℝ))|} :=
              hprob_mono.trans_eq hflat_eq
        _ ≤ μ_flat.real ({Z | u ≤ ∑ q : Fin k × Fin S, Y q Z} ∪
              {Z | u ≤ ∑ q : Fin k × Fin S, -Y q Z}) := measureReal_mono hsub_union
        _ ≤ μ_flat.real {Z | u ≤ ∑ q : Fin k × Fin S, Y q Z} +
              μ_flat.real {Z | u ≤ ∑ q : Fin k × Fin S, -Y q Z} := measureReal_union_le _ _
        _ ≤ Real.exp (-u ^ 2 / (2 * ↑(∑ q : Fin k × Fin S, (⟨α q ^ 2, sq_nonneg _⟩ : ℝ≥0)))) +
              Real.exp (-u ^ 2 / (2 * ↑(∑ q : Fin k × Fin S, (⟨α q ^ 2, sq_nonneg _⟩ : ℝ≥0)))) :=
              add_le_add hpos hneg
        _ ≤ 2 * Real.exp (-u ^ 2 / (8 * (n : ℝ) * κ ^ 2)) := by
              linarith only [Real.exp_le_exp.mpr hexp_le]
  calc
    (μ_r.prod μ_rest).real E_prod
      = ∫ col_r : Fin S → ℝ, μ_rest.real {C_rest | (col_r, C_rest) ∈ E_prod} ∂μ_r := hprod_ind
    _ ≤ ∫ _col_r : Fin S → ℝ, 2 * Real.exp (-u ^ 2 / (8 * (n : ℝ) * κ ^ 2)) ∂μ_r :=
        integral_mono_ae hint_sect (integrable_const _) hcol_bound
    _ = 2 * Real.exp (-u ^ 2 / (8 * (n : ℝ) * κ ^ 2)) := by
        simp [integral_const, smul_eq_mul, probReal_univ]

/-- Per-step Hoeffding tail bound on the active-weighted surrogate prediction discrepancy:
for fixed $\mathbf{W}$ in the $R$-ball around $\mathbf{W}_0$, $r \in [m]$, $i \in [n]$, and
$t \ge (1 - \xi)(\sqrt{B_{\mathrm{row}}} + R) / \sqrt{m}$,
$\mathbb{P}_{\mathbf{M}}(t \le N_r^\perp |\tilde{u}_r^{(i)} - u^{(i)}|) \le
2 \exp\left(-\frac{(t - (1 - \xi)(\sqrt{B_{\mathrm{row}}} + R)/\sqrt{m})^2}
{8 n \kappa^2}\right)$. -/
theorem prob_filterActiveInd_mul_abs_tildePred_sub_gt_le {n S m p d : ℕ} (ξ : I)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)} {κ R Brow t : ℝ}
    (hBrow : 0 ≤ Brow) (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow)
    (ht : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m ≤ t)
    (r : Fin m) (i : Fin n) :
    (stepMaskMeasure S m ξ).real
        {M | t ≤ filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|} ≤
      2 * Real.exp
        (-(t - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 / (8 * n * κ ^ 2)) := by
  rcases Nat.eq_zero_or_pos S with rfl | _hSpos
  · have h0 : ∀ M : Fin 0 → Fin m → ℝ,
        filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i| = 0 := fun M ↦ by
      simp [filterActiveInd_def, filterCount_def]
    have hbias0 : 0 ≤ (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m := by
      have hR0 : 0 ≤ R := (norm_nonneg (W r - W₀ r)).trans (hW r)
      have h1ξ : 0 ≤ 1 - (ξ : ℝ) := sub_nonneg.mpr ξ.2.2
      positivity
    have ht0 : 0 ≤ t := hbias0.trans ht
    rcases ht0.eq_or_lt with rfl | ht_pos
    · calc
        (stepMaskMeasure 0 m ξ).real _ ≤ 1 := measureReal_le_one
        _ ≤ 2 * Real.exp
              (-(0 - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 /
                (8 * n * κ ^ 2)) := by
            have hbias_eq0 : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m = 0 :=
              le_antisymm ht hbias0
            rw [hbias_eq0]; norm_num
    · have hempty : {M : Fin 0 → Fin m → ℝ |
          t ≤ filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|} = ∅ := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [h0 M]
        exact ht_pos
      rw [hempty, measureReal_empty]; positivity
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have h0 : ∀ M : Fin S → Fin m → ℝ,
        filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i| = 0 := fun M ↦ by
      simp [tildePred_def, subnetOutput_def, predVec_apply, scaledCnnOutput_def, cnnOutput_def]
    have hbias0 : 0 ≤ (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m := by
      have hR0 : 0 ≤ R := (norm_nonneg (W r - W₀ r)).trans (hW r)
      have h1ξ : 0 ≤ 1 - (ξ : ℝ) := sub_nonneg.mpr ξ.2.2
      positivity
    have ht0 : 0 ≤ t := hbias0.trans ht
    rcases ht0.eq_or_lt with rfl | ht_pos
    · calc
        (stepMaskMeasure S m ξ).real _ ≤ 1 := measureReal_le_one
        _ ≤ 2 * Real.exp
              (-(0 - (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m) ^ 2 /
                (8 * n * κ ^ 2)) := by
            have hbias_eq0 : (1 - (ξ : ℝ)) * (Real.sqrt Brow + R) / Real.sqrt m = 0 :=
              le_antisymm ht hbias0
            rw [hbias_eq0]; norm_num
    · have hempty : {M : Fin S → Fin m → ℝ |
          t ≤ filterActiveInd M r * |tildePred M a X W r i - predVec (ξ : ℝ) a X W i|} = ∅ := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [h0 M]
        exact ht_pos
      rw [hempty, measureReal_empty]; positivity
  match m, r, a, ha, W₀, W, hW, hinner, hrow with
  | 0, r, _, _, _, _, _, _, _ => exact Fin.elim0 r
  | k + 1, r, a, ha, W₀, W, hW, hinner, hrow =>
      exact prob_filterActiveInd_mul_abs_tildePred_sub_gt_le_succ ξ hppos ha hX hBrow
        hW hinner hrow ht r i

end

end Papers.arxiv_2210_16105
