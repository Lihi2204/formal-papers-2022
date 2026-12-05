module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.FiniteN.Integrals

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disc-Disc and Disc-Exterior Correlation-Integral Representations of Number Variance

This module formalizes under standard Lean axioms the $2$-point correlation-integral formulas for
the finite-$N$ number variances $V_N^{(2)}(a)$ and $V_N^{(4)}(a)$ over both the interior disc
$D_a \times D_a$ and the disc-exterior domain $D_a \times D_a^c$, together with a conjugation
integrability helper on radially symmetric sets.

## Main declarations

- `Papers.arxiv_2206_08815.complexNumberVariance_eq_integral_disc`
- `Papers.arxiv_2206_08815.complexNumberVariance_eq_integral_ext`
- `Papers.arxiv_2206_08815.symplecticNumberVariance_eq_integral_disc`
- `Papers.arxiv_2206_08815.symplecticNumberVariance_eq_integral_ext`
- `Papers.arxiv_2206_08815.integrableOn_comp_conj_set`

## Source correspondence

- `ABEv2.tex`, Section 2.2 (`\eqref{VN R12}`, lines 979–995).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

private theorem factorial_div_sub_two {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) = (N.factorial : ℝ) / ((N - 2).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hfac : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    simp [Nat.factorial_succ, mul_assoc]
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  rw [hfac, Nat.cast_mul, Nat.cast_mul]; field_simp [hne]

private theorem discCount_sq_eq (N : ℕ) (a : ℝ) (z : Fin N → ℂ) :
    discCount N a z ^ 2 =
      discCount N a z +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0) := by
  rw [discCount_apply, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1; split_ifs <;> ring

private theorem setIntegral_compl_disc_eq_ext {f : ℂ → ℝ} (hf : Integrable f planarAreaMeasure)
    (a : ℝ) :
    ∫ w : ℂ, f w ∂planarAreaMeasure =
      (∫ w in {w : ℂ | ‖w‖ < a}, f w ∂planarAreaMeasure) +
        ∫ w in {w : ℂ | a < ‖w‖}, f w ∂planarAreaMeasure := by
  have hGe : MeasurableSet {w : ℂ | a ≤ ‖w‖} :=
    measurableSet_Ici.preimage continuous_norm.measurable
  have hGt : MeasurableSet {w : ℂ | a < ‖w‖} :=
    measurableSet_Ioi.preimage continuous_norm.measurable
  have huniv : {w : ℂ | ‖w‖ < a} ∪ {w : ℂ | a ≤ ‖w‖} = Set.univ := by
    ext w; simp [lt_or_ge]
  have hdisj1 : Disjoint {w : ℂ | ‖w‖ < a} {w : ℂ | a ≤ ‖w‖} :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ not_lt_of_ge (by simpa using hw2) (by simpa using hw1)
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union hdisj1 hGe (hf.mono_measure Measure.restrict_le_self)
      (hf.mono_measure Measure.restrict_le_self)]
  congr 1
  have hge_split : {w : ℂ | a ≤ ‖w‖} = {w : ℂ | ‖w‖ = a} ∪ {w : ℂ | a < ‖w‖} := by
    ext w; simp only [Set.mem_ofPred_eq, mem_union, le_iff_eq_or_lt, eq_comm]
  have hdisj2 : Disjoint {w : ℂ | ‖w‖ = a} {w : ℂ | a < ‖w‖} :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ by simp only [Set.mem_ofPred_eq] at hw1 hw2; linarith
  rw [hge_split, setIntegral_union hdisj2 hGt (hf.mono_measure Measure.restrict_le_self)
    (hf.mono_measure Measure.restrict_le_self),
    setIntegral_measure_zero _ (planarAreaMeasure_circle a), zero_add]

private theorem integral_offDiag_discInd {N : ℕ} (hN : 1 ≤ N) {W : (Fin N → ℂ) → ℝ}
    (hW_perm : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ), W (z ∘ σ) = W z)
    (hW_int : Integrable W (configAreaMeasure N)) (Z : ℝ) (μ : Measure (Fin N → ℂ))
    (hμ_eq : ∀ f : (Fin N → ℂ) → ℝ, ∫ z, f z ∂μ = ∫ z, (W z / Z) • f z ∂configAreaMeasure N)
    (R2 : ℂ → ℂ → ℝ)
    (hR2_eq : ∀ (h2 : 2 ≤ N) (z w : ℂ),
      R2 z w = ((N.factorial : ℝ) / ((N - 2).factorial : ℝ)) *
        ∫ r : Fin (N - 2) → ℂ,
          W (Fin.append ![z, w] r ∘ Fin.cast (Nat.add_sub_of_le h2).symm) / Z
          ∂configAreaMeasure (N - 2))
    (hR2_one : N = 1 → ∀ z w : ℂ, R2 z w = 0) (a : ℝ) :
    ∫ z, (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0)) ∂μ =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
        R2 z w ∂planarAreaMeasure ∂planarAreaMeasure := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · have hzero (z : Fin 1 → ℂ) :
        (∑ i : Fin 1, ∑ j ∈ Finset.univ.erase i,
          (if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0)) = 0 := by simp
    simp_rw [hzero, hR2_one rfl, integral_zero]
  · rw [hμ_eq]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_gibbs_mul_two_discInd hW_int Z a i j]
    have hsum_i (i : Fin N) :
        (∫ z, ∑ j ∈ Finset.univ.erase i,
            (W z / Z) * ((if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0))
          ∂configAreaMeasure N) =
        ((N - 1 : ℕ) : ℝ) *
          ∫ u in {z : ℂ | ‖z‖ < a}, ∫ w in {z : ℂ | ‖z‖ < a},
            (∫ r : Fin (N - 2) → ℂ,
              W (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le h2).symm) / Z
              ∂configAreaMeasure (N - 2)) ∂planarAreaMeasure ∂planarAreaMeasure := by
      rw [integral_finsetSum _ fun j _ ↦ integrable_gibbs_mul_two_discInd hW_int Z a i j]
      have hcongr : ∀ j ∈ Finset.univ.erase i,
          (∫ z, (W z / Z) * ((if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0))
            ∂configAreaMeasure N) =
          ∫ u in {z : ℂ | ‖z‖ < a}, ∫ w in {z : ℂ | ‖z‖ < a},
            (∫ r : Fin (N - 2) → ℂ,
              W (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le h2).symm) / Z
              ∂configAreaMeasure (N - 2)) ∂planarAreaMeasure ∂planarAreaMeasure := fun j hj ↦
        integral_two_coord_marginal h2 hW_perm hW_int Z a (Finset.mem_erase.mp hj).1.symm
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hsum_i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      factorial_div_sub_two h2, ← integral_const_mul]
    refine setIntegral_congr_fun
      (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun
      (measurableSet_Iio.preimage continuous_norm.measurable) fun w _ ↦ ?_
    exact (hR2_eq h2 z w).symm

private theorem measurable_discInd {N : ℕ} (a : ℝ) (i : Fin N) :
    Measurable fun z : Fin N → ℂ ↦ if ‖z i‖ < a then (1 : ℝ) else 0 :=
  Measurable.ite
    (measurableSet_Iio.preimage (continuous_norm.comp (continuous_apply i)).measurable)
    measurable_const measurable_const

private theorem variance_eq_integral_disc_of {N : ℕ} (a : ℝ) (μ : Measure (Fin N → ℂ))
    [IsProbabilityMeasure μ] (R1 : ℂ → ℝ) (R2 : ℂ → ℂ → ℝ) (E : ℝ)
    (hE_def : E = ∫ z, discCount N a z ∂μ)
    (hE_corr : E = ∫ z in {z : ℂ | ‖z‖ < a}, R1 z ∂planarAreaMeasure)
    (hoff : ∫ z, (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0)) ∂μ =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
        R2 z w ∂planarAreaMeasure ∂planarAreaMeasure)
    (hR1_int : Integrable R1 planarAreaMeasure) (hR2_int : ∀ z, Integrable (R2 z) planarAreaMeasure)
    (hR2_z_int : IntegrableOn
      (fun z : ℂ ↦ ∫ w in {w : ℂ | ‖w‖ < a}, R2 z w ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure) :
    ProbabilityTheory.variance (discCount N a) μ =
      (∫ z in {z : ℂ | ‖z‖ < a}, R1 z ∂planarAreaMeasure) +
        ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
          (R2 z w - R1 z * R1 w) ∂planarAreaMeasure ∂planarAreaMeasure := by
  rw [variance_eq_sub (memLp_discCount N a 2 μ), ← hE_def]
  have hint1 : Integrable (discCount N a) μ := (memLp_discCount N a 1 μ).integrable (by norm_num)
  have hint2 : Integrable (fun z : Fin N → ℂ ↦
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0)) μ := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    exact MemLp.integrable (q := 1) (by norm_num)
      (MemLp.of_bound ((measurable_discInd a i).mul (measurable_discInd a j)).aestronglyMeasurable
        1 (ae_of_all _ fun z ↦ by split_ifs <;> norm_num))
  have hsq_int : (∫ z, discCount N a z ^ 2 ∂μ) =
      E + ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
        R2 z w ∂planarAreaMeasure ∂planarAreaMeasure := by
    simp_rw [discCount_sq_eq]
    rw [integral_add hint1 hint2, ← hE_def, hoff]
  have hprod_eq : (∫ z in {z : ℂ | ‖z‖ < a}, R1 z ∂planarAreaMeasure) ^ 2 =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
        R1 z * R1 w ∂planarAreaMeasure ∂planarAreaMeasure := by
    rw [sq, ← integral_mul_const]
    exact setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦
      (integral_const_mul _ _).symm
  have hint_z_prod : IntegrableOn
      (fun z : ℂ ↦ ∫ w in {w : ℂ | ‖w‖ < a}, R1 z * R1 w ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure := by
    simp_rw [integral_const_mul]
    exact (hR1_int.mul_const _).mono_measure Measure.restrict_le_self
  dsimp only [Pi.pow_apply]
  rw [hsq_int, hE_corr, hprod_eq, add_sub_assoc, ← integral_sub hR2_z_int hint_z_prod]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦ ?_
  rw [← integral_sub ((hR2_int z).mono_measure Measure.restrict_le_self)
    ((hR1_int.const_mul _).mono_measure Measure.restrict_le_self)]

private theorem variance_eq_integral_ext_of (R1 : ℂ → ℝ) (R2 : ℂ → ℂ → ℝ) (a : ℝ) (V : ℝ)
    (hV_disc : V =
      (∫ z in {z : ℂ | ‖z‖ < a}, R1 z ∂planarAreaMeasure) +
        ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
          (R2 z w - R1 z * R1 w) ∂planarAreaMeasure ∂planarAreaMeasure)
    (hR1_int : Integrable R1 planarAreaMeasure) (hR2_int : ∀ z, Integrable (R2 z) planarAreaMeasure)
    (hfull : ∀ z, ∫ w : ℂ, (R1 z * R1 w - R2 z w) ∂planarAreaMeasure = R1 z)
    (hR2_z_int : IntegrableOn
      (fun z : ℂ ↦ ∫ w in {w : ℂ | ‖w‖ < a}, R2 z w ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure) :
    V = ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
      (R1 z * R1 w - R2 z w) ∂planarAreaMeasure ∂planarAreaMeasure := by
  rw [hV_disc]
  have hpoint (z : ℂ) :
      R1 z + (∫ w in {w : ℂ | ‖w‖ < a}, (R2 z w - R1 z * R1 w) ∂planarAreaMeasure) =
        ∫ w in {w : ℂ | a < ‖w‖}, (R1 z * R1 w - R2 z w) ∂planarAreaMeasure := by
    have hsplit := setIntegral_compl_disc_eq_ext ((hR1_int.const_mul (R1 z)).sub (hR2_int z)) a
    dsimp only [Pi.sub_apply] at hsplit
    rw [hfull z] at hsplit
    have hneg : (∫ w in {w : ℂ | ‖w‖ < a}, (R2 z w - R1 z * R1 w) ∂planarAreaMeasure) =
        -(∫ w in {w : ℂ | ‖w‖ < a}, (R1 z * R1 w - R2 z w) ∂planarAreaMeasure) := by
      rw [← integral_neg]; congr 1; ext w; ring
    rw [hneg]; linarith
  have hint_diff : IntegrableOn
      (fun z : ℂ ↦ ∫ w in {w : ℂ | ‖w‖ < a}, (R2 z w - R1 z * R1 w) ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure := by
    have hsub (z : ℂ) :
        (∫ w in {w : ℂ | ‖w‖ < a}, (R2 z w - R1 z * R1 w) ∂planarAreaMeasure) =
          (∫ w in {w : ℂ | ‖w‖ < a}, R2 z w ∂planarAreaMeasure) -
            ∫ w in {w : ℂ | ‖w‖ < a}, R1 z * R1 w ∂planarAreaMeasure :=
      integral_sub ((hR2_int z).mono_measure Measure.restrict_le_self)
        ((hR1_int.const_mul _).mono_measure Measure.restrict_le_self)
    simp_rw [hsub]
    refine hR2_z_int.sub ?_
    simp_rw [integral_const_mul]
    exact (hR1_int.mul_const _).mono_measure Measure.restrict_le_self
  rw [← integral_add (hR1_int.mono_measure Measure.restrict_le_self) hint_diff]
  exact setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable)
    fun z _ ↦ hpoint z

private theorem integrableOn_complexCorrFun_two_inner {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) (hN : 1 ≤ N) (a : ℝ) :
    IntegrableOn
      (fun z : ℂ ↦ ∫ w in {w : ℂ | ‖w‖ < a}, complexCorrFun N 2 g ![z, w] ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure := by
  refine Integrable.mono'
    (((integrable_complexCorrFun_one h hN).const_mul ((N - 1 : ℕ) : ℝ)).mono_measure
      Measure.restrict_le_self) ?_ ?_
  · have hrew (z : ℂ) :
        (∫ w in {w : ℂ | ‖w‖ < a}, complexCorrFun N 2 g ![z, w] ∂planarAreaMeasure) =
          complexCorrFun N 1 g ![z] *
            (∫ w in {w : ℂ | ‖w‖ < a}, complexCorrFun N 1 g ![w] ∂planarAreaMeasure) -
          ∫ w in {w : ℂ | ‖w‖ < a}, ‖planarKernel N g z w‖ ^ 2 ∂planarAreaMeasure := by
      have heq_w (w : ℂ) : complexCorrFun N 2 g ![z, w] =
          complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w] - ‖planarKernel N g z w‖ ^ 2 := by
        linarith [complexCorrFun_one_mul_sub_two h hN z w]
      have hint_K : IntegrableOn (fun w : ℂ ↦ ‖planarKernel N g z w‖ ^ 2)
          {w : ℂ | ‖w‖ < a} planarAreaMeasure := by
        simp_rw [← complexCorrFun_one_mul_sub_two h hN z]
        exact (((integrable_complexCorrFun_one h hN).const_mul _).sub
          (integrable_complexCorrFun_two h z)).mono_measure Measure.restrict_le_self
      simp_rw [heq_w]
      rw [integral_sub (((integrable_complexCorrFun_one h hN).const_mul _).mono_measure
        Measure.restrict_le_self) hint_K, integral_const_mul]
    simp_rw [hrew]
    have hg_meas : Measurable g := ((hasFiniteMoments_iff N N g).mp h).1
    have hK_meas : StronglyMeasurable fun p : ℂ × ℂ ↦ ‖planarKernel N g p.1 p.2‖ ^ 2 := by
      have hc : Measurable fun p : ℂ × ℂ ↦ planarKernel N g p.1 p.2 := by
        simp only [planarKernel_def]
        refine (Complex.continuous_ofReal.measurable.comp
          (((measurable_halfBoltzmannWeight hg_meas).comp measurable_fst).mul
            ((measurable_halfBoltzmannWeight hg_meas).comp measurable_snd))).mul
          (Finset.measurable_sum _ fun j _ ↦ ?_)
        exact (((measurable_fst.mul
          (Complex.continuous_conj.measurable.comp measurable_snd)).pow_const j).div_const _)
      exact ((continuous_norm.pow 2).measurable.comp hc).stronglyMeasurable
    exact ((((integrable_complexCorrFun_one h hN).mono_measure
      Measure.restrict_le_self).aestronglyMeasurable.mul_const _).sub
      hK_meas.integral_prod_right'.aestronglyMeasurable)
  · refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ complexCorrFun_nonneg N 2 g ![z, w])]
    rcases eq_or_lt_of_le hN with rfl | h2
    · simp [complexCorrFun_of_gt g (by omega : 1 < 2)]
    · calc
        ∫ w in {w : ℂ | ‖w‖ < a}, complexCorrFun N 2 g ![z, w] ∂planarAreaMeasure
          ≤ ∫ w : ℂ, complexCorrFun N 2 g ![z, w] ∂planarAreaMeasure :=
            setIntegral_le_integral (integrable_complexCorrFun_two h z)
              (ae_of_all _ fun w ↦ complexCorrFun_nonneg N 2 g ![z, w])
        _ = ((N - 1 : ℕ) : ℝ) * complexCorrFun N 1 g ![z] :=
            integral_complexCorrFun_two h h2 z

/-- Disc-disc correlation-integral representation of $V_N^{(2)}(a)$ for $N \ge 1$
(`\eqref{VN R12}`, first line). -/
theorem complexNumberVariance_eq_integral_disc {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) (hN : 1 ≤ N) (a : ℝ) :
    complexNumberVariance N g a =
      (∫ z in {z : ℂ | ‖z‖ < a}, complexCorrFun N 1 g ![z] ∂planarAreaMeasure) +
        ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
          (complexCorrFun N 2 g ![z, w] -
            complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w])
          ∂planarAreaMeasure ∂planarAreaMeasure := by
  have : IsProbabilityMeasure (complexCoulombMeasure N g) :=
    isProbabilityMeasure_complexCoulombMeasure h
  have hoff := integral_offDiag_discInd hN (fun σ z ↦ complexGibbsWeight_comp_perm N g z σ)
    (integrable_complexGibbsWeight h) (complexPartitionFun N g) (complexCoulombMeasure N g)
    (fun f ↦ integral_complexCoulombMeasure h f) (fun z w ↦ complexCorrFun N 2 g ![z, w])
    (fun h2 z w ↦ by rw [complexCorrFun_def]; simp [h2])
    (fun h1 z w ↦ by subst h1; exact complexCorrFun_of_gt g (by omega : 1 < 2) ![z, w]) a
  rw [complexNumberVariance_def]
  exact variance_eq_integral_disc_of a (complexCoulombMeasure N g)
    (fun z ↦ complexCorrFun N 1 g ![z]) (fun z w ↦ complexCorrFun N 2 g ![z, w])
    (complexExpectedCount N g a) (complexExpectedCount_def N g a)
    (complexExpectedCount_eq_integral_corrFun h hN a) hoff
    (integrable_complexCorrFun_one h hN) (integrable_complexCorrFun_two h)
    (integrableOn_complexCorrFun_two_inner h hN a)

/-- Disc-exterior correlation-integral representation of $V_N^{(2)}(a)$ for $N \ge 1$
(`\eqref{VN R12}`, second line). -/
theorem complexNumberVariance_eq_integral_ext {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) (hN : 1 ≤ N) (a : ℝ) :
    complexNumberVariance N g a =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        (complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w] - complexCorrFun N 2 g ![z, w])
        ∂planarAreaMeasure ∂planarAreaMeasure := by
  refine variance_eq_integral_ext_of (fun z ↦ complexCorrFun N 1 g ![z])
    (fun z w ↦ complexCorrFun N 2 g ![z, w]) a (complexNumberVariance N g a)
    (complexNumberVariance_eq_integral_disc h hN a)
    (integrable_complexCorrFun_one h hN) (integrable_complexCorrFun_two h) (fun z ↦ ?_)
    (integrableOn_complexCorrFun_two_inner h hN a)
  rw [integral_sub ((integrable_complexCorrFun_one h hN).const_mul _)
    (integrable_complexCorrFun_two h z), integral_const_mul, integral_complexCorrFun_one h hN]
  rcases eq_or_lt_of_le hN with rfl | h2
  · simp [complexCorrFun_of_gt g (by omega : 1 < 2)]
  · rw [integral_complexCorrFun_two h h2 z, Nat.cast_sub hN]; ring

private theorem measurable_symplecticCorrFun_two {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (h2 : 2 ≤ N) :
    Measurable fun p : ℂ × ℂ ↦ symplecticCorrFun N 2 g ![p.1, p.2] := by
  have hg_meas : Measurable g := ((hasFiniteMoments_iff N (2 * N) g).mp h).1
  have hpoly_meas (m : ℕ) : Measurable (skewPoly N g m) := by
    by_cases hm : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hfn : skewPoly N g (2 * k) = fun z : ℂ ↦
          z ^ (2 * k) + ∑ l ∈ Finset.range k, z ^ (2 * l) *
            ∏ j ∈ Finset.range (k - l),
              (planarMoment N g (2 * l + 2 * j + 2) : ℂ) /
                (planarMoment N g (2 * l + 2 * j + 1) : ℂ) := by
        ext z; exact skewPoly_two_mul N g k z
      rw [hfn]
      exact (continuous_pow _).measurable.add
        (Finset.measurable_sum _ fun l _ ↦ ((continuous_pow _).measurable.mul_const _))
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have hfn : skewPoly N g (2 * k + 1) = fun z : ℂ ↦ z ^ (2 * k + 1) := by
        ext z; exact skewPoly_two_mul_add_one N g k z
      rw [hfn]; exact (continuous_pow _).measurable
  have hG_meas : Measurable fun p : ℂ × ℂ ↦ skewPreKernelG N g p.1 p.2 := by
    have hfn : (fun p : ℂ × ℂ ↦ skewPreKernelG N g p.1 p.2) = fun p : ℂ × ℂ ↦
        ∑ k ∈ Finset.range N, skewPoly N g (2 * k + 1) p.1 * skewPoly N g (2 * k) p.2 /
          (skewNorm N g k : ℂ) := by ext p; exact skewPreKernelG_def N g p.1 p.2
    rw [hfn]
    exact Finset.measurable_sum _ fun k _ ↦
      (((hpoly_meas _).comp measurable_fst).mul ((hpoly_meas _).comp measurable_snd)).div_const _
  have hκ_meas : Measurable fun p : ℂ × ℂ ↦ skewPreKernel N g p.1 p.2 := by
    have hfn : (fun p : ℂ × ℂ ↦ skewPreKernel N g p.1 p.2) = fun p : ℂ × ℂ ↦
        skewPreKernelG N g p.1 p.2 - skewPreKernelG N g p.2 p.1 := by
      ext p; exact skewPreKernel_def N g p.1 p.2
    rw [hfn]; exact hG_meas.sub (hG_meas.comp measurable_swap)
  have hfn : (fun p : ℂ × ℂ ↦ symplecticCorrFun N 2 g ![p.1, p.2]) = fun p : ℂ × ℂ ↦
      ((starRingEnd ℂ p.1 - p.1) * (starRingEnd ℂ p.2 - p.2) *
        ((boltzmannWeight N g p.1 * boltzmannWeight N g p.2 : ℝ) : ℂ) *
        (skewPreKernel N g p.1 (starRingEnd ℂ p.1) *
          skewPreKernel N g p.2 (starRingEnd ℂ p.2) -
          (‖skewPreKernel N g p.1 p.2‖ ^ 2 : ℂ) +
          (‖skewPreKernel N g p.1 (starRingEnd ℂ p.2)‖ ^ 2 : ℂ))).re := by
    ext p; rw [← symplecticCorrFun_two h h2 p.1 p.2, Complex.ofReal_re]
  rw [hfn]
  have h1 : Measurable fun p : ℂ × ℂ ↦ starRingEnd ℂ p.1 - p.1 :=
    (Complex.continuous_conj.measurable.comp measurable_fst).sub measurable_fst
  have h2m : Measurable fun p : ℂ × ℂ ↦ starRingEnd ℂ p.2 - p.2 :=
    (Complex.continuous_conj.measurable.comp measurable_snd).sub measurable_snd
  have h3 : Measurable fun p : ℂ × ℂ ↦
      ((boltzmannWeight N g p.1 * boltzmannWeight N g p.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_boltzmannWeight hg_meas).comp measurable_fst).mul
        ((measurable_boltzmannWeight hg_meas).comp measurable_snd))
  have h4 : Measurable fun p : ℂ × ℂ ↦ skewPreKernel N g p.1 (starRingEnd ℂ p.1) :=
    hκ_meas.comp (measurable_fst.prodMk (Complex.continuous_conj.measurable.comp measurable_fst))
  have h5 : Measurable fun p : ℂ × ℂ ↦ skewPreKernel N g p.2 (starRingEnd ℂ p.2) :=
    hκ_meas.comp (measurable_snd.prodMk (Complex.continuous_conj.measurable.comp measurable_snd))
  have h6 : Measurable fun p : ℂ × ℂ ↦ (‖skewPreKernel N g p.1 p.2‖ ^ 2 : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp hκ_meas)).pow_const 2
  have h7 : Measurable fun p : ℂ × ℂ ↦ (‖skewPreKernel N g p.1 (starRingEnd ℂ p.2)‖ ^ 2 : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp
      (hκ_meas.comp (measurable_fst.prodMk
        (Complex.continuous_conj.measurable.comp measurable_snd))))).pow_const 2
  exact Complex.continuous_re.measurable.comp
    (((h1.mul h2m).mul h3).mul (((h4.mul h5).sub h6).add h7))

private theorem integrableOn_symplecticCorrFun_two_inner {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (a : ℝ) :
    IntegrableOn
      (fun z : ℂ ↦ ∫ w in {w : ℂ | ‖w‖ < a}, symplecticCorrFun N 2 g ![z, w] ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · simp_rw [symplecticCorrFun_of_gt g (by omega : 1 < 2), integral_zero]
    exact integrable_zero _ _ _
  · refine Integrable.mono'
      (((integrable_symplecticCorrFun_one h hN).const_mul ((N - 1 : ℕ) : ℝ)).mono_measure
        Measure.restrict_le_self)
      (measurable_symplecticCorrFun_two h
        h2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ symplecticCorrFun_nonneg N 2 g ![z, w])]
    calc
      ∫ w in {w : ℂ | ‖w‖ < a}, symplecticCorrFun N 2 g ![z, w] ∂planarAreaMeasure
        ≤ ∫ w : ℂ, symplecticCorrFun N 2 g ![z, w] ∂planarAreaMeasure :=
          setIntegral_le_integral (integrable_symplecticCorrFun_two h z)
            (ae_of_all _ fun w ↦ symplecticCorrFun_nonneg N 2 g ![z, w])
      _ = ((N - 1 : ℕ) : ℝ) * symplecticCorrFun N 1 g ![z] :=
          integral_symplecticCorrFun_two h h2 z

/-- Disc-disc correlation-integral representation of $V_N^{(4)}(a)$ for $N \ge 1$
(`\eqref{VN R12}`, first line). -/
theorem symplecticNumberVariance_eq_integral_disc {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (a : ℝ) :
    symplecticNumberVariance N g a =
      (∫ z in {z : ℂ | ‖z‖ < a}, symplecticCorrFun N 1 g ![z] ∂planarAreaMeasure) +
        ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | ‖w‖ < a},
          (symplecticCorrFun N 2 g ![z, w] -
            symplecticCorrFun N 1 g ![z] * symplecticCorrFun N 1 g ![w])
          ∂planarAreaMeasure ∂planarAreaMeasure := by
  have : IsProbabilityMeasure (symplecticCoulombMeasure N g) :=
    isProbabilityMeasure_symplecticCoulombMeasure h
  have hoff := integral_offDiag_discInd hN (fun σ z ↦ symplecticGibbsWeight_comp_perm N g z σ)
    (integrable_symplecticGibbsWeight h) (symplecticPartitionFun N g)
    (symplecticCoulombMeasure N g) (fun f ↦ integral_symplecticCoulombMeasure h f)
    (fun z w ↦ symplecticCorrFun N 2 g ![z, w])
    (fun h2 z w ↦ by rw [symplecticCorrFun_def]; simp [h2])
    (fun h1 z w ↦ by subst h1; exact symplecticCorrFun_of_gt g (by omega : 1 < 2) ![z, w]) a
  rw [symplecticNumberVariance_def]
  exact variance_eq_integral_disc_of a (symplecticCoulombMeasure N g)
    (fun z ↦ symplecticCorrFun N 1 g ![z]) (fun z w ↦ symplecticCorrFun N 2 g ![z, w])
    (symplecticExpectedCount N g a) (symplecticExpectedCount_def N g a)
    (symplecticExpectedCount_eq_integral_corrFun h hN a) hoff
    (integrable_symplecticCorrFun_one h hN) (integrable_symplecticCorrFun_two h)
    (integrableOn_symplecticCorrFun_two_inner h hN a)

/-- Disc-exterior correlation-integral representation of $V_N^{(4)}(a)$ for $N \ge 1$
(`\eqref{VN R12}`, second line). -/
theorem symplecticNumberVariance_eq_integral_ext {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (a : ℝ) :
    symplecticNumberVariance N g a =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        (symplecticCorrFun N 1 g ![z] * symplecticCorrFun N 1 g ![w] -
          symplecticCorrFun N 2 g ![z, w])
        ∂planarAreaMeasure ∂planarAreaMeasure := by
  refine variance_eq_integral_ext_of (fun z ↦ symplecticCorrFun N 1 g ![z])
    (fun z w ↦ symplecticCorrFun N 2 g ![z, w]) a (symplecticNumberVariance N g a)
    (symplecticNumberVariance_eq_integral_disc h hN a)
    (integrable_symplecticCorrFun_one h hN) (integrable_symplecticCorrFun_two h) (fun z ↦ ?_)
    (integrableOn_symplecticCorrFun_two_inner h hN a)
  rw [integral_sub ((integrable_symplecticCorrFun_one h hN).const_mul _)
    (integrable_symplecticCorrFun_two h z), integral_const_mul, integral_symplecticCorrFun_one h hN]
  rcases eq_or_lt_of_le hN with rfl | h2
  · simp [symplecticCorrFun_of_gt g (by omega : 1 < 2)]
  · rw [integral_symplecticCorrFun_two h h2 z, Nat.cast_sub hN]; ring

/-- Conjugation invariance of `IntegrableOn` over any conjugation-invariant set $S \subseteq
\mathbb{C}$ under `planarAreaMeasure`. -/
theorem integrableOn_comp_conj_set {S : Set ℂ} (hS_conj : ∀ w : ℂ, starRingEnd ℂ w ∈ S ↔ w ∈ S)
    {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} (hf : IntegrableOn f S planarAreaMeasure) :
    IntegrableOn (fun w : ℂ ↦ f (starRingEnd ℂ w)) S planarAreaMeasure := by
  let e : ℂ ≃ᵐ ℂ := Complex.conjLIE.toHomeomorph.toMeasurableEquiv
  have he : (e : ℂ → ℂ) = starRingEnd ℂ := by ext w; simp [e]
  have hmp : MeasurePreserving e planarAreaMeasure planarAreaMeasure := by
    simpa [he] using measurePreserving_conj_planarAreaMeasure
  have hpre : e ⁻¹' S = S := by ext w; simpa [he] using hS_conj w
  have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  rw [he] at hpre
  rw [he, hpre] at h
  exact h

end Papers.arxiv_2206_08815
