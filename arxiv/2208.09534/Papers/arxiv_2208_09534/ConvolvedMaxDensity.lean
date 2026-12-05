module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.NormalizedSumDensity

import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Harmonic-Mean Maximum Density of Convolved Sums (Proposition 2.2)

Formalizes Proposition 2.2 (Equations (2.4)–(2.6)) of S. G. Bobkov, G. P. Chistyakov, and
F. Götze, *Richter's local limit theorem, its refinement, and related results*
(`arXiv:2208.09534v2`), combining Rogozin's rearrangement inequality and Ball's cube-slicing bound
to prove the harmonic-mean inequality for `maxDensity` of independent sums and the uniform bound
`normalizedSumDensity X P n x ≤ √3 * M` for all `n ≥ 2 * n₀`, under standard Lean axioms.

## Main declarations

- `maxDensity_sum_inv_uniform_le`, `inv_maxDensity_sq_sum_le`,
  `maxDensity_sum_le_sqrt_two_div_sqrt_inv_sq`: Ball's cube-slicing bound (2.6) and Proposition
  2.2 harmonic-mean density inequality (2.4).
- `maxDensity_normalizedSumLaw_le_sqrt_three_mul`, `normalizedSumDensity_le_sqrt_three_mul`:
  block-decomposition uniform density bound `√3 * M` for all `n ≥ 2 * n₀`.

## Source correspondence

- `main.tex`, Section 2, Proposition 2.2 & Equations (2.4)–(2.6)
  (lines 472–515): `maxDensity_sum_inv_uniform_le`, `inv_maxDensity_sq_sum_le`,
  `maxDensity_sum_le_sqrt_two_div_sqrt_inv_sq`, `maxDensity_normalizedSumLaw_le_sqrt_three_mul`,
  `normalizedSumDensity_le_sqrt_three_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Proposition 2.2: Ball's cube-slicing inequality and harmonic-mean density bound -/

section Proposition22

private lemma indepFun_finset_sum_helper {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P) (hm : ∀ i, AEMeasurable (ξ i) P)
    {S T : Finset ι} (hST : Disjoint S T) :
    IndepFun (fun ω ↦ ∑ i ∈ S, ξ i ω) (fun ω ↦ ∑ i ∈ T, ξ i ω) P := by
  have h := hindep.indepFun_finset₀ S T hST hm
  have h1 : (fun ω ↦ ∑ i ∈ S, ξ i ω) =
      (fun v : S → ℝ ↦ ∑ i : S, v i) ∘ (fun ω (i : S) ↦ ξ i ω) := by
    ext ω; exact (Finset.sum_coe_sort S (fun i ↦ ξ i ω)).symm
  have h2 : (fun ω ↦ ∑ i ∈ T, ξ i ω) =
      (fun v : T → ℝ ↦ ∑ i : T, v i) ∘ (fun ω (i : T) ↦ ξ i ω) := by
    ext ω; exact (Finset.sum_coe_sort T (fun i ↦ ξ i ω)).symm
  rw [h1, h2]
  exact h.comp (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)

private lemma iIndepFun_finset_sum_helper {ι κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hm : ∀ i, Measurable (ξ i)) {A : κ → Finset ι}
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun k ω ↦ ∑ i ∈ A k, ξ i ω) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert a t hat ih =>
    have hdisj_at : Disjoint (A a : Set ι) (⋃ k ∈ t, (A k : Set ι)) := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk; exact Finset.disjoint_coe.mpr (hdisj (fun h ↦ hat (h ▸ hk)))
    have hblocks := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hm hdisj_at
    have ha_meas : Measurable[TauCeti.Probability.blockSigma ξ (A a : Set ι)]
        (fun ω ↦ ∑ i ∈ A a, ξ i ω) :=
      Finset.measurable_sum (A a) fun i hi ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr hi)
    have ht_meas : Measurable[TauCeti.Probability.blockSigma ξ (⋃ k ∈ t, (A k : Set ι))]
        (fun ω ↦ fun k : t ↦ ∑ i ∈ A k, ξ i ω) := by
      let m := TauCeti.Probability.blockSigma ξ (⋃ k ∈ t, (A k : Set ι))
      change @Measurable Ω (t → ℝ) m _ (fun ω (k : t) ↦ ∑ i ∈ A k, ξ i ω)
      rw [measurable_pi_iff]
      intro k
      exact Finset.measurable_sum (m := m) (A k) fun i hi ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
          (S := ⋃ j ∈ t, (A j : Set ι)) (Set.mem_biUnion k.2 (Finset.mem_coe.mpr hi))
    have hind_at : IndepFun (fun ω ↦ ∑ i ∈ A a, ξ i ω)
        (fun ω ↦ fun k : t ↦ ∑ i ∈ A k, ξ i ω) P :=
      indep_of_indep_of_le hblocks ha_meas.comap_le ht_meas.comap_le
    have hpre_t : (⋂ k ∈ t, (fun ω ↦ ∑ i ∈ A k, ξ i ω) ⁻¹' sets k) =
        (fun ω ↦ fun k : t ↦ ∑ i ∈ A k, ξ i ω) ⁻¹'
          (Set.pi Set.univ fun k : t ↦ sets k.1) := by ext ω; simp
    have hmeas_t : MeasurableSet (Set.pi Set.univ fun k : t ↦ sets k.1) :=
      MeasurableSet.univ_pi fun k ↦ hsets k (Finset.mem_insert_of_mem k.2)
    rw [Finset.set_biInter_insert, Finset.prod_insert hat, hpre_t,
      hind_at.measure_inter_preimage_eq_mul _ _ (hsets a (Finset.mem_insert_self a t)) hmeas_t,
      ← hpre_t, ih fun k hk ↦ hsets k (Finset.mem_insert_of_mem hk)]

/-- Equation (2.6): for independent standard uniform variables `η_i ~ Unif(0, 1)` and `M_i > 0`,
`maxDensity (∑ i, (M i)⁻¹ * η i) P ≤ ENNReal.ofReal (√2 / √(∑ i, (M i)⁻¹ ^ 2))`. -/
theorem maxDensity_sum_inv_uniform_le {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ι → Ω → ℝ} {M : ι → ℝ}
    (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hM_pos : ∀ i, 0 < M i) :
    maxDensity (fun ω ↦ ∑ i, (M i)⁻¹ * η i ω) P ≤
      ENNReal.ofReal (Real.sqrt 2 / Real.sqrt (∑ i, (M i)⁻¹ ^ 2)) := by
  let a : ℝ := Real.sqrt (∑ i : ι, (M i)⁻¹ ^ 2)
  have ha_sq : a ^ 2 = ∑ i : ι, (M i)⁻¹ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have ha_pos : 0 < a := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr (hM_pos i₀)))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (M j)⁻¹) (Finset.mem_univ i₀)))
  let c : ι → ℝ := fun i ↦ (a * M i)⁻¹
  have hc_sum : ∑ i, c i ^ 2 = 1 := by
    have h1 : ∀ i : ι, c i ^ 2 = (a ^ 2)⁻¹ * (M i)⁻¹ ^ 2 := fun i ↦ by dsimp only [c]; ring
    simp_rw [h1, ← Finset.mul_sum, ← ha_sq]; exact inv_mul_cancel₀ (sq_pos_of_pos ha_pos).ne'
  have hscaled : (fun ω ↦ ∑ i, (M i)⁻¹ * η i ω) = fun ω ↦ a * (∑ i, c i * η i ω) := by
    ext ω; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c]; field_simp [ha_pos.ne', (hM_pos i).ne']
  rw [hscaled, maxDensity_const_mul ha_pos.ne', abs_of_pos ha_pos]
  calc (ENNReal.ofReal a)⁻¹ * maxDensity (fun ω ↦ ∑ i, c i * η i ω) P
      ≤ (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (Real.sqrt 2) :=
        mul_le_mul_right (maxDensity_linearForm_uniform_le hη_indep hη_law hc_sum) _
    _ = ENNReal.ofReal (Real.sqrt 2 / a) := by
        rw [← ENNReal.ofReal_inv_of_pos ha_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le),
          div_eq_inv_mul]

/-- **Proposition 2.2 ((2.4)) in `ℝ≥0∞`**: harmonic-mean density inequality
`(1 / 2) * ∑ i, (maxDensity (ξ i) P ^ 2)⁻¹ ≤ (maxDensity (∑ i, ξ i) P ^ 2)⁻¹` for any finite
family of independent real a.e.-measurable random variables. -/
theorem inv_maxDensity_sq_sum_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (ξ i) P) (hindep : iIndepFun ξ P) :
    (1 / 2 : ℝ≥0∞) * ∑ i, (maxDensity (ξ i) P ^ 2)⁻¹ ≤
      (maxDensity (fun ω ↦ ∑ i, ξ i ω) P ^ 2)⁻¹ := by
  classical
  let J : Finset ι := Finset.univ.filter fun i ↦ maxDensity (ξ i) P ≠ ⊤
  have hsum_J : ∑ i, (maxDensity (ξ i) P ^ 2)⁻¹ = ∑ i ∈ J, (maxDensity (ξ i) P ^ 2)⁻¹ := by
    symm
    refine Finset.sum_filter_of_ne fun i _ hi ↦ ?_
    by_contra hmem
    apply hi
    rw [hmem, ENNReal.top_pow (by norm_num), ENNReal.inv_top]
  rw [hsum_J]
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · simp [hJ]
  have hM_J : ∀ i : J, 0 < (maxDensity (ξ i) P).toReal := fun i ↦
    ENNReal.toReal_pos (maxDensity_ne_zero (ξ i)) (Finset.mem_filter.mp i.2).2
  have hM_le_J : ∀ i : J, maxDensity (ξ i) P ≤ ENNReal.ofReal ((maxDensity (ξ i) P).toReal) :=
    fun i ↦ (ENNReal.ofReal_toReal (Finset.mem_filter.mp i.2).2).symm.le
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  let η : J → (J → ℝ) → ℝ := fun i x ↦ x i
  let Pη : Measure (J → ℝ) := Measure.pi fun _ : J ↦ TauCeti.Probability.uniformMeasure 0 1
  have hη_indep : iIndepFun η Pη := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hη_law : ∀ i : J, HasLaw (η i) (TauCeti.Probability.uniformMeasure 0 1) Pη := fun i ↦
    (measurePreserving_eval (fun _ : J ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
  have hsum_split : (fun ω ↦ ∑ i, ξ i ω) =
      (fun ω ↦ ∑ i ∈ J, ξ i ω) + (fun ω ↦ ∑ i ∈ Finset.univ \ J, ξ i ω) := by
    ext ω; rw [Pi.add_apply, add_comm, Finset.sum_sdiff (Finset.subset_univ J)]
  have hind_split : IndepFun (fun ω ↦ ∑ i ∈ J, ξ i ω)
      (fun ω ↦ ∑ i ∈ Finset.univ \ J, ξ i ω) P :=
    indepFun_finset_sum_helper hindep hm disjoint_sdiff_self_right
  have hm_rest : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.univ \ J, ξ i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hm i
  set R : ℝ := ∑ i : J, ((maxDensity (ξ i) P).toReal)⁻¹ ^ 2
  have hR_pos : 0 < R := by
    obtain ⟨i₀⟩ := ‹Nonempty J›
    exact lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr (hM_J i₀)))
      (Finset.single_le_sum (f := fun j : J ↦ ((maxDensity (ξ j) P).toReal)⁻¹ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hmax_le : maxDensity (fun ω ↦ ∑ i, ξ i ω) P ≤
      ENNReal.ofReal (Real.sqrt 2 / Real.sqrt R) := by
    rw [hsum_split]
    refine (hind_split.maxDensity_add_le_left hm_rest).trans ?_
    rw [show (fun ω ↦ ∑ i ∈ J, ξ i ω) = fun ω ↦ ∑ i : J, ξ i ω from
      funext fun ω ↦ (Finset.sum_coe_sort J (fun i ↦ ξ i ω)).symm]
    exact (maxDensity_sum_le_uniform (hindep.precomp Subtype.coe_injective)
      hM_J hM_le_J hη_indep hη_law).trans (maxDensity_sum_inv_uniform_le hη_indep hη_law hM_J)
  have hsq_le : maxDensity (fun ω ↦ ∑ i, ξ i ω) P ^ 2 ≤ ENNReal.ofReal (2 / R) := by
    calc maxDensity (fun ω ↦ ∑ i, ξ i ω) P ^ 2
        ≤ (ENNReal.ofReal (Real.sqrt 2 / Real.sqrt R)) ^ 2 := pow_le_pow_left' hmax_le 2
      _ = ENNReal.ofReal ((Real.sqrt 2 / Real.sqrt R) ^ 2) := by
          rw [sq, ← ENNReal.ofReal_mul (by positivity), sq]
      _ = ENNReal.ofReal (2 / R) := by
          rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hR_pos.le]
  calc (1 / 2 : ℝ≥0∞) * ∑ i ∈ J, (maxDensity (ξ i) P ^ 2)⁻¹
      = ENNReal.ofReal (1 / 2) * ENNReal.ofReal R := by
        congr 1
        · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat, one_div]
        · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
            ← Finset.sum_coe_sort J (fun i ↦ (maxDensity (ξ i) P ^ 2)⁻¹)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfin := (Finset.mem_filter.mp i.2).2
          rw [← ENNReal.ofReal_toReal hfin, sq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← sq, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (hM_J i)), inv_pow,
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    _ = ENNReal.ofReal (R / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring_nf
    _ = (ENNReal.ofReal (2 / R))⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 / R), inv_div]
    _ ≤ (maxDensity (fun ω ↦ ∑ i, ξ i ω) P ^ 2)⁻¹ := ENNReal.inv_le_inv' hsq_le

/-- Real-valued form of Proposition 2.2 ((2.4)): if `maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)`,
then `maxDensity (∑ i, ξ i) P ≤ ENNReal.ofReal (√2 / √(∑ i, (M i)⁻¹ ^ 2))`. -/
theorem maxDensity_sum_le_sqrt_two_div_sqrt_inv_sq {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {M : ι → ℝ}
    (hindep : iIndepFun ξ P) (hM : ∀ i, maxDensity (ξ i) P ≤ ENNReal.ofReal (M i)) :
    maxDensity (fun ω ↦ ∑ i, ξ i ω) P ≤
      ENNReal.ofReal (Real.sqrt 2 / Real.sqrt (∑ i, (M i)⁻¹ ^ 2)) := by
  have hm : ∀ i, AEMeasurable (ξ i) P := fun i ↦ mem_maxDensity_aemeasurable (hM i)
  have hM_pos : ∀ i, 0 < M i := fun i ↦ pos_of_maxDensity_le (hM i)
  have hsum_pos : 0 < ∑ i, (M i)⁻¹ ^ 2 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr (hM_pos i₀)))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (M j)⁻¹) (Finset.mem_univ i₀))
  have hlow : ENNReal.ofReal (1 / 2 * ∑ i, (M i)⁻¹ ^ 2) ≤
      (maxDensity (fun ω ↦ ∑ i, ξ i ω) P ^ 2)⁻¹ := by
    refine le_trans ?_ (inv_maxDensity_sq_sum_le hm hindep)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    gcongr with i _
    · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat, one_div]
    · have hsq : maxDensity (ξ i) P ^ 2 ≤ ENNReal.ofReal (M i ^ 2) := by
        simpa [sq, ENNReal.ofReal_mul (hM_pos i).le] using pow_le_pow_left' (hM i) 2
      have hinv := ENNReal.inv_le_inv' hsq
      rwa [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (hM_pos i)), ← inv_pow] at hinv
  have hsq : maxDensity (fun ω ↦ ∑ i, ξ i ω) P ^ 2 ≤
      ENNReal.ofReal (2 / ∑ i, (M i)⁻¹ ^ 2) := by
    have h1 := ENNReal.inv_le_inv' hlow
    rw [inv_inv] at h1
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 1 / 2 * ∑ i, (M i)⁻¹ ^ 2)]
    congr 1; ring
  by_cases hsum_top : maxDensity (fun ω ↦ ∑ i, ξ i ω) P = ⊤
  · rw [hsum_top, ENNReal.top_pow (by norm_num)] at hsq
    exact False.elim (ENNReal.ofReal_lt_top.not_ge hsq)
  · have htoReal : (maxDensity (fun ω ↦ ∑ i, ξ i ω) P).toReal ^ 2 ≤ 2 / ∑ i, (M i)⁻¹ ^ 2 := by
      have h1 : ENNReal.ofReal ((maxDensity (fun ω ↦ ∑ i, ξ i ω) P).toReal ^ 2) ≤
          ENNReal.ofReal (2 / ∑ i, (M i)⁻¹ ^ 2) := by
        simpa [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hsum_top] using hsq
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    rw [← ENNReal.ofReal_toReal hsum_top]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (maxDensity (fun ω ↦ ∑ i, ξ i ω) P).toReal
        ≤ Real.sqrt (2 / ∑ i, (M i)⁻¹ ^ 2) := Real.le_sqrt_of_sq_le htoReal
      _ = Real.sqrt 2 / Real.sqrt (∑ i, (M i)⁻¹ ^ 2) := Real.sqrt_div (by norm_num) _

/-- Block-decomposition bound: for all `2 * n₀ ≤ n`,
`(normalizedSumLaw X P n).maxDensity ≤ ENNReal.ofReal (√3 * M)`. -/
theorem maxDensity_normalizedSumLaw_le_sqrt_three_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {n₀ n : ℕ} {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) :
    (normalizedSumLaw X P n).maxDensity ≤ ENNReal.ofReal (Real.sqrt 3 * M) := by
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  have := isProbabilityMeasure_normalizedSumLaw hX n₀
  have := isProbabilityMeasure_normalizedSumLaw hX n
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  obtain ⟨hac₀, hrn₀⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hac₀ hrn₀
  let q : ℕ := n / n₀
  have hq_ge : 2 ≤ q := (Nat.le_div_iff_mul_le hn₀).mpr (by linarith)
  have hq_pos : 0 < q := by omega
  have hq_mul : q * n₀ ≤ n := Nat.div_mul_le_self n n₀
  have hn_lt : n < (q + 1) * n₀ := (Nat.div_lt_iff_lt_mul hn₀).mp (Nat.lt_succ_self q)
  let P' := Measure.infinitePi fun _ : ℕ ↦ P.map X
  let Xseq : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hindep : iIndepFun Xseq P' := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P.map X)
  have hmeas_Xseq : ∀ k, Measurable (Xseq k) := fun k ↦ measurable_pi_apply k
  have hm_Xseq : ∀ k, AEMeasurable (Xseq k) P' := fun k ↦ (hmeas_Xseq k).aemeasurable
  have hident : ∀ k : ℕ, IdentDistrib (Xseq k) X P' P := fun k ↦
    ⟨hm_Xseq k, hX, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map X) k⟩
  have hlaw_sum := hasLaw_normalizedSum (P := P) (P' := P') hindep hident n
  let Zblock : Fin q → (ℕ → ℝ) → ℝ := fun j ω ↦
    (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀), Xseq k ω
  let Rrem : (ℕ → ℝ) → ℝ := fun ω ↦
    (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.Ico (q * n₀) n, Xseq k ω
  have hsplit_q : ∀ ω, ∑ j : Fin q, ∑ k ∈ Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀), Xseq k ω =
      ∑ k ∈ Finset.range (q * n₀), Xseq k ω := fun ω ↦ by
    have hid : ∀ m : ℕ, ∑ j : Fin m, ∑ k ∈ Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀), Xseq k ω =
        ∑ k ∈ Finset.range (m * n₀), Xseq k ω := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih, Nat.succ_mul, Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.sum_Ico_consecutive _ (Nat.zero_le (m * n₀)) (Nat.le_add_right _ _)]
    exact hid q
  have hsum_decomp : normalizedSum Xseq n = (fun ω ↦ ∑ j : Fin q, Zblock j ω) + Rrem := by
    ext ω
    rw [normalizedSum_def]
    dsimp only [Zblock, Rrem, Pi.add_apply]
    rw [div_eq_inv_mul, ← Finset.mul_sum, ← mul_add, hsplit_q ω, Finset.range_eq_Ico,
      Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le (q * n₀)) hq_mul]
  have hZ_indep : iIndepFun Zblock P' := by
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin q ↦
        Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀)) := by
      intro j₁ j₂ hj
      change Disjoint (Finset.Ico (j₁.1 * n₀) ((j₁.1 + 1) * n₀))
        (Finset.Ico (j₂.1 * n₀) ((j₂.1 + 1) * n₀))
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico] at hk1 hk2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · have h1 : (j₁.1 + 1) * n₀ ≤ j₂.1 * n₀ := Nat.mul_le_mul_right n₀ hlt; omega
      · have h1 : (j₂.1 + 1) * n₀ ≤ j₁.1 * n₀ := Nat.mul_le_mul_right n₀ hgt; omega
    exact (iIndepFun_finset_sum_helper hindep hmeas_Xseq hdisj).comp
      (fun _ x ↦ (Real.sqrt n)⁻¹ * x) fun _ ↦ measurable_const_mul _
  have hZ_max : ∀ j : Fin q, maxDensity (Zblock j) P' ≤
      ENNReal.ofReal (Real.sqrt ((n : ℝ) / n₀) * M) := fun j ↦ by
    have hs0 : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hdiv_pos : 0 < Real.sqrt n₀ / Real.sqrt n := div_pos hs0 hsn
    have hZ_eq : Zblock j = fun ω ↦ (Real.sqrt n₀ / Real.sqrt n) *
        ((Real.sqrt n₀)⁻¹ * ∑ k ∈ Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀), Xseq k ω) := by
      ext ω; dsimp only [Zblock]; field_simp [hs0.ne']
    have hlaw_inner : HasLaw (fun ω ↦ (Real.sqrt n₀)⁻¹ *
          ∑ k ∈ Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀), Xseq k ω)
        (normalizedSumLaw X P n₀) P' := by
      have hsum_j := hindep.hasLaw_finset_sum_convolutionPower
        (fun k ↦ ⟨hm_Xseq k, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P.map X) k⟩)
        (Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀))
      rw [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left] at hsum_j
      have hsum_j' : HasLaw (fun ω ↦ ∑ k ∈ Finset.Ico (j.1 * n₀) ((j.1 + 1) * n₀), Xseq k ω)
          ((P.map X).convolutionPower n₀) P' := by
        rw [show (j.1 + 1) * n₀ = j.1 * n₀ + n₀ by ring]
        convert hsum_j using 1; ext ω; simp [Finset.sum_apply]
      rw [normalizedSumLaw_def]
      exact HasLaw.comp ⟨(measurable_const_mul _).aemeasurable, rfl⟩ hsum_j'
    rw [hZ_eq, maxDensity_const_mul hdiv_pos.ne', abs_of_pos hdiv_pos, hlaw_inner.maxDensity_eq]
    calc (ENNReal.ofReal (Real.sqrt n₀ / Real.sqrt n))⁻¹ * (normalizedSumLaw X P n₀).maxDensity
        ≤ (ENNReal.ofReal (Real.sqrt n₀ / Real.sqrt n))⁻¹ * ENNReal.ofReal M :=
          mul_le_mul_right hM _
      _ = ENNReal.ofReal (Real.sqrt ((n : ℝ) / n₀) * M) := by
          rw [← ENNReal.ofReal_inv_of_pos hdiv_pos, ← ENNReal.ofReal_mul (by positivity),
            inv_div, Real.sqrt_div (Nat.cast_nonneg n)]
  have hZR_indep : IndepFun (fun ω ↦ ∑ j : Fin q, Zblock j ω) Rrem P' := by
    have hdisj : Disjoint (Finset.range (q * n₀)) (Finset.Ico (q * n₀) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    have hind_sum := indepFun_finset_sum_helper hindep hm_Xseq hdisj
    rw [show (fun ω ↦ ∑ j : Fin q, Zblock j ω) =
        fun ω ↦ (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range (q * n₀), Xseq k ω from by
      ext ω; dsimp only [Zblock]; rw [← Finset.mul_sum, hsplit_q ω]]
    exact hind_sum.comp (measurable_const_mul _) (measurable_const_mul _)
  have hmR : AEMeasurable Rrem P' :=
    (Finset.measurable_sum _ fun k _ ↦ hmeas_Xseq k).const_mul _ |>.aemeasurable
  have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  rw [← hlaw_sum.maxDensity_eq, hsum_decomp]
  refine (hZR_indep.maxDensity_add_le_left hmR).trans
    ((maxDensity_sum_le_sqrt_two_div_sqrt_inv_sq hZ_indep hZ_max).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have hdenom : ∑ _j : Fin q, (Real.sqrt ((n : ℝ) / n₀) * M)⁻¹ ^ 2 =
      (q : ℝ) * (n₀ : ℝ) / ((n : ℝ) * M ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hn₀_ne : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
    field_simp [hn_ne, hn₀_ne, hM_pos.ne']
  rw [hdenom, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hqn : (2 : ℝ) * n < 3 * (q * n₀) := by
    have h1 : (n : ℝ) < (q + 1 : ℝ) * n₀ := by exact_mod_cast hn_lt
    have h2 : (2 : ℝ) * (q + 1) ≤ 3 * q := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_ge
      linarith
    nlinarith [show (0 : ℝ) < n₀ by positivity]
  have hsq : 2 ≤ (Real.sqrt 3 * M * Real.sqrt ((q : ℝ) * n₀ / (n * M ^ 2))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [show 3 * M ^ 2 * ((q : ℝ) * n₀ / (n * M ^ 2)) = 3 * (q * n₀) / n by
      field_simp [hn_ne, hM_pos.ne']]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr hqn.le
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Pointwise upper bound `normalizedSumDensity X P n x ≤ √3 * M` for all `2 * n₀ ≤ n`. -/
theorem normalizedSumDensity_le_sqrt_three_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {n₀ n : ℕ} {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) (x : ℝ) :
    normalizedSumDensity X P n x ≤ Real.sqrt 3 * M := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  have := isProbabilityMeasure_normalizedSumLaw hX n₀
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp
    (maxDensity_normalizedSumLaw_le_sqrt_three_mul hX hM hn)
  obtain ⟨hac₀, hrn₀⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hac₀ hrn₀
  have hrn_eq : (normalizedSumLaw X P n).rnDeriv volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (normalizedSumDensity X P n y) := by
    rw [eq_withDensity_normalizedSumDensity hX hM hn]
    exact Measure.rnDeriv_withDensity volume
      (continuous_normalizedSumDensity hX n).measurable.ennreal_ofReal
  have hae : ∀ᵐ y ∂volume, normalizedSumDensity X P n y ≤ Real.sqrt 3 * M := by
    filter_upwards [hrn, hrn_eq] with y hy1 hy2
    rw [hy2] at hy1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hy1
  by_contra! hgt
  have hpos : 0 < volume {y : ℝ | Real.sqrt 3 * M < normalizedSumDensity X P n y} :=
    (isOpen_lt continuous_const (continuous_normalizedSumDensity hX n)).measure_pos volume ⟨x, hgt⟩
  have hzero : volume {y : ℝ | Real.sqrt 3 * M < normalizedSumDensity X P n y} = 0 :=
    measure_mono_null (fun _ hy ↦ not_le.mpr (Set.mem_ofPred_eq.mp hy)) (ae_iff.mp hae)
  exact hpos.ne' hzero

end Proposition22


end Papers.arxiv_2208_09534
