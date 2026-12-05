module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bryc–Dembo Uniform Small-Ball Probability Bounds

This module proves the Bryc–Dembo uniform small-ball probability bound for `ℓ¹`-weighted sums of
centered square-integrable i.i.d. random variables and its standard Gaussian centered chi-squared
specialization for `arXiv:2204.08059` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08059.lem_dembo_of_ball_pos`
- `Papers.arxiv_2204_08059.lem_dembo`
- `Papers.arxiv_2204_08059.lem_dembo_stdGaussian_sq_sub_one`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 2.4 (, , ,
    lines 1773–1835): `lem_dembo_of_ball_pos`, `lem_dembo`, `lem_dembo_stdGaussian_sq_sub_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Bryc–Dembo Small-Ball Bound and Standard Gaussian Specialization -/

section BrycDemboSmallBall

private lemma integrable_finset_sum_mem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_mem t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Bryc–Dembo uniform small-ball probability bound for `ℓ¹`-weighted sums of centered
square-integrable i.i.d. random variables with positive probability mass in every neighborhood of
`0`. -/
theorem lem_dembo_of_ball_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ l, Measurable (Z l))
    (hZ_indep : iIndepFun Z P) (hZ_id : ∀ l, IdentDistrib (Z l) (Z 0) P P)
    (hZ_mean : ∫ ω, Z 0 ω ∂P = 0) (hZ_memLp : MemLp (Z 0) 2 P)
    (hZ_ball : ∀ r : ℝ, 0 < r → 0 < P {ω | |Z 0 ω| < r}) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ a : ℕ → ℝ, Summable (fun l ↦ |a l|) → (∑' l, |a l|) ≤ 1 →
      (∀ᵐ ω ∂P, Summable (fun l ↦ a l * Z l ω)) ∧
        ENNReal.ofReal p ≤ P {ω | |∑' l, a l * Z l ω| < ε} := by
  have hZ_int : ∀ l, Integrable (Z l) P := fun l ↦
    (hZ_id l).integrable_iff.2 (hZ_memLp.integrable one_le_two)
  have hZ_sq_int : ∀ l, Integrable (fun ω ↦ (Z l ω) ^ 2) P := fun l ↦
    ((hZ_id l).comp (measurable_id.pow_const 2)).integrable_iff.2 hZ_memLp.integrable_sq
  have hZ_mean_all : ∀ l, ∫ ω, Z l ω ∂P = 0 := fun l ↦
    (hZ_id l).integral_eq.trans hZ_mean
  set σ2 : ℝ := ∫ ω, (Z 0 ω) ^ 2 ∂P
  have hσ2_nonneg : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  set τ : ℝ := ε ^ 2 / (8 * (σ2 + 1))
  have hτ_pos : 0 < τ := div_pos (sq_pos_of_pos hε) (by linarith)
  set M : ℕ := Nat.floor (1 / τ) + 1
  set r₀ : ℝ := ε / 4
  have hr₀_pos : 0 < r₀ := by positivity
  set q₀ : ℝ := (P {ω | |Z 0 ω| < r₀}).toReal
  have hq₀_pos : 0 < q₀ :=
    ENNReal.toReal_pos (hZ_ball r₀ hr₀_pos).ne' (measure_ne_top P _)
  set p : ℝ := q₀ ^ M / 2
  refine ⟨p, div_pos (pow_pos hq₀_pos M) two_pos, fun a ha_sum ha_le ↦ ?_⟩
  have h_abs_meas : ∀ l, Measurable (fun ω ↦ |a l * Z l ω|) := fun l ↦
    continuous_abs.measurable.comp ((hZ_meas l).const_mul (a l))
  have hae_sum : ∀ᵐ ω ∂P, Summable (fun l ↦ a l * Z l ω) := by
    have hlint : ∫⁻ ω, ∑' l, ENNReal.ofReal |a l * Z l ω| ∂P < ⊤ := by
      rw [lintegral_tsum fun l ↦ (h_abs_meas l).ennreal_ofReal.aemeasurable]
      have hterm : ∀ l, ∫⁻ ω, ENNReal.ofReal |a l * Z l ω| ∂P =
          ENNReal.ofReal (|a l| * ∫ ω, |Z 0 ω| ∂P) := by
        intro l
        have h1 : (fun ω ↦ ENNReal.ofReal |a l * Z l ω|) =
            fun ω ↦ ENNReal.ofReal |a l| * ENNReal.ofReal |Z l ω| := by
          ext ω; rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
        have hZl_abs : Measurable (fun ω ↦ |Z l ω|) :=
          continuous_abs.measurable.comp (hZ_meas l)
        have hZl_int : Integrable (fun ω ↦ |Z l ω|) P := by
          simpa only [Real.norm_eq_abs] using (hZ_int l).norm
        rw [h1, lintegral_const_mul _ hZl_abs.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hZl_int
            (Eventually.of_forall fun _ ↦ abs_nonneg _),
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 2
        simpa [Function.comp_def] using ((hZ_id l).comp continuous_abs.measurable).integral_eq
      simp_rw [hterm]
      let g : ℕ → ℝ≥0 := fun l ↦ ⟨|a l| * ∫ ω, |Z 0 ω| ∂P,
        mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)⟩
      have hg_sum : Summable g := NNReal.summable_coe.1 (ha_sum.mul_right _)
      have hnn : (fun l ↦ ENNReal.ofReal (|a l| * ∫ ω, |Z 0 ω| ∂P)) = fun l ↦ (g l : ℝ≥0∞) := by
        ext l
        exact ENNReal.ofReal_eq_coe_nnreal
          (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
      rw [hnn, ← ENNReal.coe_tsum hg_sum]; exact ENNReal.coe_lt_top
    filter_upwards [ae_lt_top'
      (Measurable.tsum fun l ↦ (h_abs_meas l).ennreal_ofReal).aemeasurable
      hlint.ne] with ω hω
    let gn : ℕ → ℝ≥0 := fun l ↦ ⟨|a l * Z l ω|, abs_nonneg _⟩
    have hnn : (fun l ↦ ENNReal.ofReal |a l * Z l ω|) = fun l ↦ (gn l : ℝ≥0∞) := by
      ext l; exact ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)
    rw [hnn] at hω
    have hgn_sum : Summable (fun l ↦ (gn l : ℝ)) :=
      NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hω.ne)
    exact Summable.of_norm (hgn_sum.congr fun _ ↦ (Real.norm_eq_abs _).symm)
  refine ⟨hae_sum, ?_⟩
  set L : Set ℕ := {l : ℕ | τ < |a l|}
  have hM_gt : 1 < (M : ℝ) * τ := by
    have : 1 / τ < (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one (1 / τ)]
    exact (div_lt_iff₀ hτ_pos).1 this
  have hL_fin : L.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hsum_s : (M : ℝ) * τ < ∑ l ∈ s, |a l| := by
      calc (M : ℝ) * τ = ∑ _ ∈ s, τ := by simp [hs_card]
        _ < ∑ l ∈ s, |a l| :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by omega)) fun l hl ↦ hs_sub hl
    have hle_tot : ∑ l ∈ s, |a l| ≤ ∑' l, |a l| := ha_sum.sum_le_tsum s fun _ _ ↦ abs_nonneg _
    linarith
  set L_fin : Finset ℕ := hL_fin.toFinset
  have hL_card : L_fin.card ≤ M := by
    by_contra hgt
    have hsum_L : (L_fin.card : ℝ) * τ ≤ ∑ l ∈ L_fin, |a l| := by
      calc (L_fin.card : ℝ) * τ = ∑ _ ∈ L_fin, τ := by simp
        _ ≤ ∑ l ∈ L_fin, |a l| := Finset.sum_le_sum fun l hl ↦
          le_of_lt ((hL_fin.mem_toFinset).1 hl)
    have hle_tot : ∑ l ∈ L_fin, |a l| ≤ ∑' l, |a l| :=
      ha_sum.sum_le_tsum L_fin fun _ _ ↦ abs_nonneg _
    have hcard_gt : 1 < (L_fin.card : ℝ) * τ :=
      hM_gt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hτ_pos.le)
    linarith
  classical
  set aL : ℕ → ℝ := fun l ↦ if l ∈ L_fin then a l else 0
  set aS : ℕ → ℝ := fun l ↦ if l ∈ L_fin then 0 else a l
  have ha_split : ∀ l, a l = aL l + aS l := fun l ↦ by dsimp [aL, aS]; split_ifs <;> ring
  have haS_bound : ∀ l, |aS l| ≤ τ := fun l ↦ by
    dsimp [aS]; split_ifs with hl
    · simp [hτ_pos.le]
    · exact not_lt.1 fun hlt ↦ hl (hL_fin.mem_toFinset.2 hlt)
  have haS_le_a : ∀ l, |aS l| ≤ |a l| := fun l ↦ by dsimp [aS]; split_ifs <;> simp [abs_nonneg]
  set S_N : ℕ → Ω → ℝ := fun N ω ↦ ∑ l ∈ Finset.range N, aS l * Z l ω
  have hS_N_meas : ∀ N, Measurable (S_N N) := fun N ↦
    Finset.measurable_sum _ fun l _ ↦ (hZ_meas l).const_mul (aS l)
  set T_S : Ω → ℝ := fun ω ↦ ∑' l, aS l * Z l ω
  have hT_S_meas : Measurable T_S := Measurable.tsum fun l ↦ (hZ_meas l).const_mul (aS l)
  have hT_S_ae : ∀ᵐ ω ∂P, Summable (fun l ↦ aS l * Z l ω) := by
    filter_upwards [hae_sum] with ω hω
    refine Summable.of_norm ((hω.norm).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun l ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (haS_le_a l) (abs_nonneg _)
  have hint_pair : ∀ i j, Integrable (fun ω ↦ (aS i * aS j) * (Z i ω * Z j ω)) P := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simpa [sq] using (hZ_sq_int i).const_mul (aS i * aS i)
    · exact ((hZ_indep.indepFun hij).integrable_mul (hZ_int i) (hZ_int j)).const_mul _
  have hexp_SN : ∀ N ω, (S_N N ω) ^ 2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (aS i * aS j) * (Z i ω * Z j ω) := by
    intro N ω; dsimp [S_N]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_N_sq_int : ∀ N, ∫ ω, (S_N N ω) ^ 2 ∂P = (∑ l ∈ Finset.range N, (aS l) ^ 2) * σ2 := by
    intro N; simp_rw [hexp_SN N]
    rw [integral_finset_sum_mem _ fun i _ ↦ integrable_finset_sum_mem _ fun j _ ↦ hint_pair i j]
    have hdiag : ∀ i ∈ Finset.range N,
        (∫ ω, ∑ j ∈ Finset.range N, (aS i * aS j) * (Z i ω * Z j ω) ∂P) = (aS i) ^ 2 * σ2 := by
      intro i hi
      rw [integral_finset_sum_mem _ fun j _ ↦ hint_pair i j,
        Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ absurd hi hni)]
      · rw [integral_const_mul]
        simp_rw [← sq]
        have hid_sq : ∫ ω, (Z i ω) ^ 2 ∂P = σ2 := by
          simpa [Function.comp_def, σ2] using
            ((hZ_id i).comp (measurable_id.pow_const 2)).integral_eq
        rw [hid_sq]
      · rw [integral_const_mul]
        have hmul_zero : ∫ ω, Z i ω * Z j ω ∂P = 0 := by
          have hind := (hZ_indep.indepFun hji.symm).integral_mul_eq_mul_integral
            (hZ_int i).aestronglyMeasurable (hZ_int j).aestronglyMeasurable
          simpa only [Pi.mul_apply, hZ_mean_all i, zero_mul] using hind
        rw [hmul_zero, mul_zero]
    rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul]
  have hT_S_sq_lint : ∫⁻ ω, ENNReal.ofReal ((T_S ω) ^ 2) ∂P ≤ ENNReal.ofReal (ε ^ 2 / 8) := by
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ ENNReal.ofReal ((S_N N ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((T_S ω) ^ 2))) := by
      filter_upwards [hT_S_ae] with ω hω
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_pow 2).tendsto _ |>.comp hω.hasSum.tendsto_sum_nat)
    have hfatou : ∫⁻ ω, liminf (fun N ↦ ENNReal.ofReal ((S_N N ω) ^ 2)) atTop ∂P ≤
        liminf (fun N ↦ ∫⁻ ω, ENNReal.ofReal ((S_N N ω) ^ 2) ∂P) atTop :=
      lintegral_liminf_le' (fun N ↦ (hS_N_meas N).pow_const 2 |>.ennreal_ofReal.aemeasurable)
    rw [lintegral_congr_ae (hlim.mono fun _ hω ↦ hω.liminf_eq)] at hfatou
    refine hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall fun N ↦ ?_).frequently)
    have hint_SN : Integrable (fun ω ↦ (S_N N ω) ^ 2) P := by
      have : (fun ω ↦ (S_N N ω) ^ 2) = fun ω ↦
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (aS i * aS j) * (Z i ω * Z j ω) :=
        funext (hexp_SN N)
      rw [this]
      exact integrable_finset_sum_mem _ fun i _ ↦
        integrable_finset_sum_mem _ fun j _ ↦ hint_pair i j
    rw [← ofReal_integral_eq_lintegral_ofReal hint_SN (Eventually.of_forall fun _ ↦ sq_nonneg _),
      hS_N_sq_int N]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_sq : ∑ l ∈ Finset.range N, (aS l) ^ 2 ≤ τ := by
      calc ∑ l ∈ Finset.range N, (aS l) ^ 2
          = ∑ l ∈ Finset.range N, |aS l| * |aS l| :=
            Finset.sum_congr rfl fun l _ ↦ by rw [← sq_abs, sq]
        _ ≤ ∑ l ∈ Finset.range N, τ * |a l| :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul (haS_bound l) (haS_le_a l) (abs_nonneg _) hτ_pos.le
        _ = τ * ∑ l ∈ Finset.range N, |a l| := by rw [← Finset.mul_sum]
        _ ≤ τ * ∑' l, |a l| := mul_le_mul_of_nonneg_left
          (ha_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _) hτ_pos.le
        _ ≤ τ * 1 := mul_le_mul_of_nonneg_left ha_le hτ_pos.le
        _ = τ := mul_one _
    calc (∑ l ∈ Finset.range N, (aS l) ^ 2) * σ2 ≤ τ * σ2 :=
          mul_le_mul_of_nonneg_right hsum_sq hσ2_nonneg
      _ ≤ τ * (σ2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      _ = ε ^ 2 / 8 := by dsimp [τ]; field_simp
  have hP_S : (1 / 2 : ℝ≥0∞) ≤ P {ω | |T_S ω| < ε / 2} := by
    have hcheb := mul_meas_ge_le_lintegral₀ (μ := P)
      (hT_S_meas.pow_const 2 |>.ennreal_ofReal.aemeasurable) (ENNReal.ofReal (ε ^ 2 / 4))
    have hsub_ge : {ω | ε / 2 ≤ |T_S ω|} ⊆
        {ω | ENNReal.ofReal (ε ^ 2 / 4) ≤ ENNReal.ofReal ((T_S ω) ^ 2)} := by
      intro ω hω; refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (ε / 2) ^ 2 ≤ |T_S ω| ^ 2 := pow_le_pow_left₀ (by positivity) hω 2
      rw [sq_abs] at hsq; linarith
    have hbad_le : P {ω | ε / 2 ≤ |T_S ω|} ≤ 1 / 2 := by
      have h1 := ENNReal.ofReal_pos.2 (div_pos (sq_pos_of_pos hε) four_pos)
      have hmul_le : ENNReal.ofReal (ε ^ 2 / 4) * P {ω | ε / 2 ≤ |T_S ω|} ≤
          ENNReal.ofReal (ε ^ 2 / 8) :=
        (mul_le_mul_of_nonneg_left (measure_mono hsub_ge) zero_le).trans
          (hcheb.trans hT_S_sq_lint)
      have hhalf : ENNReal.ofReal (ε ^ 2 / 8) = ENNReal.ofReal (ε ^ 2 / 4) * (1 / 2) := by
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        rw [h12, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [hhalf] at hmul_le
      exact (ENNReal.mul_le_mul_iff_right h1.ne' ENNReal.ofReal_ne_top).1 hmul_le
    have hmeas_bad : MeasurableSet {ω | ε / 2 ≤ |T_S ω|} :=
      isClosed_Ici.measurableSet.preimage (continuous_abs.measurable.comp hT_S_meas)
    have hcompl : {ω | ε / 2 ≤ |T_S ω|}ᶜ = {ω | |T_S ω| < ε / 2} := by ext ω; simp [not_le]
    have hprob := prob_compl_eq_one_sub (μ := P) hmeas_bad
    rw [hcompl] at hprob
    have h1 : (1 : ℝ≥0∞) - 1 / 2 ≤ 1 - P {ω | ε / 2 ≤ |T_S ω|} := tsub_le_tsub_left hbad_le 1
    rw [← hprob] at h1; convert h1 using 1; norm_num
  set E_L : Set Ω := ⋂ l ∈ L_fin, {ω | |Z l ω| < r₀}
  set E_S : Set Ω := {ω | |T_S ω| < ε / 2}
  have hsub_good : E_L ∩ E_S ⊆ {ω | |∑' l, a l * Z l ω| < ε} := by
    intro ω ⟨hωL, hωS⟩
    by_cases hsum : Summable (fun l ↦ a l * Z l ω)
    · have hsum_L : Summable (fun l ↦ aL l * Z l ω) :=
        summable_of_ne_finset_zero (s := L_fin) fun l hl ↦ by simp [aL, hl]
      have hsum_S : Summable (fun l ↦ aS l * Z l ω) := by
        refine Summable.of_norm ((hsum.norm).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun l ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (haS_le_a l) (abs_nonneg _)
      have hsplit : ∑' l, a l * Z l ω = (∑ l ∈ L_fin, a l * Z l ω) + T_S ω :=
        calc ∑' l, a l * Z l ω
            = ∑' l, (aL l * Z l ω + aS l * Z l ω) := by
              congr 1; ext l; rw [ha_split l, add_mul]
          _ = (∑' l, aL l * Z l ω) + T_S ω := hsum_L.tsum_add hsum_S
          _ = (∑ l ∈ L_fin, aL l * Z l ω) + T_S ω := by
              rw [tsum_eq_sum (s := L_fin) fun l hl ↦ by simp [aL, hl]]
          _ = (∑ l ∈ L_fin, a l * Z l ω) + T_S ω := by
              congr 1; exact Finset.sum_congr rfl fun l hl ↦ by simp [aL, hl]
      have hL_bound : |∑ l ∈ L_fin, a l * Z l ω| ≤ r₀ := by
        calc |∑ l ∈ L_fin, a l * Z l ω|
            ≤ ∑ l ∈ L_fin, |a l * Z l ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l ∈ L_fin, |a l| * |Z l ω| := by simp [abs_mul]
          _ ≤ ∑ l ∈ L_fin, |a l| * r₀ := Finset.sum_le_sum fun l hl ↦
              mul_le_mul_of_nonneg_left (le_of_lt (Set.mem_iInter₂.1 hωL l hl)) (abs_nonneg _)
          _ = (∑ l ∈ L_fin, |a l|) * r₀ := by rw [← Finset.sum_mul]
          _ ≤ (∑' l, |a l|) * r₀ := mul_le_mul_of_nonneg_right
              (ha_sum.sum_le_tsum L_fin fun _ _ ↦ abs_nonneg _) hr₀_pos.le
          _ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right ha_le hr₀_pos.le
          _ = r₀ := one_mul _
      rw [Set.mem_ofPred_eq, hsplit]
      have htri := abs_add_le (∑ l ∈ L_fin, a l * Z l ω) (T_S ω)
      have hES_lt : |T_S ω| < ε / 2 := hωS
      dsimp [r₀] at hL_bound; linarith
    · rw [Set.mem_ofPred_eq, tsum_eq_zero_of_not_summable hsum, abs_zero]; exact hε
  set S_compl : Set ℕ := {l : ℕ | l ∉ L_fin}
  have hdisj_LS : Disjoint (L_fin : Set ℕ) S_compl := Set.disjoint_left.2 fun _ h1 h2 ↦ h2 h1
  have hind_UV : IndepFun (fun ω (l : L_fin) ↦ Z l.1 ω) (fun ω (l : S_compl) ↦ Z l.1 ω) P :=
    hZ_indep.indepFun_set (L_fin : Set ℕ) S_compl hdisj_LS hZ_meas
  have hEL_pre :
      E_L = (fun ω (l : L_fin) ↦ Z l.1 ω) ⁻¹' {x : L_fin → ℝ | ∀ l : L_fin, |x l| < r₀} := by
    ext ω; simp [E_L]
  have hES_pre : E_S = (fun ω (l : S_compl) ↦ Z l.1 ω) ⁻¹'
      {y : S_compl → ℝ | |∑' l : S_compl, a l.1 * y l| < ε / 2} := by
    ext ω
    simp only [E_S, Set.mem_ofPred_eq, Set.mem_preimage]
    have h1 : (fun l : ℕ ↦ aS l * Z l ω) = S_compl.indicator (fun l ↦ a l * Z l ω) := by
      ext l; simp only [aS, Set.indicator, S_compl, Set.mem_ofPred_eq]; split_ifs <;> ring
    rw [show T_S ω = ∑' l, aS l * Z l ω from rfl, h1, tsum_subtype S_compl (fun l ↦ a l * Z l ω)]
  have hmeas_set1 : MeasurableSet {x : L_fin → ℝ | ∀ l : L_fin, |x l| < r₀} := by
    have : {x : L_fin → ℝ | ∀ l : L_fin, |x l| < r₀} = ⋂ l : L_fin, {x | |x l| < r₀} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun l ↦
      isOpen_Iio.measurableSet.preimage (continuous_abs.measurable.comp (measurable_pi_apply l))
  have hmeas_set2 : MeasurableSet {y : S_compl → ℝ | |∑' l : S_compl, a l.1 * y l| < ε / 2} :=
    isOpen_Iio.measurableSet.preimage
      (continuous_abs.measurable.comp
        (Measurable.tsum fun l : S_compl ↦ (measurable_pi_apply l).const_mul (a l.1)))
  have hind_meas : P (E_L ∩ E_S) = P E_L * P E_S := by
    rw [hEL_pre, hES_pre]; exact hind_UV.measure_inter_preimage_eq_mul _ _ hmeas_set1 hmeas_set2
  have hEL_prod : P E_L = ∏ l ∈ L_fin, P {ω | |Z l ω| < r₀} :=
    hZ_indep.meas_biInter fun l _ ↦
      ⟨{x | |x| < r₀}, isOpen_Iio.measurableSet.preimage continuous_abs.measurable, rfl⟩
  have hEL_ge : ENNReal.ofReal (q₀ ^ M) ≤ P E_L := by
    rw [hEL_prod]
    have hterm : ∀ l ∈ L_fin, P {ω | |Z l ω| < r₀} = ENNReal.ofReal q₀ := by
      intro l _
      have hm : MeasurableSet {x : ℝ | |x| < r₀} :=
        isOpen_Iio.measurableSet.preimage continuous_abs.measurable
      exact ((hZ_id l).measure_mem_eq hm).trans
        (by dsimp [q₀]; exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm)
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, ← ENNReal.ofReal_pow hq₀_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq₀_le : q₀ ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [q₀] using prob_le_one)
    exact pow_le_pow_of_le_one hq₀_pos.le hq₀_le hL_card
  have hp_eq : ENNReal.ofReal p = ENNReal.ofReal (q₀ ^ M) * (1 / 2) := by
    dsimp [p]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hq₀_pos.le _)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, one_div]
  refine le_trans ?_ (measure_mono hsub_good)
  rw [hind_meas, hp_eq]
  exact mul_le_mul' hEL_ge hP_S

/-- Bryc–Dembo small-ball theorem when `Z_0` has law
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` for a density `f` positive and continuous at
`0`. -/
theorem lem_dembo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ l, Measurable (Z l))
    (hZ_indep : iIndepFun Z P) (hZ_id : ∀ l, IdentDistrib (Z l) (Z 0) P P)
    (hZ_mean : ∫ ω, Z 0 ω ∂P = 0) (hZ_memLp : MemLp (Z 0) 2 P)
    {f : ℝ → ℝ} (hf_law : P.map (Z 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_pos : 0 < f 0) (hf_cont : ContinuousAt f 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ a : ℕ → ℝ, Summable (fun l ↦ |a l|) → (∑' l, |a l|) ≤ 1 →
      (∀ᵐ ω ∂P, Summable (fun l ↦ a l * Z l ω)) ∧
        ENNReal.ofReal p ≤ P {ω | |∑' l, a l * Z l ω| < ε} := by
  refine lem_dembo_of_ball_pos hZ_meas hZ_indep hZ_id hZ_mean hZ_memLp (fun r hr ↦ ?_) hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.1 hf_cont (f 0 / 2) (half_pos hf_pos)
  set δ := min r δ₁
  have hδ_pos : 0 < δ := lt_min hr hδ₁_pos
  have hsub : Set.Ioo (-δ) δ ⊆ {x : ℝ | |x| < r} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, abs_lt]
    exact ⟨by linarith [hx.1, min_le_left r δ₁], by linarith [hx.2, min_le_left r δ₁]⟩
  have hmap : P {ω | |Z 0 ω| < r} = P.map (Z 0) {x : ℝ | |x| < r} :=
    (Measure.map_apply (hZ_meas 0)
      (isOpen_Iio.measurableSet.preimage continuous_abs.measurable)).symm
  rw [hmap, hf_law]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [withDensity_apply _ isOpen_Ioo.measurableSet]
  have hle : ∫⁻ _ in Set.Ioo (-δ) δ, ENNReal.ofReal (f 0 / 2) ≤
      ∫⁻ x in Set.Ioo (-δ) δ, ENNReal.ofReal (f x) := by
    refine setLIntegral_mono' isOpen_Ioo.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hdist : dist x 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right r δ₁], by linarith [hx.2, min_le_right r δ₁]⟩
    have hfx := abs_lt.1 (by simpa [Real.dist_eq] using hδ₁ hdist)
    linarith
  rw [setLIntegral_const, Real.volume_Ioo] at hle
  refine lt_of_lt_of_le ?_ hle
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hf_pos)).ne'
    (ENNReal.ofReal_pos.2 (by linarith)).ne'

/-- Uniform small-ball bound for finite `ℓ¹`-weighted sums of centered chi-squared variables
`Y_i^2 - 1` built from independent standard normal variables `Y_i ~ N(0, 1)`. -/
theorem lem_dembo_stdGaussian_sq_sub_one {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ {ι : Type*} [Fintype ι] {Ω' : Type*} [MeasurableSpace Ω']
      {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ι → Ω' → ℝ},
      iIndepFun Y P' → (∀ i, HasLaw (Y i) (gaussianReal 0 1) P') →
      ∀ a : ι → ℝ, (∑ i, |a i|) ≤ 1 →
        ENNReal.ofReal p ≤ P' {ω | |∑ i, a i * ((Y i ω) ^ 2 - 1)| < ε} := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let Z₀ : ℕ → (ℕ → ℝ) → ℝ := fun l ω₀ ↦ (ω₀ l) ^ 2 - 1
  have hZ₀_meas : ∀ l, Measurable (Z₀ l) := fun l ↦
    ((measurable_pi_apply l).pow_const 2).sub measurable_const
  have hZ₀_indep : iIndepFun Z₀ P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ gaussianReal 0 1)).comp (fun _ x ↦ x ^ 2 - 1)
      fun _ ↦ (measurable_id.pow_const 2).sub measurable_const
  have hZ₀_id : ∀ l, IdentDistrib (Z₀ l) (Z₀ 0) P₀ P₀ := fun l ↦
    (Measure.identDistrib_eval_infinitePi (gaussianReal 0 1) l 0).comp
      ((measurable_id.pow_const 2).sub measurable_const)
  have hlaw₀ : HasLaw (fun ω₀ : ℕ → ℝ ↦ ω₀ 0) (gaussianReal 0 1) P₀ :=
    ⟨(measurable_pi_apply 0).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) 0⟩
  have hZ₀_mean : ∫ ω₀, Z₀ 0 ω₀ ∂P₀ = 0 := by
    have h1 : ∫ ω₀, Z₀ 0 ω₀ ∂P₀ = ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 := by
      simpa [Z₀] using hlaw₀.integral_comp
        ((measurable_id.pow_const 2).sub measurable_const).aestronglyMeasurable
    have hsq_int_g : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq
    rw [h1, integral_sub hsq_int_g (integrable_const 1)]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal (2 : ℝ≥0))] at hvar
    simp only [Pi.pow_apply, id_eq, NNReal.coe_one] at hvar
    rw [integral_id_gaussianReal] at hvar
    have hsq1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by linarith
    rw [hsq1]; simp
  have hZ₀_memLp : MemLp (Z₀ 0) 2 P₀ := by
    have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
      have h4 := (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : ℝ≥0)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h4.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    have hsq_int : Integrable (fun x : ℝ ↦ ‖x ^ 2 - 1‖ ^ 2) (gaussianReal 0 1) := by
      refine (h4_int.const_mul 2 |>.add (integrable_const 2)).mono'
        (((measurable_id.pow_const 2).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
      rw [abs_of_nonneg (sq_nonneg (x ^ 2 - 1))]
      nlinarith [sq_nonneg (x ^ 2 + 1)]
    have hmem : MemLp (fun x : ℝ ↦ x ^ 2 - 1) 2 (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq_norm
        ((measurable_id.pow_const 2).sub measurable_const).aestronglyMeasurable).2 hsq_int
    exact hmem.comp_measurePreserving ⟨measurable_pi_apply 0, hlaw₀.map_eq⟩
  have hZ₀_ball : ∀ r : ℝ, 0 < r → 0 < P₀ {ω₀ | |Z₀ 0 ω₀| < r} := by
    intro r hr
    have hmap0 : P₀.map (fun ω₀ : ℕ → ℝ ↦ ω₀ 0) = gaussianReal 0 1 := hlaw₀.map_eq
    have hs : MeasurableSet {x : ℝ | |x ^ 2 - 1| < r} :=
      isOpen_Iio.measurableSet.preimage
        (continuous_abs.measurable.comp ((measurable_id.pow_const 2).sub measurable_const))
    have heq : P₀ {ω₀ | |Z₀ 0 ω₀| < r} = gaussianReal 0 1 {x : ℝ | |x ^ 2 - 1| < r} := by
      rw [← hmap0, Measure.map_apply (measurable_pi_apply 0) hs]
      rfl
    rw [heq]
    set δ := min (1 / 2) (r / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hsub : Set.Ioo (1 - δ) (1 + δ) ⊆ {x : ℝ | |x ^ 2 - 1| < r} := by
      intro x hx; rw [Set.mem_ofPred_eq, abs_lt]
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδr : δ ≤ r / 4 := min_le_right _ _
      have hx_lo : 1 - δ < x := hx.1
      have hx_hi : x < 1 + δ := hx.2
      rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
      constructor <;> nlinarith
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
    refine ENNReal.ofReal_pos.2 ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn]
    have hsupp : Function.support (gaussianPDFReal 0 1) = Set.univ := by
      ext x; simp [(gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨p, hp_pos, hp⟩ := lem_dembo_of_ball_pos hZ₀_meas hZ₀_indep hZ₀_id hZ₀_mean hZ₀_memLp
    hZ₀_ball hε
  refine ⟨p, hp_pos, fun {ι} _ {Ω'} _ {P'} _ {Y} hY_indep hY_law a ha_le ↦ ?_⟩
  classical
  let e_fin := (Fintype.truncEquivFin ι).out
  let e : ι ↪ ℕ := e_fin.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let a' : ℕ → ℝ := fun l ↦ if h : ∃ i : ι, e i = l then a h.choose else 0
  have ha'_eq : ∀ i : ι, a' (e i) = a i := fun i ↦ by
    dsimp [a']
    have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
    rw [dite_eq_left hex]
    congr 1; exact e.injective hex.choose_spec
  have ha'_supp : ∀ l, l ∉ (Finset.univ.image e) → a' l = 0 := fun l hl ↦ by
    dsimp [a']
    refine dite_eq_right fun ⟨i, hi⟩ ↦ ?_
    exact hl (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
  have ha'_sum : Summable (fun l ↦ |a' l|) :=
    summable_of_ne_finset_zero (s := Finset.univ.image e) fun l hl ↦ by simp [ha'_supp l hl]
  have ha'_tsum : (∑' l, |a' l|) ≤ 1 := by
    rw [tsum_eq_sum (s := Finset.univ.image e) fun l hl ↦ by simp [ha'_supp l hl],
      Finset.sum_image (fun i _ j _ hij ↦ e.injective hij)]
    simpa [ha'_eq] using ha_le
  obtain ⟨_, hp_bound⟩ := hp a' ha'_sum ha'_tsum
  let Ym : ι → Ω' → ℝ := fun i ↦ ((hY_law i).aemeasurable).mk (Y i)
  have hYm_meas : ∀ i, Measurable (Ym i) := fun i ↦ ((hY_law i).aemeasurable).measurable_mk
  have hY_ae : ∀ i, Y i =ᵐ[P'] Ym i := fun i ↦ ((hY_law i).aemeasurable).ae_eq_mk
  have hYm_indep : iIndepFun Ym P' := hY_indep.congr hY_ae
  have hYm_map : (fun i : ι ↦ P'.map (Ym i)) = fun _ : ι ↦ gaussianReal 0 1 := by
    ext i : 1
    exact (Measure.map_congr (hY_ae i).symm).trans (hY_law i).map_eq
  have hlaw_Ym : P'.map (fun ω i ↦ Ym i ω) = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
    rw [hYm_indep.map_fun_eq_infinitePi_map hYm_meas, hYm_map, Measure.infinitePi_eq_pi]
  have hlaw_P₀ : P₀.map (fun ω₀ : ℕ → ℝ ↦ fun i : ι ↦ ω₀ (e i)) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj e.injective, Measure.infinitePi_eq_pi]
  let S : Set (ι → ℝ) := {x : ι → ℝ | |∑ i, a i * ((x i) ^ 2 - 1)| < ε}
  have hS_meas : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hcongr_Y : P' {ω | |∑ i, a i * ((Y i ω) ^ 2 - 1)| < ε} =
      P' {ω | |∑ i, a i * ((Ym i ω) ^ 2 - 1)| < ε} := by
    refine measure_congr ?_
    filter_upwards [ae_all_iff.2 hY_ae] with ω hω
    simp only [hω]
  have hmeas_Ym : P' {ω | |∑ i, a i * ((Ym i ω) ^ 2 - 1)| < ε} =
      (P'.map (fun ω i ↦ Ym i ω)) S :=
    (Measure.map_apply (Measurable.of_eval hYm_meas) hS_meas).symm
  have hmeas_P₀ : P₀ {ω₀ | |∑' l, a' l * Z₀ l ω₀| < ε} =
      (P₀.map (fun ω₀ : ℕ → ℝ ↦ fun i : ι ↦ ω₀ (e i))) S := by
    rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (e i)) hS_meas]
    congr 1; ext ω₀
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    have hsum_eq : ∑' l, a' l * Z₀ l ω₀ = ∑ i : ι, a i * ((ω₀ (e i)) ^ 2 - 1) := by
      rw [tsum_eq_sum (s := Finset.univ.image e) fun l hl ↦ by simp [ha'_supp l hl],
        Finset.sum_image (fun i _ j _ hij ↦ e.injective hij)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ha'_eq i]
    rw [hsum_eq]
  rw [hcongr_Y, hmeas_Ym, hlaw_Ym, ← hlaw_P₀, ← hmeas_P₀]
  exact hp_bound

end BrycDemboSmallBall

end Papers.arxiv_2204_08059
