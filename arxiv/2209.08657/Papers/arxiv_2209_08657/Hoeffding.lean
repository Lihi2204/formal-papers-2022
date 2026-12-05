module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Classical Hoeffding's Inequality

Bounded-interval Hoeffding inequalities (upper, lower, and two-sided tails, in both sum and
empirical-average forms) and finite-horizon maximal martingale tail helpers for Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v1`).

## Main declarations

- `Papers.«arxiv-2209.08657».hoeffding_sum_ge_le`,
  `Papers.«arxiv-2209.08657».hoeffding_sum_le_neg_le`,
  `Papers.«arxiv-2209.08657».hoeffding_sum_abs_ge_le`: Hoeffding bounds for finite sums of
  independent random variables in `[a, b]`.
- `Papers.«arxiv-2209.08657».hoeffding_ge_le`,
  `Papers.«arxiv-2209.08657».hoeffding_le_neg_le`,
  `Papers.«arxiv-2209.08657».hoeffding_abs_ge_le`: empirical-average forms corresponding to
  Proposition 2.3.
- `Papers.«arxiv-2209.08657».iid_maximal_exp_tail_le`,
  `Papers.«arxiv-2209.08657».iid_partialSum_max_sq_le`,
  `Papers.«arxiv-2209.08657».tendsto_measureReal_gt_zero`: finite-horizon maximal exponential and
  `L²` bounds for independent zero-mean increments.

## Source correspondence

- `main.tex` (`arXiv:2209.08657v1`), Proposition 2.3 (L283–293):
  `hoeffding_ge_le`, `hoeffding_le_neg_le`, `hoeffding_abs_ge_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Probability (blockSigma blockSigma_def indep_blockSigma_of_disjoint)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_08657

section ClassicalHoeffding

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma abs_tail_union_le {S : Ω → ℝ} {t b : ℝ}
    (h1 : μ.real {ω | t ≤ S ω} ≤ b) (h2 : μ.real {ω | S ω ≤ -t} ≤ b) :
    μ.real {ω | t ≤ |S ω|} ≤ 2 * b := by
  have hsub : {ω | t ≤ |S ω|} ⊆ {ω | t ≤ S ω} ∪ {ω | S ω ≤ -t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (le_abs.mp hω).imp id fun _ ↦ by linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

omit [IsProbabilityMeasure μ] in
private lemma hoeffding_neg_set_eq {Z : ι → Ω → ℝ} {s : Finset ι} (c t : ℝ) :
    {ω | c * ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ) ≤ -t} =
      {ω | t ≤ c * ∑ i ∈ s, (-Z i ω - ∫ ω', -Z i ω' ∂μ)} := by
  ext ω; simp only [Set.mem_ofPred_eq, integral_neg, sub_neg_eq_add]
  rw [show ∑ i ∈ s, (-Z i ω + ∫ ω', Z i ω' ∂μ) = -∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_neg]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- **Classical Hoeffding's inequality (upper-tail sum form)**. -/
theorem hoeffding_sum_ge_le {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ} (ht : 0 ≤ t)
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) :
    μ.real {ω | t ≤ ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ)} ≤
      Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (hZ_indep.comp
    (fun i x ↦ x - ∫ ω', Z i ω' ∂μ) fun _ ↦ measurable_sub_const _) (fun i hi ↦ by
      have hc : ∫ ω, (Z i ω - ∫ ω', Z i ω' ∂μ) ∂μ = 0 := by
        rw [integral_sub (Integrable.of_mem_Icc a b (hZ_meas i hi) (hZ_mem i hi))
          (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
      have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hZ_meas i hi).sub_const _)
        ((hZ_mem i hi).mono fun _ hω ↦ ⟨sub_le_sub_right hω.1 _, sub_le_sub_right hω.2 _⟩) hc
      simp only [sub_sub_sub_cancel_right] at hsg
      simpa only [Function.comp_def] using hsg) ht).trans_eq ?_
  have hden : (2 : ℝ) * ((∑ _i ∈ s, ((‖b - a‖₊ / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) =
      (s.card : ℝ) * (b - a) ^ 2 / 2 := by
    push_cast; rw [Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs, div_pow, sq_abs]; ring
  rw [hden]
  rcases eq_or_ne ((s.card : ℝ) * (b - a) ^ 2) 0 with h0 | hne <;>
    [simp [h0]; (congr 1; field_simp [hne])]

/-- **Classical Hoeffding's inequality (lower-tail sum form)**. -/
theorem hoeffding_sum_le_neg_le {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ} (ht : 0 ≤ t)
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) :
    μ.real {ω | ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ) ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  have h := hoeffding_sum_ge_le (Z := fun i ω ↦ -Z i ω) ht
    (hZ_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun i hi ↦ (hZ_meas i hi).neg)
    (fun i hi ↦ (hZ_mem i hi).mono fun _ hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
  have heq := hoeffding_neg_set_eq (μ := μ) (Z := Z) (s := s) 1 t; simp only [one_mul] at heq
  exact (congr_arg μ.real heq).trans_le (h.trans_eq (by congr 2; ring))

/-- **Classical Hoeffding's inequality (two-sided sum form)**. -/
theorem hoeffding_sum_abs_ge_le {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ} (ht : 0 ≤ t)
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) :
    μ.real {ω | t ≤ |∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ)|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) :=
  abs_tail_union_le (hoeffding_sum_ge_le ht hZ_indep hZ_meas hZ_mem)
    (hoeffding_sum_le_neg_le ht hZ_indep hZ_meas hZ_mem)

/-- **Classical Hoeffding's inequality (upper-tail average form)**. -/
theorem hoeffding_ge_le {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ} (ht : 0 ≤ t)
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) :
    μ.real {ω | t ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ)} ≤
      Real.exp (-2 * (s.card : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
    have h0 : ({ω : Ω | t ≤ 0} : Set Ω) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ ht_pos.not_ge h
    simp [h0]
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hex : -2 * ((s.card : ℝ) * t) ^ 2 / ((s.card : ℝ) * (b - a) ^ 2) =
      -2 * (s.card : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    rcases eq_or_ne (b - a) 0 with h0 | hne <;> [simp [h0]; field_simp [hc.ne', hne]]
  rw [show {ω | t ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ)} =
      {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ)} from by
    ext ω; simp only [Set.mem_ofPred_eq, one_div, inv_mul_eq_div, le_div_iff₀' hc], ← hex]
  exact hoeffding_sum_ge_le (mul_nonneg hc.le ht) hZ_indep hZ_meas hZ_mem

/-- **Classical Hoeffding's inequality (lower-tail average form)**. -/
theorem hoeffding_le_neg_le {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ} (ht : 0 ≤ t)
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) :
    μ.real {ω | (1 / (s.card : ℝ)) * ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ) ≤ -t} ≤
      Real.exp (-2 * (s.card : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have h := hoeffding_ge_le (Z := fun i ω ↦ -Z i ω) ht
    (hZ_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun i hi ↦ (hZ_meas i hi).neg)
    (fun i hi ↦ (hZ_mem i hi).mono fun _ hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
  exact (congr_arg μ.real (hoeffding_neg_set_eq (μ := μ) (Z := Z) (s := s)
    (1 / (s.card : ℝ)) t)).trans_le (h.trans_eq (by congr 2; ring))

/-- **Classical Hoeffding's inequality (two-sided average form)**. -/
theorem hoeffding_abs_ge_le {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ} (ht : 0 ≤ t)
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc a b) :
    μ.real {ω | t ≤ |(1 / (s.card : ℝ)) * ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ)|} ≤
      2 * Real.exp (-2 * (s.card : ℝ) * t ^ 2 / (b - a) ^ 2) :=
  abs_tail_union_le (hoeffding_ge_le ht hZ_indep hZ_meas hZ_mem)
    (hoeffding_le_neg_le ht hZ_indep hZ_meas hZ_mem)

end ClassicalHoeffding

section MaximalHelpers

private def cycleFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (Y : ℕ → Ω → ℝ)
    (hY : ∀ k, Measurable (Y k)) : Filtration ℕ mΩ where
  seq k := ⨆ i : Fin k, MeasurableSpace.comap (Y i) inferInstance
  mono' _ _ hjk := iSup_le fun i ↦ le_iSup_of_le ⟨i.1, i.2.trans_le hjk⟩ le_rfl
  le' _ := iSup_le fun i ↦ (hY i).comap_le

private lemma stronglyMeasurable_cycleFiltration_sum {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (m : ℕ) :
    StronglyMeasurable[cycleFiltration Y hY m] (fun ω ↦ ∑ k ∈ Finset.range m, Y k ω) :=
  (Finset.measurable_fun_sum _ fun k hk ↦
    Measurable.of_comap_le (le_iSup_of_le ⟨k, Finset.mem_range.mp hk⟩ le_rfl)).stronglyMeasurable

private lemma indep_cycleFiltration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (hY_indep : iIndepFun Y μ) (m : ℕ) :
    Indep (MeasurableSpace.comap (Y m) inferInstance) (cycleFiltration Y hY m) μ :=
  indep_of_indep_of_le (indep_blockSigma_of_disjoint hY_indep hY (S := {m}) (T := Set.Iio m)
    (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio))
    (by rw [blockSigma_def]; exact le_iSup₂ (f := fun i (_ : i ∈ ({m} : Set ℕ)) ↦
      MeasurableSpace.comap (Y i) inferInstance) m rfl)
    (by rw [blockSigma_def]; exact iSup_le fun i ↦ le_iSup₂_of_le i.1 i.2 le_rfl)

/-- **Finite-horizon maximal Hoeffding bound** for zero-mean independent `[u, v]` variables. -/
theorem iid_maximal_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : iIndepFun Y μ) (hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0)
    {u v : ℝ} (hY_mem : ∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc u v) {N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : 0 < c) :
    μ.real {ω | c ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)} ≤ Real.exp (-2 * c ^ 2 / ((N : ℝ) * (v - u) ^ 2)) := by
  by_cases huv : v - u ≤ 0
  · have hY0 (k : ℕ) : ∀ᵐ ω ∂μ, Y k ω = 0 := by
      obtain ⟨ω₀, hω₀⟩ := (hY_mem k).exists
      have hc0 : ∀ᵐ ω ∂μ, Y k ω = u := (hY_mem k).mono fun _ hω ↦
        le_antisymm ((le_antisymm (hω₀.1.trans hω₀.2) (by linarith)) ▸ hω.2) hω.1
      exact hc0.mono fun _ hω ↦ hω.trans (by simpa [hY_mean k] using (integral_congr_ae hc0).symm)
    have hnull : μ {ω | c ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)} = 0 :=
      measure_mono_null (fun ω (hω : c ≤ _) ↦ by
        intro h0; have hsup := Finset.sup'_le Finset.nonempty_range_add_one _ fun m hm ↦
          (Finset.sum_eq_zero fun k hk ↦ h0 k (Finset.mem_range.mpr (lt_of_lt_of_le
            (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))).le
        linarith) (ae_iff.mp ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
          fun k _ ↦ hY0 k))
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  have huv_pos : 0 < v - u := lt_of_not_ge huv
  let θ : ℝ := 4 * c / ((N : ℝ) * (v - u) ^ 2); have hθ_pos : 0 < θ := by positivity
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, Y k ω
  let M : ℕ → Ω → ℝ := fun m ω ↦ Real.exp (θ * S m ω); let ℱ := cycleFiltration Y hY_meas
  have hY_subG (k : ℕ) := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (hY_meas k).aemeasurable (hY_mem k) (hY_mean k)
  have hS_subG (m : ℕ) : HasSubgaussianMGF (S m) (m * (‖v - u‖₊ / 2) ^ 2) μ := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.range m) fun k _ ↦ hY_subG k
  have hM_adp : StronglyAdapted ℱ M := fun m ↦ (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).comp_stronglyMeasurable
      (stronglyMeasurable_cycleFiltration_sum hY_meas m)
  have hM_int (m : ℕ) : Integrable (M m) μ := (hS_subG m).integrable_exp_mul θ
  have hM_sub : Submartingale M ℱ μ := submartingale_nat hM_adp hM_int fun m ↦ by
    have hmul : M (m + 1) = M m * fun ω ↦ Real.exp (θ * Y m ω) := by
      ext ω; simp only [M, S, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
    have hexp_int : Integrable (fun ω ↦ Real.exp (θ * Y m ω)) μ := (hY_subG m).integrable_exp_mul θ
    have hpull := hmul ▸ condExp_mul_of_stronglyMeasurable_left (hM_adp m)
      (hmul ▸ hM_int (m + 1)) hexp_int
    have hce : μ[fun ω ↦ Real.exp (θ * Y m ω) | ℱ m] =ᵐ[μ] fun _ ↦ ∫ ω, Real.exp (θ * Y m ω) ∂μ :=
      condExp_indep_eq ((Real.continuous_exp.measurable.comp ((measurable_const_mul θ).comp
        (hY_meas m))).comap_le) (ℱ.le m) (Measurable.of_comap_le le_rfl).stronglyMeasurable
        (indep_of_indep_of_le_left (indep_cycleFiltration hY_meas hY_indep m)
          ((Real.continuous_exp.measurable.comp (measurable_const_mul θ)).comp
            (comap_measurable (Y m))).comap_le)
    have h1 : 1 ≤ ∫ ω, Real.exp (θ * Y m ω) ∂μ := by
      have hYi := (Integrable.of_mem_Icc u v (hY_meas m).aemeasurable (hY_mem m)).const_mul θ
      simpa [integral_add (integrable_const _) hYi, integral_const_mul, hY_mean m] using
        integral_mono ((integrable_const _).add hYi) hexp_int fun ω ↦ by
          simpa [add_comm] using Real.add_one_le_exp (θ * Y m ω)
    filter_upwards [hpull, hce] with ω h1' h2'
    rw [h1', Pi.mul_apply, h2']; exact le_mul_of_one_le_right (Real.exp_pos _).le h1
  let ε₀ : ℝ≥0 := ⟨Real.exp (θ * c), (Real.exp_pos _).le⟩
  have hsub : {ω | c ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (S · ω)} ⊆
      {ω | (ε₀ : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (M · ω)} :=
    fun ω (hω : c ≤ _) ↦ by
      simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff] at hω ⊢
      obtain ⟨k, hk, hkc⟩ := hω; exact ⟨k, hk, Real.exp_le_exp.mpr (by nlinarith)⟩
  have h1 := ((mul_le_mul_right (measure_mono hsub) (ε₀ : ℝ≥0∞)).trans
    (maximal_ineq hM_sub (fun _ _ ↦ (Real.exp_pos _).le) (ε := ε₀) N)).trans
    (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hM_int N)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)))
  rw [show (ε₀ : ℝ≥0∞) = ENNReal.ofReal (Real.exp (θ * c)) from
    (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le).symm] at h1
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at hto
  have hdiv : μ.real {ω | c ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (S · ω)} ≤
      Real.exp ((((N * (‖v - u‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * θ ^ 2 / 2 - θ * c) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hto.trans ((hS_subG N).mgf_le θ)
  have hden : ((((N * (‖v - u‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * θ ^ 2 / 2 - θ * c) =
      (-2 * c ^ 2 / ((N : ℝ) * (v - u) ^ 2)) := by
    push_cast; rw [Real.norm_of_nonneg huv_pos.le]
    dsimp [θ]; field_simp [Nat.cast_ne_zero.mpr hN.ne', huv_pos.ne']; ring
  exact hdiv.trans_eq (congrArg Real.exp hden)

/-- **Doob `L²` maximal inequality** for zero-mean independent `L²` variables. -/
theorem iid_partialSum_max_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : iIndepFun Y μ) (hY_lp : ∀ k, MemLp (Y k) 2 μ)
    (hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0) (N : ℕ) :
    ∫ ω, (partialSups (fun m ω ↦ |∑ k ∈ Finset.range m, Y k ω|) N ω) ^ 2 ∂μ ≤
      4 * ∑ k ∈ Finset.range N, ∫ ω, Y k ω ^ 2 ∂μ := by
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, Y k ω; let ℱ := cycleFiltration Y hY_meas
  have hS_adp : StronglyAdapted ℱ S := fun m ↦ stronglyMeasurable_cycleFiltration_sum hY_meas m
  have hS_lp (m : ℕ) : MemLp (S m) 2 μ := (show S m = ∑ k ∈ Finset.range m, Y k by
    ext ω; simp [S]) ▸ memLp_finsetSum' (Finset.range m) fun k _ ↦ hY_lp k
  have hce (m : ℕ) : μ[S (m + 1) | ℱ m] =ᵐ[μ] S m := by
    have hsplit : S (m + 1) = S m + Y m := by ext ω; simp [S, Finset.sum_range_succ]
    have hadd := condExp_add ((hS_lp m).integrable one_le_two)
      ((hY_lp m).integrable one_le_two) (ℱ m)
    have hsm := condExp_of_stronglyMeasurable (ℱ.le m) (hS_adp m) ((hS_lp m).integrable one_le_two)
    have hind := condExp_indep_eq ((hY_meas m).comap_le) (ℱ.le m)
      (Measurable.of_comap_le le_rfl).stronglyMeasurable (indep_cycleFiltration hY_meas hY_indep m)
    rw [hsplit]; filter_upwards [hadd, hind] with ω h1 h3
    rw [h1, Pi.add_apply, hsm, h3, hY_mean m, add_zero]
  have hS_mart : Martingale S ℱ μ := martingale_iff.mpr ⟨supermartingale_nat hS_adp
      (fun m ↦ (hS_lp m).integrable one_le_two) fun m ↦ (hce m).le,
    submartingale_nat hS_adp (fun m ↦ (hS_lp m).integrable one_le_two) fun m ↦ (hce m).symm.le⟩
  have hdoob := hS_mart.integral_rpow_partialSups_norm_le (p := 2) one_lt_two
    (by simpa [ENNReal.ofReal_ofNat] using hS_lp N)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at hdoob; norm_num at hdoob
  have hSN : S N = ∑ k ∈ Finset.range N, Y k := by ext ω; simp [S]
  have hS_mean : ∫ ω, S N ω ∂μ = 0 := by
    rw [hSN]; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ ↦ (hY_lp k).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦ hY_mean k
  have hS_var : ∫ ω, S N ω ^ 2 ∂μ = ∑ k ∈ Finset.range N, ∫ ω, Y k ω ^ 2 ∂μ := by
    rw [← variance_of_integral_eq_zero (hS_lp N).aemeasurable hS_mean, hSN,
      IndepFun.variance_sum (fun k _ ↦ hY_lp k) (fun i _ j _ hij ↦ hY_indep.indepFun hij)]
    exact Finset.sum_congr rfl fun k _ ↦
      variance_of_integral_eq_zero (hY_lp k).aemeasurable (hY_mean k)
  exact hdoob.trans_eq (by rw [hS_var])

/-- Helper for probabilities of tail events vanishing almost surely along `atTop`. -/
lemma tendsto_measureReal_gt_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ → Ω → Prop}
    (hp_meas : ∀ t, MeasurableSet {ω | p t ω}) (hp_ev : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, ¬ p t ω) :
    Tendsto (fun t : ℝ ↦ μ.real {ω | p t ω}) atTop (𝓝 0) := by
  classical
  have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦
      ((integrable_const (1 : ℝ)).indicator (hp_meas t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
      by_cases h : p t ω <;> simp [Set.indicator, h])
    (integrable_const 1) (hp_ev.mono fun ω hω ↦ tendsto_const_nhds.congr'
      (hω.mono fun t ht ↦ (Set.indicator_of_notMem ht _).symm))
  simp only [integral_const, smul_eq_mul, mul_zero] at hdom
  exact hdom.congr' (Eventually.of_forall fun t ↦ (MeasureTheory.integral_indicator_one (μ := μ)
    (hp_meas t)).trans (by simp [Measure.real]))

end MaximalHelpers

end Papers.arxiv_2209_08657

end
end
