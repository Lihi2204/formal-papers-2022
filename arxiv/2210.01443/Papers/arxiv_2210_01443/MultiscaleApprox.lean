module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2210_01443.Approximation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Monoid

/-!
# Multiscale Smooth Approximation by Perturbation-Robust Parallel Networks

`M²`-replicated multiscale parallel neural network approximation of `(p, C)`-smooth functions
under coordinatewise `log n` weight perturbations, built on the single-subnetwork
box-indicator bounds and shifted half-open dyadic coverings in `Approximation.lean`, under
standard Lean axioms for Section 4.3 of Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `exists_multiscale_approx_weights_of_pow_le`, `exists_multiscale_approx_weights_le8`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{le8}`, `\label{le8eq1}`–`\label{le8eq4}`, `\label{ple8eq2}`–`\label{ple8eq3}`
    (lines 2147–2548): `exists_multiscale_approx_weights_of_pow_le`,
    `exists_multiscale_approx_weights_le8`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ContDiff ENNReal Topology

section MultiscaleApproximation

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (Integrable (fun x ↦ ∑ i ∈ s, g i x) μ) ∧
      ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : Integrable (g a) μ := hg a (Finset.mem_insert_self a s)
    obtain ⟨hgs, hi_eq⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    exact ⟨hga.add hgs, (integral_add hga hgs).trans (by rw [hi_eq])⟩

private def mscaleLo {d : ℕ} (τ : ℕ → Fin d → ℝ) :
    (k : ℕ) → (Fin d → Fin (2 ^ k + 1)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => toLp 2 fun _ ↦ (-1 : ℝ)
  | k + 1, m => dyadicCellLo (k + 1) (τ (k + 1)) m

private def mscaleHi {d : ℕ} (τ : ℕ → Fin d → ℝ) :
    (k : ℕ) → (Fin d → Fin (2 ^ k + 1)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => toLp 2 fun _ ↦ (2 : ℝ)
  | k + 1, m => dyadicCellHi (k + 1) (τ (k + 1)) m

private def mscaleCenter {d : ℕ} (τ : ℕ → Fin d → ℝ) :
    (k : ℕ) → (Fin d → Fin (2 ^ k + 1)) → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | k + 1, m => dyadicCellCenter (k + 1) (τ (k + 1)) m

private def mscaleCell {d : ℕ} (τ : ℕ → Fin d → ℝ) :
    (k : ℕ) → (Fin d → Fin (2 ^ k + 1)) → Set (EuclideanSpace ℝ (Fin d))
  | 0, m => if ∀ j : Fin d, (m j).1 = 0 then
      {x | ∀ j : Fin d, x j ∈ Ico (-1 : ℝ) 2} else ∅
  | k + 1, m => dyadicHalfOpenCell (k + 1) (τ (k + 1)) m

private def mscaleBorder {d : ℕ} (τ : ℕ → Fin d → ℝ) (δ : ℝ) :
    ℕ → Set (EuclideanSpace ℝ (Fin d))
  | 0 => {x | ∃ j : Fin d, |x j - (-1)| ≤ δ ∨ |x j - 2| ≤ δ}
  | k + 1 => dyadicBorderSet (k + 1) (τ (k + 1)) δ

private lemma mscale_corners_mem_Icc {d : ℕ} {τ : ℕ → Fin d → ℝ}
    (hτ : ∀ k, ∀ j : Fin d, τ k j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k))
    (k : ℕ) (m : Fin d → Fin (2 ^ k + 1)) (j : Fin d) :
    mscaleLo τ k m j ∈ Icc (-2 : ℝ) 2 ∧ mscaleHi τ k m j ∈ Icc (-2 : ℝ) 2 := by
  cases k with
  | zero =>
    simp only [mscaleLo, mscaleHi, PiLp.toLp_apply, mem_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  | succ k =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := dyadicCell_corners_mem_Icc (Nat.succ_pos k) (hτ (k + 1)) m j
    simp only [mscaleLo, mscaleHi]
    exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩

private lemma exists_unique_mem_mscaleCell {d : ℕ} {τ : ℕ → Fin d → ℝ}
    (hτ : ∀ k, ∀ j : Fin d, τ k j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k))
    (k : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ EuclideanSpace.unitCube d) :
    ∃! m : Fin d → Fin (2 ^ k + 1), x ∈ mscaleCell τ k m := by
  cases k with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_, fun m' hm' ↦ ?_⟩
    · simp only [mscaleCell, Fin.val_zero, implies_true, ↓reduceIte, mem_ofPred_eq]
      intro j; obtain ⟨h0, h1⟩ := hx j; exact ⟨by linarith, by linarith⟩
    · simp only [mscaleCell] at hm'
      split_ifs at hm' with hall
      · funext j; exact Fin.ext (hall j)
      · exact False.elim hm'
  | succ k => exact exists_unique_mem_dyadicHalfOpenCell (k + 1) (hτ (k + 1)) hx

private lemma mscaleBorder_zero_disjoint_unitCube {d : ℕ} (τ : ℕ → Fin d → ℝ) {δ : ℝ}
    (hδ : δ < 1 / 2) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ EuclideanSpace.unitCube d) :
    x ∉ mscaleBorder τ δ 0 := by
  rintro ⟨j, h1 | h2⟩ <;> obtain ⟨hx0, hx1⟩ := hx j
  · rw [abs_of_nonneg (by linarith)] at h1; linarith
  · rw [abs_of_nonpos (by linarith)] at h2; linarith

private lemma measurableSet_mscaleBorder {d : ℕ} (τ : ℕ → Fin d → ℝ) (δ : ℝ) (k : ℕ) :
    MeasurableSet (mscaleBorder τ δ k) := by
  cases k with
  | zero =>
    rw [show mscaleBorder τ δ 0 = ⋃ j : Fin d,
      ({x : EuclideanSpace ℝ (Fin d) | |x j - (-1)| ≤ δ} ∪ {x | |x j - 2| ≤ δ}) by
      ext x; simp [mscaleBorder]]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.union ?_ ?_
    · exact (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).abs)
        continuous_const).measurableSet
    · exact (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).abs)
        continuous_const).measurableSet
  | succ k => exact measurableSet_dyadicBorderSet (k + 1) (τ (k + 1)) δ

private lemma measureReal_mscaleBorder_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hsupp : μ.support ⊆ EuclideanSpace.unitCube d)
    {τ : ℕ → Fin d → ℝ} {δ : ℝ} (_hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hτ_meas : ∀ k, μ.real (dyadicBorderSet k (τ k) δ) ≤ 6 * (d : ℝ) * (2 : ℝ) ^ k * δ) (k : ℕ) :
    μ.real (mscaleBorder τ δ k) ≤ 6 * (d : ℝ) * (2 : ℝ) ^ k * δ := by
  cases k with
  | zero =>
    have hsub : mscaleBorder τ δ 0 ⊆ μ.supportᶜ := fun x hx hxs ↦
      mscaleBorder_zero_disjoint_unitCube τ hδ_half (hsupp hxs) hx
    have hnull : μ (mscaleBorder τ δ 0) = 0 :=
      measure_mono_null hsub Measure.measure_compl_support
    rw [Measure.real, hnull, ENNReal.toReal_zero]; positivity
  | succ k => exact hτ_meas (k + 1)

private lemma norm_sub_mscaleCenter_le {d : ℕ} {τ : ℕ → Fin d → ℝ}
    (k : ℕ) {m : Fin d → Fin (2 ^ k + 1)} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ mscaleCell τ k m) :
    ‖z - mscaleCenter τ k m‖ ≤ 2 * Real.sqrt d / (2 : ℝ) ^ k := by
  cases k with
  | zero =>
    simp only [mscaleCell] at hz; split_ifs at hz with hall
    · simp only [mscaleCenter, sub_zero, pow_zero, div_one]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ 2) fun j _ ↦ ?_).trans_eq ?_
      · obtain ⟨hlo, hhi⟩ := hz j
        exact sq_le_sq.mpr (by simpa using abs_le.mpr ⟨by linarith, hhi.le⟩)
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    · exact False.elim hz
  | succ k =>
    rw [mscaleCell, mem_dyadicHalfOpenCell_iff] at hz
    have hd := norm_sub_dyadicCellCenter_le (k + 1) (τ (k + 1)) m
      fun j ↦ ⟨(hz j).1, (hz j).2.le⟩
    exact hd.trans (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg d]) (by positivity))

private lemma mem_dyadicHalfOpenCell_of_mem_mscaleCell {d : ℕ} {τ : ℕ → Fin d → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {m : Fin d → Fin (2 ^ k + 1)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ mscaleCell τ k m) :
    x ∈ dyadicHalfOpenCell k (τ k) m := by
  cases k with
  | zero => omega
  | succ k' => exact hx

private lemma mscaleCenter_of_pos {d : ℕ} (τ : ℕ → Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (m : Fin d → Fin (2 ^ k + 1)) :
    mscaleCenter τ k m = dyadicCellCenter k (τ k) m := by
  cases k with
  | zero => omega
  | succ k' => rfl

private lemma abs_diff_mscaleCenter_le_of_inter {d : ℕ} {p C : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C)
    (hf : IsPCSmooth p C f) {τ : ℕ → Fin d → ℝ} {k : ℕ}
    {m₁ : Fin d → Fin (2 ^ (k + 1) + 1)} {m₂ : Fin d → Fin (2 ^ k + 1)}
    (hinter : (mscaleCell τ (k + 1) m₁ ∩ mscaleCell τ k m₂).Nonempty) :
    |f (mscaleCenter τ (k + 1) m₁) - f (mscaleCenter τ k m₂)| ≤
      5 * C * (Real.sqrt d) ^ p * ((1 / 2 : ℝ) ^ p) ^ (k + 1) := by
  obtain ⟨z, hz1, hz2⟩ := hinter
  rw [mscaleCell, mem_dyadicHalfOpenCell_iff] at hz1
  have hd1 := norm_sub_dyadicCellCenter_le (k + 1) (τ (k + 1)) m₁
    fun j ↦ ⟨(hz1 j).1, (hz1 j).2.le⟩
  have hd2 := norm_sub_mscaleCenter_le k hz2
  have hdist : ‖mscaleCenter τ (k + 1) m₁ - mscaleCenter τ k m₂‖ ≤
      5 * Real.sqrt d / (2 : ℝ) ^ (k + 1) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (mscaleCenter τ (k + 1) m₁) z
      (mscaleCenter τ k m₂)
    change ‖mscaleCenter τ (k + 1) m₁ - mscaleCenter τ k m₂‖ ≤
        ‖dyadicCellCenter (k + 1) (τ (k + 1)) m₁ - z‖ + ‖z - mscaleCenter τ k m₂‖ at htri
    rw [norm_sub_rev (dyadicCellCenter (k + 1) (τ (k + 1)) m₁) z] at htri
    linarith [show Real.sqrt d / (2 : ℝ) ^ (k + 1) + 2 * Real.sqrt d / (2 : ℝ) ^ k =
      5 * Real.sqrt d / (2 : ℝ) ^ (k + 1) by rw [pow_succ]; field_simp; ring]
  have hhold := (isPCSmooth_iff_holder_of_le_one hp0 hp1).mp hf
    (mscaleCenter τ (k + 1) m₁) (mscaleCenter τ k m₂)
  have h5p : (5 : ℝ) ^ p ≤ 5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1).trans_eq (Real.rpow_one 5)
  have hrpow_eq : (5 * Real.sqrt d / (2 : ℝ) ^ (k + 1)) ^ p =
      (5 : ℝ) ^ p * ((Real.sqrt d) ^ p * ((1 / 2 : ℝ) ^ p) ^ (k + 1)) := by
    rw [div_eq_mul_inv, ← inv_pow, ← one_div, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (Real.sqrt_nonneg d),
      Real.rpow_pow_comm (by positivity) p (k + 1), mul_assoc]
  exact hhold.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hp0.le)
    hC.le).trans ((congrArg (C * ·) hrpow_eq).trans_le
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5p (by positivity)) hC.le).trans_eq
      (by ring))))

private lemma sum_rpow_half_le {p : ℝ} (hp : 1 / 2 ≤ p) (l : ℕ) :
    ∑ k ∈ Finset.range l, ((1 / 2 : ℝ) ^ p) ^ (k + 1) ≤ 4 := by
  let q := (1 / 2 : ℝ) ^ p
  have hq_nonneg : 0 ≤ q := by positivity
  have hq34 : q ≤ 3 / 4 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans
      (by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hq_pow_le1 : q ^ l ≤ 1 := pow_le_one₀ hq_nonneg (by linarith)
  have h1q_pos : 0 < 1 - q := by linarith
  have hdiv_le : (1 - q ^ l) / (1 - q) ≤ 4 :=
    (div_le_iff₀ h1q_pos).mpr (by linarith [pow_nonneg hq_nonneg l])
  calc ∑ k ∈ Finset.range l, q ^ (k + 1) = q * ∑ k ∈ Finset.range l, q ^ k := by
        simp_rw [pow_succ']; rw [← Finset.mul_sum]
    _ = q * ((1 - q ^ l) / (1 - q)) := by
        rw [geom_sum_eq (by linarith : q ≠ 1) l, ← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 * 4 := mul_le_mul (by linarith) hdiv_le (div_nonneg (by linarith) h1q_pos.le) zero_le_one
    _ = 4 := one_mul 4

private lemma sum_two_pow_one_sub_two_p_le {p : ℝ} (hp : 1 / 2 ≤ p) (l : ℕ) :
    ∑ k ∈ Finset.range l, (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) ≤ l := by
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp)
  have h2p : (1 / 2 : ℝ) ^ (2 * p) ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans_eq
      (Real.rpow_one _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2p _)
    (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)

private lemma card_enlarged_mscaleCell_le {d k : ℕ} (τ : ℕ → Fin d → ℝ) {δ c34 : ℝ}
    (hc34 : 0 < c34) (hδ_bound : δ ≤ (1 / c34) * (1 / (2 : ℝ) ^ k))
    (x : EuclideanSpace ℝ (Fin d)) :
    by classical exact
      ((Finset.univ.filter fun m : Fin d → Fin (2 ^ k + 1) ↦
          (mscaleCell τ k m).Nonempty ∧
            ∀ j : Fin d, x j ∈ Icc (mscaleLo τ k m j - δ) (mscaleHi τ k m j + δ)).card : ℝ) ≤
        (2 / c34 + 3) ^ d := by
  classical
  cases k with
  | zero =>
    let S := Finset.univ.filter fun m : Fin d → Fin (2 ^ 0 + 1) ↦
      (mscaleCell τ 0 m).Nonempty ∧
        ∀ j : Fin d, x j ∈ Icc (mscaleLo τ 0 m j - δ) (mscaleHi τ 0 m j + δ)
    have hsub : S ⊆ {fun _ ↦ 0} := fun m hm ↦ by
      obtain ⟨hne, _⟩ := (Finset.mem_filter.mp hm).2
      simp only [mscaleCell] at hne
      split_ifs at hne with hall
      · rw [Finset.mem_singleton]; funext j; exact Fin.ext (hall j)
      · exact absurd hne Set.not_nonempty_empty
    calc (S.card : ℝ) ≤ (({fun _ : Fin d ↦ (0 : Fin (2 ^ 0 + 1))} : Finset _).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = 1 := by simp
      _ ≤ (2 / c34 + 3) ^ d := one_le_pow₀ (by linarith [div_pos zero_lt_two hc34])
  | succ k =>
    refine (Nat.cast_le.mpr (Finset.card_le_card fun m hm ↦ ?_)).trans
      (card_enlarged_dyadicCell_le (τ (k + 1)) hc34 hδ_bound x)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.2⟩

private lemma inner_or_outer_mscale_inter {d k : ℕ} {τ : ℕ → Fin d → ℝ} {δ : ℝ}
    {m₁ : Fin d → Fin (2 ^ (k + 1) + 1)} {m₂ : Fin d → Fin (2 ^ k + 1)}
    (hm2_ne : (mscaleCell τ k m₂).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : x ∉ mscaleBorder τ δ (k + 1))
    (hx2 : x ∉ mscaleBorder τ δ k) :
    let u : EuclideanSpace ℝ (Fin d) :=
      toLp 2 fun j ↦ max (mscaleLo τ (k + 1) m₁ j) (mscaleLo τ k m₂ j)
    let v : EuclideanSpace ℝ (Fin d) :=
      toLp 2 fun j ↦ min (mscaleHi τ (k + 1) m₁ j) (mscaleHi τ k m₂ j)
    (x ∈ mscaleCell τ (k + 1) m₁ ∩ mscaleCell τ k m₂ →
      ∀ j : Fin d, x j ∈ Icc (u j + δ) (v j - δ)) ∧
    (x ∉ mscaleCell τ (k + 1) m₁ ∩ mscaleCell τ k m₂ →
      ∃ j : Fin d, x j ∉ Icc (u j - δ) (v j + δ)) := by
  intro u v
  simp only [mscaleBorder, mem_dyadicBorderSet_iff, not_exists, not_le] at hx1
  have hs1 (j : Fin d) :
      δ < |x j - mscaleLo τ (k + 1) m₁ j| ∧ δ < |x j - mscaleHi τ (k + 1) m₁ j| := by
    simp only [mscaleLo, mscaleHi, dyadicCellLo_apply, dyadicCellHi_apply]
    exact ⟨hx1 j ⟨(m₁ j).1, by omega⟩, hx1 j ⟨(m₁ j).1 + 1, by omega⟩⟩
  have hs2 (j : Fin d) :
      δ < |x j - mscaleLo τ k m₂ j| ∧ δ < |x j - mscaleHi τ k m₂ j| := by
    cases k with
    | zero =>
      simp only [mscaleBorder, mem_ofPred_eq, not_exists, not_or, not_le] at hx2
      exact hx2 j
    | succ k =>
      simp only [mscaleBorder, mem_dyadicBorderSet_iff, not_exists, not_le] at hx2
      simp only [mscaleLo, mscaleHi, dyadicCellLo_apply, dyadicCellHi_apply]
      exact ⟨hx2 j ⟨(m₂ j).1, by omega⟩, hx2 j ⟨(m₂ j).1 + 1, by omega⟩⟩
  have hcell2 : x ∈ mscaleCell τ k m₂ ↔
      ∀ j : Fin d, x j ∈ Ico (mscaleLo τ k m₂ j) (mscaleHi τ k m₂ j) := by
    cases k with
    | zero =>
      simp only [mscaleCell] at hm2_ne ⊢
      split_ifs at hm2_ne ⊢ with hall
      · rfl
      · exact absurd hm2_ne Set.not_nonempty_empty
    | succ k => simp only [mscaleCell, mscaleLo, mscaleHi, mem_dyadicHalfOpenCell_iff]
  constructor
  · rintro ⟨hc1, hc2⟩ j
    rw [mscaleCell, mem_dyadicHalfOpenCell_iff] at hc1
    obtain ⟨hlo1, hhi1⟩ := hc1 j; obtain ⟨hlo2, hhi2⟩ := hcell2.mp hc2 j
    have hlo1' : mscaleLo τ (k + 1) m₁ j ≤ x j := hlo1
    have hhi1' : x j < mscaleHi τ (k + 1) m₁ j := hhi1
    have hg1 := (hs1 j).1; rw [abs_of_nonneg (by linarith)] at hg1
    have hl1 := (hs1 j).2; rw [abs_of_neg (by linarith)] at hl1
    have hg2 := (hs2 j).1; rw [abs_of_nonneg (by linarith)] at hg2
    have hl2 := (hs2 j).2; rw [abs_of_neg (by linarith)] at hl2
    simp only [u, v]
    refine ⟨?_, ?_⟩
    · rw [← max_add_add_right]; exact max_le (by linarith) (by linarith)
    · rw [← min_sub_sub_right]; exact le_min (by linarith) (by linarith)
  · intro hnot
    rw [Set.mem_inter_iff, not_and_or] at hnot
    rcases hnot with hn1 | hn2
    · simp only [mscaleCell, mem_dyadicHalfOpenCell_iff, not_forall] at hn1; obtain ⟨j, hj⟩ := hn1
      refine ⟨j, ?_⟩; simp only [u, v, mem_Icc, not_and_or, not_le]
      rw [mem_Ico, not_and_or, not_le, not_lt] at hj; rcases hj with hlt | hge
      · left; have hlt' : x j < mscaleLo τ (k + 1) m₁ j := hlt
        have h := (hs1 j).1; rw [abs_of_neg (by linarith)] at h
        linarith [le_max_left (mscaleLo τ (k + 1) m₁ j) (mscaleLo τ k m₂ j)]
      · right; have hge' : mscaleHi τ (k + 1) m₁ j ≤ x j := hge
        have h := (hs1 j).2; rw [abs_of_nonneg (by linarith)] at h
        linarith [min_le_left (mscaleHi τ (k + 1) m₁ j) (mscaleHi τ k m₂ j)]
    · rw [hcell2, not_forall] at hn2; obtain ⟨j, hj⟩ := hn2
      refine ⟨j, ?_⟩; simp only [u, v, mem_Icc, not_and_or, not_le]
      rw [mem_Ico, not_and_or, not_le, not_lt] at hj; rcases hj with hlt | hge
      · left; have h := (hs2 j).1; rw [abs_of_neg (by linarith)] at h
        linarith [le_max_right (mscaleLo τ (k + 1) m₁ j) (mscaleLo τ k m₂ j)]
      · right; have h := (hs2 j).2; rw [abs_of_nonneg (by linarith)] at h
        linarith [min_le_right (mscaleHi τ (k + 1) m₁ j) (mscaleHi τ k m₂ j)]

private abbrev MultiscaleTpl (d l : ℕ) :=
  Option (Fin l × (Fin d → Fin (2 ^ l + 1)) × (Fin d → Fin (2 ^ l + 1)))

private lemma card_multiscaleTpl (d l : ℕ) :
    Fintype.card (MultiscaleTpl d l) = l * (2 ^ l + 1) ^ (2 * d) + 1 := by
  simp only [MultiscaleTpl, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  rw [mul_comm 2 d, pow_mul, sq]

private lemma sum_sq_finset_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) g

private lemma rpow_sq_eq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast (x ^ p) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private def mscaleValidIdx {d l : ℕ} (k : Fin l) (m₁ m₂ : Fin d → Fin (2 ^ l + 1)) : Prop :=
  (∀ j : Fin d, (m₁ j).1 < 2 ^ (k.1 + 1) + 1) ∧ (∀ j : Fin d, (m₂ j).1 < 2 ^ k.1 + 1)

private instance instDecidableMscaleValidIdx {d l : ℕ} (k : Fin l)
    (m₁ m₂ : Fin d → Fin (2 ^ l + 1)) : Decidable (mscaleValidIdx k m₁ m₂) := by
  unfold mscaleValidIdx; infer_instance

private def mscaleTplU {d l : ℕ} (τ : ℕ → Fin d → ℝ) :
    MultiscaleTpl d l → EuclideanSpace ℝ (Fin d)
  | none => toLp 2 fun _ ↦ (-1 : ℝ)
  | some (k, m₁, m₂) =>
    if hv : mscaleValidIdx k m₁ m₂ then
      toLp 2 fun j ↦ max (mscaleLo τ (k.1 + 1) (fun j' ↦ ⟨(m₁ j').1, hv.1 j'⟩) j)
        (mscaleLo τ k.1 (fun j' ↦ ⟨(m₂ j').1, hv.2 j'⟩) j)
    else toLp 2 fun _ ↦ (-1 : ℝ)

private def mscaleTplV {d l : ℕ} (τ : ℕ → Fin d → ℝ) :
    MultiscaleTpl d l → EuclideanSpace ℝ (Fin d)
  | none => toLp 2 fun _ ↦ (2 : ℝ)
  | some (k, m₁, m₂) =>
    if hv : mscaleValidIdx k m₁ m₂ then
      toLp 2 fun j ↦ min (mscaleHi τ (k.1 + 1) (fun j' ↦ ⟨(m₁ j').1, hv.1 j'⟩) j)
        (mscaleHi τ k.1 (fun j' ↦ ⟨(m₂ j').1, hv.2 j'⟩) j)
    else toLp 2 fun _ ↦ (2 : ℝ)

private def mscaleTplAlpha {d l : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℕ → Fin d → ℝ) :
    MultiscaleTpl d l → ℝ
  | none => f 0
  | some (k, m₁, m₂) =>
    if hv : mscaleValidIdx k m₁ m₂ then
      let μ₁ : Fin d → Fin (2 ^ (k.1 + 1) + 1) := fun j ↦ ⟨(m₁ j).1, hv.1 j⟩
      let μ₂ : Fin d → Fin (2 ^ k.1 + 1) := fun j ↦ ⟨(m₂ j).1, hv.2 j⟩
      @ite ℝ (mscaleCell τ (k.1 + 1) μ₁ ∩ mscaleCell τ k.1 μ₂).Nonempty
        (Classical.propDecidable _)
        (f (mscaleCenter τ (k.1 + 1) μ₁) - f (mscaleCenter τ k.1 μ₂)) 0
    else 0

private def mkMscaleTpl {d l : ℕ} (k : ℕ) (hk : k < l) (μ₁ : Fin d → Fin (2 ^ (k + 1) + 1))
    (μ₂ : Fin d → Fin (2 ^ k + 1)) : MultiscaleTpl d l :=
  some (⟨k, hk⟩,
    (fun j ↦ ⟨(μ₁ j).1, lt_of_lt_of_le (μ₁ j).2
      (Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)) 1)⟩),
    (fun j ↦ ⟨(μ₂ j).1, lt_of_lt_of_le (μ₂ j).2
      (Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hk)) 1)⟩))

private lemma mscaleTplU_mk {d l : ℕ} (τ : ℕ → Fin d → ℝ) (k : ℕ) (hk : k < l)
    (μ₁ : Fin d → Fin (2 ^ (k + 1) + 1)) (μ₂ : Fin d → Fin (2 ^ k + 1)) (j : Fin d) :
    mscaleTplU τ (mkMscaleTpl k hk μ₁ μ₂) j =
      max (mscaleLo τ (k + 1) μ₁ j) (mscaleLo τ k μ₂ j) := by
  have hv : mscaleValidIdx ⟨k, hk⟩
      (fun j' ↦ ⟨(μ₁ j').1, lt_of_lt_of_le (μ₁ j').2
        (Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)) 1)⟩)
      (fun j' ↦ ⟨(μ₂ j').1, lt_of_lt_of_le (μ₂ j').2
        (Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hk)) 1)⟩) :=
    ⟨fun j' ↦ (μ₁ j').2, fun j' ↦ (μ₂ j').2⟩
  simp only [mkMscaleTpl, mscaleTplU, hv, ↓reduceDIte, PiLp.toLp_apply]

private lemma mscaleTplV_mk {d l : ℕ} (τ : ℕ → Fin d → ℝ) (k : ℕ) (hk : k < l)
    (μ₁ : Fin d → Fin (2 ^ (k + 1) + 1)) (μ₂ : Fin d → Fin (2 ^ k + 1)) (j : Fin d) :
    mscaleTplV τ (mkMscaleTpl k hk μ₁ μ₂) j =
      min (mscaleHi τ (k + 1) μ₁ j) (mscaleHi τ k μ₂ j) := by
  have hv : mscaleValidIdx ⟨k, hk⟩
      (fun j' ↦ ⟨(μ₁ j').1, lt_of_lt_of_le (μ₁ j').2
        (Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)) 1)⟩)
      (fun j' ↦ ⟨(μ₂ j').1, lt_of_lt_of_le (μ₂ j').2
        (Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hk)) 1)⟩) :=
    ⟨fun j' ↦ (μ₁ j').2, fun j' ↦ (μ₂ j').2⟩
  simp only [mkMscaleTpl, mscaleTplV, hv, ↓reduceDIte, PiLp.toLp_apply]

private lemma mscaleTplUV_mem_Icc {d l : ℕ} {τ : ℕ → Fin d → ℝ}
    (hτ : ∀ k, ∀ j : Fin d, τ k j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k))
    (tpl : MultiscaleTpl d l) (j : Fin d) :
    mscaleTplU τ tpl j ∈ Icc (-2 : ℝ) 2 ∧ mscaleTplV τ tpl j ∈ Icc (-2 : ℝ) 2 := by
  cases tpl with
  | none =>
    simp only [mscaleTplU, mscaleTplV, PiLp.toLp_apply, mem_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  | some p =>
    rcases p with ⟨k, m₁, m₂⟩; simp only [mscaleTplU, mscaleTplV]
    split_ifs with hv
    · obtain ⟨h1, h1'⟩ := mscale_corners_mem_Icc hτ (k.1 + 1) (fun j' ↦ ⟨(m₁ j').1, hv.1 j'⟩) j
      obtain ⟨h2, h2'⟩ := mscale_corners_mem_Icc hτ k.1 (fun j' ↦ ⟨(m₂ j').1, hv.2 j'⟩) j
      exact ⟨⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩,
        ⟨le_min h1'.1 h2'.1, min_le_of_left_le h1'.2⟩⟩
    · simp only [mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private lemma mscaleTplAlpha_abs_le {d l : ℕ} {p C : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPCSmooth p C f) (τ : ℕ → Fin d → ℝ)
    (tpl : MultiscaleTpl d l) :
    |mscaleTplAlpha f τ tpl| ≤ max (|f 0| + 1) (5 * C * (Real.sqrt d) ^ p) := by
  cases tpl with
  | none =>
    exact (by dsimp [mscaleTplAlpha]; linarith : |mscaleTplAlpha f τ none| ≤ |f 0| + 1).trans
      (le_max_left _ _)
  | some q =>
    rcases q with ⟨k, m₁, m₂⟩; simp only [mscaleTplAlpha]
    split_ifs with hv hinter
    · have hdiff := abs_diff_mscaleCenter_le_of_inter hp0 hp1 hC hf hinter
      have hpow_le1 : ((1 / 2 : ℝ) ^ p) ^ (k.1 + 1) ≤ 1 :=
        pow_le_one₀ (by positivity)
          ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp0.le).trans
            (by norm_num))
      have hc39_le : 5 * C * (Real.sqrt d) ^ p * ((1 / 2 : ℝ) ^ p) ^ (k.1 + 1) ≤
          5 * C * (Real.sqrt d) ^ p :=
        (mul_le_mul_of_nonneg_left hpow_le1 (by positivity)).trans_eq (mul_one _)
      exact (hdiff.trans hc39_le).trans (le_max_right _ _)
    · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity

private def assembleReplicatedWeights {d l r L K_tilde M : ℕ} (hM : 0 < M)
    (e : Fin M ≃ MultiscaleTpl d l) (wTpl : MultiscaleTpl d l → ParallelDNNWeights 1 d r L)
    (αTpl : MultiscaleTpl d l → ℝ) : ParallelDNNWeights K_tilde d r L :=
  toLp 2 fun idx ↦
    match idx with
    | .input k i t =>
      if k.1 < M ^ 3 then wTpl (e ⟨k.1 % M, Nat.mod_lt _ hM⟩) (.input 0 i t) else 0
    | .hidden l' k i t =>
      if k.1 < M ^ 3 then wTpl (e ⟨k.1 % M, Nat.mod_lt _ hM⟩) (.hidden l' 0 i t) else 0
    | .outer k =>
      if k.1 < M ^ 3 then αTpl (e ⟨k.1 % M, Nat.mod_lt _ hM⟩) / ((M : ℝ) ^ 2) else 0

private lemma fin_M_cube_sum_eq {M K_tilde : ℕ} (hM : 0 < M) (hK : M ^ 3 ≤ K_tilde)
    (g : Fin K_tilde → ℝ) (hg : ∀ k : Fin K_tilde, M ^ 3 ≤ k.1 → g k = 0) :
    ∑ k : Fin K_tilde, g k =
      ∑ q : Fin (M ^ 2), ∑ r : Fin M,
        g ⟨q.1 * M + r.1, by
          have hq : q.1 + 1 ≤ M ^ 2 := Nat.succ_le_of_lt q.2
          have : q.1 * M + r.1 < M ^ 2 * M := by nlinarith [r.2]
          exact lt_of_lt_of_le (by simpa [pow_succ] using this) hK⟩ := by
  have hsplit : ∑ k : Fin K_tilde, g k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin K_tilde ↦ k.1 < M ^ 3), g k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K_tilde ↦ k.1 < M ^ 3),
      Finset.sum_eq_zero fun k hk ↦ hg k (not_lt.mp (Finset.mem_filter.mp hk).2), add_zero]
  rw [hsplit]; symm
  let fProd : Fin (M ^ 2) × Fin M → ℝ := fun p ↦
    g ⟨p.1.1 * M + p.2.1, by
      have hq : p.1.1 + 1 ≤ M ^ 2 := Nat.succ_le_of_lt p.1.2
      have : p.1.1 * M + p.2.1 < M ^ 2 * M := by nlinarith [p.2.2]
      exact lt_of_lt_of_le (by simpa [pow_succ] using this) hK⟩
  change ∑ q : Fin (M ^ 2), ∑ r : Fin M, fProd (q, r) = _
  rw [← Fintype.sum_prod_type fProd]
  refine Finset.sum_bij (fun (p : Fin (M ^ 2) × Fin M) _ ↦ ⟨p.1.1 * M + p.2.1, by
      have hq : p.1.1 + 1 ≤ M ^ 2 := Nat.succ_le_of_lt p.1.2
      have : p.1.1 * M + p.2.1 < M ^ 2 * M := by nlinarith [p.2.2]
      exact lt_of_lt_of_le (by simpa [pow_succ] using this) hK⟩)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hq : p.1.1 + 1 ≤ M ^ 2 := Nat.succ_le_of_lt p.1.2
      have : p.1.1 * M + p.2.1 < M ^ 2 * M := by nlinarith [p.2.2]
      simpa [pow_succ] using this⟩)
    (fun p₁ _ p₂ _ heq ↦ by
      have hval : p₁.1.1 * M + p₁.2.1 = p₂.1.1 * M + p₂.2.1 := congrArg Fin.val heq
      have hq_eq : p₁.1.1 = p₂.1.1 := by
        rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | h | hgt
        · exfalso; have : p₁.1.1 + 1 ≤ p₂.1.1 := Nat.succ_le_of_lt hlt; nlinarith [p₁.2.2]
        · exact h
        · exfalso; have : p₂.1.1 + 1 ≤ p₁.1.1 := Nat.succ_le_of_lt hgt; nlinarith [p₂.2.2]
      exact Prod.ext (Fin.ext hq_eq) (Fin.ext (by nlinarith)))
    (fun k hk ↦ by
      have hk_lt : k.1 < M ^ 3 := (Finset.mem_filter.mp hk).2
      refine ⟨(⟨k.1 / M, Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using hk_lt)⟩,
        ⟨k.1 % M, Nat.mod_lt _ hM⟩), Finset.mem_univ _,
        Fin.ext (by simpa [mul_comm] using Nat.div_add_mod k.1 M)⟩)
    (fun _ _ ↦ rfl)

private def mscaleScaleSum {d l : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℕ → Fin d → ℝ)
    (g : MultiscaleTpl d l → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hk : k < l then
    ∑ μ₁ : Fin d → Fin (2 ^ (k + 1) + 1), ∑ μ₂ : Fin d → Fin (2 ^ k + 1),
      @ite ℝ (mscaleCell τ (k + 1) μ₁ ∩ mscaleCell τ k μ₂).Nonempty
        (Classical.propDecidable _)
        ((f (mscaleCenter τ (k + 1) μ₁) - f (mscaleCenter τ k μ₂)) * g (mkMscaleTpl k hk μ₁ μ₂) x)
        0
  else 0

private lemma repSum_eq_coarse_add_scales {d l : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℕ → Fin d → ℝ) (g : MultiscaleTpl d l → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ tpl : MultiscaleTpl d l, mscaleTplAlpha f τ tpl * g tpl x) =
      f 0 * g none x + ∑ k ∈ Finset.range l, mscaleScaleSum f τ g k x := by
  classical
  rw [Fintype.sum_option, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mscaleScaleSum, k.2, ↓reduceDIte]
  rw [Fintype.sum_prod_type]
  have hpow1 : 2 ^ (k.1 + 1) + 1 ≤ 2 ^ l + 1 :=
    Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt k.2)) 1
  have hpow2 : 2 ^ k.1 + 1 ≤ 2 ^ l + 1 :=
    Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt k.2)) 1
  let emb1 : (Fin d → Fin (2 ^ (k.1 + 1) + 1)) ↪ (Fin d → Fin (2 ^ l + 1)) :=
    ⟨fun μ₁ j ↦ ⟨(μ₁ j).1, lt_of_lt_of_le (μ₁ j).2 hpow1⟩, fun a b hab ↦
      funext fun j ↦ Fin.ext (by simpa using congrArg Fin.val (congrFun hab j))⟩
  let emb2 : (Fin d → Fin (2 ^ k.1 + 1)) ↪ (Fin d → Fin (2 ^ l + 1)) :=
    ⟨fun μ₂ j ↦ ⟨(μ₂ j).1, lt_of_lt_of_le (μ₂ j).2 hpow2⟩, fun a b hab ↦
      funext fun j ↦ Fin.ext (by simpa using congrArg Fin.val (congrFun hab j))⟩
  symm
  calc ∑ μ₁ : Fin d → Fin (2 ^ (k.1 + 1) + 1), ∑ μ₂ : Fin d → Fin (2 ^ k.1 + 1), _ =
        ∑ m₁ ∈ Finset.univ.map emb1, ∑ m₂ ∈ Finset.univ.map emb2,
          mscaleTplAlpha f τ (some (k, m₁, m₂)) * g (some (k, m₁, m₂)) x := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
        have hv : mscaleValidIdx k (emb1 μ₁) (emb2 μ₂) := ⟨fun j ↦ (μ₁ j).2, fun j ↦ (μ₂ j).2⟩
        simp only [mscaleTplAlpha, hv, ↓reduceDIte]
        by_cases hne : (mscaleCell τ (k.1 + 1) μ₁ ∩ mscaleCell τ k.1 μ₂).Nonempty
        · have hne' : (mscaleCell τ (k.1 + 1) (fun j ↦ ⟨(emb1 μ₁ j).1, hv.1 j⟩) ∩
              mscaleCell τ k.1 (fun j ↦ ⟨(emb2 μ₂ j).1, hv.2 j⟩)).Nonempty := hne
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h,
            ite_eq_left_iff.mpr fun h ↦ absurd hne' h]; rfl
        · have hne' : ¬ (mscaleCell τ (k.1 + 1) (fun j ↦ ⟨(emb1 μ₁ j).1, hv.1 j⟩) ∩
              mscaleCell τ k.1 (fun j ↦ ⟨(emb2 μ₂ j).1, hv.2 j⟩)).Nonempty := hne
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne', zero_mul]
    _ = ∑ m₁ : Fin d → Fin (2 ^ l + 1), ∑ m₂ : Fin d → Fin (2 ^ l + 1),
          mscaleTplAlpha f τ (some (k, m₁, m₂)) * g (some (k, m₁, m₂)) x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun m₁ _ hm₁_not ↦ ?_).trans
          (Finset.sum_congr rfl fun m₁ _ ↦ ?_)
        · refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
          have hnot_v : ¬ mscaleValidIdx k m₁ m₂ := by
            rintro ⟨hv1, _⟩; apply hm₁_not
            exact Finset.mem_map.mpr ⟨fun j ↦ ⟨(m₁ j).1, hv1 j⟩, Finset.mem_univ _, rfl⟩
          simp [mscaleTplAlpha, hnot_v]
        · refine Finset.sum_subset (Finset.subset_univ _) fun m₂ _ hm₂_not ↦ ?_
          have hnot_v : ¬ mscaleValidIdx k m₁ m₂ := by
            rintro ⟨_, hv2⟩; apply hm₂_not
            exact Finset.mem_map.mpr ⟨fun j ↦ ⟨(m₂ j).1, hv2 j⟩, Finset.mem_univ _, rfl⟩
          simp [mscaleTplAlpha, hnot_v]

private lemma mscale_single_rep_pointwise {d l : ℕ} {p C δ c33 c34 ns : ℝ}
    (hp0 : 0 < p) (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C)
    (hc33 : 0 < c33) (hc34 : 0 < c34) (hns_pos : 0 < ns) (hl : 1 ≤ l)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hc33_δ : c33 * δ ≤ 1 / (2 : ℝ) ^ l) (hc34_δ : 1 / (2 : ℝ) ^ l ≤ c34 * δ)
    (hpow_ns : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ ns)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPCSmooth p C f)
    {τ : ℕ → Fin d → ℝ} (hτ_mem : ∀ k, ∀ j : Fin d, τ k j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k))
    (g : MultiscaleTpl d l → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_Icc : ∀ tpl x, g tpl x ∈ Icc (0 : ℝ) 1)
    (hg_in : ∀ tpl {x}, x ∈ EuclideanSpace.unitCube d →
      (∀ j : Fin d, x j ∈ Icc (mscaleTplU τ tpl j + δ) (mscaleTplV τ tpl j - δ)) →
      1 - 1 / ns ≤ g tpl x)
    (hg_out : ∀ tpl {x}, x ∈ EuclideanSpace.unitCube d →
      (∃ j : Fin d, x j ∉ Icc (mscaleTplU τ tpl j - δ) (mscaleTplV τ tpl j + δ)) →
      g tpl x ≤ 1 / ns) :
    let c39 := 5 * C * (Real.sqrt d) ^ p
    let c45 := (2 / c33 + 3) ^ (2 * d)
    let E := (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / ns
    let R := fun x ↦ ∑ tpl : MultiscaleTpl d l, mscaleTplAlpha f τ tpl * g tpl x
    (∀ x ∈ EuclideanSpace.unitCube d,
      |R x| ≤ (|f 0| + 1 + 4 * c39 * c45 + 4 * c39) * (1 + E)) ∧
    (∀ x ∈ EuclideanSpace.unitCube d,
      (R x - f x) ^ 2 ≤
        2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
          4 * (|f 0| + 1) ^ 2 * (1 / ns) ^ 2 +
          16 * c39 ^ 2 * (l : ℝ) * E ^ 2 +
          ∑ k ∈ Finset.range l,
            4 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
              (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x) := by
  classical
  intro c39 c45 E R
  set B0 : ℝ := |f 0| + 1
  have hB0_pos : 0 < B0 := by positivity
  have hc39_nonneg : 0 ≤ c39 := by positivity
  have hc45_nonneg : 0 ≤ c45 := by positivity
  have hE_nonneg : 0 ≤ E := div_nonneg (Nat.cast_nonneg _) hns_pos.le
  have hE_le1 : E ≤ 1 := (div_le_one hns_pos).mpr hpow_ns
  have hδ_scale (k : ℕ) (hk : k ≤ l) : δ ≤ (1 / c33) * (1 / (2 : ℝ) ^ k) := by
    have hpow_le : 1 / (2 : ℝ) ^ l ≤ 1 / (2 : ℝ) ^ k :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
    have h1 : δ ≤ (1 / c33) * (1 / (2 : ℝ) ^ l) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc33, mul_comm]; exact hc33_δ
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hcard_prod_le (k : ℕ) (hk : k < l) :
      (Fintype.card ((Fin d → Fin (2 ^ (k + 1) + 1)) × (Fin d → Fin (2 ^ k + 1))) : ℝ) ≤
        (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) := by
    have hk1 : 2 ^ (k + 1) + 1 ≤ 2 ^ l + 1 :=
      Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk)) 1
    have hk0 : 2 ^ k + 1 ≤ 2 ^ l + 1 :=
      Nat.add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hk)) 1
    have hnat : Fintype.card ((Fin d → Fin (2 ^ (k + 1) + 1)) × (Fin d → Fin (2 ^ k + 1))) ≤
        (2 ^ l + 1) ^ (2 * d) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      calc (2 ^ (k + 1) + 1) ^ d * (2 ^ k + 1) ^ d ≤ (2 ^ l + 1) ^ d * (2 ^ l + 1) ^ d :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hk1 d) (Nat.pow_le_pow_left hk0 d)
        _ = (2 ^ l + 1) ^ (2 * d) := by rw [mul_comm 2 d, pow_mul, sq]
    exact_mod_cast hnat
  have hscale_abs_le (k : ℕ) (hk : k < l) {x : EuclideanSpace ℝ (Fin d)}
      (hx : x ∈ EuclideanSpace.unitCube d) :
      |mscaleScaleSum f τ g k x| ≤ c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + E) := by
    simp only [mscaleScaleSum, hk, ↓reduceDIte]
    let P := Fin d → Fin (2 ^ (k + 1) + 1)
    let Q := Fin d → Fin (2 ^ k + 1)
    let term : P × Q → ℝ := fun q ↦
      if (mscaleCell τ (k + 1) q.1 ∩ mscaleCell τ k q.2).Nonempty then
        (f (mscaleCenter τ (k + 1) q.1) - f (mscaleCenter τ k q.2)) *
          g (mkMscaleTpl k hk q.1 q.2) x
      else 0
    rw [← Fintype.sum_prod_type term]
    let nearPred (q : P × Q) : Prop :=
      (mscaleCell τ k q.2).Nonempty ∧
      (∀ j : Fin d, x j ∈ Icc (mscaleLo τ (k + 1) q.1 j - δ) (mscaleHi τ (k + 1) q.1 j + δ)) ∧
      (∀ j : Fin d, x j ∈ Icc (mscaleLo τ k q.2 j - δ) (mscaleHi τ k q.2 j + δ))
    let S_near := Finset.univ.filter nearPred
    let S_far := Finset.univ.filter fun q : P × Q ↦ ¬ nearPred q
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ nearPred]
    have hcard_near : (S_near.card : ℝ) ≤ c45 := by
      let S1 := Finset.univ.filter fun μ₁ : P ↦
        ∀ j : Fin d, x j ∈ Icc (dyadicCellLo (k + 1) (τ (k + 1)) μ₁ j - δ)
          (dyadicCellHi (k + 1) (τ (k + 1)) μ₁ j + δ)
      let S2 := Finset.univ.filter fun μ₂ : Q ↦
        (mscaleCell τ k μ₂).Nonempty ∧
          ∀ j : Fin d, x j ∈ Icc (mscaleLo τ k μ₂ j - δ) (mscaleHi τ k μ₂ j + δ)
      have hsub : S_near ⊆ S1 ×ˢ S2 := fun q hq ↦ by
        obtain ⟨hne2, h1, h2⟩ := (Finset.mem_filter.mp hq).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2, h2⟩⟩
      calc (S_near.card : ℝ) ≤ ((S1 ×ˢ S2).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = (S1.card : ℝ) * (S2.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (2 / c33 + 3) ^ d * (2 / c33 + 3) ^ d :=
          mul_le_mul (card_enlarged_dyadicCell_le (τ (k + 1)) hc33 (hδ_scale (k + 1) hk) x)
            (card_enlarged_mscaleCell_le τ hc33 (hδ_scale k hk.le) x)
            (Nat.cast_nonneg _) (by positivity)
        _ = c45 := by dsimp [c45]; rw [mul_comm 2 d, pow_mul, sq]
    have hcard_far : (S_far.card : ℝ) ≤ (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_univ S_far)).trans (hcard_prod_le k hk)
    let B_k := c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1)
    have hBk_nonneg : 0 ≤ B_k := by positivity
    have hsum_near : |∑ q ∈ S_near, term q| ≤ (S_near.card : ℝ) * B_k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ B_k) fun q _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
      dsimp [term]; split_ifs with hinter
      · rw [abs_mul, abs_of_nonneg (hg_Icc _ x).1]
        exact (mul_le_mul (abs_diff_mscaleCenter_le_of_inter hp0 hp_hi hC hf hinter)
          (hg_Icc _ x).2 (hg_Icc _ x).1 hBk_nonneg).trans_eq (mul_one _)
      · rw [abs_zero]; exact hBk_nonneg
    have hsum_far : |∑ q ∈ S_far, term q| ≤ (S_far.card : ℝ) * (B_k / ns) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ B_k / ns) fun q hq ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
      have hnot_near : ¬ nearPred q := (Finset.mem_filter.mp hq).2
      dsimp [term]; split_ifs with hinter
      · have hne2 : (mscaleCell τ k q.2).Nonempty := ⟨hinter.some, hinter.some_mem.2⟩
        have hout : ∃ j : Fin d, x j ∉ Icc (mscaleTplU τ (mkMscaleTpl k hk q.1 q.2) j - δ)
            (mscaleTplV τ (mkMscaleTpl k hk q.1 q.2) j + δ) := by
          by_contra hall; push Not at hall; apply hnot_near
          refine ⟨hne2, fun j ↦ ?_, fun j ↦ ?_⟩
          · obtain ⟨hlo, hhi⟩ := hall j; rw [mscaleTplU_mk] at hlo; rw [mscaleTplV_mk] at hhi
            exact ⟨by linarith [le_max_left (mscaleLo τ (k + 1) q.1 j) (mscaleLo τ k q.2 j)],
              by linarith [min_le_left (mscaleHi τ (k + 1) q.1 j) (mscaleHi τ k q.2 j)]⟩
          · obtain ⟨hlo, hhi⟩ := hall j; rw [mscaleTplU_mk] at hlo; rw [mscaleTplV_mk] at hhi
            exact ⟨by linarith [le_max_right (mscaleLo τ (k + 1) q.1 j) (mscaleLo τ k q.2 j)],
              by linarith [min_le_right (mscaleHi τ (k + 1) q.1 j) (mscaleHi τ k q.2 j)]⟩
        rw [abs_mul, abs_of_nonneg (hg_Icc _ x).1]
        exact (mul_le_mul (abs_diff_mscaleCenter_le_of_inter hp0 hp_hi hC hf hinter)
          (hg_out _ hx hout) (hg_Icc _ x).1 hBk_nonneg).trans_eq
            (div_eq_mul_one_div _ _).symm
      · rw [abs_zero]; exact div_nonneg hBk_nonneg hns_pos.le
    calc |(∑ q ∈ S_near, term q) + (∑ q ∈ S_far, term q)| ≤
          |∑ q ∈ S_near, term q| + |∑ q ∈ S_far, term q| := abs_add_le _ _
      _ ≤ c45 * B_k + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) * (B_k / ns) :=
        add_le_add (hsum_near.trans (mul_le_mul_of_nonneg_right hcard_near hBk_nonneg))
          (hsum_far.trans (mul_le_mul_of_nonneg_right hcard_far (div_nonneg hBk_nonneg hns_pos.le)))
      _ = B_k * (c45 + E) := by dsimp [E]; ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [R]; rw [repSum_eq_coarse_add_scales]
    have hf0_le : |f 0 * g none x| ≤ B0 := by
      rw [abs_mul, abs_of_nonneg (hg_Icc none x).1]
      exact (mul_le_mul (by dsimp [B0]; linarith : |f 0| ≤ B0) (hg_Icc none x).2
        (hg_Icc none x).1 hB0_pos.le).trans_eq (mul_one _)
    have hsum_scales : |∑ k ∈ Finset.range l, mscaleScaleSum f τ g k x| ≤ 4 * c39 * (c45 + E) :=
      calc |∑ k ∈ Finset.range l, mscaleScaleSum f τ g k x| ≤
            ∑ k ∈ Finset.range l, |mscaleScaleSum f τ g k x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range l, c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + E) :=
            Finset.sum_le_sum fun k hk ↦ hscale_abs_le k (Finset.mem_range.mp hk) hx
        _ = c39 * (c45 + E) * ∑ k ∈ Finset.range l, ((1 / 2 : ℝ) ^ p) ^ (k + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ c39 * (c45 + E) * 4 :=
            mul_le_mul_of_nonneg_left (sum_rpow_half_le hp_lo l) (by positivity)
        _ = 4 * c39 * (c45 + E) := by ring
    calc |f 0 * g none x + ∑ k ∈ Finset.range l, mscaleScaleSum f τ g k x| ≤
          |f 0 * g none x| + |∑ k ∈ Finset.range l, mscaleScaleSum f τ g k x| := abs_add_le _ _
      _ ≤ B0 + 4 * c39 * (c45 + E) := add_le_add hf0_le hsum_scales
      _ ≤ (B0 + 4 * c39 * c45 + 4 * c39) * (1 + E) := by
          linarith [mul_nonneg (show 0 ≤ B0 + 4 * c39 * c45 by positivity) hE_nonneg]
  · let cellIdx (k : ℕ) : Fin d → Fin (2 ^ k + 1) :=
      (exists_unique_mem_mscaleCell hτ_mem k hx).choose
    have hcell_mem (k : ℕ) : x ∈ mscaleCell τ k (cellIdx k) :=
      (exists_unique_mem_mscaleCell hτ_mem k hx).choose_spec.1
    have hcell_uniq (k : ℕ) {m : Fin d → Fin (2 ^ k + 1)} (hm : x ∈ mscaleCell τ k m) :
        m = cellIdx k := (exists_unique_mem_mscaleCell hτ_mem k hx).choose_spec.2 m hm
    let z_l := mscaleCenter τ l (cellIdx l)
    have htele : f z_l = f 0 + ∑ k ∈ Finset.range l,
        (f (mscaleCenter τ (k + 1) (cellIdx (k + 1))) - f (mscaleCenter τ k (cellIdx k))) := by
      have hsum_range := Finset.sum_range_sub (fun k ↦ f (mscaleCenter τ k (cellIdx k))) l
      have hf0_eq : f (mscaleCenter τ 0 (cellIdx 0)) = f 0 := rfl
      linarith
    have hdist_l : ‖x - z_l‖ ≤ Real.sqrt d * c34 * δ := by
      have hzl_mem : x ∈ dyadicHalfOpenCell l (τ l) (cellIdx l) :=
        mem_dyadicHalfOpenCell_of_mem_mscaleCell hl (hcell_mem l)
      rw [mem_dyadicHalfOpenCell_iff] at hzl_mem
      have hd_l : ‖x - dyadicCellCenter l (τ l) (cellIdx l)‖ ≤ Real.sqrt d / (2 : ℝ) ^ l :=
        norm_sub_dyadicCellCenter_le l (τ l) (cellIdx l)
          fun j ↦ ⟨(hzl_mem j).1, (hzl_mem j).2.le⟩
      have hz_eq : z_l = dyadicCellCenter l (τ l) (cellIdx l) :=
        mscaleCenter_of_pos τ hl (cellIdx l)
      rw [hz_eq]
      calc ‖x - dyadicCellCenter l (τ l) (cellIdx l)‖ ≤ Real.sqrt d * (1 / (2 : ℝ) ^ l) := by
            simpa [div_eq_mul_inv, one_div] using hd_l
        _ ≤ Real.sqrt d * (c34 * δ) := mul_le_mul_of_nonneg_left hc34_δ (Real.sqrt_nonneg d)
        _ = Real.sqrt d * c34 * δ := by ring
    have hbias_sq : (f z_l - f x) ^ 2 ≤
        C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) := by
      have hhold := (isPCSmooth_iff_holder_of_le_one hp0 hp_hi).mp hf z_l x
      rw [norm_sub_rev] at hhold
      have hle : |f z_l - f x| ≤ C * (Real.sqrt d * c34 * δ) ^ p :=
        hhold.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hdist_l hp0.le) hC.le)
      have hsq := sq_le_sq.mpr (hle.trans_eq (abs_of_nonneg (by positivity)).symm)
      rw [mul_pow, rpow_sq_eq (by positivity), Real.mul_rpow (by positivity) hδ0.le,
        Real.mul_rpow (Real.sqrt_nonneg d) hc34.le, mul_assoc] at hsq
      linarith
    have hcoarse_sq : (f 0 * g none x - f 0) ^ 2 ≤ B0 ^ 2 * (1 / ns) ^ 2 := by
      have hin : ∀ j : Fin d,
          x j ∈ Icc (mscaleTplU τ (none : MultiscaleTpl d l) j + δ)
            (mscaleTplV τ (none : MultiscaleTpl d l) j - δ) :=
        fun j ↦ by
          obtain ⟨hx0, hx1⟩ := hx j
          change x j ∈ Icc (-1 + δ) (2 - δ); exact ⟨by linarith, by linarith⟩
      have hsub_ge := hg_in (none : MultiscaleTpl d l) hx hin
      have hsub_le := (hg_Icc (none : MultiscaleTpl d l) x).2
      have habs : |f 0 * g none x - f 0| ≤ B0 / ns := by
        rw [show f 0 * g none x - f 0 = f 0 * (g none x - 1) by ring, abs_mul]
        exact (mul_le_mul (by dsimp [B0]; linarith : |f 0| ≤ B0)
          (abs_le.mpr ⟨by linarith, by linarith [div_nonneg zero_le_one hns_pos.le]⟩)
          (abs_nonneg _) hB0_pos.le).trans_eq (div_eq_mul_one_div _ _).symm
      have hsq := sq_le_sq.mpr
        (habs.trans_eq (abs_of_nonneg (div_nonneg hB0_pos.le hns_pos.le)).symm)
      linarith [show (B0 / ns) ^ 2 = B0 ^ 2 * (1 / ns) ^ 2 by ring]
    let Δ (k : ℕ) : ℝ := mscaleScaleSum f τ g k x -
      (f (mscaleCenter τ (k + 1) (cellIdx (k + 1))) - f (mscaleCenter τ k (cellIdx k)))
    have hΔ_sq (k : ℕ) (hk : k < l) :
        (Δ k) ^ 2 ≤ c39 ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) * E ^ 2 +
          c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
            (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
      have hrpow2 : (((1 / 2 : ℝ) ^ p) ^ (k + 1)) ^ 2 = ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) := by
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, rpow_sq_eq (by norm_num)]
      by_cases hbp : x ∈ mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k
      · have hind_one : (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 := Set.indicator_of_mem hbp _
        rw [hind_one, mul_one]
        have h1 := hscale_abs_le k hk hx
        have h2 : |f (mscaleCenter τ (k + 1) (cellIdx (k + 1))) -
            f (mscaleCenter τ k (cellIdx k))| ≤ c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) :=
          abs_diff_mscaleCenter_le_of_inter hp0 hp_hi hC hf ⟨x, hcell_mem (k + 1), hcell_mem k⟩
        have hΔ_abs : |Δ k| ≤ c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + 2) := by
          have htri := abs_sub (mscaleScaleSum f τ g k x)
            (f (mscaleCenter τ (k + 1) (cellIdx (k + 1))) - f (mscaleCenter τ k (cellIdx k)))
          have hE1 : c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + E) +
              c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) ≤
              c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + 2) := by
            calc c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + E) +
                  c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1)
                = c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + E + 1) := by ring
              _ ≤ c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hsq := sq_le_sq.mpr (hΔ_abs.trans_eq (abs_of_nonneg (by positivity)).symm)
        have hsq_eq : (c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * (c45 + 2)) ^ 2 =
            c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) := by
          rw [mul_pow, mul_pow, hrpow2]; ring
        linarith [show 0 ≤ c39 ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) * E ^ 2 by positivity]
      · have hind_zero : (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := Set.indicator_of_notMem hbp _
        rw [hind_zero, mul_zero, add_zero]
        rw [Set.mem_union, not_or] at hbp
        have hnb : |Δ k| ≤ c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * E := by
          simp only [Δ, mscaleScaleSum, hk, ↓reduceDIte]
          let P := Fin d → Fin (2 ^ (k + 1) + 1)
          let Q := Fin d → Fin (2 ^ k + 1)
          let pStar : P × Q := (cellIdx (k + 1), cellIdx k)
          have hpStar_inter : x ∈ mscaleCell τ (k + 1) pStar.1 ∩ mscaleCell τ k pStar.2 :=
            ⟨hcell_mem (k + 1), hcell_mem k⟩
          let term : P × Q → ℝ := fun q ↦
            if (mscaleCell τ (k + 1) q.1 ∩ mscaleCell τ k q.2).Nonempty then
              (f (mscaleCenter τ (k + 1) q.1) - f (mscaleCenter τ k q.2)) *
                g (mkMscaleTpl k hk q.1 q.2) x
            else 0
          rw [← Fintype.sum_prod_type term, ← Finset.add_sum_erase Finset.univ term
            (Finset.mem_univ pStar)]
          let B_k := c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1)
          have hBk_nonneg : 0 ≤ B_k := by positivity
          have hterm_star : |term pStar -
              (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2))| ≤ B_k / ns := by
            have hne_star : (mscaleCell τ (k + 1) pStar.1 ∩ mscaleCell τ k pStar.2).Nonempty :=
              ⟨x, hpStar_inter⟩
            dsimp [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne_star h]
            have hin : ∀ j : Fin d,
                x j ∈ Icc (mscaleTplU τ (mkMscaleTpl k hk pStar.1 pStar.2) j + δ)
                  (mscaleTplV τ (mkMscaleTpl k hk pStar.1 pStar.2) j - δ) := by
              have hio :=
                (inner_or_outer_mscale_inter ⟨x, hpStar_inter.2⟩ hbp.1 hbp.2).1 hpStar_inter
              intro j; rw [mscaleTplU_mk, mscaleTplV_mk]; exact hio j
            have hsub_ge := hg_in (mkMscaleTpl k hk pStar.1 pStar.2) hx hin
            have hsub_le := (hg_Icc (mkMscaleTpl k hk pStar.1 pStar.2) x).2
            rw [show (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2)) *
                g (mkMscaleTpl k hk pStar.1 pStar.2) x -
                (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2)) =
                (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2)) *
                  (g (mkMscaleTpl k hk pStar.1 pStar.2) x - 1) by ring, abs_mul]
            exact (mul_le_mul (abs_diff_mscaleCenter_le_of_inter hp0 hp_hi hC hf hne_star)
              (abs_le.mpr ⟨by linarith, by linarith [div_nonneg zero_le_one hns_pos.le]⟩)
              (abs_nonneg _) hBk_nonneg).trans_eq (div_eq_mul_one_div _ _).symm
          have hrest : |∑ q ∈ Finset.univ.erase pStar, term q| ≤
              ((Finset.univ.erase pStar).card : ℝ) * (B_k / ns) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum (g := fun _ ↦ B_k / ns) fun q hq ↦ ?_).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul]))
            have hq_ne : q ≠ pStar := (Finset.mem_erase.mp hq).1
            dsimp [term]; split_ifs with hinter
            · have hx_not : x ∉ mscaleCell τ (k + 1) q.1 ∩ mscaleCell τ k q.2 := by
                rintro ⟨hx_q1, hx_q2⟩
                exact hq_ne (Prod.ext (hcell_uniq (k + 1) hx_q1) (hcell_uniq k hx_q2))
              have hne2 : (mscaleCell τ k q.2).Nonempty := ⟨hinter.some, hinter.some_mem.2⟩
              have hout : ∃ j : Fin d, x j ∉ Icc (mscaleTplU τ (mkMscaleTpl k hk q.1 q.2) j - δ)
                  (mscaleTplV τ (mkMscaleTpl k hk q.1 q.2) j + δ) := by
                obtain ⟨j, hj⟩ := (inner_or_outer_mscale_inter hne2 hbp.1 hbp.2).2 hx_not
                exact ⟨j, by rw [mscaleTplU_mk, mscaleTplV_mk]; exact hj⟩
              rw [abs_mul, abs_of_nonneg (hg_Icc _ x).1]
              exact (mul_le_mul (abs_diff_mscaleCenter_le_of_inter hp0 hp_hi hC hf hinter)
                (hg_out _ hx hout) (hg_Icc _ x).1 hBk_nonneg).trans_eq
                  (div_eq_mul_one_div _ _).symm
            · rw [abs_zero]; exact div_nonneg hBk_nonneg hns_pos.le
          have hcard_one : ((Finset.univ.erase pStar).card : ℝ) + 1 ≤
              (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) := by
            have h1 : (Finset.univ.erase pStar).card + 1 = Fintype.card (P × Q) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ pStar), Finset.card_univ]
              exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨pStar⟩)
            have h1' : ((Finset.univ.erase pStar).card : ℝ) + 1 = (Fintype.card (P × Q) : ℝ) := by
              exact_mod_cast h1
            exact h1'.trans_le (hcard_prod_le k hk)
          calc |(term pStar + ∑ q ∈ Finset.univ.erase pStar, term q) -
                  (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2))| =
                |(term pStar -
                    (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2))) +
                  ∑ q ∈ Finset.univ.erase pStar, term q| := by ring_nf
            _ ≤ |term pStar - (f (mscaleCenter τ (k + 1) pStar.1) - f (mscaleCenter τ k pStar.2))| +
                |∑ q ∈ Finset.univ.erase pStar, term q| := abs_add_le _ _
            _ ≤ B_k / ns + ((Finset.univ.erase pStar).card : ℝ) * (B_k / ns) :=
              add_le_add hterm_star hrest
            _ = (((Finset.univ.erase pStar).card : ℝ) + 1) * (B_k / ns) := by ring
            _ ≤ (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) * (B_k / ns) :=
              mul_le_mul_of_nonneg_right hcard_one (div_nonneg hBk_nonneg hns_pos.le)
            _ = B_k * E := by dsimp [E]; ring
        have hsq := sq_le_sq.mpr (hnb.trans_eq (abs_of_nonneg (by positivity)).symm)
        have hsq_eq : (c39 * ((1 / 2 : ℝ) ^ p) ^ (k + 1) * E) ^ 2 =
            c39 ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) * E ^ 2 := by
          rw [mul_pow, mul_pow, hrpow2]
        linarith
    have hsum_Δ_sq : (∑ k ∈ Finset.range l, Δ k) ^ 2 ≤ (l : ℝ) * ∑ k ∈ Finset.range l, (Δ k) ^ 2 :=
      by simpa using sum_sq_finset_le (Finset.range l) Δ
    have hsum_bound : ∑ k ∈ Finset.range l, (Δ k) ^ 2 ≤ 4 * c39 ^ 2 * E ^ 2 +
        ∑ k ∈ Finset.range l, c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
          (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
      calc ∑ k ∈ Finset.range l, (Δ k) ^ 2 ≤
            ∑ k ∈ Finset.range l, (c39 ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) * E ^ 2 +
              c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
                (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x) :=
              Finset.sum_le_sum fun k hk ↦ hΔ_sq k (Finset.mem_range.mp hk)
        _ = (c39 ^ 2 * E ^ 2) * (∑ k ∈ Finset.range l, ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1)) +
            ∑ k ∈ Finset.range l, c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
              (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (c39 ^ 2 * E ^ 2) * 4 + _ := by
              gcongr; exact sum_rpow_half_le (by linarith : 1 / 2 ≤ 2 * p) l
        _ = 4 * c39 ^ 2 * E ^ 2 + _ := by ring
    have hmul_sum : (l : ℝ) * ∑ k ∈ Finset.range l, (Δ k) ^ 2 ≤
        (l : ℝ) * (4 * c39 ^ 2 * E ^ 2) + ∑ k ∈ Finset.range l,
          (l : ℝ) * (c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
            (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x) := by
      have hm := mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg l)
      rw [mul_add] at hm
      exact hm.trans_eq (congrArg _ (Finset.mul_sum _ _ _))
    have h2ab (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hsplit_rep : R x - f z_l = (f 0 * g none x - f 0) + ∑ k ∈ Finset.range l, Δ k := by
      dsimp [R]; rw [repSum_eq_coarse_add_scales, htele, add_sub_add_comm, ← Finset.sum_sub_distrib]
    have hR_zl : (R x - f z_l) ^ 2 ≤ 2 * B0 ^ 2 * (1 / ns) ^ 2 + 8 * c39 ^ 2 * (l : ℝ) * E ^ 2 +
        ∑ k ∈ Finset.range l, 2 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 *
          ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
            (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
      calc (R x - f z_l) ^ 2 ≤
            2 * (f 0 * g none x - f 0) ^ 2 + 2 * (∑ k ∈ Finset.range l, Δ k) ^ 2 := by
              rw [hsplit_rep]; exact h2ab _ _
        _ ≤ 2 * (B0 ^ 2 * (1 / ns) ^ 2) + 2 * ((l : ℝ) * (4 * c39 ^ 2 * E ^ 2) +
            ∑ k ∈ Finset.range l, (l : ℝ) * (c39 ^ 2 * (c45 + 2) ^ 2 *
              ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
                (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x)) :=
            add_le_add (mul_le_mul_of_nonneg_left hcoarse_sq zero_le_two)
              (mul_le_mul_of_nonneg_left (hsum_Δ_sq.trans hmul_sum) zero_le_two)
        _ = 2 * B0 ^ 2 * (1 / ns) ^ 2 + 8 * c39 ^ 2 * (l : ℝ) * E ^ 2 +
            ∑ k ∈ Finset.range l, 2 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 *
              ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
                (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
            rw [mul_add, Finset.mul_sum]
            have h1 : 2 * (B0 ^ 2 * (1 / ns) ^ 2) + 2 * ((l : ℝ) * (4 * c39 ^ 2 * E ^ 2)) =
                2 * B0 ^ 2 * (1 / ns) ^ 2 + 8 * c39 ^ 2 * (l : ℝ) * E ^ 2 := by ring
            rw [← add_assoc, h1]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsplit_fx : (R x - f x) ^ 2 ≤ 2 * (f z_l - f x) ^ 2 + 2 * (R x - f z_l) ^ 2 := by
      rw [show R x - f x = (f z_l - f x) + (R x - f z_l) by ring]; exact h2ab _ _
    calc (R x - f x) ^ 2 ≤ 2 * (f z_l - f x) ^ 2 + 2 * (R x - f z_l) ^ 2 := hsplit_fx
      _ ≤ 2 * (C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p)) +
          2 * (2 * B0 ^ 2 * (1 / ns) ^ 2 + 8 * c39 ^ 2 * (l : ℝ) * E ^ 2 +
            ∑ k ∈ Finset.range l, 2 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 *
              ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
                (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x) :=
          add_le_add (mul_le_mul_of_nonneg_left hbias_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hR_zl zero_le_two)
      _ = 2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
          4 * B0 ^ 2 * (1 / ns) ^ 2 + 16 * c39 ^ 2 * (l : ℝ) * E ^ 2 +
          ∑ k ∈ Finset.range l, 4 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 *
            ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
              (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
          rw [mul_add, mul_add, Finset.mul_sum, ← add_assoc]
          exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)

private lemma mscale_net_integral_bound {d l : ℕ} {p C δ c33 c34 ns : ℝ}
    (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C) (hc33 : 0 < c33) (hc34 : 0 < c34)
    (hns_pos : 0 < ns) (hns_ge1 : 1 ≤ ns) (hl : 1 ≤ l) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hpow_ns : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ ns)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPCSmooth p C f)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (hsupp : P_X.support ⊆ EuclideanSpace.unitCube d)
    {τ : ℕ → Fin d → ℝ}
    (hτ_meas : ∀ k, P_X.real (dyadicBorderSet k (τ k) δ) ≤ 6 * (d : ℝ) * (2 : ℝ) ^ k * δ)
    (netSum : EuclideanSpace ℝ (Fin d) → ℝ) (hnet_cont : Continuous netSum)
    (hnet_dom : ∀ x ∈ EuclideanSpace.unitCube d,
      (netSum x - f x) ^ 2 ≤
        2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
          4 * (|f 0| + 1) ^ 2 * (1 / ns) ^ 2 +
          16 * (5 * C * (Real.sqrt d) ^ p) ^ 2 * (l : ℝ) *
            ((((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / ns) ^ 2 +
          ∑ k ∈ Finset.range l,
            4 * (l : ℝ) * (5 * C * (Real.sqrt d) ^ p) ^ 2 *
              ((2 / c33 + 3) ^ (2 * d) + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
              (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x) :
    let B0 : ℝ := |f 0| + 1
    let c39 : ℝ := 5 * C * (Real.sqrt d) ^ p
    let c45 : ℝ := (2 / c33 + 3) ^ (2 * d)
    let c35 : ℝ := 2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) + 4 * B0 ^ 2 +
      36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 + 16 * c39 ^ 2
    ∫ x, (netSum x - f x) ^ 2 ∂P_X ≤
      c35 * ((l : ℝ) ^ 2 * δ + δ ^ (2 * p) +
        (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / ns) := by
  intro B0 c39 c45 c35
  let E : ℝ := (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / ns
  have hE_nonneg : 0 ≤ E := div_nonneg (Nat.cast_nonneg _) hns_pos.le
  have hE_le1 : E ≤ 1 := (div_le_one hns_pos).mpr hpow_ns
  let borderPair (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k
  let constDom : ℝ :=
    2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
      4 * B0 ^ 2 * (1 / ns) ^ 2 + 16 * c39 ^ 2 * (l : ℝ) * E ^ 2
  let coeffBorder (k : ℕ) : ℝ :=
    4 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1)
  let domFn (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    constDom + ∑ k ∈ Finset.range l, coeffBorder k * (borderPair k).indicator 1 x
  have hcoeff_nonneg (k : ℕ) : 0 ≤ coeffBorder k := by dsimp [coeffBorder]; positivity
  let B_dom : ℝ := constDom + ∑ k ∈ Finset.range l, coeffBorder k
  have hlhs_cont : Continuous fun x ↦ (netSum x - f x) ^ 2 :=
    (hnet_cont.sub (hf.continuous_of_le_one hp_hi)).pow 2
  have hlhs_int : Integrable (fun x ↦ (netSum x - f x) ^ 2) P_X := by
    refine Integrable.of_bound hlhs_cont.aestronglyMeasurable B_dom ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    have hsum_le : domFn x ≤ B_dom := add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_right (hcoeff_nonneg k) (Set.indicator_apply_le' (fun _ ↦ le_rfl)
        (fun _ ↦ zero_le_one)))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hnet_dom x (hsupp hx)).trans hsum_le
  have hborderPair_meas (k : ℕ) : MeasurableSet (borderPair k) :=
    (measurableSet_mscaleBorder τ δ (k + 1)).union (measurableSet_mscaleBorder τ δ k)
  have hborder_int (k : ℕ) (_ : k ∈ Finset.range l) :
      Integrable (fun x ↦ coeffBorder k * (borderPair k).indicator 1 x) P_X :=
    ((integrable_const (1 : ℝ)).indicator (hborderPair_meas k)).const_mul (coeffBorder k)
  obtain ⟨hrhs_sum_int, hrhs_sum_eq⟩ :=
    integral_finset_sum_real P_X (Finset.range l)
      (fun k x ↦ coeffBorder k * (borderPair k).indicator 1 x) hborder_int
  have hdom_int : Integrable domFn P_X := (integrable_const constDom).add hrhs_sum_int
  have hint_mono : ∫ x, (netSum x - f x) ^ 2 ∂P_X ≤ ∫ x, domFn x ∂P_X := by
    refine integral_mono_ae hlhs_int hdom_int ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    exact hnet_dom x (hsupp hx)
  have hdom_eq : ∫ x, domFn x ∂P_X =
      constDom + ∑ k ∈ Finset.range l, coeffBorder k * P_X.real (borderPair k) := by
    change ∫ x, (constDom + ∑ k ∈ Finset.range l, coeffBorder k * (borderPair k).indicator 1 x)
      ∂P_X = _
    rw [integral_add (integrable_const constDom) hrhs_sum_int, integral_const, probReal_univ,
      one_smul, hrhs_sum_eq]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one (hborderPair_meas k)]
  have hborderPair_prob (k : ℕ) :
      P_X.real (borderPair k) ≤ 9 * (d : ℝ) * (2 : ℝ) ^ (k + 1) * δ := by
    calc P_X.real (borderPair k) ≤
          P_X.real (mscaleBorder τ δ (k + 1)) + P_X.real (mscaleBorder τ δ k) :=
            measureReal_union_le _ _
      _ ≤ 6 * (d : ℝ) * (2 : ℝ) ^ (k + 1) * δ + 6 * (d : ℝ) * (2 : ℝ) ^ k * δ :=
          add_le_add (measureReal_mscaleBorder_le P_X hsupp hδ0 hδ_half hτ_meas (k + 1))
            (measureReal_mscaleBorder_le P_X hsupp hδ0 hδ_half hτ_meas k)
      _ = 9 * (d : ℝ) * (2 : ℝ) ^ (k + 1) * δ := by rw [pow_succ]; ring
  have hborder_sum_bound : ∑ k ∈ Finset.range l, coeffBorder k * P_X.real (borderPair k) ≤
      36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * ((l : ℝ) ^ 2 * δ) := by
    calc ∑ k ∈ Finset.range l, coeffBorder k * P_X.real (borderPair k) ≤
          ∑ k ∈ Finset.range l, coeffBorder k * (9 * (d : ℝ) * (2 : ℝ) ^ (k + 1) * δ) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hborderPair_prob k) (hcoeff_nonneg k)
      _ = (36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * (l : ℝ) * δ) *
            ∑ k ∈ Finset.range l, (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [coeffBorder]; ring
      _ ≤ (36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * (l : ℝ) * δ) * (l : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_two_pow_one_sub_two_p_le hp_lo l) (by positivity)
      _ = 36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * ((l : ℝ) ^ 2 * δ) := by ring
  have hl_ge1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hpow_ge1 : (1 : ℝ) ≤ (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (2 * d) (2 ^ l + 1) (Nat.succ_pos _)
  have hns_inv_sq_le : (1 / ns) ^ 2 ≤ (l : ℝ) * E := by
    have h1 : (1 / ns) ^ 2 ≤ 1 / ns := by
      nlinarith [one_div_le_one_div_of_le zero_lt_one hns_ge1, show 0 ≤ 1 / ns by positivity]
    have h2 : 1 / ns ≤ (l : ℝ) * E := by
      dsimp [E]; rw [div_eq_mul_one_div (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ), ← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hl_ge1 hpow_ge1)
    exact h1.trans h2
  have hlE2_le : (l : ℝ) * E ^ 2 ≤ (l : ℝ) * E :=
    mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg l)
  have hconstDom_le : constDom ≤
      2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
        (4 * B0 ^ 2 + 16 * c39 ^ 2) * ((l : ℝ) * E) := by
    dsimp [constDom]
    nlinarith [mul_le_mul_of_nonneg_left hns_inv_sq_le (show 0 ≤ 4 * B0 ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hlE2_le (show 0 ≤ 16 * c39 ^ 2 by positivity)]
  have hfinal := (hint_mono.trans_eq hdom_eq).trans (add_le_add hconstDom_le hborder_sum_bound)
  let K1 : ℝ := 2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p)
  let K2 : ℝ := 4 * B0 ^ 2 + 16 * c39 ^ 2
  let K3 : ℝ := 36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2
  let T1 : ℝ := (l : ℝ) ^ 2 * δ
  let T2 : ℝ := δ ^ (2 * p)
  let T3 : ℝ := (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / ns
  have hT3_eq : (l : ℝ) * E = T3 := by dsimp [T3, E]; rw [← mul_div_assoc]
  have h_le : K1 * T2 + K2 * T3 + K3 * T1 ≤ (K1 + K2 + K3) * (T1 + T2 + T3) := by
    linarith [mul_nonneg (by positivity : 0 ≤ K1) (by positivity : 0 ≤ T1),
      mul_nonneg (by positivity : 0 ≤ K1) (by positivity : 0 ≤ T3),
      mul_nonneg (by positivity : 0 ≤ K2) (by positivity : 0 ≤ T1),
      mul_nonneg (by positivity : 0 ≤ K2) (by positivity : 0 ≤ T2),
      mul_nonneg (by positivity : 0 ≤ K3) (by positivity : 0 ≤ T2),
      mul_nonneg (by positivity : 0 ≤ K3) (by positivity : 0 ≤ T3)]
  have h_lhs : 2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
      (4 * B0 ^ 2 + 16 * c39 ^ 2) * ((l : ℝ) * E) +
      36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * ((l : ℝ) ^ 2 * δ) = K1 * T2 + K2 * T3 + K3 * T1 := by
    rw [hT3_eq]
  have h_rhs : (K1 + K2 + K3) * (T1 + T2 + T3) = c35 * (T1 + T2 + T3) := by
    dsimp [c35, K1, K2, K3]; ring
  exact hfinal.trans (by linarith)

/-- Quantitative uniform-in-`(l, δ)` multiscale parallel DNN approximation of `(p, C)`-smooth
functions (`1 / 2 ≤ p ≤ 1`, `0 < C`) under arbitrary `log n` perturbations of input and hidden
weights, with constants `c35, c36, c37 > 0` depending only on `d, p, C, |f 0|, c33, c34` and
threshold `N₀` depending only on `d, r, s, c1, C, |f 0|`. -/
theorem exists_multiscale_approx_weights_of_pow_le {d : ℕ} (hd : 1 ≤ d) {p C : ℝ}
    (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPCSmooth p C f) {c1 c33 c34 : ℝ} (hc1 : 0 < c1) (hc33 : 0 < c33) (hc34 : 0 < c34) :
    ∃ (c35 c36 c37 : ℝ), 0 < c35 ∧ 0 < c36 ∧ 0 < c37 ∧
      ∀ {L r s : ℕ}, 2 ≤ L → 2 * d ≤ r → 1 ≤ s →
        ∃ N₀ : ℕ, ∀ (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X],
          P_X.support ⊆ EuclideanSpace.unitCube d →
          ∀ {n l K_tilde : ℕ} {δ : ℝ}, N₀ ≤ n → 1 ≤ l → 0 < δ → δ < 1 / 2 →
            c33 * δ ≤ 1 / (2 : ℝ) ^ l → 1 / (2 : ℝ) ^ l ≤ c34 * δ →
            (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ s →
            (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3 ≤ K_tilde →
            ∃ w : ParallelDNNWeights K_tilde d r L,
              (∀ k : Fin K_tilde, |w (.outer k)| ≤ c1 * Real.log n ^ 2) ∧
              (∀ (l' : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (t : Fin (r + 1)),
                |w (.hidden l' k i t)| ≤ c1 * Real.log n ^ 2) ∧
              (∀ (k : Fin K_tilde) (i : Fin r) (t : Fin (d + 1)),
                |w (.input k i t)| ≤ 8 * (d : ℝ) * Real.log n ^ 2 / δ) ∧
              (∀ wBar : ParallelDNNWeights K_tilde d r L,
                (∀ (k : Fin K_tilde) (i : Fin r) (t : Fin (d + 1)),
                  |wBar (.input k i t) - w (.input k i t)| ≤ Real.log n) →
                (∀ (l' : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (t : Fin (r + 1)),
                  |wBar (.hidden l' k i t) - w (.hidden l' k i t)| ≤ Real.log n) →
                (∫ x, ((∑ k : Fin K_tilde,
                      w (.outer k) * parallelSubNet Real.sigmoid wBar k x) - f x) ^ 2 ∂P_X ≤
                    c35 * ((l : ℝ) ^ 2 * δ + δ ^ (2 * p) +
                      (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s)) ∧
                (∀ x ∈ EuclideanSpace.unitCube d,
                  |∑ k : Fin K_tilde, w (.outer k) * parallelSubNet Real.sigmoid wBar k x| ≤
                    c36 * (1 + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s))) ∧
              (∑ k : Fin K_tilde, (w (.outer k)) ^ 2 ≤
                c37 / (2 : ℝ) ^ (2 * d * l)) := by
  classical
  have hp0 : 0 < p := by linarith
  let B0 : ℝ := |f 0| + 1
  let c39 : ℝ := 5 * C * (Real.sqrt d) ^ p
  let c45 : ℝ := (2 / c33 + 3) ^ (2 * d)
  let c35 : ℝ := 2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) + 4 * B0 ^ 2 +
    36 * (d : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 + 16 * c39 ^ 2
  let c36 : ℝ := B0 + 4 * c39 * c45 + 4 * c39
  let c37 : ℝ := (max B0 c39) ^ 2
  refine ⟨c35, c36, c37, by positivity, by positivity, by positivity, ?_⟩
  intro L r s hL hr hs
  let η : ℝ := boxIndicatorScale d c1
  have hη0 : 0 < η := boxIndicatorScale_pos hc1
  have hη1 : η ≤ 1 := boxIndicatorScale_le_one d c1
  let B_log : ℝ := max (max (((r : ℝ) + 1) / η) ((s : ℝ) / η))
    (Real.sqrt ((max B0 c39) / c1) + 3)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) B_log)
  refine ⟨max N₀ 2, ?_⟩
  intro P_X _ hsupp n l K_tilde δ hn hl hδ0 hδ_half hc33_δ hc34_δ hpow_ns hK_tilde
  have hlog_ge : B_log ≤ Real.log n := hN₀ n (le_trans (le_max_left _ _) hn)
  have hnr : ((r : ℝ) + 1) / η ≤ Real.log n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_ge
  have hns : (s : ℝ) / η ≤ Real.log n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_ge
  have hlog_ge3 : 3 ≤ Real.log n := by
    have : Real.sqrt ((max B0 c39) / c1) + 3 ≤ B_log := le_max_right _ _
    linarith [Real.sqrt_nonneg ((max B0 c39) / c1)]
  have houter_cap : max B0 c39 ≤ c1 * Real.log n ^ 2 := by
    have hsq_rt : Real.sqrt ((max B0 c39) / c1) ≤ Real.log n := by
      have : Real.sqrt ((max B0 c39) / c1) + 3 ≤ B_log := le_max_right _ _
      linarith
    have hdiv : (max B0 c39) / c1 ≤ Real.log n ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (max B0 c39) / c1)]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr hsq_rt
    linarith [(div_le_iff₀ hc1).mp hdiv]
  have hn_pos : 0 < (n : ℝ) := by
    have : 2 ≤ n := le_trans (le_max_right _ _) hn; exact_mod_cast (by omega : 0 < n)
  have hns_pos : 0 < (n : ℝ) ^ s := pow_pos hn_pos s
  have hns_ge1 : 1 ≤ (n : ℝ) ^ s :=
    one_le_pow₀ (by exact_mod_cast (le_trans (le_max_right _ _) hn : 2 ≤ n).trans' (by norm_num))
  choose τ hτ_mem hτ_meas using fun k : ℕ ↦ exists_dyadicShift_border_measureReal_le P_X k hδ0
  let M : ℕ := l * (2 ^ l + 1) ^ (2 * d) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  have hM2_pos : 0 < (M : ℝ) ^ 2 := by positivity
  have hM2_ge1 : 1 ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM_ge1
  let e : Fin M ≃ MultiscaleTpl d l := (Fintype.equivFinOfCardEq (card_multiscaleTpl d l)).symm
  let wTpl : MultiscaleTpl d l → ParallelDNNWeights 1 d r L := fun tpl ↦
    scaledBoxIndicatorWeights η n δ (mscaleTplU τ tpl) (mscaleTplV τ tpl)
  let αTpl : MultiscaleTpl d l → ℝ := mscaleTplAlpha f τ
  let w : ParallelDNNWeights K_tilde d r L := assembleReplicatedWeights hM_pos e wTpl αTpl
  have hα_le (tpl : MultiscaleTpl d l) : |αTpl tpl| ≤ max B0 c39 :=
    mscaleTplAlpha_abs_le hp0 hp_hi hC hf τ tpl
  have hidx_M3 (q : Fin (M ^ 2)) (rem : Fin M) : q.1 * M + rem.1 < M ^ 3 := by
    have hq : q.1 + 1 ≤ M ^ 2 := Nat.succ_le_of_lt q.2
    have : q.1 * M + rem.1 < M ^ 2 * M := by nlinarith [rem.2]
    simpa [pow_succ] using this
  have hidx_lt (q : Fin (M ^ 2)) (rem : Fin M) : q.1 * M + rem.1 < K_tilde :=
    lt_of_lt_of_le (hidx_M3 q rem) hK_tilde
  refine ⟨w, fun k ↦ ?_, fun l' k i t ↦ ?_, fun k i t ↦ ?_, fun wBar hwBar_in hwBar_hid ↦ ?_, ?_⟩
  · simp only [w, assembleReplicatedWeights]; change |if k.1 < M ^ 3 then _ else 0| ≤ _
    split_ifs
    · rw [abs_div, abs_of_pos hM2_pos]
      exact (div_le_self (abs_nonneg _) hM2_ge1).trans ((hα_le _).trans houter_cap)
    · rw [abs_zero]; positivity
  · simp only [w, assembleReplicatedWeights]; change |if k.1 < M ^ 3 then _ else 0| ≤ _
    split_ifs
    · exact abs_hidden_scaledBoxIndicatorWeights_le hd hc1 n δ _ _ l' i t
    · rw [abs_zero]; positivity
  · simp only [w, assembleReplicatedWeights]; change |if k.1 < M ^ 3 then _ else 0| ≤ _
    split_ifs
    · exact abs_input_scaledBoxIndicatorWeights_le η n hδ0
        (fun j ↦ (mscaleTplUV_mem_Icc hτ_mem _ j).1)
        (fun j ↦ (mscaleTplUV_mem_Icc hτ_mem _ j).2) i t
    · rw [abs_zero]; exact div_nonneg (by positivity) hδ0.le
  · let subIdx (q : Fin (M ^ 2)) (tpl : MultiscaleTpl d l) : Fin K_tilde :=
      ⟨q.1 * M + (e.symm tpl).1, hidx_lt q (e.symm tpl)⟩
    have hmod_eq (q : Fin (M ^ 2)) (tpl : MultiscaleTpl d l) :
        e ⟨(subIdx q tpl).1 % M, Nat.mod_lt _ hM_pos⟩ = tpl := by
      have hm : (q.1 * M + (e.symm tpl).1) % M = (e.symm tpl).1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e.symm tpl).2]
      exact (congrArg e (Fin.ext hm)).trans (e.apply_symm_apply tpl)
    let subVal (q : Fin (M ^ 2)) (tpl : MultiscaleTpl d l) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
      parallelSubNet Real.sigmoid wBar (subIdx q tpl) x
    have hslice_pert (q : Fin (M ^ 2)) (tpl : MultiscaleTpl d l) :
        (∀ (i : Fin r) (t : Fin (d + 1)),
          |subNetSlice (subIdx q tpl) wBar (.input 0 i t) - wTpl tpl (.input 0 i t)| ≤
            Real.log n) ∧
        (∀ (l' : Fin (L - 1)) (i : Fin r) (t : Fin (r + 1)),
          |subNetSlice (subIdx q tpl) wBar (.hidden l' 0 i t) - wTpl tpl (.hidden l' 0 i t)| ≤
            Real.log n) := by
      have hM3 : (subIdx q tpl).1 < M ^ 3 := hidx_M3 q (e.symm tpl)
      refine ⟨fun i t ↦ ?_, fun l' i t ↦ ?_⟩
      · have hw_eq : w (.input (subIdx q tpl) i t) = wTpl tpl (.input 0 i t) := by
          simp only [w, assembleReplicatedWeights]
          change (if (subIdx q tpl).1 < M ^ 3 then _ else 0) = _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hM3 h, hmod_eq q tpl]
        exact hw_eq ▸ hwBar_in (subIdx q tpl) i t
      · have hw_eq : w (.hidden l' (subIdx q tpl) i t) = wTpl tpl (.hidden l' 0 i t) := by
          simp only [w, assembleReplicatedWeights]
          change (if (subIdx q tpl).1 < M ^ 3 then _ else 0) = _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hM3 h, hmod_eq q tpl]
        exact hw_eq ▸ hwBar_hid l' (subIdx q tpl) i t
    have hsubVal_in (q : Fin (M ^ 2)) (tpl : MultiscaleTpl d l) {x : EuclideanSpace ℝ (Fin d)}
        (hx : x ∈ EuclideanSpace.unitCube d)
        (hx_in : ∀ j : Fin d, x j ∈ Icc (mscaleTplU τ tpl j + δ) (mscaleTplV τ tpl j - δ)) :
        1 - 1 / (n : ℝ) ^ s ≤ subVal q tpl x := by
      have hx_box : ∀ j : Fin d, x j ∈ Icc (-(1 : ℝ)) 1 := fun j ↦
        ⟨by linarith [(hx j).1], (hx j).2⟩
      rw [show subVal q tpl x = parallelSubNet Real.sigmoid (subNetSlice (subIdx q tpl) wBar) 0 x
        from (parallelSubNet_subNetSlice Real.sigmoid wBar (subIdx q tpl) x).symm]
      exact parallelSubNet_scaledBoxIndicator_inner hη0 hη1 hd hL hr hnr hns hδ0 le_rfl
        (by linarith) hx_box hx_in (isScaledBoxIndicatorWeights_scaledBoxIndicatorWeights _ _ _ _ _)
        (hslice_pert q tpl).1 (hslice_pert q tpl).2
    have hsubVal_out (q : Fin (M ^ 2)) (tpl : MultiscaleTpl d l) {x : EuclideanSpace ℝ (Fin d)}
        (hx : x ∈ EuclideanSpace.unitCube d)
        (hx_out : ∃ j : Fin d, x j ∉ Icc (mscaleTplU τ tpl j - δ) (mscaleTplV τ tpl j + δ)) :
        subVal q tpl x ≤ 1 / (n : ℝ) ^ s := by
      have hx_box : ∀ j : Fin d, x j ∈ Icc (-(1 : ℝ)) 1 := fun j ↦
        ⟨by linarith [(hx j).1], (hx j).2⟩
      rw [show subVal q tpl x = parallelSubNet Real.sigmoid (subNetSlice (subIdx q tpl) wBar) 0 x
        from (parallelSubNet_subNetSlice Real.sigmoid wBar (subIdx q tpl) x).symm]
      exact parallelSubNet_scaledBoxIndicator_outer hη0 hη1 hd hL hr hnr hns hδ0 le_rfl
        (by linarith) hx_box hx_out
        (isScaledBoxIndicatorWeights_scaledBoxIndicatorWeights _ _ _ _ _)
        (hslice_pert q tpl).1 (hslice_pert q tpl).2
    let repSum (q : Fin (M ^ 2)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ∑ tpl : MultiscaleTpl d l, αTpl tpl * subVal q tpl x
    let netSum (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ∑ k : Fin K_tilde, w (.outer k) * parallelSubNet Real.sigmoid wBar k x
    have hnetSum_eq (x : EuclideanSpace ℝ (Fin d)) :
        netSum x = (1 / (M : ℝ) ^ 2) * ∑ q : Fin (M ^ 2), repSum q x := by
      dsimp [netSum]
      rw [fin_M_cube_sum_eq hM_pos hK_tilde _ fun k hk ↦ by
        have hnot : ¬ k.1 < M ^ 3 := not_lt.mpr hk
        have hw0 : w (.outer k) = 0 := by
          simp only [w, assembleReplicatedWeights]
          change (if k.1 < M ^ 3 then _ else 0) = 0
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        rw [hw0, zero_mul]]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← e.symm.sum_comp (fun rem : Fin M ↦
        w (.outer ⟨q.1 * M + rem.1, hidx_lt q rem⟩) *
          parallelSubNet Real.sigmoid wBar ⟨q.1 * M + rem.1, hidx_lt q rem⟩ x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun tpl _ ↦ ?_
      have hw_out : w (.outer (subIdx q tpl)) = αTpl tpl / (M : ℝ) ^ 2 := by
        have hM3 : (subIdx q tpl).1 < M ^ 3 := hidx_M3 q (e.symm tpl)
        simp only [w, assembleReplicatedWeights]
        change (if (subIdx q tpl).1 < M ^ 3 then _ else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hM3 h, hmod_eq q tpl]
      change w (.outer (subIdx q tpl)) * subVal q tpl x =
        (1 / (M : ℝ) ^ 2) * (αTpl tpl * subVal q tpl x)
      rw [hw_out]; ring
    have hrep_bounds (q : Fin (M ^ 2)) := mscale_single_rep_pointwise hp0 hp_lo hp_hi hC hc33 hc34
      hns_pos hl hδ0 hδ_half hc33_δ hc34_δ hpow_ns hf hτ_mem (subVal q)
      (fun tpl x ↦ parallelSubNet_sigmoid_mem_Icc wBar (subIdx q tpl) x)
      (fun tpl x hx hin ↦ hsubVal_in q tpl hx hin) (fun tpl x hx hout ↦ hsubVal_out q tpl hx hout)
    have hsup_bound : ∀ x ∈ EuclideanSpace.unitCube d,
        |netSum x| ≤ c36 * (1 + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s) := by
      intro x hx; rw [hnetSum_eq x, abs_mul, abs_of_pos (one_div_pos.mpr hM2_pos)]
      calc (1 / (M : ℝ) ^ 2) * |∑ q : Fin (M ^ 2), repSum q x| ≤
            (1 / (M : ℝ) ^ 2) * ∑ q : Fin (M ^ 2), |repSum q x| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (M : ℝ) ^ 2) * ∑ _q : Fin (M ^ 2),
              c36 * (1 + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ (hrep_bounds q).1 x hx)
                (by positivity)
        _ = c36 * (1 + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
                one_div_mul_cancel hM2_pos.ne', one_mul]
    refine ⟨?_, hsup_bound⟩
    have hnet_cont : Continuous netSum :=
      continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (contDiff_parallelSubNet_x contDiff_sigmoid_top wBar k).continuous
    have hnet_dom : ∀ x ∈ EuclideanSpace.unitCube d,
        (netSum x - f x) ^ 2 ≤
          2 * C ^ 2 * (Real.sqrt d) ^ (2 * p) * c34 ^ (2 * p) * δ ^ (2 * p) +
            4 * B0 ^ 2 * (1 / (n : ℝ) ^ s) ^ 2 +
            16 * c39 ^ 2 * (l : ℝ) * ((((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s) ^ 2 +
            ∑ k ∈ Finset.range l,
              4 * (l : ℝ) * c39 ^ 2 * (c45 + 2) ^ 2 * ((1 / 2 : ℝ) ^ (2 * p)) ^ (k + 1) *
                (mscaleBorder τ δ (k + 1) ∪ mscaleBorder τ δ k).indicator 1 x := by
      intro x hx
      have havg : netSum x - f x = (1 / (M : ℝ) ^ 2) * ∑ q : Fin (M ^ 2), (repSum q x - f x) := by
        rw [hnetSum_eq x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_sub, ← mul_assoc, one_div_mul_cancel hM2_pos.ne', one_mul]
      have hcs := sum_sq_finset_le (Finset.univ : Finset (Fin (M ^ 2))) (fun q ↦ repSum q x - f x)
      rw [Finset.card_fin, Nat.cast_pow] at hcs
      have hnet_sq : (netSum x - f x) ^ 2 ≤
          (1 / (M : ℝ) ^ 2) * ∑ q : Fin (M ^ 2), (repSum q x - f x) ^ 2 := by
        rw [havg, mul_pow]
        have hM_sq_cancel : (1 / (M : ℝ) ^ 2) ^ 2 * (M : ℝ) ^ 2 = 1 / (M : ℝ) ^ 2 := by
          field_simp [hM2_pos.ne']
        calc (1 / (M : ℝ) ^ 2) ^ 2 * (∑ q : Fin (M ^ 2), (repSum q x - f x)) ^ 2 ≤
              (1 / (M : ℝ) ^ 2) ^ 2 * ((M : ℝ) ^ 2 * ∑ q : Fin (M ^ 2), (repSum q x - f x) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (1 / (M : ℝ) ^ 2) * ∑ q : Fin (M ^ 2), (repSum q x - f x) ^ 2 := by
                rw [← mul_assoc, hM_sq_cancel]
      have hsum_q : ∑ q : Fin (M ^ 2), (repSum q x - f x) ^ 2 ≤
          ∑ _q : Fin (M ^ 2), _ :=
        Finset.sum_le_sum fun q _ ↦ (hrep_bounds q).2 x hx
      refine hnet_sq.trans ((mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
        one_div_mul_cancel hM2_pos.ne', one_mul]
    exact mscale_net_integral_bound hp_lo hp_hi hC hc33 hc34 hns_pos hns_ge1 hl hδ0 hδ_half hpow_ns
      hf P_X hsupp hτ_meas netSum hnet_cont hnet_dom
  · rw [fin_M_cube_sum_eq hM_pos hK_tilde _ fun k hk ↦ by
      have hnot : ¬ k.1 < M ^ 3 := not_lt.mpr hk
      have hw0 : w (.outer k) = 0 := by
        simp only [w, assembleReplicatedWeights]
        change (if k.1 < M ^ 3 then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      rw [hw0, sq, mul_zero]]
    have hterm_le (q : Fin (M ^ 2)) (rem : Fin M) :
        (w (.outer ⟨q.1 * M + rem.1, hidx_lt q rem⟩)) ^ 2 ≤ c37 / (M : ℝ) ^ 4 := by
      have hw_eq : w (.outer ⟨q.1 * M + rem.1, hidx_lt q rem⟩) =
          αTpl (e ⟨(q.1 * M + rem.1) % M, Nat.mod_lt _ hM_pos⟩) / (M : ℝ) ^ 2 := by
        simp only [w, assembleReplicatedWeights]
        change (if q.1 * M + rem.1 < M ^ 3 then _ else 0) = _
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hidx_M3 q rem) h
      rw [hw_eq, div_pow, show ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 by ring]
      exact div_le_div_of_nonneg_right
        ((sq_le_sq.mpr ((hα_le _).trans_eq (abs_of_nonneg (by positivity)).symm)).trans_eq rfl)
        (by positivity)
    have hsum_le : ∑ q : Fin (M ^ 2), ∑ rem : Fin M,
        (w (.outer ⟨q.1 * M + rem.1, hidx_lt q rem⟩)) ^ 2 ≤ c37 / (M : ℝ) := by
      calc ∑ q : Fin (M ^ 2), ∑ rem : Fin M, _ ≤
            ∑ _q : Fin (M ^ 2), ∑ _rem : Fin M, c37 / (M : ℝ) ^ 4 :=
              Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun rem _ ↦ hterm_le q rem
        _ = (M : ℝ) ^ 3 * (c37 / (M : ℝ) ^ 4) := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow]; ring
        _ = c37 / (M : ℝ) := by field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast hM_pos.ne']
    have h2dl_le_M : (2 : ℝ) ^ (2 * d * l) ≤ M := by
      have hpow_nat : 2 ^ (2 * d * l) ≤ M := by
        calc 2 ^ (2 * d * l) = (2 ^ l) ^ (2 * d) := by rw [mul_comm, pow_mul]
          _ ≤ (2 ^ l + 1) ^ (2 * d) := Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ l * (2 ^ l + 1) ^ (2 * d) + 1 :=
              (Nat.le_mul_of_pos_left _ hl).trans (Nat.le_succ _)
      exact_mod_cast hpow_nat
    exact hsum_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2dl_le_M)

/-- Multiscale parallel DNN approximation lemma: for fixed scale `l` and margin
`δ ∈ (0, 1/2)` satisfying `c33 * δ ≤ 2^{-l} ≤ c34 * δ`, for all sufficiently large `n` and
`K_tilde ≥ (l * (2^l + 1)^{2d} + 1)^3`, there exist weights bounded by `c1 * (log n)^2` in
layers `1 .. L` and `8 * d * (log n)^2 / δ` in layer `0` achieving `(\ref{le8eq3})`,
`(\ref{le8eq1})`, and `(\ref{le8eq4})` uniformly over `log n` perturbations of input and hidden
weights. -/
theorem exists_multiscale_approx_weights_le8 {d : ℕ} (hd : 1 ≤ d) {p C : ℝ}
    (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPCSmooth p C f) (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X]
    (hsupp : P_X.support ⊆ EuclideanSpace.unitCube d) {c1 c33 c34 : ℝ} (hc1 : 0 < c1)
    (hc33 : 0 < c33) (hc34 : 0 < c34) {l : ℕ} (hl : 1 ≤ l) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_half : δ < 1 / 2) (hc33_δ : c33 * δ ≤ 1 / (2 : ℝ) ^ l)
    (hc34_δ : 1 / (2 : ℝ) ^ l ≤ c34 * δ) {L r s : ℕ} (hL : 2 ≤ L) (hr : 2 * d ≤ r)
    (hs : 1 ≤ s) :
    ∃ (c35 c36 c37 : ℝ), 0 < c35 ∧ 0 < c36 ∧ 0 < c37 ∧
      ∀ᶠ n : ℕ in atTop, ∀ {K_tilde : ℕ},
        (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3 ≤ K_tilde →
        ∃ w : ParallelDNNWeights K_tilde d r L,
          (∀ k : Fin K_tilde, |w (.outer k)| ≤ c1 * Real.log n ^ 2) ∧
          (∀ (l' : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (t : Fin (r + 1)),
            |w (.hidden l' k i t)| ≤ c1 * Real.log n ^ 2) ∧
          (∀ (k : Fin K_tilde) (i : Fin r) (t : Fin (d + 1)),
            |w (.input k i t)| ≤ 8 * (d : ℝ) * Real.log n ^ 2 / δ) ∧
          (∀ wBar : ParallelDNNWeights K_tilde d r L,
            (∀ (k : Fin K_tilde) (i : Fin r) (t : Fin (d + 1)),
              |wBar (.input k i t) - w (.input k i t)| ≤ Real.log n) →
            (∀ (l' : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (t : Fin (r + 1)),
              |wBar (.hidden l' k i t) - w (.hidden l' k i t)| ≤ Real.log n) →
            (∫ x, ((∑ k : Fin K_tilde,
                  w (.outer k) * parallelSubNet Real.sigmoid wBar k x) - f x) ^ 2 ∂P_X ≤
                c35 * ((l : ℝ) ^ 2 * δ + δ ^ (2 * p) +
                  (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s)) ∧
            (∀ x ∈ EuclideanSpace.unitCube d,
              |∑ k : Fin K_tilde, w (.outer k) * parallelSubNet Real.sigmoid wBar k x| ≤
                c36 * (1 + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ s))) ∧
          (∑ k : Fin K_tilde, (w (.outer k)) ^ 2 ≤ c37 / (2 : ℝ) ^ (2 * d * l)) := by
  obtain ⟨c35, c36, c37, hc35, hc36, hc37, hmain⟩ :=
    exists_multiscale_approx_weights_of_pow_le hd hp_lo hp_hi hC hf hc1 hc33 hc34
  obtain ⟨N₀, hN₀⟩ := hmain hL hr hs
  refine ⟨c35, c36, c37, hc35, hc36, hc37, Filter.eventually_atTop.mpr
    ⟨max N₀ ((2 ^ l + 1) ^ (2 * d)), fun n hn K_tilde hK_tilde ↦ ?_⟩⟩
  have hpow_le : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ s := by
    have hn_ge : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_pow (2 * d) (2 ^ l + 1) (Nat.succ_pos _)).trans
        (le_trans (le_max_right _ _) hn)
    exact hn_ge.trans (le_self_pow₀ h1_le_n (by omega : s ≠ 0))
  exact hN₀ P_X hsupp (le_trans (le_max_left _ _) hn) hl hδ0 hδ_half hc33_δ hc34_δ hpow_le
    hK_tilde

end MultiscaleApproximation

end Papers.arxiv_2210_01443

end
