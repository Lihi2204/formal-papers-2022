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

public import Papers.arxiv_2210_16105.ActivationStability

import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Initialization Matrix and Inner-Product Concentration (`AsyncDrop`)

This module formalizes under standard Lean axioms Lemmas D.2 and D.3 from Appendix D.2 of
arXiv:2210.16105 (v1): the Frobenius norm initialization bound and the
Gaussian inner-product concentration bounds.

## Main declarations

* `Papers.arxiv_2210_16105.weightsFrobNorm`: Frobenius norm $\|\mathbf{W}\|_F$ of filter weights
  $\mathbf{W} \in (\mathbb{R}^d)^m$.
* `Papers.arxiv_2210_16105.prob_weightsFrobNorm_le`: Lemma D.2,
  $\|\mathbf{W}_0\|_F \le \kappa\sqrt{2md} - \sqrt{m} R$ with probability at least $1 - e^{-md/32}$.
* `Papers.arxiv_2210_16105.prob_forall_sum_sq_inner_le` and
  `prob_forall_sum_sq_inner_patched_le`: Lemma D.3, chi-squared inner-product bounds over
  initialization for both
  general unit-bounded vectors and patch-level inputs.

## Source correspondence

* Appendix D.2 (`AsyncDrop.tex`, lines 1121–1138): Lemma D.2 and
  Lemma D.3.

## Formalization Notes

* Lemma D.2 (`\label{init_mat_bound}`, line 1125) prints $1 - e^{md/32}$ as a sign typo for
  $1 - e^{-md/32}$; `prob_weightsFrobNorm_le` proves the sharper valid bound $1 - e^{-md/32}$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2210_16105

noncomputable section

/-- Frobenius norm $\|\mathbf{W}\|_F = \sqrt{\sum_{r=1}^m \|\mathbf{w}_r\|_2^2}$ of filter weights
$\mathbf{W} \in (\mathbb{R}^d)^m$. -/
def weightsFrobNorm {m d : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ r : Fin m, ‖W r‖ ^ 2)
theorem weightsFrobNorm_def {m d : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightsFrobNorm W = Real.sqrt (∑ r : Fin m, ‖W r‖ ^ 2) := rfl
theorem weightsFrobNorm_nonneg {m d : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightsFrobNorm W := Real.sqrt_nonneg _
theorem weightsFrobNorm_sq {m d : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    (weightsFrobNorm W) ^ 2 = ∑ r : Fin m, ‖W r‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem norm_apply_le_weightsFrobNorm {m d : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m) : ‖W r‖ ≤ weightsFrobNorm W := by
  rw [weightsFrobNorm_def, Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.single_le_sum (fun r' _ ↦ sq_nonneg ‖W r'‖) (Finset.mem_univ r)
theorem weightsFrobNorm_add_le {m d : ℕ} (W₁ W₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightsFrobNorm (W₁ + W₂) ≤ weightsFrobNorm W₁ + weightsFrobNorm W₂ := by
  set v₁ : EuclideanSpace ℝ (Fin m) := toLp 2 (fun r ↦ ‖W₁ r‖)
  set v₂ : EuclideanSpace ℝ (Fin m) := toLp 2 (fun r ↦ ‖W₂ r‖)
  have hv₁ : ‖v₁‖ = weightsFrobNorm W₁ := by
    rw [weightsFrobNorm_def, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun r _ ↦ by simp [v₁])
  have hv₂ : ‖v₂‖ = weightsFrobNorm W₂ := by
    rw [weightsFrobNorm_def, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun r _ ↦ by simp [v₂])
  have hle : weightsFrobNorm (W₁ + W₂) ≤ ‖v₁ + v₂‖ := by
    rw [weightsFrobNorm_def, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ ?_)
    have htri : ‖(W₁ + W₂) r‖ ≤ ‖W₁ r‖ + ‖W₂ r‖ := norm_add_le (W₁ r) (W₂ r)
    have hsq : ‖(W₁ + W₂) r‖ ^ 2 ≤ (‖W₁ r‖ + ‖W₂ r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    simpa [v₁, v₂] using hsq
  exact hle.trans ((norm_add_le v₁ v₂).trans_eq (by rw [hv₁, hv₂]))

private lemma continuous_weightsFrobNorm (m d : ℕ) :
    Continuous (weightsFrobNorm (m := m) (d := d)) := by
  unfold weightsFrobNorm
  exact (continuous_finsetSum Finset.univ fun r _ ↦ ((continuous_apply r).norm.pow 2)).sqrt

private lemma continuous_scalePi {m d : ℕ} (κ : ℝ) :
    Continuous (fun (z : Fin m × Fin d → ℝ) r ↦ κ • toLp 2 (fun k ↦ z (r, k))) :=
  continuous_pi fun r ↦
    (continuous_const_smul κ).comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun k ↦ continuous_apply (r, k)))

private lemma weightInitMeasure_eq_map_pi (m d : ℕ) (κ : ℝ) :
    weightInitMeasure m d κ =
      (Measure.pi fun _ : Fin m × Fin d ↦ gaussianReal 0 1).map
        (fun z r ↦ κ • toLp 2 (fun k ↦ z (r, k))) := by
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let Pflat : Measure (Fin m × Fin d → ℝ) := Measure.pi fun _ : Fin m × Fin d ↦ gaussianReal 0 1
  have hm_inv : Measurable (fun (f : Fin m → Fin d → ℝ) (q : Fin m × Fin d) ↦ f q.1 q.2) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have hm_dir : Measurable (fun (z : Fin m × Fin d → ℝ) r k ↦ z (r, k)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (r, k)
  have hTinv : (Measure.pi fun _ : Fin m ↦ ν).map
      (fun (f : Fin m → Fin d → ℝ) (q : Fin m × Fin d) ↦ f q.1 q.2) = Pflat := by
    refine Eq.symm (Measure.pi_eq fun s hs ↦ ?_)
    rw [Measure.map_apply hm_inv (MeasurableSet.univ_pi hs)]
    have hpre : (fun (f : Fin m → Fin d → ℝ) (q : Fin m × Fin d) ↦ f q.1 q.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun r : Fin m ↦ Set.univ.pi fun k : Fin d ↦ s (r, k)) := by
      ext f; simp [Set.mem_pi, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp only [ν, Measure.pi_pi, Fintype.prod_prod_type]
  have hP₀ : (Measure.pi fun _ : Fin m ↦ ν) =
      Pflat.map (fun (z : Fin m × Fin d → ℝ) r k ↦ z (r, k)) := by
    rw [← hTinv, Measure.map_map hm_dir hm_inv]
    simp [Function.comp_def]
  have hm_lp : Measurable (fun x : Fin d → ℝ ↦ κ • toLp 2 x) :=
    ((continuous_const_smul κ).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable
  have hfilter : ν.map (fun x : Fin d → ℝ ↦ κ • toLp 2 x) = filterInitMeasure d κ := by
    rw [filterInitMeasure_def, ← map_pi_eq_stdGaussian,
      Measure.map_map (continuous_const_smul κ).measurable (PiLp.continuous_toLp _ _).measurable]
    rfl
  rw [weightInitMeasure_def]
  have hm_outer : Measurable (fun (f : Fin m → Fin d → ℝ) r ↦ κ • toLp 2 (f r)) :=
    measurable_pi_iff.mpr fun r ↦ hm_lp.comp (measurable_pi_apply r)
  have hpi_map : (Measure.pi fun _ : Fin m ↦ ν).map
        (fun (f : Fin m → Fin d → ℝ) r ↦ κ • toLp 2 (f r)) =
      Measure.pi fun _ : Fin m ↦ filterInitMeasure d κ := by
    have heq : Measure.pi (fun _ : Fin m ↦ filterInitMeasure d κ) =
        Measure.pi (fun _ : Fin m ↦ ν.map (fun x ↦ κ • toLp 2 x)) := by
      simp [hfilter]
    rw [heq]
    exact Measure.pi_map_pi (f := fun (_ : Fin m) (x : Fin d → ℝ) ↦ κ • toLp 2 x)
      (μ := fun _ : Fin m ↦ ν) fun _ ↦ hm_lp.aemeasurable
  rw [← hpi_map, hP₀, Measure.map_map hm_outer hm_dir]
  rfl

/-- Laurent–Massart upper tail bound for a sum of squares of independent standard Gaussian random
variables: for independent $Z_i \sim \mathcal{N}(0, 1)$ indexed by a finite type $\iota$ and
$t \ge 0$, $\mathbb{P}(\sum_i Z_i^2 > |\iota| + 2\sqrt{|\iota| t} + 2t) \le e^{-t}$. -/
theorem measureReal_sum_sq_gt_gaussianReal_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Fintype.card ι : ℝ) + 2 * Real.sqrt ((Fintype.card ι : ℝ) * t) + 2 * t <
      ∑ i : ι, Z i ω ^ 2} ≤ Real.exp (-t) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hempty : {ω | (Fintype.card ι : ℝ) + 2 * Real.sqrt ((Fintype.card ι : ℝ) * t) + 2 * t <
        ∑ i : ι, Z i ω ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        Fintype.card_eq_zero, Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add,
        Finset.univ_eq_empty, Finset.sum_empty]
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  set k : ℝ := (Fintype.card ι : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  set ε : ℝ := k + 2 * Real.sqrt (k * t) + 2 * t
  set Y : Ω → ℝ := fun ω ↦ ∑ i : ι, Z i ω ^ 2
  have hY : HasLaw Y (chiSquaredMeasure k) P :=
    TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hZ
  have hle_ge : P.real {ω | ε < Y ω} ≤ P.real {ω | ε ≤ Y ω} :=
    measureReal_mono fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h
  have hmeas_ge : MeasurableSet {x : ℝ | ε ≤ x} := measurableSet_Ici
  have hmap : P.real {ω | ε ≤ Y ω} = (chiSquaredMeasure k).real {x | ε ≤ x} := by
    rw [measureReal_def, measureReal_def, ← hY.map_eq,
      Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas_ge]
    rfl
  have : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  set u : ℝ := Real.sqrt (t / k)
  set θ : ℝ := u / (1 + 2 * u)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hden_pos : 0 < 1 + 2 * u := by linarith
  have hθ_nonneg : 0 ≤ θ := div_nonneg hu_nonneg hden_pos.le
  have h2θ_lt : 2 * θ < 1 := by
    rw [show 2 * θ = (2 * u) / (1 + 2 * u) by dsimp [θ]; ring, div_lt_one hden_pos]
    linarith
  have hθ_lt : θ < 2⁻¹ := by linarith
  have h1sub_pos : 0 < 1 - 2 * θ := by linarith
  have hmem : θ ∈ integrableExpSet id (chiSquaredMeasure k) := by
    rw [integrableExpSet_id_chiSquaredMeasure hk_pos]
    simpa [one_div] using hθ_lt
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := chiSquaredMeasure k) (X := id) (t := θ) ε hθ_nonneg hmem
  have hmgf : mgf id (chiSquaredMeasure k) θ = (1 - 2 * θ) ^ (-(k / 2)) :=
    mgf_id_chiSquaredMeasure hk_pos.le hθ_lt
  have hlog : -Real.log (1 - 2 * θ) ≤ 2 * θ + (2 * θ) ^ 2 / (2 * (1 - 2 * θ)) := by
    have hbound := Real.neg_log_one_sub_sub_le (x := 2 * θ) (by linarith) h2θ_lt
    linarith
  have hu_sq : u ^ 2 = t / k := Real.sq_sqrt (div_nonneg ht hk_pos.le)
  have hku : k * u = Real.sqrt (k * t) := by
    have hsq : (k * u) ^ 2 = k * t := by
      rw [mul_pow, hu_sq]
      field_simp [hk_pos.ne']
    rw [← Real.sqrt_sq (mul_nonneg hk_pos.le hu_nonneg), hsq]
  have hexp_eq : -θ * ε + (k / 2) * (2 * θ + (2 * θ) ^ 2 / (2 * (1 - 2 * θ))) = -t := by
    have hε_eq : ε = k + 2 * (k * u) + 2 * t := by dsimp [ε]; rw [hku]
    have ht_eq : t = k * u ^ 2 := by
      have := congrArg (k * ·) hu_sq
      field_simp [hk_pos.ne'] at this
      linarith
    have h1sub_eq : 1 - 2 * θ = 1 / (1 + 2 * u) := by
      dsimp [θ]
      field_simp [hden_pos.ne']
      ring
    rw [hε_eq, ht_eq, h1sub_eq]
    dsimp [θ]
    field_simp [hden_pos.ne']
    ring
  have hexp_le : -θ * ε + (k / 2) * (-Real.log (1 - 2 * θ)) ≤ -t := by
    calc
      -θ * ε + (k / 2) * (-Real.log (1 - 2 * θ))
        ≤ -θ * ε + (k / 2) * (2 * θ + (2 * θ) ^ 2 / (2 * (1 - 2 * θ))) := by
            gcongr
      _ = -t := hexp_eq
  calc
    P.real {ω | ε < Y ω}
      ≤ P.real {ω | ε ≤ Y ω} := hle_ge
    _ = (chiSquaredMeasure k).real {x | ε ≤ x} := hmap
    _ ≤ Real.exp (-θ * ε) * mgf id (chiSquaredMeasure k) θ := hchernoff
    _ = Real.exp (-θ * ε) * (1 - 2 * θ) ^ (-(k / 2)) := by rw [hmgf]
    _ = Real.exp (-θ * ε) * Real.exp ((k / 2) * (-Real.log (1 - 2 * θ))) := by
          rw [Real.rpow_def_of_pos h1sub_pos]
          congr 2
          ring
    _ = Real.exp (-θ * ε + (k / 2) * (-Real.log (1 - 2 * θ))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr hexp_le

/-- **Lemma D.2**: for $\kappa \ge 0$ and
$0 \le R \le \kappa\sqrt{d/32}$, with probability at least $1 - e^{-md/32}$ over Gaussian
initialization $\mathbf{W}_0$, $\|\mathbf{W}_0\|_F \le \kappa\sqrt{2md} - \sqrt{m} R$. -/
theorem prob_weightsFrobNorm_le {m d : ℕ} {κ R : ℝ}
    (hκ₀ : 0 ≤ κ) (hR₀ : 0 ≤ R) (hR : R ≤ κ * Real.sqrt ((d : ℝ) / 32)) :
    1 - Real.exp (-((m : ℝ) * d / 32)) ≤
      (weightInitMeasure m d κ).real {W₀ | weightsFrobNorm W₀ ≤
        κ * Real.sqrt (2 * m * d) - Real.sqrt m * R} := by
  by_cases hmd : m = 0 ∨ d = 0
  · have hgood : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | weightsFrobNorm W₀ ≤
        κ * Real.sqrt (2 * m * d) - Real.sqrt m * R} = Set.univ := by
      ext W₀
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases hmd with rfl | rfl
      · simp [weightsFrobNorm_def]
      · have hzero : weightsFrobNorm W₀ = 0 := by
          simp [weightsFrobNorm_def, Subsingleton.elim (W₀ _) 0]
        have hR0 : R = 0 := by
          have hle : R ≤ 0 := by simpa using hR
          linarith
        rw [hzero, hR0]
        simp
    rw [hgood, probReal_univ]
    linarith [Real.exp_pos (-((m : ℝ) * d / 32))]
  push Not at hmd
  rcases hmd with ⟨hmpos, hdpos⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hmpos
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hdpos
  have : Nonempty (Fin m × Fin d) := ⟨(⟨0, hm_pos⟩, ⟨0, hd_pos⟩)⟩
  rcases hκ₀.eq_or_lt with rfl | hκpos
  · have hR0 : R = 0 := by
      have hle : R ≤ 0 := by simpa using hR
      linarith
    subst hR0
    have hae : ∀ᵐ W₀ ∂(weightInitMeasure m d 0), weightsFrobNorm W₀ ≤ 0 := by
      rw [weightInitMeasure_eq_map_pi,
        ae_map_iff (continuous_scalePi 0).measurable.aemeasurable
          (measurableSet_le (continuous_weightsFrobNorm m d).measurable measurable_const)]
      exact ae_of_all _ fun z ↦ by simp [weightsFrobNorm_def]
    have hmeas_gt0 : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        0 < weightsFrobNorm W₀} :=
      measurableSet_lt measurable_const (continuous_weightsFrobNorm m d).measurable
    have hnull0 : (weightInitMeasure m d 0).real {W₀ | 0 < weightsFrobNorm W₀} = 0 := by
      rw [measureReal_eq_zero_iff]
      exact measure_mono_null (fun W₀ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; linarith)
        (ae_iff.mp hae)
    have hprob : (weightInitMeasure m d 0).real {W₀ | weightsFrobNorm W₀ ≤ 0} = 1 := by
      rw [show {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | weightsFrobNorm W₀ ≤ 0} =
          {W₀ | 0 < weightsFrobNorm W₀}ᶜ by ext W₀; simp,
        probReal_compl_eq_one_sub hmeas_gt0, hnull0, sub_zero]
    have hexp_pos : 0 < Real.exp (-((m : ℝ) * d / 32)) := Real.exp_pos _
    simpa [hprob] using le_of_lt (sub_lt_self (1 : ℝ) hexp_pos)
  set bound : ℝ := κ * Real.sqrt (2 * m * d) - Real.sqrt m * R
  have hbound_nonneg : 0 ≤ bound := by
    have h1 : Real.sqrt m * R ≤ κ * Real.sqrt ((m : ℝ) * d / 32) := calc
      Real.sqrt m * R ≤ Real.sqrt m * (κ * Real.sqrt ((d : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg m)
      _ = κ * (Real.sqrt m * Real.sqrt ((d : ℝ) / 32)) := by ring
      _ = κ * Real.sqrt ((m : ℝ) * d / 32) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg m), mul_div_assoc]
    have hsqrt_le : Real.sqrt ((m : ℝ) * d / 32) ≤ Real.sqrt (2 * m * d) :=
      Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (m : ℝ) * d by positivity])
    have h2 : κ * Real.sqrt ((m : ℝ) * d / 32) ≤ κ * Real.sqrt (2 * m * d) :=
      mul_le_mul_of_nonneg_left hsqrt_le hκpos.le
    dsimp [bound]; linarith
  have hmeas_gt : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
      bound < weightsFrobNorm W₀} :=
    measurableSet_lt measurable_const (continuous_weightsFrobNorm m d).measurable
  rw [show {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | weightsFrobNorm W₀ ≤ bound} =
      {W₀ | bound < weightsFrobNorm W₀}ᶜ by ext W₀; simp,
    probReal_compl_eq_one_sub hmeas_gt]
  refine sub_le_sub_left ?_ 1
  rw [weightInitMeasure_eq_map_pi, map_measureReal_apply (continuous_scalePi κ).measurable hmeas_gt]
  set Pflat := Measure.pi (fun _ : Fin m × Fin d ↦ gaussianReal 0 1)
  set t : ℝ := (m : ℝ) * d / 32
  have ht : 0 ≤ t := by positivity
  have hindep : iIndepFun (fun (q : Fin m × Fin d) (z : Fin m × Fin d → ℝ) ↦ z q) Pflat :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ : ∀ q, HasLaw (fun z : Fin m × Fin d → ℝ ↦ z q) (gaussianReal 0 1) Pflat := fun q ↦
    ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  have htail := measureReal_sum_sq_gt_gaussianReal_le hindep hZ ht
  have hsub : (fun (z : Fin m × Fin d → ℝ) r ↦ κ • toLp 2 (fun k ↦ z (r, k))) ⁻¹'
        {W₀ | bound < weightsFrobNorm W₀} ⊆
      {z : Fin m × Fin d → ℝ | (Fintype.card (Fin m × Fin d) : ℝ) +
        2 * Real.sqrt ((Fintype.card (Fin m × Fin d) : ℝ) * t) + 2 * t <
        ∑ q : Fin m × Fin d, z q ^ 2} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    have hnorm_eq : (weightsFrobNorm (fun r ↦ κ • toLp 2 (fun k ↦ z (r, k)))) ^ 2 =
        κ ^ 2 * ∑ q : Fin m × Fin d, z q ^ 2 := by
      rw [weightsFrobNorm_sq]
      calc
        ∑ r : Fin m, ‖κ • toLp 2 (fun k ↦ z (r, k))‖ ^ 2
          = ∑ r : Fin m, κ ^ 2 * ‖toLp 2 (fun k ↦ z (r, k))‖ ^ 2 := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        _ = κ ^ 2 * ∑ r : Fin m, ∑ k : Fin d, z (r, k) ^ 2 := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun k _ ↦ by simp
        _ = κ ^ 2 * ∑ q : Fin m × Fin d, z q ^ 2 := by rw [Fintype.sum_prod_type]
    have hlt_sq : bound ^ 2 < κ ^ 2 * ∑ q : Fin m × Fin d, z q ^ 2 := by
      rw [← hnorm_eq]; exact pow_lt_pow_left₀ hz hbound_nonneg two_ne_zero
    have hbound_ge : κ ^ 2 * ((m : ℝ) * d * (49 / 32)) ≤ bound ^ 2 := by
      have hmin : κ * Real.sqrt ((m : ℝ) * d) * (7 / (4 * Real.sqrt 2)) ≤ bound := by
        have h1 : Real.sqrt m * R ≤ κ * Real.sqrt ((m : ℝ) * d) * (1 / (4 * Real.sqrt 2)) := calc
          Real.sqrt m * R ≤ Real.sqrt m * (κ * Real.sqrt ((d : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg m)
          _ = κ * (Real.sqrt m * Real.sqrt ((d : ℝ) / 32)) := by ring
          _ = κ * Real.sqrt ((m : ℝ) * d / 32) := by
              rw [← Real.sqrt_mul (Nat.cast_nonneg m), mul_div_assoc]
          _ = κ * (Real.sqrt ((m : ℝ) * d) / Real.sqrt 32) := by
              rw [Real.sqrt_div (by positivity)]
          _ = κ * Real.sqrt ((m : ℝ) * d) * (1 / (4 * Real.sqrt 2)) := by
              have h32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
                rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
                  Real.sqrt_sq (by norm_num)]
              rw [h32]; ring
        have h2 : κ * Real.sqrt (2 * m * d) = κ * Real.sqrt ((m : ℝ) * d) * Real.sqrt 2 := by
          rw [show (2 : ℝ) * m * d = m * d * 2 by ring, Real.sqrt_mul (by positivity)]; ring
        have h74 : Real.sqrt 2 - 1 / (4 * Real.sqrt 2) = 7 / (4 * Real.sqrt 2) := by
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          have hne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hne]; linarith
        calc
          κ * Real.sqrt ((m : ℝ) * d) * (7 / (4 * Real.sqrt 2))
            = κ * Real.sqrt ((m : ℝ) * d) * Real.sqrt 2 -
                κ * Real.sqrt ((m : ℝ) * d) * (1 / (4 * Real.sqrt 2)) := by rw [← h74]; ring
          _ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R := by rw [← h2]; linarith
      calc
        κ ^ 2 * ((m : ℝ) * d * (49 / 32))
          = (κ * Real.sqrt ((m : ℝ) * d) * (7 / (4 * Real.sqrt 2))) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow,
                Real.sq_sqrt zero_le_two]
              ring
        _ ≤ bound ^ 2 := pow_le_pow_left₀ (by positivity) hmin 2
    have hthresh : (Fintype.card (Fin m × Fin d) : ℝ) +
          2 * Real.sqrt ((Fintype.card (Fin m × Fin d) : ℝ) * t) + 2 * t ≤
        (m : ℝ) * d * (49 / 32) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      have hsqrt32 : (5 : ℝ) < Real.sqrt 32 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hrt : 2 * Real.sqrt ((m : ℝ) * d * t) = 2 * ((m : ℝ) * d) / Real.sqrt 32 := by
        dsimp [t]
        rw [show (m : ℝ) * d * ((m : ℝ) * d / 32) = ((m : ℝ) * d) ^ 2 / 32 by ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      rw [hrt]
      have hdiv : 2 * ((m : ℝ) * d) / Real.sqrt 32 ≤ 2 * ((m : ℝ) * d) / 5 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt32.le
      have hstep : (m : ℝ) * d + 2 * ((m : ℝ) * d) / 5 + 2 * t ≤
          (m : ℝ) * d * (49 / 32) := by
        have hmd0 : (0 : ℝ) ≤ (m : ℝ) * d := by positivity
        rw [show (m : ℝ) * d + 2 * ((m : ℝ) * d) / 5 + 2 * t =
          (m : ℝ) * d * (46.8 / 32) by dsimp [t]; ring]
        gcongr
        norm_num
      dsimp [t] at hstep ⊢
      linarith
    have hsum_gt : (m : ℝ) * d * (49 / 32) < ∑ q : Fin m × Fin d, z q ^ 2 := by
      have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκpos
      have : κ ^ 2 * ((m : ℝ) * d * (49 / 32)) < κ ^ 2 * ∑ q : Fin m × Fin d, z q ^ 2 :=
        hbound_ge.trans_lt hlt_sq
      exact (mul_lt_mul_iff_right₀ hκ2_pos).mp this
    exact hthresh.trans_lt hsum_gt
  exact (measureReal_mono hsub).trans htail

/-- **Lemma D.3**: for any finite collection of vectors
$(\mathbf{v}_a)_{a \in \iota}$ with $\|\mathbf{v}_a\|_2 \le 1$, $\kappa > 0$, and
$0 \le R \le \kappa / \sqrt{2}$, with probability at least $1 - |\iota| e^{-m/32}$ over Gaussian
initialization $\mathbf{W}_0$,
$\sum_{r=1}^m \langle \mathbf{w}_{0,r}, \mathbf{v}_a \rangle^2 \le 2 m \kappa^2 - m R^2$ for all
$a \in \iota$. -/
theorem prob_forall_sum_sq_inner_le {ι : Type*} [Fintype ι] {m d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ a : ι, ‖v a‖ ≤ 1)
    {κ R : ℝ} (hκ : 0 < κ) (hR₀ : 0 ≤ R) (hR : R ≤ κ / Real.sqrt 2) :
    1 - (Fintype.card ι : ℝ) * Real.exp (-((m : ℝ) / 32)) ≤
      (weightInitMeasure m d κ).real
        {W₀ | ∀ a : ι, ∑ r : Fin m, ⟪W₀ r, v a⟫ ^ 2 ≤ 2 * m * κ ^ 2 - m * R ^ 2} := by
  set B : ι → Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun a ↦ {W₀ | 2 * m * κ ^ 2 - m * R ^ 2 < ∑ r : Fin m, ⟪W₀ r, v a⟫ ^ 2}
  have hcompl : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ a : ι, ∑ r : Fin m, ⟪W₀ r, v a⟫ ^ 2 ≤ 2 * m * κ ^ 2 - m * R ^ 2} =
      (⋃ a : ι, B a)ᶜ := by
    ext W₀; simp [B]
  have hmeas_B : ∀ a : ι, MeasurableSet (B a) := fun a ↦
    measurableSet_lt measurable_const
      (Continuous.measurable (continuous_finsetSum Finset.univ fun r _ ↦
        (Continuous.inner (continuous_apply r) continuous_const).pow 2))
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.iUnion hmeas_B)]
  refine sub_le_sub_left ?_ 1
  have hsingle : ∀ a : ι, (weightInitMeasure m d κ).real (B a) ≤ Real.exp (-((m : ℝ) / 32)) := by
    intro a
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hempty : B a = ∅ := by ext W₀; simp [B]
      rw [hempty, measureReal_empty]
      positivity
    have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
    by_cases hva : v a = 0
    · have hempty : B a = ∅ := by
        ext W₀
        simp only [B, Set.mem_ofPred_eq, hva, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, Set.mem_empty_iff_false, iff_false,
          not_lt]
        have hRsq : R ^ 2 ≤ κ ^ 2 / 2 := by
          have : R ^ 2 ≤ (κ / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hR₀ hR 2
          rwa [div_pow, Real.sq_sqrt zero_le_two] at this
        nlinarith
      rw [hempty, measureReal_empty]
      positivity
    set u : EuclideanSpace ℝ (Fin d) := (‖v a‖⁻¹) • v a
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hva)]
    set Z : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun r W₀ ↦ ⟪u, W₀ r⟫ / κ
    have hindep : iIndepFun Z (weightInitMeasure m d κ) :=
      iIndepFun_eval_comp_weightInitMeasure κ (g := fun _ w₀ ↦ ⟪u, w₀⟫ / κ)
        fun _ ↦ (Continuous.inner continuous_const continuous_id).measurable.div_const κ
    have hZ : ∀ r : Fin m, HasLaw (Z r) (gaussianReal 0 1) (weightInitMeasure m d κ) := fun r ↦
      (hasLaw_inner_div_filterInitMeasure hκ.ne' hu).comp (hasLaw_eval_weightInitMeasure m d κ r)
    have htail := measureReal_sum_sq_gt_gaussianReal_le hindep hZ (t :=
      (m : ℝ) / 32) (by positivity)
    have hsub : B a ⊆ {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
          (Fintype.card (Fin m) : ℝ) +
            2 * Real.sqrt ((Fintype.card (Fin m) : ℝ) * ((m : ℝ) / 32)) +
            2 * ((m : ℝ) / 32) <
          ∑ r : Fin m, Z r W₀ ^ 2} := by
      intro W₀ hW₀
      simp only [B, Set.mem_ofPred_eq, Fintype.card_fin] at hW₀ ⊢
      have hsqrt32 : (5 : ℝ) < Real.sqrt 32 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hrt : 2 * Real.sqrt ((m : ℝ) * ((m : ℝ) / 32)) = 2 * (m : ℝ) / Real.sqrt 32 := by
        rw [show (m : ℝ) * ((m : ℝ) / 32) = (m : ℝ) ^ 2 / 32 by ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)]
        ring
      rw [hrt]
      have hdiv : 2 * (m : ℝ) / Real.sqrt 32 ≤ 2 * (m : ℝ) / 5 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt32.le
      have hstep : (m : ℝ) + 2 * (m : ℝ) / 5 + 2 * ((m : ℝ) / 32) ≤ (3 / 2 : ℝ) * m := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [show (m : ℝ) + 2 * (m : ℝ) / 5 + 2 * ((m : ℝ) / 32) = (m : ℝ) * (46.8 / 32) by ring,
          show (3 / 2 : ℝ) * m = (m : ℝ) * (48 / 32) by ring]
        gcongr
        norm_num
      have hLHS_le : (m : ℝ) + 2 * (m : ℝ) / Real.sqrt 32 + 2 * ((m : ℝ) / 32) ≤
          (3 / 2 : ℝ) * m := by linarith
      have hRsq : R ^ 2 ≤ κ ^ 2 / 2 := by
        have := pow_le_pow_left₀ hR₀ hR 2
        rwa [div_pow, Real.sq_sqrt zero_le_two] at this
      have hκ_lower : (3 / 2 : ℝ) * m * κ ^ 2 ≤ 2 * m * κ ^ 2 - m * R ^ 2 := by nlinarith
      have hsum_le : ∑ r : Fin m, ⟪W₀ r, v a⟫ ^ 2 ≤ κ ^ 2 * ∑ r : Fin m, Z r W₀ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hid : ⟪W₀ r, v a⟫ ^ 2 = ‖v a‖ ^ 2 * (κ ^ 2 * Z r W₀ ^ 2) := by
          have hv_eq : ⟪W₀ r, v a⟫ = ‖v a‖ * (κ * Z r W₀) := by
            simp only [Z, u, real_inner_comm (W₀ r) (v a), real_inner_smul_left]
            field_simp [hκ.ne', (norm_pos_iff.mpr hva).ne']
          rw [hv_eq]; ring
        rw [hid]
        have hnorm_sq : ‖v a‖ ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (norm_nonneg (v a)) (hv a) 2
        exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg κ) (sq_nonneg _)) hnorm_sq
      have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ
      have hlt_κ : (3 / 2 : ℝ) * m * κ ^ 2 < κ ^ 2 * ∑ r : Fin m, Z r W₀ ^ 2 :=
        hκ_lower.trans_lt (hW₀.trans_le hsum_le)
      have hlt_std : (3 / 2 : ℝ) * m < ∑ r : Fin m, Z r W₀ ^ 2 := by nlinarith
      linarith
    exact (measureReal_mono hsub).trans htail
  calc
    (weightInitMeasure m d κ).real (⋃ a : ι, B a)
      ≤ ∑ a : ι, (weightInitMeasure m d κ).real (B a) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ _a : ι, Real.exp (-((m : ℝ) / 32)) := Finset.sum_le_sum fun a _ ↦ hsingle a
    _ = (Fintype.card ι : ℝ) * Real.exp (-((m : ℝ) / 32)) := by simp

/-- Patch-level specialization of Lemma D.3 (`\label{init_inner_prod_bound}`, used in
Appendix D.4): with probability at least $1 - n p e^{-m/32}$,
$\sum_{r=1}^m \sum_{i=1}^n \sum_{j=1}^p \langle \hat{\mathbf{x}}_i^{(j)}, \mathbf{w}_{0,r}
\rangle^2 \le 2 m n p \kappa^2 - m n p R^2 \le 2 m n p \kappa^2$. -/
theorem prob_forall_sum_sq_inner_patched_le {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {κ R : ℝ} (hκ : 0 < κ) (hR₀ : 0 ≤ R) (hR : R ≤ κ / Real.sqrt 2) :
    1 - (n * p : ℝ) * Real.exp (-((m : ℝ) / 32)) ≤
      (weightInitMeasure m d κ).real
        {W₀ | ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
          2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2} := by
  have hbase := prob_forall_sum_sq_inner_le (ι := Fin n × Fin p) (m := m)
    (fun q ↦ X q.1 q.2) (fun q ↦ hX q.1 q.2) hκ hR₀ hR
  have hsub : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ q : Fin n × Fin p, ∑ r : Fin m, ⟪W₀ r, X q.1 q.2⟫ ^ 2 ≤ 2 * m * κ ^ 2 - m * R ^ 2} ⊆
      {W₀ | ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
        2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2} := by
    intro W₀ hW₀
    simp only [Set.mem_ofPred_eq] at hW₀ ⊢
    have hsum_comm : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 =
        ∑ q : Fin n × Fin p, ∑ r : Fin m, ⟪W₀ r, X q.1 q.2⟫ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_comm]
    rw [hsum_comm]
    calc
      ∑ q : Fin n × Fin p, ∑ r : Fin m, ⟪W₀ r, X q.1 q.2⟫ ^ 2
        ≤ ∑ _q : Fin n × Fin p, (2 * m * κ ^ 2 - m * R ^ 2) :=
          Finset.sum_le_sum fun q _ ↦ hW₀ q
      _ = 2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  have hcard : (Fintype.card (Fin n × Fin p) : ℝ) = (n * p : ℝ) := by simp [Fintype.card_prod]
  rw [hcard] at hbase
  exact hbase.trans (measureReal_mono hsub)

end

end Papers.arxiv_2210_16105
