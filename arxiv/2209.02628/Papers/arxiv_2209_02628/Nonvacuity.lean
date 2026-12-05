module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2209_02628.Counterexample
public import Papers.arxiv_2209_02628.GaussianKernel
public import Papers.arxiv_2209_02628.MainTheorem

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Unconditional Joint Non-Vacuity Witnesses for Theorem 1 (`MainTheorem`)

Unconditional joint non-vacuity witnesses under standard Lean axioms for:
1. `theorem_w_good_event_and_prob_of_assumption1` and `theorem_w_good_event_and_prob` on the
   1D Brownian motion setup of `Counterexample.lean` (`N ≥ 1`);
2. `theorem_w_of_ae_pseudoinv_bound` on a 1D compactly supported smooth transport model
   $p(x, t) = c_0^{-1}\varphi(x_0 - t)$ with uniform a.s. pseudoinverse bound $\le 3/2$;
3. `theorem_w_of_ae_pseudoinv_bound_of_assumption1` on the same 1D compactly supported smooth
   transport model ($U = \mathbb{R}$, $C^{\alpha+1}$ temporal smoothness and uniform derivative
   bounds).
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory LinearMultistep Filter Set
open scoped BigOperators NNReal ENNReal Matrix Matrix.Norms.Operator Topology

/-! ### 0. Shared Marginal and Time-Grid Helpers -/

private lemma fin_two_cases (l : Fin 2) : l = 0 ∨ l = 1 := by fin_cases l <;> simp
private lemma times_mem_half (l : Fin 2) : (![0, 1 / 2] : Fin 2 → ℝ) l ∈ Icc (0 : ℝ) 1 := by
  fin_cases l <;> norm_num
private lemma times_step_half (i : Fin (2 - 1)) (j : Fin (1 + 1)) :
    (![0, 1 / 2] : Fin 2 → ℝ) ⟨i.1 + j.1, by omega⟩ =
      (![0, 1 / 2] : Fin 2 → ℝ) ⟨i.1, by omega⟩ + (j : ℝ) * (1 / 2) := by
  fin_cases i; fin_cases j <;> norm_num
private lemma ceSamples_meas (N : ℕ) (l : Fin 2) (n : Fin N) :
    Measurable fun ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ) ↦ ceSamples ω l n := by
  rcases fin_two_cases l with rfl | rfl
  · simp_rw [ceSamples_zero]; exact (measurable_pi_apply n).comp measurable_fst
  · simp_rw [ceSamples_one]; exact (measurable_pi_apply n).comp measurable_snd
private lemma integral_fin1_eq (g : ℝ → ℝ) : (∫ x : Fin 1 → ℝ, g (x 0)) = ∫ z : ℝ, g z :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g

private lemma linfty_opNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C) :
    ‖B‖ ≤ C ↔ ∀ r : m, ∑ c : n, |B r c| ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  lift C to ℝ≥0 using hC
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, NNReal.coe_sum,
    coe_nnNorm, Real.norm_eq_abs]

private lemma indepFun_comp_mp {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    {f : Ω' → α} {g : Ω' → β} (hmp : MeasurePreserving φ P Q) (hf : Measurable f)
    (hg : Measurable g) (hind : IndepFun f g Q) :
    IndepFun (fun ω ↦ f (φ ω)) (fun ω ↦ g (φ ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro s t hs ht
  have hs' := hs.preimage hf; have ht' := ht.preimage hg
  calc P ((fun ω ↦ f (φ ω)) ⁻¹' s ∩ (fun ω ↦ g (φ ω)) ⁻¹' t)
      = Q (f ⁻¹' s ∩ g ⁻¹' t) := hmp.measure_preimage (hs'.inter ht').nullMeasurableSet
    _ = Q (f ⁻¹' s) * Q (g ⁻¹' t) := hind s t hs ht
    _ = P ((fun ω ↦ f (φ ω)) ⁻¹' s) * P ((fun ω ↦ g (φ ω)) ⁻¹' t) := by
        rw [← hmp.measure_preimage hs'.nullMeasurableSet,
          ← hmp.measure_preimage ht'.nullMeasurableSet]; rfl

private lemma prod_pi_samples_indep_and_law {N : ℕ}
    (ν₀ ν₁ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    let P := (Measure.pi fun _ : Fin N ↦ ν₀).prod (Measure.pi fun _ : Fin N ↦ ν₁)
    (∀ l : Fin 2, Pairwise fun n₁ n₂ : Fin N ↦
      IndepFun (fun ω ↦ ceSamples ω l n₁) (fun ω ↦ ceSamples ω l n₂) P) ∧
    (∀ (l : Fin 2) (n : Fin N),
      Measure.map (fun ω ↦ ceSamples ω l n) P = if l = 0 then ν₀ else ν₁) := by
  intro P
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦ ν₀) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦ ν₁) := inferInstance
  refine ⟨fun l n₁ n₂ hne ↦ ?_, fun l n ↦ ?_⟩
  · rcases fin_two_cases l with rfl | rfl <;> [simp_rw [ceSamples_zero]; simp_rw [ceSamples_one]]
    · exact indepFun_comp_mp measurePreserving_fst (measurable_pi_apply n₁)
        (measurable_pi_apply n₂)
        ((iIndepFun_pi (μ := fun _ : Fin N ↦ ν₀) (fun _ ↦ aemeasurable_id)).indepFun hne)
    · exact indepFun_comp_mp measurePreserving_snd (measurable_pi_apply n₁)
        (measurable_pi_apply n₂)
        ((iIndepFun_pi (μ := fun _ : Fin N ↦ ν₁) (fun _ ↦ aemeasurable_id)).indepFun hne)
  · rcases fin_two_cases l with rfl | rfl
    · simp only [↓reduceIte]; simp_rw [ceSamples_zero]
      change Measure.map ((Function.eval n) ∘ Prod.fst) P = ν₀
      rw [← Measure.map_map (measurable_pi_apply n) measurable_fst, measurePreserving_fst.map_eq,
        (measurePreserving_eval (μ := fun _ : Fin N ↦ ν₀) n).map_eq]
    · simp only [one_ne_zero, ↓reduceIte]; simp_rw [ceSamples_one]
      change Measure.map ((Function.eval n) ∘ Prod.snd) P = ν₁
      rw [← Measure.map_map (measurable_pi_apply n) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (μ := fun _ : Fin N ↦ ν₁) n).map_eq]

/-! ### 1. Brownian Motion Non-Vacuity Witness (Repair 1A) -/

private noncomputable def ceRaw (z s : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹ * Real.exp (-z ^ 2 / (2 * (1 + 2 * s)))
private noncomputable def ceDt1 (z s : ℝ) : ℝ :=
  (z ^ 2 / (1 + 2 * s) ^ 2 - (1 + 2 * s)⁻¹) * ceRaw z s
private noncomputable def ceDt2 (z s : ℝ) : ℝ :=
  (z ^ 4 / (1 + 2 * s) ^ 4 - 6 * z ^ 2 / (1 + 2 * s) ^ 3 + 3 / (1 + 2 * s) ^ 2) * ceRaw z s
private lemma ceDensity_eq_ceRaw {x : Fin 1 → ℝ} {s : ℝ} (hs : -1 / 2 < s) :
    ceDensity x s = ceRaw (x 0) s := by
  rw [ceDensity_apply, gaussianPDFReal_def, ceRaw, Real.coe_toNNReal _ (by linarith)]; simp

private lemma hasDerivAt_ceRaw (z : ℝ) {s : ℝ} (hs : -1 / 2 < s) :
    HasDerivAt (ceRaw z) (ceDt1 z s) s := by
  have hv : 0 < 1 + 2 * s := by linarith
  have hh : 0 < 2 * Real.pi * (1 + 2 * s) := by positivity
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (1 + 2 * s)) := Real.sqrt_pos.mpr hh
  have hv_d : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 s :=
    (((hasDerivAt_id s).const_mul 2).const_add 1).congr_deriv (by ring)
  have hsq_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * Real.pi * (1 + 2 * u)))
      (1 / (2 * Real.sqrt (2 * Real.pi * (1 + 2 * s))) * (4 * Real.pi)) s :=
    ((Real.hasDerivAt_sqrt hh.ne').comp s (hv_d.const_mul (2 * Real.pi))).congr_deriv (by ring)
  have hinv : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi * (1 + 2 * u)))⁻¹)
      (-(1 + 2 * s)⁻¹ * (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹) s := by
    refine (hsq_d.inv hsq_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (2 * Real.pi * (1 + 2 * s)) ^ 2 = 2 * Real.pi * (1 + 2 * s) :=
      Real.sq_sqrt hh.le
    field_simp [hsq_pos.ne', hv.ne', Real.pi_ne_zero]; rw [hsq]; ring
  have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + 2 * u)) 4 s :=
    (hv_d.const_mul 2).congr_deriv (by ring)
  have harg : HasDerivAt (fun u : ℝ ↦ -z ^ 2 / (2 * (1 + 2 * u))) (z ^ 2 / (1 + 2 * s) ^ 2) s :=
    ((hasDerivAt_const s (-z ^ 2)).div hden (by positivity)).congr_deriv
      (by field_simp [hv.ne']; ring)
  exact (hinv.mul harg.exp).congr_deriv (by simp only [ceDt1, ceRaw]; ring)

private lemma hasDerivAt_ceDt1 (z : ℝ) {s : ℝ} (hs : -1 / 2 < s) :
    HasDerivAt (ceDt1 z) (ceDt2 z s) s := by
  have hv : 0 < 1 + 2 * s := by linarith
  have hv_d : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 s :=
    (((hasDerivAt_id s).const_mul 2).const_add 1).congr_deriv (by ring)
  have hsq : HasDerivAt (fun u : ℝ ↦ (1 + 2 * u) ^ 2) (4 * (1 + 2 * s)) s :=
    (hv_d.pow 2).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u : ℝ ↦ z ^ 2 / (1 + 2 * u) ^ 2) (-4 * z ^ 2 / (1 + 2 * s) ^ 3) s :=
    ((hasDerivAt_const s (z ^ 2)).div hsq (pow_pos hv 2).ne').congr_deriv
      (by field_simp [hv.ne']; ring)
  refine ((h1.sub (hv_d.inv hv.ne')).mul (hasDerivAt_ceRaw z hs)).congr_deriv ?_
  simp only [ceDt1, ceDt2, Pi.sub_apply, Pi.inv_apply]; field_simp [hv.ne']; ring

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg, mul_comm, ← div_eq_inv_mul]
  exact (div_le_one (Real.exp_pos u)).mpr (by linarith [Real.add_one_le_exp u])

private lemma ceDensity_contDiffOn_and_dom :
    (∀ x : Fin 1 → ℝ, ContDiffOn ℝ (1 + 1 : ℕ) (ceDensity x) (Ioo (-1 / 4 : ℝ) 2)) ∧
    (∀ j, 1 ≤ j → j ≤ 1 + 1 → ∀ x : Fin 1 → ℝ, ∀ t ∈ Ioo (-1 / 4 : ℝ) 2,
      |iteratedDeriv j (ceDensity x) t| ≤ 6892) := by
  let U : Set ℝ := Ioo (-1 / 4 : ℝ) 2
  have hcd : ∀ x : Fin 1 → ℝ, ContDiffOn ℝ (1 + 1 : ℕ) (ceDensity x) U := fun x ↦ by
    have hv : ContDiffOn ℝ (2 : ℕ) (fun s : ℝ ↦ 1 + 2 * s) U :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    have hsqrt := (((contDiffOn_const (c := 2 * Real.pi)).mul hv).sqrt fun s hs ↦
      (mul_pos (by positivity) (by linarith [hs.1])).ne').inv fun s hs ↦
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith [hs.1]))).ne'
    have hexp := (contDiffOn_const (c := -(x 0) ^ 2).div
      ((contDiffOn_const (c := 2)).mul hv) fun s hs ↦ by linarith [hs.1]).exp
    exact (hsqrt.mul hexp).congr fun s hs ↦ ceDensity_eq_ceRaw (by linarith [hs.1])
  refine ⟨hcd, fun j hj1 hj2 x t ht ↦ ?_⟩
  set v : ℝ := 1 + 2 * t with hv_def; set y : ℝ := (x 0) ^ 2 / (2 * v) with hy_def
  have hv_lo : (1 / 2 : ℝ) ≤ v := by rw [hv_def]; linarith [ht.1]
  have hv_hi : v ≤ 5 := by rw [hv_def]; linarith [ht.2]
  have hv_pos : 0 < v := by linarith
  have hy : 0 ≤ y := by rw [hy_def]; positivity
  have he0 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have he1 : y * Real.exp (-y) ≤ 1 := mul_exp_neg_le_one y
  have he2 : y ^ 2 * Real.exp (-y) ≤ 4 := by
    calc y ^ 2 * Real.exp (-y) = 4 * ((y / 2) * Real.exp (-(y / 2))) ^ 2 := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show -(y / 2) + -(y / 2) = -y by ring]
          ring
      _ ≤ 4 * 1 ^ 2 := by gcongr; exact mul_exp_neg_le_one (y / 2)
      _ = 4 := by norm_num
  have hz2 : (x 0) ^ 2 * Real.exp (-y) ≤ 10 := by
    rw [show (x 0) ^ 2 = 2 * v * y by rw [hy_def]; field_simp [hv_pos.ne']]
    nlinarith [mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 2 * v)]
  have hz4 : (x 0) ^ 4 * Real.exp (-y) ≤ 400 := by
    rw [show (x 0) ^ 4 = 4 * v ^ 2 * y ^ 2 by rw [hy_def]; field_simp [hv_pos.ne']; ring]
    nlinarith [mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 4 * v ^ 2),
      show v ^ 2 ≤ 25 by nlinarith]
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * v := by nlinarith [Real.two_le_pi]
  have hsqrt_le : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hpi)
  have hraw_eq : ceRaw (x 0) t = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y) := by
    rw [ceRaw, ← hv_def, neg_div, ← hy_def]
  have hv_inv : ∀ k : ℕ, (v ^ k)⁻¹ ≤ (2 : ℝ) ^ k := fun k ↦ by
    rw [inv_le_comm₀ (pow_pos hv_pos k) (by positivity)]
    calc ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]
      _ ≤ v ^ k := pow_le_pow_left₀ (by norm_num) hv_lo k
  have hv1 : v⁻¹ ≤ 2 := by simpa using hv_inv 1
  have hv2 : (v ^ 2)⁻¹ ≤ 4 := (hv_inv 2).trans (by norm_num)
  have hv3 : (v ^ 3)⁻¹ ≤ 8 := (hv_inv 3).trans (by norm_num)
  have hv4 : (v ^ 4)⁻¹ ≤ 16 := (hv_inv 4).trans (by norm_num)
  have hsub_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a - b| ≤ a + b := fun a b ha hb ↦ by
    simpa [sub_eq_add_neg, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le a (-b)
  have hmem : U ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  interval_cases j
  · have hd : HasDerivAt (ceDensity x) (ceDt1 (x 0) t) t :=
      (hasDerivAt_ceRaw (x 0) (by linarith [ht.1])).congr_of_eventuallyEq
        (by filter_upwards [hmem] with s hs; exact ceDensity_eq_ceRaw (by linarith [hs.1]))
    rw [iteratedDeriv_one, hd.deriv, ceDt1, ← hv_def, hraw_eq, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y))]
    have hmul : |(x 0) ^ 2 / v ^ 2 - v⁻¹| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y)) ≤
        (v ^ 2)⁻¹ * ((x 0) ^ 2 * Real.exp (-y)) + v⁻¹ * Real.exp (-y) := by
      calc _ ≤ ((x 0) ^ 2 / v ^ 2 + v⁻¹) * (1 * Real.exp (-y)) := mul_le_mul
              (hsub_le _ _ (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = _ := by ring
    linarith [mul_le_mul hv2 hz2 (by positivity) (by norm_num),
      mul_le_mul hv1 he0 (by positivity) (by norm_num)]
  · have hd1 : deriv (ceDensity x) =ᶠ[𝓝 t] ceDt1 (x 0) := by
      filter_upwards [hmem] with s hs
      exact ((hasDerivAt_ceRaw (x 0) (by linarith [hs.1])).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hs] with w hw
            exact ceDensity_eq_ceRaw (by linarith [hw.1]))).deriv
    have hd2 : HasDerivAt (deriv (ceDensity x)) (ceDt2 (x 0) t) t :=
      (hasDerivAt_ceDt1 (x 0) (by linarith [ht.1])).congr_of_eventuallyEq hd1
    have hpoly2 : |(x 0) ^ 4 / v ^ 4 - 6 * (x 0) ^ 2 / v ^ 3 + 3 / v ^ 2| ≤
        (x 0) ^ 4 / v ^ 4 + 6 * (x 0) ^ 2 / v ^ 3 + 3 / v ^ 2 := by
      calc _ ≤ |(x 0) ^ 4 / v ^ 4 - 6 * (x 0) ^ 2 / v ^ 3| + |3 / v ^ 2| := abs_add_le _ _
        _ ≤ ((x 0) ^ 4 / v ^ 4 + 6 * (x 0) ^ 2 / v ^ 3) + 3 / v ^ 2 := add_le_add
            (hsub_le _ _ (by positivity) (by positivity))
            (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / v ^ 2)])
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, ceDt2, ← hv_def, hraw_eq, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y))]
    have hmul : |(x 0) ^ 4 / v ^ 4 - 6 * (x 0) ^ 2 / v ^ 3 + 3 / v ^ 2| *
          ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y)) ≤
        (v ^ 4)⁻¹ * ((x 0) ^ 4 * Real.exp (-y)) +
          6 * (v ^ 3)⁻¹ * ((x 0) ^ 2 * Real.exp (-y)) + 3 * (v ^ 2)⁻¹ * Real.exp (-y) := by
      calc _ ≤ ((x 0) ^ 4 / v ^ 4 + 6 * (x 0) ^ 2 / v ^ 3 + 3 / v ^ 2) * (1 * Real.exp (-y)) :=
              mul_le_mul hpoly2 (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le)
                (by positivity) (by positivity)
        _ = _ := by ring
    linarith [mul_le_mul hv4 hz4 (by positivity) (by norm_num),
      mul_le_mul hv3 hz2 (by positivity) (by norm_num),
      mul_le_mul hv2 he0 (by positivity) (by norm_num)]

private lemma ceSamples_indep_and_law (N : ℕ) :
    (∀ l : Fin 2, Pairwise fun n₁ n₂ : Fin N ↦
      IndepFun (fun ω ↦ ceSamples ω l n₁) (fun ω ↦ ceSamples ω l n₂) (ceMeasure N (1 / 2))) ∧
    (∀ (l : Fin 2) (n : Fin N),
      Measure.map (fun ω ↦ ceSamples ω l n) (ceMeasure N (1 / 2)) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (ceDensity x ((![0, 1 / 2] : Fin 2 → ℝ) l)))) := by
  let v₀ : ℝ≥0 := 1; let v₁ : ℝ≥0 := Real.toNNReal (1 + 2 * (1 / 2))
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by
    have : (v₁ : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _ (by norm_num)] at this; norm_num at this
  have hsing : ∀ v : ℝ≥0, IsProbabilityMeasure (ceSingleMeasure v) := fun v ↦ by
    rw [ceSingleMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
      inferInstance
  have := hsing v₀; have := hsing v₁
  have hsingle_eq : ∀ (v : ℝ≥0) (t : ℝ), v ≠ 0 → Real.toNNReal (1 + 2 * t) = v →
      ceSingleMeasure v =
        volume.withDensity (fun x : Fin 1 → ℝ ↦ ENNReal.ofReal (ceDensity x t)) := by
    intro v t hv hvt
    have hes : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm : ℝ → Fin 1 → ℝ) = fun z _ ↦ z := rfl
    rw [ceSingleMeasure_def, gaussianReal_of_var_ne_zero 0 hv, ← hes,
      MeasurableEquiv.map_withDensity, ((volume_preserving_funUnique (Fin 1) ℝ).symm).map_eq]
    congr 1; ext x; rw [gaussianPDF_def, ceDensity_apply, hvt]; rfl
  obtain ⟨hi, hl⟩ := prod_pi_samples_indep_and_law (N :=
    N) (ceSingleMeasure v₀) (ceSingleMeasure v₁)
  rw [ceMeasure_def, ceSnapshotMeasure_def, ceSnapshotMeasure_def]; refine ⟨hi, fun l n ↦ ?_⟩
  rcases fin_two_cases l with rfl | rfl
  · rw [hl 0 n]; simp only [↓reduceIte, Matrix.cons_val_zero]
    exact hsingle_eq v₀ 0 one_ne_zero (by simp [v₀])
  · rw [hl 1 n]; simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hsingle_eq v₁ (1 / 2) hv₁_ne rfl

private lemma ce_shared_hyps :
    let ψ : Fin 2 → SchwartzMap (Fin 1 → ℝ) ℝ := fun m ↦
      gaussianSchwartz (ceRho m) (ceGamma m) (by intro _; norm_num [ceGamma_apply])
    (∀ j : Fin 1, Measurable (ceBasis j)) ∧
    (∀ t : ℝ, Measurable (fun x : Fin 1 → ℝ ↦ ceDensity x t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Fin 1 → ℝ ↦ ceDensity x t) volume) ∧
    (∀ m : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1,
      weakResidual (fun y _ ↦ evalDrift ceBasis ceZetaStar y)
        (fun y _ ↦ evalDiffusion ceBasis ceZetaStar y) ceDensity (ψ m) s = 0) := by
  intro ψ
  have hψ_eq : (fun m : Fin 2 ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) = cePsi := by
    ext m x; simp [ψ, cePsi_apply]
  have hμ_eq : (fun y _ ↦ evalDrift ceBasis ceZetaStar y) = ceMu := by
    ext x t i; simp [evalDrift_apply, ceBasis_apply, ceZetaStar_inl, ceMu_apply]
  have hD_eq : (fun y _ ↦ evalDiffusion ceBasis ceZetaStar y) = ceD := by
    ext x t r s; simp [evalDiffusion_apply, ceBasis_apply, ceZetaStar_inr, ceD_apply]
  refine ⟨fun _ ↦ by simp_rw [ceBasis_def]; exact measurable_const, fun t ↦ by
      simp_rw [ceDensity_apply]
      exact (by unfold gaussianPDFReal; fun_prop :
        Continuous (gaussianPDFReal 0 (Real.toNNReal (1 + 2 * t)))).measurable.comp
        (measurable_pi_apply (0 : Fin 1)),
    fun t _ ↦ by
      simp_rw [ceDensity_apply]
      exact ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
        (integrable_gaussianPDFReal 0 _),
    fun m s hs ↦ by rw [hμ_eq, hD_eq,
      congrFun hψ_eq m]; exact ceDensity_weakResidual_eq_zero m hs.1⟩

/-- Unconditional joint non-vacuity witness for `theorem_w_good_event_and_prob_of_assumption1`
on the 1D Brownian motion setup (`Counterexample.lean`), with `ceZetaStar (Sum.inr (0, 0, 0)) =
  1`. -/
theorem theorem_w_good_event_and_prob_of_assumption1_nonvacuity :
    let ψ : Fin 2 → SchwartzMap (Fin 1 → ℝ) ℝ := fun m ↦
      gaussianSchwartz (ceRho m) (ceGamma m) (by intro _; norm_num [ceGamma_apply])
    let C₂ : ℝ := ‖(cePopA (1 / 2)).pinv‖
    ceZetaStar (Sum.inr (0, 0, 0)) = 1 ∧ 0 ≤ C₂ ∧
    ∃ C₀ ≥ 0, ∃ C' ≥ 0, ∀ (N : ℕ), 1 ≤ N →
      let P := ceMeasure N (1 / 2)
      let A : ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) →
          Matrix (Fin 2 × Fin (2 - 1)) (CoeffIdx 1 1) ℝ :=
        fun ω ↦ stackedMatrix bdf1 ceBasis (ceSamples ω) (fun m ↦ (ψ m : (Fin 1 → ℝ) → ℝ))
      let ζhat : ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) → CoeffIdx 1 1 → ℝ :=
        fun ω ↦ (A ω).pinv.mulVec
          (stackedRhs bdf1 (ceSamples ω) (fun m ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) (1 / 2))
      let E_good : Set ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :=
        {ω | Function.Injective (A ω).mulVec ∧ ‖(A ω).pinv‖ ≤ 2 * C₂}
      P.real E_goodᶜ ≤ C₀ / (N : ℝ) ∧
      ∫ ω, indicator E_good (fun ω ↦ ‖ζhat ω - ceZetaStar‖) ω ∂P ≤
        2 * C₂ * C' * (1 / (Real.sqrt (N : ℝ) * (1 / 2)) + (1 / 2 : ℝ) ^ 1) ∧
      ∀ ε : ℝ, 0 < ε → P.real {ω | ε ≤ ‖ζhat ω - ceZetaStar‖} ≤
        C₀ / (N : ℝ) +
          (2 * C₂ * C' / ε) * (1 / (Real.sqrt (N : ℝ) * (1 / 2)) + (1 / 2 : ℝ) ^ 1) := by
  intro ψ C₂
  have hψ_eq : (fun m : Fin 2 ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) = cePsi := by
    ext m x; simp [ψ, cePsi_apply]
  obtain ⟨hbm, hp_meas, hp_int, hweak⟩ := ce_shared_hyps
  obtain ⟨hp_cd, hp_dom⟩ := ceDensity_contDiffOn_and_dom
  obtain ⟨C₀, hC₀, C', hC', hmain⟩ := theorem_w_good_event_and_prob_of_assumption1 bdf1 le_rfl
    isConsistentOfOrder_bdf1 ceBasis hbm ceBasis_hasAlgebraicGrowth ceZetaStar ceDensity ψ
    (T := 1) (K := 6892) (C₂ := C₂) zero_le_one (by norm_num) (norm_nonneg _) isOpen_Ioo
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x t ht ↦ (ceDensity_integral_eq_one ht.1).1 x) (fun t _ ↦ hp_meas t)
    (fun t _ ↦ (hp_meas t).aestronglyMeasurable) hp_cd hp_int hp_dom hweak
  refine ⟨ceZetaStar_inr (0, 0, 0), norm_nonneg _, C₀, hC₀, C', hC', fun N hN ↦ ?_⟩
  have := isProbabilityMeasure_ceMeasure N (1 / 2); obtain ⟨hsi, hsl⟩ := ceSamples_indep_and_law N
  have hpop : popStackedMatrix bdf1 ceBasis ceDensity ![0, 1 / 2]
      (fun m ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) = cePopA (1 / 2) := by rw [hψ_eq, cePopA_def]
  exact hmain (ceMeasure N (1 / 2)) ![0, 1 / 2] ceSamples (Δt := 1 / 2) hN (by norm_num)
    (by norm_num) times_mem_half times_step_half (ceSamples_meas N) hsi hsl
    (by rw [hpop]; exact cePopA_injective (by norm_num)) (by rw [hpop])

/-- Direct unconditional non-vacuity witness for `theorem_w_good_event_and_prob` on the 1D
Brownian motion setup (`Counterexample.lean`), deriving density-expectation regularity via
`densityExpectation_regularity_of_timeDeriv_of_Icc`. -/
theorem theorem_w_good_event_and_prob_nonvacuity :
    let ψ : Fin 2 → SchwartzMap (Fin 1 → ℝ) ℝ := fun m ↦
      gaussianSchwartz (ceRho m) (ceGamma m) (by intro _; norm_num [ceGamma_apply])
    let C₂ : ℝ := ‖(cePopA (1 / 2)).pinv‖
    ceZetaStar (Sum.inr (0, 0, 0)) = 1 ∧ 0 ≤ C₂ ∧
    ∃ C₀ ≥ 0, ∃ C' ≥ 0, ∀ (N : ℕ), 1 ≤ N →
      let P := ceMeasure N (1 / 2)
      let A : ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) →
          Matrix (Fin 2 × Fin (2 - 1)) (CoeffIdx 1 1) ℝ :=
        fun ω ↦ stackedMatrix bdf1 ceBasis (ceSamples ω) (fun m ↦ (ψ m : (Fin 1 → ℝ) → ℝ))
      let ζhat : ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) → CoeffIdx 1 1 → ℝ :=
        fun ω ↦ (A ω).pinv.mulVec
          (stackedRhs bdf1 (ceSamples ω) (fun m ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) (1 / 2))
      let E_good : Set ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :=
        {ω | Function.Injective (A ω).mulVec ∧ ‖(A ω).pinv‖ ≤ 2 * C₂}
      P.real E_goodᶜ ≤ C₀ / (N : ℝ) ∧
      ∫ ω, indicator E_good (fun ω ↦ ‖ζhat ω - ceZetaStar‖) ω ∂P ≤
        2 * C₂ * C' * (1 / (Real.sqrt (N : ℝ) * (1 / 2)) + (1 / 2 : ℝ) ^ 1) ∧
      ∀ ε : ℝ, 0 < ε → P.real {ω | ε ≤ ‖ζhat ω - ceZetaStar‖} ≤
        C₀ / (N : ℝ) +
          (2 * C₂ * C' / ε) * (1 / (Real.sqrt (N : ℝ) * (1 / 2)) + (1 / 2 : ℝ) ^ 1) := by
  intro ψ C₂
  have hψ_eq : (fun m : Fin 2 ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) = cePsi := by
    ext m x; simp [ψ, cePsi_apply]
  obtain ⟨hbm, hp_meas, hp_int, hweak⟩ := ce_shared_hyps
  obtain ⟨hp_cd, hp_dom⟩ := ceDensity_contDiffOn_and_dom
  have hreg := fun m : Fin 2 ↦ densityExpectation_regularity_of_timeDeriv_of_Icc
    ceDensity (ψ m) 1 (T := 1) (K := 6892) zero_le_one (by norm_num) isOpen_Ioo
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ ↦ (hp_meas t).aestronglyMeasurable) hp_cd hp_int hp_dom
  have hL1 : ∀ m : Fin 2, ∫ x : Fin 1 → ℝ, |(ψ m) x| = 1 := fun m ↦ by
    have heq : (fun x : Fin 1 → ℝ ↦ |(ψ m) x|) =
        fun x ↦ |gaussianKernel (ceRho m) (ceGamma m) x| := funext fun x ↦ by simp [ψ]
    rw [heq]; exact integral_abs_gaussianKernel_eq_one _ _ (fun _ ↦ by norm_num [ceGamma_apply])
  obtain ⟨C₀, hC₀, C', hC', hmain⟩ := theorem_w_good_event_and_prob bdf1 le_rfl
    isConsistentOfOrder_bdf1 ceBasis hbm ceBasis_hasAlgebraicGrowth ceZetaStar ceDensity ψ
    (T := 1) (M_bound := 6892) (C₂ := C₂) zero_le_one (norm_nonneg _)
    (fun x t ht ↦ (ceDensity_integral_eq_one ht.1).1 x) (fun t _ ↦ hp_meas t) hweak
    (fun m ↦ (hreg m).1) (fun m ↦ (hreg m).2.1)
    (fun m s hs ↦ by simpa [hL1 m] using (hreg m).2.2.2 s hs)
  refine ⟨ceZetaStar_inr (0, 0, 0), norm_nonneg _, C₀, hC₀, C', hC', fun N hN ↦ ?_⟩
  have := isProbabilityMeasure_ceMeasure N (1 / 2); obtain ⟨hsi, hsl⟩ := ceSamples_indep_and_law N
  have hpop : popStackedMatrix bdf1 ceBasis ceDensity ![0, 1 / 2]
      (fun m ↦ (ψ m : (Fin 1 → ℝ) → ℝ)) = cePopA (1 / 2) := by rw [hψ_eq, cePopA_def]
  exact hmain (ceMeasure N (1 / 2)) ![0, 1 / 2] ceSamples (Δt := 1 / 2) hN (by norm_num)
    (by norm_num) times_mem_half times_step_half (ceSamples_meas N) hsi hsl
    (by rw [hpop]; exact cePopA_injective (by norm_num)) (by rw [hpop])

/-! ### 2. Compactly Supported 1D Transport Non-Vacuity Witness (Repair 1B) -/

/-- Smooth bump on $\mathbb{R}$ equal to $1$ on $[-1/4, 1/4]$ and supported in $[-1/2, 1/2]$. -/
noncomputable def tpBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
private lemma tpBump_rIn : tpBump.rIn = 1 / 4 := rfl
private lemma tpBump_rOut : tpBump.rOut = 1 / 2 := rfl

/-- Normalization constant $c_0 = \int_{\mathbb{R}} \varphi(z)\,dz > 0$ for the bump density. -/
noncomputable def tpNormConst : ℝ := ∫ z : ℝ, (tpBump : ℝ → ℝ) z

private lemma tpNormConst_pos : 0 < tpNormConst := by
  have hint : Integrable (tpBump : ℝ → ℝ) volume :=
    tpBump.continuous.integrable_of_hasCompactSupport tpBump.hasCompactSupport
  have hset : ∫ z in Icc (-1 / 4 : ℝ) (1 / 4), (tpBump : ℝ → ℝ) z = 1 / 2 := by
    have heq : EqOn (tpBump : ℝ → ℝ) (fun _ ↦ 1) (Icc (-1 / 4 : ℝ) (1 / 4)) := fun z hz ↦
      tpBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, tpBump_rIn]
        exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hle : (1 / 2 : ℝ) ≤ tpNormConst := by
    rw [← hset]; exact setIntegral_le_integral hint (Filter.Eventually.of_forall tpBump.nonneg')
  linarith

/-- Normalized compactly supported smooth transport density $p(x, t) = c_0^{-1}\varphi(x_0 - t)$. -/
@[expose] noncomputable def tpDensity (x : Fin 1 → ℝ) (t : ℝ) : ℝ :=
  tpNormConst⁻¹ * tpBump (x 0 - t)
@[simp] lemma tpDensity_apply (x : Fin 1 → ℝ) (t : ℝ) :
    tpDensity x t = tpNormConst⁻¹ * tpBump (x 0 - t) := rfl

/-- Constant dictionary $\Lambda_0(x) = 1$ for the 1D transport witness. -/
@[expose] def tpLambda : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
lemma tpLambda_def : tpLambda = fun _ _ ↦ 1 := rfl
@[simp] lemma tpLambda_apply (j : Fin 1) (x : Fin 1 → ℝ) : tpLambda j x = 1 := rfl

/-- True coefficient vector $\boldsymbol{\zeta}^\star = (1, 0)$ (unit drift, zero diffusion). -/
@[expose] def tpZetaStar : CoeffIdx 1 1 → ℝ | Sum.inl _ => 1 | Sum.inr _ => 0
@[simp] lemma tpZetaStar_inl (p : Fin 1 × Fin 1) : tpZetaStar (Sum.inl p) = 1 := rfl
@[simp] lemma tpZetaStar_inr (p : Fin 1 × Fin 1 × Fin 1) : tpZetaStar (Sum.inr p) = 0 := rfl

private noncomputable def tpCutoff : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
private noncomputable def tpPsiFun1D (m : Fin 2) (z : ℝ) : ℝ :=
  tpCutoff z * (if m = 0 then z else z ^ 2)

private lemma tpPsiFun_hasCompactSupport (m : Fin 2) :
    HasCompactSupport (fun x : Fin 1 → ℝ ↦ tpPsiFun1D m (x 0)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 1 → ℝ) 4) ?_
  intro x hx; by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def] at hnot
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, not_le,
    coe_nnNorm, Real.norm_eq_abs] at hnot
  exact hx (by simp [tpPsiFun1D, tpCutoff.zero_of_le_dist
    (by rw [show tpCutoff.rOut = 4 from rfl, dist_zero_right, Real.norm_eq_abs]; exact hnot.le)])

private lemma tpPsiFun_contDiff (m : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 1 → ℝ ↦ tpPsiFun1D m (x 0)) := by
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 1 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
  have hcut := tpCutoff.contDiff.comp hx0
  rcases fin_two_cases m with rfl | rfl <;> [simpa [tpPsiFun1D] using hcut.mul hx0;
    simpa [tpPsiFun1D] using hcut.mul (hx0.pow 2)]

/-- Compactly supported Schwartz test functions agreeing with $x_0$ and $x_0^2$ on `(-3, 3)`. -/
noncomputable def tpPsi (m : Fin 2) : SchwartzMap (Fin 1 → ℝ) ℝ :=
  (tpPsiFun_hasCompactSupport m).toSchwartzMap (tpPsiFun_contDiff m)
private lemma tpPsi_apply_val (m : Fin 2) (x : Fin 1 → ℝ) : (tpPsi m) x = tpPsiFun1D m (x 0) := rfl

/-- Single-time snapshot distribution for the compactly supported transport density at time `t`. -/
noncomputable def tpSingleMeasure (t : ℝ) : Measure (Fin 1 → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (tpDensity x t))

/-- Joint probability measure of $N$ i.i.d. snapshots at times $t_0, t_1$. -/
@[expose] noncomputable def tpMeasure (N : ℕ) (t₀ t₁ : ℝ) :
    Measure ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :=
  (Measure.pi fun _ : Fin N ↦ tpSingleMeasure t₀).prod
    (Measure.pi fun _ : Fin N ↦ tpSingleMeasure t₁)
lemma tpMeasure_def (N : ℕ) (t₀ t₁ : ℝ) : tpMeasure N t₀ t₁ =
    (Measure.pi fun _ : Fin N ↦ tpSingleMeasure t₀).prod
      (Measure.pi fun _ : Fin N ↦ tpSingleMeasure t₁) := rfl

private lemma tpDensity_int_one (t : ℝ) :
    Integrable (fun x : Fin 1 → ℝ ↦ tpDensity x t) volume ∧ ∫ x : Fin 1 → ℝ, tpDensity x t = 1 := by
  have hint1 : Integrable (fun z : ℝ ↦ tpNormConst⁻¹ * tpBump (z - t)) volume :=
    ((tpBump.continuous.integrable_of_hasCompactSupport
      tpBump.hasCompactSupport).comp_sub_right t).const_mul _
  refine ⟨((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr hint1, ?_⟩
  simp_rw [tpDensity_apply]; rw [integral_fin1_eq (fun z ↦ tpNormConst⁻¹ * tpBump (z - t)),
    integral_const_mul, integral_sub_right_eq_self (tpBump : ℝ → ℝ) t,
    show (∫ z : ℝ, (tpBump : ℝ → ℝ) z) = tpNormConst from rfl, inv_mul_cancel₀ tpNormConst_pos.ne']

private lemma isProbabilityMeasure_tpSingle (t : ℝ) : IsProbabilityMeasure (tpSingleMeasure t) := by
  constructor; rw [tpSingleMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨hint, heq⟩ := tpDensity_int_one t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
    mul_nonneg (inv_nonneg.mpr tpNormConst_pos.le) tpBump.nonneg), heq, ENNReal.ofReal_one]

/-- The joint transport snapshot law `tpMeasure N t₀ t₁` is a probability measure. -/
theorem isProbabilityMeasure_tpMeasure (N : ℕ) (t₀ t₁ : ℝ) :
    IsProbabilityMeasure (tpMeasure N t₀ t₁) := by
  have := isProbabilityMeasure_tpSingle t₀; have := isProbabilityMeasure_tpSingle t₁
  rw [tpMeasure_def]; infer_instance

private lemma tpPsi_partials_on_Ioo {x : Fin 1 → ℝ} (hx : x 0 ∈ Ioo (-2 : ℝ) 2) :
    coordPartial 0 (fun y ↦ (tpPsi 0) y) x = 1 ∧
    coordPartial 0 (coordPartial 0 (fun y ↦ (tpPsi 0) y)) x = 0 ∧
    coordPartial 0 (fun y ↦ (tpPsi 1) y) x = 2 * x 0 ∧
    coordPartial 0 (coordPartial 0 (fun y ↦ (tpPsi 1) y)) x = 2 := by
  have hcut : ∀ z ∈ Ioo (-2 : ℝ) 2, (tpCutoff : ℝ → ℝ) =ᶠ[𝓝 z] 1 := fun z hz ↦
    tpCutoff.eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, show tpCutoff.rIn = 3 from rfl]
      exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hp0 : ∀ y : Fin 1 → ℝ, y 0 ∈ Ioo (-2 : ℝ) 2 →
      coordPartial 0 (fun z ↦ (tpPsi 0) z) y = 1 := fun y hy ↦ by
    rw [coordPartial_eq_deriv_update, (show (fun w : ℝ ↦ (tpPsi 0) (Function.update y 0 w)) =ᶠ[
      𝓝 (y 0)] fun w ↦ w by
        filter_upwards [hcut (y 0) hy] with w hw; simp [tpPsi_apply_val, tpPsiFun1D, hw]).deriv_eq,
      deriv_id'']
  have hp1 : ∀ y : Fin 1 → ℝ, y 0 ∈ Ioo (-2 : ℝ) 2 →
      coordPartial 0 (fun z ↦ (tpPsi 1) z) y = 2 * y 0 := fun y hy ↦ by
    rw [coordPartial_eq_deriv_update, (show (fun w : ℝ ↦ (tpPsi 1) (Function.update y 0 w)) =ᶠ[
      𝓝 (y 0)] fun w ↦ w ^ 2 by
        filter_upwards [hcut (y 0) hy] with w hw
        simp [tpPsi_apply_val, tpPsiFun1D, hw]).deriv_eq]
    exact ((hasDerivAt_pow 2 (y 0)).congr_deriv (by ring)).deriv
  have hmem : Ioo (-2 : ℝ) 2 ∈ 𝓝 (x 0) := isOpen_Ioo.mem_nhds hx
  refine ⟨hp0 x hx, ?_, hp1 x hx, ?_⟩
  · rw [coordPartial_eq_deriv_update, (show (fun w : ℝ ↦ coordPartial 0 (fun z ↦ (tpPsi 0) z)
      (Function.update x 0 w)) =ᶠ[𝓝 (x 0)] fun _ ↦ 1 by
        filter_upwards [hmem] with w hw; exact hp0 _ (by simpa using hw)).deriv_eq, deriv_const']
  · rw [coordPartial_eq_deriv_update, (show (fun w : ℝ ↦ coordPartial 0 (fun z ↦ (tpPsi 1) z)
      (Function.update x 0 w)) =ᶠ[𝓝 (x 0)] fun w ↦ 2 * w by
        filter_upwards [hmem] with w hw; exact hp1 _ (by simpa using hw)).deriv_eq]
    exact ((hasDerivAt_id (x 0)).const_mul 2).deriv.trans (by ring)

private lemma tpDensity_weak_and_reg :
    (∀ m : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1,
      weakResidual (fun y _ ↦ evalDrift tpLambda tpZetaStar y)
        (fun y _ ↦ evalDiffusion tpLambda tpZetaStar y) tpDensity (tpPsi m) s = 0) ∧
    (∀ m : Fin 2, ContDiffOn ℝ (1 + 1 : ℕ) (densityExpectation tpDensity (tpPsi m)) (Icc 0 1)) ∧
    (∀ m : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (densityExpectation tpDensity (tpPsi m)) s) ∧
    (∀ m : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (1 + 1) (densityExpectation tpDensity (tpPsi m)) (Icc 0 1) s‖ ≤ 2) := by
  let m₁ : ℝ := tpNormConst⁻¹ * ∫ u : ℝ, tpBump u * u
  let m₂ : ℝ := tpNormConst⁻¹ * ∫ u : ℝ, tpBump u * u ^ 2
  let q : Fin 2 → ℝ → ℝ := fun m t ↦ if m = 0 then m₁ + t else m₂ + 2 * m₁ * t + t ^ 2
  have hint_b : ∀ k : ℕ, Integrable (fun u : ℝ ↦ tpBump u * u ^ k) volume := fun k ↦
    (tpBump.continuous.mul (continuous_pow k)).integrable_of_hasCompactSupport
      tpBump.hasCompactSupport.mul_right
  have hint_b0 : Integrable (tpBump : ℝ → ℝ) volume := by simpa using hint_b 0
  have hint_b1 : Integrable (fun u : ℝ ↦ tpBump u * u) volume := by simpa using hint_b 1
  have hexp_eq : ∀ m : Fin 2, ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
      densityExpectation tpDensity (tpPsi m) t = q m t := by
    intro m t ht; rw [densityExpectation_apply]
    have hfn : (fun x : Fin 1 → ℝ ↦ tpDensity x t * (tpPsi m) x) =
        fun x ↦ tpNormConst⁻¹ * (tpBump (x 0 - t) * tpPsiFun1D m (x 0)) :=
      funext fun x ↦ by rw [tpDensity_apply, tpPsi_apply_val, mul_assoc]
    rw [hfn, integral_fin1_eq (fun z ↦ tpNormConst⁻¹ * (tpBump (z - t) * tpPsiFun1D m z)),
      integral_const_mul,
      ← integral_add_right_eq_self (fun z ↦ tpBump (z - t) * tpPsiFun1D m z) t]
    have h_eq : (fun u : ℝ ↦ tpBump (u + t - t) * tpPsiFun1D m (u + t)) =
        fun u ↦ if m = 0 then tpBump u * u + t * tpBump u
          else tpBump u * u ^ 2 + (2 * t) * (tpBump u * u) + t ^ 2 * tpBump u := by
      ext u; simp only [add_sub_cancel_right]
      by_cases hu : dist u 0 < 1 / 2
      · have hu_abs := abs_lt.mp (by simpa [Real.dist_eq] using hu)
        have hcut : tpCutoff (u + t) = 1 := tpCutoff.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, show tpCutoff.rIn =
            3 from rfl]
          exact abs_le.mpr ⟨by linarith [ht.1, hu_abs.1], by linarith [ht.2, hu_abs.2]⟩)
        rcases fin_two_cases m with rfl | rfl <;> simp [tpPsiFun1D, hcut] <;> ring
      · have hzero : tpBump u = 0 :=
          tpBump.zero_of_le_dist (by rw [tpBump_rOut]; exact le_of_not_gt hu)
        split_ifs <;> simp [hzero]
    rw [h_eq]; rcases fin_two_cases m with rfl | rfl
    · simp only [q, ↓reduceIte]
      rw [integral_add hint_b1 (hint_b0.const_mul t), integral_const_mul, mul_add,
        mul_left_comm tpNormConst⁻¹ t,
        show (∫ x : ℝ, (tpBump : ℝ → ℝ) x) = tpNormConst from rfl,
        inv_mul_cancel₀ tpNormConst_pos.ne', mul_one]
    · simp only [q, one_ne_zero, ↓reduceIte]
      have h12 : Integrable (fun u : ℝ ↦ tpBump u * u ^ 2 + 2 * t * (tpBump u * u)) volume :=
        (hint_b 2).add (hint_b1.const_mul (2 * t))
      rw [integral_add h12 (hint_b0.const_mul (t ^ 2)),
        integral_add (hint_b 2) (hint_b1.const_mul (2 * t)),
        integral_const_mul, integral_const_mul, mul_add, mul_add,
        mul_left_comm tpNormConst⁻¹ (2 * t), mul_left_comm tpNormConst⁻¹ (t ^ 2),
        show (∫ x : ℝ, (tpBump : ℝ → ℝ) x) = tpNormConst from rfl,
        inv_mul_cancel₀ tpNormConst_pos.ne', mul_one]; dsimp only [m₁, m₂]; ring
  have hpoly_cd : ∀ m : Fin 2, ContDiff ℝ (2 : ℕ) (q m) := fun m ↦ by
    rcases fin_two_cases m with rfl | rfl <;>
      [simp only [q, ↓reduceIte]; simp only [q, one_ne_zero, ↓reduceIte]] <;> fun_prop
  have hev : ∀ m : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1,
      densityExpectation tpDensity (tpPsi m) =ᶠ[𝓝 s] q m := fun m s hs ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
      s ∈ Ioo (-1 / 2 : ℝ) (3 / 2))] with t ht; exact hexp_eq m t ht
  refine ⟨fun m s hs ↦ ?_, fun m ↦ ?_, fun m s hs ↦ ?_, fun m s hs ↦ ?_⟩
  · have hs_mem : s ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hderiv : deriv (densityExpectation tpDensity (tpPsi m)) s =
        if m = 0 then 1 else 2 * m₁ + 2 * s := by
      rw [(hev m s hs).deriv_eq]; rcases fin_two_cases m with rfl | rfl
      · simp only [q, ↓reduceIte]; exact ((hasDerivAt_id s).const_add m₁).deriv
      · simp only [q, one_ne_zero, ↓reduceIte]
        exact ((((hasDerivAt_id s).const_mul (2 * m₁)).const_add m₂).add
          (hasDerivAt_pow 2 s)).congr_deriv (by ring) |>.deriv
    have hgen : ∫ x : Fin 1 → ℝ, tpDensity x s * generatorAction
        (fun y _ ↦ evalDrift tpLambda tpZetaStar y)
        (fun y _ ↦ evalDiffusion tpLambda tpZetaStar y) (tpPsi m) x s =
        if m = 0 then 1 else 2 * m₁ + 2 * s := by
      have h_eq : (fun x : Fin 1 → ℝ ↦ tpDensity x s * generatorAction
          (fun y _ ↦ evalDrift tpLambda tpZetaStar y)
          (fun y _ ↦ evalDiffusion tpLambda tpZetaStar y) (tpPsi m) x s) =
          fun x ↦ if m = 0 then tpDensity x s else 2 * (tpDensity x s * (tpPsi 0) x) := by
        ext x; by_cases hx : dist (x 0 - s) 0 < 1 / 2
        · have hx_mem : x 0 ∈ Ioo (-2 : ℝ) 2 := by
            rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hx
            exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
          have hcut : tpCutoff (x 0) = 1 := tpCutoff.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, show tpCutoff.rIn =
              3 from rfl]
            exact abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩)
          obtain ⟨hp0, _, hp1, _⟩ := tpPsi_partials_on_Ioo hx_mem
          rcases fin_two_cases m with rfl | rfl
          · simp [generatorAction_apply, Finset.univ_unique, evalDrift_apply, evalDiffusion_apply,
              hp0]
          · simp [generatorAction_apply, Finset.univ_unique, evalDrift_apply, evalDiffusion_apply,
              hp1, tpPsi_apply_val, tpPsiFun1D, hcut]; ring
        · have h0 : tpDensity x s = 0 := by
            rw [tpDensity_apply,
              tpBump.zero_of_le_dist (by rw [tpBump_rOut]; exact le_of_not_gt hx),
              mul_zero]
          split_ifs <;> simp only [h0, zero_mul, mul_zero]
      rw [h_eq]; rcases fin_two_cases m with rfl | rfl
      · simp only [↓reduceIte]; exact (tpDensity_int_one s).2
      · simp only [one_ne_zero, ↓reduceIte, integral_const_mul]
        have h0s : ∫ x : Fin 1 → ℝ, tpDensity x s * (tpPsi 0) x = m₁ + s := by
          simpa [q, densityExpectation_apply] using hexp_eq 0 s hs_mem
        rw [h0s]; ring
    rw [weakResidual_apply, hderiv, hgen, sub_self]
  · exact (((hpoly_cd m).contDiffOn (s := Ioo (-1 / 2 : ℝ) (3 / 2))).congr fun t ht ↦
      hexp_eq m t ht).mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact ((hpoly_cd m).differentiable (by norm_num) s).congr_of_eventuallyEq (hev m s hs)
  · have hcd_s : ContDiffAt ℝ 2 (densityExpectation tpDensity (tpPsi m)) s :=
      ((hpoly_cd m).contDiffAt).congr_of_eventuallyEq (hev m s hs)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc one_pos) hcd_s hs,
      (hev m s hs).iteratedDeriv_eq 2]
    rcases fin_two_cases m with rfl | rfl
    · have h0 : iteratedDeriv 2 (q 0) s = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (q 0) = fun _ ↦ 1 from
          funext fun t ↦ ((hasDerivAt_id t).const_add m₁).deriv, deriv_const']
      simp [h0]
    · have h2 : iteratedDeriv 2 (q 1) s = 2 := by
        have hd1 : deriv (q 1) = fun t : ℝ ↦ 2 * m₁ + 2 * t := funext fun t ↦
          ((((hasDerivAt_id t).const_mul (2 * m₁)).const_add m₂).add
            (hasDerivAt_pow 2 t)).congr_deriv (by ring) |>.deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        exact (((hasDerivAt_id s).const_mul 2).const_add (2 * m₁)).congr_deriv (by ring) |>.deriv
      simp [h2]

private lemma tpSamples_indep_and_law (N : ℕ) :
    (∀ l : Fin 2, Pairwise fun n₁ n₂ : Fin N ↦
      IndepFun (fun ω ↦ ceSamples ω l n₁) (fun ω ↦ ceSamples ω l n₂) (tpMeasure N 0 (1 / 2))) ∧
    (∀ (l : Fin 2) (n : Fin N),
      Measure.map (fun ω ↦ ceSamples ω l n) (tpMeasure N 0 (1 / 2)) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (tpDensity x ((![0, 1 / 2] : Fin 2 → ℝ) l)))) := by
  have := isProbabilityMeasure_tpSingle 0; have := isProbabilityMeasure_tpSingle (1 / 2)
  obtain ⟨hi, hl⟩ := prod_pi_samples_indep_and_law (N := N)
    (tpSingleMeasure 0) (tpSingleMeasure (1 / 2))
  rw [tpMeasure_def]; refine ⟨hi, fun l n ↦ ?_⟩
  rcases fin_two_cases l with rfl | rfl <;>
    [(exact (hl 0 n).trans (by simp [tpSingleMeasure]));
     (exact (hl 1 n).trans (by simp [tpSingleMeasure]))]

private lemma tp_ae_pseudoinv_bound {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂(tpMeasure N 0 (1 / 2)),
      Function.Injective
        (stackedMatrix bdf1 tpLambda (ceSamples ω)
          (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ))).mulVec ∧
      ‖(stackedMatrix bdf1 tpLambda (ceSamples ω)
        (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ))).pinv‖ ≤ (3 / 2 : ℝ) := by
  have hsupp_zero : ∀ n : Fin N,
      ∀ᵐ ω ∂(tpMeasure N 0 (1 / 2)), (ceSamples ω 1 n) 0 ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hmeas_S : MeasurableSet ({x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}ᶜ) :=
      (measurableSet_Ioo.preimage (measurable_pi_apply (0 : Fin 1))).compl
    have hzero_single : volume.withDensity (fun x : Fin 1 →
      ℝ ↦ ENNReal.ofReal (tpDensity x (1 / 2)))
        ({x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}ᶜ) = 0 := by
      have hfd_m : Measurable (fun x : Fin 1 → ℝ ↦ ENNReal.ofReal (tpDensity x (1 / 2))) := by
        simp_rw [tpDensity_apply]; exact (continuous_const.mul (tpBump.continuous.comp
          ((continuous_apply (0 : Fin 1)).sub continuous_const))).measurable.ennreal_ofReal
      rw [withDensity_apply_eq_zero hfd_m]
      have hemp : {x : Fin 1 → ℝ | ENNReal.ofReal (tpDensity x (1 / 2)) ≠ 0} ∩
          {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}ᶜ = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and, not_not]; intro hne
        have hdist : |x 0 - 1 / 2| < 1 / 2 := by
          by_contra hge; push Not at hge
          have h0 : tpBump (x 0 - 1 / 2) = 0 := tpBump.zero_of_le_dist
            (by rw [tpBump_rOut, dist_zero_right, Real.norm_eq_abs]; exact hge)
          exact hne (by rw [tpDensity_apply, h0, mul_zero, ENNReal.ofReal_zero])
        exact abs_lt.mp hdist |> fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hemp, measure_empty]
    have h1 := congrArg (fun μ : Measure (Fin 1 → ℝ) ↦ μ ({x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}ᶜ))
      (by simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (tpSamples_indep_and_law N).2 1 n)
    have hmap := h1.trans hzero_single
    rw [Measure.map_apply (ceSamples_meas N 1 n) hmeas_S] at hmap
    have hset : {ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 →
      ℝ) | ¬ (ceSamples ω 1 n) 0 ∈ Ioo (0 : ℝ) 1} =
        (fun ω ↦ ceSamples ω 1 n) ⁻¹' {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}ᶜ := by ext ω; simp
    exact ae_iff.mpr (hset ▸ hmap)
  filter_upwards [ae_all_iff.mpr hsupp_zero] with ω hω
  let A : Matrix (Fin 2 × Fin (2 - 1)) (CoeffIdx 1 1) ℝ :=
    stackedMatrix bdf1 tpLambda (ceSamples ω) (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ))
  let zbar : ℝ := empiricalAvg ω.2 (fun x ↦ x 0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hzbar_bd : |zbar| ≤ 1 := by
    dsimp only [zbar]
    rw [empiricalAvg_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_le : |∑ n : Fin N, ω.2 n 0| ≤ (N : ℝ) := by
      calc |∑ n : Fin N, ω.2 n 0| ≤ ∑ n : Fin N, |ω.2 n 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n : Fin N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            have hn := hω n; rw [ceSamples_one] at hn
            exact abs_le.mpr ⟨by linarith [hn.1], by linarith [hn.2]⟩
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * |∑ n : Fin N, ω.2 n 0| ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
  have hpart : ∀ n : Fin N, ω.2 n 0 ∈ Ioo (-2 : ℝ) 2 := fun n ↦ by
    have hn := hω n; rw [ceSamples_one] at hn; exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hA_col : ∀ (m : Fin 2) (c : CoeffIdx 1 1),
      A (m, 0) c = empiricalAvg ω.2 (basisTestFeature tpLambda (fun y ↦ (tpPsi m) y) c) :=
        fun m c ↦ by
    have hb0 : bdf1.beta 0 = 0 := rfl; have hb1 : bdf1.beta 1 = 1 := rfl
    dsimp only [A]; rw [stackedMatrix_apply, lmmBlockMatrix_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, hb0, hb1, zero_mul, one_mul,
      snapshotMatrix_apply]
    change empiricalAvg (ceSamples ω 1) _ = _; simp [ceSamples_one]
  have hA00 : A (0, 0) (Sum.inl (0, 0)) = 1 := by
    rw [hA_col, empiricalAvg_apply]; simp only [basisTestFeature_inl, tpLambda_apply, one_mul]
    rw [Finset.sum_congr rfl fun n _ ↦ (tpPsi_partials_on_Ioo (hpart n)).1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hN_pos.ne']
  have hA01 : A (0, 0) (Sum.inr (0, 0, 0)) = 0 := by
    rw [hA_col, empiricalAvg_apply]; simp only [basisTestFeature_inr, tpLambda_apply, one_mul]
    rw [Finset.sum_eq_zero fun n _ ↦ (tpPsi_partials_on_Ioo (hpart n)).2.1, mul_zero]
  have hA10 : A (1, 0) (Sum.inl (0, 0)) = 2 * zbar := by
    rw [hA_col, empiricalAvg_apply]; simp only [basisTestFeature_inl, tpLambda_apply, one_mul]
    rw [Finset.sum_congr rfl fun n _ ↦ (tpPsi_partials_on_Ioo (hpart n)).2.2.1, ← Finset.mul_sum]
    dsimp only [zbar]; rw [empiricalAvg_apply]; ring
  have hA11 : A (1, 0) (Sum.inr (0, 0, 0)) = 2 := by
    rw [hA_col, empiricalAvg_apply]; simp only [basisTestFeature_inr, tpLambda_apply, one_mul]
    rw [Finset.sum_congr rfl fun n _ ↦ (tpPsi_partials_on_Ioo (hpart n)).2.2.2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  let B : Matrix (CoeffIdx 1 1) (Fin 2 × Fin (2 - 1)) ℝ := Matrix.of fun c r ↦ match c, r.1 with
    | Sum.inl _, 0 => 1 | Sum.inl _, 1 => 0 | Sum.inr _, 0 => -zbar | Sum.inr _, 1 => 1 / 2
  have hBA : B * A = 1 := by
    ext c₁ c₂
    rcases c₁ with ⟨i₁, j₁⟩ | ⟨r₁, s₁, q₁⟩ <;> rcases c₂ with ⟨i₂, j₂⟩ | ⟨r₂, s₂, q₂⟩ <;>
      [ (fin_cases i₁; fin_cases j₁; fin_cases i₂; fin_cases j₂)
      ; (fin_cases i₁; fin_cases j₁; fin_cases r₂; fin_cases s₂; fin_cases q₂)
      ; (fin_cases r₁; fin_cases s₁; fin_cases q₁; fin_cases i₂; fin_cases j₂)
      ; (fin_cases r₁; fin_cases s₁; fin_cases q₁; fin_cases r₂; fin_cases s₂; fin_cases q₂) ] <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, B, hA00, hA01, hA10, hA11]
  have hAB : A * B = 1 := by
    ext ⟨m₁, k₁⟩ ⟨m₂, k₂⟩; fin_cases k₁; fin_cases k₂; fin_cases m₁ <;> fin_cases m₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, B, hA00, hA01, hA10,
        hA11]
  have hA_inj : Function.Injective A.mulVec := fun u v huv ↦ by
    simpa [Matrix.mulVec_mulVec, hBA] using congrArg B.mulVec huv
  have hunit : IsUnit (Aᵀ * A).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA_inj
  have hpinv_mul : A.pinv * A = 1 := by
    have hp := Matrix.pinv_eq_of_mulVec_injective hA_inj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
    rw [hp, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  have hpinv : A.pinv = B := by
    calc A.pinv = A.pinv * (A * B) := by rw [hAB, Matrix.mul_one]
      _ = (A.pinv * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [hpinv_mul, Matrix.one_mul]
  refine ⟨hA_inj, ?_⟩; rw [hpinv, linfty_opNorm_le_iff (by norm_num)]
  intro c; rcases c with ⟨i, j⟩ | ⟨r, s, q⟩ <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two,
    B] <;>
    linarith

/-- Direct unconditional joint non-vacuity witness for `theorem_w_of_ae_pseudoinv_bound` on the
compactly supported 1D transport model $p(x, t) = c_0^{-1}\varphi(x_0 - t)$ for all `N ≥ 1`. -/
theorem theorem_w_of_ae_pseudoinv_bound_nonvacuity :
    0 < tpNormConst ∧ tpZetaStar (Sum.inl (0, 0)) = 1 ∧
    ∃ C ≥ 0, ∀ (N : ℕ), 1 ≤ N →
      let P := tpMeasure N 0 (1 / 2)
      let ζhat : ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) → CoeffIdx 1 1 → ℝ := fun ω ↦
        (stackedMatrix bdf1 tpLambda (ceSamples ω)
          (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ))).pinv.mulVec
            (stackedRhs bdf1 (ceSamples ω) (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ)) (1 / 2))
      ∫ ω, ‖ζhat ω - tpZetaStar‖ ∂P ≤
        C * (1 / (Real.sqrt (N : ℝ) * (1 / 2)) + (1 / 2 : ℝ) ^ 1) := by
  obtain ⟨hweak, hy_sm, hy_diff, hy_bd⟩ := tpDensity_weak_and_reg
  have hp_meas : ∀ t : ℝ, Measurable (fun x : Fin 1 → ℝ ↦ tpDensity x t) := fun t ↦ by
    simp_rw [tpDensity_apply]; exact (continuous_const.mul (tpBump.continuous.comp
      ((continuous_apply (0 : Fin 1)).sub continuous_const))).measurable
  obtain ⟨C, hC, hmain⟩ := theorem_w_of_ae_pseudoinv_bound bdf1 le_rfl isConsistentOfOrder_bdf1
    tpLambda (fun _ ↦ by rw [tpLambda_def]; exact measurable_const)
    (fun _ ↦ hasAlgebraicGrowth_const 1) tpZetaStar tpDensity tpPsi (T := 1) (M_bound := 2)
    (C₂' := 3 / 2) zero_le_one (by norm_num)
    (fun x _ _ ↦ mul_nonneg (inv_nonneg.mpr tpNormConst_pos.le) tpBump.nonneg)
    (fun t _ ↦ hp_meas t) hweak hy_sm hy_diff hy_bd
  refine ⟨tpNormConst_pos, tpZetaStar_inl (0, 0), C, hC, fun N hN ↦ ?_⟩
  have := isProbabilityMeasure_tpMeasure N 0 (1 / 2)
  obtain ⟨hsi, hsl⟩ := tpSamples_indep_and_law N
  exact hmain (tpMeasure N 0 (1 / 2)) ![0, 1 / 2] ceSamples (Δt := 1 / 2) hN (by norm_num)
    (by norm_num) times_mem_half times_step_half (ceSamples_meas N)
    hsi hsl (tp_ae_pseudoinv_bound hN)

private lemma tpDensity_contDiff_and_dom :
    (∀ x : Fin 1 → ℝ, ContDiffOn ℝ (1 + 1 : ℕ) (tpDensity x) Set.univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Fin 1 → ℝ ↦ tpDensity x t) volume) ∧
    (∃ K ≥ 0, ∀ j, 1 ≤ j → j ≤ 1 + 1 → ∀ x : Fin 1 → ℝ, ∀ t ∈ (Set.univ : Set ℝ),
      |iteratedDeriv j (tpDensity x) t| ≤ K) := by
  have hbump_cd : ∀ j : ℕ, ContDiff ℝ (j : ℕ∞) (tpBump : ℝ → ℝ) := fun j ↦
    tpBump.contDiff
  have hbump_bd : ∀ j : ℕ, ∃ Cj ≥ 0, ∀ u : ℝ, |iteratedDeriv j (tpBump : ℝ → ℝ) u| ≤ Cj := by
    intro j
    have hcont : Continuous (iteratedDeriv j (tpBump : ℝ → ℝ)) :=
      (hbump_cd j).continuous_iteratedDeriv j (by simp)
    have hsupp : HasCompactSupport (iteratedDeriv j (tpBump : ℝ → ℝ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (1 / 2))
        fun u hu ↦ ?_
      by_contra hnot
      have hev : (tpBump : ℝ → ℝ) =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with v hv
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hv
        exact tpBump.zero_of_le_dist (by rw [tpBump_rOut]; exact hv.le)
      have h0 : iteratedDeriv j (tpBump : ℝ → ℝ) u = 0 := by
        rw [hev.iteratedDeriv_eq j, iteratedDeriv_const, ite_self]
      exact hu h0
    obtain ⟨Cj, hCj⟩ := hsupp.exists_bound_of_continuous hcont
    exact ⟨Cj, (abs_nonneg _).trans (by simpa using hCj 0), fun u ↦ by simpa using hCj u⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := hbump_bd 1
  obtain ⟨C₂, hC₂, hb₂⟩ := hbump_bd 2
  refine ⟨fun x ↦ ?_, fun t _ ↦ (tpDensity_int_one t).1,
      ⟨tpNormConst⁻¹ * max C₁ C₂, mul_nonneg (inv_nonneg.mpr tpNormConst_pos.le)
        (le_max_of_le_left hC₁), fun j hj1 hj2 x t _ ↦ ?_⟩⟩
  · have harg : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) (fun t : ℝ ↦ x 0 - t) :=
      contDiff_const.sub contDiff_id
    have hcd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) (tpDensity x) :=
      (contDiff_const (c := tpNormConst⁻¹)).mul ((hbump_cd (1 + 1)).comp harg)
    exact (hcd.of_le (by norm_cast)).contDiffOn
  · have hsub_cd : ContDiffAt ℝ (j : ℕ) (fun z : ℝ ↦ tpBump (x 0 - z)) t := by
      have hcd : ContDiff ℝ (j : ℕ∞) (fun z : ℝ ↦ tpBump (x 0 - z)) :=
        (hbump_cd j).comp ((contDiff_const (c := x 0)).sub contDiff_id)
      exact (hcd.of_le (by norm_cast)).contDiffAt
    have hder : iteratedDeriv j (tpDensity x) t =
        tpNormConst⁻¹ * ((-1 : ℝ) ^ j * iteratedDeriv j (tpBump : ℝ → ℝ) (x 0 - t)) := by
      calc iteratedDeriv j (tpDensity x) t
          = iteratedDeriv j (fun z ↦ tpNormConst⁻¹ * tpBump (x 0 - z)) t := rfl
        _ = tpNormConst⁻¹ * iteratedDeriv j (fun z ↦ tpBump (x 0 - z)) t :=
            iteratedDeriv_const_mul tpNormConst⁻¹ hsub_cd
        _ = tpNormConst⁻¹ * ((-1 : ℝ) ^ j * iteratedDeriv j (tpBump : ℝ → ℝ) (x 0 - t)) := by
            rw [iteratedDeriv_comp_const_sub]; simp only [smul_eq_mul]
    rw [hder, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (inv_nonneg.mpr tpNormConst_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr tpNormConst_pos.le)
    interval_cases j
    · exact (hb₁ (x 0 - t)).trans (le_max_left _ _)
    · exact (hb₂ (x 0 - t)).trans (le_max_right _ _)

/-- Direct unconditional joint non-vacuity witness for
`theorem_w_of_ae_pseudoinv_bound_of_assumption1` on the compactly supported 1D transport model
$p(x, t) = c_0^{-1}\varphi(x_0 - t)$ for all `N ≥ 1`. -/
theorem theorem_w_of_ae_pseudoinv_bound_of_assumption1_nonvacuity :
    0 < tpNormConst ∧ tpZetaStar (Sum.inl (0, 0)) = 1 ∧
    ∃ C ≥ 0, ∀ (N : ℕ), 1 ≤ N →
      let P := tpMeasure N 0 (1 / 2)
      let ζhat : ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) → CoeffIdx 1 1 → ℝ := fun ω ↦
        (stackedMatrix bdf1 tpLambda (ceSamples ω)
          (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ))).pinv.mulVec
            (stackedRhs bdf1 (ceSamples ω) (fun m ↦ (tpPsi m : (Fin 1 → ℝ) → ℝ)) (1 / 2))
      ∫ ω, ‖ζhat ω - tpZetaStar‖ ∂P ≤
        C * (1 / (Real.sqrt (N : ℝ) * (1 / 2)) + (1 / 2 : ℝ) ^ 1) := by
  obtain ⟨hp_cd, hp_int, K, hK, hp_dom⟩ := tpDensity_contDiff_and_dom
  have hp_meas : ∀ t : ℝ, Measurable (fun x : Fin 1 → ℝ ↦ tpDensity x t) := fun t ↦ by
    simp_rw [tpDensity_apply]; exact (continuous_const.mul (tpBump.continuous.comp
      ((continuous_apply (0 : Fin 1)).sub continuous_const))).measurable
  obtain ⟨C, hC, hmain⟩ := theorem_w_of_ae_pseudoinv_bound_of_assumption1 bdf1 le_rfl
    isConsistentOfOrder_bdf1 tpLambda (fun _ ↦ by rw [tpLambda_def]; exact measurable_const)
    (fun _ ↦ hasAlgebraicGrowth_const 1) tpZetaStar tpDensity tpPsi (T := 1) (K := K)
    (C₂' := 3 / 2) zero_le_one hK (by norm_num) isOpen_univ (Set.subset_univ _)
    (fun x _ _ ↦ mul_nonneg (inv_nonneg.mpr tpNormConst_pos.le) tpBump.nonneg)
    (fun t _ ↦ hp_meas t) (fun t _ ↦ (hp_meas t).aestronglyMeasurable) hp_cd hp_int hp_dom
    tpDensity_weak_and_reg.1
  refine ⟨tpNormConst_pos, tpZetaStar_inl (0, 0), C, hC, fun N hN ↦ ?_⟩
  have := isProbabilityMeasure_tpMeasure N 0 (1 / 2)
  obtain ⟨hsi, hsl⟩ := tpSamples_indep_and_law N
  exact hmain (tpMeasure N 0 (1 / 2)) ![0, 1 / 2] ceSamples (Δt := 1 / 2) hN (by norm_num)
    (by norm_num) times_mem_half times_step_half (ceSamples_meas N)
    hsi hsl (tp_ae_pseudoinv_bound hN)

end Papers.arxiv_2209_02628
