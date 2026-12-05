module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08184.Defs
public import Papers.arxiv_2203_08184.ChannelGainAnalysis
public import PaperLib.Probability.Distributions.Rice
public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.Distributions.OrderStatistic.Density
public import PaperLib.Probability.Distributions.OrderStatistic.PositiveCovariance
public import PaperLib.Probability.Distributions.OrderStatistic.QuantileApproximation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Rician Regimes, Rayleigh Fading, and Theorem 1 (`arXiv:2203.08184v1`)

This module formalizes Section IV-B (Case I high-Rician LoS limits, Case II Rayleigh fading,
Theorem 1), Appendix A, Appendix B, and the $N = 2$ Rayleigh counterexample to the factored
cross-moment formula of Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard,
Alain A. M. Mourad, Bruno Clerckx, and Lajos Hanzo, *Reconfigurable Intelligent Surfaces Relying on
Non-Diagonal Phase Shift Matrices* (`arXiv:2203.08184v1`).
-/

public section

namespace Papers.arxiv_2203_08184

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal ComplexOrder

/-! ### Section IV-B Case I ($\kappa_{\mathbf{g}} \to \infty$ or $\kappa_{\mathbf{h}} \to \infty$)
and Appendix A -/

/-- Deterministic LoS amplitude identity (`K_Effect_1`, conventional inner product) when
$a_i = 1$ for all $i$. -/
theorem sum_mul_of_eq_one_left {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, a i = 1) :
    ∑ i : Fin N, a i * b i = ∑ i : Fin N, b i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ha i, one_mul]

/-- Deterministic LoS amplitude identity (`K_Effect_1`, sorted inner product) when
$a_i = 1$ for all $i$. -/
theorem sum_orderStatistic_mul_of_eq_one_left {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, a i = 1) :
    ∑ i : Fin N, TauCeti.orderStatistic i a * TauCeti.orderStatistic i b = ∑ i : Fin N, b i := by
  have h1 : ∀ i : Fin N, TauCeti.orderStatistic i a = 1 := fun i ↦ by
    rw [TauCeti.orderStatistic_def]; exact ha _
  simp_rw [h1, one_mul]; exact sum_comp_orderStatistic N id b

/-- Symmetric deterministic LoS amplitude identity (conventional inner product) when
$b_i = 1$ for all $i$. -/
theorem sum_mul_of_eq_one_right {N : ℕ} {a b : Fin N → ℝ} (hb : ∀ i, b i = 1) :
    ∑ i : Fin N, a i * b i = ∑ i : Fin N, a i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hb i, mul_one]

/-- Symmetric deterministic LoS amplitude identity (sorted inner product) when
$b_i = 1$ for all $i$. -/
theorem sum_orderStatistic_mul_of_eq_one_right {N : ℕ} {a b : Fin N → ℝ} (hb : ∀ i, b i = 1) :
    ∑ i : Fin N, TauCeti.orderStatistic i a * TauCeti.orderStatistic i b = ∑ i : Fin N, a i := by
  have h1 : ∀ i : Fin N, TauCeti.orderStatistic i b = 1 := fun i ↦ by
    rw [TauCeti.orderStatistic_def]; exact hb _
  simp_rw [h1, mul_one]; exact sum_comp_orderStatistic N id a

private lemma abs_integral_mul_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hpt : ∀ x, 2 * |f x * g x| * (Real.sqrt A * Real.sqrt B) ≤ B * f x ^ 2 + A * g x ^ 2 := by
    intro x
    have h2 := two_mul_le_add_sq (Real.sqrt B * |f x|) (Real.sqrt A * |g x|)
    rw [mul_pow, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hA, sq_abs, sq_abs] at h2
    calc _ = 2 * (Real.sqrt B * |f x|) * (Real.sqrt A * |g x|) := by rw [abs_mul]; ring
      _ ≤ _ := h2
  have hint_ineq := integral_mono (((hf.integrable_mul hg).abs.const_mul 2).mul_const _)
    ((hf.integrable_sq.const_mul B).add (hg.integrable_sq.const_mul A)) hpt
  have hint_rhs : ∫ x, (B * f x ^ 2 + A * g x ^ 2) ∂μ = B * A + A * B := by
    rw [integral_add (hf.integrable_sq.const_mul B) (hg.integrable_sq.const_mul A),
      integral_const_mul, integral_const_mul]
  rw [integral_mul_const, integral_const_mul] at hint_ineq
  change (2 * ∫ x, |f x * g x| ∂μ) * (Real.sqrt A * Real.sqrt B) ≤
    ∫ x, (B * f x ^ 2 + A * g x ^ 2) ∂μ at hint_ineq
  have hint_le : (2 * ∫ x, |f x * g x| ∂μ) * (Real.sqrt A * Real.sqrt B) ≤ B * A + A * B := by
    linarith [hint_ineq, hint_rhs]
  have hzero_of_sqrt : ∀ {h : α → ℝ}, MemLp h 2 μ →
      0 ≤ ∫ x, h x ^ 2 ∂μ → Real.sqrt (∫ x, h x ^ 2 ∂μ) = 0 → h =ᵐ[μ] 0 := by
    intro h hh hnn hsq0
    have heq0 : ∫ x, h x ^ 2 ∂μ = 0 := by
      have h2 : Real.sqrt (∫ x, h x ^ 2 ∂μ) ^ 2 = 0 := by rw [hsq0]; norm_num
      rwa [Real.sq_sqrt hnn] at h2
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ sq_nonneg (h x)) hh.integrable_sq).mp heq0
    filter_upwards [hae] with x hx; exact sq_eq_zero_iff.mp hx
  by_cases hAB : Real.sqrt A * Real.sqrt B = 0
  · rw [hAB]
    have hzero : ∫ x, f x * g x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      rcases mul_eq_zero.mp hAB with hA0 | hB0
      · filter_upwards [hzero_of_sqrt hf hA hA0] with x hx; simp [hx]
      · filter_upwards [hzero_of_sqrt hg hB hB0] with x hx; simp [hx]
    simp [hzero]
  · have hpos : 0 < 2 * (Real.sqrt A * Real.sqrt B) :=
      mul_pos zero_lt_two (lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Ne.symm hAB))
    have h1 : (∫ x, |f x * g x| ∂μ) * (2 * (Real.sqrt A * Real.sqrt B)) ≤
        (Real.sqrt A * Real.sqrt B) * (2 * (Real.sqrt A * Real.sqrt B)) := by
      calc _ = (2 * ∫ x, |f x * g x| ∂μ) * (Real.sqrt A * Real.sqrt B) := by ring
        _ ≤ B * A + A * B := hint_le
        _ = 2 * (Real.sqrt A ^ 2 * Real.sqrt B ^ 2) := by
          rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
        _ = _ := by ring
    exact (abs_integral_le_integral_abs (f := fun x ↦ f x * g x)).trans
      (le_of_mul_le_mul_right h1 hpos)

private lemma integrable_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fin s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_fin_eq_diag_add_two_sum_lt {N : ℕ} (f : Fin N → ℝ) :
    (∑ i : Fin N, f i) ^ 2 =
      (∑ i : Fin N, f i ^ 2) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i * f j := by
  rw [sq, Finset.sum_mul]
  have hsplit :
      ∑ i : Fin N, f i * ∑ j : Fin N, f j =
        (∑ i : Fin N, f i ^ 2) +
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i * f j) +
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), f i * f j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huniv :
        (Finset.univ : Finset (Fin N)) =
          insert i (Finset.univ.filter (fun j : Fin N ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr (Or.inl hij)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hji)
    have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin N ↦ i < j))
        (Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp), Finset.sum_union hdisj2, sq]; ring
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), f i * f j) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), f i * f j := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j <;> simp [h, mul_comm]
  rw [hsplit, hswap]; ring

private lemma card_lt_fin (n : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ i < j)).card = n - 1 - (i : ℕ) := by
  have hbij :
      Finset.univ.filter (fun j : Fin n ↦ i < j) =
        (Finset.Ioo (i : ℕ) n).attach.image
          (fun x ↦ (⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩ : Fin n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_Ioo, Subtype.exists]
    exact ⟨fun hij ↦ ⟨(j : ℕ), ⟨hij, j.isLt⟩, Fin.ext rfl⟩,
      by rintro ⟨m, ⟨him, hm⟩, rfl⟩; exact him⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
      cases a; cases b; simp only [Fin.mk.injEq] at h; subst h; rfl),
    Finset.card_attach, Nat.card_Ioo]
  omega

private lemma card_lt_sum_fin (N : ℕ) :
    2 * ∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  have h2 : 2 * ∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card = N * (N - 1) := by
    simp_rw [card_lt_fin]
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_sub_succ_eq_sub, tsub_zero]
      cases n with
      | zero => simp
      | succ m =>
        have hstep :
            ∑ i : Fin (m + 1), (m + 1 - (i : ℕ)) =
              (∑ i : Fin (m + 1), (m - (i : ℕ))) + (m + 1) := by
          have hconst : (m + 1 : ℕ) = ∑ _i : Fin (m + 1), 1 := by simp
          conv_lhs => arg 2; ext i; rw [show m + 1 - (i : ℕ) = (m - (i : ℕ)) + 1 by omega]
          rw [Finset.sum_add_distrib, ← hconst]
        simp only [Nat.add_sub_cancel] at ih
        rw [hstep]
        have hring : ((m + 1) * m + 2 * (m + 1) : ℕ) = (m + 1 + 1) * (m + 1) := by ring
        omega
  have hcast :
      (∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ)) =
        ((∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℕ) : ℝ) := by simp
  rw [hcast]
  have hnat : (2 : ℝ) * ((∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℕ) : ℝ) =
      ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [hnat, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]

private lemma integral_eval_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ a, φ (a i) ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      ∫ x, φ x ∂ricianAmplitudeMeasure κ := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ) i
  exact (integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq])

private lemma memLp_eval_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N) :
    MemLp (fun a : Fin N → ℝ ↦ a i) 2 (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ) i
  have hint_map : Integrable (fun x : ℝ ↦ x ^ 2)
      ((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact (memLp_id_two_ricianAmplitudeMeasure hκ).integrable_sq
  exact hint_map.comp_aemeasurable hmp.measurable.aemeasurable

private lemma memLp_orderStatistic_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin N) :
    MemLp (TauCeti.orderStatistic i) 2 (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  exact memLp_orderStatistic_pi (memLp_id_two_ricianAmplitudeMeasure hκ) i

private lemma integral_coord_mul_coord_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ a, a i * a j ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      (∫ x, x ∂ricianAmplitudeMeasure κ) * (∫ x, x ∂ricianAmplitudeMeasure κ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  let μ := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ
  have hind : IndepFun (fun a : Fin N → ℝ ↦ a i) (fun a : Fin N → ℝ ↦ a j) μ :=
    (iIndepFun_pi
      (fun _ : Fin N ↦ (aemeasurable_id : AEMeasurable id (ricianAmplitudeMeasure κ)))).indepFun hij
  have hi := (memLp_eval_pi_rician hκ i).integrable one_le_two
  have hj := (memLp_eval_pi_rician hκ j).integrable one_le_two
  have hi_eq := integral_eval_pi_rician (φ := id) hκ i measurable_id
  have hj_eq := integral_eval_pi_rician (φ := id) hκ j measurable_id
  simp only [id_eq] at hi_eq hj_eq
  rw [hind.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable hj.aestronglyMeasurable,
    hi_eq, hj_eq]

private lemma ae_nonneg_pi_rician {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᵐ a ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ), ∀ i : Fin N, 0 ≤ a i := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  rw [ae_all_iff]; intro i
  have hae : ∀ᵐ x ∂ricianAmplitudeMeasure κ, 0 < x := by
    rw [ricianAmplitudeMeasure_def]; exact ae_pos_riceMeasure _ _
  exact ((measurePreserving_eval (fun _ : Fin N ↦ ricianAmplitudeMeasure κ)
    i).quasiMeasurePreserving.ae hae).mono fun _ ha ↦ ha.le

private lemma tendsto_pi_div_mul_laguerreHalf_sq :
    Tendsto (fun κ : ℝ ↦ Real.pi / (4 * (1 + κ)) * Real.laguerreHalf (-κ) ^ 2) atTop (𝓝 1) := by
  have h := Real.tendsto_sqrt_div_mul_laguerreHalf_neg_atTop.pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
  rw [mul_pow, Real.sq_sqrt (by positivity)]

private lemma integral_sum_sq_pi_rician (N : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ b, (∑ i : Fin N, b i) ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ) =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
        (Real.pi / (4 * (1 + κ)) * Real.laguerreHalf (-κ) ^ 2) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκ
  let μ := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ
  have hfn :
      (fun b : Fin N → ℝ ↦ (∑ i : Fin N, b i) ^ 2) =
        fun b ↦ (∑ i : Fin N, b i ^ 2) +
          2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i * b j := by
    ext b; exact sq_sum_fin_eq_diag_add_two_sum_lt b
  have hint1 : Integrable (fun b : Fin N → ℝ ↦ ∑ i : Fin N, b i ^ 2) μ :=
    integrable_sum_fin _ fun i _ ↦ (memLp_eval_pi_rician hκ i).integrable_sq
  have hint2 :
      Integrable (fun b : Fin N → ℝ ↦ 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i * b j) μ :=
    (integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦ integrable_sum_fin _ fun j _ ↦
      (memLp_eval_pi_rician hκ i).integrable_mul (memLp_eval_pi_rician hκ j)).const_mul 2
  have hsum_j :
      ∀ i : Fin N,
        (∫ x, (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), x i * x j) ∂μ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), ∫ x, x i * x j ∂μ :=
    fun i ↦ integral_sum_fin _ fun j _ ↦
      (memLp_eval_pi_rician hκ i).integrable_mul (memLp_eval_pi_rician hκ j)
  rw [hfn, integral_add hint1 hint2,
    integral_sum_fin (Finset.univ : Finset (Fin N))
      (f := fun (i : Fin N) (b : Fin N → ℝ) ↦ b i ^ 2)
      (fun i _ ↦ (memLp_eval_pi_rician hκ i).integrable_sq),
    integral_const_mul,
    integral_sum_fin (Finset.univ : Finset (Fin N))
      (f := fun (i : Fin N) (b : Fin N → ℝ) ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i * b j)
      (fun i _ ↦ integrable_sum_fin _ fun j _ ↦
        (memLp_eval_pi_rician hκ i).integrable_mul (memLp_eval_pi_rician hκ j))]
  have hterm1 : (∑ i : Fin N, ∫ b : Fin N → ℝ, b i ^ 2 ∂μ) = (N : ℝ) := by
    have h1 : ∀ i : Fin N, ∫ b : Fin N → ℝ, b i ^ 2 ∂μ = 1 := fun i ↦
      (integral_eval_pi_rician hκ i (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)).trans
        (integral_sq_ricianAmplitudeMeasure hκ)
    simp [h1]
  have hterm2 :
      (∑ i : Fin N, ∫ b : Fin N → ℝ,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i * b j ∂μ) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), ∫ b, b i * b j ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ hsum_j i
  have hoff :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        ∫ b, b i * b j ∂μ) =
        (∑ i : Fin N, ((Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℝ)) *
          (Real.pi / (4 * (1 + κ)) * Real.laguerreHalf (-κ) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          ∫ b, b i * b j ∂μ = Real.pi / (4 * (1 + κ)) * Real.laguerreHalf (-κ) ^ 2 := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
      rw [integral_coord_mul_coord_pi_rician hκ hij, integral_id_ricianAmplitudeMeasure hκ]
      calc _ = Real.sqrt (Real.pi / (4 * (1 + κ))) ^ 2 * Real.laguerreHalf (-κ) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hterm1, hterm2, hoff, ← mul_assoc, card_lt_sum_fin N]

private lemma abs_integral_nond_sub_los_le (N : ℕ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    |∫ p, (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2
        ∂ricianAmplitudePairMeasure N κ_g κ_h -
      ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
        (Real.pi / (4 * (1 + κ_h)) * Real.laguerreHalf (-κ_h) ^ 2))| ≤
      2 * (N : ℝ) ^ 2 *
        Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  let μ_g := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g
  let μ_h := Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h
  let f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun p ↦ ∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2
  let g : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p ↦ ∑ i : Fin N, p.2 i
  have hf_mem : MemLp f 2 (μ_g.prod μ_h) := by
    refine memLp_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [mul_pow] using
      ((memLp_orderStatistic_pi_rician hκg i).integrable_sq).mul_prod
        ((memLp_orderStatistic_pi_rician hκh i).integrable_sq)
  have hg_mem : MemLp g 2 (μ_g.prod μ_h) := by
    refine memLp_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [one_mul] using
      (integrable_const (μ := μ_g) (1 : ℝ)).mul_prod ((memLp_eval_pi_rician hκh i).integrable_sq)
  have hg_int :
      ∫ p, g p ^ 2 ∂(μ_g.prod μ_h) =
        (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ_h)) * Real.laguerreHalf (-κ_h) ^ 2) := by
    have hprod :=
      integral_prod_mul (μ := μ_g) (ν := μ_h)
        (fun _ : Fin N → ℝ ↦ (1 : ℝ)) (fun b : Fin N → ℝ ↦ (∑ i : Fin N, b i) ^ 2)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hprod
    change ∫ p, (∑ i : Fin N, p.2 i) ^ 2 ∂(μ_g.prod μ_h) = _
    rw [hprod]
    exact integral_sum_sq_pi_rician N hκh
  rw [ricianAmplitudePairMeasure_def, ← hg_int,
    ← integral_sub hf_mem.integrable_sq hg_mem.integrable_sq]
  have hdiff_sq :
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ f p ^ 2 - g p ^ 2) =
        fun p ↦ (f p - g p) * (f p + g p) := by ext p; ring
  rw [hdiff_sq]
  have h1_bound :
      ∫ p, (f p - g p) ^ 2 ∂(μ_g.prod μ_h) ≤
        (N : ℝ) ^ 2 * ∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g := by
    have hpt :
        ∀ p : (Fin N → ℝ) × (Fin N → ℝ),
          (f p - g p) ^ 2 ≤ (∑ i : Fin N, (p.1 i - 1) ^ 2) * (∑ i : Fin N, p.2 i ^ 2) := by
      intro p
      have hfg :
          f p - g p =
            ∑ i : Fin N,
              (TauCeti.orderStatistic i p.1 - TauCeti.orderStatistic i (fun _ : Fin N ↦ (1 : ℝ))) *
                TauCeti.orderStatistic i p.2 := by
        dsimp only [f, g]
        conv_lhs =>
          arg 2
          rw [← sum_orderStatistic_mul_of_eq_one_left (a := fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ rfl)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfg]
      calc _ ≤ (∑ i : Fin N,
              (TauCeti.orderStatistic i p.1 -
                TauCeti.orderStatistic i (fun _ : Fin N ↦ (1 : ℝ))) ^ 2) *
              (∑ i : Fin N, TauCeti.orderStatistic i p.2 ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ _ := by
            rw [sum_comp_orderStatistic N (fun x : ℝ ↦ x ^ 2) p.2]
            exact mul_le_mul_of_nonneg_right
              (sum_sq_orderStatistic_sub_le N p.1 (fun _ ↦ 1))
              (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hint_sub : ∀ i : Fin N, Integrable (fun a : Fin N → ℝ ↦ (a i - 1) ^ 2) μ_g :=
      fun i ↦ ((memLp_eval_pi_rician hκg i).sub (memLp_const 1)).integrable_sq
    have hint_rhs :=
      (integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦ hint_sub i).mul_prod
        (integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦
          (memLp_eval_pi_rician hκh i).integrable_sq)
    refine (integral_mono ((hf_mem.sub hg_mem).integrable_sq) hint_rhs hpt).trans_eq ?_
    rw [integral_prod_mul (μ := μ_g) (ν := μ_h)
        (fun a : Fin N → ℝ ↦ ∑ i : Fin N, (a i - 1) ^ 2)
        (fun b : Fin N → ℝ ↦ ∑ i : Fin N, b i ^ 2),
      integral_sum_fin (Finset.univ : Finset (Fin N)) (fun i _ ↦ hint_sub i),
      integral_sum_fin (Finset.univ : Finset (Fin N)) (fun i _ ↦
        (memLp_eval_pi_rician hκh i).integrable_sq)]
    have hint1 : ∀ i : Fin N, ∫ a : Fin N → ℝ, (a i - 1) ^ 2 ∂μ_g =
        ∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g := fun i ↦
      integral_eval_pi_rician hκg i (by fun_prop : Measurable fun x : ℝ ↦ (x - 1) ^ 2)
    have hint2 :
        ∀ i : Fin N,
          ∫ b : Fin N → ℝ, b i ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h) = 1 :=
      fun i ↦ (integral_eval_pi_rician hκh i (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)).trans
        (integral_sq_ricianAmplitudeMeasure hκh)
    simp only [hint1, hint2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; ring
  have h2_bound : ∫ p, (f p + g p) ^ 2 ∂(μ_g.prod μ_h) ≤ 4 * (N : ℝ) ^ 2 := by
    have hf2 : ∫ p, f p ^ 2 ∂(μ_g.prod μ_h) ≤ (N : ℝ) ^ 2 := by
      have hpt :
          ∀ p : (Fin N → ℝ) × (Fin N → ℝ),
            f p ^ 2 ≤ (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2) := fun p ↦ by
        calc _ ≤ (∑ i : Fin N, TauCeti.orderStatistic i p.1 ^ 2) *
                (∑ i : Fin N, TauCeti.orderStatistic i p.2 ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = _ := by
              rw [sum_comp_orderStatistic N (fun x : ℝ ↦ x ^ 2) p.1,
                sum_comp_orderStatistic N (fun x : ℝ ↦ x ^ 2) p.2]
      have hint_rhs :=
        (integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦
          (memLp_eval_pi_rician hκg i).integrable_sq).mul_prod
          (integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦
            (memLp_eval_pi_rician hκh i).integrable_sq)
      refine (integral_mono hf_mem.integrable_sq hint_rhs hpt).trans_eq ?_
      rw [integral_prod_mul (μ := μ_g) (ν := μ_h)
          (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2)
          (fun b : Fin N → ℝ ↦ ∑ i : Fin N, b i ^ 2),
        integral_sum_fin (Finset.univ : Finset (Fin N)) (fun i _ ↦
          (memLp_eval_pi_rician hκg i).integrable_sq),
        integral_sum_fin (Finset.univ : Finset (Fin N)) (fun i _ ↦
          (memLp_eval_pi_rician hκh i).integrable_sq)]
      simp_rw [integral_eval_pi_rician hκg _ (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2),
        integral_eval_pi_rician hκh _ (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2),
        integral_sq_ricianAmplitudeMeasure hκg, integral_sq_ricianAmplitudeMeasure hκh]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    have hg2 : ∫ p, g p ^ 2 ∂(μ_g.prod μ_h) ≤ (N : ℝ) ^ 2 := by
      have hpt :
          ∀ p : (Fin N → ℝ) × (Fin N → ℝ),
            g p ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, p.2 i ^ 2 := fun p ↦ by
        simpa [g] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ p.2 i)
      have hint_rhs := ((integrable_const (μ := μ_g) (N : ℝ)).mul_prod
        (integrable_sum_fin (Finset.univ : Finset (Fin N)) fun i _ ↦
          (memLp_eval_pi_rician hκh i).integrable_sq))
      refine (integral_mono hg_mem.integrable_sq hint_rhs hpt).trans_eq ?_
      rw [integral_prod_mul (μ := μ_g) (ν := μ_h)
          (fun _ : Fin N → ℝ ↦ (N : ℝ))
          (fun b : Fin N → ℝ ↦ ∑ i : Fin N, b i ^ 2),
        integral_const, probReal_univ, one_smul,
        integral_sum_fin (Finset.univ : Finset (Fin N)) (fun i _ ↦
          (memLp_eval_pi_rician hκh i).integrable_sq)]
      simp_rw [integral_eval_pi_rician hκh _ (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2),
        integral_sq_ricianAmplitudeMeasure hκh]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    have hpt2 : ∀ p, (f p + g p) ^ 2 ≤ 2 * f p ^ 2 + 2 * g p ^ 2 := fun p ↦ by
      nlinarith [sq_nonneg (f p - g p)]
    have hrhs_eq :
        ∫ p, (2 * f p ^ 2 + 2 * g p ^ 2) ∂(μ_g.prod μ_h) =
          2 * ∫ p, f p ^ 2 ∂(μ_g.prod μ_h) + 2 * ∫ p, g p ^ 2 ∂(μ_g.prod μ_h) := by
      rw [integral_add (hf_mem.integrable_sq.const_mul 2) (hg_mem.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    refine (integral_mono (hf_mem.add hg_mem).integrable_sq
      ((hf_mem.integrable_sq.const_mul 2).add (hg_mem.integrable_sq.const_mul 2)) hpt2).trans ?_
    change ∫ p, (2 * f p ^ 2 + 2 * g p ^ 2) ∂(μ_g.prod μ_h) ≤ 4 * (N : ℝ) ^ 2
    linarith
  have hsqrt1 :
      Real.sqrt (∫ p, (f p - g p) ^ 2 ∂(μ_g.prod μ_h)) ≤
        (N : ℝ) * Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g) := by
    calc _ ≤ Real.sqrt ((N : ℝ) ^ 2 * ∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g) :=
          Real.sqrt_le_sqrt h1_bound
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsqrt2 : Real.sqrt (∫ p, (f p + g p) ^ 2 ∂(μ_g.prod μ_h)) ≤ 2 * (N : ℝ) := by
    calc _ ≤ Real.sqrt ((2 * (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := Real.sqrt_sq (by positivity)
  calc _ ≤ Real.sqrt (∫ p, (f p - g p) ^ 2 ∂(μ_g.prod μ_h)) *
          Real.sqrt (∫ p, (f p + g p) ^ 2 ∂(μ_g.prod μ_h)) :=
        abs_integral_mul_le_sqrt_integral_sq (hf_mem.sub hg_mem) (hf_mem.add hg_mem)
    _ ≤ ((N : ℝ) * Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g)) * (2 * (N : ℝ)) :=
        mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

private lemma integral_ricianPair_swap_symm (N : ℕ) {κ_g κ_h : ℝ} (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h)
    (φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (hφ : ∀ a b, φ a b = φ b a) :
    ∫ p, φ p.1 p.2 ∂ricianAmplitudePairMeasure N κ_g κ_h =
      ∫ p, φ p.1 p.2 ∂ricianAmplitudePairMeasure N κ_h κ_g := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκg
  have := isProbabilityMeasure_ricianAmplitudeMeasure hκh
  rw [ricianAmplitudePairMeasure_def, ricianAmplitudePairMeasure_def]
  have hmp :
      MeasurePreserving (MeasurableEquiv.prodComm)
        ((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g).prod
          (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h))
        ((Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_h).prod
          (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure κ_g)) :=
    Measure.measurePreserving_swap
  rw [← hmp.integral_comp' (g := fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ φ p.1 p.2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hφ p.1 p.2)

private lemma avgDiagChannelGain_swap (N : ℕ) (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h = avgDiagChannelGain N ϱ_t ϱ_r κ_h κ_g := by
  rw [avgDiagChannelGain_def, avgDiagChannelGain_def]
  congr 1
  exact integral_ricianPair_swap_symm N hκg hκh (fun a b ↦ (∑ i : Fin N, a i * b i) ^ 2)
    fun a b ↦ by congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma avgNonDiagChannelGain_swap (N : ℕ) (ϱ_t ϱ_r : ℝ) {κ_g κ_h : ℝ}
    (hκg : 0 ≤ κ_g) (hκh : 0 ≤ κ_h) :
    avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h = avgNonDiagChannelGain N ϱ_t ϱ_r κ_h κ_g := by
  rw [avgNonDiagChannelGain_def, avgNonDiagChannelGain_def]
  congr 1
  exact integral_ricianPair_swap_symm N hκg hκh
    (fun a b ↦ (∑ i : Fin N, TauCeti.orderStatistic i a * TauCeti.orderStatistic i b) ^ 2)
    fun a b ↦ by congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Section IV-B Case I (`K_Effect_0`, conventional RIS): for fixed $N$ and $\kappa_{\mathbf{h}}
\ge 0$, as $\kappa_{\mathbf{g}} \to \infty$, `avgDiagChannelGain` converges to the single-link
LoS limit. -/
theorem tendsto_avgDiagChannelGain_atTop_left (N : ℕ) (ϱ_t ϱ_r : ℝ)
    {κ_h : ℝ} (hκh : 0 ≤ κ_h) :
    Tendsto (fun κ_g : ℝ ↦ avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h) atTop
      (𝓝 (ϱ_t * ϱ_r *
        ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ_h)) * Real.laguerreHalf (-κ_h) ^ 2)))) := by
  have h1h : 0 < 1 + κ_h := by linarith
  have hcore :=
    tendsto_pi_div_mul_laguerreHalf_sq.mul_const
      ((N : ℝ) * ((N : ℝ) - 1) *
        (Real.pi / (4 * (1 + κ_h)) * Real.laguerreHalf (-κ_h) ^ 2))
  have hfull := (hcore.const_add (N : ℝ)).const_mul (ϱ_t * ϱ_r)
  rw [one_mul] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ_g hκg
  have h1g : 0 < 1 + κ_g := by linarith
  rw [avgDiagChannelGain_eq N ϱ_t ϱ_r hκg hκh]
  congr 1; field_simp [h1g.ne', h1h.ne']; ring

/-- Section IV-B Case I (`K_Effect_0`, proposed RIS): for fixed $N$ and $\kappa_{\mathbf{h}}
\ge 0$, as $\kappa_{\mathbf{g}} \to \infty$, `avgNonDiagChannelGain` converges to the same
single-link LoS limit as `avgDiagChannelGain`. -/
theorem tendsto_avgNonDiagChannelGain_atTop_left (N : ℕ) (ϱ_t ϱ_r : ℝ)
    {κ_h : ℝ} (hκh : 0 ≤ κ_h) :
    Tendsto (fun κ_g : ℝ ↦ avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h) atTop
      (𝓝 (ϱ_t * ϱ_r *
        ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ_h)) * Real.laguerreHalf (-κ_h) ^ 2)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt :
      Tendsto (fun κ_g : ℝ ↦ Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g))
        atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      tendsto_integral_sub_one_sq_riceMeasure_unitSecondMoment
    simp_rw [ricianAmplitudeMeasure_def]
    rwa [Real.sqrt_zero] at h
  have hlim0 :
      Tendsto (fun κ_g : ℝ ↦ |ϱ_t * ϱ_r| * (2 * (N : ℝ) ^ 2 *
        Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g))) atTop (𝓝 0) := by
    simpa using (hsqrt.const_mul (2 * (N : ℝ) ^ 2)).const_mul |ϱ_t * ϱ_r|
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ_g hκg
  rw [Real.norm_eq_abs, avgNonDiagChannelGain_def, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_nond_sub_los_le N hκg hκh) (abs_nonneg _)

/-- Section IV-B Case I (`K_Effect_0` and Appendix A): for fixed $N$ and $\kappa_{\mathbf{h}}
\ge 0$, the channel-gain gap $\mathfrak{g}_{\mathrm{nond}} - \mathfrak{g}_{\mathrm{diag}}$
vanishes as $\kappa_{\mathbf{g}} \to \infty$. -/
theorem tendsto_avgNonDiagChannelGain_sub_avgDiagChannelGain_atTop_left (N : ℕ) (ϱ_t ϱ_r : ℝ)
    {κ_h : ℝ} (hκh : 0 ≤ κ_h) :
    Tendsto
      (fun κ_g : ℝ ↦
        avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h - avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h)
      atTop (𝓝 0) := by
  simpa using
    (tendsto_avgNonDiagChannelGain_atTop_left N ϱ_t ϱ_r hκh).sub
      (tendsto_avgDiagChannelGain_atTop_left N ϱ_t ϱ_r hκh)

/-- Symmetric Section IV-B Case I (`K_Effect_0`, conventional RIS): as $\kappa_{\mathbf{h}} \to
\infty$ with $\kappa_{\mathbf{g}} \ge 0$ fixed, `avgDiagChannelGain` converges to the
single-link LoS limit. -/
theorem tendsto_avgDiagChannelGain_atTop_right (N : ℕ) (ϱ_t ϱ_r : ℝ)
    {κ_g : ℝ} (hκg : 0 ≤ κ_g) :
    Tendsto (fun κ_h : ℝ ↦ avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h) atTop
      (𝓝 (ϱ_t * ϱ_r *
        ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ_g)) * Real.laguerreHalf (-κ_g) ^ 2)))) := by
  refine (tendsto_avgDiagChannelGain_atTop_left N ϱ_t ϱ_r hκg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ_h hκh
  exact avgDiagChannelGain_swap N ϱ_t ϱ_r hκh hκg

/-- Symmetric Section IV-B Case I (`K_Effect_0`, proposed RIS): as $\kappa_{\mathbf{h}} \to
\infty$ with $\kappa_{\mathbf{g}} \ge 0$ fixed, `avgNonDiagChannelGain` converges to the
single-link LoS limit. -/
theorem tendsto_avgNonDiagChannelGain_atTop_right (N : ℕ) (ϱ_t ϱ_r : ℝ)
    {κ_g : ℝ} (hκg : 0 ≤ κ_g) :
    Tendsto (fun κ_h : ℝ ↦ avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h) atTop
      (𝓝 (ϱ_t * ϱ_r *
        ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ_g)) * Real.laguerreHalf (-κ_g) ^ 2)))) := by
  refine (tendsto_avgNonDiagChannelGain_atTop_left N ϱ_t ϱ_r hκg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ_h hκh
  exact avgNonDiagChannelGain_swap N ϱ_t ϱ_r hκh hκg

/-- Symmetric Section IV-B Case I (`K_Effect_0` and Appendix A): as $\kappa_{\mathbf{h}} \to
\infty$ with $\kappa_{\mathbf{g}} \ge 0$ fixed, $\mathfrak{g}_{\mathrm{nond}} -
\mathfrak{g}_{\mathrm{diag}} \to 0$. -/
theorem tendsto_avgNonDiagChannelGain_sub_avgDiagChannelGain_atTop_right (N : ℕ) (ϱ_t ϱ_r : ℝ)
    {κ_g : ℝ} (hκg : 0 ≤ κ_g) :
    Tendsto
      (fun κ_h : ℝ ↦
        avgNonDiagChannelGain N ϱ_t ϱ_r κ_g κ_h - avgDiagChannelGain N ϱ_t ϱ_r κ_g κ_h)
      atTop (𝓝 0) := by
  simpa using
    (tendsto_avgNonDiagChannelGain_atTop_right N ϱ_t ϱ_r hκg).sub
      (tendsto_avgDiagChannelGain_atTop_right N ϱ_t ϱ_r hκg)

/-- Section IV-B Case I (`K_Effect_2`, conventional RIS): as $(\kappa_{\mathbf{g}},
\kappa_{\mathbf{h}}) \to (\infty, \infty)$ simultaneously, `avgDiagChannelGain` converges to the
deterministic LoS upper bound $\varrho_t\varrho_r N^2$. -/
theorem tendsto_avgDiagChannelGain_atTop_prod_atTop (N : ℕ) (ϱ_t ϱ_r : ℝ) :
    Tendsto (fun κ : ℝ × ℝ ↦ avgDiagChannelGain N ϱ_t ϱ_r κ.1 κ.2)
      (atTop ×ˢ atTop) (𝓝 (ϱ_t * ϱ_r * (N : ℝ) ^ 2)) := by
  have hf1 := tendsto_pi_div_mul_laguerreHalf_sq.comp
    (Filter.tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (atTop ×ˢ atTop) atTop)
  have hf2 := tendsto_pi_div_mul_laguerreHalf_sq.comp
    (Filter.tendsto_snd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (atTop ×ˢ atTop) atTop)
  have hfull := (((hf1.mul hf2).const_mul ((N : ℝ) * ((N : ℝ) - 1))).const_add (N : ℝ)).const_mul
    (ϱ_t * ϱ_r)
  have hval :
      ϱ_t * ϱ_r * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (1 * 1)) = ϱ_t * ϱ_r * (N : ℝ) ^ 2 := by
    ring
  rw [hval] at hfull
  refine hfull.congr' ?_
  filter_upwards [Filter.Eventually.prod_mk (eventually_ge_atTop (0 : ℝ))
    (eventually_ge_atTop (0 : ℝ))] with κ hκ
  have h1g : 0 < 1 + κ.1 := by linarith [hκ.1]
  have h1h : 0 < 1 + κ.2 := by linarith [hκ.2]
  have h1g' : κ.1 + 1 ≠ 0 := by linarith [hκ.1]
  have h1h' : κ.2 + 1 ≠ 0 := by linarith [hκ.2]
  rw [avgDiagChannelGain_eq N ϱ_t ϱ_r hκ.1 hκ.2]
  dsimp only [Function.comp_apply]
  congr 1; field_simp [h1g.ne', h1h.ne', h1g', h1h']; ring

/-- Section IV-B Case I (`K_Effect_2`, proposed RIS): as $(\kappa_{\mathbf{g}},
\kappa_{\mathbf{h}}) \to (\infty, \infty)$ simultaneously, `avgNonDiagChannelGain` also
converges to the deterministic LoS upper bound $\varrho_t\varrho_r N^2$. -/
theorem tendsto_avgNonDiagChannelGain_atTop_prod_atTop (N : ℕ) (ϱ_t ϱ_r : ℝ) :
    Tendsto (fun κ : ℝ × ℝ ↦ avgNonDiagChannelGain N ϱ_t ϱ_r κ.1 κ.2)
      (atTop ×ˢ atTop) (𝓝 (ϱ_t * ϱ_r * (N : ℝ) ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt :
      Tendsto (fun κ_g : ℝ ↦ Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ_g))
        atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      tendsto_integral_sub_one_sq_riceMeasure_unitSecondMoment
    simp_rw [ricianAmplitudeMeasure_def]
    rwa [Real.sqrt_zero] at h
  have hlim1 :
      Tendsto (fun κ : ℝ × ℝ ↦
        2 * (N : ℝ) ^ 2 * Real.sqrt (∫ x, (x - 1) ^ 2 ∂ricianAmplitudeMeasure κ.1))
        (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (hsqrt.comp Filter.tendsto_fst).const_mul (2 * (N : ℝ) ^ 2)
  have hsub1 :
      Tendsto (fun κ_h : ℝ ↦
        (N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ_h)) * Real.laguerreHalf (-κ_h) ^ 2 - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pi_div_mul_laguerreHalf_sq.sub (tendsto_const_nhds (x :=
      (1 : ℝ)))).const_mul
      ((N : ℝ) * ((N : ℝ) - 1))
  have hlim2 :
      Tendsto (fun κ : ℝ × ℝ ↦
        |(N : ℝ) * ((N : ℝ) - 1) *
          (Real.pi / (4 * (1 + κ.2)) * Real.laguerreHalf (-κ.2) ^ 2 - 1)|)
        (atTop ×ˢ atTop) (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hsub1
    rw [abs_zero] at h; exact h.comp Filter.tendsto_snd
  have hlim := ((hlim1.add hlim2).const_mul |ϱ_t * ϱ_r|)
  rw [add_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Filter.Eventually.prod_mk (eventually_ge_atTop (0 : ℝ))
    (eventually_ge_atTop (0 : ℝ))] with κ hκ
  rw [Real.norm_eq_abs, avgNonDiagChannelGain_def, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set I := ∫ p, (∑ i : Fin N, TauCeti.orderStatistic i p.1 * TauCeti.orderStatistic i p.2) ^ 2
    ∂ricianAmplitudePairMeasure N κ.1 κ.2
  set M := (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
    (Real.pi / (4 * (1 + κ.2)) * Real.laguerreHalf (-κ.2) ^ 2)
  have hM : M - (N : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) *
      (Real.pi / (4 * (1 + κ.2)) * Real.laguerreHalf (-κ.2) ^ 2 - 1) := by dsimp only [M]; ring
  calc |I - (N : ℝ) ^ 2| = |(I - M) + (M - (N : ℝ) ^ 2)| := by ring_nf
    _ ≤ |I - M| + |M - (N : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ _ := by rw [hM]; exact add_le_add_left (abs_integral_nond_sub_los_le N hκ.1 hκ.2) _

/-! ### Section IV-B Case II ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = 0$), Theorem 1,
Appendix B, and Cross-Moment Counterexample -/

/-- Closed-form average channel gain (`scaling_law_conven_2`) of the conventional diagonal RIS
in Rayleigh fading ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = 0$):
$$\mathfrak{g}_{\mathrm{diag}} = \varrho_t\varrho_r\left(N + N(N-1)\frac{\pi^2}{16}\right).$$ -/
theorem avgDiagChannelGain_zero_zero (N : ℕ) (ϱ_t ϱ_r : ℝ) :
    avgDiagChannelGain N ϱ_t ϱ_r 0 0 =
      ϱ_t * ϱ_r * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (Real.pi ^ 2 / 16)) := by
  rw [avgDiagChannelGain_eq N ϱ_t ϱ_r le_rfl le_rfl]
  simp only [neg_zero, Real.laguerreHalf_zero, one_pow, mul_one, zero_add, div_one]; ring

/-- Rényi exponential spacing representation (`scaling_law_proposed_2`) of the squared Rayleigh
order statistics $(a_{(1)}^2, \dots, a_{(N)}^2)$ when $\kappa_{\mathbf{g}} = 0$: their joint law
coincides with the pushforward of i.i.d. unit-rate exponential variables under `renyiSpacingMap N`.
-/
theorem map_orderStatistics_sq_pi_rician_zero_eq_renyiSpacingMap (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0).map
        (fun a : Fin N → ℝ ↦ fun i : Fin N ↦ TauCeti.orderStatistic i a ^ 2) =
      (Measure.pi fun _ : Fin N ↦ expMeasure (1 : ℝ)).map (renyiSpacingMap N) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure le_rfl
  have hsq_exp : (ricianAmplitudeMeasure 0).map (fun x : ℝ ↦ x ^ 2) = expMeasure (1 : ℝ) := by
    rw [ricianAmplitudeMeasure_zero, rayleighMeasure_map_sq (by positivity)]
    congr 1; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpi_sq :
      (Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0).map
          (fun a : Fin N → ℝ ↦ fun m : Fin N ↦ a m ^ 2) =
        Measure.pi fun _ : Fin N ↦ expMeasure (1 : ℝ) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin N ↦ ricianAmplitudeMeasure 0)
      (f := fun (_ : Fin N) (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)
    simp only [hsq_exp] at h; exact h
  have hae :
      (fun a : Fin N → ℝ ↦ fun i : Fin N ↦ TauCeti.orderStatistic i a ^ 2) =ᵐ[
        Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0]
      ((fun z : Fin N → ℝ ↦ fun i : Fin N ↦ TauCeti.orderStatistic i z) ∘
        (fun a : Fin N → ℝ ↦ fun m : Fin N ↦ a m ^ 2)) := by
    filter_upwards [ae_nonneg_pi_rician (N := N) le_rfl] with a ha
    ext i; dsimp only [Function.comp_apply]
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
      fun _ hx _ hy hxy ↦ (sq_le_sq₀ hx hy).mpr hxy
    exact (TauCeti.orderStatistic_comp_of_monotoneOn (fun x : ℝ ↦ x ^ 2) hmono
      (fun m ↦ ha m) i).symm
  have hm1 : Measurable (fun a : Fin N → ℝ ↦ fun m : Fin N ↦ a m ^ 2) :=
    Measurable.of_eval fun m ↦ (measurable_pi_apply m).pow_const 2
  have hm2 : Measurable (fun z : Fin N → ℝ ↦ fun i : Fin N ↦ TauCeti.orderStatistic i z) :=
    Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  rw [Measure.map_congr hae, ← Measure.map_map hm2 hm1, hpi_sq,
    map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap zero_lt_one]

/-- Second moment of the $i$-th Rayleigh order statistic via Rényi spacings:
$$\mathbb{E}[a_{(i)}^2] = \sum_{k \le i} \frac{1}{N - k}.$$ -/
theorem integral_sq_orderStatistic_rayleigh (N : ℕ) (i : Fin N) :
    ∫ a, TauCeti.orderStatistic i a ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0) =
      ∑ k ∈ Finset.Iic i, (1 : ℝ) / ((N : ℝ) - (k : ℕ)) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure le_rfl
  have hm : Measurable (fun a : Fin N → ℝ ↦ fun m : Fin N ↦ TauCeti.orderStatistic m a ^ 2) :=
    Measurable.of_eval fun m ↦ (TauCeti.measurable_orderStatistic m).pow_const 2
  have hmarg :
      ((Measure.pi fun _ : Fin N ↦ expMeasure (1 : ℝ)).map (renyiSpacingMap N)).map
          (fun z : Fin N → ℝ ↦ z i) =
        (Measure.pi fun _ : Fin N ↦ expMeasure (1 : ℝ)).map (TauCeti.orderStatistic i) := by
    rw [Measure.map_map (measurable_pi_apply i) (measurable_renyiSpacingMap N),
      map_orderStatistic_pi_expMeasure zero_lt_one i]
    rfl
  change
    ∫ a, (fun z : Fin N → ℝ ↦ z i) (fun m : Fin N ↦ TauCeti.orderStatistic m a ^ 2)
      ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0) =
    ∑ k ∈ Finset.Iic i, (1 : ℝ) / ((N : ℝ) - (k : ℕ))
  rw [← integral_map hm.aemeasurable (measurable_pi_apply i).aestronglyMeasurable,
    map_orderStatistics_sq_pi_rician_zero_eq_renyiSpacingMap N]
  have hid_eq :
      (∫ y, y i ∂((Measure.pi fun _ : Fin N ↦ expMeasure (1 : ℝ)).map (renyiSpacingMap N))) =
        ∫ y, id ((fun z : Fin N → ℝ ↦ z i) y)
          ∂((Measure.pi fun _ : Fin N ↦ expMeasure (1 : ℝ)).map (renyiSpacingMap N)) := rfl
  rw [hid_eq,
    ← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable,
    hmarg,
    integral_map (TauCeti.measurable_orderStatistic i).aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable]
  simp only [id_eq]
  rw [integral_orderStatistic_expMeasure zero_lt_one i]
  simp only [inv_one, one_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext m; simp

/-- Harmonic sum formula (`scaling_law_proposed_3`) for the diagonal sum of squared second moments
in Rayleigh fading ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = 0$):
$$\sum_{i=1}^N \left(\mathbb{E}[a_{(i)}^2]\right)^2 =
\sum_{i=0}^{N-1} \left(\sum_{k \le i} \frac{1}{N - k}\right)^2.$$ -/
theorem sum_sq_integral_sq_orderStatistic_rayleigh (N : ℕ) :
    ∑ i : Fin N,
        (∫ a, TauCeti.orderStatistic i a ^ 2
          ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0)) ^ 2 =
      ∑ i : Fin N, (∑ k ∈ Finset.Iic i, (1 : ℝ) / ((N : ℝ) - (k : ℕ))) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_sq_orderStatistic_rayleigh N i]

/-- **Theorem 1** (, `scaling_law_proposed_4`) and Appendix B
(`scaling_law_proposed_5`–`scaling_law_proposed_6`): for $\kappa_{\mathbf{g}} = 0$, the PDF of
the $i$-th order statistic $a_{(i)}$ (0-indexed `i : Fin N`, corresponding to 1-indexed
$i' = i + 1$) is the alternating linear combination of Rayleigh PDFs
$$f_{a_{(i)}}(x) = \sum_{k=0}^{i} \binom{N}{i - k}\binom{N - 1 - i + k}{k}(-1)^k\,
f_X\!\left(x;\, \sigma = \frac{1}{\sqrt{2(N - i + k)}}\right).$$ -/
theorem orderStatisticPDFReal_rayleigh (N : ℕ) (i : Fin N) (x : ℝ) :
    orderStatisticPDFReal N i (cdf (ricianAmplitudeMeasure 0))
        (rayleighPDFReal (Real.sqrt 2 / 2)) x =
      ∑ k ∈ Finset.range ((i : ℕ) + 1),
        (N.choose ((i : ℕ) - k) : ℝ) * ((N - 1 - (i : ℕ) + k).choose k : ℝ) *
          (-1 : ℝ) ^ k *
          rayleighPDFReal (1 / Real.sqrt (2 * ((N - (i : ℕ) + k : ℕ) : ℝ))) x := by
  have hσ0 : 0 < Real.sqrt 2 / 2 := by positivity
  have hσ0_sq : 2 * (Real.sqrt 2 / 2) ^ 2 = 1 := by
    calc 2 * (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 2 := by ring
      _ = 2 / 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 1 := by norm_num
  rcases le_or_gt x 0 with hx | hx
  · rw [orderStatisticPDFReal_def, rayleighPDFReal_of_nonpos hx, mul_zero]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [rayleighPDFReal_of_nonpos hx, mul_zero]
  · rw [orderStatisticPDFReal_def, ricianAmplitudeMeasure_zero,
      cdf_rayleighMeasure_of_nonneg hσ0 hx.le, rayleighPDFReal_of_pos hσ0 hx, hσ0_sq,
      div_one, sub_sub_cancel]
    have hcoeff_div : x / (Real.sqrt 2 / 2) ^ 2 = 2 * x := by
      calc x / (Real.sqrt 2 / 2) ^ 2 = 2 * x / (2 * (Real.sqrt 2 / 2) ^ 2) := by ring
        _ = 2 * x := by rw [hσ0_sq, div_one]
    rw [hcoeff_div]
    have hexp_pow :
        (Real.exp (-x ^ 2)) ^ (N - 1 - (i : ℕ)) * Real.exp (-x ^ 2) =
          (Real.exp (-x ^ 2)) ^ (N - (i : ℕ)) := by rw [← pow_succ]; congr 1; omega
    have hbinom :
        (1 - Real.exp (-x ^ 2)) ^ (i : ℕ) =
          ∑ k ∈ Finset.range ((i : ℕ) + 1),
            ((i : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k * (Real.exp (-x ^ 2)) ^ k := by
      rw [sub_eq_add_neg, add_comm (1 : ℝ) (-Real.exp (-x ^ 2)), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    calc _ = 2 * x * orderStatisticCoeff N i * (1 - Real.exp (-x ^ 2)) ^ (i : ℕ) *
            ((Real.exp (-x ^ 2)) ^ (N - 1 - (i : ℕ)) * Real.exp (-x ^ 2)) := by ring
      _ = ∑ k ∈ Finset.range ((i : ℕ) + 1),
            2 * x * orderStatisticCoeff N i * ((i : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k *
              ((Real.exp (-x ^ 2)) ^ (N - (i : ℕ)) * (Real.exp (-x ^ 2)) ^ k) := by
          rw [hexp_pow, hbinom, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpos_m : 0 < N - (i : ℕ) + k := by omega
          have hm_pos : (0 : ℝ) < ((N - (i : ℕ) + k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_m
          let σ_k : ℝ := 1 / Real.sqrt (2 * ((N - (i : ℕ) + k : ℕ) : ℝ))
          have hσk_pos : 0 < σ_k := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
          have hσk_sq : σ_k ^ 2 = 1 / (2 * ((N - (i : ℕ) + k : ℕ) : ℝ)) := by
            dsimp only [σ_k]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          have hray :
              rayleighPDFReal σ_k x =
                2 * ((N - (i : ℕ) + k : ℕ) : ℝ) * x *
                  ((Real.exp (-x ^ 2)) ^ (N - (i : ℕ)) * (Real.exp (-x ^ 2)) ^ k) := by
            rw [rayleighPDFReal_of_pos hσk_pos hx, hσk_sq, ← pow_add, ← Real.exp_nat_mul]
            have hx_div : x / (1 / (2 * ((N - (i : ℕ) + k : ℕ) : ℝ))) =
                2 * ((N - (i : ℕ) + k : ℕ) : ℝ) * x := by field_simp [hm_pos.ne']
            have hexp_div :
                -x ^ 2 / (2 * (1 / (2 * ((N - (i : ℕ) + k : ℕ) : ℝ)))) =
                  ((N - (i : ℕ) + k : ℕ) : ℝ) * (-x ^ 2) := by field_simp [hm_pos.ne']
            rw [hx_div, hexp_div]
          rw [hray, ← orderStatisticCoeff_mul_choose_div N i hk_le]
          field_simp [hm_pos.ne']

/-- Exact first moment (`scaling_law_proposed_8`–`scaling_law_proposed_9`) of the $i$-th order
statistic $a_{(i)}$ in Rayleigh fading ($\kappa_{\mathbf{g}} = 0$):
$$\mathbb{E}[a_{(i)}] = \frac{\sqrt{\pi}}{2} \sum_{k=0}^{i}
\binom{N}{i - k}\binom{N - 1 - i + k}{k}(-1)^k \frac{1}{\sqrt{N - i + k}}.$$ -/
theorem integral_orderStatistic_rayleigh (N : ℕ) (i : Fin N) :
    ∫ a, TauCeti.orderStatistic i a ∂(Measure.pi fun _ : Fin N ↦ ricianAmplitudeMeasure 0) =
      (Real.sqrt Real.pi / 2) *
        ∑ k ∈ Finset.range ((i : ℕ) + 1),
          (N.choose ((i : ℕ) - k) : ℝ) * ((N - 1 - (i : ℕ) + k).choose k : ℝ) *
            (-1 : ℝ) ^ k / Real.sqrt ((N - (i : ℕ) + k : ℕ) : ℝ) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure le_rfl
  have hdens :
      ricianAmplitudeMeasure 0 =
        volume.withDensity fun x ↦ ENNReal.ofReal (rayleighPDFReal (Real.sqrt 2 / 2) x) := by
    rw [ricianAmplitudeMeasure_zero, rayleighMeasure_def]
    congr 1; ext x; exact rayleighPDF_eq_ofReal _ x
  have hord :=
    integral_orderStatistic_pi_withDensity_eq (E := ℝ) i
      (measurable_rayleighPDFReal _).aemeasurable
      (fun x ↦ rayleighPDFReal_nonneg _ x) hdens (g := id) aestronglyMeasurable_id
  simp only [id_eq, smul_eq_mul] at hord
  rw [hord]
  have hfun :
      (fun x : ℝ ↦
        orderStatisticPDFReal N i (cdf (ricianAmplitudeMeasure 0))
          (rayleighPDFReal (Real.sqrt 2 / 2)) x * x) =
      fun x ↦
        ∑ k ∈ Finset.range ((i : ℕ) + 1),
          ((N.choose ((i : ℕ) - k) : ℝ) * ((N - 1 - (i : ℕ) + k).choose k : ℝ) *
            (-1 : ℝ) ^ k) *
            (rayleighPDFReal (1 / Real.sqrt (2 * ((N - (i : ℕ) + k : ℕ) : ℝ))) x * x) := by
    ext x; rw [orderStatisticPDFReal_rayleigh N i x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, integral_sum_fin _ (fun k _ ↦ ?_), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpos_m : 0 < N - (i : ℕ) + k := by omega
    have hm_pos : (0 : ℝ) < ((N - (i : ℕ) + k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_m
    let σ_k : ℝ := 1 / Real.sqrt (2 * ((N - (i : ℕ) + k : ℕ) : ℝ))
    have hσk_pos : 0 < σ_k := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    rw [integral_const_mul]
    have hmom :
        ∫ x, rayleighPDFReal σ_k x * x =
          (Real.sqrt Real.pi / 2) / Real.sqrt ((N - (i : ℕ) + k : ℕ) : ℝ) := by
      have hid := integral_rayleighMeasure_eq σ_k id
      simp only [id_eq, smul_eq_mul] at hid
      rw [← hid, integral_id_rayleighMeasure hσk_pos]
      dsimp only [σ_k]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      rw [Real.sq_sqrt (by norm_num)]
    rw [hmom]; ring
  · let σ_k : ℝ := 1 / Real.sqrt (2 * ((N - (i : ℕ) + k : ℕ) : ℝ))
    have hint : Integrable (fun x : ℝ ↦ x) (rayleighMeasure σ_k) := by
      simpa only [pow_one] using integrable_pow_rayleighMeasure σ_k 1
    exact ((integrable_rayleighMeasure_iff σ_k (g := fun x : ℝ ↦ x)).mp hint).const_mul _

private lemma sum_sq_integral_sq_orderStatistic_rayleigh_two :
    ∑ i : Fin 2,
        (∫ a, TauCeti.orderStatistic i a ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ ricianAmplitudeMeasure 0)) *
        (∫ b, TauCeti.orderStatistic i b ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ ricianAmplitudeMeasure 0)) = 5 / 2 := by
  have hsq :
      ∑ i : Fin 2,
          (∫ a, TauCeti.orderStatistic i a ^ 2
            ∂(Measure.pi fun _ : Fin 2 ↦ ricianAmplitudeMeasure 0)) ^ 2 = 5 / 2 := by
    rw [sum_sq_integral_sq_orderStatistic_rayleigh 2, Fin.sum_univ_two]
    have h0 : Finset.Iic (0 : Fin 2) = {0} := by decide
    have h1 : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
    rw [h0, h1]
    simp only [Finset.sum_singleton, Fin.val_zero, Nat.cast_zero, sub_zero,
      Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), Fin.val_one, Nat.cast_one]
    norm_num
  simpa only [sq] using hsq

/-- Exact $N = 2$ Rayleigh average channel gain of the proposed non-diagonal RIS:
$$\mathfrak{g}_{\mathrm{nond}}(2; 0, 0) = \varrho_t\varrho_r\left(\frac{5}{2} +
\frac{\pi^2}{8}\right).$$ -/
theorem avgNonDiagChannelGain_two_rayleigh (ϱ_t ϱ_r : ℝ) :
    avgNonDiagChannelGain 2 ϱ_t ϱ_r 0 0 =
      ϱ_t * ϱ_r * (5 / 2 + Real.pi ^ 2 / 8) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure le_rfl
  let μ₀ := Measure.pi fun _ : Fin 2 ↦ ricianAmplitudeMeasure 0
  rw [avgNonDiagChannelGain_eq_crossMoment 2 ϱ_t ϱ_r le_rfl le_rfl]
  dsimp only; congr 1
  have hoff :
      (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        (∫ a, TauCeti.orderStatistic i a * TauCeti.orderStatistic j a ∂μ₀) *
          (∫ b, TauCeti.orderStatistic i b * TauCeti.orderStatistic j b ∂μ₀)) =
        Real.pi ^ 2 / 16 := by
    rw [Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have h01 :
        ∫ a, TauCeti.orderStatistic 0 a * TauCeti.orderStatistic 1 a ∂μ₀ = Real.pi / 4 := by
      rw [integral_orderStatistic_zero_mul_one_fin_two
          ((memLp_id_two_ricianAmplitudeMeasure le_rfl).integrable one_le_two),
        integral_id_ricianAmplitudeMeasure_zero, div_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
    rw [h01]; ring
  rw [sum_sq_integral_sq_orderStatistic_rayleigh_two, hoff]; ring

/-- Exact $N = 2$ Rayleigh value of the factored cross-moment expression
`factoredNonDiagChannelGain` (`scaling_law_proposed_11`):
$$\varrho_t\varrho_r\left(\frac{5}{2} + 2\pi^2\left(\frac{\sqrt{2}}{4} -
\frac{1}{8}\right)^2\right).$$ -/
theorem factoredNonDiagChannelGain_two_rayleigh (ϱ_t ϱ_r : ℝ) :
    factoredNonDiagChannelGain 2 ϱ_t ϱ_r 0 0 =
      ϱ_t * ϱ_r * (5 / 2 + 2 * Real.pi ^ 2 * (Real.sqrt 2 / 4 - 1 / 8) ^ 2) := by
  have := isProbabilityMeasure_ricianAmplitudeMeasure le_rfl
  let μ₀ := Measure.pi fun _ : Fin 2 ↦ ricianAmplitudeMeasure 0
  rw [factoredNonDiagChannelGain_def]
  dsimp only; congr 1
  have hinv2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hsr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) := by field_simp
      _ = Real.sqrt 2 / 2 := by rw [← sq, Real.sq_sqrt (by norm_num)]
  have hm0 :
      ∫ a, TauCeti.orderStatistic (0 : Fin 2) a ∂μ₀ =
        Real.sqrt Real.pi * Real.sqrt 2 / 4 := by
    rw [integral_orderStatistic_rayleigh 2 0]
    simp only [Fin.val_zero, zero_add, Finset.sum_range_one, tsub_zero, mul_one, pow_zero, add_zero,
      Nat.cast_ofNat]
    norm_num [hinv2]; ring
  have hm1 :
      ∫ a, TauCeti.orderStatistic (1 : Fin 2) a ∂μ₀ =
        Real.sqrt Real.pi * (1 - Real.sqrt 2 / 4) := by
    rw [integral_orderStatistic_rayleigh 2 1]
    simp only [Fin.val_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tsub_zero, Nat.choose_one_right, Nat.cast_ofNat, tsub_self, Nat.choose_zero_right,
      mul_one, pow_zero, add_zero, pow_one, mul_neg_one]
    norm_num; rw [neg_div, hinv2]; ring
  have hoff :
      (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        (∫ a, TauCeti.orderStatistic i a ∂μ₀) *
          (∫ b, TauCeti.orderStatistic i b ∂μ₀) *
          (∫ a, TauCeti.orderStatistic j a ∂μ₀) *
          (∫ b, TauCeti.orderStatistic j b ∂μ₀)) =
        Real.pi ^ 2 * (Real.sqrt 2 / 4 - 1 / 8) ^ 2 := by
    rw [Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero, hm0, hm1]
    calc _ = (Real.sqrt Real.pi ^ 2) ^ 2 *
            (Real.sqrt 2 / 4 - Real.sqrt 2 ^ 2 / 16) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num)]; ring
  rw [sum_sq_integral_sq_orderStatistic_rayleigh_two, hoff]; ring

/-- **Counterexample to the factored cross-moment equality** (`Rician_scaling_law_sort_1`,
`scaling_law_proposed_1`, `scaling_law_proposed_10`, `scaling_law_proposed_11`): for $N = 2$
Rayleigh channels ($\kappa_{\mathbf{g}} = \kappa_{\mathbf{h}} = 0$) and $\varrho_t, \varrho_r > 0$,
`factoredNonDiagChannelGain` is strictly smaller than the true average channel gain
`avgNonDiagChannelGain`. -/
theorem factoredNonDiagChannelGain_lt_avgNonDiagChannelGain_two_rayleigh
    {ϱ_t ϱ_r : ℝ} (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) :
    factoredNonDiagChannelGain 2 ϱ_t ϱ_r 0 0 < avgNonDiagChannelGain 2 ϱ_t ϱ_r 0 0 := by
  rw [factoredNonDiagChannelGain_two_rayleigh, avgNonDiagChannelGain_two_rayleigh]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hϱt hϱr)
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hcoeff : 2 * (Real.sqrt 2 / 4 - 1 / 8) ^ 2 < 1 / 8 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  nlinarith

end Papers.arxiv_2203_08184
