module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.WassersteinSecondOrder

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid

/-!
# Proposition 3.2: Second-Order Wasserstein Expansion

This module formalizes Proposition 3.2 (`\label{p:secondorder}`, Eqs. `\label{eq:exp1}` and
`\label{eq:exp2}`) of Bayraktar, Ekren, and Zhang, *A PDE approach for regret bounds under partial
monitoring* (`arXiv:2209.01256`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.tendsto_secondOrder_pos`: second-order Wasserstein expansion along
  $A^{a, m}_{i, \sqrt{T}}$ when $0 < \hat{a}(i)$ (Eq. `\label{eq:exp1}`).
- `Papers.arxiv_2209_01256.tendsto_secondOrder_neg`: second-order Wasserstein expansion along
  $A^{a, m}_{-i, \sqrt{T}}$ when $0 < \hat{a}(-i)$ (Eq. `\label{eq:exp2}`).
- `Papers.arxiv_2209_01256.tendsto_secondOrder_weighted_pos`,
  `Papers.arxiv_2209_01256.tendsto_secondOrder_weighted_neg`: unconditional $\hat{a}(i)$- and
  $\hat{a}(-i)$-weighted second-order expansions for all $a \in \mathcal{P}(\{0,1\}^K)$.

## Source correspondence

- Sec. 3, Prop. `\label{p:secondorder}` (Eqs. `\label{eq:exp1}`):
  `tendsto_secondOrder_pos`, `tendsto_secondOrder_neg`, `tendsto_secondOrder_weighted_pos`,
  `tendsto_secondOrder_weighted_neg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

/-! ### Section 1: Continuity, Integrability, and Pointwise Identities -/

section SecondOrderExpansion

private lemma integrable_norm_sq' {K : ℕ} (m : P₂ K) :
    Integrable (fun x : E K ↦ ‖x‖ ^ 2) ((m : Prob K) : Meas K) := by
  have hmem : MemLp (id : E K → E K) 2 ((m : Prob K) : Meas K) := m.hasFiniteMoment.memLp_id
  simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_quad_growth' {K : ℕ} (m : P₂ K) {f : E K → ℝ}
    (hf_cont : Continuous f) {C : ℝ} (hbd : ∀ x : E K, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f ((m : Prob K) : Meas K) := by
  have hdom : Integrable (fun x : E K ↦ C * (1 + ‖x‖ ^ 2)) ((m : Prob K) : Meas K) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_sq' m)).const_mul C
  exact hdom.mono' hf_cont.aestronglyMeasurable
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

private lemma continuous_integral_prob_of_quad' {K : ℕ} {α : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] (m : P₂ K) {F : α → E K → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hloc : ∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ B : ℝ,
      ∀ a ∈ U, ∀ z : E K, |F a z| ≤ B * (1 + ‖z‖ ^ 2)) :
    Continuous (fun a : α ↦ ∫ z, F a z ∂((m : Prob K) : Meas K)) := by
  rw [continuous_iff_continuousAt]; intro a₀
  obtain ⟨U, hU, B, hbd⟩ := hloc a₀
  exact MeasureTheory.continuousAt_of_dominated
    (.of_forall fun a ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem hU fun a ha ↦ .of_forall fun z ↦ by
      simpa [Real.norm_eq_abs] using hbd a ha z)
    (((integrable_const (1 : ℝ)).add (integrable_norm_sq' m)).const_mul B)
    (.of_forall fun z ↦ (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma dist_wassersteinConvexComb_left_le {K : ℕ} (s : ℝ) (μ ν : P₂ K) :
    dist (wassersteinConvexComb s μ ν) μ ≤ dist ν μ := by
  let t := max 0 (min 1 s)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heq : wassersteinConvexComb s μ ν = wassersteinConvexComb t μ ν := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [wassersteinConvexComb_toMeasure, wassersteinConvexComb_toMeasure_of_mem_Icc ht]
  rw [heq]
  exact le_of_sq_le_sq ((dist_wassersteinConvexComb_left_sq_le ht μ ν).trans
    (mul_le_of_le_one_left (sq_nonneg _) ht.2)) dist_nonneg

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun T : ℕ ↦ ∑ i ∈ s, f i T) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma one_add_norm_add_smul_sq_le2' {K : ℕ} (x w : E K) {a : ℝ} (ha : |a| ≤ 2) :
    1 + ‖x + a • w‖ ^ 2 ≤ (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have h1 : ‖x + a • w‖ ≤ ‖x‖ + 2 * ‖w‖ := by
    calc ‖x + a • w‖ ≤ ‖x‖ + ‖a • w‖ := norm_add_le x (a • w)
      _ = ‖x‖ + |a| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x‖ + 2 * ‖w‖ := add_le_add_right (mul_le_mul_of_nonneg_right ha (norm_nonneg w)) _
  have h2 : ‖x + a • w‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 8 * ‖w‖ ^ 2 := by
    have hsq : ‖x + a • w‖ ^ 2 ≤ (‖x‖ + 2 * ‖w‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) h1
    nlinarith [sq_nonneg (‖x‖ - 2 * ‖w‖)]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖w‖]

private lemma inv_sqrt_nat_le_two' {T : ℕ} (hT : 1 ≤ T) : |(Real.sqrt (T : ℝ))⁻¹| ≤ 2 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast hT))).trans one_le_two

private lemma abs_mul_le_two_of_mem_uIoc' {θ h : ℝ} (hθ : θ ∈ Set.uIoc (0 : ℝ) 1) (hh : |h| ≤ 2) :
    |θ * h| ≤ 2 := by
  rw [Set.uIoc_of_le zero_le_one] at hθ
  rw [abs_mul, abs_of_pos hθ.1]
  exact (mul_le_of_le_one_left (abs_nonneg h) hθ.2).trans hh

private lemma continuous_inner_Dmu_combo {K : ℕ} {Dmu : P₂ K → E K → E K}
    (hDmu_cont : Continuous (Function.uncurry Dmu)) (m μ_T : P₂ K) (w : E K) (h : ℝ) :
    Continuous (fun q : (ℝ × E K) × ℝ ↦
      ⟪w, Dmu (wassersteinConvexComb q.1.1 m μ_T) (q.1.2 + (q.2 * h) • w)⟫_ℝ) := by
  have hs : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.1.1) := continuous_fst.comp continuous_fst
  have hx : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.1.2) := continuous_snd.comp continuous_fst
  have hθ : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.2) := continuous_snd
  have hμ : Continuous (fun q : (ℝ × E K) × ℝ ↦ wassersteinConvexComb q.1.1 m μ_T) :=
    continuous_wassersteinConvexComb.comp (hs.prodMk (continuous_const (y := (m, μ_T))))
  have hy : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.1.2 + (q.2 * h) • w) :=
    hx.add ((hθ.mul continuous_const).smul continuous_const)
  exact continuous_const.inner (hDmu_cont.comp (hμ.prodMk hy))

private lemma continuous_d2InnerInt_r_slice {K : ℕ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu m x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m μ_T : P₂ K) (wj wk : E K) (h s : ℝ) :
    Continuous (fun q : E K × ℝ ↦
      s * (∑ p : Fin K, wj p *
        d2InnerInt D2mmu m wk p (wassersteinConvexComb (q.2 * s) m μ_T) h q.1)) := by
  refine continuous_const.mul
    (continuous_finset_sum' Finset.univ fun p _ ↦ continuous_const.mul ?_)
  rw [continuous_iff_continuousAt]; intro q₀
  have hbase := continuousAt_d2InnerInt hD2_cont hD2_bd m wk p
    (wassersteinConvexComb (q₀.2 * s) m μ_T) h q₀.1
  have hmap : Continuous (fun q : E K × ℝ ↦
      ((wassersteinConvexComb (q.2 * s) m μ_T, h), q.1)) :=
    ((continuous_wassersteinConvexComb.comp ((continuous_snd.mul continuous_const).prodMk
      (continuous_const (y := (m, μ_T))))).prodMk continuous_const).prodMk continuous_fst
  exact hbase.tendsto.comp hmap.continuousAt

private lemma continuous_d2InnerInt_srx_pair {K : ℕ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu m x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m μ_T : P₂ K) (wj wk : E K) (h : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × E K ↦
      q.1.1 * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
        (wassersteinConvexComb (q.1.2 * q.1.1) m μ_T) h q.2)) := by
  refine (continuous_fst.comp continuous_fst).mul
    (continuous_finset_sum' Finset.univ fun p _ ↦ continuous_const.mul ?_)
  rw [continuous_iff_continuousAt]; intro q₀
  have hbase := continuousAt_d2InnerInt hD2_cont hD2_bd m wk p
    (wassersteinConvexComb (q₀.1.2 * q₀.1.1) m μ_T) h q₀.2
  have hmap : Continuous (fun q : (ℝ × ℝ) × E K ↦
      ((wassersteinConvexComb (q.1.2 * q.1.1) m μ_T, h), q.2)) :=
    ((continuous_wassersteinConvexComb.comp
      (((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_fst)).prodMk
        (continuous_const (y := (m, μ_T))))).prodMk continuous_const).prodMk continuous_snd
  exact hbase.tendsto.comp hmap.continuousAt

private lemma continuous_spatialQuadInt_sx_pair {K : ℕ}
    {DxDmu : P₂ K → E K → Mat K}
    (hDx_cont : Continuous (Function.uncurry DxDmu))
    (m μ_T : P₂ K) (w : E K) (h : ℝ) :
    Continuous (Function.uncurry
      (fun (s : ℝ) (x : E K) ↦ spatialQuadInt DxDmu m w μ_T h s x)) := by
  have hs : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.1.1) := continuous_fst.comp continuous_fst
  have hx : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.1.2) := continuous_snd.comp continuous_fst
  have hθ : Continuous (fun q : (ℝ × E K) × ℝ ↦ q.2) := continuous_snd
  have hM : Continuous (fun q : (ℝ × E K) × ℝ ↦
      DxDmu (wassersteinConvexComb q.1.1 m μ_T) (q.1.2 + (q.2 * h) • w)) :=
    hDx_cont.comp ((continuous_wassersteinConvexComb.comp
      (hs.prodMk (continuous_const (y := (m, μ_T))))).prodMk
      (hx.add ((hθ.mul continuous_const).smul continuous_const)))
  have hdot : Continuous (fun q : (ℝ × E K) × ℝ ↦
      dotProduct w.ofLp ((DxDmu (wassersteinConvexComb q.1.1 m μ_T)
        (q.1.2 + (q.2 * h) • w)).mulVec w.ofLp)) := by
    have hrew : (fun q : (ℝ × E K) × ℝ ↦
        dotProduct w.ofLp ((DxDmu (wassersteinConvexComb q.1.1 m μ_T)
          (q.1.2 + (q.2 * h) • w)).mulVec w.ofLp)) =
        fun q ↦ ∑ p : Fin K, ∑ r : Fin K,
          w p * (DxDmu (wassersteinConvexComb q.1.1 m μ_T) (q.1.2 + (q.2 * h) • w) p r * w r) :=
      funext fun _ ↦ by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hrew]
    exact continuous_finset_sum' Finset.univ fun p _ ↦
      continuous_finset_sum' Finset.univ fun r _ ↦
        continuous_const.mul (((continuous_apply r).comp ((continuous_apply p).comp hM)).mul
          continuous_const)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_const.sub hθ).mul hdot) 0 1

private lemma continuous_d2InnerInt_sr_box {K : ℕ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu m x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m μ_T : P₂ K) (wj wk : E K) (h : ℝ) :
    Continuous (Function.uncurry
      (fun (sr : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) (x : E K) ↦
        sr.1.1 * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
          (wassersteinConvexComb (sr.1.2 * sr.1.1) m μ_T) h x))) :=
  (continuous_d2InnerInt_srx_pair hD2_cont hD2_bd m μ_T wj wk h).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

private lemma d2_srx_abs_bound {K : ℕ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (m : P₂ K) {r₃ C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ μ ∈ Metric.ball m r₃, ∀ x z p q, |D2mmu μ x z p q| ≤ C₃ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    {μ_T : P₂ K} (hball₃ : μ_T ∈ Metric.ball m r₃) {h : ℝ} (hh_ball : h ∈ Metric.ball (0 : ℝ) 2)
    (wj wk : E K) {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : E K) :
    |s * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
      (wassersteinConvexComb (r * s) m μ_T) h x)| ≤
      (∑ p : Fin K, |wj p| *
        (((∑ q : Fin K, |wk q|) * C₃ * (2 + 8 * ‖wk‖ ^ 2)) *
          ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K))) * (1 + ‖x‖ ^ 2) := by
  have hμrs : wassersteinConvexComb (r * s) m μ_T ∈ Metric.ball m r₃ :=
    Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le _ m _).trans_lt
      (Metric.mem_ball.1 hball₃))
  rw [abs_mul, abs_of_nonneg hs.1]
  calc s * |∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
          (wassersteinConvexComb (r * s) m μ_T) h x|
      ≤ 1 * ∑ p : Fin K, |wj p * d2InnerInt D2mmu m wk p
          (wassersteinConvexComb (r * s) m μ_T) h x| :=
        mul_le_mul hs.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
    _ ≤ (∑ p : Fin K, |wj p| *
          (((∑ q : Fin K, |wk q|) * C₃ * (2 + 8 * ‖wk‖ ^ 2)) *
            ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K))) * (1 + ‖x‖ ^ 2) := by
        rw [one_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (d2InnerInt_norm_le hD2_cont m hC₃ hbd₃ wk p hμrs hh_ball x)
          (abs_nonneg _)

private lemma d2_swap_integral_xr {K : ℕ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu m x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m : P₂ K) {r₃ C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ μ ∈ Metric.ball m r₃, ∀ x z p q, |D2mmu μ x z p q| ≤ C₃ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    {μ_T : P₂ K} (hball₃ : μ_T ∈ Metric.ball m r₃) {h : ℝ} (hh_ball : h ∈ Metric.ball (0 : ℝ) 2)
    (wj wk : E K) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, (∫ r in (0 : ℝ)..1, s * (∑ p : Fin K, wj p *
      d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m μ_T) h x))
      ∂((m : Prob K) : Meas K)) =
    ∫ r in (0 : ℝ)..1, ∫ x, s * (∑ p : Fin K, wj p *
      d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m μ_T) h x)
      ∂((m : Prob K) : Meas K) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  let M₂ := ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K)
  let B := ∑ p : Fin K, |wj p| * (((∑ q : Fin K, |wk q|) * C₃ * (2 + 8 * ‖wk‖ ^ 2)) * M₂)
  have hM₂_int : Integrable (fun z : E K ↦ 1 + ‖z‖ ^ 2) ((m : Prob K) : Meas K) :=
    (integrable_const (1 : ℝ)).add (integrable_norm_sq' m)
  have haesm : AEStronglyMeasurable (fun xr : E K × ℝ ↦
      s * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
        (wassersteinConvexComb (xr.2 * s) m μ_T) h xr.1))
      (((m : Prob K) : Meas K).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    ((continuous_d2InnerInt_srx_pair hD2_cont hD2_bd m μ_T wj wk h).comp
      (((continuous_const (y := s)).prodMk continuous_snd).prodMk
        continuous_fst)).aestronglyMeasurable
  have hfin_ioc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hdom : Integrable (fun xr : E K × ℝ ↦ B * (1 + ‖xr.1‖ ^ 2))
      (((m : Prob K) : Meas K).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (hM₂_int.const_mul B).comp_fst (volume.restrict (Set.Ioc (0 : ℝ) 1))
  have hint_prod : Integrable (Function.uncurry fun (x : E K) (r : ℝ) ↦
      s * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
        (wassersteinConvexComb (r * s) m μ_T) h x))
      (((m : Prob K) : Meas K).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    hdom.mono' haesm (.of_forall fun xr ↦ by
      rw [Real.norm_eq_abs]
      exact d2_srx_abs_bound hD2_cont m hC₃ hbd₃ hball₃ hh_ball wj wk hs xr.1)
  exact MeasureTheory.integral_integral_swap hint_prod

private lemma d2_intervalIntegrable_s {K : ℕ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu m x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m : P₂ K) {r₃ C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ μ ∈ Metric.ball m r₃, ∀ x z p q, |D2mmu μ x z p q| ≤ C₃ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    {μ_T : P₂ K} (hball₃ : μ_T ∈ Metric.ball m r₃) {h : ℝ} (hh_ball : h ∈ Metric.ball (0 : ℝ) 2)
    (wj wk : E K) :
    IntervalIntegrable (fun s : ℝ ↦
      ∫ r in (0 : ℝ)..1, ∫ x, s * (∑ p : Fin K, wj p *
        d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m μ_T) h x)
      ∂((m : Prob K) : Meas K)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  let M₂ := ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K)
  let B := ∑ p : Fin K, |wj p| * (((∑ q : Fin K, |wk q|) * C₃ * (2 + 8 * ‖wk‖ ^ 2)) * M₂)
  have hM₂_int : Integrable (fun z : E K ↦ 1 + ‖z‖ ^ 2) ((m : Prob K) : Meas K) :=
    (integrable_const (1 : ℝ)).add (integrable_norm_sq' m)
  have hcont_sr : ContinuousOn (fun sr : ℝ × ℝ ↦
      ∫ x, sr.1 * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
        (wassersteinConvexComb (sr.2 * sr.1) m μ_T) h x) ∂((m : Prob K) : Meas K))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_prob_of_quad' m
      (continuous_d2InnerInt_sr_box hD2_cont hD2_bd m μ_T wj wk h)
      fun _ ↦ ⟨Set.univ, Filter.univ_mem, B, fun sr _ x ↦
        d2_srx_abs_bound hD2_cont m hC₃ hbd₃ hball₃ hh_ball wj wk sr.2.1 x⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro s₀
  refine MeasureTheory.continuousAt_of_dominated
    (.of_forall fun s ↦ ((hcont_sr.comp
      ((continuous_const (y := s.1)).prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨s.2, Set.Ioc_subset_Icc_self hr⟩)).aestronglyMeasurable measurableSet_Ioc))
    (.of_forall fun s ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r _ ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ x, s.1 * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
              (wassersteinConvexComb (r * s.1) m μ_T) h x) ∂((m : Prob K) : Meas K)|
          ≤ ∫ x, |s.1 * (∑ p : Fin K, wj p * d2InnerInt D2mmu m wk p
              (wassersteinConvexComb (r * s.1) m μ_T) h x)| ∂((m : Prob K) : Meas K) :=
            (Real.norm_eq_abs _).symm.trans_le
              ((norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs]))
        _ ≤ ∫ x, B * (1 + ‖x‖ ^ 2) ∂((m : Prob K) : Meas K) :=
            integral_mono (integrable_quad_growth' m
              ((continuous_d2InnerInt_srx_pair hD2_cont hD2_bd m μ_T wj wk h).comp
                ((continuous_const (y := (s.1, r))).prodMk continuous_id))
              (d2_srx_abs_bound hD2_cont m hC₃ hbd₃ hball₃ hh_ball wj wk s.2)).norm
              (hM₂_int.const_mul _)
              (d2_srx_abs_bound hD2_cont m hC₃ hbd₃ hball₃ hh_ball wj wk s.2)
        _ = B * M₂ := integral_const_mul _ _))
    (integrableOn_const (by simp))
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦
      ((hcont_sr.comp
        (continuous_subtype_val.prodMk (continuous_const (y := r))).continuousOn
        (fun s _ ↦ ⟨s.2, Set.Ioc_subset_Icc_self hr⟩)).continuousAt Filter.univ_mem)))

private lemma firstOrder_inner_eq {K : ℕ}
    {Dmu : P₂ K → E K → E K} (hDmu_cont : Continuous (Function.uncurry Dmu))
    (m : P₂ K) {r₁ C₁ : ℝ} (hr₁ : 0 < r₁)
    (hbd₁ : ∀ μ ∈ Metric.ball m r₁, ∀ x : E K, ‖Dmu μ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    (a : AdvDist K) (y : Signal K) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
    ⟪∑ j ∈ S, (a.1 j / hatAdv a y) • stepVec y.1 j,
      expectVec (Dmu m) (m : Prob K)⟫_ℝ =
      ∫ _s in (0 : ℝ)..1, ∑ j ∈ S, (a.1 j / hatAdv a y) *
        ∫ x, ⟪stepVec y.1 j, Dmu m x⟫_ℝ ∂((m : Prob K) : Meas K) := by
  intro S
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, expectVec_apply]
  simp_rw [← integral_mul_const]
  have hint_p : ∀ p : Fin K, Integrable (fun x : E K ↦ (Dmu m x).ofLp p * (stepVec y.1 j).ofLp p)
      ((m : Prob K) : Meas K) := fun p ↦
    integrable_quad_growth' m
      (((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) p).comp
        (hDmu_cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const)
      (C := C₁ * |(stepVec y.1 j).ofLp p|) fun x ↦ by
        rw [abs_mul]
        have hp : |(Dmu m x).ofLp p| ≤ C₁ * (1 + ‖x‖ ^ 2) :=
          (PiLp.norm_apply_le (Dmu m x) p).trans (hbd₁ m (Metric.mem_ball_self hr₁) x)
        exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (by ring)
  exact (MeasureTheory.integral_finsetSum (μ := ((m : Prob K) : Meas K)) _ fun p _ ↦
    hint_p p).symm

private lemma spatial_step_identity {K : ℕ}
    {δu : P₂ K → E K → ℝ} {Dmu : P₂ K → E K → E K} {DxDmu : P₂ K → E K → Mat K}
    (hδ_fderiv : ∀ μ x, HasFDerivAt (δu μ) (innerSL ℝ (Dmu μ x)) x)
    (hDmu_cont : Continuous (Function.uncurry Dmu))
    (hDx_fderiv : ∀ μ x, HasFDerivAt (Dmu μ)
      (Matrix.toEuclideanLin (DxDmu μ x)).toContinuousLinearMap x)
    (hDx_cont : Continuous (Function.uncurry DxDmu))
    (m μ_T : P₂ K) (w x : E K) {h : ℝ} (hh_ne : h ≠ 0) (s : ℝ) :
    (∫ θ in (0 : ℝ)..1, ⟪w, Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)⟫_ℝ) -
      ⟪w, Dmu m x⟫_ℝ =
    h * spatialQuadInt DxDmu m w μ_T h s x +
      (⟪w, Dmu (wassersteinConvexComb s m μ_T) x⟫_ℝ - ⟪w, Dmu m x⟫_ℝ) := by
  let μs := wassersteinConvexComb s m μ_T
  have hgrad := sub_eq_intervalIntegral_grad (hδ_fderiv μs)
    (hDmu_cont.comp (continuous_const.prodMk continuous_id)) x w h
  have htay := secondOrder_taylor_1d (hδ_fderiv μs) (hDx_fderiv μs)
    (hDx_cont.comp (continuous_const.prodMk continuous_id)) x w h
  have hmul : h * ((∫ θ in (0 : ℝ)..1, ⟪w, Dmu μs (x + (θ * h) • w)⟫_ℝ) - ⟪w, Dmu μs x⟫_ℝ) =
      h * (h * spatialQuadInt DxDmu m w μ_T h s x) := by
    have hsp : spatialQuadInt DxDmu m w μ_T h s x =
        ∫ θ in (0 : ℝ)..1, (1 - θ) *
          dotProduct w.ofLp ((DxDmu μs (x + (θ * h) • w)).mulVec w.ofLp) := rfl
    rw [hsp]
    linarith [hgrad, htay]
  have hcancel : (∫ θ in (0 : ℝ)..1, ⟪w, Dmu μs (x + (θ * h) • w)⟫_ℝ) - ⟪w, Dmu μs x⟫_ℝ =
      h * spatialQuadInt DxDmu m w μ_T h s x :=
    mul_left_cancel₀ hh_ne hmul
  linarith [hcancel]

private lemma measure_step_coord_identity {K T : ℕ}
    {Dmu : P₂ K → E K → E K}
    {d2δu : P₂ K → E K → E K → Fin K → ℝ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hd2_lin : ∀ p x, HasWassersteinLinearDeriv (fun μ ↦ (Dmu μ x).ofLp p)
      (fun μ z ↦ d2δu μ x z p))
    (hd2_fderiv : ∀ μ x z p, HasFDerivAt (fun z' ↦ d2δu μ x z' p)
      (innerSL ℝ (WithLp.toLp 2 fun q ↦ D2mmu μ x z p q)) z)
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ μ ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu μ x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m : P₂ K) {r₃ C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ μ ∈ Metric.ball m r₃, ∀ x z p q, |D2mmu μ x z p q| ≤ C₃ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (a : AdvDist K) {y : Signal K} (hy : 0 < hatAdv a y) (hT : 1 ≤ T)
    (hball₃ : rescaledUpdateW m a y T ∈ Metric.ball m r₃)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : E K) (p : Fin K) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
    let μ_T := rescaledUpdateW m a y T
    let h := (Real.sqrt (T : ℝ))⁻¹
    (Dmu (wassersteinConvexComb s m μ_T) x).ofLp p - (Dmu m x).ofLp p =
      h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∫ r in (0 : ℝ)..1,
        s * d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x := by
  intro S μ_T h
  let μs := wassersteinConvexComb s m μ_T
  rw [(hd2_lin p x m μs).2.2]
  have hr_eq : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      (∫ z, d2δu (wassersteinConvexComb r m μs) x z p ∂((μs : Prob K) : Meas K) -
        ∫ z, d2δu (wassersteinConvexComb r m μs) x z p ∂((m : Prob K) : Meas K)) =
      h * ∑ k ∈ S, (a.1 k / hatAdv a y) *
        (s * d2InnerInt D2mmu m (stepVec y.1 k) p
          (wassersteinConvexComb (r * s) m μ_T) h x) := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hrs : r * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_left hs.1 hr.2).trans hs.2⟩
    have hcomb : wassersteinConvexComb r m μs = wassersteinConvexComb (r * s) m μ_T :=
      wassersteinConvexComb_left_comb hr hs m μ_T
    have hμrs₃ : wassersteinConvexComb (r * s) m μ_T ∈ Metric.ball m r₃ :=
      Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le (r * s) m μ_T).trans_lt
        (Metric.mem_ball.1 hball₃))
    have hint_m : Integrable (fun z ↦ d2δu (wassersteinConvexComb (r * s) m μ_T) x z p)
        ((m : Prob K) : Meas K) := ((hd2_lin p x m μ_T).1 (r * s) hrs).1
    have hint_μ : Integrable (fun z ↦ d2δu (wassersteinConvexComb (r * s) m μ_T) x z p)
        ((μ_T : Prob K) : Meas K) := ((hd2_lin p x m μ_T).1 (r * s) hrs).2
    rw [hcomb, integral_wassersteinConvexComb_sub_left hs hint_m hint_μ]
    rw [diff_integral_rescaledUpdate_eq hT m hy
      (fun z ↦ hd2_fderiv (wassersteinConvexComb (r * s) m μ_T) x z p)
      (by
        have hc1 : Continuous (fun z : E K ↦
            fun q : Fin K ↦ D2mmu (wassersteinConvexComb (r * s) m μ_T) x z p q) :=
          continuous_pi fun q ↦ (continuous_apply q).comp ((continuous_apply p).comp
            (hD2_cont.comp ((continuous_const (y := wassersteinConvexComb (r * s) m μ_T)).prodMk
              ((continuous_const (y := x)).prodMk continuous_id))))
        exact (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).comp hc1)
      (C := ∑ _q : Fin K, C₃ * (1 + ‖x‖ ^ 2))
      (by positivity)
      (fun z ↦ by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [Finset.sum_mul]
        have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin K)),
            0 ≤ C₃ * (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := fun _ _ ↦ by positivity
        refine (Finset.sum_le_sum fun q _ ↦ ?_).trans
          (Finset.sum_sq_le_sq_sum_of_nonneg hnonneg)
        dsimp only [Function.comp_apply, WithLp.ofLp_toLp]
        rw [Real.norm_eq_abs]
        have hb := hbd₃ _ hμrs₃ x z p q
        have hq : 1 + ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
          nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖z‖]
        have hle1 : |D2mmu (wassersteinConvexComb (r * s) m μ_T) x z p q| ≤
            C₃ * (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) :=
          (hb.trans (mul_le_mul_of_nonneg_left hq hC₃)).trans_eq (by ring)
        exact pow_le_pow_left₀ (abs_nonneg _) hle1 2)
      hint_m hint_μ]
    dsimp only [h]
    rw [← mul_assoc, mul_comm s (Real.sqrt (T : ℝ))⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, mul_comm s (a.1 k / hatAdv a y), mul_assoc, d2InnerInt_def]
    congr 2
  rw [intervalIntegral.integral_congr hr_eq, intervalIntegral.integral_const_mul]
  congr 1
  have hint_k : ∀ k ∈ S, IntervalIntegrable (fun r : ℝ ↦ (a.1 k / hatAdv a y) *
      (s * d2InnerInt D2mmu m (stepVec y.1 k) p
        (wassersteinConvexComb (r * s) m μ_T) h x)) volume 0 1 := by
    intro k _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.mul (continuous_const.mul ?_)
    rw [continuous_iff_continuousAt]; intro r₀'
    have hbase := continuousAt_d2InnerInt hD2_cont hD2_bd m (stepVec y.1 k) p
      (wassersteinConvexComb (r₀' * s) m μ_T) h x
    have hmap : Continuous (fun r : ℝ ↦ ((wassersteinConvexComb (r * s) m μ_T, h), x)) :=
      ((continuous_wassersteinConvexComb.comp ((continuous_id.mul continuous_const).prodMk
        (continuous_const (y := (m, μ_T))))).prodMk continuous_const).prodMk continuous_const
    exact hbase.tendsto.comp hmap.continuousAt
  rw [intervalIntegral_finset_sum' S hint_k]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

private lemma measure_step_identity {K T : ℕ}
    {Dmu : P₂ K → E K → E K}
    {d2δu : P₂ K → E K → E K → Fin K → ℝ}
    {D2mmu : P₂ K → E K → E K → Mat K}
    (hd2_lin : ∀ p x, HasWassersteinLinearDeriv (fun μ ↦ (Dmu μ x).ofLp p)
      (fun μ z ↦ d2δu μ x z p))
    (hd2_fderiv : ∀ μ x z p, HasFDerivAt (fun z' ↦ d2δu μ x z' p)
      (innerSL ℝ (WithLp.toLp 2 fun q ↦ D2mmu μ x z p q)) z)
    (hD2_cont : Continuous (fun q : P₂ K × E K × E K ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ μ ∈ Metric.ball m₀ r, ∀ x z p q,
      |D2mmu μ x z p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (m : P₂ K) {r₃ C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ μ ∈ Metric.ball m r₃, ∀ x z p q, |D2mmu μ x z p q| ≤ C₃ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (a : AdvDist K) {y : Signal K} (hy : 0 < hatAdv a y) (hT : 1 ≤ T)
    (hball₃ : rescaledUpdateW m a y T ∈ Metric.ball m r₃)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : Finset (Fin K)) (x : E K) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
    let μ_T := rescaledUpdateW m a y T
    let h := (Real.sqrt (T : ℝ))⁻¹
    ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m μ_T) x⟫_ℝ - ⟪stepVec y.1 j, Dmu m x⟫_ℝ =
      h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∫ r in (0 : ℝ)..1,
        s * (∑ p : Fin K, stepVec y.1 j p * d2InnerInt D2mmu m (stepVec y.1 k) p
          (wassersteinConvexComb (r * s) m μ_T) h x) := by
  intro S μ_T h
  let μs := wassersteinConvexComb s m μ_T
  have hcoord : ∀ p : Fin K, (Dmu μs x).ofLp p - (Dmu m x).ofLp p =
      h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∫ r in (0 : ℝ)..1,
        s * d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x :=
    fun p ↦ measure_step_coord_identity hd2_lin hd2_fderiv hD2_cont hD2_bd m hC₃ hbd₃ a hy hT
      hball₃ hs x p
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  have hcoord_sum : (∑ p : Fin K, ((Dmu μs x).ofLp p - (Dmu m x).ofLp p) *
      (stepVec y.1 j).ofLp p) =
      ∑ p : Fin K, (h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∫ r in (0 : ℝ)..1,
        s * d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x) *
        (stepVec y.1 j).ofLp p :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hcoord p]
  rw [hcoord_sum]
  have hswap : (∑ p : Fin K, (h * ∑ k ∈ S, (a.1 k / hatAdv a y) *
      ∫ r in (0 : ℝ)..1, s * d2InnerInt D2mmu m (stepVec y.1 k) p
        (wassersteinConvexComb (r * s) m μ_T) h x) * (stepVec y.1 j).ofLp p) =
      h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∑ p : Fin K, (stepVec y.1 j).ofLp p *
        ∫ r in (0 : ℝ)..1, s * d2InnerInt D2mmu m (stepVec y.1 k) p
          (wassersteinConvexComb (r * s) m μ_T) h x := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hint_p : ∀ p : Fin K, IntervalIntegrable (fun r : ℝ ↦ (stepVec y.1 j).ofLp p *
      (s * d2InnerInt D2mmu m (stepVec y.1 k) p
        (wassersteinConvexComb (r * s) m μ_T) h x)) volume 0 1 := by
    intro p
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.mul (continuous_const.mul ?_)
    rw [continuous_iff_continuousAt]; intro r₀'
    have hbase := continuousAt_d2InnerInt hD2_cont hD2_bd m (stepVec y.1 k) p
      (wassersteinConvexComb (r₀' * s) m μ_T) h x
    have hmap : Continuous (fun r : ℝ ↦ ((wassersteinConvexComb (r * s) m μ_T, h), x)) :=
      ((continuous_wassersteinConvexComb.comp ((continuous_id.mul continuous_const).prodMk
        (continuous_const (y := (m, μ_T))))).prodMk continuous_const).prodMk continuous_const
    exact hbase.tendsto.comp hmap.continuousAt
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_finset_sum' Finset.univ fun p _ ↦ hint_p p]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma inner_Dmu_integrable_x {K : ℕ}
    {Dmu : P₂ K → E K → E K} (hDmu_cont : Continuous (Function.uncurry Dmu))
    (m : P₂ K) {r₁ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hbd₁ : ∀ μ ∈ Metric.ball m r₁, ∀ x : E K, ‖Dmu μ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    {μ_T : P₂ K} (hball₁ : μ_T ∈ Metric.ball m r₁) {h : ℝ} (hh : |h| ≤ 2) (w : E K) (s : ℝ) :
    Integrable (fun x : E K ↦ ∫ θ in (0 : ℝ)..1,
      ⟪w, Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)⟫_ℝ)
      ((m : Prob K) : Meas K) := by
  have hμs₁ : wassersteinConvexComb s m μ_T ∈ Metric.ball m r₁ :=
    Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le s m μ_T).trans_lt
      (Metric.mem_ball.1 hball₁))
  exact integrable_quad_growth' m
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.inner (hDmu_cont.comp (continuous_const.prodMk
        (continuous_fst.add ((continuous_snd.mul continuous_const).smul
          continuous_const))))) 0 1)
    (C := ‖w‖ * C₁ * (2 + 8 * ‖w‖ ^ 2)) fun x ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ‖w‖ * C₁ * (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2)) fun θ hθ ↦ by
          rw [Real.norm_eq_abs]
          calc |⟪w, Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)⟫_ℝ|
              ≤ ‖w‖ * ‖Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖w‖ * (C₁ * (1 + ‖x + (θ * h) • w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hbd₁ _ hμs₁ _) (norm_nonneg _)
            _ ≤ ‖w‖ * (C₁ * ((2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (one_add_norm_add_smul_sq_le2' x w
                    (abs_mul_le_two_of_mem_uIoc' hθ hh)) hC₁) (norm_nonneg _)
            _ = ‖w‖ * C₁ * (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
      rw [sub_zero, abs_one, mul_one] at hle; exact hle

private lemma inner_Dmu_intervalIntegrable_s {K : ℕ}
    {Dmu : P₂ K → E K → E K} (hDmu_cont : Continuous (Function.uncurry Dmu))
    (m : P₂ K) {r₁ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hbd₁ : ∀ μ ∈ Metric.ball m r₁, ∀ x : E K, ‖Dmu μ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    {μ_T : P₂ K} (hball₁ : μ_T ∈ Metric.ball m r₁) {h : ℝ} (hh : |h| ≤ 2) (w : E K) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ x, (∫ θ in (0 : ℝ)..1,
      ⟪w, Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) volume 0 1 := by
  have hcont_pair : Continuous (Function.uncurry
      (fun (s : ℝ) (x : E K) ↦ ∫ θ in (0 : ℝ)..1,
        ⟪w, Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)⟫_ℝ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_inner_Dmu_combo hDmu_cont m μ_T w h) 0 1
  refine (continuous_integral_prob_of_quad' m hcont_pair
    fun _ ↦ ⟨Set.univ, Filter.univ_mem,
      ‖w‖ * C₁ * (2 + 8 * ‖w‖ ^ 2), fun s _ x ↦ ?_⟩).intervalIntegrable 0 1
  have hμs₁ : wassersteinConvexComb s m μ_T ∈ Metric.ball m r₁ :=
    Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le s m μ_T).trans_lt
      (Metric.mem_ball.1 hball₁))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖w‖ * C₁ * (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2)) fun θ hθ ↦ by
      rw [Real.norm_eq_abs]
      calc |⟪w, Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)⟫_ℝ|
          ≤ ‖w‖ * ‖Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • w)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖w‖ * (C₁ * (1 + ‖x + (θ * h) • w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbd₁ _ hμs₁ _) (norm_nonneg _)
        _ ≤ ‖w‖ * (C₁ * ((2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (one_add_norm_add_smul_sq_le2' x w
                (abs_mul_le_two_of_mem_uIoc' hθ hh)) hC₁) (norm_nonneg _)
        _ = ‖w‖ * C₁ * (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
  rw [sub_zero, abs_one, mul_one] at hle; exact hle

private lemma secondOrder_pointwise_identity {K T : ℕ}
    {u : P₂ K → ℝ} {δu : P₂ K → E K → ℝ} {Dmu : P₂ K → E K → E K}
    {d2δu : P₂ K → E K → E K → Fin K → ℝ}
    {DxDmu : P₂ K → E K → Mat K} {D2mmu : P₂ K → E K → E K → Mat K}
    (hu : IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu)
    (m : P₂ K) {r₁ C₁ r₂ C₂ r₃ C₃ : ℝ}
    (hr₁ : 0 < r₁) (hC₁ : 0 ≤ C₁)
    (hbd₁ : ∀ μ ∈ Metric.ball m r₁, ∀ x : E K, ‖Dmu μ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    (hC₂ : 0 ≤ C₂)
    (hbd₂ : ∀ μ ∈ Metric.ball m r₂, ∀ x p q, |DxDmu μ x p q| ≤ C₂ * (1 + ‖x‖ ^ 2))
    (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ μ ∈ Metric.ball m r₃, ∀ x z p q, |D2mmu μ x z p q| ≤ C₃ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    (a : AdvDist K) {y : Signal K} (hy : 0 < hatAdv a y) (hT : 1 ≤ T)
    (hball₁ : rescaledUpdateW m a y T ∈ Metric.ball m r₁)
    (hball₂ : rescaledUpdateW m a y T ∈ Metric.ball m r₂)
    (hball₃ : rescaledUpdateW m a y T ∈ Metric.ball m r₃) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
    let μ_T := rescaledUpdateW m a y T
    let h := (Real.sqrt (T : ℝ))⁻¹
    (T : ℝ) * (u μ_T - u m - h *
      ⟪∑ j ∈ S, (a.1 j / hatAdv a y) • stepVec y.1 j, expectVec (Dmu m) (m : Prob K)⟫_ℝ) =
      (∑ j ∈ S, (a.1 j / hatAdv a y) * ∫ s in (0 : ℝ)..1, ∫ x,
        spatialQuadInt DxDmu m (stepVec y.1 j) μ_T h s x ∂((m : Prob K) : Meas K)) +
      (∑ j ∈ S, ∑ k ∈ S, (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
        ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, ∫ x, s * (∑ p : Fin K, stepVec y.1 j p *
          d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x)
        ∂((m : Prob K) : Meas K)) := by
  intro S μ_T h
  obtain ⟨hC1, hDx_fderiv, hDx_cont, _, hd2_lin, _, hd2_fderiv, hD2_cont, hD2_bd⟩ := hu
  obtain ⟨hlin, _, hδ_fderiv, hDmu_cont, _⟩ := hC1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hh_ne : h ≠ 0 := inv_ne_zero hsqrt_ne
  have hh_le2 : |h| ≤ 2 := inv_sqrt_nat_le_two' hT
  have hh_sq : (T : ℝ) * h ^ 2 = 1 := by
    dsimp only [h]; rw [inv_pow, Real.sq_sqrt hT_pos.le, mul_inv_cancel₀ hT_pos.ne']
  have hh_ball : h ∈ Metric.ball (0 : ℝ) 2 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast hT))).trans_lt one_lt_two
  have hu_diff : u μ_T - u m = h * ∫ s in (0 : ℝ)..1, ∑ j ∈ S, (a.1 j / hatAdv a y) *
      ∫ x, (∫ θ in (0 : ℝ)..1, ⟪stepVec y.1 j,
        Dmu (wassersteinConvexComb s m μ_T) (x + (θ * h) • stepVec y.1 j)⟫_ℝ)
      ∂((m : Prob K) : Meas K) := by
    rw [(hlin m μ_T).2.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hμs : wassersteinConvexComb s m μ_T ∈ Metric.ball m r₁ :=
      Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le s m μ_T).trans_lt
        (Metric.mem_ball.1 hball₁))
    exact diff_integral_rescaledUpdate_eq hT m hy
      (hδ_fderiv _) (hDmu_cont.comp (continuous_const.prodMk continuous_id)) hC₁ (hbd₁ _ hμs)
      ((hlin m μ_T).1 s hs).1 ((hlin m μ_T).1 s hs).2
  have hfirst_eq := firstOrder_inner_eq hDmu_cont m hr₁ hbd₁ a y
  have hsub_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (∑ j ∈ S, (a.1 j / hatAdv a y) * ∫ x, (∫ θ in (0 : ℝ)..1,
        ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m μ_T)
          (x + (θ * h) • stepVec y.1 j)⟫_ℝ) ∂((m : Prob K) : Meas K)) -
      (∑ j ∈ S, (a.1 j / hatAdv a y) * ∫ x, ⟪stepVec y.1 j, Dmu m x⟫_ℝ
        ∂((m : Prob K) : Meas K)) =
      h * ((∑ j ∈ S, (a.1 j / hatAdv a y) * ∫ x,
        spatialQuadInt DxDmu m (stepVec y.1 j) μ_T h s x ∂((m : Prob K) : Meas K)) +
        (∑ j ∈ S, ∑ k ∈ S, (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
          ∫ x, (∫ r in (0 : ℝ)..1, s * (∑ p : Fin K, stepVec y.1 j p *
            d2InnerInt D2mmu m (stepVec y.1 k) p
              (wassersteinConvexComb (r * s) m μ_T) h x)) ∂((m : Prob K) : Meas K))) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [← Finset.sum_sub_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← integral_sub]
    · have hsub_x : ∀ x : E K,
          (∫ θ in (0 : ℝ)..1, ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m μ_T)
            (x + (θ * h) • stepVec y.1 j)⟫_ℝ) - ⟪stepVec y.1 j, Dmu m x⟫_ℝ =
          h * spatialQuadInt DxDmu m (stepVec y.1 j) μ_T h s x +
          h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∫ r in (0 : ℝ)..1,
            s * (∑ p : Fin K, stepVec y.1 j p * d2InnerInt D2mmu m (stepVec y.1 k) p
              (wassersteinConvexComb (r * s) m μ_T) h x) := fun x ↦ by
        rw [spatial_step_identity hδ_fderiv hDmu_cont hDx_fderiv hDx_cont m μ_T
          (stepVec y.1 j) x hh_ne s,
          measure_step_identity hd2_lin hd2_fderiv hD2_cont hD2_bd m hC₃ hbd₃ a hy hT
            hball₃ hs j x]
      simp_rw [hsub_x]
      have hint_sp_x : Integrable (fun x : E K ↦
          h * spatialQuadInt DxDmu m (stepVec y.1 j) μ_T h s x) ((m : Prob K) : Meas K) := by
        obtain ⟨hbd_sp, hcont_sp⟩ := spatialQuadInt_props hDx_cont m hC₂ hbd₂ (stepVec y.1 j)
        have hmemU : (μ_T, h) ∈ Metric.ball m r₂ ×ˢ Metric.ball (0 : ℝ) 2 := ⟨hball₂, hh_ball⟩
        let p₀ : ↥(Metric.ball m r₂ ×ˢ Metric.ball (0 : ℝ) 2) := ⟨(μ_T, h), hmemU⟩
        exact (integrable_quad_growth' m
          (hcont_sp.comp ((continuous_const (y := (p₀, s))).prodMk continuous_id))
          (hbd_sp _ hmemU s)).const_mul h
      have hint_d2_k : ∀ k ∈ S, Integrable (fun x : E K ↦ ∫ r in (0 : ℝ)..1,
          s * (∑ p : Fin K, stepVec y.1 j p * d2InnerInt D2mmu m (stepVec y.1 k) p
            (wassersteinConvexComb (r * s) m μ_T) h x)) ((m : Prob K) : Meas K) := by
        intro k _
        refine integrable_quad_growth' m
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (continuous_d2InnerInt_r_slice hD2_cont hD2_bd m μ_T
              (stepVec y.1 j) (stepVec y.1 k) h s) 0 1)
          (C := ∑ p : Fin K, |stepVec y.1 j p| *
            (((∑ q : Fin K, |stepVec y.1 k q|) * C₃ * (2 + 8 * ‖stepVec y.1 k‖ ^ 2)) *
              ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K))) fun x ↦ ?_
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := (∑ p : Fin K, |stepVec y.1 j p| *
            (((∑ q : Fin K, |stepVec y.1 k q|) * C₃ * (2 + 8 * ‖stepVec y.1 k‖ ^ 2)) *
              ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K))) * (1 + ‖x‖ ^ 2)) fun r _ ↦ by
            rw [Real.norm_eq_abs]
            exact d2_srx_abs_bound hD2_cont m hC₃ hbd₃ hball₃ hh_ball
              (stepVec y.1 j) (stepVec y.1 k) (r := r) hs x
        rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hle; exact hle
      have hint_ms_x : Integrable (fun x : E K ↦
          h * ∑ k ∈ S, (a.1 k / hatAdv a y) * ∫ r in (0 : ℝ)..1,
            s * (∑ p : Fin K, stepVec y.1 j p * d2InnerInt D2mmu m (stepVec y.1 k) p
              (wassersteinConvexComb (r * s) m μ_T) h x)) ((m : Prob K) : Meas K) :=
        (MeasureTheory.integrable_finsetSum S fun k hk ↦
          (hint_d2_k k hk).const_mul _).const_mul h
      rw [integral_add hint_sp_x hint_ms_x, integral_const_mul, integral_const_mul,
        MeasureTheory.integral_finsetSum S fun k hk ↦ (hint_d2_k k hk).const_mul _,
        mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul]; ring
    · exact inner_Dmu_integrable_x hDmu_cont m hC₁ hbd₁ hball₁ hh_le2 (stepVec y.1 j) s
    · exact integrable_quad_growth' m
        (continuous_const.inner (hDmu_cont.comp (continuous_const.prodMk continuous_id)))
        (C := ‖stepVec y.1 j‖ * C₁) fun x ↦ by
          calc |⟪stepVec y.1 j, Dmu m x⟫_ℝ|
              ≤ ‖stepVec y.1 j‖ * ‖Dmu m x‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖stepVec y.1 j‖ * (C₁ * (1 + ‖x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hbd₁ m (Metric.mem_ball_self hr₁) x) (norm_nonneg _)
            _ = ‖stepVec y.1 j‖ * C₁ * (1 + ‖x‖ ^ 2) := by ring
  have hint_sp_s : ∀ j ∈ S, IntervalIntegrable (fun s : ℝ ↦ (a.1 j / hatAdv a y) *
      ∫ x, spatialQuadInt DxDmu m (stepVec y.1 j) μ_T h s x ∂((m : Prob K) : Meas K))
      volume 0 1 := by
    intro j _
    obtain ⟨hbd_sp, _⟩ := spatialQuadInt_props hDx_cont m hC₂ hbd₂ (stepVec y.1 j)
    have hmemU : (μ_T, h) ∈ Metric.ball m r₂ ×ˢ Metric.ball (0 : ℝ) 2 := ⟨hball₂, hh_ball⟩
    exact (Continuous.mul continuous_const (continuous_integral_prob_of_quad' m
      (continuous_spatialQuadInt_sx_pair hDx_cont m μ_T (stepVec y.1 j) h)
      fun _ ↦ ⟨Set.univ, Filter.univ_mem, _, fun s _ x ↦
        hbd_sp _ hmemU s x⟩)).intervalIntegrable 0 1
  have hint_d2_s : ∀ (j k : Finset (Fin K)), IntervalIntegrable (fun s : ℝ ↦
      (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
      ∫ r in (0 : ℝ)..1, ∫ x, s * (∑ p : Fin K, stepVec y.1 j p *
        d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x)
      ∂((m : Prob K) : Meas K)) volume 0 1 := fun j k ↦
    (d2_intervalIntegrable_s hD2_cont hD2_bd m hC₃ hbd₃ hball₃ hh_ball
      (stepVec y.1 j) (stepVec y.1 k)).const_mul _
  rw [hu_diff, hfirst_eq, ← mul_sub, ← intervalIntegral.integral_sub]
  · have hscale_Th : ∀ z : ℝ, (T : ℝ) * (h * (h * z)) = z := fun z ↦ by
      calc (T : ℝ) * (h * (h * z)) = ((T : ℝ) * h ^ 2) * z := by ring
        _ = z := by rw [hh_sq, one_mul]
    rw [intervalIntegral.integral_congr hsub_s, intervalIntegral.integral_const_mul, hscale_Th,
      intervalIntegral.integral_add (intervalIntegrable_finset_sum' S hint_sp_s)
        ((intervalIntegrable_finset_sum' S fun j _ ↦
          intervalIntegrable_finset_sum' S fun k _ ↦ hint_d2_s j k).congr fun s hs ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hs
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [d2_swap_integral_xr hD2_cont hD2_bd m hC₃ hbd₃ hball₃ hh_ball
              (stepVec y.1 j) (stepVec y.1 k) (Set.Ioc_subset_Icc_self hs)])]
    congr 1
    · rw [intervalIntegral_finset_sum' S hint_sp_s]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    · have hcongr : ∫ s in (0 : ℝ)..1, ∑ j ∈ S, ∑ k ∈ S,
          (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
          ∫ x, (∫ r in (0 : ℝ)..1, s * (∑ p : Fin K, stepVec y.1 j p *
            d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x))
          ∂((m : Prob K) : Meas K) =
          ∫ s in (0 : ℝ)..1, ∑ j ∈ S, ∑ k ∈ S,
            (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
            ∫ r in (0 : ℝ)..1, ∫ x, s * (∑ p : Fin K, stepVec y.1 j p *
              d2InnerInt D2mmu m (stepVec y.1 k) p (wassersteinConvexComb (r * s) m μ_T) h x)
            ∂((m : Prob K) : Meas K) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [d2_swap_integral_xr hD2_cont hD2_bd m hC₃ hbd₃ hball₃ hh_ball
          (stepVec y.1 j) (stepVec y.1 k) hs]
      rw [hcongr, intervalIntegral_finset_sum' S fun j _ ↦
        intervalIntegrable_finset_sum' S fun k _ ↦ hint_d2_s j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral_finset_sum' S fun k _ ↦ hint_d2_s j k]
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  · exact intervalIntegrable_finset_sum' S fun j _ ↦
      (inner_Dmu_intervalIntegrable_s hDmu_cont m hC₁ hbd₁ hball₁ hh_le2
        (stepVec y.1 j)).const_mul _
  · exact intervalIntegrable_const

/-! ### Section 2: General Signal Limit and Proposition 3.2 -/

private lemma tendsto_secondOrder_signal {K : ℕ}
    {u : P₂ K → ℝ} {δu : P₂ K → E K → ℝ} {Dmu : P₂ K → E K → E K}
    {d2δu : P₂ K → E K → E K → Fin K → ℝ}
    {DxDmu : P₂ K → E K → Mat K} {D2mmu : P₂ K → E K → E K → Mat K}
    (hu : IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu)
    (m : P₂ K) (a : AdvDist K) {y : Signal K} (hy : 0 < hatAdv a y) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
    Tendsto (fun T : ℕ ↦ (T : ℝ) * (u (rescaledUpdateW m a y T) - u m -
      (Real.sqrt T)⁻¹ *
        ⟪∑ j ∈ S, (a.1 j / hatAdv a y) • stepVec y.1 j,
          expectVec (Dmu m) (m : Prob K)⟫_ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a y) *
          dotProduct (stepVec y.1 j).ofLp
            ((expectMatrix (DxDmu m) (m : Prob K)).mulVec (stepVec y.1 j).ofLp) +
        (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S, (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
          dotProduct (stepVec y.1 j).ofLp
            ((expectDoubleMatrix (D2mmu m) (m : Prob K)).mulVec (stepVec y.1 k).ofLp))) := by
  intro S
  have ⟨hC1, _, hDx_cont, hDx_bd, _, _, _, hD2_cont, hD2_bd⟩ := hu
  obtain ⟨_, _, _, _, hDmu_bd⟩ := hC1
  obtain ⟨r₁, hr₁, C₁, hC₁, hbd₁⟩ := hDmu_bd m
  obtain ⟨r₂, hr₂, C₂, hC₂, hbd₂⟩ := hDx_bd m
  obtain ⟨r₃, hr₃, C₃, hC₃, hbd₃⟩ := hD2_bd m
  let r₀ := min r₁ (min r₂ r₃)
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hν : Tendsto (fun T : ℕ ↦ rescaledUpdateW m a y T) atTop (𝓝 m) :=
    tendsto_rescaledUpdateW m hy
  have hlim_sp : Tendsto (fun T : ℕ ↦ ∑ j ∈ S, (a.1 j / hatAdv a y) *
      ∫ s in (0 : ℝ)..1, ∫ x, spatialQuadInt DxDmu m (stepVec y.1 j) (rescaledUpdateW m a y T)
        (Real.sqrt (T : ℝ))⁻¹ s x ∂((m : Prob K) : Meas K)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a y) *
        dotProduct (stepVec y.1 j).ofLp
          ((expectMatrix (DxDmu m) (m : Prob K)).mulVec (stepVec y.1 j).ofLp))) := by
    rw [Finset.mul_sum]
    refine tendsto_finset_sum' S fun j _ ↦ ?_
    rw [mul_left_comm]
    exact (tendsto_spatial_secondOrder hDx_cont hDx_bd m hν (stepVec y.1 j)).const_mul _
  have hlim_d2 : Tendsto (fun T : ℕ ↦ ∑ j ∈ S, ∑ k ∈ S,
      (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
      ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, ∫ x, s * (∑ p : Fin K, stepVec y.1 j p *
        d2InnerInt D2mmu m (stepVec y.1 k) p
          (wassersteinConvexComb (r * s) m (rescaledUpdateW m a y T))
          (Real.sqrt (T : ℝ))⁻¹ x) ∂((m : Prob K) : Meas K)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
        (a.1 j / hatAdv a y) * (a.1 k / hatAdv a y) *
        dotProduct (stepVec y.1 j).ofLp
          ((expectDoubleMatrix (D2mmu m) (m : Prob K)).mulVec (stepVec y.1 k).ofLp))) := by
    rw [Finset.mul_sum]
    refine tendsto_finset_sum' S fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine tendsto_finset_sum' S fun k _ ↦ ?_
    rw [mul_left_comm]
    exact (tendsto_double_secondOrder hD2_cont hD2_bd m hν
      (stepVec y.1 j) (stepVec y.1 k)).const_mul _
  refine (hlim_sp.add hlim_d2).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hν.eventually (Metric.ball_mem_nhds m hr₀)]
    with T hT hball
  have hball₁ : rescaledUpdateW m a y T ∈ Metric.ball m r₁ :=
    Metric.mem_ball.2 ((Metric.mem_ball.1 hball).trans_le (min_le_left _ _))
  have hball₂ : rescaledUpdateW m a y T ∈ Metric.ball m r₂ :=
    Metric.mem_ball.2 ((Metric.mem_ball.1 hball).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hball₃ : rescaledUpdateW m a y T ∈ Metric.ball m r₃ :=
    Metric.mem_ball.2 ((Metric.mem_ball.1 hball).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
  exact (secondOrder_pointwise_identity hu m hr₁ hC₁ hbd₁ hC₂ hbd₂ hC₃ hbd₃ a hy hT
    hball₁ hball₂ hball₃).symm

/-- Proposition 3.2 (`\label{p:secondorder}`, Eq. `\label{eq:exp1}`, positive signal):
second-order Wasserstein expansion along $A^{a, m}_{i, \sqrt{T}}$ when $0 < \hat{a}(i)$. -/
theorem tendsto_secondOrder_pos {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ}
    {DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ}
    (hu : IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) (hy : 0 < hatAdv a (i, true)) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j)
    Tendsto (fun T : ℕ ↦ (T : ℝ) * (u (rescaledUpdateW m a (i, true) T) - u m +
      (Real.sqrt T)⁻¹ *
        ⟪advMeanShiftPos a i,
          expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a (i, true)) *
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            ((expectMatrix (DxDmu m)
              (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
              (subsetVec K (Finset.univ \ j)).ofLp) +
        (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
          (a.1 j / hatAdv a (i, true)) * (a.1 k / hatAdv a (i, true)) *
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            ((expectDoubleMatrix (D2mmu m)
              (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
              (subsetVec K (Finset.univ \ k)).ofLp))) := by
  intro S
  have hS_eq : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)) = S := by
    ext j; simp [S, signalOf_def]
  have heq_first : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)),
      (a.1 j / hatAdv a (i, true)) • stepVec i j) = -advMeanShiftPos a i := by
    rw [hS_eq, advMeanShiftPos_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [stepVec_of_mem hj, smul_neg]
  have hbase := tendsto_secondOrder_signal hu m a hy
  dsimp only at hbase
  rw [heq_first, inner_neg_left] at hbase
  simp_rw [mul_neg, sub_neg_eq_add] at hbase
  have hlim_eq :
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)),
          (a.1 j / hatAdv a (i, true)) *
          dotProduct (stepVec i j).ofLp
            ((expectMatrix (DxDmu m) (m : Prob K)).mulVec (stepVec i j).ofLp) +
        (1 / 2 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)),
          ∑ k ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)),
            (a.1 j / hatAdv a (i, true)) * (a.1 k / hatAdv a (i, true)) *
            dotProduct (stepVec i j).ofLp
              ((expectDoubleMatrix (D2mmu m) (m : Prob K)).mulVec (stepVec i k).ofLp) =
      (1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a (i, true)) *
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            ((expectMatrix (DxDmu m) (m : Prob K)).mulVec
              (subsetVec K (Finset.univ \ j)).ofLp) +
        (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
          (a.1 j / hatAdv a (i, true)) * (a.1 k / hatAdv a (i, true)) *
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            ((expectDoubleMatrix (D2mmu m) (m : Prob K)).mulVec
              (subsetVec K (Finset.univ \ k)).ofLp) := by
    rw [hS_eq]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [stepVec_of_mem hj, Finset.compl_eq_univ_sdiff, WithLp.ofLp_neg, neg_dotProduct,
        Matrix.mulVec_neg, dotProduct_neg, neg_neg]
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      rw [stepVec_of_mem hj, stepVec_of_mem hk, Finset.compl_eq_univ_sdiff,
        Finset.compl_eq_univ_sdiff, WithLp.ofLp_neg, WithLp.ofLp_neg, neg_dotProduct,
        Matrix.mulVec_neg, dotProduct_neg, neg_neg]
  rwa [hlim_eq] at hbase

/-- Proposition 3.2 (`\label{p:secondorder}`, Eq. `\label{eq:exp2}`, negative signal):
second-order Wasserstein expansion along $A^{a, m}_{-i, \sqrt{T}}$ when $0 < \hat{a}(-i)$. -/
theorem tendsto_secondOrder_neg {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ}
    {DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ}
    (hu : IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) (hy : 0 < hatAdv a (i, false)) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j)
    Tendsto (fun T : ℕ ↦ (T : ℝ) * (u (rescaledUpdateW m a (i, false) T) - u m -
      (Real.sqrt T)⁻¹ *
        ⟪advMeanShiftNeg a i,
          expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a (i, false)) *
          dotProduct (subsetVec K j).ofLp
            ((expectMatrix (DxDmu m)
              (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
              (subsetVec K j).ofLp) +
        (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
          (a.1 j / hatAdv a (i, false)) * (a.1 k / hatAdv a (i, false)) *
          dotProduct (subsetVec K j).ofLp
            ((expectDoubleMatrix (D2mmu m)
              (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
              (subsetVec K k).ofLp))) := by
  intro S
  have hS_eq : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) = S := by
    ext j; simp [S, signalOf_def]
  have heq_first : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)),
      (a.1 j / hatAdv a (i, false)) • stepVec i j) = advMeanShiftNeg a i := by
    rw [hS_eq, advMeanShiftNeg_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [stepVec_of_not_mem hj]
  have hbase := tendsto_secondOrder_signal hu m a hy
  dsimp only at hbase
  rw [heq_first] at hbase
  have hlim_eq :
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)),
          (a.1 j / hatAdv a (i, false)) *
          dotProduct (stepVec i j).ofLp
            ((expectMatrix (DxDmu m) (m : Prob K)).mulVec (stepVec i j).ofLp) +
        (1 / 2 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)),
          ∑ k ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)),
            (a.1 j / hatAdv a (i, false)) * (a.1 k / hatAdv a (i, false)) *
            dotProduct (stepVec i j).ofLp
              ((expectDoubleMatrix (D2mmu m) (m : Prob K)).mulVec (stepVec i k).ofLp) =
      (1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a (i, false)) *
          dotProduct (subsetVec K j).ofLp
            ((expectMatrix (DxDmu m) (m : Prob K)).mulVec (subsetVec K j).ofLp) +
        (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
          (a.1 j / hatAdv a (i, false)) * (a.1 k / hatAdv a (i, false)) *
          dotProduct (subsetVec K j).ofLp
            ((expectDoubleMatrix (D2mmu m) (m : Prob K)).mulVec (subsetVec K k).ofLp) := by
    rw [hS_eq]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [stepVec_of_not_mem hj]
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      rw [stepVec_of_not_mem hj, stepVec_of_not_mem hk]
  rwa [hlim_eq] at hbase

/-- Unconditional $\hat{a}(i)$-weighted second-order Wasserstein expansion for all $a$. -/
theorem tendsto_secondOrder_weighted_pos {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ}
    {DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ}
    (hu : IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j)
    Tendsto (fun T : ℕ ↦ hatAdv a (i, true) *
      ((T : ℝ) * (u (rescaledUpdateW m a (i, true) T) - u m +
        (Real.sqrt T)⁻¹ *
          ⟪advMeanShiftPos a i,
            expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ))) atTop
      (𝓝 (hatAdv a (i, true) *
        ((1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a (i, true)) *
            dotProduct (subsetVec K (Finset.univ \ j)).ofLp
              ((expectMatrix (DxDmu m)
                (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
                (subsetVec K (Finset.univ \ j)).ofLp) +
          (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
            (a.1 j / hatAdv a (i, true)) * (a.1 k / hatAdv a (i, true)) *
            dotProduct (subsetVec K (Finset.univ \ j)).ofLp
              ((expectDoubleMatrix (D2mmu m)
                (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
                (subsetVec K (Finset.univ \ k)).ofLp)))) := by
  by_cases hy0 : hatAdv a (i, true) = 0
  · simp [hy0]
  · have hy : 0 < hatAdv a (i, true) := lt_of_le_of_ne (hatAdv_nonneg a (i, true)) (Ne.symm hy0)
    exact (tendsto_secondOrder_pos hu m a i hy).const_mul (hatAdv a (i, true))

/-- Unconditional $\hat{a}(-i)$-weighted second-order Wasserstein expansion for all $a$. -/
theorem tendsto_secondOrder_weighted_neg {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ}
    {DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ}
    (hu : IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) :
    let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j)
    Tendsto (fun T : ℕ ↦ hatAdv a (i, false) *
      ((T : ℝ) * (u (rescaledUpdateW m a (i, false) T) - u m -
        (Real.sqrt T)⁻¹ *
          ⟪advMeanShiftNeg a i,
            expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ))) atTop
      (𝓝 (hatAdv a (i, false) *
        ((1 / 2 : ℝ) * ∑ j ∈ S, (a.1 j / hatAdv a (i, false)) *
            dotProduct (subsetVec K j).ofLp
              ((expectMatrix (DxDmu m)
                (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
                (subsetVec K j).ofLp) +
          (1 / 2 : ℝ) * ∑ j ∈ S, ∑ k ∈ S,
            (a.1 j / hatAdv a (i, false)) * (a.1 k / hatAdv a (i, false)) *
            dotProduct (subsetVec K j).ofLp
              ((expectDoubleMatrix (D2mmu m)
                (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec
                (subsetVec K k).ofLp)))) := by
  by_cases hy0 : hatAdv a (i, false) = 0
  · simp [hy0]
  · have hy : 0 < hatAdv a (i, false) := lt_of_le_of_ne (hatAdv_nonneg a (i, false)) (Ne.symm hy0)
    exact (tendsto_secondOrder_neg hu m a i hy).const_mul (hatAdv a (i, false))

end SecondOrderExpansion

end Papers.arxiv_2209_01256
