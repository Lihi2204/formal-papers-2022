module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256 (v1),
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.WassersteinExpansion
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Second-Order Integral Limits for Wasserstein Expansions

This module establishes the dominated-convergence limits for the spatial second-order integral
(`tendsto_spatial_secondOrder`) and double measure second-order integral
(`tendsto_double_secondOrder`) used in Proposition 3.2 of Bayraktar,
Ekren, and Zhang, *A PDE approach for regret bounds under partial monitoring* (`arXiv:2209.01256v1`,
`arXiv:2209.01256`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.d2InnerInt`: inner directional integral of $D^2_{mm} u$ along
  perturbed directions.
- `Papers.arxiv_2209_01256.integral_wassersteinConvexComb_sub_left`: difference of integrals
  against `wassersteinConvexComb s μ ν` and `μ`.
- `Papers.arxiv_2209_01256.tendsto_spatial_secondOrder`: dominated-convergence limit of the
  spatial Hessian integral along $A^{a, m}_{y, \sqrt{T}}$.
- `Papers.arxiv_2209_01256.tendsto_double_secondOrder`: dominated-convergence limit of the
  double Wasserstein derivative integral along $A^{a, m}_{y, \sqrt{T}}$.

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  - Sec. 3, Prop. 3.2 (Eqs. (3.3)–(3.4), L496–536):
    `d2InnerInt`, `integral_wassersteinConvexComb_sub_left`, `tendsto_spatial_secondOrder`,
    `tendsto_double_secondOrder`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

/-! ### Section 1: Dominated-Convergence Limits for Second-Order Wasserstein Integrals -/

section SecondOrderLimits

private lemma integrable_norm_sq {K : ℕ} (m : P₂ K) :
    Integrable (fun x : E K ↦ ‖x‖ ^ 2) ((m : Prob K) : Meas K) := by
  have hmem : MemLp (id : E K → E K) 2 ((m : Prob K) : Meas K) := m.hasFiniteMoment.memLp_id
  simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_quad_growth {K : ℕ} (m : P₂ K) {f : E K → ℝ}
    (hcont : Continuous f) {C : ℝ} (hbd : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f ((m : Prob K) : Meas K) :=
  ((integrable_const (1 : ℝ)).add (integrable_norm_sq m) |>.const_mul C).mono'
    hcont.aestronglyMeasurable (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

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

private lemma one_add_norm_add_smul_sq_le2 {K : ℕ} (x v : E K) {t : ℝ} (ht : |t| ≤ 2) :
    1 + ‖x + t • v‖ ^ 2 ≤ (2 + 8 * ‖v‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have h1 : ‖x + t • v‖ ≤ ‖x‖ + 2 * ‖v‖ :=
    (norm_add_le x (t • v)).trans <| by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg v)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x‖ - 2 * ‖v‖), sq_nonneg ‖v‖]

private lemma one_add_sq_add_smul_le {K : ℕ} (x z wk : E K) {t : ℝ} (ht : |t| ≤ 2) :
    1 + ‖x‖ ^ 2 + ‖z + t • wk‖ ^ 2 ≤ (2 + 8 * ‖wk‖ ^ 2) * (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
  have hq := one_add_norm_add_smul_sq_le2 z wk ht
  have h0 : 0 ≤ (2 + 8 * ‖wk‖ ^ 2) * ‖x‖ ^ 2 := by positivity
  have hsq : 0 ≤ ‖x‖ ^ 2 * ‖z‖ ^ 2 := by positivity
  nlinarith

private lemma one_add_sq_le_of_dist_lt_one {K : ℕ} {x x₀ : E K} (h : dist x x₀ < 1) :
    1 + ‖x‖ ^ 2 ≤ 1 + (‖x₀‖ + 1) ^ 2 := by
  rw [dist_eq_norm] at h
  have hx : ‖x‖ ≤ ‖x₀‖ + 1 := by linarith [norm_sub_norm_le x x₀]
  nlinarith [norm_nonneg x]

private lemma abs_mul_le_two_of_mem_uIoc {θ h : ℝ} (hθ : θ ∈ Set.uIoc (0 : ℝ) 1) (hh : |h| ≤ 2) :
    |θ * h| ≤ 2 := by
  rw [Set.uIoc_of_le zero_le_one] at hθ
  rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hθ.2, abs_nonneg h]

private lemma inv_sqrt_nat_le_two {T : ℕ} (hT : 1 ≤ T) : |(Real.sqrt (T : ℝ))⁻¹| ≤ 2 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast hT))).trans one_le_two

private lemma hasDerivAt_line_step {K : ℕ} (x w : E K) (h θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + (t * h) • w) (h • w) θ := by
  simpa [one_mul] using (((hasDerivAt_id θ).mul_const h).smul_const w).const_add x

private lemma sum_weights_sigSet {K : ℕ} {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y) :
    ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
      a.1 j / hatAdv a y = 1 := by
  simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← hatAdv_def, mul_inv_cancel₀ hy.ne']

private lemma tendsto_inv_sqrt_nat : Tendsto (fun T : ℕ ↦ (Real.sqrt (T : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma dotProduct_mulVec_eq_sum {K : ℕ} (u v : E K) (M : Mat K) :
    dotProduct u.ofLp (M.mulVec v.ofLp) = ∑ p : Fin K, ∑ q : Fin K, u p * (M p q * v q) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

private lemma abs_dotProduct_mulVec_le {K : ℕ} (u v : E K) {M : Mat K} {B : ℝ}
    (hM : ∀ p q, |M p q| ≤ B) :
    |dotProduct u.ofLp (M.mulVec v.ofLp)| ≤ (∑ p : Fin K, ∑ q : Fin K, |u p| * |v q|) * B := by
  rw [dotProduct_mulVec_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM p q) (abs_nonneg _))
    (abs_nonneg _)).trans_eq (by ring)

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

private lemma continuous_dotProduct_mulVec {K : ℕ} {α : Type*} [TopologicalSpace α]
    {M : α → Mat K} (hM : Continuous M) (u v : E K) :
    Continuous (fun a : α ↦ dotProduct u.ofLp ((M a).mulVec v.ofLp)) := by
  simp_rw [dotProduct_mulVec_eq_sum]
  exact continuous_finset_sum' Finset.univ fun p _ ↦
    continuous_finset_sum' Finset.univ fun q _ ↦
      continuous_const.mul
        (((continuous_apply q).comp ((continuous_apply p).comp hM)).mul continuous_const)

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

private lemma continuous_integral_prob_of_quad {K : ℕ} {α : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] (m : P₂ K) {F : α → E K → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hloc : ∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ B : ℝ, ∀ a ∈ U, ∀ z : E K, |F a z| ≤ B * (1 + ‖z‖ ^ 2)) :
    Continuous (fun a : α ↦ ∫ z, F a z ∂((m : Prob K) : Meas K)) := by
  rw [continuous_iff_continuousAt]; intro a₀
  obtain ⟨U, hU, B, hbd⟩ := hloc a₀
  exact MeasureTheory.continuousAt_of_dominated
    (.of_forall fun a ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem hU fun a ha ↦ .of_forall fun z ↦ by
      simpa [Real.norm_eq_abs] using hbd a ha z)
    (((integrable_const (1 : ℝ)).add (integrable_norm_sq m)).const_mul B)
    (.of_forall fun z ↦ (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma tendsto_intervalIntegral_prob_of_quad {K : ℕ} {α : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] (m : P₂ K) (a₀ : α)
    {U : Set α} (hU : U ∈ 𝓝 a₀) {F : α → ℝ → E K → ℝ}
    (hF_cont : Continuous (fun q : (U × ℝ) × E K ↦ F q.1.1.1 q.1.2 q.2))
    {B : ℝ}
    (hEv : ∀ a ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z : E K, |F a s z| ≤ B * (1 + ‖z‖ ^ 2)) :
    Tendsto (fun a : α ↦ ∫ s in (0 : ℝ)..1, ∫ z, F a s z ∂((m : Prob K) : Meas K))
      (𝓝 a₀) (𝓝 (∫ s in (0 : ℝ)..1, ∫ z, F a₀ s z ∂((m : Prob K) : Meas K))) := by
  let gdom : E K → ℝ := fun z ↦ B * (1 + ‖z‖ ^ 2)
  have hgdom_int : Integrable gdom ((m : Prob K) : Meas K) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_sq m)).const_mul B
  have ha₀ : a₀ ∈ U := mem_of_mem_nhds hU
  have hmeas : ∀ a ∈ U, ∀ s : ℝ, AEStronglyMeasurable (F a s) ((m : Prob K) : Meas K) :=
    fun a ha s ↦ (hF_cont.comp ((continuous_const (y := ((⟨a, ha⟩ : U), s))).prodMk
      continuous_id)).aestronglyMeasurable
  have hcontOn : ∀ a ∈ U,
      ContinuousOn (fun s : ℝ ↦ ∫ z, F a s z ∂((m : Prob K) : Meas K)) (Set.Icc (0 : ℝ) 1) :=
    fun a ha ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_integral_prob_of_quad m
        (hF_cont.comp (((continuous_const (y := (⟨a, ha⟩ : U))).prodMk
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
        fun _ ↦ ⟨Set.univ, Filter.univ_mem, B, fun s _ z ↦ hEv a ha s.1 s.2 z⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine (MeasureTheory.continuousAt_of_dominated
    (Filter.eventually_of_mem hU fun a ha ↦
      ((hcontOn a ha).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.eventually_of_mem hU fun a ha ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall
      fun s hs ↦ by
        rw [Real.norm_eq_abs]
        calc |∫ z, F a s z ∂((m : Prob K) : Meas K)|
            ≤ ∫ z, |F a s z| ∂((m : Prob K) : Meas K) := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (F a s)
          _ ≤ ∫ z, gdom z ∂((m : Prob K) : Meas K) :=
              integral_mono (hgdom_int.mono' (hmeas a ha s) (.of_forall fun z ↦ by
                simpa [Real.norm_eq_abs] using hEv a ha s (Set.Ioc_subset_Icc_self hs) z)).norm
                hgdom_int (hEv a ha s (Set.Ioc_subset_Icc_self hs))))
    (integrable_const (∫ z, gdom z ∂((m : Prob K) : Meas K)))
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦
      MeasureTheory.continuousAt_of_dominated
        (Filter.eventually_of_mem hU fun a ha ↦ hmeas a ha s)
        (Filter.eventually_of_mem hU fun a ha ↦ .of_forall fun z ↦ by
          simpa [Real.norm_eq_abs] using hEv a ha s (Set.Ioc_subset_Icc_self hs) z)
        hgdom_int (.of_forall fun z ↦
          ((continuousWithinAt_iff_continuousAt_domRestrict (fun x ↦ F x s z) ha₀).mpr
            (hF_cont.comp ((continuous_id.prodMk (continuous_const (y := s))).prodMk
              (continuous_const (y := z)))).continuousAt).continuousAt hU)))).tendsto

/-- Fundamental theorem of calculus along a line step `x + θ • h • w`. -/
theorem sub_eq_intervalIntegral_grad {K : ℕ}
    {g : EuclideanSpace ℝ (Fin K) → ℝ} {G : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : ∀ z, HasFDerivAt g (innerSL ℝ (G z)) z) (hG_cont : Continuous G)
    (x w : EuclideanSpace ℝ (Fin K)) (h : ℝ) :
    g (x + h • w) - g x = h * ∫ θ in (0 : ℝ)..1, ⟪w, G (x + (θ * h) • w)⟫_ℝ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun θ : ℝ ↦ g (x + (θ * h) • w))
    (f' := fun θ : ℝ ↦ h * ⟪w, G (x + (θ * h) • w)⟫_ℝ)
    (fun θ _ ↦ ((hg (x + (θ * h) • w)).comp_hasDerivAt θ (hasDerivAt_line_step x w h θ)).congr_deriv
      (by simp [innerSL_apply_apply, real_inner_comm]))
    ((continuous_const.mul (continuous_const.inner (hG_cont.comp (continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const))))).intervalIntegrable 0 1)
  rw [← intervalIntegral.integral_const_mul, hftc]; simp

/-- Exact difference of integrals against `rescaledUpdateW m a y T` and `m`. -/
theorem diff_integral_rescaledUpdate_eq {K T : ℕ} (hT : 0 < T)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y)
    {g : EuclideanSpace ℝ (Fin K) → ℝ} {G : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : ∀ z, HasFDerivAt g (innerSL ℝ (G z)) z)
    (hG_cont : Continuous G) {C : ℝ} (hC : 0 ≤ C)
    (hG_bd : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hg_m : Integrable g ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
      Measure (EuclideanSpace ℝ (Fin K))))
    (hg_up : Integrable g ((rescaledUpdateW m a y T :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∫ x, g x ∂((rescaledUpdateW m a y T :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : Measure (EuclideanSpace ℝ (Fin K))) -
        ∫ x, g x ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))) =
      (Real.sqrt T)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) * ∫ x,
          (∫ θ in (0 : ℝ)..1, ⟪stepVec y.1 j, G (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K))) := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  have hh_le : |(Real.sqrt (T : ℝ))⁻¹| ≤ 2 := inv_sqrt_nat_le_two hT
  rw [coe_rescaledUpdateW] at hg_up ⊢
  rw [integral_rescaledUpdate_of_pos hT (m : Prob K) hy hg_cont hg_up]
  have h1 : ∫ x, g x ∂((m : Prob K) : Meas K) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) * ∫ x, g x ∂((m : Prob K) : Meas K) := by
    rw [← Finset.sum_mul, sum_weights_sigSet hy, one_mul]
  conv_lhs => rhs; rw [h1]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let w := stepVec y.1 j
  let h := (Real.sqrt (T : ℝ))⁻¹
  let ψ : E K → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1, ⟪w, G (x + (θ * h) • w)⟫_ℝ
  have hψ_cont : Continuous ψ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.inner (hG_cont.comp (continuous_fst.add
        ((continuous_snd.mul continuous_const).smul continuous_const)))) 0 1
  have hψ_int : Integrable ψ ((m : Prob K) : Meas K) :=
    integrable_quad_growth m hψ_cont (C := ‖w‖ * C * (2 + 8 * ‖w‖ ^ 2)) fun x ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ‖w‖ * C * (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2)) fun θ hθ ↦ by
          rw [Real.norm_eq_abs]
          calc |⟪w, G (x + (θ * h) • w)⟫_ℝ|
              ≤ ‖w‖ * ‖G (x + (θ * h) • w)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w‖ * (C * (1 + ‖x + (θ * h) • w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hG_bd _) (norm_nonneg w)
            _ ≤ ‖w‖ * (C * ((2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (one_add_norm_add_smul_sq_le2 x w (abs_mul_le_two_of_mem_uIoc hθ hh_le)) hC)
                  (norm_nonneg w)
            _ = ‖w‖ * C * (2 + 8 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
      rw [sub_zero, abs_one, mul_one] at hle; exact hle
  have hrew : (fun x : E K ↦ g (x + h • w)) = fun x ↦ g x + h * ψ x :=
    funext fun x ↦ eq_add_of_sub_eq' (sub_eq_intervalIntegral_grad hg hG_cont x w h)
  rw [hrew, integral_add hg_m (hψ_int.const_mul h), integral_const_mul]; ring

/-- Second-order 1D Taylor expansion with integral remainder along `x + θ • h • w`. -/
theorem secondOrder_taylor_1d {K : ℕ}
    {g : EuclideanSpace ℝ (Fin K) → ℝ}
    {G : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {H : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hg : ∀ z, HasFDerivAt g (innerSL ℝ (G z)) z)
    (hG : ∀ z, HasFDerivAt G (Matrix.toEuclideanLin (H z)).toContinuousLinearMap z)
    (hH_cont : Continuous H) (x w : EuclideanSpace ℝ (Fin K)) (h : ℝ) :
    g (x + h • w) - g x - h * ⟪w, G x⟫_ℝ =
      h ^ 2 * ∫ θ in (0 : ℝ)..1,
        (1 - θ) * dotProduct w.ofLp ((H (x + (θ * h) • w)).mulVec w.ofLp) := by
  let f : ℝ → ℝ := fun θ ↦ g (x + (θ * h) • w)
  let f' : ℝ → ℝ := fun θ ↦ h * ⟪w, G (x + (θ * h) • w)⟫_ℝ
  let f'' : ℝ → ℝ := fun θ ↦ h ^ 2 * dotProduct w.ofLp ((H (x + (θ * h) • w)).mulVec w.ofLp)
  have hf_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' θ) θ := fun θ _ ↦
    ((hg (x + (θ * h) • w)).comp_hasDerivAt θ (hasDerivAt_line_step x w h θ)).congr_deriv
      (by simp [f', innerSL_apply_apply, real_inner_comm])
  have hf'_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f' (f'' θ) θ := fun θ _ ↦ by
    have hdG := (hG (x + (θ * h) • w)).comp_hasDerivAt θ (hasDerivAt_line_step x w h θ)
    refine (((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt θ hdG).const_mul h).congr_deriv ?_
    dsimp only [f'']
    simp only [innerSL_apply_apply, map_smul, LinearMap.coe_toContinuousLinearMap']
    have hlin : ⟪w, (Matrix.toEuclideanLin (H (x + (θ * h) • w))) w⟫_ℝ =
        dotProduct w.ofLp ((H (x + (θ * h) • w)).mulVec w.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [smul_eq_mul, hlin]; ring
  have hf'_int : IntervalIntegrable f' volume 0 1 :=
    (continuous_const.mul (continuous_const.inner ((continuous_iff_continuousAt.mpr fun z ↦
      (hG z).continuousAt).comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))))).intervalIntegrable 0 1
  have hf''_int : IntervalIntegrable f'' volume 0 1 :=
    (continuous_const.mul (continuous_dotProduct_mulVec (hH_cont.comp (continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const))) w w)).intervalIntegrable 0 1
  have hu_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := fun θ _ ↦
    ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).congr_deriv (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hf'_deriv
    (continuous_const.intervalIntegrable 0 1) hf''_int
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf'_int
  have hlin : (∫ θ in (0 : ℝ)..1, (1 - θ) * f'' θ) = h ^ 2 * ∫ θ in (0 : ℝ)..1,
      (1 - θ) * dotProduct w.ofLp ((H (x + (θ * h) • w)).mulVec w.ofLp) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [f'']; ring
  rw [← hlin, hibp]
  simp only [f', sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_one_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add, hftc1]
  dsimp only [f]; simp only [zero_mul, zero_smul, add_zero, one_mul]; ring

/-- Spatial Hessian Taylor remainder integrand along `wassersteinConvexComb s m μ`. -/
@[expose] def spatialQuadInt {K : ℕ}
    (DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (w : EuclideanSpace ℝ (Fin K))
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (h s : ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (1 - θ) *
    dotProduct w.ofLp ((DxDmu (wassersteinConvexComb s m μ) (x + (θ * h) • w)).mulVec w.ofLp)

/-- Quadratic growth bound and joint continuity for `spatialQuadInt`. -/
theorem spatialQuadInt_props {K : ℕ}
    {DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hDxDmu_cont : Continuous (Function.uncurry DxDmu))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {r C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ μ ∈ Metric.ball m r, ∀ x p q, |DxDmu μ x p q| ≤ C * (1 + ‖x‖ ^ 2))
    (w : EuclideanSpace ℝ (Fin K)) :
    let U := Metric.ball m r ×ˢ Metric.ball (0 : ℝ) 2
    let B : ℝ := (∑ p : Fin K, ∑ q : Fin K, |w p| * |w q|) * C * (2 + 8 * ‖w‖ ^ 2)
    (∀ a ∈ U, ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin K)),
      |spatialQuadInt DxDmu m w a.1 a.2 s x| ≤ B * (1 + ‖x‖ ^ 2)) ∧
    Continuous (fun q : (U × ℝ) × EuclideanSpace ℝ (Fin K) ↦
      spatialQuadInt DxDmu m w (q.1.1.1).1 (q.1.1.1).2 q.1.2 q.2) := by
  intro U B
  let Wsum : ℝ := ∑ p : Fin K, ∑ q : Fin K, |w p| * |w q|
  refine ⟨fun a ha s x ↦ ?_, ?_⟩
  · have ha2 : |a.2| ≤ 2 := (by simpa [Real.dist_eq] using Metric.mem_ball.1 ha.2 : |a.2| < 2).le
    have hμ' : wassersteinConvexComb s m a.1 ∈ Metric.ball m r :=
      Metric.mem_ball.2
        ((dist_wassersteinConvexComb_left_le _ m _).trans_lt (Metric.mem_ball.1 ha.1))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B * (1 + ‖x‖ ^ 2)) fun θ hθ ↦ by
        have hθ01 : 0 < θ ∧ θ ≤ 1 := by rwa [Set.uIoc_of_le zero_le_one] at hθ
        have h1θ : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [Real.norm_eq_abs, abs_mul]
        calc |1 - θ| * |dotProduct w.ofLp ((DxDmu (wassersteinConvexComb s m a.1)
                (x + (θ * a.2) • w)).mulVec w.ofLp)|
            ≤ 1 * (Wsum * (C * (1 + ‖x + (θ * a.2) • w‖ ^ 2))) :=
              mul_le_mul h1θ (abs_dotProduct_mulVec_le w w (hbd _ hμ' _)) (abs_nonneg _) zero_le_one
          _ ≤ B * (1 + ‖x‖ ^ 2) := by
              have hW : 0 ≤ Wsum :=
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
              have hq := one_add_norm_add_smul_sq_le2 x w (abs_mul_le_two_of_mem_uIoc hθ ha2)
              dsimp only [B, Wsum]; nlinarith [mul_nonneg hW hC]
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hle; exact hle
  · have hp : Continuous (fun q : ((U × ℝ) × E K) × ℝ ↦ (q.1.1.1.1 : P₂ K × ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hp1 : Continuous (fun q : ((U × ℝ) × E K) × ℝ ↦ (q.1.1.1.1 : P₂ K × ℝ).1) :=
      continuous_fst.comp hp
    have hp2 : Continuous (fun q : ((U × ℝ) × E K) × ℝ ↦ (q.1.1.1.1 : P₂ K × ℝ).2) :=
      continuous_snd.comp hp
    have hs : Continuous (fun q : ((U × ℝ) × E K) × ℝ ↦ q.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hx : Continuous (fun q : ((U × ℝ) × E K) × ℝ ↦ q.1.2) :=
      continuous_snd.comp continuous_fst
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_const.sub continuous_snd).mul (continuous_dotProduct_mulVec
        (hDxDmu_cont.comp ((continuous_wassersteinConvexComb.comp
          (hs.prodMk ((continuous_const (y := m)).prodMk hp1))).prodMk
          (hx.add ((continuous_snd.mul hp2).smul continuous_const)))) w w)) 0 1

/-- Dominated-convergence limit of the spatial Hessian integral along $A^{a, m}_{y, \sqrt{T}}$. -/
theorem tendsto_spatial_secondOrder {K : ℕ}
    {DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hDxDmu_cont : Continuous (Function.uncurry DxDmu))
    (hDxDmu_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ μ ∈ Metric.ball m₀ r, ∀ x p q,
      |DxDmu μ x p q| ≤ C * (1 + ‖x‖ ^ 2))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {ν : ℕ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))}
    (hν : Tendsto ν atTop (𝓝 m)) (w : EuclideanSpace ℝ (Fin K)) :
    Tendsto (fun T : ℕ ↦ ∫ s in (0 : ℝ)..1, ∫ x,
      spatialQuadInt DxDmu m w (ν T) (Real.sqrt (T : ℝ))⁻¹ s x
      ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
        Measure (EuclideanSpace ℝ (Fin K)))) atTop
      (𝓝 ((1 / 2 : ℝ) * dotProduct w.ofLp
        ((expectMatrix (DxDmu m)
          (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))).mulVec w.ofLp))) := by
  obtain ⟨r, hr, C, hC, hbd⟩ := hDxDmu_bd m
  obtain ⟨hbd_sp, hcont_all⟩ := spatialQuadInt_props hDxDmu_cont m hC hbd w
  have hU_nhds : Metric.ball m r ×ˢ Metric.ball (0 : ℝ) 2 ∈ 𝓝 (m, (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds m hr) (Metric.ball_mem_nhds 0 two_pos)
  have htend := (tendsto_intervalIntegral_prob_of_quad m (m, (0 : ℝ)) hU_nhds hcont_all
    (fun a ha s _ x ↦ hbd_sp a ha s x)).comp (hν.prodMk_nhds tendsto_inv_sqrt_nat)
  have hlim : (∫ s in (0 : ℝ)..1,
      ∫ x, spatialQuadInt DxDmu m w m 0 s x ∂((m : Prob K) : Meas K)) =
      (1 / 2 : ℝ) * dotProduct w.ofLp ((expectMatrix (DxDmu m) (m : Prob K)).mulVec w.ofLp) := by
    have hinner : ∀ s : ℝ, (∫ x, spatialQuadInt DxDmu m w m 0 s x ∂((m : Prob K) : Meas K)) =
        (1 / 2 : ℝ) * dotProduct w.ofLp ((expectMatrix (DxDmu m) (m : Prob K)).mulVec w.ofLp) :=
      fun s ↦ by
        have hx : ∀ x : E K, spatialQuadInt DxDmu m w m 0 s x =
            (1 / 2 : ℝ) * dotProduct w.ofLp ((DxDmu m x).mulVec w.ofLp) := fun x ↦ by
          dsimp only [spatialQuadInt]
          simp only [wassersteinConvexComb_self, mul_zero, zero_smul, add_zero]
          rw [intervalIntegral.integral_mul_const]
          have hhalf : (∫ θ in (0 : ℝ)..1, (1 - θ)) = 1 / 2 := by
            have hsub : (∫ θ in (0 : ℝ)..1, (1 - θ)) =
                (∫ _θ in (0 : ℝ)..1, (1 : ℝ)) - ∫ θ in (0 : ℝ)..1, θ :=
              intervalIntegral.integral_sub intervalIntegrable_const
                (continuous_id.intervalIntegrable 0 1)
            rw [hsub, intervalIntegral.integral_const, integral_id]; norm_num
          rw [hhalf]
        simp_rw [hx, integral_const_mul, dotProduct_mulVec_eq_sum]
        congr 1
        have hint_pq : ∀ p q : Fin K, Integrable (fun x : E K ↦ w p * (DxDmu m x p q * w q))
            ((m : Prob K) : Meas K) := fun p q ↦
          integrable_quad_growth m (continuous_const.mul (((continuous_apply q).comp
            ((continuous_apply p).comp
              (hDxDmu_cont.comp (continuous_const.prodMk continuous_id)))).mul
            continuous_const)) (C := |w p| * C * |w q|) fun x ↦ by
            rw [abs_mul, abs_mul]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hbd m (Metric.mem_ball_self hr) x p q) (abs_nonneg _)) (abs_nonneg _)).trans_eq
              (by ring)
        rw [MeasureTheory.integral_finsetSum _ fun p _ ↦
          MeasureTheory.integrable_finsetSum _ fun q _ ↦ hint_pq p q]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_pq p q]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp_rw [← mul_assoc, integral_mul_const, integral_const_mul, expectMatrix_apply]
    simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rwa [← hlim]

/-- Inner directional integral of $D^2_{mm} u$ along perturbed directions. -/
@[expose] def d2InnerInt {K : ℕ}
    (D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (wk : EuclideanSpace ℝ (Fin K)) (p : Fin K)
    (μ_r : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ z, (∫ θ in (0 : ℝ)..1, ∑ q : Fin K,
    D2mmu μ_r x (z + (θ * h) • wk) p q * wk q)
    ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
      Measure (EuclideanSpace ℝ (Fin K)))

/-- Unfolding formula for `d2InnerInt`. -/
lemma d2InnerInt_def {K : ℕ}
    (D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (wk : EuclideanSpace ℝ (Fin K)) (p : Fin K)
    (μ_r : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    d2InnerInt D2mmu m wk p μ_r h x =
      ∫ z, (∫ θ in (0 : ℝ)..1, ∑ q : Fin K,
        D2mmu μ_r x (z + (θ * h) • wk) p q * wk q)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))) := rfl

private lemma one_add_sq_add_smul_le_general {K : ℕ} (x z wk : E K) {a H : ℝ}
    (ha : |a| ≤ H) :
    1 + ‖x‖ ^ 2 + ‖z + a • wk‖ ^ 2 ≤
      (2 + 2 * H ^ 2 * ‖wk‖ ^ 2) * (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
  have h1 : ‖z + a • wk‖ ≤ ‖z‖ + H * ‖wk‖ := by
    calc ‖z + a • wk‖ ≤ ‖z‖ + ‖a • wk‖ := norm_add_le _ _
      _ = ‖z‖ + |a| * ‖wk‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z‖ + H * ‖wk‖ := add_le_add_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) _
  have h2 : ‖z + a • wk‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * H ^ 2 * ‖wk‖ ^ 2 := by
    have hsq : ‖z + a • wk‖ ^ 2 ≤ (‖z‖ + H * ‖wk‖) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) h1
    nlinarith [sq_nonneg (‖z‖ - H * ‖wk‖)]
  calc 1 + ‖x‖ ^ 2 + ‖z + a • wk‖ ^ 2
      ≤ 1 + ‖x‖ ^ 2 + (2 * ‖z‖ ^ 2 + 2 * H ^ 2 * ‖wk‖ ^ 2) := by linarith [h2]
    _ ≤ (2 + 2 * H ^ 2 * ‖wk‖ ^ 2) * (1 + ‖z‖ ^ 2) +
          (2 + 2 * H ^ 2 * ‖wk‖ ^ 2) * ‖x‖ ^ 2 * (1 + ‖z‖ ^ 2) := by
        have hA : 0 ≤ H ^ 2 * ‖wk‖ ^ 2 := by positivity
        have hB : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        have hC : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
        have h1' : 0 ≤ H ^ 2 * ‖wk‖ ^ 2 * ‖z‖ ^ 2 := mul_nonneg hA hC
        have h2' : 0 ≤ (1 + 2 * H ^ 2 * ‖wk‖ ^ 2) * ‖x‖ ^ 2 := by positivity
        have h3' : 0 ≤ (2 + 2 * H ^ 2 * ‖wk‖ ^ 2) * ‖x‖ ^ 2 * ‖z‖ ^ 2 := by positivity
        linarith
    _ = (2 + 2 * H ^ 2 * ‖wk‖ ^ 2) * (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by ring

/-- Joint continuity of `d2InnerInt` at any `(μ₀, h₀, x₀)` with fixed integration law `m`. -/
theorem continuousAt_d2InnerInt {K : ℕ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hD2_cont : Continuous (fun q :
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ μ ∈ Metric.ball m₀ r, ∀ x y p q,
      |D2mmu μ x y p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (wk : EuclideanSpace ℝ (Fin K)) (p : Fin K)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (h₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin K)) :
    ContinuousAt
      (fun q : (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) × ℝ) ×
        EuclideanSpace ℝ (Fin K) ↦ d2InnerInt D2mmu m wk p q.1.1 q.1.2 q.2)
      ((μ₀, h₀), x₀) := by
  obtain ⟨r, hr, C, hC, hbd⟩ := hD2_bd μ₀
  let Wsum : ℝ := ∑ q : Fin K, |wk q|
  let H : ℝ := |h₀| + 1
  let C₁ : ℝ := Wsum * C * (2 + 2 * H ^ 2 * ‖wk‖ ^ 2)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC)
    (by positivity)
  let M₂ : ℝ := ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K)
  have hM₂_int : Integrable (fun z : E K ↦ 1 + ‖z‖ ^ 2) ((m : Prob K) : Meas K) :=
    (integrable_const (1 : ℝ)).add (integrable_norm_sq m)
  let Ψ₁ : ((P₂ K × ℝ) × E K) × E K → ℝ := fun w ↦ ∫ θ in (0 : ℝ)..1, ∑ q : Fin K,
    D2mmu w.1.1.1 w.1.2 (w.2 + (θ * w.1.1.2) • wk) p q * wk q
  have hΨ₁_cont : Continuous Ψ₁ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_finset_sum' Finset.univ fun q _ ↦
        ((continuous_apply q).comp ((continuous_apply p).comp
          (hD2_cont.comp ((continuous_fst.comp (continuous_fst.comp (continuous_fst.comp
            continuous_fst))).prodMk ((continuous_snd.comp (continuous_fst.comp
            continuous_fst)).prodMk ((continuous_snd.comp continuous_fst).add
            ((continuous_snd.mul (continuous_snd.comp (continuous_fst.comp
              (continuous_fst.comp continuous_fst)))).smul continuous_const))))))).mul
        continuous_const) 0 1
  let U := (Metric.ball μ₀ r ×ˢ Metric.ball h₀ 1) ×ˢ Metric.ball x₀ 1
  have hU : U ∈ 𝓝 ((μ₀, h₀), x₀) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mem_prod (Filter.prod_mem_prod
      (Metric.ball_mem_nhds μ₀ hr) (Metric.ball_mem_nhds h₀ one_pos))
      (Metric.ball_mem_nhds x₀ one_pos)
  exact MeasureTheory.continuousAt_of_dominated
    (.of_forall fun w ↦
      (hΨ₁_cont.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem hU fun w hw ↦ .of_forall fun z ↦ by
      have hhH : |w.1.2| ≤ H := by
        have hdist : |w.1.2 - h₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hw.1.2
        have htri : |w.1.2| ≤ |w.1.2 - h₀| + |h₀| := by
          simpa [sub_add_cancel] using abs_add_le (w.1.2 - h₀) h₀
        dsimp only [H]; linarith
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (C₁ * (1 + (‖x₀‖ + 1) ^ 2)) * (1 + ‖z‖ ^ 2)) fun θ hθ ↦ by
          rw [Real.norm_eq_abs]
          have hθ01 : 0 < θ ∧ θ ≤ 1 := by rwa [Set.uIoc_of_le zero_le_one] at hθ
          have hθh : |θ * w.1.2| ≤ H := by
            rw [abs_mul, abs_of_pos hθ01.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hθ01.2).trans hhH
          refine (Finset.abs_sum_le_sum_abs (fun q ↦
            D2mmu w.1.1 w.2 (z + (θ * w.1.2) • wk) p q * wk q) Finset.univ).trans ?_
          have hsum : (∑ q : Fin K, |D2mmu w.1.1 w.2 (z + (θ * w.1.2) • wk) p q * wk q|) ≤
              Wsum * (C * (1 + ‖w.2‖ ^ 2 + ‖z + (θ * w.1.2) • wk‖ ^ 2)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [abs_mul, mul_comm |wk q|]
            exact mul_le_mul_of_nonneg_right (hbd w.1.1 hw.1.1 w.2 _ p q) (abs_nonneg _)
          have hW : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hq1 := one_add_sq_add_smul_le_general w.2 z wk hθh
          have hq2 := one_add_sq_le_of_dist_lt_one hw.2
          have hstep1 : (∑ q : Fin K, |D2mmu w.1.1 w.2 (z + (θ * w.1.2) • wk) p q * wk q|) ≤
              (C₁ * (1 + ‖w.2‖ ^ 2)) * (1 + ‖z‖ ^ 2) :=
            hsum.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1 hC) hW).trans_eq
              (by dsimp only [C₁]; ring))
          have hstep2 : C₁ * (1 + ‖w.2‖ ^ 2) ≤ C₁ * (1 + (‖x₀‖ + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hq2 hC₁
          exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (by positivity))
      rw [sub_zero, abs_one, mul_one] at hle; exact hle)
    (hM₂_int.const_mul (C₁ * (1 + (‖x₀‖ + 1) ^ 2)))
    (.of_forall fun z ↦ (hΨ₁_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Uniform quadratic growth bound for `d2InnerInt` near `(m, 0)`. -/
theorem d2InnerInt_norm_le {K : ℕ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hD2_cont : Continuous (fun q :
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ D2mmu q.1 q.2.1 q.2.2))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {r C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ μ ∈ Metric.ball m r, ∀ x y p q, |D2mmu μ x y p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (wk : EuclideanSpace ℝ (Fin K)) (p : Fin K)
    {μ_r : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))} (hμ_r : μ_r ∈ Metric.ball m r)
    {h : ℝ} (hh : h ∈ Metric.ball (0 : ℝ) 2) (x : EuclideanSpace ℝ (Fin K)) :
    |d2InnerInt D2mmu m wk p μ_r h x| ≤
      (((∑ q : Fin K, |wk q|) * C * (2 + 8 * ‖wk‖ ^ 2)) *
        ∫ z, (1 + ‖z‖ ^ 2) ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K)))) * (1 + ‖x‖ ^ 2) := by
  let Wsum : ℝ := ∑ q : Fin K, |wk q|
  let C₁ : ℝ := Wsum * C * (2 + 8 * ‖wk‖ ^ 2)
  let M₂ : ℝ := ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K)
  have hM₂_int : Integrable (fun z : E K ↦ 1 + ‖z‖ ^ 2) ((m : Prob K) : Meas K) :=
    (integrable_const (1 : ℝ)).add (integrable_norm_sq m)
  let Ψ₁ : E K → ℝ := fun z ↦ ∫ θ in (0 : ℝ)..1, ∑ q : Fin K,
    D2mmu μ_r x (z + (θ * h) • wk) p q * wk q
  have hΨ₁_cont : Continuous Ψ₁ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_finset_sum' Finset.univ fun q _ ↦
        ((continuous_apply q).comp ((continuous_apply p).comp
          (hD2_cont.comp ((continuous_const (y := μ_r)).prodMk
            ((continuous_const (y := x)).prodMk (continuous_fst.add
              ((continuous_snd.mul continuous_const).smul continuous_const))))))).mul
        continuous_const) 0 1
  have ha2 : |h| ≤ 2 := (by simpa [Real.dist_eq] using Metric.mem_ball.1 hh : |h| < 2).le
  have hΨ₁_bd : ∀ z : E K, |Ψ₁ z| ≤ (C₁ * (1 + ‖x‖ ^ 2)) * (1 + ‖z‖ ^ 2) := fun z ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (C₁ * (1 + ‖x‖ ^ 2)) * (1 + ‖z‖ ^ 2)) fun θ hθ ↦ by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs (fun q ↦
          D2mmu μ_r x (z + (θ * h) • wk) p q * wk q) Finset.univ).trans ?_
        have hsum : (∑ q : Fin K, |D2mmu μ_r x (z + (θ * h) • wk) p q * wk q|) ≤
            Wsum * (C * (1 + ‖x‖ ^ 2 + ‖z + (θ * h) • wk‖ ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul, mul_comm |wk q|]
          exact mul_le_mul_of_nonneg_right (hbd μ_r hμ_r x _ p q) (abs_nonneg _)
        have hW : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hq := one_add_sq_add_smul_le x z wk (abs_mul_le_two_of_mem_uIoc hθ ha2)
        exact hsum.trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hC) hW).trans_eq
            (by dsimp only [C₁]; ring))
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hle; exact hle
  have hint : Integrable Ψ₁ ((m : Prob K) : Meas K) :=
    (hM₂_int.const_mul (C₁ * (1 + ‖x‖ ^ 2))).mono'
      hΨ₁_cont.aestronglyMeasurable
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hΨ₁_bd z)
  dsimp only [d2InnerInt]
  calc |∫ z, Ψ₁ z ∂((m : Prob K) : Meas K)|
      ≤ ∫ z, |Ψ₁ z| ∂((m : Prob K) : Meas K) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Ψ₁
    _ ≤ ∫ z, (C₁ * (1 + ‖x‖ ^ 2)) * (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K) :=
        integral_mono hint.norm (hM₂_int.const_mul _) fun z ↦ hΨ₁_bd z
    _ = (((∑ q : Fin K, |wk q|) * C * (2 + 8 * ‖wk‖ ^ 2)) *
          ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K)) * (1 + ‖x‖ ^ 2) := by
        rw [integral_const_mul]; dsimp only [C₁, Wsum, M₂]; ring

/-- Iterated convex combination identity `wassersteinConvexComb r μ (wassersteinConvexComb s μ ν)
= wassersteinConvexComb (r * s) μ ν`. -/
theorem wassersteinConvexComb_left_comb {K : ℕ} {r s : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) :
    wassersteinConvexComb r μ (wassersteinConvexComb s μ ν) =
      wassersteinConvexComb (r * s) μ ν := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  calc wassersteinConvexComb r μ (wassersteinConvexComb s μ ν)
      = wassersteinConvexComb r (wassersteinConvexComb 0 μ ν) (wassersteinConvexComb s μ ν) := by
        rw [wassersteinConvexComb_zero]
    _ = wassersteinConvexComb ((1 - r) * 0 + r * s) μ ν :=
        wassersteinConvexComb_convexComb hr h0 hs μ ν
    _ = wassersteinConvexComb (r * s) μ ν := by ring_nf

/-- Difference of integrals against `wassersteinConvexComb s μ ν` and `μ`. -/
theorem integral_wassersteinConvexComb_sub_left {K : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))}
    {φ : EuclideanSpace ℝ (Fin K) → ℝ}
    (hμ : Integrable φ ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
      Measure (EuclideanSpace ℝ (Fin K))))
    (hν : Integrable φ ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
      Measure (EuclideanSpace ℝ (Fin K)))) :
    ∫ z, φ z ∂((wassersteinConvexComb s μ ν :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : Measure (EuclideanSpace ℝ (Fin K))) -
        ∫ z, φ z ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))) =
      s * (∫ z, φ z ∂((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
        Measure (EuclideanSpace ℝ (Fin K))) -
          ∫ z, φ z ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) := by
  rw [integral_wassersteinConvexComb hs hμ hν]; ring

/-- Dominated-convergence limit of the double Wasserstein derivative integral along
$A^{a, m}_{y, \sqrt{T}}$. -/
theorem tendsto_double_secondOrder {K : ℕ}
    {D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hD2_cont : Continuous (fun q :
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ D2mmu q.1 q.2.1 q.2.2))
    (hD2_bd : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ μ ∈ Metric.ball m₀ r, ∀ x y p q,
      |D2mmu μ x y p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {ν : ℕ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))}
    (hν : Tendsto ν atTop (𝓝 m)) (w wk : EuclideanSpace ℝ (Fin K)) :
    Tendsto (fun T : ℕ ↦ ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, ∫ x,
      s * (∑ p : Fin K, w p *
        d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m (ν T))
          (Real.sqrt (T : ℝ))⁻¹ x)
      ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
        Measure (EuclideanSpace ℝ (Fin K)))) atTop
      (𝓝 ((1 / 2 : ℝ) * dotProduct w.ofLp
        ((expectDoubleMatrix (D2mmu m) m).mulVec wk.ofLp))) := by
  obtain ⟨r₀, hr₀, C, hC, hbd⟩ := hD2_bd m
  let M₂ : ℝ := ∫ z, (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K)
  have hM₂_int : Integrable (fun z : E K ↦ 1 + ‖z‖ ^ 2) ((m : Prob K) : Meas K) :=
    (integrable_const (1 : ℝ)).add (integrable_norm_sq m)
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun z ↦ by positivity
  let Bp : Fin K → ℝ := fun p ↦ ((∑ q : Fin K, |wk q|) * C * (2 + 8 * ‖wk‖ ^ 2)) * M₂
  let Btot : ℝ := ∑ p : Fin K, |w p| * Bp p
  have hBp_nn : ∀ p, 0 ≤ Bp p := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC)
      (by positivity)) hM₂_nn
  have hBtot_nn : 0 ≤ Btot := Finset.sum_nonneg fun p _ ↦ mul_nonneg (abs_nonneg _) (hBp_nn p)
  have hbd_p : ∀ (p : Fin K) (μ_r : P₂ K) (h : ℝ) (x : E K),
      μ_r ∈ Metric.ball m r₀ → h ∈ Metric.ball (0 : ℝ) 2 →
      |d2InnerInt D2mmu m wk p μ_r h x| ≤ Bp p * (1 + ‖x‖ ^ 2) :=
    fun p μ_r h x hμ hhh ↦ d2InnerInt_norm_le hD2_cont m hC hbd wk p hμ hhh x
  let G : ℕ → ℝ → ℝ → E K → ℝ := fun T s r x ↦ s * (∑ p : Fin K, w p *
    d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m (ν T)) (Real.sqrt (T : ℝ))⁻¹ x)
  have hG_bd : ∀ (T : ℕ), ν T ∈ Metric.ball m r₀ → (Real.sqrt (T : ℝ))⁻¹ ∈ Metric.ball (0 : ℝ) 2 →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ x : E K,
      |G T s r x| ≤ Btot * (1 + ‖x‖ ^ 2) := by
    intro T hνT hhT s hs r hr x
    have hs01 : 0 ≤ s ∧ s ≤ 1 := ⟨hs.1.le, hs.2⟩
    have hrs : r * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1.le hs01.1, (mul_le_of_le_one_left hs01.1 hr.2).trans hs01.2⟩
    have hμrs : wassersteinConvexComb (r * s) m (ν T) ∈ Metric.ball m r₀ :=
      Metric.mem_ball.2
        ((dist_wassersteinConvexComb_left_le _ m _).trans_lt (Metric.mem_ball.1 hνT))
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg hs01.1]
    calc s * |∑ p : Fin K, w p * d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m (ν T))
            (Real.sqrt (T : ℝ))⁻¹ x|
        ≤ 1 * ∑ p : Fin K, |w p * d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m (ν T))
            (Real.sqrt (T : ℝ))⁻¹ x| :=
          mul_le_mul hs01.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ ≤ Btot * (1 + ‖x‖ ^ 2) := by
          rw [one_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hbd_p p _ _ x hμrs hhT) (abs_nonneg _)
  have hG_cont_x : ∀ (T : ℕ) (s r : ℝ), Continuous (G T s r) := fun T s r ↦
    continuous_const.mul (continuous_finset_sum' Finset.univ fun p _ ↦
      continuous_const.mul (by
        rw [continuous_iff_continuousAt]; intro x₀
        exact (continuousAt_d2InnerInt hD2_cont hD2_bd m wk p
          (wassersteinConvexComb (r * s) m (ν T)) (Real.sqrt (T : ℝ))⁻¹ x₀).comp
          ((continuous_const.prodMk continuous_id).continuousAt)))
  have hG_tend_x : ∀ (s r : ℝ) (x : E K),
      Tendsto (fun T : ℕ ↦ G T s r x) atTop
        (𝓝 (s * ∑ p : Fin K, w p * d2InnerInt D2mmu m wk p m 0 x)) := by
    intro s r x
    refine tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun p _ ↦
      tendsto_const_nhds.mul ?_)
    have hcomb : Tendsto (fun T : ℕ ↦ ((wassersteinConvexComb (r * s) m (ν T),
        (Real.sqrt (T : ℝ))⁻¹), x)) atTop (𝓝 ((m, (0 : ℝ)), x)) := by
      have h1 : Tendsto (fun T : ℕ ↦ wassersteinConvexComb (r * s) m (ν T)) atTop (𝓝 m) := by
        have hc := (continuous_wassersteinConvexComb.comp
          ((continuous_const (y := r * s)).prodMk
            ((continuous_const (y := m)).prodMk continuous_id))).tendsto m
        change Tendsto (fun x : P₂ K ↦ wassersteinConvexComb (r * s) m x) (𝓝 m)
          (𝓝 (wassersteinConvexComb (r * s) m m)) at hc
        rw [wassersteinConvexComb_self] at hc
        exact hc.comp hν
      exact (h1.prodMk_nhds tendsto_inv_sqrt_nat).prodMk_nhds tendsto_const_nhds
    exact (continuousAt_d2InnerInt hD2_cont hD2_bd m wk p m 0 x).tendsto.comp hcomb
  have hev : ∀ᶠ T : ℕ in atTop,
      ν T ∈ Metric.ball m r₀ ∧ (Real.sqrt (T : ℝ))⁻¹ ∈ Metric.ball (0 : ℝ) 2 :=
    (hν.eventually (Metric.ball_mem_nhds m hr₀)).and
      (tendsto_inv_sqrt_nat.eventually (Metric.ball_mem_nhds 0 two_pos))
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hlim_tot : (∫ s in Set.Ioc (0 : ℝ) 1, ∫ r in Set.Ioc (0 : ℝ) 1,
      ∫ x, (s * ∑ p : Fin K, w p * d2InnerInt D2mmu m wk p m 0 x) ∂((m : Prob K) : Meas K)) =
      (1 / 2 : ℝ) * dotProduct w.ofLp ((expectDoubleMatrix (D2mmu m) m).mulVec wk.ofLp) := by
    have hinner : ∀ (s : ℝ), (∫ x, (s * ∑ p : Fin K, w p * d2InnerInt D2mmu m wk p m 0 x)
        ∂((m : Prob K) : Meas K)) =
        s * dotProduct w.ofLp ((expectDoubleMatrix (D2mmu m) m).mulVec wk.ofLp) := by
      intro s
      have hd2 : ∀ (p : Fin K) (x : E K), d2InnerInt D2mmu m wk p m 0 x =
          ∑ q : Fin K, (∫ z, D2mmu m x z p q ∂((m : Prob K) : Meas K)) * wk q := by
        intro p x
        dsimp only [d2InnerInt]
        simp only [mul_zero, zero_smul, add_zero, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, one_mul]
        have hint_q : ∀ q : Fin K, Integrable (fun z : E K ↦ D2mmu m x z p q * wk q)
            ((m : Prob K) : Meas K) := fun q ↦
          integrable_quad_growth m (((continuous_apply q).comp ((continuous_apply p).comp
            (hD2_cont.comp ((continuous_const (y := m)).prodMk
              ((continuous_const (y := x)).prodMk continuous_id))))).mul continuous_const)
            (C := C * (1 + ‖x‖ ^ 2) * |wk q|) fun z ↦ by
              rw [abs_mul]
              have hb := hbd m (Metric.mem_ball_self hr₀) x z p q
              have hq : 1 + ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
                nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖z‖]
              have h1 := mul_le_mul_of_nonneg_right
                (hb.trans (mul_le_mul_of_nonneg_left hq hC)) (abs_nonneg (wk q))
              exact h1.trans_eq (by ring)
        rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_q q]
        refine Finset.sum_congr rfl fun q _ ↦ integral_mul_const _ _
      simp_rw [hd2, integral_const_mul]
      congr 1
      have hint_pq : ∀ p q : Fin K, Integrable
          (fun x : E K ↦ w p * ((∫ z, D2mmu m x z p q ∂((m : Prob K) : Meas K)) * wk q))
          ((m : Prob K) : Meas K) := fun p q ↦ by
        have hcont_iq : Continuous (fun x : E K ↦
            ∫ z, D2mmu m x z p q ∂((m : Prob K) : Meas K)) :=
          continuous_integral_prob_of_quad m
            ((continuous_apply q).comp ((continuous_apply p).comp
              (hD2_cont.comp ((continuous_const (y := m)).prodMk continuous_id))))
            fun x₀ ↦ ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ one_pos,
              C * (1 + (‖x₀‖ + 1) ^ 2), fun x hx z ↦ by
                have hb := hbd m (Metric.mem_ball_self hr₀) x z p q
                have hq1 : 1 + ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
                  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖z‖]
                have hq2 := one_add_sq_le_of_dist_lt_one hx
                have hq3 : C * (1 + ‖x‖ ^ 2) ≤ C * (1 + (‖x₀‖ + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left hq2 hC
                exact hb.trans ((mul_le_mul_of_nonneg_left hq1 hC).trans (by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hq3 (add_nonneg zero_le_one (sq_nonneg ‖z‖))))⟩
        refine integrable_quad_growth m
          (continuous_const.mul (hcont_iq.mul continuous_const))
          (C := |w p| * (C * M₂) * |wk q|) fun x ↦ ?_
        rw [abs_mul, abs_mul]
        have hiq_le : |∫ z, D2mmu m x z p q ∂((m : Prob K) : Meas K)| ≤
            (C * M₂) * (1 + ‖x‖ ^ 2) := by
          have hint_z : Integrable (fun z : E K ↦ D2mmu m x z p q) ((m : Prob K) : Meas K) :=
            integrable_quad_growth m ((continuous_apply q).comp ((continuous_apply p).comp
              (hD2_cont.comp ((continuous_const (y := m)).prodMk
                ((continuous_const (y := x)).prodMk continuous_id)))))
              (C := C * (1 + ‖x‖ ^ 2)) fun z ↦ by
                have hb := hbd m (Metric.mem_ball_self hr₀) x z p q
                have hq : 1 + ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
                  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖z‖]
                exact (hb.trans (mul_le_mul_of_nonneg_left hq hC)).trans_eq (by ring)
          calc |∫ z, D2mmu m x z p q ∂((m : Prob K) : Meas K)|
              ≤ ∫ z, |D2mmu m x z p q| ∂((m : Prob K) : Meas K) := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun z ↦ D2mmu m x z p q)
            _ ≤ ∫ z, (C * (1 + ‖x‖ ^ 2)) * (1 + ‖z‖ ^ 2) ∂((m : Prob K) : Meas K) :=
                integral_mono hint_z.norm (hM₂_int.const_mul _) fun z ↦ by
                  have hb := hbd m (Metric.mem_ball_self hr₀) x z p q
                  have hq : 1 + ‖x‖ ^ 2 + ‖z‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
                    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖z‖]
                  exact (hb.trans (mul_le_mul_of_nonneg_left hq hC)).trans_eq (by ring)
            _ = (C * M₂) * (1 + ‖x‖ ^ 2) := by rw [integral_const_mul]; dsimp only [M₂]; ring
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hiq_le (abs_nonneg _))
          (abs_nonneg _)).trans_eq (by ring)
      simp_rw [Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum (μ := ((m : Prob K) : Meas K)) _ fun p _ ↦
        MeasureTheory.integrable_finsetSum _ fun q _ ↦ hint_pq p q, dotProduct_mulVec_eq_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum (μ := ((m : Prob K) : Meas K)) _ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, integral_mul_const]
      rfl
    simp_rw [hinner]
    have hconst_r : ∀ s : ℝ, (∫ _r in Set.Ioc (0 : ℝ) 1,
        s * dotProduct w.ofLp ((expectDoubleMatrix (D2mmu m) m).mulVec wk.ofLp)) =
        s * dotProduct w.ofLp ((expectDoubleMatrix (D2mmu m) m).mulVec wk.ofLp) := fun s ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, one_mul]
    simp_rw [hconst_r]
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
      integral_id]
    norm_num
  have hG_joint_cont : ∀ (T : ℕ), Continuous (fun q : (ℝ × ℝ) × E K ↦ G T q.1.1 q.1.2 q.2) := by
    intro T
    have hs_c : Continuous (fun q : (ℝ × ℝ) × E K ↦ q.1.1) := continuous_fst.comp continuous_fst
    have hr_c : Continuous (fun q : (ℝ × ℝ) × E K ↦ q.1.2) := continuous_snd.comp continuous_fst
    have hx_c : Continuous (fun q : (ℝ × ℝ) × E K ↦ q.2) := continuous_snd
    refine hs_c.mul (continuous_finset_sum' Finset.univ fun p _ ↦
      continuous_const.mul ?_)
    rw [continuous_iff_continuousAt]; intro q₀
    have hbase := continuousAt_d2InnerInt hD2_cont hD2_bd m wk p
      (wassersteinConvexComb (q₀.1.2 * q₀.1.1) m (ν T)) (Real.sqrt (T : ℝ))⁻¹ q₀.2
    have hmap : Continuous (fun q : (ℝ × ℝ) × E K ↦
        ((wassersteinConvexComb (q.1.2 * q.1.1) m (ν T), (Real.sqrt (T : ℝ))⁻¹), q.2)) :=
      ((continuous_wassersteinConvexComb.comp ((hr_c.mul hs_c).prodMk
        (continuous_const (y := (m, ν T))))).prodMk continuous_const).prodMk hx_c
    exact ContinuousAt.comp
      (g := fun q : (P₂ K × ℝ) × E K ↦ d2InnerInt D2mmu m wk p q.1.1 q.1.2 q.2)
      (f := fun q : (ℝ × ℝ) × E K ↦
        ((wassersteinConvexComb (q.1.2 * q.1.1) m (ν T), (Real.sqrt (T : ℝ))⁻¹), q.2))
      hbase hmap.continuousAt
  have hG_bd_Icc : ∀ (T : ℕ),
      ν T ∈ Metric.ball m r₀ → (Real.sqrt (T : ℝ))⁻¹ ∈ Metric.ball (0 : ℝ) 2 →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : E K,
      |G T s r x| ≤ Btot * (1 + ‖x‖ ^ 2) := by
    intro T hνT hhT s hs r hr x
    have hrs : r * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_left hs.1 hr.2).trans hs.2⟩
    have hμrs : wassersteinConvexComb (r * s) m (ν T) ∈ Metric.ball m r₀ :=
      Metric.mem_ball.2
        ((dist_wassersteinConvexComb_left_le _ m _).trans_lt (Metric.mem_ball.1 hνT))
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg hs.1]
    calc s * |∑ p : Fin K, w p * d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m (ν T))
            (Real.sqrt (T : ℝ))⁻¹ x|
        ≤ 1 * ∑ p : Fin K, |w p * d2InnerInt D2mmu m wk p (wassersteinConvexComb (r * s) m (ν T))
            (Real.sqrt (T : ℝ))⁻¹ x| :=
          mul_le_mul hs.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ ≤ Btot * (1 + ‖x‖ ^ 2) := by
          rw [one_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hbd_p p _ _ x hμrs hhT) (abs_nonneg _)
  have hcont_sr : ∀ (T : ℕ),
      ν T ∈ Metric.ball m r₀ → (Real.sqrt (T : ℝ))⁻¹ ∈ Metric.ball (0 : ℝ) 2 →
      ContinuousOn (fun sr : ℝ × ℝ ↦ ∫ x, G T sr.1 sr.2 x ∂((m : Prob K) : Meas K))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro T hνT hhT
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_prob_of_quad m
      ((hG_joint_cont T).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun _ ↦ ⟨Set.univ, Filter.univ_mem, Btot, fun sr _ x ↦
        hG_bd_Icc T hνT hhT sr.1.1 sr.2.1 sr.1.2 sr.2.2 x⟩
  have hcont_s : ∀ (T : ℕ),
      ν T ∈ Metric.ball m r₀ → (Real.sqrt (T : ℝ))⁻¹ ∈ Metric.ball (0 : ℝ) 2 →
      ContinuousOn (fun s : ℝ ↦ ∫ r in Set.Ioc (0 : ℝ) 1,
        ∫ x, G T s r x ∂((m : Prob K) : Meas K)) (Set.Icc (0 : ℝ) 1) := by
    intro T hνT hhT
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]; intro s₀
    refine MeasureTheory.continuousAt_of_dominated
      (.of_forall fun s ↦ (((hcont_sr T hνT hhT).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨s.2, Set.Ioc_subset_Icc_self hr⟩)).aestronglyMeasurable measurableSet_Ioc))
      (.of_forall fun s ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ by
        rw [Real.norm_eq_abs]
        calc |∫ x, G T s.1 r x ∂((m : Prob K) : Meas K)|
            ≤ ∫ x, |G T s.1 r x| ∂((m : Prob K) : Meas K) := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (G T s.1 r)
          _ ≤ ∫ x, Btot * (1 + ‖x‖ ^ 2) ∂((m : Prob K) : Meas K) :=
              integral_mono (integrable_quad_growth m (hG_cont_x T s.1 r)
                (hG_bd_Icc T hνT hhT s.1 s.2 r (Set.Ioc_subset_Icc_self hr))).norm
                (hM₂_int.const_mul _)
                (hG_bd_Icc T hνT hhT s.1 s.2 r (Set.Ioc_subset_Icc_self hr))
          _ = Btot * M₂ := integral_const_mul _ _))
      (integrableOn_const (by simp))
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦
        ((hcont_sr T hνT hhT).comp
          (continuous_subtype_val.prodMk (continuous_const (y := r))).continuousOn
          (fun s _ ↦ ⟨s.2, Set.Ioc_subset_Icc_self hr⟩)).continuousAt Filter.univ_mem))
  rw [← hlim_tot]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ Btot * M₂)
    (hev.mono fun T hT ↦ ((hcont_s T hT.1 hT.2).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    (hev.mono fun T hT ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ r in Set.Ioc (0 : ℝ) 1, ∫ x, G T s r x ∂((m : Prob K) : Meas K)|
          ≤ ∫ r in Set.Ioc (0 : ℝ) 1, |∫ x, G T s r x ∂((m : Prob K) : Meas K)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun r ↦ ∫ x, G T s r x ∂((m : Prob K) : Meas K))
        _ ≤ ∫ _r in Set.Ioc (0 : ℝ) 1, Btot * M₂ := by
            have haesm : AEStronglyMeasurable
                (fun r : ℝ ↦ ∫ x, G T s r x ∂((m : Prob K) : Meas K))
                (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
              ((hcont_sr T hT.1 hT.2).comp (continuous_const.prodMk continuous_id).continuousOn
                (fun r hr ↦
                  ⟨Set.Ioc_subset_Icc_self hs, Set.Ioc_subset_Icc_self hr⟩)).aestronglyMeasurable
                measurableSet_Ioc
            refine setIntegral_mono_on
              (MeasureTheory.Integrable.mono' (integrableOn_const (C := Btot * M₂) (by simp))
                haesm.norm
                ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ by
                  rw [Real.norm_eq_abs, abs_abs]
                  calc |∫ x, G T s r x ∂((m : Prob K) : Meas K)|
                      ≤ ∫ x, |G T s r x| ∂((m : Prob K) : Meas K) := by
                        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (G T s r)
                    _ ≤ ∫ x, Btot * (1 + ‖x‖ ^ 2) ∂((m : Prob K) : Meas K) :=
                        integral_mono (integrable_quad_growth m (hG_cont_x T s r)
                          (hG_bd T hT.1 hT.2 s hs r hr)).norm (hM₂_int.const_mul _)
                          (hG_bd T hT.1 hT.2 s hs r hr)
                    _ = Btot * M₂ := integral_const_mul _ _)))
              (integrableOn_const (by simp)) measurableSet_Ioc fun r hr ↦ ?_
            calc |∫ x, G T s r x ∂((m : Prob K) : Meas K)|
                ≤ ∫ x, |G T s r x| ∂((m : Prob K) : Meas K) := by
                  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (G T s r)
              _ ≤ ∫ x, Btot * (1 + ‖x‖ ^ 2) ∂((m : Prob K) : Meas K) :=
                  integral_mono (integrable_quad_growth m (hG_cont_x T s r)
                    (hG_bd T hT.1 hT.2 s hs r hr)).norm (hM₂_int.const_mul _)
                    (hG_bd T hT.1 hT.2 s hs r hr)
              _ = Btot * M₂ := integral_const_mul _ _
        _ = Btot * M₂ := by simp))
    (integrableOn_const (by simp))
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ Btot * M₂)
    (hev.mono fun T hT ↦ ((hcont_sr T hT.1 hT.2).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨Set.Ioc_subset_Icc_self hs, Set.Ioc_subset_Icc_self hr⟩)).aestronglyMeasurable
      measurableSet_Ioc)
    (hev.mono fun T hT ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ x, G T s r x ∂((m : Prob K) : Meas K)|
          ≤ ∫ x, |G T s r x| ∂((m : Prob K) : Meas K) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (G T s r)
        _ ≤ ∫ x, Btot * (1 + ‖x‖ ^ 2) ∂((m : Prob K) : Meas K) :=
            integral_mono (integrable_quad_growth m (hG_cont_x T s r)
              (hG_bd T hT.1 hT.2 s hs r hr)).norm (hM₂_int.const_mul _)
              (hG_bd T hT.1 hT.2 s hs r hr)
        _ = Btot * M₂ := integral_const_mul _ _))
    (integrableOn_const (by simp))
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦ ?_))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Btot * (1 + ‖x‖ ^ 2))
    (.of_forall fun T ↦ (hG_cont_x T s r).aestronglyMeasurable)
    (hev.mono fun T hT ↦ .of_forall fun x ↦ by
      have hb := hG_bd T hT.1 hT.2 s hs r hr x
      dsimp only [G] at hb ⊢
      simpa [Real.norm_eq_abs] using hb)
    (hM₂_int.const_mul Btot)
    (.of_forall fun x ↦ hG_tend_x s r x)

end SecondOrderLimits

end Papers.arxiv_2209_01256
