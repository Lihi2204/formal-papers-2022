module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.DualConcentration
public import Papers.arxiv_2209_08657.RegretDefinitions
public import Papers.arxiv_2209_08657.RegretFramework

import Papers.arxiv_2209_08657.DualConcentrationUniform

/-!
# Algorithm 1 (Known Distribution) and `O(√n)` Regenerative Regret Bound

Formalization of Algorithm 1 (Known Distribution) and Theorem `\ref{Al1}` for Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v1`), under standard Lean axioms:

- Definition and price API for the fixed-price online policy `alg1KnownDistPolicy`.
- Coordinatewise cycle-mean resource consumption identities and maximal `L¹` deviation bounds via
  `DiscreteRegenerativeProcess.regen_partialSum_max_l1_le`, closing the `t > τ₁` gap in the
  paper's proof of Theorem `\ref{Al1}` unconditionally for all `n ≥ 1`.
- Expected remaining-time and binding-leftover bounds (`alg1_remTime_expectation_le`,
  `alg1_bindingLeftover_expectation_le`, `alg1_depletion_leftover_expectation_le`).
- Explicit constant and existential `O(√n)` regret bounds (`thm_Al1_knownDist_regret_explicit`,
  `thm_Al1_knownDist_regret`, `regret_alg1_zero`) and a `Uniform[-1, 1]` sanity instantiation.

## Main declarations
- Policy & `n = 0`: `alg1KnownDistPolicy`, `alg1KnownDistPolicy_def`,
  `alg1KnownDistPolicy_priceRule`, `dualPolicyPrice_alg1`, `regret_zero`, `regret_alg1_zero`.
- Depletion & leftover bounds: `alg1_remTime_expectation_le`,
  `alg1_bindingLeftover_expectation_le`, `alg1_depletion_leftover_expectation_le`.
- Main regret theorems: `thm_Al1_knownDist_regret_explicit`, `thm_Al1_knownDist_regret`,
  `thm_Al1_knownDist_regret_uniform_witness`.

## Source correspondence
- `main.tex` (`arXiv:2209.08657v1`):
  - Algorithm 1 (`\label{alg:1}`, L680–701): `alg1KnownDistPolicy`.
  - Theorem `\ref{Al1}` (L234–239, L703–708, L1556–1596): `thm_Al1_knownDist_regret_explicit`,
    `thm_Al1_knownDist_regret`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

universe u

/-! ### 1. Algorithm 1 (Known Distribution) Policy and Horizon Zero -/

section Alg1Policy

/-- **Algorithm 1 (Known Distribution)**: dual-based online policy using the fixed population
dual optimal price `pStar` at every step. -/
def alg1KnownDistPolicy {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) : DualBasedPolicy m where
  priceRule _ _ := pStar
  measurable_priceRule _ := measurable_const

/-- Unapplied definitional equality for `alg1KnownDistPolicy`. -/
theorem alg1KnownDistPolicy_def {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) :
    alg1KnownDistPolicy pStar =
      { priceRule := fun _ _ ↦ pStar, measurable_priceRule := fun _ ↦ measurable_const } := by
  rfl

/-- The price rule of Algorithm 1 constantly returns `pStar`. -/
@[simp]
theorem alg1KnownDistPolicy_priceRule {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m))
    (t : ℕ) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    (alg1KnownDistPolicy pStar).priceRule t h = pStar := by rfl

/-- At every step `t`, the executed dual price of Algorithm 1 equals `pStar`. -/
@[simp]
theorem dualPolicyPrice_alg1 {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d pStar : EuclideanSpace ℝ (Fin m)) (t : Fin n) :
    dualPolicyPrice a r d (alg1KnownDistPolicy pStar) t = pStar := by
  rw [dualPolicyPrice_def, alg1KnownDistPolicy_priceRule]

private lemma offlineOptRev_zero {m : ℕ} (a : Fin 0 → EuclideanSpace ℝ (Fin m)) (r : Fin 0 → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) : offlineOptRev a r d = 0 := by
  rw [offlineOptRev_def]
  have hfeas : olpPrimalFeasible a (((0 : ℕ) : ℝ) • d) (0 : Fin 0 → ℝ) :=
    olpPrimalFeasible_iff.mpr ⟨fun i ↦ by simp, fun j ↦ Fin.elim0 j⟩
  refine IsGreatest.csSup_eq ⟨⟨0, hfeas, by simp [olpPrimalObj_def]⟩, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  simp [olpPrimalObj_def]

/-- At horizon `n = 0`, any dual-based policy incurs zero regret. -/
theorem regret_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) :
    regret P d π 0 = 0 := by
  simp [regret_def, offlineOptRev_zero, dualPolicyRev_def]

/-- At horizon `n = 0`, Algorithm 1 incurs zero regret. -/
theorem regret_alg1_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) :
    regret P d (alg1KnownDistPolicy pStar) 0 = 0 :=
  regret_zero P d (alg1KnownDistPolicy pStar)

end Alg1Policy

/-! ### 2. Coordinatewise Consumption Cycle Means and Max-Deviation Bounds -/

section CoordConsumptionAndDepletion

private def coordCons {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  x.1 i * (if ⟪x.1, pStar⟫_ℝ < x.2 then (1 : ℝ) else 0)

private lemma measurable_coordCons {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Measurable (coordCons pStar i) := by
  change Measurable (fun x : EuclideanSpace ℝ (Fin m) × ℝ ↦
    x.1 i * (if ⟪x.1, pStar⟫_ℝ < x.2 then (1 : ℝ) else 0))
  exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp measurable_fst).mul
    (Measurable.ite (measurableSet_lt ((continuous_inner.comp
      (continuous_id.prodMk continuous_const)).measurable.comp measurable_fst) measurable_snd)
      measurable_const measurable_const)

private lemma abs_coordCons_le {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin m) × ℝ} {abar : ℝ} (hx : ‖x.1‖ ≤ abar) :
    |coordCons pStar i x| ≤ abar := by
  dsimp only [coordCons]
  have hi : |x.1 i| ≤ abar := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x.1 i).trans hx
  rw [abs_mul]
  split_ifs <;> simp [hi, (norm_nonneg x.1).trans hx]

private lemma integrable_cycleSum_coordCons {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (i : Fin m) :
    Integrable (P.cycleSum (coordCons pStar i) 0) μ := by
  refine Integrable.of_bound
    (P.measurable_cycleSum (measurable_coordCons pStar i) 0).aestronglyMeasurable
    (abar * (T : ℝ)) (hOLP.ha_bdd.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, P.cycleSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s ∈ Finset.range (P.cycleLen 0 ω), |coordCons pStar i (P.cycleVal 0 ω s)|
      ≤ ∑ _s ∈ Finset.range (P.cycleLen 0 ω), abar :=
        Finset.sum_le_sum fun s hs ↦ abs_coordCons_le pStar i (hω s (Finset.mem_range.mp hs))
    _ = (P.cycleLen 0 ω : ℝ) * abar := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (T : ℝ) * abar := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (P.cycleLen_le 0 ω)) hOLP.habar_pos.le
    _ = abar * (T : ℝ) := mul_comm _ _

private lemma cycleMean_olpSubgrad_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (i : Fin m) :
    P.cycleMean (fun x ↦ olpSubgrad d pStar x.1 x.2 i) =
      d i - P.cycleMean (coordCons pStar i) := by
  have hsum_eq (ω : Ω) : P.cycleSum (fun x ↦ olpSubgrad d pStar x.1 x.2 i) 0 ω =
      (P.cycleLen 0 ω : ℝ) * d i - P.cycleSum (coordCons pStar i) 0 ω := by
    rw [P.cycleSum_def, P.cycleSum_def]
    simp only [olpSubgrad_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rfl
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ :=
    integrable_tau_of_le T (P.measurable_cycleLen 0) (ae_of_all μ (P.cycleLen_le 0))
  have hτ_pos := hOLP.cycleLen0_integral_pos
  rw [P.cycleMean_def, P.cycleMean_def,
    show (fun ω ↦ P.cycleSum (fun x ↦ olpSubgrad d pStar x.1 x.2 i) 0 ω) =
      fun ω ↦ (P.cycleLen 0 ω : ℝ) * d i - P.cycleSum (coordCons pStar i) 0 ω from
      funext hsum_eq,
    integral_sub (hτ_int.mul_const (d i)) (integrable_cycleSum_coordCons hOLP i),
    integral_mul_const]
  field_simp [hτ_pos.ne']

private lemma cycleDualSubgrad_coord_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (i : Fin m) :
    cycleDualSubgrad d (fun j ω ↦ (P.cycleVal 0 ω (j - 1)).1)
        (fun j ω ↦ (P.cycleVal 0 ω (j - 1)).2) (P.cycleLen 0) μ pStar i =
      d i - P.cycleMean (coordCons pStar i) :=
  (hOLP.cycleDualSubgrad_apply_eq_cycleMean pStar i).trans (cycleMean_olpSubgrad_eq hOLP i)

private lemma cycleMean_coordCons_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (i : Fin m) :
    P.cycleMean (coordCons pStar i) ≤ d i := by
  have hnn := hOLP.subgrad_nonneg i
  rw [cycleDualSubgrad_coord_eq hOLP i] at hnn
  linarith

private lemma cycleMean_coordCons_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {i : Fin m} (hi : 0 < pStar i) :
    P.cycleMean (coordCons pStar i) = d i := by
  have hcomp := hOLP.subgrad_comp i
  rw [cycleDualSubgrad_coord_eq hOLP i] at hcomp
  rcases mul_eq_zero.mp hcomp with hp | hd0
  · exact absurd hp hi.ne'
  · linarith

private lemma abs_cycleMean_coordCons_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (i : Fin m) :
    |P.cycleMean (coordCons pStar i)| ≤ abar := by
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ :=
    integrable_tau_of_le T (P.measurable_cycleLen 0) (ae_of_all μ (P.cycleLen_le 0))
  have hcs_int := integrable_cycleSum_coordCons hOLP i
  have hcs_bdd : ∀ᵐ ω ∂μ, |P.cycleSum (coordCons pStar i) 0 ω| ≤
      abar * (P.cycleLen 0 ω : ℝ) :=
    hOLP.ha_bdd.mono fun ω hω ↦ by
      rw [P.cycleSum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s ∈ Finset.range (P.cycleLen 0 ω), |coordCons pStar i (P.cycleVal 0 ω s)|
          ≤ ∑ _s ∈ Finset.range (P.cycleLen 0 ω), abar :=
            Finset.sum_le_sum fun s hs ↦
              abs_coordCons_le pStar i (hω s (Finset.mem_range.mp hs))
        _ = abar * (P.cycleLen 0 ω : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hlo : (-abar) * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ ≤
      ∫ ω, P.cycleSum (coordCons pStar i) 0 ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hτ_int.const_mul (-abar)) hcs_int
      (hcs_bdd.mono fun ω hω ↦ by linarith [(abs_le.mp hω).1])
  have hhi : ∫ ω, P.cycleSum (coordCons pStar i) 0 ω ∂μ ≤
      abar * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hcs_int (hτ_int.const_mul abar)
      (hcs_bdd.mono fun ω hω ↦ (abs_le.mp hω).2)
  rw [P.cycleMean_def]
  exact abs_le.mpr ⟨(le_div_iff₀ hOLP.cycleLen0_integral_pos).mpr hlo,
    (div_le_iff₀ hOLP.cycleLen0_integral_pos).mpr hhi⟩

private def coordMaxDev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) (n : ℕ) (i : Fin m) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun s ↦ |∑ t ∈ Finset.range s,
      (coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i))|)

private lemma coordMaxDev_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) (n : ℕ) (i : Fin m) (ω : Ω) :
    0 ≤ coordMaxDev P pStar n i ω :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun s ↦ |∑ t ∈ Finset.range s,
    (coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i))|)
    (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

private lemma measurable_coordMaxDev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) (n : ℕ) (i : Fin m) :
    Measurable (coordMaxDev P pStar n i) := by
  rw [show coordMaxDev P pStar n i = (Finset.range (n + 1)).sup'
      (Finset.nonempty_range_add_one (n := n)) (fun s ω ↦ |∑ t ∈ Finset.range s,
        (coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i))|) from
    funext fun ω ↦ by simp [coordMaxDev, Finset.sup'_apply]]
  exact Finset.measurable_sup' _ fun s _ ↦ continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun t _ ↦
      ((measurable_coordCons pStar i).comp (P.measurable_value t)).sub_const _)

private lemma ae_forall_lt_of_value_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t < n, ‖(P.value t ω).1‖ ≤ abar := by
  have h : ∀ᵐ ω ∂μ, ∀ t ∈ ↑(Finset.range n), ‖(P.value t ω).1‖ ≤ abar :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
      fun t _ ↦ (hOLP.value_ae_bounded t).mono fun _ hx ↦ hx.1
  exact h.mono fun ω hω t ht ↦ hω t (Finset.mem_coe.mpr (Finset.mem_range.mpr ht))

private lemma integrable_coordMaxDev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (n : ℕ) (i : Fin m) :
    Integrable (coordMaxDev P pStar n i) μ := by
  have hae : ∀ᵐ ω ∂μ, ∀ t < n, ‖(P.value t ω).1‖ ≤ abar :=
    ae_forall_lt_of_value_bounded hOLP n
  have hα : |P.cycleMean (coordCons pStar i)| ≤ abar := abs_cycleMean_coordCons_le hOLP i
  refine Integrable.of_bound (measurable_coordMaxDev P pStar n i).aestronglyMeasurable
    ((n : ℝ) * (2 * abar)) (hae.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (coordMaxDev_nonneg P pStar n i ω)]
  refine Finset.sup'_le _ _ fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range s,
        |coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i)|
      ≤ ∑ _t ∈ Finset.range s, (2 * abar) := Finset.sum_le_sum fun t ht ↦ by
        have htn : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht) hsn
        have h1 : |coordCons pStar i (P.value t ω)| ≤ abar :=
          abs_coordCons_le pStar i (hω t htn)
        exact (abs_sub _ _).trans (by linarith)
    _ = (s : ℝ) * (2 * abar) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * abar) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsn)
        (by linarith [hOLP.habar_pos])

private lemma integral_coordMaxDev_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin m) :
    ∫ ω, coordMaxDev P pStar n i ω ∂μ ≤ 6 * abar * (T : ℝ) * Real.sqrt n := by
  have hmax := P.regen_partialSum_max_l1_le (measurable_coordCons pStar i) hOLP.habar_pos.le
    (hOLP.ha_bdd.mono fun ω hω s hs ↦ abs_coordCons_le pStar i (hω s hs)) hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have h2aT : 0 ≤ 2 * abar * (T : ℝ) := by positivity [hOLP.habar_pos]
  have h2_le : 2 * abar * (T : ℝ) ≤ 2 * abar * (T : ℝ) * Real.sqrt n :=
    le_mul_of_one_le_right h2aT hsqrt1
  change ∫ ω, coordMaxDev P pStar n i ω ∂μ ≤ _ at hmax
  linarith

private lemma sum_ite_lt_eq_range {n s : ℕ} (hsn : s ≤ n) (f : ℕ → ℝ) :
    ∑ j : Fin n, (if j.1 < s then f j.1 else 0) = ∑ t ∈ Finset.range s, f t := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (j : Fin n) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hsn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_filter_not_lt_ar (n τ : ℕ) :
    (Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ)).card = n - τ := by
  rw [← Nat.card_Ico τ n]
  exact Finset.card_bij (fun t _ ↦ t.1)
    (fun t ht ↦ Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp ht).2, t.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun u hu ↦ ⟨⟨u, (Finset.mem_Ico.mp hu).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hu).1⟩, rfl⟩)

private lemma piLp_sum_apply_ar {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma dualPolicyLeftover_apply_ar {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : ℕ) (i : Fin m) :
    dualPolicyLeftover a r d π t i =
      (n : ℝ) * d i -
        ∑ j : Fin n, if j.1 < t then dualPolicyAction a r d π j * a j i else 0 := by
  rw [dualPolicyLeftover_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply_ar]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma dualPolicyLeftover_alg1_prefix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T n : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {abar : ℝ} {ω : Ω}
    (haω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar) {s : ℕ}
    (hs : s ≤ depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) abar) (i : Fin m) :
    dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) s i =
      (n : ℝ) * d i - ∑ t ∈ Finset.range s, coordCons pStar i (P.value t ω) := by
  let a : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ (P.value j.1 ω).1
  let r : Fin n → ℝ := fun j ↦ (P.value j.1 ω).2
  let π := alg1KnownDistPolicy pStar
  have hτn : depletionTime a r d π abar ≤ n := depletionTime_le a r d π abar
  rw [dualPolicyLeftover_apply_ar]
  congr 1
  have hcongr : (∑ j : Fin n, if j.1 < s then dualPolicyAction a r d π j * a j i else 0) =
      ∑ j : Fin n, if j.1 < s then coordCons pStar i (P.value j.1 ω) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjs
    · have hjτ : j.1 < depletionTime a r d π abar := lt_of_lt_of_le hjs hs
      rw [dualPolicyAction_eq_candidate_of_lt_depletionTime hjτ (haω j.1 j.2),
        dualPolicyPrice_alg1, mul_comm]
      rfl
    · rfl
  exact hcongr.trans (sum_ite_lt_eq_range (hs.trans hτn) fun t ↦ coordCons pStar i (P.value t ω))

private lemma remTime_le_pathwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (n : ℕ) {ω : Ω} (haω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar) :
    ((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) abar : ℕ) : ℝ) ≤
      (abar + ∑ i : Fin m, coordMaxDev P pStar n i ω) / d_under := by
  let a : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ (P.value j.1 ω).1
  let r : Fin n → ℝ := fun j ↦ (P.value j.1 ω).2
  let π := alg1KnownDistPolicy pStar
  let τ := depletionTime a r d π abar
  have hτn : τ ≤ n := depletionTime_le a r d π abar
  have hmax_nn (i : Fin m) : 0 ≤ coordMaxDev P pStar n i ω := coordMaxDev_nonneg P pStar n i ω
  by_cases hτ : τ < n
  · have hmem : τ ∈ insert n ((Finset.range n).filter fun t ↦
        ∃ i : Fin m, dualPolicyLeftover a r d π t i < abar) := by
      dsimp only [τ]
      rw [depletionTime_def]
      exact Finset.min'_mem _ (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with htop | hfilt
    · exact absurd htop hτ.ne
    obtain ⟨_, i₀, hi₀⟩ := Finset.mem_filter.mp hfilt
    rw [dualPolicyLeftover_alg1_prefix haω le_rfl i₀] at hi₀
    have hsplit : ∑ t ∈ Finset.range τ, coordCons pStar i₀ (P.value t ω) =
        (τ : ℝ) * P.cycleMean (coordCons pStar i₀) +
          ∑ t ∈ Finset.range τ,
            (coordCons pStar i₀ (P.value t ω) - P.cycleMean (coordCons pStar i₀)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hdev : ∑ t ∈ Finset.range τ,
          (coordCons pStar i₀ (P.value t ω) - P.cycleMean (coordCons pStar i₀)) ≤
        ∑ i : Fin m, coordMaxDev P pStar n i ω := by
      calc ∑ t ∈ Finset.range τ,
            (coordCons pStar i₀ (P.value t ω) - P.cycleMean (coordCons pStar i₀))
          ≤ |∑ t ∈ Finset.range τ,
              (coordCons pStar i₀ (P.value t ω) - P.cycleMean (coordCons pStar i₀))| :=
            le_abs_self _
        _ ≤ coordMaxDev P pStar n i₀ ω :=
            Finset.le_sup' (fun s ↦ |∑ t ∈ Finset.range s,
              (coordCons pStar i₀ (P.value t ω) - P.cycleMean (coordCons pStar i₀))|)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hτn))
        _ ≤ ∑ i : Fin m, coordMaxDev P pStar n i ω :=
            Finset.single_le_sum (fun i _ ↦ hmax_nn i) (Finset.mem_univ i₀)
    have hα_le : (τ : ℝ) * P.cycleMean (coordCons pStar i₀) ≤ (τ : ℝ) * d i₀ :=
      mul_le_mul_of_nonneg_left (cycleMean_coordCons_le hOLP i₀) (Nat.cast_nonneg τ)
    have hd_lo : ((n - τ : ℕ) : ℝ) * d_under ≤ ((n - τ : ℕ) : ℝ) * d i₀ :=
      mul_le_mul_of_nonneg_left (hOLP.hd_bounds i₀).1.le (Nat.cast_nonneg _)
    have hcast : ((n - τ : ℕ) : ℝ) * d i₀ = (n : ℝ) * d i₀ - (τ : ℝ) * d i₀ := by
      rw [Nat.cast_sub hτn, sub_mul]
    rw [hsplit] at hi₀
    change ((n - τ : ℕ) : ℝ) ≤ (abar + ∑ i : Fin m, coordMaxDev P pStar n i ω) / d_under
    exact (le_div_iff₀ hOLP.hd_under_pos).mpr (by linarith)
  · have hτeq : τ = n := le_antisymm hτn (not_lt.mp hτ)
    change ((n - τ : ℕ) : ℝ) ≤ _
    rw [hτeq, Nat.sub_self, Nat.cast_zero]
    exact div_nonneg (add_nonneg hOLP.habar_pos.le (Finset.sum_nonneg fun i _ ↦ hmax_nn i))
      hOLP.hd_under_pos.le

private lemma bindingLeftover_le_pathwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (n : ℕ) {ω : Ω} (haω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar)
    {i : Fin m} (hi : 0 < pStar i) :
    dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) n i ≤
      2 * abar * ((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) abar : ℕ) :
        ℝ) + coordMaxDev P pStar n i ω := by
  let a : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ (P.value j.1 ω).1
  let r : Fin n → ℝ := fun j ↦ (P.value j.1 ω).2
  let π := alg1KnownDistPolicy pStar
  let τ := depletionTime a r d π abar
  have hτn : τ ≤ n := depletionTime_le a r d π abar
  rw [dualPolicyLeftover_apply_ar]
  have hsum_n : (∑ j : Fin n, if j.1 < n then dualPolicyAction a r d π j * a j i else 0) =
      ∑ j : Fin n, dualPolicyAction a r d π j * a j i :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [hsum_n, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < τ)]
  have hhead : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < τ),
        dualPolicyAction a r d π j * a j i =
      ∑ t ∈ Finset.range τ, coordCons pStar i (P.value t ω) := by
    rw [Finset.sum_filter]
    have hcongr : (∑ j : Fin n, if j.1 < τ then dualPolicyAction a r d π j * a j i else 0) =
        ∑ j : Fin n, if j.1 < τ then coordCons pStar i (P.value j.1 ω) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjτ
      · rw [dualPolicyAction_eq_candidate_of_lt_depletionTime hjτ (haω j.1 j.2),
          dualPolicyPrice_alg1, mul_comm]
        rfl
      · rfl
    exact hcongr.trans (sum_ite_lt_eq_range hτn fun t ↦ coordCons pStar i (P.value t ω))
  have htail : -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < τ),
        dualPolicyAction a r d π j * a j i) ≤
      ((n - τ : ℕ) : ℝ) * abar := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum (g := fun _ ↦ abar) fun j _ ↦ ?_).trans ?_
    · have hnorm : |a j i| ≤ abar := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (a j) i).trans (haω j.1 j.2)
      have hcomp : -a j i ≤ abar := (neg_le_abs _).trans hnorm
      rcases dualPolicyAction_zero_or_one a r d π j with hx | hx <;>
        simp [hx, hOLP.habar_pos.le, hcomp]
    · rw [Finset.sum_const, card_filter_not_lt_ar, nsmul_eq_mul]
  have hα_eq : P.cycleMean (coordCons pStar i) = d i := cycleMean_coordCons_eq_of_pos hOLP hi
  have hd_le : d i ≤ abar := hα_eq ▸ (abs_le.mp (abs_cycleMean_coordCons_le hOLP i)).2
  have hdev : -(∑ t ∈ Finset.range τ,
        (coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i))) ≤
      coordMaxDev P pStar n i ω :=
    (neg_le_abs _).trans (Finset.le_sup' (fun s ↦ |∑ t ∈ Finset.range s,
      (coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i))|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hτn)))
  have hsplit : (n : ℝ) * d i - ∑ t ∈ Finset.range τ, coordCons pStar i (P.value t ω) =
      ((n - τ : ℕ) : ℝ) * d i -
        ∑ t ∈ Finset.range τ,
          (coordCons pStar i (P.value t ω) - P.cycleMean (coordCons pStar i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hα_eq,
      Nat.cast_sub hτn]
    ring
  have hrem_d : ((n - τ : ℕ) : ℝ) * d i ≤ ((n - τ : ℕ) : ℝ) * abar :=
    mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
  rw [hhead]
  linarith

/-- Expected remaining-time bound after depletion under Algorithm 1 (`n ≥ 1`). -/
theorem alg1_remTime_expectation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hn : 1 ≤ n) :
    ∫ ω, ((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) abar : ℕ) : ℝ) ∂μ ≤
      (abar / d_under + 6 * (m : ℝ) * abar * (T : ℝ) / d_under) * Real.sqrt n := by
  let π := alg1KnownDistPolicy pStar
  have hint_L : Integrable (fun ω ↦ ((n - depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d π abar : ℕ) : ℝ)) μ :=
    integrable_remTime_proc (μ := μ) n
      ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
  have hint_max (i : Fin m) : Integrable (coordMaxDev P pStar n i) μ :=
    integrable_coordMaxDev hOLP n i
  have hint_R : Integrable (fun ω ↦
      (abar + ∑ i : Fin m, coordMaxDev P pStar n i ω) / d_under) μ :=
    ((integrable_const abar).add (integrable_finsetSum Finset.univ fun i _ ↦ hint_max i)).div_const
      d_under
  have hae : ∀ᵐ ω ∂μ, ∀ t < n, ‖(P.value t ω).1‖ ≤ abar :=
    ae_forall_lt_of_value_bounded hOLP n
  have hmono := integral_mono_ae hint_L hint_R (hae.mono fun ω hω ↦ remTime_le_pathwise hOLP n hω)
  have hR_eq : ∫ ω, (abar + ∑ i : Fin m, coordMaxDev P pStar n i ω) / d_under ∂μ =
      (abar + ∑ i : Fin m, ∫ ω, coordMaxDev P pStar n i ω ∂μ) / d_under := by
    rw [integral_div, integral_add (integrable_const _)
        (integrable_finsetSum Finset.univ fun i _ ↦ hint_max i),
      integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_max i]
  have hsum_le : ∑ i : Fin m, ∫ ω, coordMaxDev P pStar n i ω ∂μ ≤
      6 * (m : ℝ) * abar * (T : ℝ) * Real.sqrt n := by
    calc ∑ i : Fin m, ∫ ω, coordMaxDev P pStar n i ω ∂μ
        ≤ ∑ _i : Fin m, 6 * abar * (T : ℝ) * Real.sqrt n :=
          Finset.sum_le_sum fun i _ ↦ integral_coordMaxDev_le hOLP hn i
      _ = 6 * (m : ℝ) * abar * (T : ℝ) * Real.sqrt n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have ha_le : abar ≤ abar * Real.sqrt n := le_mul_of_one_le_right hOLP.habar_pos.le hsqrt1
  rw [hR_eq] at hmono
  refine hmono.trans ((div_le_div_of_nonneg_right (add_le_add ha_le hsum_le)
    hOLP.hd_under_pos.le).trans_eq ?_)
  ring

/-- Expected binding-resource leftover bound under Algorithm 1 (`n ≥ 1`). -/
theorem alg1_bindingLeftover_expectation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hn : 1 ≤ n) {i : Fin m} (hi : 0 < pStar i) :
    ∫ ω, dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) n i ∂μ ≤
      (2 * abar * (abar / d_under) +
        (2 * (m : ℝ) * abar / d_under + 1) * (6 * abar * (T : ℝ))) * Real.sqrt n := by
  let π := alg1KnownDistPolicy pStar
  have hd0 : ∀ j : Fin m, 0 ≤ d j := fun j ↦ hOLP.hd_under_pos.le.trans (hOLP.hd_bounds j).1.le
  have hae : ∀ᵐ ω ∂μ, ∀ t < n, ‖(P.value t ω).1‖ ≤ abar :=
    ae_forall_lt_of_value_bounded hOLP n
  have hint_L : Integrable (fun ω ↦ dualPolicyLeftover
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) μ :=
    Integrable.of_bound
      (((measurable_dualPolicyLeftover_coord d π n i).comp
        (measurable_procPair P n))).aestronglyMeasurable
      ((n : ℝ) * d i + (n : ℝ) * abar)
      (hae.mono fun ω haω ↦ by
        let a : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ (P.value j.1 ω).1
        let r : Fin n → ℝ := fun j ↦ (P.value j.1 ω).2
        change ‖dualPolicyLeftover a r d π n i‖ ≤ (n : ℝ) * d i + (n : ℝ) * abar
        rw [Real.norm_of_nonneg (dualPolicyLeftover_nonneg _ _ hd0 _ _ _),
          dualPolicyLeftover_apply_ar]
        have hneg : -(∑ j : Fin n, if j.1 < n then dualPolicyAction a r d π j * a j i else 0) ≤
            (n : ℝ) * abar := by
          rw [← Finset.sum_neg_distrib]
          refine (Finset.sum_le_sum (g := fun _ ↦ abar) fun j _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          split_ifs
          · have hnorm : |a j i| ≤ abar := by
              simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (a j) i).trans (haω j.1 j.2)
            have hcomp : -a j i ≤ abar := (neg_le_abs _).trans hnorm
            rcases dualPolicyAction_zero_or_one a r d π j with hx | hx <;>
              simp [hx, hOLP.habar_pos.le, hcomp]
          · rw [neg_zero]
            exact hOLP.habar_pos.le
        linarith)
  have hint_rem : Integrable (fun ω ↦ ((n - depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d π abar : ℕ) : ℝ)) μ :=
    integrable_remTime_proc (μ := μ) n
      ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
  have hint_max := integrable_coordMaxDev hOLP n i
  have hint_R : Integrable (fun ω ↦ 2 * abar * ((n - depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d π abar : ℕ) : ℝ) + coordMaxDev P pStar n i ω) μ :=
    (hint_rem.const_mul (2 * abar)).add hint_max
  have hmono := integral_mono_ae hint_L hint_R
    (hae.mono fun ω hω ↦ bindingLeftover_le_pathwise hOLP n hω hi)
  rw [integral_add (hint_rem.const_mul _) hint_max, integral_const_mul] at hmono
  have hrem := alg1_remTime_expectation_le hOLP hn
  have hmax := integral_coordMaxDev_le hOLP hn i
  have h2a_nn : 0 ≤ 2 * abar := by linarith [hOLP.habar_pos]
  calc ∫ ω, dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i ∂μ
      ≤ 2 * abar * ((abar / d_under + 6 * (m : ℝ) * abar * (T : ℝ) / d_under) * Real.sqrt n) +
          6 * abar * (T : ℝ) * Real.sqrt n :=
        hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hrem h2a_nn) hmax)
    _ = (2 * abar * (abar / d_under) +
          (2 * (m : ℝ) * abar / d_under + 1) * (6 * abar * (T : ℝ))) * Real.sqrt n := by ring

/-- Combined expected remaining-time and binding-leftover bound under Algorithm 1 (`n ≥ 1`). -/
theorem alg1_depletion_leftover_expectation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hn : 1 ≤ n) :
    ∫ ω, (((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) abar : ℕ) : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d (alg1KnownDistPolicy pStar) n i) ∂μ ≤
      ((1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
        (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * (6 * (m : ℝ) * abar * (T : ℝ))) *
        Real.sqrt n := by
  let π := alg1KnownDistPolicy pStar
  have hd0 : ∀ i : Fin m, 0 ≤ d i := fun i ↦ hOLP.hd_under_pos.le.trans (hOLP.hd_bounds i).1.le
  have ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar :=
    fun s _ ↦ (hOLP.value_ae_bounded s).mono fun _ h ↦ h.1
  have hint_rem : Integrable (fun ω ↦ ((n - depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d π abar : ℕ) : ℝ)) μ :=
    integrable_remTime_proc (μ := μ) n
      ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
  have hint_b : Integrable (fun ω ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) μ :=
    integrable_leftoverSum_proc P d pStar π hd0 hOLP.habar_pos.le ha_bdd
  have hint_max (i : Fin m) : Integrable (coordMaxDev P pStar n i) μ :=
    integrable_coordMaxDev hOLP n i
  have hint_R : Integrable (fun ω ↦
      (1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
        (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * ∑ i : Fin m, coordMaxDev P pStar n i ω) μ :=
    (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint_max i).const_mul _)
  have hae : ∀ᵐ ω ∂μ, ∀ t < n, ‖(P.value t ω).1‖ ≤ abar :=
    ae_forall_lt_of_value_bounded hOLP n
  have hpt : ∀ᵐ ω ∂μ,
      (((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) ≤
      (1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
        (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * ∑ i : Fin m, coordMaxDev P pStar n i ω := by
    refine hae.mono fun ω hω ↦ ?_
    let τ := depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar
    have hrem := remTime_le_pathwise hOLP n hω
    have hcard : ((Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hsum_b : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i ≤
        2 * (m : ℝ) * abar * ((n - τ : ℕ) : ℝ) + ∑ i : Fin m, coordMaxDev P pStar n i ω := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
            dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
              (2 * abar * ((n - τ : ℕ) : ℝ) + coordMaxDev P pStar n i ω) :=
            Finset.sum_le_sum fun i hi ↦
              bindingLeftover_le_pathwise hOLP n hω (Finset.mem_filter.mp hi).2
        _ = ((Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i)).card : ℝ) *
              (2 * abar * ((n - τ : ℕ) : ℝ)) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
                coordMaxDev P pStar n i ω := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (2 * abar * ((n - τ : ℕ) : ℝ)) +
              ∑ i : Fin m, coordMaxDev P pStar n i ω :=
            add_le_add
              (mul_le_mul_of_nonneg_right hcard (by positivity [hOLP.habar_pos]))
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun i _ _ ↦ coordMaxDev_nonneg P pStar n i ω)
        _ = 2 * (m : ℝ) * abar * ((n - τ : ℕ) : ℝ) +
              ∑ i : Fin m, coordMaxDev P pStar n i ω := by ring
    have hcoeff_nn : 0 ≤ 1 + 2 * (m : ℝ) * abar := by positivity [hOLP.habar_pos]
    calc ((n - τ : ℕ) : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
            dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i
        ≤ (1 + 2 * (m : ℝ) * abar) * ((n - τ : ℕ) : ℝ) +
            ∑ i : Fin m, coordMaxDev P pStar n i ω := by linarith
      _ ≤ (1 + 2 * (m : ℝ) * abar) *
            ((abar + ∑ i : Fin m, coordMaxDev P pStar n i ω) / d_under) +
            ∑ i : Fin m, coordMaxDev P pStar n i ω :=
          add_le_add (mul_le_mul_of_nonneg_left hrem hcoeff_nn) le_rfl
      _ = (1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
            (1 + (1 + 2 * (m : ℝ) * abar) / d_under) *
              ∑ i : Fin m, coordMaxDev P pStar n i ω := by ring
  have hmono := integral_mono_ae (hint_rem.add hint_b) hint_R hpt
  rw [integral_add (integrable_const _)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint_max i).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_max i] at hmono
  have hsum_le : ∑ i : Fin m, ∫ ω, coordMaxDev P pStar n i ω ∂μ ≤
      6 * (m : ℝ) * abar * (T : ℝ) * Real.sqrt n := by
    calc ∑ i : Fin m, ∫ ω, coordMaxDev P pStar n i ω ∂μ
        ≤ ∑ _i : Fin m, 6 * abar * (T : ℝ) * Real.sqrt n :=
          Finset.sum_le_sum fun i _ ↦ integral_coordMaxDev_le hOLP hn i
      _ = 6 * (m : ℝ) * abar * (T : ℝ) * Real.sqrt n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hc1_nn : 0 ≤ (1 + 2 * (m : ℝ) * abar) * (abar / d_under) := by
    have : 0 ≤ abar := hOLP.habar_pos.le
    have : 0 ≤ d_under := hOLP.hd_under_pos.le
    positivity
  have hc2_nn : 0 ≤ 1 + (1 + 2 * (m : ℝ) * abar) / d_under := by
    have : 0 ≤ abar := hOLP.habar_pos.le
    have : 0 ≤ d_under := hOLP.hd_under_pos.le
    positivity
  calc ∫ ω, (((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) ∂μ
      ≤ (1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
          (1 + (1 + 2 * (m : ℝ) * abar) / d_under) *
            (6 * (m : ℝ) * abar * (T : ℝ) * Real.sqrt n) :=
        hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hc2_nn))
    _ ≤ (1 + 2 * (m : ℝ) * abar) * (abar / d_under) * Real.sqrt n +
          (1 + (1 + 2 * (m : ℝ) * abar) / d_under) *
            (6 * (m : ℝ) * abar * (T : ℝ) * Real.sqrt n) :=
        add_le_add (le_mul_of_one_le_right hc1_nn hsqrt1) le_rfl
    _ = ((1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
          (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * (6 * (m : ℝ) * abar * (T : ℝ))) *
          Real.sqrt n := by ring

end CoordConsumptionAndDepletion

/-! ### 3. Main Theorem: `O(√n)` Regenerative Regret for Algorithm 1 -/

section MainRegretTheorem

/-- **Explicit `O(√n)` regret bound for Algorithm 1 (Theorem `\ref{Al1}`)**: for every `1 ≤ n`,
expected regret of `alg1KnownDistPolicy pStar` satisfies an explicit bound in
`(m, T, d_under, rbar, abar)` times `Real.sqrt n`. -/
theorem thm_Al1_knownDist_regret_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hn : 1 ≤ n) :
    regret P d (alg1KnownDistPolicy pStar) n ≤
      max (rbar + rbar * abar / d_under) (rbar / d_under) *
        ((1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
          (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * (6 * (m : ℝ) * abar * (T : ℝ))) *
        Real.sqrt n := by
  have hr2 := thm_R2_const_policy (n := n) P d pStar (alg1KnownDistPolicy pStar)
    hOLP.hd_under_pos (fun i ↦ (hOLP.hd_bounds i).1.le) hOLP.hrbar_pos.le hOLP.habar_pos.le
    hOLP.pStar_mem_omegaP (alg1KnownDistPolicy_priceRule pStar)
    (fun t _ ↦ (hOLP.value_ae_bounded t).mono fun _ h ↦ h.1)
    (fun t _ ↦ (hOLP.value_ae_bounded t).mono fun _ h ↦ h.2)
  have hK_nn : 0 ≤ max (rbar + rbar * abar / d_under) (rbar / d_under) :=
    le_max_of_le_right (div_nonneg hOLP.hrbar_pos.le hOLP.hd_under_pos.le)
  exact (hr2.trans (mul_le_mul_of_nonneg_left
    (alg1_depletion_leftover_expectation_le hOLP hn) hK_nn)).trans_eq (by ring)

/-- **Theorem `\ref{Al1}` (Regenerative Regret for Algorithm 1)**: for fixed structural constants
`(m, T, d_under, rbar, abar)`, there exists a uniform constant `C > 0` such that for every
`IsRegenerativeOLP` process and horizon `n ≥ 1`,
`regret P d (alg1KnownDistPolicy pStar) n ≤ C * Real.sqrt n`. -/
theorem thm_Al1_knownDist_regret {m T : ℕ} {d_under rbar abar : ℝ}
    (hd_under : 0 < d_under) (hrbar : 0 < rbar) (habar : 0 < abar) (_hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d_bar lamMin lamDens muDens : ℝ} {Ω : Type u} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ]
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
      (d pStar : EuclideanSpace ℝ (Fin m)),
      IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens →
      ∀ {n : ℕ}, 1 ≤ n → regret P d (alg1KnownDistPolicy pStar) n ≤ C * Real.sqrt n := by
  let C : ℝ := max (rbar + rbar * abar / d_under) (rbar / d_under) *
    ((1 + 2 * (m : ℝ) * abar) * (abar / d_under) +
      (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * (6 * (m : ℝ) * abar * (T : ℝ)))
  have hK_pos : 0 < max (rbar + rbar * abar / d_under) (rbar / d_under) :=
    lt_max_of_lt_right (div_pos hrbar hd_under)
  have hterm1 : 0 < (1 + 2 * (m : ℝ) * abar) * (abar / d_under) :=
    mul_pos (by positivity) (div_pos habar hd_under)
  have hterm2 : 0 ≤ (1 + (1 + 2 * (m : ℝ) * abar) / d_under) * (6 * (m : ℝ) * abar * (T : ℝ)) :=
    by positivity
  refine ⟨C, mul_pos hK_pos (by linarith), fun {d_bar lamMin lamDens muDens Ω} _ {μ} _ P d
    pStar hOLP {n} hn ↦ ?_⟩
  exact thm_Al1_knownDist_regret_explicit hOLP hn

/-- Non-vacuity sanity corollary: on the `Uniform[-1, 1]` regenerative OLP witness, Algorithm 1
achieves `regret P d (alg1KnownDistPolicy pStar) n ≤ 54 * Real.sqrt n` for all `n ≥ 1`. -/
theorem thm_Al1_knownDist_regret_uniform_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 1)
      (d pStar : EuclideanSpace ℝ (Fin 1)),
      IsRegenerativeOLP P d pStar 1 2 1 1 1 (1 / 2) (1 / 2) ∧
      ∀ {n : ℕ}, 1 ≤ n → regret P d (alg1KnownDistPolicy pStar) n ≤ 54 * Real.sqrt n := by
  obtain ⟨Ω, hM, μ, hP, P, d, pStar, hOLP⟩ := exists_isRegenerativeOLP_uniform
  refine ⟨Ω, hM, μ, hP, P, d, pStar, hOLP, fun {n} hn ↦ ?_⟩
  have h := thm_Al1_knownDist_regret_explicit hOLP hn
  norm_num at h
  exact h

end MainRegretTheorem

end Papers.arxiv_2209_08657

end
end
