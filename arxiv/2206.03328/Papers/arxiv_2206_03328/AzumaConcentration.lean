module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v1),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.PoissonRemainder

import PaperLib.Probability.Martingale.Azuma

/-!
# Unrolled Poisson Error Recursion and Coordinatewise Azuma Concentration

Establishes the tail-probability bound function `concTailBound`, the exact Poisson-unrolled error
identity for `fastIter - detIter`, simultaneous discrete Gronwall contraction on `[n₀, n]`, and the
coordinatewise Azuma–Hoeffding concentration bound for the combined martingale-difference and
Markov Poisson noise sum at each horizon `r ≥ n₀ ≥ N`.

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.concTailBound`: high-probability lower bound
  `1 - 2 |ι| ∑_{m=n₀+1}^n exp(-D δ² / β_{n₀}(m))` (`δ ≤ C`) and
  `1 - 2 |ι| ∑_{m=n₀+1}^n exp(-D δ / β_{n₀}(m))` (`δ > C`).
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.fastIter_succ_sub_detIter_succ_eq`: exact unrolled
  Poisson error identity for `x_{m+1} - z_{m+1}`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_fastIter_sub_detIter_le_of_noise_bound`:
  simultaneous discrete Gronwall contraction bound on `[n₀, n]`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.measureReal_norm_noise_sum_gt_le`: single-horizon
  vector-norm Azuma–Hoeffding tail bound for the damped noise sum.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v1`):
  * Section 4.1 (`\label{chandak_th}`, lines 281–300).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section MeasurableHelpers

private lemma stronglyMeasurable_apply_add_aux {Ω ι : Type*} {v : ι → ℝ}
    [MeasureTheory.IsPosWeight v] [MeasurableSpace (WeightedSupFun ι v)]
    [BorelSpace (WeightedSupFun ι v)]
    (mF : MeasurableSpace Ω) (g₁ g₂ : Ω → WeightedSupFun ι v) (ℓ : ι)
    (hg₁ : @Measurable Ω (WeightedSupFun ι v) mF _ g₁)
    (hg₂ : @Measurable Ω (WeightedSupFun ι v) mF _ g₂) :
    @StronglyMeasurable Ω ℝ _ mF (fun ω ↦ g₁ ω ℓ + g₂ ω ℓ) := by
  let _ : MeasurableSpace Ω := mF
  exact (((WeightedSupFun.continuous_apply ℓ).measurable.comp hg₁).add
    ((WeightedSupFun.continuous_apply ℓ).measurable.comp hg₂)).stronglyMeasurable

private lemma sum_apply_eq_aux {α ι : Type*} {v : ι → ℝ}
    (s : Finset α) (g : α → WeightedSupFun ι v) (ℓ : ι) :
    (∑ a ∈ s, g a) ℓ = ∑ a ∈ s, g a ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, WeightedSupFun.coe_add, Finset.sum_insert hat, ih]

end MeasurableHelpers

section AzumaConcentration

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Tail-probability lower bound in Theorems 1 and 2 (`main.tex:234-236, 297-299`):
equals `1 - 2 * |ι| * ∑ m ∈ Icc (n₀ + 1) n, exp(-D * δ ^ 2 / β_{n₀}(m))` when `δ ≤ C`, and
`1 - 2 * |ι| * ∑ m ∈ Icc (n₀ + 1) n, exp(-D * δ / β_{n₀}(m))` when `δ > C`. -/
noncomputable def concTailBound (D C : ℝ) (n₀ n : ℕ) (δ : ℝ) : ℝ :=
  if δ ≤ C then
    1 - 2 * (Fintype.card ι : ℝ) *
      ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m)
  else
    1 - 2 * (Fintype.card ι : ℝ) *
      ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m)

/-- Definitional unfolding of `CoupledMarkovSA.concTailBound`. -/
lemma concTailBound_def (D C : ℝ) (n₀ n : ℕ) (δ : ℝ) :
    sys.concTailBound D C n₀ n δ =
      if δ ≤ C then
        1 - 2 * (Fintype.card ι : ℝ) *
          ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m)
      else
        1 - 2 * (Fintype.card ι : ℝ) *
          ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) := by
  rfl

/-- Sub-threshold (`δ ≤ C`) branch of `CoupledMarkovSA.concTailBound`. -/
@[simp]
lemma concTailBound_of_le {D C : ℝ} {n₀ n : ℕ} {δ : ℝ} (h : δ ≤ C) :
    sys.concTailBound D C n₀ n δ =
      1 - 2 * (Fintype.card ι : ℝ) *
        ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ ^ 2 / sys.polyScale n₀ m) := by
  simp [concTailBound_def, h]

/-- Super-threshold (`C < δ`) branch of `CoupledMarkovSA.concTailBound`. -/
@[simp]
lemma concTailBound_of_gt {D C : ℝ} {n₀ n : ℕ} {δ : ℝ} (h : C < δ) :
    sys.concTailBound D C n₀ n δ =
      1 - 2 * (Fintype.card ι : ℝ) *
        ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / sys.polyScale n₀ m) := by
  simp [concTailBound_def, not_le.mpr h]

/-- At `n = n₀`, the index range `Finset.Icc (n₀ + 1) n₀` is empty so `concTailBound` equals `1`. -/
@[simp]
lemma concTailBound_self (D C : ℝ) (n₀ : ℕ) (δ : ℝ) :
    sys.concTailBound D C n₀ n₀ δ = 1 := by
  simp [concTailBound_def]

private lemma fastIter_succ_sub_detIter_succ_step {n₀ k : ℕ} (hk : n₀ ≤ k) (ω : Ω) :
    sys.fastIter (k + 1) ω - sys.detIter n₀ (k + 1) ω =
      (1 - sys.a k) • (sys.fastIter k ω - sys.detIter n₀ k ω) +
        sys.a k •
          ((∑ i : S, sys.stationary (sys.fastIter k ω) i •
              (sys.F (sys.fastIter k ω) i (sys.slowIter k ω) -
                sys.F (sys.detIter n₀ k ω) i (sys.slowIter k ω))) +
            sys.M (k + 1) ω (sys.fastIter k ω) +
            (sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) -
              ∑ i : S, sys.stationary (sys.fastIter k ω) i •
                sys.F (sys.fastIter k ω) i (sys.slowIter k ω))) := by
  rw [sys.fastIter_succ_eq_one_sub k ω, sys.detIter_succ_eq_one_sub hk ω]
  have hsum_sub :
      (∑ i : S, sys.stationary (sys.fastIter k ω) i •
          (sys.F (sys.fastIter k ω) i (sys.slowIter k ω) -
            sys.F (sys.detIter n₀ k ω) i (sys.slowIter k ω))) =
      (∑ i : S, sys.stationary (sys.fastIter k ω) i •
          sys.F (sys.fastIter k ω) i (sys.slowIter k ω)) -
        ∑ i : S, sys.stationary (sys.fastIter k ω) i •
          sys.F (sys.detIter n₀ k ω) i (sys.slowIter k ω) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [hsum_sub]
  module

private lemma unroll_damped_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (e : ℕ → E) (u : ℕ → E) {n₀ m : ℕ} (hm : n₀ ≤ m)
    (he0 : e n₀ = 0)
    (hstep : ∀ k, n₀ ≤ k → e (k + 1) = (1 - a k) • e k + a k • u k) :
    e (m + 1) = ∑ k ∈ Finset.Icc n₀ m, (saDamping a m (k + 1) * a k) • u k := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [hstep n₀ le_rfl, he0, smul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton,
      saDamping_self_succ, one_mul]
  | succ m hm ih =>
    have hIcc : Finset.Icc n₀ (m + 1) = insert (m + 1) (Finset.Icc n₀ m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc n₀ m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hstep (m + 1) (Nat.le_succ_of_le hm), ih, hIcc, Finset.sum_insert hnot,
      saDamping_self_succ, one_mul, Finset.smul_sum]
    have hcongr :
        ∑ k ∈ Finset.Icc n₀ m, (1 - a (m + 1)) • ((saDamping a m (k + 1) * a k) • u k) =
          ∑ k ∈ Finset.Icc n₀ m, (saDamping a (m + 1) (k + 1) * a k) • u k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 ≤ m + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hk).2
      rw [smul_smul, ← mul_assoc, ← saDamping_succ_left hk1]
    rw [hcongr, add_comm]

/-- Exact algebraic unrolling of `fastIter (m + 1) - detIter n₀ (m + 1)` into the contractive
averaged-drift sum, the combined martingale-difference noise sum `M_{k+1}(x_k) + markovMDS (k + 1)`,
and the Poisson telescoping remainder `poissonRem n₀ m`. -/
theorem fastIter_succ_sub_detIter_succ_eq {n₀ m : ℕ} (hm : n₀ ≤ m) (ω : Ω) :
    sys.fastIter (m + 1) ω - sys.detIter n₀ (m + 1) ω =
      (∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) •
          (∑ i : S, sys.stationary (sys.fastIter k ω) i •
            (sys.F (sys.fastIter k ω) i (sys.slowIter k ω) -
              sys.F (sys.detIter n₀ k ω) i (sys.slowIter k ω)))) +
      (∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) •
          (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω)) +
      sys.poissonRem n₀ m ω := by
  let Δ_drift : ℕ → WeightedSupFun ι v := fun k ↦
    ∑ i : S, sys.stationary (sys.fastIter k ω) i •
      (sys.F (sys.fastIter k ω) i (sys.slowIter k ω) -
        sys.F (sys.detIter n₀ k ω) i (sys.slowIter k ω))
  let Δ_markov : ℕ → WeightedSupFun ι v := fun k ↦
    sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) -
      ∑ i : S, sys.stationary (sys.fastIter k ω) i •
        sys.F (sys.fastIter k ω) i (sys.slowIter k ω)
  have hunroll := unroll_damped_sum sys.a
    (fun k ↦ sys.fastIter k ω - sys.detIter n₀ k ω)
    (fun k ↦ Δ_drift k + sys.M (k + 1) ω (sys.fastIter k ω) + Δ_markov k) hm
    (by simp) (fun k hk ↦ sys.fastIter_succ_sub_detIter_succ_step hk ω)
  rw [hunroll]
  have hsplit :
      (∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) •
          (Δ_drift k + sys.M (k + 1) ω (sys.fastIter k ω) + Δ_markov k)) =
      (∑ k ∈ Finset.Icc n₀ m, (saDamping sys.a m (k + 1) * sys.a k) • Δ_drift k) +
      (∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) • sys.M (k + 1) ω (sys.fastIter k ω)) +
      (∑ k ∈ Finset.Icc n₀ m, (saDamping sys.a m (k + 1) * sys.a k) • Δ_markov k) := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  have hcomb :
      (∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) • sys.M (k + 1) ω (sys.fastIter k ω)) +
      (∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) • sys.markovMDS (k + 1) ω) =
      ∑ k ∈ Finset.Icc n₀ m,
        (saDamping sys.a m (k + 1) * sys.a k) •
          (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω) := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hsplit, sys.sum_markov_noise_eq n₀ m ω]
  dsimp only [Δ_drift]
  rw [← hcomb]
  abel

/-- Simultaneous discrete Gronwall contraction on `[n₀, n]`: if the combined martingale-difference
noise sum plus `poissonRem n₀ r` is bounded in norm by `B_noise ≥ 0` for every `r ∈ Ico n₀ n`, then
`‖fastIter m ω - detIter n₀ m ω‖ ≤ B_noise / (1 - α)` for every `m ∈ Icc n₀ n`. -/
theorem norm_fastIter_sub_detIter_le_of_noise_bound
    {n₀ n : ℕ} (hn₀N : sys.threshold ≤ n₀) (hn₀n : n₀ ≤ n)
    {ω : Ω} {B_noise : ℝ} (hB_nn : 0 ≤ B_noise)
    (hnoise : ∀ r ∈ Finset.Ico n₀ n,
      ‖∑ k ∈ Finset.Icc n₀ r,
          (saDamping sys.a r (k + 1) * sys.a k) •
            (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω)‖ +
        ‖sys.poissonRem n₀ r ω‖ ≤ B_noise) :
    ∀ m ∈ Finset.Icc n₀ n,
      ‖sys.fastIter m ω - sys.detIter n₀ m ω‖ ≤ B_noise / (1 - sys.α) := by
  have h1α : 0 < 1 - sys.α := sub_pos.mpr sys.hα_lt
  set Q : ℝ := B_noise / (1 - sys.α)
  have hQ_nn : 0 ≤ Q := div_nonneg hB_nn h1α.le
  suffices hall : ∀ m, n₀ ≤ m → m ≤ n →
      ∀ j ∈ Finset.Icc n₀ m, ‖sys.fastIter j ω - sys.detIter n₀ j ω‖ ≤ Q from
    hall n hn₀n le_rfl
  intro m hnm hmn
  induction m, hnm using Nat.le_induction with
  | base =>
    intro j hj
    have hj_eq : j = n₀ := by
      have := Finset.mem_Icc.mp hj
      omega
    subst hj_eq
    simpa using hQ_nn
  | succ m hm ih =>
    have ihm := ih (Nat.le_of_succ_le hmn)
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    rcases Nat.of_le_succ hj_mem.2 with hjm | rfl
    · exact ihm j (Finset.mem_Icc.mpr ⟨hj_mem.1, hjm⟩)
    · have hm_mem : m ∈ Finset.Ico n₀ n := Finset.mem_Ico.mpr ⟨hm, hmn⟩
      have ha_le1 : ∀ k ∈ Finset.Ico n₀ (m + 1), sys.a k ≤ 1 := fun k hk ↦
        sys.step_le_one_of_threshold_le (hn₀N.trans (Finset.mem_Ico.mp hk).1)
      let w_m : ℕ → ℝ := fun k ↦ saDamping sys.a m (k + 1) * sys.a k
      let d_avg : ℕ → WeightedSupFun ι v := fun k ↦
        ∑ i : S, sys.stationary (sys.fastIter k ω) i •
          (sys.F (sys.fastIter k ω) i (sys.slowIter k ω) -
            sys.F (sys.detIter n₀ k ω) i (sys.slowIter k ω))
      let S_m : WeightedSupFun ι v := ∑ k ∈ Finset.Icc n₀ m,
        w_m k • (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω)
      have hw_nn : ∀ k ∈ Finset.Icc n₀ m, 0 ≤ w_m k := fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).1
        refine mul_nonneg (saDamping_nonneg fun q hq ↦ ?_) (sys.ha_nn k)
        have := (Finset.mem_Ico.mp hq).1
        exact sys.step_le_one_of_threshold_le (hn₀N.trans (by omega))
      have hdrift_bd : ‖∑ k ∈ Finset.Icc n₀ m, w_m k • d_avg k‖ ≤ sys.α * Q := by
        calc ‖∑ k ∈ Finset.Icc n₀ m, w_m k • d_avg k‖
            ≤ ∑ k ∈ Finset.Icc n₀ m, ‖w_m k • d_avg k‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.Icc n₀ m, w_m k * ‖d_avg k‖ := Finset.sum_congr rfl fun k hk ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn k hk)]
          _ ≤ ∑ k ∈ Finset.Icc n₀ m, w_m k * (sys.α * Q) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                ((sys.hF_contr _ _ _ _).trans (mul_le_mul_of_nonneg_left (ihm k hk) sys.hα_nn))
                (hw_nn k hk)
          _ = (∑ k ∈ Finset.Icc n₀ m, w_m k) * (sys.α * Q) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (sys.α * Q) := mul_le_mul_of_nonneg_right (sum_saDamping_mul_le_one ha_le1)
              (mul_nonneg sys.hα_nn hQ_nn)
          _ = sys.α * Q := one_mul _
      rw [sys.fastIter_succ_sub_detIter_succ_eq hm ω]
      calc ‖(∑ k ∈ Finset.Icc n₀ m, w_m k • d_avg k) + S_m + sys.poissonRem n₀ m ω‖
          ≤ ‖∑ k ∈ Finset.Icc n₀ m, w_m k • d_avg k‖ + (‖S_m‖ + ‖sys.poissonRem n₀ m ω‖) := by
            rw [add_assoc]
            exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ sys.α * Q + B_noise := add_le_add hdrift_bd (hnoise m hm_mem)
        _ = Q := by dsimp only [Q]; field_simp [h1α.ne']; ring

/-- Single-horizon vector-norm Azuma–Hoeffding tail bound for the damped martingale-difference plus
Markov Poisson noise sum over `Finset.Icc n₀ r` (`n₀ ≥ N`, `r ≥ n₀`). -/
theorem measureReal_norm_noise_sum_gt_le
    {R M_V c₂ B_inc γ_poly : ℝ}
    (hR_nn : 0 ≤ R) (hMV : 0 ≤ M_V)
    (hV_bd : ∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
        ‖sys.poissonPotential w x i lam‖ ≤ M_V)
    (hx_all : ∀ᵐ ω ∂sys.μ, ∀ k ≥ sys.threshold, ‖sys.fastIter k ω‖ ≤ R)
    (hc₂_ge : 2 * maxWeight v * M_V ≤ c₂)
    (hB_inc_pos : 0 < B_inc)
    (hB_inc_eq : B_inc = sys.K₀ * (1 + R) + c₂)
    (hγ_pos : 0 < γ_poly)
    (hγ_eq : γ_poly = sys.d₃ * (2 : ℝ) ^ sys.d₁ * (2 : ℝ) ^ max sys.d₁ sys.d₂)
    {n₀ r : ℕ} (hn₀N : sys.threshold ≤ n₀) (hn₀r : n₀ ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    let D : ℝ := 1 / (4 * sys.kappa ^ 2 * B_inc ^ 2 * γ_poly)
    sys.μ.real {ω | δ <
        ‖∑ k ∈ Finset.Icc n₀ r,
          (saDamping sys.a r (k + 1) * sys.a k) •
            (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω)‖} ≤
      2 * (Fintype.card ι : ℝ) *
        Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := by
  intro D
  have hn₀1 : 1 ≤ n₀ := sys.one_le_threshold.trans hn₀N
  set T : ℕ := r + 1 - n₀
  let w_step : ℕ → ℝ := fun j ↦
    if j < T then saDamping sys.a r (n₀ + j + 1) * sys.a (n₀ + j) else 0
  have hw_nn : ∀ j, 0 ≤ w_step j := fun j ↦ by
    dsimp only [w_step]
    split_ifs with hj
    · refine mul_nonneg (saDamping_nonneg fun q hq ↦ ?_) (sys.ha_nn _)
      have hq_mem := Finset.mem_Ico.mp hq
      exact sys.step_le_one_of_threshold_le (hn₀N.trans (by omega))
    · exact le_rfl
  let ℱ_shift : Filtration ℕ mΩ :=
    { seq := fun j ↦ sys.ℱ (n₀ + j)
      mono' := fun _ _ hij ↦ sys.ℱ.mono (Nat.add_le_add_left hij n₀)
      le' := fun j ↦ sys.ℱ.le' (n₀ + j) }
  let d_coord : ι → ℕ → Ω → ℝ := fun ℓ j ω ↦
    sys.M (n₀ + j + 1) ω (sys.fastIter (n₀ + j) ω) ℓ + sys.markovMDS (n₀ + j + 1) ω ℓ
  let X_coord : ι → ℕ → Ω → ℝ := fun ℓ ↦
    martingaleSum (fun j ω ↦ w_step j • d_coord ℓ j ω)
  let S_r : Ω → WeightedSupFun ι v := fun ω ↦
    ∑ k ∈ Finset.Icc n₀ r,
      (saDamping sys.a r (k + 1) * sys.a k) •
        (sys.M (k + 1) ω (sys.fastIter k ω) + sys.markovMDS (k + 1) ω)
  have hS_eq : ∀ ℓ ω, S_r ω ℓ = X_coord ℓ T ω := fun ℓ ω ↦ by
    have hIco : Finset.Icc n₀ r = Finset.Ico n₀ (r + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    dsimp only [S_r, X_coord, d_coord]
    rw [sum_apply_eq_aux, hIco, Finset.sum_Ico_eq_sum_range, martingaleSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjT : j < T := Finset.mem_range.mp hj
    rw [WeightedSupFun.coe_smul, WeightedSupFun.coe_add, smul_eq_mul]
    simp only [w_step, hjT, ↓reduceIte]
  set ε : ℝ := δ / sys.kappa
  have hε_pos : 0 < ε := div_pos hδ sys.kappa_pos
  have hsub_union :
      {ω | δ < ‖S_r ω‖} ⊆
        ⋃ ℓ : ι, ({ω | ε ≤ X_coord ℓ T ω} ∪ {ω | X_coord ℓ T ω ≤ -ε}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le] at hnot
    have habs : ∀ ℓ : ι, |S_r ω ℓ| ≤ ε := fun ℓ ↦ by
      rw [hS_eq ℓ ω]
      exact abs_le.mpr ⟨(hnot ℓ).2.le, (hnot ℓ).1.le⟩
    have hnorm_le : ‖S_r ω‖ ≤ δ := by
      have h1 := norm_le_saKappa_mul_of_abs_le (S_r ω) hε_pos.le habs
      rwa [← sys.kappa_def, mul_div_cancel₀ δ sys.kappa_pos.ne'] at h1
    exact (not_lt_of_ge hnorm_le) hω
  let b : ℕ → ℝ≥0 := fun j ↦ ⟨w_step j * B_inc, mul_nonneg (hw_nn j) hB_inc_pos.le⟩
  set V_sum : ℝ := ∑ j ∈ Finset.range T, (b j : ℝ) ^ 2
  have hV_pos : 0 < V_sum := by
    have hmem : r - n₀ ∈ Finset.range T := by
      simp only [Finset.mem_range, T]
      omega
    have hterm_pos : 0 < (b (r - n₀) : ℝ) ^ 2 := by
      have hj_lt : r - n₀ < T := Finset.mem_range.mp hmem
      have hnr : n₀ + (r - n₀) = r := Nat.add_sub_cancel' hn₀r
      have hw_r : w_step (r - n₀) = sys.a r := by
        simp only [w_step, hj_lt, ↓reduceIte, hnr, saDamping_self_succ, one_mul]
      have har_pos : 0 < sys.a r := sys.step_pos_of_threshold_le (hn₀N.trans hn₀r)
      change 0 < (w_step (r - n₀) * B_inc) ^ 2
      rw [hw_r]
      positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun j ↦ (b j : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) hmem)
  have hV_le : V_sum ≤ B_inc ^ 2 * γ_poly * sys.polyScale n₀ (r + 1) := by
    have ha_lo : ∀ q ∈ Finset.Icc n₀ r, sys.d₁ / (q : ℝ) ≤ sys.a q := fun q hq ↦
      sys.step_lower_of_threshold_le (hn₀N.trans (Finset.mem_Icc.mp hq).1)
    have ha_hi : ∀ q ∈ Finset.Icc n₀ r, sys.a q ≤ sys.d₃ / (q : ℝ) ^ sys.d₂ := fun q hq ↦ by
      have h1 := sys.step_upper_of_threshold_le (hn₀N.trans (Finset.mem_Icc.mp hq).1)
      have hpow : (1 / (q : ℝ)) ^ sys.d₂ = 1 / (q : ℝ) ^ sys.d₂ := by
        rw [Real.div_rpow zero_le_one (Nat.cast_nonneg q), Real.one_rpow]
      rwa [hpow, ← mul_div_assoc, mul_one] at h1
    have ha_le1_Icc : ∀ q ∈ Finset.Icc n₀ r, sys.a q ≤ 1 := fun q hq ↦
      sys.step_le_one_of_threshold_le (hn₀N.trans (Finset.mem_Icc.mp hq).1)
    have hw_poly : ∀ j ∈ Finset.range T, w_step j ≤ γ_poly * sys.polyScale n₀ (r + 1) := by
      intro j hj
      have hjT : j < T := Finset.mem_range.mp hj
      have hkr : n₀ + j ≤ r := by omega
      have hdamp := saDamping_mul_le_saPolyScale sys.hd₁ sys.hd₂_pos sys.hd₂_le sys.hd₃.le
        hn₀1 (Nat.le_add_right n₀ j) hkr ha_lo ha_hi ha_le1_Icc
      have hsucc := saPolyScale_le_mul_succ sys.d₁ sys.d₂ sys.hd₁.le sys.hd₂_pos.le
        hn₀1 (hn₀1.trans hn₀r)
      simp only [w_step, hjT, ↓reduceIte]
      calc saDamping sys.a r (n₀ + j + 1) * sys.a (n₀ + j)
          ≤ (sys.d₃ * (2 : ℝ) ^ sys.d₁) * saPolyScale sys.d₁ sys.d₂ n₀ r := hdamp
        _ ≤ (sys.d₃ * (2 : ℝ) ^ sys.d₁) *
              ((2 : ℝ) ^ max sys.d₁ sys.d₂ * saPolyScale sys.d₁ sys.d₂ n₀ (r + 1)) :=
            mul_le_mul_of_nonneg_left hsucc (by have := sys.hd₃; positivity)
        _ = γ_poly * sys.polyScale n₀ (r + 1) := by
            rw [hγ_eq, sys.polyScale_def]
            ring
    have hsum_w : ∑ j ∈ Finset.range T, w_step j ≤ 1 := by
      have hIco : Finset.Icc n₀ r = Finset.Ico n₀ (r + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have ha_le1 : ∀ k ∈ Finset.Ico n₀ (r + 1), sys.a k ≤ 1 := fun k hk ↦
        sys.step_le_one_of_threshold_le (hn₀N.trans (Finset.mem_Ico.mp hk).1)
      have heq : ∑ j ∈ Finset.range T, w_step j =
          ∑ k ∈ Finset.Icc n₀ r, saDamping sys.a r (k + 1) * sys.a k := by
        rw [hIco, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjT : j < T := Finset.mem_range.mp hj
        simp only [w_step, hjT, ↓reduceIte]
      rw [heq]
      exact sum_saDamping_mul_le_one ha_le1
    have hβ_pos : 0 < sys.polyScale n₀ (r + 1) := sys.polyScale_pos hn₀1 (Nat.succ_pos r)
    calc V_sum
        = ∑ j ∈ Finset.range T, w_step j * (B_inc ^ 2 * w_step j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change (w_step j * B_inc) ^ 2 = w_step j * (B_inc ^ 2 * w_step j)
            ring
      _ ≤ ∑ j ∈ Finset.range T,
            w_step j * (B_inc ^ 2 * (γ_poly * sys.polyScale n₀ (r + 1))) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn j)
            exact mul_le_mul_of_nonneg_left (hw_poly j hj) (sq_nonneg B_inc)
      _ = (∑ j ∈ Finset.range T, w_step j) *
            (B_inc ^ 2 * γ_poly * sys.polyScale n₀ (r + 1)) := by
            rw [← Finset.sum_mul]
            ring
      _ ≤ 1 * (B_inc ^ 2 * γ_poly * sys.polyScale n₀ (r + 1)) :=
            mul_le_mul_of_nonneg_right hsum_w (by positivity)
      _ = B_inc ^ 2 * γ_poly * sys.polyScale n₀ (r + 1) := one_mul _
  have hexp_le :
      Real.exp (-ε ^ 2 / (2 * V_sum)) ≤
        Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := by
    have hβ_pos : 0 < sys.polyScale n₀ (r + 1) := sys.polyScale_pos hn₀1 (Nat.succ_pos r)
    have hkappa_ne : sys.kappa ≠ 0 := sys.kappa_pos.ne'
    have hB_ne : B_inc ≠ 0 := hB_inc_pos.ne'
    have hγ_ne : γ_poly ≠ 0 := hγ_pos.ne'
    have hβ_ne : sys.polyScale n₀ (r + 1) ≠ 0 := hβ_pos.ne'
    refine Real.exp_le_exp.mpr ?_
    have hdiv :
        ε ^ 2 / (2 * (B_inc ^ 2 * γ_poly * sys.polyScale n₀ (r + 1))) ≤
          ε ^ 2 / (2 * V_sum) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
        (mul_le_mul_of_nonneg_left hV_le zero_le_two)
    have hid :
        ε ^ 2 / (2 * (B_inc ^ 2 * γ_poly * sys.polyScale n₀ (r + 1))) =
          (2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1) := by
      dsimp only [ε, D]
      field_simp [hkappa_ne, hB_ne, hγ_ne, hβ_ne]
      ring
    rw [neg_div, neg_mul, neg_div]
    exact neg_le_neg (hid ▸ hdiv)
  have hcoord_tail : ∀ ℓ : ι,
      sys.μ.real ({ω | ε ≤ X_coord ℓ T ω} ∪ {ω | X_coord ℓ T ω ≤ -ε}) ≤
        2 * Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := fun ℓ ↦ by
    let projCLM : WeightedSupFun ι v →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        ((LinearMap.proj ℓ).comp (WeightedSupFun.toFunLinearEquiv ι v).toLinearMap)
    have hx_j : ∀ j, ∀ᵐ ω ∂sys.μ, ‖sys.fastIter (n₀ + j) ω‖ ≤ R := fun j ↦
      hx_all.mono fun ω hω ↦ hω (n₀ + j) (hn₀N.trans (Nat.le_add_right n₀ j))
    have hint_M : ∀ j, Integrable
        (fun ω ↦ sys.M (n₀ + j + 1) ω (sys.fastIter (n₀ + j) ω) ℓ) sys.μ := fun j ↦
      projCLM.integrable_comp
        (sys.integrable_M_comp_of_ae_bound (sys.measurable_fastIter (n₀ + j)) (hx_j j))
    have hd_mds : IsMartingaleDifference (d_coord ℓ) ℱ_shift sys.μ := by
      rw [isMartingaleDifference_iff]
      refine ⟨fun j ↦ stronglyMeasurable_apply_add_aux (sys.ℱ (n₀ + j + 1))
          (fun ω ↦ sys.M (n₀ + j + 1) ω (sys.fastIter (n₀ + j) ω))
          (sys.markovMDS (n₀ + j + 1)) ℓ
          (sys.measurable_M_comp (Nat.le_succ (n₀ + j)) (sys.measurable_fastIter (n₀ + j)))
          (sys.measurable_markovMDS (n₀ + j + 1)),
        fun j ↦ (hint_M j).add (sys.integrable_and_condExp_markovMDS_succ_apply hMV hV_bd
          (hn₀1.trans (Nat.le_add_right n₀ j)) (hx_j j) ℓ).1, fun j ↦ ?_⟩
      obtain ⟨hint_mds, hce_mds⟩ := sys.integrable_and_condExp_markovMDS_succ_apply hMV hV_bd
        (hn₀1.trans (Nat.le_add_right n₀ j)) (hx_j j) ℓ
      have hce_M := sys.condExp_M_comp_apply_ae_eq_zero hR_nn
        (sys.measurable_fastIter (n₀ + j)) (hx_j j) ℓ
      change sys.μ[(fun ω ↦ sys.M (n₀ + j + 1) ω (sys.fastIter (n₀ + j) ω) ℓ) +
          (fun ω ↦ sys.markovMDS (n₀ + j + 1) ω ℓ) | sys.ℱ (n₀ + j)] =ᵐ[sys.μ] 0
      filter_upwards [condExp_add (hint_M j) hint_mds (sys.ℱ (n₀ + j)), hce_M, hce_mds] with
        ω hadd h1 h2
      simp only [Pi.zero_apply] at h1 h2 ⊢
      rw [hadd, Pi.add_apply, h1, h2, add_zero]
    have hX_mart : Martingale (X_coord ℓ) ℱ_shift sys.μ :=
      (hd_mds.smul_deterministic w_step).martingale_martingaleSum
    have hinc_bd : ∀ j < T, ∀ᵐ ω ∂sys.μ,
        |X_coord ℓ (j + 1) ω - X_coord ℓ j ω| ≤ (b j : ℝ) := by
      intro j _
      filter_upwards [hx_all, sys.ae_forall_abs_M_le (n₀ + j + 1) ℓ] with ω hx_ω hM_ω
      have hx_le : ‖sys.fastIter (n₀ + j) ω‖ ≤ R :=
        hx_ω (n₀ + j) (hn₀N.trans (Nat.le_add_right n₀ j))
      have hx_mem : sys.fastIter (n₀ + j) ω ∈ Metric.closedBall (0 : WeightedSupFun ι v) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_le
      have hM_le : |sys.M (n₀ + j + 1) ω (sys.fastIter (n₀ + j) ω) ℓ| ≤ sys.K₀ * (1 + R) :=
        (hM_ω _).trans (mul_le_mul_of_nonneg_left (by linarith) sys.hK₀)
      have hmds_le : |sys.markovMDS (n₀ + j + 1) ω ℓ| ≤ c₂ :=
        (sys.abs_markovMDS_succ_apply_le hMV hV_bd
          (hn₀1.trans (Nat.le_add_right n₀ j)) ω hx_mem ℓ).trans hc₂_ge
      have hd_le : |d_coord ℓ j ω| ≤ B_inc := by
        rw [hB_inc_eq]
        exact (abs_add_le _ _).trans (add_le_add hM_le hmds_le)
      have hdiff : X_coord ℓ (j + 1) ω - X_coord ℓ j ω = w_step j * d_coord ℓ j ω := by
        dsimp only [X_coord]
        rw [martingaleSum_succ, add_sub_cancel_left, smul_eq_mul]
      rw [hdiff, abs_mul, abs_of_nonneg (hw_nn j)]
      exact mul_le_mul_of_nonneg_left hd_le (hw_nn j)
    have hup : sys.μ.real {ω | ε ≤ X_coord ℓ T ω} ≤ Real.exp (-ε ^ 2 / (2 * V_sum)) := by
      simpa only [X_coord, martingaleSum_zero, sub_zero] using
        hX_mart.supermartingale.measureReal_sub_ge_le_exp T hinc_bd hε_pos.le
    have hlo : sys.μ.real {ω | X_coord ℓ T ω ≤ -ε} ≤ Real.exp (-ε ^ 2 / (2 * V_sum)) := by
      simpa only [X_coord, martingaleSum_zero, sub_zero] using
        hX_mart.submartingale.measureReal_sub_le_neg_le_exp T hinc_bd hε_pos.le
    calc sys.μ.real ({ω | ε ≤ X_coord ℓ T ω} ∪ {ω | X_coord ℓ T ω ≤ -ε})
        ≤ sys.μ.real {ω | ε ≤ X_coord ℓ T ω} + sys.μ.real {ω | X_coord ℓ T ω ≤ -ε} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) +
            Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) :=
          add_le_add (hup.trans hexp_le) (hlo.trans hexp_le)
      _ = 2 * Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := by ring
  calc sys.μ.real {ω | δ < ‖S_r ω‖}
      ≤ sys.μ.real (⋃ ℓ : ι, ({ω | ε ≤ X_coord ℓ T ω} ∪ {ω | X_coord ℓ T ω ≤ -ε})) :=
        measureReal_mono hsub_union
    _ ≤ ∑ ℓ : ι, sys.μ.real ({ω | ε ≤ X_coord ℓ T ω} ∪ {ω | X_coord ℓ T ω ≤ -ε}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ℓ : ι, 2 * Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hcoord_tail ℓ
    _ = 2 * (Fintype.card ι : ℝ) *
          Real.exp (-(2 * D) * δ ^ 2 / sys.polyScale n₀ (r + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end AzumaConcentration

end CoupledMarkovSA

end Papers.arxiv_2206_03328
