module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Papers.arxiv_2210_09206.ForwardTraining.Core

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Generalization Bound for Non-Finite Policy Classes

Formalization of Appendix A from `arXiv:2210.09206v1`: canonical uniform $L^\infty$
covering-number and
growth-function API (`ProbabilityTheory.uniformLinfCoveringNumber`, `ProbabilityTheory.evalSet`),
constant-sample-size forward training measure `forwardConstTrainMeasure`, `IsConstForwardERM`, a
compiling counterexample `thm_emp_bern_nonfinite_unnormalized_counterexample` to the unnormalized
covering hypothesis in `main.tex:588`, the repaired covering-number generalization bound
`forward_nonfinite_generalization_bound`, and a concrete non-Dirac infinite-policy-class
(`PiSet.Infinite`) instantiation witness.

## Main declarations

- `Papers.arxiv_2210_09206.forwardConstTrainMeasure`, `forwardConstTrainMeasure_def`,
  `IsConstForwardERM`, `isConstForwardERM_iff`,
  `thm_emp_bern_nonfinite_unnormalized_counterexample`,
  `forward_nonfinite_generalization_bound`,
  `exists_infinite_policyClass_constForwardERM_witness`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Appendix A (, Growth function Definition, `main.tex:579–584`):
  modeled via canonical `ProbabilityTheory.uniformLinfCoveringNumber` and
  `ProbabilityTheory.evalSet` from `PaperLib.Probability.EmpiricalProcess.PseudoDimension`.
- Appendix A (, , `main.tex:586–602`):
  `forwardConstTrainMeasure`, `IsConstForwardERM`,
  `thm_emp_bern_nonfinite_unnormalized_counterexample`, `forward_nonfinite_generalization_bound`,
  `exists_infinite_policyClass_constForwardERM_witness`.

## Formalization Notes

- **Appendix A, Lemma  (`main.tex:586–602`)**:
  `main.tex:588` defines $\mathcal{M}(n) \coloneqq 10 \mathcal{N}_\infty(1/n, \Pi, 2n)$ directly on
  the unnormalized policy class $\Pi$ rather than the $[0, 1]$-normalized loss class
  $\mathcal{L} = \{x \mapsto \|\pi_\star(x) - \pi(x)\| / (2 \mathfrak{B}_u) : \pi \in \Pi\}$
  (which is ill-typed against `main.tex:579–584` when $d_u > 1$, and false even for scalar
  $\mathcal{U} \subseteq \mathbb{R}$ when $0 < \mathfrak{B}_u \le 1/(2n)$, where every pair in
  $\Pi$ differs by at most $1/n$ and $\mathcal{N}_\infty(1/n, \Pi, 2n) = 1$; see
  `thm_emp_bern_nonfinite_unnormalized_counterexample`). Moreover, `main.tex:588` omits
  $0 < \mathfrak{B}_u$ and cites finite-class `Assumption \ref{ass:policy}` and `\ref{forward}`
  (growing $n_t$, probability $1 - \delta$), whereas the proof (`main.tex:596–602`) applies Maurer
  and Pontil (Theorem 6) at constant sample size $n$ per stage with union-bound probability
  $1 - T\delta$. `forward_nonfinite_generalization_bound` proves the repaired bound for
  `0 < Bu` on the normalized $[0, 1]$ loss class under `IsConstForwardERM`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section NonFiniteGeneralization

private lemma exists_finset_cover_of_coveringNumber_le {m Ncov : ℕ} {ε : ℝ≥0}
    {A : Set (Fin m → ℝ)} (hcov : Metric.coveringNumber ε A ≤ (Ncov : ℕ∞)) :
    ∃ A₀ : Finset (Fin m → ℝ),
      (∀ b ∈ A₀, b ∈ A) ∧ A₀.card ≤ Ncov ∧ ∀ a ∈ A, ∃ b ∈ A₀, ∀ i, |a i - b i| ≤ (ε : ℝ) := by
  have hlt : Metric.coveringNumber ε A < ((Ncov + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hcov (by exact_mod_cast Nat.lt_succ_self Ncov)
  rw [Metric.coveringNumber] at hlt
  have hex : ∃ (S : Set (Fin m → ℝ)), S ⊆ A ∧
      Metric.IsCover ε A S ∧ S.encard < ((Ncov + 1 : ℕ) : ℕ∞) := by
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (le_iInf fun S ↦ le_iInf fun hSA ↦ le_iInf fun hSc ↦ hnot S hSA hSc) hlt
  obtain ⟨S, hSA, hSc, hScard_lt⟩ := hex
  have hScard_le : S.encard ≤ (Ncov : ℕ∞) := Order.le_of_lt_add_one hScard_lt
  have hSfin : S.Finite := Set.finite_of_encard_le_coe hScard_le
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hSc
  refine ⟨hSfin.toFinset, fun b hb ↦ hSA (hSfin.mem_toFinset.mp hb), ?_, fun a ha ↦ ?_⟩
  · have hEq : S.encard = (hSfin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hSfin.coe_toFinset]
    rw [hEq] at hScard_le; exact_mod_cast hScard_le
  · obtain ⟨b, hbS, hball⟩ := Set.mem_iUnion₂.mp (hSc ha)
    rw [Metric.mem_closedBall, dist_pi_le_iff ε.coe_nonneg] at hball
    exact ⟨b, hSfin.mem_toFinset.mpr hbS, fun i ↦ by simpa [Real.dist_eq] using hball i⟩

private def swapSamples {X : Type*} {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → X) × (Fin n → X)) : (Fin n → X) × (Fin n → X) :=
  (fun i ↦ if σ i then p.2 i else p.1 i, fun i ↦ if σ i then p.1 i else p.2 i)

private def swapBadEvent {X : Type*} {n : ℕ} (g : (Fin n → X) → X → ℝ) (S : Set (Fin n → X))
    (ε : ℝ) : Set ((Fin n → X) × (Fin n → X)) :=
  {p | p.1 ∈ S ∧ ε / 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, g p.1 (p.2 i)}

private lemma measurePreserving_swapSamples {X : Type*} [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D] {n : ℕ} (σ : Fin n → Bool) :
    MeasurePreserving (swapSamples σ)
      ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D))
      ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ D)) := by
  let τFun : Fin n ⊕ Fin n → Fin n ⊕ Fin n
    | .inl i => if σ i then .inr i else .inl i
    | .inr i => if σ i then .inl i else .inr i
  have hτ_inv : Function.Involutive τFun := by
    rintro (i | i) <;> dsimp [τFun] <;> cases h : σ i <;> simp [h]
  let τ : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := hτ_inv.toPerm τFun
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X)
  have he1 := measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ D)
  have he2 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n ↦ D)
  have hτmp := measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ D) τ
  have hcomp : (⇑e ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ X) τ) ∘ ⇑e.symm) =
      swapSamples σ := by
    funext ⟨x, y⟩; ext i
    · change (Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X)
        (Equiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ X) τ
          ((Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X)).symm (x, y)))).1 i =
        if σ i then y i else x i
      cases h : σ i
      · have hτ : τ (.inl i) = .inl i := by simp [τ, τFun, h]
        have hτ' : τ.symm (.inl i) = .inl i := by rw [Equiv.symm_apply_eq]; exact hτ.symm
        simp [Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, hτ']
      · have hτ : τ (.inr i) = .inl i := by simp [τ, τFun, h]
        have hτ' : τ.symm (.inl i) = .inr i := by rw [Equiv.symm_apply_eq]; exact hτ.symm
        simp [Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, hτ']
    · change (Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X)
        (Equiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ X) τ
          ((Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X)).symm (x, y)))).2 i =
        if σ i then x i else y i
      cases h : σ i
      · have hτ : τ (.inr i) = .inr i := by simp [τ, τFun, h]
        have hτ' : τ.symm (.inr i) = .inr i := by rw [Equiv.symm_apply_eq]; exact hτ.symm
        simp [Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, hτ']
      · have hτ : τ (.inl i) = .inr i := by simp [τ, τFun, h]
        have hτ' : τ.symm (.inr i) = .inl i := by rw [Equiv.symm_apply_eq]; exact hτ.symm
        simp [Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, hτ']
  rw [← hcomp]; exact (he1.comp hτmp).comp he2

private lemma ncard_bool_fun_fixed_subset {n : ℕ} (K : Finset (Fin n)) (v : Fin n → Bool) :
    {σ : Fin n → Bool | ∀ i ∈ K, σ i = v i}.ncard = 2 ^ (n - K.card) := by
  let e : {σ : Fin n → Bool // ∀ i ∈ K, σ i = v i} ≃ ({i : Fin n // i ∉ K} → Bool) :=
    { toFun := fun σ j ↦ σ.1 j.1
      invFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ K then v i else g ⟨i, hi⟩, fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ K <;> simp [hi, hσ]
      right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  change Nat.card {σ : Fin n → Bool // ∀ i ∈ K, σ i = v i} = 2 ^ (n - K.card)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma chebyshev_zero_one_tail {X : Type*} [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D]
    {n : ℕ} (hn : 1 ≤ n) {h : X → ℝ} (hh_meas : Measurable h)
    (hh_mem : ∀ x, 0 ≤ h x ∧ h x ≤ 1) {ε : ℝ} (hε0 : 0 < ε)
    (hmean : ε < ∫ x, h x ∂D) (h4 : 4 / ((n : ℝ) * ε) ≤ 1 / 2) :
    (1 / 2 : ℝ≥0∞) ≤
      (Measure.pi fun _ : Fin n ↦ D)
        {ys : Fin n → X | ε / 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (ys i)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  let μpi : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ D
  let μ : ℝ := ∫ x, h x ∂D
  have hμ_pos : 0 < μ := lt_trans hε0 hmean
  have hh_L2 : MemLp h 2 D := MemLp.of_bound hh_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hh_mem x).1]; exact (hh_mem x).2)
  have hvar_h : variance h D ≤ μ :=
    (variance_le_expectation_sq (μ := D) hh_meas.aestronglyMeasurable).trans
      (integral_mono hh_L2.integrable_sq (hh_L2.integrable one_le_two) fun x ↦ by
        have hx := hh_mem x; change (h x) ^ 2 ≤ h x; rw [sq]; nlinarith [hx.1, hx.2])
  let avg : (Fin n → X) → ℝ := fun ys ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h (ys i)
  have havg_L2 : MemLp avg 2 μpi := by
    have havg_eq : avg =
        ((n : ℝ)⁻¹ : ℝ) • fun ys : Fin n → X ↦ ∑ i : Fin n, (h ∘ Function.eval i) ys := by
      funext ys; simp [avg]
    rw [havg_eq]
    exact (memLp_finsetSum Finset.univ fun i _ ↦
      hh_L2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ D) i)).const_smul
      ((n : ℝ)⁻¹ : ℝ)
  have havg_mean : ∫ ys, avg ys ∂μpi = μ := by
    dsimp only [avg]
    have hsum_int :
        ∫ ys, (∑ i : Fin n, h (ys i)) ∂μpi = ∑ i : Fin n, ∫ ys, h (ys i) ∂μpi :=
      integral_finsetSum Finset.univ fun i _ ↦
        (hh_L2.comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin n ↦ D) i)).integrable one_le_two
    rw [integral_const_mul, hsum_int]
    have heach : ∀ i : Fin n, ∫ ys, h (ys i) ∂μpi = μ := fun i ↦ by
      have hmap := (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq
      calc ∫ ys, h (ys i) ∂μpi
          = ∫ x, h x ∂Measure.map (Function.eval i) μpi :=
            (integral_map (measurable_pi_apply i).aemeasurable hh_meas.aestronglyMeasurable).symm
        _ = μ := by rw [show μpi = Measure.pi (fun _ : Fin n ↦ D) from rfl, hmap]
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have havg_var : variance avg μpi ≤ μ / (n : ℝ) := by
    have hsc : avg = fun ys ↦
        (n : ℝ)⁻¹ * (∑ i : Fin n, fun ys' : Fin n → X ↦ h (ys' i)) ys := by
      funext ys; simp [avg, Finset.sum_apply]
    rw [hsc, variance_const_mul, variance_sum_pi (μ := fun _ : Fin n ↦ D) (fun _ ↦ hh_L2),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * variance h D) = variance h D / (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ μ / (n : ℝ) := div_le_div_of_nonneg_right hvar_h hn_pos.le
  let Good : Set (Fin n → X) := {ys | ε / 2 ≤ avg ys}
  have hGood_meas : MeasurableSet Good := measurableSet_le measurable_const
    ((Finset.measurable_sum Finset.univ fun i _ ↦ hh_meas.comp (measurable_pi_apply i)).const_mul _)
  have hsub : Goodᶜ ⊆ {ys | μ / 2 ≤ |avg ys - ∫ z, avg z ∂μpi|} := fun ys hys ↦ by
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hys
    simp only [Set.mem_ofPred_eq, havg_mean]
    rw [abs_of_neg (by linarith)]; linarith
  have hcompl_le : μpi Goodᶜ ≤ ENNReal.ofReal (1 / 2) := calc
    μpi Goodᶜ ≤ μpi {ys | μ / 2 ≤ |avg ys - ∫ z, avg z ∂μpi|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (variance avg μpi / (μ / 2) ^ 2) :=
        meas_ge_le_variance_div_sq havg_L2 (half_pos hμ_pos)
    _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal <| le_trans (by calc
        variance avg μpi / (μ / 2) ^ 2 ≤ (μ / (n : ℝ)) / (μ / 2) ^ 2 :=
          div_le_div_of_nonneg_right havg_var (by positivity)
        _ = 4 / ((n : ℝ) * μ) := by field_simp [hn_pos.ne', hμ_pos.ne']; ring
        _ ≤ 4 / ((n : ℝ) * ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hmean.le hn_pos.le)) h4
  have hadd := measure_add_measure_compl hGood_meas (μ := μpi)
  rw [measure_univ] at hadd
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hcompl_le
  by_contra hlt; push Not at hlt
  have hlt1 := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hlt hcompl_le
  rw [hadd, ENNReal.add_halves 1] at hlt1
  exact lt_irrefl 1 hlt1

private lemma exp_two_lt_ten : Real.exp 2 < 10 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]

private def swapFirstIdx (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨i.1, by omega⟩

private def swapSecondIdx (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨n + i.1, by omega⟩

private def swapMerge {X : Type*} {n : ℕ} (x y : Fin n → X) (j : Fin (2 * n)) : X :=
  if h : j.1 < n then x ⟨j.1, h⟩ else y ⟨j.1 - n, by omega⟩

private noncomputable def swapTarget (n : ℕ) (b : Fin (2 * n) → ℝ) (i : Fin n) : Bool := by
  classical
  exact decide (1 / (n : ℝ) < b (swapFirstIdx n i))

private noncomputable def swapKof (n : ℕ) (b : Fin (2 * n) → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    1 / (n : ℝ) < max (b (swapFirstIdx n i)) (b (swapSecondIdx n i))

private lemma swapMerge_first {X : Type*} {n : ℕ} (x y : Fin n → X) (i : Fin n) :
    swapMerge x y (swapFirstIdx n i) = x i := by
  dsimp only [swapMerge, swapFirstIdx]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

private lemma swapMerge_second {X : Type*} {n : ℕ} (x y : Fin n → X) (i : Fin n) :
    swapMerge x y (swapSecondIdx n i) = y i := by
  dsimp only [swapMerge, swapSecondIdx]
  split_ifs with h
  · omega
  · congr 1; ext; dsimp; omega

private lemma swap_cover_element_props {X : Type*} {n : ℕ} {x y : Fin n → X}
    {g : (Fin n → X) → X → ℝ} (hg_zero : ∀ ys (i : Fin n), g ys (ys i) = 0)
    {ε : ℝ} (σ : Fin n → Bool)
    (hWσ : ε / 2 ≤ (n : ℝ)⁻¹ *
      ∑ i : Fin n, g (swapSamples σ (x, y)).1 ((swapSamples σ (x, y)).2 i))
    {b : Fin (2 * n) → ℝ} (hb_mem01 : ∀ j : Fin (2 * n), 0 ≤ b j ∧ b j ≤ 1)
    (hn_pos : 0 < (n : ℝ))
    (hbd : ∀ j : Fin (2 * n), |g (swapSamples σ (x, y)).1 (swapMerge x y j) - b j| ≤ 1 / (n : ℝ)) :
    (n : ℝ) * ε / 2 - 2 ≤ ((swapKof n b).card : ℝ) ∧
      ∀ i ∈ swapKof n b, σ i = swapTarget n b i := by
  classical
  let Kof := swapKof n b
  let z := (swapSamples σ (x, y)).1
  let z' := (swapSamples σ (x, y)).2
  have hfirst_val : ∀ i : Fin n,
      swapMerge x y (if σ i then swapSecondIdx n i else swapFirstIdx n i) = z i := fun i ↦ by
    cases h : σ i <;> simp [z, swapSamples, h, swapMerge_first, swapMerge_second]
  have hsecond_val : ∀ i : Fin n,
      swapMerge x y (if σ i then swapFirstIdx n i else swapSecondIdx n i) = z' i := fun i ↦ by
    cases h : σ i <;> simp [z', swapSamples, h, swapMerge_first, swapMerge_second]
  have hb_first_le : ∀ i : Fin n,
      b (if σ i then swapSecondIdx n i else swapFirstIdx n i) ≤ 1 / (n : ℝ) := fun i ↦ by
    have h1 := hbd (if σ i then swapSecondIdx n i else swapFirstIdx n i)
    rw [hfirst_val i, show (swapSamples σ (x, y)).1 = z from rfl, hg_zero z i,
      zero_sub, abs_neg, abs_of_nonneg (hb_mem01 _).1] at h1
    exact h1
  have hsum_b_ge : (n : ℝ) * (ε / 2 - 1 / (n : ℝ)) ≤
      ∑ i : Fin n, b (if σ i then swapFirstIdx n i else swapSecondIdx n i) := by
    have hsum_f : (n : ℝ) * (ε / 2) ≤ ∑ i : Fin n, g z (z' i) := by
      have hmul := mul_le_mul_of_nonneg_left hWσ hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    have hdiff_sum : ∑ i : Fin n, (g z (z' i) - 1 / (n : ℝ)) ≤
        ∑ i : Fin n, b (if σ i then swapFirstIdx n i else swapSecondIdx n i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := hbd (if σ i then swapFirstIdx n i else swapSecondIdx n i)
      rw [hsecond_val i] at h1; linarith [(abs_le.mp h1).2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hdiff_sum
    linarith
  have hsum_b_le : ∑ i : Fin n, b (if σ i then swapFirstIdx n i else swapSecondIdx n i) ≤
      (Kof.card : ℝ) + 1 := by
    have hpt : ∀ i : Fin n, b (if σ i then swapFirstIdx n i else swapSecondIdx n i) ≤
        if i ∈ Kof then (1 : ℝ) else 1 / (n : ℝ) := fun i ↦ by
      by_cases hi : i ∈ Kof
      · simp only [hi, ↓reduceIte]; exact (hb_mem01 _).2
      · simp only [hi, ↓reduceIte]
        have hle : max (b (swapFirstIdx n i)) (b (swapSecondIdx n i)) ≤ 1 / (n : ℝ) := by
          simpa [Kof, swapKof] using hi
        cases σ i
        · exact (le_max_right _ _).trans hle
        · exact (le_max_left _ _).trans hle
    have hfil_eq : Finset.univ.filter (fun i : Fin n ↦ i ∈ Kof) = Kof := by ext i; simp
    calc ∑ i : Fin n, b (if σ i then swapFirstIdx n i else swapSecondIdx n i)
        ≤ ∑ i : Fin n, (if i ∈ Kof then (1 : ℝ) else 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (Kof.card : ℝ) * 1 + ((Finset.univ.filter (· ∉ Kof)).card : ℝ) * (1 / (n : ℝ)) := by
          rw [Finset.sum_ite, hfil_eq, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (Kof.card : ℝ) + (n : ℝ) * (1 / (n : ℝ)) := by
          rw [mul_one]; gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      _ = (Kof.card : ℝ) + 1 := by rw [mul_one_div_cancel hn_pos.ne']
  have hKb_ge : (n : ℝ) * ε / 2 - 2 ≤ (Kof.card : ℝ) := by
    have h1 : (n : ℝ) * (ε / 2 - 1 / (n : ℝ)) = (n : ℝ) * ε / 2 - 1 := by field_simp [hn_pos.ne']
    linarith
  refine ⟨hKb_ge, fun i hi ↦ ?_⟩
  have hmax_gt : 1 / (n : ℝ) < max (b (swapFirstIdx n i)) (b (swapSecondIdx n i)) := by
    simpa [Kof, swapKof] using hi
  by_cases h1 : 1 / (n : ℝ) < b (swapFirstIdx n i)
  · have ht : swapTarget n b i = true := by simp only [swapTarget, h1, decide_true]
    rw [ht]; by_contra hσf
    have hbad := hb_first_le i
    simp only [Bool.eq_false_iff.mpr hσf, Bool.false_eq_true, ↓reduceIte] at hbad; linarith
  · have hf : swapTarget n b i = false := by simp only [swapTarget, h1, decide_false]
    rw [hf]; have h2 := (lt_max_iff.mp hmax_gt).resolve_left h1
    by_contra hσt
    have hσ_eq : σ i = true := by cases hσv : σ i <;> [exact absurd hσv hσt; rfl]
    have hbad := hb_first_le i
    simp only [hσ_eq, ↓reduceIte] at hbad; linarith

private lemma swap_cover_card_bound {n Ncov : ℕ} {δ ε : ℝ}
    (hNcov : 1 ≤ Ncov) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε_ge : 15 * Real.log (10 * (Ncov : ℝ) / δ) ≤ (n : ℝ) * ε)
    {k : ℕ} (hk_le_n : k ≤ n) (hk_ge : (n : ℝ) * ε / 2 - 2 ≤ (k : ℝ)) :
    ((2 : ℝ) ^ (n - k) : ℝ) / (2 : ℝ) ^ n ≤ 4 * (δ / (10 * (Ncov : ℝ))) := by
  let M : ℝ := 10 * (Ncov : ℝ)
  have hratio : ((2 : ℝ) ^ (n - k) : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ k := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le_n]
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div, one_div_pow, inv_eq_one_div]
  rw [hratio]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [show (1 / 2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2)) by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div_pow, inv_eq_one_div]]
  have hexp_le : Real.exp (-((k : ℝ) * Real.log 2)) ≤
      4 * Real.exp (-(Real.log 2 / 2 * ((n : ℝ) * ε))) := by
    have h4_eq : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]; norm_num
    rw [h4_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hdecay : Real.exp (-(Real.log 2 / 2 * ((n : ℝ) * ε))) ≤ δ / M := by
    have harg : Real.log (M / δ) ≤ Real.log 2 / 2 * ((n : ℝ) * ε) := by
      have hNcov1 : (1 : ℝ) ≤ (Ncov : ℝ) := by exact_mod_cast hNcov
      have h1 : 1 < M / δ := by rw [lt_div_iff₀ hδ0]; dsimp only [M]; nlinarith
      have h2 : 0 ≤ Real.log (M / δ) := (Real.log_pos h1).le
      have h3 : (1 / 4 : ℝ) * (15 * Real.log (M / δ)) ≤ Real.log 2 / 2 * ((n : ℝ) * ε) := by
        nlinarith
      linarith
    calc Real.exp (-(Real.log 2 / 2 * ((n : ℝ) * ε))) ≤ Real.exp (-Real.log (M / δ)) := by gcongr
      _ = δ / M := by rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0), inv_div]
  exact hexp_le.trans (mul_le_mul_of_nonneg_left hdecay (by norm_num))

private lemma ncard_biUnion_finset_le {α β : Type*} (T : Finset α) (S : α → Set β) :
    (⋃ a ∈ T, S a).ncard ≤ ∑ a ∈ T, (S a).ncard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_subset_biUnion_bool_pow {α : Type*} {n : ℕ}
    (T : Finset α) (K : α → Finset (Fin n)) (v : α → Fin n → Bool)
    {E : Set (Fin n → Bool)}
    (hsub : E ⊆ ⋃ a ∈ T, {σ : Fin n → Bool | ∀ i ∈ K a, σ i = v a i})
    {B : ℝ} (hB : ∀ a ∈ T, ((2 : ℝ) ^ (n - (K a).card) : ℝ) / (2 : ℝ) ^ n ≤ B) :
    (E.ncard : ℝ) / (2 : ℝ) ^ n ≤ (T.card : ℝ) * B := by
  have hncard_le : E.ncard ≤ ∑ a ∈ T, {σ : Fin n → Bool | ∀ i ∈ K a, σ i = v a i}.ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_biUnion_finset_le T fun a ↦ {σ : Fin n → Bool | ∀ i ∈ K a, σ i = v a i})
  calc (E.ncard : ℝ) / (2 : ℝ) ^ n
      ≤ (∑ a ∈ T, ({σ : Fin n → Bool | ∀ i ∈ K a, σ i = v a i}.ncard : ℝ)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hncard_le) (by positivity)
    _ = ∑ a ∈ T, ({σ : Fin n → Bool | ∀ i ∈ K a, σ i = v a i}.ncard : ℝ) / (2 : ℝ) ^ n :=
          Finset.sum_div _ _ _
    _ ≤ ∑ _a ∈ T, B := Finset.sum_le_sum fun a ha ↦ by
          rw [ncard_bool_fun_fixed_subset (K a) (v a), Nat.cast_pow, Nat.cast_ofNat]
          exact hB a ha
    _ = (T.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma pointwise_covering_swap_subset {X : Type*} {𝒢 : Set (X → ℝ)}
    (h𝒢_mem : ∀ h ∈ 𝒢, ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) {g : (Fin n → X) → X → ℝ}
    (hg_mem : ∀ ys, g ys ∈ 𝒢) (hg_zero : ∀ ys (i : Fin n), g ys (ys i) = 0)
    {ε : ℝ} {S : Set (Fin n → X)} {x y : Fin n → X}
    {A₀ : Finset (Fin (2 * n) → ℝ)}
    (hA₀_sub : ∀ b ∈ A₀, b ∈ (fun f (j : Fin (2 * n)) ↦ f (swapMerge x y j)) '' 𝒢)
    (hA₀_cov : ∀ a ∈ (fun f (j : Fin (2 * n)) ↦ f (swapMerge x y j)) '' 𝒢,
      ∃ b ∈ A₀, ∀ j, |a j - b j| ≤ 1 / (n : ℝ))
    (A₀_big : Finset (Fin (2 * n) → ℝ))
    (hA₀_big_eq : ∀ b, b ∈ A₀_big ↔ b ∈ A₀ ∧ (n : ℝ) * ε / 2 - 2 ≤ ((swapKof n b).card : ℝ)) :
    {σ : Fin n → Bool | swapSamples σ (x, y) ∈ swapBadEvent g S ε} ⊆
      ⋃ b ∈ A₀_big, {σ : Fin n → Bool | ∀ i ∈ swapKof n b, σ i = swapTarget n b i} := by
  intro σ hσ
  obtain ⟨b, hbA₀, hbd⟩ := hA₀_cov _ ⟨g (swapSamples σ (x, y)).1, hg_mem _, rfl⟩
  have hb_mem01 : ∀ j : Fin (2 * n), 0 ≤ b j ∧ b j ≤ 1 := by
    obtain ⟨h, hh𝒢, rfl⟩ := hA₀_sub b hbA₀
    exact fun j ↦ h𝒢_mem h hh𝒢 (swapMerge x y j)
  have hprops := swap_cover_element_props hg_zero σ hσ.2 hb_mem01 hn_pos hbd
  exact Set.mem_iUnion₂.mpr ⟨b, (hA₀_big_eq b).mpr ⟨hbA₀, hprops.1⟩, hprops.2⟩

private lemma exists_filtered_swap_cover {X : Type*} {𝒢 : Set (X → ℝ)}
    (h𝒢_mem : ∀ h ∈ 𝒢, ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    {n Ncov : ℕ} (hn_pos : 0 < (n : ℝ))
    (hgrowth :
      ProbabilityTheory.uniformLinfCoveringNumber ((n : ℝ≥0)⁻¹) 𝒢 (2 * n) ≤ (Ncov : ℕ∞))
    {g : (Fin n → X) → X → ℝ} (hg_mem : ∀ ys, g ys ∈ 𝒢)
    (hg_zero : ∀ ys (i : Fin n), g ys (ys i) = 0)
    (ε : ℝ) (S : Set (Fin n → X)) (x y : Fin n → X) :
    ∃ A₀_big : Finset (Fin (2 * n) → ℝ),
      A₀_big.card ≤ Ncov ∧
      (∀ b ∈ A₀_big, (n : ℝ) * ε / 2 - 2 ≤ ((swapKof n b).card : ℝ)) ∧
      {σ : Fin n → Bool | swapSamples σ (x, y) ∈ swapBadEvent g S ε} ⊆
        ⋃ b ∈ A₀_big, {σ : Fin n → Bool | ∀ i ∈ swapKof n b, σ i = swapTarget n b i} := by
  classical
  have hcovA :
      Metric.coveringNumber ((n : ℝ≥0)⁻¹) (ProbabilityTheory.evalSet 𝒢 (swapMerge x y)) ≤
        (Ncov : ℕ∞) :=
    (ProbabilityTheory.coveringNumber_evalSet_le_uniformLinfCoveringNumber
      ((n : ℝ≥0)⁻¹) 𝒢 (swapMerge x y)).trans hgrowth
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_cov⟩ := exists_finset_cover_of_coveringNumber_le hcovA
  have hA₀_cov' : ∀ a ∈ (fun f (j : Fin (2 * n)) ↦ f (swapMerge x y j)) '' 𝒢,
      ∃ b ∈ A₀, ∀ j, |a j - b j| ≤ 1 / (n : ℝ) := fun a ha ↦ by
    obtain ⟨b, hb, hbd⟩ := hA₀_cov a ha
    refine ⟨b, hb, fun j ↦ ?_⟩
    simpa only [NNReal.coe_inv, NNReal.coe_natCast, one_div] using hbd j
  let p : (Fin (2 * n) → ℝ) → Prop := fun b ↦ (n : ℝ) * ε / 2 - 2 ≤ ((swapKof n b).card : ℝ)
  refine ⟨A₀.filter p, (Finset.card_filter_le A₀ p).trans hA₀_card,
    fun b hb ↦ (Finset.mem_filter.mp hb).2, ?_⟩
  exact pointwise_covering_swap_subset h𝒢_mem hn_pos hg_mem hg_zero hA₀_sub hA₀_cov'
    (A₀.filter p) fun b ↦ Finset.mem_filter

private lemma pointwise_covering_swap_bound {X : Type*} {𝒢 : Set (X → ℝ)}
    (h𝒢_mem : ∀ h ∈ 𝒢, ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    {n Ncov : ℕ} (hn : 2 ≤ n) (hNcov : 1 ≤ Ncov)
    (hgrowth :
      ProbabilityTheory.uniformLinfCoveringNumber ((n : ℝ≥0)⁻¹) 𝒢 (2 * n) ≤ (Ncov : ℕ∞))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {g : (Fin n → X) → X → ℝ}
    (hg_mem : ∀ ys, g ys ∈ 𝒢) (hg_zero : ∀ ys (i : Fin n), g ys (ys i) = 0)
    (ε : ℝ) (hε_ge : 15 * Real.log (10 * (Ncov : ℝ) / δ) ≤ (n : ℝ) * ε)
    (S : Set (Fin n → X)) (x y : Fin n → X) :
    (({σ : Fin n → Bool | swapSamples σ (x, y) ∈ swapBadEvent g S ε}.ncard : ℝ) /
      (2 : ℝ) ^ n) ≤ δ / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hNcovR_pos : (0 : ℝ) < (Ncov : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hNcov)
  obtain ⟨A₀_big, hcard_le, hbig_lb, hsub⟩ :=
    exists_filtered_swap_cover h𝒢_mem hn_pos hgrowth hg_mem hg_zero ε S x y
  have heach_b :
      ∀ b ∈ A₀_big,
        ((2 : ℝ) ^ (n - (swapKof n b).card) : ℝ) / (2 : ℝ) ^ n ≤ 4 * (δ / (10 * (Ncov : ℝ))) :=
    fun b hb ↦ swap_cover_card_bound hNcov hδ0 hδ1 hε_ge
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) (hbig_lb b hb)
  have h1 := ncard_subset_biUnion_bool_pow A₀_big (swapKof n) (swapTarget n) hsub heach_b
  have hA₀_big_le : (A₀_big.card : ℝ) * (4 * (δ / (10 * (Ncov : ℝ)))) ≤
      (Ncov : ℝ) * (4 * (δ / (10 * (Ncov : ℝ)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hfin : (Ncov : ℝ) * (4 * (δ / (10 * (Ncov : ℝ)))) ≤ δ / 2 := by
    rw [show (Ncov : ℝ) * (4 * (δ / (10 * (Ncov : ℝ)))) = (4 / 10 : ℝ) * δ by
      field_simp [hNcovR_pos.ne']]
    linarith
  exact h1.trans (hA₀_big_le.trans hfin)

private lemma single_stage_nonfinite_symmetrization_le {X : Type*} [MeasurableSpace X]
    {D : Measure X} [IsProbabilityMeasure D]
    {𝒢 : Set (X → ℝ)} (h𝒢_mem : ∀ h ∈ 𝒢, ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    {n Ncov : ℕ} (hn : 2 ≤ n) (hNcov : 1 ≤ Ncov)
    (hgrowth :
      ProbabilityTheory.uniformLinfCoveringNumber ((n : ℝ≥0)⁻¹) 𝒢 (2 * n) ≤ (Ncov : ℕ∞))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : (Fin n → X) → X → ℝ}
    (hg_meas : Measurable (fun p : (Fin n → X) × X ↦ g p.1 p.2))
    (hg_mem : ∀ ys, g ys ∈ 𝒢) (hg_zero : ∀ ys (i : Fin n), g ys (ys i) = 0) :
    let M : ℝ := 10 * (Ncov : ℝ)
    let ε : ℝ := 15 * Real.log (M / δ) / ((n : ℝ) - 1)
    (Measure.pi fun _ : Fin n ↦ D) {ys : Fin n → X | ε < ∫ x, g ys x ∂D} ≤ ENNReal.ofReal δ := by
  classical
  let M : ℝ := 10 * (Ncov : ℝ)
  let ε : ℝ := 15 * Real.log (M / δ) / ((n : ℝ) - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hNcov1 : (1 : ℝ) ≤ (Ncov : ℝ) := by exact_mod_cast hNcov
  have hM_div_gt10 : 10 < M / δ := by rw [lt_div_iff₀ hδ0]; dsimp only [M]; nlinarith
  have hlog_gt2 : 2 < Real.log (M / δ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; exact lt_trans exp_two_lt_ten hM_div_gt10
  have hε_pos : 0 < ε := by positivity
  have hnε_ge : 15 * Real.log (M / δ) ≤ (n : ℝ) * ε := by
    dsimp only [ε]
    have hdiv : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := (one_le_div hn1_pos).mpr (by linarith)
    calc 15 * Real.log (M / δ) = 1 * (15 * Real.log (M / δ)) := (one_mul _).symm
      _ ≤ ((n : ℝ) / ((n : ℝ) - 1)) * (15 * Real.log (M / δ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (n : ℝ) * (15 * Real.log (M / δ) / ((n : ℝ) - 1)) := by ring
  have h4_le_half : 4 / ((n : ℝ) * ε) ≤ 1 / 2 := by
    have hnε_gt30 : 30 < (n : ℝ) * ε := by linarith
    rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  let μpi : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ D
  let S : Set (Fin n → X) := {ys | ε < ∫ x, g ys x ∂D}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const hg_meas.stronglyMeasurable.integral_prod_right'.measurable
  let W : Set ((Fin n → X) × (Fin n → X)) := swapBadEvent g S ε
  have hW_meas : MeasurableSet W := by
    have hsum_meas : Measurable (fun p : (Fin n → X) × (Fin n → X) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, g p.1 (p.2 i)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hg_meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).const_mul _
    exact (measurable_fst hS_meas).inter (measurableSet_le measurable_const hsum_meas)
  have hlower : (1 / 2 : ℝ≥0∞) * μpi S ≤ (μpi.prod μpi) W := by
    rw [Measure.prod_apply hW_meas]
    calc (1 / 2 : ℝ≥0∞) * μpi S = ∫⁻ ys, S.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) ys ∂μpi :=
          (lintegral_indicator_const hS_meas (1 / 2 : ℝ≥0∞)).symm
      _ ≤ ∫⁻ ys, μpi (Prod.mk ys ⁻¹' W) ∂μpi := by
        refine lintegral_mono fun ys ↦ ?_
        by_cases hys : ys ∈ S
        · simp only [Set.indicator_of_mem hys]
          have hpre : Prod.mk ys ⁻¹' W =
              {ys' : Fin n → X | ε / 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, g ys (ys' i)} := by
            ext ys'; simp [W, swapBadEvent, hys]
          rw [hpre]
          exact chebyshev_zero_one_tail (by omega)
            (hg_meas.comp (measurable_const.prodMk measurable_id))
            (h𝒢_mem (g ys) (hg_mem ys)) hε_pos hys h4_le_half
        · simp [hys]
  have hupper : (μpi.prod μpi) W ≤ ENNReal.ofReal (δ / 2) := by
    have havg_eq :
        (μpi.prod μpi) W = ∫⁻ p, ((2 : ℝ≥0∞) ^ n)⁻¹ *
          ∑ σ : Fin n → Bool,
            W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ p) ∂(μpi.prod μpi) := by
      have hcard_bool : (Fintype.card (Fin n → Bool) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ n := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp
      have hsum_meas : ∀ σ : Fin n → Bool,
          Measurable (fun p ↦ W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ p)) := fun σ ↦
        (measurable_const.indicator hW_meas).comp
          (measurePreserving_swapSamples (D := D) (n := n) σ).measurable
      rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun σ _ ↦ hsum_meas σ),
        lintegral_finsetSum Finset.univ fun σ _ ↦ hsum_meas σ]
      have heach_σ : ∀ σ : Fin n → Bool,
          ∫⁻ p, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ p) ∂(μpi.prod μpi) =
            (μpi.prod μpi) W := fun σ ↦ by
        have hmp := measurePreserving_swapSamples (D := D) (n := n) σ
        have hcomp :
            ∫⁻ p, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ p) ∂(μpi.prod μpi) =
              ∫⁻ p, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μpi.prod μpi) := by
          calc ∫⁻ p, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ p) ∂(μpi.prod μpi)
              = ∫⁻ p, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) p
                  ∂Measure.map (swapSamples σ) (μpi.prod μpi) :=
                  (lintegral_map (measurable_const.indicator hW_meas) hmp.measurable).symm
            _ = ∫⁻ p, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μpi.prod μpi) := by
                  dsimp only [μpi]; rw [hmp.map_eq]
        rw [hcomp, lintegral_indicator_const hW_meas (1 : ℝ≥0∞), one_mul]
      have h2n_ne0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
      have h2n_top : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      simp_rw [heach_σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bool,
        ← mul_assoc, ENNReal.inv_mul_cancel h2n_ne0 h2n_top, one_mul]
    rw [havg_eq]
    calc ∫⁻ p, ((2 : ℝ≥0∞) ^ n)⁻¹ *
          ∑ σ : Fin n → Bool, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ p) ∂(μpi.prod μpi)
        ≤ ∫⁻ _p, ENNReal.ofReal (δ / 2) ∂(μpi.prod μpi) := by
          refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
          let badSigma := Finset.univ.filter fun σ : Fin n → Bool ↦ swapSamples σ (x, y) ∈ W
          have hsum_eq_card :
              (∑ σ : Fin n → Bool, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ (x, y))) =
                (badSigma.card : ℝ≥0∞) := by
            simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter]; simp [badSigma]
          have hcard_real := pointwise_covering_swap_bound h𝒢_mem hn hNcov hgrowth hδ0 hδ1
            hg_mem hg_zero ε hnε_ge S x y
          have hncard_eq : {σ : Fin n → Bool | swapSamples σ (x, y) ∈ swapBadEvent g S ε}.ncard =
              badSigma.card := by
            rw [← Set.ncard_coe_finset badSigma]; congr 1; ext σ; simp [badSigma, W]
          rw [hncard_eq] at hcard_real
          change ((2 : ℝ≥0∞) ^ n)⁻¹ *
              ∑ σ : Fin n → Bool, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (swapSamples σ (x, y)) ≤
            ENNReal.ofReal (δ / 2)
          rw [hsum_eq_card, show ((2 : ℝ≥0∞) ^ n)⁻¹ * (badSigma.card : ℝ≥0∞) =
              ENNReal.ofReal ((badSigma.card : ℝ) / (2 : ℝ) ^ n) by
            rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]]
          exact ENNReal.ofReal_le_ofReal hcard_real
      _ = ENNReal.ofReal (δ / 2) := by simp
  have hmul2 := mul_le_mul_of_nonneg_left (hlower.trans hupper) (by simp : (0 : ℝ≥0∞) ≤ 2)
  rw [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
    rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top], one_mul] at hmul2
  refine hmul2.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  congr 1; ring

/-- Constant-sample-size training measure `D^{\otimes n}` across `T` stages, used in Appendix A. -/
noncomputable def forwardConstTrainMeasure {X : Type*} [MeasurableSpace X]
    (D : Measure X) (n T : ℕ) : Measure (∀ _ : Fin T, Fin n → X) :=
  Measure.pi (fun _ : Fin T ↦ Measure.pi (fun _ : Fin n ↦ D))

/-- Definitional unfolding of `forwardConstTrainMeasure`. -/
theorem forwardConstTrainMeasure_def {X : Type*} [MeasurableSpace X]
    (D : Measure X) (n T : ℕ) :
    forwardConstTrainMeasure D n T =
      Measure.pi (fun _ : Fin T ↦ Measure.pi (fun _ : Fin n ↦ D)) := rfl

instance instIsProbabilityMeasure_forwardConstTrainMeasure {X : Type*} [MeasurableSpace X]
    (D : Measure X) [IsProbabilityMeasure D] (n T : ℕ) :
    IsProbabilityMeasure (forwardConstTrainMeasure D n T) := by
  rw [forwardConstTrainMeasure_def]; infer_instance

/-- Constant-sample-size measurable forward ERM predicate for a possibly infinite policy class
`PiSet : Set (X → U)` containing `πStar`. -/
def IsConstForwardERM {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [NormedAddCommGroup U] (F : X → U → X) (PiSet : Set (X → U)) (πStar : X → U) (n T : ℕ)
    (πHat : (∀ _ : Fin T, Fin n → X) → Fin T → (X → U)) : Prop :=
  (∀ ω t, πHat ω t ∈ PiSet) ∧
  (∀ t : Fin T, ∀ ω₁ ω₂ : (∀ _ : Fin T, Fin n → X),
    (∀ s : Fin T, s.1 ≤ t.1 → ω₁ s = ω₂ s) → πHat ω₁ t = πHat ω₂ t) ∧
  (∀ t : Fin T, ∀ ω,
    let prev : Fin t.1 → X → U := fun s ↦ πHat ω ⟨s.1, lt_trans s.2 t.2⟩
    let xs : Fin n → X := fun i ↦ stageRollout F prev (ω t i)
    ∀ π ∈ PiSet, empiricalImitationLoss πStar (πHat ω t) xs ≤ empiricalImitationLoss πStar π xs) ∧
  (∀ t : Fin T, Measurable (fun p : (∀ _ : Fin T, Fin n → X) × X ↦ πHat p.1 t p.2))

/-- Characterization of `IsConstForwardERM`. -/
@[simp, grind =]
theorem isConstForwardERM_iff {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [NormedAddCommGroup U] (F : X → U → X) (PiSet : Set (X → U)) (πStar : X → U) (n T : ℕ)
    (πHat : (∀ _ : Fin T, Fin n → X) → Fin T → (X → U)) :
    IsConstForwardERM F PiSet πStar n T πHat ↔
      (∀ ω t, πHat ω t ∈ PiSet) ∧
      (∀ t : Fin T, ∀ ω₁ ω₂ : (∀ _ : Fin T, Fin n → X),
        (∀ s : Fin T, s.1 ≤ t.1 → ω₁ s = ω₂ s) → πHat ω₁ t = πHat ω₂ t) ∧
      (∀ t : Fin T, ∀ ω,
        let prev : Fin t.1 → X → U := fun s ↦ πHat ω ⟨s.1, lt_trans s.2 t.2⟩
        let xs : Fin n → X := fun i ↦ stageRollout F prev (ω t i)
        ∀ π ∈ PiSet,
          empiricalImitationLoss πStar (πHat ω t) xs ≤ empiricalImitationLoss πStar π xs) ∧
      (∀ t : Fin T, Measurable (fun p : (∀ _ : Fin T, Fin n → X) × X ↦ πHat p.1 t p.2)) :=
  Iff.rfl

private lemma measurable_stageRollout_const {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2)) :
    ∀ {t : ℕ} (πPrev : Fin t → X → U), (∀ s : Fin t, Measurable (πPrev s)) →
      Measurable (fun x₀ ↦ stageRollout F πPrev x₀)
  | 0, _, _ => measurable_id
  | t + 1, πPrev, hπ => by
    have hprev := measurable_stageRollout_const hF (fun s : Fin t ↦ πPrev s.castSucc)
      (fun s ↦ hπ s.castSucc)
    have hlast := (hπ ⟨t, Nat.lt_succ_self t⟩).comp hprev
    have hcomp : Measurable (fun x₀ ↦
        F (stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀)
          (πPrev ⟨t, Nat.lt_succ_self t⟩
            (stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀))) :=
      hF.comp (hprev.prodMk hlast)
    simpa only [stageRollout_succ] using hcomp

private lemma measurable_policyRollout_extend {Ω X U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace U]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {T : ℕ} {πHat : Ω → Fin T → X → U} {πStar : X → U}
    (hπHat : ∀ t : Fin T, Measurable (fun p : Ω × X ↦ πHat p.1 t p.2)) :
    ∀ {k : ℕ}, k ≤ T →
      Measurable (fun p : Ω × X ↦ policyRollout F (extendPolicy (πHat p.1) πStar) p.2 k)
  | 0, _ => measurable_snd
  | k + 1, hk => by
    have hk_lt : k < T := hk
    have hprev := measurable_policyRollout_extend (πStar := πStar) hF hπHat (Nat.le_of_succ_le hk)
    have hact := (hπHat ⟨k, hk_lt⟩).comp (measurable_fst.prodMk hprev)
    have heq : (fun p : Ω × X ↦ policyRollout F (extendPolicy (πHat p.1) πStar) p.2 (k + 1)) =
        fun p : Ω × X ↦ F (policyRollout F (extendPolicy (πHat p.1) πStar) p.2 k)
          (πHat p.1 ⟨k, hk_lt⟩ (policyRollout F (extendPolicy (πHat p.1) πStar) p.2 k)) := by
      funext p; simp only [policyRollout_succ, extendPolicy_of_lt _ _ hk_lt]
    rw [heq]; exact hF.comp (hprev.prodMk hact)

private lemma measurable_stage_integral_loss {Ω X U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {T : ℕ} {πHat : Ω → Fin T → X → U} {πStar : X → U} (hStar : Measurable πStar)
    (hπHat : ∀ t : Fin T, Measurable (fun p : Ω × X ↦ πHat p.1 t p.2)) (t₀ : Fin T) :
    Measurable (fun ω : Ω ↦
      ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1) -
        πHat ω t₀ (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1)‖ ∂D) := by
  have hx := measurable_policyRollout_extend (πStar := πStar) hF hπHat t₀.2.le
  exact (((hStar.comp hx).sub ((hπHat t₀).comp
    (measurable_fst.prodMk hx))).norm).stronglyMeasurable.integral_prod_right'.measurable

private lemma uniformLinfCoveringNumber_comp_le {X : Type*} (ε : ℝ≥0)
    (ℱ : Set (X → ℝ)) (m : ℕ) (ϕ : X → X) :
    ProbabilityTheory.uniformLinfCoveringNumber ε ((fun f ↦ f ∘ ϕ) '' ℱ) m ≤
      ProbabilityTheory.uniformLinfCoveringNumber ε ℱ m := by
  rw [ProbabilityTheory.uniformLinfCoveringNumber_le_iff]
  intro x
  have himg : ProbabilityTheory.evalSet ((fun f ↦ f ∘ ϕ) '' ℱ) x =
      ProbabilityTheory.evalSet ℱ (fun i ↦ ϕ (x i)) := by
    ext v; simp only [ProbabilityTheory.mem_evalSet_iff, Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩,
      by rintro ⟨f, hf, rfl⟩; exact ⟨f ∘ ϕ, ⟨f, hf, rfl⟩, rfl⟩⟩
  rw [himg]
  exact ProbabilityTheory.coveringNumber_evalSet_le_uniformLinfCoveringNumber ε ℱ _

/-- **Lemma ** (Appendix A, repaired normalized loss-class
version): for a possibly infinite policy class `PiSet : Set (X → U)` containing `πStar` with
`∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰` and `∀ u ∈ 𝒰, ‖u‖ ≤ Bu` (`0 < Bu`), `n ≥ 16`, `δ ∈ (0, 1)`,
normalized `[0, 1]`-valued loss class
`ℒ := {f : X → ℝ | ∃ π ∈ PiSet, f = fun x ↦ ‖πStar x - π x‖ / (2 * Bu)}`, and covering bound
`ProbabilityTheory.uniformLinfCoveringNumber ((n : ℝ≥0)⁻¹) ℒ (2 * n) ≤ Ncov` (`1 ≤ Ncov`,
`M := 10 * Ncov`): under the constant-size training measure `forwardConstTrainMeasure D n T`, there
is a measurable event `ℰ` of probability at least `1 - T * δ` on which every stage `t : Fin T`
satisfies
`∫ x₀, ‖πStar (xHat t x₀) - πHat ω t (xHat t x₀)‖ ∂D ≤ 30 * Bu * log (M / δ) / (n - 1)`. -/
theorem forward_nonfinite_generalization_bound {X U : Type*} [MeasurableSpace X]
    [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {PiSet : Set (X → U)} {πStar : X → U} {𝒰 : Set U} {Bu : ℝ}
    (hStar_mem : πStar ∈ PiSet) (hPiSet_u : ∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰)
    (h𝒰_bd : ∀ u ∈ 𝒰, ‖u‖ ≤ Bu) (hBu_pos : 0 < Bu) (hStar_meas : Measurable πStar)
    {n T Ncov : ℕ} (hn : 16 ≤ n) (hNcov : 1 ≤ Ncov)
    (hgrowth : ProbabilityTheory.uniformLinfCoveringNumber ((n : ℝ≥0)⁻¹)
      {f : X → ℝ | ∃ π ∈ PiSet, f = fun x ↦ ‖πStar x - π x‖ / (2 * Bu)} (2 * n) ≤ (Ncov : ℕ∞))
    {πHat : (∀ _ : Fin T, Fin n → X) → Fin T → (X → U)}
    (herm : IsConstForwardERM F PiSet πStar n T πHat)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let M : ℝ := 10 * (Ncov : ℝ)
    ∃ ℰ : Set (∀ _ : Fin T, Fin n → X),
      MeasurableSet ℰ ∧
      1 - (T : ℝ) * δ ≤ (forwardConstTrainMeasure D n T).real ℰ ∧
      ∀ ω ∈ ℰ, ∀ t : Fin T,
        ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
            πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ∂D ≤
          30 * Bu * Real.log (M / δ) / ((n : ℝ) - 1) := by
  classical
  let M : ℝ := 10 * (Ncov : ℝ)
  let ε : ℝ := 15 * Real.log (M / δ) / ((n : ℝ) - 1)
  have h2Bu_ε : 2 * Bu * ε = 30 * Bu * Real.log (M / δ) / ((n : ℝ) - 1) := by dsimp only [ε]; ring
  let ℒ : Set (X → ℝ) := {f : X → ℝ | ∃ π ∈ PiSet, f = fun x ↦ ‖πStar x - π x‖ / (2 * Bu)}
  let μs : ∀ _ : Fin T, Measure (Fin n → X) := fun _ ↦ Measure.pi (fun _ : Fin n ↦ D)
  let bad : Fin T → Set (∀ _ : Fin T, Fin n → X) := fun t₀ ↦
    {ω | 30 * Bu * Real.log (M / δ) / ((n : ℝ) - 1) <
      ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1) -
        πHat ω t₀ (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t₀.1)‖ ∂D}
  have hbad_meas : ∀ t₀ : Fin T, MeasurableSet (bad t₀) := fun t₀ ↦
    measurableSet_lt measurable_const (measurable_stage_integral_loss hF hStar_meas herm.2.2.2 t₀)
  have hbad_le : ∀ t₀ : Fin T, (forwardConstTrainMeasure D n T).real (bad t₀) ≤ δ := fun t₀ ↦ by
    have hmt_le : forwardConstTrainMeasure D n T (bad t₀) ≤ ENNReal.ofReal δ := by
      rw [forwardConstTrainMeasure_def]
      calc Measure.pi μs (bad t₀)
          = ∫⁻ ω, (bad t₀).indicator 1 ω ∂Measure.pi μs :=
            (lintegral_indicator_one (hbad_meas t₀)).symm
        _ = ∫⁻ ω, ∫⁻ y, (bad t₀).indicator 1 (Function.update ω t₀ y) ∂μs t₀ ∂Measure.pi μs :=
            (TauCeti.lintegral_pi_update μs (measurable_const.indicator (hbad_meas t₀)) t₀).symm
        _ ≤ ∫⁻ _ω, ENNReal.ofReal δ ∂Measure.pi μs := by
              refine lintegral_mono fun ω ↦ ?_
              let prev : Fin t₀.1 → X → U := fun s ↦ πHat ω ⟨s.1, lt_trans s.2 t₀.2⟩
              let ϕ : X → X := fun x₀ ↦ stageRollout F prev x₀
              have hϕ_meas : Measurable ϕ := measurable_stageRollout_const hF prev fun s ↦
                (herm.2.2.2 ⟨s.1, lt_trans s.2 t₀.2⟩).comp (measurable_const.prodMk measurable_id)
              let 𝒢 : Set (X → ℝ) := (fun f ↦ f ∘ ϕ) '' ℒ
              have h𝒢_mem : ∀ h ∈ 𝒢, ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
                rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩ x
                refine ⟨div_nonneg (norm_nonneg _) (by positivity), ?_⟩
                change ‖πStar (ϕ x) - π (ϕ x)‖ / (2 * Bu) ≤ 1
                rw [div_le_one (by positivity)]
                have h1 := h𝒰_bd _ (hPiSet_u πStar hStar_mem (ϕ x))
                have h2 := h𝒰_bd _ (hPiSet_u π hπ (ϕ x))
                exact (norm_sub_le _ _).trans (by linarith)
              have h𝒢_growth :
                  ProbabilityTheory.uniformLinfCoveringNumber ((n : ℝ≥0)⁻¹) 𝒢 (2 * n) ≤
                    (Ncov : ℕ∞) :=
                (uniformLinfCoveringNumber_comp_le _ ℒ (2 * n) ϕ).trans hgrowth
              let g : (Fin n → X) → X → ℝ := fun y x₀ ↦
                ‖πStar (ϕ x₀) - πHat (Function.update ω t₀ y) t₀ (ϕ x₀)‖ / (2 * Bu)
              have hg_meas : Measurable (fun p : (Fin n → X) × X ↦ g p.1 p.2) := by
                have hupd : Measurable (fun p : (Fin n → X) × X ↦
                    (Function.update ω t₀ p.1, ϕ p.2)) :=
                  ((measurable_update (a := t₀) ω).comp measurable_fst).prodMk
                    (hϕ_meas.comp measurable_snd)
                exact (((hStar_meas.comp (hϕ_meas.comp measurable_snd)).sub
                  ((herm.2.2.2 t₀).comp hupd)).norm).div_const (2 * Bu)
              have hg_mem : ∀ y, g y ∈ 𝒢 := fun y ↦
                ⟨fun x ↦ ‖πStar x - πHat (Function.update ω t₀ y) t₀ x‖ / (2 * Bu),
                  ⟨πHat (Function.update ω t₀ y) t₀, herm.1 _ t₀, rfl⟩, rfl⟩
              have hprev_eq_all : ∀ y (s : Fin t₀.1),
                  πHat (Function.update ω t₀ y) ⟨s.1, lt_trans s.2 t₀.2⟩ = prev s :=
                fun y s ↦ herm.2.1 ⟨s.1, lt_trans s.2 t₀.2⟩ (Function.update ω t₀ y) ω
                  fun r hr ↦ Function.update_of_ne
                    (fun hEq ↦ by rw [hEq] at hr; exact absurd hr (not_le_of_gt s.2)) y ω
              have hg_zero : ∀ y (i : Fin n), g y (y i) = 0 := fun y i ↦ by
                have hxs_eq :
                    (fun r ↦ stageRollout F
                      (fun s : Fin t₀.1 ↦
                        πHat (Function.update ω t₀ y) ⟨s.1, lt_trans s.2 t₀.2⟩)
                      (Function.update ω t₀ y t₀ r)) = (fun r ↦ ϕ (y r)) := by
                  funext r
                  have h1 : (fun s : Fin t₀.1 ↦
                      πHat (Function.update ω t₀ y) ⟨s.1, lt_trans s.2 t₀.2⟩) = prev :=
                    funext (hprev_eq_all y)
                  have hupd : Function.update ω t₀ y t₀ = y := Function.update_self t₀ y ω
                  rw [h1, hupd]
                have hloss0 : empiricalImitationLoss πStar (πHat (Function.update ω t₀ y) t₀)
                    (fun r ↦ ϕ (y r)) = 0 := by
                  apply le_antisymm _ (empiricalImitationLoss_nonneg _ _ _)
                  simpa only [hxs_eq, empiricalImitationLoss_self] using
                    herm.2.2.1 t₀ (Function.update ω t₀ y) πStar hStar_mem
                simp [g, (empiricalImitationLoss_eq_zero_iff (by omega) _).mp hloss0 i]
              have hslice_sub :
                  {y : Fin n → X | Function.update ω t₀ y ∈ bad t₀} ⊆
                    {y : Fin n → X | ε < ∫ x₀, g y x₀ ∂D} := fun y hy ↦ by
                simp only [bad, Set.mem_ofPred_eq] at hy ⊢
                have hroll_eq : ∀ x₀ : X,
                    policyRollout F (extendPolicy (πHat (Function.update ω t₀ y)) πStar) x₀ t₀.1 =
                      ϕ x₀ := fun x₀ ↦ by
                  symm; exact stageRollout_eq_policyRollout F prev _ (fun s ↦ by
                    rw [extendPolicy_of_lt _ _ (lt_trans s.2 t₀.2), hprev_eq_all y s]) x₀
                simp_rw [hroll_eq] at hy
                dsimp only [g]; rw [integral_div, lt_div_iff₀ (by positivity)]; linarith [h2Bu_ε]
              have hslice_meas : MeasurableSet {y : Fin n → X | Function.update ω t₀ y ∈ bad t₀} :=
                (measurable_update ω) (hbad_meas t₀)
              have hind_eq : ∫⁻ y, (bad t₀).indicator 1 (Function.update ω t₀ y) ∂μs t₀ =
                  μs t₀ {y | Function.update ω t₀ y ∈ bad t₀} := by
                rw [← lintegral_indicator_one hslice_meas]
                refine lintegral_congr fun y ↦ ?_
                by_cases hy : Function.update ω t₀ y ∈ bad t₀ <;> simp [hy]
              rw [hind_eq]
              exact (measure_mono hslice_sub).trans
                (single_stage_nonfinite_symmetrization_le h𝒢_mem (by omega) hNcov h𝒢_growth
                  hδ0 hδ1 hg_meas hg_mem hg_zero)
        _ = ENNReal.ofReal δ := by simp
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hδ0.le hmt_le
  let ℰ : Set (∀ _ : Fin T, Fin n → X) := (⋃ t₀ : Fin T, bad t₀)ᶜ
  refine ⟨ℰ, (MeasurableSet.iUnion hbad_meas).compl, ?_, fun ω hω t ↦ ?_⟩
  · rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hbad_meas)]
    have hunion : (forwardConstTrainMeasure D n T).real (⋃ t₀ : Fin T, bad t₀) ≤ (T : ℝ) * δ :=
      (measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun t₀ _ ↦ hbad_le t₀).trans_eq (by simp))
    linarith
  · simp only [ℰ, bad, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_exists, not_lt] at hω
    exact hω t

/-- **Disproof of the unnormalized covering hypothesis in Lemma **
(`main.tex:586–602`): on $X = U = \mathbb{R}$ with $\mathcal{U} = [-1/200, 1/200]$,
$\mathfrak{B}_u = \sup_{u \in \mathcal{U}} |u| = 1/200 > 0$, $n = 100 \ge 16$, $T = 1$,
$\delta = 1/2 \in (0, 1)$, uniform distribution $D$ on $\{0, \dots, 999\}$, infinite policy class
$\Pi = \{X \to \mathcal{U}\}$, $\pi^\star \equiv 1/200$, and measurable constant-sample ERM
`πHat`: the unnormalized uniform covering number satisfies
`ProbabilityTheory.uniformLinfCoveringNumber ((100 : ℝ≥0)⁻¹) PiSet (2 * 100) = 1`
(giving $\mathcal{M} = 10$), yet every sample `ω` incurs expected loss exceeding
$30 \mathfrak{B}_u \ln(\mathcal{M}/\delta)/(n - 1)$, so every event satisfying the literal
bound has probability $0 < 1 - T \delta = 1/2$. -/
theorem thm_emp_bern_nonfinite_unnormalized_counterexample :
    ∃ (D : Measure ℝ) (_ : IsProbabilityMeasure D)
      (F : ℝ → ℝ → ℝ) (PiSet : Set (ℝ → ℝ)) (πStar : ℝ → ℝ) (𝒰 : Set ℝ)
      (πHat : (∀ _ : Fin 1, Fin 100 → ℝ) → Fin 1 → (ℝ → ℝ)),
      Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      PiSet.Infinite ∧
      πStar ∈ PiSet ∧
      (∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰) ∧
      (∀ u ∈ 𝒰, ‖u‖ ≤ (1 / 200 : ℝ)) ∧
      (∀ B' : ℝ, (∀ u ∈ 𝒰, ‖u‖ ≤ B') → (1 / 200 : ℝ) ≤ B') ∧
      Measurable πStar ∧
      ProbabilityTheory.uniformLinfCoveringNumber ((100 : ℝ≥0)⁻¹) PiSet (2 * 100) = 1 ∧
      IsConstForwardERM F PiSet πStar 100 1 πHat ∧
      ∀ ℰ : Set (∀ _ : Fin 1, Fin 100 → ℝ),
        (∀ ω ∈ ℰ, ∀ t : Fin 1,
          ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
              πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ∂D ≤
            30 * (1 / 200 : ℝ) * Real.log (10 * (1 : ℝ) / (1 / 2 : ℝ)) / ((100 : ℝ) - 1)) →
        (forwardConstTrainMeasure D 100 1).real ℰ < 1 - (1 : ℝ) * (1 / 2 : ℝ) := by
  classical
  let D : Measure ℝ := (1000 : ℝ≥0∞)⁻¹ • Measure.sum fun k : Fin 1000 ↦ Measure.dirac (k : ℝ)
  have hD_eval : ∀ {s : Set ℝ}, MeasurableSet s →
      D s = (1000 : ℝ≥0∞)⁻¹ * ∑ k : Fin 1000, Measure.dirac (k : ℝ) s := fun hs ↦ by
    dsimp only [D]
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hs, tsum_fintype]
  have hD_prob : IsProbabilityMeasure D := ⟨by
    rw [hD_eval MeasurableSet.univ]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let F : ℝ → ℝ → ℝ := fun x u ↦ x + u
  let 𝒰 : Set ℝ := Set.Icc (-1 / 200 : ℝ) (1 / 200)
  let PiSet : Set (ℝ → ℝ) := {π : ℝ → ℝ | ∀ x, π x ∈ 𝒰}
  let πStar : ℝ → ℝ := fun _ ↦ (1 / 200 : ℝ)
  let πHat : (∀ _ : Fin 1, Fin 100 → ℝ) → Fin 1 → (ℝ → ℝ) :=
    fun ω _ x ↦ if (∃ i : Fin 100, ω 0 i = x) then (1 / 200 : ℝ) else (-1 / 200 : ℝ)
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2) := measurable_fst.add measurable_snd
  have h𝒰_bd : ∀ u ∈ 𝒰, ‖u‖ ≤ (1 / 200 : ℝ) := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hu.1], hu.2⟩
  have h𝒰_sharp : ∀ B' : ℝ, (∀ u ∈ 𝒰, ‖u‖ ≤ B') → (1 / 200 : ℝ) ≤ B' := fun B' hB' ↦ by
    have hmem : (1 / 200 : ℝ) ∈ 𝒰 := ⟨by norm_num, by norm_num⟩
    simpa [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)] using hB' _ hmem
  have hStar_mem : πStar ∈ PiSet := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hPiSet_inf : PiSet.Infinite := by
    have hsub : ((fun (c : ℝ) (_ : ℝ) ↦ c) '' 𝒰) ⊆ PiSet := by
      rintro _ ⟨c, hc, rfl⟩ _; exact hc
    have hinj : Set.InjOn (fun (c : ℝ) (_ : ℝ) ↦ c) 𝒰 := fun c₁ _ c₂ _ h ↦ congrFun h 0
    exact ((Set.Icc_infinite (by norm_num : (-1 / 200 : ℝ) < 1 / 200)).image hinj).mono hsub
  have hcov :
      ProbabilityTheory.uniformLinfCoveringNumber ((100 : ℝ≥0)⁻¹) PiSet (2 * 100) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ProbabilityTheory.uniformLinfCoveringNumber_le_iff]
      intro xs
      let pt : Fin (2 * 100) → ℝ := fun i ↦ πStar (xs i)
      have hsub : ({pt} : Set (Fin (2 * 100) → ℝ)) ⊆ ProbabilityTheory.evalSet PiSet xs := by
        rintro _ rfl; exact ⟨πStar, hStar_mem, rfl⟩
      have hcov_pt :
          Metric.IsCover ((100 : ℝ≥0)⁻¹) (ProbabilityTheory.evalSet PiSet xs) {pt} := by
        rw [Metric.isCover_iff_subset_iUnion_closedBall]
        rintro _ ⟨π, hπ, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨pt, Set.mem_singleton pt, ?_⟩
        rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
        intro i
        have hπi := h𝒰_bd _ (hπ (xs i))
        rw [Real.norm_eq_abs] at hπi
        change |π (xs i) - pt i| ≤ (((100 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)
        have h2 : |pt i| = 1 / 200 := by
          simp only [pt, πStar, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]
        have h3 : |π (xs i) - pt i| ≤ (1 / 100 : ℝ) :=
          (abs_sub (π (xs i)) (pt i)).trans (by linarith [hπi, h2])
        simpa [NNReal.coe_inv, NNReal.coe_natCast] using h3
      exact (Metric.IsCover.coveringNumber_le_encard hsub hcov_pt).trans (by simp)
    · let xs₀ : Fin (2 * 100) → ℝ := fun _ ↦ 0
      have hne : (ProbabilityTheory.evalSet PiSet xs₀).Nonempty := ⟨_, ⟨πStar, hStar_mem, rfl⟩⟩
      have hpos : (0 : ℕ∞) < Metric.coveringNumber ((100 : ℝ≥0)⁻¹)
          (ProbabilityTheory.evalSet PiSet xs₀) := Metric.coveringNumber_pos_iff.mpr hne
      have h1 : (1 : ℕ∞) ≤ Metric.coveringNumber ((100 : ℝ≥0)⁻¹)
          (ProbabilityTheory.evalSet PiSet xs₀) := by
        cases hcv : Metric.coveringNumber ((100 : ℝ≥0)⁻¹) (ProbabilityTheory.evalSet PiSet xs₀)
        · exact le_top
        · rw [hcv] at hpos; norm_cast at hpos ⊢
      exact h1.trans (ProbabilityTheory.coveringNumber_evalSet_le_uniformLinfCoveringNumber
        ((100 : ℝ≥0)⁻¹) PiSet xs₀)
  have herm : IsConstForwardERM F PiSet πStar 100 1 πHat := by
    rw [isConstForwardERM_iff]
    refine ⟨fun ω t x ↦ ?_, fun t ω₁ ω₂ hω ↦ ?_, fun t ω ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [πHat]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    · have ht0 : t = 0 := Subsingleton.elim t 0
      subst ht0
      ext x
      have h0 := hω 0 le_rfl
      simp [πHat, h0]
    · have ht0 : t = 0 := Subsingleton.elim t 0
      subst ht0
      intro prev xs π _
      have hself : empiricalImitationLoss πStar (πHat ω 0) xs = 0 := by
        rw [empiricalImitationLoss_eq_zero_iff (by norm_num)]
        intro i
        have hxi : xs i = ω 0 i := by dsimp only [xs]; rw [stageRollout_zero]
        have hex : ∃ j : Fin 100, ω 0 j = xs i := ⟨i, hxi.symm⟩
        simp [πStar, πHat, hex]
      rw [hself]
      exact empiricalImitationLoss_nonneg πStar π xs
    · have ht0 : t = 0 := Subsingleton.elim t 0
      subst ht0
      let E : Set ((∀ _ : Fin 1, Fin 100 → ℝ) × ℝ) :=
        ⋃ i : Fin 100, {p | p.1 0 i = p.2}
      have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun i ↦ by
        have hpair : Measurable (fun p : (∀ _ : Fin 1, Fin 100 → ℝ) × ℝ ↦ (p.1 0 i, p.2)) :=
          ((measurable_pi_apply i).comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
            measurable_snd
        exact (measurableSet_diagonal (α := ℝ)).preimage hpair
      have hfun_eq : (fun p : (∀ _ : Fin 1, Fin 100 → ℝ) × ℝ ↦ πHat p.1 0 p.2) =
          fun p ↦ if p ∈ E then (1 / 200 : ℝ) else (-1 / 200 : ℝ) := by
        funext p
        simp only [πHat, E, Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [hfun_eq]
      exact Measurable.ite hE_meas measurable_const measurable_const
  have h_err_lb : ∀ ω : ∀ _ : Fin 1, Fin 100 → ℝ,
      (9 / 1000 : ℝ) ≤
        ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ (0 : Fin 1).1) -
            πHat ω 0 (policyRollout F (extendPolicy (πHat ω) πStar) x₀ (0 : Fin 1).1)‖ ∂D := by
    intro ω
    let hits : Finset (Fin 1000) :=
      Finset.univ.filter fun k : Fin 1000 ↦ ∃ i : Fin 100, ω 0 i = (k : ℝ)
    have hhits_card : hits.card ≤ 100 := by
      have hinj : Function.Injective (fun k : Fin 1000 ↦ (k : ℝ)) := fun k₁ k₂ h ↦
        Fin.ext (Nat.cast_injective h)
      have hsub : hits.image (fun k : Fin 1000 ↦ (k : ℝ)) ⊆ Finset.univ.image (ω 0) := by
        intro r hr
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      calc hits.card = (hits.image (fun k : Fin 1000 ↦ (k : ℝ))).card :=
            (Finset.card_image_of_injective hits hinj).symm
        _ ≤ (Finset.univ.image (ω 0)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 100)).card := Finset.card_image_le
        _ = 100 := Fintype.card_fin 100
    let G : Finset (Fin 1000) := Finset.univ \ hits
    have hG_card : 900 ≤ G.card := by
      have hsub_u : hits ⊆ Finset.univ := Finset.subset_univ hits
      rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_univ, Fintype.card_fin]
      omega
    let E : Set ℝ := (fun k : Fin 1000 ↦ (k : ℝ)) '' (G : Set (Fin 1000))
    have hE_fin : E.Finite := G.finite_toSet.image _
    have hE_meas : MeasurableSet E := hE_fin.measurableSet
    have hDE_ge : (9 / 10 : ℝ) ≤ D.real E := by
      have hDE_enn : ((900 : ℕ) : ℝ≥0∞) * (1000 : ℝ≥0∞)⁻¹ ≤ D E := by
        rw [hD_eval hE_meas]
        have hsum_eq : (G.card : ℝ≥0∞) = ∑ _k ∈ G, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsum_dirac : ∑ _k ∈ G, (1 : ℝ≥0∞) = ∑ k ∈ G, Measure.dirac (k : ℝ) E :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Measure.dirac_apply' _ hE_meas, Set.indicator_of_mem (Set.mem_image_of_mem _ hk),
              Pi.one_apply]
        have hsum_ge : (G.card : ℝ≥0∞) ≤ ∑ k : Fin 1000, Measure.dirac (k : ℝ) E := by
          rw [hsum_eq, hsum_dirac]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ G)
        calc ((900 : ℕ) : ℝ≥0∞) * (1000 : ℝ≥0∞)⁻¹
            = (1000 : ℝ≥0∞)⁻¹ * ((900 : ℕ) : ℝ≥0∞) := mul_comm _ _
          _ ≤ (1000 : ℝ≥0∞)⁻¹ * (G.card : ℝ≥0∞) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hG_card) bot_le
          _ ≤ (1000 : ℝ≥0∞)⁻¹ * ∑ k : Fin 1000, Measure.dirac (k : ℝ) E :=
              mul_le_mul_of_nonneg_left hsum_ge bot_le
      have h900_real : (9 / 10 : ℝ) = (((900 : ℕ) : ℝ≥0∞) * (1000 : ℝ≥0∞)⁻¹).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_ofNat]
        norm_num
      rw [measureReal_def, h900_real]
      exact ENNReal.toReal_mono (measure_ne_top D E) hDE_enn
    have hpt_le : ∀ x : ℝ,
        E.indicator (fun _ ↦ (1 / 100 : ℝ)) x ≤ ‖πStar x - πHat ω 0 x‖ := fun x ↦ by
      by_cases hx : x ∈ E
      · obtain ⟨k, hkG, rfl⟩ := hx
        have hnot : ¬ ∃ i : Fin 100, ω 0 i = (k : ℝ) := by
          have hk_nmem := (Finset.mem_sdiff.mp hkG).2
          simpa [hits] using hk_nmem
        rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hkG)]
        simp only [πStar, πHat, hnot, ↓reduceIte, Real.norm_eq_abs]
        norm_num
      · rw [Set.indicator_of_notMem hx]
        exact norm_nonneg _
    have hint1 : Integrable (E.indicator (fun _ ↦ (1 / 100 : ℝ))) D :=
      (integrable_const _).indicator hE_meas
    have hint2 : Integrable (fun x ↦ ‖πStar x - πHat ω 0 x‖) D := by
      have hrange_meas : MeasurableSet (Set.range (ω 0)) :=
        (Set.finite_range (ω 0)).measurableSet
      have hπHat_meas : Measurable (fun x : ℝ ↦ πHat ω 0 x) := by
        have hfun : (fun x : ℝ ↦ πHat ω 0 x) =
            fun x ↦ if x ∈ Set.range (ω 0) then (1 / 200 : ℝ) else (-1 / 200 : ℝ) := by
          funext x; simp only [πHat, Set.mem_range]
        rw [hfun]
        exact Measurable.ite hrange_meas measurable_const measurable_const
      have hm : Measurable (fun x ↦ ‖πStar x - πHat ω 0 x‖) :=
        (measurable_const.sub hπHat_meas).norm
      refine Integrable.of_bound hm.aestronglyMeasurable (1 / 100 : ℝ)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 : ‖πStar x‖ ≤ 1 / 200 := h𝒰_bd _ (hStar_mem x)
      have h2 : ‖πHat ω 0 x‖ ≤ 1 / 200 := h𝒰_bd _ (herm.1 ω 0 x)
      calc ‖πStar x - πHat ω 0 x‖ ≤ ‖πStar x‖ + ‖πHat ω 0 x‖ := norm_sub_le _ _
        _ ≤ 1 / 200 + 1 / 200 := add_le_add h1 h2
        _ = 1 / 100 := by norm_num
    have hint_mono := integral_mono hint1 hint2 hpt_le
    rw [integral_indicator_const _ hE_meas, smul_eq_mul] at hint_mono
    simp only [Fin.val_zero, policyRollout_zero]
    calc (9 / 1000 : ℝ) = (9 / 10 : ℝ) * (1 / 100 : ℝ) := by norm_num
      _ ≤ D.real E * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_right hDE_ge (by norm_num)
      _ ≤ ∫ x₀, ‖πStar x₀ - πHat ω 0 x₀‖ ∂D := hint_mono
  have hrhs_lt :
      30 * (1 / 200 : ℝ) * Real.log (10 * (1 : ℝ) / (1 / 2 : ℝ)) / ((100 : ℝ) - 1) <
        9 / 1000 := by
    have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp3 : (20 : ℝ) < Real.exp 3 := by
      have hpow : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
      have hpow2 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow2
      exact hpow.trans hpow2
    have hlog20 : Real.log 20 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3
    have h20 : (10 * (1 : ℝ) / (1 / 2 : ℝ)) = 20 := by norm_num
    rw [h20]
    linarith
  refine ⟨D, hD_prob, F, PiSet, πStar, 𝒰, πHat, hF_meas, hPiSet_inf, hStar_mem, fun π hπ ↦ hπ,
    h𝒰_bd, h𝒰_sharp, measurable_const, hcov, herm, fun ℰ hℰ ↦ ?_⟩
  have hℰ_empty : ℰ = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
    not_le_of_gt hrhs_lt ((h_err_lb ω).trans (hℰ ω hω 0))
  rw [hℰ_empty, measureReal_empty]
  norm_num

/-- **Concrete infinite-policy-class (`PiSet.Infinite`) witness** instantiating `IsConstForwardERM`,
a non-Dirac probability measure `D`, and `forward_nonfinite_generalization_bound`: on `X = ℝ` and
`U = ℝ`, with `D = (1 / 2) • δ₀ + (1 / 2) • δ₁`, the uncountable bounded constant-action policy
class `PiSet = {π | ∃ c ∈ Set.Icc (-1 : ℝ) 1, π = fun _ ↦ c}` is infinite, contains `πStar = 0`,
satisfies `ProbabilityTheory.uniformLinfCoveringNumber ((16 : ℝ≥0)⁻¹) ℒ (2 * 16) ≤ 9`, admits a
measurable stagewise ERM selector `πHat`, and yields a non-vacuous generalization bound on an event
`ℰ` of probability at least `3 / 4`. -/
theorem exists_infinite_policyClass_constForwardERM_witness :
    ∃ (D : Measure ℝ) (_ : IsProbabilityMeasure D)
      (F : ℝ → ℝ → ℝ) (PiSet : Set (ℝ → ℝ)) (πStar : ℝ → ℝ) (𝒰 : Set ℝ)
      (πHat : (∀ _ : Fin 2, Fin 16 → ℝ) → Fin 2 → (ℝ → ℝ)),
      (∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ 0 < D {x₁} ∧ 0 < D {x₂}) ∧
      PiSet.Infinite ∧
      πStar ∈ PiSet ∧
      (∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰) ∧
      (∀ u ∈ 𝒰, ‖u‖ ≤ (1 : ℝ)) ∧
      ProbabilityTheory.uniformLinfCoveringNumber ((16 : ℝ≥0)⁻¹)
        {f : ℝ → ℝ | ∃ π ∈ PiSet, f = fun x ↦ ‖πStar x - π x‖ / (2 * (1 : ℝ))} (2 * 16) ≤ 9 ∧
      IsConstForwardERM F PiSet πStar 16 2 πHat ∧
      ∃ ℰ : Set (∀ _ : Fin 2, Fin 16 → ℝ),
        MeasurableSet ℰ ∧
        (3 / 4 : ℝ) ≤ (forwardConstTrainMeasure D 16 2).real ℰ ∧
        ∀ ω ∈ ℰ, ∀ t : Fin 2,
          ∫ x₀, ‖πStar (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1) -
              πHat ω t (policyRollout F (extendPolicy (πHat ω) πStar) x₀ t.1)‖ ∂D ≤
            30 * (1 : ℝ) * Real.log (10 * (9 : ℝ) / (1 / 8)) / ((16 : ℝ) - 1) := by
  let D : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hD_prob : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hD_nonDirac : ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ 0 < D {x₁} ∧ 0 < D {x₂} :=
    ⟨0, 1, zero_ne_one, by simp [D], by simp [D]⟩
  let F : ℝ → ℝ → ℝ := fun x u ↦ x + u
  let 𝒰 : Set ℝ := Set.Icc (-1 : ℝ) 1
  let PiSet : Set (ℝ → ℝ) := (fun (c : ℝ) (_ : ℝ) ↦ c) '' 𝒰
  let πStar : ℝ → ℝ := fun _ ↦ 0
  let πHat : (∀ _ : Fin 2, Fin 16 → ℝ) → Fin 2 → (ℝ → ℝ) := fun _ _ _ ↦ 0
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2) := measurable_fst.add measurable_snd
  have hStar_mem : πStar ∈ PiSet := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hPiSet_inf : PiSet.Infinite := by
    have hinj : Set.InjOn (fun (c : ℝ) (_ : ℝ) ↦ c) 𝒰 := fun c₁ _ c₂ _ h ↦ congrFun h 0
    have hIcc_inf : 𝒰.Infinite := Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)
    exact hIcc_inf.image hinj
  have hPiSet_u : ∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰 := by
    rintro _ ⟨c, hc, rfl⟩ _; exact hc
  have h𝒰_bd : ∀ u ∈ 𝒰, ‖u‖ ≤ (1 : ℝ) := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact hu
  let ℒ : Set (ℝ → ℝ) :=
    {f : ℝ → ℝ | ∃ π ∈ PiSet, f = fun x ↦ ‖πStar x - π x‖ / (2 * (1 : ℝ))}
  have hgrowth :
      ProbabilityTheory.uniformLinfCoveringNumber ((16 : ℝ≥0)⁻¹) ℒ (2 * 16) ≤ 9 := by
    rw [ProbabilityTheory.uniformLinfCoveringNumber_le_iff]
    intro xs
    let gPt : Fin 9 → (Fin (2 * 16) → ℝ) := fun k _ ↦ (k.1 : ℝ) / 16
    let A₀ : Set (Fin (2 * 16) → ℝ) := gPt '' Set.univ
    have hA₀_sub : A₀ ⊆ ProbabilityTheory.evalSet ℒ xs := by
      rintro _ ⟨k, -, rfl⟩
      have hk_le : (k.1 : ℝ) / 8 ≤ 1 := by
        have hk8 : k.1 ≤ 8 := Nat.le_of_lt_succ k.2
        have hkR : (k.1 : ℝ) ≤ 8 := by exact_mod_cast hk8
        linarith
      have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) / 8 := by positivity
      let πk : ℝ → ℝ := fun _ ↦ (k.1 : ℝ) / 8
      have hπk_mem : πk ∈ PiSet := ⟨(k.1 : ℝ) / 8, ⟨by linarith, hk_le⟩, rfl⟩
      refine ⟨fun x ↦ ‖πStar x - πk x‖ / (2 * 1), ⟨πk, hπk_mem, rfl⟩, ?_⟩
      ext i
      simp only [πStar, πk, gPt, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg hk_nn]
      ring
    have hA₀_cov : Metric.IsCover ((16 : ℝ≥0)⁻¹) (ProbabilityTheory.evalSet ℒ xs) A₀ := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      rintro _ ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
      have hc_abs : |c| ≤ 1 := abs_le.mpr hc
      let v : ℝ := |c| / 2
      have hv0 : 0 ≤ v := by dsimp [v]; positivity
      have hv_half : v ≤ 1 / 2 := by dsimp [v]; linarith
      let kNat : ℕ := min 8 ⌊16 * v⌋₊
      have hk_lt : kNat < 9 := Nat.lt_succ_of_le (Nat.min_le_left 8 _)
      refine Set.mem_iUnion₂.mpr ⟨gPt ⟨kNat, hk_lt⟩, ⟨⟨kNat, hk_lt⟩, Set.mem_univ _, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i
      have heq : (fun f i ↦ f (xs i)) (fun x ↦ ‖πStar x - c‖ / (2 * 1)) i = v := by
        simp only [πStar, zero_sub, norm_neg, Real.norm_eq_abs, mul_one, v]
      change |(fun f i ↦ f (xs i)) (fun x ↦ ‖πStar x - c‖ / (2 * 1)) i - gPt ⟨kNat, hk_lt⟩ i| ≤
        (((16 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)
      rw [heq]
      have h16v_le : 16 * v ≤ 8 := by linarith
      have hfl_le8 : ⌊16 * v⌋₊ ≤ 8 := Nat.floor_le_of_le h16v_le
      have hk_eq : kNat = ⌊16 * v⌋₊ := Nat.min_eq_right hfl_le8
      have hlo : (kNat : ℝ) ≤ 16 * v := by
        rw [hk_eq]; exact Nat.floor_le (by positivity)
      have hhi : 16 * v < (kNat : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.lt_floor_add_one (16 * v)
      have habs : |v - (kNat : ℝ) / 16| ≤ 1 / 16 := by rw [abs_le]; constructor <;> linarith
      simpa [gPt, NNReal.coe_inv, NNReal.coe_natCast] using habs
    have hcard : A₀.encard ≤ 9 :=
      (Set.encard_image_le gPt Set.univ).trans (by simp)
    exact (Metric.IsCover.coveringNumber_le_encard hA₀_sub hA₀_cov).trans hcard
  have herm : IsConstForwardERM F PiSet πStar 16 2 πHat := by
    rw [isConstForwardERM_iff]
    refine ⟨fun _ _ ↦ hStar_mem, fun _ _ _ _ ↦ rfl, fun t ω ↦ ?_, fun _ ↦ measurable_const⟩
    intro prev xs π _
    change empiricalImitationLoss πStar πStar xs ≤ empiricalImitationLoss πStar π xs
    rw [empiricalImitationLoss_self]
    exact empiricalImitationLoss_nonneg πStar π xs
  obtain ⟨ℰ, hℰ_meas, hℰ_prob, hℰ_bound⟩ :=
    forward_nonfinite_generalization_bound (D := D) hF_meas hStar_mem hPiSet_u h𝒰_bd
      zero_lt_one measurable_const (by norm_num : 16 ≤ 16) (by norm_num : 1 ≤ 9) hgrowth herm
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
  refine ⟨D, hD_prob, F, PiSet, πStar, 𝒰, πHat, hD_nonDirac, hPiSet_inf, hStar_mem, hPiSet_u,
    h𝒰_bd, hgrowth, herm, ℰ, hℰ_meas, ?_, hℰ_bound⟩
  linarith [hℰ_prob]

end NonFiniteGeneralization

end Papers.arxiv_2210_09206
