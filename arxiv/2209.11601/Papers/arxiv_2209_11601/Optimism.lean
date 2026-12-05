module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiu Hart, Yosef Rinott, "Posterior
   Probabilities: Dominance and Optimism", arXiv:2209.11601 (v1),
   https://arxiv.org/abs/2209.11601, DOI: https://doi.org/10.1016/j.econlet.2020.109352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11601.Defs

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Posterior Optimism, Prior Strengthening, and Pessimism

Complete formalization of Section 2 and its Supplementary Material proofs
and remarks from Sergiu Hart and Yosef Rinott, *"Posterior Probabilities: Dominance and
Optimism"*, `arXiv:2209.11601v1` (*Economics Letters* 194, September 2020, Article 109352),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_11601.motzkin_alternative`: Motzkin's homogeneous theorem of the
  alternative for one equality and two strict inequalities, derived from
  `Matrix.exists_mulVec_le_iff_not_exists_dual`.
* `Papers.arxiv_2209_11601.isGammaStrengthening_iff_exists_signal`: Bayesian pre-signal
  characterization of $\Gamma$-strengthening via an auxiliary finite signaling structure
  $(T, \tau)$ with constant likelihoods $b \ge c$ on $\Gamma$ and $\Gamma^c$.
* `Papers.arxiv_2209_11601.IsGammaStrengthening.isGammaOptimistic`,
  `Papers.arxiv_2209_11601.prop3_isGammaOptimistic_iff_isGammaStrengthening`: equivalence
  between $\Gamma$-optimism and $\Gamma$-strengthening when $0 < \pi(\Gamma) < 1$.
* `Papers.arxiv_2209_11601.remark_a_binary_fsd_sufficient`,
  `Papers.arxiv_2209_11601.isGammaOptimistic_iff_binary_fsd`: sufficiency and equivalence of
  first-order stochastic dominance across all binary signaling structures $S = \mathrm{Bool}$.
* `Papers.arxiv_2209_11601.IsGammaStrengthening.isGammaPessimistic_of_compl`,
  `Papers.arxiv_2209_11601.remark_b_isGammaPessimistic_iff`,
  `Papers.arxiv_2209_11601.remark_b_isGammaPessimistic_iff_exists_signal`: equivalence between
  $\Gamma$-pessimism, $\Gamma^c$-strengthening, and pre-signal updating with
  $0 \le b \le c \le 1$.
* `Papers.arxiv_2209_11601.remark_two_distinct_sets_eq_prior`,
  `Papers.arxiv_2209_11601.remark_two_distinct_sets_eq_prior_of_pos`: impossibility of
  nontrivial simultaneous optimism for two events differing on a set of positive prior
  probability.
* `Papers.arxiv_2209_11601.exists_nontrivial_isGammaOptimistic`: strict intermediate non-vacuity
  witness on `Bool` with $\pi' \ne \pi$ and $\pi' \ne \pi[|\Gamma]$.

## Source correspondence

* `2.tex`:
  - Lines 333–339: `isGammaStrengthening_iff_exists_signal`.
  - Lines 343–360: `IsGammaStrengthening.isGammaOptimistic`,
    `prop3_isGammaOptimistic_iff_isGammaStrengthening`, `exists_nontrivial_isGammaOptimistic`.
  - Lines 369–372: `remark_two_distinct_sets_eq_prior`,
    `remark_two_distinct_sets_eq_prior_of_pos`.
* `3.tex` (Supplementary Material):
  - Lines 118–170 (full proof of  and `eq:alt` at lines 151–156):
    `motzkin_alternative`, `prop3_isGammaOptimistic_iff_isGammaStrengthening`.
  - Lines 174–178 (Remark (a)): `remark_a_binary_fsd_sufficient`,
    `isGammaOptimistic_iff_binary_fsd`.
  - Lines 180–189 (Remark (b)): `IsGammaStrengthening.isGammaPessimistic_of_compl`,
    `remark_b_isGammaPessimistic_iff`, `remark_b_isGammaPessimistic_iff_exists_signal`.

## Formalization Notes

* **Two-set optimism remark (`2.tex:369–372`, `arXiv:2209.11601v1`)**: When the prior $\pi$
  assigns zero mass to some state $\theta_0$, two set-theoretically distinct events
  $\Gamma_1 \ne \Gamma_2$ differing only on $\pi$-null states satisfy
  $\pi^{\Gamma_1} = \pi^{\Gamma_2}$, allowing nontrivial common strengthenings
  $\widetilde{\pi} \ne \pi$ (`counterexample_two_sets_without_symmDiff_pos` in `Errata.lean`).
  The exact condition forcing $\widetilde{\pi} = \pi$ is $\pi(\Gamma_1 \triangle \Gamma_2) \ne 0$
  (`remark_two_distinct_sets_eq_prior`), which reduces to $\Gamma_1 \ne \Gamma_2$ whenever $\pi$
  has full support (`remark_two_distinct_sets_eq_prior_of_pos`).
-/

public section

namespace Papers.arxiv_2209_11601

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Matrix ProbabilityTheory

/-! ### Motzkin's Theorem of the Alternative -/

/-- Motzkin's homogeneous theorem of the alternative for one linear equality and two strict linear
inequalities on a finite coordinate space: there is no vector `x` satisfying `a ⬝ᵥ x = 0`,
`0 < b ⬝ᵥ x`, and `0 < c ⬝ᵥ x` if and only if some nontrivial nonnegative combination of `b` and
`c` plus a scalar multiple of `a` vanishes. -/
theorem motzkin_alternative {n : Type*} [Fintype n] (a b c : n → ℝ) :
    (¬ ∃ x : n → ℝ, a ⬝ᵥ x = 0 ∧ 0 < b ⬝ᵥ x ∧ 0 < c ⬝ᵥ x) ↔
      ∃ y z w : ℝ, 0 ≤ z ∧ 0 ≤ w ∧ (0 < z ∨ 0 < w) ∧ y • a + z • b + w • c = 0 := by
  constructor
  · intro hno
    let D : Matrix (Fin 4) n ℝ := Matrix.of ![a, -a, -b, -c]
    let d : Fin 4 → ℝ := ![0, 0, -1, -1]
    have hfeas : ¬ ∃ x : n → ℝ, D *ᵥ x ≤ d := by
      rintro ⟨x, hx⟩
      have h0 : a ⬝ᵥ x ≤ 0 := hx 0
      have h1 : (-a) ⬝ᵥ x ≤ 0 := hx 1
      have h2 : (-b) ⬝ᵥ x ≤ -1 := hx 2
      have h3 : (-c) ⬝ᵥ x ≤ -1 := hx 3
      rw [neg_dotProduct] at h1 h2 h3
      exact hno ⟨x, by linarith, by linarith, by linarith⟩
    obtain ⟨u, hu, hDu, hud⟩ : ∃ u : Fin 4 → ℝ, 0 ≤ u ∧ Dᵀ *ᵥ u = 0 ∧ u ⬝ᵥ d < 0 :=
      Classical.not_not.1 ((D.exists_mulVec_le_iff_not_exists_dual d).mpr.mt hfeas)
    have hud_sum : 0 < u 2 + u 3 := by
      simp only [d, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hud
      linarith
    have hpos : 0 < u 2 ∨ 0 < u 3 := by by_contra! hle; linarith [hle.1, hle.2]
    refine ⟨u 1 - u 0, u 2, u 3, hu 2, hu 3, hpos, ?_⟩
    ext j
    have hj := congrFun hDu j
    simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.zero_apply] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  · rintro ⟨y, z, w, hz, hw, hzw, hcomb⟩ ⟨x, hax, hbx, hcx⟩
    have hdot : (y • a + z • b + w • c) ⬝ᵥ x = 0 := by rw [hcomb, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hax, mul_zero, zero_add] at hdot
    rcases hzw with hz_pos | hw_pos
    · linarith [mul_pos hz_pos hbx, mul_nonneg hw hcx.le]
    · linarith [mul_nonneg hz hbx.le, mul_pos hw_pos hcx]

/-! ### Finite Discrete Measure and Binary Kernel Helpers -/

section Helpers

private lemma measureReal_eq_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    μ.real A = ∑ a : α, A.indicator (fun a ↦ μ.real {a}) a := by
  classical
  have hA : A = ⋃ a ∈ Finset.univ.filter (· ∈ A), ({a} : Set α) := by ext x; simp
  have hdisj :
      (Finset.univ.filter (· ∈ A) : Set α).PairwiseDisjoint (fun a ↦ ({a} : Set α)) :=
    fun x _ y _ hxy ↦ disjoint_singleton.2 hxy
  have hm : μ A = ∑ a ∈ Finset.univ.filter (· ∈ A), μ {a} := by
    conv_lhs => rw [hA]
    exact measure_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton a
  rw [measureReal_def, hm, ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ {a}, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, measureReal_def]

private lemma probReal_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  have h := measureReal_eq_sum_singletons μ univ
  simp only [probReal_univ, indicator_univ] at h
  exact h.symm

private lemma probReal_add_compl {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    μ.real A + μ.real Aᶜ = 1 := by
  classical
  let _ := Fintype.ofFinite α
  rw [measureReal_eq_sum_singletons, measureReal_eq_sum_singletons, ← Finset.sum_add_distrib,
    ← probReal_sum_singletons μ]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

private lemma exists_mem_pos_of_measureReal_pos {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] {A : Set α}
    (hA : 0 < μ.real A) :
    ∃ a ∈ A, 0 < μ.real {a} := by
  classical
  let _ := Fintype.ofFinite α
  by_contra! hle
  rw [measureReal_eq_sum_singletons] at hA
  have h0 : ∑ a : α, A.indicator (fun a ↦ μ.real {a}) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      by_cases ha : a ∈ A
      · simp [ha, le_antisymm (hle a ha) measureReal_nonneg]
      · simp [ha]
  linarith

private lemma comp_apply_singleton_real {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ] (s : S) :
    (σ ∘ₘ π).real {s} = ∑ θ : Θ, π.real {θ} * (σ θ).real {s} := by
  have hsum : (σ ∘ₘ π) {s} = ∑ θ : Θ, π {θ} * σ θ {s} := by
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton s),
      tsum_fintype]
    simp [smul_eq_mul]
  rw [measureReal_def, hsum, ENNReal.toReal_sum fun θ _ ↦
    ENNReal.mul_ne_top (measure_ne_top π _) (measure_ne_top (σ θ) _)]
  exact Finset.sum_congr rfl fun θ _ ↦ ENNReal.toReal_mul

private lemma cond_apply_singleton_real {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (A : Set α) (z : α) :
    (μ[|A]).real {z} = A.indicator (fun w ↦ μ.real {w} / μ.real A) z := by
  classical
  rw [measureReal_def, cond_apply' (measurableSet_singleton z), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  by_cases hz : z ∈ A
  · simp [hz, measureReal_def, div_eq_inv_mul]
  · have hinter : A ∩ {z} = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hw rfl
      exact hz hw
    simp [hz, hinter]

private lemma posteriorLaw_real_eq_mul_of_signal {Θ S : Type*} [Finite S]
    [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) (σ : Kernel Θ S) (Γ : Set Θ)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ → ℝ)
    (hsig : ∀ s : S, ν.real {s} = g (posteriorProb π σ Γ s) * μ.real {s}) (q : ℝ) :
    (posteriorLaw π σ Γ ν).real {q} = g q * (posteriorLaw π σ Γ μ).real {q} := by
  let _ := Fintype.ofFinite S
  rw [posteriorLaw_apply_singleton, posteriorLaw_apply_singleton, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : posteriorProb π σ Γ s = q <;> simp [hs, hsig s]

private lemma bool_posteriorLaw_support {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) (σ : Kernel Θ Bool) (Γ : Set Θ) (μ : Measure Bool) :
    (posteriorLaw π σ Γ μ)
      ({posteriorProb π σ Γ false, posteriorProb π σ Γ true} : Set ℝ)ᶜ = 0 := by
  have hsupp_eq : (Finset.image (posteriorProb π σ Γ) (Finset.univ : Finset Bool) : Set ℝ) =
      ({posteriorProb π σ Γ false, posteriorProb π σ Γ true} : Set ℝ) := by
    ext q
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range, Bool.exists_bool,
      mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  rw [← hsupp_eq]; exact posteriorLaw_support_image π σ Γ μ

private lemma bool_posteriorLaw_atom {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) (σ : Kernel Θ Bool) (Γ : Set Θ) (μ : Measure Bool) [IsFiniteMeasure μ]
    {b : Bool} (hne : posteriorProb π σ Γ (!b) ≠ posteriorProb π σ Γ b) :
    (posteriorLaw π σ Γ μ).real {posteriorProb π σ Γ b} = μ.real {b} := by
  rw [posteriorLaw_apply_singleton, Fintype.sum_bool]
  cases b
  · simp [show posteriorProb π σ Γ true ≠ posteriorProb π σ Γ false from hne]
  · simp [show posteriorProb π σ Γ false ≠ posteriorProb π σ Γ true from hne]

private noncomputable def binaryKernel {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (p : Θ → ℝ) : Kernel Θ Bool where
  toFun θ :=
    ENNReal.ofReal (1 - p θ) • Measure.dirac false +
      ENNReal.ofReal (p θ) • Measure.dirac true
  measurable' := measurable_of_finite _

private lemma isMarkovKernel_binaryKernel {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {p : Θ → ℝ}
    (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∀ θ, p θ ≤ 1) :
    IsMarkovKernel (binaryKernel p) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  change (ENNReal.ofReal (1 - p θ) • Measure.dirac false +
    ENNReal.ofReal (p θ) • Measure.dirac true) univ = 1
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
    mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 (hp1 θ)) (hp0 θ), sub_add_cancel,
    ENNReal.ofReal_one]

private lemma binaryKernel_real_true {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {p : Θ → ℝ} (hp0 : ∀ θ, 0 ≤ p θ) (θ : Θ) :
    (binaryKernel p θ).real {true} = p θ := by
  change (ENNReal.ofReal (1 - p θ) • Measure.dirac false +
    ENNReal.ofReal (p θ) • Measure.dirac true).real {true} = p θ
  rw [measureReal_def, add_apply, smul_apply, smul_apply]; simp [hp0 θ]

private noncomputable def pertKernel {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (x : Θ → ℝ) : Kernel Θ Bool :=
  binaryKernel fun θ ↦ 1 / 2 + x θ

private lemma isMarkovKernel_pertKernel {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {x : Θ → ℝ} (hx : ∀ θ, |x θ| ≤ 1 / 2) :
    IsMarkovKernel (pertKernel x) :=
  isMarkovKernel_binaryKernel
    (fun θ ↦ by linarith [(abs_le.1 (hx θ)).1])
    (fun θ ↦ by linarith [(abs_le.1 (hx θ)).2])

private lemma pertKernel_comp_true {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] {x : Θ → ℝ}
    (hx : ∀ θ, |x θ| ≤ 1 / 2) :
    (pertKernel x ∘ₘ μ).real {true} = 1 / 2 + ∑ θ : Θ, μ.real {θ} * x θ := by
  have _ : IsMarkovKernel (pertKernel x) := isMarkovKernel_pertKernel hx
  have htrue : ∀ θ, (pertKernel x θ).real {true} = 1 / 2 + x θ :=
    binaryKernel_real_true fun θ ↦ by linarith [(abs_le.1 (hx θ)).1]
  rw [comp_apply_singleton_real]
  have hsplit : (∑ θ : Θ, μ.real {θ} * (pertKernel x θ).real {true}) =
      (1 / 2) * (∑ θ : Θ, μ.real {θ}) + ∑ θ : Θ, μ.real {θ} * x θ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ ↦ by rw [htrue θ]; ring
  rw [hsplit, probReal_sum_singletons μ]; ring

private lemma pertKernel_comp_false {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] {x : Θ → ℝ}
    (hx : ∀ θ, |x θ| ≤ 1 / 2) :
    (pertKernel x ∘ₘ μ).real {false} = 1 / 2 - ∑ θ : Θ, μ.real {θ} * x θ := by
  have _ : IsMarkovKernel (pertKernel x) := isMarkovKernel_pertKernel hx
  have hsum := probReal_sum_singletons (pertKernel x ∘ₘ μ)
  rw [Fintype.sum_bool, pertKernel_comp_true μ hx] at hsum; linarith

private lemma pertKernel_posteriorProb_true {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π : Measure Θ) [IsProbabilityMeasure π] (Γ : Set Θ) {x : Θ → ℝ}
    (hx : ∀ θ, |x θ| ≤ 1 / 2) (hx_π : ∑ θ : Θ, π.real {θ} * x θ = 0) :
    posteriorProb π (pertKernel x) Γ true =
      π.real Γ + 2 * ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * x θ) θ := by
  have _ : IsMarkovKernel (pertKernel x) := isMarkovKernel_pertKernel hx
  have htrue : ∀ θ, (pertKernel x θ).real {true} = 1 / 2 + x θ :=
    binaryKernel_real_true fun θ ↦ by linarith [(abs_le.1 (hx θ)).1]
  have hm := pertKernel_comp_true π hx
  rw [hx_π, add_zero] at hm
  rw [posteriorProb_eq_sum, hm, measureReal_eq_sum_singletons π Γ]
  have hnum : (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (pertKernel x θ).real {true}) θ) =
      (1 / 2) * (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ}) θ) +
        ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * x θ) θ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : θ ∈ Γ
    · simp only [hθ, indicator_of_mem, htrue θ]; ring
    · simp [hθ]
  rw [hnum]; ring

private lemma pertKernel_posteriorProb_false {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π : Measure Θ) [IsProbabilityMeasure π] (Γ : Set Θ) {x : Θ → ℝ}
    (hx : ∀ θ, |x θ| ≤ 1 / 2) (hx_π : ∑ θ : Θ, π.real {θ} * x θ = 0) :
    posteriorProb π (pertKernel x) Γ false =
      π.real Γ - 2 * ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * x θ) θ := by
  have _ : IsMarkovKernel (pertKernel x) := isMarkovKernel_pertKernel hx
  have hsum : ∀ θ, (pertKernel x θ).real {true} + (pertKernel x θ).real {false} = 1 := fun θ ↦ by
    simpa [Fintype.sum_bool] using probReal_sum_singletons (pertKernel x θ)
  have hm_t := pertKernel_comp_true π hx; rw [hx_π, add_zero] at hm_t
  have hm_f := pertKernel_comp_false π hx; rw [hx_π, sub_zero] at hm_f
  have hadd : posteriorProb π (pertKernel x) Γ false + posteriorProb π (pertKernel x) Γ true =
      2 * π.real Γ := by
    rw [posteriorProb_eq_sum, posteriorProb_eq_sum, hm_f, hm_t, ← add_div,
      measureReal_eq_sum_singletons π Γ, ← Finset.sum_add_distrib]
    have hnum : (∑ θ : Θ, (Γ.indicator (fun θ ↦ π.real {θ} * (pertKernel x θ).real {false}) θ +
        Γ.indicator (fun θ ↦ π.real {θ} * (pertKernel x θ).real {true}) θ)) =
        ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ}) θ :=
      Finset.sum_congr rfl fun θ _ ↦ by
        by_cases hθ : θ ∈ Γ
        · simp only [hθ, indicator_of_mem, ← mul_add]; rw [add_comm, hsum θ, mul_one]
        · simp [hθ]
    rw [hnum]; ring
  linarith [pertKernel_posteriorProb_true π Γ hx hx_π]

end Helpers

/-! ### Bayesian Pre-Signal Characterization of $\Gamma$-Strengthening -/

/-- For probability measures `π` and `π'` on a finite discrete state space `Θ` with `π Γ ≠ 0`,
`π'` is a `Γ`-strengthening of `π` if and only if `π'` arises by Bayesian updating of `π` on a
positive-probability signal `t₀` from a finite signaling structure `(T, τ)` assigning constant
likelihood `b` to states in `Γ` and `c` to states outside `Γ` with `0 ≤ c ≤ b ≤ 1`. -/
theorem isGammaStrengthening_iff_exists_signal {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ : Set Θ} (hΓ : π Γ ≠ 0) :
    IsGammaStrengthening π π' Γ ↔
      ∃ (T : Type) (_ : Finite T) (_ : MeasurableSpace T) (_ : MeasurableSingletonClass T)
        (τ : Kernel Θ T) (_ : IsMarkovKernel τ) (t₀ : T) (b c : ℝ),
        0 ≤ c ∧ c ≤ b ∧ b ≤ 1 ∧
        (∀ θ ∈ Γ, (τ θ).real {t₀} = b) ∧
        (∀ θ ∉ Γ, (τ θ).real {t₀} = c) ∧
        (τ ∘ₘ π) {t₀} ≠ 0 ∧
        (∀ θ : Θ, π'.real {θ} = π.real {θ} * (τ θ).real {t₀} / (τ ∘ₘ π).real {t₀}) := by
  classical
  let _ := Fintype.ofFinite Θ
  have hp_pos : 0 < π.real Γ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΓ (measure_ne_top π Γ)
  have hp_compl_sum : π.real Γ + π.real Γᶜ = 1 := probReal_add_compl π Γ
  have hp_le_one : π.real Γ ≤ 1 := by linarith [measureReal_nonneg (μ := π) (s := Γᶜ)]
  rw [isGammaStrengthening_iff_real]
  constructor
  · rintro ⟨a, ⟨ha0, ha1⟩, hπ'⟩
    let D : ℝ := a + (1 - a) * π.real Γ
    have hD_pos : 0 < D := by
      have hDeq : D = π.real Γ + a * (1 - π.real Γ) := by simp only [D]; ring
      rw [hDeq]; nlinarith
    have hD_ne : a + (1 - a) * π.real Γ ≠ 0 := hD_pos.ne'
    let c : ℝ := (1 - a) * π.real Γ / D
    have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (sub_nonneg.2 ha1) hp_pos.le) hD_pos.le
    have hc1 : c ≤ 1 := by
      rw [div_le_one hD_pos]; change (1 - a) * π.real Γ ≤ a + (1 - a) * π.real Γ; linarith
    let f : Θ → ℝ := fun θ ↦ if θ ∈ Γ then 1 else c
    have hf0 : ∀ θ, 0 ≤ f θ := fun θ ↦ by by_cases hθ : θ ∈ Γ <;> simp [f, hθ, hc0]
    have hf1 : ∀ θ, f θ ≤ 1 := fun θ ↦ by by_cases hθ : θ ∈ Γ <;> simp [f, hθ, hc1]
    let τ : Kernel Θ Bool := binaryKernel f
    have hτ_markov : IsMarkovKernel τ := isMarkovKernel_binaryKernel hf0 hf1
    have _ : IsMarkovKernel τ := hτ_markov
    have hτ_val : ∀ θ, (τ θ).real {true} = f θ := binaryKernel_real_true hf0
    have hmarg : (τ ∘ₘ π).real {true} = π.real Γ / D := by
      rw [comp_apply_singleton_real]
      have hsplit : (∑ θ : Θ, π.real {θ} * (τ θ).real {true}) = π.real Γ + c * π.real Γᶜ := by
        rw [measureReal_eq_sum_singletons π Γ, measureReal_eq_sum_singletons π Γᶜ,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [hτ_val θ]; by_cases hθ : θ ∈ Γ <;> simp [f, hθ, mul_comm]
      have hcompl : π.real Γᶜ = 1 - π.real Γ := by linarith
      rw [hsplit, hcompl, show c = (1 - a) * π.real Γ / D from rfl, div_mul_eq_mul_div,
        add_div' _ _ _ hD_pos.ne']
      congr 1; simp only [D]; ring
    have hmarg_pos : 0 < (τ ∘ₘ π).real {true} := by rw [hmarg]; exact div_pos hp_pos hD_pos
    have hmarg_nz : (τ ∘ₘ π) {true} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hmarg_pos
    refine ⟨Bool, inferInstance, inferInstance, inferInstance, τ, hτ_markov, true, 1, c,
      hc0, hc1, le_rfl, fun θ hθ ↦ by simp [hτ_val θ, f, hθ],
      fun θ hθ ↦ by simp [hτ_val θ, f, hθ], hmarg_nz, fun θ ↦ ?_⟩
    rw [hπ' θ, cond_apply_singleton_real, hmarg, hτ_val θ]
    by_cases hθ : θ ∈ Γ
    · simp only [f, hθ, ↓reduceIte, indicator_of_mem, D]; field_simp [hp_pos.ne', hD_ne]
    · simp only [f, hθ, ↓reduceIte, not_false_eq_true, indicator_of_notMem, mul_zero, zero_add,
        c, D]
      field_simp [hp_pos.ne', hD_ne]
  · rintro ⟨T, _, _, _, τ, hτ_markov, t₀, b, c, hc0, hcb, _, hbΓ, hcΓ, hmarg_nz, hπ'⟩
    have _ : IsMarkovKernel τ := hτ_markov
    let M : ℝ := (τ ∘ₘ π).real {t₀}
    have hM_pos : 0 < M := by
      change 0 < (τ ∘ₘ π).real {t₀}; rw [measureReal_def]
      exact ENNReal.toReal_pos hmarg_nz (measure_ne_top _ _)
    have hM_eq : M = b * π.real Γ + c * π.real Γᶜ := by
      change (τ ∘ₘ π).real {t₀} = b * π.real Γ + c * π.real Γᶜ
      rw [comp_apply_singleton_real, measureReal_eq_sum_singletons π Γ,
        measureReal_eq_sum_singletons π Γᶜ, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ ↦ by
        by_cases hθ : θ ∈ Γ <;> simp [hθ, hbΓ, hcΓ, mul_comm]
    have hMc : M - c = (b - c) * π.real Γ := by
      rw [hM_eq, show π.real Γᶜ = 1 - π.real Γ by linarith]; ring
    let a : ℝ := (M - c) / M
    have ha0 : 0 ≤ a :=
      div_nonneg (by rw [hMc]; exact mul_nonneg (sub_nonneg.2 hcb) hp_pos.le) hM_pos.le
    have ha1 : a ≤ 1 := by change (M - c) / M ≤ 1; rw [div_le_one hM_pos]; linarith
    refine ⟨a, ⟨ha0, ha1⟩, fun θ ↦ ?_⟩
    rw [hπ' θ, cond_apply_singleton_real]
    by_cases hθ : θ ∈ Γ
    · simp only [hθ, indicator_of_mem, hbΓ θ hθ]
      change π.real {θ} * b / M = a * (π.real {θ} / π.real Γ) + (1 - a) * π.real {θ}
      have ha_sub : 1 - a = c / M := by simp only [a]; field_simp [hM_pos.ne']; ring
      rw [ha_sub]; simp only [a, hMc]; field_simp [hM_pos.ne', hp_pos.ne']; ring
    · simp only [hθ, not_false_eq_true, indicator_of_notMem, mul_zero, zero_add, hcΓ θ hθ]
      change π.real {θ} * c / M = (1 - a) * π.real {θ}
      simp only [a]; field_simp [hM_pos.ne']; ring

/-! ### Equivalence of $\Gamma$-Optimism and $\Gamma$-Strengthening -/

section OptimismEquivalence

/-- Every `Γ`-strengthening of `π` (with `0 < π.real Γ`) is `Γ`-optimistic relative to `π`. -/
theorem IsGammaStrengthening.isGammaOptimistic {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    {Γ : Set Θ} (hΓ_pos : 0 < π.real Γ) (h : IsGammaStrengthening π π' Γ) :
    IsGammaOptimistic π π' Γ := by
  let _ := Fintype.ofFinite Θ
  obtain ⟨a, ⟨ha0, _⟩, hπ'⟩ := (isGammaStrengthening_iff_real π π' Γ).1 h
  rw [isGammaOptimistic_iff]
  intro S _ _ _ σ hσ
  let _ := Fintype.ofFinite S
  have _ : IsMarkovKernel σ := hσ
  have hmarg : ∀ s : S,
      (σ ∘ₘ π').real {s} =
        (a / π.real Γ * posteriorProb π σ Γ s + (1 - a)) * (σ ∘ₘ π).real {s} := fun s ↦ by
    have hsum : (σ ∘ₘ π').real {s} =
        a * (σ ∘ₘ π[|Γ]).real {s} + (1 - a) * (σ ∘ₘ π).real {s} := by
      rw [comp_apply_singleton_real, comp_apply_singleton_real, comp_apply_singleton_real,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ ↦ by rw [hπ' θ]; ring
    have hcond : (σ ∘ₘ π[|Γ]).real {s} =
        posteriorProb π σ Γ s * (σ ∘ₘ π).real {s} / π.real Γ := by
      rw [eq_div_iff hΓ_pos.ne', mul_comm, ← posteriorProb_mul_signal_eq π σ Γ s]
    rw [hsum, hcond]; ring
  have hlaw := posteriorLaw_real_eq_mul_of_signal π σ Γ (σ ∘ₘ π) (σ ∘ₘ π')
    (fun q ↦ a / π.real Γ * q + (1 - a)) hmarg
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  rw [hlaw x, hlaw y]
  have hcoef : 0 ≤ a / π.real Γ := div_nonneg ha0 hΓ_pos.le
  have hφ : a / π.real Γ * x + (1 - a) ≤ a / π.real Γ * y + (1 - a) := by nlinarith
  have hprod : 0 ≤ (posteriorLaw π σ Γ (σ ∘ₘ π)).real {x} *
      (posteriorLaw π σ Γ (σ ∘ₘ π)).real {y} :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  nlinarith

private lemma isGammaStrengthening_of_perturbation {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {A : Set Θ} (hA_pos : 0 < π.real A) (hA_lt : π.real A < 1)
    (hpert : ∀ x : Θ → ℝ, (∀ θ, |x θ| ≤ 1 / 2) →
      (∑ θ : Θ, π.real {θ} * x θ = 0) →
      0 < (∑ θ : Θ, A.indicator (fun θ ↦ π.real {θ} * x θ) θ) →
      0 ≤ ∑ θ : Θ, π'.real {θ} * x θ) :
    IsGammaStrengthening π π' A := by
  classical
  have hno : ¬ ∃ x : Θ → ℝ,
      pmfVec π ⬝ᵥ x = 0 ∧ 0 < pmfVec (π[|A]) ⬝ᵥ x ∧ 0 < (-pmfVec π') ⬝ᵥ x := by
    rintro ⟨x, hπx, hAx, hπ'x⟩
    let K : ℝ := 2 * (1 + ∑ θ : Θ, |x θ|)
    have hsum_nn : 0 ≤ ∑ θ : Θ, |x θ| := Finset.sum_nonneg fun θ _ ↦ abs_nonneg (x θ)
    have hK_pos : 0 < K := by positivity
    let x' : Θ → ℝ := fun θ ↦ x θ / K
    have hx'_bdd : ∀ θ, |x' θ| ≤ 1 / 2 := fun θ ↦ by
      have hle : |x θ| ≤ ∑ θ' : Θ, |x θ'| :=
        Finset.single_le_sum (fun θ' _ ↦ abs_nonneg (x θ')) (Finset.mem_univ θ)
      rw [show x' θ = x θ / K from rfl, abs_div, abs_of_pos hK_pos, div_le_iff₀ hK_pos]
      change |x θ| ≤ 1 / 2 * (2 * (1 + ∑ θ' : Θ, |x θ'|)); linarith
    have hx'_π : ∑ θ : Θ, π.real {θ} * x' θ = 0 := by
      have h1 : (∑ θ : Θ, π.real {θ} * x' θ) = (pmfVec π ⬝ᵥ x) / K := by
        simp only [x', dotProduct, pmfVec_apply]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun θ _ ↦ (mul_div_assoc _ _ _).symm
      rw [h1, hπx, zero_div]
    have hx'_A : 0 < ∑ θ : Θ, A.indicator (fun θ ↦ π.real {θ} * x' θ) θ := by
      have hcond_dot : pmfVec (π[|A]) ⬝ᵥ x =
          (∑ θ : Θ, A.indicator (fun θ ↦ π.real {θ} * x θ) θ) / π.real A := by
        rw [dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [pmfVec_apply, cond_apply_singleton_real]
        by_cases hθ : θ ∈ A <;> simp [hθ, div_mul_eq_mul_div]
      rw [hcond_dot, div_pos_iff_of_pos_right hA_pos] at hAx
      have hscale : (∑ θ : Θ, A.indicator (fun θ ↦ π.real {θ} * x' θ) θ) =
          (∑ θ : Θ, A.indicator (fun θ ↦ π.real {θ} * x θ) θ) / K := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun θ _ ↦ by
          by_cases hθ : θ ∈ A <;> simp [x', hθ, mul_div_assoc]
      rw [hscale]; exact div_pos hAx hK_pos
    have hge := hpert x' hx'_bdd hx'_π hx'_A
    have hscale' : (∑ θ : Θ, π'.real {θ} * x' θ) = (pmfVec π' ⬝ᵥ x) / K := by
      simp only [x', dotProduct, pmfVec_apply]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun θ _ ↦ (mul_div_assoc _ _ _).symm
    rw [hscale', div_nonneg_iff] at hge
    have hπ'x_pos : 0 < -(pmfVec π' ⬝ᵥ x) := by
      simpa [dotProduct, Finset.sum_neg_distrib] using hπ'x
    rcases hge with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  obtain ⟨y, z, w, hz, hw, hzw, hcomb⟩ :=
    (motzkin_alternative (pmfVec π) (pmfVec (π[|A])) (-pmfVec π')).1 hno
  have hpt : ∀ θ : Θ, y * π.real {θ} + z * (π[|A]).real {θ} = w * π'.real {θ} := fun θ ↦ by
    have hθ := congrFun hcomb θ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul,
      pmfVec_apply] at hθ
    linarith
  have hAc_pos : 0 < π.real Aᶜ := by linarith [probReal_add_compl π A]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_pos⟩ := exists_mem_pos_of_measureReal_pos hAc_pos
  have hy_nn : 0 ≤ y := by
    have h0 := hpt θ₀
    have hnot : θ₀ ∉ A := hθ₀_mem
    rw [cond_apply_singleton_real, indicator_of_notMem hnot, mul_zero, add_zero] at h0
    have hrhs : 0 ≤ w * π'.real {θ₀} := mul_nonneg hw measureReal_nonneg
    rw [← h0] at hrhs
    exact nonneg_of_mul_nonneg_left hrhs hθ₀_pos
  have hw_pos : 0 < w := by
    rcases hw.eq_or_lt with rfl | hw_pos
    · have hz_pos : 0 < z := hzw.resolve_right (lt_irrefl 0)
      obtain ⟨θ₁, hθ₁_mem, hθ₁_pos⟩ := exists_mem_pos_of_measureReal_pos hA_pos
      have h1 := hpt θ₁
      have hcond1 : 0 < (π[|A]).real {θ₁} := by
        rw [cond_apply_singleton_real, indicator_of_mem hθ₁_mem]
        exact div_pos hθ₁_pos hA_pos
      linarith [mul_nonneg hy_nn hθ₁_pos.le, mul_pos hz_pos hcond1]
    · exact hw_pos
  let a : ℝ := z / w
  let a' : ℝ := y / w
  have ha0 : 0 ≤ a := div_nonneg hz hw_pos.le
  have ha'0 : 0 ≤ a' := div_nonneg hy_nn hw_pos.le
  have hlin : ∀ θ : Θ, π'.real {θ} = a * (π[|A]).real {θ} + a' * π.real {θ} := fun θ ↦ by
    have hθ := hpt θ; simp only [a, a']; field_simp [hw_pos.ne']; linarith
  have hA_nz : π A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hA_pos
  have _ : IsProbabilityMeasure (π[|A]) := cond_isProbabilityMeasure hA_nz
  have hsum1 : a + a' = 1 := by
    have htot : (∑ θ : Θ, π'.real {θ}) =
        a * (∑ θ : Θ, (π[|A]).real {θ}) + a' * (∑ θ : Θ, π.real {θ}) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ ↦ hlin θ
    rw [probReal_sum_singletons π', probReal_sum_singletons (π[|A]),
      probReal_sum_singletons π] at htot
    linarith
  rw [isGammaStrengthening_iff_real]
  refine ⟨a, ⟨ha0, by linarith⟩, fun θ ↦ ?_⟩
  rw [hlin θ, show a' = 1 - a by linarith]

/-- If first-order stochastic dominance `(Q_Γ, ℙ) ≤_st (Q_Γ, ℙ')` holds for every binary Markov
kernel `σ : Kernel Θ Bool` when `0 < π.real Γ < 1`, then `π'` is a `Γ`-strengthening of `π` and
`π'` is `Γ`-optimistic relative to `π`. -/
theorem remark_a_binary_fsd_sufficient {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ : Set Θ} (hΓ_pos : 0 < π.real Γ) (hΓ_lt : π.real Γ < 1)
    (hfsd : ∀ σ : Kernel Θ Bool, IsMarkovKernel σ →
      IsStochasticallyDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π'))) :
    IsGammaStrengthening π π' Γ ∧ IsGammaOptimistic π π' Γ := by
  let _ := Fintype.ofFinite Θ
  have hstr : IsGammaStrengthening π π' Γ := by
    refine isGammaStrengthening_of_perturbation π π' hΓ_pos hΓ_lt fun x hx_bdd hx_π hx_Γ ↦ ?_
    let σ : Kernel Θ Bool := pertKernel x
    have hσ : IsMarkovKernel σ := isMarkovKernel_pertKernel hx_bdd
    have _ : IsMarkovKernel σ := hσ
    have hv₁_eq := pertKernel_posteriorProb_false π Γ hx_bdd hx_π
    have hv₂_eq := pertKernel_posteriorProb_true π Γ hx_bdd hx_π
    have hv_lt : posteriorProb π σ Γ false < posteriorProb π σ Γ true := by
      change posteriorProb π (pertKernel x) Γ false < posteriorProb π (pertKernel x) Γ true
      linarith
    have hle_v₂ := ((lawLRDominated_binary_tfae hv_lt
      (bool_posteriorLaw_support π σ Γ (σ ∘ₘ π))
      (bool_posteriorLaw_support π σ Γ (σ ∘ₘ π'))).out 3 2).1 (hfsd σ hσ)
    rw [bool_posteriorLaw_atom π σ Γ (σ ∘ₘ π) (b := true) hv_lt.ne,
      bool_posteriorLaw_atom π σ Γ (σ ∘ₘ π') (b := true) hv_lt.ne] at hle_v₂
    change (pertKernel x ∘ₘ π).real {true} ≤ (pertKernel x ∘ₘ π').real {true} at hle_v₂
    linarith [pertKernel_comp_true π hx_bdd, pertKernel_comp_true π' hx_bdd]
  exact ⟨hstr, hstr.isGammaOptimistic hΓ_pos⟩

/-- For probability measures `π` and `π'` on a finite discrete state space `Θ` and an event
`Γ ⊆ Θ` with `0 < π.real Γ < 1`, Carroll (`π'`) is `Γ`-optimistic relative to Alice (`π`) if and
only if `π'` is a `Γ`-strengthening of `π`. -/
theorem prop3_isGammaOptimistic_iff_isGammaStrengthening {Θ : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ : Set Θ} (hΓ_pos : 0 < π.real Γ) (hΓ_lt : π.real Γ < 1) :
    IsGammaOptimistic π π' Γ ↔ IsGammaStrengthening π π' Γ := by
  refine ⟨fun hopt ↦ (remark_a_binary_fsd_sufficient π π' hΓ_pos hΓ_lt fun σ hσ ↦ ?_).1,
    fun hstr ↦ hstr.isGammaOptimistic hΓ_pos⟩
  have _ : IsMarkovKernel σ := hσ
  exact (isGammaOptimistic_iff.1 hopt σ hσ).isStochasticallyDominated_of_support
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π))
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π'))

/-- `Γ`-optimism across all finite signaling structures in the likelihood-ratio order is
equivalent to first-order stochastic dominance across all binary signaling structures
`Kernel Θ Bool` whenever `0 < π.real Γ < 1`. -/
theorem isGammaOptimistic_iff_binary_fsd {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ : Set Θ} (hΓ_pos : 0 < π.real Γ) (hΓ_lt : π.real Γ < 1) :
    IsGammaOptimistic π π' Γ ↔
      ∀ σ : Kernel Θ Bool, IsMarkovKernel σ →
        IsStochasticallyDominated
          (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π')) := by
  refine ⟨fun hopt σ hσ ↦ ?_,
    fun hfsd ↦ (remark_a_binary_fsd_sufficient π π' hΓ_pos hΓ_lt hfsd).2⟩
  have _ : IsMarkovKernel σ := hσ
  exact (isGammaOptimistic_iff.1 hopt σ hσ).isStochasticallyDominated_of_support
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π))
    (posteriorLaw_support_image π σ Γ (σ ∘ₘ π'))

end OptimismEquivalence

/-! ### $\Gamma$-Pessimism and $\Gamma^c$-Strengthening -/

section Pessimism

/-- Every `Γᶜ`-strengthening of `π` (when `π.real Γ < 1`) is `Γ`-pessimistic relative to `π`. -/
theorem IsGammaStrengthening.isGammaPessimistic_of_compl {Θ : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {π π' : Measure Θ} [IsProbabilityMeasure π]
    [IsFiniteMeasure π'] {Γ : Set Θ} (hΓ_lt : π.real Γ < 1)
    (h : IsGammaStrengthening π π' Γᶜ) :
    IsGammaPessimistic π π' Γ := by
  classical
  let _ := Fintype.ofFinite Θ
  have hΓc_pos : 0 < π.real Γᶜ := by linarith [probReal_add_compl π Γ]
  obtain ⟨a, ⟨ha0, _⟩, hπ'⟩ := (isGammaStrengthening_iff_real π π' Γᶜ).1 h
  rw [isGammaPessimistic_iff]
  intro S _ _ _ σ hσ
  let _ := Fintype.ofFinite S
  have _ : IsMarkovKernel σ := hσ
  have hdecomp : ∀ θ : Θ,
      π.real Γᶜ * (π[|Γᶜ]).real {θ} + π.real Γ * (π[|Γ]).real {θ} = π.real {θ} := fun θ ↦ by
    rw [cond_apply_singleton_real, cond_apply_singleton_real]
    by_cases hθ : θ ∈ Γ
    · have hnot : θ ∉ Γᶜ := by simp [hθ]
      simp only [hnot, not_false_eq_true, indicator_of_notMem, mul_zero, zero_add, hθ,
        indicator_of_mem]
      by_cases hp0 : π.real Γ = 0
      · have hΓ0 : π Γ = 0 := by
          by_contra hnz
          have : 0 < π.real Γ := by
            rw [measureReal_def]; exact ENNReal.toReal_pos hnz (measure_ne_top π Γ)
          linarith
        simp [hp0, measureReal_def, measure_mono_null (singleton_subset_iff.2 hθ) hΓ0]
      · exact mul_div_cancel₀ _ hp0
    · have hmem : θ ∈ Γᶜ := hθ
      simp only [hmem, indicator_of_mem, hθ, not_false_eq_true, indicator_of_notMem, mul_zero,
        add_zero]
      exact mul_div_cancel₀ _ hΓc_pos.ne'
  have hmarg : ∀ s : S,
      (σ ∘ₘ π').real {s} =
        (a * (1 - posteriorProb π σ Γ s) / π.real Γᶜ + (1 - a)) * (σ ∘ₘ π).real {s} := fun s ↦ by
    have hsum : (σ ∘ₘ π').real {s} =
        a * (σ ∘ₘ π[|Γᶜ]).real {s} + (1 - a) * (σ ∘ₘ π).real {s} := by
      rw [comp_apply_singleton_real, comp_apply_singleton_real, comp_apply_singleton_real,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ ↦ by rw [hπ' θ]; ring
    have htot : π.real Γᶜ * (σ ∘ₘ π[|Γᶜ]).real {s} + π.real Γ * (σ ∘ₘ π[|Γ]).real {s} =
        (σ ∘ₘ π).real {s} := by
      rw [comp_apply_singleton_real, comp_apply_singleton_real, comp_apply_singleton_real,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      calc
        π.real Γᶜ * ((π[|Γᶜ]).real {θ} * (σ θ).real {s}) +
            π.real Γ * ((π[|Γ]).real {θ} * (σ θ).real {s}) =
            (π.real Γᶜ * (π[|Γᶜ]).real {θ} + π.real Γ * (π[|Γ]).real {θ}) * (σ θ).real {s} := by
          ring
        _ = π.real {θ} * (σ θ).real {s} := by rw [hdecomp θ]
    have hcond_c : (σ ∘ₘ π[|Γᶜ]).real {s} =
        (1 - posteriorProb π σ Γ s) * (σ ∘ₘ π).real {s} / π.real Γᶜ := by
      rw [eq_div_iff hΓc_pos.ne']; linarith [posteriorProb_mul_signal_eq π σ Γ s]
    rw [hsum, hcond_c]; ring
  have hlaw := posteriorLaw_real_eq_mul_of_signal π σ Γ (σ ∘ₘ π) (σ ∘ₘ π')
    (fun q ↦ a * (1 - q) / π.real Γᶜ + (1 - a)) hmarg
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  rw [hlaw x, hlaw y]
  have hψ : a * (1 - y) / π.real Γᶜ + (1 - a) ≤ a * (1 - x) / π.real Γᶜ + (1 - a) := by
    have hcoef : 0 ≤ a / π.real Γᶜ := div_nonneg ha0 hΓc_pos.le
    have h1 : a * (1 - y) / π.real Γᶜ = (a / π.real Γᶜ) * (1 - y) := by ring
    have h2 : a * (1 - x) / π.real Γᶜ = (a / π.real Γᶜ) * (1 - x) := by ring
    nlinarith
  have hprod : 0 ≤ (posteriorLaw π σ Γ (σ ∘ₘ π)).real {x} *
      (posteriorLaw π σ Γ (σ ∘ₘ π)).real {y} :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  nlinarith

/-- For probability measures `π` and `π'` on a finite discrete state space `Θ` and an event
`Γ ⊆ Θ` with `0 < π.real Γ < 1`, Carroll (`π'`) is `Γ`-pessimistic relative to Alice (`π`) if and
only if `π'` is a `Γᶜ`-strengthening of `π`. -/
theorem remark_b_isGammaPessimistic_iff {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ : Set Θ} (hΓ_pos : 0 < π.real Γ) (hΓ_lt : π.real Γ < 1) :
    IsGammaPessimistic π π' Γ ↔ IsGammaStrengthening π π' Γᶜ := by
  classical
  let _ := Fintype.ofFinite Θ
  refine ⟨fun hpess ↦ ?_, fun hstr ↦ hstr.isGammaPessimistic_of_compl hΓ_lt⟩
  have hΓc_pos : 0 < π.real Γᶜ := by linarith [probReal_add_compl π Γ]
  have hΓc_lt : π.real Γᶜ < 1 := by linarith [probReal_add_compl π Γ]
  refine isGammaStrengthening_of_perturbation π π' hΓc_pos hΓc_lt fun x hx_bdd hx_π hx_Γc ↦ ?_
  let σ : Kernel Θ Bool := pertKernel x
  have hσ : IsMarkovKernel σ := isMarkovKernel_pertKernel hx_bdd
  have _ : IsMarkovKernel σ := hσ
  have hΓ_neg : ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * x θ) θ < 0 := by
    have hsum : (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * x θ) θ) +
        (∑ θ : Θ, Γᶜ.indicator (fun θ ↦ π.real {θ} * x θ) θ) =
        ∑ θ : Θ, π.real {θ} * x θ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ ↦ by by_cases hθ : θ ∈ Γ <;> simp [hθ]
    linarith
  have hv₁_eq := pertKernel_posteriorProb_true π Γ hx_bdd hx_π
  have hv₂_eq := pertKernel_posteriorProb_false π Γ hx_bdd hx_π
  have hv_lt : posteriorProb π σ Γ true < posteriorProb π σ Γ false := by
    change posteriorProb π (pertKernel x) Γ true < posteriorProb π (pertKernel x) Γ false
    linarith
  have hμ_supp : (posteriorLaw π σ Γ (σ ∘ₘ π))
      ({posteriorProb π σ Γ true, posteriorProb π σ Γ false} : Set ℝ)ᶜ = 0 := by
    rw [Set.pair_comm]; exact bool_posteriorLaw_support π σ Γ (σ ∘ₘ π)
  have hν_supp : (posteriorLaw π σ Γ (σ ∘ₘ π'))
      ({posteriorProb π σ Γ true, posteriorProb π σ Γ false} : Set ℝ)ᶜ = 0 := by
    rw [Set.pair_comm]; exact bool_posteriorLaw_support π σ Γ (σ ∘ₘ π')
  have hle_v₂ := ((lawLRDominated_binary_tfae hv_lt hν_supp hμ_supp).out 1 2).1
    (isGammaPessimistic_iff.1 hpess σ hσ)
  rw [bool_posteriorLaw_atom π σ Γ (σ ∘ₘ π') (b := false) hv_lt.ne,
    bool_posteriorLaw_atom π σ Γ (σ ∘ₘ π) (b := false) hv_lt.ne] at hle_v₂
  change (pertKernel x ∘ₘ π').real {false} ≤ (pertKernel x ∘ₘ π).real {false} at hle_v₂
  linarith [pertKernel_comp_false π hx_bdd, pertKernel_comp_false π' hx_bdd]

/-- Pre-signal Bayesian characterization of `Γ`-pessimism: when `0 < π.real Γ < 1`, `π'` is
`Γ`-pessimistic relative to `π` if and only if `π'` arises by Bayesian updating of `π` on a
positive-probability signal `t₀` from a finite signaling structure `(T, τ)` assigning constant
likelihood `b` on `Γ` and `c` outside `Γ` with `0 ≤ b ≤ c ≤ 1`. -/
theorem remark_b_isGammaPessimistic_iff_exists_signal {Θ : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (π π' : Measure Θ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ : Set Θ} (hΓ_pos : 0 < π.real Γ) (hΓ_lt : π.real Γ < 1) :
    IsGammaPessimistic π π' Γ ↔
      ∃ (T : Type) (_ : Finite T) (_ : MeasurableSpace T) (_ : MeasurableSingletonClass T)
        (τ : Kernel Θ T) (_ : IsMarkovKernel τ) (t₀ : T) (b c : ℝ),
        0 ≤ b ∧ b ≤ c ∧ c ≤ 1 ∧
        (∀ θ ∈ Γ, (τ θ).real {t₀} = b) ∧
        (∀ θ ∉ Γ, (τ θ).real {t₀} = c) ∧
        (τ ∘ₘ π) {t₀} ≠ 0 ∧
        (∀ θ : Θ, π'.real {θ} = π.real {θ} * (τ θ).real {t₀} / (τ ∘ₘ π).real {t₀}) := by
  have hΓc_pos : 0 < π.real Γᶜ := by linarith [probReal_add_compl π Γ]
  have hΓc_nz : π Γᶜ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hΓc_pos
  rw [remark_b_isGammaPessimistic_iff π π' hΓ_pos hΓ_lt,
    isGammaStrengthening_iff_exists_signal π π' hΓc_nz]
  constructor
  · rintro ⟨T, hT₁, hT₂, hT₃, τ, hτ, t₀, c, b, hb0, hbc, hc1, hcΓc, hbΓ, hnz, hπ'⟩
    exact ⟨T, hT₁, hT₂, hT₃, τ, hτ, t₀, b, c, hb0, hbc, hc1,
      fun θ hθ ↦ hbΓ θ (by simp [hθ]), fun θ hθ ↦ hcΓc θ hθ, hnz, hπ'⟩
  · rintro ⟨T, hT₁, hT₂, hT₃, τ, hτ, t₀, b, c, hb0, hbc, hc1, hbΓ, hcΓ, hnz, hπ'⟩
    exact ⟨T, hT₁, hT₂, hT₃, τ, hτ, t₀, c, b, hb0, hbc, hc1,
      fun θ hθ ↦ hcΓ θ hθ, fun θ hθ ↦ hbΓ θ (not_not.1 hθ), hnz, hπ'⟩

end Pessimism

/-! ### Impossibility of Simultaneous Optimism for Two Distinct Events -/

section TwoEvents

private lemma eq_prior_of_strengthening_diff_pos {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    {Γ₁ Γ₂ : Set Θ} (h₁ : IsGammaStrengthening π π' Γ₁) (h₂ : IsGammaStrengthening π π' Γ₂)
    (hΓ₁_pos : 0 < π.real Γ₁) (hΓ₁_lt : π.real Γ₁ < 1)
    (hdiff : 0 < π.real (Γ₁ \ Γ₂)) :
    π' = π := by
  obtain ⟨a₁, ⟨ha₁0, _⟩, hπ'₁⟩ := (isGammaStrengthening_iff_real π π' Γ₁).1 h₁
  obtain ⟨a₂, ⟨ha₂0, _⟩, hπ'₂⟩ := (isGammaStrengthening_iff_real π π' Γ₂).1 h₂
  obtain ⟨θ₀, ⟨hθ₀_1, hθ₀_2⟩, hθ₀_pos⟩ := exists_mem_pos_of_measureReal_pos hdiff
  have heq := (hπ'₁ θ₀).symm.trans (hπ'₂ θ₀)
  rw [cond_apply_singleton_real, cond_apply_singleton_real, indicator_of_mem hθ₀_1,
    indicator_of_notMem hθ₀_2, mul_zero, zero_add] at heq
  have hratio : a₁ / π.real Γ₁ + (1 - a₁) = 1 - a₂ :=
    mul_right_cancel₀ hθ₀_pos.ne' (by linear_combination heq)
  have hcoef_pos : 0 < (1 - π.real Γ₁) / π.real Γ₁ := div_pos (sub_pos.2 hΓ₁_lt) hΓ₁_pos
  have hzero : a₁ * ((1 - π.real Γ₁) / π.real Γ₁) + a₂ = 0 := by
    field_simp [hΓ₁_pos.ne'] at hratio ⊢; linarith
  have ha₁_eq : a₁ = 0 := by
    by_contra hne
    linarith [mul_pos (lt_of_le_of_ne ha₁0 (Ne.symm hne)) hcoef_pos]
  refine pmfVec_injective ?_
  ext θ; rw [pmfVec_apply, pmfVec_apply, hπ'₁ θ, ha₁_eq]; ring

/-- If Carroll (`π'`) is both `Γ₁`-optimistic and `Γ₂`-optimistic relative to Alice (`π`) for two
events `Γ₁, Γ₂` with `0 < π.real Γ₁ < 1`, `0 < π.real Γ₂ < 1`, and `π (symmDiff Γ₁ Γ₂) ≠ 0`, then
Carroll's prior coincides with Alice's prior (`π' = π`). -/
theorem remark_two_distinct_sets_eq_prior {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {π π' : Measure Θ} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ₁ Γ₂ : Set Θ}
    (hopt₁ : IsGammaOptimistic π π' Γ₁) (hopt₂ : IsGammaOptimistic π π' Γ₂)
    (hΓ₁_pos : 0 < π.real Γ₁) (hΓ₁_lt : π.real Γ₁ < 1)
    (hΓ₂_pos : 0 < π.real Γ₂) (hΓ₂_lt : π.real Γ₂ < 1)
    (hsymm : π (symmDiff Γ₁ Γ₂) ≠ 0) :
    π' = π := by
  have hstr₁ := (prop3_isGammaOptimistic_iff_isGammaStrengthening π π' hΓ₁_pos hΓ₁_lt).1 hopt₁
  have hstr₂ := (prop3_isGammaOptimistic_iff_isGammaStrengthening π π' hΓ₂_pos hΓ₂_lt).1 hopt₂
  have hunion : π ((Γ₁ \ Γ₂) ∪ (Γ₂ \ Γ₁)) ≠ 0 := by simpa [Set.symmDiff_def] using hsymm
  have hor : π (Γ₁ \ Γ₂) ≠ 0 ∨ π (Γ₂ \ Γ₁) ≠ 0 := by
    by_contra! h0; exact hunion (measure_union_null h0.1 h0.2)
  rcases hor with h12 | h21
  · refine eq_prior_of_strengthening_diff_pos hstr₁ hstr₂ hΓ₁_pos hΓ₁_lt ?_
    rw [measureReal_def]; exact ENNReal.toReal_pos h12 (measure_ne_top π _)
  · refine eq_prior_of_strengthening_diff_pos hstr₂ hstr₁ hΓ₂_pos hΓ₂_lt ?_
    rw [measureReal_def]; exact ENNReal.toReal_pos h21 (measure_ne_top π _)

/-- Under a full-support prior (`∀ θ, 0 < π.real {θ}`), Carroll cannot be simultaneously
`Γ₁`-optimistic and `Γ₂`-optimistic for two distinct nontrivial events `Γ₁ ≠ Γ₂` unless
`π' = π`. -/
theorem remark_two_distinct_sets_eq_prior_of_pos {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {π π' : Measure Θ} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] {Γ₁ Γ₂ : Set Θ}
    (hopt₁ : IsGammaOptimistic π π' Γ₁) (hopt₂ : IsGammaOptimistic π π' Γ₂)
    (hΓ₁_pos : 0 < π.real Γ₁) (hΓ₁_lt : π.real Γ₁ < 1)
    (hΓ₂_pos : 0 < π.real Γ₂) (hΓ₂_lt : π.real Γ₂ < 1)
    (hsupp : ∀ θ : Θ, 0 < π.real {θ}) (hne : Γ₁ ≠ Γ₂) :
    π' = π := by
  have hne_symm : (symmDiff Γ₁ Γ₂).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp; apply hne; ext θ
    have hmem : θ ∉ symmDiff Γ₁ Γ₂ := by simp [hemp]
    simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hmem
    exact ⟨hmem.1, hmem.2⟩
  obtain ⟨θ₀, hθ₀⟩ := hne_symm
  have hθ₀_nz : π {θ₀} ≠ 0 := fun h0 ↦ by
    have hpos := hsupp θ₀; simp [measureReal_def, h0] at hpos
  exact remark_two_distinct_sets_eq_prior hopt₁ hopt₂ hΓ₁_pos hΓ₁_lt hΓ₂_pos hΓ₂_lt
    fun h0 ↦ hθ₀_nz (measure_mono_null (singleton_subset_iff.2 hθ₀) h0)

end TwoEvents

/-! ### Non-Vacuity Witness -/

/-- Strict intermediate non-vacuity witness on `Bool`: there exist probability measures `π` and
`π'` on `Bool` and an event `Γ ⊆ Bool` with `0 < π.real Γ < 1` such that `π'` is `Γ`-optimistic
relative to `π`, while `π' ≠ π` and `π' ≠ π[|Γ]`. -/
theorem exists_nontrivial_isGammaOptimistic :
    ∃ (π π' : Measure Bool) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure π')
      (Γ : Set Bool),
      0 < π.real Γ ∧ π.real Γ < 1 ∧ IsGammaOptimistic π π' Γ ∧ π' ≠ π ∧ π' ≠ π[|Γ] := by
  let f₁ : Unit → ℝ := fun _ ↦ 1 / 2
  let π : Measure Bool := binaryKernel f₁ ()
  have hπ_prob : IsProbabilityMeasure π :=
    (isMarkovKernel_binaryKernel (p := f₁)
      (fun _ ↦ by norm_num [f₁]) (fun _ ↦ by norm_num [f₁])).isProbabilityMeasure ()
  have _ : IsProbabilityMeasure π := hπ_prob
  have hπ_true : π.real {true} = 1 / 2 :=
    binaryKernel_real_true (p := f₁) (fun _ ↦ by norm_num [f₁]) ()
  have hΓ_nz : π ({true} : Set Bool) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hπ_true
  let π' : Measure Bool := ENNReal.ofReal (1 / 2) • π[|{true}] + ENNReal.ofReal (1 - 1 / 2) • π
  have hstr : IsGammaStrengthening π π' {true} :=
    isGammaStrengthening_iff.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hπ'_prob : IsProbabilityMeasure π' := hstr.isProbabilityMeasure hΓ_nz
  have _ : IsProbabilityMeasure π' := hπ'_prob
  have hcond_true : (π[|{true}]).real {true} = 1 := by
    rw [cond_apply_singleton_real, indicator_of_mem (mem_singleton true), hπ_true]; norm_num
  have hπ'_true : π'.real {true} = 3 / 4 := by
    change (ENNReal.ofReal (1 / 2) • π[|{true}] +
      ENNReal.ofReal (1 - 1 / 2) • π).real {true} = 3 / 4
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hcond_true, hπ_true]; norm_num
  have hne_π : π' ≠ π := fun heq ↦ by
    have h := congrArg (fun m : Measure Bool ↦ m.real {true}) heq; linarith
  have hne_cond : π' ≠ π[|{true}] := fun heq ↦ by
    have h : π'.real {true} = (π[|{true}]).real {true} :=
      congrArg (fun m : Measure Bool ↦ m.real {true}) heq; linarith
  exact ⟨π, π', hπ_prob, hπ'_prob, {true}, by linarith, by linarith,
    hstr.isGammaOptimistic (by linarith), hne_π, hne_cond⟩

end Papers.arxiv_2209_11601
