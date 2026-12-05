module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2210_01516.EmpiricalSample

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stratum-Preserving Permutations and Exchangeable Resampling $p$-Values

This module develops, under standard Lean axioms, the stratum-preserving permutation group
$\Pi(\mathbf{z})$ of Conditional Permutation (CP) resampling, the conditional CP resampling law
given an observed sample, and general exchangeable rank super-uniformity and tie-free rank
uniformity for $+1$-adjusted Monte Carlo resampling $p$-values.

## Main declarations

* `Papers.arxiv_2210_01516.stratumPerms`, `Papers.arxiv_2210_01516.stratumPermsMulEquiv`,
  `Papers.arxiv_2210_01516.card_stratumPerms`,
  `Papers.arxiv_2210_01516.card_stratumPerms_sample`: subgroup
  $\Pi(\mathbf{z}) \le \mathrm{Perm}(\mathrm{Fin}\,n)$ preserving each $Z$-stratum, its isomorphism
  with $\prod_{w \in \mathcal{Z}} \mathrm{Perm}\{i \mid z_i = w\}$, and the factorial cardinality
  formula $|\Pi(\mathbf{z})| = \prod_{z \in \mathcal{Z}} n(z)!$.
* `Papers.arxiv_2210_01516.applyStratumPerm`, `Papers.arxiv_2210_01516.cpResampleMeasure`:
  action permuting $X$-coordinates while keeping $(Y, Z)$ fixed, and the conditional uniform
  resampling probability measure over $\Pi(\mathbf{z})$.
* `Papers.arxiv_2210_01516.resampledPValue`, `Papers.arxiv_2210_01516.card_filter_rank_le`,
  `Papers.arxiv_2210_01516.measureReal_resampledPValue_le_div_natFloor`,
  `Papers.arxiv_2210_01516.measureReal_resampledPValue_le`,
  `Papers.arxiv_2210_01516.measureReal_resampledRank_eq_one_div`: $+1$-adjusted resampling
  $p$-value $(1 + \sum_{b=1}^B \mathbb{I}(T \le T_b^*)) / (1 + B)$, deterministic upper-rank bound
  valid under arbitrary ties, exchangeable super-uniformity, and tie-free rank uniformity.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 3.1 (lines 183–207): `stratumPerms`, `stratumPermsMulEquiv`, `card_stratumPerms`,
  `card_stratumPerms_sample`, `applyStratumPerm`, `cpResampleMeasure`.
* Section 3.1.1 & Appendix Proof of Theorem 1 `\label{pvaluesCP}` (lines 208–225, 694–708):
  `resampledPValue`, `card_filter_rank_le`,
  `measureReal_resampledPValue_le_div_natFloor`, `measureReal_resampledPValue_le`,
  `measureReal_resampledRank_eq_one_div`.

## Formalization notes

In the Appendix derivation of `\label{eq:prob_exchangeable}` (lines 694–704), the exact equality
$P(1 + \sum_{b=1}^B \mathbb{I}(T \le T_b^*) = i) = 1 / (1 + B)$ uses distinctness of values
(`measureReal_resampledRank_eq_one_div`), whereas the super-uniform bound $P(\hat p \le \alpha)
\le \alpha$ holds unconditionally for all measurable statistics $T$ even in the presence of ties
(`measureReal_resampledPValue_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_01516

/-! ### 1. Stratum-Preserving Permutations and Conditional Permutation Resampling -/

section StratumPermutations

/-- The subgroup $\Pi(\mathbf{z}) \le \mathrm{Perm}(\mathrm{Fin}\,n)$ of permutations preserving
every level set (stratum) of $z : \mathrm{Fin}\,n \to \mathcal{Z}$. -/
def stratumPerms {n : ℕ} {𝒵 : Type*} (z : Fin n → 𝒵) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π : Equiv.Perm (Fin n) | ∀ i : Fin n, z (π i) = z i}
  mul_mem' {π₁ π₂} h₁ h₂ i := by simpa [Equiv.Perm.mul_apply, h₂ i] using h₁ (π₂ i)
  one_mem' _ := rfl
  inv_mem' {π} h i := by
    have h0 := congrArg z (π.apply_symm_apply i)
    exact (h (π.symm i)).symm.trans h0

/-- Definitional characterization of the carrier of `stratumPerms`. -/
theorem stratumPerms_def {n : ℕ} {𝒵 : Type*} (z : Fin n → 𝒵) :
    (stratumPerms z : Set (Equiv.Perm (Fin n))) = {π | ∀ i : Fin n, z (π i) = z i} := by rfl

@[simp, grind =]
theorem mem_stratumPerms_iff {n : ℕ} {𝒵 : Type*} {z : Fin n → 𝒵} {π : Equiv.Perm (Fin n)} :
    π ∈ stratumPerms z ↔ ∀ i : Fin n, z (π i) = z i := by rfl

/-- Membership in `stratumPerms z` is decidable whenever equality on $\mathcal{Z}$ is decidable. -/
scoped instance instDecidablePredMemStratumPerms {n : ℕ} {𝒵 : Type*} [DecidableEq 𝒵]
    (z : Fin n → 𝒵) : DecidablePred (· ∈ stratumPerms z) :=
  fun π ↦ decidable_of_iff (∀ i : Fin n, z (π i) = z i) mem_stratumPerms_iff.symm

private lemma stratumFiber_inv_val {n : ℕ} {𝒵 : Type*} {z : Fin n → 𝒵}
    (φ : ∀ w : 𝒵, Equiv.Perm {i : Fin n // z i = w}) {w : 𝒵} (j : Fin n) (hj : z j = w) :
    ((φ (z j))⁻¹ ⟨j, rfl⟩).1 = ((φ w)⁻¹ ⟨j, hj⟩).1 := by subst hj; rfl

private lemma stratumFiber_fwd_val {n : ℕ} {𝒵 : Type*} {z : Fin n → 𝒵}
    (φ : ∀ w : 𝒵, Equiv.Perm {i : Fin n // z i = w}) {w : 𝒵} (j : Fin n) (hj : z j = w) :
    (φ (z j) ⟨j, rfl⟩).1 = (φ w ⟨j, hj⟩).1 := by subst hj; rfl

/-- Canonical group isomorphism decomposing `stratumPerms z` into the product
$\prod_{w \in \mathcal{Z}} \mathrm{Perm}\{i : \mathrm{Fin}\,n \mid z_i = w\}$ of within-stratum
symmetric groups. -/
def stratumPermsMulEquiv {n : ℕ} {𝒵 : Type*} (z : Fin n → 𝒵) :
    stratumPerms z ≃* ∀ w : 𝒵, Equiv.Perm {i : Fin n // z i = w} where
  toFun π w :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨π.1 i, (π.2 i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨π.1⁻¹ i, ((π⁻¹).2 i).trans hi⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.1.symm_apply_apply i)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.1.apply_symm_apply i) }
  invFun φ :=
    ⟨{ toFun := fun i ↦ (φ (z i) ⟨i, rfl⟩).1
       invFun := fun i ↦ ((φ (z i))⁻¹ ⟨i, rfl⟩).1
       left_inv := fun i ↦ by
         dsimp only
         rw [stratumFiber_inv_val φ (φ (z i) ⟨i, rfl⟩).1 (φ (z i) ⟨i, rfl⟩).2]
         exact congrArg Subtype.val ((φ (z i)).symm_apply_apply ⟨i, rfl⟩)
       right_inv := fun i ↦ by
         dsimp only
         rw [stratumFiber_fwd_val φ ((φ (z i))⁻¹ ⟨i, rfl⟩).1 ((φ (z i))⁻¹ ⟨i, rfl⟩).2]
         exact congrArg Subtype.val ((φ (z i)).apply_symm_apply ⟨i, rfl⟩) },
     fun i ↦ (φ (z i) ⟨i, rfl⟩).2⟩
  left_inv _ := by ext; rfl
  right_inv φ := by
    funext w
    refine Equiv.Perm.ext fun ⟨i, hi⟩ ↦ Subtype.ext ?_
    exact stratumFiber_fwd_val φ i hi
  map_mul' _ _ := by ext; rfl

@[simp, grind =]
theorem stratumPermsMulEquiv_apply_coe {n : ℕ} {𝒵 : Type*} (z : Fin n → 𝒵)
    (π : stratumPerms z) (w : 𝒵) (i : {j : Fin n // z j = w}) :
    ((stratumPermsMulEquiv z π w i : {j : Fin n // z j = w}) : Fin n) = π.1 i.1 := by rfl

/-- The number of stratum-preserving permutations of $z : \mathrm{Fin}\,n \to \mathcal{Z}$ equals
$\prod_{w \in \mathcal{Z}} |\{i : \mathrm{Fin}\,n \mid z_i = w\}|!$. -/
theorem card_stratumPerms {n : ℕ} {𝒵 : Type*} [Fintype 𝒵] [DecidableEq 𝒵] (z : Fin n → 𝒵) :
    Fintype.card (stratumPerms z) =
      ∏ w : 𝒵, (Finset.univ.filter fun i : Fin n ↦ z i = w).card.factorial := by
  rw [Fintype.card_congr (stratumPermsMulEquiv z).toEquiv, Fintype.card_pi]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]

/-- Sample specialization $|\Pi(\mathbf{z})| = \prod_{z \in \mathcal{Z}} n(z)!$ in terms of
`sampleCountZ`. -/
theorem card_stratumPerms_sample {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒵] [DecidableEq 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    Fintype.card (stratumPerms (fun i ↦ (sample i).2.2)) =
      ∏ z : 𝒵, (sampleCountZ sample z).factorial := by
  rw [card_stratumPerms]
  exact Finset.prod_congr rfl fun z _ ↦ by rw [sampleCountZ_eq_card_filter]

/-- Action of $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$ on an $n$-observation sample permuting the
$X$-coordinates via $i \mapsto x_{\pi(i)}$ while keeping $(y_i, z_i)$ fixed. -/
def applyStratumPerm {n : ℕ} {𝒳 𝒴 𝒵 : Type*} (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (π : Equiv.Perm (Fin n)) : Fin n → 𝒳 × 𝒴 × 𝒵 :=
  fun i ↦ ((sample (π i)).1, (sample i).2.1, (sample i).2.2)

/-- Definitional formula for `applyStratumPerm`. -/
theorem applyStratumPerm_def {n : ℕ} {𝒳 𝒴 𝒵 : Type*} (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (π : Equiv.Perm (Fin n)) :
    applyStratumPerm sample π =
      fun i ↦ ((sample (π i)).1, (sample i).2.1, (sample i).2.2) := by rfl

@[simp, grind =]
theorem applyStratumPerm_apply {n : ℕ} {𝒳 𝒴 𝒵 : Type*} (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    applyStratumPerm sample π i = ((sample (π i)).1, (sample i).2.1, (sample i).2.2) := by rfl

theorem applyStratumPerm_fst {n : ℕ} {𝒳 𝒴 𝒵 : Type*} (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (applyStratumPerm sample π i).1 = (sample (π i)).1 := by rfl

theorem applyStratumPerm_snd {n : ℕ} {𝒳 𝒴 𝒵 : Type*} (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (applyStratumPerm sample π i).2 = (sample i).2 := by
  rw [applyStratumPerm_apply]

@[simp, grind =]
theorem applyStratumPerm_one {n : ℕ} {𝒳 𝒴 𝒵 : Type*} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    applyStratumPerm sample 1 = sample := by
  ext i <;> rfl

/-- Applying $\pi_1$ and then $\pi_2$ via `applyStratumPerm` equals applying $\pi_1 \pi_2$. -/
theorem applyStratumPerm_applyStratumPerm {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (π₁ π₂ : Equiv.Perm (Fin n)) :
    applyStratumPerm (applyStratumPerm sample π₁) π₂ = applyStratumPerm sample (π₁ * π₂) := by
  ext i <;> rfl

theorem stratumPerms_applyStratumPerm {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (π : Equiv.Perm (Fin n)) :
    stratumPerms (fun i ↦ (applyStratumPerm sample π i).2.2) =
      stratumPerms (fun i ↦ (sample i).2.2) := by rfl

/-- Canonical conditional Conditional Permutation (CP) resampling measure given a fixed sample
`sample`: the pushforward of the uniform law on `stratumPerms (fun i ↦ (sample i).2.2)` under
`π ↦ applyStratumPerm sample π.1`. -/
def cpResampleMeasure {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : Measure (Fin n → 𝒳 × 𝒴 × 𝒵) :=
  let _ : MeasurableSpace (stratumPerms (fun i ↦ (sample i).2.2)) := ⊤
  (ProbabilityTheory.uniformOn
    (Set.univ : Set (stratumPerms (fun i ↦ (sample i).2.2)))).map
    (fun π ↦ applyStratumPerm sample π.1)

/-- Definitional unfolding of `cpResampleMeasure`. -/
theorem cpResampleMeasure_def {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cpResampleMeasure sample =
      (let _ : MeasurableSpace (stratumPerms (fun i ↦ (sample i).2.2)) := ⊤
       (ProbabilityTheory.uniformOn
         (Set.univ : Set (stratumPerms (fun i ↦ (sample i).2.2)))).map
         (fun π ↦ applyStratumPerm sample π.1)) := by rfl

/-- Agreement of `cpResampleMeasure` with any discrete measurable space on `Equiv.Perm (Fin n)`. -/
theorem cpResampleMeasure_eq_map_uniformOn {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cpResampleMeasure sample =
      (ProbabilityTheory.uniformOn
        (Set.univ : Set (stratumPerms (fun i ↦ (sample i).2.2)))).map
        (fun π ↦ applyStratumPerm sample π.1) := by
  let H := stratumPerms (fun i ↦ (sample i).2.2)
  have hm : (inferInstance : MeasurableSpace H) = ⊤ :=
    MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun _ ↦
      MeasurableSet.of_discrete⟩
  rw [cpResampleMeasure_def]
  congr!
  exact hm.symm

/-- Expansion of `cpResampleMeasure sample` as a normalized sum of Dirac masses over
$\Pi(\mathbf{z})$. -/
theorem cpResampleMeasure_eq_sum_dirac {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [DecidableEq 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cpResampleMeasure sample =
      (Fintype.card (stratumPerms (fun i ↦ (sample i).2.2)) : ℝ≥0∞)⁻¹ •
        ∑ π : stratumPerms (fun i ↦ (sample i).2.2),
          Measure.dirac (applyStratumPerm sample π.1) := by
  classical
  let H := stratumPerms (fun i ↦ (sample i).2.2)
  let _ : MeasurableSpace H := ⊤
  rw [cpResampleMeasure_def]
  change (ProbabilityTheory.uniformOn (Set.univ : Set H)).map
      (fun π : H ↦ applyStratumPerm sample π.1) = _
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset,
    Finset.card_univ]
  ext s hs
  have hmap : Measurable (fun π : H ↦ applyStratumPerm sample π.1) :=
    measurable_of_countable (fun π : H ↦ applyStratumPerm sample π.1)
  have hsum : ∀ (μ : H → Measure (Fin n → 𝒳 × 𝒴 × 𝒵)),
      (∑ π : H, μ π) s = ∑ π : H, μ π s := fun μ ↦ by
    rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  have hsumH : ∀ (μ : H → Measure H) (t : Set H) (ht : MeasurableSet t),
      (∑ π : H, μ π) t = ∑ π : H, μ π t := fun μ t ht ↦ by
    rw [← Measure.sum_fintype, Measure.sum_apply _ ht, tsum_fintype]
  rw [Measure.map_apply hmap hs, smul_apply, hsumH _ _ (hmap hs), hsum]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Measure.dirac_apply' _ (hmap hs), Measure.dirac_apply' _ hs]
  rfl

/-- For every fixed sample, `cpResampleMeasure sample` is a probability measure. -/
scoped instance instIsProbabilityMeasureCpResampleMeasure {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : IsProbabilityMeasure (cpResampleMeasure sample) := by
  classical
  constructor
  rw [cpResampleMeasure_eq_sum_dirac]
  have hne : (Fintype.card (stratumPerms (fun i ↦ (sample i).2.2)) : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (stratumPerms (fun i ↦ (sample i).2.2)) := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [smul_apply, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), tsum_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

/-- Bochner expectation under `cpResampleMeasure sample` equals the uniform average over
`stratumPerms`. -/
theorem integral_cpResampleMeasure {n : ℕ} {𝒳 𝒴 𝒵 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [DecidableEq 𝒵]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (f : (Fin n → 𝒳 × 𝒴 × 𝒵) → E)
    (hf : StronglyMeasurable f) :
    ∫ s, f s ∂cpResampleMeasure sample =
      (Fintype.card (stratumPerms (fun i ↦ (sample i).2.2)) : ℝ)⁻¹ •
        ∑ π : stratumPerms (fun i ↦ (sample i).2.2), f (applyStratumPerm sample π.1) := by
  classical
  let H := stratumPerms (fun i ↦ (sample i).2.2)
  rw [cpResampleMeasure_eq_sum_dirac, integral_smul_measure]
  have hint : ∀ π ∈ (Finset.univ : Finset H),
      Integrable f (Measure.dirac (applyStratumPerm sample π.1)) := fun π _ ↦
    integrable_dirac' hf (by simp)
  rw [integral_finsetSum_measure hint]
  simp_rw [integral_dirac' f _ hf]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Singleton mass of `cpResampleMeasure sample` in `ℝ≥0∞`. -/
theorem cpResampleMeasure_singleton {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    [DecidableEq 𝒵] (sample s' : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cpResampleMeasure sample {s'} =
      (Fintype.card (stratumPerms (fun i ↦ (sample i).2.2)) : ℝ≥0∞)⁻¹ *
        (Nat.card {π : stratumPerms (fun i ↦ (sample i).2.2) //
          applyStratumPerm sample π.1 = s'} : ℝ≥0∞) := by
  classical
  rw [cpResampleMeasure_eq_sum_dirac, Nat.card_eq_fintype_card,
    smul_apply, ← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton s'),
    smul_eq_mul, tsum_fintype]
  congr 1
  simp_rw [Measure.dirac_apply' _ (measurableSet_singleton s'), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, Finset.sum_boole]
  congr 1
  rw [← Fintype.card_subtype]

/-- Stratum-orbit invariance of `cpResampleMeasure` under `applyStratumPerm sample π₀` for
$\pi_0 \in \Pi(\mathbf{z})$. -/
theorem cpResampleMeasure_applyStratumPerm {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) {π₀ : Equiv.Perm (Fin n)}
    (hπ₀ : π₀ ∈ stratumPerms (fun i ↦ (sample i).2.2)) :
    cpResampleMeasure (applyStratumPerm sample π₀) = cpResampleMeasure sample := by
  classical
  let H := stratumPerms (fun i ↦ (sample i).2.2)
  rw [cpResampleMeasure_eq_sum_dirac, cpResampleMeasure_eq_sum_dirac]
  change (Fintype.card H : ℝ≥0∞)⁻¹ •
      ∑ π : H, Measure.dirac (applyStratumPerm (applyStratumPerm sample π₀) π.1) =
    (Fintype.card H : ℝ≥0∞)⁻¹ • ∑ π : H, Measure.dirac (applyStratumPerm sample π.1)
  congr 1
  simp_rw [applyStratumPerm_applyStratumPerm]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨π₀, hπ₀⟩ : H)) _ _ fun _ ↦ rfl

/-- Along a single `stratumPerms` orbit, `cpResampleMeasure sample` assigns equal singleton mass to
every reachable permuted sample `applyStratumPerm sample π₀`. -/
theorem cpResampleMeasure_singleton_applyStratumPerm {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) {π₀ : Equiv.Perm (Fin n)}
    (hπ₀ : π₀ ∈ stratumPerms (fun i ↦ (sample i).2.2)) :
    cpResampleMeasure sample {applyStratumPerm sample π₀} = cpResampleMeasure sample {sample} := by
  classical
  let H := stratumPerms (fun i ↦ (sample i).2.2)
  rw [cpResampleMeasure_singleton, cpResampleMeasure_singleton]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  refine Finset.card_bij (fun π _ ↦ π * (⟨π₀, hπ₀⟩ : H)⁻¹) (fun π hπ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_right_cancel h) (fun π hπ ↦ ⟨π * ⟨π₀, hπ₀⟩, ?_, by group⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    ext i
    · simpa [Equiv.Perm.mul_apply] using congrArg Prod.fst (congrFun hπ (π₀⁻¹ i))
    · rfl
    · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    ext i
    · simpa [Equiv.Perm.mul_apply] using congrArg Prod.fst (congrFun hπ (π₀ i))
    · rfl
    · rfl

end StratumPermutations

/-! ### 2. Resampling $p$-Values and Exchangeable Rank Super-Uniformity -/

section ResampledPValue

/-- The $+1$-adjusted resampling $p$-value
$\hat p(T; s_0, s^*) = (1 + |\{b \in \mathrm{Fin}\,B \mid T(s_0) \le T(s^*_b)\}|) / (1 + B)$. -/
def resampledPValue {𝒮 : Type*} {B : ℕ} (T : 𝒮 → ℝ) (s₀ : 𝒮) (sStar : Fin B → 𝒮) : ℝ :=
  (1 + (Nat.card {b : Fin B // T s₀ ≤ T (sStar b)} : ℝ)) / (1 + (B : ℝ))

/-- Definitional formula for `resampledPValue`. -/
theorem resampledPValue_def {𝒮 : Type*} {B : ℕ} (T : 𝒮 → ℝ) (s₀ : 𝒮) (sStar : Fin B → 𝒮) :
    resampledPValue T s₀ sStar =
      (1 + (Nat.card {b : Fin B // T s₀ ≤ T (sStar b)} : ℝ)) / (1 + (B : ℝ)) := by rfl

private lemma natCard_fin_eq_card_filter {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    Nat.card {b : Fin m // P b} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem resampledPValue_eq_card_filter {𝒮 : Type*} {B : ℕ} (T : 𝒮 → ℝ) (s₀ : 𝒮)
    (sStar : Fin B → 𝒮) [DecidablePred fun b : Fin B ↦ T s₀ ≤ T (sStar b)] :
    resampledPValue T s₀ sStar =
      (1 + ((Finset.univ.filter fun b : Fin B ↦ T s₀ ≤ T (sStar b)).card : ℝ)) / (1 + (B : ℝ)) := by
  rw [resampledPValue_def, natCard_fin_eq_card_filter]

/-- Because $1$ is added to the numerator, `resampledPValue` is at least $1 / (1 + B)$. -/
theorem one_div_le_resampledPValue {𝒮 : Type*} {B : ℕ} (T : 𝒮 → ℝ) (s₀ : 𝒮)
    (sStar : Fin B → 𝒮) : 1 / (1 + (B : ℝ)) ≤ resampledPValue T s₀ sStar := by
  rw [resampledPValue_def]
  have hden : (0 : ℝ) ≤ 1 + (B : ℝ) := add_nonneg zero_le_one (Nat.cast_nonneg B)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hden

/-- Every $+1$-adjusted resampling $p$-value is at most $1$. -/
theorem resampledPValue_le_one {𝒮 : Type*} {B : ℕ} (T : 𝒮 → ℝ) (s₀ : 𝒮) (sStar : Fin B → 𝒮) :
    resampledPValue T s₀ sStar ≤ 1 := by
  classical
  have hden : (0 : ℝ) < 1 + (B : ℝ) := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg B)
  rw [resampledPValue_eq_card_filter, div_le_one hden]
  have hcard : ((Finset.univ.filter fun b : Fin B ↦ T s₀ ≤ T (sStar b)).card : ℝ) ≤ B := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin B)) _).trans_eq (by simp)
  linarith

@[simp, grind =]
theorem resampledPValue_zero_draws {𝒮 : Type*} (T : 𝒮 → ℝ) (s₀ : 𝒮) (sStar : Fin 0 → 𝒮) :
    resampledPValue T s₀ sStar = 1 := by
  classical
  simp [resampledPValue_eq_card_filter]

@[simp]
theorem resampledPValue_const {𝒮 : Type*} {B : ℕ} (c : ℝ) (s₀ : 𝒮) (sStar : Fin B → 𝒮) :
    resampledPValue (fun _ ↦ c) s₀ sStar = 1 := by
  classical
  rw [resampledPValue_eq_card_filter]
  have hden : (1 + (B : ℝ)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg B)).ne'
  simp [Finset.filter_true_of_mem, hden]

private lemma resampledPValue_swap_zero {𝒮 : Type*} {B : ℕ} (T : 𝒮 → ℝ)
    (w : Fin (B + 1) → 𝒮) (j : Fin (B + 1)) :
    resampledPValue T (w (Equiv.swap 0 j 0)) (fun b : Fin B ↦ w (Equiv.swap 0 j b.succ)) =
      (Nat.card {k : Fin (B + 1) // T (w j) ≤ T (w k)} : ℝ) / (1 + (B : ℝ)) := by
  classical
  rw [resampledPValue_eq_card_filter, natCard_fin_eq_card_filter]
  congr 1
  have hcard : (Finset.univ.filter fun k : Fin (B + 1) ↦
      T (w j) ≤ T (w (Equiv.swap 0 j k))).card =
      1 + (Finset.univ.filter fun b : Fin B ↦
        T (w j) ≤ T (w (Equiv.swap 0 j b.succ))).card := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp [Equiv.swap_apply_left]
  have hbij : (Finset.univ.filter fun k : Fin (B + 1) ↦
      T (w j) ≤ T (w (Equiv.swap 0 j k))).card =
      (Finset.univ.filter fun k : Fin (B + 1) ↦ T (w j) ≤ T (w k)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.swap 0 j) _ _ fun _ ↦ rfl
  simp only [Equiv.swap_apply_left]
  rw [← hbij, hcard, Nat.cast_add, Nat.cast_one]

/-- Joint measurability of `(s₀, sStar) ↦ resampledPValue T s₀ sStar` for measurable $T$. -/
theorem measurable_resampledPValue_uncurry {𝒮 : Type*} [MeasurableSpace 𝒮] {B : ℕ}
    {T : 𝒮 → ℝ} (hT : Measurable T) :
    Measurable fun q : 𝒮 × (Fin B → 𝒮) ↦ resampledPValue T q.1 q.2 := by
  classical
  have heq : (fun q : 𝒮 × (Fin B → 𝒮) ↦ resampledPValue T q.1 q.2) =
      fun q ↦ (1 + ∑ b : Fin B, if T q.1 ≤ T (q.2 b) then (1 : ℝ) else 0) / (1 + (B : ℝ)) := by
    ext q
    rw [resampledPValue_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    simp
  rw [heq]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun b _ ↦ ?_)).div_const _
  exact Measurable.ite (measurableSet_le (hT.comp measurable_fst)
    (hT.comp ((measurable_pi_apply b).comp measurable_snd))) measurable_const measurable_const

/-- Measurability of `w ↦ resampledPValue T (w 0) (fun b ↦ w b.succ)` for measurable $T$. -/
theorem measurable_resampledPValue_cons {𝒮 : Type*} [MeasurableSpace 𝒮] {B : ℕ}
    {T : 𝒮 → ℝ} (hT : Measurable T) :
    Measurable fun w : Fin (B + 1) → 𝒮 ↦ resampledPValue T (w 0) (fun b : Fin B ↦ w b.succ) := by
  classical
  have heq : (fun w : Fin (B + 1) → 𝒮 ↦ resampledPValue T (w 0) (fun b : Fin B ↦ w b.succ)) =
      fun w ↦ (1 + ∑ b : Fin B, if T (w 0) ≤ T (w b.succ) then (1 : ℝ) else 0) /
        (1 + (B : ℝ)) := by
    ext w
    rw [resampledPValue_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    simp
  rw [heq]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun b _ ↦ ?_)).div_const _
  exact Measurable.ite (measurableSet_le (hT.comp (measurable_pi_apply 0))
    (hT.comp (measurable_pi_apply b.succ))) measurable_const measurable_const

/-- Deterministic upper-rank bound valid with arbitrary ties: for every tuple
$t : \mathrm{Fin}\,(B + 1) \to \mathbb{R}$ and $k \in \mathbb{N}$, at most $k$ indices $j$ satisfy
$|\{b \mid t_j \le t_b\}| \le k$. -/
theorem card_filter_rank_le {B : ℕ} (t : Fin (B + 1) → ℝ) (k : ℕ) :
    Nat.card {j : Fin (B + 1) // Nat.card {b : Fin (B + 1) // t j ≤ t b} ≤ k} ≤ k := by
  classical
  simp_rw [natCard_fin_eq_card_filter]
  let S := Finset.univ.filter fun j : Fin (B + 1) ↦
    (Finset.univ.filter fun b : Fin (B + 1) ↦ t j ≤ t b).card ≤ k
  change S.card ≤ k
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · obtain ⟨j₀, hj₀S, hj₀_min⟩ := S.exists_min_image t hS
    have hsub : S ⊆ Finset.univ.filter fun b : Fin (B + 1) ↦ t j₀ ≤ t b := fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj₀_min b hb
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hj₀S).2

private lemma card_filter_rank_eq_one_of_injective {B : ℕ} {t : Fin (B + 1) → ℝ}
    (ht : Function.Injective t) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ B + 1) :
    Nat.card {j : Fin (B + 1) // Nat.card {b : Fin (B + 1) // t j ≤ t b} = i} = 1 := by
  classical
  simp_rw [natCard_fin_eq_card_filter]
  let r (j : Fin (B + 1)) : ℕ := (Finset.univ.filter fun b : Fin (B + 1) ↦ t j ≤ t b).card
  have hr_ge (j : Fin (B + 1)) : 1 ≤ r j := Finset.one_le_card.mpr ⟨j, by simp⟩
  have hr_le (j : Fin (B + 1)) : r j ≤ B + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (B + 1))) _
  have hlt_card {j₁ j₂ : Fin (B + 1)} (hlt : t j₁ < t j₂) : r j₂ < r j₁ := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun hset ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hlt.le.trans hb
    · have hj₁ : j₁ ∈ Finset.univ.filter fun b : Fin (B + 1) ↦ t j₁ ≤ t b := by simp
      rw [← hset] at hj₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁
      exact (not_le_of_gt hlt) hj₁
  have hr_inj : Function.Injective r := fun j₁ j₂ heq ↦ by
    rcases lt_trichotomy (t j₁) (t j₂) with hlt | hteq | hgt
    · exact False.elim ((hlt_card hlt).ne heq.symm)
    · exact ht hteq
    · exact False.elim ((hlt_card hgt).ne heq)
  let φ : Fin (B + 1) → Fin (B + 1) := fun j ↦ ⟨r j - 1, by have := hr_le j; omega⟩
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ by
    have hval : (φ j₁).1 = (φ j₂).1 := congrArg Fin.val h
    change r j₁ - 1 = r j₂ - 1 at hval
    have h1 := hr_ge j₁
    have h2 := hr_ge j₂
    exact hr_inj (by omega)
  obtain ⟨j₀, hj₀⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩).2
    ⟨i - 1, by omega⟩
  have hj₀' : r j₀ - 1 = i - 1 := congrArg Fin.val hj₀
  have hfilter : (Finset.univ.filter fun j : Fin (B + 1) ↦ r j = i) = {j₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hj ↦ hφ_inj (Fin.ext (by change r j - 1 = r j₀ - 1; omega)), fun hj ↦ ?_⟩
    rw [hj]
    have h0 := hr_ge j₀
    omega
  rw [hfilter, Finset.card_singleton]

private lemma sum_swap_measureReal_eq {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ} {W : Ω → Fin (B + 1) → 𝒮}
    (hW : ProbabilityTheory.IsExchangeable W P) (hW_meas : AEMeasurable W P)
    {E : Set (Fin (B + 1) → 𝒮)} (hE : MeasurableSet E) :
    (1 + (B : ℝ)) * P.real {ω | W ω ∈ E} =
      ∫ ω, (∑ j : Fin (B + 1),
        ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E}.indicator
          (fun _ : Ω ↦ (1 : ℝ)) ω)) ∂P := by
  have h_meas_j (j : Fin (B + 1)) :
      MeasurableSet {ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E} :=
    hE.preimage (ProbabilityTheory.measurable_comp_perm hW_meas.measurable_mk (Equiv.swap 0 j))
  rw [integral_finsetSum Finset.univ
    fun j _ ↦ (integrable_const (1 : ℝ)).indicator (h_meas_j j)]
  have hterm (j : Fin (B + 1)) :
      (∫ ω, ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E}.indicator
        (fun _ : Ω ↦ (1 : ℝ)) ω) ∂P) = P.real {ω | W ω ∈ E} := by
    change ∫ ω, ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E}.indicator
        (1 : Ω → ℝ) ω) ∂P = _
    rw [integral_indicator_one (h_meas_j j)]
    have hae : ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E} : Set Ω) =ᵐ[P]
        {ω' | (fun k ↦ W ω' (Equiv.swap 0 j k)) ∈ E} := by
      filter_upwards [hW_meas.ae_eq_mk] with ω hω
      simp [hω]
    rw [measureReal_congr hae, hW.measureReal_preimage_comp_perm hW_meas (Equiv.swap 0 j) hE]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm (B : ℝ) 1]

/-- Sharper grid super-uniformity for exchangeable families: for any $(B + 1)$-exchangeable
$P$-almost everywhere measurable family $W : \Omega \to \mathrm{Fin}\,(B + 1) \to \mathcal{S}$,
measurable statistic $T : \mathcal{S} \to \mathbb{R}$, and level $\alpha \ge 0$,
$P(\hat p(T; W_0, (W_1, \dots, W_B)) \le \alpha) \le \lfloor (1 + B)\alpha \rfloor / (1 + B)$. -/
theorem measureReal_resampledPValue_le_div_natFloor {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}
    {W : Ω → Fin (B + 1) → 𝒮} (hW : ProbabilityTheory.IsExchangeable W P)
    (hW_meas : AEMeasurable W P) {T : 𝒮 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | resampledPValue T (W ω 0) (fun b : Fin B ↦ W ω b.succ) ≤ α} ≤
      (⌊(1 + (B : ℝ)) * α⌋₊ : ℝ) / (1 + (B : ℝ)) := by
  classical
  let E : Set (Fin (B + 1) → 𝒮) := {w | resampledPValue T (w 0) (fun b : Fin B ↦ w b.succ) ≤ α}
  have hE : MeasurableSet E := measurableSet_le (measurable_resampledPValue_cons hT)
    measurable_const
  have hpos : (0 : ℝ) < 1 + (B : ℝ) := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg B)
  have hsum := sum_swap_measureReal_eq hW hW_meas hE
  have h_int_j (j : Fin (B + 1)) :
      Integrable
        ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E}.indicator
          (fun _ : Ω ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator
      (hE.preimage (ProbabilityTheory.measurable_comp_perm hW_meas.measurable_mk (Equiv.swap 0 j)))
  have hpt (ω : Ω) :
      (∑ j : Fin (B + 1),
        ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E}.indicator
          (fun _ : Ω ↦ (1 : ℝ)) ω)) ≤
        (⌊(1 + (B : ℝ)) * α⌋₊ : ℝ) := by
    have hiff (j : Fin (B + 1)) :
        (fun k ↦ hW_meas.mk W ω (Equiv.swap 0 j k)) ∈ E ↔
          Nat.card {k : Fin (B + 1) //
            T (hW_meas.mk W ω j) ≤ T (hW_meas.mk W ω k)} ≤ ⌊(1 + (B : ℝ)) * α⌋₊ := by
      change resampledPValue T (hW_meas.mk W ω (Equiv.swap 0 j 0))
          (fun b : Fin B ↦ hW_meas.mk W ω (Equiv.swap 0 j b.succ)) ≤ α ↔ _
      rw [resampledPValue_swap_zero, div_le_iff₀ hpos, mul_comm α _,
        Nat.le_floor_iff (mul_nonneg hpos.le hα)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
    have hsum_eq : (∑ j : Fin (B + 1), if Nat.card {k : Fin (B + 1) //
        T (hW_meas.mk W ω j) ≤ T (hW_meas.mk W ω k)} ≤ ⌊(1 + (B : ℝ)) * α⌋₊ then (1 : ℝ)
        else 0) =
        ((Finset.univ.filter fun j : Fin (B + 1) ↦ Nat.card {k : Fin (B + 1) //
          T (hW_meas.mk W ω j) ≤ T (hW_meas.mk W ω k)} ≤ ⌊(1 + (B : ℝ)) * α⌋₊).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_eq]
    have hcard := card_filter_rank_le (fun k ↦ T (hW_meas.mk W ω k)) ⌊(1 + (B : ℝ)) * α⌋₊
    rw [natCard_fin_eq_card_filter] at hcard
    exact_mod_cast hcard
  have hle : (1 + (B : ℝ)) * P.real {ω | W ω ∈ E} ≤ (⌊(1 + (B : ℝ)) * α⌋₊ : ℝ) := by
    rw [hsum]
    exact (integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ h_int_j j)
      (integrable_const _) hpt).trans_eq (by simp)
  change P.real {ω | W ω ∈ E} ≤ _
  exact (le_div_iff₀ hpos).mpr (by linarith)

/-- General exchangeable super-uniformity: for any probability measure $P$ on $\Omega$, any
$(B + 1)$-exchangeable $P$-almost everywhere measurable family
$W : \Omega \to \mathrm{Fin}\,(B + 1) \to \mathcal{S}$, any measurable statistic
$T : \mathcal{S} \to \mathbb{R}$, and any significance level $\alpha \ge 0$,
$P(\hat p(T; W_0, (W_1, \dots, W_B)) \le \alpha) \le \alpha$. -/
theorem measureReal_resampledPValue_le {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}
    {W : Ω → Fin (B + 1) → 𝒮} (hW : ProbabilityTheory.IsExchangeable W P)
    (hW_meas : AEMeasurable W P) {T : 𝒮 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | resampledPValue T (W ω 0) (fun b : Fin B ↦ W ω b.succ) ≤ α} ≤ α := by
  have hpos : (0 : ℝ) < 1 + (B : ℝ) := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg B)
  exact (measureReal_resampledPValue_le_div_natFloor hW hW_meas hT hα).trans
    ((div_le_iff₀ hpos).mpr ((Nat.floor_le (mul_nonneg hpos.le hα)).trans_eq (mul_comm _ _)))

/-- Tie-free exact discrete rank uniformity: when $j \mapsto T(W_j(\omega))$ is $P$-almost surely
injective on $\mathrm{Fin}\,(B + 1)$, the rank $1 + \sum_{b=1}^B \mathbb{I}(T(W_0) \le T(W_b))$ is
uniformly distributed on $\{1, \dots, B + 1\}$ with mass $1 / (1 + B)$ at each $i$. -/
theorem measureReal_resampledRank_eq_one_div {Ω 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}
    {W : Ω → Fin (B + 1) → 𝒮} (hW : ProbabilityTheory.IsExchangeable W P)
    (hW_meas : AEMeasurable W P) {T : 𝒮 → ℝ} (hT : Measurable T)
    (h_inj : ∀ᵐ ω ∂P, Function.Injective (fun j : Fin (B + 1) ↦ T (W ω j)))
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ B + 1) :
    P.real {ω | 1 + Nat.card {b : Fin B // T (W ω 0) ≤ T (W ω b.succ)} = i} =
      1 / (1 + (B : ℝ)) := by
  classical
  let rTuple (w : Fin (B + 1) → 𝒮) : ℕ :=
    1 + Nat.card {b : Fin B // T (w 0) ≤ T (w b.succ)}
  let E : Set (Fin (B + 1) → 𝒮) := {w | rTuple w = i}
  have hr_meas : Measurable rTuple := by
    have heq : rTuple = fun w ↦ 1 + ∑ b : Fin B, if T (w 0) ≤ T (w b.succ) then 1 else 0 := by
      ext w
      dsimp only [rTuple]
      rw [natCard_fin_eq_card_filter, Finset.card_filter]
    rw [heq]
    refine measurable_const.add (Finset.measurable_sum Finset.univ fun b _ ↦ ?_)
    exact Measurable.ite (measurableSet_le (hT.comp (measurable_pi_apply 0))
      (hT.comp (measurable_pi_apply b.succ))) measurable_const measurable_const
  have hE : MeasurableSet E := hr_meas (measurableSet_singleton i)
  have hpos : (0 : ℝ) < 1 + (B : ℝ) := add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg B)
  have hsum := sum_swap_measureReal_eq hW hW_meas hE
  have hae_one :
      (fun ω ↦ ∑ j : Fin (B + 1),
        ({ω' | (fun k ↦ hW_meas.mk W ω' (Equiv.swap 0 j k)) ∈ E}.indicator
          (fun _ : Ω ↦ (1 : ℝ)) ω)) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [h_inj, hW_meas.ae_eq_mk] with ω hω_inj hω_mk
    have hiff (j : Fin (B + 1)) :
        (fun k ↦ hW_meas.mk W ω (Equiv.swap 0 j k)) ∈ E ↔
          Nat.card {k : Fin (B + 1) // T (W ω j) ≤ T (W ω k)} = i := by
      change rTuple (fun k ↦ hW_meas.mk W ω (Equiv.swap 0 j k)) = i ↔ _
      simp only [← hω_mk]
      have hcons : rTuple (fun k ↦ W ω (Equiv.swap 0 j k)) =
          Nat.card {k : Fin (B + 1) // T (W ω j) ≤ T (W ω k)} := by
        dsimp [rTuple]
        rw [natCard_fin_eq_card_filter, natCard_fin_eq_card_filter,
          Finset.card_filter, Finset.card_filter,
          ← Fintype.sum_equiv (Equiv.swap 0 j) _ _ fun _ ↦ rfl, Fin.sum_univ_succ]
        simp [Equiv.swap_apply_left]
      rw [hcons]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
    have hsum_eq : (∑ j : Fin (B + 1),
        if Nat.card {k : Fin (B + 1) // T (W ω j) ≤ T (W ω k)} = i then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin (B + 1) ↦
          Nat.card {k : Fin (B + 1) // T (W ω j) ≤ T (W ω k)} = i).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_eq]
    have hcard := card_filter_rank_eq_one_of_injective hω_inj hi₁ hi₂
    rw [natCard_fin_eq_card_filter] at hcard
    exact_mod_cast hcard
  rw [integral_congr_ae hae_one, integral_const, probReal_univ, one_smul] at hsum
  change P.real {ω | W ω ∈ E} = _
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

end ResampledPValue

end Papers.arxiv_2210_01516

end
