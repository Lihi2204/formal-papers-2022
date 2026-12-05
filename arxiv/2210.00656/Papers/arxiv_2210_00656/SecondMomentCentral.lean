module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.CylinderGeometry
public import Papers.arxiv_2210_00656.SecondMomentPeripheral

/-!
# Second-Moment Central Cylinder Pair Asymptotics and Marginal Upper Bound

This module establishes under standard Lean axioms the identification of `secondMomentCentralSet`
with `secondMomentCentralUnion`, the local Gaussian approximation on thin second-moment cylinder
pairs, the exact per-pair Gaussian asymptotic for admissible pairs `(k, κ)`, and the
marginal-relaxation asymptotic upper bound `(1 + ε) (ν · firstMomentAsymptotic ν n (M n))^2` in
Boris Pittel, *Perfect partitions of a random set of integers* (`arXiv:2210.00656`).

## Main declarations

* `evenZeroSumBox2_eq_secondMomentSingleBox`,
  `secondMomentCentralSet_eq_secondMomentCentralUnion`, `pairwiseDisjoint_secondMomentCentralPair`:
  exact bridge between the peripheral decomposition set and the central cylinder union.
* `secondMomentMarginalBox`, `secondMomentAdmissiblePairs`,
  `secondMomentPairBox_subset_marginal_product`: marginal divisibility relaxation and admissible
  pair enumeration.
* `norm_setIntegral_secondMoment_sub_gaussian_le`, `setIntegral_norm_secondMoment_pow_le`:
  third-order Taylor-to-Gaussian integral comparison on thin cylinder pairs.
* `tendsto_secondMomentCentralPair_admissible_of_eventually_one_le`,
  `tendsto_secondMomentCentralPair_admissible`: exact per-pair second-moment Gaussian asymptotic.
* `eventually_setIntegral_norm_secondMomentCentralSet_le`,
  `eventually_setIntegral_secondMomentCentralSet_le`,
  `eventually_setIntegral_secondMomentCentralSet_witness_three`: asymptotic second-moment central
  upper bounds and concrete `ν = 3` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`), Section 4 lines
1171–1286 (`\eqref{par}`, `\mathcal{C}^*`, `\mathcal{C}^*_{\mathbf{k}, \boldsymbol{\kappa}}`,
`L^* = 2\pi \nu^{\nu - 1/2}`).

## Formalization Notes

None (the missing factor $\nu$ on the intermediate quadratic display at line 1201 is documented and
repaired in `Papers/arxiv_2210_00656/CylinderGeometry.lean`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Set identifications, marginal tuple boxes, and pairwise disjointness -/

/-- `evenZeroSumBox2 ν` coincides with `secondMomentSingleBox ν`. -/
theorem evenZeroSumBox2_eq_secondMomentSingleBox (ν : ℕ) :
    evenZeroSumBox2 ν = secondMomentSingleBox ν := by
  ext k; rw [mem_evenZeroSumBox2_iff, mem_secondMomentSingleBox_iff]

/-- Exact equality between `secondMomentCentralSet` and `secondMomentCentralUnion`. -/
theorem secondMomentCentralSet_eq_secondMomentCentralUnion (ν n M : ℕ) :
    secondMomentCentralSet ν n M = secondMomentCentralUnion ν n M := by
  ext p
  rw [secondMomentCentralSet_def, secondMomentCentralUnion_def,
    evenZeroSumBox2_eq_secondMomentSingleBox]
  simp only [Set.mem_iUnion, Finset.mem_filter, mem_secondMomentPairBox_iff,
    secondMomentCentralPair_def, shiftCylinderClosed_def]
  constructor
  · rintro ⟨k, hk, κ, ⟨hκ, hdvd⟩, hp⟩
    exact ⟨(k, κ), ⟨hk, hκ, hdvd⟩, hp⟩
  · rintro ⟨⟨k, κ⟩, ⟨hk, hκ, hdvd⟩, hp⟩
    exact ⟨k, hk, κ, ⟨hκ, hdvd⟩, hp⟩

/-- Distinct pairs in `secondMomentPairBox ν` determine disjoint closed cylinder products whenever
`1 ≤ ν` and `log n / (M √n) < π / ν`. -/
theorem pairwiseDisjoint_secondMomentCentralPair {ν n M : ℕ} (hν : 1 ≤ ν)
    (hr : Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ)) < Real.pi / (ν : ℝ)) :
    Set.PairwiseDisjoint (secondMomentPairBox ν : Set ((Fin ν → ℤ) × (Fin ν → ℤ)))
      (fun q ↦ secondMomentCentralPair ν n M q.1 q.2) := by
  have hr0 : 0 ≤ Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [show Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ)) =
      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M : ℝ) by ring]
    exact div_nonneg (log_div_sqrt_nonneg n) (Nat.cast_nonneg M)
  intro q₁ hq₁ q₂ hq₂ hne
  change Disjoint (secondMomentCentralPair ν n M q₁.1 q₁.2)
    (secondMomentCentralPair ν n M q₂.1 q₂.2)
  rw [secondMomentCentralPair_def, secondMomentCentralPair_def]
  rcases ne_or_eq q₁.1 q₂.1 with h1 | h1
  · have hdisj := disjoint_shiftCylinderClosed_even_div_nu hν h1
      (mem_secondMomentSingleBox_iff.mp (mem_secondMomentPairBox_iff.mp hq₁).1).2.1
      (mem_secondMomentSingleBox_iff.mp (mem_secondMomentPairBox_iff.mp hq₂).1).2.1
      hr0 hr
    exact Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hdisj hp₁.1 hp₂.1
  · have h2 : q₁.2 ≠ q₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
    have hdisj := disjoint_shiftCylinderClosed_even_div_nu hν h2
      (mem_secondMomentSingleBox_iff.mp (mem_secondMomentPairBox_iff.mp hq₁).2.1).2.1
      (mem_secondMomentSingleBox_iff.mp (mem_secondMomentPairBox_iff.mp hq₂).2.1).2.1
      hr0 hr
    exact Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hdisj hp₁.2 hp₂.2

/-- Finite box of even zero-sum tuples in `[-2ν^2, 2ν^2]^ν` whose own coordinate differences
`k a₁ - k a₂` are all divisible by `2 * ν`. -/
noncomputable def secondMomentMarginalBox (ν : ℕ) : Finset (Fin ν → ℤ) := by
  classical
  exact (secondMomentSingleBox ν).filter fun k ↦ ∀ a₁ a₂, (2 * (ν : ℤ)) ∣ (k a₁ - k a₂)

/-- Unfolding lemma for `secondMomentMarginalBox`. -/
lemma secondMomentMarginalBox_def (ν : ℕ) :
    secondMomentMarginalBox ν = by
      classical
      exact (secondMomentSingleBox ν).filter
        fun k ↦ ∀ a₁ a₂, (2 * (ν : ℤ)) ∣ (k a₁ - k a₂) := rfl

@[simp, grind =]
theorem mem_secondMomentMarginalBox_iff {ν : ℕ} {k : Fin ν → ℤ} :
    k ∈ secondMomentMarginalBox ν ↔
      k ∈ secondMomentSingleBox ν ∧ ∀ a₁ a₂, (2 * (ν : ℤ)) ∣ (k a₁ - k a₂) := by
  classical
  rw [secondMomentMarginalBox_def, Finset.mem_filter]

/-- Every admissible second-moment tuple lies in `secondMomentMarginalBox ν`. -/
theorem secondMomentTuples_subset_secondMomentMarginalBox (ν : ℕ) :
    secondMomentTuples ν ⊆ secondMomentMarginalBox ν := by
  intro k hk
  exact mem_secondMomentMarginalBox_iff.mpr
    ⟨secondMomentTuples_subset_secondMomentSingleBox ν hk,
      (mem_secondMomentTuples_iff.mp hk).two_mul_dvd_sub⟩

/-- Marginal divisibility relaxation: for `1 ≤ ν`, every pair `(k, κ) ∈ secondMomentPairBox ν` lies
in `secondMomentMarginalBox ν ×ˢ secondMomentMarginalBox ν`. -/
theorem secondMomentPairBox_subset_marginal_product {ν : ℕ} (hν : 1 ≤ ν) :
    secondMomentPairBox ν ⊆ secondMomentMarginalBox ν ×ˢ secondMomentMarginalBox ν := by
  intro p hp
  obtain ⟨hk, hκ, hdvd⟩ := mem_secondMomentPairBox_iff.mp hp
  let i₀ : Fin ν := ⟨0, hν⟩
  refine Finset.mem_product.mpr ⟨mem_secondMomentMarginalBox_iff.mpr ⟨hk, fun a₁ a₂ ↦ ?_⟩,
    mem_secondMomentMarginalBox_iff.mpr ⟨hκ, fun b₁ b₂ ↦ ?_⟩⟩
  · rw [show p.1 a₁ - p.1 a₂ = (p.1 a₁ - p.2 i₀) - (p.1 a₂ - p.2 i₀) by ring]
    exact dvd_sub (hdvd a₁ i₀) (hdvd a₂ i₀)
  · rw [show p.2 b₁ - p.2 b₂ = (p.1 i₀ - p.2 b₂) - (p.1 i₀ - p.2 b₁) by ring]
    exact dvd_sub (hdvd i₀ b₂) (hdvd i₀ b₁)

/-- Finite set of admissible second-moment pairs `(k, κ) ∈ secondMomentTuples ν ×ˢ
secondMomentTuples ν` whose cross differences `k a - κ b` are all divisible by `2 * ν`. -/
noncomputable def secondMomentAdmissiblePairs (ν : ℕ) :
    Finset ((Fin ν → ℤ) × (Fin ν → ℤ)) := by
  classical
  exact (secondMomentTuples ν ×ˢ secondMomentTuples ν).filter
    fun p ↦ ∀ a b, (2 * (ν : ℤ)) ∣ (p.1 a - p.2 b)

/-- Unfolding lemma for `secondMomentAdmissiblePairs`. -/
lemma secondMomentAdmissiblePairs_def (ν : ℕ) :
    secondMomentAdmissiblePairs ν = by
      classical
      exact (secondMomentTuples ν ×ˢ secondMomentTuples ν).filter
        fun p ↦ ∀ a b, (2 * (ν : ℤ)) ∣ (p.1 a - p.2 b) := rfl

@[simp, grind =]
theorem mem_secondMomentAdmissiblePairs_iff {ν : ℕ} {p : (Fin ν → ℤ) × (Fin ν → ℤ)} :
    p ∈ secondMomentAdmissiblePairs ν ↔
      p.1 ∈ secondMomentTuples ν ∧ p.2 ∈ secondMomentTuples ν ∧
        ∀ a b, (2 * (ν : ℤ)) ∣ (p.1 a - p.2 b) := by
  classical
  rw [secondMomentAdmissiblePairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Every admissible second-moment pair lies in `secondMomentPairBox ν`. -/
theorem secondMomentAdmissiblePairs_subset_secondMomentPairBox (ν : ℕ) :
    secondMomentAdmissiblePairs ν ⊆ secondMomentPairBox ν := by
  intro p hp
  obtain ⟨hk, hκ, hdvd⟩ := mem_secondMomentAdmissiblePairs_iff.mp hp
  exact mem_secondMomentPairBox_iff.mpr ⟨secondMomentTuples_subset_secondMomentSingleBox ν hk,
    secondMomentTuples_subset_secondMomentSingleBox ν hκ, hdvd⟩

/-! ### Local Gaussian approximation on thin second-moment cylinder pairs -/

private lemma norm_secondMomentKernel_pow_sub_gaussian_le {ν n M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M)
    {k κ : Fin ν → ℤ} (hp_box : (k, κ) ∈ secondMomentPairBox ν)
    (hρ_half : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 2)
    {p : (Fin ν → ℝ) × (Fin ν → ℝ)} (hp : p ∈ secondMomentCentralPair ν n M k κ) :
    ‖(∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
          ∂uniformIccMeasure M) ^ n -
        (((ν : ℝ) ^ (2 * n) *
          (Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
              ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
            Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
              ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2)) : ℝ) : ℂ)‖ ≤
      (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
          Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))) *
        ((ν : ℝ) ^ (2 * n) *
          (Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
              ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
            Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
              ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2))) := by
  obtain ⟨hk_box, hκ_box, hdvd⟩ := mem_secondMomentPairBox_iff.mp hp_box
  have hk_sum := (mem_secondMomentSingleBox_iff.mp hk_box).2.2
  have hκ_sum := (mem_secondMomentSingleBox_iff.mp hκ_box).2.2
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let ρ : ℝ := Real.log (n : ℝ) / Real.sqrt (n : ℝ)
  have hρ0 : 0 ≤ ρ := log_div_sqrt_nonneg n
  let v₁ : Fin ν → ℝ := fun a ↦ (Real.pi / (ν : ℝ)) * (k a : ℝ)
  let v₂ : Fin ν → ℝ := fun b ↦ (Real.pi / (ν : ℝ)) * (κ b : ℝ)
  let ξ : Fin ν → ℝ := fun a ↦ (M : ℝ) * (partDiffCoord ν p.1 a - v₁ a)
  let η : Fin ν → ℝ := fun b ↦ (M : ℝ) * (partDiffCoord ν p.2 b - v₂ b)
  have hξ_sum : ∑ a : Fin ν, ξ a = 0 := by
    have hkR : ∑ a : Fin ν, (k a : ℝ) = 0 := by exact_mod_cast hk_sum
    simp only [ξ, v₁, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_partDiffCoord, hkR,
      mul_zero, sub_zero]
  have hη_sum : ∑ b : Fin ν, η b = 0 := by
    have hκR : ∑ b : Fin ν, (κ b : ℝ) = 0 := by exact_mod_cast hκ_sum
    simp only [η, v₂, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_partDiffCoord, hκR,
      mul_zero, sub_zero]
  have hξ_sq : ∑ a : Fin ν, (ξ a) ^ 2 ≤ ρ ^ 2 := by
    have h1 : ∑ a : Fin ν, (ξ a) ^ 2 =
        (M : ℝ) ^ 2 * ∑ a, (partDiffCoord ν p.1 a - v₁ a) ^ 2 := by
      simp only [ξ, mul_pow, ← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left hp.1.2 (sq_nonneg (M : ℝ))
    have h3 : (M : ℝ) ^ 2 * (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2 = ρ ^ 2 := by
      simp only [ρ]; field_simp [hM_pos.ne']
    linarith
  have hη_sq : ∑ b : Fin ν, (η b) ^ 2 ≤ ρ ^ 2 := by
    have h1 : ∑ b : Fin ν, (η b) ^ 2 =
        (M : ℝ) ^ 2 * ∑ b, (partDiffCoord ν p.2 b - v₂ b) ^ 2 := by
      simp only [η, mul_pow, ← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left hp.2.2 (sq_nonneg (M : ℝ))
    have h3 : (M : ℝ) ^ 2 * (Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ))) ^ 2 = ρ ^ 2 := by
      simp only [ρ]; field_simp [hM_pos.ne']
    linarith
  let W : ℂ := (((ν : ℂ) ^ 2))⁻¹ *
    ∑ a : Fin ν, ∑ b : Fin ν, uniformIccCharFun M ((ξ a - η b) / (M : ℝ))
  let u : ℝ := secondMomentCoeff M / (2 * (ν : ℝ)) *
    ((∑ a : Fin ν, (ξ a) ^ 2) + ∑ b : Fin ν, (η b) ^ 2)
  have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (secondMomentCoeff_pos hM).le (by positivity))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hν1 : (1 : ℝ) ≤ ν := Nat.one_le_cast.mpr hν
  have hu_le : u ≤ ρ ^ 2 := by
    have hc_half : secondMomentCoeff M / (2 * (ν : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [secondMomentCoeff_le_one hM]
    have hsum_nn : 0 ≤ (∑ a : Fin ν, (ξ a) ^ 2) + ∑ b : Fin ν, (η b) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      u ≤ (1 / 2) * (2 * ρ ^ 2) :=
        mul_le_mul hc_half (by linarith) hsum_nn (by positivity)
      _ = ρ ^ 2 := by ring
  have hW_err : ‖W - ((1 - u : ℝ) : ℂ)‖ ≤ (4 / 3) * ρ ^ 3 := by
    have hνC : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : W - ((1 - u : ℝ) : ℂ) = (((ν : ℂ) ^ 2))⁻¹ *
        ((∑ a : Fin ν, ∑ b : Fin ν, uniformIccCharFun M ((ξ a - η b) / (M : ℝ))) -
          (((ν : ℂ) ^ 2) - (((ν : ℝ) * secondMomentCoeff M / 2 : ℝ) : ℂ) *
            ((∑ a : Fin ν, (ξ a : ℂ) ^ 2) + ∑ b : Fin ν, (η b : ℂ) ^ 2))) := by
      simp only [W, u]; push_cast; field_simp [hνC]
    rw [hsub, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hcub := (norm_doubleSum_uniformIccCharFun_div_sub_le ν hM hξ_sum hη_sum).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (sum_abs_cube_le_of_sum_sq_le hρ0 hξ_sq)
          (sum_abs_cube_le_of_sum_sq_le hρ0 hη_sq)) (by positivity))
    calc
      ((ν : ℝ) ^ 2)⁻¹ * ‖(∑ a, ∑ b, uniformIccCharFun M ((ξ a - η b) / (M : ℝ))) - _‖
          ≤ ((ν : ℝ) ^ 2)⁻¹ * ((2 * (ν : ℝ) / 3) * (ρ ^ 3 + ρ ^ 3)) :=
        mul_le_mul_of_nonneg_left hcub (by positivity)
      _ = (ν : ℝ)⁻¹ * ((4 / 3) * ρ ^ 3) := by field_simp [hν_pos.ne']; ring
      _ ≤ 1 * ((4 / 3) * ρ ^ 3) :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hν1) (by positivity)
      _ = (4 / 3) * ρ ^ 3 := one_mul _
  have hF_eq : (∫ t, perfectCharKernel ν p.1 t * starRingEnd ℂ (perfectCharKernel ν p.2 t)
      ∂uniformIccMeasure M) ^ n = (ν : ℂ) ^ (2 * n) * W ^ n := by
    rw [integral_perfectCharKernel_mul_conj_uniformIccMeasure]
    have hper : ∀ a b : Fin ν,
        uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) =
          uniformIccCharFun M ((ξ a - η b) / (M : ℝ)) := fun a b ↦ by
      obtain ⟨m, hm⟩ := hdvd a b
      have hmR : (k a : ℝ) - (κ b : ℝ) = 2 * (ν : ℝ) * (m : ℝ) := by
        have : ((k a - κ b : ℤ) : ℝ) = ((2 * (ν : ℤ) * m : ℤ) : ℝ) := congrArg Int.cast hm
        push_cast at this; exact this
      have hsplit : partDiffCoord ν p.1 a - partDiffCoord ν p.2 b =
          ((2 * m : ℤ) : ℝ) * Real.pi + (ξ a - η b) / (M : ℝ) := by
        have hv : v₁ a - v₂ b = ((2 * m : ℤ) : ℝ) * Real.pi := by
          simp only [v₁, v₂]; rw [← mul_sub, hmR]; push_cast; field_simp [hν_pos.ne']
        have hdiff : (ξ a - η b) / (M : ℝ) =
            (partDiffCoord ν p.1 a - v₁ a) - (partDiffCoord ν p.2 b - v₂ b) := by
          simp only [ξ, η]; field_simp [hM_pos.ne']
        linarith
      rw [hsplit, uniformIccCharFun_add_even_pi M _ ⟨m, by ring⟩]
    simp_rw [hper]
    have hνC : (ν : ℂ) ^ (2 * n) * ((((ν : ℂ) ^ 2)⁻¹) ^ n) = 1 := by
      rw [pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))),
        one_pow]
    simp only [W, mul_pow, ← mul_assoc, hνC, one_mul]
  let α : ℝ := secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))
  have hG_eq : (ν : ℝ) ^ (2 * n) *
      (Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - v₁ a) ^ 2) *
        Real.exp (-α * ∑ b, (partDiffCoord ν p.2 b - v₂ b) ^ 2)) =
      (ν : ℝ) ^ (2 * n) * Real.exp (-(n : ℝ) * u) := by
    rw [← Real.exp_add]
    congr 2
    simp only [α, u, ξ, η, mul_pow, ← Finset.mul_sum]
    ring
  have hpow_cmp := norm_pow_sub_exp_pow_le hu0 hu_le hρ0 hρ_half (by norm_num : (0 : ℝ) ≤ 4 / 3)
    hW_err n
  rw [nat_mul_log_div_sqrt_cube n] at hpow_cmp
  change ‖_ - (((ν : ℝ) ^ (2 * n) *
      (Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - v₁ a) ^ 2) *
        Real.exp (-α * ∑ b, (partDiffCoord ν p.2 b - v₂ b) ^ 2)) : ℝ) : ℂ)‖ ≤ _
  rw [hF_eq, hG_eq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_sub,
    norm_mul, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hpow_cmp (by positivity)).trans_eq ?_
  ring

/-- Set-integral Gaussian approximation on any measurable subset `S ⊆ secondMomentCentralPair ν n M
k κ` when `(k, κ) ∈ secondMomentPairBox ν`, `1 ≤ ν`, `1 ≤ M`, and `log n / √n ≤ 1 / 2`. -/
theorem norm_setIntegral_secondMoment_sub_gaussian_le {ν n M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M)
    {k κ : Fin ν → ℤ} (hp_box : (k, κ) ∈ secondMomentPairBox ν)
    {S : Set ((Fin ν → ℝ) × (Fin ν → ℝ))} (hS_meas : MeasurableSet S)
    (hS : S ⊆ secondMomentCentralPair ν n M k κ)
    (hρ_half : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 2) :
    ‖(∫ p in S, (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
          ∂uniformIccMeasure M) ^ n) -
        (((ν : ℝ) ^ (2 * n) *
          ∫ p in S,
            Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
                ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
              Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
                ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2) : ℝ) : ℂ)‖ ≤
      (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
          Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))) *
        ((ν : ℝ) ^ (2 * n) *
          ∫ p in S,
            Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
                ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
              Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
                ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2)) := by
  let α : ℝ := secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))
  let F : (Fin ν → ℝ) × (Fin ν → ℝ) → ℂ := fun p ↦
    (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
      ∂uniformIccMeasure M) ^ n
  let G : (Fin ν → ℝ) × (Fin ν → ℝ) → ℝ := fun p ↦
    (ν : ℝ) ^ (2 * n) *
      (Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
        Real.exp (-α * ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2))
  let δ : ℝ := 2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
    Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))
  have hS_cube : S ⊆ fourierCube ν ×ˢ fourierCube ν :=
    hS.trans (secondMomentCentralPair_subset ν n M k κ)
  have hcpt : IsCompact (fourierCube ν ×ˢ fourierCube ν) :=
    (isCompact_fourierCube ν).prod (isCompact_fourierCube ν)
  have hF_int : IntegrableOn F S volume :=
    (((continuous_integral_perfectCharKernel_mul_conj ν M).pow n).continuousOn.integrableOn_compact
      hcpt).mono_set hS_cube
  have hG_cont : Continuous G :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun a _ ↦
          (((continuous_partDiffCoord ν a).comp continuous_fst).sub continuous_const).pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun b _ ↦
          (((continuous_partDiffCoord ν b).comp continuous_snd).sub continuous_const).pow 2))))
  have hG_int : IntegrableOn G S volume :=
    (hG_cont.continuousOn.integrableOn_compact hcpt).mono_set hS_cube
  have hG_intC : IntegrableOn (fun p ↦ (G p : ℂ)) S volume := hG_int.ofReal
  have hcast_int : ∫ p in S, (G p : ℂ) = (((ν : ℝ) ^ (2 * n) *
      ∫ p in S,
        Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
          Real.exp (-α *
            ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2) : ℝ) : ℂ) := by
    simp only [G]; rw [integral_complex_ofReal, integral_const_mul]
  change ‖(∫ p in S, F p) - _‖ ≤ _
  rw [← hcast_int, ← integral_sub hF_int hG_intC]
  calc
    ‖∫ p in S, (F p - (G p : ℂ))‖ ≤ ∫ p in S, ‖F p - (G p : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p in S, δ * G p := setIntegral_mono_on (hF_int.sub hG_intC).norm (hG_int.const_mul δ)
      hS_meas fun p hp ↦
        norm_secondMomentKernel_pow_sub_gaussian_le hν hM hp_box hρ_half (hS hp)
    _ = δ * ((ν : ℝ) ^ (2 * n) *
        ∫ p in S,
          Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
            Real.exp (-α *
              ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2)) := by
      simp only [G, integral_const_mul]

/-- Set-integral modulus upper bound on `S ⊆ secondMomentCentralPair ν n M k κ` comparing
`∫_S ‖𝔼[f(x, X) conj(f(x', X))]‖^n` to `(1 + δ) * ν^(2n)` times the factored Gaussian integral. -/
theorem setIntegral_norm_secondMoment_pow_le {ν n M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M)
    {k κ : Fin ν → ℤ} (hp_box : (k, κ) ∈ secondMomentPairBox ν)
    {S : Set ((Fin ν → ℝ) × (Fin ν → ℝ))} (hS_meas : MeasurableSet S)
    (hS : S ⊆ secondMomentCentralPair ν n M k κ)
    (hρ_half : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 2) :
    ∫ p in S,
        ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
          ∂uniformIccMeasure M‖ ^ n ≤
      (1 + 2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
          Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))) *
        ((ν : ℝ) ^ (2 * n) *
          ∫ p in S,
            Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
                ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
              Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))) *
                ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2)) := by
  let α : ℝ := secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (ν : ℝ))
  let F_norm : (Fin ν → ℝ) × (Fin ν → ℝ) → ℝ := fun p ↦
    ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
      ∂uniformIccMeasure M‖ ^ n
  let G : (Fin ν → ℝ) × (Fin ν → ℝ) → ℝ := fun p ↦
    (ν : ℝ) ^ (2 * n) *
      (Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
        Real.exp (-α * ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2))
  let δ : ℝ := 2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
    Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))
  have hS_cube : S ⊆ fourierCube ν ×ˢ fourierCube ν :=
    hS.trans (secondMomentCentralPair_subset ν n M k κ)
  have hcpt : IsCompact (fourierCube ν ×ˢ fourierCube ν) :=
    (isCompact_fourierCube ν).prod (isCompact_fourierCube ν)
  have hF_int : IntegrableOn F_norm S volume :=
    ((((continuous_integral_perfectCharKernel_mul_conj ν M).norm).pow n
      ).continuousOn.integrableOn_compact hcpt).mono_set hS_cube
  have hG_cont : Continuous G :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun a _ ↦
          (((continuous_partDiffCoord ν a).comp continuous_fst).sub continuous_const).pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun b _ ↦
          (((continuous_partDiffCoord ν b).comp continuous_snd).sub continuous_const).pow 2))))
  have hG_int : IntegrableOn G S volume :=
    (hG_cont.continuousOn.integrableOn_compact hcpt).mono_set hS_cube
  have hpt : ∀ p ∈ S, F_norm p ≤ (1 + δ) * G p := fun p hp ↦ by
    have hG0 : 0 ≤ G p := by simp only [G]; positivity
    have herr := norm_secondMomentKernel_pow_sub_gaussian_le hν hM hp_box hρ_half (hS hp)
    let z : ℂ := (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
      ∂uniformIccMeasure M) ^ n
    have htri : ‖z‖ - G p ≤ ‖z - (G p : ℂ)‖ := by
      have h := norm_sub_norm_le z (G p : ℂ)
      rwa [Complex.norm_real, Real.norm_of_nonneg hG0] at h
    have hfn : F_norm p = ‖z‖ := (norm_pow _ n).symm
    change ‖z - (G p : ℂ)‖ ≤ δ * G p at herr
    rw [hfn]; linarith
  calc
    ∫ p in S, F_norm p ≤ ∫ p in S, (1 + δ) * G p :=
      setIntegral_mono_on hF_int (hG_int.const_mul (1 + δ)) hS_meas hpt
    _ = (1 + δ) * ((ν : ℝ) ^ (2 * n) *
        ∫ p in S,
          Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - (Real.pi / (ν : ℝ)) * (k a : ℝ)) ^ 2) *
            Real.exp (-α *
              ∑ b, (partDiffCoord ν p.2 b - (Real.pi / (ν : ℝ)) * (κ b : ℝ)) ^ 2)) := by
      simp only [G, integral_const_mul]

/-! ### Per-pair and central-union second-moment asymptotics -/

private lemma setIntegral_prod_cylClosed_exp {ν : ℕ} (v₁ v₂ : Fin ν → ℝ) (r α : ℝ) :
    ∫ p in shiftCylinderClosed ν v₁ r ×ˢ shiftCylinderClosed ν v₂ r,
        Real.exp (-α * ∑ a, (partDiffCoord ν p.1 a - v₁ a) ^ 2) *
          Real.exp (-α * ∑ b, (partDiffCoord ν p.2 b - v₂ b) ^ 2) =
      (∫ x in shiftCylinderClosed ν v₁ r,
          Real.exp (-α * ∑ a, (partDiffCoord ν x a - v₁ a) ^ 2)) *
        (∫ x' in shiftCylinderClosed ν v₂ r,
          Real.exp (-α * ∑ b, (partDiffCoord ν x' b - v₂ b) ^ 2)) :=
  setIntegral_prod_mul
    (fun x ↦ Real.exp (-α * ∑ a, (partDiffCoord ν x a - v₁ a) ^ 2))
    (fun x' ↦ Real.exp (-α * ∑ b, (partDiffCoord ν x' b - v₂ b) ^ 2))
    (shiftCylinderClosed ν v₁ r) (shiftCylinderClosed ν v₂ r)

private lemma gapReal_secondMoment_eq {d : ℕ} {k : Fin (d + 1) → ℤ}
    (hk : IsSecondMomentTuple (d + 1) k) :
    gapReal (fun a ↦ (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)) =
      Real.pi * (secondMomentGap (d + 1) k : ℝ) := by
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  rw [gapReal_mul_eq d (div_pos Real.pi_pos hd_pos)]
  obtain ⟨m, hm⟩ := hk.two_mul_dvd_tupleRange
  have hm_gap : secondMomentGap (d + 1) k = 2 * ((d + 1 : ℕ) : ℤ) - 2 * m := by
    rw [secondMomentGap_def, hm,
      show 2 * ((d + 1 : ℕ) : ℤ) * m = ((d + 1 : ℕ) : ℤ) * (2 * m) by ring,
      Int.mul_ediv_cancel_left _ (by omega : ((d + 1 : ℕ) : ℤ) ≠ 0)]
  have hmR : (tupleRange k : ℝ) = 2 * (d + 1 : ℝ) * (m : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hm; push_cast at h; exact h
  rw [hm_gap, hmR]; push_cast; field_simp [hd_pos.ne']

private lemma gapReal_secondMoment_nonpos_of_not_mem {d : ℕ} {k : Fin (d + 1) → ℤ}
    (hk_marg : k ∈ secondMomentMarginalBox (d + 1)) (hk_not : k ∉ secondMomentTuples (d + 1)) :
    gapReal (fun a ↦ (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)) ≤ 0 := by
  obtain ⟨hk_single, hk_dvd⟩ := mem_secondMomentMarginalBox_iff.mp hk_marg
  obtain ⟨_, hk_even, hk_sum⟩ := mem_secondMomentSingleBox_iff.mp hk_single
  have hrange_ge : 2 * ((d + 1 : ℕ) : ℤ) ^ 2 ≤ tupleRange k := by
    by_contra hlt; push Not at hlt
    exact hk_not (mem_secondMomentTuples_iff.mpr
      (isSecondMomentTuple_iff _ _ |>.mpr ⟨hk_even, hk_sum, hk_dvd, by linarith⟩))
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  rw [gapReal_mul_eq d (div_pos Real.pi_pos hd_pos)]
  have hrangeR : 2 * (d + 1 : ℝ) ^ 2 ≤ (tupleRange k : ℝ) := by exact_mod_cast hrange_ge
  have hdiv : 2 * Real.pi * (d + 1 : ℝ) ≤ (Real.pi / (d + 1 : ℝ)) * (tupleRange k : ℝ) := by
    calc
      2 * Real.pi * (d + 1 : ℝ)
          = (Real.pi / (d + 1 : ℝ)) * (2 * (d + 1 : ℝ) ^ 2) := by field_simp [hd_pos.ne']
      _ ≤ (Real.pi / (d + 1 : ℝ)) * (tupleRange k : ℝ) :=
        mul_le_mul_of_nonneg_left hrangeR (by positivity)
  linarith

private lemma tendsto_centralRadius2 {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_) ?_ tendsto_log_div_sqrt_nat
  · rw [show Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ)) =
      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M n : ℝ) by ring]
    exact div_nonneg (log_div_sqrt_nonneg n) (Nat.cast_nonneg _)
  · filter_upwards [hM] with n hnM
    rw [show Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ)) =
      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M n : ℝ) by ring]
    exact div_le_self (log_div_sqrt_nonneg n) (Nat.one_le_cast.mpr hnM)

private lemma single_closed_gaussian_le {d n M : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {k : Fin (d + 1) → ℤ} (hk_marg : k ∈ secondMomentMarginalBox (d + 1)) {r : ℝ} (hr0 : 0 ≤ r) :
    ((2 * Real.pi) ^ (d + 1))⁻¹ *
        ((d + 1 : ℝ) ^ n *
          ∫ x in shiftCylinderClosed (d + 1) (fun a ↦ (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)) r,
            Real.exp (-(secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (d + 1 : ℝ))) *
              ∑ a, (partDiffCoord (d + 1) x a - (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)) ^ 2)) ≤
      cylAsymptoticTerm (d + 1) n M
        ((if k ∈ secondMomentTuples (d + 1) then secondMomentLineLength (d + 1) k else 0) +
          2 * r / Real.sqrt (d + 1 : ℝ)) := by
  let v : Fin (d + 1) → ℝ := fun a ↦ (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)
  have hv_sum : ∑ a : Fin (d + 1), v a = 0 := by
    have hk_sum := (mem_secondMomentSingleBox_iff.mp
      (mem_secondMomentMarginalBox_iff.mp hk_marg).1).2.2
    have hkR : ∑ a : Fin (d + 1), (k a : ℝ) = 0 := by exact_mod_cast hk_sum
    simp only [v, ← Finset.mul_sum, hkR, mul_zero]
  let α : ℝ := secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
  have hα_pos : 0 < α := by
    have := secondMomentCoeff_pos hM; have := Nat.cast_pos (α := ℝ).mpr hn
    have := Nat.cast_pos (α := ℝ).mpr hM; positivity
  have hhi := setIntegral_shiftCylinderClosed_exp_le d hv_sum hα_pos hr0
  have hscale := gaussian_scale_eq_cylAsymptoticTerm hd1 hn hM (max (gapReal v + 2 * r) 0)
  have h1 : ((2 * Real.pi) ^ (d + 1))⁻¹ *
      ((d + 1 : ℝ) ^ n *
        ∫ x in shiftCylinderClosed (d + 1) v r,
          Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v a) ^ 2)) ≤
      cylAsymptoticTerm (d + 1) n M (max (gapReal v + 2 * r) 0 / Real.sqrt (d + 1 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi (by positivity))
      (by positivity)).trans_eq hscale
  refine h1.trans ?_
  have hlen_le : max (gapReal v + 2 * r) 0 / Real.sqrt (d + 1 : ℝ) ≤
      (if k ∈ secondMomentTuples (d + 1) then secondMomentLineLength (d + 1) k else 0) +
        2 * r / Real.sqrt (d + 1 : ℝ) := by
    split_ifs with hk_adm
    · have hk' := mem_secondMomentTuples_iff.mp hk_adm
      have hgap := gapReal_secondMoment_eq hk'
      have hgap_pos : 0 < gapReal v := by
        rw [hgap]; exact mul_pos Real.pi_pos (Int.cast_pos.mpr
          (secondMomentGap_pos_of_isSecondMomentTuple hk'))
      rw [max_eq_left (by linarith), add_div, hgap, secondMomentLineLength_def]
      push_cast; exact le_rfl
    · have hgap_le := gapReal_secondMoment_nonpos_of_not_mem hk_marg hk_adm
      have hmax : max (gapReal v + 2 * r) 0 ≤ 2 * r := max_le (by linarith) (by linarith)
      rw [zero_add]
      exact div_le_div_of_nonneg_right hmax (Real.sqrt_nonneg _)
  rw [cylAsymptoticTerm_def, cylAsymptoticTerm_def]
  have := secondMomentCoeff_pos hM
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlen_le (by positivity))
    (by positivity)

/-- Per-pair second-moment central Gaussian asymptotic for admissible pairs `(k, κ)` when `2 ≤ ν`
and `1 ≤ M n` eventually. -/
theorem tendsto_secondMomentCentralPair_admissible_of_eventually_one_le {ν : ℕ} (hν : 2 ≤ ν)
    {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) {k κ : Fin ν → ℤ}
    (hk : k ∈ secondMomentTuples ν) (hκ : κ ∈ secondMomentTuples ν)
    (hdvd : ∀ a b, (2 * (ν : ℤ)) ∣ (k a - κ b)) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ (2 * ν))⁻¹ *
        (∫ p in secondMomentCentralPair ν n (M n) k κ,
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)) ^ n).re) /
        (cylAsymptoticTerm ν n (M n) (secondMomentLineLength ν k) *
          cylAsymptoticTerm ν n (M n) (secondMomentLineLength ν κ)))
      atTop (𝓝 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, ν = d + 1 := ⟨ν - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hd1 : 1 ≤ d := by omega
  have hk' := mem_secondMomentTuples_iff.mp hk
  have hκ' := mem_secondMomentTuples_iff.mp hκ
  have hp_box : (k, κ) ∈ secondMomentPairBox (d + 1) :=
    secondMomentAdmissiblePairs_subset_secondMomentPairBox (d + 1)
      (mem_secondMomentAdmissiblePairs_iff.mpr ⟨hk, hκ, hdvd⟩)
  let v₁ : Fin (d + 1) → ℝ := fun a ↦ (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)
  let v₂ : Fin (d + 1) → ℝ := fun b ↦ (Real.pi / (d + 1 : ℝ)) * (κ b : ℝ)
  have hv₁_sum : ∑ a : Fin (d + 1), v₁ a = 0 := by
    have hkR : ∑ a : Fin (d + 1), (k a : ℝ) = 0 := by exact_mod_cast hk'.sum_eq_zero
    simp only [v₁, ← Finset.mul_sum, hkR, mul_zero]
  have hv₂_sum : ∑ b : Fin (d + 1), v₂ b = 0 := by
    have hκR : ∑ b : Fin (d + 1), (κ b : ℝ) = 0 := by exact_mod_cast hκ'.sum_eq_zero
    simp only [v₂, ← Finset.mul_sum, hκR, mul_zero]
  have hgap₁ : gapReal v₁ = Real.pi * (secondMomentGap (d + 1) k : ℝ) :=
    gapReal_secondMoment_eq hk'
  have hgap₂ : gapReal v₂ = Real.pi * (secondMomentGap (d + 1) κ : ℝ) :=
    gapReal_secondMoment_eq hκ'
  have hgap₁_pos : 0 < gapReal v₁ := by
    rw [hgap₁]; exact mul_pos Real.pi_pos (Int.cast_pos.mpr
      (secondMomentGap_pos_of_isSecondMomentTuple hk'))
  have hgap₂_pos : 0 < gapReal v₂ := by
    rw [hgap₂]; exact mul_pos Real.pi_pos (Int.cast_pos.mpr
      (secondMomentGap_pos_of_isSecondMomentTuple hκ'))
  have hL₁_eq : gapReal v₁ / Real.sqrt (d + 1 : ℝ) = secondMomentLineLength (d + 1) k := by
    rw [hgap₁, secondMomentLineLength_def]; push_cast; rfl
  have hL₂_eq : gapReal v₂ / Real.sqrt (d + 1 : ℝ) = secondMomentLineLength (d + 1) κ := by
    rw [hgap₂, secondMomentLineLength_def]; push_cast; rfl
  let r : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))
  let δ : ℕ → ℝ := fun n ↦
    2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
      Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_log_pow_three_div_sqrt_nat.const_mul (2 * (4 / 3 + 1 / 4 : ℝ))
    rw [mul_zero] at h1
    simpa [δ] using h1.mul ((Real.continuous_exp.tendsto 0).comp h1)
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_centralRadius2 hM
  have h2r_lim : Tendsto (fun n ↦ 2 * r n) atTop (𝓝 0) := by simpa using hr_lim.const_mul 2
  let R : ℕ → ℝ := fun n ↦
    Real.sqrt (secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 /
      (2 * (d + 1 : ℝ)) / (d : ℝ)) * r n
  have hR_atTop : Tendsto R atTop atTop := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 / (6 * (d + 1 : ℝ) * (d : ℝ))) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlog_atTop
    filter_upwards [hM, eventually_ge_atTop 2] with n hnM hn2
    have hM_pos : (0 : ℝ) < M n := Nat.cast_pos.mpr hnM
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hR_simp : R n = Real.sqrt (secondMomentCoeff (M n) / (2 * (d + 1 : ℝ) * (d : ℝ))) *
        Real.log (n : ℝ) := by
      simp only [R, r]
      have h_in : secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 /
          (2 * (d + 1 : ℝ)) / (d : ℝ) =
          (secondMomentCoeff (M n) / (2 * (d + 1 : ℝ) * (d : ℝ))) *
            ((M n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [div_div, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [h_in, Real.sqrt_mul (by have := secondMomentCoeff_pos hnM; positivity),
        Real.sqrt_sq (by positivity)]
      field_simp [hM_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [hR_simp]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
      (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
    have hc3 := one_third_le_secondMomentCoeff hnM
    exact (by field_simp [(Nat.cast_pos (α := ℝ).mpr hd1).ne']; ring :
      1 / (6 * (d + 1 : ℝ) * (d : ℝ)) =
      (1 / 3) / (2 * (d + 1 : ℝ) * (d : ℝ))).trans_le
      (div_le_div_of_nonneg_right hc3 (by positivity))
  let Φ : ℕ → ℝ := fun n ↦
    ((Real.sqrt Real.pi)⁻¹ * ∫ s in Set.Ioo (-R n) (R n), Real.exp (-s ^ 2)) ^ d
  have hΦ_lim : Tendsto Φ atTop (𝓝 1) := by
    have h1 := (tendsto_Ioo_exp_neg_sq.comp hR_atTop).const_mul (Real.sqrt Real.pi)⁻¹
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
    simpa [Φ] using h1.pow d
  let lo_fn : ℕ → ℝ := fun n ↦
    (1 - δ n) * ((1 - 2 * r n / gapReal v₁) * Φ n) * ((1 - 2 * r n / gapReal v₂) * Φ n)
  let hi_fn : ℕ → ℝ := fun n ↦
    (1 + δ n) * (1 + 2 * r n / gapReal v₁) * (1 + 2 * r n / gapReal v₂)
  have hlo_lim : Tendsto lo_fn atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 - δ n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hδ_lim
    have h2 : Tendsto (fun n ↦ (1 - 2 * r n / gapReal v₁) * Φ n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (h2r_lim.div_const (gapReal v₁))).mul hΦ_lim
    have h3 : Tendsto (fun n ↦ (1 - 2 * r n / gapReal v₂) * Φ n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (h2r_lim.div_const (gapReal v₂))).mul hΦ_lim
    simpa only [lo_fn, mul_one] using (h1.mul h2).mul h3
  have hhi_lim : Tendsto hi_fn atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 + δ n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hδ_lim
    have h2 : Tendsto (fun n ↦ 1 + 2 * r n / gapReal v₁) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (h2r_lim.div_const (gapReal v₁))
    have h3 : Tendsto (fun n ↦ 1 + 2 * r n / gapReal v₂) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (h2r_lim.div_const (gapReal v₂))
    simpa only [hi_fn, mul_one] using (h1.mul h2).mul h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hM, eventually_ge_atTop 2,
      tendsto_log_div_sqrt_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hδ_lim.eventually (ge_mem_nhds one_pos),
      h2r_lim.eventually (ge_mem_nhds hgap₁_pos),
      h2r_lim.eventually (ge_mem_nhds hgap₂_pos)]
      with n hnM hn2 hρ_half hδ1 hr_gap₁ hr_gap₂
    have hn1 : 1 ≤ n := by omega
    have hr_pos : 0 < r n := div_pos (Real.log_pos (by exact_mod_cast hn2))
      (mul_pos (Nat.cast_pos.mpr hnM) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)))
    let α : ℝ := secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
    have hα_pos : 0 < α := by have := secondMomentCoeff_pos hnM; positivity
    have hdiff := norm_setIntegral_secondMoment_sub_gaussian_le (by omega : 1 ≤ d + 1) hnM hp_box
      (measurableSet_secondMomentCentralPair _ _ _ _ _) Set.Subset.rfl hρ_half
    have hcast : (↑(d + 1) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
    have hre_ge : (1 - δ n) * ((d + 1 : ℝ) ^ (2 * n) *
        ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
          Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2)) ≤
        (∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
          (∫ η, perfectCharKernel (d + 1) p.1 η * starRingEnd ℂ (perfectCharKernel (d + 1) p.2 η)
            ∂uniformIccMeasure (M n)) ^ n).re := by
      have habs := (Complex.abs_re_le_norm _).trans hdiff
      rw [Complex.sub_re, Complex.ofReal_re] at habs
      simp only [α, v₁, v₂, δ, hcast] at habs ⊢
      linarith [(abs_sub_le_iff.mp habs).2]
    have hpair_eq : secondMomentCentralPair (d + 1) n (M n) k κ =
        shiftCylinderClosed (d + 1) v₁ (r n) ×ˢ shiftCylinderClosed (d + 1) v₂ (r n) := by
      simp only [secondMomentCentralPair_def, v₁, v₂, r, hcast]
    have hopen_prod :
        (∫ x in shiftCylinder (d + 1) v₁ (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2)) *
          (∫ x' in shiftCylinder (d + 1) v₂ (r n),
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)) ≤
        ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
          Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2) := by
      rw [hpair_eq, setIntegral_prod_cylClosed_exp]
      have hmono₁ : ∫ x in shiftCylinder (d + 1) v₁ (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2) ≤
          ∫ x in shiftCylinderClosed (d + 1) v₁ (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2) :=
        setIntegral_mono_set
          ((integrableOn_fourierCube_of_continuous (Real.continuous_exp.comp
            (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
              ((continuous_partDiffCoord _ a).sub continuous_const).pow 2)))).mono_set
            (shiftCylinderClosed_subset_fourierCube _ _ _))
          (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (Filter.Eventually.of_forall (shiftCylinder_subset_shiftCylinderClosed _ _ _))
      have hmono₂ : ∫ x' in shiftCylinder (d + 1) v₂ (r n),
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2) ≤
          ∫ x' in shiftCylinderClosed (d + 1) v₂ (r n),
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2) :=
        setIntegral_mono_set
          ((integrableOn_fourierCube_of_continuous (Real.continuous_exp.comp
            (continuous_const.mul (continuous_finsetSum _ fun b _ ↦
              ((continuous_partDiffCoord _ b).sub continuous_const).pow 2)))).mono_set
            (shiftCylinderClosed_subset_fourierCube _ _ _))
          (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (Filter.Eventually.of_forall (shiftCylinder_subset_shiftCylinderClosed _ _ _))
      exact mul_le_mul hmono₁ hmono₂
        (setIntegral_nonneg (measurableSet_shiftCylinder _ _ _) fun _ _ ↦ by positivity)
        (setIntegral_nonneg (measurableSet_shiftCylinderClosed _ _ _) fun _ _ ↦ by positivity)
    have hlo₁ := le_setIntegral_shiftCylinder_exp hd1 hv₁_sum hα_pos hr_pos hr_gap₁
    have hlo₂ := le_setIntegral_shiftCylinder_exp hd1 hv₂_sum hα_pos hr_pos hr_gap₂
    have hΦ_eq : ((Real.sqrt Real.pi)⁻¹ *
        ∫ s in Set.Ioo (-Real.sqrt (α / (d : ℝ)) * r n) (Real.sqrt (α / (d : ℝ)) * r n),
          Real.exp (-s ^ 2)) ^ d = Φ n := by
      simp only [Φ, R, α, neg_mul]
    rw [hΦ_eq] at hlo₁ hlo₂
    have hscale₁ := gaussian_scale_eq_cylAsymptoticTerm hd1 hn1 hnM (gapReal v₁ - 2 * r n)
    have hscale₂ := gaussian_scale_eq_cylAsymptoticTerm hd1 hn1 hnM (gapReal v₂ - 2 * r n)
    have hfac₁ : ((1 - 2 * r n / gapReal v₁) * Φ n) *
          cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) ≤
        ((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
          ∫ x in shiftCylinder (d + 1) v₁ (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlo₁ (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) ^ n))
        (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (d + 1))⁻¹)
      refine le_trans ?_ h1
      have hlhs : ((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
          (((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * (gapReal v₁ - 2 * r n)) *
            (Φ n * (Real.sqrt (Real.pi / α)) ^ d))) =
          Φ n * cylAsymptoticTerm (d + 1) n (M n)
            ((gapReal v₁ - 2 * r n) / Real.sqrt (d + 1 : ℝ)) := by
        rw [← hscale₁]; simp only [α]; ring
      rw [hlhs]
      have hlin : cylAsymptoticTerm (d + 1) n (M n)
          ((gapReal v₁ - 2 * r n) / Real.sqrt (d + 1 : ℝ)) =
          (1 - 2 * r n / gapReal v₁) *
            cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) := by
        rw [← hL₁_eq, cylAsymptoticTerm_def, cylAsymptoticTerm_def]
        field_simp [hgap₁_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d + 1)).ne']
      rw [hlin]; ring_nf; exact le_rfl
    have hfac₂ : ((1 - 2 * r n / gapReal v₂) * Φ n) *
          cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ) ≤
        ((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
          ∫ x' in shiftCylinder (d + 1) v₂ (r n),
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlo₂ (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) ^ n))
        (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (d + 1))⁻¹)
      refine le_trans ?_ h1
      have hlhs : ((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
          (((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * (gapReal v₂ - 2 * r n)) *
            (Φ n * (Real.sqrt (Real.pi / α)) ^ d))) =
          Φ n * cylAsymptoticTerm (d + 1) n (M n)
            ((gapReal v₂ - 2 * r n) / Real.sqrt (d + 1 : ℝ)) := by
        rw [← hscale₂]; simp only [α]; ring
      rw [hlhs]
      have hlin : cylAsymptoticTerm (d + 1) n (M n)
          ((gapReal v₂ - 2 * r n) / Real.sqrt (d + 1 : ℝ)) =
          (1 - 2 * r n / gapReal v₂) *
            cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ) := by
        rw [← hL₂_eq, cylAsymptoticTerm_def, cylAsymptoticTerm_def]
        field_simp [hgap₂_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d + 1)).ne']
      rw [hlin]; ring_nf; exact le_rfl
    have hA₁_pos : 0 < cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) := by
      rw [cylAsymptoticTerm_def]
      have := secondMomentCoeff_pos hnM; have := Nat.cast_pos (α := ℝ).mpr hnM
      have := Nat.cast_pos (α := ℝ).mpr hn1
      have := secondMomentLineLength_pos_of_isSecondMomentTuple hk'; positivity
    have hA₂_pos : 0 < cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ) := by
      rw [cylAsymptoticTerm_def]
      have := secondMomentCoeff_pos hnM; have := Nat.cast_pos (α := ℝ).mpr hnM
      have := Nat.cast_pos (α := ℝ).mpr hn1
      have := secondMomentLineLength_pos_of_isSecondMomentTuple hκ'; positivity
    have hΦ_nn : 0 ≤ Φ n := pow_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)) d
    have hprod_lo := mul_le_mul hfac₁ hfac₂
      (mul_nonneg (mul_nonneg (by linarith [div_le_one_of_le₀ hr_gap₂ hgap₂_pos.le]) hΦ_nn)
        hA₂_pos.le)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_shiftCylinder _ _ _) fun _ _ ↦ by positivity)))
    have h2n_eq : ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ * (d + 1 : ℝ) ^ (2 * n) =
        (((2 * Real.pi) ^ (d + 1))⁻¹ * (d + 1 : ℝ) ^ n) *
          (((2 * Real.pi) ^ (d + 1))⁻¹ * (d + 1 : ℝ) ^ n) := by
      rw [two_mul (d + 1), pow_add, mul_inv, two_mul n, pow_add]; ring
    have hnum_ge : lo_fn n *
          (cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) *
            cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ)) ≤
        ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
          (∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
            (∫ η, perfectCharKernel (d + 1) p.1 η * starRingEnd ℂ (perfectCharKernel (d + 1) p.2 η)
              ∂uniformIccMeasure (M n)) ^ n).re := by
      have hstep1 := mul_le_mul_of_nonneg_left hprod_lo (sub_nonneg.mpr hδ1)
      have hstep2 : (1 - δ n) *
            ((((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
                ∫ x in shiftCylinder (d + 1) v₁ (r n),
                  Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2))) *
              (((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
                ∫ x' in shiftCylinder (d + 1) v₂ (r n),
                  Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)))) ≤
          ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
            ((1 - δ n) * ((d + 1 : ℝ) ^ (2 * n) *
              ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
                Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
                  Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2))) := by
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hopen_prod
            (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ * (d + 1 : ℝ) ^ (2 * n)))
          (sub_nonneg.mpr hδ1)
        calc
          (1 - δ n) *
              ((((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
                  ∫ x in shiftCylinder (d + 1) v₁ (r n),
                    Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2))) *
                (((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
                  ∫ x' in shiftCylinder (d + 1) v₂ (r n),
                    Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2))))
              = (1 - δ n) * ((((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ * (d + 1 : ℝ) ^ (2 * n)) *
                  ((∫ x in shiftCylinder (d + 1) v₁ (r n),
                      Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2)) *
                    (∫ x' in shiftCylinder (d + 1) v₂ (r n),
                      Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)))) := by
            rw [h2n_eq]; ring
          _ ≤ (1 - δ n) * ((((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ * (d + 1 : ℝ) ^ (2 * n)) *
                ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
                  Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
                    Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2)) := hm
          _ = ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
                ((1 - δ n) * ((d + 1 : ℝ) ^ (2 * n) *
                  ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
                    Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
                      Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2))) := by
            ring
      have hstep3 := hstep2.trans
        (mul_le_mul_of_nonneg_left hre_ge (by positivity))
      exact (by simp only [lo_fn]; ring : lo_fn n * _ = _).trans_le (hstep1.trans hstep3)
    exact (le_div_iff₀ (mul_pos hA₁_pos hA₂_pos)).mpr hnum_ge
  · filter_upwards [hM, eventually_ge_atTop 2,
      tendsto_log_div_sqrt_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hnM hn2 hρ_half
    have hn1 : 1 ≤ n := by omega
    have hr0 : 0 ≤ r n := by
      rw [show r n = (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M n : ℝ) by simp only [r]; ring]
      exact div_nonneg (log_div_sqrt_nonneg n) (Nat.cast_nonneg _)
    let α : ℝ := secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
    have hdiff := norm_setIntegral_secondMoment_sub_gaussian_le (by omega : 1 ≤ d + 1) hnM hp_box
      (measurableSet_secondMomentCentralPair _ _ _ _ _) Set.Subset.rfl hρ_half
    have hcast : (↑(d + 1) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
    have hre_le : (∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
          (∫ η, perfectCharKernel (d + 1) p.1 η * starRingEnd ℂ (perfectCharKernel (d + 1) p.2 η)
            ∂uniformIccMeasure (M n)) ^ n).re ≤
        (1 + δ n) * ((d + 1 : ℝ) ^ (2 * n) *
          ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
              Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2)) := by
      have habs := (Complex.abs_re_le_norm _).trans hdiff
      rw [Complex.sub_re, Complex.ofReal_re] at habs
      simp only [α, v₁, v₂, δ, hcast] at habs ⊢
      linarith [(abs_sub_le_iff.mp habs).1]
    have hpair_eq : secondMomentCentralPair (d + 1) n (M n) k κ =
        shiftCylinderClosed (d + 1) v₁ (r n) ×ˢ shiftCylinderClosed (d + 1) v₂ (r n) := by
      simp only [secondMomentCentralPair_def, v₁, v₂, r, hcast]
    have hprod_eq : ∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
          Real.exp (-α * ∑ a, (partDiffCoord (d + 1) p.1 a - v₁ a) ^ 2) *
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) p.2 b - v₂ b) ^ 2) =
        (∫ x in shiftCylinderClosed (d + 1) v₁ (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2)) *
          (∫ x' in shiftCylinderClosed (d + 1) v₂ (r n),
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)) := by
      rw [hpair_eq, setIntegral_prod_cylClosed_exp]
    have hhi₁ := single_closed_gaussian_le hd1 hn1 hnM
      (secondMomentTuples_subset_secondMomentMarginalBox (d + 1) hk) hr0
    have hhi₂ := single_closed_gaussian_le hd1 hn1 hnM
      (secondMomentTuples_subset_secondMomentMarginalBox (d + 1) hκ) hr0
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot] at hhi₁
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hκ hnot] at hhi₂
    have hlin₁ : cylAsymptoticTerm (d + 1) n (M n)
        (secondMomentLineLength (d + 1) k + 2 * r n / Real.sqrt (d + 1 : ℝ)) =
        (1 + 2 * r n / gapReal v₁) *
          cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) := by
      rw [← hL₁_eq, cylAsymptoticTerm_def, cylAsymptoticTerm_def]
      field_simp [hgap₁_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d + 1)).ne']
    have hlin₂ : cylAsymptoticTerm (d + 1) n (M n)
        (secondMomentLineLength (d + 1) κ + 2 * r n / Real.sqrt (d + 1 : ℝ)) =
        (1 + 2 * r n / gapReal v₂) *
          cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ) := by
      rw [← hL₂_eq, cylAsymptoticTerm_def, cylAsymptoticTerm_def]
      field_simp [hgap₂_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d + 1)).ne']
    rw [hlin₁] at hhi₁; rw [hlin₂] at hhi₂
    have hA₁_pos : 0 < cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) := by
      rw [cylAsymptoticTerm_def]
      have := secondMomentCoeff_pos hnM; have := Nat.cast_pos (α := ℝ).mpr hnM
      have := Nat.cast_pos (α := ℝ).mpr hn1
      have := secondMomentLineLength_pos_of_isSecondMomentTuple hk'; positivity
    have hA₂_pos : 0 < cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ) := by
      rw [cylAsymptoticTerm_def]
      have := secondMomentCoeff_pos hnM; have := Nat.cast_pos (α := ℝ).mpr hnM
      have := Nat.cast_pos (α := ℝ).mpr hn1
      have := secondMomentLineLength_pos_of_isSecondMomentTuple hκ'; positivity
    have hprod_hi := mul_le_mul hhi₁ hhi₂
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_shiftCylinderClosed _ _ _) fun _ _ ↦ by positivity)))
      (mul_nonneg (by positivity : 0 ≤ 1 + 2 * r n / gapReal v₁) hA₁_pos.le)
    have h2n_eq : ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ * (d + 1 : ℝ) ^ (2 * n) =
        (((2 * Real.pi) ^ (d + 1))⁻¹ * (d + 1 : ℝ) ^ n) *
          (((2 * Real.pi) ^ (d + 1))⁻¹ * (d + 1 : ℝ) ^ n) := by
      rw [two_mul (d + 1), pow_add, mul_inv, two_mul n, pow_add]; ring
    have hnum_le : ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
          (∫ p in secondMomentCentralPair (d + 1) n (M n) k κ,
            (∫ η, perfectCharKernel (d + 1) p.1 η * starRingEnd ℂ (perfectCharKernel (d + 1) p.2 η)
              ∂uniformIccMeasure (M n)) ^ n).re ≤
        hi_fn n *
          (cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) k) *
            cylAsymptoticTerm (d + 1) n (M n) (secondMomentLineLength (d + 1) κ)) := by
      have h1 := mul_le_mul_of_nonneg_left hre_le
        (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹)
      rw [hprod_eq] at h1
      have h2 : ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
            ((1 + δ n) * ((d + 1 : ℝ) ^ (2 * n) *
              ((∫ x in shiftCylinderClosed (d + 1) v₁ (r n),
                  Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2)) *
                (∫ x' in shiftCylinderClosed (d + 1) v₂ (r n),
                  Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2))))) =
          (1 + δ n) *
            ((((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
                ∫ x in shiftCylinderClosed (d + 1) v₁ (r n),
                  Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2))) *
              (((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
                ∫ x' in shiftCylinderClosed (d + 1) v₂ (r n),
                  Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)))) := by
        have hmul := congrArg ((1 + δ n) * ·) h2n_eq
        linear_combination (∫ x in shiftCylinderClosed (d + 1) v₁ (r n),
            Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - v₁ a) ^ 2)) *
          (∫ x' in shiftCylinderClosed (d + 1) v₂ (r n),
            Real.exp (-α * ∑ b, (partDiffCoord (d + 1) x' b - v₂ b) ^ 2)) * hmul
      have h3 := (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_left hprod_hi (by positivity : 0 ≤ 1 + δ n))
      exact h3.trans_eq (by simp only [hi_fn]; ring)
    exact (div_le_iff₀ (mul_pos hA₁_pos hA₂_pos)).mpr hnum_le

/-- Per-pair second-moment central Gaussian asymptotic for admissible pairs `(k, κ)` when `2 ≤ ν`
and `M n → ∞`. -/
theorem tendsto_secondMomentCentralPair_admissible {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {k κ : Fin ν → ℤ}
    (hk : k ∈ secondMomentTuples ν) (hκ : κ ∈ secondMomentTuples ν)
    (hdvd : ∀ a b, (2 * (ν : ℤ)) ∣ (k a - κ b)) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ (2 * ν))⁻¹ *
        (∫ p in secondMomentCentralPair ν n (M n) k κ,
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)) ^ n).re) /
        (cylAsymptoticTerm ν n (M n) (secondMomentLineLength ν k) *
          cylAsymptoticTerm ν n (M n) (secondMomentLineLength ν κ)))
      atTop (𝓝 1) :=
  tendsto_secondMomentCentralPair_admissible_of_eventually_one_le hν
    (hM.eventually_ge_atTop 1) hk hκ hdvd

/-! ### Marginal-relaxation central-union asymptotic upper bounds -/

private lemma cylAsymptoticTerm_total_secondMoment {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    cylAsymptoticTerm ν n M (2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 1 / 2)) =
      (ν : ℝ) * firstMomentAsymptotic ν n M := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq_pos : 0 < (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^
      (((ν : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos
      (by have := secondMomentCoeff_pos hM; have := Nat.cast_pos (α := ℝ).mpr hn; positivity) _
  have hpow : (ν : ℝ) ^ ((ν : ℝ) - 1 / 2) = (ν : ℝ) * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
    rw [show (ν : ℝ) - 1 / 2 = 1 + ((ν : ℝ) - 3 / 2) by ring,
      Real.rpow_add hν_pos, Real.rpow_one]
  rw [cylAsymptoticTerm_def, firstMomentAsymptotic_def, hpow]
  field_simp [Real.pi_pos.ne', hM_pos.ne', hq_pos.ne']

/-- Asymptotic modulus upper bound on `secondMomentCentralSet ν n (M n)` via marginal divisibility
relaxation when `2 ≤ ν` and `1 ≤ M n` eventually. -/
theorem eventually_setIntegral_norm_secondMomentCentralSet_le_of_eventually_one_le {ν : ℕ}
    (hν : 2 ≤ ν) {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        ∫ p in secondMomentCentralSet ν n (M n),
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)‖ ^ n ≤
        (1 + ε) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, ν = d + 1 := ⟨ν - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  let r : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((M n : ℝ) * Real.sqrt (n : ℝ))
  let δ : ℕ → ℝ := fun n ↦
    2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
      Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_log_pow_three_div_sqrt_nat.const_mul (2 * (4 / 3 + 1 / 4 : ℝ))
    rw [mul_zero] at h1
    simpa [δ] using h1.mul ((Real.continuous_exp.tendsto 0).comp h1)
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_centralRadius2 hM
  let L_tot : ℝ := 2 * Real.pi * ((d + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) - 1 / 2)
  have hL_tot_pos : 0 < L_tot := by
    dsimp only [L_tot]
    have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    positivity
  let C_card : ℝ := (((secondMomentMarginalBox (d + 1)).card : ℝ) *
    (2 / Real.sqrt (d + 1 : ℝ))) / L_tot
  let up_fn : ℕ → ℝ := fun n ↦ (1 + δ n) * (1 + C_card * r n) ^ 2
  have hup_lim : Tendsto up_fn atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 + δ n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hδ_lim
    have h2 : Tendsto (fun n ↦ 1 + C_card * r n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hr_lim.const_mul C_card)
    simpa only [up_fn, one_pow, mul_one] using h1.mul (h2.pow 2)
  filter_upwards [hM, eventually_ge_atTop 1,
    tendsto_log_div_sqrt_nat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hr_lim.eventually (gt_mem_nhds (div_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.succ_pos d)))),
    hup_lim.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))]
    with n hnM hn1 hρ_half hr_pi hup_le
  have hr0 : 0 ≤ r n := by
    rw [show r n = (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) / (M n : ℝ) by simp only [r]; ring]
    exact div_nonneg (log_div_sqrt_nonneg n) (Nat.cast_nonneg _)
  have hdisj := pairwiseDisjoint_secondMomentCentralPair (by omega : 1 ≤ d + 1) hr_pi
  have hcpt : IsCompact (fourierCube (d + 1) ×ˢ fourierCube (d + 1)) :=
    (isCompact_fourierCube (d + 1)).prod (isCompact_fourierCube (d + 1))
  let F_norm : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) → ℝ := fun p ↦
    ‖∫ η, perfectCharKernel (d + 1) p.1 η * starRingEnd ℂ (perfectCharKernel (d + 1) p.2 η)
      ∂uniformIccMeasure (M n)‖ ^ n
  have hint_pair : ∀ q ∈ secondMomentPairBox (d + 1),
      IntegrableOn F_norm (secondMomentCentralPair (d + 1) n (M n) q.1 q.2) volume :=
    fun q _ ↦ ((((continuous_integral_perfectCharKernel_mul_conj (d + 1) (M n)).norm).pow n
      ).continuousOn.integrableOn_compact hcpt).mono_set
      (secondMomentCentralPair_subset (d + 1) n (M n) q.1 q.2)
  rw [secondMomentCentralSet_eq_secondMomentCentralUnion, secondMomentCentralUnion_def,
    integral_biUnion_finset (secondMomentPairBox (d + 1))
      (fun q _ ↦ measurableSet_secondMomentCentralPair (d + 1) n (M n) q.1 q.2) hdisj hint_pair,
    Finset.mul_sum]
  let α : ℝ := secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 / (2 * (d + 1 : ℝ))
  let I_1d : (Fin (d + 1) → ℤ) → ℝ := fun k ↦
    ((2 * Real.pi) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) ^ n *
      ∫ x in shiftCylinderClosed (d + 1) (fun a ↦ (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)) (r n),
        Real.exp (-α * ∑ a, (partDiffCoord (d + 1) x a - (Real.pi / (d + 1 : ℝ)) * (k a : ℝ)) ^ 2))
  have hI_nn : ∀ k, 0 ≤ I_1d k := fun k ↦
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_shiftCylinderClosed _ _ _) fun _ _ ↦ by positivity))
  have h2n_eq : ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ * (d + 1 : ℝ) ^ (2 * n) =
      (((2 * Real.pi) ^ (d + 1))⁻¹ * (d + 1 : ℝ) ^ n) *
        (((2 * Real.pi) ^ (d + 1))⁻¹ * (d + 1 : ℝ) ^ n) := by
    rw [two_mul (d + 1), pow_add, mul_inv, two_mul n, pow_add]; ring
  have hcast : (((d + 1 : ℕ) : ℝ)) = (d + 1 : ℝ) := by push_cast; rfl
  have hpair_le : ∀ q ∈ secondMomentPairBox (d + 1),
      ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
        ∫ p in secondMomentCentralPair (d + 1) n (M n) q.1 q.2, F_norm p ≤
        (1 + δ n) * (I_1d q.1 * I_1d q.2) := fun q hq ↦ by
    have hle := mul_le_mul_of_nonneg_left
      (setIntegral_norm_secondMoment_pow_le (by omega : 1 ≤ d + 1) hnM hq
        (measurableSet_secondMomentCentralPair _ _ _ _ _) Set.Subset.rfl hρ_half)
      (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹)
    refine hle.trans_eq ?_
    have hprod : ∫ p in secondMomentCentralPair (d + 1) n (M n) q.1 q.2,
          Real.exp (-(secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 /
                (2 * ((d + 1 : ℕ) : ℝ))) *
              ∑ a,
                (partDiffCoord (d + 1) p.1 a -
                  (Real.pi / ((d + 1 : ℕ) : ℝ)) * (q.1 a : ℝ)) ^ 2) *
            Real.exp (-(secondMomentCoeff (M n) * (n : ℝ) * (M n : ℝ) ^ 2 /
                (2 * ((d + 1 : ℕ) : ℝ))) *
              ∑ b,
                (partDiffCoord (d + 1) p.2 b -
                  (Real.pi / ((d + 1 : ℕ) : ℝ)) * (q.2 b : ℝ)) ^ 2) =
        (∫ x in shiftCylinderClosed (d + 1)
            (fun a ↦ (Real.pi / (d + 1 : ℝ)) * (q.1 a : ℝ)) (r n),
            Real.exp (-α * ∑ a,
              (partDiffCoord (d + 1) x a - (Real.pi / (d + 1 : ℝ)) * (q.1 a : ℝ)) ^ 2)) *
          (∫ x' in shiftCylinderClosed (d + 1)
              (fun b ↦ (Real.pi / (d + 1 : ℝ)) * (q.2 b : ℝ)) (r n),
            Real.exp (-α * ∑ b,
              (partDiffCoord (d + 1) x' b - (Real.pi / (d + 1 : ℝ)) * (q.2 b : ℝ)) ^ 2)) := by
      rw [secondMomentCentralPair_def, setIntegral_prod_cylClosed_exp]
      simp only [α, r, hcast]
    rw [hprod]
    simp only [I_1d, δ, hcast]
    have hmul := congrArg ((1 + 2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) *
      Real.exp (2 * (4 / 3 + 1 / 4) * ((Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)))) * ·) h2n_eq
    linear_combination (∫ x in shiftCylinderClosed (d + 1)
        (fun a ↦ (Real.pi / (d + 1 : ℝ)) * (q.1 a : ℝ)) (r n),
          Real.exp (-α * ∑ a,
            (partDiffCoord (d + 1) x a - (Real.pi / (d + 1 : ℝ)) * (q.1 a : ℝ)) ^ 2)) *
      (∫ x' in shiftCylinderClosed (d + 1)
        (fun b ↦ (Real.pi / (d + 1 : ℝ)) * (q.2 b : ℝ)) (r n),
          Real.exp (-α * ∑ b,
            (partDiffCoord (d + 1) x' b - (Real.pi / (d + 1 : ℝ)) * (q.2 b : ℝ)) ^ 2)) * hmul
  have hsum_pair : ∑ q ∈ secondMomentPairBox (d + 1),
        ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
          ∫ p in secondMomentCentralPair (d + 1) n (M n) q.1 q.2, F_norm p ≤
      (1 + δ n) * (∑ k ∈ secondMomentMarginalBox (d + 1), I_1d k) ^ 2 := by
    calc
      ∑ q ∈ secondMomentPairBox (d + 1),
          ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
            ∫ p in secondMomentCentralPair (d + 1) n (M n) q.1 q.2, F_norm p
          ≤ ∑ q ∈ secondMomentPairBox (d + 1), (1 + δ n) * (I_1d q.1 * I_1d q.2) :=
        Finset.sum_le_sum hpair_le
      _ ≤ ∑ q ∈ secondMomentMarginalBox (d + 1) ×ˢ secondMomentMarginalBox (d + 1),
            (1 + δ n) * (I_1d q.1 * I_1d q.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (secondMomentPairBox_subset_marginal_product (by omega))
          fun q _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (hI_nn q.1) (hI_nn q.2))
      _ = (1 + δ n) * (∑ k ∈ secondMomentMarginalBox (d + 1), I_1d k) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product, sq]
        congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_1d : ∑ k ∈ secondMomentMarginalBox (d + 1), I_1d k ≤
      (1 + C_card * r n) * (((d + 1 : ℕ) : ℝ) * firstMomentAsymptotic (d + 1) n (M n)) := by
    have hterm_le : ∀ k ∈ secondMomentMarginalBox (d + 1),
        I_1d k ≤ cylAsymptoticTerm (d + 1) n (M n)
          ((if k ∈ secondMomentTuples (d + 1) then secondMomentLineLength (d + 1) k else 0) +
            2 * r n / Real.sqrt (d + 1 : ℝ)) :=
      fun k hk ↦ single_closed_gaussian_le hd1 hn1 hnM hk hr0
    have hsum_cyl : ∑ k ∈ secondMomentMarginalBox (d + 1),
          cylAsymptoticTerm (d + 1) n (M n)
            ((if k ∈ secondMomentTuples (d + 1) then secondMomentLineLength (d + 1) k else 0) +
              2 * r n / Real.sqrt (d + 1 : ℝ)) =
        cylAsymptoticTerm (d + 1) n (M n)
          ((∑ k ∈ secondMomentMarginalBox (d + 1),
              if k ∈ secondMomentTuples (d + 1) then secondMomentLineLength (d + 1) k else 0) +
            ((secondMomentMarginalBox (d + 1)).card : ℝ) *
              (2 * r n / Real.sqrt (d + 1 : ℝ))) := by
      simp only [cylAsymptoticTerm_def, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_L : (∑ k ∈ secondMomentMarginalBox (d + 1),
          if k ∈ secondMomentTuples (d + 1) then secondMomentLineLength (d + 1) k else 0) =
        L_tot := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (secondMomentTuples_subset_secondMomentMarginalBox (d + 1)),
        sum_secondMomentLineLength (by omega)]
    have hlin_tot : cylAsymptoticTerm (d + 1) n (M n)
        (L_tot + ((secondMomentMarginalBox (d + 1)).card : ℝ) *
          (2 * r n / Real.sqrt (d + 1 : ℝ))) =
        (1 + C_card * r n) * cylAsymptoticTerm (d + 1) n (M n) L_tot := by
      simp only [cylAsymptoticTerm_def, C_card]
      field_simp [hL_tot_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
    calc
      ∑ k ∈ secondMomentMarginalBox (d + 1), I_1d k
          ≤ _ := Finset.sum_le_sum hterm_le
      _ = _ := by rw [hsum_cyl, hsum_L, hlin_tot,
        cylAsymptoticTerm_total_secondMoment (by omega) hn1 hnM]
  have hsq_le : (∑ k ∈ secondMomentMarginalBox (d + 1), I_1d k) ^ 2 ≤
      (1 + C_card * r n) ^ 2 * (((d + 1 : ℕ) : ℝ) * firstMomentAsymptotic (d + 1) n (M n)) ^ 2 :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hI_nn k) hsum_1d 2).trans_eq (mul_pow _ _ 2)
  calc
    ∑ q ∈ secondMomentPairBox (d + 1),
        ((2 * Real.pi) ^ (2 * (d + 1)))⁻¹ *
          ∫ p in secondMomentCentralPair (d + 1) n (M n) q.1 q.2, F_norm p
        ≤ (1 + δ n) * ((1 + C_card * r n) ^ 2 *
            (((d + 1 : ℕ) : ℝ) * firstMomentAsymptotic (d + 1) n (M n)) ^ 2) :=
      hsum_pair.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    _ = up_fn n * (((d + 1 : ℕ) : ℝ) * firstMomentAsymptotic (d + 1) n (M n)) ^ 2 := by
      simp only [up_fn]; ring
    _ ≤ (1 + ε) * (((d + 1 : ℕ) : ℝ) * firstMomentAsymptotic (d + 1) n (M n)) ^ 2 :=
      mul_le_mul_of_nonneg_right hup_le (sq_nonneg _)

/-- Asymptotic modulus upper bound on `secondMomentCentralSet ν n (M n)` when `2 ≤ ν` and
`M n → ∞`. -/
theorem eventually_setIntegral_norm_secondMomentCentralSet_le {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        ∫ p in secondMomentCentralSet ν n (M n),
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)‖ ^ n ≤
        (1 + ε) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 :=
  eventually_setIntegral_norm_secondMomentCentralSet_le_of_eventually_one_le hν
    (hM.eventually_ge_atTop 1) hε

/-- Asymptotic real-part upper bound on `secondMomentCentralSet ν n (M n)` when `2 ≤ ν` and
`1 ≤ M n` eventually. -/
theorem eventually_setIntegral_secondMomentCentralSet_le_of_eventually_one_le {ν : ℕ} (hν : 2 ≤ ν)
    {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 1 ≤ M n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        (∫ p in secondMomentCentralSet ν n (M n),
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)) ^ n).re ≤
        (1 + ε) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 := by
  filter_upwards [eventually_setIntegral_norm_secondMomentCentralSet_le_of_eventually_one_le hν
    hM hε] with n hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
  calc
    (∫ p in secondMomentCentralSet ν n (M n),
        (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
           ∂uniformIccMeasure (M n)) ^ n).re
        ≤ ‖∫ p in secondMomentCentralSet ν n (M n),
            (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
              ∂uniformIccMeasure (M n)) ^ n‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ∫ p in secondMomentCentralSet ν n (M n),
          ‖(∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)) ^ n‖ := norm_integral_le_integral_norm _
    _ = ∫ p in secondMomentCentralSet ν n (M n),
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)‖ ^ n := by simp_rw [norm_pow]

/-- Asymptotic real-part upper bound on `secondMomentCentralSet ν n (M n)` when `2 ≤ ν` and
`M n → ∞`. -/
theorem eventually_setIntegral_secondMomentCentralSet_le {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        (∫ p in secondMomentCentralSet ν n (M n),
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)) ^ n).re ≤
        (1 + ε) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 :=
  eventually_setIntegral_secondMomentCentralSet_le_of_eventually_one_le hν
    (hM.eventually_ge_atTop 1) hε

/-- Concrete witness at `ν = 3` and `M n = n + 1` showing that the normalized central
second-moment contribution is eventually bounded above by
`(5 / 4) * (3 * firstMomentAsymptotic 3 n (n + 1))^2`. -/
theorem eventually_setIntegral_secondMomentCentralSet_witness_three :
    ∀ᶠ n in atTop,
      ((2 * Real.pi) ^ 6)⁻¹ *
        (∫ p in secondMomentCentralSet 3 n (n + 1),
          (∫ η, perfectCharKernel 3 p.1 η * starRingEnd ℂ (perfectCharKernel 3 p.2 η)
            ∂uniformIccMeasure (n + 1)) ^ n).re ≤
        (5 / 4 : ℝ) * (3 * firstMomentAsymptotic 3 n (n + 1)) ^ 2 := by
  refine (eventually_setIntegral_secondMomentCentralSet_le (ν := 3) (by decide : 2 ≤ 3)
    (tendsto_add_atTop_nat 1) (ε := 1 / 4) (by norm_num)).mono fun n hn ↦ ?_
  norm_num at hn ⊢
  exact hn

end Papers.arxiv_2210_00656
