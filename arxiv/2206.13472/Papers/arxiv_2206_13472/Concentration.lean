module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Rigollet, Austin J. Stromme, "On
   the sample complexity of entropic optimal transport", arXiv:2206.13472 (v1),
   https://arxiv.org/abs/2206.13472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.VectorBernstein
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concentration Inequalities for Entropic Optimal Transport

This module establishes the product-sample independence bridges and concentration inequalities used
in the high-probability sample-complexity analysis of entropic optimal transport:

1. **Product sample bridges**: pushforward product-measure identities for two independent i.i.d.
   samples `X` and `Y`, joint independence of `Sum.elim X Y`, marginal product laws for arbitrary
   pairs `(X i, Y j)`, and independence and product-law preservation for permuted pairings
   `k ↦ (X k, Y (σ k))`.
2. **Hilbert-space bounded-differences concentration**: exponential deviation bound for the squared
   norm of the empirical average of `m > 0` mutually independent, zero-mean, a.e. `C`-bounded
   random vectors in a separable real Hilbert space, obtained by combining McDiarmid's bounded
   differences inequality (`ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le`)
   with Hilbert-space `L²` orthogonality (`ProbabilityTheory.iIndepFun.integral_norm_sum_le_sqrt`).
3. **Hoeffding's decoupling inequality for empirical product measures**: permutation averaging over
   `Equiv.Perm (Fin n)` and convexity of `Real.exp` yield a sub-Gaussian MGF bound and two-sided
   exponential tail bound for `(μ_n ⊗ ν_n)(a)` when `a ∈ L∞(μ ⊗ ν)` has mean zero.

## Main declarations

* Product sample bridges:
  `ProbabilityTheory.EntropicOT.measurePreserving_samplePair`,
  `ProbabilityTheory.EntropicOT.iIndepFun_sumElim_of_indepFun`,
  `ProbabilityTheory.EntropicOT.map_pair_eq_prod`,
  `ProbabilityTheory.EntropicOT.measurePreserving_pair_perm`,
  `ProbabilityTheory.EntropicOT.iIndepFun_pair_perm`
* Hilbert-space bounded differences concentration:
  `ProbabilityTheory.EntropicOT.measureReal_norm_average_sq_gt_le`,
  `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_norm_average_sq_le`
* Hoeffding decoupling for `(μ_n ⊗ ν_n)(a)`:
  `ProbabilityTheory.EntropicOT.hasSubgaussianMGF_empiricalProduct_avg`,
  `ProbabilityTheory.EntropicOT.measureReal_abs_empiricalProduct_avg_gt_le`,
  `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_abs_empiricalProduct_avg_le`

## Source correspondence

* `main.tex`:
  - `\label{lem:bounded_differences}` (Appendix A.1):
    `ProbabilityTheory.EntropicOT.measureReal_norm_average_sq_gt_le`,
    `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_norm_average_sq_le`.
  - `\label{lem:u_statistics_trick}` (Section 4.3):
    `ProbabilityTheory.EntropicOT.hasSubgaussianMGF_empiricalProduct_avg`,
    `ProbabilityTheory.EntropicOT.measureReal_abs_empiricalProduct_avg_gt_le`,
    `ProbabilityTheory.EntropicOT.one_sub_two_exp_le_measureReal_abs_empiricalProduct_avg_le`.

-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal

namespace Papers.arxiv_2206_13472

/-! ### 1. Product sample bridges -/

section ProductBridges

/-- Two mutually independent i.i.d. samples `X : ι₁ → Ω → E₁` with marginal `μ` and
`Y : ι₂ → Ω → E₂` with marginal `ν` jointly push `P` forward to the product measure
`(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)`. -/
theorem measurePreserving_samplePair
    {Ω E₁ E₂ ι₁ ι₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁]
    [MeasurableSpace E₂] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E₁} {ν : Measure E₂}
    {X : ι₁ → Ω → E₁} {Y : ι₂ → Ω → E₂}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    MeasurePreserving (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) P
      ((Measure.pi fun _ : ι₁ ↦ μ).prod (Measure.pi fun _ : ι₂ ↦ ν)) := by
  have hX_pi_meas : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hY_pi_meas : Measurable (fun ω j ↦ Y j ω) := Measurable.of_eval hY_meas
  refine ⟨hX_pi_meas.prodMk hY_pi_meas, ?_⟩
  rw [hXY_indep.map_prod_eq_prod_map_map hX_pi_meas.aemeasurable hY_pi_meas.aemeasurable,
    hX_indep.map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable),
    hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_meas j).aemeasurable)]
  simp_rw [hX_map, hY_map]

/-- If `X : ι₁ → Ω → E` and `Y : ι₂ → Ω → E` are mutually independent families of
measurable random variables and the two sample tuples are independent of each other, then the
combined family `Sum.elim X Y : ι₁ ⊕ ι₂ → Ω → E` is mutually independent. -/
theorem iIndepFun_sumElim_of_indepFun
    {Ω E ι₁ ι₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Finite ι₁] [Finite ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι₁ → Ω → E} {Y : ι₂ → Ω → E}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    iIndepFun (Sum.elim X Y) P := by
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let : Fintype ι₂ := Fintype.ofFinite ι₂
  have hS_meas : ∀ k : ι₁ ⊕ ι₂, Measurable (Sum.elim X Y k) := Sum.rec hX_meas hY_meas
  have hX_pi_meas : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hY_pi_meas : Measurable (fun ω j ↦ Y j ω) := Measurable.of_eval hY_meas
  have h_pair_map : P.map (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) =
      (Measure.pi fun i ↦ P.map (X i)).prod (Measure.pi fun j ↦ P.map (Y j)) := by
    rw [hXY_indep.map_prod_eq_prod_map_map hX_pi_meas.aemeasurable hY_pi_meas.aemeasurable,
      hX_indep.map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable),
      hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_meas j).aemeasurable)]
  have h_mp_pair : MeasurePreserving (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) P
      ((Measure.pi fun i ↦ P.map (Sum.elim X Y (.inl i))).prod
        (Measure.pi fun j ↦ P.map (Sum.elim X Y (.inr j)))) :=
    ⟨hX_pi_meas.prodMk hY_pi_meas, h_pair_map⟩
  have h_mp_sum := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι₁ ⊕ ι₂ ↦ E)
    (fun k ↦ P.map (Sum.elim X Y k))).comp h_mp_pair
  have h_comp_eq : ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ E)).symm ∘
      fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) = fun ω k ↦ Sum.elim X Y k ω := by
    funext ω k
    cases k <;> rfl
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hS_meas k).aemeasurable)).2 ?_
  rw [← h_comp_eq]
  exact h_mp_sum.map_eq

/-- Under mutual independence of the sample tuples `X` and `Y`, every single pair `(X i, Y j)` has
joint law `μ.prod ν`. -/
theorem map_pair_eq_prod
    {Ω E₁ E₂ ι₁ ι₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁]
    [MeasurableSpace E₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E₁} {ν : Measure E₂} {X : ι₁ → Ω → E₁} {Y : ι₂ → Ω → E₂}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (i : ι₁) (j : ι₂) :
    P.map (fun ω ↦ (X i ω, Y j ω)) = μ.prod ν := by
  have hind : IndepFun (X i) (Y j) P :=
    hXY_indep.comp (measurable_pi_apply i) (measurable_pi_apply j)
  rw [hind.map_prod_eq_prod_map_map (hX_meas i).aemeasurable (hY_meas j).aemeasurable,
    hX_map i, hY_map j]

/-- For any fixed permutation `σ : Equiv.Perm ι`, the permuted pairing
`ω ↦ k ↦ (X k ω, Y (σ k) ω)` pushes `P` forward to `Measure.pi (fun _ ↦ μ.prod ν)`. -/
theorem measurePreserving_pair_perm
    {Ω E₁ E₂ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E₁} {ν : Measure E₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ι → Ω → E₁} {Y : ι → Ω → E₂}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (σ : Equiv.Perm ι) :
    MeasurePreserving (fun ω k ↦ (X k ω, Y (σ k) ω)) P
      (Measure.pi fun _ : ι ↦ μ.prod ν) := by
  have hmp_pair := measurePreserving_samplePair hX_meas hY_meas hX_map hY_map
    hX_indep hY_indep hXY_indep
  have hmp_perm : MeasurePreserving
      (Prod.map (id : (ι → E₁) → (ι → E₁))
        (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E₂) σ.symm))
      ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν))
      ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν)) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_piCongrLeft (α := fun _ : ι ↦ E₂) (fun _ : ι ↦ ν) σ.symm)
  have hmp_arrow :=
    (measurePreserving_arrowProdEquivProdArrow E₁ E₂ ι (fun _ ↦ μ) (fun _ ↦ ν)).symm
  have hmp_all := hmp_arrow.comp (hmp_perm.comp hmp_pair)
  have h_eq : ((MeasurableEquiv.arrowProdEquivProdArrow E₁ E₂ ι).symm ∘
      Prod.map id (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E₂) σ.symm) ∘
      fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) = fun ω k ↦ (X k ω, Y (σ k) ω) := by
    funext ω k
    simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rwa [h_eq] at hmp_all

/-- For any fixed permutation `σ : Equiv.Perm ι`, the permuted paired samples
`k ↦ (X k, Y (σ k))` are mutually independent. -/
theorem iIndepFun_pair_perm
    {Ω E₁ E₂ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E₁} {ν : Measure E₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ι → Ω → E₁} {Y : ι → Ω → E₂}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (σ : Equiv.Perm ι) :
    iIndepFun (fun k ω ↦ (X k ω, Y (σ k) ω)) P := by
  let : Fintype ι := Fintype.ofFinite ι
  have hmeas : ∀ k : ι, AEMeasurable (fun ω ↦ (X k ω, Y (σ k) ω)) P := fun k ↦
    ((hX_meas k).prodMk (hY_meas (σ k))).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).2 ?_
  have hmp := measurePreserving_pair_perm hX_meas hY_meas hX_map hY_map
    hX_indep hY_indep hXY_indep σ
  rw [hmp.map_eq]
  congr 1
  funext k
  exact (map_pair_eq_prod hX_meas hY_meas hX_map hY_map hXY_indep k (σ k)).symm

end ProductBridges

/-! ### 2. Hilbert-space bounded differences concentration -/

section HilbertBoundedDifferences

private noncomputable def clipBall {H : Type*} [NormedAddCommGroup H] (C : ℝ) (v : H) : H :=
  if ‖v‖ ≤ C then v else 0

private lemma measurable_clipBall {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] (C : ℝ) : Measurable (clipBall (H := H) C) :=
  Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_id measurable_const

private lemma norm_clipBall_le {H : Type*} [NormedAddCommGroup H] {C : ℝ} (hC : 0 ≤ C) (v : H) :
    ‖clipBall C v‖ ≤ C := by
  dsimp [clipBall]
  split_ifs with h
  · exact h
  · simpa using hC

private lemma clipBall_eq_self {H : Type*} [NormedAddCommGroup H] {C : ℝ} {v : H}
    (hv : ‖v‖ ≤ C) : clipBall C v = v := by
  simp [clipBall, hv]

private lemma hasBoundedDifferences_norm_avg_clipBall {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {m : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    HasBoundedDifferences
      (fun x : Fin m → H ↦ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x k)‖)
      (fun _ : Fin m ↦ 2 * C / (m : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  have hdiff :
      ((m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x k)) -
          ((m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x' k)) =
        (m : ℝ)⁻¹ • (clipBall C (x i) - clipBall C (x' i)) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      rw [hxx' j hji, sub_self]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    |‖(m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x k)‖ -
        ‖(m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x' k)‖|
      ≤ ‖((m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x k)) -
          ((m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x' k))‖ := abs_norm_sub_norm_le _ _
    _ = ‖(m : ℝ)⁻¹ • (clipBall C (x i) - clipBall C (x' i))‖ := by rw [hdiff]
    _ = (m : ℝ)⁻¹ * ‖clipBall C (x i) - clipBall C (x' i)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    _ ≤ (m : ℝ)⁻¹ * (‖clipBall C (x i)‖ + ‖clipBall C (x' i)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ ≤ (m : ℝ)⁻¹ * (C + C) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_clipBall_le hC (x i)) (norm_clipBall_le hC (x' i)))
          (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = 2 * C / (m : ℝ) := by ring

private lemma one_le_two_mul_exp_neg_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    1 ≤ 2 * Real.exp (-t) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h1 : 1 ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [← div_eq_mul_inv, one_le_div hpos]
    exact hexp_half
  have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **Hilbert-space bounded-differences concentration inequality.** Let `Z₁, ..., Z_m` (`0 < m`)
be mutually independent, measurable, mean-zero random vectors in a separable real Hilbert space
`H` with `‖Z k ω‖ ≤ C` almost surely (`0 ≤ C`). Then for every `t > 0`,
`P.real {ω | 8 * C ^ 2 * t / m < ‖m⁻¹ • ∑ k, Z k ω‖ ^ 2} ≤ 2 * exp (-t)`. -/
theorem measureReal_norm_average_sq_gt_le
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : ℕ} (hm : 0 < m) {Z : Fin m → Ω → H}
    (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    {C : ℝ} (hC : 0 ≤ C) (hZ_bound : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | 8 * C ^ 2 * t / (m : ℝ) < ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2} ≤
      2 * Real.exp (-t) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_all_bound : ∀ᵐ ω ∂P, ∀ k : Fin m, ‖Z k ω‖ ≤ C := ae_all_iff.mpr hZ_bound
  rcases hC.eq_or_lt with rfl | hC_pos
  · have h_zero : P.real {ω | 8 * (0 : ℝ) ^ 2 * t / (m : ℝ) <
        ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2} = 0 := by
      have h_ae_not : ∀ᵐ ω ∂P,
          ¬ (8 * (0 : ℝ) ^ 2 * t / (m : ℝ) <
            ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2) := by
        filter_upwards [h_all_bound] with ω hω
        have hZk0 : ∀ k : Fin m, Z k ω = 0 := fun k ↦ norm_le_zero_iff.mp (hω k)
        simp [hZk0]
      have h_null : P {ω | 8 * (0 : ℝ) ^ 2 * t / (m : ℝ) <
          ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2} = 0 := by
        simpa only [not_not] using ae_iff.mp h_ae_not
      rw [measureReal_def, h_null]
      simp
    rw [h_zero]
    positivity
  · rcases le_or_gt t (1 / 2 : ℝ) with ht_small | ht_large
    · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
        (one_le_two_mul_exp_neg_of_le_half ht_small)
    · let g : (Fin m → H) → ℝ :=
        fun x ↦ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, clipBall C (x k)‖
      have hg_meas : Measurable g := by
        refine (continuous_norm.measurable.comp ?_)
        refine (continuous_const.smul continuous_id).measurable.comp ?_
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_clipBall C).comp (measurable_pi_apply k)
      have hg_bd : HasBoundedDifferences g (fun _ : Fin m ↦ 2 * C / (m : ℝ)) :=
        hasBoundedDifferences_norm_avg_clipBall hC_pos.le
      let μ : Fin m → Measure H := fun k ↦ P.map (Z k)
      have hmp : MeasurePreserving (fun ω k ↦ Z k ω) P (Measure.pi μ) :=
        ⟨Measurable.of_eval hZ_meas,
          hZ_indep.map_fun_eq_pi_map (fun k ↦ (hZ_meas k).aemeasurable)⟩
      have hg_ae : (fun ω ↦ g (fun k ↦ Z k ω)) =ᵐ[P]
          fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ := by
        filter_upwards [h_all_bound] with ω hω
        dsimp [g]
        congr 2
        refine Finset.sum_congr rfl fun k _ ↦ clipBall_eq_self (hω k)
      have hZ_sq :
          ∀ k ∈ (Finset.univ : Finset (Fin m)), ∫ ω, ‖Z k ω‖ ^ 2 ∂P ≤ C ^ 2 := by
        intro k _
        have h_int_sq : Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P := by
          refine (integrable_const (C ^ 2)).mono'
            ((hZ_meas k).aestronglyMeasurable.norm.pow 2) ?_
          filter_upwards [hZ_bound k] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (Z k ω)]
        refine (integral_mono_ae h_int_sq (integrable_const (C ^ 2)) ?_).trans (by simp)
        filter_upwards [hZ_bound k] with ω hω
        nlinarith [norm_nonneg (Z k ω)]
      have h_mean_norm : ∫ x, g x ∂Measure.pi μ ≤ C / Real.sqrt (m : ℝ) := by
        have h1 : ∫ x, g x ∂Measure.pi μ = ∫ ω, g (fun k ↦ Z k ω) ∂P := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
        rw [h1, integral_congr_ae hg_ae]
        have h2 : (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖) =
            fun ω ↦ (m : ℝ)⁻¹ * ‖∑ k : Fin m, Z k ω‖ := by
          funext ω
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
        rw [h2, integral_const_mul]
        have h3 := PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_le_sqrt hZ_indep
          (fun k ↦ (hZ_meas k).aemeasurable) (s := Finset.univ)
          (fun k _ ↦ hZ_mean k) (fun k _ ↦ hZ_bound k) hZ_sq
        simp only [Finset.card_univ, Fintype.card_fin] at h3
        calc
          (m : ℝ)⁻¹ * ∫ ω, ‖∑ k : Fin m, Z k ω‖ ∂P
            ≤ (m : ℝ)⁻¹ * Real.sqrt ((m : ℝ) * C ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm_pos.le)
          _ = C / Real.sqrt (m : ℝ) := by
              rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hC_pos.le]
              have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
              have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
              field_simp [hsqrt_ne]
              linarith
      set ε : ℝ := Real.sqrt (2 * C ^ 2 * t / (m : ℝ))
      have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
      have h_mean_add_ε :
          C / Real.sqrt (m : ℝ) + ε ≤ Real.sqrt (8 * C ^ 2 * t / (m : ℝ)) := by
        have hC_le : C / Real.sqrt (m : ℝ) ≤ ε := by
          rw [← Real.sqrt_sq (div_nonneg hC_pos.le (Real.sqrt_nonneg _))]
          refine Real.sqrt_le_sqrt ?_
          rw [div_pow, Real.sq_sqrt hm_pos.le]
          rw [div_le_div_iff_of_pos_right hm_pos]
          nlinarith [sq_nonneg C]
        have h2ε : 2 * ε = Real.sqrt (8 * C ^ 2 * t / (m : ℝ)) := by
          have h2sqrt : (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h2sqrt, ← Real.sqrt_mul (by norm_num)]
          congr 1
          ring
        linarith
      have h_event_ae :
          {ω | 8 * C ^ 2 * t / (m : ℝ) <
              ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2} ≤ᵐ[P]
            {ω | ε ≤ g (fun k ↦ Z k ω) - ∫ x, g x ∂Measure.pi μ} := by
        filter_upwards [hg_ae] with ω hω hgt
        change 8 * C ^ 2 * t / (m : ℝ) < ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2 at hgt
        rw [hω]
        have hnorm_pos : 0 < ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ := by
          refine (norm_nonneg _).lt_of_ne' fun h0 ↦ ?_
          rw [h0, zero_pow (by norm_num)] at hgt
          have : 0 ≤ 8 * C ^ 2 * t / (m : ℝ) := by positivity
          linarith
        have hnorm_gt : Real.sqrt (8 * C ^ 2 * t / (m : ℝ)) <
            ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ :=
          (Real.sqrt_lt' hnorm_pos).mpr hgt
        linarith
      have h_set_meas :
          MeasurableSet {x : Fin m → H | ε ≤ g x - ∫ y, g y ∂Measure.pi μ} :=
        measurableSet_le measurable_const (hg_meas.sub measurable_const)
      have h_tail := hg_bd.measureReal_sub_integral_ge_le μ hg_meas hε_nonneg
      have h_exp_eq : -2 * ε ^ 2 / ∑ _ : Fin m, (2 * C / (m : ℝ)) ^ 2 = -t := by
        rw [Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hC_ne : C ≠ 0 := hC_pos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hC_ne, hm_ne]
      calc
        P.real {ω | 8 * C ^ 2 * t / (m : ℝ) < ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2}
          ≤ P.real {ω | ε ≤ g (fun k ↦ Z k ω) - ∫ x, g x ∂Measure.pi μ} := by
            rw [measureReal_def, measureReal_def]
            exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h_event_ae)
        _ = (Measure.pi μ).real {x | ε ≤ g x - ∫ y, g y ∂Measure.pi μ} := by
            simpa [Set.preimage] using hmp.measureReal_preimage h_set_meas.nullMeasurableSet
        _ ≤ Real.exp (-2 * ε ^ 2 / ∑ _ : Fin m, (2 * C / (m : ℝ)) ^ 2) := h_tail
        _ = Real.exp (-t) := by rw [h_exp_eq]
        _ ≤ 2 * Real.exp (-t) := by linarith [Real.exp_pos (-t)]

/-- Complement high-probability form of
`ProbabilityTheory.EntropicOT.measureReal_norm_average_sq_gt_le`: with probability at least
`1 - 2 * exp (-t)`, `‖m⁻¹ • ∑ k, Z k ω‖ ^ 2 ≤ 8 * C ^ 2 * t / m`. -/
theorem one_sub_two_exp_le_measureReal_norm_average_sq_le
    {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : ℕ} (hm : 0 < m) {Z : Fin m → Ω → H}
    (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    {C : ℝ} (hC : 0 ≤ C) (hZ_bound : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤
      P.real {ω |
        ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2 ≤ 8 * C ^ 2 * t / (m : ℝ)} := by
  have hmeas_norm_sq :
      Measurable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2) := by
    refine (continuous_pow 2).measurable.comp (continuous_norm.measurable.comp ?_)
    refine (continuous_const.smul continuous_id).measurable.comp ?_
    exact Finset.measurable_sum Finset.univ fun k _ ↦ hZ_meas k
  have h_compl :
      {ω | ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2 ≤ 8 * C ^ 2 * t / (m : ℝ)} =
        {ω | 8 * C ^ 2 * t / (m : ℝ) <
          ‖(m : ℝ)⁻¹ • ∑ k : Fin m, Z k ω‖ ^ 2}ᶜ := by
    ext ω
    simp [Set.mem_compl_iff]
  rw [h_compl, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hmeas_norm_sq)]
  linarith [measureReal_norm_average_sq_gt_le hm hZ_indep hZ_meas hZ_mean hC hZ_bound ht]

end HilbertBoundedDifferences

/-! ### 3. Hoeffding's decoupling inequality for empirical product measures -/

section UStatisticsDecoupling

private lemma card_perm_eval_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Fintype.card ι * #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = j) =
      Fintype.card (Equiv.Perm ι) := by
  have hconst : ∀ j₁ j₂ : ι,
      #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = j₁) =
        #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = j₂) := by
    intro j₁ j₂
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap j₁ j₂ * σ)
      (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_) (fun τ hτ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · exact mul_left_cancel h
    · refine ⟨Equiv.swap j₁ j₂ * τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum : ∑ k : ι, #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = k) =
      Fintype.card (Equiv.Perm ι) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp
    · intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [← hsum]
  calc
    Fintype.card ι * #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = j)
      = ∑ _k : ι, #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = j) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ k : ι, #(Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ i = k) :=
          Finset.sum_congr rfl fun k _ ↦ hconst j k

private lemma perm_avg_eq_double_avg {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → ℝ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ((n : ℝ)⁻¹ * ∑ k : Fin n, f k (σ k)) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hN_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have h_inner : ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n, f k (σ k) =
      ∑ i : Fin n, ∑ j : Fin n,
        (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j) : ℝ) * f i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun σ : Equiv.Perm (Fin n) ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [hσ], Finset.sum_const, nsmul_eq_mul]
  have hcard (i j : Fin n) :
      (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j) : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n : ℝ) := by
    have hnat := card_perm_eval_eq i j
    rw [Fintype.card_fin] at hnat
    have hreal :
        (n : ℝ) * (#(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j) : ℝ) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast hnat
    exact eq_div_of_mul_eq hn_ne (by linarith)
  rw [← Finset.mul_sum, h_inner]
  simp_rw [hcard, ← Finset.mul_sum]
  field_simp [hn_ne, hN_ne]

/-- **Hoeffding's decoupling sub-Gaussian MGF bound for `(μ_n ⊗ ν_n)(a)`.** Let `X, Y` be two
independent i.i.d. samples of size `n > 0` from `μ` and `ν`, and let `a : E × E → ℝ` be
measurable with `|a| ≤ M` `(μ ⊗ ν)`-a.e. (`0 ≤ M`) and `∫ a ∂(μ ⊗ ν) = 0`.
Then the empirical product average `(n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, a (X i ω, Y j ω)` has a
sub-Gaussian MGF with variance proxy `M.toNNReal ^ 2 / n`. -/
theorem hasSubgaussianMGF_empiricalProduct_avg
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) {a : E × E → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bound : ∀ᵐ z ∂(μ.prod ν), |a z| ≤ M)
    (ha_mean : ∫ z, a z ∂(μ.prod ν) = 0)
    {X Y : Fin n → Ω → E}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    HasSubgaussianMGF
      (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω))
      (M.toNNReal ^ 2 / (n : ℝ≥0)) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpair_meas (i j : Fin n) : Measurable (fun ω ↦ (X i ω, Y j ω)) :=
    (hX_meas i).prodMk (hY_meas j)
  have hpair_mp (i j : Fin n) : MeasurePreserving (fun ω ↦ (X i ω, Y j ω)) P (μ.prod ν) :=
    ⟨hpair_meas i j, map_pair_eq_prod hX_meas hY_meas hX_map hY_map hXY_indep i j⟩
  have ha_ae (i j : Fin n) : ∀ᵐ ω ∂P, |a (X i ω, Y j ω)| ≤ M :=
    (hpair_mp i j).quasiMeasurePreserving.ae ha_bound
  have ha_ae_all : ∀ᵐ ω ∂P, ∀ i j : Fin n, |a (X i ω, Y j ω)| ≤ M :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ha_ae i j
  let U : Ω → ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)
  have hU_meas : Measurable U :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ha_meas.comp (hpair_meas i j))
  have hU_Icc : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (-M) M := by
    filter_upwards [ha_ae_all] with ω hω
    refine abs_le.mp ?_
    calc
      |U ω| = (n : ℝ)⁻¹ ^ 2 * |∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |a (X i ω, Y j ω)| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, ∑ _j : Fin n, M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hω i j
      _ = M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  refine ⟨fun l ↦ integrable_exp_mul_of_mem_Icc hU_meas.aemeasurable hU_Icc, fun l ↦ ?_⟩
  let S : Equiv.Perm (Fin n) → Ω → ℝ :=
    fun σ ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, a (X k ω, Y (σ k) ω)
  let N : ℕ := Fintype.card (Equiv.Perm (Fin n))
  have hS_meas (σ : Equiv.Perm (Fin n)) : Measurable (S σ) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      ha_meas.comp (hpair_meas k (σ k)))
  have hS_Icc (σ : Equiv.Perm (Fin n)) : ∀ᵐ ω ∂P, S σ ω ∈ Set.Icc (-M) M := by
    filter_upwards [ha_ae_all] with ω hω
    refine abs_le.mp ?_
    calc
      |S σ ω| = (n : ℝ)⁻¹ * |∑ k : Fin n, a (X k ω, Y (σ k) ω)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |a (X k ω, Y (σ k) ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hω k (σ k)) (by positivity)
      _ = M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hS_exp_int (σ : Equiv.Perm (Fin n)) : Integrable (fun ω ↦ Real.exp (l * S σ ω)) P :=
    integrable_exp_mul_of_mem_Icc (hS_meas σ).aemeasurable (hS_Icc σ)
  have hS_mgf (σ : Equiv.Perm (Fin n)) :
      ∫ ω, Real.exp (l * S σ ω) ∂P ≤
        Real.exp (((M.toNNReal ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ) * l ^ 2 / 2) := by
    have hind : iIndepFun (fun k ω ↦ a (X k ω, Y (σ k) ω)) P :=
      (iIndepFun_pair_perm hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep σ).comp
        (fun _ ↦ a) (fun _ ↦ ha_meas)
    have hsubG (k : Fin n) :
        HasSubgaussianMGF (fun ω ↦ a (X k ω, Y (σ k) ω)) (M.toNNReal ^ 2) P := by
      have h0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
        (X := fun ω ↦ a (X k ω, Y (σ k) ω)) (a := -M) (b := M)
        (ha_meas.comp (hpair_meas k (σ k))).aemeasurable
        (by filter_upwards [ha_ae k (σ k)] with ω hω using abs_le.mp hω)
        (by
          rw [← integral_map (hpair_meas k (σ k)).aemeasurable ha_meas.aestronglyMeasurable,
            (hpair_mp k (σ k)).map_eq, ha_mean])
      have hparam : (‖M - -M‖₊ / 2 : ℝ≥0) ^ 2 = M.toNNReal ^ 2 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
          Real.coe_toNNReal M hM]
        rw [div_pow, sq_abs]
        ring
      rwa [hparam] at h0
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
      (fun k _ ↦ hsubG k)
    have hmgf := hsum.mgf_le (l / (n : ℝ))
    have h_integrand : (fun ω ↦ Real.exp (l * S σ ω)) =
        fun ω ↦ Real.exp ((l / (n : ℝ)) * ∑ k : Fin n, a (X k ω, Y (σ k) ω)) := by
      funext ω
      dsimp [S]
      congr 1
      ring
    rw [h_integrand]
    refine hmgf.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      Real.coe_toNNReal M hM]
    field_simp [hn_pos.ne']
  have h_pt (ω : Ω) :
      Real.exp (l * U ω) ≤
        (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), Real.exp (l * S σ ω) := by
    have hcomb : l * U ω = ∑ σ : Equiv.Perm (Fin n), (N : ℝ)⁻¹ • (l * S σ ω) := by
      calc
        l * U ω = l * ((N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), S σ ω) := by
            congr 1
            exact (perm_avg_eq_double_avg hn (fun i j ↦ a (X i ω, Y j ω))).symm
        _ = ∑ σ : Equiv.Perm (Fin n), (N : ℝ)⁻¹ • (l * S σ ω) := by
            simp only [smul_eq_mul, ← Finset.mul_sum]
            ring
    rw [hcomb]
    have hj := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : Equiv.Perm (Fin n) ↦ (N : ℝ)⁻¹)
      (p := fun σ ↦ l * S σ ω) (fun _ _ ↦ by positivity)
      (by simp [N]) (fun _ _ ↦ Set.mem_univ _)
    simpa [smul_eq_mul, Finset.mul_sum] using hj
  have h_rhs_int :
      Integrable (fun ω ↦
        (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), Real.exp (l * S σ ω)) P :=
    (integrable_finsetSum Finset.univ fun σ _ ↦ hS_exp_int σ).const_mul _
  rw [mgf]
  calc
    ∫ ω, Real.exp (l * U ω) ∂P
      ≤ ∫ ω, (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), Real.exp (l * S σ ω) ∂P :=
        integral_mono (integrable_exp_mul_of_mem_Icc hU_meas.aemeasurable hU_Icc) h_rhs_int h_pt
    _ = (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∫ ω, Real.exp (l * S σ ω) ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hS_exp_int σ]
    _ ≤ (N : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n),
          Real.exp (((M.toNNReal ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ) * l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hS_mgf σ) (by positivity)
    _ = Real.exp (((M.toNNReal ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ) * l ^ 2 / 2) := by
        simp [N]

/-- **Hoeffding's decoupling tail bound for `(μ_n ⊗ ν_n)(a)`.** Let `X, Y` be independent i.i.d.
samples of size `n > 0` from `μ` and `ν`, and let `a : E × E → ℝ` be measurable with
`|a| ≤ M` `(μ ⊗ ν)`-a.e. (`0 ≤ M`) and `∫ a ∂(μ ⊗ ν) = 0`. Then for every `t > 0`,
`P.real {ω | √(2 * t / n) * M < |n⁻¹ ^ 2 * ∑ i, ∑ j, a (X i ω, Y j ω)|}` is at most
`2 * exp (-t)`. -/
theorem measureReal_abs_empiricalProduct_avg_gt_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) {a : E × E → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bound : ∀ᵐ z ∂(μ.prod ν), |a z| ≤ M)
    (ha_mean : ∫ z, a z ∂(μ.prod ν) = 0)
    {X Y : Fin n → Ω → E}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | Real.sqrt (2 * t / (n : ℝ)) * M <
        |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)|} ≤
      2 * Real.exp (-t) := by
  let U : Ω → ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)
  have hsubG : HasSubgaussianMGF U (M.toNNReal ^ 2 / (n : ℝ≥0)) P :=
    hasSubgaussianMGF_empiricalProduct_avg hn ha_meas hM ha_bound ha_mean
      hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hsubG0 : HasSubgaussianMGF U 0 P := by simpa using hsubG
    have hU0 : U =ᵐ[P] 0 := hsubG0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have h_zero : P.real {ω | Real.sqrt (2 * t / (n : ℝ)) * 0 < |U ω|} = 0 := by
      have h_ae : ∀ᵐ ω ∂P, ¬ (Real.sqrt (2 * t / (n : ℝ)) * 0 < |U ω|) := by
        filter_upwards [hU0] with ω hω
        simp [hω]
      have h_null : P {ω | Real.sqrt (2 * t / (n : ℝ)) * 0 < |U ω|} = 0 := by
        simpa only [not_not] using ae_iff.mp h_ae
      rw [measureReal_def, h_null]
      simp
    rw [h_zero]
    positivity
  · set ε : ℝ := Real.sqrt (2 * t / (n : ℝ)) * M
    have hε : 0 ≤ ε := by positivity
    have h_sub : {ω | ε < |U ω|} ⊆ {ω | ε ≤ U ω} ∪ {ω | ε ≤ (-U) ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
      rcases le_or_gt 0 (U ω) with h0 | h0
      · left
        rw [abs_of_nonneg h0] at hω
        exact hω.le
      · right
        rw [abs_of_neg h0] at hω
        exact hω.le
    have h_exp : -ε ^ 2 / (2 * ((M.toNNReal ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ)) = -t := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      simp only [ε, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * t / (n : ℝ)),
        NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_toNNReal M hM_pos.le]
      field_simp [hn_pos.ne', hM_pos.ne']
    have hpos := hsubG.measure_ge_le hε
    have hneg := hsubG.neg.measure_ge_le hε
    rw [h_exp] at hpos hneg
    calc
      P.real {ω | ε < |U ω|}
        ≤ P.real ({ω | ε ≤ U ω} ∪ {ω | ε ≤ (-U) ω}) := measureReal_mono h_sub
      _ ≤ P.real {ω | ε ≤ U ω} + P.real {ω | ε ≤ (-U) ω} := measureReal_union_le _ _
      _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hpos hneg
      _ = 2 * Real.exp (-t) := by ring

/-- Complement high-probability form of
`ProbabilityTheory.EntropicOT.measureReal_abs_empiricalProduct_avg_gt_le`: with probability at
least `1 - 2 * exp (-t)`, `|n⁻¹ ^ 2 * ∑ i, ∑ j, a (X i ω, Y j ω)|` is at most
`√(2 * t / n) * M`. -/
theorem one_sub_two_exp_le_measureReal_abs_empiricalProduct_avg_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) {a : E × E → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bound : ∀ᵐ z ∂(μ.prod ν), |a z| ≤ M)
    (ha_mean : ∫ z, a z ∂(μ.prod ν) = 0)
    {X Y : Fin n → Ω → E}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ j, Measurable (Y j))
    (hX_map : ∀ i, P.map (X i) = μ) (hY_map : ∀ j, P.map (Y j) = ν)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-t) ≤
      P.real {ω | |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)| ≤
        Real.sqrt (2 * t / (n : ℝ)) * M} := by
  have hmeas_abs : Measurable
      (fun ω ↦ |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)|) :=
    continuous_abs.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ha_meas.comp ((hX_meas i).prodMk (hY_meas j))))
  have h_compl :
      {ω | |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)| ≤
          Real.sqrt (2 * t / (n : ℝ)) * M} =
        {ω | Real.sqrt (2 * t / (n : ℝ)) * M <
          |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a (X i ω, Y j ω)|}ᶜ := by
    ext ω
    simp [Set.mem_compl_iff]
  rw [h_compl, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hmeas_abs)]
  linarith [measureReal_abs_empiricalProduct_avg_gt_le hn ha_meas hM ha_bound ha_mean
    hX_meas hY_meas hX_map hY_map hX_indep hY_indep hXY_indep ht]

end UStatisticsDecoupling

end Papers.arxiv_2206_13472
