module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.TranslationInvariant
public import Papers.arxiv_2205_02025.TwoPeriodicBifurcation

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Markov Chain Associated with Two-Periodic Gibbs Measures

This module formalizes the composite Markov chain construction and positive recurrence analysis in
Section 4 (`lines 709–747`) of R. M. Khakimov, M. T. Makhammadaliev, and U. A.
Rozikov, *Gibbs measures for HC-model with a countable set of spin values on a Cayley tree*
(`arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `twoPeriodicMarkovKernel`, `instIsMarkovKernelTwoPeriodicMarkovKernel`,
  `twoPeriodicMarkovKernel_apply_singleton`: composite transition Markov kernel
  `ℙ = ℙ_{μ₁} · ℙ_{μ₂}` on `ℤ` and its explicit entries.
* `twoPeriodicStationaryWeight`, `twoPeriodicStationaryWeight_nonneg`,
  `hasSum_twoPeriodicStationaryWeight`, `twoPeriodicStationaryPMF`,
  `twoPeriodicMarkovKernel_invariant_stationaryPMF`: stationary distribution `(4.5)`
  and invariance under `twoPeriodicMarkovKernel`.
* `instIsIrreducibleTwoPeriodicMarkovKernel`, `twoPeriodicMarkovKernel_positiveRecurrent`,
  `twoPeriodicSolution_positiveRecurrent`: irreducibility, positive recurrence of every state,
  uniqueness of the stationary probability measure, and specialization to the canonical
  supercritical two-periodic solutions `(z₁, z₂)` and `(z₂, z₁)`.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 4 (`\label{e18}`, `lines 709–747`): `twoPeriodicMarkovKernel`,
    `twoPeriodicMarkovKernel_apply_singleton`, `twoPeriodicStationaryWeight`,
    `twoPeriodicStationaryPMF`, `twoPeriodicMarkovKernel_invariant_stationaryPMF`,
    `instIsIrreducibleTwoPeriodicMarkovKernel`, `twoPeriodicMarkovKernel_positiveRecurrent`,
    `twoPeriodicSolution_positiveRecurrent`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_02025

/-! ### Markov chain associated with two-periodic Gibbs measures (`(4.5)`) -/

section TwoPeriodicMarkovChain

/-- Composite transition Markov kernel `ℙ = ℙ_{μ₁} · ℙ_{μ₂}` (`lines 709–733`) corresponding to a
two-periodic solution `(z, \tilde{z})`: in row-vector convention `X · ℙ = (X · ℙ_{μ₁}) · ℙ_{μ₂}`,
this is `tiMarkovKernel hlam hzt hsum_zt ∘ₖ tiMarkovKernel hlam hz hsum_z`. -/
noncomputable def twoPeriodicMarkovKernel {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_z : Summable (fun l : SpinNonzero ↦ lam l.1 * z l))
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) : Kernel ℤ ℤ :=
  tiMarkovKernel hlam hzt hsum_zt ∘ₖ tiMarkovKernel hlam hz hsum_z

instance instIsMarkovKernelTwoPeriodicMarkovKernel {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_z : Summable (fun l : SpinNonzero ↦ lam l.1 * z l))
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) :
    IsMarkovKernel (twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt) := by
  unfold twoPeriodicMarkovKernel
  infer_instance

/-- Explicit entries `(723–733)` of `ℙ = ℙ_{μ₁} · ℙ_{μ₂}`:
* for `i ≠ 0`: `p_{i0} = 1 / (1 + S₂)` and `p_{ij} = (λ_j \tilde{z}_j) / (1 + S₂)` (`j ≠ 0`);
* for `i = 0`: `p_{0j} = c_{0j} = (1 / (1 + S₁)) * ((λ_j \tilde{z}_j) / (1 + S₂))` (`j ≠ 0`) and
  `p_{00} = c_{00} = 1 - (1 / (1 + S₁)) * (S₂ / (1 + S₂))`. -/
theorem twoPeriodicMarkovKernel_apply_singleton {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_z : Summable (fun l : SpinNonzero ↦ lam l.1 * z l))
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) (i j : ℤ) :
    twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt i {j} =
      ENNReal.ofReal (
        if i = 0 then
          if hj : j = 0 then
            1 - (1 / (1 + ∑' l : SpinNonzero, lam l.1 * z l)) *
              ((∑' l : SpinNonzero, lam l.1 * ztilde l) /
                (1 + ∑' l : SpinNonzero, lam l.1 * ztilde l))
          else
            (1 / (1 + ∑' l : SpinNonzero, lam l.1 * z l)) *
              ((lam j * ztilde ⟨j, hj⟩) / (1 + ∑' l : SpinNonzero, lam l.1 * ztilde l))
        else
          if hj : j = 0 then
            1 / (1 + ∑' l : SpinNonzero, lam l.1 * ztilde l)
          else
            (lam j * ztilde ⟨j, hj⟩) / (1 + ∑' l : SpinNonzero, lam l.1 * ztilde l)) := by
  dsimp only [twoPeriodicMarkovKernel]
  simp_rw [tiMarkovKernel_def]
  rw [Kernel.ofPMF_comp_ofPMF, Kernel.ofPMF_apply_singleton, PMF.bind_apply]
  set S₁ := ∑' l : SpinNonzero, lam l.1 * z l
  set S₂ := ∑' l : SpinNonzero, lam l.1 * ztilde l
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hzt l).le
  have h1S₁ : 0 < 1 + S₁ := by linarith
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have hterm : ∀ a : ℤ,
      tiTransitionPMF hlam hz hsum_z i a * tiTransitionPMF hlam hzt hsum_zt a j =
        ENNReal.ofReal (tiTransitionWeight lam z i a * tiTransitionWeight lam ztilde a j) :=
    fun a ↦ by
      change ENNReal.ofReal (tiTransitionWeight lam z i a) *
        ENNReal.ofReal (tiTransitionWeight lam ztilde a j) = _
      rw [← ENNReal.ofReal_mul (tiTransitionWeight_nonneg hlam hz i a)]
  simp_rw [hterm]
  have hsum_a : Summable (fun a : ℤ ↦
      tiTransitionWeight lam z i a * tiTransitionWeight lam ztilde a j) := by
    rw [summable_int_iff_summable_spinNonzero]
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        have heq : (fun a : SpinNonzero ↦
            tiTransitionWeight lam z 0 a.1 * tiTransitionWeight lam ztilde a.1 0) =
            fun a : SpinNonzero ↦ (lam a.1 * z a) / (1 + S₁) := by
          ext a
          rw [tiTransitionWeight_zero_nonzero, tiTransitionWeight_nonzero_zero, mul_one]
        rw [heq]
        exact hsum_z.div_const _
      · have heq : (fun a : SpinNonzero ↦
            tiTransitionWeight lam z 0 a.1 * tiTransitionWeight lam ztilde a.1 j) = fun _ ↦ 0 := by
          ext a
          rw [tiTransitionWeight_nonzero_nonzero lam ztilde a ⟨j, hj⟩, mul_zero]
        rw [heq]
        exact summable_zero
    · have heq : (fun a : SpinNonzero ↦
          tiTransitionWeight lam z i a.1 * tiTransitionWeight lam ztilde a.1 j) = fun _ ↦ 0 := by
        ext a
        rw [tiTransitionWeight_nonzero_nonzero lam z ⟨i, hi⟩ a, zero_mul]
      rw [heq]
      exact summable_zero
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ mul_nonneg (tiTransitionWeight_nonneg hlam hz i a)
        (tiTransitionWeight_nonneg hlam hzt a j)) hsum_a,
    tsum_int_eq_zero_add_spinNonzero ((summable_int_iff_summable_spinNonzero).mp hsum_a)]
  congr 1
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, tiTransitionWeight_zero_zero]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceDIte, tiTransitionWeight_zero_zero, tiTransitionWeight_zero_nonzero,
        tiTransitionWeight_nonzero_zero, mul_one, tsum_div_const, S₁, S₂]
      dsimp only [S₁, S₂] at h1S₁ h1S₂
      field_simp
      ring
    · simp only [hj, ↓reduceDIte]
      have h0 : (fun a : SpinNonzero ↦
          tiTransitionWeight lam z 0 a.1 * tiTransitionWeight lam ztilde a.1 j) = fun _ ↦ 0 := by
        ext a
        rw [tiTransitionWeight_nonzero_nonzero lam ztilde a ⟨j, hj⟩, mul_zero]
      rw [h0, tsum_zero, add_zero]
      have hw0 := tiTransitionWeight_zero_nonzero lam ztilde ⟨j, hj⟩
      change (1 / (1 + S₁)) * tiTransitionWeight lam ztilde 0 j = _
      rw [hw0]
  · simp only [hi, ↓reduceIte]
    have h0 : (fun a : SpinNonzero ↦
        tiTransitionWeight lam z i a.1 * tiTransitionWeight lam ztilde a.1 j) = fun _ ↦ 0 := by
      ext a
      rw [tiTransitionWeight_nonzero_nonzero lam z ⟨i, hi⟩ a, zero_mul]
    rw [h0, tsum_zero, add_zero]
    have h1 := tiTransitionWeight_nonzero_zero lam z ⟨i, hi⟩
    change tiTransitionWeight lam z i 0 * tiTransitionWeight lam ztilde 0 j = _
    rw [h1, one_mul]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceDIte, tiTransitionWeight_zero_zero, S₂]
    · simp only [hj, ↓reduceDIte]
      exact tiTransitionWeight_zero_nonzero lam ztilde ⟨j, hj⟩

/-- Stationary distribution `(4.5)` (`lines 741–746`) for `ℙ = ℙ_{μ₁} · ℙ_{μ₂}`:
`x_0 = (1 + S₁) / (1 + S₂ + S₁)` and `x_j = (λ_j \tilde{z}_j) / (1 + S₂ + S₁)` (`j ∈ ℤ₀`),
where `S₁ = ∑_{l ∈ ℤ₀} λ_l z_l` and `S₂ = ∑_{l ∈ ℤ₀} λ_l \tilde{z}_l`. -/
noncomputable def twoPeriodicStationaryWeight (lam : ℤ → ℝ) (z ztilde : SpinNonzero → ℝ)
    (j : ℤ) : ℝ :=
  if hj : j = 0 then
    (1 + ∑' l : SpinNonzero, lam l.1 * z l) /
      (1 + (∑' l : SpinNonzero, lam l.1 * ztilde l) + ∑' l : SpinNonzero, lam l.1 * z l)
  else
    (lam j * ztilde ⟨j, hj⟩) /
      (1 + (∑' l : SpinNonzero, lam l.1 * ztilde l) + ∑' l : SpinNonzero, lam l.1 * z l)

theorem twoPeriodicStationaryWeight_nonneg {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j) (j : ℤ) :
    0 ≤ twoPeriodicStationaryWeight lam z ztilde j := by
  have hS₁_nn : 0 ≤ ∑' l : SpinNonzero, lam l.1 * z l :=
    tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have hS₂_nn : 0 ≤ ∑' l : SpinNonzero, lam l.1 * ztilde l :=
    tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hzt l).le
  dsimp only [twoPeriodicStationaryWeight]
  split_ifs with hj
  · exact div_nonneg (by linarith) (by linarith)
  · exact div_nonneg (mul_nonneg (hlam.1 j).le (hzt ⟨j, hj⟩).le) (by linarith)

theorem hasSum_twoPeriodicStationaryWeight {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) :
    HasSum (fun j : ℤ ↦ ENNReal.ofReal (twoPeriodicStationaryWeight lam z ztilde j)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  have hnz_eq : (fun j : SpinNonzero ↦ twoPeriodicStationaryWeight lam z ztilde j.1) =
      fun j : SpinNonzero ↦ (lam j.1 * ztilde j) /
        (1 + (∑' l : SpinNonzero, lam l.1 * ztilde l) + ∑' l : SpinNonzero, lam l.1 * z l) := by
    ext j; simp [twoPeriodicStationaryWeight, j.2]
  have hsum_row : Summable (fun j : ℤ ↦ twoPeriodicStationaryWeight lam z ztilde j) := by
    rw [summable_int_iff_summable_spinNonzero, hnz_eq]
    exact hsum_zt.div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg (twoPeriodicStationaryWeight_nonneg hlam hz hzt) hsum_row,
    tsum_int_eq_zero_add_spinNonzero ((summable_int_iff_summable_spinNonzero).mp hsum_row),
    hnz_eq, tsum_div_const]
  simp only [twoPeriodicStationaryWeight, ↓reduceDIte]
  set S₁ := ∑' l : SpinNonzero, lam l.1 * z l
  set S₂ := ∑' l : SpinNonzero, lam l.1 * ztilde l
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hzt l).le
  have h1 : (1 + S₁) / (1 + S₂ + S₁) + S₂ / (1 + S₂ + S₁) = 1 := by
    rw [← add_div, show 1 + S₁ + S₂ = 1 + S₂ + S₁ by ring, div_self (by linarith)]
  rw [h1, ENNReal.ofReal_one]

/-- Stationary probability mass function `(4.5)` (`lines 741–746`) for `twoPeriodicMarkovKernel`.
-/
noncomputable def twoPeriodicStationaryPMF {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) : PMF ℤ :=
  ⟨fun j ↦ ENNReal.ofReal (twoPeriodicStationaryWeight lam z ztilde j),
    hasSum_twoPeriodicStationaryWeight hlam hz hzt hsum_zt⟩

/-- **`(4.5)` (`lines 734–747`).** `twoPeriodicStationaryPMF` is an invariant probability measure
for `twoPeriodicMarkovKernel`. -/
theorem twoPeriodicMarkovKernel_invariant_stationaryPMF {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : ∀ j : SpinNonzero, 0 < z j) (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_z : Summable (fun l : SpinNonzero ↦ lam l.1 * z l))
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) :
    (twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt).Invariant
      (twoPeriodicStationaryPMF hlam hz hzt hsum_zt).toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  set S₁ := ∑' l : SpinNonzero, lam l.1 * z l
  set S₂ := ∑' l : SpinNonzero, lam l.1 * ztilde l
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hzt l).le
  have h1S₁ : 0 < 1 + S₁ := by linarith
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have hden : 0 < 1 + S₂ + S₁ := by linarith
  let rowWt : ℤ → ℤ → ℝ := fun i j ↦
    if i = 0 then
      if hj : j = 0 then 1 - (1 / (1 + S₁)) * (S₂ / (1 + S₂))
      else (1 / (1 + S₁)) * ((lam j * ztilde ⟨j, hj⟩) / (1 + S₂))
    else
      if hj : j = 0 then 1 / (1 + S₂)
      else (lam j * ztilde ⟨j, hj⟩) / (1 + S₂)
  have hrowWt_nn : ∀ i j, 0 ≤ rowWt i j := fun i j ↦ by
    dsimp only [rowWt]
    split_ifs with hi hj1 hj2
    · have h1 : (1 / (1 + S₁)) * (S₂ / (1 + S₂)) ≤ 1 * 1 :=
        mul_le_mul ((div_le_one h1S₁).mpr (by linarith)) ((div_le_one h1S₂).mpr (by linarith))
          (div_nonneg hS₂_nn h1S₂.le) zero_le_one
      linarith
    · exact mul_nonneg (div_nonneg zero_le_one h1S₁.le)
        (div_nonneg (mul_nonneg (hlam.1 j).le (hzt ⟨j, hj1⟩).le) h1S₂.le)
    · exact div_nonneg zero_le_one h1S₂.le
    · exact div_nonneg (mul_nonneg (hlam.1 j).le (hzt ⟨j, hj2⟩).le) h1S₂.le
  intro y
  have hterm : ∀ x : ℤ,
      (twoPeriodicStationaryPMF hlam hz hzt hsum_zt).toMeasure {x} *
        twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt x {y} =
      ENNReal.ofReal (twoPeriodicStationaryWeight lam z ztilde x * rowWt x y) := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      twoPeriodicMarkovKernel_apply_singleton]
    change ENNReal.ofReal (twoPeriodicStationaryWeight lam z ztilde x) *
      ENNReal.ofReal (rowWt x y) = _
    rw [← ENNReal.ofReal_mul (twoPeriodicStationaryWeight_nonneg hlam hz hzt x)]
  simp_rw [hterm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hsum_prod : Summable (fun x : ℤ ↦
      twoPeriodicStationaryWeight lam z ztilde x * rowWt x y) := by
    rw [summable_int_iff_summable_spinNonzero]
    have heq : (fun x : SpinNonzero ↦
        twoPeriodicStationaryWeight lam z ztilde x.1 * rowWt x.1 y) =
        fun x : SpinNonzero ↦ (lam x.1 * ztilde x) * (rowWt 1 y / (1 + S₂ + S₁)) := by
      ext x
      have hrow : rowWt x.1 y = rowWt 1 y := by simp [rowWt, x.2]
      rw [hrow]
      simp only [twoPeriodicStationaryWeight, x.2, ↓reduceDIte, S₁, S₂]
      ring
    rw [heq]
    exact hsum_zt.mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (twoPeriodicStationaryWeight_nonneg hlam hz hzt x) (hrowWt_nn x y))
      hsum_prod,
    tsum_int_eq_zero_add_spinNonzero ((summable_int_iff_summable_spinNonzero).mp hsum_prod)]
  change ENNReal.ofReal _ = ENNReal.ofReal (twoPeriodicStationaryWeight lam z ztilde y)
  congr 1
  have hsp : ∑' x : SpinNonzero,
      twoPeriodicStationaryWeight lam z ztilde x.1 * rowWt x.1 y =
      (S₂ / (1 + S₂ + S₁)) * rowWt 1 y := by
    have heq : (fun x : SpinNonzero ↦
        twoPeriodicStationaryWeight lam z ztilde x.1 * rowWt x.1 y) =
        fun x : SpinNonzero ↦ (lam x.1 * ztilde x) * (rowWt 1 y / (1 + S₂ + S₁)) := by
      ext x
      have hrow : rowWt x.1 y = rowWt 1 y := by simp [rowWt, x.2]
      rw [hrow]
      simp only [twoPeriodicStationaryWeight, x.2, ↓reduceDIte, S₁, S₂]
      ring
    rw [heq, tsum_mul_right]
    ring
  rw [hsp]
  by_cases hy : y = 0
  · subst hy
    simp only [twoPeriodicStationaryWeight, ↓reduceDIte, rowWt, one_ne_zero, ↓reduceIte, S₁, S₂]
    dsimp only [S₁, S₂] at h1S₁ h1S₂ hden
    field_simp
    ring
  · simp only [twoPeriodicStationaryWeight, ↓reduceDIte, hy, rowWt, one_ne_zero, ↓reduceIte, S₁, S₂]
    dsimp only [S₁, S₂] at h1S₁ h1S₂ hden
    field_simp

/-- Irreducibility of `twoPeriodicMarkovKernel` on `ℤ`: every one-step transition weight
`ℙ_{xy}` is strictly positive. -/
instance instIsIrreducibleTwoPeriodicMarkovKernel {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_z : Summable (fun l : SpinNonzero ↦ lam l.1 * z l))
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) :
    Kernel.IsIrreducible Measure.count (twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  set S₁ := ∑' l : SpinNonzero, lam l.1 * z l
  set S₂ := ∑' l : SpinNonzero, lam l.1 * ztilde l
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hzt l).le
  have h1S₁ : 0 < 1 + S₁ := by linarith
  have h1S₂ : 0 < 1 + S₂ := by linarith
  intro x y
  refine Kernel.reaches_of_pos ?_
  rw [twoPeriodicMarkovKernel_apply_singleton, ENNReal.ofReal_pos]
  split_ifs with hx hy hy2
  · have hc00 :
        1 - (1 / (1 + S₁)) * (S₂ / (1 + S₂)) =
          (S₁ * (1 + S₂) + 1) / ((1 + S₁) * (1 + S₂)) := by
      field_simp
      ring
    rw [hc00]
    exact div_pos (by positivity) (mul_pos h1S₁ h1S₂)
  · exact mul_pos (div_pos zero_lt_one h1S₁)
      (div_pos (mul_pos (hlam.1 y) (hzt ⟨y, hy⟩)) h1S₂)
  · exact div_pos zero_lt_one h1S₂
  · exact div_pos (mul_pos (hlam.1 y) (hzt ⟨y, hy2⟩)) h1S₂

/-- Positive recurrence of every state `x : ℤ` and uniqueness of the stationary probability
measure `twoPeriodicStationaryPMF` for `ℙ = ℙ_{μ₁} · ℙ_{μ₂}`. -/
theorem twoPeriodicMarkovKernel_positiveRecurrent {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z ztilde : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hzt : ∀ j : SpinNonzero, 0 < ztilde j)
    (hsum_z : Summable (fun l : SpinNonzero ↦ lam l.1 * z l))
    (hsum_zt : Summable (fun l : SpinNonzero ↦ lam l.1 * ztilde l)) :
    (∀ x y : ℤ, (twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt).Communicates x y) ∧
      (∀ x : ℤ, (twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt).IsPositiveRecurrent x) ∧
      (∃! π : Measure ℤ, IsProbabilityMeasure π ∧
        (twoPeriodicMarkovKernel hlam hz hzt hsum_z hsum_zt).Invariant π) := by
  have hinv := twoPeriodicMarkovKernel_invariant_stationaryPMF hlam hz hzt hsum_z hsum_zt
  refine ⟨Kernel.isIrreducible_count_iff_forall_communicates.mp inferInstance,
    fun x ↦ hinv.isPositiveRecurrent_of_isIrreducible x,
    ⟨(twoPeriodicStationaryPMF hlam hz hzt hsum_zt).toMeasure, ⟨inferInstance, hinv⟩,
      fun π ⟨hprob, hinv'⟩ ↦ by
        have := hprob
        exact hinv'.eq_of_isProbabilityMeasure hinv⟩⟩

/-- Specialization of `twoPeriodicMarkovKernel_positiveRecurrent` (`lines 709–747`) to the
canonical supercritical two-periodic solutions `(z₁, z₂)` and `(z₂, z₁)` for `Λ > Λ_cr(k)`. -/
theorem twoPeriodicSolution_positiveRecurrent {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1))
    (hgt : hcCriticalActivity k < ∑' j : SpinNonzero, lam j.1) :
    let Λ := ∑' j : SpinNonzero, lam j.1
    let A₁ := hcLowerFixedPoint k Λ
    let A₂ := hcUpperFixedPoint k Λ
    let z₁ : SpinNonzero → ℝ := fun i ↦ lam i.1 / (1 + A₂) ^ k
    let z₂ : SpinNonzero → ℝ := fun i ↦ lam i.1 / (1 + A₁) ^ k
    let hΛ : 0 < Λ := (hcCriticalActivity_pos hk).trans hgt
    let hA₁ : 0 < A₁ := hcLowerFixedPoint_pos hk hΛ
    let hA₂ : 0 < A₂ :=
      hA₁.trans ((hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt).1.trans
        (hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt).2)
    let hz₁ : ∀ j : SpinNonzero, 0 < z₁ j :=
      fun j ↦ div_pos (hlam.1 j.1) (pow_pos (by linarith) k)
    let hz₂ : ∀ j : SpinNonzero, 0 < z₂ j :=
      fun j ↦ div_pos (hlam.1 j.1) (pow_pos (by linarith) k)
    let hsum₁ : Summable (fun l : SpinNonzero ↦ lam l.1 * z₁ l) :=
      summable_mul_of_summable_nonneg (fun j ↦ (hlam.1 j.1).le) (fun j ↦ (hz₁ j).le)
        hsum_lam (hsum_lam.div_const _)
    let hsum₂ : Summable (fun l : SpinNonzero ↦ lam l.1 * z₂ l) :=
      summable_mul_of_summable_nonneg (fun j ↦ (hlam.1 j.1).le) (fun j ↦ (hz₂ j).le)
        hsum_lam (hsum_lam.div_const _)
    ((∀ x y : ℤ, (twoPeriodicMarkovKernel hlam hz₁ hz₂ hsum₁ hsum₂).Communicates x y) ∧
      (∀ x : ℤ, (twoPeriodicMarkovKernel hlam hz₁ hz₂ hsum₁ hsum₂).IsPositiveRecurrent x) ∧
      (∃! π : Measure ℤ, IsProbabilityMeasure π ∧
        (twoPeriodicMarkovKernel hlam hz₁ hz₂ hsum₁ hsum₂).Invariant π)) ∧
    ((∀ x y : ℤ, (twoPeriodicMarkovKernel hlam hz₂ hz₁ hsum₂ hsum₁).Communicates x y) ∧
      (∀ x : ℤ, (twoPeriodicMarkovKernel hlam hz₂ hz₁ hsum₂ hsum₁).IsPositiveRecurrent x) ∧
      (∃! π : Measure ℤ, IsProbabilityMeasure π ∧
        (twoPeriodicMarkovKernel hlam hz₂ hz₁ hsum₂ hsum₁).Invariant π)) :=
  ⟨twoPeriodicMarkovKernel_positiveRecurrent hlam _ _ _ _,
    twoPeriodicMarkovKernel_positiveRecurrent hlam _ _ _ _⟩

end TwoPeriodicMarkovChain

end Papers.arxiv_2205_02025
