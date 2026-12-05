module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.WishartBounds
public import PaperLib.Probability.RandomMatrix.SymmetricEigenvalueMeasure
public import PaperLib.Probability.RandomMatrix.PfaffianSimplex

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Proposition 4.1: Exact Pfaffian Upper Bound for the Wishart Step Maximum `M_n`

This module formalizes Proposition 4.1 (`\label{prop_Mn_bound}`,
Eq. `\label{Mn_surviv_func_bound}`) and the Krishnaiah–Chang extreme-eigenvalue box probability
formula (line 549) of Bagyan and Richards (`arXiv:2206.10138v1`), by combining:

* `Papers.arxiv_2206_10138.WishartBounds`: the i.i.d. reduction `prob_maxStepDist_gt_le_of_iid`
  and the Pfaffian expressions `wishartNormConst` and `wishartExtremeEigFactor`.
* `PaperLib.Probability.RandomMatrix.SymmetricEigenvalueMeasure`: the Weyl-symmetrized
  Wishart eigenvalue integration formula `integral_nonsingularWishartMeasure_one_eigenvalues`.
* `PaperLib.Probability.RandomMatrix.PfaffianSimplex`: de Bruijn's even- and odd-dimensional
  ordered-simplex Pfaffian integration identities.

## Main declarations

* `Papers.arxiv_2206_10138.prob_eigenvalues_mem_Icc`: Krishnaiah–Chang joint distribution
  formula `Pr(∀ i, u ≤ λ_i(X) ≤ v) = m! * c_m * ρ_m(u, v)` for `X ~ W_m(a, I_m)` (`0 < m`,
  `a > (m - 1) / 2`, `0 < u ≤ v`).
* `Papers.arxiv_2206_10138.prop_Mn_bound`: **Proposition 4.1** (`\label{prop_Mn_bound}`,
  Eq. `\label{Mn_surviv_func_bound}`), giving
  `Pr(M_{n+1} > t) ≤ 1 - [m! * c_m * ρ_m(exp(-t / √m), exp(t / √m))]^{n+1}` for `t ≥ 0`.
* `Papers.arxiv_2206_10138.prop_Mn_bound_of_pos`: `n ≥ 1` variant with exponent `n` on
  `M_n = maxStepDist X (n - 1)`.
* `Papers.arxiv_2206_10138.prob_eigenvalues_strict_lt_eq_mem_Icc_of_two_le`,
  `Papers.arxiv_2206_10138.prob_eigenvalues_strict_lt_dim_one`, and
  `Papers.arxiv_2206_10138.wishartExtremeEigFactor_dim_one_pos`: proof that the strict event
  `u ≤ λ_min(X) < λ_max(X) ≤ v` equals `∀ i, u ≤ λ_i(X) ≤ v` a.e. for `m ≥ 2`, while at
  `m = 1` the strict event has probability `0 < 1! * c_1 * ρ_1(u, v)`.

## Source correspondence

* `main.tex`, Section 4.1,
  lines 468–552: Proposition 4.1 (`\label{prop_Mn_bound}`, Eq. `\label{Mn_surviv_func_bound}`,
  lines 496–512) and the Krishnaiah–Chang formula (lines 547–551).
* Note on indexing: `main.tex` line 478 writes `F_{a+j}` for `j = 1, ..., m`, whereas line 483
  uses `F_{a+i-1,a+j-1}` (`i, j = 1, ..., m`) and line 509 uses
  `∑_{j=0}^{m-1} (-1)^j F_{a+j} H_{j+1}`; `WishartBounds` uses 0-based indexing
  `j ∈ {0, ..., m - 1}`.

## Formalization notes

* In the proof of Proposition 4.1 (`main.tex`, lines 538, 545, 549), the paper replaces
  `∀ i, u ≤ λ_i(X_1) ≤ v` with the strict inequality `u ≤ λ_min(X_1) < λ_max(X_1) ≤ v`.
  For `m ≥ 2`, the equality `λ_min = λ_max` has Wishart probability `0`
  (`prob_eigenvalues_strict_lt_eq_mem_Icc_of_two_le`), so both events agree a.e.; for `m = 1`,
  `λ_min(X_1) = λ_max(X_1)` identically so the strict event has probability `0`, whereas
  `1! * c_1 * ρ_1(u, v) > 0` for `0 < u < v` (`prob_eigenvalues_strict_lt_dim_one` and
  `wishartExtremeEigFactor_dim_one_pos`), while `\label{Mn_surviv_func_bound}` itself holds for
  all `m ≥ 1` (`prop_Mn_bound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ} {a : ℝ}

/-! ### Wishart eigenvalue weight and simplex Pfaffian bridge -/

private def wishartWeight (m : ℕ) (a t : ℝ) : ℝ :=
  t ^ (a - ((m : ℝ) + 1) / 2) * Real.exp (-t / 2)

private lemma wishartWeight_nonneg {m : ℕ} {a t : ℝ} (ht : 0 ≤ t) :
    0 ≤ wishartWeight m a t :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_nonneg _)

private lemma monomial_mul_wishartWeight_eq (m : ℕ) (a : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ j * wishartWeight m a t = t ^ (a + (j : ℝ) - ((m : ℝ) + 1) / 2) * Real.exp (-t / 2) := by
  rw [wishartWeight, ← mul_assoc, ← Real.rpow_natCast t j, ← Real.rpow_add ht]
  congr 2
  ring

private lemma integrableOn_monomial_mul_wishartWeight (m : ℕ) (a : ℝ) {u v : ℝ} (hu : 0 < u)
    (i : Fin m) :
    IntegrableOn (fun t ↦ t ^ i.val * wishartWeight m a t) (Set.Ioo u v) volume := by
  by_cases huv : u ≤ v
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ i.val * wishartWeight m a t) (Set.Icc u v) := by
      refine ContinuousOn.mul (continuousOn_id.pow i.val) ?_
      refine ContinuousOn.mul
        (ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
          Or.inl (hu.trans_le ht.1).ne') ?_
      exact (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).continuousOn
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · rw [Set.Ioo_eq_empty_of_le (not_le.mp huv).le]
    exact integrableOn_empty

private lemma det_monomial_mul_weight (m : ℕ) (w : ℝ → ℝ) (x : Fin m → ℝ) :
    (Matrix.of fun i j : Fin m ↦ (x j) ^ i.val * w (x j)).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) * (∏ j : Fin m, w (x j)) := by
  have hfac : (Matrix.of fun i j : Fin m ↦ (x j) ^ i.val * w (x j)) =
      (Matrix.vandermonde x)ᵀ * Matrix.diagonal (fun j : Fin m ↦ w (x j)) := by
    ext i j
    simp [Matrix.vandermonde_apply, Matrix.mul_diagonal]
  rw [hfac, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]

private lemma real_mul_realSign (r : ℝ) : r * ProbabilityTheory.realSign r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [ProbabilityTheory.realSign_of_neg h, abs_of_neg h, mul_neg_one]
  · simp
  · rw [ProbabilityTheory.realSign_of_pos h, abs_of_pos h, mul_one]

private lemma simplexSkewMatrix_wishart_eq (m : ℕ) (a : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ProbabilityTheory.simplexSkewMatrix (fun i : Fin m ↦ fun t ↦ t ^ i.val * wishartWeight m a t)
        u v =
      wishartPfaffianMatrix m a u v := by
  rw [wishartPfaffianMatrix_def]
  ext i j
  rw [ProbabilityTheory.simplexSkewMatrix_apply,
    ProbabilityTheory.simplexSkewEntry_eq_intervalIntegral _ _ huv,
    Matrix.of_apply, wishartPfaffianEntry_def]
  have hsing (k : Fin m) {t : ℝ} (ht : u ≤ t) :
      (∫ s in u..t, s ^ k.val * wishartWeight m a s) = wishartEigSingleInt m a k.val u t := by
    rw [wishartEigSingleInt_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact monomial_mul_wishartWeight_eq m a k.val (hu.trans_le hs.1)
  have hdub (p q : Fin m) :
      (∫ t in u..v, (t ^ q.val * wishartWeight m a t) *
        (∫ s in u..t, s ^ p.val * wishartWeight m a s)) =
        wishartEigDoubleInt m a p.val q.val u v := by
    rw [wishartEigDoubleInt_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le huv] at ht
    rw [monomial_mul_wishartWeight_eq m a q.val (hu.trans_le ht.1), hsing p ht.1]
  rw [hdub i j, hdub j i]

private lemma det_wishartPfaffianSubmatrix_eq (k : ℕ) (a u v : ℝ) (l : Fin (2 * k + 1)) :
    (wishartPfaffianSubmatrix (2 * k + 1) a u v l).det =
      ((wishartPfaffianMatrix (2 * k + 1) a u v).submatrix
        (Fin.succAbove l) (Fin.succAbove l)).det := by
  rw [wishartPfaffianSubmatrix_def]
  let e : Fin (2 * k) ≃ {i : Fin (2 * k + 1) // i ≠ l} :=
    Equiv.ofBijective (fun i ↦ ⟨Fin.succAbove l i, Fin.succAbove_ne l i⟩)
      ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
       fun ⟨_, hy⟩ ↦ by
         obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy
         exact ⟨z, Subtype.ext hz⟩⟩
  rw [← Matrix.det_submatrix_equiv_self e
    ((wishartPfaffianMatrix (2 * k + 1) a u v).submatrix Subtype.val Subtype.val)]
  rfl

private lemma volume_coord_eq_zero {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    (volume : Measure (Fin (n + 1) → ℝ)) {x : Fin (n + 1) → ℝ | x i = c} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hpre : e ⁻¹' ({c} ×ˢ Set.univ) = {x : Fin (n + 1) → ℝ | x i = c} := by
    ext x
    simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.prod (MeasurableSet.singleton c) MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma pi_Icc_ae_eq_pi_Ioo {m : ℕ} (hm : 0 < m) (u v : ℝ) :
    (Set.univ.pi (fun _ : Fin m ↦ Set.Icc u v)) =ᵐ[volume]
      (Set.univ.pi (fun _ : Fin m ↦ Set.Ioo u v)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub :
        (Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Icc u v)) \
            (Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioo u v)) ⊆
          ⋃ i : Fin (n + 1),
            ({x : Fin (n + 1) → ℝ | x i = u} ∪ {x : Fin (n + 1) → ℝ | x i = v}) := by
      intro x ⟨hcc, hoo⟩
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_Ioo,
        not_forall, not_and_or, not_lt] at hcc hoo
      obtain ⟨i, hi⟩ := hoo
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rcases hi with hle | hge
      · exact Or.inl (le_antisymm hle (hcc i).1)
      · exact Or.inr (le_antisymm (hcc i).2 hge)
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    exact measure_union_null (volume_coord_eq_zero i u) (volume_coord_eq_zero i v)
  · rw [Set.sdiff_eq_empty.mpr (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self), measure_empty]

private lemma wishartNormConst_eq_symmEig_div (m : ℕ) (a : ℝ) :
    wishartNormConst m a =
      ProbabilityTheory.symmetricEigenvalueNormConst m /
        ((Nat.factorial m : ℝ) *
          ((2 : ℝ) ^ ((m : ℝ) * ((2 * a) / 2)) * TauCeti.multivariateGamma m ((2 * a) / 2))) := by
  rw [wishartNormConst_def, ProbabilityTheory.symmetricEigenvalueNormConst_def,
    show (2 * a) / 2 = a by ring]
  ring

private lemma eigenvalues_mem_box_iff {A : TauCeti.PosDefMatrix m} {u v : ℝ} :
    (∀ i : Fin m, u ≤ A.2.1.eigenvalues i ∧ A.2.1.eigenvalues i ≤ v) ↔
      (∀ i : Fin m,
        u ≤ ProbabilityTheory.orderedSymmetricEigenvalues m A.1 i ∧
          ProbabilityTheory.orderedSymmetricEigenvalues m A.1 i ≤ v) := by
  let eqv := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  have heq (i : Fin m) :
      A.2.1.eigenvalues (eqv i) = ProbabilityTheory.orderedSymmetricEigenvalues m A.1 i := by
    rw [ProbabilityTheory.orderedSymmetricEigenvalues_apply]
    exact (selfAdjoint.isHermitian_coe A.1).eigenvalues_apply_equivOfCardEq
      (i.cast (Fintype.card_fin m).symm)
  constructor
  · intro h i
    rw [← heq i]
    exact h (eqv i)
  · intro h j
    have hj := h (eqv.symm j)
    rw [← heq (eqv.symm j), Equiv.apply_symm_apply] at hj
    exact hj

private lemma integral_orderedBox_wishart (m : ℕ) (a : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ x in ProbabilityTheory.simplexOrderedBox m u v,
        (Matrix.of fun i j : Fin m ↦ (x j) ^ i.val * wishartWeight m a (x j)).det =
      wishartExtremeEigFactor m a u v := by
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hm_even
    have hint := ProbabilityTheory.integral_simplexOrderedBox_det_monomial_even_eq_sqrt_det
      (v := v) k hu.le
      (fun t ht ↦ wishartWeight_nonneg (hu.trans ht.1).le)
      (fun i ↦ integrableOn_monomial_mul_wishartWeight (2 * k) a hu i)
    rw [hint, simplexSkewMatrix_wishart_eq (2 * k) a hu huv, wishartExtremeEigFactor_def,
      ite_eq_left (even_two_mul k), wishartPfaffianH_def]
  · obtain ⟨k, rfl⟩ := hm_odd
    have hint := ProbabilityTheory.integral_simplexOrderedBox_det_monomial_odd_eq_sum_sqrt_det
      (v := v) k hu.le
      (fun t ht ↦ wishartWeight_nonneg (hu.trans ht.1).le)
      (fun i ↦ integrableOn_monomial_mul_wishartWeight (2 * k + 1) a hu i)
    rw [hint, simplexSkewMatrix_wishart_eq (2 * k + 1) a hu huv, wishartExtremeEigFactor_def,
      ite_eq_right (Nat.not_even_two_mul_add_one k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1d : (∫ t in Set.Ioo u v, t ^ j.val * wishartWeight (2 * k + 1) a t) =
        wishartEigSingleInt (2 * k + 1) a j.val u v := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv,
        wishartEigSingleInt_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le huv] at ht
      exact monomial_mul_wishartWeight_eq (2 * k + 1) a j.val (hu.trans_le ht.1)
    have hdet :
        ((wishartPfaffianMatrix (2 * k + 1) a u v).submatrix
            (Fin.succAbove j) (Fin.succAbove j)).det =
          (wishartPfaffianSubmatrix (2 * k + 1) a u v j).det :=
      (det_wishartPfaffianSubmatrix_eq k a u v j).symm
    rw [h1d, hdet, ← wishartPfaffianHl_def]

/-! ### Krishnaiah–Chang box formula and Proposition 4.1 -/

/-- **Krishnaiah–Chang extreme-eigenvalue box probability** (`main.tex`, line 549):
for `X ~ W_m(a, I_m)` with `m ≥ 1`, `a > (m - 1) / 2`, and `0 < u ≤ v`,
`Pr(∀ i, u ≤ λ_i(X) ≤ v) = m! * c_m * ρ_m(u, v)`. -/
theorem prob_eigenvalues_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → TauCeti.PosDefMatrix m}
    (hm : 0 < m) (ha : ((m : ℝ) - 1) / 2 < a)
    (hX : IsWishartStd P X a) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    P.real {ω | ∀ i : Fin m, u ≤ (X ω).2.1.eigenvalues i ∧ (X ω).2.1.eigenvalues i ≤ v} =
      (Nat.factorial m : ℝ) * wishartNormConst m a * wishartExtremeEigFactor m a u v := by
  let S : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc u v
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let E_A : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    ProbabilityTheory.orderedSymmetricEigenvalues m ⁻¹' S
  have hE_A_meas : MeasurableSet E_A :=
    hS_meas.preimage (ProbabilityTheory.measurable_orderedSymmetricEigenvalues m)
  have hev_eq :
      {ω | ∀ i : Fin m, u ≤ (X ω).2.1.eigenvalues i ∧ (X ω).2.1.eigenvalues i ≤ v} =
        (fun ω ↦ (X ω).1) ⁻¹' E_A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E_A, S, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc]
    exact eigenvalues_mem_box_iff (A := X ω) (u := u) (v := v)
  have hlaw := hX
  rw [isWishartStd_iff] at hlaw
  have hreal_eq :
      P.real {ω | ∀ i : Fin m, u ≤ (X ω).2.1.eigenvalues i ∧ (X ω).2.1.eigenvalues i ≤ v} =
        ∫ A, (S.indicator (1 : (Fin m → ℝ) → ℝ))
          (ProbabilityTheory.orderedSymmetricEigenvalues m A)
          ∂(TauCeti.Probability.nonsingularWishartMeasure (2 * a)
            (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [hev_eq, Measure.real, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hE_A_meas,
      hlaw.map_eq, ← Measure.real_def, ← integral_indicator_one hE_A_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only
    by_cases hA : A ∈ E_A
    · rw [Set.indicator_of_mem hA,
        Set.indicator_of_mem (show orderedSymmetricEigenvalues m A ∈ S from hA)]
      rfl
    · rw [Set.indicator_of_notMem hA,
        Set.indicator_of_notMem (show orderedSymmetricEigenvalues m A ∉ S from hA)]
  have hn_lt : (m : ℝ) - 1 < 2 * a := by linarith
  have hφ_meas : Measurable (S.indicator (1 : (Fin m → ℝ) → ℝ)) :=
    measurable_const.indicator hS_meas
  have hφ_symm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ),
      S.indicator (1 : (Fin m → ℝ) → ℝ) (x ∘ σ) = S.indicator (1 : (Fin m → ℝ) → ℝ) x := by
    intro σ x
    have hx_iff : x ∘ σ ∈ S ↔ x ∈ S := by
      simp only [S, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_iff.mpr hx)]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_iff.mp hx)]
  have hweyl := ProbabilityTheory.integral_nonsingularWishartMeasure_one_eigenvalues m hn_lt
    hφ_meas hφ_symm
  rw [hreal_eq, hweyl, ← wishartNormConst_eq_symmEig_div m a]
  have hIcc_sub : S ⊆ Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) :=
    Set.pi_mono fun _ _ t ht ↦ hu.trans_le ht.1
  have hint_rew :
      (∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          S.indicator (1 : (Fin m → ℝ) → ℝ) x *
            ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
              (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))) =
        ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioo u v),
          (Matrix.of fun i j : Fin m ↦ (x j) ^ i.val * wishartWeight m a (x j)).det *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i)) := by
    have hind : (fun x : Fin m → ℝ ↦
        S.indicator (1 : (Fin m → ℝ) → ℝ) x *
          ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
            (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)))) =
        S.indicator (fun x : Fin m → ℝ ↦
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
            (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hind, MeasureTheory.setIntegral_indicator hS_meas,
      Set.inter_eq_self_of_subset_right hIcc_sub,
      MeasureTheory.setIntegral_congr_set (pi_Icc_ae_eq_pi_Ioo hm u v)]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x _ ↦ ?_
    rw [det_monomial_mul_weight]
    have hvand :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ProbabilityTheory.realSign (x j - x i)) =
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [real_mul_realSign, abs_sub_comm]
    have hw_prod :
        (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) =
          ∏ j : Fin m, wishartWeight m a (x j) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [wishartWeight, show (2 * a - (m : ℝ) - 1) / 2 = a - ((m : ℝ) + 1) / 2 by ring]
    rw [hw_prod, ← hvand]
    ring
  rw [hint_rew,
    ProbabilityTheory.integral_pi_Ioo_det_mul_realSign m
      (fun i ↦ integrableOn_monomial_mul_wishartWeight m a hu i),
    integral_orderedBox_wishart m a hu huv]
  ring

private lemma identDistrib_of_isWishartStd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → TauCeti.PosDefMatrix m} (hX : Measurable X) (hY : Measurable Y)
    (hX_law : IsWishartStd P X a) (hY_law : IsWishartStd P Y a) :
    IdentDistrib X Y P P := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  have hemb : MeasurableEmbedding
      (Subtype.val : TauCeti.PosDefMatrix m →
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    MeasurableEmbedding.subtype_coe (TauCeti.measurableSet_posDefMatrix m)
  apply hemb.map_injective
  rw [Measure.map_map hemb.measurable hX, Measure.map_map hemb.measurable hY]
  rw [isWishartStd_iff] at hX_law hY_law
  exact hX_law.map_eq.trans hY_law.map_eq.symm

/-- **Proposition 4.1** (`\label{prop_Mn_bound}`, Eq. `\label{Mn_surviv_func_bound}`,
`main.tex` lines 496–512): for i.i.d. `X_k ~ W_m(a, I_m)` with `m ≥ 1`, `a > (m - 1) / 2`,
and `t ≥ 0` (covering `t > 0` in the paper),
`Pr(M_{n+1} > t) ≤ 1 - [m! * c_m * ρ_m(exp(-t / √m), exp(t / √m))]^{n+1}`. -/
theorem prop_Mn_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hm : 0 < m) (ha : ((m : ℝ) - 1) / 2 < a)
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hwish : ∀ k, IsWishartStd P (X k) a) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    P.real {ω | t < maxStepDist (fun k ↦ X k ω) n} ≤
      1 - ((Nat.factorial m : ℝ) * wishartNormConst m a *
        wishartExtremeEigFactor m a (Real.exp (-t / √(m : ℝ)))
          (Real.exp (t / √(m : ℝ)))) ^ (n + 1) := by
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    identDistrib_of_isWishartStd (hX k) (hX 0) (hwish k) (hwish 0)
  have hbound := prob_maxStepDist_gt_le_of_iid hm hX hindep hident ht n
  have hu : 0 < Real.exp (-t / √(m : ℝ)) := Real.exp_pos _
  have huv : Real.exp (-t / √(m : ℝ)) ≤ Real.exp (t / √(m : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnonneg : 0 ≤ t / √(m : ℝ) := div_nonneg ht (Real.sqrt_nonneg _)
    linarith [neg_div (√(m : ℝ)) t]
  rwa [prob_eigenvalues_mem_Icc hm ha (hwish 0) hu huv] at hbound

/-- **Proposition 4.1 (`n ≥ 1` indexing)**: for `n ≥ 1` and `M_n = maxStepDist X (n - 1)`,
`Pr(M_n > t) ≤ 1 - [m! * c_m * ρ_m(exp(-t / √m), exp(t / √m))]^n`. -/
theorem prop_Mn_bound_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hm : 0 < m) (ha : ((m : ℝ) - 1) / 2 < a)
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hwish : ∀ k, IsWishartStd P (X k) a) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    P.real {ω | t < maxStepDist (fun k ↦ X k ω) (n - 1)} ≤
      1 - ((Nat.factorial m : ℝ) * wishartNormConst m a *
        wishartExtremeEigFactor m a (Real.exp (-t / √(m : ℝ)))
          (Real.exp (t / √(m : ℝ)))) ^ n := by
  have h := prop_Mn_bound hm ha hX hindep hwish ht (n - 1)
  rwa [Nat.sub_add_cancel hn] at h

/-! ### Strict vs non-strict extreme-eigenvalue event (`m ≥ 2` vs `m = 1` scope note) -/

/-- For `m ≥ 2` and `X ~ W_m(a, I_m)`, the strict extreme-eigenvalue event
`u ≤ λ_min(X) < λ_max(X) ≤ v` has the same probability as `∀ i, u ≤ λ_i(X) ≤ v`. -/
theorem prob_eigenvalues_strict_lt_eq_mem_Icc_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → TauCeti.PosDefMatrix m}
    (hm : 2 ≤ m) (ha : ((m : ℝ) - 1) / 2 < a) (hX : IsWishartStd P X a) (u v : ℝ) :
    P.real {ω |
      u ≤ ⨅ i : Fin m, (X ω).2.1.eigenvalues i ∧
      (⨅ i : Fin m, (X ω).2.1.eigenvalues i) < (⨆ i : Fin m, (X ω).2.1.eigenvalues i) ∧
      ⨆ i : Fin m, (X ω).2.1.eigenvalues i ≤ v} =
      P.real {ω | ∀ i : Fin m, u ≤ (X ω).2.1.eigenvalues i ∧ (X ω).2.1.eigenvalues i ≤ v} := by
  have hm0 : 0 < m := lt_of_lt_of_le (by omega) hm
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let S_strict : Set (Fin m → ℝ) :=
    {x | u ≤ ⨅ i : Fin m, x i ∧ (⨅ i : Fin m, x i) < (⨆ i : Fin m, x i) ∧
      ⨆ i : Fin m, x i ≤ v}
  let S_box : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc u v
  have hS_strict_meas : MeasurableSet S_strict := by
    let f_inf : (Fin m → ℝ) → ℝ := fun x ↦ ⨅ i : Fin m, x i
    let f_sup : (Fin m → ℝ) → ℝ := fun x ↦ ⨆ i : Fin m, x i
    have hinf_eq : f_inf =
        -(Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ fun x : Fin m → ℝ ↦ -x i) := by
      ext x
      rw [Pi.neg_apply, Finset.sup'_apply]
      have hbdd : BddBelow (Set.range x) := Set.Finite.bddBelow (Set.finite_range x)
      refine le_antisymm ?_ ?_
      · refine le_neg.mp (Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (ciInf_le hbdd i))
      · refine le_ciInf fun i ↦ neg_le.mp (Finset.le_sup' (fun j : Fin m ↦ -x j)
          (Finset.mem_univ i))
    have hsup_eq : f_sup =
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ fun x : Fin m → ℝ ↦ x i) := by
      ext x
      rw [Finset.sup'_apply]
      have hbdd : BddAbove (Set.range x) := Set.Finite.bddAbove (Set.finite_range x)
      exact le_antisymm (ciSup_le fun i ↦ Finset.le_sup' x (Finset.mem_univ i))
        (Finset.sup'_le _ _ fun i _ ↦ le_ciSup hbdd i)
    have hinf_meas : Measurable f_inf := by
      rw [hinf_eq]
      exact (Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦
        (measurable_pi_apply i).neg).neg
    have hsup_meas : Measurable f_sup := by
      rw [hsup_eq]
      exact Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦ measurable_pi_apply i
    exact (measurableSet_le measurable_const hinf_meas).inter
      ((measurableSet_lt hinf_meas hsup_meas).inter (measurableSet_le hsup_meas measurable_const))
  have hS_box_meas : MeasurableSet S_box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let E_strict : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    ProbabilityTheory.orderedSymmetricEigenvalues m ⁻¹' S_strict
  let E_box : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    ProbabilityTheory.orderedSymmetricEigenvalues m ⁻¹' S_box
  have hE_strict_meas : MeasurableSet E_strict :=
    hS_strict_meas.preimage (ProbabilityTheory.measurable_orderedSymmetricEigenvalues m)
  have hE_box_meas : MeasurableSet E_box :=
    hS_box_meas.preimage (ProbabilityTheory.measurable_orderedSymmetricEigenvalues m)
  have hlaw := hX
  rw [isWishartStd_iff] at hlaw
  have heq_set (S' : Set (Fin m → ℝ)) (hS'_symm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ),
      x ∘ σ ∈ S' ↔ x ∈ S') (A : TauCeti.PosDefMatrix m) :
      (fun i : Fin m ↦ A.2.1.eigenvalues i) ∈ S' ↔
        ProbabilityTheory.orderedSymmetricEigenvalues m A.1 ∈ S' := by
    let eqv := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
    have hfun : (fun i ↦ A.2.1.eigenvalues (eqv i)) =
        ProbabilityTheory.orderedSymmetricEigenvalues m A.1 := by
      ext i
      rw [ProbabilityTheory.orderedSymmetricEigenvalues_apply]
      exact (selfAdjoint.isHermitian_coe A.1).eigenvalues_apply_equivOfCardEq
        (i.cast (Fintype.card_fin m).symm)
    rw [← hfun]
    exact (hS'_symm eqv _).symm
  have hsymm_strict : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ),
      x ∘ σ ∈ S_strict ↔ x ∈ S_strict := by
    intro σ x
    have hinf : (⨅ i : Fin m, x (σ i)) = ⨅ i : Fin m, x i := Equiv.iInf_comp σ
    have hsup : (⨆ i : Fin m, x (σ i)) = ⨆ i : Fin m, x i := Equiv.iSup_comp σ
    simp only [S_strict, Set.mem_ofPred_eq, Function.comp_apply, hinf, hsup]
  have hsymm_box : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), x ∘ σ ∈ S_box ↔ x ∈ S_box := by
    intro σ x
    simp only [S_box, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hpre_strict :
      {ω | u ≤ ⨅ i : Fin m, (X ω).2.1.eigenvalues i ∧
        (⨅ i : Fin m, (X ω).2.1.eigenvalues i) < (⨆ i : Fin m, (X ω).2.1.eigenvalues i) ∧
        ⨆ i : Fin m, (X ω).2.1.eigenvalues i ≤ v} =
        (fun ω ↦ (X ω).1) ⁻¹' E_strict := by
    ext ω
    exact heq_set S_strict hsymm_strict (X ω)
  have hpre_box :
      {ω | ∀ i : Fin m, u ≤ (X ω).2.1.eigenvalues i ∧ (X ω).2.1.eigenvalues i ≤ v} =
        (fun ω ↦ (X ω).1) ⁻¹' E_box := by
    ext ω
    have h := heq_set S_box hsymm_box (X ω)
    simpa only [E_box, S_box, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, Set.mem_ofPred_eq] using h
  have hn_lt : (m : ℝ) - 1 < 2 * a := by linarith
  have hmap_law :
      ((TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (ProbabilityTheory.orderedSymmetricEigenvalues m)) =
      (MeasureTheory.volume.restrict (ProbabilityTheory.orderedPosDefChamber m)).withDensity
        fun x ↦ ENNReal.ofReal
          ((ProbabilityTheory.symmetricEigenvalueNormConst m /
              ((2 : ℝ) ^ ((m : ℝ) * (2 * a / 2)) * TauCeti.multivariateGamma m (2 * a / 2))) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) *
            (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))) :=
    ProbabilityTheory.map_orderedSymmetricEigenvalues_nonsingularWishartMeasure_one m hn_lt
  rw [hpre_strict, hpre_box, Measure.real, Measure.real,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hE_strict_meas,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hE_box_meas,
    hlaw.map_eq]
  congr 1
  rw [← Measure.map_apply (ProbabilityTheory.measurable_orderedSymmetricEigenvalues m)
      hS_strict_meas,
    ← Measure.map_apply (ProbabilityTheory.measurable_orderedSymmetricEigenvalues m) hS_box_meas,
    hmap_law, withDensity_apply _ hS_strict_meas, withDensity_apply _ hS_box_meas,
    ← lintegral_indicator hS_strict_meas, ← lintegral_indicator hS_box_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (ProbabilityTheory.measurableSet_orderedPosDefChamber m)]
    with x hx
  have hx_ch : StrictAnti x ∧ ∀ i : Fin m, 0 < x i :=
    ProbabilityTheory.mem_orderedPosDefChamber.mp hx
  have hx_iff : x ∈ S_strict ↔ x ∈ S_box := by
    constructor
    · intro hxs
      simp only [S_box, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
      intro i
      have hbdd : BddBelow (Set.range x) := Set.Finite.bddBelow (Set.finite_range x)
      have hbdd_top : BddAbove (Set.range x) := Set.Finite.bddAbove (Set.finite_range x)
      exact ⟨hxs.1.trans (ciInf_le hbdd i), (le_ciSup hbdd_top i).trans hxs.2.2⟩
    · intro hxb
      simp only [S_box, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc] at hxb
      have hbdd : BddBelow (Set.range x) := Set.Finite.bddBelow (Set.finite_range x)
      have hbdd_top : BddAbove (Set.range x) := Set.Finite.bddAbove (Set.finite_range x)
      have h0m : (⟨0, hm0⟩ : Fin m) < ⟨m - 1, Nat.sub_lt hm0 zero_lt_one⟩ := by
        change (0 : ℕ) < m - 1
        omega
      have hlt : x ⟨m - 1, Nat.sub_lt hm0 zero_lt_one⟩ < x ⟨0, hm0⟩ := hx_ch.1 h0m
      refine ⟨le_ciInf fun i ↦ (hxb i).1, ?_, ciSup_le fun i ↦ (hxb i).2⟩
      exact (ciInf_le hbdd _).trans_lt (hlt.trans_le (le_ciSup hbdd_top _))
  by_cases hxs : x ∈ S_strict
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (hx_iff.mp hxs)]
  · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem (mt hx_iff.mpr hxs)]

/-- When `m = 1`, the strict inequality `λ_min(X) < λ_max(X)` is empty (`λ_min = λ_max`),
so `Pr(u ≤ λ_min(X) < λ_max(X) ≤ v) = 0`, whereas `1! * c_1 * ρ_1(u, v) > 0` for `0 < u < v`
and `a > 0` (`wishartExtremeEigFactor_dim_one_pos`). -/
theorem prob_eigenvalues_strict_lt_dim_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → TauCeti.PosDefMatrix 1} (u v : ℝ) :
    P.real {ω |
      u ≤ ⨅ i : Fin 1, (X ω).2.1.eigenvalues i ∧
      (⨅ i : Fin 1, (X ω).2.1.eigenvalues i) < (⨆ i : Fin 1, (X ω).2.1.eigenvalues i) ∧
      ⨆ i : Fin 1, (X ω).2.1.eigenvalues i ≤ v} = 0 := by
  have hempty :
      {ω | u ≤ ⨅ i : Fin 1, (X ω).2.1.eigenvalues i ∧
        (⨅ i : Fin 1, (X ω).2.1.eigenvalues i) < (⨆ i : Fin 1, (X ω).2.1.eigenvalues i) ∧
        ⨆ i : Fin 1, (X ω).2.1.eigenvalues i ≤ v} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hlt _
    have hinf : (⨅ i : Fin 1, (X ω).2.1.eigenvalues i) = (X ω).2.1.eigenvalues 0 := ciInf_unique
    have hsup : (⨆ i : Fin 1, (X ω).2.1.eigenvalues i) = (X ω).2.1.eigenvalues 0 := ciSup_unique
    rw [hinf, hsup] at hlt
    exact lt_irrefl _ hlt
  rw [hempty, measureReal_empty]

/-- At `m = 1` with `a > 0` and `0 < u < v`, the Krishnaiah–Chang formula `1! * c_1 * ρ_1(u, v)`
is strictly positive (contrasting with `prob_eigenvalues_strict_lt_dim_one`). -/
theorem wishartExtremeEigFactor_dim_one_pos {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (huv : u < v) :
    0 < (Nat.factorial 1 : ℝ) * wishartNormConst 1 a * wishartExtremeEigFactor 1 a u v := by
  have hnot_even : ¬ Even (1 : ℕ) := by decide
  have hrhs_pos : 0 < wishartExtremeEigFactor 1 a u v := by
    rw [wishartExtremeEigFactor_def, ite_eq_right hnot_even, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, wishartPfaffianHl_def]
    have hdet1 : (wishartPfaffianSubmatrix 1 a u v 0).det = 1 := by
      have : IsEmpty {i : Fin 1 // i ≠ (0 : Fin 1)} :=
        ⟨fun ⟨i, hi⟩ ↦ hi (Subsingleton.elim i 0)⟩
      exact Matrix.det_isEmpty
    rw [hdet1, Real.sqrt_one, mul_one, wishartEigSingleInt_def]
    have hexp : a + ((0 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) + 1) / 2 = a - 1 := by norm_num
    rw [hexp, intervalIntegral.integral_of_le huv.le]
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t / 2)) (Set.Icc u v) :=
      (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun (t : ℝ) (ht : t ∈ Set.Icc u v) ↦ Or.inl (hu.trans_le ht.1).ne').mul
        (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).continuousOn
    have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t / 2)) (Set.Ioc u v)
        volume := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
        fun (t : ℝ) (ht : t ∈ Set.Ioc u v) ↦
          mul_nonneg (Real.rpow_nonneg (hu.trans ht.1).le _) (Real.exp_nonneg _)))
      hint_on]
    have hsub : Set.Ioc u v ⊆ Function.support (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t / 2)) :=
      fun (t : ℝ) (ht : t ∈ Set.Ioc u v) ↦
        mul_ne_zero (Real.rpow_pos_of_pos (hu.trans ht.1) _).ne' (Real.exp_pos _).ne'
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Ioc, ENNReal.ofReal_pos]
    linarith
  have hnorm_pos : 0 < wishartNormConst 1 a := by
    rw [wishartNormConst_def]
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (by norm_num))
        (TauCeti.multivariateGamma_pos (by linarith)))
        (TauCeti.multivariateGamma_pos (by norm_num)))
  exact mul_pos (mul_pos (by norm_num) hnorm_pos) hrhs_pos

end Papers.arxiv_2206_10138
