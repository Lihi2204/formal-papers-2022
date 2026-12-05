module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381, https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12381.ResolventBounds
public import Papers.arxiv_2202_12381.SolutionError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Estimate for the Difference Analog of the First-Order Derivative

This module formalizes Section 6 (`(6.1)`–`(6.23)`) for *Parallel Type Decomposition Scheme for
Quasi-Linear Abstract Hyperbolic Equation* (`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava,
and M. Tsiklauri:

1. Propagator difference identities `(6.3)`–`(6.5)`, exact cancellation regrouping `(6.6)`–
   `(6.17)` via `(I + τ² A) L = I` and summation by parts, operator norm estimates on the
   grouped propagator kernels, and **Theorem 6.1** (`(6.1)` ).
2. An unbounded `ℓ²(ℕ, ℝ)` counterexample disproving the literal intermediate inequalities
   `(6.10)` and `(6.18)`.
3. **Result 2** (`(6.23)` ): uniform `O(τ^λ)` convergence of the difference
   quotient `(v_{k+1} - v_k) / τ` to `u'(t_k)` under `λ`-Hölder regularity of `f` and `u''`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

open scoped InnerProductSpace

/-! ### 1. Section 6 Propagator Representation and Cancellation Estimates -/

section NormR3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Section 6 `(6.13)`: `‖r_{3,i}‖ ≤ τ ∫_{t_{i-1}}^{t_{i+1}} J_i(t, u'') dt`
for `1 ≤ i < n`. -/
theorem norm_schemeR3_le {A : H →ₗ.[ℝ] H} {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ}
    (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ‖schemeR3 u T n i‖ ≤
      tau T n * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
        schemeJ T n (solSecondDeriv T u) i t := by
  have hn : 0 < n := lt_of_lt_of_le hi1 hin.le
  have ha := gridPt_mono T n (T_pos := hT.le) (by omega : i - 1 ≤ i)
  have hb := gridPt_mono T n (T_pos := hT.le) (by omega : i ≤ i + 1)
  have hI0 : Set.Icc (gridPt T n (i - 1)) (gridPt T n i) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨(gridPt_mem_Icc hT hn (by omega)).1.trans ht.1, ht.2.trans (gridPt_mem_Icc hT hn hin.le).2⟩
  have hI1 : Set.Icc (gridPt T n i) (gridPt T n (i + 1)) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨(gridPt_mem_Icc hT hn hin.le).1.trans ht.1, ht.2.trans (gridPt_mem_Icc hT hn hin).2⟩
  have hu'' := hu.continuousOn_solSecondDeriv hT
  have hJ : ContinuousOn (fun t ↦ schemeJ T n (solSecondDeriv T u) i t) (Set.Icc 0 T) :=
    (continuousOn_const.sub hu'').norm.congr fun t _ ↦ by rw [schemeJ_def]; rfl
  have hbd : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc 0 T → ∀ w : ℝ → ℝ,
      ContinuousOn w (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ w t ∧ w t ≤ tau T n) →
      ‖∫ t in a..b, w t • (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i))‖ ≤
        tau T n * ∫ t in a..b, schemeJ T n (solSecondDeriv T u) i t :=
      fun a b hab hsub w hw hwb ↦ (intervalIntegral.norm_integral_le_integral_norm hab).trans (by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_mono_on hab
      ((hw.smul ((hu''.mono hsub).sub continuousOn_const)).norm.intervalIntegrable_of_Icc hab)
      (((hJ.mono hsub).intervalIntegrable_of_Icc hab).const_mul _) fun t ht ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwb t ht).1, schemeJ_def, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (hwb t ht).2 (norm_nonneg _))
  rw [schemeR3_def]; refine (norm_add_le _ _).trans ((add_le_add
    (hbd _ _ hb hI1 (fun t ↦ gridPt T n (i + 1) - t) (by fun_prop) fun t ht ↦
      ⟨sub_nonneg.mpr ht.2, by linarith [ht.1, gridPt_succ_sub T n i]⟩)
    (hbd _ _ ha hI0 (fun t ↦ t - gridPt T n (i - 1)) (by fun_prop) fun t ht ↦
      ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, gridPt_sub_pred T n hi1]⟩)).trans_eq ?_)
  rw [← mul_add, add_comm (∫ _ in gridPt T n i.._, _),
    intervalIntegral.integral_add_adjacent_intervals
      ((hJ.mono hI0).intervalIntegrable_of_Icc ha) ((hJ.mono hI1).intervalIntegrable_of_Icc hb)]

end NormR3

section Section6Identities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

/-- Section 6 `(6.3)`: divided first-difference representation of the grid
error for `1 ≤ k < n`. -/
theorem div_first_diff_gridError_eq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n : ℕ} {v : ℕ → H} (hv : IsParallelSchemeRec Aj η M f T n v)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (tau T n)⁻¹ • (gridError T n u v (k + 1) - gridError T n u v k) =
      (schemeRk Aj η (tau T n) (k : ℤ) - schemeRk Aj η (tau T n) ((k : ℤ) - 1))
          ((tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)) +
        (tau T n)⁻¹ • (schemeRk Aj η (tau T n) (k : ℤ) +
          schemeS Aj η (tau T n) * schemeRk Aj η (tau T n) ((k : ℤ) - 2) -
          (1 + schemeS Aj η (tau T n)) * schemeRk Aj η (tau T n) ((k : ℤ) - 1))
            (gridError T n u v 0) +
        (tau T n)⁻¹ • ∑ i ∈ Finset.Icc 1 k,
          (schemeRk Aj η (tau T n) ((k : ℤ) - (i : ℤ)) -
            schemeRk Aj η (tau T n) ((k : ℤ) - 1 - (i : ℤ)))
            (schemeR hs.hm_pos A Aj η M f u v T n i) := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le
  rw [threeLayerRecurrence_div_first_diff_of_sq (schemeB_sq hs hη (tau T n))
      (tau_pos hT hn).ne' hk1 fun i hi ↦ error_difference_eq hs hη hT hu hv
        (Finset.mem_Icc.mp hi).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hkn),
    schemeB_sq hs hη (tau T n), chebyshevPropOp_inhomogeneous_diff_eq (schemeB Aj η (tau T n))
      (schemeR hs.hm_pos A Aj η M f u v T n) hk1]
  simp only [← schemeRk_def]

/-- Section 6 `(6.4)`:
`‖τ⁻¹ (R_k + S R_{k-2} - (I + S) R_{k-1}) z₀‖ ≤ (τ t_k)^{-1/2} ‖z₀‖` for `1 ≤ k`. -/
theorem norm_second_diff_prop_apply_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {T : ℝ} (hT : 0 < T) {n k : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) (z₀ : H) :
    ‖(tau T n)⁻¹ • (schemeRk Aj η (tau T n) (k : ℤ) +
        schemeS Aj η (tau T n) * schemeRk Aj η (tau T n) ((k : ℤ) - 2) -
        (1 + schemeS Aj η (tau T n)) * schemeRk Aj η (tau T n) ((k : ℤ) - 1)) z₀‖ ≤
      (Real.sqrt (tau T n * gridPt T n k))⁻¹ * ‖z₀‖ := by
  have hτ := tau_pos hT hn
  have hsqrt : tau T n * Real.sqrt (k : ℝ) = Real.sqrt (tau T n * gridPt T n k) := by
    rw [gridPt_def, ← Real.sqrt_sq hτ.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
    congr 1; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ), ← hsqrt, mul_inv]
  exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ z₀).trans
    (mul_le_mul_of_nonneg_right (norm_schemeRk_second_diff_le hs hη (tau T n) hk)
      (norm_nonneg z₀))) (inv_nonneg.mpr hτ.le)).trans_eq (by rw [one_div]; ring)

/-- Section 6 `(6.5)`: `‖(R_k - R_{k-1}) x‖ ≤ ‖x‖`. -/
theorem norm_prop_sub_apply_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (k : ℤ) (x : H) :
    ‖(schemeRk Aj η τ k - schemeRk Aj η τ (k - 1)) x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (norm_schemeRk_sub_le hs hη τ k))

private lemma schemeL_injective {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0) :
    Function.Injective (schemeL A τ) := fun x y hxy ↦ by
  have h0 : schemeL A τ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hadd := apply_schemeL_add hA hA_lb hα hτ (x - y)
  rw [show (⟨schemeL A τ (x - y), schemeL_mem_domain hA hA_lb hα hτ (x - y)⟩ : A.domain) = 0
    from Subtype.ext h0, A.map_zero, smul_zero, add_zero] at hadd
  exact sub_eq_zero.mp (hadd.symm.trans h0)

/-- Exact second-difference identity
`r_{3,i} = u(t_{i+1}) - 2 u(t_i) + u(t_{i-1}) - τ² u''(t_i)`. -/
theorem schemeR3_eq_second_diff {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T)
    {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    schemeR3 u T n i =
      u (gridPt T n (i + 1)) - (2 : ℝ) • u (gridPt T n i) + u (gridPt T n (i - 1)) -
        (tau T n ^ 2) • solSecondDeriv T u (gridPt T n i) := by
  have hn : 0 < n := lt_of_lt_of_le hi1 hin.le; have hτ := tau_pos hT hn
  have hi_m := gridPt_mem_Icc hT hn hin.le; have hu_i := hu.mem_domain hi_m
  have hu_i1 := hu.mem_domain (gridPt_mem_Icc hT hn hin)
  have hadd := schemeL_apply_add hA hA_lb hα.le hτ.ne' ⟨u (gridPt T n (i + 1)), hu_i1⟩
  rw [map_add, map_smul] at hadd
  have hpde : schemeFTilde M f u (gridPt T n i) + schemeR2 A u T n i =
      solSecondDeriv T u (gridPt T n i) + A ⟨u (gridPt T n (i + 1)), hu_i1⟩ := by
    rw [schemeFTilde_def, schemeR2_def, solApplyA_def, solApplyA_def, opApplyOrZero_of_mem hu_i,
      opApplyOrZero_of_mem hu_i1, ← hu.pde_eq hT hi_m, solApplyA_def, opApplyOrZero_of_mem hu_i]
    abel
  refine schemeL_injective hA hA_lb hα.le hτ.ne' ?_
  rw [map_sub, map_add, map_sub, map_smul, map_smul, eq_sub_of_add_eq hadd,
    eq_sub_of_add_eq' (exactSol_difference_eq hA hA_lb hα hT hu hi1 hin).symm,
    hpde, map_add, smul_add]; abel

omit [CompleteSpace H] in
private lemma sum_propOp_diff_by_parts (B : H →L[ℝ] H) (w : ℕ → H) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (chebyshevPropOp B ((k : ℤ) - (i : ℤ)) -
        chebyshevPropOp B ((k : ℤ) - 1 - (i : ℤ))) (w i) =
      chebyshevPropOp B ((k : ℤ) - 1) (w 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (w i - w (i - 1)) := by
  have hshift : ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (w (i - 1)) =
      chebyshevPropOp B ((k : ℤ) - 1) (w 0) +
        ∑ i ∈ Finset.Icc 1 k, chebyshevPropOp B ((k : ℤ) - 1 - (i : ℤ)) (w i) := by
    rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from (Finset.Ico_succ_right_eq_Icc 1 k).symm,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), Nat.cast_one, Nat.sub_self,
      Finset.sum_Ico_succ_top hk, show (k : ℤ) - 1 - (k : ℤ) = -1 by omega,
      chebyshevPropOp_neg_one, zero_apply, add_zero, add_right_inj, ← Finset.sum_Ico_add'
        (f := fun i : ℕ ↦ chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (w (i - 1))) 1 k 1]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (k : ℤ) - ((i + 1 : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) by push_cast; ring,
        Nat.add_sub_cancel]
  simp only [sub_apply, map_sub, Finset.sum_sub_distrib, hshift]; abel

private lemma r_term_split (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) (v : ℕ → H)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    let τ := tau T n; let S := schemeS Aj η τ; let L := schemeL A τ
    let S0 := schemeSj Aj η τ ⟨0, hs.hm_pos⟩
    schemeR hs.hm_pos A Aj η M f u v T n i =
      (schemeR0 A Aj η u T n i + (τ ^ 2) • schemeZeta hs.hm_pos A Aj η M f u T n i) +
      (S - 1) (u (gridPt T n i) - u (gridPt T n (i - 1))) -
      (τ ^ 2) • ((1 : H →L[ℝ] H) - L) (solSecondDeriv T u (gridPt T n i)) +
      (-schemeR3 u T n i + (τ ^ 2) • S0 (M (u (gridPt T n i)) - M (v i))) := by
  intro τ S L S0
  have hn : 0 < n := lt_of_lt_of_le hi1 hin.le; have hτ := tau_pos hT hn
  have hu_i := hu.mem_domain (gridPt_mem_Icc hT hn hin.le)
  have hu_i1 := hu.mem_domain (gridPt_mem_Icc hT hn hin)
  have hLA : ∀ {t : ℝ} (ht : u t ∈ A.domain),
      (tau T n ^ 2) • schemeL A (tau T n) (A ⟨u t, ht⟩) = u t - schemeL A (tau T n) (u t) :=
    fun {t} ht ↦ eq_sub_of_add_eq' <| by
      simpa only [map_add, map_smul] using
        schemeL_apply_add hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le hτ.ne' ⟨u t, ht⟩
  rw [schemeR_def, schemeR4_def, schemePsi_def, schemeZeta_def, schemeFTilde_def, schemeR1_def,
    schemeR2_def, solApplyA_def, solApplyA_def, opApplyOrZero_of_mem hu_i,
    opApplyOrZero_of_mem hu_i1, show f (gridPt T n i) - M (v i) =
      (M (u (gridPt T n i)) - M (v i)) + (f (gridPt T n i) - M (u (gridPt T n i))) by abel]
  simp only [sub_apply, one_apply_eq_self, map_add, map_sub, map_smul, smul_add, smul_sub,
    hLA hu_i1, hLA hu_i, schemeR3_eq_second_diff hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos hT hu hi1 hin, two_smul]
  dsimp only [τ, S, L, S0]; abel

/-- Exact Section 6 algebraic regrouping of `Φ_k` (`(6.6)`–`(6.17)`), isolating `G_i` and `F_i`
and cancelling `(I - L) u''` via summation by parts and the PDE `(2.1)`. -/
theorem phi_regrouped_eq (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (_hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    (v : ℕ → H) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let τ := tau T n
    let Rk := schemeRk Aj η τ
    let S := schemeS Aj η τ
    let L := schemeL A τ
    let S0 := schemeSj Aj η τ ⟨0, hs.hm_pos⟩
    let G : ℕ → (H →L[ℝ] H) := fun i ↦
      (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) ∘L
          ((S - 1) ∘L LinearPMap.posDefInv A) +
        Rk ((k : ℤ) - (i : ℤ)) ∘L
          (((S - L) ∘L LinearPMap.posDefInv A) + (τ ^ 2) • ((1 : H →L[ℝ] H) - L))
    let F : ℕ → (H →L[ℝ] H) := fun i ↦ G i + (τ ^ 2) • (Rk ((k : ℤ) - (i : ℤ)) ∘L (S0 - 1))
    ∑ i ∈ Finset.Icc 1 k,
        (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ)))
          (schemeR hs.hm_pos A Aj η M f u v T n i) =
      ∑ i ∈ Finset.Icc 1 k,
        (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ)))
          (-schemeR3 u T n i + (τ ^ 2) • S0 (M (u (gridPt T n i)) - M (v i))) +
      ∑ i ∈ Finset.Icc 1 k, F i ((f (gridPt T n i) - f (gridPt T n (i - 1))) -
        (M (u (gridPt T n i)) - M (u (gridPt T n (i - 1))))) -
      ∑ i ∈ Finset.Icc 1 k, G i (solSecondDeriv T u (gridPt T n i) -
        solSecondDeriv T u (gridPt T n (i - 1))) +
      Rk ((k : ℤ) - 1) (((S - L) ∘L LinearPMap.posDefInv A +
          (τ ^ 2) • ((1 : H →L[ℝ] H) - L)) (opApplyOrZero A φ₀) +
        (τ ^ 2) • (S0 - 1) (f 0 - M φ₀)) := by
  intro τ Rk S L S0 G F
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le
  let w1 := fun i ↦ schemeR0 A Aj η u T n i + (τ ^ 2) • schemeZeta hs.hm_pos A Aj η M f u T n i
  let w2 := fun i ↦ -((τ ^ 2) • ((1 : H →L[ℝ] H) - L) (solSecondDeriv T u (gridPt T n i)))
  let dR := fun i ↦ Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))
  have hsplit : ∀ i ∈ Finset.Icc 1 k, dR i (schemeR hs.hm_pos A Aj η M f u v T n i) =
      dR i (w1 i) + dR i ((S - 1) (u (gridPt T n i) - u (gridPt T n (i - 1)))) + dR i (w2 i) +
      dR i (-schemeR3 u T n i + (τ ^ 2) • S0 (M (u (gridPt T n i)) - M (v i))) := fun i hi ↦ by
    have hs' := r_term_split (η := η) hs hT hu v (Finset.mem_Icc.mp hi).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hkn)
    dsimp only [dR, w1, w2, Rk, S, L, S0, τ] at hs' ⊢; rw [hs']
    simp only [map_add, map_sub, map_neg]; abel
  have hsbp : ∀ w : ℕ → H, ∑ i ∈ Finset.Icc 1 k, dR i (w i) = Rk ((k : ℤ) - 1) (w 0) +
      ∑ i ∈ Finset.Icc 1 k, Rk ((k : ℤ) - (i : ℤ)) (w i - w (i - 1)) := fun w ↦ by
    simp only [dR, Rk, schemeRk_def]; exact sum_propOp_diff_by_parts (schemeB Aj η τ) w hk1
  have hbd0 : Rk ((k : ℤ) - 1) (w1 0) + Rk ((k : ℤ) - 1) (w2 0) = Rk ((k : ℤ) - 1)
      (((S - L) ∘L LinearPMap.posDefInv A + (τ ^ 2) • ((1 : H →L[ℝ] H) - L))
        (opApplyOrZero A φ₀) + (τ ^ 2) • (S0 - 1) (f 0 - M φ₀)) := by
    have hφ₀ : φ₀ ∈ A.domain := hu.apply_zero ▸ hu.mem_domain (Set.left_mem_Icc.mpr hT.le)
    have hp := hu.pde_eq hT (Set.left_mem_Icc.mpr hT.le)
    rw [hu.apply_zero, solApplyA_def, hu.apply_zero, opApplyOrZero_of_mem hφ₀] at hp
    rw [← map_add]; congr 1; dsimp only [w1, w2]
    rw [gridPt_zero, schemeR0_def, schemeZeta_def, schemeFTilde_def, gridPt_zero, hu.apply_zero,
      opApplyOrZero_of_mem hφ₀, show solSecondDeriv T u 0 = f 0 - M φ₀ - A ⟨φ₀, hφ₀⟩ by
        rw [← hp]; abel, show (S - L) φ₀ = (S - L) (LinearPMap.posDefInv A (A ⟨φ₀, hφ₀⟩)) by
        rw [LinearPMap.posDefInv_apply_self hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos]]
    dsimp only [τ, S, L, S0]; simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply,
      ContinuousLinearMap.comp_apply, map_sub, smul_sub]; abel
  have hinterior : ∀ i ∈ Finset.Icc 1 k,
      dR i ((S - 1) (u (gridPt T n i) - u (gridPt T n (i - 1)))) +
        Rk ((k : ℤ) - (i : ℤ)) (w1 i - w1 (i - 1)) + Rk ((k : ℤ) - (i : ℤ)) (w2 i - w2 (i - 1)) =
      F i ((f (gridPt T n i) - f (gridPt T n (i - 1))) -
          (M (u (gridPt T n i)) - M (u (gridPt T n (i - 1))))) -
        G i (solSecondDeriv T u (gridPt T n i) - solSecondDeriv T u (gridPt T n (i - 1))) := by
    intro i hi; have hik := (Finset.mem_Icc.mp hi).2
    have hi_m := gridPt_mem_Icc hT hn (lt_of_le_of_lt hik hkn).le
    have hp_m := gridPt_mem_Icc hT hn (by omega : i - 1 ≤ n)
    have hu_i := hu.mem_domain hi_m; have hu_p := hu.mem_domain hp_m
    let du'' := solSecondDeriv T u (gridPt T n i) - solSecondDeriv T u (gridPt T n (i - 1))
    let dfM := (f (gridPt T n i) - f (gridPt T n (i - 1))) -
      (M (u (gridPt T n i)) - M (u (gridPt T n (i - 1))))
    have hdu_inv : u (gridPt T n i) - u (gridPt T n (i - 1)) =
        LinearPMap.posDefInv A (dfM - du'') := by
      have hp1 := hu.pde_eq hT hi_m; have hp0 := hu.pde_eq hT hp_m
      rw [solApplyA_def, opApplyOrZero_of_mem hu_i] at hp1
      rw [solApplyA_def, opApplyOrZero_of_mem hu_p] at hp0
      rw [← show A (⟨u (gridPt T n i), hu_i⟩ - ⟨u (gridPt T n (i - 1)), hu_p⟩) = dfM - du'' by
        rw [A.map_sub]; exact eq_sub_of_add_eq (by dsimp [dfM, du'']; rw [← hp1, ← hp0]; abel)]
      exact (LinearPMap.posDefInv_apply_self hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
        ⟨u (gridPt T n i) - u (gridPt T n (i - 1)), A.domain.sub_mem hu_i hu_p⟩).symm
    dsimp only [w1, w2]; rw [add_sub_add_comm, ← smul_sub]; simp only [schemeR0_def,
      schemeZeta_def, schemeFTilde_def]
    rw [← map_sub (S - L), ← map_sub (S0 - L), hdu_inv, show (f (gridPt T n i) -
      M (u (gridPt T n i))) - (f (gridPt T n (i - 1)) - M (u (gridPt T n (i - 1)))) = dfM by
        dsimp [dfM]; abel]
    dsimp only [F, G, dR, dfM, du'']; simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, map_add, map_sub, map_smul, map_neg,
      smul_sub]; abel
  change ∑ i ∈ Finset.Icc 1 k, dR i (schemeR hs.hm_pos A Aj η M f u v T n i) = _
  rw [Finset.sum_congr rfl hsplit]; simp only [Finset.sum_add_distrib, hsbp w1, hsbp w2]
  have hsum := Finset.sum_congr rfl hinterior
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [show ∀ a b c d e g : H, (((a + b) + c) + (d + e)) + g = g + ((c + b) + e) + (a + d) by
    intros; abel, hsum, hbd0]; abel

private lemma norm_one_sub_two_smul_schemeSj_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : Fin m) :
    ‖(1 : H →L[ℝ] H) - (2 : ℝ) • schemeSj Aj η τ j‖ ≤ 1 := by
  have hc : 0 ≤ τ ^ 2 * (η j)⁻¹ := by have := (hη.eta_pos j).le; positivity
  have hSj_nn : 0 ≤ schemeSj Aj η τ j := by
    rw [schemeSj_def]; exact LinearPMap.dampedInv_nonneg (hs.isSelfAdjoint_Aj j)
      (hs.hasLowerBound_Aj j) (hs.alphaj_pos j).le hc
  have hSj_le : schemeSj Aj η τ j ≤ (1 : H →L[ℝ] H) := by
    rw [schemeSj_def]; exact LinearPMap.dampedInv_le_one (hs.isSelfAdjoint_Aj j)
      (hs.hasLowerBound_Aj j) (hs.alphaj_pos j).le hc
  have hspec := (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hSj_nn).isSelfAdjoint 0 1).mp
    ⟨by simpa using hSj_nn, by simpa using hSj_le⟩
  rw [show (1 : H →L[ℝ] H) - (2 : ℝ) • schemeSj Aj η τ j =
      cfc (fun x : ℝ ↦ 1 - 2 * x) (schemeSj Aj η τ j) by
    rw [cfc_sub (a := schemeSj Aj η τ j) (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ 2 * x)
        continuousOn_const (continuous_const.mul continuous_id).continuousOn,
      cfc_const (1 : ℝ) _, map_one, cfc_const_mul 2 _ _, cfc_id' (R := ℝ) _]]
  exact norm_cfc_le zero_le_one fun x hx ↦ by
    have := hspec hx; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

private lemma norm_sec6_opG_le (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) {τ : ℝ} (hτ : 0 < τ) {k i : ℕ} (hik : i ≤ k) :
    let Rk := schemeRk Aj η τ; let S := schemeS Aj η τ; let L := schemeL A τ
    ‖(Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) ∘L
        ((S - 1) ∘L LinearPMap.posDefInv A) +
      Rk ((k : ℤ) - (i : ℤ)) ∘L
        (((S - L) ∘L LinearPMap.posDefInv A) + (τ ^ 2) • ((1 : H →L[ℝ] H) - L))‖ ≤
      τ ^ 2 * (schemeC0 hs η + 1) := by
  intro Rk S L
  let Y : H →L[ℝ] H := (τ ^ 2) • ∑ j : Fin m, (1 - schemeSj Aj η τ j) ∘L schemeAjOp hs j
  have h1x : ∀ x : H, x = ∑ j : Fin m, schemeAjOp hs j x := fun x ↦ by
    simpa [sum_apply] using
      ((DFunLike.congr_fun (sum_schemeAjOp_eq_one hs) x).trans (one_apply_eq_self x)).symm
  have hY_eq : ((S - L) ∘L LinearPMap.posDefInv A) + (τ ^ 2) • ((1 : H →L[ℝ] H) - L) = Y :=
    schemeS_sub_schemeL_comp_posDefInv_add_eq hs hη τ
  have hS1_eq : (S - 1) ∘L LinearPMap.posDefInv A = Y - (τ ^ 2) • (1 : H →L[ℝ] H) := by
    rw [schemeS_sub_one_comp_posDefInv_eq hs hη τ]; ext x
    dsimp only [Y]; simp only [sub_apply, neg_smul, neg_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self]
    conv_rhs => rhs; rw [h1x x]
    simp_rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_sub_cancel_left, smul_neg]
  rw [show (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) ∘L
        ((S - 1) ∘L LinearPMap.posDefInv A) + Rk ((k : ℤ) - (i : ℤ)) ∘L
        (((S - L) ∘L LinearPMap.posDefInv A) + (τ ^ 2) • ((1 : H →L[ℝ] H) - L)) =
      ((2 : ℝ) • Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) ∘L Y -
        (τ ^ 2) • (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) by
    rw [hY_eq, hS1_eq]; ext x; simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, two_smul, map_sub, map_smul]; abel]
  rcases lt_or_eq_of_le hik with hik_lt | rfl
  · have hc1 : (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) := by omega
    have hc2 : (k : ℤ) - 1 - (i : ℤ) = ((k - i : ℕ) : ℤ) - 1 := by omega
    have h2R : ‖((2 : ℝ) • Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) ∘L Y‖ ≤
        τ ^ 2 * schemeC0 hs η := by
      rw [hc1, hc2]; refine (norm_two_smul_schemeRk_sub_comp_Y_le hs hη hτ.ne'
        (by omega : 1 ≤ k - i) Y).trans ?_
      rw [← hY_eq]; exact norm_invSqrt_one_sub_schemeS_comp_S_sub_L_inv_add_one_sub_L_le hs hη hτ
    have hdR : ‖(τ ^ 2) • (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ)))‖ ≤ τ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ), hc1, hc2]
      exact mul_le_of_le_one_right (sq_nonneg τ) (norm_schemeRk_sub_le hs hη τ _)
    exact (norm_sub_le _ _).trans ((add_le_add h2R hdR).trans_eq (by ring))
  · have hG_diag : ((2 : ℝ) • Rk ((i : ℤ) - (i : ℤ)) - Rk ((i : ℤ) - 1 - (i : ℤ))) ∘L Y -
        (τ ^ 2) • (Rk ((i : ℤ) - (i : ℤ)) - Rk ((i : ℤ) - 1 - (i : ℤ))) = (τ ^ 2) •
        ∑ j : Fin m, ((1 : H →L[ℝ] H) - (2 : ℝ) • schemeSj Aj η τ j) ∘L schemeAjOp hs j := by
      rw [sub_self, show (i : ℤ) - 1 - (i : ℤ) = -1 by omega]; dsimp only [Rk]
      rw [schemeRk_def, schemeRk_def, chebyshevPropOp_zero, chebyshevPropOp_neg_one]; ext x
      dsimp only [Y]; simp only [sub_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, one_apply_eq_self, sub_zero]
      conv_lhs => rhs; rw [h1x x]
      simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [two_smul, smul_sub, smul_add]; abel
    have hsum : ‖∑ j : Fin m, ((1 : H →L[ℝ] H) - (2 : ℝ) • schemeSj Aj η τ j) ∘L
        schemeAjOp hs j‖ ≤ schemeC0 hs η := by
      rw [schemeC0_def]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hop := (norm_mul_le (((1 : H →L[ℝ] H) - (2 : ℝ) • schemeSj Aj η τ j))
        (schemeAjOp hs j)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (norm_one_sub_two_smul_schemeSj_le_one hs hη τ j))
      rw [ContinuousLinearMap.mul_def, ← schemeAjBound_def] at hop
      exact hop.trans (le_mul_of_one_le_left (schemeAjBound_nonneg hs j)
        ((one_le_inv₀ (Real.sqrt_pos.mpr (hη.eta_pos j))).mpr
          (Real.sqrt_le_one.mpr (hη.eta_lt_one j).le)))
    rw [hG_diag, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
    exact mul_le_mul_of_nonneg_left (hsum.trans (le_add_of_nonneg_right zero_le_one))
      (sq_nonneg τ)

private lemma schemeC_nonneg' (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) : 0 ≤ schemeC0 hs η ∧ 0 ≤ schemeC1 hs η ∧ 0 ≤ schemeC4 hs η := by
  have hηj := fun j ↦ (hη.eta_pos j).le; have ha := fun j ↦ schemeAjBound_nonneg hs j
  rw [schemeC0_def, schemeC1_def, schemeC4_def]; refine ⟨?_, ?_, ?_⟩ <;>
    exact Finset.sum_nonneg fun j _ ↦ by have := hηj j; have := ha j; positivity

/-- **Theorem 6.1** (`(6.1)` ): difference-derivative error estimate
`‖Δz_k / τ‖ ≤ ‖Δz₀ / τ‖ + (τ t_k)^{-1/2} ‖z₀‖ + Θ̃_k(τ)` for all `1 ≤ k < n`. -/
theorem theorem_six_one (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {n : ℕ} {v : ℕ → H}
    (hv : IsParallelSchemeRec Aj η M f T n v) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ‖(tau T n)⁻¹ • (gridError T n u v (k + 1) - gridError T n u v k)‖ ≤
      ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
        (Real.sqrt (tau T n * gridPt T n k))⁻¹ * ‖gridError T n u v 0‖ +
        schemeThetaTilde hs η M a f φ₀ u v T n k := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le; have hτ := tau_pos hT hn
  let τ := tau T n; let Rk := schemeRk Aj η τ; let S := schemeS Aj η τ; let L := schemeL A τ
  let S0 := schemeSj Aj η τ ⟨0, hs.hm_pos⟩
  let G : ℕ → (H →L[ℝ] H) := fun i ↦
    (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ))) ∘L ((S - 1) ∘L LinearPMap.posDefInv A) +
      Rk ((k : ℤ) - (i : ℤ)) ∘L
        (((S - L) ∘L LinearPMap.posDefInv A) + (τ ^ 2) • ((1 : H →L[ℝ] H) - L))
  let F : ℕ → (H →L[ℝ] H) := fun i ↦ G i + (τ ^ 2) • (Rk ((k : ℤ) - (i : ℤ)) ∘L (S0 - 1))
  obtain ⟨_, hc1_nn, hc4_nn⟩ := schemeC_nonneg' hs hη
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hs.hm_pos
  have hc01_c5 : schemeC0 hs η + 1 ≤ schemeC5 hs η := by
    have h4 := (schemeC2_lt_schemeC4 hs hη).le; rw [schemeC2_def] at h4
    rw [schemeC5_def]; linarith
  have hc01e_c6 : schemeC0 hs η + 1 + (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ ≤ schemeC6 hs η := by
    linarith [(schemeC0_add_eta0_add_one_lt_schemeC6 hs hη).le]
  have hc01e_c7 : schemeC0 hs η + 1 + (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ ≤
      schemeC7 hs η + 1 := by rw [schemeC7_def]; linarith
  have hc0_c1 : schemeC0 hs η ≤ schemeC1 hs η := by
    have h1 := (schemeC2_lt_schemeC1 hs hη).le; rw [schemeC2_def] at h1; linarith
  have heta0_c6 : (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ ≤ schemeC6 hs η := by
    rw [schemeC6_def]; linarith
  have hc6_nn : 0 ≤ schemeC6 hs η := (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans heta0_c6
  have hRk_S0 : ∀ (l : ℤ) (x : H),
      ‖Rk l ((S0 - 1) x)‖ ≤ (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ * ‖x‖ := fun l x ↦ by
    rw [← neg_sub (1 : H →L[ℝ] H), neg_apply, map_neg, norm_neg]
    exact (norm_schemeRk_mul_invSqrt_one_sub_S_apply_le hs hη hτ.ne' l _).trans
      (norm_invSqrt_one_sub_schemeS_one_sub_Sj hs hη hτ.ne' ⟨0, hs.hm_pos⟩ x)
  have hF_bd : ∀ i ∈ Finset.Icc 1 k,
      ‖F i‖ ≤ τ ^ 2 * (schemeC0 hs η + 1 + (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹) := fun i hi ↦ by
    have hτ_R : ‖(τ ^ 2) • (Rk ((k : ℤ) - (i : ℤ)) ∘L (S0 - 1))‖ ≤
        τ ^ 2 * (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun x ↦ by simpa only [ContinuousLinearMap.comp_apply] using hRk_S0 _ x) (sq_nonneg τ)
    exact (norm_add_le _ _).trans
      ((add_le_add (norm_sec6_opG_le hs hη hτ (Finset.mem_Icc.mp hi).2) hτ_R).trans_eq (by ring))
  have hS0_le : ‖S0‖ ≤ 1 := by
    dsimp [S0]; rw [schemeSj_def]; exact LinearPMap.norm_dampedInv_le_one (hs.isSelfAdjoint_Aj _)
      (hs.hasLowerBound_Aj _) (hs.alphaj_pos _).le
      (mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (hη.eta_pos _).le))
  have hT1 : ‖∑ i ∈ Finset.Icc 1 k, (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ)))
        (-schemeR3 u T n i + (τ ^ 2) • S0 (M (u (gridPt T n i)) - M (v i)))‖ ≤
      ∑ i ∈ Finset.Icc 1 k, ((τ * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
          schemeJ T n (solSecondDeriv T u) i t) + τ ^ 2 * a * ‖gridError T n u v i‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [show (k : ℤ) - 1 - (i : ℤ) = ((k : ℤ) - (i : ℤ)) - 1 by ring]
    refine (norm_prop_sub_apply_le hs hη τ _ _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
    have hM_bd : ‖S0 (M (u (gridPt T n i)) - M (v i))‖ ≤ a * ‖gridError T n u v i‖ :=
      (ContinuousLinearMap.le_opNorm S0 _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        hS0_le).trans (by rw [gridError_def, norm_sub_rev (v i) _]; exact hM.norm_sub_le _ _))
    exact add_le_add (norm_schemeR3_le hT hu (Finset.mem_Icc.mp hi).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hkn))
      ((mul_le_mul_of_nonneg_left hM_bd (sq_nonneg τ)).trans_eq (by ring))
  have hT2 : ‖∑ i ∈ Finset.Icc 1 k, F i ((f (gridPt T n i) - f (gridPt T n (i - 1))) -
        (M (u (gridPt T n i)) - M (u (gridPt T n (i - 1)))))‖ ≤
      τ ^ 2 * ∑ i ∈ Finset.Icc 1 k, (schemeC7 hs η * schemeJ T n f i (gridPt T n (i - 1)) +
          schemeJ T n f i (gridPt T n (i - 1))) +
        τ ^ 2 * ∑ i ∈ Finset.Icc 1 k,
          a * schemeC6 hs η * schemeJ T n u i (gridPt T n (i - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have harg : ‖(f (gridPt T n i) - f (gridPt T n (i - 1))) -
          (M (u (gridPt T n i)) - M (u (gridPt T n (i - 1))))‖ ≤
        schemeJ T n f i (gridPt T n (i - 1)) + a * schemeJ T n u i (gridPt T n (i - 1)) :=
      (norm_sub_le _ _).trans (add_le_add (by rw [schemeJ_def])
        (by rw [schemeJ_def]; exact hM.norm_sub_le _ _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hF_bd i hi) harg
      (norm_nonneg _) (mul_nonneg (sq_nonneg τ) (by positivity))).trans ?_)
    rw [mul_add]; exact (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc01e_c7 (sq_nonneg τ))
        (by rw [schemeJ_def]; exact norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc01e_c6 (sq_nonneg τ))
        (mul_nonneg hM.a_pos.le (by rw [schemeJ_def]; exact norm_nonneg _)))).trans_eq (by ring)
  have hT3 : ‖∑ i ∈ Finset.Icc 1 k, G i (solSecondDeriv T u (gridPt T n i) -
        solSecondDeriv T u (gridPt T n (i - 1)))‖ ≤ τ ^ 2 * ∑ i ∈ Finset.Icc 1 k,
      (schemeC5 hs η * schemeJ T n (solSecondDeriv T u) i (gridPt T n (i - 1)) +
        schemeJ T n (solSecondDeriv T u) i (gridPt T n (i + 1))) := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hG_i : ‖G i (solSecondDeriv T u (gridPt T n i) -
          solSecondDeriv T u (gridPt T n (i - 1)))‖ ≤
        τ ^ 2 * (schemeC5 hs η * schemeJ T n (solSecondDeriv T u) i (gridPt T n (i - 1))) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [← schemeJ_def]
        exact (mul_le_mul_of_nonneg_right ((norm_sec6_opG_le hs hη hτ
          (Finset.mem_Icc.mp hi).2).trans (mul_le_mul_of_nonneg_left hc01_c5 (sq_nonneg τ)))
          (by rw [schemeJ_def]; exact norm_nonneg _)).trans_eq (by ring))
    linarith [show 0 ≤ τ ^ 2 * schemeJ T n (solSecondDeriv T u) i (gridPt T n (i + 1)) from
      mul_nonneg (sq_nonneg τ) (by rw [schemeJ_def]; exact norm_nonneg _)]
  have hT4 : ‖Rk ((k : ℤ) - 1) (((S - L) ∘L LinearPMap.posDefInv A +
        (τ ^ 2) • ((1 : H →L[ℝ] H) - L)) (opApplyOrZero A φ₀) +
        (τ ^ 2) • (S0 - 1) (f 0 - M φ₀))‖ ≤
      τ ^ 2 * (schemeC1 hs η * ‖opApplyOrZero A φ₀‖ + schemeC6 hs η * (‖f 0‖ + ‖M φ₀‖)) := by
    rw [map_add]
    have h4a : ‖Rk ((k : ℤ) - 1) (((S - L) ∘L LinearPMap.posDefInv A +
          (τ ^ 2) • ((1 : H →L[ℝ] H) - L)) (opApplyOrZero A φ₀))‖ ≤
        τ ^ 2 * (schemeC1 hs η * ‖opApplyOrZero A φ₀‖) := by
      refine (norm_schemeRk_mul_invSqrt_one_sub_S_apply_le hs hη hτ.ne' _ _).trans ?_
      rw [← ContinuousLinearMap.comp_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
        ((norm_invSqrt_one_sub_schemeS_comp_S_sub_L_inv_add_one_sub_L_le hs hη hτ).trans
          (mul_le_mul_of_nonneg_left hc0_c1 (sq_nonneg τ))) (norm_nonneg _)).trans_eq (by ring))
    have h4b : ‖Rk ((k : ℤ) - 1) ((τ ^ 2) • (S0 - 1) (f 0 - M φ₀))‖ ≤
        τ ^ 2 * (schemeC6 hs η * (‖f 0‖ + ‖M φ₀‖)) := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg τ)]
      exact mul_le_mul_of_nonneg_left ((hRk_S0 _ _).trans
        (mul_le_mul heta0_c6 (norm_sub_le _ _) (norm_nonneg _) hc6_nn)) (sq_nonneg τ)
    exact (norm_add_le _ _).trans ((add_le_add h4a h4b).trans_eq (by ring))
  have hPhi_bd : ‖∑ i ∈ Finset.Icc 1 k, (Rk ((k : ℤ) - (i : ℤ)) - Rk ((k : ℤ) - 1 - (i : ℤ)))
        (schemeR hs.hm_pos A Aj η M f u v T n i)‖ ≤
      τ * schemeThetaTilde hs η M a f φ₀ u v T n k := by
    rw [phi_regrouped_eq hs hη hT hu v hk1 hkn]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ((add_le_add (add_le_add
        (add_le_add hT1 hT2) hT3) hT4).trans_eq ?_)
    rw [schemeThetaTilde_def]; dsimp only [τ]
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring_nf
  rw [div_first_diff_gridError_eq hs hη hT hu hv hk1 hkn]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
    exact (mul_le_mul_of_nonneg_left hPhi_bd (inv_nonneg.mpr hτ.le)).trans_eq
      (inv_mul_cancel_left₀ hτ.ne' _)))).trans (add_le_add (add_le_add
        (norm_prop_sub_apply_le hs hη τ (k : ℤ) _)
        (norm_second_diff_prop_apply_le hs hη hT hn hk1 _)) le_rfl)

end Section6Identities

/-! ### 2. Counterexample to Literal `(6.10)` and `(6.18)` -/

section Counterexample6

private lemma lpRealDiagOp_apply_smul_single' (d : ℕ → ℝ) (c : ℝ) (i : ℕ)
    (hm : c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 ∈ (LinearPMap.lpRealDiagOp d).domain) :
    LinearPMap.lpRealDiagOp d ⟨c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, hm⟩ =
      (c * d i) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  rw [show (⟨c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, hm⟩ :
      (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).domain) = c • ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1,
        LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d i (1 : ℝ)⟩ from Subtype.ext rfl,
    (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).map_smul,
    LinearPMap.lpRealDiagOp_apply_single, smul_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma dampedInv_lpRealDiagOp_single' {d : ℕ → ℝ} (hbd : ∀ n, (1 : ℝ) ≤ d n)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    LinearPMap.dampedInv (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d) c
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1) =
      (1 + c * d i)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  let e := lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ); let r := (1 + c * d i)⁻¹
  have hm := (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).domain.smul_mem r
    (LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d i (1 : ℝ))
  have hadd : r • e + c • LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨r • e, hm⟩ = e := by
    have hpos : 0 < 1 + c * d i := by have := hbd i; positivity
    rw [lpRealDiagOp_apply_smul_single' d r i hm, smul_smul, ← add_smul,
      show r + c * (r * d i) = 1 by dsimp [r]; field_simp [hpos.ne'], one_smul]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, hadd] using
    LinearPMap.dampedInv_apply_add (LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd)
      (LinearPMap.hasLowerBound_lpRealDiagOp d hbd) (by norm_num) hc ⟨r • e, hm⟩

/-- Unbounded `ℓ²(ℕ, ℝ)` counterexample disproving literal `(6.10)` and
literal `(6.18)`, which omit `M(u(t_i)) - M(u(t_{i-1}))` when substituting
the PDE `A u = f - u'' - M(u)`: for `d₁ n = n + 1`, `d₂ n = 2(n + 1)`, `d = 3(n + 1)`,
`η = ![1/2, 1/2]`, `u t = t • e₀`, `M x = -(3 : ℝ) • x`, `f = 0`, `φ₀ = 0`, `φ₁ = e₀`, `T = 2`,
`n = 2`, `k = 1`, `i = 1`, we have `D(A) < D(A^{1/2}) < ⊤` and both literal RHSs vanish, while
`‖r_{1,1}‖ = 1 / 60 > 0` and `‖R_0 (r_{0,1} - r_{0,0})‖ = 1 / 60 > 0`. -/
theorem not_literal_zk2_19_and_zk2_29 :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let d₁ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
    let d₂ : ℕ → ℝ := fun n ↦ 2 * ((n + 1 : ℕ) : ℝ)
    let d : ℕ → ℝ := fun n ↦ 3 * ((n + 1 : ℕ) : ℝ)
    let A : H →ₗ.[ℝ] H := LinearPMap.lpRealDiagOp d
    let Aj : Fin 2 → H →ₗ.[ℝ] H := ![LinearPMap.lpRealDiagOp d₁, LinearPMap.lpRealDiagOp d₂]
    let αj : Fin 2 → ℝ := ![1, 2]
    let η : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let M : H → H := fun x ↦ -(3 : ℝ) • x
    let u : ℝ → H := fun t ↦ t • e₀
    let f : ℝ → H := fun _ ↦ 0
    let φ₀ : H := 0
    let φ₁ : H := e₀
    ∃ hs : IsEllipticSplitting A 3 Aj αj,
      IsSchemeWeights η ∧ IsOpLipschitz M 3 ∧
      A.domain < (LinearPMap.posDefSqrt A).domain ∧
      (LinearPMap.posDefSqrt A).domain < ⊤ ∧
      IsClassicalHyperbolicSolution A M f φ₀ φ₁ 2 u ∧
      ‖schemeR1 A Aj η u 2 2 1‖ = 1 / 60 ∧
      tau 2 2 ^ 2 * schemeC4 hs η *
          (‖solSecondDeriv 2 u (gridPt 2 2 1) - solSecondDeriv 2 u (gridPt 2 2 0)‖ +
            ‖f (gridPt 2 2 1) - f (gridPt 2 2 0)‖) +
          tau 2 2 ^ 2 *
            (‖solSecondDeriv 2 u (gridPt 2 2 2) - solSecondDeriv 2 u (gridPt 2 2 1)‖ +
              ‖f (gridPt 2 2 2) - f (gridPt 2 2 1)‖) <
        ‖schemeR1 A Aj η u 2 2 1‖ +
          tau 2 2 ^ 2 * ‖schemeL A (tau 2 2) (schemeR2 A u 2 2 1)‖ ∧
      ‖schemeRk Aj η (tau 2 2) ((1 : ℤ) - (1 : ℤ))
          (schemeR0 A Aj η u 2 2 1 - schemeR0 A Aj η u 2 2 0)‖ = 1 / 60 ∧
      tau 2 2 ^ 2 * schemeC1 hs η *
          (‖solSecondDeriv 2 u (gridPt 2 2 1) - solSecondDeriv 2 u (gridPt 2 2 0)‖ +
            ‖f (gridPt 2 2 1) - f (gridPt 2 2 0)‖) <
        ‖schemeRk Aj η (tau 2 2) ((1 : ℤ) - (1 : ℤ))
          (schemeR0 A Aj η u 2 2 1 - schemeR0 A Aj η u 2 2 0)‖ := by
  intro H d₁ d₂ d A Aj αj η e₀ M u f φ₀ φ₁
  have hbd₁ : ∀ n, (1 : ℝ) ≤ d₁ n := fun n ↦ by dsimp [d₁]; exact_mod_cast Nat.succ_pos n
  have hbd₂ : ∀ n, (2 : ℝ) ≤ d₂ n := fun n ↦ by dsimp [d₂, d₁]; linarith [hbd₁ n]
  have hbd : ∀ n, (3 : ℝ) ≤ d n := fun n ↦ by dsimp [d, d₁]; linarith [hbd₁ n]
  have hAj0 : Aj 0 = LinearPMap.lpRealDiagOp d₁ := rfl
  have hAj1 : Aj 1 = LinearPMap.lpRealDiagOp d₂ := rfl
  have hsplit : A = ∑ j : Fin 2, Aj j := by
    rw [Fin.sum_univ_two, hAj0, hAj1]; refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
    · ext g; dsimp only [A]; rw [LinearPMap.add_domain, Submodule.mem_inf,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable]
      exact ⟨fun hg ↦ ⟨hg.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
          dsimp [d, d₁]; nlinarith [sq_nonneg ‖g i‖], hg.of_nonneg_of_le (fun _ ↦ by positivity)
          fun i ↦ by dsimp [d, d₂]; nlinarith [sq_nonneg ‖g i‖]⟩, fun ⟨h1, _⟩ ↦ by
        simpa only [show (fun i ↦ d i ^ 2 * ‖g i‖ ^ 2) = fun i ↦ 9 * (d₁ i ^ 2 * ‖g i‖ ^ 2) by
          ext i; dsimp [d, d₁]; ring] using h1.mul_left 9⟩
    · ext i; rw [LinearPMap.add_domain] at hy
      change (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨x, hx⟩ : H) i = ((LinearPMap.lpRealDiagOp
        (𝕜 := ℝ) d₁ + LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂) ⟨x, hy⟩ : H) i
      rw [LinearPMap.add_apply (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁) _ ⟨x, hy⟩, lp.coeFn_add,
        Pi.add_apply]; simp_rw [LinearPMap.lpRealDiagOp_apply_coord]; dsimp [d, d₁, d₂]; ring
  have hs : IsEllipticSplitting A 3 Aj αj := isEllipticSplitting_iff.mpr
    ⟨by norm_num, LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd,
      LinearPMap.hasLowerBound_lpRealDiagOp d hbd, by norm_num, fun j ↦ by
      fin_cases j <;> [exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₁ hbd₁,
          LinearPMap.hasLowerBound_lpRealDiagOp d₁ hbd₁, by dsimp [αj]; norm_num⟩;
        exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₂ hbd₂,
          LinearPMap.hasLowerBound_lpRealDiagOp d₂ hbd₂, by dsimp [αj]; norm_num⟩], hsplit⟩
  have hη : IsSchemeWeights η := isSchemeWeights_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [η] <;> norm_num, by simp [η, Fin.sum_univ_two]; norm_num⟩
  have hM : IsOpLipschitz M 3 := isOpLipschitz_iff.mpr ⟨by norm_num, fun x y ↦ by
    dsimp only [M]; simp only [← smul_sub, norm_smul]; norm_num⟩
  have hsep := LinearPMap.nat_lpRealDiagOp_strict_domain_separation (𝕜 := ℝ) d (α := 3)
    (by norm_num) hbd fun R ↦ by obtain ⟨m, _⟩ := exists_nat_gt R; exact ⟨m, by
      dsimp [d]; linarith [(by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))]⟩
  have he0_mem := LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d 0 (1 : ℝ)
  have he0_norm : ‖e₀‖ = 1 := by
    simpa [e₀] using lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) (0 : ℕ) (1 : ℝ)
  have hu_sol : IsClassicalHyperbolicSolution A M f φ₀ φ₁ 2 u :=
    isClassicalHyperbolicSolution_iff.mpr
      ⟨fun _ ↦ e₀, fun _ ↦ 0, fun t ↦ (3 * t) • e₀, continuousOn_const, continuousOn_const,
      by fun_prop, (continuousOn_const.smul (continuousOn_id.smul continuousOn_const)).congr
        fun _ _ ↦ by dsimp [M, u], by simp [u, φ₀], rfl, fun t _ ↦ by
      have hut : u t ∈ A.domain := A.domain.smul_mem t he0_mem
      refine ⟨hut, by simpa [u] using ((hasDerivAt_id t).smul_const e₀).hasDerivWithinAt,
        hasDerivWithinAt_const t _ e₀, ?_, ?_⟩
      · change LinearPMap.lpRealDiagOp d ⟨t • e₀, hut⟩ = (3 * t) • e₀
        rw [lpRealDiagOp_apply_smul_single' d t 0 hut]; dsimp [d, e₀]; congr 1; ring
      · simp only [M, u, f, neg_smul, zero_add, ← smul_smul]
        rw [← sub_eq_add_neg, ← sub_smul, sub_self, zero_smul]⟩
  have htau : tau 2 2 = 1 := by rw [tau_def]; norm_num
  have hnorm_SL : ‖(schemeS Aj η 1 - schemeL A 1) e₀‖ = 1 / 60 := by
    have hSL : (schemeS Aj η 1 - schemeL A 1) e₀ = (1 / 60 : ℝ) • e₀ := by
      rw [sub_apply, schemeS_apply, Fin.sum_univ_two, schemeSj_def, schemeSj_def, schemeL_def,
        hAj0, hAj1, show η 0 = 1 / 2 from rfl, show η 1 = 1 / 2 from rfl,
        dampedInv_lpRealDiagOp_single' hbd₁ (by norm_num) 0,
        dampedInv_lpRealDiagOp_single' (fun n ↦ by linarith [hbd₂ n]) (by norm_num) 0,
        dampedInv_lpRealDiagOp_single' (fun n ↦ by linarith [hbd n]) (by norm_num) 0]
      dsimp [d, d₁, d₂, e₀]; simp only [smul_smul, ← add_smul, ← sub_smul]; norm_num
    rw [hSL, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0_norm, mul_one]
  have hg : gridPt 2 2 0 = 0 ∧ gridPt 2 2 1 = 1 ∧ gridPt 2 2 2 = 2 := by simp [gridPt_def, htau]
  have hr1 : ‖schemeR1 A Aj η u 2 2 1‖ = 1 / 60 := by
    rw [schemeR1_def, htau, hg.2.1, hg.1]; simpa [u] using hnorm_SL
  have hr0_diff : ‖schemeRk Aj η (tau 2 2) ((1 : ℤ) - (1 : ℤ))
      (schemeR0 A Aj η u 2 2 1 - schemeR0 A Aj η u 2 2 0)‖ = 1 / 60 := by
    rw [sub_self, schemeRk_def, chebyshevPropOp_zero, one_apply_eq_self, schemeR0_def,
      schemeR0_def, ← map_sub, htau, hg.2.1, hg.1]; simpa [u] using hnorm_SL
  have hu2_zero : ∀ t ∈ Set.Icc (0 : ℝ) 2, solSecondDeriv 2 u t = 0 := fun t ht ↦ by
    have hdiff := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)
    have heqOn : Set.EqOn (solDeriv 2 u) (fun _ ↦ e₀) (Set.Icc 0 2) := fun s hs_m ↦ by
      rw [solDeriv_def]; simpa [u] using
        ((hasDerivAt_id s).smul_const e₀).hasDerivWithinAt.derivWithin (hdiff s hs_m)
    rw [solSecondDeriv_def]; exact ((hasDerivWithinAt_const t (Set.Icc 0 2) e₀).congr
      (fun _ hm ↦ heqOn hm) (heqOn ht)).derivWithin (hdiff t ht)
  refine ⟨hs, hη, hM, hsep.1, hsep.2, hu_sol, hr1, ?_, hr0_diff, ?_⟩
  · rw [hg.1, hg.2.1, hg.2.2, hu2_zero 0 (by norm_num), hu2_zero 1 (by norm_num),
      hu2_zero 2 (by norm_num), hr1]; simp only [f, sub_self, norm_zero, add_zero, mul_zero]
    linarith [show 0 ≤ tau 2 2 ^ 2 * ‖schemeL A (tau 2 2) (schemeR2 A u 2 2 1)‖ by positivity]
  · rw [hg.1, hg.2.1, hu2_zero 0 (by norm_num), hu2_zero 1 (by norm_num), hr0_diff]
    simp only [f, sub_self, norm_zero, add_zero, mul_zero]; norm_num

end Counterexample6

/-! ### 3. Result 2 (`(6.23)` ) -/

section Result2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

private lemma norm_sub_le_mul_of_hasDerivWithinAt' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g g' : ℝ → E} {T K : ℝ}
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (g' t) (Set.Icc 0 T) t)
    (hK : ∀ t ∈ Set.Icc 0 T, ‖g' t‖ ≤ K) {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ‖g s - g t‖ ≤ K * |s - t| := by
  have hseg : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
      ‖g b - g a‖ ≤ K * (b - a) := fun {a b} ha hb hab ↦
    norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx ↦ (hg x
      ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).mono fun _ hy ↦ ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩)
      (fun x hx ↦ hK x ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩) b (Set.right_mem_Icc.mpr hab)
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact hseg hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hseg ht hs hts

private lemma norm_solDeriv_sub_div_diff_le {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T K2 : ℝ}
    (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    (hK2 : ∀ t ∈ Set.Icc 0 T, ‖solSecondDeriv T u t‖ ≤ K2) (hK2_nn : 0 ≤ K2)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) :
    ‖solDeriv T u (gridPt T n k) -
        (tau T n)⁻¹ • (u (gridPt T n (k + 1)) - u (gridPt T n k))‖ ≤ K2 * tau T n := by
  have hτ := tau_pos hT hn; have hle := gridPt_mono T n (T_pos := hT.le) (Nat.le_succ k)
  have hsub : Set.Icc (gridPt T n k) (gridPt T n (k + 1)) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨(gridPt_mem_Icc hT hn hkn.le).1.trans ht.1, ht.2.trans (gridPt_mem_Icc hT hn hkn).2⟩
  have hu'_int : IntervalIntegrable (solDeriv T u) MeasureTheory.volume
      (gridPt T n k) (gridPt T n (k + 1)) :=
    ((hu.continuousOn_solDeriv hT).mono hsub).intervalIntegrable_of_Icc hle
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    ((hu.continuousOn_u hT).mono hsub) (fun t ht ↦ (hu.hasDerivWithinAt_solDeriv hT
      (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt (Icc_mem_nhds
        ((gridPt_mem_Icc hT hn hkn.le).1.trans_lt ht.1)
        (ht.2.trans_le (gridPt_mem_Icc hT hn hkn).2))) hu'_int).symm
  rw [show solDeriv T u (gridPt T n k) - (tau T n)⁻¹ • (u (gridPt T n (k + 1)) -
        u (gridPt T n k)) = (tau T n)⁻¹ • ∫ t in gridPt T n k..gridPt T n (k + 1),
      (solDeriv T u (gridPt T n k) - solDeriv T u t) by
    rw [hftc, intervalIntegral.integral_sub continuousOn_const.intervalIntegrable hu'_int,
      intervalIntegral.integral_const, gridPt_succ_sub, smul_sub, smul_smul,
      inv_mul_cancel₀ hτ.ne', one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
  have hint : ‖∫ t in gridPt T n k..gridPt T n (k + 1),
        (solDeriv T u (gridPt T n k) - solDeriv T u t)‖ ≤ (K2 * tau T n) * tau T n := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
      (by rw [gridPt_succ_sub, abs_of_pos hτ])
    rw [Set.uIoc_of_le hle] at ht
    refine (norm_sub_le_mul_of_hasDerivWithinAt'
      (fun x hx ↦ hu.hasDerivWithinAt_solSecondDeriv hT hx) hK2
      (gridPt_mem_Icc hT hn hkn.le) (hsub ⟨ht.1.le, ht.2⟩)).trans
      (mul_le_mul_of_nonneg_left ?_ hK2_nn)
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]; linarith [ht.2, gridPt_succ_sub T n k]
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hτ.le)).trans_eq (by field_simp [hτ.ne'])

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma schemeJ_step_le {T lam L : ℝ} {g : ℝ → H} (hT : 0 < T)
    (hg : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖g s - g t‖ ≤ L * |s - t| ^ lam)
    {n i j : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n)
    (hd : |gridPt T n i - gridPt T n j| = tau T n) :
    schemeJ T n g i (gridPt T n j) ≤ L * tau T n ^ lam := by
  rw [schemeJ_def]; exact (hg _ (gridPt_mem_Icc hT hn hi) _
    (gridPt_mem_Icc hT hn hj)).trans_eq (by rw [hd])

private lemma le_rpow_mul_rpow {x M lam : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) : x ≤ M ^ (1 - lam) * x ^ lam := by
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · rw [Real.zero_rpow hlam0.ne', mul_zero]
  · conv_lhs => rw [← Real.rpow_one x, ← sub_add_cancel 1 lam, Real.rpow_add hxp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0 hxM (sub_nonneg.mpr hlam1))
      (Real.rpow_nonneg hx0 _)

/-- **Result 2** (`(6.23)` ): if `f` and `u''` are `λ`-Hölder on `[0, T]` with
`0 < λ ≤ 1`, then `‖u'(t_k) - (v_{k+1} - v_k) / τ‖ ≤ C τ^λ` uniformly for all `n ≥ 1` and
`0 ≤ k < n`. -/
theorem result_two (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1)
    (hf_hold : ∃ Lf : ℝ, 0 ≤ Lf ∧
      ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖f s - f t‖ ≤ Lf * |s - t| ^ lam)
    (hu''_hold : ∃ Lu2 : ℝ, 0 ≤ Lu2 ∧ ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ‖solSecondDeriv T u s - solSecondDeriv T u t‖ ≤ Lu2 * |s - t| ^ lam) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {v : ℕ → H}, IsParallelScheme Aj η M f φ₀ φ₁ T n v →
      ∀ k : ℕ, k < n →
        ‖solDeriv T u (gridPt T n k) - (tau T n)⁻¹ • (v (k + 1) - v k)‖ ≤
          C * (tau T n) ^ lam := by
  obtain ⟨Lf, hLf, hf_h⟩ := hf_hold; obtain ⟨Lu2, hLu2, hu''_h⟩ := hu''_hold
  have ha_nn := hM.a_pos.le
  obtain ⟨K1, hK1_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn_solDeriv hT)
  obtain ⟨K2, hK2_bd⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn_solSecondDeriv hT)
  let K1' := max K1 0; let K2' := max K2 0; let Tpow := max 1 T ^ (1 - lam)
  have hK1_nn : 0 ≤ K1' := le_max_right _ _; have hK2_nn : 0 ≤ K2' := le_max_right _ _
  have hTpow_nn : 0 ≤ Tpow := by positivity
  have hK2' : ∀ t ∈ Set.Icc 0 T, ‖solSecondDeriv T u t‖ ≤ K2' :=
    fun t ht ↦ (hK2_bd t ht).trans (le_max_left _ _)
  have hu_hold : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ‖u s - u t‖ ≤ (K1' * Tpow) * |s - t| ^ lam := fun s hs_m t ht_m ↦
    (norm_sub_le_mul_of_hasDerivWithinAt' (fun x hx ↦ hu.hasDerivWithinAt_solDeriv hT hx)
        (fun x hx ↦ (hK1_bd x hx).trans (le_max_left _ _)) hs_m ht_m).trans
      ((mul_le_mul_of_nonneg_left (le_rpow_mul_rpow (abs_nonneg _) ((abs_sub_le_iff.mpr
        ⟨by linarith [hs_m.2, ht_m.1], by linarith [ht_m.2, hs_m.1]⟩).trans (le_max_right 1 T))
        hlam0 hlam1) hK1_nn).trans_eq (by ring))
  have hAu_hold : ∃ Lu : ℝ, 0 ≤ Lu ∧ ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ‖solApplySqrtA A u s - solApplySqrtA A u t‖ ≤ Lu * |s - t| ^ lam := by
    refine ⟨(Real.sqrt α)⁻¹ * (Lf + Lu2 + a * K1' * Tpow), by positivity, fun s hs_m t ht_m ↦ ?_⟩
    have hMu : ‖M (u s) - M (u t)‖ ≤ (a * K1' * Tpow) * |s - t| ^ lam :=
      (hM.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left (hu_hold s hs_m t ht_m)
        ha_nn).trans_eq (by ring))
    have hnorm_A : ‖solApplyA A u s - solApplyA A u t‖ ≤
        (Lf + Lu2 + a * K1' * Tpow) * |s - t| ^ lam := by
      rw [show solApplyA A u s - solApplyA A u t = (f s - f t) -
          (solSecondDeriv T u s - solSecondDeriv T u t) - (M (u s) - M (u t)) by
        rw [← hu.pde_eq hT hs_m, ← hu.pde_eq hT ht_m]; abel]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hMu)).trans ((add_le_add
        (add_le_add (hf_h s hs_m t ht_m) (hu''_h s hs_m t ht_m)) le_rfl).trans_eq (by ring))
    rw [solApplySqrtA_def, solApplySqrtA_def, sqrtApplyOrZero_eq_posDefInvSqrt_apply
        hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos (hu.mem_domain hs_m),
      sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos (hu.mem_domain ht_m), ← solApplyA_def, ← solApplyA_def, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (LinearPMap.norm_posDefInvSqrt_le
      hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos) hnorm_A (norm_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring))
  obtain ⟨C0, hC0_pos, hres22⟩ :=
    result_two_two hs hη hM hT hu hlam0 hlam1 ⟨Lf, hLf, hf_h⟩ hAu_hold
  let c1 := schemeC1 hs η; let c5 := schemeC5 hs η
  let c6 := schemeC6 hs η; let c7 := schemeC7 hs η
  obtain ⟨_, hc1_nn, hc4_nn⟩ := schemeC_nonneg' hs hη
  have hc5_nn : 0 ≤ c5 := by dsimp [c5]; rw [schemeC5_def]; exact add_nonneg hc4_nn hc1_nn
  have hc6_nn : 0 ≤ c6 := by dsimp [c6]; rw [schemeC6_def]; positivity
  have hc7_nn : 0 ≤ c7 := by dsimp [c7]; rw [schemeC7_def]; linarith
  let Bth : ℝ := T * ((c5 + 1) * Lu2 + a * c6 * K1' * Tpow + (c7 + 1) * Lf + 2 * Lu2 + a * C0) +
    Tpow * (c1 * ‖opApplyOrZero A φ₀‖ + c6 * (‖f 0‖ + ‖M φ₀‖))
  have hBth_nn : 0 ≤ Bth := by dsimp [Bth]; have := hT.le; have := hC0_pos.le; positivity
  refine ⟨max 1 (2 * (K2' * Tpow) + Bth), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {n} hn {v} hv k hkn ↦ ?_⟩
  have hτ := tau_pos hT hn
  have hτ_le_pow : tau T n ≤ Tpow * tau T n ^ lam :=
    le_rpow_mul_rpow hτ.le ((by rw [tau_def]; exact div_le_self hT.le (by exact_mod_cast hn) :
      tau T n ≤ T).trans (le_max_right _ _)) hlam0 hlam1
  obtain ⟨hv_init, hv_rec⟩ := isParallelScheme_iff.mp hv
  obtain ⟨hv0, hv1⟩ := isParallelSchemeInit_iff.mp hv_init
  have h_ftc_part : ‖solDeriv T u (gridPt T n k) - (tau T n)⁻¹ •
        (u (gridPt T n (k + 1)) - u (gridPt T n k))‖ ≤ (K2' * Tpow) * tau T n ^ lam :=
    (norm_solDeriv_sub_div_diff_le hT hu hK2' hK2_nn hn hkn).trans
      ((mul_le_mul_of_nonneg_left hτ_le_pow hK2_nn).trans_eq (by ring))
  have h_dz0 : ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ ≤
      (K2' * Tpow) * tau T n ^ lam := by
    have h0 := norm_solDeriv_sub_div_diff_le hT hu hK2' hK2_nn hn hn
    rw [gridPt_zero, Nat.zero_add, gridPt_def, Nat.cast_one, one_mul] at h0
    rw [show (tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0) =
        solDeriv T u 0 - (tau T n)⁻¹ • (u (tau T n) - u 0) by
      rw [gridError_def, gridError_def, gridPt_zero, gridPt_def, Nat.cast_one, one_mul, hv0, hv1,
        hu.apply_zero, ← hu.solDeriv_zero hT]
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]; abel]
    exact h0.trans ((mul_le_mul_of_nonneg_left hτ_le_pow hK2_nn).trans_eq (by ring))
  have h_dzk : ‖(tau T n)⁻¹ • (gridError T n u v (k + 1) - gridError T n u v k)‖ ≤
      (K2' * Tpow + Bth) * tau T n ^ lam := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact h_dz0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBth_nn)
        (Real.rpow_nonneg hτ.le _))
    · have hthm := theorem_six_one hs hη hM hT hu hv_rec hk1 hkn
      have hz0 : gridError T n u v 0 = 0 := by simp [gridError_def, hv0, hu.apply_zero]
      rw [show (Real.sqrt (tau T n * gridPt T n k))⁻¹ * ‖gridError T n u v 0‖ = 0 by
        rw [hz0, norm_zero, mul_zero], add_zero] at hthm
      have hsum_le : ∀ (B : ℝ) (g : ℕ → ℝ), 0 ≤ B → (∀ i ∈ Finset.Icc 1 k, g i ≤ tau T n * B) →
          ∑ i ∈ Finset.Icc 1 k, g i ≤ T * B := fun B g hB hg ↦ (Finset.sum_le_sum hg).trans (by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Nat.card_Icc,
          show k + 1 - 1 = k by omega, tau_def]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn.le)
          (by positivity)).trans_eq (mul_div_cancel₀ T
            (by exact_mod_cast (by omega : 0 < n).ne'))) hB)
      have hdp : ∀ {i}, 1 ≤ i → |gridPt T n i - gridPt T n (i - 1)| = tau T n := fun hi1 ↦ by
        rw [gridPt_sub_pred T n hi1, abs_of_pos hτ]
      have hS1 : tau T n * ∑ i ∈ Finset.Icc 1 k, (c5 * schemeJ T n (solSecondDeriv T u) i
            (gridPt T n (i - 1)) + schemeJ T n (solSecondDeriv T u) i (gridPt T n (i + 1)) +
            a * c6 * schemeJ T n u i (gridPt T n (i - 1))) ≤
          T * ((c5 + 1) * Lu2 + a * c6 * K1' * Tpow) * tau T n ^ lam := by
        rw [Finset.mul_sum]; refine (hsum_le (((c5 + 1) * Lu2 + a * c6 * K1' * Tpow) *
          tau T n ^ lam) _ (by positivity) fun i hi ↦ ?_).trans_eq (by ring)
        have hi1 := (Finset.mem_Icc.mp hi).1; have hik := (Finset.mem_Icc.mp hi).2
        have hdn : |gridPt T n i - gridPt T n (i + 1)| = tau T n := by
          rw [show gridPt T n i - gridPt T n (i + 1) = -(tau T n) by
            linarith [gridPt_succ_sub T n i], abs_neg, abs_of_pos hτ]
        exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
            (schemeJ_step_le hT hu''_h hn (by omega) (by omega) (hdp hi1)) hc5_nn)
            (schemeJ_step_le hT hu''_h hn (by omega) (by omega) hdn))
          (mul_le_mul_of_nonneg_left (schemeJ_step_le hT hu_hold hn (by omega) (by omega)
            (hdp hi1)) (mul_nonneg ha_nn hc6_nn))) hτ.le).trans_eq (by ring)
      have hS2 : tau T n * ∑ i ∈ Finset.Icc 1 k, (c7 * schemeJ T n f i (gridPt T n (i - 1)) +
            schemeJ T n f i (gridPt T n (i - 1))) ≤ T * ((c7 + 1) * Lf) * tau T n ^ lam := by
        rw [Finset.mul_sum]; refine (hsum_le (((c7 + 1) * Lf) * tau T n ^ lam) _
          (by positivity) fun i hi ↦ ?_).trans_eq (by ring)
        have hi1 := (Finset.mem_Icc.mp hi).1; have hik := (Finset.mem_Icc.mp hi).2
        rw [← add_one_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (schemeJ_step_le hT hf_h hn
          (by omega) (by omega) (hdp hi1)) (by linarith)) hτ.le).trans_eq (by ring)
      have hS3 : ∑ i ∈ Finset.Icc 1 k, ((∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
            schemeJ T n (solSecondDeriv T u) i t) + tau T n * a * ‖gridError T n u v i‖) ≤
          T * (2 * Lu2 + a * C0) * tau T n ^ lam := by
        refine (hsum_le ((2 * Lu2 + a * C0) * tau T n ^ lam) _ (by positivity) fun i hi ↦
          ?_).trans_eq (by ring)
        have hi1 := (Finset.mem_Icc.mp hi).1; have hik := (Finset.mem_Icc.mp hi).2
        have ha := gridPt_mono T n (T_pos := hT.le) (by omega : i - 1 ≤ i + 1)
        have hI : Set.Icc (gridPt T n (i - 1)) (gridPt T n (i + 1)) ⊆ Set.Icc 0 T := fun t ht ↦
          ⟨(gridPt_mem_Icc hT hn (by omega : i - 1 ≤ n)).1.trans ht.1,
            ht.2.trans (gridPt_mem_Icc hT hn (by omega : i + 1 ≤ n)).2⟩
        have hI_len : gridPt T n (i + 1) - gridPt T n (i - 1) = 2 * tau T n := by
          linarith [gridPt_succ_sub T n i, gridPt_sub_pred T n hi1]
        have hint : (∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
              schemeJ T n (solSecondDeriv T u) i t) ≤ 2 * tau T n * (Lu2 * tau T n ^ lam) := by
          refine (intervalIntegral.integral_mono_on ha (((continuousOn_const.sub
            ((hu.continuousOn_solSecondDeriv hT).mono hI)).norm.congr fun _ _ ↦ by
              rw [schemeJ_def]; rfl).intervalIntegrable_of_Icc ha)
            continuousOn_const.intervalIntegrable fun t ht ↦ ?_).trans_eq (by
              rw [intervalIntegral.integral_const, hI_len, smul_eq_mul])
          have hdist : |gridPt T n i - t| ≤ tau T n := abs_le.mpr
            ⟨by linarith [ht.2, gridPt_succ_sub T n i],
              by linarith [ht.1, gridPt_sub_pred T n hi1]⟩
          rw [schemeJ_def]; exact (hu''_h _ (gridPt_mem_Icc hT hn (by omega : i ≤ n)) _
            (hI ht)).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hdist hlam0.le) hLu2)
        have hz_i : ‖gridError T n u v i‖ ≤ C0 * tau T n ^ lam := by
          rw [gridError_def, norm_sub_rev]; exact hres22 hn hv i (by omega)
        exact (add_le_add hint (mul_le_mul_of_nonneg_left hz_i
          (mul_nonneg hτ.le ha_nn))).trans_eq (by ring)
      have hS4 : tau T n * (c1 * ‖opApplyOrZero A φ₀‖ + c6 * (‖f 0‖ + ‖M φ₀‖)) ≤
          Tpow * (c1 * ‖opApplyOrZero A φ₀‖ + c6 * (‖f 0‖ + ‖M φ₀‖)) * tau T n ^ lam :=
        (mul_le_mul_of_nonneg_right hτ_le_pow (by positivity)).trans_eq (by ring)
      have hTh_le : schemeThetaTilde hs η M a f φ₀ u v T n k ≤ Bth * tau T n ^ lam := by
        rw [schemeThetaTilde_def]
        exact (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4).trans_eq
          (by dsimp [Bth]; ring)
      exact hthm.trans ((add_le_add h_dz0 hTh_le).trans_eq (by ring))
  rw [show solDeriv T u (gridPt T n k) - (tau T n)⁻¹ • (v (k + 1) - v k) =
      (solDeriv T u (gridPt T n k) - (tau T n)⁻¹ • (u (gridPt T n (k + 1)) - u (gridPt T n k))) -
        (tau T n)⁻¹ • (gridError T n u v (k + 1) - gridError T n u v k) by
    simp only [gridError_def, smul_sub]; abel]
  exact (norm_sub_le _ _).trans (((add_le_add h_ftc_part h_dzk).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hτ.le _)))

end Result2

end Papers.arxiv_2202_12381
