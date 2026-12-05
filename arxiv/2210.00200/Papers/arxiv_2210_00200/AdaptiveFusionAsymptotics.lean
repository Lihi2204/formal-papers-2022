module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00200.DebiasedFusion

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4 (Part IB): Block-Diagonal Decoupling and Adaptive Fusion Asymptotics

This module continues `Papers.arxiv_2210_00200.DebiasedFusion` for Section 4 (`EFusion.tex`
lines 674–696; `Supp-EFusion.tex` lines 483–521) of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao,
*"Semiparametric Efficient Fusion of Individual Data and Summary Statistics"*
(`arXiv:2210.00200v7`):
1. **Exact Block-Diagonal Decoupling** on an arbitrary active set $W \subseteq J$.
2. **Unified Probability-Convergence Engine (`Supp-EFusion.tex` lines 483–521)**:
   `tendsto_measureReal_sqrt_n_adaptiveFusionEstimator_sub_subset` and
   `tendsto_measureReal_adaptiveEfficiencyBoundEst_sub_subset`.
3. **Concrete Numerical Witness**: `adaptiveFusion_concrete_witness`.

All results are proved under standard Lean axioms.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 4. Exact Block-Diagonal Decoupling on Arbitrary Active Set `W : Set J` -/
section BlockDiagonalDecoupling
variable {I J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private lemma posDef_restrictPrincipal_comb {W : Set J} {S_ββ S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hM : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    (ρ⁻¹ • restrictPrincipal W S₁ + restrictPrincipal W S_ββ).PosDef := by
  convert posDef_restrictPrincipal (A := W) hM using 1; ext j₁ j₂; rfl

omit [Fintype J] [DecidableEq J] in
private lemma isUnit_det_adaptiveDenominator_restrict {W : Set J} [Fintype ↥W] [DecidableEq ↥W]
    {a : J → ℝ} (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1) {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ}
    (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef) :
    IsUnit (adaptiveDenominator (fun x : ↥W ↦ a x.1) (restrictPrincipal W S_ββ_hat)
      (restrictPrincipal W S₁_hat) ρ).det :=
  isUnit_iff_ne_zero.mpr
    (posDef_adaptiveDenominator (fun x ↦ ha_unit x.1)
      (posDef_restrictPrincipal_comb hM)).det_pos.ne'

omit [Fintype J] in
private lemma adaptiveDenominator_eq_zero_of_notMem {W : Set J} {a : J → ℝ}
    (ha_out : ∀ j ∉ W, a j = 0) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ)
    {j k : J} (hjk : j ≠ k) (h : j ∉ W ∨ k ∉ W) :
    adaptiveDenominator a S_ββ_hat S₁_hat ρ j k = 0 := by
  rcases h with hj | hk <;>
    simp [adaptiveDenominator_apply, adaptiveHadamardFactor_apply_ne _ hjk, ha_out _ ‹_›]

private lemma adaptiveDenominator_inv_block_eq {W : Set J} [DecidablePred (· ∈ W)] [Fintype ↥W]
    [DecidableEq ↥W] {a : J → ℝ} (ha_out : ∀ j ∉ W, a j = 0) {S_ββ_hat S₁_hat : Matrix J J ℝ}
    {ρ : ℝ} (hDW_unit : IsUnit (adaptiveDenominator (fun x : ↥W ↦ a x.1)
      (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ).det)
    (hdiag_ne : ∀ j ∉ W, (ρ⁻¹ • S₁_hat + S_ββ_hat) j j ≠ 0) :
    (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ = Matrix.of fun j k ↦
      if hj : j ∈ W then
        if hk : k ∈ W then
          (adaptiveDenominator (fun x : ↥W ↦ a x.1)
            (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ)⁻¹ ⟨j, hj⟩ ⟨k, hk⟩
        else 0
      else if j = k then ((ρ⁻¹ • S₁_hat + S_ββ_hat) j j)⁻¹ else 0 := by
  let D := adaptiveDenominator a S_ββ_hat S₁_hat ρ
  let D_W := adaptiveDenominator (fun x : ↥W ↦ a x.1)
    (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ
  let M := ρ⁻¹ • S₁_hat + S_ββ_hat
  let Q : Matrix J J ℝ := Matrix.of fun j k ↦
    if hj : j ∈ W then if hk : k ∈ W then D_W⁻¹ ⟨j, hj⟩ ⟨k, hk⟩ else 0
    else if j = k then (M j j)⁻¹ else 0
  have hD_W_mul : D_W * D_W⁻¹ = 1 := Matrix.mul_nonsing_inv D_W hDW_unit
  have hD_restrict (j k : ↥W) : D j.1 k.1 = D_W j k := by
    by_cases hjk : j = k
    · subst hjk; simp [D, D_W, adaptiveDenominator_apply, restrictPrincipal_apply]
    · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
      simp [D, D_W, adaptiveDenominator_apply, adaptiveHadamardFactor_apply_ne _ hjk,
        adaptiveHadamardFactor_apply_ne _ hval, restrictPrincipal_apply]
  refine Matrix.inv_eq_right_inv ?_
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i ∈ W
  · have hsum_W : ∑ l : J, D i l * Q l k = ∑ l : ↥W, D i l.1 * Q l.1 k := by
      have hfilt : ∑ l : J, D i l * Q l k =
          ∑ l ∈ Finset.univ.filter (· ∈ W), D i l * Q l k := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
        have hl' : l ∉ W := by simpa using hl
        dsimp only [D]
        rw [adaptiveDenominator_eq_zero_of_notMem ha_out S_ββ_hat S₁_hat ρ
          (show i ≠ l from fun h ↦ hl' (h ▸ hi)) (Or.inr hl'), zero_mul]
      rw [hfilt, Finset.sum_subtype (Finset.univ.filter (· ∈ W)) (p := (· ∈ W)) (fun _ ↦ by simp)]
    change ∑ l : J, D i l * Q l k = _
    rw [hsum_W]
    by_cases hk : k ∈ W
    · simp_rw [show ∀ l : ↥W, D i l.1 * Q l.1 k = D_W ⟨i, hi⟩ l * D_W⁻¹ l ⟨k, hk⟩ from
        fun l ↦ by rw [hD_restrict ⟨i, hi⟩ l]; simp [Q, l.2, hk]]
      have hmul := congrFun (congrFun hD_W_mul ⟨i, hi⟩) ⟨k, hk⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul; rw [hmul]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, show (⟨i, hi⟩ : ↥W) ≠ ⟨k, hk⟩ from fun h ↦ hik (congrArg Subtype.val h)]
    · simp only [show i ≠ k from fun h ↦ hk (h ▸ hi), ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Q, l.2, hk]
  · rw [Finset.sum_eq_single i]
    · have hDii : D i i = M i i := by simp [D, M, adaptiveDenominator_apply]
      change D i i * Q i k = _
      rw [hDii]; by_cases hik : i = k
      · subst hik
        simp only [Q, hi, ↓reduceDIte, ↓reduceIte, Matrix.of_apply]
        exact mul_inv_cancel₀ (hdiag_ne i hi)
      · simp [Q, hi, hik]
    · intro l _ hli
      rw [adaptiveDenominator_eq_zero_of_notMem ha_out S_ββ_hat S₁_hat ρ
        (Ne.symm hli) (Or.inl hi), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

private lemma adaptiveFusionGainMatrix_eq_zero_of_notMem_unit {W : Set J} [Fintype ↥W]
    [DecidableEq ↥W] {a : J → ℝ} (ha_out : ∀ j ∉ W, a j = 0) (S_τβ_hat : Matrix I J ℝ)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ}
    (hDW_unit : IsUnit (adaptiveDenominator (fun x : ↥W ↦ a x.1)
      (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ).det)
    (hdiag_ne : ∀ j ∉ W, (ρ⁻¹ • S₁_hat + S_ββ_hat) j j ≠ 0) (i : I) {j : J} (hj : j ∉ W) :
    adaptiveFusionGainMatrix a S_τβ_hat S_ββ_hat S₁_hat ρ i j = 0 := by
  classical
  have hinv := adaptiveDenominator_inv_block_eq ha_out hDW_unit hdiag_ne
  rw [adaptiveFusionGainMatrix_eq_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l ∈ W
  · rw [hinv]; simp [hl, hj]
  · rw [mul_adaptiveWeightDiag_apply, ha_out l hl]; simp

private lemma adaptiveFusionGainMatrix_eq_restrict_unit {W : Set J} [Fintype ↥W]
    [DecidableEq ↥W] {a : J → ℝ} (ha_out : ∀ j ∉ W, a j = 0) (S_τβ_hat : Matrix I J ℝ)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ}
    (hDW_unit : IsUnit (adaptiveDenominator (fun x : ↥W ↦ a x.1)
      (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ).det)
    (hdiag_ne : ∀ j ∉ W, (ρ⁻¹ • S₁_hat + S_ββ_hat) j j ≠ 0) (i : I) {j : J} (hj : j ∈ W) :
    adaptiveFusionGainMatrix a S_τβ_hat S_ββ_hat S₁_hat ρ i j =
      adaptiveFusionGainMatrix (fun x : ↥W ↦ a x.1) (restrictCols W S_τβ_hat)
        (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ i ⟨j, hj⟩ := by
  classical
  have hinv := adaptiveDenominator_inv_block_eq ha_out hDW_unit hdiag_ne
  rw [adaptiveFusionGainMatrix_eq_mul, adaptiveFusionGainMatrix_eq_mul, Matrix.mul_apply,
    Matrix.mul_apply]
  have hsub : ∑ l : J, (S_τβ_hat * adaptiveWeightDiag a) i l *
        (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ l j =
      ∑ l ∈ Finset.univ.filter (· ∈ W), (S_τβ_hat * adaptiveWeightDiag a) i l *
        (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ l j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    have hl' : l ∉ W := by simpa using hl
    rw [hinv]; simp [hl', show l ≠ j from fun h ↦ hl' (h ▸ hj)]
  rw [hsub, Finset.sum_subtype (Finset.univ.filter (· ∈ W)) (p := (· ∈ W)) (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hSA : (S_τβ_hat * adaptiveWeightDiag a) i l.1 =
      (restrictCols W S_τβ_hat * adaptiveWeightDiag (fun x : ↥W ↦ a x.1)) i l := by
    rw [mul_adaptiveWeightDiag_apply, mul_adaptiveWeightDiag_apply, restrictCols_apply]
  rw [hSA, hinv]; simp [l.2, hj]

/-- Block-diagonal decoupling of `(adaptiveDenominator)⁻¹` on `W × W`. -/
theorem adaptiveDenominator_inv_mem_mem {W : Set J} [Fintype ↥W] [DecidableEq ↥W]
    {a : J → ℝ} (ha_out : ∀ j ∉ W, a j = 0) (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ} (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    {j k : J} (hj : j ∈ W) (hk : k ∈ W) :
    (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ j k =
      (adaptiveDenominator (fun x : ↥W ↦ a x.1) (restrictPrincipal W S_ββ_hat)
        (restrictPrincipal W S₁_hat) ρ)⁻¹ ⟨j, hj⟩ ⟨k, hk⟩ := by
  classical
  rw [adaptiveDenominator_inv_block_eq ha_out (isUnit_det_adaptiveDenominator_restrict ha_unit hM)
    (fun l _ ↦ (posDef_diag_pos hM l).ne')]; simp [hj, hk]

/-- Off-diagonal block `W × Wᶜ` of `(adaptiveDenominator)⁻¹` vanishes. -/
theorem adaptiveDenominator_inv_mem_notMem {W : Set J} {a : J → ℝ}
    (ha_out : ∀ j ∉ W, a j = 0) (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ} (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    {j k : J} (hj : j ∈ W) (hk : k ∉ W) :
    (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ j k = 0 := by
  classical
  let _ : Fintype ↥W := @Fintype.ofFinite ↥W Subtype.finite
  rw [adaptiveDenominator_inv_block_eq ha_out (isUnit_det_adaptiveDenominator_restrict ha_unit hM)
    (fun l _ ↦ (posDef_diag_pos hM l).ne')]; simp [hj, hk]

/-- Off-diagonal block `Wᶜ × W` of `(adaptiveDenominator)⁻¹` vanishes. -/
theorem adaptiveDenominator_inv_notMem_mem {W : Set J} {a : J → ℝ}
    (ha_out : ∀ j ∉ W, a j = 0) (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ} (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    {j k : J} (hj : j ∉ W) (hk : k ∈ W) :
    (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ j k = 0 := by
  classical
  let _ : Fintype ↥W := @Fintype.ofFinite ↥W Subtype.finite
  rw [adaptiveDenominator_inv_block_eq ha_out (isUnit_det_adaptiveDenominator_restrict ha_unit hM)
    (fun l _ ↦ (posDef_diag_pos hM l).ne')]; simp [hj, show j ≠ k from fun h ↦ hj (h ▸ hk)]

/-- Diagonal block `Wᶜ × Wᶜ` of `(adaptiveDenominator)⁻¹`. -/
theorem adaptiveDenominator_inv_notMem_notMem {W : Set J} {a : J → ℝ}
    (ha_out : ∀ j ∉ W, a j = 0) (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ} (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    {j k : J} (hj : j ∉ W) (_hk : k ∉ W) :
    (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ j k =
      if j = k then ((ρ⁻¹ • S₁_hat + S_ββ_hat) j j)⁻¹ else 0 := by
  classical
  let _ : Fintype ↥W := @Fintype.ofFinite ↥W Subtype.finite
  rw [adaptiveDenominator_inv_block_eq ha_out (isUnit_det_adaptiveDenominator_restrict ha_unit hM)
    (fun l _ ↦ (posDef_diag_pos hM l).ne')]; simp [hj]

/-- Columns of `adaptiveFusionGainMatrix` outside `W` vanish when `a` vanishes outside `W`. -/
theorem adaptiveFusionGainMatrix_eq_zero_of_notMem {W : Set J} {a : J → ℝ}
    (ha_out : ∀ j ∉ W, a j = 0) (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (S_τβ_hat : Matrix I J ℝ)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ} (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    (i : I) {j : J} (hj : j ∉ W) :
    adaptiveFusionGainMatrix a S_τβ_hat S_ββ_hat S₁_hat ρ i j = 0 := by
  classical
  let _ : Fintype ↥W := @Fintype.ofFinite ↥W Subtype.finite
  exact adaptiveFusionGainMatrix_eq_zero_of_notMem_unit ha_out S_τβ_hat
    (isUnit_det_adaptiveDenominator_restrict ha_unit hM) (fun l _ ↦ (posDef_diag_pos hM l).ne') i hj

/-- Columns of `adaptiveFusionGainMatrix` inside `W` coincide with the `W`-restricted gain matrix
when `a` vanishes outside `W`. -/
theorem adaptiveFusionGainMatrix_eq_restrict {W : Set J} [Fintype ↥W] [DecidableEq ↥W]
    {a : J → ℝ} (ha_out : ∀ j ∉ W, a j = 0) (ha_unit : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (S_τβ_hat : Matrix I J ℝ) {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ}
    (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef) (i : I) {j : J} (hj : j ∈ W) :
    adaptiveFusionGainMatrix a S_τβ_hat S_ββ_hat S₁_hat ρ i j =
      adaptiveFusionGainMatrix (fun x : ↥W ↦ a x.1) (restrictCols W S_τβ_hat)
        (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ i ⟨j, hj⟩ :=
  adaptiveFusionGainMatrix_eq_restrict_unit ha_out S_τβ_hat
    (isUnit_det_adaptiveDenominator_restrict ha_unit hM) (fun l _ ↦ (posDef_diag_pos hM l).ne') i hj

private lemma adaptiveFusionEstimator_eq_of_eq_zero_outside_unit {W : Set J} [Fintype ↥W]
    [DecidableEq ↥W] {lam α ρ : ℝ} (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ J) (S_τβ_hat : Matrix I J ℝ)
    {S_ββ_hat S₁_hat : Matrix J J ℝ}
    (ha_out : ∀ j ∉ W, adaptiveWeight lam α β_int β_tilde j = 0)
    (hDW_unit : IsUnit (adaptiveDenominator (fun x : ↥W ↦ adaptiveWeight lam α β_int β_tilde x.1)
      (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ).det)
    (hdiag_ne : ∀ j ∉ W, (ρ⁻¹ • S₁_hat + S_ββ_hat) j j ≠ 0) :
    adaptiveFusionEstimator lam α τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      τ_int - (adaptiveFusionGainMatrix (fun x : ↥W ↦ adaptiveWeight lam α β_int β_tilde x.1)
        (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
        (restrictPrincipal W S₁_hat) ρ).toEuclideanLin (restrictSubvector W (β_int - β_tilde)) := by
  classical
  ext i; rw [adaptiveFusionEstimator_apply, PiLp.sub_apply]; congr 1
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, restrictSubvector_apply,
    PiLp.sub_apply]
  have hfilt : ∑ j : J, adaptiveFusionGainMatrix (adaptiveWeight lam α β_int β_tilde)
        S_τβ_hat S_ββ_hat S₁_hat ρ i j * (β_int.ofLp j - β_tilde.ofLp j) =
      ∑ j ∈ Finset.univ.filter (· ∈ W),
        adaptiveFusionGainMatrix (adaptiveWeight lam α β_int β_tilde)
          S_τβ_hat S_ββ_hat S₁_hat ρ i j * (β_int.ofLp j - β_tilde.ofLp j) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [adaptiveFusionGainMatrix_eq_zero_of_notMem_unit ha_out S_τβ_hat hDW_unit hdiag_ne i
      (by simpa using hj), zero_mul]
  rw [hfilt, Finset.sum_subtype (Finset.univ.filter (· ∈ W)) (p := (· ∈ W)) (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adaptiveFusionGainMatrix_eq_restrict_unit ha_out S_τβ_hat hDW_unit hdiag_ne i j.2]

private lemma adaptiveFusionEstimator_sub_subset_unit {W : Set J} [Fintype ↥W] [DecidableEq ↥W]
    {lam α ρ : ℝ} (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
    (S_τβ_hat : Matrix I J ℝ) {S_ββ_hat S₁_hat : Matrix J J ℝ}
    (ha_out : ∀ j ∉ W, adaptiveWeight lam α β_int β_tilde j = 0)
    (hDW_unit : IsUnit (adaptiveDenominator (fun x : ↥W ↦ adaptiveWeight lam α β_int β_tilde x.1)
      (restrictPrincipal W S_ββ_hat) (restrictPrincipal W S₁_hat) ρ).det)
    (hdiag_ne : ∀ j ∉ W, (ρ⁻¹ • S₁_hat + S_ββ_hat) j j ≠ 0) :
    adaptiveFusionEstimator lam α τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ -
        subsetEfficientEstimator W τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      - ((adaptiveFusionGainMatrix (fun x : ↥W ↦ adaptiveWeight lam α β_int β_tilde x.1)
            (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
            (restrictPrincipal W S₁_hat) ρ -
          fusionGainMatrix (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
            (restrictPrincipal W S₁_hat) ρ).toEuclideanLin
        (restrictSubvector W (β_int - β_tilde))) := by
  have hF : (inferInstance : Fintype ↥W) = @Fintype.ofFinite ↥W Subtype.finite :=
    Subsingleton.elim _ _
  have hD : (inferInstance : DecidableEq ↥W) = Classical.typeDecidableEq ↥W :=
    Subsingleton.elim _ _
  have hsub_eq : subsetEfficientEstimator W τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      dataFusedEfficientEstimator τ_int (restrictSubvector W β_int) (restrictSubvector W β_tilde)
        (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
          (restrictPrincipal W S₁_hat) ρ := by
    rw [subsetEfficientEstimator_def]; cases hF; cases hD; rfl
  rw [adaptiveFusionEstimator_eq_of_eq_zero_outside_unit τ_int β_int β_tilde S_τβ_hat ha_out
    hDW_unit hdiag_ne, hsub_eq, dataFusedEfficientEstimator_def]
  ext i
  simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, restrictSubvector_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Exact estimator decoupling on `W : Set J`**: when `adaptiveWeight` vanishes outside `W`,
`0 ≤ lam`, and `(ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef`, `adaptiveFusionEstimator` depends only on
the `W`-restricted vectors and matrices. -/
theorem adaptiveFusionEstimator_eq_of_eq_zero_outside {W : Set J} [Fintype ↥W] [DecidableEq ↥W]
    {lam α ρ : ℝ} (hlam : 0 ≤ lam) (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ J) (S_τβ_hat : Matrix I J ℝ)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    (ha_out : ∀ j ∉ W, adaptiveWeight lam α β_int β_tilde j = 0) :
    adaptiveFusionEstimator lam α τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      τ_int - (adaptiveFusionGainMatrix (fun x : ↥W ↦ adaptiveWeight lam α β_int β_tilde x.1)
        (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
        (restrictPrincipal W S₁_hat) ρ).toEuclideanLin (restrictSubvector W (β_int - β_tilde)) :=
  adaptiveFusionEstimator_eq_of_eq_zero_outside_unit τ_int β_int β_tilde S_τβ_hat ha_out
    (isUnit_det_adaptiveDenominator_restrict
      (fun j ↦ ⟨adaptiveWeight_nonneg _ _ _ _ j, adaptiveWeight_le_one hlam _ _ _ j⟩) hM)
    (fun l _ ↦ (posDef_diag_pos hM l).ne')

/-- Exact difference between `adaptiveFusionEstimator` and `subsetEfficientEstimator W` when
`adaptiveWeight` vanishes outside `W`, `0 ≤ lam`, and `(ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef`. -/
theorem adaptiveFusionEstimator_sub_subsetEfficientEstimator_of_eq_zero_outside
    {W : Set J} [Fintype ↥W] [DecidableEq ↥W] {lam α ρ : ℝ} (hlam : 0 ≤ lam)
    (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
    (S_τβ_hat : Matrix I J ℝ) {S_ββ_hat S₁_hat : Matrix J J ℝ}
    (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    (ha_out : ∀ j ∉ W, adaptiveWeight lam α β_int β_tilde j = 0) :
    adaptiveFusionEstimator lam α τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ -
        subsetEfficientEstimator W τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      - ((adaptiveFusionGainMatrix (fun x : ↥W ↦ adaptiveWeight lam α β_int β_tilde x.1)
            (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
            (restrictPrincipal W S₁_hat) ρ -
          fusionGainMatrix (restrictCols W S_τβ_hat) (restrictPrincipal W S_ββ_hat)
            (restrictPrincipal W S₁_hat) ρ).toEuclideanLin
        (restrictSubvector W (β_int - β_tilde))) :=
  adaptiveFusionEstimator_sub_subset_unit τ_int β_int β_tilde S_τβ_hat ha_out
    (isUnit_det_adaptiveDenominator_restrict
      (fun j ↦ ⟨adaptiveWeight_nonneg _ _ _ _ j, adaptiveWeight_le_one hlam _ _ _ j⟩) hM)
    (fun l _ ↦ (posDef_diag_pos hM l).ne')

private lemma adaptiveDenominator_eq_of_eq_one {K : Type*} [DecidableEq K] {a : K → ℝ}
    (ha : ∀ k, a k = 1) (S_ββ S₁ : Matrix K K ℝ) (ρ : ℝ) :
    adaptiveDenominator a S_ββ S₁ ρ = ρ⁻¹ • S₁ + S_ββ := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [adaptiveDenominator_apply]
  · simp [adaptiveDenominator_apply, adaptiveHadamardFactor_apply_ne _ hjk, ha j, ha k]

private lemma adaptiveWeightDiag_eq_one {K : Type*} [DecidableEq K] {a : K → ℝ}
    (ha : ∀ k, a k = 1) : adaptiveWeightDiag a = 1 := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [ha j]
  · simp [hjk]

/-- When `a` is the indicator of `W`, `adaptiveFusionGainMatrix` restricted to `W` equals
`fusionGainMatrix` on `W`. -/
theorem adaptiveFusionGainMatrix_eq_fusionGainMatrix_of_indicator {W : Set J} [Fintype ↥W]
    [DecidableEq ↥W] {a : J → ℝ} (ha_in : ∀ j ∈ W, a j = 1) (ha_out : ∀ j ∉ W, a j = 0)
    (S_τβ : Matrix I J ℝ) {S_ββ S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hM : (ρ⁻¹ • S₁ + S_ββ).PosDef) (i : I) {j : J} (hj : j ∈ W) :
    adaptiveFusionGainMatrix a S_τβ S_ββ S₁ ρ i j =
      fusionGainMatrix (restrictCols W S_τβ) (restrictPrincipal W S_ββ)
        (restrictPrincipal W S₁) ρ i ⟨j, hj⟩ := by
  have ha_unit (k : J) : 0 ≤ a k ∧ a k ≤ 1 := by
    by_cases hk : k ∈ W
    · rw [ha_in k hk]; exact ⟨zero_le_one, le_rfl⟩
    · rw [ha_out k hk]; exact ⟨le_rfl, zero_le_one⟩
  have hmat : adaptiveFusionGainMatrix (fun x : ↥W ↦ a x.1) (restrictCols W S_τβ)
        (restrictPrincipal W S_ββ) (restrictPrincipal W S₁) ρ =
      fusionGainMatrix (restrictCols W S_τβ) (restrictPrincipal W S_ββ)
        (restrictPrincipal W S₁) ρ := by
    rw [adaptiveFusionGainMatrix_eq_mul, adaptiveWeightDiag_eq_one (fun x : ↥W ↦ ha_in x.1 x.2),
      Matrix.mul_one, adaptiveDenominator_eq_of_eq_one (fun x : ↥W ↦ ha_in x.1 x.2),
      fusionGainMatrix_def]
  rw [adaptiveFusionGainMatrix_eq_restrict ha_out ha_unit S_τβ hM i hj, hmat]

private lemma adaptiveEfficiencyBoundMatrix_eq_subset_of_indicator {W : Set J}
    {a : J → ℝ} (ha_in : ∀ j ∈ W, a j = 1) (ha_out : ∀ j ∉ W, a j = 0)
    (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ) {S_ββ S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hM : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    S_ττ - S_τβ * adaptiveWeightDiag a * (adaptiveDenominator a S_ββ S₁ ρ)⁻¹ *
        adaptiveWeightDiag a * S_τβᵀ =
      subsetEfficiencyBound W S_ττ S_τβ S_ββ S₁ ρ := by
  classical
  let _ : Fintype ↥W := @Fintype.ofFinite ↥W Subtype.finite
  let _ : DecidableEq ↥W := Classical.typeDecidableEq ↥W
  ext i₁ i₂
  rw [subsetEfficiencyBound_def, dataFusedEfficiencyBound_apply, Matrix.sub_apply]; congr 1
  change ((adaptiveFusionGainMatrix a S_τβ S_ββ S₁ ρ) * adaptiveWeightDiag a * S_τβᵀ) i₁ i₂ =
    (fusionGainMatrix (restrictCols W S_τβ) (restrictPrincipal W S_ββ)
      (restrictPrincipal W S₁) ρ * (restrictCols W S_τβ)ᵀ) i₁ i₂
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [mul_adaptiveWeightDiag_apply]
  have hfilt : ∑ k : J, adaptiveFusionGainMatrix a S_τβ S_ββ S₁ ρ i₁ k * (a k) ^ 2 * S_τβᵀ k i₂ =
      ∑ k ∈ Finset.univ.filter (· ∈ W),
        adaptiveFusionGainMatrix a S_τβ S_ββ S₁ ρ i₁ k * (a k) ^ 2 * S_τβᵀ k i₂ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp [ha_out k (by simpa using hk)]
  rw [hfilt, Finset.sum_subtype (Finset.univ.filter (· ∈ W)) (p := (· ∈ W)) (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adaptiveFusionGainMatrix_eq_fusionGainMatrix_of_indicator ha_in ha_out S_τβ hM i₁ k.2,
    ha_in k.1 k.2]
  simp [Matrix.transpose_apply, restrictCols_apply]

/-- When `adaptiveWeight` equals the indicator of `W`, `adaptiveEfficiencyBoundEst` equals
`subsetEfficiencyBound W`. -/
theorem adaptiveEfficiencyBoundEst_eq_subsetEfficiencyBound_of_indicator {W : Set J}
    {lam α ρ : ℝ} (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J ℝ)
    {S_ββ_hat S₁_hat : Matrix J J ℝ} (β_int β_tilde : EuclideanSpace ℝ J)
    (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef)
    (ha_in : ∀ j ∈ W, adaptiveWeight lam α β_int β_tilde j = 1)
    (ha_out : ∀ j ∉ W, adaptiveWeight lam α β_int β_tilde j = 0) :
    adaptiveEfficiencyBoundEst lam α S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ β_int β_tilde =
      subsetEfficiencyBound W S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ :=
  adaptiveEfficiencyBoundMatrix_eq_subset_of_indicator ha_in ha_out S_ττ_hat S_τβ_hat hM
end BlockDiagonalDecoupling

/-! ### 5. Unified Convergence-in-Probability Engine on Arbitrary Active Set `W : Set J` -/
section ConvergenceEngine
variable {I J : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]

private abbrev AdapTuple (K : Type*) :=
  ℝ × (K → ℝ) × (K → ℝ) × (K → ℝ) × Matrix K K ℝ × Matrix K K ℝ

private lemma continuous_adapSum {K : Type*} (ρ : ℝ) :
    Continuous (fun q : AdapTuple K ↦ ρ⁻¹ • q.2.2.2.2.2 + q.2.2.2.2.1) :=
  ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    continuous_snd)))).const_smul ρ⁻¹).add
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))))

private lemma continuous_adapDenom {K : Type*} [DecidableEq K] (ρ : ℝ) :
    Continuous (fun q : AdapTuple K ↦ adaptiveDenominator q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ) :=
  continuous_hadamardProd.comp
    ((continuous_adaptiveHadamardFactor.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_adapSum ρ))

private lemma continuous_adapRow1 {K : Type*} :
    Continuous (fun q : AdapTuple K ↦ Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k) :=
  continuous_matrix fun _ k ↦
    (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

private lemma continuous_adapRow2T {K : Type*} :
    Continuous (fun q : AdapTuple K ↦ (Matrix.of fun (_ : Unit) k ↦ q.2.2.2.1 k)ᵀ) :=
  continuous_matrix fun k _ ↦ (continuous_apply k).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma continuous_adapWeightDiag {K : Type*} [DecidableEq K] :
    Continuous (fun q : AdapTuple K ↦ adaptiveWeightDiag q.2.1) :=
  continuous_adaptiveWeightDiag.comp (continuous_fst.comp continuous_snd)

private lemma matrix_mul_row_eq {K L : Type*} [Fintype K] (A : Matrix I K ℝ)
    (B : Matrix K L ℝ) (i : I) (l : L) :
    ((Matrix.of fun (_ : Unit) k ↦ A i k) * B) () l = (A * B) i l := by
  simp only [Matrix.mul_apply, Matrix.of_apply]

private lemma adaptiveFusionGainMatrix_row_eq {K : Type*} [Fintype K] [DecidableEq K]
    (a : K → ℝ) (S_τβ : Matrix I K ℝ) (S_ββ S₁ : Matrix K K ℝ) (ρ : ℝ) (i : I) (j : K) :
    adaptiveFusionGainMatrix a (Matrix.of fun (_ : Unit) k ↦ S_τβ i k) S_ββ S₁ ρ () j =
      adaptiveFusionGainMatrix a S_τβ S_ββ S₁ ρ i j := by
  rw [adaptiveFusionGainMatrix_eq_mul, adaptiveFusionGainMatrix_eq_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, matrix_mul_row_eq]

private lemma fusionGainMatrix_row_eq {K : Type*} [Fintype K] [DecidableEq K]
    (S_τβ : Matrix I K ℝ) (S_ββ S₁ : Matrix K K ℝ) (ρ : ℝ) (i : I) (j : K) :
    fusionGainMatrix (Matrix.of fun (_ : Unit) k ↦ S_τβ i k) S_ββ S₁ ρ () j =
      fusionGainMatrix S_τβ S_ββ S₁ ρ i j := by
  rw [fusionGainMatrix_def, fusionGainMatrix_def, matrix_mul_row_eq]

private lemma continuousAt_matrix_inv_comp {X K : Type*} [TopologicalSpace X] [Fintype K]
    [DecidableEq K] {f : X → Matrix K K ℝ} {x : X}
    (hf : ContinuousAt f x) (hPos : (f x).PosDef) :
    ContinuousAt (fun y ↦ (f y)⁻¹) x :=
  (continuousAt_matrix_inv_of_posDef hPos).comp hf

private lemma continuousAt_matrix_entry {X m n : Type*} [TopologicalSpace X]
    {A : X → Matrix m n ℝ} {x : X} (hA : ContinuousAt A x) (i : m) (j : n) :
    ContinuousAt (fun y ↦ A y i j) x :=
  (continuous_apply_apply i j).continuousAt.comp hA

private lemma continuousAt_adapGain_entry {K : Type*} [Fintype K] [DecidableEq K]
    {ρ s₀ : ℝ} {a₀ r₁₀ r₂₀ : K → ℝ} {S_ββ S₁ : Matrix K K ℝ}
    (hD_pos : (adaptiveDenominator a₀ S_ββ S₁ ρ).PosDef) (j : K) :
    ContinuousAt (fun q : AdapTuple K ↦
      adaptiveFusionGainMatrix q.2.1 (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k)
        q.2.2.2.2.1 q.2.2.2.2.2 ρ () j) (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁) := by
  have h : (fun q : AdapTuple K ↦
      adaptiveFusionGainMatrix q.2.1 (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k)
        q.2.2.2.2.1 q.2.2.2.2.2 ρ () j) =
      fun q ↦ ((Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k) * adaptiveWeightDiag q.2.1 *
        (adaptiveDenominator q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ)⁻¹) () j := by
    ext q; rw [adaptiveFusionGainMatrix_eq_mul]
  rw [h]
  have hinv := continuousAt_matrix_inv_comp
    (x := (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁)) (continuous_adapDenom ρ).continuousAt hD_pos
  have hM := continuousAt_matrix_mul
    (continuousAt_matrix_mul continuous_adapRow1.continuousAt
      continuous_adapWeightDiag.continuousAt) hinv
  exact continuousAt_matrix_entry hM () j

private lemma continuousAt_fusionGain_entry {K : Type*} [Fintype K] [DecidableEq K]
    {ρ s₀ : ℝ} {a₀ r₁₀ r₂₀ : K → ℝ} {S_ββ S₁ : Matrix K K ℝ}
    (hM_pos : (ρ⁻¹ • S₁ + S_ββ).PosDef) (j : K) :
    ContinuousAt (fun q : AdapTuple K ↦
      fusionGainMatrix (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k)
        q.2.2.2.2.1 q.2.2.2.2.2 ρ () j) (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁) := by
  have h : (fun q : AdapTuple K ↦
      fusionGainMatrix (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k)
        q.2.2.2.2.1 q.2.2.2.2.2 ρ () j) =
      fun q ↦ ((Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k) *
        (ρ⁻¹ • q.2.2.2.2.2 + q.2.2.2.2.1)⁻¹) () j := by
    ext q; rw [fusionGainMatrix_def]
  rw [h]
  have hinv := continuousAt_matrix_inv_comp
    (x := (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁)) (continuous_adapSum ρ).continuousAt hM_pos
  have hM := continuousAt_matrix_mul continuous_adapRow1.continuousAt hinv
  exact continuousAt_matrix_entry hM () j

private lemma continuousAt_adapBound_entry {K : Type*} [Fintype K] [DecidableEq K]
    {ρ s₀ : ℝ} {a₀ r₁₀ r₂₀ : K → ℝ} {S_ββ S₁ : Matrix K K ℝ}
    (hD_pos : (adaptiveDenominator a₀ S_ββ S₁ ρ).PosDef) :
    ContinuousAt (fun q : AdapTuple K ↦
      q.1 - ((Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k) * adaptiveWeightDiag q.2.1 *
        (adaptiveDenominator q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ)⁻¹ *
        adaptiveWeightDiag q.2.1 *
        (Matrix.of fun (_ : Unit) k ↦ q.2.2.2.1 k)ᵀ) () ()) (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁) := by
  have hinv := continuousAt_matrix_inv_comp
    (x := (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁)) (continuous_adapDenom ρ).continuousAt hD_pos
  have h1 := continuousAt_matrix_mul
    (continuous_adapRow1 (K := K)).continuousAt
    (continuous_adapWeightDiag (K := K)).continuousAt (x := (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁))
  have h2 := continuousAt_matrix_mul h1 hinv
  have h3 := continuousAt_matrix_mul h2 continuous_adapWeightDiag.continuousAt
  have h4 := continuousAt_matrix_mul h3 continuous_adapRow2T.continuousAt
  exact continuous_fst.continuousAt.sub (continuousAt_matrix_entry h4 () ())

private lemma tendsto_measureReal_of_continuousAt_pi {κ : Type*} [Finite κ]
    {g : (κ → ℝ) → ℝ} {x₀ : κ → ℝ} (hg : ContinuousAt g x₀) {X : (n : ℕ) → Ω n → κ → ℝ}
    (hX : ∀ k : κ, ∀ δ > 0, Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |X n ω k - x₀ k|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |g (X n ω) - g x₀|}) atTop (𝓝 0) := by
  cases nonempty_fintype κ
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hsum : Tendsto (fun n ↦ ∑ k : κ, (ℙn n).real {ω | δ ≤ |X n ω k - x₀ k|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset κ) fun k _ ↦ hX k δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  calc (ℙn n).real {ω | ε ≤ |g (X n ω) - g x₀|}
      ≤ (ℙn n).real (⋃ k : κ, {ω | δ ≤ |X n ω k - x₀ k|}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [mem_ofPred_eq, Set.mem_iUnion] at hω ⊢; by_contra! hlt
        have hdist : dist (X n ω) x₀ < δ :=
          (dist_pi_lt_iff hδ).mpr fun k ↦ by simpa [Real.dist_eq] using hlt k
        linarith [show |g (X n ω) - g x₀| < ε by simpa [Real.dist_eq] using hcont hdist]
    _ ≤ ∑ k : κ, (ℙn n).real {ω | δ ≤ |X n ω k - x₀ k|} := measureReal_iUnion_fintype_le _

private lemma tendsto_measureReal_of_continuousAt_adapTuple {K : Type*} [Finite K]
    {g : AdapTuple K → ℝ} {s₀ : ℝ} {a₀ r₁₀ r₂₀ : K → ℝ} {S_ββ S₁ : Matrix K K ℝ}
    (hg : ContinuousAt g (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁))
    {s_hat : (n : ℕ) → Ω n → ℝ} {a_hat r₁_hat r₂_hat : (n : ℕ) → Ω n → K → ℝ}
    {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix K K ℝ}
    (hs : ∀ δ > 0, Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |s_hat n ω - s₀|}) atTop (𝓝 0))
    (ha : ∀ k, ∀ δ > 0, Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |a_hat n ω k - a₀ k|}) atTop (𝓝 0))
    (hr₁ : ∀ k, ∀ δ > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |r₁_hat n ω k - r₁₀ k|}) atTop (𝓝 0))
    (hr₂ : ∀ k, ∀ δ > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |r₂_hat n ω k - r₂₀ k|}) atTop (𝓝 0))
    (hS_ββ : ∀ k₁ k₂, ∀ δ > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |S_ββ_hat n ω k₁ k₂ - S_ββ k₁ k₂|}) atTop (𝓝 0))
    (hS₁ : ∀ k₁ k₂, ∀ δ > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |S₁_hat n ω k₁ k₂ - S₁ k₁ k₂|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |g (s_hat n ω, a_hat n ω, r₁_hat n ω, r₂_hat n ω, S_ββ_hat n ω, S₁_hat n ω) -
        g (s₀, a₀, r₁₀, r₂₀, S_ββ, S₁)|}) atTop (𝓝 0) := by
  let κ := Unit ⊕ K ⊕ K ⊕ K ⊕ (K × K) ⊕ (K × K)
  let embed (x : κ → ℝ) : AdapTuple K :=
    (x (Sum.inl ()), fun k ↦ x (Sum.inr (Sum.inl k)),
      fun k ↦ x (Sum.inr (Sum.inr (Sum.inl k))),
      fun k ↦ x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))),
      fun k₁ k₂ ↦ x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k₁, k₂)))))),
      fun k₁ k₂ ↦ x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k₁, k₂)))))))
  let x₀ : κ → ℝ := fun c ↦ match c with
    | Sum.inl () => s₀
    | Sum.inr (Sum.inl k) => a₀ k
    | Sum.inr (Sum.inr (Sum.inl k)) => r₁₀ k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => r₂₀ k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => S_ββ p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) => S₁ p.1 p.2
  let X (n : ℕ) (ω : Ω n) : κ → ℝ := fun c ↦ match c with
    | Sum.inl () => s_hat n ω
    | Sum.inr (Sum.inl k) => a_hat n ω k
    | Sum.inr (Sum.inr (Sum.inl k)) => r₁_hat n ω k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => r₂_hat n ω k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => S_ββ_hat n ω p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) => S₁_hat n ω p.1 p.2
  have hembed : Continuous embed :=
    (continuous_apply (Sum.inl ())).prodMk
      ((continuous_pi fun k ↦ continuous_apply (Sum.inr (Sum.inl k))).prodMk
        ((continuous_pi fun k ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inl k)))).prodMk
          ((continuous_pi fun k ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).prodMk
            ((continuous_matrix fun k₁ k₂ ↦
                continuous_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k₁, k₂))))))).prodMk
              (continuous_matrix fun k₁ k₂ ↦
                continuous_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k₁, k₂)))))))))))
  have hX_prob (c : κ) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |X n ω c - x₀ c|}) atTop (𝓝 0) := by
    rcases c with ⟨⟩ | (k | (k | (k | (⟨k₁, k₂⟩ | ⟨k₁, k₂⟩))))
    · exact hs δ hδ
    · exact ha k δ hδ
    · exact hr₁ k δ hδ
    · exact hr₂ k δ hδ
    · exact hS_ββ k₁ k₂ δ hδ
    · exact hS₁ k₁ k₂ δ hδ
  exact (tendsto_measureReal_of_continuousAt_pi (hg.comp_of_eq hembed.continuousAt rfl)
    hX_prob hε).congr fun _ ↦ rfl

omit [∀ n, IsProbabilityMeasure (ℙn n)] in
private lemma tendsto_measureReal_const_zero (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n ↦ (ℙn n).real {_ω : Ω n | δ ≤ |(0 : ℝ) - 0|}) atTop (𝓝 0) := by
  have heq (n : ℕ) : {_ω : Ω n | δ ≤ |(0 : ℝ) - 0|} = ∅ := by
    ext _ω; simp only [sub_zero, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hδ
  simp only [heq, measureReal_empty, tendsto_const_nhds]

private lemma tendsto_measureReal_adaptiveWeight_indicator {W : Set J} [DecidablePred (· ∈ W)]
    {lam : ℕ → ℝ} {α : ℝ} {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    (ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0))
    (ha_out : ∀ j ∉ W, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0))
    (k : J) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤
      |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) k -
        if k ∈ W then (1 : ℝ) else 0|}) atTop (𝓝 0) := by
  by_cases hk : k ∈ W
  · simpa [hk] using ha_in k hk δ hδ
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (ha_out k hk)
    simp only [hk, ↓reduceIte, sub_zero, mem_ofPred_eq] at hω ⊢
    intro h0; rw [h0, abs_zero] at hω; linarith

/-- Squared adaptive weight consistency $\hat{a}_j^2 \xrightarrow{P} 1$ under $\sqrt{n}$-tightness
of $|\tilde{\beta}_j - \hat{\beta}_{\mathrm{e}, j}^{\mathrm{I}}|$ and
$\lambda n^{-\alpha/2} \to 0$. -/
theorem tendsto_measureReal_adaptiveWeightSq_one_of_root_n {lam : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_rate : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-α / 2)) atTop (𝓝 0))
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {j : J}
    (h_tight : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (ℙn n).real {ω | M ≤ √(n : ℝ) * |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j|} < δ) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeightSq (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0) := by
  intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨M, hM, hM_ev⟩ := h_tight δ hδ
  have hprod_ev : ∀ᶠ n in atTop, M ^ α * (lam n * (n : ℝ) ^ (-α / 2)) < ε :=
    (by simpa using hlam_rate.const_mul (M ^ α) :
      Tendsto (fun n ↦ M ^ α * (lam n * (n : ℝ) ^ (-α / 2))) atTop (𝓝 0)).eventually
      (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hM_ev.and hprod_ev).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hprob, hrate⟩, hn1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsub : {ω | ε ≤ |adaptiveWeightSq (lam n) α (β_int n ω) (β_tilde n ω) j - 1|} ⊆
      {ω | M ≤ √(n : ℝ) * |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j|} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
    have hdiff_le : |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j| ≤ M * (√(n : ℝ))⁻¹ := by
      have := (lt_div_iff₀' hsqrt_pos).mpr hlt; rw [div_eq_mul_inv] at this; exact this.le
    have hpow_le : |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j| ^ α ≤
        M ^ α * (n : ℝ) ^ (-α / 2) :=
      (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hα.le).trans_eq (by
        rw [Real.mul_rpow hM.le (inv_nonneg.mpr hsqrt_pos.le), Real.sqrt_eq_rpow,
          ← Real.rpow_neg hn_pos.le, ← Real.rpow_mul hn_pos.le]
        congr 2; ring)
    have habs : |adaptiveWeightSq (lam n) α (β_int n ω) (β_tilde n ω) j - 1| ≤
        M ^ α * (lam n * (n : ℝ) ^ (-α / 2)) :=
      (abs_adaptiveWeightSq_sub_one_le (hlam_nn n) α (β_int n ω) (β_tilde n ω) j).trans
        ((mul_le_mul_of_nonneg_left hpow_le (hlam_nn n)).trans_eq (by ring))
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hprob

/-- **Adaptive weight consistency $\hat{a}_j \xrightarrow{P} 1$ (`Supp-EFusion.tex` line 484)**
under $\sqrt{n}$-tightness of $|\tilde{\beta}_j - \hat{\beta}_{\mathrm{e}, j}^{\mathrm{I}}|$
and $\lambda n^{-\alpha/2} \to 0$. -/
theorem tendsto_measureReal_adaptiveWeight_one_of_root_n {lam : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_rate : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-α / 2)) atTop (𝓝 0))
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {j : J}
    (h_tight : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (ℙn n).real {ω | M ≤ √(n : ℝ) * |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j|} < δ) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_adaptiveWeightSq_one_of_root_n hα hlam_nn hlam_rate h_tight ε hε)
  simp only [mem_ofPred_eq] at hω ⊢
  exact hω.trans (abs_adaptiveWeight_sub_one_le (hlam_nn n) α (β_int n ω) (β_tilde n ω) j)

/-- **Exact adaptive weight vanishing $P(\hat{a}_j \ne 0) \to 0$ (`Supp-EFusion.tex` line 484)**
under a separation sequence $d_n > 0$ with $\lambda_n d_n^\alpha \to \infty$ and
$P(|\tilde{\beta}_j - \hat{\beta}_{\mathrm{e}, j}^{\mathrm{I}}| < d_n / 2) \to 0$. -/
theorem tendsto_measureReal_adaptiveWeight_eq_zero_of_gap {lam d : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlam_pos : ∀ᶠ n in atTop, 0 < lam n) (hd_pos : ∀ᶠ n in atTop, 0 < d n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {j : J}
    (hgap : Tendsto (fun n ↦ (ℙn n).real {ω |
      |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j| < d n / 2}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0) := by
  have h2α_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hgap
  filter_upwards [hlam_pos, hd_pos, hlam_d.eventually (eventually_ge_atTop ((2 : ℝ) ^ α))] with
    n hlam_n hd_n hbig
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢; by_contra! hge
  have h1 : 1 ≤ lam n * (d n / 2) ^ α := by
    rw [Real.div_rpow hd_n.le zero_le_two, mul_div_assoc', one_le_div h2α_pos]; exact hbig
  exact hω ((adaptiveWeight_eq_zero_iff (lam n) α (β_int n ω) (β_tilde n ω) j).mpr
    (h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hge hα.le) hlam_n.le)))

private lemma norm_toEuclideanLin_le_sqrt_card_mul {K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] {A : Matrix I K ℝ} {η : ℝ} (hη : 0 ≤ η) (hA : ∀ i k, |A i k| ≤ η)
    (v : EuclideanSpace ℝ K) :
    ‖A.toEuclideanLin v‖ ≤ √((Fintype.card I : ℝ) * (Fintype.card K : ℝ)) * η * ‖v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2; rw [PiLp.norm_sq_eq_of_L2]
  have hrow (i : I) : ‖(A.toEuclideanLin v).ofLp i‖ ^ 2 ≤
      (Fintype.card K : ℝ) * η ^ 2 * ‖v‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k ↦ A i k * v.ofLp k)
    rw [Finset.card_univ] at hcs
    calc (∑ k : K, A i k * v.ofLp k) ^ 2
        ≤ (Fintype.card K : ℝ) * ∑ k : K, (A i k * v.ofLp k) ^ 2 := hcs
      _ ≤ (Fintype.card K : ℝ) * ∑ k : K, η ^ 2 * ‖v.ofLp k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            rw [mul_pow, Real.norm_eq_abs, sq_abs, ← sq_abs (A i k)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hA i k) 2) (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (Fintype.card K : ℝ) * η ^ 2 * ‖v‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, ← Finset.mul_sum]; ring
  calc ∑ i : I, ‖(A.toEuclideanLin v).ofLp i‖ ^ 2
      ≤ ∑ _i : I, (Fintype.card K : ℝ) * η ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (√((Fintype.card I : ℝ) * (Fintype.card K : ℝ)) * η * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity)]; ring

section AdaptiveConsistency
variable [Fintype J] [DecidableEq J] {W : Set J} {lam : ℕ → ℝ} {α ρ : ℝ}
  {S_ττ : Matrix I I ℝ} {S_τβ : Matrix I J ℝ} {S_ββ S₁ : Matrix J J ℝ}
  {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
  {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
  {S_ττ_hat : (n : ℕ) → Ω n → Matrix I I ℝ} {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ}
  {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}

/-- **Consistency of `adaptiveFusionGainMatrix` on an arbitrary active set `W : Set J`**
(`Supp-EFusion.tex` lines 485–499). -/
theorem tendsto_measureReal_adaptiveFusionGainMatrix_restrict_sub [Fintype ↥W] [DecidableEq ↥W]
    (hD₀ : (ρ⁻¹ • S₁ + S_ββ).PosDef)
    (ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0))
    (ha_out : ∀ j ∉ W, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0))
    (hS_τβ : ∀ i : I, ∀ j : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_τβ_hat n ω i j - S_τβ i j|}) atTop (𝓝 0))
    (hS_ββ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0))
    (hS₁ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0))
    (i : I) (j : ↥W) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |adaptiveFusionGainMatrix (adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω))
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ i j.1 -
        fusionGainMatrix (restrictCols W S_τβ) (restrictPrincipal W S_ββ)
          (restrictPrincipal W S₁) ρ i j|}) atTop (𝓝 0) := by
  let _ : DecidablePred (· ∈ W) := Classical.decPred (· ∈ W)
  let a₀ : J → ℝ := fun k ↦ if k ∈ W then 1 else 0
  let g (q : AdapTuple J) : ℝ :=
    adaptiveFusionGainMatrix q.2.1 (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k)
      q.2.2.2.2.1 q.2.2.2.2.2 ρ () j.1
  have hD_pos : (adaptiveDenominator a₀ S_ββ S₁ ρ).PosDef :=
    posDef_adaptiveDenominator (fun k ↦ by by_cases hk : k ∈ W <;> simp [a₀, hk]) hD₀
  have hg_cont : ContinuousAt g (0, a₀, fun k ↦ S_τβ i k, fun _ ↦ 0, S_ββ, S₁) :=
    continuousAt_adapGain_entry hD_pos j.1
  have hgx₀ : g (0, a₀, fun k ↦ S_τβ i k, fun _ ↦ 0, S_ββ, S₁) =
      fusionGainMatrix (restrictCols W S_τβ) (restrictPrincipal W S_ββ)
        (restrictPrincipal W S₁) ρ i j := by
    have hrow := adaptiveFusionGainMatrix_row_eq a₀ S_τβ S_ββ S₁ ρ i j.1
    exact hrow.trans (adaptiveFusionGainMatrix_eq_fusionGainMatrix_of_indicator (W := W) (a := a₀)
      (fun k hk ↦ by simp [a₀, hk]) (fun k hk ↦ by simp [a₀, hk]) S_τβ hD₀ i j.2)
  refine (tendsto_measureReal_of_continuousAt_adapTuple hg_cont
    (fun δ hδ ↦ tendsto_measureReal_const_zero δ hδ)
    (tendsto_measureReal_adaptiveWeight_indicator ha_in ha_out)
    (fun k δ hδ ↦ hS_τβ i k δ hδ) (fun _ δ hδ ↦ tendsto_measureReal_const_zero δ hδ)
    hS_ββ hS₁ hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, hgx₀]
  exact iff_of_eq (congrArg (fun x ↦ ε ≤ |x - _|)
    (adaptiveFusionGainMatrix_row_eq (adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω))
      (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ i j.1))

omit [Fintype J] [DecidableEq J] in
private lemma tendsto_measureReal_adaptiveGain_restrict_sub_subset [Fintype ↥W] [DecidableEq ↥W]
    (hD₀ : (ρ⁻¹ • S₁ + S_ββ).PosDef)
    (ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0))
    (hS_τβ : ∀ i : I, ∀ j : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_τβ_hat n ω i j - S_τβ i j|}) atTop (𝓝 0))
    (hS_ββ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0))
    (hS₁ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0))
    (i : I) (j : ↥W) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |adaptiveFusionGainMatrix
          (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
          (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
          (restrictPrincipal W (S₁_hat n ω)) ρ i j -
        fusionGainMatrix (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
          (restrictPrincipal W (S₁_hat n ω)) ρ i j|}) atTop (𝓝 0) := by
  let g (q : AdapTuple ↥W) : ℝ :=
    adaptiveFusionGainMatrix q.2.1 (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k)
      q.2.2.2.2.1 q.2.2.2.2.2 ρ () j -
      fusionGainMatrix (Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k) q.2.2.2.2.1 q.2.2.2.2.2 ρ () j
  have hMW_pos : (ρ⁻¹ • restrictPrincipal W S₁ + restrictPrincipal W S_ββ).PosDef :=
    posDef_restrictPrincipal_comb hD₀
  have hDW_eq : adaptiveDenominator (fun _ : ↥W ↦ (1 : ℝ)) (restrictPrincipal W S_ββ)
      (restrictPrincipal W S₁) ρ = ρ⁻¹ • restrictPrincipal W S₁ + restrictPrincipal W S_ββ :=
    adaptiveDenominator_eq_of_eq_one (fun _ ↦ rfl) _ _ ρ
  have hg_cont : ContinuousAt g (0, fun _ ↦ 1, fun k ↦ S_τβ i k.1, fun _ ↦ 0,
      restrictPrincipal W S_ββ, restrictPrincipal W S₁) :=
    (continuousAt_adapGain_entry (hDW_eq.symm ▸ hMW_pos) j).sub
      (continuousAt_fusionGain_entry hMW_pos j)
  have hgx₀ : g (0, fun _ ↦ 1, fun k ↦ S_τβ i k.1, fun _ ↦ 0,
      restrictPrincipal W S_ββ, restrictPrincipal W S₁) = 0 := by
    dsimp only [g]
    have hmat : adaptiveFusionGainMatrix (fun _ : ↥W ↦ (1 : ℝ))
          (Matrix.of fun (_ : Unit) (k : ↥W) ↦ S_τβ i k.1)
          (restrictPrincipal W S_ββ) (restrictPrincipal W S₁) ρ =
        fusionGainMatrix (Matrix.of fun (_ : Unit) (k : ↥W) ↦ S_τβ i k.1)
          (restrictPrincipal W S_ββ) (restrictPrincipal W S₁) ρ := by
      rw [adaptiveFusionGainMatrix_eq_mul, adaptiveWeightDiag_eq_one (fun _ ↦ rfl),
        Matrix.mul_one, hDW_eq, fusionGainMatrix_def]
    rw [hmat, sub_self]
  refine (tendsto_measureReal_of_continuousAt_adapTuple (K := ↥W) hg_cont
    (fun δ hδ ↦ tendsto_measureReal_const_zero δ hδ) (fun k δ hδ ↦ ha_in k.1 k.2 δ hδ)
    (fun k δ hδ ↦ hS_τβ i k.1 δ hδ) (fun _ δ hδ ↦ tendsto_measureReal_const_zero δ hδ)
    (fun k₁ k₂ δ hδ ↦ hS_ββ k₁.1 k₂.1 δ hδ) (fun k₁ k₂ δ hδ ↦ hS₁ k₁.1 k₂.1 δ hδ) hε).congr
    fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, hgx₀, sub_zero]
  have hrow1 := adaptiveFusionGainMatrix_row_eq
    (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
    (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
    (restrictPrincipal W (S₁_hat n ω)) ρ i j
  have hrow2 := fusionGainMatrix_row_eq
    (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
    (restrictPrincipal W (S₁_hat n ω)) ρ i j
  have hval : g (0, fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1,
      fun k : ↥W ↦ S_τβ_hat n ω i k.1, fun _ ↦ 0,
      fun k₁ k₂ ↦ S_ββ_hat n ω k₁.1 k₂.1, fun k₁ k₂ ↦ S₁_hat n ω k₁.1 k₂.1) =
    adaptiveFusionGainMatrix
        (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
        (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
        (restrictPrincipal W (S₁_hat n ω)) ρ i j -
      fusionGainMatrix (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
        (restrictPrincipal W (S₁_hat n ω)) ρ i j :=
    congrArg₂ Sub.sub hrow1 hrow2
  rw [hval]

omit [Fintype J] [DecidableEq J] in
private lemma tendsto_measureReal_not_isUnit_adaptiveDenominator_W [Fintype ↥W] [DecidableEq ↥W]
    (hD₀ : (ρ⁻¹ • S₁ + S_ββ).PosDef)
    (ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0))
    (hS_ββ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0))
    (hS₁ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ¬ IsUnit (adaptiveDenominator
      (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
      (restrictPrincipal W (S_ββ_hat n ω)) (restrictPrincipal W (S₁_hat n ω)) ρ).det})
      atTop (𝓝 0) := by
  let g (q : AdapTuple ↥W) : ℝ := (adaptiveDenominator q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ).det
  have hMW_pos : (ρ⁻¹ • restrictPrincipal W S₁ + restrictPrincipal W S_ββ).PosDef :=
    posDef_restrictPrincipal_comb hD₀
  have hdet_pos : 0 < g (0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
      restrictPrincipal W S_ββ, restrictPrincipal W S₁) := by
    dsimp only [g]; rw [adaptiveDenominator_eq_of_eq_one (fun _ ↦ rfl)]; exact hMW_pos.det_pos
  have hg_cont : ContinuousAt g (0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
      restrictPrincipal W S_ββ, restrictPrincipal W S₁) :=
    (continuous_id.matrix_det.comp (continuous_adapDenom ρ)).continuousAt
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_of_continuousAt_adapTuple (K := ↥W) hg_cont
      (fun δ hδ ↦ tendsto_measureReal_const_zero δ hδ) (fun k δ hδ ↦ ha_in k.1 k.2 δ hδ)
      (fun _ δ hδ ↦ tendsto_measureReal_const_zero δ hδ)
      (fun _ δ hδ ↦ tendsto_measureReal_const_zero δ hδ)
      (fun k₁ k₂ δ hδ ↦ hS_ββ k₁.1 k₂.1 δ hδ) (fun k₁ k₂ δ hδ ↦ hS₁ k₁.1 k₂.1 δ hδ)
      (half_pos hdet_pos))
  simp only [mem_ofPred_eq] at hω ⊢
  have h0 : g (0, fun x ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1,
      fun _ ↦ 0, fun _ ↦ 0, restrictPrincipal W (S_ββ_hat n ω),
      restrictPrincipal W (S₁_hat n ω)) = 0 := by
    by_contra hne; exact hω (isUnit_iff_ne_zero.mpr hne)
  change g (0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
      restrictPrincipal W S_ββ, restrictPrincipal W S₁) / 2 ≤
    |g (0, fun x ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1,
      fun _ ↦ 0, fun _ ↦ 0, restrictPrincipal W (S_ββ_hat n ω),
      restrictPrincipal W (S₁_hat n ω)) -
    g (0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, restrictPrincipal W S_ββ, restrictPrincipal W S₁)|
  rw [h0, zero_sub, abs_neg, abs_of_pos hdet_pos]; linarith

omit [Fintype J] [DecidableEq J] in
private lemma tendsto_measureReal_diag_eq_zero_of_posDef (hD₀ : (ρ⁻¹ • S₁ + S_ββ).PosDef)
    (hS_ββ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0))
    (hS₁ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0)) (j : J) :
    Tendsto (fun n ↦ (ℙn n).real {ω | (ρ⁻¹ • S₁_hat n ω + S_ββ_hat n ω) j j = 0}) atTop (𝓝 0) := by
  let g (x : Bool → ℝ) : ℝ := ρ⁻¹ * x true + x false
  let x₀ : Bool → ℝ := fun b ↦ if b then S₁ j j else S_ββ j j
  let X (n : ℕ) (ω : Ω n) : Bool → ℝ := fun b ↦ if b then S₁_hat n ω j j else S_ββ_hat n ω j j
  have hg_pos : 0 < g x₀ := by simpa [g, x₀] using posDef_diag_pos hD₀ j
  have hg_cont : ContinuousAt g x₀ := by
    have hcont : Continuous g := by fun_prop
    exact hcont.continuousAt
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_of_continuousAt_pi hg_cont
      (fun b δ hδ ↦ by cases b <;> [exact hS_ββ j j δ hδ; exact hS₁ j j δ hδ]) (half_pos hg_pos))
  simp only [mem_ofPred_eq] at hω ⊢
  have h0 : g (X n ω) = 0 := by simpa [g, X] using hω
  rw [h0, zero_sub, abs_neg, abs_of_pos hg_pos]; linarith

/-- **Unified $\sqrt{n}$-equivalence of `adaptiveFusionEstimator` and `subsetEfficientEstimator W`
on an arbitrary active set `W : Set J` (`Supp-EFusion.tex` lines 500–521)**. -/
theorem tendsto_measureReal_sqrt_n_adaptiveFusionEstimator_sub_subset [Fintype I] [Fintype ↥W]
    (hD₀ : (ρ⁻¹ • S₁ + S_ββ).PosDef)
    (ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0))
    (ha_out : ∀ j ∉ W, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0))
    (hS_τβ : ∀ i : I, ∀ j : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_τβ_hat n ω i j - S_τβ i j|}) atTop (𝓝 0))
    (hS_ββ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0))
    (hS₁ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0))
    (h_tight : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (ℙn n).real {ω | M ≤ ‖√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)‖} < δ) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)‖}) atTop (𝓝 0) := by
  classical
  intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨M, hM, hM_ev⟩ := h_tight (δ / 2) (half_pos hδ)
  let c : ℝ := √((Fintype.card I : ℝ) * (Fintype.card ↥W : ℝ))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  let η : ℝ := ε / ((c + 1) * M)
  have hη_pos : 0 < η := div_pos hε (mul_pos (by linarith) hM)
  let M_hat (n : ℕ) (ω : Ω n) : Matrix I ↥W ℝ :=
    adaptiveFusionGainMatrix (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
      (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
      (restrictPrincipal W (S₁_hat n ω)) ρ
  let M_sub (n : ℕ) (ω : Ω n) : Matrix I ↥W ℝ :=
    fusionGainMatrix (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
      (restrictPrincipal W (S₁_hat n ω)) ρ
  let E_out (n : ℕ) : Set (Ω n) := ⋃ j ∈ Finset.univ.filter (· ∉ W),
    {ω | adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}
  let E_det (n : ℕ) : Set (Ω n) := {ω | ¬ IsUnit (adaptiveDenominator
    (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
    (restrictPrincipal W (S_ββ_hat n ω)) (restrictPrincipal W (S₁_hat n ω)) ρ).det}
  let E_diag (n : ℕ) : Set (Ω n) :=
    ⋃ j ∈ Finset.univ.filter (· ∉ W), {ω | (ρ⁻¹ • S₁_hat n ω + S_ββ_hat n ω) j j = 0}
  let E_gain (n : ℕ) : Set (Ω n) := ⋃ p : I × ↥W, {ω | η ≤ |M_hat n ω p.1 p.2 - M_sub n ω p.1 p.2|}
  have hE_out_lim : Tendsto (fun n ↦ (ℙn n).real (E_out n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_biUnion_finset_le _ _)
      (by simpa using tendsto_finsetSum (Finset.univ.filter (· ∉ W)) fun j hj ↦
        ha_out j (by simpa using hj))
  have hE_det_lim := tendsto_measureReal_not_isUnit_adaptiveDenominator_W hD₀ ha_in hS_ββ hS₁
  have hE_diag_lim : Tendsto (fun n ↦ (ℙn n).real (E_diag n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_biUnion_finset_le _ _)
      (by simpa using tendsto_finsetSum (Finset.univ.filter (· ∉ W)) fun j _ ↦
        tendsto_measureReal_diag_eq_zero_of_posDef hD₀ hS_ββ hS₁ j)
  have hE_gain_lim : Tendsto (fun n ↦ (ℙn n).real (E_gain n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_iUnion_fintype_le _)
      (by
        have h := tendsto_finsetSum (Finset.univ : Finset (I × ↥W)) fun p _ ↦
          tendsto_measureReal_adaptiveGain_restrict_sub_subset hD₀ ha_in hS_τβ hS_ββ hS₁
            p.1 p.2 hη_pos
        rwa [Finset.sum_const_zero] at h)
  have hbad_lim : Tendsto (fun n ↦ (ℙn n).real (E_out n) + (ℙn n).real (E_det n) +
      (ℙn n).real (E_diag n) + (ℙn n).real (E_gain n)) atTop (𝓝 0) := by
    have h := ((hE_out_lim.add hE_det_lim).add hE_diag_lim).add hE_gain_lim
    rwa [add_zero, add_zero, add_zero] at h
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hM_ev.and (hbad_lim.eventually (gt_mem_nhds (half_pos hδ))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hM_prob, hbad_prob⟩ := hN n hn
  let E_tight : Set (Ω n) :=
    {ω | M ≤ ‖√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)‖}
  have hsub : {ω | ε ≤ ‖√(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)‖} ⊆
      E_tight ∪ (E_out n ∪ E_det n ∪ E_diag n ∪ E_gain n) := by
    intro ω hω; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    obtain ⟨hntight, ⟨⟨⟨hnout, hndet⟩, hndiag⟩, hngain⟩⟩ := hnot
    have ha_out_ω : ∀ j ∉ W, adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j = 0 :=
      fun j hj ↦ by by_contra hne; exact hnout (Set.mem_iUnion₂.mpr ⟨j, by simpa using hj, hne⟩)
    have hDW_ω : IsUnit (adaptiveDenominator
        (fun x : ↥W ↦ adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) x.1)
        (restrictPrincipal W (S_ββ_hat n ω)) (restrictPrincipal W (S₁_hat n ω)) ρ).det := by
      simpa [E_det] using hndet
    have hdiag_ω : ∀ j ∉ W, (ρ⁻¹ • S₁_hat n ω + S_ββ_hat n ω) j j ≠ 0 :=
      fun j hj h0 ↦ hndiag (Set.mem_iUnion₂.mpr ⟨j, by simpa using hj, h0⟩)
    have hgain_ω (i : I) (k : ↥W) : |(M_hat n ω - M_sub n ω) i k| ≤ η :=
      (lt_of_not_ge fun hge ↦ hngain (Set.mem_iUnion.mpr ⟨(i, k), hge⟩)).le
    have hdecomp := adaptiveFusionEstimator_sub_subset_unit (τ_int n ω) (β_int n ω) (β_tilde n ω)
      (S_τβ_hat n ω) ha_out_ω hDW_ω hdiag_ω
    have hnorm_le : ‖√(n : ℝ) •
        (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
            (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
          subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω)
            (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)‖ ≤
        c * η * ‖√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)‖ := by
      rw [hdecomp, smul_neg, norm_neg, ← LinearMap.map_smul]
      exact norm_toEuclideanLin_le_sqrt_card_mul hη_pos.le hgain_ω _
    have h1 := mul_le_mul_of_nonneg_left (lt_of_not_ge hntight).le (mul_nonneg hc_nn hη_pos.le)
    have h2 : c * η * M < (c + 1) * η * M := by nlinarith [mul_pos hη_pos hM]
    have h3 : (c + 1) * η * M = ε := by
      dsimp only [η]; field_simp [(mul_pos (show 0 < c + 1 by linarith) hM).ne']
    simp only [mem_ofPred_eq] at hω; linarith
  have h1 := (measureReal_mono (μ := ℙn n) hsub).trans (measureReal_union_le _ _)
  have h2 := measureReal_union_le (μ := ℙn n) (E_out n ∪ E_det n ∪ E_diag n) (E_gain n)
  have h3 := measureReal_union_le (μ := ℙn n) (E_out n ∪ E_det n) (E_diag n)
  have h4 := measureReal_union_le (μ := ℙn n) (E_out n) (E_det n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

/-- **Entrywise consistency of `adaptiveEfficiencyBoundEst` toward `subsetEfficiencyBound W`**
(`EFusion.tex` lines 693–695). -/
theorem tendsto_measureReal_adaptiveEfficiencyBoundEst_sub_subset
    (hD₀ : (ρ⁻¹ • S₁ + S_ββ).PosDef)
    (ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0))
    (ha_out : ∀ j ∉ W, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0))
    (hS_ττ : ∀ i₁ i₂ : I, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ττ_hat n ω i₁ i₂ - S_ττ i₁ i₂|}) atTop (𝓝 0))
    (hS_τβ : ∀ i : I, ∀ j : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_τβ_hat n ω i j - S_τβ i j|}) atTop (𝓝 0))
    (hS_ββ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0))
    (hS₁ : ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0))
    (i₁ i₂ : I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |adaptiveEfficiencyBoundEst (lam n) α (S_ττ_hat n ω) (S_τβ_hat n ω)
          (S_ββ_hat n ω) (S₁_hat n ω) ρ (β_int n ω) (β_tilde n ω) i₁ i₂ -
        subsetEfficiencyBound W S_ττ S_τβ S_ββ S₁ ρ i₁ i₂|}) atTop (𝓝 0) := by
  classical
  let a₀ : J → ℝ := fun k ↦ if k ∈ W then 1 else 0
  let g (q : AdapTuple J) : ℝ :=
    q.1 - ((Matrix.of fun (_ : Unit) k ↦ q.2.2.1 k) * adaptiveWeightDiag q.2.1 *
      (adaptiveDenominator q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ)⁻¹ *
      adaptiveWeightDiag q.2.1 * (Matrix.of fun (_ : Unit) k ↦ q.2.2.2.1 k)ᵀ) () ()
  have hquad_eq (s : ℝ) (a : J → ℝ) (A : Matrix I J ℝ) (B₁ B₂ : Matrix J J ℝ) :
      g (s, a, fun k ↦ A i₁ k, fun k ↦ A i₂ k, B₁, B₂) =
        s - (A * adaptiveWeightDiag a * (adaptiveDenominator a B₁ B₂ ρ)⁻¹ *
          adaptiveWeightDiag a * Aᵀ) i₁ i₂ := by
    dsimp only [g]; congr 1
  have hD_pos : (adaptiveDenominator a₀ S_ββ S₁ ρ).PosDef :=
    posDef_adaptiveDenominator (fun k ↦ by by_cases hk : k ∈ W <;> simp [a₀, hk]) hD₀
  have hg_cont :
      ContinuousAt g (S_ττ i₁ i₂, a₀, fun k ↦ S_τβ i₁ k, fun k ↦ S_τβ i₂ k, S_ββ, S₁) :=
    continuousAt_adapBound_entry hD_pos
  have hgx₀ : g (S_ττ i₁ i₂, a₀, fun k ↦ S_τβ i₁ k, fun k ↦ S_τβ i₂ k, S_ββ, S₁) =
      subsetEfficiencyBound W S_ττ S_τβ S_ββ S₁ ρ i₁ i₂ := by
    rw [hquad_eq, ← Matrix.sub_apply,
      adaptiveEfficiencyBoundMatrix_eq_subset_of_indicator (W := W) (a := a₀)
        (fun k hk ↦ by simp [a₀, hk]) (fun k hk ↦ by simp [a₀, hk]) S_ττ S_τβ hD₀]
  refine (tendsto_measureReal_of_continuousAt_adapTuple hg_cont
    (fun δ hδ ↦ hS_ττ i₁ i₂ δ hδ) (tendsto_measureReal_adaptiveWeight_indicator ha_in ha_out)
    (fun k δ hδ ↦ hS_τβ i₁ k δ hδ) (fun k δ hδ ↦ hS_τβ i₂ k δ hδ) hS_ββ hS₁ hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, hgx₀, hquad_eq, ← Matrix.sub_apply, adaptiveEfficiencyBoundEst_eq_sub]
end AdaptiveConsistency
end ConvergenceEngine

/-! ### 6. Concrete Numerical Witness -/
section ConcreteWitness
/-- Concrete 1D numerical witness for the continuous Hadamard-weighted adaptive fusion estimator
and variance estimator at `p = q = 1`, `τ_int = 0`, `β_int = 0`, `β_tilde = ![1/2]`,
`S_ττ = S_τβ = S_ββ = S₁ = 1`, `ρ = 1`, `lam = 1`, `α = 2`. -/
theorem adaptiveFusion_concrete_witness :
    let τ_int : EuclideanSpace ℝ (Fin 1) := 0
    let β_int : EuclideanSpace ℝ (Fin 1) := 0
    let β_tilde : EuclideanSpace ℝ (Fin 1) := toLp 2 ![(1 : ℝ) / 2]
    let S_ττ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_τβ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_ββ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    adaptiveWeightSq 1 2 β_int β_tilde 0 = 3 / 4 ∧
      (adaptiveFusionEstimator 1 2 τ_int β_int β_tilde S_τβ S_ββ S₁ 1).ofLp 0 = 3 / 16 ∧
      adaptiveEfficiencyBoundEst 1 2 S_ττ S_τβ S_ββ S₁ 1 β_int β_tilde 0 0 = 23 / 32 := by
  intro τ_int β_int β_tilde S_ττ S_τβ S_ββ S₁
  have hwsq : adaptiveWeightSq 1 2 β_int β_tilde 0 = 3 / 4 := by
    rw [adaptiveWeightSq_eq_max]
    have hval : |β_tilde.ofLp 0 - β_int.ofLp 0| = (1 : ℝ) / 2 := by
      simp [β_int, β_tilde]
    rw [hval, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hden_entry : adaptiveDenominator (adaptiveWeight 1 2 β_int β_tilde) S_ββ S₁ 1 0 0 = 2 := by
    simp [adaptiveDenominator_apply, S_ββ, S₁]; norm_num
  have hden_inv : (adaptiveDenominator (adaptiveWeight 1 2 β_int β_tilde) S_ββ S₁ 1)⁻¹ 0 0 =
      (2 : ℝ)⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one, hden_entry,
      Matrix.adjugate_fin_one, Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv]
  have hgain : adaptiveFusionGainMatrix (adaptiveWeight 1 2 β_int β_tilde) S_τβ S_ββ S₁ 1 0 0 =
      3 / 8 := by
    simp only [adaptiveFusionGainMatrix_eq_mul, Matrix.mul_apply, Fin.sum_univ_one,
      S_τβ, Matrix.one_apply_eq, adaptiveWeightDiag_apply_eq, adaptiveWeight_sq, hwsq, hden_inv]
    norm_num
  refine ⟨hwsq, ?_, ?_⟩
  · rw [adaptiveFusionEstimator_apply]
    simp only [Fin.sum_univ_one, hgain, τ_int, β_int, β_tilde, PiLp.zero_apply,
      Matrix.cons_val_zero]
    norm_num
  · simp only [adaptiveEfficiencyBoundEst_eq_sub, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one, S_ττ, S_τβ, Matrix.one_apply_eq,
      adaptiveWeightDiag_apply_eq, adaptiveWeight_sq, hwsq, hden_inv]
    norm_num
end ConcreteWitness

end Papers.arxiv_2210_00200
