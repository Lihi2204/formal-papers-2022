module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Athanasiou, "On the boundedness of
   certain generalized Hilbert operators in $\ell^p$", arXiv:2206.05469 (v1),
   https://arxiv.org/abs/2206.05469. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05469.AtomlessBoundedness

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Boundedness Classification and Exact Norms With Endpoint Dirac Masses

This module formalizes the complete $\ell^p$ boundedness classification and exact operator-norm
formulas for generalized Hilbert matrices $\mathcal{C}^\mu$ associated with finite positive Borel
measures $\mu$ on $[0, 1]$ carrying Dirac masses $c_0 = \mu(\{0\})$ and $c_1 = \mu(\{1\})$ at the
endpoints, together with the unified synthesis across all finite Borel measures on $[0, 1]$ and all
exponents $1 \le p \le \infty$, under standard Lean axioms.

## Main declarations

* **Endpoint atom positivity and matrix-operator decomposition**:
  `pos_abs_diracMassZero_add_abs_diracMassOne_iff`, `pos_diracMassZero_add_diracMassOne_iff`,
  `pos_abs_diracMassZero_add_abs_diracMassOne_iff_measure`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint`, and
  `lpMatrixOp_generalizedHilbertMatrix_eq_interior_add_endpoint`.
* **Unboundedness from endpoint Dirac masses**:
  `not_isBoundedLpMatrixOp_endpointHilbertMatrix_of_diracMassZero_ne_zero`,
  `not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero`,
  `not_isBoundedLpMatrixOp_of_measure_zero_ne_zero`,
  `not_isBoundedLpMatrixOp_endpointHilbertMatrix_of_diracMassOne_ne_zero`,
  `not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero`,
  `not_isBoundedLpMatrixOp_of_measure_one_ne_zero`, and
  `not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero_of_diracMassZero_eq_zero`.
* **The $p = 1$, $c_0 = 0$ regime**:
  `isBoundedLpMatrixOp_endpointHilbertMatrix_one_of_diracMassZero_eq_zero`,
  `norm_lpMatrixOp_endpointHilbertMatrix_one`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff`, `integrableOn_Ioc_one_div_iff`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff_integrableOn`,
  `setIntegral_Ioc_one_div_eq_Ioo_add`, `lpMatrixOp_generalizedHilbertMatrix_one_apply_zero`,
  `lpMatrixOp_generalizedHilbertMatrix_one_apply_zero_of_nonneg`,
  `lpMatrixOp_generalizedHilbertMatrix_one_apply_of_ne_zero`,
  `norm_lpMatrixOp_generalizedHilbertMatrix_one`,
  `norm_lpMatrixOp_generalizedHilbertMatrix_one_eq_setIntegral_Ioc`, and
  `norm_lpMatrixOp_generalizedHilbertMatrix_one_eq_setIntegral_Ioo_add`.
* **The $p = \infty$, $c_1 = 0$ regime**:
  `isBoundedLpMatrixOp_endpointHilbertMatrix_top_of_diracMassOne_eq_zero`,
  `norm_lpMatrixOp_endpointHilbertMatrix_top`, `integrableOn_Ico_one_div_one_sub_iff`,
  `setIntegral_Ico_one_div_one_sub_eq_Ioo_add`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_setLIntegral_Ico`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_integrableOn`,
  `lpMatrixOp_generalizedHilbertMatrix_top_apply`,
  `lpMatrixOp_generalizedHilbertMatrix_top_apply_of_const`,
  `norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_setIntegral_Ico`, and
  `norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_setIntegral_Ioo_add`.
* **Main endpoint-atom classification and unified all-measures master theorems**:
  `diracMass_and_eq_one_of_isBoundedLpMatrixOp`, `isBoundedLpMatrixOp_of_endpoint_atoms_iff`,
  `isBoundedLpMatrixOp_of_endpoint_atoms_iff_integrableOn`, `norm_lpMatrixOp_of_endpoint_atoms`,
  `isBoundedLpMatrixOp_top_of_endpoint_atoms_iff`,
  `isBoundedLpMatrixOp_top_of_endpoint_atoms_iff_integrableOn`,
  `norm_lpMatrixOp_top_of_endpoint_atoms`, `isBoundedLpMatrixOp_generalizedHilbertMatrix_all_iff`,
  and `norm_lpMatrixOp_generalizedHilbertMatrix_all`.
* **Concrete non-degenerate witnesses**:
  `endpointWitnessOne`, `isBoundedLpMatrixOp_endpointWitnessOne_one`,
  `norm_lpMatrixOp_endpointWitnessOne_one`, `not_isBoundedLpMatrixOp_endpointWitnessOne_of_one_lt`,
  `endpointWitnessZero`, `isBoundedLpMatrixOp_endpointWitnessZero_top`,
  `norm_lpMatrixOp_endpointWitnessZero_top`,
  `not_isBoundedLpMatrixOp_endpointWitnessZero_of_ne_top`, and `counterexample_top_row_apply_sub_n`.

## Source correspondence

* `main.tex`, Section 2.1 (lines 224–311):
  - Lines 238–240, 259–260: Section 1 and Section 2.
  - Lines 251–260 (Lemma 2.3): `not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero`.
  - Lines 262–266, 290 (Lemma 2.4 and $p = \infty$ unboundedness when $c_1 \ne 0$):
    `not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero` and
    `not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero_of_diracMassZero_eq_zero`.
  - Lines 267–287: Section 3.
  - Lines 290–310: Section 4.
  - Lines 243–247 (Theorem 2.2) and synthesis with Theorem 2.1: Section 5.

## Formalization Notes

* In `main.tex` lines 297 and 307 (equation (2.28), and equation (2.30), in the
  $p = \infty$, $c_1 = 0$ proof of Theorem 2.2), the row identity writes $+ c_0 a_n$ instead of
  $+ c_0 a_0$. As already computed in `main.tex` line 260 (equation (2.22)), when
  $c_1 = 0$ every row of $\hat{\mathcal{C}}^\mu (a_m)$ equals $c_0 a_0$ because
  $\hat{\mathcal{C}}^\mu_{n,m}$ is $c_0$ at $m = 0$ and $0$ for $m \ge 1$
  (`counterexample_top_row_apply_sub_n`). We prove the exact row formula with $c_0 a_0$ in
  `lpMatrixOp_generalizedHilbertMatrix_top_apply` (which agrees with $c_0 a_n$ on constant
  sequences in `lpMatrixOp_generalizedHilbertMatrix_top_apply_of_const`); the upper bound
  $|c_0 a_0| \le c_0 \|a\|_{\ell^\infty}$, equation (2.29), and all conclusions of
  Theorem 2.2 remain unaffected.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_05469

/-! ### Section 1: Endpoint Dirac-mass positivity and matrix-operator decomposition -/

/-- For any Borel measure `μ` on `[0, 1]`, `0 < |diracMassZero μ| + |diracMassOne μ|` holds if and
only if at least one of `diracMassZero μ` or `diracMassOne μ` is nonzero. -/
theorem pos_abs_diracMassZero_add_abs_diracMassOne_iff
    (μ : MeasureTheory.Measure unitInterval) :
    0 < |diracMassZero μ| + |diracMassOne μ| ↔
      diracMassZero μ ≠ 0 ∨ diracMassOne μ ≠ 0 := by
  constructor
  · intro h
    by_contra! h0
    simp [h0.1, h0.2] at h
  · rintro (h0 | h1)
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h0) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h1)

/-- Non-absolute-value variant of `pos_abs_diracMassZero_add_abs_diracMassOne_iff`, using
nonnegativity of `diracMassZero μ` and `diracMassOne μ`. -/
theorem pos_diracMassZero_add_diracMassOne_iff
    (μ : MeasureTheory.Measure unitInterval) :
    0 < diracMassZero μ + diracMassOne μ ↔
      diracMassZero μ ≠ 0 ∨ diracMassOne μ ≠ 0 := by
  have h := pos_abs_diracMassZero_add_abs_diracMassOne_iff μ
  rwa [abs_of_nonneg (diracMassZero_nonneg μ), abs_of_nonneg (diracMassOne_nonneg μ)] at h

/-- Measure-value formulation of `pos_abs_diracMassZero_add_abs_diracMassOne_iff` for finite Borel
measures on `[0, 1]`. -/
theorem pos_abs_diracMassZero_add_abs_diracMassOne_iff_measure
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] :
    0 < |diracMassZero μ| + |diracMassOne μ| ↔
      μ {(0 : unitInterval)} ≠ 0 ∨ μ {(1 : unitInterval)} ≠ 0 := by
  rw [pos_abs_diracMassZero_add_abs_diracMassOne_iff, ne_eq, diracMassZero_eq_zero_iff, ne_eq,
    diracMassOne_eq_zero_iff]

private theorem isBoundedLpMatrixOp_of_entrywise_le_nonneg
    {A B : ℕ → ℕ → ℝ} (hA0 : ∀ n k, 0 ≤ A n k) (hAB : ∀ n k, A n k ≤ B n k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hB : IsBoundedLpMatrixOp B p) :
    IsBoundedLpMatrixOp A p := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  refine (isBoundedLpMatrixOp_of_nonneg hA0 (norm_nonneg (lpMatrixOp B p hB))
    fun c hc0 ↦ ?_).1
  have hB_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ B n k * c k) :=
    fun n ↦ summable_row_mul_of_isBoundedLpMatrixOp hB c n
  have hA_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ A n k * c k) := fun n ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hA0 n k) (hc0 k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hAB n k) (hc0 k)) (hB_sum n)
  let dB := lpMatrixOp B p hB c
  let dA : ℕ → ℝ := fun n ↦ ∑' k : ℕ, A n k * c k
  have hdA0 : ∀ n : ℕ, 0 ≤ dA n := fun n ↦
    tsum_nonneg fun k ↦ mul_nonneg (hA0 n k) (hc0 k)
  have hdAB : ∀ n : ℕ, dA n ≤ dB n := fun n ↦ by
    dsimp only [dA, dB]
    rw [lpMatrixOp_apply]
    exact Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hAB n k) (hc0 k))
      (hA_sum n) (hB_sum n)
  have hd_norm : ∀ n : ℕ, ‖dA n‖ ≤ ‖dB n‖ := fun n ↦ by
    rw [Real.norm_of_nonneg (hdA0 n), Real.norm_eq_abs]
    exact (hdAB n).trans (le_abs_self _)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · have hmem : Memℓp dA ⊤ := by
      rw [memℓp_infty_iff]
      refine ⟨‖dB‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
      exact (hd_norm n).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero dB n)
    refine ⟨hA_sum, hmem, (lp.norm_le_of_forall_le (norm_nonneg dB) fun n ↦ ?_).trans
      (ContinuousLinearMap.le_opNorm _ c)⟩
    exact (hd_norm n).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero dB n)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hdB_sum : Summable (fun n : ℕ ↦ ‖dB n‖ ^ p.toReal) := (lp.memℓp dB).summable hpr
    have hdA_sum : Summable (fun n : ℕ ↦ ‖dA n‖ ^ p.toReal) :=
      Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (hd_norm n) hpr.le) hdB_sum
    have hmem : Memℓp dA p := (memℓp_gen_iff hpr).mpr hdA_sum
    refine ⟨hA_sum, hmem, ?_⟩
    have hle_dB : ‖(⟨dA, hmem⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖ ≤ ‖dB‖ := by
      rw [lp.norm_eq_tsum_rpow hpr, lp.norm_eq_tsum_rpow hpr]
      refine Real.rpow_le_rpow (tsum_nonneg fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
        (by positivity)
      exact Summable.tsum_le_tsum
        (fun n ↦ Real.rpow_le_rpow (norm_nonneg _) (hd_norm n) hpr.le) hdA_sum hdB_sum
    exact hle_dB.trans (ContinuousLinearMap.le_opNorm _ c)

private theorem exists_isBoundedLpMatrixOp_add
    {A B C : ℕ → ℕ → ℝ} (hC : ∀ n k, C n k = A n k + B n k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : IsBoundedLpMatrixOp A p) (hB : IsBoundedLpMatrixOp B p) :
    ∃ h : IsBoundedLpMatrixOp C p,
      lpMatrixOp C p h = lpMatrixOp A p hA + lpMatrixOp B p hB := by
  let T := lpMatrixOp A p hA + lpMatrixOp B p hB
  have hT : ∀ (c : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ),
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, C n k * c k)
        Filter.atTop (nhds (T c n)) := fun c n ↦ by
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, C n k * c k) =
        fun N : ℕ ↦ (∑ k ∈ Finset.range N, A n k * c k) +
          (∑ k ∈ Finset.range N, B n k * c k) := by
      ext N
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hC n k, add_mul]
    rw [hsum_eq]
    simpa only [T, add_apply, lp.coeFn_add, Pi.add_apply] using
      (lpMatrixOp_tendsto hA c n).add (lpMatrixOp_tendsto hB c n)
  have hBdd : IsBoundedLpMatrixOp C p := (isBoundedLpMatrixOp_def C p).mpr ⟨T, hT⟩
  exact ⟨hBdd, lpMatrixOp_eq_of_tendsto hBdd hT⟩

/-- Because both `interiorHilbertMatrix μ` and `endpointHilbertMatrix μ` have nonnegative entries,
`generalizedHilbertMatrix μ` induces a bounded operator on `ℓ^p` if and only if both its interior
and endpoint parts do. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p ↔
      IsBoundedLpMatrixOp (interiorHilbertMatrix μ) p ∧
        IsBoundedLpMatrixOp (endpointHilbertMatrix μ) p := by
  constructor
  · intro h
    refine ⟨isBoundedLpMatrixOp_of_entrywise_le_nonneg (interiorHilbertMatrix_nonneg μ)
      (fun n k ↦ ?_) h,
      isBoundedLpMatrixOp_of_entrywise_le_nonneg (endpointHilbertMatrix_nonneg μ)
      (fun n k ↦ ?_) h⟩
    · rw [generalizedHilbertMatrix_eq_interior_add_endpoint μ n k]
      linarith [endpointHilbertMatrix_nonneg μ n k]
    · rw [generalizedHilbertMatrix_eq_interior_add_endpoint μ n k]
      linarith [interiorHilbertMatrix_nonneg μ n k]
  · rintro ⟨h_int, h_end⟩
    exact (exists_isBoundedLpMatrixOp_add
      (generalizedHilbertMatrix_eq_interior_add_endpoint μ) h_int h_end).1

/-- Operator-level decomposition `C^μ = C̃^μ + Ĉ^μ` on `ℓ^p` whenever `C^μ` is bounded. -/
theorem lpMatrixOp_generalizedHilbertMatrix_eq_interior_add_endpoint
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    lpMatrixOp (generalizedHilbertMatrix μ) p h =
      lpMatrixOp (interiorHilbertMatrix μ) p
        ((isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ p).mp h).1 +
      lpMatrixOp (endpointHilbertMatrix μ) p
        ((isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ p).mp h).2 := by
  let h_pair := (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ p).mp h
  obtain ⟨_, heq⟩ := exists_isBoundedLpMatrixOp_add
    (generalizedHilbertMatrix_eq_interior_add_endpoint μ) h_pair.1 h_pair.2
  exact heq

/-! ### Section 2: Unboundedness in the presence of endpoint Dirac masses -/

/-- If `diracMassZero μ ≠ 0`, then `endpointHilbertMatrix μ` does not induce a bounded operator on
`ℓ^p` for any finite exponent `1 ≤ p < ∞`, because the unit basis vector at `0` maps to a sequence
that is eventually the nonzero constant `diracMassZero μ`. -/
theorem not_isBoundedLpMatrixOp_endpointHilbertMatrix_of_diracMassZero_ne_zero
    {μ : MeasureTheory.Measure unitInterval} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc₀ : diracMassZero μ ≠ 0) (hptop : p ≠ ⊤) :
    ¬ IsBoundedLpMatrixOp (endpointHilbertMatrix μ) p := by
  intro h
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let e0 : lp (fun _ : ℕ ↦ ℝ) p := lp.single p 0 (1 : ℝ)
  have he0 : e0 0 = 1 := by simp [e0]
  let b := lpMatrixOp (endpointHilbertMatrix μ) p h e0
  have hb_succ : ∀ n : ℕ, b (n + 1) = diracMassZero μ := fun n ↦ by
    dsimp only [b]
    rw [lpMatrixOp_apply,
      (hasSum_endpointHilbertMatrix_mul_of_ne_zero μ (Nat.succ_ne_zero n) e0).tsum_eq,
      he0, mul_one]
  have hsum_shift : Summable (fun n : ℕ ↦ ‖b (n + 1)‖ ^ p.toReal) :=
    (summable_nat_add_iff 1).mpr ((lp.memℓp b).summable hpr)
  have htend0 : Filter.Tendsto (fun _ : ℕ ↦ |diracMassZero μ| ^ p.toReal)
      Filter.atTop (nhds 0) := by
    refine hsum_shift.tendsto_atTop_zero.congr fun n ↦ ?_
    rw [hb_succ n, Real.norm_eq_abs]
  have hzero : |diracMassZero μ| ^ p.toReal = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend0
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hc₀) p.toReal).ne' hzero

/-- If a finite Borel measure `μ` on `[0, 1]` has a nonzero Dirac mass at `0`, then
`generalizedHilbertMatrix μ` is unbounded on `ℓ^p` for all `1 ≤ p < ∞`. -/
theorem not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hc₀ : diracMassZero μ ≠ 0) (hptop : p ≠ ⊤) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p := fun h ↦
  not_isBoundedLpMatrixOp_endpointHilbertMatrix_of_diracMassZero_ne_zero hc₀ hptop
    ((isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ p).mp h).2

/-- Measure-singleton formulation of `not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero`: if
`μ {0} ≠ 0`, then `generalizedHilbertMatrix μ` is unbounded on `ℓ^p` for all `1 ≤ p < ∞`. -/
theorem not_isBoundedLpMatrixOp_of_measure_zero_ne_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h0 : μ {(0 : unitInterval)} ≠ 0) (hptop : p ≠ ⊤) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p :=
  not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero
    ((diracMassZero_eq_zero_iff μ).not.mpr h0) hptop

private lemma not_summable_one_div_add_one :
    ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  intro h
  have h' : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h')

private lemma memℓp_one_div_add_one_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    Memℓp (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) p := by
  have hpr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  rw [memℓp_gen_iff (lt_trans zero_lt_one hpr1)]
  refine ((Real.summable_one_div_nat_add_rpow 1 p.toReal).mpr hpr1).congr fun k ↦ ?_
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [abs_of_pos hk, Real.norm_of_nonneg (by positivity), Real.div_rpow zero_le_one hk.le,
    Real.one_rpow]

private lemma exists_lp_not_summable_of_one_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) p, ¬ Summable (a : ℕ → ℝ) := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · refine ⟨⟨fun _ : ℕ ↦ 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩, ?_⟩
    intro hs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
  · exact ⟨⟨_, memℓp_one_div_add_one_of_one_lt hp1 hptop⟩, not_summable_one_div_add_one⟩

/-- If `diracMassOne μ ≠ 0`, then `endpointHilbertMatrix μ` does not induce a bounded operator on
`ℓ^p` for any `1 < p ≤ ∞` (covering both `1 < p < ∞` and `p = ∞`). -/
theorem not_isBoundedLpMatrixOp_endpointHilbertMatrix_of_diracMassOne_ne_zero
    {μ : MeasureTheory.Measure unitInterval} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc₁ : diracMassOne μ ≠ 0) (hp1 : 1 < p) :
    ¬ IsBoundedLpMatrixOp (endpointHilbertMatrix μ) p := by
  intro h
  obtain ⟨a, ha_not_sum⟩ := exists_lp_not_summable_of_one_lt hp1
  exact ha_not_sum ((summable_endpointHilbertMatrix_zero_mul_iff hc₁ a).mp
    (summable_row_mul_of_isBoundedLpMatrixOp h a 0))

/-- If a finite Borel measure `μ` on `[0, 1]` has a nonzero Dirac mass at `1`, then
`generalizedHilbertMatrix μ` is unbounded on `ℓ^p` for all `1 < p ≤ ∞`. -/
theorem not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hc₁ : diracMassOne μ ≠ 0) (hp1 : 1 < p) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p := fun h ↦
  not_isBoundedLpMatrixOp_endpointHilbertMatrix_of_diracMassOne_ne_zero hc₁ hp1
    ((isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ p).mp h).2

/-- Measure-singleton formulation of `not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero`: if
`μ {1} ≠ 0`, then `generalizedHilbertMatrix μ` is unbounded on `ℓ^p` for all `1 < p ≤ ∞`. -/
theorem not_isBoundedLpMatrixOp_of_measure_one_ne_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : μ {(1 : unitInterval)} ≠ 0) (hp1 : 1 < p) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p :=
  not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero
    ((diracMassOne_eq_zero_iff μ).not.mpr h1) hp1

/-- If `μ` has a nonzero Dirac mass at `1` and zero Dirac mass at `0`, then
`generalizedHilbertMatrix μ` is unbounded on `ℓ^p` for all `1 < p < ∞`. -/
theorem not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero_of_diracMassZero_eq_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc₁ : diracMassOne μ ≠ 0) (hc₀ : diracMassZero μ = 0)
    (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p := by
  intro h
  have h_end :=
    ((isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ p).mp h).2
  let a : lp (fun _ : ℕ ↦ ℝ) p := ⟨_, memℓp_one_div_add_one_of_one_lt hp1 hptop⟩
  have hrow0 : ∀ k : ℕ, endpointHilbertMatrix μ 0 k * a k = diracMassOne μ * a k := fun k ↦ by
    rcases k with _ | k
    · rw [endpointHilbertMatrix_zero_zero, hc₀, zero_add]
    · rw [endpointHilbertMatrix_zero_succ]
  have hsum : Summable (fun k : ℕ ↦ diracMassOne μ * a k) :=
    (summable_row_mul_of_isBoundedLpMatrixOp h_end a 0).congr hrow0
  exact not_summable_one_div_add_one ((summable_mul_left_iff hc₁).mp hsum)

/-- Measure-singleton variant of
`not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero_of_diracMassZero_eq_zero`. -/
theorem not_isBoundedLpMatrixOp_of_measure_one_ne_zero_of_measure_zero_eq_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h1 : μ {(1 : unitInterval)} ≠ 0) (h0 : μ {(0 : unitInterval)} = 0)
    (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p :=
  not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero_of_diracMassZero_eq_zero
    ((diracMassOne_eq_zero_iff μ).not.mpr h1)
    ((diracMassZero_eq_zero_iff μ).mpr h0) hp1 hptop

/-! ### Section 3: The `p = 1, c₀ = 0` regime — boundedness, row formulas, and exact norm -/

private lemma summable_of_lp_one (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (a : ℕ → ℝ) := by
  have hnorm : Summable (fun k : ℕ ↦ ‖a k‖) := by
    simpa using (lp.memℓp a).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  exact hnorm.of_norm

private lemma norm_lp_one_eq_tsum_abs (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖a‖ = ∑' k : ℕ, |a k| := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma norm_lp_one_of_nonneg {a : lp (fun _ : ℕ ↦ ℝ) 1} (ha : ∀ k, 0 ≤ a k) :
    ‖a‖ = ∑' k : ℕ, a k := by
  rw [norm_lp_one_eq_tsum_abs]
  exact tsum_congr fun k ↦ abs_of_nonneg (ha k)

private theorem exists_isBoundedLpMatrixOp_endpointHilbertMatrix_one
    {μ : MeasureTheory.Measure unitInterval} (hc₀ : diracMassZero μ = 0) :
    ∃ h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) 1,
      ‖lpMatrixOp (endpointHilbertMatrix μ) 1 h‖ ≤ diracMassOne μ := by
  refine isBoundedLpMatrixOp_of_nonneg (endpointHilbertMatrix_nonneg μ) (diracMassOne_nonneg μ)
    fun c hc_pos ↦ ?_
  have hrow0 : ∀ k : ℕ, endpointHilbertMatrix μ 0 k * c k = diracMassOne μ * c k := fun k ↦ by
    rcases k with _ | k
    · rw [endpointHilbertMatrix_zero_zero, hc₀, zero_add]
    · rw [endpointHilbertMatrix_zero_succ]
  have hrow_succ : ∀ n k : ℕ, endpointHilbertMatrix μ (n + 1) k * c k = 0 := fun n k ↦ by
    rcases k with _ | k
    · rw [endpointHilbertMatrix_succ_zero, hc₀, zero_mul]
    · rw [endpointHilbertMatrix_succ_succ, zero_mul]
  have hsum : ∀ n : ℕ, Summable (fun k : ℕ ↦ endpointHilbertMatrix μ n k * c k) := fun n ↦ by
    rcases n with _ | n
    · exact ((summable_of_lp_one c).mul_left (diracMassOne μ)).congr fun k ↦ (hrow0 k).symm
    · exact summable_zero.congr fun k ↦ (hrow_succ n k).symm
  have hd_eq : (fun n : ℕ ↦ ∑' k : ℕ, endpointHilbertMatrix μ n k * c k) =
      fun n : ℕ ↦ if n = 0 then diracMassOne μ * ‖c‖ else 0 := by
    ext n
    rcases n with _ | n
    · simp only [↓reduceIte, hrow0, tsum_mul_left, norm_lp_one_of_nonneg hc_pos]
    · simp [hrow_succ n]
  have hmem : Memℓp (fun n : ℕ ↦ ∑' k : ℕ, endpointHilbertMatrix μ n k * c k) 1 := by
    rw [hd_eq, memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    refine (hasSum_ite_eq 0 ‖diracMassOne μ * ‖c‖‖).summable.congr fun n ↦ ?_
    rcases n with _ | n <;> simp
  refine ⟨hsum, hmem, ?_⟩
  let d : lp (fun _ : ℕ ↦ ℝ) 1 :=
    ⟨fun n : ℕ ↦ ∑' k : ℕ, endpointHilbertMatrix μ n k * c k, hmem⟩
  change ‖d‖ ≤ diracMassOne μ * ‖c‖
  rw [norm_lp_one_of_nonneg (fun n ↦ tsum_nonneg fun k ↦
    mul_nonneg (endpointHilbertMatrix_nonneg μ n k) (hc_pos k))]
  change (∑' n : ℕ, ∑' k : ℕ, endpointHilbertMatrix μ n k * c k) ≤ diracMassOne μ * ‖c‖
  rw [hd_eq, tsum_ite_eq]

/-- When `diracMassZero μ = 0`, `endpointHilbertMatrix μ` induces a bounded linear operator on
`ℓ^1`. -/
theorem isBoundedLpMatrixOp_endpointHilbertMatrix_one_of_diracMassZero_eq_zero
    {μ : MeasureTheory.Measure unitInterval} (hc₀ : diracMassZero μ = 0) :
    IsBoundedLpMatrixOp (endpointHilbertMatrix μ) 1 :=
  (exists_isBoundedLpMatrixOp_endpointHilbertMatrix_one hc₀).1

/-- Row `0` of `endpointHilbertMatrix μ` on `ℓ^1` when `diracMassZero μ = 0` equals
`diracMassOne μ * ∑' k, a k`. -/
theorem lpMatrixOp_endpointHilbertMatrix_one_apply_zero
    {μ : MeasureTheory.Measure unitInterval} (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    lpMatrixOp (endpointHilbertMatrix μ) 1 h a 0 = diracMassOne μ * ∑' k : ℕ, a k := by
  rw [lpMatrixOp_apply, (hasSum_endpointHilbertMatrix_zero_mul μ (summable_of_lp_one a)).tsum_eq,
    hc₀, zero_mul, zero_add]

/-- For `n ≠ 0`, row `n` of `endpointHilbertMatrix μ` on `ℓ^1` vanishes when `diracMassZero μ = 0`.
-/
theorem lpMatrixOp_endpointHilbertMatrix_one_apply_of_ne_zero
    {μ : MeasureTheory.Measure unitInterval} (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) {n : ℕ} (hn : n ≠ 0) :
    lpMatrixOp (endpointHilbertMatrix μ) 1 h a n = 0 := by
  rw [lpMatrixOp_apply, (hasSum_endpointHilbertMatrix_mul_of_ne_zero μ hn a).tsum_eq, hc₀,
    zero_mul]

/-- Successor-index form of `lpMatrixOp_endpointHilbertMatrix_one_apply_of_ne_zero`. -/
theorem lpMatrixOp_endpointHilbertMatrix_one_apply_succ
    {μ : MeasureTheory.Measure unitInterval} (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    lpMatrixOp (endpointHilbertMatrix μ) 1 h a (n + 1) = 0 :=
  lpMatrixOp_endpointHilbertMatrix_one_apply_of_ne_zero hc₀ h a (Nat.succ_ne_zero n)

/-- When `diracMassZero μ = 0`, the exact operator norm of `endpointHilbertMatrix μ` on `ℓ^1` is
`diracMassOne μ`. -/
theorem norm_lpMatrixOp_endpointHilbertMatrix_one
    {μ : MeasureTheory.Measure unitInterval} (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) 1) :
    ‖lpMatrixOp (endpointHilbertMatrix μ) 1 h‖ = diracMassOne μ := by
  refine le_antisymm (exists_isBoundedLpMatrixOp_endpointHilbertMatrix_one hc₀).2 ?_
  let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  have he0_nonneg : ∀ k : ℕ, 0 ≤ e0 k := fun k ↦ by
    dsimp only [e0]
    rw [lp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have he0_tsum : (∑' k : ℕ, e0 k) = 1 := by
    have heq : (e0 : ℕ → ℝ) = fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; dsimp only [e0]; rw [lp.single_apply, Pi.single_apply]
    rw [heq, tsum_ite_eq]
  have he0_norm : ‖e0‖ = 1 := by rw [norm_lp_one_of_nonneg he0_nonneg, he0_tsum]
  let b := lpMatrixOp (endpointHilbertMatrix μ) 1 h e0
  have hb_eq : (b : ℕ → ℝ) = fun n : ℕ ↦ if n = 0 then diracMassOne μ else 0 := by
    ext n
    rcases n with _ | n
    · simp only [↓reduceIte, b, lpMatrixOp_endpointHilbertMatrix_one_apply_zero hc₀ h e0,
        he0_tsum, mul_one]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, b]
      exact lpMatrixOp_endpointHilbertMatrix_one_apply_succ hc₀ h e0 n
  have hb_norm : ‖b‖ = diracMassOne μ := by
    rw [norm_lp_one_eq_tsum_abs, hb_eq]
    have habs : (fun n : ℕ ↦ |if n = 0 then diracMassOne μ else 0|) =
        fun n : ℕ ↦ if n = 0 then diracMassOne μ else 0 := by
      ext n; rcases n with _ | n <;> simp [abs_of_nonneg (diracMassOne_nonneg μ)]
    rw [habs, tsum_ite_eq]
  calc
    diracMassOne μ = ‖b‖ := hb_norm.symm
    _ ≤ ‖lpMatrixOp (endpointHilbertMatrix μ) 1 h‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm _ e0
    _ = ‖lpMatrixOp (endpointHilbertMatrix μ) 1 h‖ := by rw [he0_norm, mul_one]

private lemma generalizedHilbertNormENNReal_restrict_Ioo_one
    (μ : MeasureTheory.Measure unitInterval) :
    generalizedHilbertNormENNReal (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 =
      ∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal ((t : ℝ)⁻¹) ∂μ := by
  rw [generalizedHilbertNormENNReal_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [generalizedHilbertWeight_one, ENNReal.ofReal_inv_of_pos ht.1]

/-- When `diracMassZero μ = 0`, `generalizedHilbertMatrix μ` induces a bounded operator on `ℓ^1`
if and only if `∫⁻ t in Set.Ioc 0 1, t⁻¹ ∂μ < ⊤`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1 ↔
      (∫⁻ t in Set.Ioc (0 : unitInterval) 1, (ENNReal.ofReal (t : ℝ))⁻¹ ∂μ) < ⊤ := by
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint,
    and_iff_left (isBoundedLpMatrixOp_endpointHilbertMatrix_one_of_diracMassZero_eq_zero hc₀),
    interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict,
    isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) 1,
    generalizedHilbertNormENNReal_restrict_Ioo_one,
    setLIntegral_Ioc_inv_eq_Ioo_add, ENNReal.add_lt_top,
    and_iff_left (measure_lt_top μ {(1 : unitInterval)})]

/-- Equivalence between real Bochner `IntegrableOn` of `t ↦ 1 / t` on `(0, 1]` and finiteness of
the extended-real Lebesgue integral `∫⁻ t in Set.Ioc 0 1, t⁻¹ ∂μ`. -/
theorem integrableOn_Ioc_one_div_iff
    (μ : MeasureTheory.Measure unitInterval) :
    MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
        (Set.Ioc (0 : unitInterval) 1) μ ↔
      (∫⁻ t in Set.Ioc (0 : unitInterval) 1, (ENNReal.ofReal (t : ℝ))⁻¹ ∂μ) < ⊤ := by
  have hmeas : AEStronglyMeasurable (fun t : unitInterval ↦ 1 / (t : ℝ))
      (μ.restrict (Set.Ioc (0 : unitInterval) 1)) :=
    (measurable_const.div measurable_subtype_coe).aestronglyMeasurable
  rw [IntegrableOn, Integrable, and_iff_right hmeas, hasFiniteIntegral_iff_norm]
  refine Eq.to_iff (congrArg (· < ⊤) ?_)
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : 0 < (t : ℝ) := ht.1
  rw [Real.norm_of_nonneg (by positivity), one_div, ENNReal.ofReal_inv_of_pos ht0]

/-- Real Bochner `IntegrableOn` characterization of boundedness of `generalizedHilbertMatrix μ` on
`ℓ^1` when `diracMassZero μ = 0`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff_integrableOn
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1 ↔
      MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
        (Set.Ioc (0 : unitInterval) 1) μ := by
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff hc₀, integrableOn_Ioc_one_div_iff]

/-- When `t ↦ 1 / t` is `μ`-integrable on `(0, 1]`, its Bochner integral over `(0, 1]` splits as
`(∫ t in Set.Ioo 0 1, 1 / t ∂μ) + diracMassOne μ`. -/
theorem setIntegral_Ioc_one_div_eq_Ioo_add
    {μ : MeasureTheory.Measure unitInterval}
    (hf : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
      (Set.Ioc (0 : unitInterval) 1) μ) :
    (∫ t in Set.Ioc (0 : unitInterval) 1, 1 / (t : ℝ) ∂μ) =
      (∫ t in Set.Ioo (0 : unitInterval) 1, 1 / (t : ℝ) ∂μ) + diracMassOne μ := by
  have hIoc : Set.Ioc (0 : unitInterval) 1 =
      Set.Ioo (0 : unitInterval) 1 ∪ {(1 : unitInterval)} := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · exact Or.inr rfl
      · exact Or.inl ⟨ht0, ht1'⟩
    · rintro (⟨ht0, ht1⟩ | rfl)
      · exact ⟨ht0, ht1.le⟩
      · exact ⟨zero_lt_one, le_rfl⟩
  have hd : Disjoint (Set.Ioo (0 : unitInterval) 1) {(1 : unitInterval)} := by simp
  have hf_Ioo : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
      (Set.Ioo (0 : unitInterval) 1) μ :=
    hf.mono_set (by rw [hIoc]; exact Set.subset_union_left)
  have hf_one : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
      {(1 : unitInterval)} μ :=
    hf.mono_set (by rw [hIoc]; exact Set.subset_union_right)
  have hsing : (∫ t in {(1 : unitInterval)}, 1 / (t : ℝ) ∂μ) = diracMassOne μ := by
    have hcongr : (∫ t in {(1 : unitInterval)}, 1 / (t : ℝ) ∂μ) =
        ∫ _ in {(1 : unitInterval)}, (1 : ℝ) ∂μ :=
      setIntegral_congr_fun (measurableSet_singleton _) fun t ht ↦ by
        rw [Set.mem_singleton_iff.mp ht, Set.Icc.coe_one, div_one]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, diracMassOne_def]
  rw [hIoc, setIntegral_union hd (measurableSet_singleton _) hf_Ioo hf_one, hsing]

private theorem lpMatrixOp_interiorHilbertMatrix_apply_eq_setIntegral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h_int : IsBoundedLpMatrixOp (interiorHilbertMatrix μ) p)
    (a : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    lpMatrixOp (interiorHilbertMatrix μ) p h_int a n =
      ∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a n t ∂μ := by
  have h_restr : IsBoundedLpMatrixOp
      (generalizedHilbertMatrix (μ.restrict (Set.Ioo (0 : unitInterval) 1))) p := by
    rwa [← interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict]
  have hN : generalizedHilbertNormENNReal (μ.restrict (Set.Ioo (0 : unitInterval) 1)) p < ⊤ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) p).mp h_restr
  rw [lpMatrixOp_apply, congrFun (interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict μ) n,
    tsum_generalizedHilbertMatrix_mul_eq_integral
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) hN a n]

/-- Row `0` formula for `generalizedHilbertMatrix μ` on `ℓ^1` when `diracMassZero μ = 0`:
`(C^μ a)_0 = (∫ t in (0, 1), e_0(t) ∂μ) + c_1 * ∑' k, a k`. -/
theorem lpMatrixOp_generalizedHilbertMatrix_one_apply_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    lpMatrixOp (generalizedHilbertMatrix μ) 1 h a 0 =
      (∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a 0 t ∂μ) +
        diracMassOne μ * ∑' k : ℕ, a k := by
  rw [lpMatrixOp_generalizedHilbertMatrix_eq_interior_add_endpoint h]
  simp only [add_apply, lp.coeFn_add, Pi.add_apply]
  rw [lpMatrixOp_interiorHilbertMatrix_apply_eq_setIntegral _ a 0,
    lpMatrixOp_endpointHilbertMatrix_one_apply_zero hc₀ _ a]

/-- For entrywise nonnegative sequences `a ∈ ℓ^1` with `diracMassZero μ = 0`, row `0` of
`generalizedHilbertMatrix μ` equals `(∫ t in (0, 1), e_0(t) ∂μ) + c_1 * ‖a‖`. -/
theorem lpMatrixOp_generalizedHilbertMatrix_one_apply_zero_of_nonneg
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1)
    {a : lp (fun _ : ℕ ↦ ℝ) 1} (ha : ∀ k, 0 ≤ a k) :
    lpMatrixOp (generalizedHilbertMatrix μ) 1 h a 0 =
      (∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a 0 t ∂μ) +
        diracMassOne μ * ‖a‖ := by
  rw [lpMatrixOp_generalizedHilbertMatrix_one_apply_zero hc₀ h a, norm_lp_one_of_nonneg ha]

/-- For `n ≠ 0` (`n ≥ 1`) and `diracMassZero μ = 0`, row `n` of `generalizedHilbertMatrix μ` on
`ℓ^1` equals the open-interval Bochner integral `∫ t in (0, 1), e_n(t) ∂μ`. -/
theorem lpMatrixOp_generalizedHilbertMatrix_one_apply_of_ne_zero
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) {n : ℕ} (hn : n ≠ 0) :
    lpMatrixOp (generalizedHilbertMatrix μ) 1 h a n =
      ∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a n t ∂μ := by
  rw [lpMatrixOp_generalizedHilbertMatrix_eq_interior_add_endpoint h]
  simp only [add_apply, lp.coeFn_add, Pi.add_apply]
  rw [lpMatrixOp_interiorHilbertMatrix_apply_eq_setIntegral _ a n,
    lpMatrixOp_endpointHilbertMatrix_one_apply_of_ne_zero hc₀ _ a hn, add_zero]

/-- Successor-index specialization of `lpMatrixOp_generalizedHilbertMatrix_one_apply_of_ne_zero`.
-/
theorem lpMatrixOp_generalizedHilbertMatrix_one_apply_succ
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    lpMatrixOp (generalizedHilbertMatrix μ) 1 h a (n + 1) =
      ∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a (n + 1) t ∂μ :=
  lpMatrixOp_generalizedHilbertMatrix_one_apply_of_ne_zero hc₀ h a (Nat.succ_ne_zero n)

private lemma generalizedHilbertNorm_one_eq_restrict_add_diracMassOne
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1) :
    generalizedHilbertNorm μ 1 =
      generalizedHilbertNorm (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 +
        diracMassOne μ := by
  have h0 : μ {(0 : unitInterval)} = 0 := (diracMassZero_eq_zero_iff μ).mp hc₀
  have hIoc_lt :
      (∫⁻ t in Set.Ioc (0 : unitInterval) 1, (ENNReal.ofReal (t : ℝ))⁻¹ ∂μ) < ⊤ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff hc₀).mp h
  have hIoo_lt :
      generalizedHilbertNormENNReal (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 < ⊤ := by
    rw [generalizedHilbertNormENNReal_restrict_Ioo_one]
    rw [setLIntegral_Ioc_inv_eq_Ioo_add, ENNReal.add_lt_top] at hIoc_lt
    exact hIoc_lt.1
  rw [generalizedHilbertNorm_def, generalizedHilbertNormENNReal_one_of_measure_zero h0,
    setLIntegral_Ioc_inv_eq_Ioo_add, ← generalizedHilbertNormENNReal_restrict_Ioo_one,
    ← ofReal_diracMassOne μ,
    ENNReal.toReal_add hIoo_lt.ne ENNReal.ofReal_ne_top,
    ← generalizedHilbertNorm_def, ENNReal.toReal_ofReal (diracMassOne_nonneg μ)]

/-- Exact operator norm on `ℓ^1` when `diracMassZero μ = 0`: whenever `generalizedHilbertMatrix μ`
is bounded on `ℓ^1`, its operator norm equals `generalizedHilbertNorm μ 1`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_one
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) 1 h‖ = generalizedHilbertNorm μ 1 := by
  let h_pair := (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ 1).mp h
  have h_restr : IsBoundedLpMatrixOp
      (generalizedHilbertMatrix (μ.restrict (Set.Ioo (0 : unitInterval) 1))) 1 :=
    interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict μ ▸ h_pair.1
  have h_int_norm :
      ‖lpMatrixOp (interiorHilbertMatrix μ) 1 h_pair.1‖ =
        generalizedHilbertNorm (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 := by
    have heq : lpMatrixOp (interiorHilbertMatrix μ) 1 h_pair.1 =
        lpMatrixOp (generalizedHilbertMatrix (μ.restrict (Set.Ioo (0 : unitInterval) 1))) 1
          h_restr := by
      refine lpMatrixOp_eq_of_tendsto h_pair.1 fun c n ↦ ?_
      rw [interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict]
      exact lpMatrixOp_tendsto h_restr c n
    rw [heq]
    exact norm_lpMatrixOp_generalizedHilbertMatrix
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) 1 h_restr
  have h_upper : ‖lpMatrixOp (generalizedHilbertMatrix μ) 1 h‖ ≤ generalizedHilbertNorm μ 1 := by
    rw [lpMatrixOp_generalizedHilbertMatrix_eq_interior_add_endpoint h,
      generalizedHilbertNorm_one_eq_restrict_add_diracMassOne hc₀ h]
    exact (norm_add_le _ _).trans_eq
      (congrArg₂ (· + ·) h_int_norm (norm_lpMatrixOp_endpointHilbertMatrix_one hc₀ h_pair.2))
  refine le_antisymm h_upper ?_
  let T := lpMatrixOp (generalizedHilbertMatrix μ) 1 h
  have hc₁_le_T : diracMassOne μ ≤ ‖T‖ := by
    let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
    have he0_nonneg : ∀ k : ℕ, 0 ≤ e0 k := fun k ↦ by
      dsimp only [e0]; rw [lp.single_apply, Pi.single_apply]; split_ifs <;> norm_num
    have he0_norm : ‖e0‖ = 1 := by
      rw [norm_lp_one_of_nonneg he0_nonneg]
      have heq : (e0 : ℕ → ℝ) = fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
        ext k; dsimp only [e0]; rw [lp.single_apply, Pi.single_apply]
      rw [heq, tsum_ite_eq]
    have hI0_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval e0 0 t ∂μ :=
      integral_nonneg fun t ↦ hilbertRowEval_nonneg he0_nonneg 0 t
    have hb0 : diracMassOne μ ≤ (T e0) 0 := by
      dsimp only [T]
      rw [lpMatrixOp_generalizedHilbertMatrix_one_apply_zero_of_nonneg hc₀ h he0_nonneg,
        he0_norm, mul_one]
      linarith
    have hb_nonneg : ∀ n : ℕ, 0 ≤ (T e0) n := fun n ↦ by
      dsimp only [T]; rw [lpMatrixOp_apply]
      exact tsum_nonneg fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (he0_nonneg k)
    have h0_le_norm : (T e0) 0 ≤ ‖T e0‖ := by
      rw [norm_lp_one_of_nonneg hb_nonneg, (summable_of_lp_one (T e0)).tsum_eq_zero_add]
      have htail0 : 0 ≤ ∑' n : ℕ, (T e0) (n + 1) := tsum_nonneg fun n ↦ hb_nonneg (n + 1)
      linarith
    calc
      diracMassOne μ ≤ ‖T e0‖ := hb0.trans h0_le_norm
      _ ≤ ‖T‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm T e0
      _ = ‖T‖ := by rw [he0_norm, mul_one]
  have hdiff_nonneg : 0 ≤ ‖T‖ - diracMassOne μ := sub_nonneg.mpr hc₁_le_T
  have hIoo_lt :
      generalizedHilbertNormENNReal (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 < ⊤ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) 1).mp h_restr
  have hweight_le :
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        generalizedHilbertWeight (ENNReal.ofReal (1 : ℝ)) t ∂μ) ≤
        ENNReal.ofReal (‖T‖ - diracMassOne μ) := by
    refine setLIntegral_Ioo_generalizedHilbertWeight_le_of_forall_Icc
      fun {δ η} hδ0 hδ1 hη0 hη1 ↦ ?_
    have : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr le_rfl⟩
    obtain ⟨a_r, ha_pos, ha_norm_ne0, htest⟩ :=
      exists_nonneg_lp_test_seq_lower_bound (μ := μ) (p := 1) le_rfl hδ0 hδ1 hη0 hη1
    let a : lp (fun _ : ℕ ↦ ℝ) 1 :=
      ⟨a_r, (congrArg (Memℓp (a_r : ℕ → ℝ)) ENNReal.ofReal_one).mp (lp.memℓp a_r)⟩
    have ha0 : ∀ m : ℕ, 0 ≤ a m := fun m ↦ (ha_pos m).le
    have ha_norm_eq : ‖a‖ = ‖a_r‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (p := ENNReal.ofReal 1)
          (by rw [ENNReal.toReal_ofReal zero_le_one]; exact zero_lt_one),
        ENNReal.toReal_ofReal zero_le_one]
      simp [a]
    let I : ℕ → ℝ := fun n ↦ ∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a n t ∂μ
    have hI_nonneg : ∀ n : ℕ, 0 ≤ I n := fun n ↦
      integral_nonneg fun t ↦ hilbertRowEval_nonneg ha0 n t
    have hI_lint : ∀ n : ℕ,
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal (hilbertRowEval a_r n t) ∂μ) =
          ENNReal.ofReal (I n) := fun n ↦ by
      have hint := integrable_hilbertRowEval
        (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) hIoo_lt a n
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t ↦ hilbertRowEval_nonneg ha0 n t)).symm
    let b := T a
    have hb_zero : b 0 = I 0 + diracMassOne μ * ‖a‖ :=
      lpMatrixOp_generalizedHilbertMatrix_one_apply_zero_of_nonneg hc₀ h ha0
    have hb_succ : ∀ n : ℕ, b (n + 1) = I (n + 1) :=
      lpMatrixOp_generalizedHilbertMatrix_one_apply_succ hc₀ h a
    have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := fun n ↦ by
      rcases n with _ | n
      · rw [hb_zero]
        exact add_nonneg (hI_nonneg 0) (mul_nonneg (diracMassOne_nonneg μ) (norm_nonneg a))
      · rw [hb_succ n]
        exact hI_nonneg (n + 1)
    have hb_sum : Summable (b : ℕ → ℝ) := summable_of_lp_one b
    have hI_tail_sum : Summable (fun n : ℕ ↦ I (n + 1)) :=
      ((summable_nat_add_iff 1).mpr hb_sum).congr hb_succ
    have hI_sum : Summable I := (summable_nat_add_iff 1).mp hI_tail_sum
    have hb_norm_eq : ‖b‖ = (∑' n : ℕ, I n) + diracMassOne μ * ‖a‖ := by
      rw [norm_lp_one_of_nonneg hb_nonneg, hb_sum.tsum_eq_zero_add, hb_zero,
        hI_sum.tsum_eq_zero_add]
      have htail_eq : (∑' n : ℕ, b (n + 1)) = ∑' n : ℕ, I (n + 1) := tsum_congr hb_succ
      rw [htail_eq]
      ring
    have htsum_I_le : (∑' n : ℕ, I n) ≤ (‖T‖ - diracMassOne μ) * ‖a_r‖ := by
      have hle_op : ‖b‖ ≤ ‖T‖ * ‖a‖ := ContinuousLinearMap.le_opNorm T a
      rw [hb_norm_eq, ha_norm_eq] at hle_op
      linarith
    have htsum_ennreal :
        (∑' n : ℕ,
          (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
            ENNReal.ofReal (hilbertRowEval a_r n t) ∂μ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
          ENNReal.ofReal (‖T‖ - diracMassOne μ) * ENNReal.ofReal ‖a_r‖ := by
      simp only [one_div_one, ENNReal.rpow_one, hI_lint]
      rw [← ENNReal.ofReal_tsum_of_nonneg hI_nonneg hI_sum,
        ← ENNReal.ofReal_mul hdiff_nonneg]
      exact ENNReal.ofReal_le_ofReal htsum_I_le
    have hnorm_pos : 0 < ‖a_r‖ := lt_of_le_of_ne (norm_nonneg a_r) ha_norm_ne0.symm
    have ha_ne0 : ENNReal.ofReal ‖a_r‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hnorm_pos).ne'
    exact (ENNReal.mul_le_mul_iff_left ha_ne0 ENNReal.ofReal_ne_top).mp
      (htest.trans htsum_ennreal)
  rw [ENNReal.ofReal_one, ← generalizedHilbertNormENNReal_def] at hweight_le
  have hrestr_le :
      generalizedHilbertNorm (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 ≤
        ‖T‖ - diracMassOne μ := by
    rw [generalizedHilbertNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal hdiff_nonneg hweight_le
  rw [generalizedHilbertNorm_one_eq_restrict_add_diracMassOne hc₀ h]
  linarith

/-- Explicit split formula `(∫ t in (0, 1), 1 / t ∂μ) + diracMassOne μ` for the operator norm of
`generalizedHilbertMatrix μ` on `ℓ^1` when `diracMassZero μ = 0`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_one_eq_setIntegral_Ioo_add
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) 1 h‖ =
      (∫ t in Set.Ioo (0 : unitInterval) 1, 1 / (t : ℝ) ∂μ) + diracMassOne μ := by
  have h_restr : IsBoundedLpMatrixOp
      (generalizedHilbertMatrix (μ.restrict (Set.Ioo (0 : unitInterval) 1))) 1 := by
    rw [← interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict]
    exact ((isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_interior_and_endpoint μ 1).mp h).1
  have hIoo_lt :
      generalizedHilbertNormENNReal (μ.restrict (Set.Ioo (0 : unitInterval) 1)) 1 < ⊤ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) 1).mp h_restr
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_one hc₀ h,
    generalizedHilbertNorm_one_eq_restrict_add_diracMassOne hc₀ h,
    generalizedHilbertNorm_eq_integral
      (restrict_Ioo_singleton_zero μ) (restrict_Ioo_singleton_one μ) hIoo_lt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp

/-- Set-integral formula `∫ t in (0, 1], 1 / t ∂μ` for the operator norm of
`generalizedHilbertMatrix μ` on `ℓ^1` when `diracMassZero μ = 0`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_one_eq_setIntegral_Ioc
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₀ : diracMassZero μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) 1) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) 1 h‖ =
      ∫ t in Set.Ioc (0 : unitInterval) 1, 1 / (t : ℝ) ∂μ := by
  have hf : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
      (Set.Ioc (0 : unitInterval) 1) μ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff_integrableOn hc₀).mp h
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_one_eq_setIntegral_Ioo_add hc₀ h,
    setIntegral_Ioc_one_div_eq_Ioo_add hf]

/-! ### Section 4: The `p = ⊤, c₁ = 0` regime — row representation and `[0, 1)` norm formulas -/

/-- When `diracMassOne μ = 0`, every row `n` of `endpointHilbertMatrix μ` applied to any real
sequence `a` sums to `diracMassZero μ * a 0`. -/
theorem hasSum_endpointHilbertMatrix_mul_of_diracMassOne_eq_zero
    {μ : MeasureTheory.Measure unitInterval} (hc₁ : diracMassOne μ = 0)
    (n : ℕ) (a : ℕ → ℝ) :
    HasSum (fun k : ℕ ↦ endpointHilbertMatrix μ n k * a k) (diracMassZero μ * a 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine (hasSum_ite_eq 0 (diracMassZero μ * a 0)).congr_fun fun k ↦ ?_
    rcases k with _ | k
    · simp [hc₁]
    · simp [hc₁]
  · exact hasSum_endpointHilbertMatrix_mul_of_ne_zero μ hn a

private theorem exists_isBoundedLpMatrixOp_endpointHilbertMatrix_top
    {μ : MeasureTheory.Measure unitInterval} (hc₁ : diracMassOne μ = 0) :
    ∃ h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) ⊤,
      ‖lpMatrixOp (endpointHilbertMatrix μ) ⊤ h‖ ≤ diracMassZero μ := by
  refine isBoundedLpMatrixOp_of_nonneg (endpointHilbertMatrix_nonneg μ) (diracMassZero_nonneg μ)
    fun c hc_pos ↦ ?_
  have hhas : ∀ n : ℕ, HasSum (fun k : ℕ ↦ endpointHilbertMatrix μ n k * c k)
      (diracMassZero μ * c 0) :=
    fun n ↦ hasSum_endpointHilbertMatrix_mul_of_diracMassOne_eq_zero hc₁ n c
  have hsum : ∀ n : ℕ, Summable (fun k : ℕ ↦ endpointHilbertMatrix μ n k * c k) :=
    fun n ↦ (hhas n).summable
  have hd_eq : (fun n : ℕ ↦ ∑' k : ℕ, endpointHilbertMatrix μ n k * c k) =
      fun _ : ℕ ↦ diracMassZero μ * c 0 :=
    funext fun n ↦ (hhas n).tsum_eq
  have hc0_le : c 0 ≤ ‖c‖ := by
    have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero c 0
    rwa [Real.norm_of_nonneg (hc_pos 0)] at h0
  have hval_le : diracMassZero μ * c 0 ≤ diracMassZero μ * ‖c‖ :=
    mul_le_mul_of_nonneg_left hc0_le (diracMassZero_nonneg μ)
  have hval_nonneg : 0 ≤ diracMassZero μ * c 0 :=
    mul_nonneg (diracMassZero_nonneg μ) (hc_pos 0)
  have hmem : Memℓp (fun n : ℕ ↦ ∑' k : ℕ, endpointHilbertMatrix μ n k * c k) ⊤ := by
    rw [hd_eq, memℓp_infty_iff]
    refine ⟨diracMassZero μ * ‖c‖, Set.forall_mem_range.2 fun _ ↦ ?_⟩
    rwa [Real.norm_of_nonneg hval_nonneg]
  refine ⟨hsum, hmem, lp.norm_le_of_forall_le
    (mul_nonneg (diracMassZero_nonneg μ) (norm_nonneg c)) fun n ↦ ?_⟩
  change ‖∑' k : ℕ, endpointHilbertMatrix μ n k * c k‖ ≤ diracMassZero μ * ‖c‖
  rw [(hhas n).tsum_eq, Real.norm_of_nonneg hval_nonneg]
  exact hval_le

/-- When `diracMassOne μ = 0`, `endpointHilbertMatrix μ` induces a bounded linear operator on
`ℓ^∞`. -/
theorem isBoundedLpMatrixOp_endpointHilbertMatrix_top_of_diracMassOne_eq_zero
    {μ : MeasureTheory.Measure unitInterval} (hc₁ : diracMassOne μ = 0) :
    IsBoundedLpMatrixOp (endpointHilbertMatrix μ) ⊤ :=
  (exists_isBoundedLpMatrixOp_endpointHilbertMatrix_top hc₁).1

/-- When `diracMassOne μ = 0`, each coordinate of `endpointHilbertMatrix μ` on `ℓ^∞` equals
`diracMassZero μ * a 0`. -/
theorem lpMatrixOp_endpointHilbertMatrix_top_apply
    {μ : MeasureTheory.Measure unitInterval} (hc₁ : diracMassOne μ = 0)
    (h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) ⊤)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    lpMatrixOp (endpointHilbertMatrix μ) ⊤ h a n = diracMassZero μ * a 0 := by
  rw [lpMatrixOp_apply,
    (hasSum_endpointHilbertMatrix_mul_of_diracMassOne_eq_zero hc₁ n a).tsum_eq]

/-- When `diracMassOne μ = 0`, the exact operator norm of `endpointHilbertMatrix μ` on `ℓ^∞` is
`diracMassZero μ`. -/
theorem norm_lpMatrixOp_endpointHilbertMatrix_top
    {μ : MeasureTheory.Measure unitInterval} (hc₁ : diracMassOne μ = 0)
    (h : IsBoundedLpMatrixOp (endpointHilbertMatrix μ) ⊤) :
    ‖lpMatrixOp (endpointHilbertMatrix μ) ⊤ h‖ = diracMassZero μ := by
  refine le_antisymm (exists_isBoundedLpMatrixOp_endpointHilbertMatrix_top hc₁).2 ?_
  let c : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ⟨fun _ : ℕ ↦ 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩
  have hc_norm : ‖c‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [c]
  calc
    diracMassZero μ = lpMatrixOp (endpointHilbertMatrix μ) ⊤ h c 0 := by
      rw [lpMatrixOp_endpointHilbertMatrix_top_apply hc₁ h c 0]
      simp [c]
    _ ≤ ‖lpMatrixOp (endpointHilbertMatrix μ) ⊤ h c 0‖ := le_abs_self _
    _ ≤ ‖lpMatrixOp (endpointHilbertMatrix μ) ⊤ h c‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0
    _ ≤ ‖lpMatrixOp (endpointHilbertMatrix μ) ⊤ h‖ * ‖c‖ :=
      ContinuousLinearMap.le_opNorm _ c
    _ ≤ ‖lpMatrixOp (endpointHilbertMatrix μ) ⊤ h‖ :=
      (mul_le_mul_of_nonneg_left hc_norm (norm_nonneg _)).trans_eq (mul_one _)

/-- Equivalence between real Bochner `IntegrableOn` of `t ↦ 1 / (1 - t)` on `[0, 1)` and finiteness
of the extended-real Lebesgue integral `∫⁻ t in Set.Ico 0 1, (1 - t)⁻¹ ∂μ`. -/
theorem integrableOn_Ico_one_div_one_sub_iff
    (μ : MeasureTheory.Measure unitInterval) :
    MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
        (Set.Ico (0 : unitInterval) 1) μ ↔
      (∫⁻ t in Set.Ico (0 : unitInterval) 1, (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂μ) < ⊤ := by
  have hmeas : AEStronglyMeasurable (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
      (μ.restrict (Set.Ico (0 : unitInterval) 1)) :=
    (measurable_const.div (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable
  rw [IntegrableOn, Integrable, and_iff_right hmeas, hasFiniteIntegral_iff_norm]
  refine Eq.to_iff (congrArg (· < ⊤) ?_)
  refine setLIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht.2
  rw [Real.norm_of_nonneg (by positivity), one_div, ENNReal.ofReal_inv_of_pos h1t]

/-- When `t ↦ 1 / (1 - t)` is `μ`-integrable on `[0, 1)`, its Bochner integral over `[0, 1)` splits
as `(∫ t in Set.Ioo 0 1, 1 / (1 - t) ∂μ) + diracMassZero μ`. -/
theorem setIntegral_Ico_one_div_one_sub_eq_Ioo_add
    {μ : MeasureTheory.Measure unitInterval}
    (hf : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
      (Set.Ico (0 : unitInterval) 1) μ) :
    (∫ t in Set.Ico (0 : unitInterval) 1, 1 / (1 - (t : ℝ)) ∂μ) =
      (∫ t in Set.Ioo (0 : unitInterval) 1, 1 / (1 - (t : ℝ)) ∂μ) + diracMassZero μ := by
  have hIco : Set.Ico (0 : unitInterval) 1 =
      Set.Ioo (0 : unitInterval) 1 ∪ {(0 : unitInterval)} := by
    ext t
    simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exact Or.inr rfl
      · exact Or.inl ⟨ht0', ht1⟩
    · rintro (⟨ht0, ht1⟩ | rfl)
      · exact ⟨ht0.le, ht1⟩
      · exact ⟨le_rfl, zero_lt_one⟩
  have hd : Disjoint (Set.Ioo (0 : unitInterval) 1) {(0 : unitInterval)} := by simp
  have hf_Ioo : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
      (Set.Ioo (0 : unitInterval) 1) μ :=
    hf.mono_set (by rw [hIco]; exact Set.subset_union_left)
  have hf_zero : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
      {(0 : unitInterval)} μ :=
    hf.mono_set (by rw [hIco]; exact Set.subset_union_right)
  have hsing : (∫ t in {(0 : unitInterval)}, 1 / (1 - (t : ℝ)) ∂μ) = diracMassZero μ := by
    have hcongr : (∫ t in {(0 : unitInterval)}, 1 / (1 - (t : ℝ)) ∂μ) =
        ∫ _ in {(0 : unitInterval)}, (1 : ℝ) ∂μ :=
      setIntegral_congr_fun (measurableSet_singleton _) fun t ht ↦ by
        rw [Set.mem_singleton_iff.mp ht, Set.Icc.coe_zero, sub_zero, div_one]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, diracMassZero_def]
  rw [hIco, setIntegral_union hd (measurableSet_singleton _) hf_Ioo hf_zero, hsing]

/-- When `diracMassOne μ = 0`, `generalizedHilbertMatrix μ` induces a bounded operator on `ℓ^∞`
if and only if `∫⁻ t in Set.Ico 0 1, (1 - t)⁻¹ ∂μ < ⊤`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_setLIntegral_Ico
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₁ : diracMassOne μ = 0) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤ ↔
      (∫⁻ t in Set.Ico (0 : unitInterval) 1, (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂μ) < ⊤ := by
  have h1 : μ {(1 : unitInterval)} = 0 := (diracMassOne_eq_zero_iff μ).mp hc₁
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff h1,
    generalizedHilbertNormENNReal_top_of_measure_one h1]

/-- Real Bochner `IntegrableOn` characterization of boundedness of `generalizedHilbertMatrix μ` on
`ℓ^∞` when `diracMassOne μ = 0`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_integrableOn
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₁ : diracMassOne μ = 0) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤ ↔
      MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
        (Set.Ico (0 : unitInterval) 1) μ := by
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_setLIntegral_Ico hc₁,
    integrableOn_Ico_one_div_one_sub_iff]

/-- Row formula for `generalizedHilbertMatrix μ` on `ℓ^∞` when `diracMassOne μ = 0`:
`(C^μ a)_n = (∫ t in (0, 1), e_n(t) ∂μ) + c_0 * a 0`. -/
theorem lpMatrixOp_generalizedHilbertMatrix_top_apply
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₁ : diracMassOne μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h a n =
      (∫ t in Set.Ioo (0 : unitInterval) 1, hilbertRowEval a n t ∂μ) +
        diracMassZero μ * a 0 := by
  rw [lpMatrixOp_generalizedHilbertMatrix_eq_interior_add_endpoint h]
  simp only [add_apply, lp.coeFn_add, Pi.add_apply]
  rw [lpMatrixOp_interiorHilbertMatrix_apply_eq_setIntegral _ a n,
    lpMatrixOp_endpointHilbertMatrix_top_apply hc₁ _ a n]

/-- Set-integral formula `∫ t in [0, 1), 1 / (1 - t) ∂μ` for the operator norm of
`generalizedHilbertMatrix μ` on `ℓ^∞` when `diracMassOne μ = 0`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_setIntegral_Ico
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₁ : diracMassOne μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ =
      ∫ t in Set.Ico (0 : unitInterval) 1, 1 / (1 - (t : ℝ)) ∂μ := by
  have h1 : μ {(1 : unitInterval)} = 0 := (diracMassOne_eq_zero_iff μ).mp hc₁
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_integral h1 h, ← setIntegral_univ]
  refine setIntegral_congr_set ?_
  filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
  simp only [Set.mem_univ, Set.mem_Ico, true_iff]
  exact ⟨t.2.1, ht1⟩

/-- Explicit split formula `(∫ t in (0, 1), 1 / (1 - t) ∂μ) + diracMassZero μ` for the operator
norm of `generalizedHilbertMatrix μ` on `ℓ^∞` when `diracMassOne μ = 0`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_setIntegral_Ioo_add
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₁ : diracMassOne μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ =
      (∫ t in Set.Ioo (0 : unitInterval) 1, 1 / (1 - (t : ℝ)) ∂μ) + diracMassZero μ := by
  have hf : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
      (Set.Ico (0 : unitInterval) 1) μ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_integrableOn hc₁).mp h
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_setIntegral_Ico hc₁ h,
    setIntegral_Ico_one_div_one_sub_eq_Ioo_add hf]

/-- On any constant sequence `a_k = c` in `ℓ^∞` with `diracMassOne μ = 0`, every coordinate of
`lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h a` equals `(∫ t in [0, 1), 1 / (1 - t) ∂μ) * a n`. -/
theorem lpMatrixOp_generalizedHilbertMatrix_top_apply_of_const
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (hc₁ : diracMassOne μ = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤)
    {a : lp (fun _ : ℕ ↦ ℝ) ⊤} {c : ℝ} (ha : ∀ k : ℕ, a k = c) (n : ℕ) :
    lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h a n =
      (∫ t in Set.Ico (0 : unitInterval) 1, 1 / (1 - (t : ℝ)) ∂μ) * a n := by
  have hf : MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
      (Set.Ico (0 : unitInterval) 1) μ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_integrableOn hc₁).mp h
  rw [lpMatrixOp_generalizedHilbertMatrix_top_apply hc₁ h a n, ha 0, ha n,
    setIntegral_Ico_one_div_one_sub_eq_Ioo_add hf, add_mul]
  congr 1
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ha_eq : (a : ℕ → ℝ) = fun _ : ℕ ↦ c := funext ha
  rw [hilbertRowEval_apply, ha_eq, tsum_mul_right, tsum_bernsteinKernel_right n ht.2, one_div]

/-! ### Section 5: Main endpoint-atom classification and unified all-measures synthesis -/

private lemma diracMassZero_eq_zero_of_isBounded
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    diracMassZero μ = 0 := by
  by_contra hc₀_ne
  exact not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero hc₀_ne hptop h

private lemma diracMassOne_eq_zero_of_isBounded
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    diracMassOne μ = 0 := by
  by_contra hc₁_ne
  exact not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero hc₁_ne hp1 h

/-- When `0 < |diracMassZero μ| + |diracMassOne μ|` and `1 ≤ p < ∞`, boundedness of
`generalizedHilbertMatrix μ` on `ℓ^p` forces `diracMassOne μ ≠ 0`, `diracMassZero μ = 0`, and
`p = 1`. -/
theorem diracMass_and_eq_one_of_isBoundedLpMatrixOp
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h_atoms : 0 < |diracMassZero μ| + |diracMassOne μ|)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    diracMassOne μ ≠ 0 ∧ diracMassZero μ = 0 ∧ p = 1 := by
  have hc₀ : diracMassZero μ = 0 := diracMassZero_eq_zero_of_isBounded hptop h
  have hc₁ : diracMassOne μ ≠ 0 :=
    ((pos_abs_diracMassZero_add_abs_diracMassOne_iff μ).mp h_atoms).resolve_left
      (not_not.mpr hc₀)
  have hp1_eq : p = 1 :=
    (eq_or_lt_of_le (Fact.out : 1 ≤ p)).elim Eq.symm fun hp_gt1 ↦
      (not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero hc₁ hp_gt1 h).elim
  exact ⟨hc₁, hc₀, hp1_eq⟩

/-- Complete finite-exponent (`1 ≤ p < ∞`) boundedness classification when
`0 < |diracMassZero μ| + |diracMassOne μ|`: `generalizedHilbertMatrix μ` is bounded on `ℓ^p` if
and only if `diracMassOne μ ≠ 0`, `diracMassZero μ = 0`, `p = 1`, and
`∫⁻ t in (0, 1], t⁻¹ ∂μ < ⊤`. -/
theorem isBoundedLpMatrixOp_of_endpoint_atoms_iff
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h_atoms : 0 < |diracMassZero μ| + |diracMassOne μ|)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p ↔
      diracMassOne μ ≠ 0 ∧ diracMassZero μ = 0 ∧ p = 1 ∧
        (∫⁻ t in Set.Ioc (0 : unitInterval) 1, (ENNReal.ofReal (t : ℝ))⁻¹ ∂μ) < ⊤ := by
  constructor
  · intro h
    obtain ⟨hc₁, hc₀, rfl⟩ := diracMass_and_eq_one_of_isBoundedLpMatrixOp h_atoms hptop h
    exact ⟨hc₁, hc₀, rfl, (isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff hc₀).mp h⟩
  · rintro ⟨_, hc₀, rfl, hIoc⟩
    exact (isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff hc₀).mpr hIoc

/-- Real Bochner `IntegrableOn` variant of `isBoundedLpMatrixOp_of_endpoint_atoms_iff`. -/
theorem isBoundedLpMatrixOp_of_endpoint_atoms_iff_integrableOn
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h_atoms : 0 < |diracMassZero μ| + |diracMassOne μ|)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p ↔
      diracMassOne μ ≠ 0 ∧ diracMassZero μ = 0 ∧ p = 1 ∧
        MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (t : ℝ))
          (Set.Ioc (0 : unitInterval) 1) μ := by
  rw [isBoundedLpMatrixOp_of_endpoint_atoms_iff h_atoms hptop, integrableOn_Ioc_one_div_iff]

/-- Under `0 < |diracMassZero μ| + |diracMassOne μ|` and `1 ≤ p < ∞`, whenever
`generalizedHilbertMatrix μ` is bounded on `ℓ^p`, its operator norm equals
`∫ t in (0, 1], 1 / t ∂μ`. -/
theorem norm_lpMatrixOp_of_endpoint_atoms
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h_atoms : 0 < |diracMassZero μ| + |diracMassOne μ|)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ =
      ∫ t in Set.Ioc (0 : unitInterval) 1, 1 / (t : ℝ) ∂μ := by
  obtain ⟨_, hc₀, rfl, _⟩ := (isBoundedLpMatrixOp_of_endpoint_atoms_iff h_atoms hptop).mp h
  exact norm_lpMatrixOp_generalizedHilbertMatrix_one_eq_setIntegral_Ioc hc₀ h

/-- Complete `p = ∞` boundedness classification when `0 < |diracMassZero μ| + |diracMassOne μ|`:
`generalizedHilbertMatrix μ` is bounded on `ℓ^∞` if and only if `diracMassZero μ ≠ 0`,
`diracMassOne μ = 0`, and `∫⁻ t in [0, 1), (1 - t)⁻¹ ∂μ < ⊤`. -/
theorem isBoundedLpMatrixOp_top_of_endpoint_atoms_iff
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h_atoms : 0 < |diracMassZero μ| + |diracMassOne μ|) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤ ↔
      diracMassZero μ ≠ 0 ∧ diracMassOne μ = 0 ∧
        (∫⁻ t in Set.Ico (0 : unitInterval) 1, (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂μ) < ⊤ := by
  constructor
  · intro h
    have hc₁ : diracMassOne μ = 0 := diracMassOne_eq_zero_of_isBounded ENNReal.one_lt_top h
    have hc₀ : diracMassZero μ ≠ 0 :=
      ((pos_abs_diracMassZero_add_abs_diracMassOne_iff μ).mp h_atoms).resolve_right
        (not_not.mpr hc₁)
    exact ⟨hc₀, hc₁,
      (isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_setLIntegral_Ico hc₁).mp h⟩
  · rintro ⟨_, hc₁, hIco⟩
    exact (isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff_setLIntegral_Ico hc₁).mpr hIco

/-- Real Bochner `IntegrableOn` variant of `isBoundedLpMatrixOp_top_of_endpoint_atoms_iff`. -/
theorem isBoundedLpMatrixOp_top_of_endpoint_atoms_iff_integrableOn
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h_atoms : 0 < |diracMassZero μ| + |diracMassOne μ|) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤ ↔
      diracMassZero μ ≠ 0 ∧ diracMassOne μ = 0 ∧
        MeasureTheory.IntegrableOn (fun t : unitInterval ↦ 1 / (1 - (t : ℝ)))
          (Set.Ico (0 : unitInterval) 1) μ := by
  rw [isBoundedLpMatrixOp_top_of_endpoint_atoms_iff h_atoms,
    integrableOn_Ico_one_div_one_sub_iff]

/-- For any finite Borel measure `μ` on `[0, 1]`, whenever `generalizedHilbertMatrix μ` is bounded
on `ℓ^∞`, its operator norm equals `∫ t in [0, 1), 1 / (1 - t) ∂μ`. -/
theorem norm_lpMatrixOp_top_of_endpoint_atoms
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ =
      ∫ t in Set.Ico (0 : unitInterval) 1, 1 / (1 - (t : ℝ)) ∂μ :=
  norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_setIntegral_Ico
    (diracMassOne_eq_zero_of_isBounded ENNReal.one_lt_top h) h

/-- Unified necessary and sufficient boundedness theorem across ALL finite positive Borel measures
`μ` on `[0, 1]` (with or without endpoint Dirac masses) and ALL exponents `1 ≤ p ≤ ∞`:
`generalizedHilbertMatrix μ` induces a bounded linear operator on `ℓ^p` if and only if
`generalizedHilbertNormENNReal μ p < ⊤`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_all_iff
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p ↔
      generalizedHilbertNormENNReal μ p < ⊤ := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · refine ⟨fun h ↦ (isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff
      ((diracMassOne_eq_zero_iff μ).mp
        (diracMassOne_eq_zero_of_isBounded ENNReal.one_lt_top h))).mp h, fun hN ↦ ?_⟩
    exact (isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff
      (((generalizedHilbertNormENNReal_lt_top_iff μ ⊤).mp hN).2.2 ENNReal.one_lt_top)).mpr hN
  · rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with hp_eq | hp_gt1
    · obtain rfl := hp_eq.symm
      refine ⟨fun h ↦ ?_, fun hN ↦ ?_⟩
      · have hc₀ := diracMassZero_eq_zero_of_isBounded ENNReal.one_ne_top h
        rw [generalizedHilbertNormENNReal_one_of_measure_zero
          ((diracMassZero_eq_zero_iff μ).mp hc₀)]
        exact (isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff hc₀).mp h
      · have h0 := ((generalizedHilbertNormENNReal_lt_top_iff μ 1).mp hN).2.1 ENNReal.one_ne_top
        rw [generalizedHilbertNormENNReal_one_of_measure_zero h0] at hN
        exact (isBoundedLpMatrixOp_generalizedHilbertMatrix_one_iff
          ((diracMassZero_eq_zero_iff μ).mpr h0)).mpr hN
    · refine ⟨fun h ↦ (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
        ((diracMassZero_eq_zero_iff μ).mp (diracMassZero_eq_zero_of_isBounded hptop h))
        ((diracMassOne_eq_zero_iff μ).mp (diracMassOne_eq_zero_of_isBounded hp_gt1 h)) p).mp h,
        fun hN ↦ ?_⟩
      obtain ⟨_, h0_imp, h1_imp⟩ := (generalizedHilbertNormENNReal_lt_top_iff μ p).mp hN
      exact (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
        (h0_imp hptop) (h1_imp hp_gt1) p).mpr hN

/-- Unified exact operator-norm formula across ALL finite positive Borel measures `μ` on `[0, 1]`
(with or without endpoint Dirac masses) and ALL exponents `1 ≤ p ≤ ∞`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_all
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ = generalizedHilbertNorm μ p := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact norm_lpMatrixOp_generalizedHilbertMatrix_top
      ((diracMassOne_eq_zero_iff μ).mp
        (diracMassOne_eq_zero_of_isBounded ENNReal.one_lt_top h)) h
  · rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with hp_eq | hp_gt1
    · obtain rfl := hp_eq.symm
      exact norm_lpMatrixOp_generalizedHilbertMatrix_one
        (diracMassZero_eq_zero_of_isBounded ENNReal.one_ne_top h) h
    · exact norm_lpMatrixOp_generalizedHilbertMatrix
        ((diracMassZero_eq_zero_iff μ).mp (diracMassZero_eq_zero_of_isBounded hptop h))
        ((diracMassOne_eq_zero_iff μ).mp (diracMassOne_eq_zero_of_isBounded hp_gt1 h)) p h

/-! ### Section 6: Concrete non-degenerate endpoint witnesses and row-formula counterexample -/

private lemma midpointUnitInterval_ne_zero : midpointUnitInterval ≠ (0 : unitInterval) := fun h ↦ by
  have hc := congrArg (Subtype.val : unitInterval → ℝ) h
  norm_num [coe_midpointUnitInterval] at hc

private lemma midpointUnitInterval_ne_one : midpointUnitInterval ≠ (1 : unitInterval) := fun h ↦ by
  have hc := congrArg (Subtype.val : unitInterval → ℝ) h
  norm_num [coe_midpointUnitInterval] at hc

private lemma midpointUnitInterval_mem_Ioo :
    midpointUnitInterval ∈ Set.Ioo (0 : unitInterval) 1 := by
  constructor <;> change (_ : ℝ) < (_ : ℝ) <;> norm_num [coe_midpointUnitInterval]

/-- Non-degenerate finite Borel measure `δ_{1/2} + δ_1` on `[0, 1]`, combining nontrivial interior
mass on `(0, 1)` with a unit Dirac mass at the right endpoint `1`. -/
noncomputable def endpointWitnessOne : MeasureTheory.Measure unitInterval :=
  MeasureTheory.Measure.dirac midpointUnitInterval + MeasureTheory.Measure.dirac 1

theorem endpointWitnessOne_def :
    endpointWitnessOne =
      MeasureTheory.Measure.dirac midpointUnitInterval + MeasureTheory.Measure.dirac 1 :=
  (rfl)

/-- `endpointWitnessOne` is a finite Borel measure on `unitInterval`. -/
instance : MeasureTheory.IsFiniteMeasure endpointWitnessOne := by
  rw [endpointWitnessOne_def]
  infer_instance

/-- `endpointWitnessOne` has zero Dirac mass at `0`. -/
@[simp, grind =]
theorem diracMassZero_endpointWitnessOne : diracMassZero endpointWitnessOne = 0 := by
  rw [diracMassZero_eq_zero_iff, endpointWitnessOne_def, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
  simp [midpointUnitInterval_ne_zero, h10]

/-- `endpointWitnessOne` has unit Dirac mass at `1`. -/
@[simp, grind =]
theorem diracMassOne_endpointWitnessOne : diracMassOne endpointWitnessOne = 1 := by
  rw [diracMassOne_def, MeasureTheory.measureReal_def, endpointWitnessOne_def, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [midpointUnitInterval_ne_one]

/-- `endpointWitnessOne` satisfies the standing endpoint-atom positivity hypothesis
`0 < |c₀| + |c₁|`. -/
theorem pos_endpoint_atoms_endpointWitnessOne :
    0 < |diracMassZero endpointWitnessOne| + |diracMassOne endpointWitnessOne| := by
  rw [pos_abs_diracMassZero_add_abs_diracMassOne_iff]
  exact Or.inr (by simp)

/-- `endpointWitnessOne` assigns strictly positive mass to the open interval `(0, 1)`. -/
theorem endpointWitnessOne_Ioo_pos :
    0 < endpointWitnessOne (Set.Ioo (0 : unitInterval) 1) := by
  rw [endpointWitnessOne_def, add_apply,
    Measure.dirac_apply' _ measurableSet_Ioo]
  simp [Set.indicator_of_mem midpointUnitInterval_mem_Ioo]

/-- `endpointWitnessOne` induces a bounded generalized Hilbert operator on `ℓ^1`. -/
theorem isBoundedLpMatrixOp_endpointWitnessOne_one :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix endpointWitnessOne) 1 := by
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_all_iff 1, generalizedHilbertNormENNReal_def,
    endpointWitnessOne_def, lintegral_add_measure,
    lintegral_dirac' _ (measurable_generalizedHilbertWeight 1),
    lintegral_dirac' _ (measurable_generalizedHilbertWeight 1)]
  simp only [generalizedHilbertWeight_one, coe_midpointUnitInterval, Set.Icc.coe_one,
    ENNReal.ofReal_one, inv_one]
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩

/-- The generalized Hilbert operator of `endpointWitnessOne` on `ℓ^1` has exact operator norm `3`.
-/
theorem norm_lpMatrixOp_endpointWitnessOne_one :
    ‖lpMatrixOp (generalizedHilbertMatrix endpointWitnessOne) 1
      isBoundedLpMatrixOp_endpointWitnessOne_one‖ = 3 := by
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_all 1, generalizedHilbertNorm_def,
    generalizedHilbertNormENNReal_def, endpointWitnessOne_def, lintegral_add_measure,
    lintegral_dirac' _ (measurable_generalizedHilbertWeight 1),
    lintegral_dirac' _ (measurable_generalizedHilbertWeight 1)]
  simp only [generalizedHilbertWeight_one, coe_midpointUnitInterval, Set.Icc.coe_one,
    ENNReal.ofReal_one, inv_one]
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one]
  norm_num

/-- `endpointWitnessOne` is unbounded on `ℓ^p` for every `1 < p ≤ ∞`. -/
theorem not_isBoundedLpMatrixOp_endpointWitnessOne_of_one_lt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix endpointWitnessOne) p :=
  not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero (by simp) hp

/-- Non-degenerate finite Borel measure `δ_0 + δ_{1/2}` on `[0, 1]`, combining a unit Dirac mass at
the left endpoint `0` with nontrivial interior mass on `(0, 1)`. -/
noncomputable def endpointWitnessZero : MeasureTheory.Measure unitInterval :=
  MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac midpointUnitInterval

theorem endpointWitnessZero_def :
    endpointWitnessZero =
      MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac midpointUnitInterval :=
  (rfl)

/-- `endpointWitnessZero` is a finite Borel measure on `unitInterval`. -/
instance : MeasureTheory.IsFiniteMeasure endpointWitnessZero := by
  rw [endpointWitnessZero_def]
  infer_instance

/-- `endpointWitnessZero` has unit Dirac mass at `0`. -/
@[simp, grind =]
theorem diracMassZero_endpointWitnessZero : diracMassZero endpointWitnessZero = 1 := by
  rw [diracMassZero_def, MeasureTheory.measureReal_def, endpointWitnessZero_def, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [midpointUnitInterval_ne_zero]

/-- `endpointWitnessZero` has zero Dirac mass at `1`. -/
@[simp, grind =]
theorem diracMassOne_endpointWitnessZero : diracMassOne endpointWitnessZero = 0 := by
  rw [diracMassOne_eq_zero_iff, endpointWitnessZero_def, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  simp [h01, midpointUnitInterval_ne_one]

/-- `endpointWitnessZero` satisfies the standing endpoint-atom positivity hypothesis
`0 < |c₀| + |c₁|`. -/
theorem pos_endpoint_atoms_endpointWitnessZero :
    0 < |diracMassZero endpointWitnessZero| + |diracMassOne endpointWitnessZero| := by
  rw [pos_abs_diracMassZero_add_abs_diracMassOne_iff]
  exact Or.inl (by simp)

/-- `endpointWitnessZero` assigns strictly positive mass to the open interval `(0, 1)`. -/
theorem endpointWitnessZero_Ioo_pos :
    0 < endpointWitnessZero (Set.Ioo (0 : unitInterval) 1) := by
  rw [endpointWitnessZero_def, add_apply,
    Measure.dirac_apply' _ measurableSet_Ioo,
    Measure.dirac_apply' _ measurableSet_Ioo]
  simp [Set.indicator_of_mem midpointUnitInterval_mem_Ioo]

/-- `endpointWitnessZero` induces a bounded generalized Hilbert operator on `ℓ^∞`. -/
theorem isBoundedLpMatrixOp_endpointWitnessZero_top :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix endpointWitnessZero) ⊤ := by
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_all_iff ⊤, generalizedHilbertNormENNReal_def,
    endpointWitnessZero_def, lintegral_add_measure,
    lintegral_dirac' _ (measurable_generalizedHilbertWeight ⊤),
    lintegral_dirac' _ (measurable_generalizedHilbertWeight ⊤)]
  simp only [generalizedHilbertWeight_top, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one, inv_one,
    coe_midpointUnitInterval]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

/-- The generalized Hilbert operator of `endpointWitnessZero` on `ℓ^∞` has exact operator norm `3`.
-/
theorem norm_lpMatrixOp_endpointWitnessZero_top :
    ‖lpMatrixOp (generalizedHilbertMatrix endpointWitnessZero) ⊤
      isBoundedLpMatrixOp_endpointWitnessZero_top‖ = 3 := by
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_all ⊤, generalizedHilbertNorm_def,
    generalizedHilbertNormENNReal_def, endpointWitnessZero_def, lintegral_add_measure,
    lintegral_dirac' _ (measurable_generalizedHilbertWeight ⊤),
    lintegral_dirac' _ (measurable_generalizedHilbertWeight ⊤)]
  simp only [generalizedHilbertWeight_top, Set.Icc.coe_zero, sub_zero, ENNReal.ofReal_one, inv_one,
    coe_midpointUnitInterval]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- `endpointWitnessZero` is unbounded on `ℓ^p` for every finite exponent `1 ≤ p < ∞`. -/
theorem not_isBoundedLpMatrixOp_endpointWitnessZero_of_ne_top
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix endpointWitnessZero) p :=
  not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero (by simp) hptop

/-- Concrete counterexample showing that in the `p = ∞`, `c₁ = 0` row formula, the endpoint term at
row `n = 1` is `diracMassZero μ * a 0` rather than `diracMassZero μ * a 1`: evaluated on
`endpointWitnessZero` and `a = lp.single ⊤ 0 1` at `n = 1`, the two expressions differ by `1`. -/
theorem counterexample_top_row_apply_sub_n :
    lpMatrixOp (generalizedHilbertMatrix endpointWitnessZero) ⊤
      isBoundedLpMatrixOp_endpointWitnessZero_top (lp.single ⊤ 0 (1 : ℝ)) 1 ≠
    (∫ t in Set.Ioo (0 : unitInterval) 1,
      hilbertRowEval (lp.single ⊤ 0 (1 : ℝ)) 1 t ∂endpointWitnessZero) +
      diracMassZero endpointWitnessZero * (lp.single ⊤ 0 (1 : ℝ) : ℕ → ℝ) 1 := by
  rw [lpMatrixOp_generalizedHilbertMatrix_top_apply diracMassOne_endpointWitnessZero
    isBoundedLpMatrixOp_endpointWitnessZero_top (lp.single ⊤ 0 (1 : ℝ)) 1]
  intro heq
  have ha0 : (lp.single ⊤ 0 (1 : ℝ) : ℕ → ℝ) 0 = 1 := by simp
  have ha1 : (lp.single ⊤ 0 (1 : ℝ) : ℕ → ℝ) 1 = 0 := by
    rw [lp.single_apply, Pi.single_eq_of_ne one_ne_zero]
  rw [diracMassZero_endpointWitnessZero, ha0, ha1, mul_one, mul_zero, add_zero] at heq
  linarith

end Papers.arxiv_2206_05469
