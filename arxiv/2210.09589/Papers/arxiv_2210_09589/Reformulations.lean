module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwarz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09589.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Mixed-Integer and Smooth Continuous Reformulations of Sparse Optimization

Equivalence results between `(SPO)`, `(MIP)`, `(SPOlin)`, and `(SPOsq)` from
`arXiv:2210.09589v1` (Sections 2–3), together with cardinality-constrained and cardinality
minimization comparisons:

1. **Mixed-integer reformulation `(MIP)` and zero-norm bounds (Section 2; Lemma 3.1)**:
   feasibility characterization, $\ell_0$-norm inequalities for `(MIP)`, `(SPOlin)`, and
   `(SPOsq)` with exact equality at `optY x`, and global/local equivalence for `(MIP)`.
2. **Cardinality-constrained and cardinality-minimization relations (Section 2)**:
   global and local equivalence for the continuous relaxation of cardinality minimization,
   global equivalence and spurious local-minimum counterexample for cardinality-constrained
   relaxation, forward inclusion from `(SPO)` solutions, and failure of the converse.
3. **Optimal indicator `y* = 1` on `zeroIndexSet` (Lemma 3.2)**: any local minimizer
   `(x*, y*)` of `(SPOlin)` or `(SPOsq)` satisfies `y* i = 1` for all `i ∈ zeroIndexSet x*`
   (and hence `y* = optY x*`).
4. **Penalty independence, local minimum equivalence, and global minimum equivalence
   (Proposition 3.3, Theorems 3.4–3.5)**:
   invariance of local minima of `(SPO)` under positive penalty parameters $\rho_1, \rho_2 > 0$,
   equivalence of local minima of `(SPO)`, `(SPOlin)`, and `(SPOsq)` for continuous `f`, and
   equivalence of global minima (`\rho` for `(SPOlin)` and `\rho / 2` for `(SPOsq)`).

## Main declarations

- `mipFeasible_iff_spo`, `l0Norm_le_of_mipFeasible`,
  `isMinOn_spoObj_iff_exists_mipFeasible`,
  `isLocalMinOn_spoObj_iff_exists_mipFeasible`.
- `cardConFeasible`, `cardConRelaxFeasible`,
  `cardMinFeasible`, `cardMinRelaxFeasible`,
  `isMinOn_cardCon_iff_exists_relax`,
  `isMinOn_cardMin_iff_exists_relax`,
  `isLocalMinOn_cardMin_iff_exists_relax`,
  `isMinOn_cardCon_of_isMinOn_spoObj`,
  `isMinOn_cardMin_of_isMinOn_spoObj`,
  `exists_cardCon_relax_localMin_not_cardCon_localMin`,
  `exists_cardCon_cardMin_sol_not_spoObj_sol`.
- `spoLinFeasible_iff_spo`, `spoSqFeasible_iff_spo`,
  `l0Norm_le_spoLin`, `l0Norm_sub_le_spoSq`.
- `zeroIndexSet_eq_one_of_isLocalMinOn_spoLin`,
  `eq_optY_of_isLocalMinOn_spoLin`,
  `zeroIndexSet_eq_one_of_isLocalMinOn_spoSq`,
  `eq_optY_of_isLocalMinOn_spoSq`.
- `isLocalMinOn_spoObj_of_rho`,
  `isLocalMinOn_spoObj_iff_exists_spoLin`,
  `isLocalMinOn_spoObj_iff_exists_spoSq`,
  `isMinOn_spoObj_iff_exists_spoLin`,
  `isMinOn_spoObj_half_iff_exists_spoSq`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex`:
- Section 2 (`MIP`, lines 307–315, 434–456): `mipFeasible_iff_spo`,
  `isMinOn_spoObj_iff_exists_mipFeasible`, cardinality-constrained & cardinality-minimization
  equivalence/counterexample theorems.
- Section 3 (`Lemma 3.1`–`Theorem 3.5`, lines 471–705): `l0Norm_le_spoLin`,
  `l0Norm_sub_le_spoSq`, `zeroIndexSet_eq_one_of_isLocalMinOn_spoLin`,
  `zeroIndexSet_eq_one_of_isLocalMinOn_spoSq`, `isLocalMinOn_spoObj_of_rho`,
  `isLocalMinOn_spoObj_iff_exists_spoLin`, `isLocalMinOn_spoObj_iff_exists_spoSq`,
  `isMinOn_spoObj_iff_exists_spoLin`, `isMinOn_spoObj_half_iff_exists_spoSq`.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2210_09589

/-! ### 1. Local Support Semi-Continuity Helper -/

section SupportHelpers

private lemma eventually_l0Norm_ge_and_zeroIndexSet_subset {n : ℕ}
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 xStar,
      (∀ i : Fin n, xStar i ≠ 0 → x i ≠ 0) ∧
      EuclideanSpace.l0Norm xStar ≤ EuclideanSpace.l0Norm x ∧
      (EuclideanSpace.l0Norm x = EuclideanSpace.l0Norm xStar →
        zeroIndexSet x = zeroIndexSet xStar) := by
  classical
  have hne_all : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 xStar,
      ∀ i : Fin n, xStar i ≠ 0 → x i ≠ 0 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    by_cases hi : xStar i = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · have hi' : (EuclideanSpace.proj (𝕜 := ℝ) i) xStar ≠ 0 := hi
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually_ne hi').mono
        fun _ h _ ↦ h
  filter_upwards [hne_all] with x hx
  refine ⟨hx, ?_, fun heq ↦ ?_⟩
  · rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hx i hi
  · rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def] at heq
    have hsub : (Finset.univ.filter fun i : Fin n ↦ xStar i ≠ 0) ⊆
        Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hx i hi
    have hset := Finset.eq_of_subset_of_card_le hsub heq.le
    ext i
    simp only [mem_zeroIndexSet_iff]
    have hmem := Finset.ext_iff.1 hset i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨fun hx ↦ not_not.1 fun h ↦ hmem.1 h hx, fun hx ↦ not_not.1 fun h ↦ hmem.2 h hx⟩

private lemma continuousWithinAt_sub_ge_neg_half {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousWithinAt f X xStar) :
    ∀ᶠ x in 𝓝[X] xStar, f xStar ≤ f x + δ := by
  filter_upwards [hf.eventually (Ioi_mem_nhds (show f xStar - δ < f xStar by linarith))]
    with x hx
  linarith

private lemma isLocalMinOn_spoObj_of_product_slice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hf : ContinuousWithinAt f X xStar)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {gObj : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hmin : IsLocalMinOn gObj S (xStar, yStar))
    (hslice_mem : ∀ x ∈ X, zeroIndexSet x = zeroIndexSet xStar → (x, yStar) ∈ S)
    (hslice_eq : ∀ x, gObj (x, yStar) - gObj (xStar, yStar) = f x - f xStar) :
    IsLocalMinOn (spoObj f ρ) X xStar := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have hslice : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, yStar)) xStar :=
    continuousAt_id.prodMk continuousAt_const
  have hcont_ev := continuousWithinAt_sub_ge_neg_half hρ hf
  rw [eventually_nhdsWithin_iff] at hcont_ev
  filter_upwards [hslice.tendsto.eventually hmin,
    eventually_l0Norm_ge_and_zeroIndexSet_subset xStar, hcont_ev]
    with x hx_min ⟨_, hl0_ge, hl0_eq⟩ hcont hxX
  rcases eq_or_lt_of_le hl0_ge with heq | hlt
  · have hle := hx_min (hslice_mem x hxX (hl0_eq heq.symm))
    have hnat : EuclideanSpace.l0Norm xStar = EuclideanSpace.l0Norm x := by omega
    have hfd := hslice_eq x
    rw [spoObj_apply, spoObj_apply, hnat]
    linarith
  · have hstep : (EuclideanSpace.l0Norm xStar : ℝ) + 1 ≤ (EuclideanSpace.l0Norm x : ℝ) := by
      exact_mod_cast hlt
    have hcont' := hcont hxX
    rw [spoObj_apply, spoObj_apply]
    nlinarith [mul_le_mul_of_nonneg_left hstep hρ.le]

end SupportHelpers

/-! ### 2. Preliminary Feasibility and Zero-Norm Inequalities (Lemma 3.1) -/

section ZeroNormProp

/-- Feasibility equivalence between `(MIP)` and `(SPO)`: there exists `y` making `(x, y)`
feasible for `(MIP)` if and only if `x ∈ X`. -/
theorem mipFeasible_iff_spo {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : (∃ y, mipFeasible X x y) ↔ x ∈ X :=
  ⟨fun ⟨_, h⟩ ↦ (mipFeasible_iff.1 h).1, fun hx ↦ ⟨optY x, optY_mem_mipFeasible hx⟩⟩

/-- Feasibility equivalence between `(SPOlin)` and `(SPO)`: there exists `y` making `(x, y)`
feasible for `(SPOlin)` if and only if `x ∈ X`. -/
theorem spoLinFeasible_iff_spo {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : (∃ y, spoLinFeasible X x y) ↔ x ∈ X :=
  ⟨fun ⟨_, h⟩ ↦ (spoLinFeasible_iff.1 h).1, fun hx ↦ ⟨optY x, optY_mem_spoLinFeasible hx⟩⟩

/-- Feasibility equivalence between `(SPOsq)` and `(SPO)`: there exists `y` making `(x, y)`
feasible for `(SPOsq)` if and only if `x ∈ X`. -/
theorem spoSqFeasible_iff_spo {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : (∃ y, spoSqFeasible X x y) ↔ x ∈ X :=
  ⟨fun ⟨_, h⟩ ↦ (spoSqFeasible_iff.1 h).1, fun hx ↦ ⟨optY x, optY_mem_spoSqFeasible hx⟩⟩

private lemma eq_optY_of_hadamard_and_zeroIndexSet {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : hadamard x y = 0) (hy1 : ∀ i ∈ zeroIndexSet x, y i = 1) : y = optY x := by
  classical
  rw [hadamard_eq_zero_iff] at hxy
  ext i
  by_cases hi : x i = 0
  · simp [optY_apply, hi, hy1 i (mem_zeroIndexSet_iff.2 hi)]
  · have hy0 : y i = 0 := (mul_eq_zero.1 (hxy i)).resolve_left hi
    simp [optY_apply, hi, hy0]

private lemma l0Norm_eq_sub_sum_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.l0Norm x : ℝ) = (n : ℝ) - ∑ i : Fin n, if x i = 0 then (1 : ℝ) else 0 := by
  classical
  have hcard : (EuclideanSpace.l0Norm x : ℝ) +
      ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else 0) = (n : ℝ) := by
    rw [EuclideanSpace.l0Norm_def, Finset.card_filter, Nat.cast_sum]
    have h1 : ∑ i : Fin n, (((if x i ≠ 0 then (1 : ℕ) else 0) : ℝ) +
        if x i = 0 then (1 : ℝ) else 0) = ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i = 0 <;> simp [hi]
    have h2 : ∑ _ : Fin n, (1 : ℝ) = (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← h2, ← h1, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0 <;> simp [hi]
  linarith

/-- **Lemma 3.1(i)**: For `(x, y)` feasible for `(SPOlin)`,
`‖x‖_0 ≤ n - e^T y`, with equality if and only if `y i = 1` for all `i ∈ zeroIndexSet x`
(equivalently, `y = optY x`). -/
theorem l0Norm_le_spoLin {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hfeas : spoLinFeasible X x y) :
    (EuclideanSpace.l0Norm x : ℝ) ≤ (n : ℝ) - ⟪allOnes n, y⟫_ℝ ∧
      ((EuclideanSpace.l0Norm x : ℝ) = (n : ℝ) - ⟪allOnes n, y⟫_ℝ ↔
        ∀ i ∈ zeroIndexSet x, y i = 1) := by
  classical
  rw [spoLinFeasible_iff] at hfeas
  have hxy := hadamard_eq_zero_iff.1 hfeas.2.1
  have hy1 := hfeas.2.2
  have hl0 := l0Norm_eq_sub_sum_zero x
  have hysum : ⟪allOnes n, y⟫_ℝ = ∑ i : Fin n, if x i = 0 then y i else 0 := by
    rw [inner_allOnes_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0
    · simp [hi]
    · simp [hi, (mul_eq_zero.1 (hxy i)).resolve_left hi]
  have hterm : ∀ i : Fin n, (if x i = 0 then y i else (0 : ℝ)) ≤ if x i = 0 then 1 else 0 :=
    fun i ↦ by by_cases hi : x i = 0 <;> simp [hi, hy1 i]
  have hsum_le : ∑ i : Fin n, (if x i = 0 then y i else (0 : ℝ)) ≤
      ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  refine ⟨by rw [hl0, hysum]; linarith, ?_⟩
  rw [hl0, hysum]
  constructor
  · intro heq i hi
    have hseq : ∑ j : Fin n, ((if x j = 0 then (1 : ℝ) else 0) -
        if x j = 0 then y j else 0) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (if x j = 0 then (1 : ℝ) else 0) - (if x j = 0 then y j else 0) := fun j _ ↦ by
      linarith [hterm j]
    have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hseq i (Finset.mem_univ i)
    have hxi : x i = 0 := mem_zeroIndexSet_iff.1 hi
    simp only [hxi, ↓reduceIte] at hzi
    linarith
  · intro hy_eq
    have hsum_eq : ∑ i : Fin n, (if x i = 0 then y i else (0 : ℝ)) =
        ∑ i : Fin n, (if x i = 0 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : x i = 0
        · simp [hi, hy_eq i (mem_zeroIndexSet_iff.2 hi)]
        · simp [hi]
    linarith

/-- Specialization of `l0Norm_le_spoLin` to `(MIP)` feasible points. -/
theorem l0Norm_le_of_mipFeasible {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hfeas : mipFeasible X x y) :
    (EuclideanSpace.l0Norm x : ℝ) ≤ (n : ℝ) - ⟪allOnes n, y⟫_ℝ ∧
      ((EuclideanSpace.l0Norm x : ℝ) = (n : ℝ) - ⟪allOnes n, y⟫_ℝ ↔
        ∀ i ∈ zeroIndexSet x, y i = 1) := by
  rw [mipFeasible_iff] at hfeas
  exact l0Norm_le_spoLin (spoLinFeasible_iff.2 ⟨hfeas.1, hfeas.2.1, fun i ↦ by
    rcases hfeas.2.2 i with h0 | h1 <;> linarith⟩)

/-- **Lemma 3.1(ii)**: For `(x, y)` feasible for `(SPOsq)`,
`‖x‖_0 - n ≤ ∑ i, y i * (y i - 2)`, with equality if and only if `y i = 1` for all
`i ∈ zeroIndexSet x`. -/
theorem l0Norm_sub_le_spoSq {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hfeas : spoSqFeasible X x y) :
    (EuclideanSpace.l0Norm x : ℝ) - (n : ℝ) ≤ ∑ i : Fin n, y i * (y i - 2) ∧
      ((EuclideanSpace.l0Norm x : ℝ) - (n : ℝ) = ∑ i : Fin n, y i * (y i - 2) ↔
        ∀ i ∈ zeroIndexSet x, y i = 1) := by
  classical
  rw [spoSqFeasible_iff] at hfeas
  have hxy := hadamard_eq_zero_iff.1 hfeas.2
  have hl0 : (EuclideanSpace.l0Norm x : ℝ) - (n : ℝ) =
      ∑ i : Fin n, if x i = 0 then (-1 : ℝ) else 0 := by
    have h1 := l0Norm_eq_sub_sum_zero x
    have hneg : (∑ i : Fin n, if x i = 0 then (-1 : ℝ) else 0) =
        -∑ i : Fin n, if x i = 0 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i = 0 <;> simp [hi]
    linarith
  have hsum_y : ∑ i : Fin n, y i * (y i - 2) =
      ∑ i : Fin n, if x i = 0 then y i * (y i - 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0
    · simp [hi]
    · simp [hi, (mul_eq_zero.1 (hxy i)).resolve_left hi]
  have hterm : ∀ i : Fin n,
      (if x i = 0 then (-1 : ℝ) else 0) ≤ if x i = 0 then y i * (y i - 2) else 0 := fun i ↦ by
    by_cases hi : x i = 0
    · simp only [hi, ↓reduceIte]; nlinarith [sq_nonneg (y i - 1)]
    · simp [hi]
  refine ⟨by rw [hl0, hsum_y]; exact Finset.sum_le_sum fun i _ ↦ hterm i, ?_⟩
  rw [hl0, hsum_y]
  constructor
  · intro heq i hi
    have hdiff : ∑ j : Fin n, ((if x j = 0 then y j * (y j - 2) else 0) -
        if x j = 0 then (-1 : ℝ) else 0) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (if x j = 0 then y j * (y j - 2) else 0) -
          (if x j = 0 then (-1 : ℝ) else 0) := fun j _ ↦ by linarith [hterm j]
    have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff i (Finset.mem_univ i)
    have hxi : x i = 0 := mem_zeroIndexSet_iff.1 hi
    simp only [hxi, ↓reduceIte] at hzi
    nlinarith [sq_nonneg (y i - 1)]
  · intro hy_eq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0
    · simp [hi, hy_eq i (mem_zeroIndexSet_iff.2 hi)]; norm_num
    · simp [hi]

end ZeroNormProp

/-! ### 3. Optimal `y* = 1` on `zeroIndexSet` at Local Minima (Lemma 3.2) -/

section LocMinY

/-- **Lemma 3.2 (`\label{locmin}`, `(SPOlin)` case)**: At any local minimum `(x*, y*)` of
`(SPOlin)` with `ρ > 0`, `y* i = 1` for all `i ∈ zeroIndexSet x*`. -/
theorem zeroIndexSet_eq_one_of_isLocalMinOn_spoLin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    (hρ : 0 < ρ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoLinFeasible X xStar yStar)
    (hmin : IsLocalMinOn (fun z ↦ spoLinObj f ρ z.1 z.2) (spoLinFeasibleSet X) (xStar, yStar)) :
    ∀ i ∈ zeroIndexSet xStar, yStar i = 1 := by
  intro i hi
  rw [mem_zeroIndexSet_iff] at hi
  rw [spoLinFeasible_iff] at hfeas
  by_contra hne
  have hyi_lt : yStar i < 1 := lt_of_le_of_ne (hfeas.2.2 i) hne
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 - yStar i)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (xStar, yStar + t • v)
  have hcont : Continuous γ :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hγ0 : γ 0 = (xStar, yStar) := by simp [γ]
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ spoLinFeasibleSet X := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [mem_spoLinFeasibleSet_iff, spoLinFeasible_iff]
    refine ⟨hfeas.1, ?_, fun j ↦ ?_⟩
    · rw [hadamard_eq_zero_iff]; intro j
      by_cases hij : j = i
      · subst hij; simp [γ, hi]
      · simp [γ, v, PiLp.add_apply, PiLp.smul_apply, hij, hadamard_eq_zero_iff.1 hfeas.2.1 j]
    · by_cases hij : j = i
      · subst hij
        simp only [γ, v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul]
        nlinarith [ht.1, ht.2]
      · simp [γ, v, PiLp.add_apply, PiLp.smul_apply, hij, hfeas.2.2 j]
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[spoLinFeasibleSet X] (xStar, yStar)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hγ0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      hγ_feas⟩
  obtain ⟨t, hmin_t, ht0, _ht1⟩ :=
    ((htend.eventually hmin).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hobj_lt : spoLinObj f ρ xStar (yStar + t • v) < spoLinObj f ρ xStar yStar := by
    rw [spoLinObj_apply, spoLinObj_apply, inner_allOnes_eq_sum, inner_allOnes_eq_sum]
    have hsum : ∑ j : Fin n, (yStar + t • v) j =
        (∑ j : Fin n, yStar j) + t * (1 - yStar i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Finset.sum_add_distrib,
        ← Finset.mul_sum, PiLp.single_apply]
      simp
    rw [hsum]
    have hmul : 0 < ρ * (t * (1 - yStar i)) := mul_pos hρ (mul_pos ht0 (sub_pos.2 hyi_lt))
    linarith
  exact absurd hmin_t (not_le_of_gt hobj_lt)

/-- **Lemma 3.2 (`\label{locmin}`, `(SPOlin)` vector form)**: At any local minimum `(x*, y*)`
of `(SPOlin)` with `ρ > 0`, `y* = optY x*`. -/
theorem eq_optY_of_isLocalMinOn_spoLin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    (hρ : 0 < ρ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoLinFeasible X xStar yStar)
    (hmin : IsLocalMinOn (fun z ↦ spoLinObj f ρ z.1 z.2) (spoLinFeasibleSet X) (xStar, yStar)) :
    yStar = optY xStar :=
  eq_optY_of_hadamard_and_zeroIndexSet (spoLinFeasible_iff.1 hfeas).2.1
    (zeroIndexSet_eq_one_of_isLocalMinOn_spoLin hρ hfeas hmin)

/-- **Lemma 3.2 (`\label{locmin}`, `(SPOsq)` case)**: At any local minimum `(x*, y*)` of
`(SPOsq)` with `ρ > 0`, `y* i = 1` for all `i ∈ zeroIndexSet x*`. -/
theorem zeroIndexSet_eq_one_of_isLocalMinOn_spoSq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    (hρ : 0 < ρ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoSqFeasible X xStar yStar)
    (hmin : IsLocalMinOn (fun z ↦ spoSqObj f ρ z.1 z.2) (spoSqFeasibleSet X) (xStar, yStar)) :
    ∀ i ∈ zeroIndexSet xStar, yStar i = 1 := by
  intro i hi
  rw [mem_zeroIndexSet_iff] at hi
  rw [spoSqFeasible_iff] at hfeas
  by_contra hne
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 - yStar i)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (xStar, yStar + t • v)
  have hcont : Continuous γ :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hγ0 : γ 0 = (xStar, yStar) := by simp [γ]
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ spoSqFeasibleSet X :=
    Eventually.of_forall fun t ↦ by
      rw [mem_spoSqFeasibleSet_iff, spoSqFeasible_iff]
      refine ⟨hfeas.1, ?_⟩
      rw [hadamard_eq_zero_iff]; intro j
      by_cases hij : j = i
      · subst hij; simp [γ, hi]
      · simp [γ, v, PiLp.add_apply, PiLp.smul_apply, hij, hadamard_eq_zero_iff.1 hfeas.2 j]
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[spoSqFeasibleSet X] (xStar, yStar)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hγ0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      hγ_feas⟩
  obtain ⟨t, hmin_t, ht0, ht1⟩ :=
    ((htend.eventually hmin).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hobj_lt : spoSqObj f ρ xStar (yStar + t • v) < spoSqObj f ρ xStar yStar := by
    rw [spoSqObj_apply, spoSqObj_apply]
    have hsum_eq : ∑ j : Fin n, (yStar + t • v) j * ((yStar + t • v) j - 2) -
        ∑ j : Fin n, yStar j * (yStar j - 2) =
        (t ^ 2 - 2 * t) * (1 - yStar i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [PiLp.add_apply, PiLp.smul_apply, v, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul]
        ring
      · intro j _ hij
        simp [v, PiLp.add_apply, PiLp.smul_apply, hij]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    have hsq_pos : 0 < (1 - yStar i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hne))
    have ht_neg : t ^ 2 - 2 * t < 0 := by nlinarith
    have hmul_neg : (ρ / 2) * ((t ^ 2 - 2 * t) * (1 - yStar i) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (half_pos hρ) (mul_neg_of_neg_of_pos ht_neg hsq_pos)
    have hdiff : f xStar + (ρ / 2) * ∑ j : Fin n, (yStar + t • v) j * ((yStar + t • v) j - 2) -
        (f xStar + (ρ / 2) * ∑ j : Fin n, yStar j * (yStar j - 2)) =
        (ρ / 2) * (∑ j : Fin n, (yStar + t • v) j * ((yStar + t • v) j - 2) -
          ∑ j : Fin n, yStar j * (yStar j - 2)) := by ring
    rw [hsum_eq] at hdiff
    linarith
  exact absurd hmin_t (not_le_of_gt hobj_lt)

/-- **Lemma 3.2 (`\label{locmin}`, `(SPOsq)` vector form)**: At any local minimum `(x*, y*)` of
`(SPOsq)` with `ρ > 0`, `y* = optY x*`. -/
theorem eq_optY_of_isLocalMinOn_spoSq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    (hρ : 0 < ρ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoSqFeasible X xStar yStar)
    (hmin : IsLocalMinOn (fun z ↦ spoSqObj f ρ z.1 z.2) (spoSqFeasibleSet X) (xStar, yStar)) :
    yStar = optY xStar :=
  eq_optY_of_hadamard_and_zeroIndexSet (spoSqFeasible_iff.1 hfeas).2
    (zeroIndexSet_eq_one_of_isLocalMinOn_spoSq hρ hfeas hmin)

end LocMinY

/-! ### 4. Penalty Independence and Local / Global Equivalences -/

section Equivalences

/-- **Proposition 3.3**: Penalty-parameter invariance of local
minima: any local minimum of `f + ρ₁ ‖·‖₀` on `X` is also a local minimum of `(SPO)` for every
`ρ₂ > 0` whenever `f` is continuous within `X` at `x*` (for arbitrary `ρ₁ : ℝ`). -/
theorem isLocalMinOn_spoObj_of_rho {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} {ρ₁ ρ₂ : ℝ}
    (hρ₂ : 0 < ρ₂) (hf : ContinuousWithinAt f X xStar)
    (hmin : IsLocalMinOn (spoObj f ρ₁) X xStar) :
    IsLocalMinOn (spoObj f ρ₂) X xStar := by
  rw [IsLocalMinOn, IsMinFilter] at hmin ⊢
  filter_upwards [hmin, (eventually_l0Norm_ge_and_zeroIndexSet_subset xStar).filter_mono
      nhdsWithin_le_nhds, continuousWithinAt_sub_ge_neg_half hρ₂ hf]
    with x hx₁ ⟨_, hl0_ge, _⟩ hcont
  rw [spoObj_apply, spoObj_apply] at hx₁ ⊢
  rcases eq_or_lt_of_le hl0_ge with heq | hlt
  · have hnat : EuclideanSpace.l0Norm xStar = EuclideanSpace.l0Norm x := by omega
    rw [hnat] at hx₁ ⊢
    linarith
  · have hstep : (EuclideanSpace.l0Norm xStar : ℝ) + 1 ≤ (EuclideanSpace.l0Norm x : ℝ) := by
      exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left hstep hρ₂.le]

/-- **Theorem 3.4 (`\label{EquivLocMin}`, `(i) ↔ (ii)`)**: Equivalence of Local Minima for `(SPO)`
and `(SPOlin)`: for `ρ > 0` and `f` continuous within `X` at `x*`, `x*` is a local minimum of
`(SPO)` on `X` if and only if there exists `y*` making `(x*, y*)` a local minimum of `(SPOlin)`.
-/
theorem isLocalMinOn_spoObj_iff_exists_spoLin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContinuousWithinAt f X xStar) :
    (xStar ∈ X ∧ IsLocalMinOn (spoObj f ρ) X xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        spoLinFeasible X xStar yStar ∧
          IsLocalMinOn (fun z ↦ spoLinObj f ρ z.1 z.2) (spoLinFeasibleSet X) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, optY_mem_spoLinFeasible hx, ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hpre : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in
        𝓝 (xStar, optY xStar), z.1 ∈ X → spoObj f ρ xStar ≤ spoObj f ρ z.1 :=
      (continuousAt_fst (p := (xStar, optY xStar))).tendsto.eventually hmin
    filter_upwards [hpre] with z hz hz_feas
    rw [mem_spoLinFeasibleSet_iff] at hz_feas
    have hle := hz (spoLinFeasible_iff.1 hz_feas).1
    rw [spoObj_apply, spoObj_apply] at hle
    rw [spoLinObj_optY, spoObj_apply, spoLinObj_apply]
    nlinarith [(l0Norm_le_spoLin hz_feas).1]
  · rintro ⟨yStar, hfeas, hmin⟩
    have hy_eq : yStar = optY xStar := eq_optY_of_isLocalMinOn_spoLin hρ hfeas hmin
    subst hy_eq
    have hfeas' := spoLinFeasible_iff.1 hfeas
    refine ⟨hfeas'.1, isLocalMinOn_spoObj_of_product_slice hρ hf hmin (fun x hxX hzi ↦ ?_)
      fun x ↦ by simp only [spoLinObj_apply]; ring⟩
    rw [mem_spoLinFeasibleSet_iff, spoLinFeasible_iff]
    refine ⟨hxX, hadamard_eq_zero_iff.2 fun i ↦ ?_, hfeas'.2.2⟩
    by_cases hi : xStar i = 0
    · have hxi : i ∈ zeroIndexSet x := hzi ▸ mem_zeroIndexSet_iff.2 hi
      simp [mem_zeroIndexSet_iff.1 hxi]
    · simp [optY_apply, hi]

/-- **Theorem 3.4 (`\label{EquivLocMin}`, `(i) ↔ (iii)`)**: Equivalence of Local Minima for `(SPO)`
and `(SPOsq)`: for `ρ > 0` and `f` continuous within `X` at `x*`, `x*` is a local minimum of
`(SPO)` on `X` if and only if there exists `y*` making `(x*, y*)` a local minimum of `(SPOsq)`. -/
theorem isLocalMinOn_spoObj_iff_exists_spoSq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContinuousWithinAt f X xStar) :
    (xStar ∈ X ∧ IsLocalMinOn (spoObj f ρ) X xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        spoSqFeasible X xStar yStar ∧
          IsLocalMinOn (fun z ↦ spoSqObj f ρ z.1 z.2) (spoSqFeasibleSet X) (xStar, yStar) := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  constructor
  · rintro ⟨hx, hmin⟩
    have hmin2 : IsLocalMinOn (spoObj f (ρ / 2)) X xStar :=
      isLocalMinOn_spoObj_of_rho hρ2 hf hmin
    refine ⟨optY xStar, optY_mem_spoSqFeasible hx, ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin2 ⊢
    have hpre : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in
        𝓝 (xStar, optY xStar), z.1 ∈ X → spoObj f (ρ / 2) xStar ≤ spoObj f (ρ / 2) z.1 :=
      (continuousAt_fst (p := (xStar, optY xStar))).tendsto.eventually hmin2
    filter_upwards [hpre] with z hz hz_feas
    rw [mem_spoSqFeasibleSet_iff] at hz_feas
    have hle := hz (spoSqFeasible_iff.1 hz_feas).1
    rw [spoObj_apply, spoObj_apply] at hle
    rw [spoSqObj_optY, spoSqObj_apply]
    nlinarith [(l0Norm_sub_le_spoSq hz_feas).1]
  · rintro ⟨yStar, hfeas, hmin⟩
    have hy_eq : yStar = optY xStar := eq_optY_of_isLocalMinOn_spoSq hρ hfeas hmin
    subst hy_eq
    refine ⟨(spoSqFeasible_iff.1 hfeas).1, isLocalMinOn_spoObj_of_rho (ρ₁ := ρ / 2) hρ hf
      (isLocalMinOn_spoObj_of_product_slice hρ2 hf hmin (fun x hxX hzi ↦ ?_)
        fun x ↦ by simp only [spoSqObj_apply]; ring)⟩
    rw [mem_spoSqFeasibleSet_iff, spoSqFeasible_iff]
    refine ⟨hxX, hadamard_eq_zero_iff.2 fun i ↦ ?_⟩
    by_cases hi : xStar i = 0
    · have hxi : i ∈ zeroIndexSet x := hzi ▸ mem_zeroIndexSet_iff.2 hi
      simp [mem_zeroIndexSet_iff.1 hxi]
    · simp [optY_apply, hi]

/-- **Theorem 3.5(i)**: Equivalence of Global Minima for `(SPO)` and
`(SPOlin)`: for `ρ > 0`, `x*` is a global minimum of `(SPO)` on `X` if and only if there exists
`y*` such that `(x*, y*)` is a global minimum of `(SPOlin)`. -/
theorem isMinOn_spoObj_iff_exists_spoLin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ X ∧ IsMinOn (spoObj f ρ) X xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        spoLinFeasible X xStar yStar ∧
          IsMinOn (fun z ↦ spoLinObj f ρ z.1 z.2) (spoLinFeasibleSet X) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, optY_mem_spoLinFeasible hx, fun z hz ↦ ?_⟩
    rw [mem_spoLinFeasibleSet_iff] at hz
    have hle := hmin (spoLinFeasible_iff.1 hz).1
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [spoObj_apply, spoObj_apply] at hle
    rw [spoLinObj_optY, spoObj_apply, spoLinObj_apply]
    nlinarith [(l0Norm_le_spoLin hz).1]
  · rintro ⟨yStar, hfeas, hmin⟩
    refine ⟨(spoLinFeasible_iff.1 hfeas).1, fun x hx ↦ ?_⟩
    have hmem : (x, optY x) ∈ spoLinFeasibleSet X :=
      mem_spoLinFeasibleSet_iff.2 (optY_mem_spoLinFeasible hx)
    have hle := hmin hmem
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [spoLinObj_optY, spoLinObj_apply, spoObj_apply] at hle
    rw [spoObj_apply, spoObj_apply]
    nlinarith [(l0Norm_le_spoLin hfeas).1]

/-- **Theorem 3.5(ii)**: Equivalence of Global Minima for `(SPO)` (`ρ / 2`)
and `(SPOsq)` (`ρ`): for `ρ > 0`, `x*` is a global minimum of `(SPO)` on `X` with penalty
parameter `ρ / 2` if and only if there exists `y*` such that `(x*, y*)` is a global minimum of
`(SPOsq)`. -/
theorem isMinOn_spoObj_half_iff_exists_spoSq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ X ∧ IsMinOn (spoObj f (ρ / 2)) X xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        spoSqFeasible X xStar yStar ∧
          IsMinOn (fun z ↦ spoSqObj f ρ z.1 z.2) (spoSqFeasibleSet X) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, optY_mem_spoSqFeasible hx, fun z hz ↦ ?_⟩
    rw [mem_spoSqFeasibleSet_iff] at hz
    have hle := hmin (spoSqFeasible_iff.1 hz).1
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [spoObj_apply, spoObj_apply] at hle
    rw [spoSqObj_optY, spoSqObj_apply]
    nlinarith [(l0Norm_sub_le_spoSq hz).1]
  · rintro ⟨yStar, hfeas, hmin⟩
    refine ⟨(spoSqFeasible_iff.1 hfeas).1, fun x hx ↦ ?_⟩
    have hmem : (x, optY x) ∈ spoSqFeasibleSet X :=
      mem_spoSqFeasibleSet_iff.2 (optY_mem_spoSqFeasible hx)
    have hle := hmin hmem
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [spoSqObj_optY, spoSqObj_apply] at hle
    rw [spoObj_apply, spoObj_apply]
    nlinarith [(l0Norm_sub_le_spoSq hfeas).1]

end Equivalences

/-! ### 5. Mixed-Integer Reformulation `(MIP)` Global and Local Equivalences -/

section MIPEquiv

/-- Feasible set of the mixed-integer reformulation `(MIP)` in the product space `(x, y)`. -/
def mipFeasibleSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | mipFeasible X p.1 p.2}

/-- Membership characterization for `mipFeasibleSet`. -/
@[simp, grind =] theorem mem_mipFeasibleSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ mipFeasibleSet X ↔ mipFeasible X p.1 p.2 := Iff.rfl

/-- Global minimum equivalence between `(SPO)` and the mixed-integer reformulation `(MIP)`
(`\label{MIP}`, lines 313–315). -/
theorem isMinOn_spoObj_iff_exists_mipFeasible {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ X ∧ IsMinOn (spoObj f ρ) X xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        mipFeasible X xStar yStar ∧
          IsMinOn (fun z ↦ spoLinObj f ρ z.1 z.2) (mipFeasibleSet X) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, optY_mem_mipFeasible hx, fun z hz ↦ ?_⟩
    rw [mem_mipFeasibleSet_iff] at hz
    have hle := hmin (mipFeasible_iff.1 hz).1
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [spoObj_apply, spoObj_apply] at hle
    rw [spoLinObj_optY, spoObj_apply, spoLinObj_apply]
    nlinarith [(l0Norm_le_of_mipFeasible hz).1]
  · rintro ⟨yStar, hfeas, hmin⟩
    refine ⟨(mipFeasible_iff.1 hfeas).1, fun x hx ↦ ?_⟩
    have hmem : (x, optY x) ∈ mipFeasibleSet X :=
      mem_mipFeasibleSet_iff.2 (optY_mem_mipFeasible hx)
    have hle := hmin hmem
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [spoLinObj_optY, spoLinObj_apply, spoObj_apply] at hle
    rw [spoObj_apply, spoObj_apply]
    nlinarith [(l0Norm_le_of_mipFeasible hfeas).1]

/-- Local minimum equivalence between `(SPO)` and `(MIP)` when `f` is continuous within `X`. -/
theorem isLocalMinOn_spoObj_iff_exists_mipFeasible {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContinuousWithinAt f X xStar) :
    (xStar ∈ X ∧ IsLocalMinOn (spoObj f ρ) X xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        mipFeasible X xStar yStar ∧
          IsLocalMinOn (fun z ↦ spoLinObj f ρ z.1 z.2) (mipFeasibleSet X) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, optY_mem_mipFeasible hx, ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hpre : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in
        𝓝 (xStar, optY xStar), z.1 ∈ X → spoObj f ρ xStar ≤ spoObj f ρ z.1 :=
      (continuousAt_fst (p := (xStar, optY xStar))).tendsto.eventually hmin
    filter_upwards [hpre] with z hz hz_feas
    rw [mem_mipFeasibleSet_iff] at hz_feas
    have hle := hz (mipFeasible_iff.1 hz_feas).1
    rw [spoObj_apply, spoObj_apply] at hle
    rw [spoLinObj_optY, spoObj_apply, spoLinObj_apply]
    nlinarith [(l0Norm_le_of_mipFeasible hz_feas).1]
  · rintro ⟨yStar, hfeas, hmin⟩
    have hfeas' := mipFeasible_iff.1 hfeas
    refine ⟨hfeas'.1, isLocalMinOn_spoObj_of_product_slice hρ hf hmin (fun x hxX hzi ↦ ?_)
      fun x ↦ by simp only [spoLinObj_apply]; ring⟩
    rw [mem_mipFeasibleSet_iff, mipFeasible_iff]
    refine ⟨hxX, hadamard_eq_zero_iff.2 fun i ↦ ?_, hfeas'.2.2⟩
    by_cases hy0 : yStar i = 0
    · simp [hy0]
    · have hx0 : xStar i = 0 :=
        (mul_eq_zero.1 (hadamard_eq_zero_iff.1 hfeas'.2.1 i)).resolve_right hy0
      have hxi : i ∈ zeroIndexSet x := hzi ▸ mem_zeroIndexSet_iff.2 hx0
      simp [mem_zeroIndexSet_iff.1 hxi]

end MIPEquiv

/-! ### 6. Cardinality-Constrained and Cardinality-Minimization Relations (Section 2) -/

section CardinalityComparison

/-- Feasible set `{x ∈ X | ‖x‖_0 ≤ κ}` of the cardinality-constrained problem. -/
def cardConFeasible {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (κ : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ X ∧ EuclideanSpace.l0Norm x ≤ κ}

/-- Membership characterization for `cardConFeasible`. -/
@[grind =] theorem mem_cardConFeasible_iff {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {κ : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardConFeasible X κ ↔ x ∈ X ∧ EuclideanSpace.l0Norm x ≤ κ := Iff.rfl

/-- Feasible set of the continuous relaxation of the cardinality-constrained problem. -/
def cardConRelaxFeasible {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (κ : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | spoLinFeasible X p.1 p.2 ∧ (n : ℝ) - ⟪allOnes n, p.2⟫_ℝ ≤ (κ : ℝ)}

/-- Membership characterization for `cardConRelaxFeasible`. -/
@[grind =] theorem mem_cardConRelaxFeasible_iff {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {κ : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ cardConRelaxFeasible X κ ↔
      spoLinFeasible X p.1 p.2 ∧ (n : ℝ) - ⟪allOnes n, p.2⟫_ℝ ≤ (κ : ℝ) := Iff.rfl

/-- Feasible set `{x ∈ X | f x ≤ δ}` of the cardinality minimization problem. -/
def cardMinFeasible {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ X ∧ f x ≤ δ}

/-- Membership characterization for `cardMinFeasible`. -/
@[grind =] theorem mem_cardMinFeasible_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardMinFeasible f X δ ↔ x ∈ X ∧ f x ≤ δ := Iff.rfl

/-- Feasible set of the continuous relaxation of the cardinality minimization problem. -/
def cardMinRelaxFeasible {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | spoLinFeasible X p.1 p.2 ∧ f p.1 ≤ δ}

/-- Membership characterization for `cardMinRelaxFeasible`. -/
@[grind =] theorem mem_cardMinRelaxFeasible_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ cardMinRelaxFeasible f X δ ↔ spoLinFeasible X p.1 p.2 ∧ f p.1 ≤ δ := Iff.rfl

private lemma n_sub_inner_optY_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) - ⟪allOnes n, optY x⟫_ℝ = (EuclideanSpace.l0Norm x : ℝ) := by
  have h1 := spoLinObj_optY (fun _ ↦ 0) 1 x
  rw [spoLinObj_apply, spoObj_apply, one_mul, one_mul] at h1
  linarith

/-- Global minima of the cardinality-constrained problem coincide with global minima of its
continuous relaxation. -/
theorem isMinOn_cardCon_iff_exists_relax {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (κ : ℕ) {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ cardConFeasible X κ ∧ IsMinOn f (cardConFeasible X κ) xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        (xStar, yStar) ∈ cardConRelaxFeasible X κ ∧
          IsMinOn (fun z ↦ f z.1) (cardConRelaxFeasible X κ) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    have hy_card : (n : ℝ) - ⟪allOnes n, optY xStar⟫_ℝ ≤ (κ : ℝ) := by
      rw [n_sub_inner_optY_eq xStar]; exact_mod_cast hx.2
    refine ⟨optY xStar, ⟨optY_mem_spoLinFeasible hx.1, hy_card⟩, fun z hz ↦ ?_⟩
    rw [mem_cardConRelaxFeasible_iff] at hz
    have hl0 : EuclideanSpace.l0Norm z.1 ≤ κ := by
      exact_mod_cast (l0Norm_le_spoLin hz.1).1.trans hz.2
    exact hmin (show z.1 ∈ cardConFeasible X κ from ⟨(spoLinFeasible_iff.1 hz.1).1, hl0⟩)
  · rintro ⟨yStar, hfeas, hmin⟩
    rw [mem_cardConRelaxFeasible_iff] at hfeas
    have hl0 : EuclideanSpace.l0Norm xStar ≤ κ := by
      exact_mod_cast (l0Norm_le_spoLin hfeas.1).1.trans hfeas.2
    refine ⟨⟨(spoLinFeasible_iff.1 hfeas.1).1, hl0⟩, fun x hx ↦ ?_⟩
    have hy_card : (n : ℝ) - ⟪allOnes n, optY x⟫_ℝ ≤ (κ : ℝ) := by
      rw [n_sub_inner_optY_eq x]; exact_mod_cast hx.2
    exact hmin (show (x, optY x) ∈ cardConRelaxFeasible X κ from
      ⟨optY_mem_spoLinFeasible hx.1, hy_card⟩)

/-- Global minima of the cardinality minimization problem coincide with global minima of its
continuous relaxation. -/
theorem isMinOn_cardMin_iff_exists_relax {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ cardMinFeasible f X δ ∧ IsMinOn (fun x ↦ (EuclideanSpace.l0Norm x : ℝ))
        (cardMinFeasible f X δ) xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        (xStar, yStar) ∈ cardMinRelaxFeasible f X δ ∧
          IsMinOn (fun z ↦ (n : ℝ) - ⟪allOnes n, z.2⟫_ℝ)
            (cardMinRelaxFeasible f X δ) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, ⟨optY_mem_spoLinFeasible hx.1, hx.2⟩, fun z hz ↦ ?_⟩
    rw [mem_cardMinRelaxFeasible_iff] at hz
    have hle := hmin (show z.1 ∈ cardMinFeasible f X δ from
      ⟨(spoLinFeasible_iff.1 hz.1).1, hz.2⟩)
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [n_sub_inner_optY_eq xStar]
    exact hle.trans (l0Norm_le_spoLin hz.1).1
  · rintro ⟨yStar, hfeas, hmin⟩
    rw [mem_cardMinRelaxFeasible_iff] at hfeas
    refine ⟨⟨(spoLinFeasible_iff.1 hfeas.1).1, hfeas.2⟩, fun x hx ↦ ?_⟩
    have hle := hmin (show (x, optY x) ∈ cardMinRelaxFeasible f X δ from
      ⟨optY_mem_spoLinFeasible hx.1, hx.2⟩)
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [n_sub_inner_optY_eq x] at hle
    exact (l0Norm_le_spoLin hfeas.1).1.trans hle

/-- Local minima of the cardinality minimization problem coincide with local minima of its
continuous relaxation. -/
theorem isLocalMinOn_cardMin_iff_exists_relax {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ cardMinFeasible f X δ ∧ IsLocalMinOn (fun x ↦ (EuclideanSpace.l0Norm x : ℝ))
        (cardMinFeasible f X δ) xStar) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin n),
        (xStar, yStar) ∈ cardMinRelaxFeasible f X δ ∧
          IsLocalMinOn (fun z ↦ (n : ℝ) - ⟪allOnes n, z.2⟫_ℝ)
            (cardMinRelaxFeasible f X δ) (xStar, yStar) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨optY xStar, ⟨optY_mem_spoLinFeasible hx.1, hx.2⟩, ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hpre : ∀ᶠ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in
        𝓝 (xStar, optY xStar),
          z.1 ∈ cardMinFeasible f X δ →
            (EuclideanSpace.l0Norm xStar : ℝ) ≤ (EuclideanSpace.l0Norm z.1 : ℝ) :=
      (continuousAt_fst (p := (xStar, optY xStar))).tendsto.eventually hmin
    filter_upwards [hpre] with z hz hz_feas
    rw [mem_cardMinRelaxFeasible_iff] at hz_feas
    have hle := hz ⟨(spoLinFeasible_iff.1 hz_feas.1).1, hz_feas.2⟩
    rw [n_sub_inner_optY_eq xStar]
    exact hle.trans (l0Norm_le_spoLin hz_feas.1).1
  · rintro ⟨yStar, hfeas, hmin⟩
    rw [mem_cardMinRelaxFeasible_iff] at hfeas
    refine ⟨⟨(spoLinFeasible_iff.1 hfeas.1).1, hfeas.2⟩, ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [eventually_l0Norm_ge_and_zeroIndexSet_subset xStar] with x ⟨_, hl0, _⟩ _
    exact_mod_cast hl0

/-- Every global solution `x*` of `(SPO)` with `ρ > 0` solves the cardinality-constrained
problem with bound `κ := ‖x*‖_0`. -/
theorem isMinOn_cardCon_of_isMinOn_spoObj {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ X)
    (hmin : IsMinOn (spoObj f ρ) X xStar) :
    xStar ∈ cardConFeasible X (EuclideanSpace.l0Norm xStar) ∧
      IsMinOn f (cardConFeasible X (EuclideanSpace.l0Norm xStar)) xStar := by
  refine ⟨⟨hx, le_rfl⟩, fun x hx' ↦ ?_⟩
  have hle := hmin hx'.1
  simp only [Set.mem_ofPred_eq] at hle ⊢
  rw [spoObj_apply, spoObj_apply] at hle
  have hcast : (EuclideanSpace.l0Norm x : ℝ) ≤ (EuclideanSpace.l0Norm xStar : ℝ) := by
    exact_mod_cast hx'.2
  nlinarith

/-- Every global solution `x*` of `(SPO)` with `ρ > 0` solves the cardinality minimization
problem with bound `δ := f(x*)`. -/
theorem isMinOn_cardMin_of_isMinOn_spoObj {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ X)
    (hmin : IsMinOn (spoObj f ρ) X xStar) :
    xStar ∈ cardMinFeasible f X (f xStar) ∧
      IsMinOn (fun x ↦ (EuclideanSpace.l0Norm x : ℝ)) (cardMinFeasible f X (f xStar)) xStar := by
  refine ⟨⟨hx, le_rfl⟩, fun x hx' ↦ ?_⟩
  have hle := hmin hx'.1
  simp only [Set.mem_ofPred_eq] at hle ⊢
  rw [spoObj_apply, spoObj_apply] at hle
  have hf_le : f x ≤ f xStar := hx'.2
  nlinarith

/-- The continuous relaxation of the cardinality-constrained problem can admit spurious local
minima whose `x`-component is not a local minimum of the cardinality-constrained problem. -/
theorem exists_cardCon_relax_localMin_not_cardCon_localMin :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℕ)
      (xStar yStar : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ (xStar, yStar) ∈ cardConRelaxFeasible X κ ∧
      IsLocalMinOn (fun z ↦ f z.1) (cardConRelaxFeasible X κ) (xStar, yStar) ∧
      xStar ∈ cardConFeasible X κ ∧ ¬ IsLocalMinOn f (cardConFeasible X κ) xStar := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hf_cont : Continuous f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hxStar : xStar ∈ cardConFeasible X 1 := ⟨trivial, by simp [xStar]⟩
  have hyStar_feas : (xStar, yStar) ∈ cardConRelaxFeasible X 1 := by
    rw [mem_cardConRelaxFeasible_iff, spoLinFeasible_iff, hadamard_eq_zero_iff]
    refine ⟨⟨trivial, fun i ↦ by simp [xStar], fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> norm_num [yStar]
    · rw [inner_allOnes_eq_sum, Fin.sum_univ_two]
      norm_num [yStar]
  have hrelax_min : IsLocalMinOn (fun z ↦ f z.1) (cardConRelaxFeasible X 1) (xStar, yStar) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    have hy0_cont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        z.2 0) (xStar, yStar) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp continuousAt_snd
    have hy0_pos : ∀ᶠ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) in
        𝓝 (xStar, yStar), (0 : ℝ) < z.2 0 :=
      hy0_cont.eventually (Ioi_mem_nhds (by norm_num [yStar]))
    filter_upwards [hy0_pos] with z hz_pos hz_feas
    rw [mem_cardConRelaxFeasible_iff, spoLinFeasible_iff, hadamard_eq_zero_iff] at hz_feas
    have hx0 : z.1 0 = 0 := (mul_eq_zero.1 (hz_feas.1.2.1 0)).resolve_right hz_pos.ne'
    change f xStar ≤ f z.1
    simp [f, xStar, hx0]
  have hnot_cc : ¬ IsLocalMinOn f (cardConFeasible X 1) xStar := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨r, hr, hball⟩ := hmin
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (-(r / 2))
    have hnorm : dist x xStar < r := by
      rw [dist_eq_norm, show xStar = 0 from rfl, sub_zero, EuclideanSpace.norm_eq]
      have hx0 : x 0 = -(r / 2) := by simp [x]
      have hx1 : x 1 = 0 := by simp [x]
      rw [Fin.sum_univ_two, hx0, hx1, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hr,
        abs_of_pos two_pos, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (by positivity)]
      exact half_lt_self hr
    have hfeas_x : x ∈ cardConFeasible X 1 :=
      ⟨trivial, by rw [EuclideanSpace.l0Norm_single_of_ne_zero 0 (neg_ne_zero.2 (half_pos hr).ne')]⟩
    have hfx : f x = -(r / 2) := by simp [f, x]
    have hfx0 : f xStar = 0 := by simp [f, xStar]
    linarith [hball hnorm hfeas_x]
  exact ⟨f, X, 1, xStar, yStar, hf_cont, hyStar_feas, hrelax_min, hxStar, hnot_cc⟩

/-- A global solution `x*` of both the cardinality-constrained problem (`κ = ‖x*‖_0`) and the
cardinality minimization problem (`δ = f(x*)`) need not be a global minimum of `(SPO)` for any
`ρ > 0`. -/
theorem exists_cardCon_cardMin_sol_not_spoObj_sol :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (xStar : EuclideanSpace ℝ (Fin 2)) (κ : ℕ) (δ : ℝ),
      ContDiff ℝ 2 f ∧ κ = EuclideanSpace.l0Norm xStar ∧ δ = f xStar ∧
      xStar ∈ cardConFeasible X κ ∧ IsMinOn f (cardConFeasible X κ) xStar ∧
      xStar ∈ cardMinFeasible f X δ ∧
      IsMinOn (fun x ↦ (EuclideanSpace.l0Norm x : ℝ)) (cardMinFeasible f X δ) xStar ∧
      ∀ ρ : ℝ, 0 < ρ → ¬ IsMinOn (spoObj f ρ) X xStar := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 * x 1 - 4) ^ 2 + (x 0 - 2) ^ 2
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hf_cd : ContDiff ℝ 2 f := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := 2)
    exact (((hp0.mul hp1).sub contDiff_const).pow 2).add ((hp0.sub contDiff_const).pow 2)
  have hl0_xStar : EuclideanSpace.l0Norm xStar = 1 := by
    have heq : xStar = EuclideanSpace.single (0 : Fin 2) 2 := by
      ext i; fin_cases i <;> simp [xStar]
    rw [heq, EuclideanSpace.l0Norm_single_of_ne_zero 0 (by norm_num)]
  have hfxStar : f xStar = 16 := by norm_num [f, xStar]
  have hcc_min : IsMinOn f (cardConFeasible X 1) xStar := by
    intro x hx; rw [mem_cardConFeasible_iff] at hx
    have hprod : x 0 * x 1 = 0 := by
      by_contra hne
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter (fun i : Fin 2 ↦ x i ≠ 0) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi ⊢
        rcases hi with rfl | rfl <;> [exact left_ne_zero_of_mul hne; exact right_ne_zero_of_mul hne]
      have hcard : 2 ≤ EuclideanSpace.l0Norm x := by
        rw [EuclideanSpace.l0Norm_def]; exact (Finset.card_le_card hsub).trans_eq' (by simp)
      omega
    dsimp only; rw [hfxStar]
    have hsq : 0 ≤ (x 0 - 2) ^ 2 := sq_nonneg _
    change 16 ≤ (x 0 * x 1 - 4) ^ 2 + (x 0 - 2) ^ 2
    rw [hprod]; linarith
  have hcm_min : IsMinOn (fun x ↦ (EuclideanSpace.l0Norm x : ℝ))
      (cardMinFeasible f X 16) xStar := by
    intro x hx; rw [mem_cardMinFeasible_iff] at hx
    have hne : x ≠ 0 := by rintro rfl; have hf0 : f 0 = 20 := (by norm_num [f]); linarith [hx.2]
    dsimp only; rw [hl0_xStar]; exact_mod_cast EuclideanSpace.l0Norm_pos_of_ne_zero hne
  have hnot_spo : ∀ ρ : ℝ, 0 < ρ → ¬ IsMinOn (spoObj f ρ) X xStar := by
    intro ρ _hρ hmin
    by_cases hρ16 : ρ < 16
    · let x2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
      have hl0_x2 : EuclideanSpace.l0Norm x2 = 2 := by
        rw [EuclideanSpace.l0Norm_def]
        have hset : Finset.univ.filter (fun i : Fin 2 ↦ x2 i ≠ 0) = Finset.univ := by
          ext i; fin_cases i <;> simp [x2]
        rw [hset, Finset.card_univ, Fintype.card_fin]
      have hfx2 : f x2 = 0 := by norm_num [f, x2]
      have hle := hmin (show x2 ∈ X from trivial)
      simp only [Set.mem_ofPred_eq, spoObj_apply, hfxStar, hl0_xStar, hfx2, hl0_x2] at hle
      norm_num at hle; linarith
    · have hle := hmin (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ X from trivial)
      have hf0 : f 0 = 20 := by norm_num [f]
      simp only [Set.mem_ofPred_eq, spoObj_apply, hfxStar, hl0_xStar, hf0,
        EuclideanSpace.l0Norm_zero] at hle
      norm_num at hle; linarith
  exact ⟨f, X, xStar, 1, 16, hf_cd, hl0_xStar.symm, hfxStar.symm,
    ⟨trivial, hl0_xStar.le⟩, hcc_min, ⟨trivial, hfxStar.le⟩,
    by simpa [hfxStar] using hcm_min, hnot_spo⟩

end CardinalityComparison

end Papers.arxiv_2210_09589
