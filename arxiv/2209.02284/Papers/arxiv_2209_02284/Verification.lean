module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Tan, Dimos V. Dimarogonas,
   "Compatibility checking of multiple control barrier functions for input constrained systems",
   arXiv:2209.02284 (v1), https://arxiv.org/abs/2209.02284. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02284.Prelims
public import Papers.arxiv_2209_02284.GridSampling
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# CBF Compatibility Verification Algorithm

This module formalizes Section III.B of Xiao Tan and Dimos V. Dimarogonas,
"Compatibility checking of multiple control barrier functions for input constrained systems"
(`arXiv:2209.02284v1`), under standard Lean axioms.

## Main declarations

1. **Induced matrix $\ell_\infty$ and $\ell_1$ norms**:
   `matrixLinftyNorm`, `matrixLinftyNorm_eq_linfty_opNorm`, `norm_mulVec_le_matrixLinftyNorm_mul`,
   `matrixLinftyNorm_le_iff`, `matrixL1Norm`, `matrixL1Norm_eq_matrixLinftyNorm_transpose`,
   `matrixL1Norm_le_iff`, `sum_abs_mulVec_le_matrixL1Norm_mul`.
2. **Pointwise compatibility margin and CBF Lipschitz bounds**:
   `cbfPointwiseMargin`, `compatMargin`, `optimalInput`, `exists_optimalInput`,
   `compatMargin_nonneg_iff`, `compatMargin_ge_iff`, `HasCbfLipschitzBoundsOn`.
3. **Guaranteed compatible radius and probe-and-expand certificate**:
   `expandRadius`, `expandRadiusReal`, `proposition3_probe_and_expand`,
   `proposition3_probe_and_expand_real`, `proposition3_optimal`.
4. **Compatibility checking algorithm and main verification theorem**:
   `checkingThickBox`, `checkingKernel`, `activeCenters`, `literalActiveCenters`,
   `algReturnsFalseAt`, `algReturnsTrueAt`, `algLBCaseCAt`, `theorem1_part1_sound_true`,
   `theorem1_part1_sound_false`, `theorem1_part2_termination`, `theorem1_part3_lower_bound`.

## Source correspondence

- Matrix $\ell_\infty$ norm (footnote 1, line 413): `matrixLinftyNorm`,
  `matrixLinftyNorm_eq_linfty_opNorm`.
- Eq. (10): `cbfPointwiseMargin`, `compatMargin`, `optimalInput`.
- Eq. (12): `HasCbfLipschitzBoundsOn`.
- Eq. (11): `expandRadius`, `expandRadiusReal`.
- Proposition 3: `proposition3_probe_and_expand`,
  `proposition3_probe_and_expand_real`, `proposition3_optimal`.
- Algorithm 2: `checkingThickBox`, `checkingKernel`,
  `activeCenters`, `literalActiveCenters`, `algReturnsFalseAt`, `algReturnsTrueAt`,
  `algLBCaseCAt`.
- Theorem 1 and Eq. (15):
  `theorem1_part1_sound_true`, `theorem1_part1_sound_false`, `theorem1_part2_termination`,
  `theorem1_part3_lower_bound`.

## Formalization Notes

- In Algorithm 2, Line 12 literally passes `B(x, r) \ B(x, \rho)` to `GridSampling`, which need
  not be compact and can drift outside `Bound(C)`. The verified algorithm uses
  `closure ((nCube x r ∩ checkingKernel C r₀ lam) \ nCube x \rho)` (`activeCenters`), while
  `literalActiveCenters` records the literal Line 12 update for explicit counterexample analysis.
- When `LA * ‖u*‖ + Lb = 0` and `c > 0`, Eq. (11) has a zero denominator; `expandRadius` encodes
  this exact degenerate case as `⊤` in `WithTop ℝ`. In Theorem 1(3), if `G_M = \emptyset` at
  round `M`, the `while` loop terminates returning `True` at round `M` (`k ≤ M`).
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2209_02284

/-! ## 1. Matrix Norms -/

section MatrixNorms

/-- Induced matrix $\ell_\infty$ operator norm $\|A\|_\infty = \max_i \sum_j |A_{ij}|$. -/
noncomputable def matrixLinftyNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖A i j‖₊ : ℝ≥0)

/-- Defining equality for `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixLinftyNorm A =
      ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) :=
  rfl

/-- Nonnegativity of `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixLinftyNorm A :=
  NNReal.coe_nonneg _

section
open scoped Matrix.Norms.Operator

/-- Exact agreement between `matrixLinftyNorm` and Mathlib's scoped `Matrix.Norms.Operator` norm. -/
theorem matrixLinftyNorm_eq_linfty_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixLinftyNorm A = ‖A‖ :=
  (Matrix.linfty_opNorm_def A).symm

/-- Induced $\ell_\infty$ operator bound $\|A v\|_\infty \le \|A\|_\infty \|v\|_\infty$. -/
theorem norm_mulVec_le_matrixLinftyNorm_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ‖A *ᵥ v‖ ≤ matrixLinftyNorm A * ‖v‖ := by
  rw [matrixLinftyNorm_eq_linfty_opNorm]
  exact Matrix.linfty_opNorm_mulVec A v

end

/-- Upper-bound characterization of `matrixLinftyNorm A ≤ M`. -/
theorem matrixLinftyNorm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {M : ℝ} :
    matrixLinftyNorm A ≤ M ↔ 0 ≤ M ∧ ∀ i, ∑ j : Fin n, |A i j| ≤ M := by
  constructor
  · intro h
    refine ⟨(matrixLinftyNorm_nonneg A).trans h, fun i ↦ ?_⟩
    have hrow : (∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) ≤
        (Finset.univ : Finset (Fin m)).sup fun k ↦ ∑ j : Fin n, ‖A k j‖₊ :=
      Finset.le_sup (f := fun k ↦ ∑ j : Fin n, ‖A k j‖₊) (Finset.mem_univ i)
    have hrowR : (∑ j : Fin n, |A i j|) ≤ matrixLinftyNorm A := by
      have : (∑ j : Fin n, |A i j|) = ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
      rw [this, matrixLinftyNorm_def]
      exact_mod_cast hrow
    exact hrowR.trans h
  · rintro ⟨hM, hrows⟩
    let Mnn : ℝ≥0 := ⟨M, hM⟩
    have hsup : ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖A i j‖₊) ≤ Mnn := by
      refine Finset.sup_le fun i _ ↦ ?_
      change ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ M
      have : ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) = ∑ j : Fin n, |A i j| := by
        simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
      rw [this]
      exact hrows i
    exact_mod_cast hsup

/-- Induced matrix $\ell_1$ norm $\|A\|_1 = \max_j \sum_i |A_{ij}|$. -/
noncomputable def matrixL1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).sup fun j ↦ ∑ i : Fin m, ‖A i j‖₊ : ℝ≥0)

/-- Defining equality for `matrixL1Norm`. -/
theorem matrixL1Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixL1Norm A =
      ((Finset.univ : Finset (Fin n)).sup fun j ↦ ∑ i : Fin m, ‖A i j‖₊ : ℝ≥0) :=
  rfl

/-- Exact duality identity $\|A\|_1 = \|A^\top\|_\infty$. -/
theorem matrixL1Norm_eq_matrixLinftyNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixL1Norm A = matrixLinftyNorm Aᵀ :=
  rfl

/-- Nonnegativity of `matrixL1Norm`. -/
theorem matrixL1Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixL1Norm A :=
  NNReal.coe_nonneg _

/-- Upper-bound characterization of `matrixL1Norm A ≤ M`. -/
theorem matrixL1Norm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {M : ℝ} :
    matrixL1Norm A ≤ M ↔ 0 ≤ M ∧ ∀ j, ∑ i : Fin m, |A i j| ≤ M := by
  rw [matrixL1Norm_eq_matrixLinftyNorm_transpose, matrixLinftyNorm_le_iff]
  rfl

/-- Induced $\ell_1$ operator bound $\|A v\|_1 \le \|A\|_1 \|v\|_1$. -/
theorem sum_abs_mulVec_le_matrixL1Norm_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ∑ i : Fin m, |(A *ᵥ v) i| ≤ matrixL1Norm A * ∑ j : Fin n, |v j| := by
  have hcol : ∀ j, ∑ i : Fin m, |A i j| ≤ matrixL1Norm A :=
    (matrixL1Norm_le_iff.mp le_rfl).2
  calc
    ∑ i : Fin m, |(A *ᵥ v) i| = ∑ i : Fin m, |∑ j : Fin n, A i j * v j| := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| * |v j| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ A i j * v j) Finset.univ
    _ = ∑ j : Fin n, (∑ i : Fin m, |A i j|) * |v j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin n, matrixL1Norm A * |v j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)
    _ = matrixL1Norm A * ∑ j : Fin n, |v j| := by
      rw [← Finset.mul_sum]

end MatrixNorms

/-! ## 2. Compatibility Margin and CBF Lipschitz Bounds -/

section CompatibilityMargin

/-- Pointwise margin $\min_i (A(x) u + b(x))_i$ for a candidate control input `u` at state `x`. -/
noncomputable def cbfPointwiseMargin {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i

/-- Defining equality for `cbfPointwiseMargin`. -/
theorem cbfPointwiseMargin_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    cbfPointwiseMargin f g h α x u =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i :=
  rfl

/-- Each constraint coordinate is at least `cbfPointwiseMargin`. -/
theorem cbfPointwiseMargin_le {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin N) :
    cbfPointwiseMargin f g h α x u ≤ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower-bound characterization of `c ≤ cbfPointwiseMargin`. -/
theorem le_cbfPointwiseMargin_iff {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ} {c : ℝ} :
    c ≤ cbfPointwiseMargin f g h α x u ↔
      ∀ i, c ≤ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i := by
  rw [cbfPointwiseMargin_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Continuity of `u ↦ cbfPointwiseMargin f g h α x u` for fixed state `x`. -/
theorem continuous_cbfPointwiseMargin {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) :
    Continuous (cbfPointwiseMargin f g h α x) := by
  classical
  have hrow : ∀ i : Fin N, Continuous (fun u : Fin m → ℝ ↦
      (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i) := fun i ↦ by
    change Continuous (fun u : Fin m → ℝ ↦
      (∑ j : Fin m, cbfMatrix g h x i j * u j) + cbfVector f h α x i)
    fun_prop
  have hfin : ∀ s : Finset (Fin N), (hs : s.Nonempty) →
      Continuous (fun u ↦ s.inf' hs fun i ↦ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a t hat ih =>
        intro _
        by_cases ht : t.Nonempty
        · have heq : (fun u ↦ (insert a t).inf' (Finset.insert_nonempty a t)
              fun i ↦ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i) =
              fun u ↦ min ((cbfMatrix g h x *ᵥ u + cbfVector f h α x) a)
                (t.inf' ht fun i ↦ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i) := by
            ext u; exact Finset.inf'_insert ht _
          rw [heq]
          exact (hrow a).min (ih ht)
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          subst ht
          simpa using hrow a
  exact hfin Finset.univ Finset.univ_nonempty

/-- Optimal compatibility margin $c(x) = \sup_{u \in U} \min_i (A(x) u + b(x))_i$. -/
noncomputable def compatMargin {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup ((cbfPointwiseMargin f g h α x) '' U)

/-- Defining equality for `compatMargin`. -/
theorem compatMargin_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) :
    compatMargin f g h α U x = sSup ((cbfPointwiseMargin f g h α x) '' U) :=
  rfl

/-- Upper bound for `compatMargin` from a uniform upper bound over nonempty `U`. -/
theorem compatMargin_le_of_forall {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (x : Fin n → ℝ) {b : ℝ}
    (hb : ∀ u ∈ U, cbfPointwiseMargin f g h α x u ≤ b) :
    compatMargin f g h α U x ≤ b := by
  rw [compatMargin_def]
  exact csSup_le (hU_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hb u hu)

/-- Lower bound for `compatMargin` from any admissible witness in compact `U`. -/
theorem le_compatMargin_of_mem {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (x : Fin n → ℝ)
    {u : Fin m → ℝ} (hu : u ∈ U) :
    cbfPointwiseMargin f g h α x u ≤ compatMargin f g h α U x := by
  have hbdd : BddAbove ((cbfPointwiseMargin f g h α x) '' U) :=
    (hU_comp.image (continuous_cbfPointwiseMargin f g h α x)).bddAbove
  exact le_csSup hbdd ⟨u, hu, rfl⟩

/-- Attainment of `compatMargin` at an optimal input in nonempty compact `U`. -/
theorem exists_optimalInput {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (x : Fin n → ℝ) :
    ∃ u ∈ U, compatMargin f g h α U x = cbfPointwiseMargin f g h α x u := by
  obtain ⟨u, hu, hmax⟩ :=
    hU_comp.exists_isMaxOn hU_ne (continuous_cbfPointwiseMargin f g h α x).continuousOn
  refine ⟨u, hu, le_antisymm ?_ (le_compatMargin_of_mem hU_comp x hu)⟩
  exact compatMargin_le_of_forall hU_ne x fun v hv ↦ hmax hv

/-- Canonical optimal input attaining `compatMargin` when `U` is nonempty and compact (totalized
to `0` otherwise). -/
noncomputable def optimalInput {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) : Fin m → ℝ :=
  @dite (Fin m → ℝ) (U.Nonempty ∧ IsCompact U) (Classical.propDecidable _)
    (fun hU ↦ Classical.choose (exists_optimalInput f g h α hU.1 hU.2 x))
    (fun _ ↦ 0)

/-- Defining equality for `optimalInput`. -/
theorem optimalInput_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) :
    optimalInput f g h α U x =
      @dite (Fin m → ℝ) (U.Nonempty ∧ IsCompact U) (Classical.propDecidable _)
        (fun hU ↦ Classical.choose (exists_optimalInput f g h α hU.1 hU.2 x))
        (fun _ ↦ 0) :=
  rfl

/-- Membership of `optimalInput` in `U` when `U` is nonempty and compact. -/
theorem optimalInput_mem {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (x : Fin n → ℝ) :
    optimalInput f g h α U x ∈ U := by
  rw [optimalInput_def]
  split_ifs with hU
  · exact (Classical.choose_spec (exists_optimalInput f g h α hU.1 hU.2 x)).1
  · exact absurd ⟨hU_ne, hU_comp⟩ hU

/-- `compatMargin` equals `cbfPointwiseMargin` evaluated at `optimalInput`. -/
theorem compatMargin_eq_cbfPointwiseMargin_optimalInput {n m N : ℕ} [NeZero N]
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ) {U : Set (Fin m → ℝ)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (x : Fin n → ℝ) :
    compatMargin f g h α U x =
      cbfPointwiseMargin f g h α x (optimalInput f g h α U x) := by
  rw [optimalInput_def]
  split_ifs with hU
  · exact (Classical.choose_spec (exists_optimalInput f g h α hU.1 hU.2 x)).2
  · exact absurd ⟨hU_ne, hU_comp⟩ hU

/-- Equivalence between `η ≤ compatMargin` and nonemptiness of `robustCbfAdmissibleSet`. -/
theorem compatMargin_ge_iff {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {η : ℝ} {x : Fin n → ℝ} :
    η ≤ compatMargin f g h α U x ↔ (robustCbfAdmissibleSet f g h α U η x).Nonempty := by
  constructor
  · intro hη
    refine ⟨optimalInput f g h α U x, ?_⟩
    rw [mem_robustCbfAdmissibleSet_iff_matrix]
    refine ⟨optimalInput_mem f g h α hU_ne hU_comp x, ?_⟩
    rw [← le_cbfPointwiseMargin_iff, ← compatMargin_eq_cbfPointwiseMargin_optimalInput f g h α
      hU_ne hU_comp x]
    exact hη
  · rintro ⟨u, hu⟩
    rw [mem_robustCbfAdmissibleSet_iff_matrix] at hu
    have hpt : η ≤ cbfPointwiseMargin f g h α x u := le_cbfPointwiseMargin_iff.mpr hu.2
    exact hpt.trans (le_compatMargin_of_mem hU_comp x hu.1)

/-- Equivalence between `0 ≤ compatMargin` and nonemptiness of `cbfAdmissibleSet`. -/
theorem compatMargin_nonneg_iff {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {x : Fin n → ℝ} :
    0 ≤ compatMargin f g h α U x ↔ (cbfAdmissibleSet f g h α U x).Nonempty := by
  simpa only [robustCbfAdmissibleSet_zero] using compatMargin_ge_iff hU_ne hU_comp (η := 0)

/-- Lipschitz bounds `LA` and `Lb` for `cbfMatrix` (in `matrixLinftyNorm`) and `cbfVector` (in
the $\ell_\infty$ norm on `Fin N → ℝ`) on a set `S`. -/
def HasCbfLipschitzBoundsOn {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (S : Set (Fin n → ℝ)) (LA Lb : ℝ) : Prop :=
  0 ≤ LA ∧ 0 ≤ Lb ∧
    (∀ x ∈ S, ∀ x' ∈ S, matrixLinftyNorm (cbfMatrix g h x - cbfMatrix g h x') ≤ LA * ‖x - x'‖) ∧
    (∀ x ∈ S, ∀ x' ∈ S, ‖cbfVector f h α x - cbfVector f h α x'‖ ≤ Lb * ‖x - x'‖)

/-- Defining equality for `HasCbfLipschitzBoundsOn`. -/
theorem hasCbfLipschitzBoundsOn_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (S : Set (Fin n → ℝ)) (LA Lb : ℝ) :
    HasCbfLipschitzBoundsOn f g h α S LA Lb =
      (0 ≤ LA ∧ 0 ≤ Lb ∧
        (∀ x ∈ S, ∀ x' ∈ S,
          matrixLinftyNorm (cbfMatrix g h x - cbfMatrix g h x') ≤ LA * ‖x - x'‖) ∧
        (∀ x ∈ S, ∀ x' ∈ S, ‖cbfVector f h α x - cbfVector f h α x'‖ ≤ Lb * ‖x - x'‖)) :=
  rfl

/-- Characterization of `HasCbfLipschitzBoundsOn`. -/
@[simp, grind =]
theorem hasCbfLipschitzBoundsOn_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {S : Set (Fin n → ℝ)} {LA Lb : ℝ} :
    HasCbfLipschitzBoundsOn f g h α S LA Lb ↔
      0 ≤ LA ∧ 0 ≤ Lb ∧
        (∀ x ∈ S, ∀ x' ∈ S,
          matrixLinftyNorm (cbfMatrix g h x - cbfMatrix g h x') ≤ LA * ‖x - x'‖) ∧
        (∀ x ∈ S, ∀ x' ∈ S, ‖cbfVector f h α x - cbfVector f h α x'‖ ≤ Lb * ‖x - x'‖) :=
  Iff.rfl

/-- Restriction of `HasCbfLipschitzBoundsOn` to a subset `S' ⊆ S`. -/
theorem HasCbfLipschitzBoundsOn.mono {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {S S' : Set (Fin n → ℝ)} {LA Lb : ℝ}
    (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb) (hsub : S' ⊆ S) :
    HasCbfLipschitzBoundsOn f g h α S' LA Lb :=
  ⟨hlip.1, hlip.2.1, fun x hx x' hx' ↦ hlip.2.2.1 x (hsub hx) x' (hsub hx'),
    fun x hx x' hx' ↦ hlip.2.2.2 x (hsub hx) x' (hsub hx')⟩

/-- Monotonicity of `HasCbfLipschitzBoundsOn` in the Lipschitz constants `LA ≤ LA'` and
`Lb ≤ Lb'`. -/
theorem HasCbfLipschitzBoundsOn.increase {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {S : Set (Fin n → ℝ)} {LA Lb LA' Lb' : ℝ}
    (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb) (hA : LA ≤ LA') (hB : Lb ≤ Lb') :
    HasCbfLipschitzBoundsOn f g h α S LA' Lb' :=
  ⟨hlip.1.trans hA, hlip.2.1.trans hB,
    fun x hx x' hx' ↦ (hlip.2.2.1 x hx x' hx').trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _)),
    fun x hx x' hx' ↦ (hlip.2.2.2 x hx x' hx').trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))⟩

end CompatibilityMargin

/-! ## 3. Guaranteed Compatible Radius and Probe-and-Expand Certificate -/

section ProbeAndExpand

/-- Guaranteed compatible cube side length $\rho(x) \in \mathbb{R} \cup \{\infty\}$, equal to
`2 * c / (LA * uNorm + Lb)` when the denominator is nonzero, `⊤` when `LA * uNorm + Lb = 0` and
`0 < c`, and `0` otherwise. -/
noncomputable def expandRadius (LA Lb c uNorm : ℝ) : WithTop ℝ :=
  if LA * uNorm + Lb = 0 then (if 0 < c then ⊤ else 0) else ↑(2 * c / (LA * uNorm + Lb))

/-- Defining equality for `expandRadius`. -/
theorem expandRadius_def (LA Lb c uNorm : ℝ) :
    expandRadius LA Lb c uNorm =
      if LA * uNorm + Lb = 0 then (if 0 < c then ⊤ else 0) else ↑(2 * c / (LA * uNorm + Lb)) :=
  rfl

/-- Real-valued guaranteed compatible cube side length (totalized to `0` when the denominator
`LA * uNorm + Lb = 0`). -/
noncomputable def expandRadiusReal (LA Lb c uNorm : ℝ) : ℝ :=
  if LA * uNorm + Lb = 0 then 0 else 2 * c / (LA * uNorm + Lb)

/-- Defining equality for `expandRadiusReal`. -/
theorem expandRadiusReal_def (LA Lb c uNorm : ℝ) :
    expandRadiusReal LA Lb c uNorm =
      if LA * uNorm + Lb = 0 then 0 else 2 * c / (LA * uNorm + Lb) :=
  rfl

/-- Nonnegativity of `expandRadiusReal` under nonnegative parameters. -/
theorem expandRadiusReal_nonneg {LA Lb c uNorm : ℝ} (hA : 0 ≤ LA) (hB : 0 ≤ Lb) (hc : 0 ≤ c)
    (hu : 0 ≤ uNorm) :
    0 ≤ expandRadiusReal LA Lb c uNorm := by
  rw [expandRadiusReal_def]
  split_ifs with h0
  · exact le_rfl
  · positivity

/-- When `c ≤ 0`, `expandRadius` evaluates to `0` (as a `WithTop ℝ`). -/
theorem expandRadius_of_nonpos {LA Lb c uNorm : ℝ} (hc : c ≤ 0) (hA : 0 ≤ LA) (hB : 0 ≤ Lb)
    (hu : 0 ≤ uNorm) :
    expandRadius LA Lb c uNorm ≤ (0 : ℝ) := by
  rw [expandRadius_def]
  split_ifs with h0 hpos
  · exact absurd hpos (not_lt.mpr hc)
  · exact le_rfl
  · exact_mod_cast div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **Probe-and-expand certificate**: if `uStar ∈ U` satisfies `(A(x) uStar + b(x))_i ≥ c > 0`
and `x' ∈ S` satisfies `2 * ‖x' - x‖ ≤ expandRadius LA Lb c ‖uStar‖` in `WithTop ℝ`, then `uStar`
remains CBF-admissible at `x'`. -/
theorem proposition3_probe_and_expand {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {S : Set (Fin n → ℝ)} {LA Lb c : ℝ}
    (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb) {x x' : Fin n → ℝ} (hx : x ∈ S)
    (hx' : x' ∈ S) {uStar : Fin m → ℝ} (hu : uStar ∈ U) (hc : 0 < c)
    (hmargin : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hr : ((2 * ‖x' - x‖ : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖) :
    uStar ∈ cbfAdmissibleSet f g h α U x' := by
  rw [mem_cbfAdmissibleSet_iff_matrix]
  refine ⟨hu, fun i ↦ ?_⟩
  let err : Fin N → ℝ :=
    (cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar + (cbfVector f h α x' - cbfVector f h α x)
  have herr_eq : (cbfMatrix g h x' *ᵥ uStar + cbfVector f h α x') i =
      (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i + err i := by
    simp only [err, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec]
    ring
  have hnorm_err : ‖err‖ ≤ (LA * ‖uStar‖ + Lb) * ‖x' - x‖ := by
    have h1 : ‖(cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar‖ ≤ LA * ‖x' - x‖ * ‖uStar‖ :=
      (norm_mulVec_le_matrixLinftyNorm_mul _ uStar).trans
        (mul_le_mul_of_nonneg_right (hlip.2.2.1 x' hx' x hx) (norm_nonneg _))
    have h2 : ‖cbfVector f h α x' - cbfVector f h α x‖ ≤ Lb * ‖x' - x‖ :=
      hlip.2.2.2 x' hx' x hx
    calc
      ‖err‖ ≤ ‖(cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar‖ +
          ‖cbfVector f h α x' - cbfVector f h α x‖ := norm_add_le _ _
      _ ≤ LA * ‖x' - x‖ * ‖uStar‖ + Lb * ‖x' - x‖ := add_le_add h1 h2
      _ = (LA * ‖uStar‖ + Lb) * ‖x' - x‖ := by ring
  have herr_le_c : ‖err‖ ≤ c := by
    by_cases hdenom : LA * ‖uStar‖ + Lb = 0
    · rw [hdenom, zero_mul] at hnorm_err
      exact hnorm_err.trans hc.le
    · have hdenom_pos : 0 < LA * ‖uStar‖ + Lb :=
        lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) (Ne.symm hdenom)
      have hrho : expandRadius LA Lb c ‖uStar‖ = ↑(2 * c / (LA * ‖uStar‖ + Lb)) := by
        rw [expandRadius_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdenom]
      rw [hrho, WithTop.coe_le_coe] at hr
      have hmul : (LA * ‖uStar‖ + Lb) * (2 * ‖x' - x‖) ≤ 2 * c := by
        rw [← le_div_iff₀' hdenom_pos]
        exact hr
      exact hnorm_err.trans (by linarith)
  have herr_coord : -c ≤ err i := by
    have habs : |err i| ≤ c := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm err i).trans herr_le_c
    exact (abs_le.mp habs).1
  rw [herr_eq]
  linarith [hmargin i]

/-- Explicit real-radius form of the probe-and-expand certificate when `0 < LA * ‖uStar‖ + Lb`. -/
theorem proposition3_probe_and_expand_real {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {S : Set (Fin n → ℝ)} {LA Lb c : ℝ}
    (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb) {x x' : Fin n → ℝ} (hx : x ∈ S)
    {uStar : Fin m → ℝ} (hu : uStar ∈ U) (hc : 0 < c)
    (hmargin : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hdenom : 0 < LA * ‖uStar‖ + Lb)
    (hx' : x' ∈ nCube x (2 * c / (LA * ‖uStar‖ + Lb)) ∩ S) :
    uStar ∈ cbfAdmissibleSet f g h α U x' := by
  have hr_pos : 0 ≤ 2 * c / (LA * ‖uStar‖ + Lb) := by positivity
  have hnorm : 2 * ‖x' - x‖ ≤ 2 * c / (LA * ‖uStar‖ + Lb) := by
    have hmem := (mem_nCube_iff_norm_sub_le hr_pos).mp hx'.1
    linarith
  have hwt : ((2 * ‖x' - x‖ : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖ := by
    rw [expandRadius_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdenom.ne']
    exact_mod_cast hnorm
  exact proposition3_probe_and_expand hlip hx hx'.2 hu hc hmargin hwt

/-- Cube/top specialization of the probe-and-expand certificate: admissibility holds on `nCube x ρ
∩ S` when `expandRadius = ↑ρ`, and on all of `S` when `expandRadius = ⊤`. -/
theorem proposition3_probe_and_expand_of_eq {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {S : Set (Fin n → ℝ)} {LA Lb c : ℝ}
    (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb) {x x' : Fin n → ℝ} (hx : x ∈ S)
    (hx' : x' ∈ S) {uStar : Fin m → ℝ} (hu : uStar ∈ U) (hc : 0 < c)
    (hmargin : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hcase : (∃ ρ : ℝ, 0 ≤ ρ ∧ expandRadius LA Lb c ‖uStar‖ = ↑ρ ∧ x' ∈ nCube x ρ) ∨
      expandRadius LA Lb c ‖uStar‖ = ⊤) :
    uStar ∈ cbfAdmissibleSet f g h α U x' := by
  have hwt : ((2 * ‖x' - x‖ : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖ := by
    rcases hcase with ⟨ρ, hρ, hrad, hx'_cube⟩ | htop
    · rw [hrad]
      have hnorm := (mem_nCube_iff_norm_sub_le hρ).mp hx'_cube
      exact WithTop.coe_le_coe.mpr (by linarith)
    · rw [htop]
      exact le_top
  exact proposition3_probe_and_expand hlip hx hx' hu hc hmargin hwt

/-- Optimal-input specialization of the probe-and-expand certificate for nonempty compact `U`. -/
theorem proposition3_optimal {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {S : Set (Fin n → ℝ)} {LA Lb : ℝ} (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb)
    {x x' : Fin n → ℝ} (hx : x ∈ S) (hx' : x' ∈ S)
    (hc : 0 < compatMargin f g h α U x)
    (hr : ((2 * ‖x' - x‖ : ℝ) : WithTop ℝ) ≤
      expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖) :
    optimalInput f g h α U x ∈ cbfAdmissibleSet f g h α U x' := by
  have hu : optimalInput f g h α U x ∈ U := optimalInput_mem f g h α hU_ne hU_comp x
  have hmargin : ∀ i, compatMargin f g h α U x ≤
      (cbfMatrix g h x *ᵥ optimalInput f g h α U x + cbfVector f h α x) i := by
    rw [← le_cbfPointwiseMargin_iff,
      ← compatMargin_eq_cbfPointwiseMargin_optimalInput f g h α hU_ne hU_comp x]
  exact proposition3_probe_and_expand hlip hx hx' hu hc hmargin hr

/-- Real-radius specialization of `proposition3_optimal` when `expandRadiusReal` covers `x'`. -/
theorem proposition3_optimal_real {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {S : Set (Fin n → ℝ)} {LA Lb : ℝ} (hlip : HasCbfLipschitzBoundsOn f g h α S LA Lb)
    {x x' : Fin n → ℝ} (hx : x ∈ S) (hx' : x' ∈ S)
    (hc : 0 < compatMargin f g h α U x)
    (hdenom : 0 < LA * ‖optimalInput f g h α U x‖ + Lb)
    (hx'_cube : x' ∈ nCube x
      (expandRadiusReal LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖)) :
    optimalInput f g h α U x ∈ cbfAdmissibleSet f g h α U x' := by
  rw [expandRadiusReal_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdenom.ne'] at hx'_cube
  have hu : optimalInput f g h α U x ∈ U := optimalInput_mem f g h α hU_ne hU_comp x
  have hmargin : ∀ i, compatMargin f g h α U x ≤
      (cbfMatrix g h x *ᵥ optimalInput f g h α U x + cbfVector f h α x) i := by
    rw [← le_cbfPointwiseMargin_iff,
      ← compatMargin_eq_cbfPointwiseMargin_optimalInput f g h α hU_ne hU_comp x]
  exact proposition3_probe_and_expand_real hlip hx hu hc hmargin hdenom ⟨hx'_cube, hx'⟩

end ProbeAndExpand

/-! ## 4. Compatibility Checking Algorithm and Verification Guarantees -/

section VerificationAlgorithm

/-- Thickened bounding box around `C` with margin `(1 - lam) * r₀ / 2` around
`[coordMin C i, coordMax C i]` (empty when `C` is empty). -/
noncomputable def checkingThickBox {n : ℕ} (C : Set (Fin n → ℝ)) (r₀ lam : ℝ) :
    Set (Fin n → ℝ) :=
  @ite (Set (Fin n → ℝ)) C.Nonempty (Classical.propDecidable _)
    (boundBox C ((1 - lam) * r₀)) ∅

/-- Defining equality for `checkingThickBox`. -/
theorem checkingThickBox_def {n : ℕ} (C : Set (Fin n → ℝ)) (r₀ lam : ℝ) :
    checkingThickBox C r₀ lam =
      @ite (Set (Fin n → ℝ)) C.Nonempty (Classical.propDecidable _)
        (boundBox C ((1 - lam) * r₀)) ∅ :=
  rfl

/-- On the empty set, `checkingThickBox` is empty. -/
@[simp, grind =]
theorem checkingThickBox_empty {n : ℕ} (r₀ lam : ℝ) :
    checkingThickBox (∅ : Set (Fin n → ℝ)) r₀ lam = ∅ := by
  rw [checkingThickBox_def]
  split_ifs with hne
  · exact absurd hne Set.not_nonempty_empty
  · rfl

/-- When `C` is nonempty, `checkingThickBox C r₀ lam` equals `boundBox C ((1 - lam) * r₀)`. -/
theorem checkingThickBox_eq_boundBox {n : ℕ} {C : Set (Fin n → ℝ)} (hne : C.Nonempty)
    (r₀ lam : ℝ) :
    checkingThickBox C r₀ lam = boundBox C ((1 - lam) * r₀) := by
  classical
  rw [checkingThickBox_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]

/-- `checkingThickBox C r₀ lam` is always closed. -/
theorem isClosed_checkingThickBox {n : ℕ} (C : Set (Fin n → ℝ)) (r₀ lam : ℝ) :
    IsClosed (checkingThickBox C r₀ lam) := by
  by_cases hne : C.Nonempty
  · rw [checkingThickBox_eq_boundBox hne]
    exact isClosed_boundBox C ((1 - lam) * r₀)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- `checkingThickBox C r₀ lam` is always compact. -/
theorem isCompact_checkingThickBox {n : ℕ} (C : Set (Fin n → ℝ)) (r₀ lam : ℝ) :
    IsCompact (checkingThickBox C r₀ lam) := by
  by_cases hne : C.Nonempty
  · rw [checkingThickBox_eq_boundBox hne]
    exact isCompact_boundBox C ((1 - lam) * r₀)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- For `0 ≤ r₀` and `0 ≤ lam`, `checkingThickBox C r₀ lam` lies inside `boundBox C r₀`. -/
theorem checkingThickBox_subset_boundBox {n : ℕ} (C : Set (Fin n → ℝ)) {r₀ lam : ℝ}
    (hr₀ : 0 ≤ r₀) (hlam : 0 ≤ lam) :
    checkingThickBox C r₀ lam ⊆ boundBox C r₀ := by
  by_cases hne : C.Nonempty
  · rw [checkingThickBox_eq_boundBox hne]
    intro x hx i
    have hxi := hx i
    have hle : (1 - lam) * r₀ ≤ r₀ := by nlinarith
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Safe checking domain `checkingKernel C r₀ lam` obtained by intersecting the initial `n`-cube
cover of `C` with `checkingThickBox C r₀ lam`. -/
noncomputable def checkingKernel {n : ℕ} (C : Set (Fin n → ℝ)) (r₀ lam : ℝ) :
    Set (Fin n → ℝ) :=
  (⋃ p ∈ gridPoints C r₀, nCube p r₀) ∩ checkingThickBox C r₀ lam

/-- Defining equality for `checkingKernel`. -/
theorem checkingKernel_def {n : ℕ} (C : Set (Fin n → ℝ)) (r₀ lam : ℝ) :
    checkingKernel C r₀ lam =
      (⋃ p ∈ gridPoints C r₀, nCube p r₀) ∩ checkingThickBox C r₀ lam :=
  rfl

/-- For compact `C` and `0 < r₀`, `checkingKernel C r₀ lam` is closed. -/
theorem isClosed_checkingKernel {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (lam : ℝ) :
    IsClosed (checkingKernel C r₀ lam) :=
  ((finite_gridPoints hC hr₀).isClosed_biUnion fun _ _ ↦ isClosed_nCube _ _).inter
    (isClosed_checkingThickBox C r₀ lam)

/-- For compact `C` and `0 < r₀`, `checkingKernel C r₀ lam` is compact. -/
theorem isCompact_checkingKernel {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (lam : ℝ) :
    IsCompact (checkingKernel C r₀ lam) :=
  (isCompact_checkingThickBox C r₀ lam).inter_left
    ((finite_gridPoints hC hr₀).isClosed_biUnion fun _ _ ↦ isClosed_nCube _ _)

/-- For `0 ≤ r₀` and `0 ≤ lam`, `checkingKernel C r₀ lam` is contained in `boundBox C r₀`. -/
theorem checkingKernel_subset_boundBox {n : ℕ} (C : Set (Fin n → ℝ)) {r₀ lam : ℝ}
    (hr₀ : 0 ≤ r₀) (hlam : 0 ≤ lam) :
    checkingKernel C r₀ lam ⊆ boundBox C r₀ :=
  Set.inter_subset_right.trans (checkingThickBox_subset_boundBox C hr₀ hlam)

/-- Any compact set `C` lies inside the interior of `checkingKernel C r₀ lam` whenever `0 < r₀`
and `lam < 1`. -/
theorem subset_interior_checkingKernel {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    {r₀ lam : ℝ} (hr₀ : 0 < r₀) (hlam : lam < 1) :
    C ⊆ interior (checkingKernel C r₀ lam) := by
  by_cases hne : C.Nonempty
  · have h1 : C ⊆ interior (⋃ p ∈ gridPoints C r₀, nCube p r₀) :=
      subset_interior_iUnion_nCube_gridPoints hC hr₀
    have h2 : C ⊆ interior (checkingThickBox C r₀ lam) := by
      let m : ℝ := (1 - lam) * r₀ / 2
      have hm_pos : 0 < m := by
        have : 0 < 1 - lam := sub_pos.mpr hlam
        dsimp [m]; positivity
      let V : Set (Fin n → ℝ) :=
        Set.univ.pi fun i ↦ Set.Ioo (coordMin C i - m) (coordMax C i + m)
      have hV_open : IsOpen V := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have hC_V : C ⊆ V := fun x hx ↦ Set.mem_univ_pi.mpr fun i ↦
        ⟨by linarith [coordMin_le_apply hC hx i], by linarith [apply_le_coordMax hC hx i]⟩
      have hV_sub : V ⊆ checkingThickBox C r₀ lam := by
        rw [checkingThickBox_eq_boundBox hne]
        intro x hx i
        have hxi := Set.mem_univ_pi.mp hx i
        exact ⟨hxi.1.le, hxi.2.le⟩
      exact hC_V.trans (interior_maximal hV_sub hV_open)
    rw [checkingKernel_def, interior_inter]
    exact Set.subset_inter h1 h2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact Set.empty_subset _

/-- Specialization of `subset_interior_checkingKernel` to `safeSet h`. -/
theorem safeSet_subset_interior_checkingKernel {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hC : IsCompact (safeSet h)) {r₀ lam : ℝ} (hr₀ : 0 < r₀) (hlam : lam < 1) :
    safeSet h ⊆ interior (checkingKernel (safeSet h) r₀ lam) :=
  subset_interior_checkingKernel hC hr₀ hlam

/-- Any nonempty subset `S' ⊆ checkingKernel C r₀ lam` has `boundBox S' r ⊆ boundBox C r₀`
whenever `r ≤ lam * r₀`. -/
theorem boundBox_child_subset_boundBox {n : ℕ} {C S' : Set (Fin n → ℝ)} {r₀ lam : ℝ}
    (hne : S'.Nonempty) (hsub : S' ⊆ checkingKernel C r₀ lam) {r : ℝ} (hrr : r ≤ lam * r₀) :
    boundBox S' r ⊆ boundBox C r₀ := by
  have hne' : S'.Nonempty := hne
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_box : y₀ ∈ checkingThickBox C r₀ lam := (hsub hy₀).2
  have hC_ne : C.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    subst hnot
    simp at hy₀_box
  have hS'_box : ∀ y ∈ S', y ∈ boundBox C ((1 - lam) * r₀) := fun y hy ↦ by
    have := (hsub hy).2
    rwa [checkingThickBox_eq_boundBox hC_ne] at this
  intro x hx i
  have hmin : coordMin C i - (1 - lam) * r₀ / 2 ≤ coordMin S' i := by
    rw [coordMin_eq_sInf hne' i]
    refine le_csInf (hne'.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hS'_box y hy i).1
  have hmax : coordMax S' i ≤ coordMax C i + (1 - lam) * r₀ / 2 := by
    rw [coordMax_eq_sSup hne' i]
    refine csSup_le (hne'.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hS'_box y hy i).2
  have hxi := hx i
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- For any subset `S' ⊆ checkingKernel C r₀ lam` (possibly empty) and `r ≤ lam * r₀`,
`gridPoints S' r ⊆ boundBox C r₀`. -/
theorem gridPoints_child_subset_boundBox {n : ℕ} {C S' : Set (Fin n → ℝ)} {r₀ lam : ℝ}
    (hsub : S' ⊆ checkingKernel C r₀ lam) {r : ℝ} (hrr : r ≤ lam * r₀) :
    gridPoints S' r ⊆ boundBox C r₀ := by
  by_cases hne : S'.Nonempty
  · exact (gridPoints_subset_boundBox S' r).trans (boundBox_child_subset_boundBox hne hsub hrr)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Round-by-round active `n`-cube centers for the verified compatibility checking algorithm,
refining unchecked intersections with `checkingKernel C r₀ lam` via `closure`. -/
noncomputable def activeCenters {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) : ℕ → Set (Fin n → ℝ)
  | 0 => gridPoints C r₀
  | k + 1 =>
    ⋃ x ∈ {x ∈ activeCenters f g h α U C r₀ lam LA Lb k |
      0 ≤ compatMargin f g h α U x ∧
      ¬ ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖},
      gridPoints
        (closure ((nCube x (lam ^ k * r₀) ∩ checkingKernel C r₀ lam) \
          nCube x (expandRadiusReal LA Lb (compatMargin f g h α U x)
            ‖optimalInput f g h α U x‖)))
        (lam ^ (k + 1) * r₀)

/-- Round-`0` equation for `activeCenters`. -/
theorem activeCenters_zero {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) :
    activeCenters f g h α U C r₀ lam LA Lb 0 = gridPoints C r₀ :=
  rfl

/-- Successor-round equation for `activeCenters`. -/
theorem activeCenters_succ {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    activeCenters f g h α U C r₀ lam LA Lb (k + 1) =
      ⋃ x ∈ {x ∈ activeCenters f g h α U C r₀ lam LA Lb k |
        0 ≤ compatMargin f g h α U x ∧
        ¬ ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
          expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖},
        gridPoints
          (closure ((nCube x (lam ^ k * r₀) ∩ checkingKernel C r₀ lam) \
            nCube x (expandRadiusReal LA Lb (compatMargin f g h α U x)
              ‖optimalInput f g h α U x‖)))
          (lam ^ (k + 1) * r₀) :=
  rfl

/-- Literal set-difference active $n$-cube centers updating `gridPoints (B(x, r) \ B(x, ρ)) (λ r)`
without intersecting with `checkingKernel` or taking closures. -/
noncomputable def literalActiveCenters {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) : ℕ → Set (Fin n → ℝ)
  | 0 => gridPoints C r₀
  | k + 1 =>
    ⋃ x ∈ {x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb k |
      0 ≤ compatMargin f g h α U x ∧
      ¬ ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖},
      gridPoints
        (nCube x (lam ^ k * r₀) \
          nCube x (expandRadiusReal LA Lb (compatMargin f g h α U x)
            ‖optimalInput f g h α U x‖))
        (lam ^ (k + 1) * r₀)

/-- Round-`0` equation for `literalActiveCenters`. -/
theorem literalActiveCenters_zero {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) :
    literalActiveCenters f g h α U C r₀ lam LA Lb 0 = gridPoints C r₀ :=
  rfl

/-- Successor-round equation for `literalActiveCenters`. -/
theorem literalActiveCenters_succ {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    literalActiveCenters f g h α U C r₀ lam LA Lb (k + 1) =
      ⋃ x ∈ {x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb k |
        0 ≤ compatMargin f g h α U x ∧
        ¬ ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
          expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖},
        gridPoints
          (nCube x (lam ^ k * r₀) \
            nCube x (expandRadiusReal LA Lb (compatMargin f g h α U x)
              ‖optimalInput f g h α U x‖))
          (lam ^ (k + 1) * r₀) :=
  rfl

/-- Once `activeCenters` becomes empty, all subsequent rounds remain empty. -/
theorem activeCenters_eq_empty_succ {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {C : Set (Fin n → ℝ)} {r₀ lam LA Lb : ℝ}
    {k : ℕ} (hk : activeCenters f g h α U C r₀ lam LA Lb k = ∅) :
    activeCenters f g h α U C r₀ lam LA Lb (k + 1) = ∅ := by
  rw [activeCenters_succ, hk]
  simp

/-- Monotonicity of emptiness of `activeCenters` across rounds `k₁ ≤ k₂`. -/
theorem activeCenters_eq_empty_of_le {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {C : Set (Fin n → ℝ)} {r₀ lam LA Lb : ℝ}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hk : activeCenters f g h α U C r₀ lam LA Lb k₁ = ∅) :
    activeCenters f g h α U C r₀ lam LA Lb k₂ = ∅ := by
  induction k₂ with
  | zero =>
      obtain rfl : k₁ = 0 := Nat.le_zero.mp hle
      exact hk
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact hk
      · exact activeCenters_eq_empty_succ (ih (Nat.lt_succ_iff.mp hlt))

/-- Every active center in every round stays inside `boundBox C r₀`. -/
theorem activeCenters_subset_boundBox {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    {r₀ lam : ℝ} (hr₀ : 0 < r₀) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (LA Lb : ℝ) (k : ℕ) :
    activeCenters f g h α U C r₀ lam LA Lb k ⊆ boundBox C r₀ := by
  cases k with
  | zero => exact gridPoints_subset_boundBox C r₀
  | succ k =>
      rw [activeCenters_succ]
      refine Set.iUnion₂_subset fun x _ ↦ ?_
      have hsub : closure ((nCube x (lam ^ k * r₀) ∩ checkingKernel C r₀ lam) \
          nCube x (expandRadiusReal LA Lb (compatMargin f g h α U x)
            ‖optimalInput f g h α U x‖)) ⊆ checkingKernel C r₀ lam :=
        closure_minimal
          (Set.sdiff_subset.trans Set.inter_subset_right)
          (isClosed_checkingKernel hC hr₀ lam)
      have hpow : lam ^ (k + 1) * r₀ ≤ lam * r₀ := by
        rw [pow_succ']
        have hlam_pow : lam ^ k ≤ 1 := pow_le_one₀ hlam₀ hlam₁
        have hlr : 0 ≤ lam * r₀ := mul_nonneg hlam₀ hr₀.le
        calc
          lam * lam ^ k * r₀ = lam ^ k * (lam * r₀) := by ring
          _ ≤ 1 * (lam * r₀) := mul_le_mul_of_nonneg_right hlam_pow hlr
          _ = lam * r₀ := one_mul _
      exact gridPoints_child_subset_boundBox hsub hpow

/-- In every round, the set of active centers is finite. -/
theorem finite_activeCenters {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    {r₀ lam : ℝ} (hr₀ : 0 < r₀) (hlam₀ : 0 < lam) (LA Lb : ℝ) (k : ℕ) :
    (activeCenters f g h α U C r₀ lam LA Lb k).Finite := by
  induction k with
  | zero => exact finite_gridPoints hC hr₀
  | succ k ih =>
      rw [activeCenters_succ]
      refine (ih.subset (Set.sep_subset _ _)).biUnion fun x _ ↦ ?_
      have hcomp_child : IsCompact (closure ((nCube x (lam ^ k * r₀) ∩ checkingKernel C r₀ lam) \
          nCube x (expandRadiusReal LA Lb (compatMargin f g h α U x)
            ‖optimalInput f g h α U x‖))) :=
        (isCompact_nCube x (lam ^ k * r₀)).of_isClosed_subset isClosed_closure
          (closure_minimal (Set.sdiff_subset.trans Set.inter_subset_left) (isClosed_nCube _ _))
      have hr_pos : 0 < lam ^ (k + 1) * r₀ := by positivity
      exact finite_gridPoints hcomp_child hr_pos

/-- Round-by-round coverage invariant: if no round `< k` terminates with a negative margin,
every point of `checkingKernel C r₀ lam` either already has a nonempty `cbfAdmissibleSet` or lies
in an active `n`-cube of round `k`. -/
theorem checkingKernel_coverage {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) (k : ℕ)
    (hnonneg : ∀ j < k, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
      0 ≤ compatMargin f g h α U x) :
    ∀ y ∈ checkingKernel C r₀ lam,
      (cbfAdmissibleSet f g h α U y).Nonempty ∨
        y ∈ ⋃ p ∈ activeCenters f g h α U C r₀ lam LA Lb k, nCube p (lam ^ k * r₀) := by
  induction k with
  | zero =>
      intro y hy
      right
      simpa only [pow_zero, one_mul, activeCenters_zero] using hy.1
  | succ k ih =>
      intro y hy
      have hprev : ∀ j < k, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
          0 ≤ compatMargin f g h α U x := fun j hj ↦ hnonneg j (Nat.lt_succ_of_lt hj)
      rcases ih hprev y hy with hadm | hcov
      · exact Or.inl hadm
      · rcases Set.mem_iUnion₂.mp hcov with ⟨x, hx_act, hy_cube⟩
        have hx_box : x ∈ boundBox C r₀ :=
          activeCenters_subset_boundBox f g h α U hC hr₀ hlam₀.le hlam₁.le LA Lb k hx_act
        have hy_box : y ∈ boundBox C r₀ :=
          checkingKernel_subset_boundBox C hr₀.le hlam₀.le hy
        have hcx_ge : 0 ≤ compatMargin f g h α U x :=
          hnonneg k (Nat.lt_succ_self k) x hx_act
        let c : ℝ := compatMargin f g h α U x
        let uStar : Fin m → ℝ := optimalInput f g h α U x
        let rk : ℝ := lam ^ k * r₀
        have hrk_pos : 0 < rk := by dsimp [rk]; positivity
        by_cases hfull : ((rk : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖
        · left
          have hc_pos : 0 < c := by
            rcases hcx_ge.eq_or_lt with heq | hpos
            · exfalso
              have hle0 : expandRadius LA Lb c ‖uStar‖ ≤ (0 : ℝ) :=
                expandRadius_of_nonpos heq.symm.le hlip.1 hlip.2.1 (norm_nonneg _)
              have hle_top : ((rk : ℝ) : WithTop ℝ) ≤ (0 : ℝ) := hfull.trans hle0
              exact absurd (WithTop.coe_le_coe.mp hle_top) (not_le_of_gt hrk_pos)
            · exact hpos
          have hnorm : ((2 * ‖y - x‖ : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖ := by
            have hle_rk : 2 * ‖y - x‖ ≤ rk := by
              have := (mem_nCube_iff_norm_sub_le hrk_pos.le).mp hy_cube
              linarith
            exact (WithTop.coe_le_coe.mpr hle_rk).trans hfull
          exact ⟨uStar, proposition3_optimal hU_ne hU_comp hlip hx_box hy_box hc_pos hnorm⟩
        · have hx_filt : x ∈ {x ∈ activeCenters f g h α U C r₀ lam LA Lb k |
              0 ≤ compatMargin f g h α U x ∧
              ¬ ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
                expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖} :=
            ⟨hx_act, hcx_ge, hfull⟩
          let ρ : ℝ := expandRadiusReal LA Lb c ‖uStar‖
          have hρ_nonneg : 0 ≤ ρ :=
            expandRadiusReal_nonneg hlip.1 hlip.2.1 hcx_ge (norm_nonneg _)
          by_cases hy_ρ : y ∈ nCube x ρ
          · left
            rcases hcx_ge.eq_or_lt with heq | hc_pos
            · have hρ0 : ρ = 0 := by
                dsimp [ρ, expandRadiusReal]
                split_ifs with h0
                · rfl
                · have hc0 : c = 0 := heq.symm
                  rw [hc0]; ring
              rw [hρ0, mem_nCube_iff_norm_sub_le le_rfl, zero_div] at hy_ρ
              have hyx : y = x := sub_eq_zero.mp (norm_le_zero_iff.mp hy_ρ)
              subst hyx
              exact (compatMargin_nonneg_iff hU_ne hU_comp).mp hcx_ge
            · have hdenom_ne : LA * ‖uStar‖ + Lb ≠ 0 := by
                intro h0
                have htop : expandRadius LA Lb c ‖uStar‖ = ⊤ := by
                  rw [expandRadius_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot,
                    ite_eq_left_iff.mpr fun hnot ↦ absurd hc_pos hnot]
                exact hfull (htop ▸ le_top)
              have hdenom_pos : 0 < LA * ‖uStar‖ + Lb :=
                lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) hdenom_ne.symm
              exact ⟨uStar, proposition3_optimal_real hU_ne hU_comp hlip hx_box hy_box hc_pos
                hdenom_pos hy_ρ⟩
          · right
            let S_rem : Set (Fin n → ℝ) :=
              closure ((nCube x rk ∩ checkingKernel C r₀ lam) \ nCube x ρ)
            have hS_comp : IsCompact S_rem :=
              (isCompact_nCube x rk).of_isClosed_subset isClosed_closure
                (closure_minimal (Set.sdiff_subset.trans Set.inter_subset_left)
                  (isClosed_nCube _ _))
            have hy_rem : y ∈ S_rem :=
              subset_closure ⟨⟨hy_cube, hy⟩, hy_ρ⟩
            have hnext_pos : 0 < lam ^ (k + 1) * r₀ := by positivity
            have hy_cov := subset_iUnion_nCube_gridPoints hS_comp hnext_pos hy_rem
            rcases Set.mem_iUnion₂.mp hy_cov with ⟨p, hp_grid, hyp⟩
            refine Set.mem_iUnion₂.mpr ⟨p, ?_, hyp⟩
            rw [activeCenters_succ]
            exact Set.mem_biUnion hx_filt hp_grid

/-- Predicate stating that the compatibility checking algorithm returns `False` at round `k`:
all centers in rounds `< k` have nonnegative margin and some center in round `k` has negative
margin. -/
def algReturnsFalseAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
    0 ≤ compatMargin f g h α U x) ∧
  ∃ x ∈ activeCenters f g h α U C r₀ lam LA Lb k, compatMargin f g h α U x < 0

/-- Defining equality for `algReturnsFalseAt`. -/
theorem algReturnsFalseAt_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    algReturnsFalseAt f g h α U C r₀ lam LA Lb k =
      ((∀ j < k, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
        0 ≤ compatMargin f g h α U x) ∧
      ∃ x ∈ activeCenters f g h α U C r₀ lam LA Lb k, compatMargin f g h α U x < 0) :=
  rfl

/-- Predicate stating that the compatibility checking algorithm returns `True` at round `k`:
all centers in rounds `< k` have nonnegative margin and `activeCenters ... k` is empty. -/
def algReturnsTrueAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
    0 ≤ compatMargin f g h α U x) ∧
  activeCenters f g h α U C r₀ lam LA Lb k = ∅

/-- Defining equality for `algReturnsTrueAt`. -/
theorem algReturnsTrueAt_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    algReturnsTrueAt f g h α U C r₀ lam LA Lb k =
      ((∀ j < k, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
        0 ≤ compatMargin f g h α U x) ∧
      activeCenters f g h α U C r₀ lam LA Lb k = ∅) :=
  rfl

/-- Predicate stating that the lattice-lower-bounded algorithm terminates via the radius lower
bound at round `M` (reaching `lam ^ M * r₀ ≤ r_lb < lam ^ (M - 1) * r₀` for the first time with
`activeCenters M` still nonempty and no negative margin found in rounds `< M`). -/
def algLBCaseCAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb r_lb : ℝ) (M : ℕ) : Prop :=
  1 ≤ M ∧
  lam ^ M * r₀ ≤ r_lb ∧
  r_lb < lam ^ (M - 1) * r₀ ∧
  (∀ j < M, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
    0 ≤ compatMargin f g h α U x) ∧
  (activeCenters f g h α U C r₀ lam LA Lb M).Nonempty

/-- Defining equality for `algLBCaseCAt`. -/
theorem algLBCaseCAt_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb r_lb : ℝ) (M : ℕ) :
    algLBCaseCAt f g h α U C r₀ lam LA Lb r_lb M =
      (1 ≤ M ∧
      lam ^ M * r₀ ≤ r_lb ∧
      r_lb < lam ^ (M - 1) * r₀ ∧
      (∀ j < M, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
        0 ≤ compatMargin f g h α U x) ∧
      (activeCenters f g h α U C r₀ lam LA Lb M).Nonempty) :=
  rfl

/-- Literal set-difference `False` termination predicate using `literalActiveCenters`. -/
def literalAlgReturnsFalseAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb j,
    0 ≤ compatMargin f g h α U x) ∧
  ∃ x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb k, compatMargin f g h α U x < 0

/-- Defining equality for `literalAlgReturnsFalseAt`. -/
theorem literalAlgReturnsFalseAt_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    literalAlgReturnsFalseAt f g h α U C r₀ lam LA Lb k =
      ((∀ j < k, ∀ x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb j,
        0 ≤ compatMargin f g h α U x) ∧
      ∃ x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb k, compatMargin f g h α U x < 0) :=
  rfl

/-- Literal set-difference `True` termination predicate using `literalActiveCenters`. -/
def literalAlgReturnsTrueAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb j,
    0 ≤ compatMargin f g h α U x) ∧
  literalActiveCenters f g h α U C r₀ lam LA Lb k = ∅

/-- Defining equality for `literalAlgReturnsTrueAt`. -/
theorem literalAlgReturnsTrueAt_def {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    literalAlgReturnsTrueAt f g h α U C r₀ lam LA Lb k =
      ((∀ j < k, ∀ x ∈ literalActiveCenters f g h α U C r₀ lam LA Lb j,
        0 ≤ compatMargin f g h α U x) ∧
      literalActiveCenters f g h α U C r₀ lam LA Lb k = ∅) :=
  rfl

/-- Soundness of `True` termination on `checkingKernel`: if `algReturnsTrueAt M` holds, then
every point of `checkingKernel C r₀ lam` has a nonempty `cbfAdmissibleSet`. -/
theorem theorem1_part1_sound_true_kernel {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) {M : ℕ}
    (htrue : algReturnsTrueAt f g h α U C r₀ lam LA Lb M) :
    AreCompatibleCBFsWithAlphaOn f g h α U (checkingKernel C r₀ lam) := by
  intro y hy
  rcases checkingKernel_coverage hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip M htrue.1 y hy with
    hadm | hcov
  · exact hadm
  · rw [htrue.2] at hcov
    simp at hcov

/-- **Soundness of `True` termination**: if `algReturnsTrueAt M` holds, then the CBFs are
compatible with `α` on `interior (checkingKernel C r₀ lam)`. -/
theorem theorem1_part1_sound_true {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) {M : ℕ}
    (htrue : algReturnsTrueAt f g h α U C r₀ lam LA Lb M) :
    AreCompatibleCBFsWithAlphaOn f g h α U (interior (checkingKernel C r₀ lam)) := fun y hy ↦
  theorem1_part1_sound_true_kernel hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip htrue
    y (interior_subset hy)

/-- Global CBF compatibility certified by `algReturnsTrueAt` when `C = safeSet h` and each `α i`
is a locally Lipschitz extended class $\mathcal{K}$ function. -/
theorem theorem1_part1_compatible {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hC : IsCompact (safeSet h)) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hα : ∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i))
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox (safeSet h) r₀) LA Lb) {M : ℕ}
    (htrue : algReturnsTrueAt f g h α U (safeSet h) r₀ lam LA Lb M) :
    AreCompatibleCBFsWithAlpha f g h α U :=
  ⟨hα, interior (checkingKernel (safeSet h) r₀ lam), isOpen_interior,
    safeSet_subset_interior_checkingKernel hC hr₀ hlam₁,
    theorem1_part1_sound_true hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip htrue⟩

/-- **Soundness of `False` termination**: if `algReturnsFalseAt M` holds, then there exists a
witness `x ∈ boundBox C r₀` where `compatMargin < 0` and `cbfAdmissibleSet f g h α U x = ∅`. -/
theorem theorem1_part1_sound_false {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {M : ℕ}
    (hfalse : algReturnsFalseAt f g h α U C r₀ lam LA Lb M) :
    ∃ x ∈ boundBox C r₀, compatMargin f g h α U x < 0 ∧ cbfAdmissibleSet f g h α U x = ∅ := by
  rcases hfalse.2 with ⟨x, hx_act, hx_neg⟩
  have hx_box : x ∈ boundBox C r₀ :=
    activeCenters_subset_boundBox f g h α U hC hr₀ hlam₀ hlam₁ LA Lb M hx_act
  have hemp : cbfAdmissibleSet f g h α U x = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, ← compatMargin_nonneg_iff hU_ne hU_comp]
    exact not_le_of_gt hx_neg
  exact ⟨x, hx_box, hx_neg, hemp⟩

private lemma exists_norm_sup_compact {m : ℕ} {U : Set (Fin m → ℝ)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) :
    0 ≤ sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U) ∧
      ∀ u ∈ U, ‖u‖ ≤ sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U) := by
  let R_U : ℝ := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
  have hbdd : BddAbove ((fun u : Fin m → ℝ ↦ ‖u‖) '' U) :=
    (hU_comp.image continuous_norm).bddAbove
  have hle : ∀ u ∈ U, ‖u‖ ≤ R_U := fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  rcases hU_ne with ⟨u₀, hu₀⟩
  exact ⟨(norm_nonneg u₀).trans (hle u₀ hu₀), hle⟩

private lemma le_expandRadius_of_bound {LA Lb c η uNorm R_U r : ℝ}
    (hA : 0 ≤ LA) (hB : 0 ≤ Lb) (hη : 0 < η) (hc : η ≤ c)
    (hu_nonneg : 0 ≤ uNorm) (hu : uNorm ≤ R_U)
    (hr : 0 < LA * R_U + Lb → r ≤ 2 * η / (LA * R_U + Lb)) :
    ((r : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c uNorm := by
  have hc_pos : 0 < c := hη.trans_le hc
  rw [expandRadius_def]
  split_ifs with h0
  · exact (WithTop.coe_lt_top r).le
  · have hdenom_pos : 0 < LA * uNorm + Lb :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hdenom_le : LA * uNorm + Lb ≤ LA * R_U + Lb :=
      add_le_add (mul_le_mul_of_nonneg_left hu hA) le_rfl
    have hRU_pos : 0 < LA * R_U + Lb := hdenom_pos.trans_le hdenom_le
    have hdiv : 2 * η / (LA * R_U + Lb) ≤ 2 * c / (LA * uNorm + Lb) := by
      have h1 : 2 * η / (LA * R_U + Lb) ≤ 2 * η / (LA * uNorm + Lb) :=
        div_le_div_of_nonneg_left (by linarith) hdenom_pos hdenom_le
      have h2 : 2 * η / (LA * uNorm + Lb) ≤ 2 * c / (LA * uNorm + Lb) :=
        div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
      exact h1.trans h2
    exact WithTop.coe_le_coe.mpr ((hr hRU_pos).trans hdiv)

/-- **Finite-step termination under robust compatibility**: if `U` is nonempty and compact, `C`
is compact, `0 < r₀`, `0 < lam < 1`, and the CBFs have margin `≥ η > 0` everywhere on
`boundBox C r₀`, then the algorithm returns `True` in finitely many steps and certifies
compatibility on `interior (checkingKernel C r₀ lam)`. -/
theorem theorem1_part2_termination {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb η : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb)
    (hη : 0 < η) (hrob : ∀ x ∈ boundBox C r₀, η ≤ compatMargin f g h α U x) :
    ∃ M : ℕ, algReturnsTrueAt f g h α U C r₀ lam LA Lb M ∧
      AreCompatibleCBFsWithAlphaOn f g h α U (interior (checkingKernel C r₀ lam)) := by
  let R_U : ℝ := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
  obtain ⟨hRU_nonneg, hRU_le⟩ := exists_norm_sup_compact hU_ne hU_comp
  have hK : ∃ K : ℕ, 0 < LA * R_U + Lb → lam ^ K * r₀ ≤ 2 * η / (LA * R_U + Lb) := by
    by_cases hdenom : 0 < LA * R_U + Lb
    · have htarget : 0 < (2 * η / (LA * R_U + Lb)) / r₀ := by positivity
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one htarget hlam₁
      refine ⟨K, fun _ ↦ ?_⟩
      rw [lt_div_iff₀ hr₀] at hK
      exact hK.le
    · exact ⟨0, fun hpos ↦ absurd hpos hdenom⟩
  obtain ⟨K, hK⟩ := hK
  have hnonneg : ∀ j, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
      0 ≤ compatMargin f g h α U x := fun j x hx ↦
    hη.le.trans
      (hrob x (activeCenters_subset_boundBox f g h α U hC hr₀ hlam₀.le hlam₁.le LA Lb j hx))
  have hemp : activeCenters f g h α U C r₀ lam LA Lb (K + 1) = ∅ := by
    rw [activeCenters_succ, Set.eq_empty_iff_forall_notMem]
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hx_filt, _⟩
    have hx_act : x ∈ activeCenters f g h α U C r₀ lam LA Lb K := hx_filt.1
    have hnot : ¬ ((lam ^ K * r₀ : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖ :=
      hx_filt.2.2
    have hx_box : x ∈ boundBox C r₀ :=
      activeCenters_subset_boundBox f g h α U hC hr₀ hlam₀.le hlam₁.le LA Lb K hx_act
    have hle_rad := le_expandRadius_of_bound hlip.1 hlip.2.1 hη (hrob x hx_box) (norm_nonneg _)
      (hRU_le _ (optimalInput_mem f g h α hU_ne hU_comp x)) hK
    exact hnot hle_rad
  have htrue : algReturnsTrueAt f g h α U C r₀ lam LA Lb (K + 1) :=
    ⟨fun j _ ↦ hnonneg j, hemp⟩
  exact ⟨K + 1, htrue, theorem1_part1_sound_true hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip htrue⟩

/-- Global CBF compatibility certified in finite steps when `C = safeSet h` and the CBFs have
margin `≥ η > 0` on `boundBox (safeSet h) r₀`. -/
theorem theorem1_part2_compatible {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hC : IsCompact (safeSet h)) {r₀ lam LA Lb η : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hα : ∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i))
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox (safeSet h) r₀) LA Lb)
    (hη : 0 < η) (hrob : ∀ x ∈ boundBox (safeSet h) r₀, η ≤ compatMargin f g h α U x) :
    ∃ M : ℕ, algReturnsTrueAt f g h α U (safeSet h) r₀ lam LA Lb M ∧
      AreCompatibleCBFsWithAlpha f g h α U := by
  obtain ⟨M, htrue, hcompat⟩ :=
    theorem1_part2_termination hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip hη hrob
  exact ⟨M, htrue, hα, interior (checkingKernel (safeSet h) r₀ lam), isOpen_interior,
    safeSet_subset_interior_checkingKernel hC hr₀ hlam₁, hcompat⟩

/-- Radius-lower-bound termination precludes robust compatibility on `boundBox C r₀` with level
strictly greater than `η'` (and even `≥ η'` when `0 < LA * R_U + Lb`). -/
theorem theorem1_part3_caseC_not_robust {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb r_lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) {M : ℕ}
    (hcaseC : algLBCaseCAt f g h α U C r₀ lam LA Lb r_lb M) :
    let R_U := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
    let η' := lam⁻¹ * r_lb * (LA * R_U + Lb) / 2
    ¬ (∀ x ∈ boundBox C r₀, η' < compatMargin f g h α U x) ∧
      (0 < LA * R_U + Lb → ¬ (∀ x ∈ boundBox C r₀, η' ≤ compatMargin f g h α U x)) := by
  classical
  dsimp only
  let R_U := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
  let η' := lam⁻¹ * r_lb * (LA * R_U + Lb) / 2
  obtain ⟨hM1, hM_le, hM_gt, _, hM_ne⟩ := hcaseC
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hM1)
  rw [hk_eq] at hM_ne hM_le hM_gt
  simp only [Nat.succ_sub_one] at hM_gt
  rw [activeCenters_succ] at hM_ne
  rcases hM_ne with ⟨y, hy⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨x, hx_filt, _⟩
  have hx_act : x ∈ activeCenters f g h α U C r₀ lam LA Lb k := hx_filt.1
  have hnot : ¬ ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
      expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖ :=
    hx_filt.2.2
  have hx_box : x ∈ boundBox C r₀ :=
    activeCenters_subset_boundBox f g h α U hC hr₀ hlam₀.le hlam₁.le LA Lb k hx_act
  obtain ⟨hRU_nonneg, hRU_le⟩ := exists_norm_sup_compact hU_ne hU_comp
  have hrk_le : lam ^ k * r₀ ≤ lam⁻¹ * r_lb := by
    have hmul : lam * (lam ^ k * r₀) ≤ r_lb := by
      simpa only [pow_succ', mul_assoc] using hM_le
    calc
      lam ^ k * r₀ = lam⁻¹ * (lam * (lam ^ k * r₀)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam₀.ne', one_mul]
      _ ≤ lam⁻¹ * r_lb := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlam₀.le)
  have hu_le : ‖optimalInput f g h α U x‖ ≤ R_U :=
    hRU_le _ (optimalInput_mem f g h α hU_ne hU_comp x)
  have hnot_gt : ¬ (∀ z ∈ boundBox C r₀, η' < compatMargin f g h α U z) := by
    intro hgt
    have hcx_gt : η' < compatMargin f g h α U x := hgt x hx_box
    have hη'_nonneg : 0 ≤ η' := by
      have hrb_nonneg : 0 ≤ r_lb := (by positivity : 0 ≤ lam ^ (k + 1) * r₀).trans hM_le
      have := hlip.1; have := hlip.2.1
      dsimp [η']; positivity
    have hcx_pos : 0 < compatMargin f g h α U x := hη'_nonneg.trans_lt hcx_gt
    have hle_rad : ((lam ^ k * r₀ : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U x) ‖optimalInput f g h α U x‖ := by
      rw [expandRadius_def]
      split_ifs with h0
      · exact (WithTop.coe_lt_top _).le
      · have hdenom_pos : 0 < LA * ‖optimalInput f g h α U x‖ + Lb :=
          lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) (Ne.symm h0)
        have hdenom_le : LA * ‖optimalInput f g h α U x‖ + Lb ≤ LA * R_U + Lb :=
          add_le_add (mul_le_mul_of_nonneg_left hu_le hlip.1) le_rfl
        have hRU_pos : 0 < LA * R_U + Lb := hdenom_pos.trans_le hdenom_le
        have h1 : lam⁻¹ * r_lb = 2 * η' / (LA * R_U + Lb) := by
          dsimp [η']
          field_simp [hRU_pos.ne']
        have h2 : 2 * η' / (LA * R_U + Lb) ≤
            2 * compatMargin f g h α U x / (LA * ‖optimalInput f g h α U x‖ + Lb) := by
          have ha : 2 * η' / (LA * R_U + Lb) ≤
              2 * η' / (LA * ‖optimalInput f g h α U x‖ + Lb) :=
            div_le_div_of_nonneg_left (by linarith) hdenom_pos hdenom_le
          have hb : 2 * η' / (LA * ‖optimalInput f g h α U x‖ + Lb) ≤
              2 * compatMargin f g h α U x / (LA * ‖optimalInput f g h α U x‖ + Lb) :=
            div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
          exact ha.trans hb
        exact WithTop.coe_le_coe.mpr (hrk_le.trans (h1 ▸ h2))
    exact hnot hle_rad
  have hnot_ge : 0 < LA * R_U + Lb → ¬ (∀ z ∈ boundBox C r₀, η' ≤ compatMargin f g h α U z) := by
    intro hRU_pos hge
    have hr_lb_pos : 0 < r_lb := (by positivity : 0 < lam ^ k.succ * r₀).trans_le hM_le
    have hη'_pos : 0 < η' := by
      dsimp [η']; positivity
    have hle_rad := le_expandRadius_of_bound hlip.1 hlip.2.1 hη'_pos (hge x hx_box)
      (norm_nonneg _) hu_le fun _ ↦ hrk_le.trans_eq (by
        dsimp [η']; field_simp [hRU_pos.ne'])
    exact hnot hle_rad
  exact ⟨hnot_gt, hnot_ge⟩

/-- **Finite-step termination with lattice lower bound `r_lb`**: for `0 < r_lb < r₀` and
`0 < lam < 1`, there is a unique round `M ≥ 1` with `lam ^ M * r₀ ≤ r_lb < lam ^ (M - 1) * r₀`,
and the algorithm either returns `True` by round `M`, returns `False` before round `M`, or stops
at the radius lower bound at round `M` proving that the CBFs are not robustly compatible on
`boundBox C r₀` with robustness level `> η'` (and `≥ η'` whenever `0 < LA * R_U + Lb`). -/
theorem theorem1_part3_lower_bound {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb r_lb : ℝ} (hr_lb0 : 0 < r_lb)
    (hr_lb1 : r_lb < r₀) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) :
    let R_U := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
    let η' := lam⁻¹ * r_lb * (LA * R_U + Lb) / 2
    ∃ M : ℕ, 1 ≤ M ∧ lam ^ M * r₀ ≤ r_lb ∧ r_lb < lam ^ (M - 1) * r₀ ∧
      ((∃ k ≤ M, algReturnsTrueAt f g h α U C r₀ lam LA Lb k) ∨
       (∃ k < M, algReturnsFalseAt f g h α U C r₀ lam LA Lb k) ∨
       (algLBCaseCAt f g h α U C r₀ lam LA Lb r_lb M ∧
        ¬ (∀ x ∈ boundBox C r₀, η' < compatMargin f g h α U x) ∧
        (0 < LA * R_U + Lb → ¬ (∀ x ∈ boundBox C r₀, η' ≤ compatMargin f g h α U x)))) := by
  classical
  have hr₀ : 0 < r₀ := hr_lb0.trans hr_lb1
  have hex_pow : ∃ N₀ : ℕ, lam ^ N₀ * r₀ ≤ r_lb := by
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hr_lb0 hr₀) hlam₁
    exact ⟨N₀, ((lt_div_iff₀ hr₀).mp hN₀).le⟩
  let M : ℕ := Nat.find hex_pow
  have hM_le : lam ^ M * r₀ ≤ r_lb := Nat.find_spec hex_pow
  have hM_pos : 1 ≤ M := by
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    have h0_le : lam ^ 0 * r₀ ≤ r_lb := h0 ▸ hM_le
    rw [pow_zero, one_mul] at h0_le
    linarith
  have hM_gt : r_lb < lam ^ (M - 1) * r₀ := by
    have hlt : M - 1 < M := Nat.sub_lt hM_pos Nat.one_pos
    exact not_le.mp (Nat.find_min hex_pow hlt)
  refine ⟨M, hM_pos, hM_le, hM_gt, ?_⟩
  by_cases hneg : ∃ j < M, ∃ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
      compatMargin f g h α U x < 0
  · right; left
    let k : ℕ := Nat.find hneg
    have hk_spec := Nat.find_spec hneg
    refine ⟨k, hk_spec.1, fun j hj ↦ ?_, hk_spec.2⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨x, hx_act, hx_neg⟩
    exact Nat.find_min hneg hj ⟨hj.trans hk_spec.1, x, hx_act, hx_neg⟩
  · have hnonneg : ∀ j < M, ∀ x ∈ activeCenters f g h α U C r₀ lam LA Lb j,
        0 ≤ compatMargin f g h α U x := fun j hj x hx ↦
      not_lt.mp fun hlt ↦ hneg ⟨j, hj, x, hx, hlt⟩
    by_cases hemp : activeCenters f g h α U C r₀ lam LA Lb M = ∅
    · left
      exact ⟨M, le_rfl, hnonneg, hemp⟩
    · right; right
      have hne : (activeCenters f g h α U C r₀ lam LA Lb M).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hcaseC : algLBCaseCAt f g h α U C r₀ lam LA Lb r_lb M :=
        ⟨hM_pos, hM_le, hM_gt, hnonneg, hne⟩
      exact ⟨hcaseC, theorem1_part3_caseC_not_robust hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip hcaseC⟩

end VerificationAlgorithm

end Papers.arxiv_2209_02284

