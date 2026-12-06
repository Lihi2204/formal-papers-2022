module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel A. Hokamp, "Spaces of Bounded
   Measurable Functions Invariant Under a Group Action", arXiv:2206.01303 (v1),
   https://arxiv.org/abs/2206.01303. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2206_01303.InvariantMeasure
public import Papers.arxiv_2206_01303.WeakStarClosure
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Torus Trigonometric Monomials, the Torus Hardy Space, and `U(2)` Column Spaces

This module constructs concrete group-invariant function spaces illustrating the `G`-collection
axioms, the weak*-closed `L^∞(μ)` classification theory, and the role of the stabilizer-dimension
condition `(*)` in Samuel A. Hokamp, *Spaces of Bounded Measurable Functions Invariant Under a
Group Action* (`arXiv:2206.01303v1`):

1. **Trigonometric monomials on the `n`-torus `Fin n → Circle`:** the character monomials
   `ContinuousFn.torusChar k` (`z ↦ ∏ i, (z i : ℂ) ^ k i`) and their `1`-dimensional spans
   `ContinuousFn.torusCharSpan k` are uniformly closed, `(Fin n → Circle)`-minimal, satisfy
   `dim_ℂ (H_k ∩ H(x)) = 1`, are pairwise orthogonal in `L^2(μ)`, and span `L^2(μ)` as a Hilbert
   direct sum.
2. **The weak*-closed Hardy space `H^∞(𝕋^n) ⊂ L^∞(𝕋^n)`:** `LpSpace.torusHardySubspace`
   consists of bounded measurable functions whose Fourier coefficients vanish at all multi-indices
   with a negative coordinate; it is weak*-closed, translation-invariant, proper (`≠ ⊥` and `≠ ⊤`
   for `n ≥ 1`), and infinite-dimensional.
3. **Minimal left-invariant column spaces on `U(2)`:** `ContinuousFn.unitaryTwoColSpace ![1, 0]`
   and `ContinuousFn.unitaryTwoColSpace ![1, 1]` are distinct closed `U(2)`-minimal subspaces of
   `C(U(2), ℂ)` that fail `L^2`-orthogonality and have stabilizer-invariant intersection dimension
   `dim_ℂ (H ∩ H(1)) = 2`.

## Main declarations

- `Papers.arxiv_2206_01303.ContinuousFn.torusChar`,
  `Papers.arxiv_2206_01303.ContinuousFn.torusCharSpan`: multi-indexed trigonometric monomials on
  `Fin n → Circle` and their `1`-dimensional spans in `C(Fin n → Circle, ℂ)`.
- `Papers.arxiv_2206_01303.ContinuousFn.finrank_torusCharSpan`,
  `Papers.arxiv_2206_01303.ContinuousFn.isClosed_torusCharSpan`,
  `Papers.arxiv_2206_01303.ContinuousFn.isActionInvariant_torusCharSpan`,
  `Papers.arxiv_2206_01303.ContinuousFn.isActionMinimal_torusCharSpan`,
  `Papers.arxiv_2206_01303.ContinuousFn.finrank_inf_stabilizerInvariantSubspace_torusCharSpan`:
  closedness, invariance, minimality, and property `(*)` for `torusCharSpan`.
- `Papers.arxiv_2206_01303.ContinuousFn.integral_torusChar_mul_star_eq_zero`,
  `Papers.arxiv_2206_01303.ContinuousFn.integral_torusChar_mul_star_self`,
  `Papers.arxiv_2206_01303.ContinuousFn.pairwise_orthogonal_torusCharSpan`,
  `Papers.arxiv_2206_01303.ContinuousFn.isHilbertSum_torusCharSpan`: orthonormality and
  Hilbert-sum completeness of the torus monomial spans in `Lp ℂ 2 μ`.
- `Papers.arxiv_2206_01303.LpSpace.torusHardySubspace`,
  `Papers.arxiv_2206_01303.LpSpace.isWeakStarClosed_torusHardySubspace`,
  `Papers.arxiv_2206_01303.LpSpace.isActionInvariant_torusHardySubspace`,
  `Papers.arxiv_2206_01303.LpSpace.toLp_torusChar_mem_torusHardySubspace_iff`: the Hardy subspace
  `H^∞(𝕋^n) ≤ Lp ℂ ∞ μ`, its weak*-closedness, translation invariance, and character membership
  criterion.
- `Papers.arxiv_2206_01303.LpSpace.nontrivial_fin_circle`,
  `Papers.arxiv_2206_01303.LpSpace.torusHardySubspace_ne_bot`,
  `Papers.arxiv_2206_01303.LpSpace.torusHardySubspace_ne_top`,
  `Papers.arxiv_2206_01303.LpSpace.not_finiteDimensional_torusHardySubspace`: non-degeneracy and
  infinite dimensionality of `torusHardySubspace` when `n ≠ 0`.
- `Papers.arxiv_2206_01303.ContinuousFn.unitaryTwoColEval`,
  `Papers.arxiv_2206_01303.ContinuousFn.unitaryTwoColSpace`,
  `Papers.arxiv_2206_01303.ContinuousFn.nontrivial_unitaryGroup_fin_two`,
  `Papers.arxiv_2206_01303.ContinuousFn.isClosed_and_isActionMinimal_unitaryTwoColSpace_e0`,
  `Papers.arxiv_2206_01303.ContinuousFn.isClosed_and_isActionMinimal_unitaryTwoColSpace_ones`,
  `Papers.arxiv_2206_01303.ContinuousFn.unitaryTwoColSpace_e0_ne_ones`,
  `Papers.arxiv_2206_01303.ContinuousFn.exists_integral_mul_star_ne_zero_unitaryTwoColSpace`
  (and stabilizer-dimension lemmas `finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0`,
  `two_le_finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0`):
  minimal left-invariant `U(2)` column spaces witnessing non-orthogonality of distinct minimal
  blocks and `dim_ℂ (H ∩ H(1)) = 2`.

## Source correspondence

- Definition 2.9 (`main.tex:199-213`): concrete abelian homogeneous-space
  realization on `G = X = Fin n → Circle` via `ContinuousFn.torusChar`,
  `ContinuousFn.torusCharSpan`, `ContinuousFn.finrank_torusCharSpan`,
  `ContinuousFn.isClosed_torusCharSpan`, `ContinuousFn.isActionMinimal_torusCharSpan`,
  `ContinuousFn.finrank_inf_stabilizerInvariantSubspace_torusCharSpan`,
  `ContinuousFn.pairwise_orthogonal_torusCharSpan`, and `ContinuousFn.isHilbertSum_torusCharSpan`.
- Remark 2.10 (`main.tex:230-232`): `U(2)` matrix-coefficient column blocks
  `ContinuousFn.unitaryTwoColEval`, `ContinuousFn.unitaryTwoColSpace`,
  `ContinuousFn.isClosed_and_isActionMinimal_unitaryTwoColSpace_e0`,
  `ContinuousFn.isClosed_and_isActionMinimal_unitaryTwoColSpace_ones`,
  `ContinuousFn.unitaryTwoColSpace_e0_ne_ones`,
  `ContinuousFn.exists_integral_mul_star_ne_zero_unitaryTwoColSpace`, and
  `ContinuousFn.two_le_finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0`.
- Section 3 (`main.tex:299-317`), Theorem 4.1 (`main.tex:344-346`),
  and Remark 4.5 (`main.tex:364-366`): concrete weak*-closed invariant
  subspace `LpSpace.torusHardySubspace` characterized by vanishing Fourier modes outside
  `ℤ_+^n`, together with `LpSpace.isWeakStarClosed_torusHardySubspace`,
  `LpSpace.isActionInvariant_torusHardySubspace`,
  `LpSpace.toLp_torusChar_mem_torusHardySubspace_iff`,
  `LpSpace.torusHardySubspace_ne_bot`, `LpSpace.torusHardySubspace_ne_top`, and
  `LpSpace.not_finiteDimensional_torusHardySubspace`.

## Formalization Notes

- **Remark 2.10 (`main.tex:230-232`):** Without property `(*)` of Definition 2.9, a collection of
  pairwise orthogonal closed `G`-minimal subspaces spanning `L^2(μ)` need not be unique; on
  `G = X = Matrix.unitaryGroup (Fin 2) ℂ`, `ContinuousFn.unitaryTwoColSpace ![1, 0]` and
  `ContinuousFn.unitaryTwoColSpace ![1, 1]` are distinct closed `U(2)`-minimal subspaces that are
  not `L^2`-orthogonal (`ContinuousFn.exists_integral_mul_star_ne_zero_unitaryTwoColSpace`), while
  `dim_ℂ (H ∩ H(1)) = 2`
  (`ContinuousFn.finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0`).
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Trigonometric monomials and Hilbert direct sum on the `n`-torus -/

namespace ContinuousFn

section TorusChar

/-- Trigonometric character monomial `z ↦ ∏ i : Fin n, (z i : ℂ) ^ (k i)` on the `n`-torus
`Fin n → Circle`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def torusChar {n : ℕ} (k : Fin n → ℤ) : C(Fin n → Circle, ℂ) where
  toFun z := ∏ i : Fin n, (z i : ℂ) ^ k i
  continuous_toFun := by
    have hstep : ∀ s : Finset (Fin n),
        Continuous (fun z : Fin n → Circle ↦ ∏ i ∈ s, (z i : ℂ) ^ k i) :=
      fun s ↦ Finset.induction_on s continuous_const fun i s hi ih ↦ by
        have hi_cont : Continuous (fun z : Fin n → Circle ↦ (z i : ℂ) ^ k i) :=
          (continuous_subtype_val.comp (continuous_apply i)).zpow₀ (k i) fun z ↦
            Or.inl (Circle.coe_ne_zero (z i))
        simpa only [Finset.prod_insert hi] using hi_cont.fun_mul ih
    exact hstep Finset.univ

/-- Unfolding equation for `torusChar`. -/
theorem torusChar_def {n : ℕ} (k : Fin n → ℤ) :
    torusChar k = ⟨fun z : Fin n → Circle ↦ ∏ i : Fin n, (z i : ℂ) ^ k i,
      (torusChar k).continuous⟩ := rfl

@[simp, grind =]
theorem torusChar_apply {n : ℕ} (k : Fin n → ℤ) (z : Fin n → Circle) :
    torusChar k z = ∏ i : Fin n, (z i : ℂ) ^ k i := rfl

/-- The zero multi-index yields the constant function `1` on `Fin n → Circle`. -/
@[simp]
theorem torusChar_zero {n : ℕ} : torusChar (0 : Fin n → ℤ) = 1 := by ext z; simp

/-- Addition of multi-indices corresponds to pointwise multiplication of torus characters. -/
theorem torusChar_add {n : ℕ} (k l : Fin n → ℤ) :
    torusChar (k + l) = torusChar k * torusChar l := by
  ext z
  simp only [torusChar_apply, Pi.add_apply, ContinuousMap.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (Circle.coe_ne_zero (z i)) (k i) (l i)

/-- Pointwise complex conjugation sends `torusChar k` to `torusChar (-k)`. -/
@[simp]
theorem star_torusChar {n : ℕ} (k : Fin n → ℤ) : star (torusChar k) = torusChar (-k) := by
  ext z
  change starRingEnd ℂ (∏ i : Fin n, (z i : ℂ) ^ k i) = ∏ i : Fin n, (z i : ℂ) ^ (-k i)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, ← zpow_neg, Circle.coe_zpow]

/-- Evaluating the complex conjugate of `torusChar k` at `z` gives `torusChar (-k) z`. -/
theorem star_torusChar_apply {n : ℕ} (k : Fin n → ℤ) (z : Fin n → Circle) :
    starRingEnd ℂ (torusChar k z) = torusChar (-k) z := by
  simpa only [ContinuousMap.star_apply, RCLike.star_def] using
    DFunLike.congr_fun (star_torusChar k) z

/-- Every torus character takes values of unit modulus at every point of `Fin n → Circle`. -/
theorem norm_torusChar_apply {n : ℕ} (k : Fin n → ℤ) (z : Fin n → Circle) :
    ‖torusChar k z‖ = 1 := by
  rw [torusChar_apply, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow]

/-- Every torus character `torusChar k` is nonzero in `C(Fin n → Circle, ℂ)`. -/
theorem torusChar_ne_zero {n : ℕ} (k : Fin n → ℤ) : torusChar k ≠ 0 := fun h0 ↦ by
  have h1 : ‖torusChar k 1‖ = 0 := by simp [h0]
  rw [norm_torusChar_apply] at h1; exact one_ne_zero h1

/-- Precomposing `torusChar k` with translation by `α : Fin n → Circle` scales `torusChar k` by the
eigenvalue `torusChar k α`. -/
theorem precompSMul_torusChar {n : ℕ} (k : Fin n → ℤ) (α : Fin n → Circle) :
    precompSMul (𝕜 := ℂ) α (torusChar k) = (torusChar k α) • torusChar k := by
  ext z
  simp only [precompSMul_apply, torusChar_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change ((α i * z i : Circle) : ℂ) ^ k i = (α i : ℂ) ^ k i * (z i : ℂ) ^ k i
  rw [Circle.coe_mul, mul_zpow]

/-- The `1`-dimensional subspace `ℂ ∙ torusChar k` of `C(Fin n → Circle, ℂ)` spanned by the `k`-th
trigonometric character. -/
@[expose, nolint defsWithUnderscore] noncomputable def torusCharSpan {n : ℕ} (k : Fin n → ℤ) :
    Submodule ℂ C(Fin n → Circle, ℂ) :=
  Submodule.span ℂ {torusChar k}

/-- Unfolding equation for `torusCharSpan`. -/
theorem torusCharSpan_def {n : ℕ} (k : Fin n → ℤ) :
    torusCharSpan k = Submodule.span ℂ {torusChar k} := rfl

@[simp, grind =]
theorem mem_torusCharSpan_iff {n : ℕ} {k : Fin n → ℤ} {f : C(Fin n → Circle, ℂ)} :
    f ∈ torusCharSpan k ↔ ∃ c : ℂ, c • torusChar k = f :=
  Submodule.mem_span_singleton

/-- Each character span `torusCharSpan k` has complex dimension `1`. -/
@[simp]
theorem finrank_torusCharSpan {n : ℕ} (k : Fin n → ℤ) :
    Module.finrank ℂ (torusCharSpan k) = 1 :=
  finrank_span_singleton (torusChar_ne_zero k)

/-- Each character span `torusCharSpan k` is uniformly closed in `C(Fin n → Circle, ℂ)`. -/
theorem isClosed_torusCharSpan {n : ℕ} (k : Fin n → ℤ) :
    IsClosed (torusCharSpan k : Set C(Fin n → Circle, ℂ)) := by
  have : FiniteDimensional ℂ (torusCharSpan k) := FiniteDimensional.of_finrank_pos (by simp)
  exact (torusCharSpan k).isClosed_of_finiteDimensional

/-- Each character span `torusCharSpan k` is invariant under translation by `Fin n → Circle`. -/
theorem isActionInvariant_torusCharSpan {n : ℕ} (k : Fin n → ℤ) :
    IsActionInvariant (Fin n → Circle) (torusCharSpan k) := by
  rw [isActionInvariant_iff]; intro f hf α
  rw [mem_torusCharSpan_iff] at hf ⊢
  obtain ⟨c, rfl⟩ := hf
  exact ⟨c * torusChar k α, by rw [map_smul, precompSMul_torusChar, smul_smul]⟩

/-- Each character span `torusCharSpan k` is `(Fin n → Circle)`-minimal in
`C(Fin n → Circle, ℂ)`. -/
theorem isActionMinimal_torusCharSpan {n : ℕ} (k : Fin n → ℤ) :
    IsActionMinimal (Fin n → Circle) (torusCharSpan k) :=
  IsActionMinimal.of_finrank_eq_one (isActionInvariant_torusCharSpan k) (finrank_torusCharSpan k)

/-- Because `Fin n → Circle` acts freely on itself by multiplication, the intersection of
`torusCharSpan k` with any stabilizer-invariant subspace `H(x)` has complex dimension `1`. -/
theorem finrank_inf_stabilizerInvariantSubspace_torusCharSpan {n : ℕ} (k : Fin n → ℤ)
    (x : Fin n → Circle) :
    Module.finrank ℂ ↥(torusCharSpan k ⊓ stabilizerInvariantSubspace (Fin n → Circle) x) = 1 := by
  have htop : stabilizerInvariantSubspace (Fin n → Circle) x = ⊤ := by
    rw [eq_top_iff]; intro f _; rw [mem_stabilizerInvariantSubspace_iff]; intro α hα
    have hα1 : α = 1 := by simpa using congrArg (· * x⁻¹) hα
    subst hα1; rw [precompSMul_one]
  rw [htop, inf_top_eq, finrank_torusCharSpan]

end TorusChar

section TorusCharOrthogonality

/-- Distinct torus characters `torusChar k` and `torusChar l` (`k ≠ l`) are orthogonal under any
translation-invariant Borel measure `μ` on `Fin n → Circle`. -/
theorem integral_torusChar_mul_star_eq_zero {n : ℕ} (μ : Measure (Fin n → Circle))
    [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] {k l : Fin n → ℤ} (hkl : k ≠ l) :
    ∫ z, torusChar k z * starRingEnd ℂ (torusChar l z) ∂μ = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, k i₀ ≠ l i₀ := Function.ne_iff.mp hkl
  let d : ℤ := k i₀ - l i₀
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hi₀
  let θ : ℝ := Real.pi / ((d.natAbs : ℝ) + 2)
  let α : Fin n → Circle := Function.update 1 i₀ (Circle.exp θ)
  let F : (Fin n → Circle) → ℂ := fun z ↦ torusChar k z * starRingEnd ℂ (torusChar l z)
  have htran : ∫ z, F (α • z) ∂μ = ∫ z, F z ∂μ :=
    (measurePreserving_smul α μ).integral_comp (Homeomorph.smul α).measurableEmbedding F
  have hsmul : ∀ z : Fin n → Circle, F (α • z) =
      (torusChar k α * starRingEnd ℂ (torusChar l α)) * F z := fun z ↦ by
    change torusChar k (α * z) * starRingEnd ℂ (torusChar l (α * z)) =
      (torusChar k α * starRingEnd ℂ (torusChar l α)) *
        (torusChar k z * starRingEnd ℂ (torusChar l z))
    have hk := DFunLike.congr_fun (precompSMul_torusChar k α) z
    have hl := DFunLike.congr_fun (precompSMul_torusChar l α) z
    simp only [precompSMul_apply, ContinuousMap.smul_apply, smul_eq_mul] at hk hl
    rw [hk, hl, map_mul]; ring
  simp_rw [hsmul, integral_const_mul] at htran
  have hval : torusChar k α * starRingEnd ℂ (torusChar l α) =
      Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I) := by
    have hprod : ∀ m : Fin n → ℤ, torusChar m α = (Circle.exp θ : ℂ) ^ m i₀ := fun m ↦ by
      rw [torusChar_apply, Finset.prod_eq_single i₀]
      · simp [α]
      · intro j _ hj; simp [α, Function.update_of_ne hj]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hprod k, hprod l, ← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.coe_inv_eq_conj,
      ← zpow_neg, ← Circle.coe_mul, ← zpow_add, Circle.coe_zpow, Circle.coe_exp,
      ← Complex.exp_int_mul]
    congr 1; simp only [d, sub_eq_add_neg]; push_cast; ring
  have hne1 : torusChar k α * starRingEnd ℂ (torusChar l α) ≠ 1 := by
    rw [hval]; intro h1
    have him := congrArg Complex.im h1
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hden_pos : (0 : ℝ) < (d.natAbs : ℝ) + 2 := by positivity
    have habs_pos : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd_ne)
    have hangle_pos : 0 < (d.natAbs : ℝ) * θ := mul_pos habs_pos (div_pos Real.pi_pos hden_pos)
    have hangle_lt : (d.natAbs : ℝ) * θ < Real.pi := by
      dsimp only [θ]; rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; nlinarith [Real.pi_pos]
    rcases le_or_gt 0 d with hnonneg | hneg
    · have hd_eq : (d : ℝ) = (d.natAbs : ℝ) :=
        (congrArg Int.cast (Int.ofNat_natAbs_of_nonneg hnonneg)).symm.trans
          (Int.cast_natCast d.natAbs)
      rw [hd_eq] at him
      exact (Real.sin_pos_of_pos_of_lt_pi hangle_pos hangle_lt).ne' him
    · have h : ((d.natAbs : ℤ) : ℝ) = ((-d : ℤ) : ℝ) :=
        congrArg Int.cast (Int.ofNat_natAbs_of_nonpos hneg.le)
      rw [Int.cast_natCast, Int.cast_neg] at h
      have hd_eq : (d : ℝ) = -(d.natAbs : ℝ) := by linarith
      rw [hd_eq, neg_mul, Real.sin_neg, neg_eq_zero] at him
      exact (Real.sin_pos_of_pos_of_lt_pi hangle_pos hangle_lt).ne' him
  have hzero : (torusChar k α * starRingEnd ℂ (torusChar l α) - 1) * ∫ z, F z ∂μ = 0 := by
    rw [sub_mul, one_mul, htran, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

/-- Under any Borel probability measure `μ` on `Fin n → Circle`, each torus character `torusChar k`
has unit `L^2(μ)` inner-product square `∫ z, torusChar k z * conj (torusChar k z) ∂μ = 1`. -/
theorem integral_torusChar_mul_star_self {n : ℕ} (μ : Measure (Fin n → Circle))
    [IsProbabilityMeasure μ] (k : Fin n → ℤ) :
    ∫ z, torusChar k z * starRingEnd ℂ (torusChar k z) ∂μ = 1 := by
  have h1 : ∀ z : Fin n → Circle, torusChar k z * starRingEnd ℂ (torusChar k z) = 1 := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusChar_apply]; norm_num
  simp_rw [h1]; simp

/-- Pairwise `L^2(μ)`-orthogonality of the monomial spans `(torusCharSpan k)_{k : Fin n → ℤ}` for
any translation-invariant Borel measure `μ` on `Fin n → Circle`. -/
theorem pairwise_orthogonal_torusCharSpan {n : ℕ} (μ : Measure (Fin n → Circle))
    [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    Pairwise fun (k l : Fin n → ℤ) ↦ ∀ f ∈ torusCharSpan k, ∀ g ∈ torusCharSpan l,
      ∫ z, f z * starRingEnd ℂ (g z) ∂μ = 0 := by
  intro k l hkl f hf g hg
  rw [mem_torusCharSpan_iff] at hf hg
  obtain ⟨c, rfl⟩ := hf; obtain ⟨d, rfl⟩ := hg
  have hrew : (fun z ↦ (c • torusChar k) z * starRingEnd ℂ ((d • torusChar l) z)) =
      fun z ↦ (c * starRingEnd ℂ d) * (torusChar k z * starRingEnd ℂ (torusChar l z)) := by
    ext z; simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul]; ring
  rw [hrew, integral_const_mul, integral_torusChar_mul_star_eq_zero μ hkl, mul_zero]

private theorem span_range_torusChar_topologicalClosure_eq_top (n : ℕ) :
    (Submodule.span ℂ (Set.range (torusChar (n := n)))).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(Fin n → Circle, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range (torusChar (n := n)))
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range (torusChar (n := n))) ≤
          star (Algebra.adjoin ℂ (Set.range (torusChar (n := n))))
        refine Algebra.adjoin_le ?_
        rintro _ ⟨k, rfl⟩; exact Algebra.subset_adjoin ⟨-k, (star_torusChar k).symm⟩ }
  have hA_span : A.toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (torusChar (n := n))) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans (fun x hx ↦ Submonoid.closure_induction (fun _ ↦ id)
      ⟨0, torusChar_zero⟩ ?_ hx) Submodule.subset_span
    rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact ⟨k + l, torusChar_add k l⟩
  have hsep : A.SeparatesPoints := by
    intro z w hzw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzw
    refine ⟨torusChar (Pi.single i 1),
      ⟨torusChar (Pi.single i 1), Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
    have heval : ∀ u : Fin n → Circle, torusChar (Pi.single i 1) u = (u i : ℂ) := fun u ↦ by
      rw [torusChar_apply, Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [heval z, heval w]; exact fun h ↦ hi (Circle.ext h)
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [← hA_span]
  exact congrArg (fun S : StarSubalgebra ℂ C(Fin n → Circle, ℂ) ↦ S.toSubalgebra.toSubmodule) htop

/-- For any regular finite translation-invariant Borel measure `μ` on `Fin n → Circle`, `Lp ℂ 2 μ`
is the Hilbert direct sum of the character subspaces `(torusCharSpan k).map (toLp 2 μ ℂ)`. -/
theorem isHilbertSum_torusCharSpan {n : ℕ} (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    [μ.Regular] [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    IsHilbertSum ℂ
      (fun k : Fin n → ℤ ↦ ↥((torusCharSpan k).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap))
      (fun k : Fin n → ℤ ↦
        ((torusCharSpan k).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap).subtypeₗᵢ) := by
  let V : (Fin n → ℤ) → Submodule ℂ (Lp ℂ 2 μ) :=
    fun k ↦ (torusCharSpan k).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  have hfin : ∀ k : Fin n → ℤ, FiniteDimensional ℂ (V k) := fun k ↦ by
    have : FiniteDimensional ℂ (torusCharSpan k) := FiniteDimensional.of_finrank_pos (by simp)
    exact Module.Finite.map _ _
  have : ∀ k : Fin n → ℤ, CompleteSpace (V k) := fun k ↦ FiniteDimensional.completeSpace ℂ (V k)
  have horth_fam : OrthogonalFamily ℂ (fun k : Fin n → ℤ ↦ ↥(V k))
      (fun k : Fin n → ℤ ↦ (V k).subtypeₗᵢ) := by
    intro k l hkl u v
    rcases u.2 with ⟨f, hf, hfu⟩; rcases v.2 with ⟨g, hg, hgv⟩
    change ⟪u.1, v.1⟫_ℂ = 0; rw [← hfu, ← hgv]
    change ⟪ContinuousMap.toLp 2 μ ℂ f, ContinuousMap.toLp 2 μ ℂ g⟫_ℂ = 0
    rw [L2.inner_def (𝕜 := ℂ)]
    have hae : (fun z ↦ ⟪(ContinuousMap.toLp 2 μ ℂ f : (Fin n → Circle) → ℂ) z,
        (ContinuousMap.toLp 2 μ ℂ g : (Fin n → Circle) → ℂ) z⟫_ℂ) =ᵐ[μ]
        fun z ↦ g z * starRingEnd ℂ (f z) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae]
    exact pairwise_orthogonal_torusCharSpan μ hkl.symm g hg f hf
  refine IsHilbertSum.mkInternal V horth_fam ?_
  have hsup_eq : (⨆ k : Fin n → ℤ, V k) =
      (Submodule.span ℂ (Set.range (torusChar (n := n)))).map
        (ContinuousMap.toLp 2 μ ℂ).toLinearMap := by
    simp_rw [V, torusCharSpan_def, ← Submodule.map_iSup, Submodule.span_range_eq_iSup]
  rw [hsup_eq]
  have hdense := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact (hdense.topologicalClosure_map_submodule
    (span_range_torusChar_topologicalClosure_eq_top n)).ge

end TorusCharOrthogonality

end ContinuousFn

/-! ### Weak*-closed translation-invariant Hardy space `H^∞(𝕋^n) ≤ L^∞(𝕋^n)` -/

namespace LpSpace

section TorusHardySubspace

private theorem integral_mul_star_torusChar_eq_pairing {n : ℕ}
    (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] (f : Lp ℂ ∞ μ) (k : Fin n → ℤ) :
    ∫ z, f z * starRingEnd ℂ (ContinuousFn.torusChar k z) ∂μ =
      integralPairing ℂ μ f (ContinuousMap.toLp 1 μ ℂ (star (ContinuousFn.torusChar k))) := by
  rw [integralPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ
    (star (ContinuousFn.torusChar k))] with z hz
  rw [hz, ContinuousMap.star_apply, RCLike.star_def]

/-- The bounded Hardy subspace `H^∞(𝕋^n)` of `Lp ℂ ∞ μ` on the `n`-torus `Fin n → Circle`,
consisting of all `f ∈ Lp ℂ ∞ μ` whose Fourier integrals against `torusChar k` vanish whenever `k`
has a negative coordinate. -/
@[expose, nolint defsWithUnderscore]
noncomputable def torusHardySubspace (n : ℕ) (μ : Measure (Fin n → Circle))
    [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ ∞ μ) where
  carrier := {f : Lp ℂ ∞ μ | ∀ k : Fin n → ℤ, (∃ j : Fin n, k j < 0) →
    ∫ z, f z * starRingEnd ℂ (ContinuousFn.torusChar k z) ∂μ = 0}
  zero_mem' k _ := by rw [integral_mul_star_torusChar_eq_pairing, map_zero, LinearMap.zero_apply]
  add_mem' {f g} hf hg k hk := by
    rw [integral_mul_star_torusChar_eq_pairing, map_add, LinearMap.add_apply,
      ← integral_mul_star_torusChar_eq_pairing, ← integral_mul_star_torusChar_eq_pairing,
      hf k hk, hg k hk, add_zero]
  smul_mem' c {f} hf k hk := by
    rw [integral_mul_star_torusChar_eq_pairing, map_smul, LinearMap.smul_apply,
      ← integral_mul_star_torusChar_eq_pairing, hf k hk, smul_zero]

/-- Unfolding equation for the carrier of `torusHardySubspace`. -/
theorem torusHardySubspace_def (n : ℕ) (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] :
    (torusHardySubspace n μ : Set (Lp ℂ ∞ μ)) =
      {f : Lp ℂ ∞ μ | ∀ k : Fin n → ℤ, (∃ j : Fin n, k j < 0) →
        ∫ z, f z * starRingEnd ℂ (ContinuousFn.torusChar k z) ∂μ = 0} := rfl

@[simp, grind =]
theorem mem_torusHardySubspace_iff {n : ℕ} {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    {f : Lp ℂ ∞ μ} :
    f ∈ torusHardySubspace n μ ↔
      ∀ k : Fin n → ℤ, (∃ j : Fin n, k j < 0) →
        ∫ z, f z * starRingEnd ℂ (ContinuousFn.torusChar k z) ∂μ = 0 := Iff.rfl

/-- The torus Hardy subspace `torusHardySubspace n μ` is weak*-closed in `Lp ℂ ∞ μ`. -/
theorem isWeakStarClosed_torusHardySubspace (n : ℕ) (μ : Measure (Fin n → Circle))
    [IsFiniteMeasure μ] :
    IsWeakStarClosed (torusHardySubspace n μ : Set (Lp ℂ ∞ μ)) := by
  rw [isWeakStarClosed_iff]
  have heq : toWeakStarLp ℂ μ '' (torusHardySubspace n μ : Set (Lp ℂ ∞ μ)) =
      ⋂ (k : Fin n → ℤ) (_ : ∃ j : Fin n, k j < 0),
        {w : WeakStarLp ℂ μ | ∫ z, (toWeakStarLp ℂ μ).symm w z *
          ContinuousMap.toLp 1 μ ℂ (star (ContinuousFn.torusChar k)) z ∂μ = 0} := by
    ext w
    simp only [mem_image, SetLike.mem_coe, mem_torusHardySubspace_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨?_, fun hw ↦ ⟨(toWeakStarLp ℂ μ).symm w, fun k hk ↦ ?_,
      (toWeakStarLp ℂ μ).apply_symm_apply w⟩⟩
    · rintro ⟨f, hf, rfl⟩ k hk
      rw [LinearEquiv.symm_apply_apply, ← integralPairing_apply,
        ← integral_mul_star_torusChar_eq_pairing]
      exact hf k hk
    · rw [integral_mul_star_torusChar_eq_pairing, integralPairing_apply]; exact hw k hk
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_integral_weakStarLp _) continuous_const

/-- For any finite translation-invariant Borel measure `μ` on `Fin n → Circle`,
`torusHardySubspace n μ` is invariant under the precomposition action of `Fin n → Circle`. -/
theorem isActionInvariant_torusHardySubspace (n : ℕ) (μ : Measure (Fin n → Circle))
    [IsFiniteMeasure μ] [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    IsActionInvariant (Fin n → Circle) (torusHardySubspace n μ) := by
  rw [isActionInvariant_iff]; intro f hf α; rw [mem_torusHardySubspace_iff] at hf ⊢; intro k hk
  rw [integral_mul_star_torusChar_eq_pairing, integralPairing_apply,
    integral_precompSMul_mul_eq (p := ∞) (q := 1) μ α f _, ← integralPairing_apply,
    ← toLp_precompSMul, ContinuousFn.star_torusChar, ContinuousFn.precompSMul_torusChar,
    map_smul, map_smul, ← ContinuousFn.star_torusChar, ← integral_mul_star_torusChar_eq_pairing,
    hf k hk, smul_zero]

private theorem integral_toLp_torusChar_mul_star {n : ℕ} (μ : Measure (Fin n → Circle))
    [IsFiniteMeasure μ] (k l : Fin n → ℤ) :
    ∫ z, ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar k) z *
        starRingEnd ℂ (ContinuousFn.torusChar l z) ∂μ =
      ∫ z, ContinuousFn.torusChar k z * starRingEnd ℂ (ContinuousFn.torusChar l z) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (ContinuousFn.torusChar k)]
    with z hz
  rw [hz]

/-- Under a translation-invariant Borel probability measure `μ` on `Fin n → Circle`, the `L^∞(μ)`
equivalence class of `torusChar k` belongs to `torusHardySubspace n μ` if and only if `0 ≤ k j` for
all `j : Fin n`. -/
theorem toLp_torusChar_mem_torusHardySubspace_iff {n : ℕ} (μ : Measure (Fin n → Circle))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ]
    (k : Fin n → ℤ) :
    ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar k) ∈ torusHardySubspace n μ ↔
      ∀ j : Fin n, 0 ≤ k j := by
  rw [mem_torusHardySubspace_iff]
  refine ⟨fun hk j ↦ ?_, fun hk l ⟨j, hj⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have h0 := hk k ⟨j, hlt⟩
    rw [integral_toLp_torusChar_mul_star, ContinuousFn.integral_torusChar_mul_star_self] at h0
    exact one_ne_zero h0
  · have hkl : k ≠ l := fun h ↦ by have hkj := hk j; rw [h] at hkj; omega
    rw [integral_toLp_torusChar_mul_star]
    exact ContinuousFn.integral_torusChar_mul_star_eq_zero μ hkl

/-- For `n ≠ 0`, the `n`-torus `Fin n → Circle` has at least two distinct points. -/
theorem nontrivial_fin_circle {n : ℕ} [NeZero n] : Nontrivial (Fin n → Circle) := by
  refine ⟨1, fun _ ↦ (-1 : Circle), fun h ↦ ?_⟩
  have h0 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) :=
    congrArg Subtype.val (congrFun h (0 : Fin n))
  norm_num at h0

/-- Under any translation-invariant Borel probability measure `μ` on `Fin n → Circle`, the Hardy
subspace `torusHardySubspace n μ` is nontrivial (`≠ ⊥`). -/
theorem torusHardySubspace_ne_bot {n : ℕ} (μ : Measure (Fin n → Circle)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    torusHardySubspace n μ ≠ ⊥ := by
  intro hbot
  have hmem : ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar 0) ∈ torusHardySubspace n μ :=
    (toLp_torusChar_mem_torusHardySubspace_iff μ 0).mpr fun _ ↦ le_rfl
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := ContinuousFn.integral_torusChar_mul_star_self μ 0
  rw [← integral_toLp_torusChar_mul_star, hmem, integral_mul_star_torusChar_eq_pairing, map_zero,
    LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- For `n ≠ 0` and any translation-invariant Borel probability measure `μ` on `Fin n → Circle`,
`torusHardySubspace n μ` is a proper subspace (`≠ ⊤`) of `Lp ℂ ∞ μ`. -/
theorem torusHardySubspace_ne_top {n : ℕ} [NeZero n] (μ : Measure (Fin n → Circle))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    torusHardySubspace n μ ≠ ⊤ := by
  intro htop
  have hmem : ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar fun _ ↦ -1) ∈
      torusHardySubspace n μ := htop ▸ Submodule.mem_top
  have hnonneg := (toLp_torusChar_mem_torusHardySubspace_iff μ (fun _ ↦ -1)).mp hmem (0 : Fin n)
  omega

/-- For `n ≠ 0` and any translation-invariant Borel probability measure `μ` on `Fin n → Circle`,
`torusHardySubspace n μ` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_torusHardySubspace {n : ℕ} [NeZero n]
    (μ : Measure (Fin n → Circle)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (Fin n → Circle) (Fin n → Circle) μ] :
    ¬ FiniteDimensional ℂ (torusHardySubspace n μ) := by
  let kNat : ℕ → Fin n → ℤ := fun m ↦ Pi.single (0 : Fin n) (m : ℤ)
  let e : ℕ → torusHardySubspace n μ := fun m ↦
    ⟨ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar (kNat m)),
      (toLp_torusChar_mem_torusHardySubspace_iff μ (kNat m)).mpr fun j ↦ by
        by_cases hj : j = 0 <;> simp [kNat, hj]⟩
  have hlin : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']; intro s c hsum m₀ hm₀
    have hsum_val : ∑ m ∈ s, c m •
        ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar (kNat m)) = 0 := by
      simpa using congrArg Subtype.val hsum
    let g₀ : Lp ℂ 1 μ := ContinuousMap.toLp 1 μ ℂ (star (ContinuousFn.torusChar (kNat m₀)))
    have hpair : integralPairing ℂ μ
        (∑ m ∈ s, c m • ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar (kNat m))) g₀ = 0 := by
      rw [hsum_val, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply] at hpair
    have hterm : ∀ m ∈ s, integralPairing ℂ μ
        (c m • ContinuousMap.toLp ∞ μ ℂ (ContinuousFn.torusChar (kNat m))) g₀ =
        if m = m₀ then c m₀ else 0 := fun m _ ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        ← integral_mul_star_torusChar_eq_pairing, integral_toLp_torusChar_mul_star]
      by_cases hm : m = m₀
      · subst hm; rw [ContinuousFn.integral_torusChar_mul_star_self, mul_one]; simp
      · have hk_ne : kNat m ≠ kNat m₀ := fun h ↦ hm (by simpa [kNat] using congrFun h (0 : Fin n))
        rw [ContinuousFn.integral_torusChar_mul_star_eq_zero μ hk_ne, mul_zero]; simp [hm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s m₀] at hpair
    simpa [hm₀] using hpair
  exact fun _ ↦ Infinite.not_finite hlin.finite

end TorusHardySubspace

end LpSpace

/-! ### Minimal left-invariant column spaces on `U(2)` -/

namespace ContinuousFn

section UnitaryTwoColSpace

/-- For a fixed vector `v : Fin 2 → ℂ`, the `ℂ`-linear map sending `w : Fin 2 → ℂ` to the
matrix-coefficient function `U ↦ w_0 (U_{00} v_0 + U_{01} v_1) + w_1 (U_{10} v_0 + U_{11} v_1)` in
`C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)`. -/
@[expose, nolint defsWithUnderscore] def unitaryTwoColEval (v : Fin 2 → ℂ) :
    (Fin 2 → ℂ) →ₗ[ℂ] C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) where
  toFun w :=
    ⟨fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      w 0 * (U.1 0 0 * v 0 + U.1 0 1 * v 1) + w 1 * (U.1 1 0 * v 0 + U.1 1 1 * v 1), by
      have hentry : ∀ i j : Fin 2, Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 i j) :=
        fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
      exact (continuous_const.mul (((hentry 0 0).mul continuous_const).add
        ((hentry 0 1).mul continuous_const))).add
        (continuous_const.mul (((hentry 1 0).mul continuous_const).add
          ((hentry 1 1).mul continuous_const)))⟩
  map_add' w₁ w₂ := by
    ext U; simp only [Pi.add_apply, ContinuousMap.coe_mk, ContinuousMap.add_apply]; ring
  map_smul' c w := by
    ext U
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply]
    ring

/-- Unfolding equation for `unitaryTwoColEval` at a vector `w`. -/
theorem unitaryTwoColEval_def (v w : Fin 2 → ℂ) :
    unitaryTwoColEval v w =
      ⟨fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        w 0 * (U.1 0 0 * v 0 + U.1 0 1 * v 1) + w 1 * (U.1 1 0 * v 0 + U.1 1 1 * v 1),
        (unitaryTwoColEval v w).continuous⟩ := rfl

@[simp, grind =]
theorem unitaryTwoColEval_apply (v w : Fin 2 → ℂ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryTwoColEval v w U =
      w 0 * (U.1 0 0 * v 0 + U.1 0 1 * v 1) + w 1 * (U.1 1 0 * v 0 + U.1 1 1 * v 1) := rfl

/-- Left-invariant subspace of `C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)` spanned by the coordinates of
`U ↦ U v` for `v : Fin 2 → ℂ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitaryTwoColSpace (v : Fin 2 → ℂ) :
    Submodule ℂ C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) :=
  LinearMap.range (unitaryTwoColEval v)

/-- Unfolding equation for `unitaryTwoColSpace`. -/
theorem unitaryTwoColSpace_def (v : Fin 2 → ℂ) :
    unitaryTwoColSpace v = LinearMap.range (unitaryTwoColEval v) := rfl

@[simp, grind =]
theorem mem_unitaryTwoColSpace_iff {v : Fin 2 → ℂ} {f : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)} :
    f ∈ unitaryTwoColSpace v ↔ ∃ w : Fin 2 → ℂ, unitaryTwoColEval v w = f :=
  LinearMap.mem_range

private def unitaryTwoDiagZ : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private def unitaryTwoSwap : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private theorem precompSMul_unitaryTwoColEval (v w : Fin 2 → ℂ)
    (α : Matrix.unitaryGroup (Fin 2) ℂ) :
    precompSMul (𝕜 := ℂ) α (unitaryTwoColEval v w) =
      unitaryTwoColEval v (fun k : Fin 2 ↦ w 0 * α.1 0 k + w 1 * α.1 1 k) := by
  ext U
  change unitaryTwoColEval v w (α * U) = _
  simp only [unitaryTwoColEval_apply, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring

private theorem isClosed_and_isActionMinimal_unitaryTwoColSpace_of_injective {v : Fin 2 → ℂ}
    (hinj : Function.Injective (unitaryTwoColEval v)) :
    IsClosed (unitaryTwoColSpace v : Set C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) ∧
      IsActionMinimal (Matrix.unitaryGroup (Fin 2) ℂ) (unitaryTwoColSpace v) := by
  have : FiniteDimensional ℂ (unitaryTwoColSpace v) :=
    LinearMap.finiteDimensional_range (unitaryTwoColEval v)
  rw [isActionMinimal_iff]
  refine ⟨(unitaryTwoColSpace v).isClosed_of_finiteDimensional, ?_, ?_, ?_⟩
  · intro hbot
    have h0 : unitaryTwoColEval v ![1, 0] ∈ unitaryTwoColSpace v := ⟨![1, 0], rfl⟩
    rw [hbot, Submodule.mem_bot] at h0
    have hw := congrFun (hinj (h0.trans (map_zero _).symm)) 0; simp at hw
  · rw [isActionInvariant_iff]; rintro _ ⟨w, rfl⟩ α
    exact ⟨fun k ↦ w 0 * α.1 0 k + w 1 * α.1 1 k, (precompSMul_unitaryTwoColEval v w α).symm⟩
  · intro Z hZ hZinv; rw [isActionInvariant_iff] at hZinv
    by_cases hZbot : Z = ⊥
    · exact Or.inl hZbot
    · right
      obtain ⟨f, hfZ, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZbot
      rcases hZ hfZ with ⟨w, rfl⟩
      have hw_ne : w ≠ 0 := fun h ↦ hf_ne (by simp [h])
      have hact : ∀ (u : Fin 2 → ℂ) (α : Matrix.unitaryGroup (Fin 2) ℂ),
          unitaryTwoColEval v u ∈ Z →
          unitaryTwoColEval v (fun k ↦ u 0 * α.1 0 k + u 1 * α.1 1 k) ∈ Z := fun u α hu ↦ by
        rw [← precompSMul_unitaryTwoColEval]; exact hZinv hu α
      have hZdiag : (fun k : Fin 2 ↦ w 0 * unitaryTwoDiagZ.1 0 k + w 1 * unitaryTwoDiagZ.1 1 k) =
          ![w 0, -w 1] := by ext k; fin_cases k <;> simp [unitaryTwoDiagZ]
      have hbasis : unitaryTwoColEval v ![1, 0] ∈ Z ∧ unitaryTwoColEval v ![0, 1] ∈ Z := by
        by_cases hw0 : w 0 ≠ 0
        · have hsum : unitaryTwoColEval v (w + ![w 0, -w 1]) ∈ Z := by
            rw [map_add]; exact add_mem hfZ (hZdiag ▸ hact w unitaryTwoDiagZ hfZ)
          have h2w0 : w + ![w 0, -w 1] = (2 * w 0) • ![1, 0] := by
            ext k; fin_cases k
            · simp; ring
            · simp
          rw [h2w0, map_smul] at hsum
          have he0 := Z.smul_mem (2 * w 0)⁻¹ hsum
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hw0), one_smul] at he0
          have hsw : (fun k : Fin 2 ↦
              (![1, 0] : Fin 2 → ℂ) 0 * unitaryTwoSwap.1 0 k +
                (![1, 0] : Fin 2 → ℂ) 1 * unitaryTwoSwap.1 1 k) = ![0, 1] := by
            ext k; fin_cases k <;> simp [unitaryTwoSwap]
          exact ⟨he0, hsw ▸ hact ![1, 0] unitaryTwoSwap he0⟩
        · push Not at hw0
          have hw1 : w 1 ≠ 0 := fun h1 ↦ hw_ne (by ext k; fin_cases k <;> simp [hw0, h1])
          have hdiff : unitaryTwoColEval v (w - ![w 0, -w 1]) ∈ Z := by
            rw [map_sub]; exact sub_mem hfZ (hZdiag ▸ hact w unitaryTwoDiagZ hfZ)
          have h2w1 : w - ![w 0, -w 1] = (2 * w 1) • ![0, 1] := by
            ext k; fin_cases k
            · simp [hw0]
            · simp; ring
          rw [h2w1, map_smul] at hdiff
          have he1 := Z.smul_mem (2 * w 1)⁻¹ hdiff
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hw1), one_smul] at he1
          have hsw : (fun k : Fin 2 ↦
              (![0, 1] : Fin 2 → ℂ) 0 * unitaryTwoSwap.1 0 k +
                (![0, 1] : Fin 2 → ℂ) 1 * unitaryTwoSwap.1 1 k) = ![1, 0] := by
            ext k; fin_cases k <;> simp [unitaryTwoSwap]
          exact ⟨hsw ▸ hact ![0, 1] unitaryTwoSwap he1, he1⟩
      refine le_antisymm hZ ?_
      rintro _ ⟨u, rfl⟩
      have hu_eq : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext k; fin_cases k <;> simp
      rw [hu_eq, map_add, map_smul, map_smul]
      exact add_mem (Z.smul_mem _ hbasis.1) (Z.smul_mem _ hbasis.2)

private theorem injective_unitaryTwoColEval_e0 :
    Function.Injective (unitaryTwoColEval ![1, 0]) := by
  intro a b hab
  have h0 : a 0 = b 0 := by simpa using DFunLike.congr_fun hab 1
  have h1 : a 1 = b 1 := by simpa [unitaryTwoSwap] using DFunLike.congr_fun hab unitaryTwoSwap
  ext k; fin_cases k <;> assumption

private theorem injective_unitaryTwoColEval_ones :
    Function.Injective (unitaryTwoColEval ![1, 1]) := by
  intro a b hab
  have hp : a 0 + a 1 = b 0 + b 1 := by simpa using DFunLike.congr_fun hab 1
  have hm : a 0 - a 1 = b 0 - b 1 := by
    simpa [unitaryTwoDiagZ, sub_eq_add_neg] using DFunLike.congr_fun hab unitaryTwoDiagZ
  ext k; fin_cases k
  · change a 0 = b 0; linear_combination (hp + hm) / 2
  · change a 1 = b 1; linear_combination (hp - hm) / 2

/-- The unitary group `Matrix.unitaryGroup (Fin 2) ℂ` (`U(2)`) has at least two distinct
elements. -/
theorem nontrivial_unitaryGroup_fin_two : Nontrivial (Matrix.unitaryGroup (Fin 2) ℂ) := by
  refine ⟨1, unitaryTwoDiagZ, fun h ↦ ?_⟩
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = unitaryTwoDiagZ.1 1 1 :=
    congrFun (congrFun (congrArg Subtype.val h) 1) 1
  simp only [Matrix.one_apply_eq, unitaryTwoDiagZ, Matrix.of_apply, ↓reduceIte] at h11
  norm_num at h11

/-- The first-column subspace `unitaryTwoColSpace ![1, 0]` is uniformly closed and
`Matrix.unitaryGroup (Fin 2) ℂ`-minimal in `C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)`. -/
theorem isClosed_and_isActionMinimal_unitaryTwoColSpace_e0 :
    IsClosed (unitaryTwoColSpace ![1, 0] : Set C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) ∧
      IsActionMinimal (Matrix.unitaryGroup (Fin 2) ℂ) (unitaryTwoColSpace ![1, 0]) :=
  isClosed_and_isActionMinimal_unitaryTwoColSpace_of_injective injective_unitaryTwoColEval_e0

/-- The diagonal-column-sum subspace `unitaryTwoColSpace ![1, 1]` is uniformly closed and
`Matrix.unitaryGroup (Fin 2) ℂ`-minimal in `C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)`. -/
theorem isClosed_and_isActionMinimal_unitaryTwoColSpace_ones :
    IsClosed (unitaryTwoColSpace ![1, 1] : Set C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)) ∧
      IsActionMinimal (Matrix.unitaryGroup (Fin 2) ℂ) (unitaryTwoColSpace ![1, 1]) :=
  isClosed_and_isActionMinimal_unitaryTwoColSpace_of_injective injective_unitaryTwoColEval_ones

/-- The minimal left-invariant subspaces `unitaryTwoColSpace ![1, 0]` and
`unitaryTwoColSpace ![1, 1]` are distinct in `C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ)`. -/
theorem unitaryTwoColSpace_e0_ne_ones :
    unitaryTwoColSpace ![1, 0] ≠ unitaryTwoColSpace ![1, 1] := by
  intro hW
  have hf₁ : unitaryTwoColEval ![1, 1] ![1, 0] ∈ unitaryTwoColSpace ![1, 0] := hW ▸ ⟨![1, 0], rfl⟩
  rcases hf₁ with ⟨w, hw⟩
  have hw0 : w 0 = 1 := by simpa using DFunLike.congr_fun hw 1
  have hw1 : w 1 = 1 := by simpa [unitaryTwoSwap] using DFunLike.congr_fun hw unitaryTwoSwap
  have hbad := DFunLike.congr_fun hw (unitaryTwoDiagZ * unitaryTwoSwap)
  simp only [unitaryTwoColEval_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, unitaryTwoDiagZ, unitaryTwoSwap,
    Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, hw0, hw1] at hbad
  norm_num at hbad

/-- On any regular left-`U(2)`-invariant Borel probability measure `μ` on
`Matrix.unitaryGroup (Fin 2) ℂ`, the minimal subspaces `unitaryTwoColSpace ![1, 0]` and
`unitaryTwoColSpace ![1, 1]` are not `L^2(μ)`-orthogonal: there exist `f` in the former and `g` in
the latter with `∫ U, f U * conj (g U) ∂μ ≠ 0`. -/
theorem exists_integral_mul_star_ne_zero_unitaryTwoColSpace :
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
    have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
    ∀ (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.Regular]
      [SMulInvariantMeasure (Matrix.unitaryGroup (Fin 2) ℂ) (Matrix.unitaryGroup (Fin 2) ℂ) μ],
      ∃ f ∈ unitaryTwoColSpace ![1, 0], ∃ g ∈ unitaryTwoColSpace ![1, 1],
        ∫ U, f U * starRingEnd ℂ (g U) ∂μ ≠ 0 := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  dsimp only
  intro μ hprob hreg hinv
  let f₀ : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) := unitaryTwoColEval ![1, 0] ![1, 0]
  let f₁ : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) := unitaryTwoColEval ![1, 1] ![1, 0]
  refine ⟨f₀, ⟨![1, 0], rfl⟩, f₁, ⟨![1, 0], rfl⟩, ?_⟩
  have hμ_eq : μ = TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) :=
    (eq_haarOrbitMeasure_of_regular_isProbabilityMeasure
      (Matrix.unitaryGroup (Fin 2) ℂ) μ).trans
      (eq_haarOrbitMeasure_of_regular_isProbabilityMeasure
        (Matrix.unitaryGroup (Fin 2) ℂ)
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ))).symm
  let gCross : Matrix.unitaryGroup (Fin 2) ℂ → ℂ := fun U ↦ U.1 0 0 * starRingEnd ℂ (U.1 0 1)
  have hcross0 : ∫ U, gCross U ∂μ = 0 := by
    rw [hμ_eq]
    have hmp := (measurePreserving_mul_right
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) unitaryTwoDiagZ).integral_comp
      (Homeomorph.mulRight unitaryTwoDiagZ).measurableEmbedding gCross
    have hneg : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, gCross (U * unitaryTwoDiagZ) = -gCross U :=
      fun U ↦ by simp [gCross, unitaryTwoDiagZ, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [hneg, integral_neg] at hmp
    linear_combination -hmp / 2
  have hentry : ∀ i j : Fin 2, Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hint1 : Integrable (fun U ↦ f₀ U * starRingEnd ℂ (f₀ U)) μ :=
    (f₀.continuous.mul (Complex.continuous_conj.comp f₀.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable gCross μ :=
    ((hentry 0 0).mul (Complex.continuous_conj.comp (hentry 0 1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ U, f₀ U * starRingEnd ℂ (f₁ U) ∂μ =
      ∫ U, f₀ U * starRingEnd ℂ (f₀ U) ∂μ + ∫ U, gCross U ∂μ := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by simp [f₀, f₁, gCross, mul_add])
  rw [hsplit, hcross0, add_zero]
  have hint_sq : Integrable (fun U ↦ ‖f₀ U‖ ^ 2) μ :=
    ((f₀.continuous.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq : ∫ U, f₀ U * starRingEnd ℂ (f₀ U) ∂μ = ((∫ U, ‖f₀ U‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hof : ∫ U, ((‖f₀ U‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ U, ‖f₀ U‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      (RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint_sq
    rw [← hof]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.ofReal_ne_zero]
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_regular_smulInvariantMeasure
      (Matrix.unitaryGroup (Fin 2) ℂ) μ
  refine (integral_pos_iff_support_of_nonneg (fun U ↦ sq_nonneg ‖f₀ U‖) hint_sq).mpr ?_ |>.ne'
  exact IsOpen.measure_pos μ ((f₀.continuous.norm).pow 2).isOpen_support ⟨1, by simp [f₀]⟩

/-- Because left multiplication on `Matrix.unitaryGroup (Fin 2) ℂ` is free at `1`, the intersection
of `unitaryTwoColSpace ![1, 0]` with `stabilizerInvariantSubspace (Matrix.unitaryGroup (Fin 2) ℂ) 1`
has complex dimension `2`. -/
theorem finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0 :
    Module.finrank ℂ
      ↥(unitaryTwoColSpace ![1, 0] ⊓
        stabilizerInvariantSubspace (Matrix.unitaryGroup (Fin 2) ℂ) 1) = 2 := by
  have htop : stabilizerInvariantSubspace (Matrix.unitaryGroup (Fin 2) ℂ)
      (1 : Matrix.unitaryGroup (Fin 2) ℂ) = ⊤ := by
    rw [eq_top_iff]; intro f _; rw [mem_stabilizerInvariantSubspace_iff]; intro α hα
    have hα1 : α = 1 := mul_one α ▸ hα
    subst hα1; rw [precompSMul_one]
  rw [htop, inf_top_eq, unitaryTwoColSpace_def,
    ← (LinearEquiv.ofInjective (unitaryTwoColEval ![1, 0])
      injective_unitaryTwoColEval_e0).finrank_eq,
    Module.finrank_fin_fun]

/-- Lower-bound form `2 ≤ dim_ℂ (H ∩ H(1))` for `unitaryTwoColSpace ![1, 0]` on
`Matrix.unitaryGroup (Fin 2) ℂ`, witnessing failure of the stabilizer-dimension condition `(*)`. -/
theorem two_le_finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0 :
    2 ≤ Module.finrank ℂ
      ↥(unitaryTwoColSpace ![1, 0] ⊓
        stabilizerInvariantSubspace (Matrix.unitaryGroup (Fin 2) ℂ) 1) := by
  rw [finrank_inf_stabilizerInvariantSubspace_unitaryTwoColSpace_e0]

end UnitaryTwoColSpace

end ContinuousFn

end Papers.arxiv_2206_01303
