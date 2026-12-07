module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v2), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# MINLP Problem Formulation and Master Problem Relaxation

This module formalizes under standard Lean axioms the mixed-integer nonlinear programming
(MINLP) problem with multivariate Lipschitz continuous nonlinearities, its $\varepsilon$-relaxed
counterpart, canonical seminorms and coordinatewise monotone norms on finite coordinate spaces,
box covers, Lipschitz box graph relaxations, and the master problem with its Big-$M$ MILP
reformulation.

## Main declarations

* `Papers.arxiv_2208_06444.IsMixedInt`, `Papers.arxiv_2208_06444.projArgs`,
  `Papers.arxiv_2208_06444.projRhs`, `Papers.arxiv_2208_06444.projAll`: mixed-integer
  membership in $\mathbb{R}^n \times \mathbb{Z}^m$, closedness, and coordinate projections.
* `Papers.arxiv_2208_06444.MINLPData`, `Papers.arxiv_2208_06444.IsDefiniteSeminorm`,
  `Papers.arxiv_2208_06444.IsMonotoneSeminorm`, `Papers.arxiv_2208_06444.supSeminorm`,
  `Papers.arxiv_2208_06444.euclideanSeminorm`, `Papers.arxiv_2208_06444.weightedL1Seminorm`,
  `Papers.arxiv_2208_06444.IsLipschitzOnBox`, `Papers.arxiv_2208_06444.IsWellFormedMINLP`,
  `Papers.arxiv_2208_06444.IsFeasible`, `Papers.arxiv_2208_06444.IsEpsFeasible`,
  `Papers.arxiv_2208_06444.IsApproxGlobalOptimal`,
  `Papers.arxiv_2208_06444.IsRelaxedLowerOptimal`: problem data, norms, and optimality.
* `Papers.arxiv_2208_06444.boxCenter`, `Papers.arxiv_2208_06444.boxVertex`,
  `Papers.arxiv_2208_06444.exists_boxVertex_isMaxOn_seminorm_sub_boxCenter`,
  `Papers.arxiv_2208_06444.seminorm_sub_boxCenter_le_half_width`,
  `Papers.arxiv_2208_06444.omegaBox`, `Papers.arxiv_2208_06444.omegaRegion`,
  `Papers.arxiv_2208_06444.boxRhsWidth`, `Papers.arxiv_2208_06444.IsBoxCover`,
  `Papers.arxiv_2208_06444.graph_subset_omegaRegion`: box relaxations and graph inclusion.
* `Papers.arxiv_2208_06444.nonMonotoneNorm2D`, `Papers.arxiv_2208_06444.IsMasterFeasible`,
  `Papers.arxiv_2208_06444.IsMasterOptimal`, `Papers.arxiv_2208_06444.IsMasterMIPFeasible`,
  `Papers.arxiv_2208_06444.masterBigM`,
  `Papers.arxiv_2208_06444.isMasterFeasible_iff_exists_isMasterMIPFeasible`: non-monotonic norm
  counterexamples, master problem compactness, and Big-$M$ MILP equivalence.

## Source correspondence

* Section 2 (`\eqref{eq:mult-problem}`, `\eqref{eq:mult-problem-rela}`): `MINLPData`,
  `IsWellFormedMINLP`, `IsFeasible`, `IsGlobalOptimal`, `IsEpsFeasible`, `IsApproxGlobalOptimal`,
  `IsRelaxedLowerOptimal`.
* Section 3 & 3.1 (`\label{sec:constr-mast-probl}`, `\eqref{eq:omega-def-as-union}`,
  `\eqref{eq:box-cover-bounds}`, `\eqref{eq:box-bounds-rhs}`, Proposition 3.1
  `\label{thm:graph_in_omega}`, `(M(k))` `\eqref{eq:mult-problem-master}`, Lemma 3.2
  `\eqref{eq:mult-problem-master-mip}`): `omegaBox`, `omegaRegion`, `boxRhsWidth`, `IsBoxCover`,
  `graph_subset_omegaRegion`, `IsMasterFeasible`, `IsMasterOptimal`, `IsMasterMIPFeasible`,
  `masterBigM`, `isMasterFeasible_iff_exists_isMasterMIPFeasible`.

## Formalization Notes

In `arXiv:2208.06444v2`, Section 3.1 (`algorithm.tex`, lines 112–149) replaces a maximizing box
vertex in $\lVert x_{I_i} - m_i^k(j) \rVert$ with $\overline{v}_i^k(j)$ to obtain the bound
$\frac{1}{2}\lVert \overline{v}_i^k(j) - \underline{v}_i^k(j) \rVert$ (and similarly bounds child
box widths in Theorem 3.6). Antipodal vertices need not have equal norm unless `IsMonotoneSeminorm`
holds (`nonMonotoneNorm2D`, `erratum1_counterexample_graph_notMem_omegaBox`,
`erratum1_counterexample_child_box_expand`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

open Matrix

/-! ### Mixed-integer vectors and coordinate projections -/

/-- Membership of `x : Fin n ⊕ Fin m → ℝ` in $\mathbb{R}^n \times \mathbb{Z}^m$. -/
def IsMixedInt {n m : ℕ} (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∀ k : Fin m, ∃ z : ℤ, x (Sum.inr k) = (z : ℝ)

theorem isMixedInt_def {n m : ℕ} (x : Fin n ⊕ Fin m → ℝ) :
    IsMixedInt x = ∀ k : Fin m, ∃ z : ℤ, x (Sum.inr k) = (z : ℝ) := rfl

@[simp, grind =]
theorem isMixedInt_iff {n m : ℕ} {x : Fin n ⊕ Fin m → ℝ} :
    IsMixedInt x ↔ ∀ k : Fin m, ∃ z : ℤ, x (Sum.inr k) = (z : ℝ) := Iff.rfl

theorem isMixedInt_zero {n m : ℕ} : IsMixedInt (0 : Fin n ⊕ Fin m → ℝ) := fun _ ↦ ⟨0, by simp⟩

theorem isMixedInt_sumElim_intCast {n m : ℕ} (xCont : Fin n → ℝ) (xInt : Fin m → ℤ) :
    IsMixedInt (Sum.elim xCont (fun k ↦ (xInt k : ℝ))) := fun k ↦ ⟨xInt k, rfl⟩

private theorem isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro r hr
  have hlt : (⌊r⌋ : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) fun h ↦ hr ⟨⌊r⌋, h⟩
  have hgt : r < ((⌊r⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one r
  refine Filter.mem_of_superset (Ioo_mem_nhds hlt hgt) ?_
  rintro _ ⟨h1, h2⟩ ⟨z, rfl⟩
  have hz1 : ⌊r⌋ < z := Int.cast_lt.mp h1
  have hz2 : z < ⌊r⌋ + 1 := Int.cast_lt.mp h2
  omega

/-- The mixed-integer subset $\mathbb{R}^n \times \mathbb{Z}^m$ is closed in
`Fin n ⊕ Fin m → ℝ`. -/
theorem isClosed_setOf_isMixedInt {n m : ℕ} :
    IsClosed {x : Fin n ⊕ Fin m → ℝ | IsMixedInt x} := by
  have hEq : {x : Fin n ⊕ Fin m → ℝ | IsMixedInt x} =
      ⋂ k : Fin m, (fun x : Fin n ⊕ Fin m → ℝ ↦ x (Sum.inr k)) ⁻¹'
        Set.range (Int.cast : ℤ → ℝ) := by ext; simp [IsMixedInt, eq_comm]
  rw [hEq]
  exact isClosed_iInter fun k ↦ isClosed_range_intCast.preimage (continuous_apply (Sum.inr k))

/-- Coordinate projection onto a subset `I : Finset (Fin n)` of continuous variables. -/
def projArgs {n m : ℕ} (I : Finset (Fin n)) (x : Fin n ⊕ Fin m → ℝ) : I → ℝ :=
  fun ℓ ↦ x (Sum.inl ℓ.1)

@[simp, grind =]
theorem projArgs_apply {n m : ℕ} (I : Finset (Fin n)) (x : Fin n ⊕ Fin m → ℝ) (ℓ : I) :
    projArgs I x ℓ = x (Sum.inl ℓ.1) := rfl

@[simp] theorem projArgs_zero {n m : ℕ} (I : Finset (Fin n)) :
    projArgs I (0 : Fin n ⊕ Fin m → ℝ) = 0 := rfl
@[simp] theorem projArgs_add {n m : ℕ} (I : Finset (Fin n)) (x y : Fin n ⊕ Fin m → ℝ) :
    projArgs I (x + y) = projArgs I x + projArgs I y := rfl
@[simp] theorem projArgs_sub {n m : ℕ} (I : Finset (Fin n)) (x y : Fin n ⊕ Fin m → ℝ) :
    projArgs I (x - y) = projArgs I x - projArgs I y := rfl
@[simp] theorem projArgs_smul {n m : ℕ} (I : Finset (Fin n)) (a : ℝ) (x : Fin n ⊕ Fin m → ℝ) :
    projArgs I (a • x) = a • projArgs I x := rfl

theorem projArgs_mono {n m : ℕ} (I : Finset (Fin n)) {x y : Fin n ⊕ Fin m → ℝ} (h : x ≤ y) :
    projArgs I x ≤ projArgs I y := fun ℓ ↦ h (Sum.inl ℓ.1)

theorem projArgs_mem_Icc {n m : ℕ} (I : Finset (Fin n)) {x xLb xUb : Fin n ⊕ Fin m → ℝ}
    (hx : x ∈ Set.Icc xLb xUb) : projArgs I x ∈ Set.Icc (projArgs I xLb) (projArgs I xUb) :=
  ⟨projArgs_mono I hx.1, projArgs_mono I hx.2⟩

theorem continuous_projArgs {n m : ℕ} (I : Finset (Fin n)) :
    Continuous (projArgs I : (Fin n ⊕ Fin m → ℝ) → (I → ℝ)) :=
  continuous_pi fun ℓ ↦ continuous_apply (Sum.inl ℓ.1)

/-- Coordinate projection onto the continuous right-hand-side variable `r : Fin n`. -/
def projRhs {n m : ℕ} (r : Fin n) (x : Fin n ⊕ Fin m → ℝ) : ℝ := x (Sum.inl r)

@[simp, grind =]
theorem projRhs_apply {n m : ℕ} (r : Fin n) (x : Fin n ⊕ Fin m → ℝ) :
    projRhs r x = x (Sum.inl r) := rfl

@[simp] theorem projRhs_zero {n m : ℕ} (r : Fin n) :
    projRhs r (0 : Fin n ⊕ Fin m → ℝ) = 0 := rfl
@[simp] theorem projRhs_add {n m : ℕ} (r : Fin n) (x y : Fin n ⊕ Fin m → ℝ) :
    projRhs r (x + y) = projRhs r x + projRhs r y := rfl
@[simp] theorem projRhs_sub {n m : ℕ} (r : Fin n) (x y : Fin n ⊕ Fin m → ℝ) :
    projRhs r (x - y) = projRhs r x - projRhs r y := rfl
@[simp] theorem projRhs_smul {n m : ℕ} (r : Fin n) (a : ℝ) (x : Fin n ⊕ Fin m → ℝ) :
    projRhs r (a • x) = a • projRhs r x := rfl

theorem projRhs_mono {n m : ℕ} (r : Fin n) {x y : Fin n ⊕ Fin m → ℝ} (h : x ≤ y) :
    projRhs r x ≤ projRhs r y := h (Sum.inl r)

theorem projRhs_mem_Icc {n m : ℕ} (r : Fin n) {x xLb xUb : Fin n ⊕ Fin m → ℝ}
    (hx : x ∈ Set.Icc xLb xUb) : projRhs r x ∈ Set.Icc (projRhs r xLb) (projRhs r xUb) :=
  ⟨projRhs_mono r hx.1, projRhs_mono r hx.2⟩

theorem continuous_projRhs {n m : ℕ} (r : Fin n) :
    Continuous (projRhs r : (Fin n ⊕ Fin m → ℝ) → ℝ) := continuous_apply (Sum.inl r)

/-- Combined projection onto both the argument coordinates `I` and right-hand-side coordinate
`r`. -/
def projAll {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) (x : Fin n ⊕ Fin m → ℝ) : (I → ℝ) × ℝ :=
  (projArgs I x, projRhs r x)

@[simp, grind =]
theorem projAll_apply {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) (x : Fin n ⊕ Fin m → ℝ) :
    projAll I r x = (projArgs I x, projRhs r x) := rfl

theorem projAll_zero {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) :
    projAll I r (0 : Fin n ⊕ Fin m → ℝ) = 0 := rfl
@[simp] theorem projAll_add {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) (x y : Fin n ⊕ Fin m → ℝ) :
    projAll I r (x + y) = projAll I r x + projAll I r y := rfl
@[simp] theorem projAll_sub {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) (x y : Fin n ⊕ Fin m → ℝ) :
    projAll I r (x - y) = projAll I r x - projAll I r y := rfl
@[simp] theorem projAll_smul {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) (a : ℝ)
    (x : Fin n ⊕ Fin m → ℝ) : projAll I r (a • x) = a • projAll I r x := rfl

theorem continuous_projAll {n m : ℕ} (I : Finset (Fin n)) (r : Fin n) :
    Continuous (projAll I r : (Fin n ⊕ Fin m → ℝ) → (I → ℝ) × ℝ) :=
  (continuous_projArgs I).prodMk (continuous_projRhs r)

/-! ### Seminorms, coordinatewise monotone norms, and Lipschitz continuity on boxes -/

/-- A seminorm `N` on `ι → ℝ` is definite (hence a norm) when `N v = 0` implies `v = 0`. -/
def IsDefiniteSeminorm {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) : Prop :=
  ∀ v : ι → ℝ, N v = 0 → v = 0

theorem isDefiniteSeminorm_def {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) :
    IsDefiniteSeminorm N = ∀ v : ι → ℝ, N v = 0 → v = 0 := rfl
@[simp, grind =] theorem isDefiniteSeminorm_iff {ι : Type*} {N : Seminorm ℝ (ι → ℝ)} :
    IsDefiniteSeminorm N ↔ ∀ v : ι → ℝ, N v = 0 → v = 0 := Iff.rfl

theorem IsDefiniteSeminorm.eq_zero_iff {ι : Type*} {N : Seminorm ℝ (ι → ℝ)}
    (hN : IsDefiniteSeminorm N) {v : ι → ℝ} : N v = 0 ↔ v = 0 := ⟨hN v, fun h ↦ by simp [h]⟩

theorem IsDefiniteSeminorm.pos_of_ne_zero {ι : Type*} {N : Seminorm ℝ (ι → ℝ)}
    (hN : IsDefiniteSeminorm N) {v : ι → ℝ} (hv : v ≠ 0) : 0 < N v :=
  lt_of_le_of_ne (apply_nonneg N v) fun h ↦ hv (hN v h.symm)

/-- A seminorm `N` on `ι → ℝ` is coordinatewise monotone (absolute/monotonic) if coordinatewise
domination in absolute value implies domination of seminorm values. -/
def IsMonotoneSeminorm {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) : Prop :=
  ∀ u v : ι → ℝ, (∀ ℓ : ι, |u ℓ| ≤ |v ℓ|) → N u ≤ N v

theorem isMonotoneSeminorm_def {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) :
    IsMonotoneSeminorm N = ∀ u v : ι → ℝ, (∀ ℓ : ι, |u ℓ| ≤ |v ℓ|) → N u ≤ N v := rfl
@[simp, grind =] theorem isMonotoneSeminorm_iff {ι : Type*} {N : Seminorm ℝ (ι → ℝ)} :
    IsMonotoneSeminorm N ↔ ∀ u v : ι → ℝ, (∀ ℓ : ι, |u ℓ| ≤ |v ℓ|) → N u ≤ N v := Iff.rfl

theorem IsMonotoneSeminorm.map_abs {ι : Type*} {N : Seminorm ℝ (ι → ℝ)}
    (hN : IsMonotoneSeminorm N) (v : ι → ℝ) : N (fun ℓ ↦ |v ℓ|) = N v :=
  le_antisymm (hN _ _ fun _ ↦ by simp) (hN _ _ fun _ ↦ by simp)

/-- The $\ell_\infty$ supremum norm on `ι → ℝ` packaged as a `Seminorm`. -/
noncomputable def supSeminorm (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) :=
  normSeminorm ℝ (ι → ℝ)

@[simp, grind =] theorem supSeminorm_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    supSeminorm ι v = ‖v‖ := rfl

theorem isDefiniteSeminorm_supSeminorm (ι : Type*) [Fintype ι] :
    IsDefiniteSeminorm (supSeminorm ι) := fun _ hv ↦ norm_eq_zero.mp hv

theorem isMonotoneSeminorm_supSeminorm (ι : Type*) [Fintype ι] :
    IsMonotoneSeminorm (supSeminorm ι) := by
  intro u v huv; change ‖u‖ ≤ ‖v‖
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun ℓ ↦ ?_
  simpa only [Real.norm_eq_abs] using (huv ℓ).trans (by simpa using norm_le_pi_norm v ℓ)

/-- The Euclidean $\ell_2$ norm on `ι → ℝ` packaged as a `Seminorm`. -/
noncomputable def euclideanSeminorm (ι : Type*) [Fintype ι] : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun v ↦ ‖WithLp.toLp 2 v‖)
    (fun x y ↦ by
      simpa only [WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    (fun a x ↦ by
      simpa only [WithLp.toLp_smul] using norm_smul a (WithLp.toLp 2 x))

@[simp, grind =] theorem euclideanSeminorm_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclideanSeminorm ι v = ‖WithLp.toLp 2 v‖ := rfl

theorem euclideanSeminorm_eq_sqrt {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclideanSeminorm ι v = √(∑ ℓ : ι, (v ℓ) ^ 2) := by
  rw [euclideanSeminorm_apply, PiLp.norm_eq_of_L2]; simp

theorem isDefiniteSeminorm_euclideanSeminorm (ι : Type*) [Fintype ι] :
    IsDefiniteSeminorm (euclideanSeminorm ι) :=
  fun _ hv ↦ (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hv)

theorem isMonotoneSeminorm_euclideanSeminorm (ι : Type*) [Fintype ι] :
    IsMonotoneSeminorm (euclideanSeminorm ι) := by
  intro u v huv; rw [euclideanSeminorm_eq_sqrt, euclideanSeminorm_eq_sqrt]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [← sq_abs (u ℓ), ← sq_abs (v ℓ)]
  exact pow_le_pow_left₀ (abs_nonneg (u ℓ)) (huv ℓ) 2

/-- The weighted $\ell_1$ seminorm $v \mapsto \sum_\ell |v_\ell| w_\ell$ on `ι → ℝ` for
nonnegative weights `w`. -/
def weightedL1Seminorm {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ ℓ : ι, 0 ≤ w ℓ) :
    Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun v ↦ ∑ ℓ : ι, |v ℓ| * w ℓ)
    (fun x y ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      calc |x ℓ + y ℓ| * w ℓ ≤ (|x ℓ| + |y ℓ|) * w ℓ :=
            mul_le_mul_of_nonneg_right (abs_add_le (x ℓ) (y ℓ)) (hw ℓ)
        _ = |x ℓ| * w ℓ + |y ℓ| * w ℓ := add_mul _ _ _)
    (fun a x ↦ by
      rw [Real.norm_eq_abs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change |a * x ℓ| * w ℓ = |a| * (|x ℓ| * w ℓ); rw [abs_mul, mul_assoc])

@[simp, grind =] theorem weightedL1Seminorm_apply {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ ℓ : ι, 0 ≤ w ℓ) (v : ι → ℝ) : weightedL1Seminorm w hw v = ∑ ℓ : ι, |v ℓ| * w ℓ := rfl

theorem isMonotoneSeminorm_weightedL1Seminorm {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ ℓ : ι, 0 ≤ w ℓ) : IsMonotoneSeminorm (weightedL1Seminorm w hw) :=
  fun _ _ huv ↦ Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (huv ℓ) (hw ℓ)

theorem isDefiniteSeminorm_weightedL1Seminorm {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ ℓ : ι, 0 ≤ w ℓ) (hw_pos : ∀ ℓ : ι, 0 < w ℓ) :
    IsDefiniteSeminorm (weightedL1Seminorm w hw) := by
  intro v hv
  rw [weightedL1Seminorm_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ mul_nonneg (abs_nonneg _) (hw ℓ))] at hv
  ext ℓ
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hv ℓ (Finset.mem_univ ℓ))).resolve_right (hw_pos ℓ).ne')

private theorem seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (g : ι → E) : N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)

/-- Every `ℝ`-seminorm on a finite coordinate space `ι → ℝ` is bounded above by the sum of its
values on standard basis vectors times the supremum norm. -/
theorem seminorm_le_sum_single_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Seminorm ℝ (ι → ℝ)) (v : ι → ℝ) :
    N v ≤ (∑ ℓ : ι, N (Pi.single ℓ 1)) * ‖v‖ := by
  have hv : v = ∑ ℓ : ι, v ℓ • Pi.single ℓ (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  calc N v = N (∑ ℓ : ι, v ℓ • Pi.single ℓ (1 : ℝ)) := by rw [← hv]
    _ ≤ ∑ ℓ : ι, N (v ℓ • Pi.single ℓ (1 : ℝ)) := seminorm_sum_le N Finset.univ _
    _ = ∑ ℓ : ι, ‖v ℓ‖ * N (Pi.single ℓ 1) :=
          Finset.sum_congr rfl fun ℓ _ ↦ map_smul_eq_mul N (v ℓ) _
    _ ≤ ∑ ℓ : ι, N (Pi.single ℓ 1) * ‖v‖ := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v ℓ) (apply_nonneg N _)
    _ = (∑ ℓ : ι, N (Pi.single ℓ 1)) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- Every `ℝ`-seminorm on a finite coordinate space `ι → ℝ` is continuous. -/
theorem continuous_seminorm_pi {ι : Type*} [Finite ι] (N : Seminorm ℝ (ι → ℝ)) :
    Continuous N := by
  classical
  have := Fintype.ofFinite ι
  have hC : 0 ≤ ∑ ℓ : ι, N (Pi.single ℓ 1) := Finset.sum_nonneg fun ℓ _ ↦ apply_nonneg N _
  have hLip : LipschitzWith (∑ ℓ : ι, N (Pi.single ℓ 1)).toNNReal N := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, dist_eq_norm]
    have h1 : |N u - N v| ≤ N (u - v) := by
      simpa only [Real.norm_eq_abs] using N.norm_sub_map_le_sub u v
    exact h1.trans (seminorm_le_sum_single_mul_norm N (u - v))
  exact hLip.continuous

/-- Lipschitz continuity of `f : (ι → ℝ) → ℝ` on `Set.Icc vLb vUb` with constant `L` with respect
to a seminorm `N`. -/
def IsLipschitzOnBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ Set.Icc vLb vUb, ∀ y ∈ Set.Icc vLb vUb, |f x - f y| ≤ L * N (x - y)

theorem isLipschitzOnBox_def {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) :
    IsLipschitzOnBox f N L vLb vUb =
      (0 ≤ L ∧ ∀ x ∈ Set.Icc vLb vUb, ∀ y ∈ Set.Icc vLb vUb, |f x - f y| ≤ L * N (x - y)) := rfl
@[simp, grind =] theorem isLipschitzOnBox_iff {ι : Type*} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {vLb vUb : ι → ℝ} :
    IsLipschitzOnBox f N L vLb vUb ↔
      0 ≤ L ∧ ∀ x ∈ Set.Icc vLb vUb, ∀ y ∈ Set.Icc vLb vUb, |f x - f y| ≤ L * N (x - y) :=
  Iff.rfl

theorem IsLipschitzOnBox.mono {ι : Type*} {f : (ι → ℝ) → ℝ} {N : Seminorm ℝ (ι → ℝ)} {L : ℝ}
    {vLb vUb wLb wUb : ι → ℝ} (h : IsLipschitzOnBox f N L vLb vUb)
    (hSub : Set.Icc wLb wUb ⊆ Set.Icc vLb vUb) : IsLipschitzOnBox f N L wLb wUb :=
  ⟨h.1, fun x hx y hy ↦ h.2 x (hSub hx) y (hSub hy)⟩

/-- Lipschitz continuity on `Set.Icc vLb vUb` with respect to a continuous seminorm implies
continuity on `Set.Icc vLb vUb`. -/
theorem IsLipschitzOnBox.continuousOn_of_continuous {ι : Type*} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {vLb vUb : ι → ℝ}
    (hLip : IsLipschitzOnBox f N L vLb vUb) (hCont : Continuous N) :
    ContinuousOn f (Set.Icc vLb vUb) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hZero : Filter.Tendsto (fun y : ι → ℝ ↦ L * N (y - x)) (nhdsWithin x (Set.Icc vLb vUb))
      (nhds 0) := by
    have hEq : L * N (x - x) = 0 := by simp
    rw [← hEq]
    exact ((continuous_const.mul (hCont.comp (continuous_id.sub continuous_const))).tendsto
      x).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hZero
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [Real.norm_eq_abs] using hLip.2 y hy x hx

/-- On a finite coordinate space `ι → ℝ`, Lipschitz continuity on a box with respect to any
seminorm implies continuity on that box. -/
theorem IsLipschitzOnBox.continuousOn {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {vLb vUb : ι → ℝ}
    (hLip : IsLipschitzOnBox f N L vLb vUb) : ContinuousOn f (Set.Icc vLb vUb) :=
  hLip.continuousOn_of_continuous (continuous_seminorm_pi N)

/-! ### MINLP problem data, exact problem, and $\varepsilon$-relaxation -/

/-- Pure data for a mixed-integer nonlinear program with linear objective, linear mixed-integer
constraints on `Fin n ⊕ Fin m → ℝ`, and `p` multivariate nonlinear equality constraints
`f_i(x_{I_i}) = x_{r_i}`. -/
@[ext]
structure MINLPData (n m q p : ℕ) where
  /-- Objective cost vector $c \in \mathbb{R}^{n+m}$. -/
  c : Fin n ⊕ Fin m → ℝ
  /-- Linear inequality constraint matrix $A \in \mathbb{R}^{q \times (n+m)}$. -/
  A : Matrix (Fin q) (Fin n ⊕ Fin m) ℝ
  /-- Linear inequality right-hand-side vector $b \in \mathbb{R}^q$. -/
  b : Fin q → ℝ
  /-- Finite lower variable bounds $\underline{x} \in \mathbb{R}^{n+m}$. -/
  xLb : Fin n ⊕ Fin m → ℝ
  /-- Finite upper variable bounds $\overline{x} \in \mathbb{R}^{n+m}$. -/
  xUb : Fin n ⊕ Fin m → ℝ
  /-- Argument variable index set $I_i \subseteq [n]$ for each nonlinearity $i$. -/
  argIndices : Fin p → Finset (Fin n)
  /-- Right-hand-side variable index $r_i \in [n]$ for each nonlinearity $i$. -/
  rhsIndex : Fin p → Fin n
  /-- Nonlinear function $f_i : \mathbb{R}^{I_i} \to \mathbb{R}$ for each $i$. -/
  nonlin : (i : Fin p) → (argIndices i → ℝ) → ℝ
  /-- Prescribed Lipschitz constant $L_i$ of $f_i$ for each $i$. -/
  lipConst : Fin p → ℝ

section MINLPDefinitions

variable {n m q p : ℕ}

/-- Standing well-formedness assumptions on a `MINLPData` instance and its argument seminorms:
ordered mixed-integer bounds, separation $r_i \notin I_i$, coordinatewise monotonicity of each
seminorm, and Lipschitz continuity of each $f_i$ on its bounding box. -/
def IsWellFormedMINLP (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) : Prop :=
  P.xLb ≤ P.xUb ∧ IsMixedInt P.xLb ∧ IsMixedInt P.xUb ∧
    (∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) ∧ (∀ i : Fin p, IsMonotoneSeminorm (N i)) ∧
    (∀ i : Fin p, IsLipschitzOnBox (P.nonlin i) (N i) (P.lipConst i)
      (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))

theorem isWellFormedMINLP_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) :
    IsWellFormedMINLP P N =
      (P.xLb ≤ P.xUb ∧ IsMixedInt P.xLb ∧ IsMixedInt P.xUb ∧
        (∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) ∧ (∀ i : Fin p, IsMonotoneSeminorm (N i)) ∧
        (∀ i : Fin p, IsLipschitzOnBox (P.nonlin i) (N i) (P.lipConst i)
          (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))) := rfl

@[simp, grind =]
theorem isWellFormedMINLP_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} :
    IsWellFormedMINLP P N ↔
      P.xLb ≤ P.xUb ∧ IsMixedInt P.xLb ∧ IsMixedInt P.xUb ∧
        (∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) ∧ (∀ i : Fin p, IsMonotoneSeminorm (N i)) ∧
        (∀ i : Fin p, IsLipschitzOnBox (P.nonlin i) (N i) (P.lipConst i)
          (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) := Iff.rfl

section WellFormedProj
variable {P : MINLPData n m q p} {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)}
theorem IsWellFormedMINLP.xLb_le_xUb (h : IsWellFormedMINLP P N) : P.xLb ≤ P.xUb := h.1
theorem IsWellFormedMINLP.isMixedInt_xLb (h : IsWellFormedMINLP P N) : IsMixedInt P.xLb := h.2.1
theorem IsWellFormedMINLP.isMixedInt_xUb (h : IsWellFormedMINLP P N) : IsMixedInt P.xUb := h.2.2.1
theorem IsWellFormedMINLP.rhsIndex_notMem (h : IsWellFormedMINLP P N) (i : Fin p) :
    P.rhsIndex i ∉ P.argIndices i := h.2.2.2.1 i
theorem IsWellFormedMINLP.monotoneSeminorm (h : IsWellFormedMINLP P N) (i : Fin p) :
    IsMonotoneSeminorm (N i) := h.2.2.2.2.1 i
theorem IsWellFormedMINLP.lipschitzOnBox (h : IsWellFormedMINLP P N) (i : Fin p) :
    IsLipschitzOnBox (P.nonlin i) (N i) (P.lipConst i)
      (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) := h.2.2.2.2.2 i
end WellFormedProj

/-- Satisfaction of the linear inequality, variable bound, and integrality constraints
$A x \ge b$, $\underline{x} \le x \le \overline{x}$, and
$x \in \mathbb{R}^n \times \mathbb{Z}^m$. -/
def IsLinMixedIntFeasible (P : MINLPData n m q p) (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  P.b ≤ P.A *ᵥ x ∧ P.xLb ≤ x ∧ x ≤ P.xUb ∧ IsMixedInt x

theorem isLinMixedIntFeasible_def (P : MINLPData n m q p) (x : Fin n ⊕ Fin m → ℝ) :
    IsLinMixedIntFeasible P x = (P.b ≤ P.A *ᵥ x ∧ P.xLb ≤ x ∧ x ≤ P.xUb ∧ IsMixedInt x) := rfl

@[simp, grind =]
theorem isLinMixedIntFeasible_iff {P : MINLPData n m q p} {x : Fin n ⊕ Fin m → ℝ} :
    IsLinMixedIntFeasible P x ↔ P.b ≤ P.A *ᵥ x ∧ P.xLb ≤ x ∧ x ≤ P.xUb ∧ IsMixedInt x := Iff.rfl

theorem IsLinMixedIntFeasible.mem_Icc {P : MINLPData n m q p} {x : Fin n ⊕ Fin m → ℝ}
    (hx : IsLinMixedIntFeasible P x) : x ∈ Set.Icc P.xLb P.xUb := ⟨hx.2.1, hx.2.2.1⟩

private theorem continuous_dotProduct_const {α : Type*} [Fintype α] (c : α → ℝ) :
    Continuous (fun x : α → ℝ ↦ dotProduct c x) := by
  classical
  suffices ∀ s : Finset α, Continuous (fun x : α → ℝ ↦ ∑ idx ∈ s, c idx * x idx) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : α → ℝ ↦ (0 : ℝ))
  | insert a t ha ih =>
    have hIns : (fun x : α → ℝ ↦ ∑ idx ∈ insert a t, c idx * x idx) =
        fun x : α → ℝ ↦ c a * x a + ∑ idx ∈ t, c idx * x idx := by
      ext x; exact Finset.sum_insert ha
    rw [hIns]
    exact Continuous.add (Continuous.mul continuous_const (continuous_apply a)) ih

private theorem continuous_mulVec_const {α : Type*} [Fintype α]
    (A : Matrix (Fin q) α ℝ) : Continuous (fun x : α → ℝ ↦ A *ᵥ x) :=
  continuous_pi fun row ↦ continuous_dotProduct_const (A row)

/-- The linear mixed-integer feasible set is compact because it is a closed subset of the bounded
hyperrectangle `Set.Icc P.xLb P.xUb`. -/
theorem isCompact_setOf_isLinMixedIntFeasible (P : MINLPData n m q p) :
    IsCompact {x : Fin n ⊕ Fin m → ℝ | IsLinMixedIntFeasible P x} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun _ hx ↦ hx.mem_Icc
  have hLin : IsClosed {x : Fin n ⊕ Fin m → ℝ | P.b ≤ P.A *ᵥ x} := by
    have hEq : {x : Fin n ⊕ Fin m → ℝ | P.b ≤ P.A *ᵥ x} =
        ⋂ row : Fin q, {x : Fin n ⊕ Fin m → ℝ | P.b row ≤ (P.A *ᵥ x) row} := by
      ext; simp [Pi.le_def]
    rw [hEq]
    exact isClosed_iInter fun row ↦
      isClosed_le continuous_const ((continuous_apply row).comp (continuous_mulVec_const P.A))
  have hEq : {x : Fin n ⊕ Fin m → ℝ | IsLinMixedIntFeasible P x} =
      {x | P.b ≤ P.A *ᵥ x} ∩ (Set.Icc P.xLb P.xUb ∩ {x | IsMixedInt x}) := by
    ext; simp [IsLinMixedIntFeasible, Set.mem_Icc, and_assoc]
  rw [hEq]
  exact hLin.inter (isClosed_Icc.inter isClosed_setOf_isMixedInt)

/-- Exact feasibility of `x` for the MINLP problem. -/
def IsFeasible (P : MINLPData n m q p) (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsLinMixedIntFeasible P x ∧
    ∀ i : Fin p, P.nonlin i (projArgs (P.argIndices i) x) = projRhs (P.rhsIndex i) x

theorem isFeasible_def (P : MINLPData n m q p) (x : Fin n ⊕ Fin m → ℝ) :
    IsFeasible P x = (IsLinMixedIntFeasible P x ∧
      ∀ i : Fin p, P.nonlin i (projArgs (P.argIndices i) x) = projRhs (P.rhsIndex i) x) := rfl
@[simp, grind =] theorem isFeasible_iff {P : MINLPData n m q p} {x : Fin n ⊕ Fin m → ℝ} :
    IsFeasible P x ↔ IsLinMixedIntFeasible P x ∧
      ∀ i : Fin p, P.nonlin i (projArgs (P.argIndices i) x) = projRhs (P.rhsIndex i) x := Iff.rfl

/-- Global optimality of `x` for the exact MINLP problem. -/
def IsGlobalOptimal (P : MINLPData n m q p) (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsFeasible P x ∧ ∀ y : Fin n ⊕ Fin m → ℝ, IsFeasible P y → dotProduct P.c x ≤ dotProduct P.c y

theorem isGlobalOptimal_def (P : MINLPData n m q p) (x : Fin n ⊕ Fin m → ℝ) :
    IsGlobalOptimal P x = (IsFeasible P x ∧
      ∀ y : Fin n ⊕ Fin m → ℝ, IsFeasible P y → dotProduct P.c x ≤ dotProduct P.c y) := rfl
@[simp, grind =] theorem isGlobalOptimal_iff {P : MINLPData n m q p} {x : Fin n ⊕ Fin m → ℝ} :
    IsGlobalOptimal P x ↔ IsFeasible P x ∧
      ∀ y : Fin n ⊕ Fin m → ℝ, IsFeasible P y → dotProduct P.c x ≤ dotProduct P.c y := Iff.rfl

/-- Approximate $\varepsilon$-feasibility of `x` for the MINLP problem, relaxing each nonlinear
constraint to $|f_i(x_{I_i}) - x_{r_i}| \le \varepsilon$. -/
def IsEpsFeasible (P : MINLPData n m q p) (ε : ℝ) (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsLinMixedIntFeasible P x ∧
    ∀ i : Fin p, |P.nonlin i (projArgs (P.argIndices i) x) - projRhs (P.rhsIndex i) x| ≤ ε

theorem isEpsFeasible_def (P : MINLPData n m q p) (ε : ℝ) (x : Fin n ⊕ Fin m → ℝ) :
    IsEpsFeasible P ε x = (IsLinMixedIntFeasible P x ∧
      ∀ i : Fin p, |P.nonlin i (projArgs (P.argIndices i) x) - projRhs (P.rhsIndex i) x| ≤ ε) := rfl
@[simp, grind =] theorem isEpsFeasible_iff {P : MINLPData n m q p} {ε : ℝ}
    {x : Fin n ⊕ Fin m → ℝ} : IsEpsFeasible P ε x ↔ IsLinMixedIntFeasible P x ∧
      ∀ i : Fin p, |P.nonlin i (projArgs (P.argIndices i) x) - projRhs (P.rhsIndex i) x| ≤ ε :=
  Iff.rfl

/-- Every exact feasible point of the MINLP problem is $\varepsilon$-feasible for any
$\varepsilon \ge 0$. -/
theorem IsFeasible.isEpsFeasible {P : MINLPData n m q p} {ε : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    (hx : IsFeasible P x) (hε : 0 ≤ ε) : IsEpsFeasible P ε x :=
  ⟨hx.1, fun i ↦ by simp [hx.2 i, hε]⟩

theorem IsEpsFeasible.mono {P : MINLPData n m q p} {ε₁ ε₂ : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    (hε : ε₁ ≤ ε₂) (hx : IsEpsFeasible P ε₁ x) : IsEpsFeasible P ε₂ x :=
  ⟨hx.1, fun i ↦ (hx.2 i).trans hε⟩

theorem isEpsFeasible_zero_iff {P : MINLPData n m q p} {x : Fin n ⊕ Fin m → ℝ} :
    IsEpsFeasible P 0 x ↔ IsFeasible P x := by simp [IsEpsFeasible, IsFeasible, sub_eq_zero]

/-- Approximate global optimality, defined as global optimality among all $\varepsilon$-feasible
points of the $\varepsilon$-relaxed problem. -/
def IsApproxGlobalOptimal (P : MINLPData n m q p) (ε : ℝ) (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsEpsFeasible P ε x ∧
    ∀ y : Fin n ⊕ Fin m → ℝ, IsEpsFeasible P ε y → dotProduct P.c x ≤ dotProduct P.c y

theorem isApproxGlobalOptimal_def (P : MINLPData n m q p) (ε : ℝ) (x : Fin n ⊕ Fin m → ℝ) :
    IsApproxGlobalOptimal P ε x = (IsEpsFeasible P ε x ∧
      ∀ y : Fin n ⊕ Fin m → ℝ, IsEpsFeasible P ε y → dotProduct P.c x ≤ dotProduct P.c y) := rfl
@[simp, grind =] theorem isApproxGlobalOptimal_iff {P : MINLPData n m q p} {ε : ℝ}
    {x : Fin n ⊕ Fin m → ℝ} : IsApproxGlobalOptimal P ε x ↔ IsEpsFeasible P ε x ∧
      ∀ y : Fin n ⊕ Fin m → ℝ, IsEpsFeasible P ε y → dotProduct P.c x ≤ dotProduct P.c y :=
  Iff.rfl

/-- Relaxed lower-bound optimality: `x` is $\varepsilon$-feasible and achieves an objective value
no larger than every exact feasible point of the original MINLP problem. -/
def IsRelaxedLowerOptimal (P : MINLPData n m q p) (ε : ℝ) (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsEpsFeasible P ε x ∧
    ∀ y : Fin n ⊕ Fin m → ℝ, IsFeasible P y → dotProduct P.c x ≤ dotProduct P.c y

theorem isRelaxedLowerOptimal_def (P : MINLPData n m q p) (ε : ℝ) (x : Fin n ⊕ Fin m → ℝ) :
    IsRelaxedLowerOptimal P ε x = (IsEpsFeasible P ε x ∧
      ∀ y : Fin n ⊕ Fin m → ℝ, IsFeasible P y → dotProduct P.c x ≤ dotProduct P.c y) := rfl
@[simp, grind =] theorem isRelaxedLowerOptimal_iff {P : MINLPData n m q p} {ε : ℝ}
    {x : Fin n ⊕ Fin m → ℝ} : IsRelaxedLowerOptimal P ε x ↔ IsEpsFeasible P ε x ∧
      ∀ y : Fin n ⊕ Fin m → ℝ, IsFeasible P y → dotProduct P.c x ≤ dotProduct P.c y := Iff.rfl

theorem IsApproxGlobalOptimal.isRelaxedLowerOptimal {P : MINLPData n m q p} {ε : ℝ}
    {x : Fin n ⊕ Fin m → ℝ} (hε : 0 ≤ ε) (hx : IsApproxGlobalOptimal P ε x) :
    IsRelaxedLowerOptimal P ε x := ⟨hx.1, fun y hy ↦ hx.2 y (hy.isEpsFeasible hε)⟩

end MINLPDefinitions

/-! ### Hyperrectangular boxes, centers, vertices, and seminorm maximization -/

/-- The midpoint $\frac{1}{2}(\underline{v} + \overline{v})$ of `Set.Icc vLb vUb`. -/
noncomputable def boxCenter {ι : Type*} (vLb vUb : ι → ℝ) : ι → ℝ := (2 : ℝ)⁻¹ • (vLb + vUb)

@[simp, grind =]
theorem boxCenter_apply {ι : Type*} (vLb vUb : ι → ℝ) (ℓ : ι) :
    boxCenter vLb vUb ℓ = (2 : ℝ)⁻¹ * (vLb ℓ + vUb ℓ) := rfl

theorem boxCenter_mem_Icc {ι : Type*} {vLb vUb : ι → ℝ} (h : vLb ≤ vUb) :
    boxCenter vLb vUb ∈ Set.Icc vLb vUb := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩ <;> simp only [boxCenter_apply] <;> have := h ℓ <;> linarith

theorem vUb_sub_boxCenter_eq {ι : Type*} (vLb vUb : ι → ℝ) :
    vUb - boxCenter vLb vUb = (2 : ℝ)⁻¹ • (vUb - vLb) := by
  ext ℓ; simp only [Pi.sub_apply, Pi.smul_apply, boxCenter_apply, smul_eq_mul]; ring

theorem boxCenter_sub_vLb_eq {ι : Type*} (vLb vUb : ι → ℝ) :
    boxCenter vLb vUb - vLb = (2 : ℝ)⁻¹ • (vUb - vLb) := by
  ext ℓ; simp only [Pi.sub_apply, Pi.smul_apply, boxCenter_apply, smul_eq_mul]; ring

theorem sub_boxCenter_abs_le {ι : Type*} {vLb vUb x : ι → ℝ} (hx : x ∈ Set.Icc vLb vUb) (ℓ : ι) :
    |x ℓ - boxCenter vLb vUb ℓ| ≤ (2 : ℝ)⁻¹ * (vUb ℓ - vLb ℓ) := by
  simp only [boxCenter_apply]
  have h1 := hx.1 ℓ; have h2 := hx.2 ℓ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Corner vertex of `Set.Icc vLb vUb` selected by a Boolean sign vector `σ : ι → Bool`. -/
def boxVertex {ι : Type*} (vLb vUb : ι → ℝ) (σ : ι → Bool) : ι → ℝ :=
  fun ℓ ↦ if σ ℓ then vUb ℓ else vLb ℓ

@[simp, grind =]
theorem boxVertex_apply {ι : Type*} (vLb vUb : ι → ℝ) (σ : ι → Bool) (ℓ : ι) :
    boxVertex vLb vUb σ ℓ = if σ ℓ then vUb ℓ else vLb ℓ := rfl

@[simp] theorem boxVertex_true {ι : Type*} (vLb vUb : ι → ℝ) :
    boxVertex vLb vUb (fun _ ↦ true) = vUb := rfl

@[simp] theorem boxVertex_false {ι : Type*} (vLb vUb : ι → ℝ) :
    boxVertex vLb vUb (fun _ ↦ false) = vLb := rfl

theorem boxVertex_mem_Icc {ι : Type*} {vLb vUb : ι → ℝ} (h : vLb ≤ vUb) (σ : ι → Bool) :
    boxVertex vLb vUb σ ∈ Set.Icc vLb vUb := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩ <;> simp only [boxVertex_apply] <;> split_ifs
  · exact h ℓ
  · exact le_rfl
  · exact le_rfl
  · exact h ℓ

private theorem update_mem_Icc_and_ends {ι : Type*} [DecidableEq ι] {vLb vUb x : ι → ℝ}
    (hx : x ∈ Set.Icc vLb vUb) {a : ι} {t : Finset ι}
    (hx_ends : ∀ ℓ ∉ insert a t, x ℓ = vLb ℓ ∨ x ℓ = vUb ℓ) {c : ℝ}
    (hc_mem : c ∈ Set.Icc (vLb a) (vUb a)) (hc_end : c = vLb a ∨ c = vUb a) :
    Function.update x a c ∈ Set.Icc vLb vUb ∧
      ∀ ℓ ∉ t, Function.update x a c ℓ = vLb ℓ ∨ Function.update x a c ℓ = vUb ℓ := by
  refine ⟨⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩, fun ℓ hℓt ↦ ?_⟩ <;> by_cases hℓ : ℓ = a
  · subst hℓ; simpa using hc_mem.1
  · simpa [hℓ] using hx.1 ℓ
  · subst hℓ; simpa using hc_mem.2
  · simpa [hℓ] using hx.2 ℓ
  · subst hℓ; simpa using hc_end
  · simpa [hℓ] using hx_ends ℓ (by simp [hℓ, hℓt])

private theorem exists_boxVertex_seminorm_ge_aux {ι : Type*}
    (N : Seminorm ℝ (ι → ℝ)) {vLb vUb : ι → ℝ} (h : vLb ≤ vUb) :
    ∀ (s : Finset ι) (x : ι → ℝ), x ∈ Set.Icc vLb vUb →
      (∀ ℓ ∉ s, x ℓ = vLb ℓ ∨ x ℓ = vUb ℓ) →
      ∃ σ : ι → Bool, N (x - boxCenter vLb vUb) ≤ N (boxVertex vLb vUb σ - boxCenter vLb vUb) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro x _ hx_ends
    refine ⟨fun ℓ ↦ decide (x ℓ = vUb ℓ), ?_⟩
    have hx_eq : x = boxVertex vLb vUb (fun ℓ ↦ decide (x ℓ = vUb ℓ)) := by
      ext ℓ; simp only [boxVertex_apply, decide_eq_true_eq]
      split_ifs with hUb
      · exact hUb
      · exact (hx_ends ℓ (Finset.notMem_empty ℓ)).resolve_right hUb
    rw [← hx_eq]
  | insert a t _ ih =>
    intro x hx hx_ends
    let x₀ := Function.update x a (vLb a)
    let x₁ := Function.update x a (vUb a)
    obtain ⟨hx₀_mem, hx₀_ends⟩ :=
      update_mem_Icc_and_ends hx hx_ends ⟨le_rfl, h a⟩ (Or.inl rfl)
    obtain ⟨hx₁_mem, hx₁_ends⟩ :=
      update_mem_Icc_and_ends hx hx_ends ⟨h a, le_rfl⟩ (Or.inr rfl)
    rcases eq_or_lt_of_le (h a) with _ | hLt
    · have hxa : x = x₀ := by
        ext ℓ; by_cases hℓ : ℓ = a
        · subst hℓ; have := hx.1 ℓ; have := hx.2 ℓ; simp only [x₀, Function.update_self]; linarith
        · simp [x₀, hℓ]
      exact hxa ▸ ih x₀ hx₀_mem hx₀_ends
    · let θ : ℝ := (x a - vLb a) / (vUb a - vLb a)
      have hden : 0 < vUb a - vLb a := sub_pos.mpr hLt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (hx.1 a)) hden.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr <|
        (div_le_one hden).mpr (sub_le_sub_right (hx.2 a) _)
      let m := boxCenter vLb vUb
      have hComb : x - m = (1 - θ) • (x₀ - m) + θ • (x₁ - m) := by
        ext ℓ; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hℓ : ℓ = a
        · subst hℓ; simp only [x₀, x₁, Function.update_self]
          have hmul : θ * (vUb ℓ - vLb ℓ) = x ℓ - vLb ℓ := div_mul_cancel₀ _ hden.ne'
          linarith
        · simp only [x₀, x₁, Function.update_of_ne hℓ]; ring
      have hBound : N (x - m) ≤ max (N (x₀ - m)) (N (x₁ - m)) := by
        calc N (x - m) ≤ N ((1 - θ) • (x₀ - m)) + N (θ • (x₁ - m)) := hComb ▸ map_add_le_add N _ _
          _ = (1 - θ) * N (x₀ - m) + θ * N (x₁ - m) := by
                rw [map_smul_eq_mul, map_smul_eq_mul,
                  Real.norm_of_nonneg hθ1, Real.norm_of_nonneg hθ0]
          _ ≤ (1 - θ) * max (N (x₀ - m)) (N (x₁ - m)) +
                θ * max (N (x₀ - m)) (N (x₁ - m)) :=
                add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1)
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
          _ = max (N (x₀ - m)) (N (x₁ - m)) := by ring
      rcases le_max_iff.mp hBound with h0 | h1
      · obtain ⟨σ, hσ⟩ := ih x₀ hx₀_mem hx₀_ends; exact ⟨σ, h0.trans hσ⟩
      · obtain ⟨σ, hσ⟩ := ih x₁ hx₁_mem hx₁_ends; exact ⟨σ, h1.trans hσ⟩

/-- For every `ℝ`-seminorm `N` on a finite coordinate space `ι → ℝ` (even non-monotonic!), the
distance `x ↦ N (x - boxCenter vLb vUb)` attains its maximum over `Set.Icc vLb vUb` at one of the
vertices `boxVertex vLb vUb σ`. -/
theorem exists_boxVertex_isMaxOn_seminorm_sub_boxCenter {ι : Type*} [Finite ι]
    (N : Seminorm ℝ (ι → ℝ)) {vLb vUb : ι → ℝ} (h : vLb ≤ vUb) :
    ∃ σ : ι → Bool, boxVertex vLb vUb σ ∈ Set.Icc vLb vUb ∧
      ∀ x ∈ Set.Icc vLb vUb,
        N (x - boxCenter vLb vUb) ≤ N (boxVertex vLb vUb σ - boxCenter vLb vUb) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨σMax, _, hσMax⟩ := Finset.exists_max_image Finset.univ
    (fun σ : ι → Bool ↦ N (boxVertex vLb vUb σ - boxCenter vLb vUb))
    ⟨fun _ ↦ true, Finset.mem_univ _⟩
  refine ⟨σMax, boxVertex_mem_Icc h σMax, fun x hx ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_boxVertex_seminorm_ge_aux N h Finset.univ x hx
    (fun ℓ hℓ ↦ False.elim (hℓ (Finset.mem_univ ℓ)))
  exact hσ.trans (hσMax σ (Finset.mem_univ σ))

/-- Under a coordinatewise monotone seminorm `N`, every point `x` in `Set.Icc vLb vUb` has
center-distance at most `N (vUb - boxCenter vLb vUb)`. -/
theorem seminorm_sub_boxCenter_le_vUb {ι : Type*} {N : Seminorm ℝ (ι → ℝ)}
    (hMono : IsMonotoneSeminorm N) {vLb vUb x : ι → ℝ} (hx : x ∈ Set.Icc vLb vUb) :
    N (x - boxCenter vLb vUb) ≤ N (vUb - boxCenter vLb vUb) := by
  refine hMono _ _ fun ℓ ↦ (sub_boxCenter_abs_le hx ℓ).trans ?_
  have hle : vLb ℓ ≤ vUb ℓ := (hx.1 ℓ).trans (hx.2 ℓ)
  have hEq : vUb ℓ - boxCenter vLb vUb ℓ = (2 : ℝ)⁻¹ * (vUb ℓ - vLb ℓ) := by
    simp only [boxCenter_apply]; ring
  simp only [Pi.sub_apply]
  rw [hEq, abs_of_nonneg (by linarith)]

/-- Under a coordinatewise monotone seminorm `N`, every point `x` in `Set.Icc vLb vUb` satisfies
`N (x - boxCenter vLb vUb) ≤ 2⁻¹ * N (vUb - vLb)`. -/
theorem seminorm_sub_boxCenter_le_half_width {ι : Type*} {N : Seminorm ℝ (ι → ℝ)}
    (hMono : IsMonotoneSeminorm N) {vLb vUb x : ι → ℝ} (hx : x ∈ Set.Icc vLb vUb) :
    N (x - boxCenter vLb vUb) ≤ (2 : ℝ)⁻¹ * N (vUb - vLb) := by
  calc N (x - boxCenter vLb vUb) ≤ N (vUb - boxCenter vLb vUb) :=
        seminorm_sub_boxCenter_le_vUb hMono hx
    _ = N ((2 : ℝ)⁻¹ • (vUb - vLb)) := by rw [vUb_sub_boxCenter_eq]
    _ = ‖(2 : ℝ)⁻¹‖ * N (vUb - vLb) := map_smul_eq_mul N _ _
    _ = (2 : ℝ)⁻¹ * N (vUb - vLb) := by norm_num

/-! ### Box graph relaxations, vertical width error bound, box covers, and graph inclusion -/

/-- Hyperrectangular graph-relaxation box over `Set.Icc vLb vUb` centered vertically at
`f (boxCenter vLb vUb)` with half-width `2⁻¹ * L * N (vUb - vLb)`. -/
def omegaBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ Set.Icc vLb vUb ∧
    f (boxCenter vLb vUb) - (2 : ℝ)⁻¹ * L * N (vUb - vLb) ≤ p.2 ∧
    p.2 ≤ f (boxCenter vLb vUb) + (2 : ℝ)⁻¹ * L * N (vUb - vLb)}

theorem omegaBox_def {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) :
    omegaBox f N L vLb vUb = {p | p.1 ∈ Set.Icc vLb vUb ∧
      f (boxCenter vLb vUb) - (2 : ℝ)⁻¹ * L * N (vUb - vLb) ≤ p.2 ∧
      p.2 ≤ f (boxCenter vLb vUb) + (2 : ℝ)⁻¹ * L * N (vUb - vLb)} := rfl
@[simp, grind =] theorem mem_omegaBox_iff {ι : Type*} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {vLb vUb : ι → ℝ} {p : (ι → ℝ) × ℝ} :
    p ∈ omegaBox f N L vLb vUb ↔ p.1 ∈ Set.Icc vLb vUb ∧
      f (boxCenter vLb vUb) - (2 : ℝ)⁻¹ * L * N (vUb - vLb) ≤ p.2 ∧
      p.2 ≤ f (boxCenter vLb vUb) + (2 : ℝ)⁻¹ * L * N (vUb - vLb) := Iff.rfl

theorem mem_omegaBox_iff_abs {ι : Type*} {f : (ι → ℝ) → ℝ} {N : Seminorm ℝ (ι → ℝ)} {L : ℝ}
    {vLb vUb : ι → ℝ} {xI : ι → ℝ} {xr : ℝ} :
    (xI, xr) ∈ omegaBox f N L vLb vUb ↔
      xI ∈ Set.Icc vLb vUb ∧ |f (boxCenter vLb vUb) - xr| ≤ (2 : ℝ)⁻¹ * L * N (vUb - vLb) := by
  rw [mem_omegaBox_iff, abs_le]
  exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩,
    fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩

theorem omegaBox_eq_prod_Icc {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) :
    omegaBox f N L vLb vUb = Set.Icc vLb vUb ×ˢ
      Set.Icc (f (boxCenter vLb vUb) - (2 : ℝ)⁻¹ * L * N (vUb - vLb))
        (f (boxCenter vLb vUb) + (2 : ℝ)⁻¹ * L * N (vUb - vLb)) := by
  ext ⟨xI, xr⟩; exact Iff.rfl

theorem isClosed_omegaBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) : IsClosed (omegaBox f N L vLb vUb) := by
  rw [omegaBox_eq_prod_Icc]; exact isClosed_Icc.prod isClosed_Icc
theorem isCompact_omegaBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) : IsCompact (omegaBox f N L vLb vUb) := by
  rw [omegaBox_eq_prod_Icc]; exact isCompact_Icc.prod isCompact_Icc

/-- Union of box graph relaxations over an indexed family of boxes `boxes : Fin J → _ × _`. -/
def omegaRegion {ι : Type*} {J : ℕ} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) : Set ((ι → ℝ) × ℝ) :=
  ⋃ j : Fin J, omegaBox f N L (boxes j).1 (boxes j).2

theorem omegaRegion_def {ι : Type*} {J : ℕ} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) :
    omegaRegion f N L boxes = ⋃ j : Fin J, omegaBox f N L (boxes j).1 (boxes j).2 := rfl
@[simp, grind =] theorem mem_omegaRegion_iff {ι : Type*} {J : ℕ} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {boxes : Fin J → (ι → ℝ) × (ι → ℝ)} {p : (ι → ℝ) × ℝ} :
    p ∈ omegaRegion f N L boxes ↔ ∃ j : Fin J, p ∈ omegaBox f N L (boxes j).1 (boxes j).2 :=
  Set.mem_iUnion

theorem isClosed_omegaRegion {ι : Type*} {J : ℕ} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ))
    (L : ℝ) (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) : IsClosed (omegaRegion f N L boxes) :=
  isClosed_iUnion_of_finite fun j ↦ isClosed_omegaBox f N L (boxes j).1 (boxes j).2
theorem isCompact_omegaRegion {ι : Type*} {J : ℕ} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ))
    (L : ℝ) (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) : IsCompact (omegaRegion f N L boxes) :=
  isCompact_iUnion fun j ↦ isCompact_omegaBox f N L (boxes j).1 (boxes j).2

/-- Vertical side length `L * N (vUb - vLb)` of `omegaBox f N L vLb vUb` along the
right-hand-side coordinate. -/
def boxRhsWidth {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) (L : ℝ) (vLb vUb : ι → ℝ) : ℝ :=
  L * N (vUb - vLb)

theorem boxRhsWidth_def {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) (L : ℝ) (vLb vUb : ι → ℝ) :
    boxRhsWidth N L vLb vUb = L * N (vUb - vLb) := rfl
@[simp, grind =] theorem boxRhsWidth_apply {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) (L : ℝ)
    (vLb vUb : ι → ℝ) : boxRhsWidth N L vLb vUb = L * N (vUb - vLb) := rfl
theorem boxRhsWidth_nonneg {ι : Type*} (N : Seminorm ℝ (ι → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (vLb vUb : ι → ℝ) : 0 ≤ boxRhsWidth N L vLb vUb := mul_nonneg hL (apply_nonneg N _)

/-- Fundamental vertical error bound: for any point `(xI, xr)` inside `omegaBox f N L vLb vUb` on a
sub-box of the Lipschitz domain under a coordinatewise monotone seminorm, `|f xI - xr|` is bounded
by `boxRhsWidth N L vLb vUb`. -/
theorem abs_sub_le_boxRhsWidth_of_mem_omegaBox {ι : Type*} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {xLb0 xUb0 vLb vUb : ι → ℝ} {xI : ι → ℝ} {xr : ℝ}
    (hMono : IsMonotoneSeminorm N) (hLip : IsLipschitzOnBox f N L xLb0 xUb0)
    (hSub : Set.Icc vLb vUb ⊆ Set.Icc xLb0 xUb0) (hMem : (xI, xr) ∈ omegaBox f N L vLb vUb) :
    |f xI - xr| ≤ boxRhsWidth N L vLb vUb := by
  rcases mem_omegaBox_iff_abs.mp hMem with ⟨hxI, hxr⟩
  have hm := boxCenter_mem_Icc fun ℓ ↦ (hxI.1 ℓ).trans (hxI.2 ℓ)
  have hfxm : |f xI - f (boxCenter vLb vUb)| ≤ (2 : ℝ)⁻¹ * L * N (vUb - vLb) := by
    calc |f xI - f (boxCenter vLb vUb)| ≤ L * N (xI - boxCenter vLb vUb) :=
          hLip.2 xI (hSub hxI) (boxCenter vLb vUb) (hSub hm)
      _ ≤ L * ((2 : ℝ)⁻¹ * N (vUb - vLb)) :=
          mul_le_mul_of_nonneg_left (seminorm_sub_boxCenter_le_half_width hMono hxI) hLip.1
      _ = (2 : ℝ)⁻¹ * L * N (vUb - vLb) := by ring
  calc |f xI - xr| = |(f xI - f (boxCenter vLb vUb)) + (f (boxCenter vLb vUb) - xr)| := by ring_nf
    _ ≤ |f xI - f (boxCenter vLb vUb)| + |f (boxCenter vLb vUb) - xr| := abs_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ * L * N (vUb - vLb) + (2 : ℝ)⁻¹ * L * N (vUb - vLb) := add_le_add hfxm hxr
    _ = boxRhsWidth N L vLb vUb := by simp only [boxRhsWidth_apply]; ring

/-- A finite family of well-formed sub-boxes with pairwise disjoint interiors whose union equals
`Set.Icc xLb0 xUb0`. -/
def IsBoxCover {ι : Type*} [TopologicalSpace (ι → ℝ)] {J : ℕ} (xLb0 xUb0 : ι → ℝ)
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) : Prop :=
  (∀ j : Fin J, (boxes j).1 ≤ (boxes j).2) ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (interior (Set.Icc (boxes j₁).1 (boxes j₁).2))
      (interior (Set.Icc (boxes j₂).1 (boxes j₂).2))) ∧
    (⋃ j : Fin J, Set.Icc (boxes j).1 (boxes j).2) = Set.Icc xLb0 xUb0

theorem isBoxCover_def {ι : Type*} [TopologicalSpace (ι → ℝ)] {J : ℕ} (xLb0 xUb0 : ι → ℝ)
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) :
    IsBoxCover xLb0 xUb0 boxes = ((∀ j : Fin J, (boxes j).1 ≤ (boxes j).2) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (interior (Set.Icc (boxes j₁).1 (boxes j₁).2))
        (interior (Set.Icc (boxes j₂).1 (boxes j₂).2))) ∧
      (⋃ j : Fin J, Set.Icc (boxes j).1 (boxes j).2) = Set.Icc xLb0 xUb0) := rfl
@[simp, grind =] theorem isBoxCover_iff {ι : Type*} [TopologicalSpace (ι → ℝ)] {J : ℕ}
    {xLb0 xUb0 : ι → ℝ} {boxes : Fin J → (ι → ℝ) × (ι → ℝ)} :
    IsBoxCover xLb0 xUb0 boxes ↔ (∀ j : Fin J, (boxes j).1 ≤ (boxes j).2) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (interior (Set.Icc (boxes j₁).1 (boxes j₁).2))
        (interior (Set.Icc (boxes j₂).1 (boxes j₂).2))) ∧
      (⋃ j : Fin J, Set.Icc (boxes j).1 (boxes j).2) = Set.Icc xLb0 xUb0 := Iff.rfl

theorem IsBoxCover.subset_Icc {ι : Type*} [TopologicalSpace (ι → ℝ)] {J : ℕ}
    {xLb0 xUb0 : ι → ℝ} {boxes : Fin J → (ι → ℝ) × (ι → ℝ)}
    (h : IsBoxCover xLb0 xUb0 boxes) (j : Fin J) :
    Set.Icc (boxes j).1 (boxes j).2 ⊆ Set.Icc xLb0 xUb0 :=
  h.2.2 ▸ Set.subset_iUnion (fun k ↦ Set.Icc (boxes k).1 (boxes k).2) j

/-- The singleton family consisting of the full bounding box forms a valid box cover. -/
theorem isBoxCover_singleton {ι : Type*} [TopologicalSpace (ι → ℝ)] {xLb0 xUb0 : ι → ℝ}
    (h : xLb0 ≤ xUb0) : IsBoxCover xLb0 xUb0 (fun _ : Fin 1 ↦ (xLb0, xUb0)) :=
  ⟨fun _ ↦ h, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), by ext; simp⟩

/-- Single-box graph inclusion: for a Lipschitz function `f` with respect to a coordinatewise
monotone seminorm `N`, `(x, f x) ∈ omegaBox f N L vLb vUb` for every `x ∈ Set.Icc vLb vUb` when
`Set.Icc vLb vUb ⊆ Set.Icc xLb0 xUb0`. -/
theorem mem_omegaBox_graph {ι : Type*} {f : (ι → ℝ) → ℝ} {N : Seminorm ℝ (ι → ℝ)} {L : ℝ}
    {xLb0 xUb0 vLb vUb x : ι → ℝ} (hMono : IsMonotoneSeminorm N)
    (hLip : IsLipschitzOnBox f N L xLb0 xUb0)
    (hSub : Set.Icc vLb vUb ⊆ Set.Icc xLb0 xUb0) (hx : x ∈ Set.Icc vLb vUb) :
    (x, f x) ∈ omegaBox f N L vLb vUb := by
  rw [mem_omegaBox_iff_abs]
  refine ⟨hx, ?_⟩
  have hm := boxCenter_mem_Icc fun ℓ ↦ (hx.1 ℓ).trans (hx.2 ℓ)
  calc |f (boxCenter vLb vUb) - f x| ≤ L * N (boxCenter vLb vUb - x) :=
        hLip.2 (boxCenter vLb vUb) (hSub hm) x (hSub hx)
    _ = L * N (x - boxCenter vLb vUb) := by rw [map_sub_rev]
    _ ≤ L * ((2 : ℝ)⁻¹ * N (vUb - vLb)) :=
        mul_le_mul_of_nonneg_left (seminorm_sub_boxCenter_le_half_width hMono hx) hLip.1
    _ = (2 : ℝ)⁻¹ * L * N (vUb - vLb) := by ring

/-- Graph inclusion over a union of boxes: under a coordinatewise monotone seminorm `N` and
Lipschitz continuity of `f` on `Set.Icc xLb0 xUb0`, the graph of `f` over `Set.Icc xLb0 xUb0` is
contained in `omegaRegion f N L boxes` whenever the boxes cover `Set.Icc xLb0 xUb0`. -/
theorem graph_subset_omegaRegion {ι : Type*} {J : ℕ} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {xLb0 xUb0 : ι → ℝ} {boxes : Fin J → (ι → ℝ) × (ι → ℝ)}
    (hMono : IsMonotoneSeminorm N) (hLip : IsLipschitzOnBox f N L xLb0 xUb0)
    (hUnion : (⋃ j : Fin J, Set.Icc (boxes j).1 (boxes j).2) = Set.Icc xLb0 xUb0)
    {x : ι → ℝ} (hx : x ∈ Set.Icc xLb0 xUb0) : (x, f x) ∈ omegaRegion f N L boxes := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hUnion.symm ▸ hx)
  have hSub : Set.Icc (boxes j).1 (boxes j).2 ⊆ Set.Icc xLb0 xUb0 :=
    hUnion ▸ Set.subset_iUnion (fun k ↦ Set.Icc (boxes k).1 (boxes k).2) j
  exact mem_omegaRegion_iff.mpr ⟨j, mem_omegaBox_graph hMono hLip hSub hj⟩

theorem IsBoxCover.graph_subset_omegaRegion {ι : Type*} [TopologicalSpace (ι → ℝ)] {J : ℕ}
    {f : (ι → ℝ) → ℝ} {N : Seminorm ℝ (ι → ℝ)} {L : ℝ} {xLb0 xUb0 : ι → ℝ}
    {boxes : Fin J → (ι → ℝ) × (ι → ℝ)} (hCover : IsBoxCover xLb0 xUb0 boxes)
    (hMono : IsMonotoneSeminorm N) (hLip : IsLipschitzOnBox f N L xLb0 xUb0)
    {x : ι → ℝ} (hx : x ∈ Set.Icc xLb0 xUb0) : (x, f x) ∈ omegaRegion f N L boxes :=
  Papers.arxiv_2208_06444.graph_subset_omegaRegion hMono hLip hCover.2.2 hx

/-! ### Non-monotonic norm counterexamples on `Fin 2 → ℝ` -/

/-- Genuine definite norm on `Fin 2 → ℝ` given by
`z ↦ |z 0 - z 1| + (1 / 10) * |z 0 + z 1|`, which is NOT coordinatewise monotone. -/
noncomputable def nonMonotoneNorm2D : Seminorm ℝ (Fin 2 → ℝ) :=
  Seminorm.of (fun z ↦ |z 0 - z 1| + (1 / 10 : ℝ) * |z 0 + z 1|)
    (fun x y ↦ by
      have h1 : |(x 0 + y 0) - (x 1 + y 1)| ≤ |x 0 - x 1| + |y 0 - y 1| := by
        simpa only [add_sub_add_comm] using abs_add_le (x 0 - x 1) (y 0 - y 1)
      have h2 : |(x 0 + y 0) + (x 1 + y 1)| ≤ |x 0 + x 1| + |y 0 + y 1| := by
        simpa only [add_add_add_comm] using abs_add_le (x 0 + x 1) (y 0 + y 1)
      simp only [Pi.add_apply]; linarith)
    (fun a x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [show a * x 0 - a * x 1 = a * (x 0 - x 1) by ring,
        show a * x 0 + a * x 1 = a * (x 0 + x 1) by ring, abs_mul, abs_mul]; ring)

@[simp, grind =]
theorem nonMonotoneNorm2D_apply (z : Fin 2 → ℝ) :
    nonMonotoneNorm2D z = |z 0 - z 1| + (1 / 10 : ℝ) * |z 0 + z 1| := rfl

theorem isDefiniteSeminorm_nonMonotoneNorm2D : IsDefiniteSeminorm nonMonotoneNorm2D := by
  intro z hz; rw [nonMonotoneNorm2D_apply] at hz
  have h1 := abs_nonneg (z 0 - z 1); have h2 := abs_nonneg (z 0 + z 1)
  have hd := abs_eq_zero.mp (by linarith : |z 0 - z 1| = 0)
  have hs := abs_eq_zero.mp (by linarith : |z 0 + z 1| = 0)
  ext i; fin_cases i <;> simp <;> linarith

theorem not_isMonotoneSeminorm_nonMonotoneNorm2D : ¬ IsMonotoneSeminorm nonMonotoneNorm2D := by
  intro hMono
  have hle := hMono ![1, -1] ![1, 1] (fun i ↦ by fin_cases i <;> norm_num)
  norm_num [nonMonotoneNorm2D_apply] at hle

theorem isLipschitzOnBox_nonMonotoneNorm2D (vLb vUb : Fin 2 → ℝ) :
    IsLipschitzOnBox nonMonotoneNorm2D nonMonotoneNorm2D 1 vLb vUb :=
  ⟨by norm_num, fun x _ y _ ↦ by
    simpa only [one_mul, Real.norm_eq_abs] using nonMonotoneNorm2D.norm_sub_map_le_sub x y⟩

/-- Counterexample showing that without `IsMonotoneSeminorm`, a `1`-Lipschitz function with
respect to a genuine definite norm on `Fin 2 → ℝ` can violate `(x, f x) ∈ omegaBox` at an
anti-diagonal corner of `Set.Icc (-1) 1`. -/
theorem erratum1_counterexample_graph_notMem_omegaBox :
    let x : Fin 2 → ℝ := ![1, -1]
    IsDefiniteSeminorm nonMonotoneNorm2D ∧
      IsLipschitzOnBox nonMonotoneNorm2D nonMonotoneNorm2D 1 (-1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ∧
      x ∈ Set.Icc (-1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ∧
      (x, nonMonotoneNorm2D x) ∉
        omegaBox nonMonotoneNorm2D nonMonotoneNorm2D 1 (-1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
  refine ⟨isDefiniteSeminorm_nonMonotoneNorm2D, isLipschitzOnBox_nonMonotoneNorm2D _ _,
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, fun hMem ↦ ?_⟩
  rw [mem_omegaBox_iff] at hMem
  have hCenter : boxCenter (-1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> norm_num [boxCenter_apply]
  have hDiff : (1 : Fin 2 → ℝ) - (-1 : Fin 2 → ℝ) = ![2, 2] := by
    ext i; fin_cases i <;> norm_num
  rw [hCenter, hDiff] at hMem
  norm_num [nonMonotoneNorm2D_apply] at hMem

/-- Counterexample showing that without `IsMonotoneSeminorm`, splitting the unit box
`Set.Icc (0 : Fin 2 → ℝ) 1` at an interior point inside the $\lambda$-shrunk sub-box
($\lambda = 1 / 4 \in (0, 1 / 2]$) strictly increases the `nonMonotoneNorm2D` diagonal width on a
child sub-box. -/
theorem erratum1_counterexample_child_box_expand :
    let lam : ℝ := 1 / 4
    let xTilde : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    lam ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      xTilde ∈ Set.Icc ((1 - lam) • (0 : Fin 2 → ℝ) + lam • (1 : Fin 2 → ℝ))
        (lam • (0 : Fin 2 → ℝ) + (1 - lam) • (1 : Fin 2 → ℝ)) ∧
      (1 - lam) * nonMonotoneNorm2D ((1 : Fin 2 → ℝ) - 0) <
        nonMonotoneNorm2D ((1 : Fin 2 → ℝ) - 0) ∧
      nonMonotoneNorm2D ((1 : Fin 2 → ℝ) - 0) < nonMonotoneNorm2D (xTilde - 0) :=
  ⟨by norm_num, ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
    by norm_num [nonMonotoneNorm2D_apply], by norm_num [nonMonotoneNorm2D_apply]⟩

/-! ### Master problem relaxation, compactness, and Big-$M$ MILP formulation -/

section MasterProblem

variable {n m q p : ℕ}

/-- Feasibility for the master problem relaxation given a box family `boxes i` for each
nonlinearity `i : Fin p`. -/
def IsMasterFeasible (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsLinMixedIntFeasible P x ∧ ∀ i : Fin p,
    projAll (P.argIndices i) (P.rhsIndex i) x ∈
      omegaRegion (P.nonlin i) (N i) (P.lipConst i) (boxes i)

/-- Global optimality of `x` for the master problem relaxation. -/
def IsMasterOptimal (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (x : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsMasterFeasible P N J boxes x ∧
    ∀ y : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N J boxes y → dotProduct P.c x ≤ dotProduct P.c y

/-- Feasibility of `(x, z)` for the Big-$M$ mixed-integer linear programming formulation of the
master problem, with binary box-selection variables `z : (i : Fin p) → Fin (J i) → ℝ`. -/
def IsMasterMIPFeasible (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (M : ℝ) (x : Fin n ⊕ Fin m → ℝ) (z : (i : Fin p) → Fin (J i) → ℝ) : Prop :=
  IsLinMixedIntFeasible P x ∧
    (∀ i j (ℓ : P.argIndices i),
      (boxes i j).1 ℓ - M * (1 - z i j) ≤ projArgs (P.argIndices i) x ℓ) ∧
    (∀ i j (ℓ : P.argIndices i),
      projArgs (P.argIndices i) x ℓ ≤ (boxes i j).2 ℓ + M * (1 - z i j)) ∧
    (∀ i j, projRhs (P.rhsIndex i) x ≤ P.nonlin i (boxCenter (boxes i j).1 (boxes i j).2) +
      (2 : ℝ)⁻¹ * P.lipConst i * N i ((boxes i j).2 - (boxes i j).1) + M * (1 - z i j)) ∧
    (∀ i j, P.nonlin i (boxCenter (boxes i j).1 (boxes i j).2) -
      (2 : ℝ)⁻¹ * P.lipConst i * N i ((boxes i j).2 - (boxes i j).1) - M * (1 - z i j) ≤
      projRhs (P.rhsIndex i) x) ∧
    (∀ i : Fin p, ∑ j : Fin (J i), z i j = 1) ∧ (∀ i j, z i j = 0 ∨ z i j = 1)

/-- Optimality of `(x, z)` for the Big-$M$ MILP formulation of the master problem. -/
def IsMasterMIPOptimal (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (M : ℝ) (x : Fin n ⊕ Fin m → ℝ) (z : (i : Fin p) → Fin (J i) → ℝ) : Prop :=
  IsMasterMIPFeasible P N J boxes M x z ∧ ∀ x' z',
    IsMasterMIPFeasible P N J boxes M x' z' → dotProduct P.c x ≤ dotProduct P.c x'

/-- Universal finite Big-$M$ constant computed solely from the finite variable bounds, initial
box-center function evaluations, and Lipschitz constants of `P`. -/
noncomputable def masterBigM (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) : ℝ :=
  ‖P.xLb‖ + ‖P.xUb‖ + ∑ i : Fin p,
    (|P.nonlin i (boxCenter (projArgs (P.argIndices i) P.xLb)
        (projArgs (P.argIndices i) P.xUb))| +
      (2 : ℝ)⁻¹ * |P.lipConst i| *
        N i (projArgs (P.argIndices i) P.xUb - projArgs (P.argIndices i) P.xLb))

theorem masterBigM_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) :
    masterBigM P N = ‖P.xLb‖ + ‖P.xUb‖ + ∑ i : Fin p,
      (|P.nonlin i (boxCenter (projArgs (P.argIndices i) P.xLb)
          (projArgs (P.argIndices i) P.xUb))| +
        (2 : ℝ)⁻¹ * |P.lipConst i| *
          N i (projArgs (P.argIndices i) P.xUb - projArgs (P.argIndices i) P.xLb)) := rfl

section ExplicitMasterVars
variable (P : MINLPData n m q p) (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ))
  (J : Fin p → ℕ)
  (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))

theorem isMasterFeasible_def (x : Fin n ⊕ Fin m → ℝ) :
    IsMasterFeasible P N J boxes x = (IsLinMixedIntFeasible P x ∧ ∀ i : Fin p,
      projAll (P.argIndices i) (P.rhsIndex i) x ∈
        omegaRegion (P.nonlin i) (N i) (P.lipConst i) (boxes i)) := rfl

theorem isMasterOptimal_def (x : Fin n ⊕ Fin m → ℝ) :
    IsMasterOptimal P N J boxes x = (IsMasterFeasible P N J boxes x ∧
      ∀ y, IsMasterFeasible P N J boxes y → dotProduct P.c x ≤ dotProduct P.c y) := rfl

theorem isMasterMIPFeasible_def (M : ℝ) (x : Fin n ⊕ Fin m → ℝ)
    (z : (i : Fin p) → Fin (J i) → ℝ) :
    IsMasterMIPFeasible P N J boxes M x z = (IsLinMixedIntFeasible P x ∧
      (∀ i j (ℓ : P.argIndices i),
        (boxes i j).1 ℓ - M * (1 - z i j) ≤ projArgs (P.argIndices i) x ℓ) ∧
      (∀ i j (ℓ : P.argIndices i),
        projArgs (P.argIndices i) x ℓ ≤ (boxes i j).2 ℓ + M * (1 - z i j)) ∧
      (∀ i j, projRhs (P.rhsIndex i) x ≤ P.nonlin i (boxCenter (boxes i j).1 (boxes i j).2) +
        (2 : ℝ)⁻¹ * P.lipConst i * N i ((boxes i j).2 - (boxes i j).1) + M * (1 - z i j)) ∧
      (∀ i j, P.nonlin i (boxCenter (boxes i j).1 (boxes i j).2) -
        (2 : ℝ)⁻¹ * P.lipConst i * N i ((boxes i j).2 - (boxes i j).1) - M * (1 - z i j) ≤
        projRhs (P.rhsIndex i) x) ∧
      (∀ i, ∑ j, z i j = 1) ∧ (∀ i j, z i j = 0 ∨ z i j = 1)) := rfl

theorem isMasterMIPOptimal_def (M : ℝ) (x : Fin n ⊕ Fin m → ℝ)
    (z : (i : Fin p) → Fin (J i) → ℝ) :
    IsMasterMIPOptimal P N J boxes M x z = (IsMasterMIPFeasible P N J boxes M x z ∧
      ∀ x' z', IsMasterMIPFeasible P N J boxes M x' z' → dotProduct P.c x ≤ dotProduct P.c x') :=
  rfl

/-- The feasible set of the master problem is compact. -/
theorem isCompact_setOf_isMasterFeasible :
    IsCompact {x : Fin n ⊕ Fin m → ℝ | IsMasterFeasible P N J boxes x} := by
  have hClosedOmega : IsClosed {x : Fin n ⊕ Fin m → ℝ | ∀ i : Fin p,
      projAll (P.argIndices i) (P.rhsIndex i) x ∈
        omegaRegion (P.nonlin i) (N i) (P.lipConst i) (boxes i)} := by
    have hEq : {x : Fin n ⊕ Fin m → ℝ | ∀ i : Fin p,
        projAll (P.argIndices i) (P.rhsIndex i) x ∈
          omegaRegion (P.nonlin i) (N i) (P.lipConst i) (boxes i)} =
        ⋂ i : Fin p, (projAll (P.argIndices i) (P.rhsIndex i)) ⁻¹'
          omegaRegion (P.nonlin i) (N i) (P.lipConst i) (boxes i) := by ext; simp
    rw [hEq]
    exact isClosed_iInter fun i ↦
      (isClosed_omegaRegion _ _ _ _).preimage (continuous_projAll (P.argIndices i) (P.rhsIndex i))
  exact (isCompact_setOf_isLinMixedIntFeasible P).inter_right hClosedOmega

/-- Whenever the master problem is feasible, it admits a globally optimal solution. -/
theorem exists_isMasterOptimal_of_nonempty
    (hNe : ∃ x : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N J boxes x) :
    ∃ xk : Fin n ⊕ Fin m → ℝ, IsMasterOptimal P N J boxes xk := by
  obtain ⟨xk, hxk, hMin⟩ :=
    (isCompact_setOf_isMasterFeasible P N J boxes).exists_isMinOn hNe
      (continuous_dotProduct_const P.c).continuousOn
  exact ⟨xk, hxk, fun _ hy ↦ hMin hy⟩
end ExplicitMasterVars

section MasterAPI

variable {P : MINLPData n m q p} {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)}
  {J : Fin p → ℕ}
  {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}

@[simp, grind =] theorem isMasterFeasible_iff {x : Fin n ⊕ Fin m → ℝ} :
    IsMasterFeasible P N J boxes x ↔ IsLinMixedIntFeasible P x ∧ ∀ i : Fin p,
      projAll (P.argIndices i) (P.rhsIndex i) x ∈
        omegaRegion (P.nonlin i) (N i) (P.lipConst i) (boxes i) := Iff.rfl

@[simp, grind =] theorem isMasterOptimal_iff {x : Fin n ⊕ Fin m → ℝ} :
    IsMasterOptimal P N J boxes x ↔ IsMasterFeasible P N J boxes x ∧
      ∀ y, IsMasterFeasible P N J boxes y → dotProduct P.c x ≤ dotProduct P.c y := Iff.rfl

@[simp, grind =] theorem isMasterMIPFeasible_iff {M : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    {z : (i : Fin p) → Fin (J i) → ℝ} :
    IsMasterMIPFeasible P N J boxes M x z ↔ IsLinMixedIntFeasible P x ∧
      (∀ i j (ℓ : P.argIndices i),
        (boxes i j).1 ℓ - M * (1 - z i j) ≤ projArgs (P.argIndices i) x ℓ) ∧
      (∀ i j (ℓ : P.argIndices i),
        projArgs (P.argIndices i) x ℓ ≤ (boxes i j).2 ℓ + M * (1 - z i j)) ∧
      (∀ i j, projRhs (P.rhsIndex i) x ≤ P.nonlin i (boxCenter (boxes i j).1 (boxes i j).2) +
        (2 : ℝ)⁻¹ * P.lipConst i * N i ((boxes i j).2 - (boxes i j).1) + M * (1 - z i j)) ∧
      (∀ i j, P.nonlin i (boxCenter (boxes i j).1 (boxes i j).2) -
        (2 : ℝ)⁻¹ * P.lipConst i * N i ((boxes i j).2 - (boxes i j).1) - M * (1 - z i j) ≤
        projRhs (P.rhsIndex i) x) ∧
      (∀ i, ∑ j, z i j = 1) ∧ (∀ i j, z i j = 0 ∨ z i j = 1) := Iff.rfl

@[simp, grind =] theorem isMasterMIPOptimal_iff {M : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    {z : (i : Fin p) → Fin (J i) → ℝ} :
    IsMasterMIPOptimal P N J boxes M x z ↔ IsMasterMIPFeasible P N J boxes M x z ∧
      ∀ x' z', IsMasterMIPFeasible P N J boxes M x' z' → dotProduct P.c x ≤ dotProduct P.c x' :=
  Iff.rfl

/-- Relaxation soundness: under `IsWellFormedMINLP` and box covers of each argument bounding box,
every feasible point of the exact MINLP problem is feasible for the master relaxation. -/
theorem IsFeasible.isMasterFeasible (hWF : IsWellFormedMINLP P N)
    (hUnion : ∀ i : Fin p, (⋃ j : Fin (J i), Set.Icc (boxes i j).1 (boxes i j).2) =
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))
    {x : Fin n ⊕ Fin m → ℝ} (hx : IsFeasible P x) : IsMasterFeasible P N J boxes x := by
  refine ⟨hx.1, fun i ↦ ?_⟩
  rw [projAll_apply, ← hx.2 i]
  exact graph_subset_omegaRegion (hWF.monotoneSeminorm i) (hWF.lipschitzOnBox i) (hUnion i)
    (projArgs_mem_Icc (P.argIndices i) hx.1.mem_Icc)

theorem IsFeasible.isMasterFeasible_of_isBoxCover (hWF : IsWellFormedMINLP P N)
    (hCover : ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) (boxes i))
    {x : Fin n ⊕ Fin m → ℝ} (hx : IsFeasible P x) : IsMasterFeasible P N J boxes x :=
  hx.isMasterFeasible hWF fun i ↦ (hCover i).2.2

/-- Master infeasibility under `IsWellFormedMINLP` and box covers implies MINLP infeasibility. -/
theorem not_exists_isFeasible_of_not_exists_isMasterFeasible (hWF : IsWellFormedMINLP P N)
    (hCover : ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) (boxes i))
    (hInfeas : ¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsMasterFeasible P N J boxes x) :
    ¬ ∃ x : Fin n ⊕ Fin m → ℝ, IsFeasible P x :=
  fun ⟨x, hx⟩ ↦ hInfeas ⟨x, hx.isMasterFeasible_of_isBoxCover hWF hCover⟩

/-- Any optimal solution of the master relaxation lower-bounds all exact MINLP feasible values. -/
theorem IsMasterOptimal.dotProduct_le_of_isFeasible {xk x : Fin n ⊕ Fin m → ℝ}
    (hOpt : IsMasterOptimal P N J boxes xk) (hWF : IsWellFormedMINLP P N)
    (hCover : ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) (boxes i))
    (hx : IsFeasible P x) : dotProduct P.c xk ≤ dotProduct P.c x :=
  hOpt.2 x (hx.isMasterFeasible_of_isBoxCover hWF hCover)

/-- When a master optimal solution satisfies the $\varepsilon$-residual bound on all
nonlinearities, it is relaxed-lower-optimal for the MINLP problem. -/
theorem IsMasterOptimal.isRelaxedLowerOptimal_of_residual_le {ε : ℝ} {xk : Fin n ⊕ Fin m → ℝ}
    (hOpt : IsMasterOptimal P N J boxes xk) (hWF : IsWellFormedMINLP P N)
    (hCover : ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) (boxes i))
    (hRes : ∀ i : Fin p,
      |P.nonlin i (projArgs (P.argIndices i) xk) - projRhs (P.rhsIndex i) xk| ≤ ε) :
    IsRelaxedLowerOptimal P ε xk :=
  ⟨⟨hOpt.1.1, hRes⟩, fun _ hy ↦ hOpt.dotProduct_le_of_isFeasible hWF hCover hy⟩

/-- When `z i j = 1`, the Big-$M$ constraints force `projAll` of `x` into `omegaBox` for `(i, j)`,
for every `M : ℝ`. -/
theorem IsMasterMIPFeasible.projAll_mem_omegaBox_of_eq_one {M : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    {z : (i : Fin p) → Fin (J i) → ℝ} (hMIP : IsMasterMIPFeasible P N J boxes M x z)
    {i : Fin p} {j : Fin (J i)} (hz : z i j = 1) :
    projAll (P.argIndices i) (P.rhsIndex i) x ∈
      omegaBox (P.nonlin i) (N i) (P.lipConst i) (boxes i j).1 (boxes i j).2 := by
  rcases hMIP with ⟨_, hLb, hUb, hRhsUb, hRhsLb, _, _⟩
  rw [mem_omegaBox_iff, projAll_apply]
  exact ⟨⟨fun ℓ ↦ by simpa [hz] using hLb i j ℓ, fun ℓ ↦ by simpa [hz] using hUb i j ℓ⟩,
    by simpa [hz] using hRhsLb i j, by simpa [hz] using hRhsUb i j⟩

/-- In any Big-$M$ feasible pair `(x, z)`, for every `i : Fin p` there is a unique `j` with
`z i j = 1`. -/
theorem IsMasterMIPFeasible.existsUnique_eq_one {M : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    {z : (i : Fin p) → Fin (J i) → ℝ} (hMIP : IsMasterMIPFeasible P N J boxes M x z) (i : Fin p) :
    ∃! j : Fin (J i), z i j = 1 := by
  have hSum := hMIP.2.2.2.2.2.1 i; have hBin := hMIP.2.2.2.2.2.2 i
  have hEx : ∃ j : Fin (J i), z i j = 1 := by
    by_contra hNone; push Not at hNone
    have hZero : ∀ j : Fin (J i), z i j = 0 := fun j ↦ (hBin j).resolve_right (hNone j)
    simp [hZero] at hSum
  obtain ⟨j₀, hj₀⟩ := hEx
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  by_contra hne
  have hNonneg : ∀ j : Fin (J i), 0 ≤ z i j := fun j ↦ by rcases hBin j with h | h <;> linarith
  have hPair : z i j₁ + z i j₀ ≤ ∑ j : Fin (J i), z i j :=
    (Finset.sum_pair hne).symm.le.trans (Finset.sum_le_univ_sum_of_nonneg hNonneg)
  linarith

/-- Soundness of the Big-$M$ MILP formulation: for EVERY `M : ℝ`, any `x` admitting a feasible
binary vector `z` for `IsMasterMIPFeasible` is feasible for the master problem. -/
theorem IsMasterMIPFeasible.isMasterFeasible {M : ℝ} {x : Fin n ⊕ Fin m → ℝ}
    {z : (i : Fin p) → Fin (J i) → ℝ} (hMIP : IsMasterMIPFeasible P N J boxes M x z) :
    IsMasterFeasible P N J boxes x := by
  refine ⟨hMIP.1, fun i ↦ ?_⟩
  obtain ⟨j, hj, _⟩ := hMIP.existsUnique_eq_one i
  exact mem_omegaRegion_iff.mpr ⟨j, hMIP.projAll_mem_omegaBox_of_eq_one hj⟩

private noncomputable def masterBigMTerm (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (i : Fin p) : ℝ :=
  |P.nonlin i (boxCenter (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))| +
    (2 : ℝ)⁻¹ * |P.lipConst i| *
      N i (projArgs (P.argIndices i) P.xUb - projArgs (P.argIndices i) P.xLb)

private theorem masterBigMTerm_nonneg (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (i : Fin p) :
    0 ≤ masterBigMTerm P N i :=
  add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (apply_nonneg (N i) _))

theorem masterBigM_nonneg (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) : 0 ≤ masterBigM P N :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ masterBigMTerm_nonneg P N i)

private theorem coord_le_norm_of_mem_Icc {α : Type*} [Fintype α] {xLb xUb : α → ℝ}
    (idx : α) {y : ℝ} (hLb : xLb idx ≤ y) (hUb : y ≤ xUb idx) :
    -‖xLb‖ ≤ y ∧ y ≤ ‖xUb‖ := by
  have ha1 : |xLb idx| ≤ ‖xLb‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm xLb idx
  have ha2 : |xUb idx| ≤ ‖xUb‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm xUb idx
  exact ⟨((neg_le_neg ha1).trans (neg_abs_le (xLb idx))).trans hLb,
    hUb.trans ((le_abs_self (xUb idx)).trans ha2)⟩

private theorem abs_rhs_sub_center_le_masterBigM (hWF : IsWellFormedMINLP P N)
    {x : Fin n ⊕ Fin m → ℝ} (hx : x ∈ Set.Icc P.xLb P.xUb) (i : Fin p)
    {vLb vUb : P.argIndices i → ℝ} (hvLe : vLb ≤ vUb)
    (hvSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    |projRhs (P.rhsIndex i) x - P.nonlin i (boxCenter vLb vUb)| ≤ masterBigM P N := by
  let m_ij := boxCenter vLb vUb
  let m0 := boxCenter (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)
  have hm_ij := hvSub (boxCenter_mem_Icc hvLe)
  have hm0 := boxCenter_mem_Icc (projArgs_mono (P.argIndices i) hWF.xLb_le_xUb)
  have hLip := hWF.lipschitzOnBox i
  have hDiff : |P.nonlin i m_ij - P.nonlin i m0| ≤
      (2 : ℝ)⁻¹ * |P.lipConst i| *
        N i (projArgs (P.argIndices i) P.xUb - projArgs (P.argIndices i) P.xLb) := by
    calc |P.nonlin i m_ij - P.nonlin i m0| ≤ P.lipConst i * N i (m_ij - m0) :=
          hLip.2 m_ij hm_ij m0 hm0
      _ ≤ P.lipConst i * ((2 : ℝ)⁻¹ *
            N i (projArgs (P.argIndices i) P.xUb - projArgs (P.argIndices i) P.xLb)) :=
          mul_le_mul_of_nonneg_left
            (seminorm_sub_boxCenter_le_half_width (hWF.monotoneSeminorm i) hm_ij) hLip.1
      _ = (2 : ℝ)⁻¹ * |P.lipConst i| *
            N i (projArgs (P.argIndices i) P.xUb - projArgs (P.argIndices i) P.xLb) := by
          rw [abs_of_nonneg hLip.1]; ring
  have hfm : |P.nonlin i m_ij| ≤ masterBigMTerm P N i := by
    calc |P.nonlin i m_ij| = |P.nonlin i m0 + (P.nonlin i m_ij - P.nonlin i m0)| := by ring_nf
      _ ≤ |P.nonlin i m0| + |P.nonlin i m_ij - P.nonlin i m0| := abs_add_le _ _
      _ ≤ masterBigMTerm P N i := add_le_add le_rfl hDiff
  have hSum : masterBigMTerm P N i ≤ ∑ i' : Fin p, masterBigMTerm P N i' :=
    Finset.single_le_sum (f := masterBigMTerm P N) (fun i' _ ↦ masterBigMTerm_nonneg P N i')
      (Finset.mem_univ i)
  have hxr := coord_le_norm_of_mem_Icc (Sum.inl (P.rhsIndex i))
    (hx.1 (Sum.inl (P.rhsIndex i))) (hx.2 (Sum.inl (P.rhsIndex i)))
  have hxrAbs : |projRhs (P.rhsIndex i) x| ≤ ‖P.xLb‖ + ‖P.xUb‖ := by
    have := norm_nonneg P.xLb; have := norm_nonneg P.xUb
    simp only [projRhs_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hEq : masterBigM P N = ‖P.xLb‖ + ‖P.xUb‖ + ∑ i' : Fin p, masterBigMTerm P N i' := rfl
  exact (abs_sub _ _).trans ((add_le_add hxrAbs (hfm.trans hSum)).trans_eq hEq.symm)

/-- Exact Big-$M$ MILP equivalence: whenever `masterBigM P N ≤ M`, `IsWellFormedMINLP P N` holds,
and every box `(boxes i j)` is a nonempty sub-box of the argument bounding box, a point `x` is
master-feasible if and only if there exists a binary vector `z` such that `(x, z)` is Big-$M$
MILP-feasible. -/
theorem isMasterFeasible_iff_exists_isMasterMIPFeasible {M : ℝ} (hWF : IsWellFormedMINLP P N)
    (hBoxesLe : ∀ (i : Fin p) (j : Fin (J i)), (boxes i j).1 ≤ (boxes i j).2)
    (hBoxesSub : ∀ (i : Fin p) (j : Fin (J i)), Set.Icc (boxes i j).1 (boxes i j).2 ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))
    (hM : masterBigM P N ≤ M) (x : Fin n ⊕ Fin m → ℝ) :
    IsMasterFeasible P N J boxes x ↔
      ∃ z : (i : Fin p) → Fin (J i) → ℝ, IsMasterMIPFeasible P N J boxes M x z := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hz⟩ ↦ hz.isMasterFeasible⟩
  have hPick : ∀ i : Fin p, ∃ j : Fin (J i), projAll (P.argIndices i) (P.rhsIndex i) x ∈
      omegaBox (P.nonlin i) (N i) (P.lipConst i) (boxes i j).1 (boxes i j).2 :=
    fun i ↦ mem_omegaRegion_iff.mp (hx.2 i)
  let jSel : (i : Fin p) → Fin (J i) := fun i ↦ Classical.choose (hPick i)
  have hjSel : ∀ i : Fin p, projAll (P.argIndices i) (P.rhsIndex i) x ∈
      omegaBox (P.nonlin i) (N i) (P.lipConst i) (boxes i (jSel i)).1 (boxes i (jSel i)).2 :=
    fun i ↦ Classical.choose_spec (hPick i)
  let z : (i : Fin p) → Fin (J i) → ℝ := fun i j ↦ if j = jSel i then 1 else 0
  have hNormLeM : ‖P.xLb‖ + ‖P.xUb‖ ≤ M := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ masterBigMTerm_nonneg P N i
    have hEq : masterBigM P N = ‖P.xLb‖ + ‖P.xUb‖ + ∑ i : Fin p, masterBigMTerm P N i := rfl
    linarith
  refine ⟨z, hx.1, ?_, ?_, ?_, ?_, fun i ↦ by simp [z], fun i j ↦ ?_⟩
  · intro i j ℓ; by_cases hj : j = jSel i
    · subst hj; simpa [z] using (mem_omegaBox_iff.mp (hjSel i)).1.1 ℓ
    · have hvBox := hBoxesSub i j ⟨le_rfl, hBoxesLe i j⟩
      have := coord_le_norm_of_mem_Icc (Sum.inl ℓ.1) (hvBox.1 ℓ) (hvBox.2 ℓ)
      have := coord_le_norm_of_mem_Icc (Sum.inl ℓ.1)
        (hx.1.2.1 (Sum.inl ℓ.1)) (hx.1.2.2.1 (Sum.inl ℓ.1))
      simp only [z, hj, ↓reduceIte, sub_zero, mul_one, projArgs_apply]; linarith
  · intro i j ℓ; by_cases hj : j = jSel i
    · subst hj; simpa [z] using (mem_omegaBox_iff.mp (hjSel i)).1.2 ℓ
    · have hvBox := hBoxesSub i j ⟨hBoxesLe i j, le_rfl⟩
      have := coord_le_norm_of_mem_Icc (Sum.inl ℓ.1) (hvBox.1 ℓ) (hvBox.2 ℓ)
      have := coord_le_norm_of_mem_Icc (Sum.inl ℓ.1)
        (hx.1.2.1 (Sum.inl ℓ.1)) (hx.1.2.2.1 (Sum.inl ℓ.1))
      simp only [z, hj, ↓reduceIte, sub_zero, mul_one, projArgs_apply]; linarith
  · intro i j; by_cases hj : j = jSel i
    · subst hj; simpa [z] using (mem_omegaBox_iff.mp (hjSel i)).2.2
    · simp only [z, hj, ↓reduceIte, sub_zero, mul_one]
      have hAbs := (abs_rhs_sub_center_le_masterBigM hWF hx.1.mem_Icc i
        (hBoxesLe i j) (hBoxesSub i j)).trans hM
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (hWF.lipschitzOnBox i).1)
        (apply_nonneg (N i) ((boxes i j).2 - (boxes i j).1))
      have := (abs_le.mp hAbs).2; linarith
  · intro i j; by_cases hj : j = jSel i
    · subst hj; simpa [z] using (mem_omegaBox_iff.mp (hjSel i)).2.1
    · simp only [z, hj, ↓reduceIte, sub_zero, mul_one]
      have hAbs := (abs_rhs_sub_center_le_masterBigM hWF hx.1.mem_Icc i
        (hBoxesLe i j) (hBoxesSub i j)).trans hM
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (hWF.lipschitzOnBox i).1)
        (apply_nonneg (N i) ((boxes i j).2 - (boxes i j).1))
      have := (abs_le.mp hAbs).1; linarith
  · by_cases hj : j = jSel i
    · exact Or.inr (by simp [z, hj])
    · exact Or.inl (by simp [z, hj])

/-- Convenience specialization of `isMasterFeasible_iff_exists_isMasterMIPFeasible` when each
`boxes i` is a valid box cover of `[xLb_{I_i}, xUb_{I_i}]`. -/
theorem isMasterFeasible_iff_exists_isMasterMIPFeasible_of_isBoxCover {M : ℝ}
    (hWF : IsWellFormedMINLP P N)
    (hCover : ∀ i : Fin p,
      IsBoxCover (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) (boxes i))
    (hM : masterBigM P N ≤ M) (x : Fin n ⊕ Fin m → ℝ) :
    IsMasterFeasible P N J boxes x ↔
      ∃ z : (i : Fin p) → Fin (J i) → ℝ, IsMasterMIPFeasible P N J boxes M x z :=
  isMasterFeasible_iff_exists_isMasterMIPFeasible hWF
    (fun i j ↦ (hCover i).1 j) (fun i j ↦ (hCover i).subset_Icc j) hM x

/-- Equivalence of `x`-minimizers between the master problem and its Big-$M$ MILP formulation
whenever `masterBigM P N ≤ M`. -/
theorem isMasterOptimal_iff_exists_isMasterMIPOptimal {M : ℝ} (hWF : IsWellFormedMINLP P N)
    (hBoxesLe : ∀ (i : Fin p) (j : Fin (J i)), (boxes i j).1 ≤ (boxes i j).2)
    (hBoxesSub : ∀ (i : Fin p) (j : Fin (J i)), Set.Icc (boxes i j).1 (boxes i j).2 ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb))
    (hM : masterBigM P N ≤ M) (x : Fin n ⊕ Fin m → ℝ) :
    IsMasterOptimal P N J boxes x ↔
      ∃ z : (i : Fin p) → Fin (J i) → ℝ, IsMasterMIPOptimal P N J boxes M x z := by
  constructor
  · rintro ⟨hx, hOpt⟩
    obtain ⟨z, hz⟩ :=
      (isMasterFeasible_iff_exists_isMasterMIPFeasible hWF hBoxesLe hBoxesSub hM x).mp hx
    exact ⟨z, hz, fun x' _ hz' ↦ hOpt x' hz'.isMasterFeasible⟩
  · rintro ⟨_, hz, hOpt⟩
    refine ⟨hz.isMasterFeasible, fun y hy ↦ ?_⟩
    obtain ⟨zy, hzy⟩ :=
      (isMasterFeasible_iff_exists_isMasterMIPFeasible hWF hBoxesLe hBoxesSub hM y).mp hy
    exact hOpt y zy hzy

end MasterAPI

end MasterProblem

/-! ### Non-degenerate multivariate mixed-integer benchmark witness -/

/-- Concrete multivariate mixed-integer MINLP (`n = 3`, `m = 1`, `q = 1`, `p = 1`) with bilinear
nonlinearity $f_0(x_0, x_1) = x_0 x_1$ on $[0, 1]^2$, right-hand-side variable $x_2 \in [0, 2]$,
and binary integer variable $z_0 \in \{0, 1\}$. -/
def benchmarkMINLP : MINLPData 3 1 1 1 where
  c := Sum.elim ![1, 1, 1] ![1]
  A := Matrix.of fun _ _ ↦ 1
  b := ![2]
  xLb := Sum.elim ![0, 0, 0] (fun _ ↦ ((0 : ℤ) : ℝ))
  xUb := Sum.elim ![1, 1, 2] (fun _ ↦ ((1 : ℤ) : ℝ))
  argIndices := fun _ ↦ {0, 1}
  rhsIndex := fun _ ↦ 2
  nonlin := fun _ u ↦ u ⟨0, by simp⟩ * u ⟨1, by simp⟩
  lipConst := fun _ ↦ 2

/-- Joint satisfiability witness verifying that `benchmarkMINLP` satisfies `IsWellFormedMINLP`,
admits a valid box cover, is feasible, and induces inhabited master optimal and Big-$M$ MILP
optimal solutions. -/
theorem benchmarkMINLP_joint_nonvacuous :
    let P := benchmarkMINLP
    let N : (i : Fin 1) → Seminorm ℝ (P.argIndices i → ℝ) := fun i ↦ supSeminorm (P.argIndices i)
    let boxes : (i : Fin 1) → Fin 1 → (P.argIndices i → ℝ) × (P.argIndices i → ℝ) :=
      fun i _ ↦ (projArgs (P.argIndices i) P.xLb, projArgs (P.argIndices i) P.xUb)
    IsWellFormedMINLP P N ∧
      (∀ i, IsBoxCover (projArgs (P.argIndices i) P.xLb)
        (projArgs (P.argIndices i) P.xUb) (boxes i)) ∧
      (∃ x, IsFeasible P x) ∧ (∃ xk, IsMasterOptimal P N (fun _ ↦ 1) boxes xk) ∧
      (∃ xk z, IsMasterMIPOptimal P N (fun _ ↦ 1) boxes (masterBigM P N) xk z) := by
  intro P N boxes
  have hWF : IsWellFormedMINLP P N := by
    refine ⟨?_, isMixedInt_sumElim_intCast _ _, isMixedInt_sumElim_intCast _ _,
      fun i ↦ by fin_cases i; decide, fun _ ↦ isMonotoneSeminorm_supSeminorm _, fun i ↦ ?_⟩
    · rintro (j | k); · fin_cases j <;> norm_num [P, benchmarkMINLP]
      · fin_cases k; norm_num [P, benchmarkMINLP]
    · fin_cases i
      refine ⟨by norm_num [P, benchmarkMINLP], fun u hu v hv ↦ ?_⟩
      let ℓ0 : P.argIndices 0 := ⟨0, by simp [P, benchmarkMINLP]⟩
      let ℓ1 : P.argIndices 0 := ⟨1, by simp [P, benchmarkMINLP]⟩
      have hu1_0 : 0 ≤ u ℓ1 := by simpa [P, benchmarkMINLP, ℓ1] using hu.1 ℓ1
      have hu1_1 : u ℓ1 ≤ 1 := by simpa [P, benchmarkMINLP, ℓ1] using hu.2 ℓ1
      have hv0_0 : 0 ≤ v ℓ0 := by simpa [P, benchmarkMINLP, ℓ0] using hv.1 ℓ0
      have hv0_1 : v ℓ0 ≤ 1 := by simpa [P, benchmarkMINLP, ℓ0] using hv.2 ℓ0
      have hu1 : |u ℓ1| ≤ 1 := abs_le.mpr ⟨by linarith, hu1_1⟩
      have hv0 : |v ℓ0| ≤ 1 := abs_le.mpr ⟨by linarith, hv0_1⟩
      have hd0 : |u ℓ0 - v ℓ0| ≤ ‖u - v‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - v) ℓ0
      have hd1 : |u ℓ1 - v ℓ1| ≤ ‖u - v‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - v) ℓ1
      change |u ℓ0 * u ℓ1 - v ℓ0 * v ℓ1| ≤ 2 * ‖u - v‖
      calc |u ℓ0 * u ℓ1 - v ℓ0 * v ℓ1|
          = |(u ℓ0 - v ℓ0) * u ℓ1 + v ℓ0 * (u ℓ1 - v ℓ1)| := by ring_nf
        _ ≤ |u ℓ0 - v ℓ0| * |u ℓ1| + |v ℓ0| * |u ℓ1 - v ℓ1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖u - v‖ * 1 + 1 * ‖u - v‖ :=
            add_le_add (mul_le_mul hd0 hu1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hv0 hd1 (abs_nonneg _) zero_le_one)
        _ = 2 * ‖u - v‖ := by ring
  have hCover : ∀ i, IsBoxCover (projArgs (P.argIndices i) P.xLb)
      (projArgs (P.argIndices i) P.xUb) (boxes i) :=
    fun i ↦ isBoxCover_singleton (projArgs_mono (P.argIndices i) hWF.xLb_le_xUb)
  let xStar : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![1, 1, 1] (fun _ ↦ ((1 : ℤ) : ℝ))
  have hxFeas : IsFeasible P xStar := by
    refine ⟨⟨fun r ↦ ?_, ?_, ?_, isMixedInt_sumElim_intCast _ _⟩, fun i ↦ ?_⟩
    · fin_cases r; simp [P, benchmarkMINLP, xStar, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · rintro (j | k); · fin_cases j <;> norm_num [P, benchmarkMINLP, xStar]
      · fin_cases k; norm_num [P, benchmarkMINLP, xStar]
    · rintro (j | k); · fin_cases j <;> norm_num [P, benchmarkMINLP, xStar]
      · fin_cases k; norm_num [P, benchmarkMINLP, xStar]
    · fin_cases i; simp [P, benchmarkMINLP, xStar, projArgs, projRhs]
  obtain ⟨xk, hxk⟩ := exists_isMasterOptimal_of_nonempty P N (fun _ ↦ 1) boxes
    ⟨xStar, hxFeas.isMasterFeasible_of_isBoxCover hWF hCover⟩
  obtain ⟨zk, hzk⟩ := (isMasterOptimal_iff_exists_isMasterMIPOptimal hWF
    (fun i j ↦ (hCover i).1 j) (fun i j ↦ (hCover i).subset_Icc j) le_rfl xk).mp hxk
  exact ⟨hWF, hCover, ⟨xStar, hxFeas⟩, ⟨xk, hxk⟩, ⟨xk, zk, hzk⟩⟩

end Papers.arxiv_2208_06444
