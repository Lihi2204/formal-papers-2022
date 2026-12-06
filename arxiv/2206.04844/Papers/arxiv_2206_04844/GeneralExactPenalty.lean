module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import Papers.arxiv_2206_04844.MultiAffine
import Papers.arxiv_2206_04844.PolyhedralProducts

/-!
# General Multi-Affine Exact $\ell_1$ Penalty Theory

This module develops the general multi-block partial exact $\ell_1$ penalty theory over arbitrary
finite products `productSet P` of polyhedra in finite-dimensional real normed spaces, supporting
the formalization of Hu--Liu (`arXiv:2206.04844`), *The Exactness of the $\ell_1$ Penalty Function
for a Class of Mathematical Programs with Generalized Complementarity Constraints*:

1. **Problem sets and penalty objectives**: feasible sets `feasibleSet`, constrained optimal
   solution sets `optSet`, penalized objectives `penaltyObj` and `penaltySum`, penalized optimal
   solution sets `penaltyOptSet`, extreme-point optimal subsets `extremeOptSet` and
   `extremePenaltyOptSet`, and the canonical positive threshold `exactPenaltyThreshold`.
2. **Extreme-point attainment**: factor compactness `isCompact_factor_of_isCompact_productSet`,
   minimizer attainment `exists_isMinOn_productSet` and `penaltyOptSet_nonempty`, and
   block-by-block Bauer extreme-point attainment `exists_extremePoint_isMinOn_productSet` and
   `extremePenaltyOptSet_nonempty` without polyhedrality, nonnegativity, or feasibility assumptions.
3. **Partial exact penalty**: constructive threshold `general_partial_exact_penalty`,
   extreme-point equality `extremeOptSet_eq_extremePenaltyOptSet`, and canonical-threshold
   inclusion `partial_exact_penalty_of_exactPenaltyThreshold_le` via finiteness of extreme points
   on polyhedral product domains.

## Main declarations

- `Papers.arxiv_2206_04844.feasibleSet`, `Papers.arxiv_2206_04844.optSet`,
  `Papers.arxiv_2206_04844.penaltyObj`, `Papers.arxiv_2206_04844.penaltyOptSet`,
  `Papers.arxiv_2206_04844.extremePenaltyOptSet`, `Papers.arxiv_2206_04844.extremeOptSet`,
  `Papers.arxiv_2206_04844.exactPenaltyThreshold`,
  `Papers.arxiv_2206_04844.exactPenaltyThreshold_pos`,
  `Papers.arxiv_2206_04844.penaltySum`
- `Papers.arxiv_2206_04844.isCompact_factor_of_isCompact_productSet`,
  `Papers.arxiv_2206_04844.isCompact_productSet`,
  `Papers.arxiv_2206_04844.exists_isMinOn_productSet`,
  `Papers.arxiv_2206_04844.penaltyOptSet_nonempty`,
  `Papers.arxiv_2206_04844.exists_extremePoint_isMinOn_productSet`,
  `Papers.arxiv_2206_04844.extremePenaltyOptSet_nonempty`
- `Papers.arxiv_2206_04844.general_partial_exact_penalty`,
  `Papers.arxiv_2206_04844.extremeOptSet_eq_extremePenaltyOptSet`,
  `Papers.arxiv_2206_04844.partial_exact_penalty_of_exactPenaltyThreshold_le`

## Source correspondence

Source: `L1EP-submit.tex` (`arXiv:2206.04844v1`):
- Section 1.3 (`L1EP-submit.tex:208`), Eq. (P), Eq. (P$_\beta$): `feasibleSet`, `optSet`,
  `penaltyObj`, `penaltyOptSet`, `extremePenaltyOptSet`, `extremeOptSet`.
- Assumption 1 (`L1EP-submit.tex:321–323`): `isCompact_factor_of_isCompact_productSet`,
  `isCompact_productSet`.
- Lemma 1 (`L1EP-submit.tex:329–345`): `penaltyOptSet_nonempty`,
  `exists_extremePoint_isMinOn_productSet`, `extremePenaltyOptSet_nonempty`.
- Theorem 2 (`L1EP-submit.tex:349–368`): `exactPenaltyThreshold`, `exactPenaltyThreshold_pos`,
  `general_partial_exact_penalty`, `extremeOptSet_eq_extremePenaltyOptSet`,
  `partial_exact_penalty_of_exactPenaltyThreshold_le`.
- Section 4 (`L1EP-submit.tex:409–415`, general multi-constraint penalty setup): `penaltySum`,
  `feasibleSet_penaltySum_eq`, `optSet_penaltySum_eq`.

## Formalization notes

- In Theorem 2 (`L1EP-submit.tex:349`, `arXiv:2206.04844v1`), the proof
  selects a feasible point to bound the penalty threshold, so the statements
  `general_partial_exact_penalty`, `extremeOptSet_eq_extremePenaltyOptSet`, and
  `partial_exact_penalty_of_exactPenaltyThreshold_le` include `(feasibleSet P p).Nonempty`
  explicitly (without feasibility, `extremePenaltyOptSet P f p β` is nonempty by
  `extremePenaltyOptSet_nonempty` while `optSet P f p` is empty).
-/

public section

namespace Papers.arxiv_2206_04844

open Optimization (productSet mem_productSet_iff nonempty_productSet_iff)
open Set Finset Function
open scoped RealInnerProductSpace

/-! ### General problem sets and penalty objectives -/

section ProblemSets

variable {ι : Type*} {E : ι → Type*}

/-- Feasible region `{z ∈ productSet P | p z = 0}` for a block-product domain `productSet P`
and penalty function `p`. -/
@[expose, nolint defsWithUnderscore]
def feasibleSet (P : ∀ i, Set (E i)) (p : PiLp 2 E → ℝ) : Set (PiLp 2 E) :=
  {z ∈ productSet P | p z = 0}
theorem feasibleSet_def (P : ∀ i, Set (E i)) (p : PiLp 2 E → ℝ) :
    feasibleSet P p = {z ∈ productSet P | p z = 0} := rfl
@[simp, grind =]
theorem mem_feasibleSet_iff {P : ∀ i, Set (E i)} {p : PiLp 2 E → ℝ} {z : PiLp 2 E} :
    z ∈ feasibleSet P p ↔ z ∈ productSet P ∧ p z = 0 := Iff.rfl
theorem feasibleSet_subset (P : ∀ i, Set (E i)) (p : PiLp 2 E → ℝ) :
    feasibleSet P p ⊆ productSet P := Set.sep_subset _ _

/-- Optimal solution set `{z ∈ feasibleSet P p | IsMinOn f (feasibleSet P p) z}` of minimizing
`f` over `feasibleSet P p`. -/
@[expose, nolint defsWithUnderscore]
def optSet (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) : Set (PiLp 2 E) :=
  {z ∈ feasibleSet P p | IsMinOn f (feasibleSet P p) z}
theorem optSet_def (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) :
    optSet P f p = {z ∈ feasibleSet P p | IsMinOn f (feasibleSet P p) z} := rfl
@[simp, grind =]
theorem mem_optSet_iff {P : ∀ i, Set (E i)} {f p : PiLp 2 E → ℝ} {z : PiLp 2 E} :
    z ∈ optSet P f p ↔ z ∈ feasibleSet P p ∧ IsMinOn f (feasibleSet P p) z := Iff.rfl
theorem optSet_subset_feasibleSet (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) :
    optSet P f p ⊆ feasibleSet P p := Set.sep_subset _ _
theorem optSet_subset_productSet (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) :
    optSet P f p ⊆ productSet P :=
  (optSet_subset_feasibleSet P f p).trans (feasibleSet_subset P p)

/-- Penalized objective `z ↦ f z + β * p z` with penalty parameter `β`. -/
@[expose, nolint defsWithUnderscore]
def penaltyObj (f p : PiLp 2 E → ℝ) (β : ℝ) (z : PiLp 2 E) : ℝ := f z + β * p z
theorem penaltyObj_def (f p : PiLp 2 E → ℝ) (β : ℝ) :
    penaltyObj f p β = fun z ↦ f z + β * p z := rfl
@[simp]
theorem penaltyObj_apply (f p : PiLp 2 E → ℝ) (β : ℝ) (z : PiLp 2 E) :
    penaltyObj f p β z = f z + β * p z := rfl
/-- The penalized objective `penaltyObj f p β` of two multi-affine functions is multi-affine. -/
theorem IsMultiAffineLp.penaltyObj [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p) (β : ℝ) :
    IsMultiAffineLp (penaltyObj f p β) := by
  rw [penaltyObj_def]; exact hf.add (hp.smul β)

/-- Optimal solution set `{z ∈ productSet P | IsMinOn (penaltyObj f p β) (productSet P) z}` of
the penalized problem with parameter `β`. -/
@[expose, nolint defsWithUnderscore]
def penaltyOptSet (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) (β : ℝ) : Set (PiLp 2 E) :=
  {z ∈ productSet P | IsMinOn (penaltyObj f p β) (productSet P) z}
theorem penaltyOptSet_def (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) (β : ℝ) :
    penaltyOptSet P f p β = {z ∈ productSet P | IsMinOn (penaltyObj f p β) (productSet P) z} :=
  rfl
@[simp, grind =]
theorem mem_penaltyOptSet_iff {P : ∀ i, Set (E i)} {f p : PiLp 2 E → ℝ} {β : ℝ}
    {z : PiLp 2 E} :
    z ∈ penaltyOptSet P f p β ↔
      z ∈ productSet P ∧ IsMinOn (penaltyObj f p β) (productSet P) z := Iff.rfl
theorem penaltyOptSet_subset (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) (β : ℝ) :
    penaltyOptSet P f p β ⊆ productSet P := Set.sep_subset _ _

/-- Extreme-point optimal solution set of the penalized problem with parameter `β`. -/
@[expose, nolint defsWithUnderscore]
def extremePenaltyOptSet [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) (β : ℝ) : Set (PiLp 2 E) :=
  (productSet P).extremePoints ℝ ∩ penaltyOptSet P f p β
theorem extremePenaltyOptSet_def [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) (β : ℝ) :
    extremePenaltyOptSet P f p β = (productSet P).extremePoints ℝ ∩ penaltyOptSet P f p β := rfl
@[simp, grind =]
theorem mem_extremePenaltyOptSet_iff [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {P : ∀ i, Set (E i)} {f p : PiLp 2 E → ℝ} {β : ℝ} {z : PiLp 2 E} :
    z ∈ extremePenaltyOptSet P f p β ↔
      z ∈ (productSet P).extremePoints ℝ ∧ z ∈ penaltyOptSet P f p β := Iff.rfl

/-- Extreme-point optimal solution set of the constrained problem. -/
@[expose, nolint defsWithUnderscore]
def extremeOptSet [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) : Set (PiLp 2 E) :=
  (productSet P).extremePoints ℝ ∩ optSet P f p
theorem extremeOptSet_def [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) :
    extremeOptSet P f p = (productSet P).extremePoints ℝ ∩ optSet P f p := rfl
@[simp, grind =]
theorem mem_extremeOptSet_iff [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {P : ∀ i, Set (E i)} {f p : PiLp 2 E → ℝ} {z : PiLp 2 E} :
    z ∈ extremeOptSet P f p ↔ z ∈ (productSet P).extremePoints ℝ ∧ z ∈ optSet P f p := Iff.rfl

/-- Whenever `extremePenaltyOptSet P f p β ⊆ optSet P f p` and
`optSet P f p ⊆ penaltyOptSet P f p β`, the extreme-point optimal solution sets coincide. -/
theorem extremeOptSet_eq_extremePenaltyOptSet_of_partial [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] {P : ∀ i, Set (E i)} {f p : PiLp 2 E → ℝ} {β : ℝ}
    (hextr : extremePenaltyOptSet P f p β ⊆ optSet P f p)
    (hsub : optSet P f p ⊆ penaltyOptSet P f p β) :
    extremeOptSet P f p = extremePenaltyOptSet P f p β :=
  Subset.antisymm
    (fun _ hz ↦ ⟨(mem_extremeOptSet_iff.mp hz).1, hsub (mem_extremeOptSet_iff.mp hz).2⟩)
    (fun _ hz ↦ ⟨(mem_extremePenaltyOptSet_iff.mp hz).1, hextr hz⟩)

/-- Canonical positive penalty threshold `1 + sInf S`, where `S` is the set of `b > 0` such that
`extremePenaltyOptSet P f p β ⊆ optSet P f p` and `optSet P f p ⊆ penaltyOptSet P f p β` for all
`β ≥ b`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactPenaltyThreshold [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) : ℝ :=
  1 + sInf {b : ℝ | 0 < b ∧ ∀ β : ℝ, b ≤ β →
    extremePenaltyOptSet P f p β ⊆ optSet P f p ∧ optSet P f p ⊆ penaltyOptSet P f p β}

theorem exactPenaltyThreshold_def [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) :
    exactPenaltyThreshold P f p =
      1 + sInf {b : ℝ | 0 < b ∧ ∀ β : ℝ, b ≤ β →
        extremePenaltyOptSet P f p β ⊆ optSet P f p ∧
        optSet P f p ⊆ penaltyOptSet P f p β} :=
  rfl

/-- The canonical penalty threshold `exactPenaltyThreshold P f p` is strictly positive. -/
theorem exactPenaltyThreshold_pos [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (P : ∀ i, Set (E i)) (f p : PiLp 2 E → ℝ) :
    0 < exactPenaltyThreshold P f p := by
  rw [exactPenaltyThreshold_def]
  have hnn : 0 ≤ sInf {b : ℝ | 0 < b ∧ ∀ β : ℝ, b ≤ β →
      extremePenaltyOptSet P f p β ⊆ optSet P f p ∧ optSet P f p ⊆ penaltyOptSet P f p β} :=
    Real.sInf_nonneg fun _ hb ↦ hb.1.le
  linarith

/-- Aggregate penalty `z ↦ ∑ j, h j z` of a finite family of constraint functions `h`. -/
@[expose, nolint defsWithUnderscore]
def penaltySum {κ : Type*} [Fintype κ] (h : κ → PiLp 2 E → ℝ) (z : PiLp 2 E) : ℝ := ∑ j, h j z
theorem penaltySum_def {κ : Type*} [Fintype κ] (h : κ → PiLp 2 E → ℝ) :
    penaltySum h = fun z ↦ ∑ j, h j z := rfl
@[simp]
theorem penaltySum_apply {κ : Type*} [Fintype κ] (h : κ → PiLp 2 E → ℝ) (z : PiLp 2 E) :
    penaltySum h z = ∑ j, h j z := rfl

/-- The aggregate penalty `penaltySum h` of multi-affine functions is multi-affine. -/
theorem isMultiAffineLp_penaltySum {κ : Type*} [Fintype κ] [DecidableEq ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {h : κ → PiLp 2 E → ℝ} (hh : ∀ j, IsMultiAffineLp (h j)) :
    IsMultiAffineLp (penaltySum h) := by
  rw [penaltySum_def]
  exact isMultiAffineLp_finset_sum Finset.univ fun j _ ↦ hh j

/-- On `productSet P`, `penaltySum h` is nonnegative whenever every `h j` is nonnegative on
`productSet P`. -/
theorem penaltySum_nonneg {κ : Type*} [Fintype κ] {P : ∀ i, Set (E i)}
    {h : κ → PiLp 2 E → ℝ} (hh : ∀ j, ∀ z ∈ productSet P, 0 ≤ h j z)
    {z : PiLp 2 E} (hz : z ∈ productSet P) :
    0 ≤ penaltySum h z :=
  Finset.sum_nonneg fun j _ ↦ hh j z hz

/-- On `productSet P`, `penaltySum h z = 0` holds iff every `h j z = 0`, provided each `h j` is
nonnegative on `productSet P`. -/
theorem penaltySum_eq_zero_iff {κ : Type*} [Fintype κ] {P : ∀ i, Set (E i)}
    {h : κ → PiLp 2 E → ℝ} (hh : ∀ j, ∀ z ∈ productSet P, 0 ≤ h j z)
    {z : PiLp 2 E} (hz : z ∈ productSet P) :
    penaltySum h z = 0 ↔ ∀ j, h j z = 0 := by
  rw [penaltySum_apply, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hh j z hz]
  simp only [Finset.mem_univ, forall_true_left]

/-- Identification of `feasibleSet P (penaltySum h)` with the joint zero set of `h` on
`productSet P` when each `h j` is nonnegative on `productSet P`. -/
theorem feasibleSet_penaltySum_eq {κ : Type*} [Fintype κ] (P : ∀ i, Set (E i))
    {h : κ → PiLp 2 E → ℝ} (hh : ∀ j, ∀ z ∈ productSet P, 0 ≤ h j z) :
    feasibleSet P (penaltySum h) = {z ∈ productSet P | ∀ j, h j z = 0} := by
  ext z
  rw [mem_feasibleSet_iff]
  exact and_congr_right fun hz ↦ penaltySum_eq_zero_iff hh hz

/-- Identification of `optSet P f (penaltySum h)` with minimizing `f` over the joint zero set of
`h` on `productSet P` when each `h j` is nonnegative on `productSet P`. -/
theorem optSet_penaltySum_eq {κ : Type*} [Fintype κ] (P : ∀ i, Set (E i)) (f : PiLp 2 E → ℝ)
    {h : κ → PiLp 2 E → ℝ} (hh : ∀ j, ∀ z ∈ productSet P, 0 ≤ h j z) :
    optSet P f (penaltySum h) =
      {z ∈ productSet P | (∀ j, h j z = 0) ∧
        IsMinOn f {w ∈ productSet P | ∀ j, h j w = 0} z} := by
  ext z
  rw [mem_optSet_iff, feasibleSet_penaltySum_eq P hh, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact and_assoc

end ProblemSets

/-! ### Extreme-point attainment on compact block-product domains -/

section ExtremePointAttainment

/-- If a block-product `productSet P` is nonempty and compact, then each factor set `P i` is
compact. -/
theorem isCompact_factor_of_isCompact_productSet {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P)) (i : ι) :
    IsCompact (P i) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have him : (fun z : PiLp 2 E ↦ z i) '' productSet P = P i := by
    ext u
    refine ⟨?_, fun hu ↦ ⟨blockUpdate z₀ i u, (mem_productSet_blockUpdate hz₀ i u).mpr hu,
      blockUpdate_self z₀ i u⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact mem_productSet_iff.mp hz i
  rw [← him]
  exact hcomp.image (PiLp.continuous_apply 2 E i)

/-- A product `productSet P` of compact factor sets is compact. -/
theorem isCompact_productSet {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {P : ∀ i, Set (E i)}
    (hcomp : ∀ i, IsCompact (P i)) : IsCompact (productSet P) := by
  have him : (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E) '' Set.univ.pi P = productSet P := by
    ext z
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, mem_productSet_iff]
    refine ⟨?_, fun hz ↦ ⟨z.ofLp, hz, WithLp.toLp_ofLp 2 z⟩⟩
    rintro ⟨y, hy, rfl⟩ i
    exact hy i
  rw [← him]
  exact (isCompact_univ_pi hcomp).image (PiLp.continuous_toLp 2 E)

section FiniteDim

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Every multi-affine real-valued function attains its minimum over a nonempty compact product
domain `productSet P`. -/
theorem exists_isMinOn_productSet {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    {g : PiLp 2 E → ℝ} (hg : IsMultiAffineLp g) :
    ∃ z ∈ productSet P, IsMinOn g (productSet P) z :=
  hcomp.exists_isMinOn hne hg.continuous.continuousOn

/-- For any penalty parameter `β : ℝ`, the penalized optimal solution set `penaltyOptSet P f p β`
is nonempty on a nonempty compact product domain when `f` and `p` are multi-affine. -/
theorem penaltyOptSet_nonempty {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p) (β : ℝ) :
    (penaltyOptSet P f p β).Nonempty := by
  obtain ⟨z, hz, hmin⟩ := exists_isMinOn_productSet hne hcomp (hf.penaltyObj hp β)
  exact ⟨z, hz, hmin⟩

/-- Every multi-affine real-valued function on a nonempty compact block-product `productSet P`
attains its minimum at an extreme point of `productSet P`. -/
theorem exists_extremePoint_isMinOn_productSet {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    {g : PiLp 2 E → ℝ} (hg : IsMultiAffineLp g) :
    ∃ v ∈ (productSet P).extremePoints ℝ, IsMinOn g (productSet P) v := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨z₀, hz₀, hmin₀⟩ := exists_isMinOn_productSet hne hcomp hg
  have hstep : ∀ S : Finset ι, ∃ z ∈ productSet P, IsMinOn g (productSet P) z ∧
      ∀ i ∈ S, z i ∈ (P i).extremePoints ℝ := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨z₀, hz₀, hmin₀, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    | @insert k S hk ih =>
      obtain ⟨z, hz, hmin, hS⟩ := ih
      let φ : E k →ᵃ[ℝ] ℝ := hg.affineMap z k
      have hPk_ne : (P k).Nonempty := nonempty_productSet_iff.mp hne k
      have hPk_comp : IsCompact (P k) := isCompact_factor_of_isCompact_productSet hne hcomp k
      obtain ⟨vk, hvk_ext, hvk_min⟩ :=
        exists_extremePoint_isMinOn_affine hPk_ne hPk_comp φ φ.continuous_of_finiteDimensional
      refine ⟨blockUpdate z k vk,
        (mem_productSet_blockUpdate hz k vk).mpr (extremePoints_subset hvk_ext),
        fun y hy ↦ ?_, fun i hi ↦ ?_⟩
      · have hle : g (blockUpdate z k vk) ≤ g z := by
          have hzk : z k ∈ P k := mem_productSet_iff.mp hz k
          have hφ : φ vk ≤ φ (z k) := hvk_min hzk
          rw [IsMultiAffineLp.affineMap_apply, IsMultiAffineLp.affineMap_apply,
            blockUpdate_self_eq] at hφ
          exact hφ
        exact hle.trans (hmin hy)
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa only [blockUpdate_self] using hvk_ext
        · have hik : i ≠ k := fun h ↦ hk (h ▸ hiS)
          simpa only [blockUpdate_of_ne z hik] using hS i hiS
  obtain ⟨v, _, hv_min, hv_ext⟩ := hstep Finset.univ
  refine ⟨v, ?_, hv_min⟩
  rw [extremePoints_productSet, mem_productSet_iff]
  exact fun i ↦ hv_ext i (Finset.mem_univ i)

/-- For any `β : ℝ`, `extremePenaltyOptSet P f p β` is nonempty on a nonempty compact product
domain when `f` and `p` are multi-affine. -/
theorem extremePenaltyOptSet_nonempty {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p) (β : ℝ) :
    (extremePenaltyOptSet P f p β).Nonempty := by
  obtain ⟨v, hv_ext, hv_min⟩ :=
    exists_extremePoint_isMinOn_productSet hne hcomp (hf.penaltyObj hp β)
  exact ⟨v, hv_ext, extremePoints_subset hv_ext, hv_min⟩

end FiniteDim

end ExtremePointAttainment

/-! ### Partial exact penalty on polyhedral product domains -/

section PolytopeFactors

private lemma isPolytope_factors_of_isConvexPolyhedron {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {P : ∀ i, Set (E i)} (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i)) :
    ∀ i, Convex.IsPolytope (P i) :=
  fun i ↦ isPolytope_of_isConvexPolyhedron_isCompact (hpoly i)
    (isCompact_factor_of_isCompact_productSet hne hcomp i)

end PolytopeFactors

section PartialExactPenalty

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- **Partial exact penalty**: on a nonempty compact product of convex polyhedra, for multi-affine
`f` and `p` with `p ≥ 0` on `productSet P` and nonempty feasible region `feasibleSet P p`, there
exists `barBeta > 0` such that for all `β ≥ barBeta`,
`extremePenaltyOptSet P f p β ⊆ optSet P f p` and `optSet P f p ⊆ penaltyOptSet P f p β`. -/
theorem general_partial_exact_penalty {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        extremePenaltyOptSet P f p β ⊆ optSet P f p ∧
        optSet P f p ⊆ penaltyOptSet P f p β := by
  classical
  have htope : ∀ i, Convex.IsPolytope (P i) :=
    isPolytope_factors_of_isConvexPolyhedron hne hcomp hpoly
  have hfin : ((productSet P).extremePoints ℝ).Finite :=
    extremePoints_productSet_finite fun i ↦ (htope i).extremePoints_finite
  obtain ⟨z₀, hz₀⟩ := hFeas
  have hz₀P : z₀ ∈ productSet P := (mem_feasibleSet_iff.mp hz₀).1
  have hz₀p : p z₀ = 0 := (mem_feasibleSet_iff.mp hz₀).2
  let Vpos : Finset (PiLp 2 E) := hfin.toFinset.filter (fun v ↦ 0 < p v)
  let barBeta : ℝ := 1 + ∑ v ∈ Vpos, max 0 ((f z₀ - f v) / p v)
  have hbarBeta_pos : 0 < barBeta := by
    have hsum_nn : 0 ≤ ∑ v ∈ Vpos, max 0 ((f z₀ - f v) / p v) :=
      Finset.sum_nonneg fun v _ ↦ le_max_left _ _
    linarith
  refine ⟨barBeta, hbarBeta_pos, fun β hβ ↦ ?_⟩
  have hextreme : extremePenaltyOptSet P f p β ⊆ optSet P f p := by
    intro v hv
    obtain ⟨hv_ext, hvP, hv_min⟩ := mem_extremePenaltyOptSet_iff.mp hv
    have hv_nn : 0 ≤ p v := hp_nn v hvP
    have hvp : p v = 0 := by
      by_contra hne0
      have hv_pos : 0 < p v := lt_of_le_of_ne hv_nn (Ne.symm hne0)
      have hv_mem : v ∈ Vpos :=
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hv_ext, hv_pos⟩
      have hle_sum : (f z₀ - f v) / p v ≤ ∑ w ∈ Vpos, max 0 ((f z₀ - f w) / p w) :=
        (le_max_right 0 _).trans
          (Finset.single_le_sum (fun w _ ↦ le_max_left 0 ((f z₀ - f w) / p w)) hv_mem)
      have hdiv_lt : (f z₀ - f v) / p v < β := by dsimp [barBeta] at hβ; linarith
      have hmul_lt : f z₀ - f v < β * p v := (div_lt_iff₀ hv_pos).mp hdiv_lt
      have hopt_le : f v + β * p v ≤ f z₀ + β * p z₀ := hv_min hz₀P
      rw [hz₀p] at hopt_le
      linarith
    refine ⟨⟨hvP, hvp⟩, fun y hy ↦ ?_⟩
    obtain ⟨hyP, hyp⟩ := mem_feasibleSet_iff.mp hy
    have hopt_le : f v + β * p v ≤ f y + β * p y := hv_min hyP
    rw [hvp, hyp] at hopt_le
    change f v ≤ f y
    linarith
  refine ⟨hextreme, fun zstar hzstar ↦ ?_⟩
  obtain ⟨⟨hzstarP, hzstarp⟩, hzstar_min⟩ := mem_optSet_iff.mp hzstar
  refine ⟨hzstarP, fun z hzP ↦ ?_⟩
  obtain ⟨v, hv⟩ := extremePenaltyOptSet_nonempty hne hcomp hf hp β
  have hv_opt : v ∈ optSet P f p := hextreme hv
  have hv_feas : v ∈ feasibleSet P p := optSet_subset_feasibleSet P f p hv_opt
  have hvp : p v = 0 := (mem_feasibleSet_iff.mp hv_feas).2
  have hfz : f zstar ≤ f v := hzstar_min hv_feas
  have hv_le : f v + β * p v ≤ f z + β * p z :=
    (mem_penaltyOptSet_iff.mp (mem_extremePenaltyOptSet_iff.mp hv).2).2 hzP
  change f zstar + β * p zstar ≤ f z + β * p z
  rw [hzstarp]
  rw [hvp] at hv_le
  linarith

/-- For all sufficiently large `β`, the extreme-point optimal solution sets of the constrained
problem and the penalized problem coincide. -/
theorem extremeOptSet_eq_extremePenaltyOptSet {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → extremeOptSet P f p = extremePenaltyOptSet P f p β := by
  obtain ⟨barBeta, hbar, hpartial⟩ :=
    general_partial_exact_penalty hne hcomp hpoly hf hp hp_nn hFeas
  exact ⟨barBeta, hbar, fun β hβ ↦
    extremeOptSet_eq_extremePenaltyOptSet_of_partial (hpartial β hβ).1 (hpartial β hβ).2⟩

/-- For every penalty parameter `β ≥ exactPenaltyThreshold P f p` on a nonempty compact product of
convex polyhedra with multi-affine `f`, nonnegative multi-affine `p`, and nonempty feasible set,
`extremePenaltyOptSet P f p β ⊆ optSet P f p` and `optSet P f p ⊆ penaltyOptSet P f p β`. -/
theorem partial_exact_penalty_of_exactPenaltyThreshold_le {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty)
    {β : ℝ} (hβ : exactPenaltyThreshold P f p ≤ β) :
    extremePenaltyOptSet P f p β ⊆ optSet P f p ∧
      optSet P f p ⊆ penaltyOptSet P f p β := by
  let S : Set ℝ := {b : ℝ | 0 < b ∧ ∀ γ : ℝ, b ≤ γ →
    extremePenaltyOptSet P f p γ ⊆ optSet P f p ∧ optSet P f p ⊆ penaltyOptSet P f p γ}
  have hBdd : BddBelow S := ⟨0, fun _ hb ↦ hb.1.le⟩
  have hSne : S.Nonempty := general_partial_exact_penalty hne hcomp hpoly hf hp hp_nn hFeas
  have hlt : sInf S < β := by
    rw [exactPenaltyThreshold_def] at hβ
    change 1 + sInf S ≤ β at hβ
    linarith
  obtain ⟨b, hbS, hbβ⟩ := (csInf_lt_iff hBdd hSne).mp hlt
  exact hbS.2 β hbβ.le

end PartialExactPenalty

end Papers.arxiv_2206_04844
