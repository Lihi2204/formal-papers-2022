module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Lund, Thang Pham, Vu Thu, "Radial
   projection theorems in finite spaces", arXiv:2205.07431, https://arxiv.org/abs/2205.07431,
   DOI: https://doi.org/10.1090/proc/17195. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.PointLine.Basic
public import PaperLib.Geometry.Incidence.PointLine.RadialProjection

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Radial Multiplicities, and Conjectures for Radial Projections in Finite Spaces

Shared carriers, radial-incidence identities, Gaussian binomial identities, and open-conjecture /
subspace-sharpness statements under standard Lean axioms for Ben Lund, Thang Pham, and Vu Thi Huong
Thu, *Radial projection theorems in finite spaces* (`arXiv:2205.07431v2`).

## Main declarations

- **Exceptional radial projection loci**: `Papers.arxiv_2205_07431.radialExceptionalLeSet`,
  `Papers.arxiv_2205_07431.radialExceptionalLtSet`,
  `Papers.arxiv_2205_07431.radialExceptionalLe`,
  `Papers.arxiv_2205_07431.radialExceptionalLt`.
- **Active lines, radial line families, and radial multiplicity**:
  `Papers.arxiv_2205_07431.activeLines`, `Papers.arxiv_2205_07431.radialLineSet`,
  `Papers.arxiv_2205_07431.radialMult`,
  `Papers.arxiv_2205_07431.sum_radialMult_eq`,
  `Papers.arxiv_2205_07431.card_mul_le_sum_pointCount_mul_radialMult`,
  `Papers.arxiv_2205_07431.sum_radialMult_sq_le`,
  `Papers.arxiv_2205_07431.sum_radialMult_sq_filter_two_le`.
- **Gaussian binomial formulas and upper bounds**:
  `Papers.arxiv_2205_07431.mul_qBinom_one_eq_pow_sub_one`,
  `Papers.arxiv_2205_07431.cast_qBinom_one_eq_div`,
  `Papers.arxiv_2205_07431.cast_qBinom_one_lt_two_mul_pow`.
- **Open conjectures and subspace sharpness**:
  `Papers.arxiv_2205_07431.supercriticalRadialConjecture`,
  `Papers.arxiv_2205_07431.liuOrponenRadialConjecture`,
  `Papers.arxiv_2205_07431.finiteFieldRadialConjecture`,
  `Papers.arxiv_2205_07431.primeFieldLinearRadialConjecture`,
  `Papers.arxiv_2205_07431.dimH_radialProj_le_pred_of_subset_subspace`,
  `Papers.arxiv_2205_07431.card_radialProj_le_qBinom_of_subset_affineSubspace`.

## Source correspondence

- `main.tex` (`arXiv:2205.07431v2`):
  - Section 1, lines 118–126: continuous and discrete radial projections $\pi^y(E)$
  - Conjecture 1.2 (`\label{conj12}`, lines 149–153): `supercriticalRadialConjecture`
  - Conjecture 1.3 (`\label{conjec}`, lines 160–163): `liuOrponenRadialConjecture`
  - Conjecture 1.6 (`\label{conj:ff}`, lines 184–188): `finiteFieldRadialConjecture`
  - Section 1, line 243: prime-field linear-size conjecture `primeFieldLinearRadialConjecture`
  - Section 1, lines 190–191: affine subspace sharpness `dimH_radialProj_le_pred_of_subset_subspace`
    and `card_radialProj_le_qBinom_of_subset_affineSubspace`
  - Section 2, lines 287–292: `radialExceptionalLe`, `activeLines`, `cast_qBinom_one_eq_div`
  - Section 4, equation `\label{eq:etLowerBound}` (lines 401–405) and line 458:
    `card_mul_le_sum_pointCount_mul_radialMult` and
    `sum_radialMult_sq_le`

## Formalization Notes

In Section 2 (line 290), $L$ is defined as the set of lines meeting both $T$ and $E$ and
$t(\ell) = |\ell \cap T|$. When $T \cap E \neq \emptyset$, points $y \in T \cap E$ lie on
$\binom{d}{1}_q$ lines of $L$ rather than at most $|\pi^y(E)| \le M$ lines; tracking the radial
multiplicity $t^*(\ell) = \#\{y \in T : \ell \in \pi^y(E)\}$ (`radialMult`) agrees with $t(\ell)$
whenever $e(\ell) \ge 2$ or $T \cap E = \emptyset$ while satisfying
$\sum_{\ell} t^*(\ell) = \sum_{y \in T} |\pi^y(E)| \le M |T|$ and
$\sum_{\ell} e(\ell) t^*(\ell) \ge |E| |T|$ (for $|E| \ge 2$). See `README.md#formalization-notes`.
-/

public section

open scoped Affine ENNReal

namespace Papers.arxiv_2205_07431

/-! ### 1. Exceptional Radial Projection Loci -/

section ExceptionalLoci

/-- Exceptional locus `{y ∈ V | |π^y_K(E)| ≤ M}` over an arbitrary division ring `K`. -/
def radialExceptionalLeSet (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : Finset V) (M : ℝ) : Set V :=
  {y : V | ((AffineSubspace.radialProjFinset K y E).card : ℝ) ≤ M}

/-- Strict exceptional locus `{y ∈ V | |π^y_K(E)| < M}` over an arbitrary division ring `K`. -/
def radialExceptionalLtSet (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : Finset V) (M : ℝ) : Set V :=
  {y : V | ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M}

/-- Unfolding lemma for `radialExceptionalLeSet`. -/
theorem radialExceptionalLeSet_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E : Finset V) (M : ℝ) :
    radialExceptionalLeSet K E M =
      {y : V | ((AffineSubspace.radialProjFinset K y E).card : ℝ) ≤ M} := by rfl

/-- Unfolding lemma for `radialExceptionalLtSet`. -/
theorem radialExceptionalLtSet_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E : Finset V) (M : ℝ) :
    radialExceptionalLtSet K E M =
      {y : V | ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M} := by rfl

@[simp, grind =]
theorem mem_radialExceptionalLeSet_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E : Finset V) (M : ℝ) (y : V) :
    y ∈ radialExceptionalLeSet K E M ↔
      ((AffineSubspace.radialProjFinset K y E).card : ℝ) ≤ M := by rfl

@[simp, grind =]
theorem mem_radialExceptionalLtSet_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E : Finset V) (M : ℝ) (y : V) :
    y ∈ radialExceptionalLtSet K E M ↔
      ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M := by rfl

/-- Finite exceptional set `T = {y ∈ V | |π^y_K(E)| ≤ M}` in a finite ambient vector space `V`. -/
noncomputable def radialExceptionalLe (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ (AffineSubspace.radialProjFinset K y E).card ≤ M

/-- Strict finite exceptional set `{y ∈ V | |π^y_K(E)| < M}` in a finite ambient vector space `V`.
-/
noncomputable def radialExceptionalLt (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M

/-- Unfolding lemma for `radialExceptionalLe`. -/
theorem radialExceptionalLe_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℕ)
    [DecidablePred fun y : V ↦ (AffineSubspace.radialProjFinset K y E).card ≤ M] :
    radialExceptionalLe K E M =
      Finset.univ.filter fun y ↦ (AffineSubspace.radialProjFinset K y E).card ≤ M := by
  ext y; classical simp [radialExceptionalLe]

/-- Unfolding lemma for `radialExceptionalLt`. -/
theorem radialExceptionalLt_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℝ)
    [DecidablePred fun y : V ↦ ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M] :
    radialExceptionalLt K E M =
      Finset.univ.filter fun y ↦ ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M := by
  ext y; classical simp [radialExceptionalLt]

@[simp, grind =]
theorem mem_radialExceptionalLe_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℕ) (y : V) :
    y ∈ radialExceptionalLe K E M ↔ (AffineSubspace.radialProjFinset K y E).card ≤ M := by
  classical simp [radialExceptionalLe_def]

@[simp, grind =]
theorem mem_radialExceptionalLt_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℝ) (y : V) :
    y ∈ radialExceptionalLt K E M ↔ ((AffineSubspace.radialProjFinset K y E).card : ℝ) < M := by
  classical simp [radialExceptionalLt_def]

@[simp]
theorem coe_radialExceptionalLe (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℕ) :
    (radialExceptionalLe K E M : Set V) = radialExceptionalLeSet K E (M : ℝ) := by
  ext y; simp

@[simp]
theorem coe_radialExceptionalLt (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [Fintype V] (E : Finset V) (M : ℝ) :
    (radialExceptionalLt K E M : Set V) = radialExceptionalLtSet K E M := by
  ext y; simp

/-- For `M ≥ 0`, `{y ∈ V | (|π^y(E)| : ℝ) ≤ M}` equals `radialExceptionalLe K E ⌊M⌋₊`. -/
theorem filter_card_radialProj_le_eq_floor (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] [Fintype V] (E : Finset V) {M : ℝ} (hM : 0 ≤ M)
    [DecidablePred fun y : V ↦ ((AffineSubspace.radialProjFinset K y E).card : ℝ) ≤ M] :
    (Finset.univ.filter fun y : V ↦ ((AffineSubspace.radialProjFinset K y E).card : ℝ) ≤ M) =
      radialExceptionalLe K E ⌊M⌋₊ := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_radialExceptionalLe_iff]
  exact (Nat.le_floor_iff hM).symm

end ExceptionalLoci

/-! ### 2. Active Lines, Radial Line Pencils, and Radial Multiplicity -/

section RadialMultiplicity

/-- Family of affine lines in a finite vector space `V` containing at least one point of `E` and at
least one point of `T`. -/
noncomputable def activeLines (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V]
    [Module F V] [Finite V] (E T : Finset V) : Finset (AffineSubspace F V) := by
  classical
  exact (AffineSubspace.lines F V).filter fun ℓ ↦ 1 ≤ ℓ.pointCount E ∧ 1 ≤ ℓ.pointCount T

/-- Unfolding lemma for `activeLines`. -/
theorem activeLines_def (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
    [Finite V] (E T : Finset V)
    [DecidablePred fun ℓ : AffineSubspace F V ↦ 1 ≤ ℓ.pointCount E ∧ 1 ≤ ℓ.pointCount T] :
    activeLines F E T =
      (AffineSubspace.lines F V).filter fun ℓ ↦ 1 ≤ ℓ.pointCount E ∧ 1 ≤ ℓ.pointCount T := by
  ext ℓ; classical simp [activeLines]

@[simp, grind =]
theorem mem_activeLines_iff (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
    [Finite V] (E T : Finset V) (ℓ : AffineSubspace F V) :
    ℓ ∈ activeLines F E T ↔ ℓ.IsLine ∧ 1 ≤ ℓ.pointCount E ∧ 1 ≤ ℓ.pointCount T := by
  classical simp [activeLines_def]

/-- Every line in `activeLines F E T` lies in `lines F V`. -/
theorem activeLines_subset_lines (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V]
    [Module F V] [Finite V] (E T : Finset V) :
    activeLines F E T ⊆ AffineSubspace.lines F V := by
  classical
  rw [activeLines_def]
  exact Finset.filter_subset _ _

/-- Union of radial projection pencils `⋃_{y ∈ T} π^y_K(E)` over any division ring `K`. -/
noncomputable def radialLineSet (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E T : Finset V) : Finset (AffineSubspace K V) := by
  classical exact T.biUnion fun y ↦ AffineSubspace.radialProjFinset K y E

/-- Unfolding lemma for `radialLineSet`. -/
theorem radialLineSet_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    [DecidableEq (AffineSubspace K V)] (E T : Finset V) :
    radialLineSet K E T = T.biUnion fun y ↦ AffineSubspace.radialProjFinset K y E := by
  ext ℓ; classical simp [radialLineSet]

@[simp, grind =]
theorem mem_radialLineSet_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E T : Finset V) (ℓ : AffineSubspace K V) :
    ℓ ∈ radialLineSet K E T ↔ ∃ y ∈ T, ℓ ∈ AffineSubspace.radialProjFinset K y E := by
  classical simp [radialLineSet_def]

/-- Every member of `radialLineSet K E T` is an affine line. -/
theorem isLine_of_mem_radialLineSet {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {E T : Finset V} {ℓ : AffineSubspace K V} (hℓ : ℓ ∈ radialLineSet K E T) : ℓ.IsLine := by
  rcases (mem_radialLineSet_iff K E T ℓ).mp hℓ with ⟨y, _, hy⟩
  exact ((AffineSubspace.mem_radialProjFinset_iff K y E ℓ).mp hy).1

/-- Every line in `radialLineSet F E T` belongs to `activeLines F E T`. -/
theorem radialLineSet_subset_activeLines (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V]
    [Module F V] [Finite V] (E T : Finset V) :
    radialLineSet F E T ⊆ activeLines F E T := by
  classical
  intro ℓ hℓ
  rcases (mem_radialLineSet_iff F E T ℓ).mp hℓ with ⟨y, hyT, hyℓ⟩
  rcases (AffineSubspace.mem_radialProjFinset_iff F y E ℓ).mp hyℓ with
    ⟨hLine, hyMem, x, hxE, _, hxMem⟩
  rw [mem_activeLines_iff]
  refine ⟨hLine, ?_, ?_⟩
  · rw [AffineSubspace.pointCount_def, Finset.one_le_card]
    exact ⟨x, Finset.mem_filter.mpr ⟨hxE, hxMem⟩⟩
  · rw [AffineSubspace.pointCount_def, Finset.one_le_card]
    exact ⟨y, Finset.mem_filter.mpr ⟨hyT, hyMem⟩⟩

/-- Radial multiplicity `t*(ℓ) = #{y ∈ T | ℓ ∈ π^y_K(E)}` of an affine subspace `ℓ`. -/
noncomputable def radialMult (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E T : Finset V) (ℓ : AffineSubspace K V) : ℕ := by
  classical exact (T.filter fun y ↦ ℓ ∈ AffineSubspace.radialProjFinset K y E).card

/-- Unfolding lemma for `radialMult`. -/
theorem radialMult_def (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (E T : Finset V) (ℓ : AffineSubspace K V)
    [DecidablePred fun y : V ↦ ℓ ∈ AffineSubspace.radialProjFinset K y E] :
    radialMult K E T ℓ = (T.filter fun y ↦ ℓ ∈ AffineSubspace.radialProjFinset K y E).card := by
  classical
  dsimp only [radialMult]
  congr 1; ext y; simp

/-- `radialMult K E T ℓ` never exceeds `ℓ.pointCount T`. -/
theorem radialMult_le_pointCount (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E T : Finset V) (ℓ : AffineSubspace K V) :
    radialMult K E T ℓ ≤ ℓ.pointCount T := by
  classical
  rw [radialMult_def, AffineSubspace.pointCount_def]
  refine Finset.card_le_card fun y hy ↦ ?_
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, ((AffineSubspace.mem_radialProjFinset_iff K y E ℓ).mp hy.2).2.1⟩

/-- `1 ≤ radialMult K E T ℓ` if and only if `ℓ ∈ radialLineSet K E T`. -/
@[simp, grind =]
theorem one_le_radialMult_iff (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E T : Finset V) (ℓ : AffineSubspace K V) :
    1 ≤ radialMult K E T ℓ ↔ ℓ ∈ radialLineSet K E T := by
  classical
  rw [radialMult_def, Finset.one_le_card, mem_radialLineSet_iff]
  simp only [Finset.Nonempty, Finset.mem_filter]

/-- Outside `radialLineSet K E T`, `radialMult K E T ℓ` vanishes. -/
theorem radialMult_eq_zero_of_notMem {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {E T : Finset V} {ℓ : AffineSubspace K V} (h : ℓ ∉ radialLineSet K E T) :
    radialMult K E T ℓ = 0 := by
  have := mt (one_le_radialMult_iff K E T ℓ).mp h
  omega

/-- Whenever an affine line `ℓ` contains at least two points of `E`, `radialMult K E T ℓ` coincides
with `ℓ.pointCount T`. -/
theorem radialMult_eq_pointCount_of_two_le {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {E T : Finset V} {ℓ : AffineSubspace K V} (hLine : ℓ.IsLine)
    (h2 : 2 ≤ ℓ.pointCount E) :
    radialMult K E T ℓ = ℓ.pointCount T := by
  classical
  obtain ⟨x₁, hx₁E, x₂, hx₂E, hne, hx₁ℓ, hx₂ℓ⟩ :=
    (AffineSubspace.two_le_pointCount_iff E ℓ).mp h2
  rw [radialMult_def, AffineSubspace.pointCount_def]
  refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
  simp only [Finset.mem_filter, AffineSubspace.mem_radialProjFinset_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1⟩, fun ⟨hyT, hyℓ⟩ ↦ ⟨hyT, hLine, hyℓ, ?_⟩⟩
  by_cases hy₁ : y = x₁
  · exact ⟨x₂, hx₂E, fun h ↦ hne (hy₁.symm.trans h.symm), hx₂ℓ⟩
  · exact ⟨x₁, hx₁E, Ne.symm hy₁, hx₁ℓ⟩

/-- When `E` and `T` are disjoint, `radialMult K E T ℓ = ℓ.pointCount T` for every affine line `ℓ`
meeting `E`. -/
theorem radialMult_eq_pointCount_of_disjoint {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {E T : Finset V} (hd : Disjoint E T) {ℓ : AffineSubspace K V} (hLine : ℓ.IsLine)
    (h1 : 1 ≤ ℓ.pointCount E) :
    radialMult K E T ℓ = ℓ.pointCount T := by
  classical
  rw [AffineSubspace.pointCount_def, Finset.one_le_card] at h1
  obtain ⟨x, hx⟩ := h1
  rcases Finset.mem_filter.mp hx with ⟨hxE, hxℓ⟩
  rw [radialMult_def, AffineSubspace.pointCount_def]
  refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
  simp only [Finset.mem_filter, AffineSubspace.mem_radialProjFinset_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1⟩, fun ⟨hyT, hyℓ⟩ ↦ ⟨hyT, hLine, hyℓ, x, hxE, ?_, hxℓ⟩⟩
  exact fun hxy ↦ Finset.disjoint_left.mp hd hxE (hxy ▸ hyT)

/-- Exact double-counting identity:
`∑ ℓ ∈ radialLineSet K E T, radialMult K E T ℓ = ∑ y ∈ T, |π^y_K(E)|`. -/
theorem sum_radialMult_eq (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (E T : Finset V) :
    ∑ ℓ ∈ radialLineSet K E T, radialMult K E T ℓ =
      ∑ y ∈ T, (AffineSubspace.radialProjFinset K y E).card := by
  classical
  have h1 : ∀ ℓ ∈ radialLineSet K E T,
      radialMult K E T ℓ =
        ∑ y ∈ T, if ℓ ∈ AffineSubspace.radialProjFinset K y E then 1 else 0 := by
    intro ℓ _
    rw [radialMult_def, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hyT ↦ ?_
  rw [← Finset.card_filter]
  have hsub : AffineSubspace.radialProjFinset K y E ⊆ radialLineSet K E T := fun ℓ hℓ ↦
    (mem_radialLineSet_iff K E T ℓ).mpr ⟨y, hyT, hℓ⟩
  have hfilt :
      (radialLineSet K E T).filter (fun ℓ ↦ ℓ ∈ AffineSubspace.radialProjFinset K y E) =
        AffineSubspace.radialProjFinset K y E :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
  rw [hfilt]

/-- Real upper bound `∑ ℓ ∈ radialLineSet K E T, radialMult K E T ℓ ≤ M * |T|` whenever every
`y ∈ T` has `|π^y_K(E)| ≤ M`. -/
theorem sum_radialMult_le_mul (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (E T : Finset V) {M : ℝ}
    (hT : ∀ y ∈ T, ((AffineSubspace.radialProjFinset K y E).card : ℝ) ≤ M) :
    (∑ ℓ ∈ radialLineSet K E T, (radialMult K E T ℓ : ℝ)) ≤ M * (T.card : ℝ) := by
  rw [← Nat.cast_sum, sum_radialMult_eq, Nat.cast_sum]
  calc ∑ y ∈ T, ((AffineSubspace.radialProjFinset K y E).card : ℝ)
      ≤ ∑ _y ∈ T, M := Finset.sum_le_sum hT
    _ = M * (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Weighted incidence identity:
`∑ ℓ ∈ radialLineSet K E T, e(ℓ) * t*(ℓ) = ∑ y ∈ T, (|E \ {y}| + 1_{y ∈ E} * |π^y_K(E)|)`. -/
theorem sum_pointCount_mul_radialMult_eq (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] [DecidableEq V] (E T : Finset V) [DecidablePred (· ∈ E)] :
    ∑ ℓ ∈ radialLineSet K E T, ℓ.pointCount E * radialMult K E T ℓ =
      ∑ y ∈ T, ((E.erase y).card +
        if y ∈ E then (AffineSubspace.radialProjFinset K y E).card else 0) := by
  classical
  have h1 : ∀ ℓ ∈ radialLineSet K E T,
      ℓ.pointCount E * radialMult K E T ℓ =
        ∑ y ∈ T, if ℓ ∈ AffineSubspace.radialProjFinset K y E then ℓ.pointCount E else 0 := by
    intro ℓ _
    rw [radialMult_def, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hyT ↦ ?_
  have hsub : AffineSubspace.radialProjFinset K y E ⊆ radialLineSet K E T := fun ℓ hℓ ↦
    (mem_radialLineSet_iff K E T ℓ).mpr ⟨y, hyT, hℓ⟩
  have hsum_y :
      (∑ ℓ ∈ radialLineSet K E T,
          if ℓ ∈ AffineSubspace.radialProjFinset K y E then ℓ.pointCount E else 0) =
        ∑ ℓ ∈ AffineSubspace.radialProjFinset K y E, ℓ.pointCount E := by
    rw [← Finset.sum_filter]
    have hfilt :
        (radialLineSet K E T).filter (fun ℓ ↦ ℓ ∈ AffineSubspace.radialProjFinset K y E) =
          AffineSubspace.radialProjFinset K y E :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
    rw [hfilt]
  rw [hsum_y]
  have hpart := AffineSubspace.sum_pointCount_erase_radialProjFinset K y E
  have hpt : ∀ ℓ ∈ AffineSubspace.radialProjFinset K y E,
      ℓ.pointCount E = ℓ.pointCount (E.erase y) + (if y ∈ E then 1 else 0) := by
    intro ℓ hℓ
    obtain ⟨hLine, hyℓ, x, hxE, hxy, hxℓ⟩ :=
      (AffineSubspace.mem_radialProjFinset_iff K y E ℓ).mp hℓ
    have her := AffineSubspace.pointCount_erase_eq_sub_ite (K := K) hyℓ E
    split_ifs at her ⊢ with hyE
    · have hge1 : 1 ≤ ℓ.pointCount E := by
        rw [AffineSubspace.pointCount_def, Finset.one_le_card]
        exact ⟨y, Finset.mem_filter.mpr ⟨hyE, hyℓ⟩⟩
      omega
    · omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hpart, Finset.sum_const, smul_eq_mul]
  split_ifs <;> simp

/-- Weighted radial-incidence lower bound: whenever `2 ≤ E.card`,
`E.card * T.card ≤ ∑ ℓ ∈ radialLineSet K E T, ℓ.pointCount E * radialMult K E T ℓ`. -/
theorem card_mul_le_sum_pointCount_mul_radialMult (K : Type*) [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] {E : Finset V} (hE : 2 ≤ E.card) (T : Finset V) :
    E.card * T.card ≤ ∑ ℓ ∈ radialLineSet K E T, ℓ.pointCount E * radialMult K E T ℓ := by
  classical
  rw [sum_pointCount_mul_radialMult_eq, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hyE
  · have her_card : (E.erase y).card = E.card - 1 := Finset.card_erase_of_mem hyE
    have hne : (E.erase y).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hrad_pos : 1 ≤ (AffineSubspace.radialProjFinset K y E).card := by
      rw [AffineSubspace.radialProjFinset_def, Finset.one_le_card]
      exact ⟨line[K, y, x], Finset.mem_image_of_mem _ hx⟩
    omega
  · rw [Finset.erase_eq_self.mpr hyE, add_zero]

/-- Second moment upper bound for radial multiplicities:
`∑ ℓ ∈ radialLineSet K E T, radialMult K E T ℓ ^ 2 ≤ ∑ y ∈ T, |π^y_K(E)| + |T| * (|T| - 1)`. -/
theorem sum_radialMult_sq_le (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (E T : Finset V) :
    ∑ ℓ ∈ radialLineSet K E T, radialMult K E T ℓ ^ 2 ≤
      (∑ y ∈ T, (AffineSubspace.radialProjFinset K y E).card) + T.card * (T.card - 1) := by
  have hsq : ∀ n : ℕ, n ^ 2 = n + n * (n - 1) := fun n ↦ by
    cases n with
    | zero => simp
    | succ k => simp; ring
  simp_rw [hsq, Finset.sum_add_distrib, sum_radialMult_eq]
  refine Nat.add_le_add_left ?_ _
  have hL : ∀ ℓ ∈ radialLineSet K E T, ℓ.IsLine := fun _ hℓ ↦ isLine_of_mem_radialLineSet hℓ
  refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans
    (AffineSubspace.sum_pointCount_mul_sub_one_le T hL)
  have hle := radialMult_le_pointCount K E T ℓ
  exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)

/-- Second moment bound on heavy radial lines (`2 ≤ radialMult K E T ℓ`):
`∑ ℓ ∈ (radialLineSet K E T).filter (2 ≤ radialMult), t*(ℓ)^2 ≤ 2 * (|T| * (|T| - 1))`. -/
theorem sum_radialMult_sq_filter_two_le (K : Type*) [DivisionRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (E T : Finset V) :
    ∑ ℓ ∈ (radialLineSet K E T).filter (fun ℓ ↦ 2 ≤ radialMult K E T ℓ),
        radialMult K E T ℓ ^ 2 ≤
      2 * (T.card * (T.card - 1)) := by
  let L₂ := (radialLineSet K E T).filter fun ℓ ↦ 2 ≤ radialMult K E T ℓ
  have hL₂ : ∀ ℓ ∈ L₂, ℓ.IsLine := fun ℓ hℓ ↦
    isLine_of_mem_radialLineSet (Finset.mem_of_mem_filter ℓ hℓ)
  calc ∑ ℓ ∈ L₂, radialMult K E T ℓ ^ 2
      ≤ ∑ ℓ ∈ L₂, 2 * (ℓ.pointCount T * (ℓ.pointCount T - 1)) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have h2 : 2 ≤ radialMult K E T ℓ := (Finset.mem_filter.mp hℓ).2
        have hle := radialMult_le_pointCount K E T ℓ
        have hm2 :
            radialMult K E T ℓ ^ 2 ≤ 2 * (radialMult K E T ℓ * (radialMult K E T ℓ - 1)) := by
          obtain ⟨m, hm⟩ : ∃ m, radialMult K E T ℓ = m + 2 := ⟨radialMult K E T ℓ - 2, by omega⟩
          rw [hm, show m + 2 - 1 = m + 1 by omega]
          nlinarith
        exact hm2.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)))
    _ = 2 * ∑ ℓ ∈ L₂, ℓ.pointCount T * (ℓ.pointCount T - 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (T.card * (T.card - 1)) :=
        Nat.mul_le_mul_left 2 (AffineSubspace.sum_pointCount_mul_sub_one_le T hL₂)

end RadialMultiplicity

/-! ### 3. Gaussian Binomial Formulas and Upper Bounds -/

section GaussianBinomial

/-- Closed-form polynomial identity `(q - 1) * qBinom q d 1 = q ^ d - 1` for `q ≥ 1`. -/
theorem mul_qBinom_one_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    (q - 1) * qBinom q d 1 = q ^ d - 1 := by
  induction d with
  | zero =>
    rw [qBinom_one_right, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.sub_self]
  | succ d ih =>
    rw [qBinom_one_right, Finset.sum_range_succ, ← qBinom_one_right, mul_add, ih]
    have hpow : 1 ≤ q ^ d := Nat.one_le_pow d q hq
    zify [hq, hpow, Nat.one_le_pow (d + 1) q hq]
    ring

/-- Real division formula `(qBinom q d 1 : ℝ) = (q ^ d - 1) / (q - 1)` for `q ≥ 2`. -/
theorem cast_qBinom_one_eq_div {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    ((qBinom q d 1 : ℕ) : ℝ) = ((q : ℝ) ^ d - 1) / ((q : ℝ) - 1) := by
  have h1 : 1 ≤ q := by omega
  have hq_ne : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqbc : ((qBinom q d 1 : ℕ) : ℝ) = qBinom (q : ℝ) d 1 :=
    RingHom.map_qBinom (Nat.castRingHom ℝ) q d 1
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (mul_qBinom_one_eq_pow_sub_one h1 d)
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub (Nat.one_le_pow d q h1), Nat.cast_pow,
    Nat.cast_one] at hnat
  rw [hqbc] at hnat ⊢
  exact (eq_div_iff hq_ne).mpr (by linarith)

/-- Strict upper bound `((qBinom q d 1 : ℕ) : ℝ) < 2 * q ^ (d - 1)` for all `q ≥ 2` and `d ≥ 1`. -/
theorem cast_qBinom_one_lt_two_mul_pow {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ((qBinom q d 1 : ℕ) : ℝ) < 2 * (q : ℝ) ^ (d - 1) := by
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hdiv := cast_qBinom_one_eq_div hq d
  have hqbc : ((qBinom q d 1 : ℕ) : ℝ) = qBinom (q : ℝ) d 1 :=
    RingHom.map_qBinom (Nat.castRingHom ℝ) q d 1
  rw [hqbc] at hdiv ⊢
  rw [hdiv, div_lt_iff₀ hpos]
  have hd_eq : (q : ℝ) ^ d = (q : ℝ) * (q : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ']
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (d - 1) := by positivity
  rw [hd_eq]
  nlinarith

end GaussianBinomial

/-! ### 4. Open Conjectures and Affine-Subspace Sharpness -/

section ConjecturesAndSharpness

/-- Supercritical Hausdorff-dimension radial projection conjecture in `ℝ^d`, re-exported from
`EuclideanSpace.SupercriticalRadialProjConjecture`. -/
abbrev supercriticalRadialConjecture : Prop :=
  EuclideanSpace.SupercriticalRadialProjConjecture

/-- Liu–Orponen subcritical radial projection conjecture in `ℝ^d`, re-exported from
`EuclideanSpace.LiuOrponenConjecture`. -/
abbrev liuOrponenRadialConjecture : Prop :=
  EuclideanSpace.LiuOrponenConjecture

universe u v

/-- Finite-field exceptional radial projection conjecture, re-exported from
`AffineSubspace.FiniteFieldRadialProjConjecture`. -/
abbrev finiteFieldRadialConjecture : Prop :=
  AffineSubspace.FiniteFieldRadialProjConjecture.{u, v}

/-- Prime-field linear-size (`|E| ≪ p`) radial projection conjecture, re-exported from
`AffineSubspace.PrimeFieldLinearRadialProjConjecture`. -/
abbrev primeFieldLinearRadialConjecture : Prop :=
  AffineSubspace.PrimeFieldLinearRadialProjConjecture.{u}

/-- Continuous affine-subspace sharpness bound: if `E ⊆ ℝ^d` lies in a `k`-dimensional affine
subspace `F` (`k ≥ 1`), then `dimH (π^y(E)) ≤ k - 1` for every `y ∈ F`. -/
theorem dimH_radialProj_le_pred_of_subset_subspace {d k : ℕ} (hk : 1 ≤ k)
    {F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ F.direction = k) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hEF : E ⊆ (F : Set (EuclideanSpace ℝ (Fin d)))) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ F) :
    dimH (EuclideanSpace.radialProjSet y E) ≤ ((k - 1 : ℕ) : ℝ≥0∞) :=
  EuclideanSpace.dimH_radialProjSet_le_pred_of_subset_affineSubspace hk hdim hEF hy

/-- Finite-field affine-subspace sharpness bound: if `E ⊆ V` lies in a finite-dimensional affine
subspace `S` of `F`-dimension `k` over a finite field `F` and `y ∈ S`, then
`|π^y_F(E)| ≤ qBinom |F| k 1`. -/
theorem card_radialProj_le_qBinom_of_subset_affineSubspace {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {k : ℕ} {S : AffineSubspace F V}
    [FiniteDimensional F S.direction] (hdim : Module.finrank F S.direction = k) {E : Finset V}
    (hES : (E : Set V) ⊆ (S : Set V)) {y : V} (hy : y ∈ S) :
    (AffineSubspace.radialProjFinset F y E).card ≤ qBinom (Fintype.card F) k 1 := by
  classical
  let b := Module.finBasis F S.direction
  let _ : Fintype S.direction := Module.fintypeOfFintype b
  let dirMap : AffineSubspace F V → Submodule F S.direction := fun ℓ ↦
    ℓ.direction.comap S.direction.subtype
  have hmem_S : ∀ ℓ ∈ AffineSubspace.radialProjFinset F y E, ℓ ≤ S := by
    intro ℓ hℓ
    obtain ⟨hLine, hyℓ, x, hxE, hxy, hxℓ⟩ :=
      (AffineSubspace.mem_radialProjFinset_iff F y E ℓ).mp hℓ
    rw [← hLine.eq_affineSpan_pair hyℓ hxℓ hxy.symm]
    exact affineSpan_le.mpr (Set.pair_subset hy (hES hxE))
  have hfin1 : ∀ ℓ ∈ AffineSubspace.radialProjFinset F y E,
      Module.finrank F (dirMap ℓ) = 1 := by
    intro ℓ hℓ
    have hle : ℓ.direction ≤ S.direction := AffineSubspace.direction_le (hmem_S ℓ hℓ)
    have hLine : ℓ.IsLine := ((AffineSubspace.mem_radialProjFinset_iff F y E ℓ).mp hℓ).1
    let e : dirMap ℓ ≃ₗ[F] ℓ.direction :=
      { toFun := fun v ↦ ⟨v.1.1, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun w ↦ ⟨⟨w.1, hle w.2⟩, w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq.trans hLine.finrank_direction
  have hinj : Set.InjOn dirMap (AffineSubspace.radialProjFinset F y E) := by
    intro ℓ₁ h₁ ℓ₂ h₂ heq
    have hle₁ : ℓ₁.direction ≤ S.direction := AffineSubspace.direction_le (hmem_S ℓ₁ h₁)
    have hle₂ : ℓ₂.direction ≤ S.direction := AffineSubspace.direction_le (hmem_S ℓ₂ h₂)
    have hdir : ℓ₁.direction = ℓ₂.direction := by
      ext v
      constructor
      · intro hv
        have hm : (⟨v, hle₁ hv⟩ : S.direction) ∈ dirMap ℓ₁ := hv
        rw [heq] at hm
        exact hm
      · intro hv
        have hm : (⟨v, hle₂ hv⟩ : S.direction) ∈ dirMap ℓ₂ := hv
        rw [← heq] at hm
        exact hm
    have hy₁ : y ∈ ℓ₁ := ((AffineSubspace.mem_radialProjFinset_iff F y E ℓ₁).mp h₁).2.1
    have hy₂ : y ∈ ℓ₂ := ((AffineSubspace.mem_radialProjFinset_iff F y E ℓ₂).mp h₂).2.1
    exact AffineSubspace.ext_of_direction_eq hdir ⟨y, hy₁, hy₂⟩
  calc (AffineSubspace.radialProjFinset F y E).card
      ≤ (Finset.univ.filter fun W : Submodule F S.direction ↦ Module.finrank F W = 1).card := by
        refine Finset.card_le_card_of_injOn dirMap (fun ℓ hℓ ↦ ?_) hinj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin1 ℓ hℓ⟩
    _ = qBinom (Fintype.card F) (Module.finrank F S.direction) 1 := Submodule.card_finrank_eq 1
    _ = qBinom (Fintype.card F) k 1 := by rw [hdim]

end ConjecturesAndSharpness

end Papers.arxiv_2205_07431
