module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Defs

/-!
# Core Definitions for Grassmannian Frames

Set-based pairwise coherence, $\alpha$-neighbors, isolated, isolable, and deficient vectors of
finite unit-norm sets in real inner product spaces, together with their foundational
characterization and subset APIs.

## Main declarations

* Set-based coherence (`Papers.arxiv_2202_07062`): `setCoherence`, `setCoherence_def`,
  `setCoherence_nonneg`, `setCoherence_le_one`, `norm_inner_le_setCoherence`,
  `setCoherence_le_iff`, `setCoherence_le_iff_of_two_le`, `exists_norm_inner_eq_setCoherence`,
  `setCoherence_eq_zero_of_card_le_one`, `setCoherence_subset_le`,
  `setCoherence_image_eq_of_injOn`, `setCoherence_image_univ_eq_of_injective`,
  `setCoherence_sdiff_eq_of_subset_isolated`.
* Neighborhoods, isolation, isolability, and deficiency (`Papers.arxiv_2202_07062`):
  `alphaNeighbors`, `alphaNeighbors_def`, `mem_alphaNeighbors_iff`, `alphaNeighbors_subset`,
  `not_mem_alphaNeighbors_self_of_lt_one`, `card_alphaNeighbors_le_card_erase`, `IsIsolated`,
  `isIsolated_def`, `isIsolated_iff`, `isIsolated_iff_forall_mem_erase`, `isolatedVectors`,
  `isolatedVectors_def`, `mem_isolatedVectors_iff`, `isolatedVectors_subset`, `IsIsolable`,
  `isIsolable_def`, `isIsolable_iff`, `isIsolable_iff_forall_mem_erase`, `isolableVectors`,
  `isolableVectors_def`, `mem_isolableVectors_iff`, `isolableVectors_subset`,
  `IsIsolated.isIsolable`, `isolatedVectors_subset_isolableVectors`,
  `not_mem_erase_of_forall_norm_inner_lt`, `insert_erase_card_eq_of_forall_norm_inner_lt`,
  `IsDeficient`, `isDeficient_def`, `isDeficient_iff`, `IsIsolated.isDeficient_of_lt_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Abstract and
Section 3, lines 170–186):
* Section 3 definitions (`\alpha`-neighbors, isolated, isolable, deficient vectors):
  `alphaNeighbors`, `IsIsolated`, `isolatedVectors`, `IsIsolable`, `isolableVectors`,
  `IsDeficient`, `IsIsolated.isIsolable`, `IsIsolated.isDeficient_of_lt_one`.

## Formalization Notes

* Abstract (line 79) writes "no unit vectors $x'$ arbitrarily close to $x$"; the intended
  existential quantifier ("there exist unit vectors $x'$ arbitrarily close to $x$") matches
  Section 3 and every proof in the paper.
* Section 3 Definition (line 180) states that $x'$ is an isolated vector of
  $(X \setminus \{x\}) \cup \{x'\}$, which requires inner products strictly below
  $\mathrm{coh}((X \setminus \{x\}) \cup \{x'\})$ rather than $\mathrm{coh}(X)$. All proofs in
  the paper (lines 195, 219, 224, 237, 255, 294) use the condition
  $|\langle x', y \rangle| < \mathrm{coh}(X)$ for all $y \in X \setminus \{x\}$; indeed, if
  $X = \{x, y\}$ has $\mathrm{coh}(X) > 0$, then no unit perturbation $x'$ can be isolated in
  $\{x', y\}$. We formalize `IsIsolable` using `< setCoherence X`, matching the abstract and all
  proofs.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Set-Based Coherence -/

section SetCoherence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise coherence of a finite subset `X : Finset E`, defined via `FiniteFrame.coherence` on
the subtype embedding `Subtype.val : X → E`. -/
def setCoherence (X : Finset E) : ℝ :=
  coherence ℝ (Subtype.val : X → E)

/-- Definitional equation for `setCoherence`. -/
theorem setCoherence_def (X : Finset E) :
    setCoherence X = coherence ℝ (Subtype.val : X → E) := rfl

/-- Set-based coherence is nonnegative. -/
theorem setCoherence_nonneg (X : Finset E) : 0 ≤ setCoherence X :=
  coherence_nonneg (Subtype.val : X → E)

/-- Every finite set of unit vectors has coherence at most `1`. -/
theorem setCoherence_le_one {X : Finset E} (hX : ∀ x ∈ X, ‖x‖ = 1) :
    setCoherence X ≤ 1 :=
  coherence_le_one (isUnitNorm_iff.mpr fun x ↦ hX x.1 x.2)

/-- For any two distinct elements `x, y ∈ X`, `‖⟪x, y⟫_ℝ‖ ≤ setCoherence X`. -/
theorem norm_inner_le_setCoherence {X : Finset E} {x y : E} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) :
    ‖⟪x, y⟫_ℝ‖ ≤ setCoherence X :=
  norm_inner_le_coherence (Subtype.val : X → E) (i := ⟨x, hx⟩) (j := ⟨y, hy⟩)
    (fun h ↦ hxy (congrArg Subtype.val h))

/-- For `C ≥ 0`, `setCoherence X ≤ C` if and only if every distinct pair `x ≠ y` in `X`
satisfies `‖⟪x, y⟫_ℝ‖ ≤ C`. -/
theorem setCoherence_le_iff {X : Finset E} {C : ℝ} (hC : 0 ≤ C) :
    setCoherence X ≤ C ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖⟪x, y⟫_ℝ‖ ≤ C := by
  rw [setCoherence_def, coherence_le_iff hC]
  refine ⟨fun h x hx y hy hxy ↦ h ⟨x, hx⟩ ⟨y, hy⟩ (fun heq ↦ hxy (congrArg Subtype.val heq)),
    fun h i j hij ↦ h i.1 i.2 j.1 j.2 (fun heq ↦ hij (Subtype.ext heq))⟩

/-- When `2 ≤ X.card`, `setCoherence X ≤ C` if and only if every distinct pair `x ≠ y` in `X`
satisfies `‖⟪x, y⟫_ℝ‖ ≤ C`, without requiring `0 ≤ C`. -/
theorem setCoherence_le_iff_of_two_le {X : Finset E} (hcard : 2 ≤ X.card) {C : ℝ} :
    setCoherence X ≤ C ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖⟪x, y⟫_ℝ‖ ≤ C := by
  have hnt : Nontrivial X :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp only [Fintype.card_coe]; omega)
  rw [setCoherence_def, coherence_le_iff_of_nontrivial]
  refine ⟨fun h x hx y hy hxy ↦ h ⟨x, hx⟩ ⟨y, hy⟩ (fun heq ↦ hxy (congrArg Subtype.val heq)),
    fun h i j hij ↦ h i.1 i.2 j.1 j.2 (fun heq ↦ hij (Subtype.ext heq))⟩

/-- When `2 ≤ X.card`, `setCoherence X` is attained by some distinct pair `x, y ∈ X`. -/
theorem exists_norm_inner_eq_setCoherence {X : Finset E} (hcard : 2 ≤ X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ‖⟪x, y⟫_ℝ‖ = setCoherence X := by
  have hnt : Nontrivial X :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp only [Fintype.card_coe]; omega)
  obtain ⟨i, j, hij, hmax⟩ := exists_norm_inner_eq_coherence (𝕜 := ℝ) (Subtype.val : X → E)
  exact ⟨i.1, i.2, j.1, j.2, fun heq ↦ hij (Subtype.ext heq), hmax⟩

/-- A set of cardinality at most `1` has coherence `0`. -/
theorem setCoherence_eq_zero_of_card_le_one {X : Finset E} (hcard : X.card ≤ 1) :
    setCoherence X = 0 :=
  coherence_eq_zero_of_card_le_one (by simpa using hcard) (Subtype.val : X → E)

/-- Monotonicity of set coherence under inclusion `Y ⊆ X`. -/
theorem setCoherence_subset_le {Y X : Finset E} (hYX : Y ⊆ X) :
    setCoherence Y ≤ setCoherence X :=
  (setCoherence_le_iff (setCoherence_nonneg X)).mpr fun _ hx _ hy hxy ↦
    norm_inner_le_setCoherence (hYX hx) (hYX hy) hxy

/-- Invariance of set coherence under a map `f : E → F` that is injective on `X` and preserves
inner-product magnitudes on distinct elements of `X`. -/
theorem setCoherence_image_eq_of_injOn {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [DecidableEq F] {X : Finset E} {f : E → F} (hinj : Set.InjOn f X)
    (hinner : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖⟪f x, f y⟫_ℝ‖ = ‖⟪x, y⟫_ℝ‖) :
    setCoherence (X.image f) = setCoherence X := by
  refine le_antisymm ?_ ?_
  · refine (setCoherence_le_iff (setCoherence_nonneg X)).mpr fun a ha b hb hab ↦ ?_
    rw [Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hxy : x ≠ y := fun h ↦ hab (congrArg f h)
    rw [hinner x hx y hy hxy]
    exact norm_inner_le_setCoherence hx hy hxy
  · refine (setCoherence_le_iff (setCoherence_nonneg (X.image f))).mpr fun x hx y hy hxy ↦ ?_
    rw [← hinner x hx y hy hxy]
    exact norm_inner_le_setCoherence (Finset.mem_image_of_mem f hx)
      (Finset.mem_image_of_mem f hy) (hinj.ne hx hy hxy)

/-- For an injective finite family `Φ : ι → E`, the set coherence of its image equals
`coherence ℝ Φ`. -/
theorem setCoherence_image_univ_eq_of_injective {ι : Type*} [Fintype ι] [DecidableEq E]
    {Φ : ι → E} (hΦ : Function.Injective Φ) :
    setCoherence ((Finset.univ : Finset ι).image Φ) = coherence ℝ Φ := by
  refine le_antisymm ?_ ?_
  · refine (setCoherence_le_iff (coherence_nonneg Φ)).mpr fun x hx y hy hxy ↦ ?_
    rw [Finset.mem_image] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    exact norm_inner_le_coherence Φ (fun hij ↦ hxy (congrArg Φ hij))
  · refine (coherence_le_iff (setCoherence_nonneg _)).mpr fun i j hij ↦ ?_
    exact norm_inner_le_setCoherence (Finset.mem_image_of_mem Φ (Finset.mem_univ i))
      (Finset.mem_image_of_mem Φ (Finset.mem_univ j)) (hΦ.ne hij)

/-- Removing any finset `Z` whose elements in `X` are isolated in `X` preserves `setCoherence`
(`Z` need not be assumed a subset of `X`, as elements outside `X` do not affect `X \ Z`). -/
theorem setCoherence_sdiff_eq_of_subset_isolated [DecidableEq E] {X Z : Finset E}
    (hiso : ∀ z ∈ Z, ∀ y ∈ X.erase z, ‖⟪z, y⟫_ℝ‖ < setCoherence X) :
    setCoherence (X \ Z) = setCoherence X := by
  refine le_antisymm (setCoherence_subset_le Finset.sdiff_subset) ?_
  rcases eq_or_lt_of_le (setCoherence_nonneg X) with hc0 | hc_pos
  · rw [← hc0]
    exact setCoherence_nonneg _
  · have hcard : 2 ≤ X.card := by
      by_contra hlt
      have hc0 : setCoherence X = 0 := setCoherence_eq_zero_of_card_le_one (by omega)
      linarith
    obtain ⟨u, hu, v, hv, huv, hmax⟩ := exists_norm_inner_eq_setCoherence hcard
    have huZ : u ∉ Z := fun huZ ↦ by
      have hv_er : v ∈ X.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      exact absurd hmax (hiso u huZ v hv_er).ne
    have hvZ : v ∉ Z := fun hvZ ↦ by
      have hu_er : u ∈ X.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
      have hlt := hiso v hvZ u hu_er
      rw [norm_inner_symm] at hlt
      exact absurd hmax hlt.ne
    exact hmax.symm.trans_le (norm_inner_le_setCoherence
      (Finset.mem_sdiff.mpr ⟨hu, huZ⟩) (Finset.mem_sdiff.mpr ⟨hv, hvZ⟩) huv)

end SetCoherence

/-! ### $\alpha$-Neighbors, Isolation, Isolability, and Deficiency -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of `α`-neighbors of `x` in `Y`, namely `{y ∈ Y | ‖⟪x, y⟫_ℝ‖ = α}`. -/
def alphaNeighbors (Y : Finset E) (α : ℝ) (x : E) : Finset E :=
  by classical exact Y.filter fun y ↦ ‖⟪x, y⟫_ℝ‖ = α

/-- Definitional equation for `alphaNeighbors`. -/
theorem alphaNeighbors_def (Y : Finset E) (α : ℝ) (x : E) :
    alphaNeighbors Y α x = by classical exact Y.filter fun y ↦ ‖⟪x, y⟫_ℝ‖ = α :=
  rfl

/-- Membership characterization for `alphaNeighbors`. -/
@[simp, grind =]
theorem mem_alphaNeighbors_iff {Y : Finset E} {α : ℝ} {x y : E} :
    y ∈ alphaNeighbors Y α x ↔ y ∈ Y ∧ ‖⟪x, y⟫_ℝ‖ = α := by
  classical
  rw [alphaNeighbors_def, Finset.mem_filter]

/-- `alphaNeighbors Y α x` is a subset of `Y`. -/
theorem alphaNeighbors_subset {Y : Finset E} {α : ℝ} {x : E} :
    alphaNeighbors Y α x ⊆ Y :=
  fun _ hy ↦ (mem_alphaNeighbors_iff.mp hy).1

/-- A unit vector `x` cannot be its own `α`-neighbor when `α < 1`. -/
theorem not_mem_alphaNeighbors_self_of_lt_one {Y : Finset E} {α : ℝ} {x : E}
    (hx : ‖x‖ = 1) (hα : α < 1) :
    x ∉ alphaNeighbors Y α x := by
  intro hmem
  have heq := (mem_alphaNeighbors_iff.mp hmem).2
  rw [real_inner_self_eq_norm_sq, hx, one_pow, norm_one] at heq
  linarith

/-- For a unit vector `x` and `α < 1`, `(alphaNeighbors Y α x).card ≤ (Y.erase x).card`. -/
theorem card_alphaNeighbors_le_card_erase [DecidableEq E] {Y : Finset E} {α : ℝ} {x : E}
    (hx : ‖x‖ = 1) (hα : α < 1) :
    (alphaNeighbors Y α x).card ≤ (Y.erase x).card :=
  Finset.card_le_card (Finset.subset_erase.mpr
    ⟨alphaNeighbors_subset, not_mem_alphaNeighbors_self_of_lt_one hx hα⟩)

/-- A vector `x` is isolated in `X` if `‖⟪x, y⟫_ℝ‖ < setCoherence X` for every `y ∈ X` with
`y ≠ x`. -/
def IsIsolated (X : Finset E) (x : E) : Prop :=
  ∀ y ∈ X, y ≠ x → ‖⟪x, y⟫_ℝ‖ < setCoherence X

/-- Definitional equation for `IsIsolated`. -/
theorem isIsolated_def (X : Finset E) (x : E) :
    IsIsolated X x = (∀ y ∈ X, y ≠ x → ‖⟪x, y⟫_ℝ‖ < setCoherence X) := rfl

/-- Characterization of `IsIsolated`. -/
@[simp, grind =]
theorem isIsolated_iff {X : Finset E} {x : E} :
    IsIsolated X x ↔ ∀ y ∈ X, y ≠ x → ‖⟪x, y⟫_ℝ‖ < setCoherence X := Iff.rfl

/-- Equivalence characterizing `IsIsolated` in terms of `X.erase x`. -/
theorem isIsolated_iff_forall_mem_erase [DecidableEq E] {X : Finset E} {x : E} :
    IsIsolated X x ↔ ∀ y ∈ X.erase x, ‖⟪x, y⟫_ℝ‖ < setCoherence X := by
  simp only [isIsolated_iff, Finset.mem_erase, and_imp]
  exact ⟨fun h y hyx hy ↦ h y hy hyx, fun h y hy hyx ↦ h y hyx hy⟩

/-- The finset of isolated vectors belonging to `X`. -/
def isolatedVectors (X : Finset E) : Finset E :=
  by classical exact X.filter fun x ↦ IsIsolated X x

/-- Definitional equation for `isolatedVectors`. -/
theorem isolatedVectors_def (X : Finset E) :
    isolatedVectors X = by classical exact X.filter fun x ↦ IsIsolated X x := rfl

/-- Membership characterization for `isolatedVectors`. -/
@[simp, grind =]
theorem mem_isolatedVectors_iff {X : Finset E} {x : E} :
    x ∈ isolatedVectors X ↔ x ∈ X ∧ IsIsolated X x := by
  classical
  rw [isolatedVectors_def, Finset.mem_filter]

/-- `isolatedVectors X` is a subset of `X`. -/
theorem isolatedVectors_subset {X : Finset E} : isolatedVectors X ⊆ X :=
  fun _ hx ↦ (mem_isolatedVectors_iff.mp hx).1

/-- A vector `x` is isolable in `X` if for every `ε > 0`, there is a unit vector `x'` with
`‖x - x'‖ < ε` and `‖⟪x', y⟫_ℝ‖ < setCoherence X` for every `y ∈ X` with `y ≠ x`. -/
def IsIsolable (X : Finset E) (x : E) : Prop :=
  ∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧
    ∀ y ∈ X, y ≠ x → ‖⟪x', y⟫_ℝ‖ < setCoherence X

/-- Definitional equation for `IsIsolable`. -/
theorem isIsolable_def (X : Finset E) (x : E) :
    IsIsolable X x =
      (∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧
        ∀ y ∈ X, y ≠ x → ‖⟪x', y⟫_ℝ‖ < setCoherence X) := rfl

/-- Characterization of `IsIsolable`. -/
@[simp, grind =]
theorem isIsolable_iff {X : Finset E} {x : E} :
    IsIsolable X x ↔
      ∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧
        ∀ y ∈ X, y ≠ x → ‖⟪x', y⟫_ℝ‖ < setCoherence X := Iff.rfl

/-- Equivalence characterizing `IsIsolable` in terms of `X.erase x`. -/
theorem isIsolable_iff_forall_mem_erase [DecidableEq E] {X : Finset E} {x : E} :
    IsIsolable X x ↔
      ∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧
        ∀ y ∈ X.erase x, ‖⟪x', y⟫_ℝ‖ < setCoherence X := by
  simp only [isIsolable_iff, Finset.mem_erase, and_imp]
  refine forall₂_congr fun ε _ ↦ exists_congr fun x' ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h y hyx hy ↦ h y hy hyx, fun h y hy hyx ↦ h y hyx hy⟩

/-- The finset of isolable vectors belonging to `X`. -/
def isolableVectors (X : Finset E) : Finset E :=
  by classical exact X.filter fun x ↦ IsIsolable X x

/-- Definitional equation for `isolableVectors`. -/
theorem isolableVectors_def (X : Finset E) :
    isolableVectors X = by classical exact X.filter fun x ↦ IsIsolable X x := rfl

/-- Membership characterization for `isolableVectors`. -/
@[simp, grind =]
theorem mem_isolableVectors_iff {X : Finset E} {x : E} :
    x ∈ isolableVectors X ↔ x ∈ X ∧ IsIsolable X x := by
  classical
  rw [isolableVectors_def, Finset.mem_filter]

/-- `isolableVectors X` is a subset of `X`. -/
theorem isolableVectors_subset {X : Finset E} : isolableVectors X ⊆ X :=
  fun _ hx ↦ (mem_isolableVectors_iff.mp hx).1

/-- Any isolated unit vector is isolable (taking `x' = x`). -/
theorem IsIsolated.isIsolable {X : Finset E} {x : E} (hiso : IsIsolated X x) (hx : ‖x‖ = 1) :
    IsIsolable X x :=
  fun _ hε ↦ ⟨x, hx, by simpa using hε, fun y hy hyx ↦ hiso y hy hyx⟩

/-- Every isolated vector of a unit-norm set is isolable. -/
theorem isolatedVectors_subset_isolableVectors {X : Finset E} (hX : ∀ y ∈ X, ‖y‖ = 1) :
    isolatedVectors X ⊆ isolableVectors X := fun x hx ↦ by
  obtain ⟨hxX, hiso⟩ := mem_isolatedVectors_iff.mp hx
  exact mem_isolableVectors_iff.mpr ⟨hxX, hiso.isIsolable (hX x hxX)⟩

/-- A unit vector `x'` whose inner-product magnitudes with all elements of `X.erase x` are
strictly less than `setCoherence X` (when `setCoherence X ≤ 1`) cannot belong to `X.erase x`. -/
theorem not_mem_erase_of_forall_norm_inner_lt [DecidableEq E] {X : Finset E} {x x' : E}
    (hcoh : setCoherence X ≤ 1) (hx' : ‖x'‖ = 1)
    (hlt : ∀ y ∈ X.erase x, ‖⟪x', y⟫_ℝ‖ < setCoherence X) :
    x' ∉ X.erase x := by
  intro hx'_mem
  have h1 := hlt x' hx'_mem
  rw [real_inner_self_eq_norm_sq, hx', one_pow, norm_one] at h1
  linarith

/-- Replacing `x ∈ X` by a unit vector `x'` whose inner-product magnitudes with `X.erase x` are
strictly less than `setCoherence X` (with `setCoherence X ≤ 1`) preserves cardinality. -/
theorem insert_erase_card_eq_of_forall_norm_inner_lt [DecidableEq E] {X : Finset E} {x x' : E}
    (hcoh : setCoherence X ≤ 1) (hx : x ∈ X) (hx' : ‖x'‖ = 1)
    (hlt : ∀ y ∈ X.erase x, ‖⟪x', y⟫_ℝ‖ < setCoherence X) :
    (insert x' (X.erase x)).card = X.card := by
  have hnot := not_mem_erase_of_forall_norm_inner_lt hcoh hx' hlt
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hx]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)

/-- A vector `x` is deficient in `X` if the `(setCoherence X)`-neighbors of `x` in `X` do not
span `E`. -/
def IsDeficient (X : Finset E) (x : E) : Prop :=
  Submodule.span ℝ (alphaNeighbors X (setCoherence X) x : Set E) ≠ ⊤

/-- Definitional equation for `IsDeficient`. -/
theorem isDeficient_def (X : Finset E) (x : E) :
    IsDeficient X x = (Submodule.span ℝ (alphaNeighbors X (setCoherence X) x : Set E) ≠ ⊤) :=
  rfl

/-- Characterization of `IsDeficient`. -/
@[simp, grind =]
theorem isDeficient_iff {X : Finset E} {x : E} :
    IsDeficient X x ↔ Submodule.span ℝ (alphaNeighbors X (setCoherence X) x : Set E) ≠ ⊤ :=
  Iff.rfl

/-- Every isolated unit vector in a set with coherence strictly below `1` is deficient (its set of
coherence neighbors is empty). -/
theorem IsIsolated.isDeficient_of_lt_one {X : Finset E} {x : E} (hiso : IsIsolated X x)
    (hx : ‖x‖ = 1) (hcoh : setCoherence X < 1) :
    IsDeficient X x := by
  have hemp : alphaNeighbors X (setCoherence X) x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyX, heq⟩ := mem_alphaNeighbors_iff.mp hy
    by_cases hyx : y = x
    · subst hyx
      rw [real_inner_self_eq_norm_sq, hx, one_pow, norm_one] at heq
      linarith
    · exact absurd heq (hiso y hyX hyx).ne
  rw [isDeficient_iff, hemp, Finset.coe_empty, Submodule.span_empty]
  intro hbot
  have hxmem : x ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
  rw [← hbot, Submodule.mem_bot] at hxmem
  rw [hxmem, norm_zero] at hx
  exact zero_ne_one hx

end CoreDefinitions

end Papers.arxiv_2202_07062
