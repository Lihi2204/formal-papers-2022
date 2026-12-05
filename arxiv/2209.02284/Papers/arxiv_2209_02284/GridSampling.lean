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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-!
# Grid Sampling Using $n$-Cubes

This module formalizes Section III.A of Xiao Tan and Dimos V. Dimarogonas,
"Compatibility checking of multiple control barrier functions for input constrained systems"
(`arXiv:2209.02284v1`).

We define $n$-cubes $B(\mathbf{x}, r)$ and regular lattices $P_{\mathrm{lattice}}(\mathbf{x}, r)$
in $\mathbb{R}^n$ (`Fin n → ℝ`), the bounding box $\mathrm{Bound}(\mathcal{S})$ of a compact
subset $\mathcal{S} \subset \mathbb{R}^n$, the grid sampling procedure (`gridPoints`,
`gridSampling`), finiteness of the sampled grid, the over-approximation property
$\mathcal{S} \subseteq \bigcup_{\mathbf{p} \in P} B(\mathbf{p}, r)$, and the stronger open-cover
property $\mathcal{S} \subseteq \mathrm{Int}(\bigcup_{\mathbf{p} \in P} B(\mathbf{p}, r))$
needed to produce an open neighborhood $\mathcal{D} \supseteq \mathcal{C}$ in the compatibility
verification analysis.

## Main declarations

* `Papers.arxiv_2209_02284.nCube`, `mem_nCube_iff_coord`, `mem_nCube_iff_abs_sub_le`,
  `mem_nCube_iff_norm_sub_le`, `isClosed_nCube`, `isCompact_nCube`, `convex_nCube`,
  `interior_nCube_eq`: closed $\ell_\infty$-cubes in `Fin n → ℝ` and their topological/convex API.
* `Papers.arxiv_2209_02284.latticePoints`, `Papers.arxiv_2209_02284.latticePointsNat`:
  regular integer lattice (intended mathematical definition) and natural-number lattice (literal
  formula from eq. (8)).
* `Papers.arxiv_2209_02284.coordMin`, `Papers.arxiv_2209_02284.coordMax`,
  `Papers.arxiv_2209_02284.boundingCenter`, `Papers.arxiv_2209_02284.boundingHyperrect`,
  `Papers.arxiv_2209_02284.boundBox`: coordinate extrema and bounding boxes.
* `Papers.arxiv_2209_02284.candLattice`, `Papers.arxiv_2209_02284.candLatticeNat`,
  `Papers.arxiv_2209_02284.gridPoints`, `Papers.arxiv_2209_02284.gridSampling`:
  candidate lattice and grid sampling algorithm output.
* `Papers.arxiv_2209_02284.finite_gridSampling`,
  `Papers.arxiv_2209_02284.subset_iUnion_nCube_gridPoints`,
  `Papers.arxiv_2209_02284.subset_interior_iUnion_nCube_gridPoints`:
  finiteness and (interior) covering guarantees for compact sets.

## Source correspondence

* Eq. (8): `latticePointsNat` (literal `ℕ` indices) and `latticePoints` (intended `ℤ` indices).
* Eq. (9): `nCube`.
* Algorithm 1: `coordMin`, `coordMax`, `boundingCenter`,
  `boundingHyperrect`, `boundBox`, `candLattice`, `gridPoints`, `gridSampling`.
* Proposition 2: `finite_candLattice`, `finite_gridPoints`,
  `finite_gridSampling`, `boundingHyperrect_subset_iUnion_nCube_candLattice`,
  `subset_iUnion_nCube_gridPoints`, `subset_interior_iUnion_nCube_gridPoints`.

## Formalization Notes

* Eq. (8) literally writes `a_i ∈ \mathbb{N}` instead of `a_i ∈ \mathbb{Z}`, which covers only
  one orthant around the center and breaks Proposition 2. Both `latticePointsNat` (`ℕ`) and
  `latticePoints` (`ℤ`, matching Figure 1) are defined here so the discrepancy can be
  demonstrated explicitly elsewhere.
-/

@[expose] public section

namespace Papers.arxiv_2209_02284

private lemma sum_smul_pi_single {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, c i • Pi.single i (1 : ℝ)) j = c j := by
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### $n$-cubes in $\mathbb{R}^n$ -/

/-- Closed $n$-cube centered at `x` with side length `r`, defined via canonical basis linear
combinations with coefficients in `[-1 / 2, 1 / 2]`. -/
def nCube {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ k : Fin n → ℝ, (∀ i, k i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
    y = x + ∑ i, (k i * r) • Pi.single i (1 : ℝ)}

/-- Unfolding identity for `nCube`. -/
theorem nCube_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    nCube x r = {y | ∃ k : Fin n → ℝ, (∀ i, k i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      y = x + ∑ i, (k i * r) • Pi.single i (1 : ℝ)} :=
  rfl

/-- Coordinatewise characterization of membership in `nCube x r`. -/
theorem mem_nCube_iff_coord {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ nCube x r ↔ ∀ i, ∃ k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), y i = x i + k * r := by
  constructor
  · rintro ⟨k, hk, rfl⟩ i
    refine ⟨k i, hk i, ?_⟩
    rw [Pi.add_apply, sum_smul_pi_single]
  · intro h
    classical
    refine ⟨fun i ↦ Classical.choose (h i), fun i ↦ (Classical.choose_spec (h i)).1, ?_⟩
    ext j
    rw [Pi.add_apply, sum_smul_pi_single]
    exact (Classical.choose_spec (h j)).2

/-- Characterization of membership in `nCube x r` (`0 ≤ r`) by coordinatewise distance bounds. -/
theorem mem_nCube_iff_abs_sub_le {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ nCube x r ↔ ∀ i, |y i - x i| ≤ r / 2 := by
  rw [mem_nCube_iff_coord]
  refine forall_congr' fun i ↦ ?_
  rcases hr.eq_or_lt with rfl | hr_pos
  · constructor
    · rintro ⟨k, _, hk⟩
      simp [hk]
    · intro h
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hy : y i = x i := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))
      simp [hy]
  · constructor
    · rintro ⟨k, hk, hy⟩
      have hsub : y i - x i = k * r := by linarith
      rw [hsub, abs_mul, abs_of_pos hr_pos]
      have hkabs : |k| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
      linarith [mul_le_mul_of_nonneg_right hkabs hr_pos.le]
    · intro h
      refine ⟨(y i - x i) / r, ?_, ?_⟩
      · have habs := abs_le.mp h
        constructor
        · rw [le_div_iff₀ hr_pos]
          linarith [habs.1]
        · rw [div_le_iff₀ hr_pos]
          linarith [habs.2]
      · have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp
        ring

/-- Characterization of membership in `nCube x r` (`0 ≤ r`) by the $\ell_\infty$ norm on
`Fin n → ℝ`. -/
@[simp, grind =]
theorem mem_nCube_iff_norm_sub_le {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ nCube x r ↔ ‖y - x‖ ≤ r / 2 := by
  rw [mem_nCube_iff_abs_sub_le hr, pi_norm_le_iff_of_nonneg (by positivity)]
  simp [Real.norm_eq_abs]

/-- Negating the side length leaves `nCube x r` unchanged. -/
theorem nCube_neg_radius {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    nCube x (-r) = nCube x r := by
  ext y
  simp only [mem_nCube_iff_coord]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk, hy⟩
    exact ⟨-k, ⟨by linarith [hk.2], by linarith [hk.1]⟩, by linarith⟩
  · rintro ⟨k, hk, hy⟩
    exact ⟨-k, ⟨by linarith [hk.2], by linarith [hk.1]⟩, by linarith⟩

private lemma nCube_eq_nCube_abs {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    nCube x r = nCube x |r| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, nCube_neg_radius]

/-- Expression of `nCube x r` (`0 ≤ r`) as a Cartesian product of closed coordinate intervals. -/
theorem nCube_eq_pi_Icc {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    nCube x r = Set.univ.pi (fun i ↦ Set.Icc (x i - r / 2) (x i + r / 2)) := by
  ext y
  rw [mem_nCube_iff_abs_sub_le hr, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  rw [Set.mem_Icc, abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every `nCube x r` with `0 ≤ r` contains its center `x`. -/
theorem self_mem_nCube {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ nCube x r := by
  rw [mem_nCube_iff_norm_sub_le hr, sub_self, norm_zero]
  positivity

/-- Monotonicity of `nCube` with respect to nonnegative side length. -/
theorem nCube_mono_radius {n : ℕ} (x : Fin n → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    nCube x r₁ ⊆ nCube x r₂ := by
  intro y hy
  have hr₂ : 0 ≤ r₂ := hr₁.trans h
  rw [mem_nCube_iff_norm_sub_le hr₂]
  rw [mem_nCube_iff_norm_sub_le hr₁] at hy
  linarith

/-- Every `nCube x r` is closed in `Fin n → ℝ`. -/
theorem isClosed_nCube {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    IsClosed (nCube x r) := by
  rw [nCube_eq_nCube_abs, nCube_eq_pi_Icc x (abs_nonneg r)]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every `nCube x r` is compact in `Fin n → ℝ`. -/
theorem isCompact_nCube {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    IsCompact (nCube x r) := by
  rw [nCube_eq_nCube_abs, nCube_eq_pi_Icc x (abs_nonneg r)]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every `nCube x r` is convex in `Fin n → ℝ`. -/
theorem convex_nCube {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    Convex ℝ (nCube x r) := by
  rw [nCube_eq_nCube_abs, nCube_eq_pi_Icc x (abs_nonneg r)]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- Exact description of the topological interior of `nCube x r` for `0 < r`. -/
theorem interior_nCube_eq {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    interior (nCube x r) = {y | ∀ i, |y i - x i| < r / 2} := by
  rw [nCube_eq_pi_Icc x hr.le, interior_pi_set Set.finite_univ]
  ext y
  simp only [Set.mem_univ_pi, interior_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  rw [abs_sub_lt_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Membership characterization for the interior of `nCube x r` when `0 < r`. -/
@[simp, grind =]
theorem mem_interior_nCube_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    y ∈ interior (nCube x r) ↔ ∀ i, |y i - x i| < r / 2 := by
  rw [interior_nCube_eq x hr, Set.mem_ofPred_eq]

/-! ### Regular lattices -/

/-- Regular integer lattice in `Fin n → ℝ` centered at `x` with step size `r`. -/
def latticePoints {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ a : Fin n → ℤ, y = x + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)}

/-- Unfolding identity for `latticePoints`. -/
theorem latticePoints_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    latticePoints x r =
      {y | ∃ a : Fin n → ℤ, y = x + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)} :=
  rfl

/-- Coordinatewise characterization of membership in `latticePoints x r`. -/
@[simp, grind =]
theorem mem_latticePoints_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ latticePoints x r ↔ ∃ a : Fin n → ℤ, ∀ i, y i = x i + (a i : ℝ) * r := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, fun i ↦ ?_⟩
    rw [Pi.add_apply, sum_smul_pi_single]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext j
    rw [Pi.add_apply, sum_smul_pi_single]
    exact ha j

/-- The center `x` belongs to `latticePoints x r`. -/
theorem self_mem_latticePoints {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    x ∈ latticePoints x r :=
  ⟨0, by simp⟩

/-- Literal natural-number lattice around `x` with step size `r`. -/
def latticePointsNat {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ a : Fin n → ℕ, y = x + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)}

/-- Unfolding identity for `latticePointsNat`. -/
theorem latticePointsNat_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    latticePointsNat x r =
      {y | ∃ a : Fin n → ℕ, y = x + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)} :=
  rfl

/-- Coordinatewise characterization of membership in `latticePointsNat x r`. -/
@[simp, grind =]
theorem mem_latticePointsNat_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ latticePointsNat x r ↔ ∃ a : Fin n → ℕ, ∀ i, y i = x i + (a i : ℝ) * r := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, fun i ↦ ?_⟩
    rw [Pi.add_apply, sum_smul_pi_single]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext j
    rw [Pi.add_apply, sum_smul_pi_single]
    exact ha j

/-- The center `x` belongs to `latticePointsNat x r`. -/
theorem self_mem_latticePointsNat {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    x ∈ latticePointsNat x r :=
  ⟨0, by simp⟩

/-- Every point of `latticePointsNat x r` belongs to `latticePoints x r`. -/
theorem latticePointsNat_subset_latticePoints {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    latticePointsNat x r ⊆ latticePoints x r := by
  intro y hy
  rw [mem_latticePointsNat_iff] at hy
  rcases hy with ⟨a, ha⟩
  rw [mem_latticePoints_iff]
  exact ⟨fun i ↦ (a i : ℤ), fun i ↦ by simpa using ha i⟩

/-! ### Bounding boxes and grid sampling -/

/-- Infimum of the `i`-th coordinate over `S` (totalized to `0` when `S` is empty). -/
noncomputable def coordMin {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) : ℝ :=
  @ite ℝ S.Nonempty (Classical.propDecidable _) (sInf ((fun x ↦ x i) '' S)) 0

/-- Unfolding identity for `coordMin`. -/
theorem coordMin_def {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) :
    coordMin S i =
      @ite ℝ S.Nonempty (Classical.propDecidable _) (sInf ((fun x ↦ x i) '' S)) 0 :=
  rfl

/-- When `S` is nonempty, `coordMin S i` equals `sInf ((fun x ↦ x i) '' S)`. -/
theorem coordMin_eq_sInf {n : ℕ} {S : Set (Fin n → ℝ)} (hne : S.Nonempty) (i : Fin n) :
    coordMin S i = sInf ((fun x ↦ x i) '' S) := by
  classical
  rw [coordMin_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

/-- On the empty set, `coordMin` evaluates to `0`. -/
@[simp, grind =]
theorem coordMin_empty {n : ℕ} (i : Fin n) :
    coordMin (∅ : Set (Fin n → ℝ)) i = 0 := by
  classical
  rw [coordMin_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h Set.not_nonempty_empty

/-- Supremum of the `i`-th coordinate over `S` (totalized to `0` when `S` is empty). -/
noncomputable def coordMax {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) : ℝ :=
  @ite ℝ S.Nonempty (Classical.propDecidable _) (sSup ((fun x ↦ x i) '' S)) 0

/-- Unfolding identity for `coordMax`. -/
theorem coordMax_def {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) :
    coordMax S i =
      @ite ℝ S.Nonempty (Classical.propDecidable _) (sSup ((fun x ↦ x i) '' S)) 0 :=
  rfl

/-- When `S` is nonempty, `coordMax S i` equals `sSup ((fun x ↦ x i) '' S)`. -/
theorem coordMax_eq_sSup {n : ℕ} {S : Set (Fin n → ℝ)} (hne : S.Nonempty) (i : Fin n) :
    coordMax S i = sSup ((fun x ↦ x i) '' S) := by
  classical
  rw [coordMax_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

/-- On the empty set, `coordMax` evaluates to `0`. -/
@[simp, grind =]
theorem coordMax_empty {n : ℕ} (i : Fin n) :
    coordMax (∅ : Set (Fin n → ℝ)) i = 0 := by
  classical
  rw [coordMax_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h Set.not_nonempty_empty

/-- On a compact set `S`, `coordMin S i` lower-bounds the `i`-th coordinate of every `x ∈ S`. -/
theorem coordMin_le_apply {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {x : Fin n → ℝ} (hx : x ∈ S) (i : Fin n) :
    coordMin S i ≤ x i := by
  rw [coordMin_eq_sInf ⟨x, hx⟩ i]
  have hbdd : BddBelow ((fun y : Fin n → ℝ ↦ y i) '' S) :=
    (hS.image (continuous_apply i)).bddBelow
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- On a compact set `S`, `coordMax S i` upper-bounds the `i`-th coordinate of every `x ∈ S`. -/
theorem apply_le_coordMax {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {x : Fin n → ℝ} (hx : x ∈ S) (i : Fin n) :
    x i ≤ coordMax S i := by
  rw [coordMax_eq_sSup ⟨x, hx⟩ i]
  have hbdd : BddAbove ((fun y : Fin n → ℝ ↦ y i) '' S) :=
    (hS.image (continuous_apply i)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- For any compact set `S`, `coordMin S i ≤ coordMax S i` in every coordinate `i`. -/
theorem coordMin_le_coordMax {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) (i : Fin n) :
    coordMin S i ≤ coordMax S i := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x, hx⟩
    exact (coordMin_le_apply hS hx i).trans (apply_le_coordMax hS hx i)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- A nonempty compact set `S` attains `coordMin S i` at some point `x ∈ S`. -/
theorem exists_mem_coordMin {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) (i : Fin n) :
    ∃ x ∈ S, x i = coordMin S i := by
  have himg : IsCompact ((fun y : Fin n → ℝ ↦ y i) '' S) := hS.image (continuous_apply i)
  have hmem : sInf ((fun y : Fin n → ℝ ↦ y i) '' S) ∈ (fun y : Fin n → ℝ ↦ y i) '' S :=
    himg.isClosed.csInf_mem (hne.image _) himg.bddBelow
  rcases hmem with ⟨x, hx, hxi⟩
  exact ⟨x, hx, hxi.trans (coordMin_eq_sInf hne i).symm⟩

/-- A nonempty compact set `S` attains `coordMax S i` at some point `x ∈ S`. -/
theorem exists_mem_coordMax {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) (i : Fin n) :
    ∃ x ∈ S, x i = coordMax S i := by
  have himg : IsCompact ((fun y : Fin n → ℝ ↦ y i) '' S) := hS.image (continuous_apply i)
  have hmem : sSup ((fun y : Fin n → ℝ ↦ y i) '' S) ∈ (fun y : Fin n → ℝ ↦ y i) '' S :=
    himg.isClosed.csSup_mem (hne.image _) himg.bddAbove
  rcases hmem with ⟨x, hx, hxi⟩
  exact ⟨x, hx, hxi.trans (coordMax_eq_sSup hne i).symm⟩

/-- Midpoint of the coordinate bounding box of `S`. -/
noncomputable def boundingCenter {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) : ℝ :=
  (coordMin S i + coordMax S i) / 2

/-- Unfolding identity for `boundingCenter`. -/
theorem boundingCenter_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    boundingCenter S = fun i ↦ (coordMin S i + coordMax S i) / 2 :=
  rfl

/-- Evaluation formula for `boundingCenter`. -/
@[simp, grind =]
theorem boundingCenter_apply {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) :
    boundingCenter S i = (coordMin S i + coordMax S i) / 2 :=
  rfl

/-- Tight axis-aligned hyperrectangle enclosing `S`. -/
def boundingHyperrect {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (coordMin S i) (coordMax S i)}

/-- Unfolding identity for `boundingHyperrect`. -/
theorem boundingHyperrect_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    boundingHyperrect S = {x | ∀ i, x i ∈ Set.Icc (coordMin S i) (coordMax S i)} :=
  rfl

/-- Membership characterization for `boundingHyperrect`. -/
@[simp, grind =]
theorem mem_boundingHyperrect_iff {n : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ boundingHyperrect S ↔ ∀ i, x i ∈ Set.Icc (coordMin S i) (coordMax S i) :=
  Iff.rfl

private lemma boundingHyperrect_eq_pi {n : ℕ} (S : Set (Fin n → ℝ)) :
    boundingHyperrect S = Set.univ.pi (fun i ↦ Set.Icc (coordMin S i) (coordMax S i)) := by
  ext x
  simp only [mem_boundingHyperrect_iff, Set.mem_univ_pi]

/-- Every compact set `S` is contained in `boundingHyperrect S`. -/
theorem subset_boundingHyperrect {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    S ⊆ boundingHyperrect S :=
  fun _ hx i ↦ ⟨coordMin_le_apply hS hx i, apply_le_coordMax hS hx i⟩

/-- Every `boundingHyperrect S` is compact. -/
theorem isCompact_boundingHyperrect {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsCompact (boundingHyperrect S) := by
  rw [boundingHyperrect_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every `boundingHyperrect S` is convex. -/
theorem convex_boundingHyperrect {n : ℕ} (S : Set (Fin n → ℝ)) :
    Convex ℝ (boundingHyperrect S) := by
  rw [boundingHyperrect_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- Inflated coordinate bounding box around `S` with margin `r / 2` on each side. -/
def boundBox {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (coordMin S i - r / 2) (coordMax S i + r / 2)}

/-- Unfolding identity for `boundBox`. -/
theorem boundBox_def {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    boundBox S r = {x | ∀ i, x i ∈ Set.Icc (coordMin S i - r / 2) (coordMax S i + r / 2)} :=
  rfl

/-- Membership characterization for `boundBox`. -/
@[simp, grind =]
theorem mem_boundBox_iff {n : ℕ} {S : Set (Fin n → ℝ)} {r : ℝ} {x : Fin n → ℝ} :
    x ∈ boundBox S r ↔ ∀ i, x i ∈ Set.Icc (coordMin S i - r / 2) (coordMax S i + r / 2) :=
  Iff.rfl

private lemma boundBox_eq_pi {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    boundBox S r =
      Set.univ.pi (fun i ↦ Set.Icc (coordMin S i - r / 2) (coordMax S i + r / 2)) := by
  ext x
  simp only [mem_boundBox_iff, Set.mem_univ_pi]

/-- For `0 ≤ r`, `boundingHyperrect S` is contained in `boundBox S r`. -/
theorem boundingHyperrect_subset_boundBox {n : ℕ} (S : Set (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    boundingHyperrect S ⊆ boundBox S r := by
  intro x hx i
  have hxi := hx i
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- For compact `S` and `0 ≤ r`, `S` is contained in `boundBox S r`. -/
theorem subset_boundBox {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) {r : ℝ} (hr : 0 ≤ r) :
    S ⊆ boundBox S r :=
  (subset_boundingHyperrect hS).trans (boundingHyperrect_subset_boundBox S hr)

/-- Every `boundBox S r` is closed in `Fin n → ℝ`. -/
theorem isClosed_boundBox {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    IsClosed (boundBox S r) := by
  rw [boundBox_eq_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every `boundBox S r` is compact in `Fin n → ℝ`. -/
theorem isCompact_boundBox {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    IsCompact (boundBox S r) := by
  rw [boundBox_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every `boundBox S r` is convex in `Fin n → ℝ`. -/
theorem convex_boundBox {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    Convex ℝ (boundBox S r) := by
  rw [boundBox_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- Monotonicity of `boundBox` with respect to nonempty subsets of a compact set `S` and
nondecreasing radii. -/
theorem boundBox_mono {n : ℕ} {S' S : Set (Fin n → ℝ)} (hne : S'.Nonempty) (hsub : S' ⊆ S)
    (hS : IsCompact S) {r' r : ℝ} (_hr' : 0 ≤ r') (hrr : r' ≤ r) :
    boundBox S' r' ⊆ boundBox S r := by
  have hneS : S.Nonempty := hne.mono hsub
  intro x hx i
  have hbdd_lo : BddBelow ((fun y : Fin n → ℝ ↦ y i) '' S) :=
    (hS.image (continuous_apply i)).bddBelow
  have hbdd_hi : BddAbove ((fun y : Fin n → ℝ ↦ y i) '' S) :=
    (hS.image (continuous_apply i)).bddAbove
  have hmin : coordMin S i ≤ coordMin S' i := by
    rw [coordMin_eq_sInf hneS i, coordMin_eq_sInf hne i]
    exact csInf_le_csInf hbdd_lo (hne.image _) (Set.image_mono hsub)
  have hmax : coordMax S' i ≤ coordMax S i := by
    rw [coordMax_eq_sSup hne i, coordMax_eq_sSup hneS i]
    exact csSup_le_csSup hbdd_hi (hne.image _) (Set.image_mono hsub)
  have hxi := hx i
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- Candidate integer lattice points inside `boundBox S r` (empty when `S` is empty). -/
noncomputable def candLattice {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  @ite (Set (Fin n → ℝ)) S.Nonempty (Classical.propDecidable _)
    (latticePoints (boundingCenter S) r ∩ boundBox S r) ∅

/-- Unfolding identity for `candLattice`. -/
theorem candLattice_def {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    candLattice S r =
      @ite (Set (Fin n → ℝ)) S.Nonempty (Classical.propDecidable _)
        (latticePoints (boundingCenter S) r ∩ boundBox S r) ∅ :=
  rfl

/-- Membership characterization for `candLattice`. -/
@[simp, grind =]
theorem mem_candLattice_iff {n : ℕ} {S : Set (Fin n → ℝ)} {r : ℝ} {p : Fin n → ℝ} :
    p ∈ candLattice S r ↔
      S.Nonempty ∧ p ∈ latticePoints (boundingCenter S) r ∧ p ∈ boundBox S r := by
  classical
  by_cases hne : S.Nonempty
  · rw [candLattice_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hne, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · rw [candLattice_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp [hne]

/-- On the empty set, `candLattice` is empty. -/
@[simp, grind =]
theorem candLattice_empty {n : ℕ} (r : ℝ) :
    candLattice (∅ : Set (Fin n → ℝ)) r = ∅ := by
  classical
  rw [candLattice_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h Set.not_nonempty_empty

/-- Every point of `candLattice S r` belongs to `latticePoints (boundingCenter S) r`. -/
theorem candLattice_subset_latticePoints {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    candLattice S r ⊆ latticePoints (boundingCenter S) r :=
  fun _ hp ↦ (mem_candLattice_iff.mp hp).2.1

/-- Every point of `candLattice S r` belongs to `boundBox S r`. -/
theorem candLattice_subset_boundBox {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    candLattice S r ⊆ boundBox S r :=
  fun _ hp ↦ (mem_candLattice_iff.mp hp).2.2

/-- Candidate natural-number lattice points inside `boundBox S r` (nonnegative integer indices). -/
noncomputable def candLatticeNat {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  @ite (Set (Fin n → ℝ)) S.Nonempty (Classical.propDecidable _)
    (latticePointsNat (boundingCenter S) r ∩ boundBox S r) ∅

/-- Unfolding identity for `candLatticeNat`. -/
theorem candLatticeNat_def {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    candLatticeNat S r =
      @ite (Set (Fin n → ℝ)) S.Nonempty (Classical.propDecidable _)
        (latticePointsNat (boundingCenter S) r ∩ boundBox S r) ∅ :=
  rfl

/-- Membership characterization for `candLatticeNat`. -/
@[simp, grind =]
theorem mem_candLatticeNat_iff {n : ℕ} {S : Set (Fin n → ℝ)} {r : ℝ} {p : Fin n → ℝ} :
    p ∈ candLatticeNat S r ↔
      S.Nonempty ∧ p ∈ latticePointsNat (boundingCenter S) r ∧ p ∈ boundBox S r := by
  classical
  by_cases hne : S.Nonempty
  · rw [candLatticeNat_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hne, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · rw [candLatticeNat_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp [hne]

/-- On the empty set, `candLatticeNat` is empty. -/
@[simp, grind =]
theorem candLatticeNat_empty {n : ℕ} (r : ℝ) :
    candLatticeNat (∅ : Set (Fin n → ℝ)) r = ∅ := by
  classical
  rw [candLatticeNat_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h Set.not_nonempty_empty

/-- Every point of `candLatticeNat S r` belongs to `candLattice S r`. -/
theorem candLatticeNat_subset_candLattice {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    candLatticeNat S r ⊆ candLattice S r := by
  intro p hp
  rcases mem_candLatticeNat_iff.mp hp with ⟨hne, hlat, hbox⟩
  exact mem_candLattice_iff.mpr
    ⟨hne, latticePointsNat_subset_latticePoints (boundingCenter S) r hlat, hbox⟩

/-- Filtered grid points whose `nCube` of size `r` intersects `S`. -/
noncomputable def gridPoints {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  {p ∈ candLattice S r | (nCube p r ∩ S).Nonempty}

/-- Unfolding identity for `gridPoints`. -/
theorem gridPoints_def {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    gridPoints S r = {p ∈ candLattice S r | (nCube p r ∩ S).Nonempty} :=
  rfl

/-- Membership characterization for `gridPoints`. -/
@[simp, grind =]
theorem mem_gridPoints_iff {n : ℕ} {S : Set (Fin n → ℝ)} {r : ℝ} {p : Fin n → ℝ} :
    p ∈ gridPoints S r ↔ p ∈ candLattice S r ∧ (nCube p r ∩ S).Nonempty :=
  Iff.rfl

/-- On the empty set, `gridPoints` is empty. -/
@[simp, grind =]
theorem gridPoints_empty {n : ℕ} (r : ℝ) :
    gridPoints (∅ : Set (Fin n → ℝ)) r = ∅ := by
  ext p
  simp

/-- Every point of `gridPoints S r` belongs to `candLattice S r`. -/
theorem gridPoints_subset_candLattice {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    gridPoints S r ⊆ candLattice S r :=
  fun _ hp ↦ hp.1

/-- Every point of `gridPoints S r` belongs to `boundBox S r`. -/
theorem gridPoints_subset_boundBox {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    gridPoints S r ⊆ boundBox S r :=
  (gridPoints_subset_candLattice S r).trans (candLattice_subset_boundBox S r)

/-- Output set `P × {r}` returned by the grid sampling procedure. -/
noncomputable def gridSampling {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  gridPoints S r ×ˢ {r}

/-- Unfolding identity for `gridSampling`. -/
theorem gridSampling_def {n : ℕ} (S : Set (Fin n → ℝ)) (r : ℝ) :
    gridSampling S r = gridPoints S r ×ˢ {r} :=
  rfl

/-- Membership characterization for `gridSampling`. -/
@[simp, grind =]
theorem mem_gridSampling_iff {n : ℕ} {S : Set (Fin n → ℝ)} {r : ℝ}
    {q : (Fin n → ℝ) × ℝ} :
    q ∈ gridSampling S r ↔ q.1 ∈ gridPoints S r ∧ q.2 = r := by
  simp [gridSampling]

/-- On the empty set, `gridSampling` is empty. -/
@[simp, grind =]
theorem gridSampling_empty {n : ℕ} (r : ℝ) :
    gridSampling (∅ : Set (Fin n → ℝ)) r = ∅ := by
  simp [gridSampling]

/-! ### Finiteness and covering guarantees -/

/-- For any compact set `S` and `0 < r`, the candidate lattice `candLattice S r` is finite. -/
theorem finite_candLattice {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {r : ℝ} (hr : 0 < r) :
    (candLattice S r).Finite := by
  by_cases hne : S.Nonempty
  · let c := boundingCenter S
    let lo : Fin n → ℤ := fun i ↦ ⌈(coordMin S i - r / 2 - c i) / r⌉
    let hi : Fin n → ℤ := fun i ↦ ⌊(coordMax S i + r / 2 - c i) / r⌋
    let boxInt : Set (Fin n → ℤ) := {a | ∀ i, a i ∈ Set.Icc (lo i) (hi i)}
    have hfin_int : boxInt.Finite := Set.Finite.pi' fun i ↦ Set.finite_Icc (lo i) (hi i)
    let embed : (Fin n → ℤ) → (Fin n → ℝ) :=
      fun a ↦ c + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)
    refine (hfin_int.image embed).subset ?_
    intro p hp
    rcases mem_candLattice_iff.mp hp with ⟨_, hlat, hbox⟩
    rcases mem_latticePoints_iff.mp hlat with ⟨a, ha⟩
    refine ⟨a, fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have hmin := (hbox i).1
      rw [ha i] at hmin
      have hle : (coordMin S i - r / 2 - c i) / r ≤ (a i : ℝ) := by
        rw [div_le_iff₀ hr]
        linarith
      exact Int.ceil_le.mpr hle
    · have hmax := (hbox i).2
      rw [ha i] at hmax
      have hle : (a i : ℝ) ≤ (coordMax S i + r / 2 - c i) / r := by
        rw [le_div_iff₀ hr]
        linarith
      exact Int.le_floor.mpr hle
    · ext i
      dsimp [embed]
      rw [sum_smul_pi_single]
      exact (ha i).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [candLattice_empty]

/-- For any compact set `S` and `0 < r`, `gridPoints S r` is finite. -/
theorem finite_gridPoints {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {r : ℝ} (hr : 0 < r) :
    (gridPoints S r).Finite :=
  (finite_candLattice hS hr).subset (gridPoints_subset_candLattice S r)

/-- For any compact set `S` and `0 < r`, `gridSampling S r` is finite. -/
theorem finite_gridSampling {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {r : ℝ} (hr : 0 < r) :
    (gridSampling S r).Finite :=
  (finite_gridPoints hS hr).prod (Set.finite_singleton r)

/-- The union of `nCube p r` over `p ∈ candLattice S r` covers `boundingHyperrect S`. -/
theorem boundingHyperrect_subset_iUnion_nCube_candLattice {n : ℕ} {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (_hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    boundingHyperrect S ⊆ ⋃ p ∈ candLattice S r, nCube p r := by
  intro x hx
  let c := boundingCenter S
  let a : Fin n → ℤ := fun i ↦ ⌊(x i - c i) / r + 1 / 2⌋
  let p : Fin n → ℝ := c + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)
  have hp_coord : ∀ i, p i = c i + (a i : ℝ) * r := fun i ↦ by
    dsimp [p]
    rw [sum_smul_pi_single]
  have hp_lat : p ∈ latticePoints c r := mem_latticePoints_iff.mpr ⟨a, hp_coord⟩
  have hdiff : ∀ i, |x i - p i| ≤ r / 2 := by
    intro i
    have hfl : (a i : ℝ) ≤ (x i - c i) / r + 1 / 2 := Int.floor_le _
    have hlt : (x i - c i) / r + 1 / 2 < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl' : (a i : ℝ) * r ≤ x i - c i + r / 2 := by
      have := mul_le_mul_of_nonneg_right hfl hr.le
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp at this
      linarith
    have hlt' : x i - c i + r / 2 < ((a i : ℝ) + 1) * r := by
      have := mul_lt_mul_of_pos_right hlt hr
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp at this
      linarith
    rw [hp_coord i, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hp_box : p ∈ boundBox S r := by
    intro i
    have hxi := hx i
    have hdi := abs_le.mp (hdiff i)
    exact ⟨by linarith [hxi.1, hdi.2], by linarith [hxi.2, hdi.1]⟩
  have hp_cand : p ∈ candLattice S r := mem_candLattice_iff.mpr ⟨hne, hp_lat, hp_box⟩
  have hx_cube : x ∈ nCube p r := (mem_nCube_iff_abs_sub_le hr.le).mpr hdiff
  exact Set.mem_biUnion hp_cand hx_cube

/-- For any compact set `S` and `0 < r`, `S` is covered by the union of `nCube p r` over
`p ∈ gridPoints S r`. -/
theorem subset_iUnion_nCube_gridPoints {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {r : ℝ} (hr : 0 < r) :
    S ⊆ ⋃ p ∈ gridPoints S r, nCube p r := by
  intro x hx
  have hne : S.Nonempty := ⟨x, hx⟩
  have hx_rect : x ∈ boundingHyperrect S := subset_boundingHyperrect hS hx
  rcases Set.mem_iUnion₂.mp (boundingHyperrect_subset_iUnion_nCube_candLattice hne hS hr hx_rect)
    with ⟨p, hp_cand, hx_cube⟩
  have hp_grid : p ∈ gridPoints S r := ⟨hp_cand, ⟨x, hx_cube, hx⟩⟩
  exact Set.mem_biUnion hp_grid hx_cube

/-- For nonempty `S` and `0 < r`, `boundingHyperrect S` lies in the interior of the union of
`nCube p r` over `p ∈ candLattice S r`. -/
theorem boundingHyperrect_subset_interior_iUnion_nCube_candLattice {n : ℕ}
    {S : Set (Fin n → ℝ)} (hne : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    boundingHyperrect S ⊆ interior (⋃ p ∈ candLattice S r, nCube p r) := by
  let c := boundingCenter S
  let a_lo : Fin n → ℤ := fun i ↦ ⌈(coordMin S i - r / 2 - c i) / r⌉
  let b_hi : Fin n → ℤ := fun i ↦ ⌊(coordMax S i + r / 2 - c i) / r⌋
  let p_lo : Fin n → ℝ := fun i ↦ c i + (a_lo i : ℝ) * r
  let p_hi : Fin n → ℝ := fun i ↦ c i + (b_hi i : ℝ) * r
  have hr_ne : r ≠ 0 := hr.ne'
  have hp_lo_bounds : ∀ i, coordMin S i - r / 2 ≤ p_lo i ∧ p_lo i < coordMin S i + r / 2 := by
    intro i
    have h1 : (coordMin S i - r / 2 - c i) / r ≤ (a_lo i : ℝ) := Int.le_ceil _
    have h2 : (a_lo i : ℝ) < (coordMin S i - r / 2 - c i) / r + 1 := Int.ceil_lt_add_one _
    have h1' := mul_le_mul_of_nonneg_right h1 hr.le
    have h2' := mul_lt_mul_of_pos_right h2 hr
    field_simp at h1' h2'
    exact ⟨by dsimp [p_lo]; linarith, by dsimp [p_lo]; linarith⟩
  have hp_hi_bounds : ∀ i, coordMax S i - r / 2 < p_hi i ∧ p_hi i ≤ coordMax S i + r / 2 := by
    intro i
    have h1 : (b_hi i : ℝ) ≤ (coordMax S i + r / 2 - c i) / r := Int.floor_le _
    have h2 : (coordMax S i + r / 2 - c i) / r < (b_hi i : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' := mul_le_mul_of_nonneg_right h1 hr.le
    have h2' := mul_lt_mul_of_pos_right h2 hr
    field_simp at h1' h2'
    exact ⟨by dsimp [p_hi]; linarith, by dsimp [p_hi]; linarith⟩
  let U : Set (Fin n → ℝ) := Set.univ.pi (fun i ↦ Set.Ioo (p_lo i - r / 2) (p_hi i + r / 2))
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hrect_sub_U : boundingHyperrect S ⊆ U := by
    intro x hx
    rw [Set.mem_univ_pi]
    intro i
    have hxi := hx i
    exact ⟨by linarith [(hp_lo_bounds i).2, hxi.1], by linarith [(hp_hi_bounds i).1, hxi.2]⟩
  have hU_sub : U ⊆ ⋃ p ∈ candLattice S r, nCube p r := by
    intro y hy
    rw [Set.mem_univ_pi] at hy
    let a : Fin n → ℤ := fun i ↦ ⌊(y i - c i) / r + 1 / 2⌋
    let p : Fin n → ℝ := c + ∑ i, ((a i : ℝ) * r) • Pi.single i (1 : ℝ)
    have hp_coord : ∀ i, p i = c i + (a i : ℝ) * r := fun i ↦ by
      dsimp [p]
      rw [sum_smul_pi_single]
    have ha_bounds : ∀ i, a_lo i ≤ a i ∧ a i ≤ b_hi i := by
      intro i
      have hyi := hy i
      have hlo_real : (a_lo i : ℝ) ≤ (y i - c i) / r + 1 / 2 := by
        have hy_gt : p_lo i - r / 2 < y i := hyi.1
        have hmul : (a_lo i : ℝ) * r ≤ y i - c i + r / 2 := by
          dsimp [p_lo] at hy_gt
          linarith
        calc
          (a_lo i : ℝ) = ((a_lo i : ℝ) * r) / r := by field_simp
          _ ≤ (y i - c i + r / 2) / r := div_le_div_of_nonneg_right hmul hr.le
          _ = (y i - c i) / r + 1 / 2 := by field_simp
      have hhi_real : (y i - c i) / r + 1 / 2 < (b_hi i : ℝ) + 1 := by
        have hy_lt : y i < p_hi i + r / 2 := hyi.2
        have hmul : y i - c i + r / 2 < ((b_hi i : ℝ) + 1) * r := by
          dsimp [p_hi] at hy_lt
          linarith
        calc
          (y i - c i) / r + 1 / 2 = (y i - c i + r / 2) / r := by field_simp
          _ < (((b_hi i : ℝ) + 1) * r) / r := div_lt_div_of_pos_right hmul hr
          _ = (b_hi i : ℝ) + 1 := by field_simp
      have ha_lo : a_lo i ≤ a i := Int.le_floor.mpr hlo_real
      have ha_hi_lt : (a i : ℝ) < (b_hi i : ℝ) + 1 := (Int.floor_le _).trans_lt hhi_real
      have ha_hi_int : a i < b_hi i + 1 := by
        exact_mod_cast ha_hi_lt
      exact ⟨ha_lo, Int.lt_add_one_iff.mp ha_hi_int⟩
    have hp_box : p ∈ boundBox S r := by
      intro i
      have h_alo : (a_lo i : ℝ) ≤ (a i : ℝ) := Int.cast_le.mpr (ha_bounds i).1
      have h_bhi : (a i : ℝ) ≤ (b_hi i : ℝ) := Int.cast_le.mpr (ha_bounds i).2
      have h1 : p_lo i ≤ p i := by
        rw [hp_coord i]
        dsimp [p_lo]
        nlinarith
      have h2 : p i ≤ p_hi i := by
        rw [hp_coord i]
        dsimp [p_hi]
        nlinarith
      exact ⟨(hp_lo_bounds i).1.trans h1, h2.trans (hp_hi_bounds i).2⟩
    have hp_lat : p ∈ latticePoints c r := mem_latticePoints_iff.mpr ⟨a, hp_coord⟩
    have hp_cand : p ∈ candLattice S r := mem_candLattice_iff.mpr ⟨hne, hp_lat, hp_box⟩
    have hy_cube : y ∈ nCube p r := by
      rw [mem_nCube_iff_abs_sub_le hr.le]
      intro i
      have hfl : (a i : ℝ) ≤ (y i - c i) / r + 1 / 2 := Int.floor_le _
      have hlt : (y i - c i) / r + 1 / 2 < (a i : ℝ) + 1 := Int.lt_floor_add_one _
      have hfl' := mul_le_mul_of_nonneg_right hfl hr.le
      have hlt' := mul_lt_mul_of_pos_right hlt hr
      field_simp at hfl' hlt'
      rw [hp_coord i, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact Set.mem_biUnion hp_cand hy_cube
  exact hrect_sub_U.trans (interior_maximal hU_sub hU_open)

/-- For any compact set `S` and `0 < r`, `S` lies inside the interior of the union of `nCube p r`
over `p ∈ gridPoints S r`. -/
theorem subset_interior_iUnion_nCube_gridPoints {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    S ⊆ interior (⋃ p ∈ gridPoints S r, nCube p r) := by
  by_cases hne : S.Nonempty
  · let U := interior (⋃ p ∈ candLattice S r, nCube p r)
    let F := ⋃ q ∈ candLattice S r \ gridPoints S r, nCube q r
    have hF_closed : IsClosed F :=
      (finite_candLattice hS hr).sdiff.isClosed_biUnion fun q _ ↦ isClosed_nCube q r
    have hopen : IsOpen (U ∩ Fᶜ) := isOpen_interior.inter hF_closed.isOpen_compl
    have hS_sub_U : S ⊆ U :=
      (subset_boundingHyperrect hS).trans
        (boundingHyperrect_subset_interior_iUnion_nCube_candLattice hne hr)
    have hS_disj : S ⊆ Fᶜ := by
      intro x hx hxF
      rcases Set.mem_iUnion₂.mp hxF with ⟨q, hq, hxq⟩
      exact hq.2 ⟨hq.1, ⟨x, hxq, hx⟩⟩
    have hsub : U ∩ Fᶜ ⊆ ⋃ p ∈ gridPoints S r, nCube p r := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (interior_subset hy.1) with ⟨p, hp_cand, hyp⟩
      by_cases hp_grid : p ∈ gridPoints S r
      · exact Set.mem_biUnion hp_grid hyp
      · exfalso
        exact hy.2 (Set.mem_biUnion ⟨hp_cand, hp_grid⟩ hyp)
    exact (Set.subset_inter hS_sub_U hS_disj).trans (interior_maximal hsub hopen)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact Set.empty_subset _

end Papers.arxiv_2209_02284
