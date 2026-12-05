module

public import Papers.arxiv_2210_00247.Defs
public import Papers.arxiv_2210_00247.PlanarReduction

/-!
# Invariant Foliation, Trajectory Limit Dichotomy, and Asymptotic Linkage Equilibrium

This module completes the formalization of Section 2 (invariant slice foliation $X_\alpha$,
boundary slices $X_0$ and $X_1$, planar conjugacy, Lemma 1, Theorem 1, and invariant-chord
uniqueness) and Section 3 (biological interpretations and asymptotic linkage equilibrium) of
A. M. Diyorov and U. A. Rozikov, *"Evolutionary behavior in a two-locus system"*
(`arXiv:2210.00247v1`):

1. **Invariant slice foliation $X_\alpha$ and boundary slices $X_0, X_1$**: for every
   $\alpha \in \mathbb{R}$, the affine simplex slice
   $X_\alpha = \{t \in S^3 \mid x + y = \alpha,\; u + v = 1 - \alpha\}$
   (`Papers.arxiv_2210_00247.invariantSlice`) is forward-invariant under `twoLocusOp`, the family
   $\{X_\alpha\}_{\alpha \in [0, 1]}$ foliates $S^3$
   (`Papers.arxiv_2210_00247.iUnion_invariantSlice_Icc`), and `twoLocusOp` restricts to the
   identity on the boundary edges $X_0$ and $X_1$, whose union is characterized by
   $(x + y)(u + v) = 0$.
2. **Conjugacy with the planar reduction $W_\alpha$**: coordinate projection
   $t \mapsto (x, u)$ (`Papers.arxiv_2210_00247.sliceProj`) and section lift
   (`Papers.arxiv_2210_00247.sliceLift`) identify $X_\alpha$ with `reducedBox α` and intertwine
   `twoLocusOp ha hb` with `reducedOp a b α` (`Papers.arxiv_2210_00247.sliceProj_twoLocusOp`,
   `Papers.arxiv_2210_00247.sliceProj_iterate_twoLocusOp`).
3. **Lemma 1 and Theorem 1**: for every interior state $t_0 \notin X_0 \cup X_1$ (equivalently
   $(x_0 + y_0)(u_0 + v_0) \ne 0$) and $a, b \in [0, 1]$ with $a + b \ne 0$, the trajectory
   `(twoLocusOp ha hb)^[n] t₀` converges to the explicit fixed point `interiorLimit`
   (`Papers.arxiv_2210_00247.exists_invariantSlice_tendsto_of_notMem_zero_union_one`,
   `Papers.arxiv_2210_00247.twoLocusOp_trajectory_dichotomy`), while every initial point admits a
   `twoLocusOp`-invariant subset containing a unique fixed point to which its trajectory converges
   (`Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto`,
   `Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto_of_mem_Icc`).
4. **Biological interpretations — asymptotic linkage equilibrium**: linkage disequilibrium scales
   along every step by $1 - (u + v) a - (x + y) b = \lambda_2$, so $D(t_n) = \lambda_2^n D(t_0)$
   and $\lim_{n \to \infty} (y_n u_n - x_n v_n) = 0$
   (`Papers.arxiv_2210_00247.tendsto_linkageDisequilibrium_iterate_zero`), together with a
   concrete rational non-equilibrium trajectory witness
   (`Papers.arxiv_2210_00247.sampleGameteState_nonvacuity`).

Following Section 2's standing convention (`main.tex:232`, Remark 2) setting aside the trivial
identity case $a = b = 0$ where the normalization denominator $(u_0 + v_0) a + (x_0 + y_0) b$
vanishes, the interior convergence theorems make `hab : a + b ≠ 0` explicit while boundary fixedness
holds across all $a, b \in [0, 1]$, and
`Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto_of_mem_Icc` also covers
all $a, b \in [0, 1]$ including $a = b = 0$.

## Main declarations

- `Papers.arxiv_2210_00247.invariantSlice`,
  `Papers.arxiv_2210_00247.mapsTo_twoLocusOp_invariantSlice`,
  `Papers.arxiv_2210_00247.iUnion_invariantSlice_Icc`,
  `Papers.arxiv_2210_00247.mem_invariantSlice_zero_iff`,
  `Papers.arxiv_2210_00247.mem_invariantSlice_one_iff`,
  `Papers.arxiv_2210_00247.eqOn_twoLocusOp_id_invariantSlice_zero`,
  `Papers.arxiv_2210_00247.eqOn_twoLocusOp_id_invariantSlice_one`,
  `Papers.arxiv_2210_00247.mem_invariantSlice_zero_union_one_iff`: invariant slice foliation and
  boundary fixed-point slices.
- `Papers.arxiv_2210_00247.sliceProj`, `Papers.arxiv_2210_00247.sliceLift`,
  `Papers.arxiv_2210_00247.sliceProj_twoLocusOp`,
  `Papers.arxiv_2210_00247.sliceProj_iterate_twoLocusOp`:
  bijection and dynamical conjugacy between `invariantSlice α` and `reducedBox α`.
- `Papers.arxiv_2210_00247.sliceLimitCoeff`, `Papers.arxiv_2210_00247.sliceLimitSimplex`,
  `Papers.arxiv_2210_00247.sliceLimitSimplex_mem_fixedPoints`,
  `Papers.arxiv_2210_00247.tendsto_iterate_twoLocusOp_on_invariantSlice`,
  `Papers.arxiv_2210_00247.exists_invariantSlice_tendsto_of_notMem_zero_union_one`: slice limit
  point and Lemma 1.
- `Papers.arxiv_2210_00247.limitCoeff`, `Papers.arxiv_2210_00247.interiorLimit`,
  `Papers.arxiv_2210_00247.isFixedPt_twoLocusOp_of_mul_eq_zero`,
  `Papers.arxiv_2210_00247.interiorLimit_mem_fixedPoints`,
  `Papers.arxiv_2210_00247.tendsto_iterate_twoLocusOp_of_mul_ne_zero`,
  `Papers.arxiv_2210_00247.tendsto_weights_iterate_twoLocusOp_of_mul_ne_zero`,
  `Papers.arxiv_2210_00247.twoLocusOp_trajectory_dichotomy`: Theorem 1 (Parts 1 and 2).
- `Papers.arxiv_2210_00247.invariantChord`,
  `Papers.arxiv_2210_00247.mapsTo_twoLocusOp_invariantChord`,
  `Papers.arxiv_2210_00247.invariantChord_inter_fixedPoints_eq_singleton`,
  `Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto`,
  `Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto_of_mem_Icc`: invariant
  affine chord and unique-equilibrium convergence theorem from the Abstract.
- `Papers.arxiv_2210_00247.linkageDisequilibrium_twoLocusVec`,
  `Papers.arxiv_2210_00247.linkageDisequilibrium_iterate_twoLocusOp`,
  `Papers.arxiv_2210_00247.tendsto_linkageDisequilibrium_iterate_zero`: geometric decay of
  linkage disequilibrium and asymptotic linkage equilibrium (Section 3).
- `Papers.arxiv_2210_00247.sampleGameteState`,
  `Papers.arxiv_2210_00247.sampleGameteState_nonvacuity`:
  concrete non-degenerate gamete trajectory witness.

## Source correspondence

- `main.tex` (`arXiv:2210.00247v1`):
  - Abstract (`lines 171–173`): `Papers.arxiv_2210_00247.invariantChord`,
    `Papers.arxiv_2210_00247.invariantChord_inter_fixedPoints_eq_singleton`,
    `Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto`,
    `Papers.arxiv_2210_00247.exists_invariantSet_unique_fixedPoint_tendsto_of_mem_Icc`.
  - Theorem `\label{tm}` (`lines 243–254, 332`): `Papers.arxiv_2210_00247.limitCoeff`,
    `Papers.arxiv_2210_00247.interiorLimit`,
    `Papers.arxiv_2210_00247.isFixedPt_twoLocusOp_of_mul_eq_zero`,
    `Papers.arxiv_2210_00247.iterate_twoLocusOp_eq_self_of_mul_eq_zero`,
    `Papers.arxiv_2210_00247.interiorLimit_mem_fixedPoints`,
    `Papers.arxiv_2210_00247.tendsto_iterate_twoLocusOp_of_mul_ne_zero`,
    `Papers.arxiv_2210_00247.tendsto_weights_iterate_twoLocusOp_of_mul_ne_zero`,
    `Papers.arxiv_2210_00247.twoLocusOp_trajectory_dichotomy`.
  - Invariant foliation $X_\alpha$ and boundary slices $X_0, X_1$ (`lines 256–270`):
    `Papers.arxiv_2210_00247.invariantSlice`,
    `Papers.arxiv_2210_00247.mapsTo_twoLocusOp_invariantSlice`,
    `Papers.arxiv_2210_00247.iUnion_invariantSlice_Icc`,
    `Papers.arxiv_2210_00247.mem_invariantSlice_zero_iff`,
    `Papers.arxiv_2210_00247.mem_invariantSlice_one_iff`,
    `Papers.arxiv_2210_00247.eqOn_twoLocusOp_id_invariantSlice_zero`,
    `Papers.arxiv_2210_00247.invariantSlice_zero_subset_fixedPoints`,
    `Papers.arxiv_2210_00247.eqOn_twoLocusOp_id_invariantSlice_one`,
    `Papers.arxiv_2210_00247.invariantSlice_one_subset_fixedPoints`,
    `Papers.arxiv_2210_00247.mem_invariantSlice_zero_union_one_iff`.
  - Planar reduction conjugacy (`lines 274–304`): `Papers.arxiv_2210_00247.sliceProj`,
    `Papers.arxiv_2210_00247.sliceLift`, `Papers.arxiv_2210_00247.sliceProj_twoLocusOp`,
    `Papers.arxiv_2210_00247.sliceProj_iterate_twoLocusOp`.
  - Lemma 1 (`lines 324–330`): `Papers.arxiv_2210_00247.sliceLimitCoeff`,
    `Papers.arxiv_2210_00247.sliceLimitSimplex`,
    `Papers.arxiv_2210_00247.sliceLimitSimplex_mem_fixedPoints`,
    `Papers.arxiv_2210_00247.tendsto_iterate_twoLocusOp_on_invariantSlice`,
    `Papers.arxiv_2210_00247.exists_invariantSlice_tendsto_of_notMem_zero_union_one`.
  - Section 3 biological interpretations (`lines 335–349`):
    `Papers.arxiv_2210_00247.linkageDisequilibrium_twoLocusVec`,
    `Papers.arxiv_2210_00247.linkageDisequilibrium_iterate_twoLocusOp`,
    `Papers.arxiv_2210_00247.tendsto_linkageDisequilibrium_iterate_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2210_00247

open Convexity Filter Function Set

/-! ### Invariant slice foliation $X_\alpha$ and boundary slices $X_0, X_1$ -/

/-- The affine slice $X_\alpha = \{t \in S^3 \mid x + y = \alpha,\; u + v = 1 - \alpha\}$ of the
3-simplex `StdSimplex ℝ (Fin 4)` with fixed locus-$A$ allele frequencies $(\alpha, 1 - \alpha)$. -/
def invariantSlice (α : ℝ) : Set (StdSimplex ℝ (Fin 4)) :=
  {t | t.weights 0 + t.weights 1 = α ∧ t.weights 2 + t.weights 3 = 1 - α}

/-- Definitional unfolding of `invariantSlice`. -/
theorem invariantSlice_def (α : ℝ) :
    invariantSlice α =
      {t | t.weights 0 + t.weights 1 = α ∧ t.weights 2 + t.weights 3 = 1 - α} :=
  rfl

/-- Membership characterization of `invariantSlice`. -/
@[simp, grind =]
theorem mem_invariantSlice_iff {α : ℝ} {t : StdSimplex ℝ (Fin 4)} :
    t ∈ invariantSlice α ↔
      t.weights 0 + t.weights 1 = α ∧ t.weights 2 + t.weights 3 = 1 - α :=
  Iff.rfl

/-- Every gamete distribution `t : StdSimplex ℝ (Fin 4)` lies in `invariantSlice` at
`α = t.weights 0 + t.weights 1`. -/
theorem mem_invariantSlice_self (t : StdSimplex ℝ (Fin 4)) :
    t ∈ invariantSlice (t.weights 0 + t.weights 1) :=
  ⟨rfl, by linarith [sum_weights_fin_four t]⟩

/-- If `invariantSlice α` contains a state `t`, then `α ∈ Set.Icc 0 1`. -/
theorem mem_Icc_of_mem_invariantSlice {α : ℝ} {t : StdSimplex ℝ (Fin 4)}
    (ht : t ∈ invariantSlice α) : α ∈ Icc 0 1 := by
  rcases ht with ⟨h01, h23⟩
  exact ⟨by linarith [t.weights_nonneg 0, t.weights_nonneg 1],
    by linarith [t.weights_nonneg 2, t.weights_nonneg 3]⟩

/-- Each slice `invariantSlice α` is forward-invariant under `twoLocusOp ha hb`. -/
theorem mapsTo_twoLocusOp_invariantSlice {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (α : ℝ) :
    MapsTo (twoLocusOp ha hb) (invariantSlice α) (invariantSlice α) := by
  rintro t ⟨h01, h23⟩
  refine ⟨?_, ?_⟩
  · rw [weights_twoLocusOp_apply, weights_twoLocusOp_apply, twoLocusVec_zero_add_one, h01]
  · rw [weights_twoLocusOp_apply, weights_twoLocusOp_apply, twoLocusVec_two_add_three, h23]

/-- Every iterate `(twoLocusOp ha hb)^[n] t₀` remains in `invariantSlice α` when `t₀` starts in
`invariantSlice α`. -/
theorem iterate_twoLocusOp_mem_invariantSlice {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {t₀ : StdSimplex ℝ (Fin 4)} (ht₀ : t₀ ∈ invariantSlice α) (n : ℕ) :
    (twoLocusOp ha hb)^[n] t₀ ∈ invariantSlice α :=
  (mapsTo_twoLocusOp_invariantSlice ha hb α).iterate n ht₀

/-- The slices `invariantSlice α` over `α ∈ [0, 1]` partition and cover `StdSimplex ℝ (Fin 4)`. -/
theorem iUnion_invariantSlice_Icc :
    (⋃ α ∈ Icc (0 : ℝ) 1, invariantSlice α) = univ := by
  ext t
  simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
  exact ⟨t.weights 0 + t.weights 1,
    mem_Icc_of_mem_invariantSlice (mem_invariantSlice_self t), mem_invariantSlice_self t⟩

/-- Coordinate characterization of the boundary slice $X_0 = \{(0, 0, u, v) \in S^3 : u + v = 1\}$.
-/
theorem mem_invariantSlice_zero_iff (t : StdSimplex ℝ (Fin 4)) :
    t ∈ invariantSlice 0 ↔
      t.weights 0 = 0 ∧ t.weights 1 = 0 ∧ t.weights 2 + t.weights 3 = 1 := by
  rw [mem_invariantSlice_iff]
  constructor
  · rintro ⟨h01, h23⟩
    exact ⟨by linarith [t.weights_nonneg 0, t.weights_nonneg 1],
      by linarith [t.weights_nonneg 0, t.weights_nonneg 1], by linarith⟩
  · rintro ⟨h0, h1, h23⟩
    exact ⟨by linarith, by linarith⟩

/-- Coordinate characterization of the boundary slice $X_1 = \{(x, y, 0, 0) \in S^3 : x + y = 1\}$.
-/
theorem mem_invariantSlice_one_iff (t : StdSimplex ℝ (Fin 4)) :
    t ∈ invariantSlice 1 ↔
      t.weights 0 + t.weights 1 = 1 ∧ t.weights 2 = 0 ∧ t.weights 3 = 0 := by
  rw [mem_invariantSlice_iff]
  constructor
  · rintro ⟨h01, h23⟩
    exact ⟨h01, by linarith [t.weights_nonneg 2, t.weights_nonneg 3],
      by linarith [t.weights_nonneg 2, t.weights_nonneg 3]⟩
  · rintro ⟨h01, h2, h3⟩
    exact ⟨h01, by linarith⟩

/-- On the boundary slice `invariantSlice 0`, `twoLocusOp ha hb` coincides with the identity map. -/
theorem eqOn_twoLocusOp_id_invariantSlice_zero {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    EqOn (twoLocusOp ha hb) id (invariantSlice 0) := by
  intro t ht
  obtain ⟨h0, h1, _⟩ := (mem_invariantSlice_zero_iff t).mp ht
  have hLD : linkageDisequilibrium t.weights = 0 := by
    rw [linkageDisequilibrium_def, h0, h1]
    ring
  ext i
  rw [weights_twoLocusOp_apply]
  fin_cases i <;> dsimp <;> simp [hLD]

/-- Every state in `invariantSlice 0` is a fixed point of `twoLocusOp ha hb`. -/
theorem invariantSlice_zero_subset_fixedPoints {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    invariantSlice 0 ⊆ fixedPoints (twoLocusOp ha hb) :=
  fun _ ht ↦ eqOn_twoLocusOp_id_invariantSlice_zero ha hb ht

/-- On the boundary slice `invariantSlice 1`, `twoLocusOp ha hb` coincides with the identity map. -/
theorem eqOn_twoLocusOp_id_invariantSlice_one {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    EqOn (twoLocusOp ha hb) id (invariantSlice 1) := by
  intro t ht
  obtain ⟨_, h2, h3⟩ := (mem_invariantSlice_one_iff t).mp ht
  have hLD : linkageDisequilibrium t.weights = 0 := by
    rw [linkageDisequilibrium_def, h2, h3]
    ring
  ext i
  rw [weights_twoLocusOp_apply]
  fin_cases i <;> dsimp <;> simp [hLD]

/-- Every state in `invariantSlice 1` is a fixed point of `twoLocusOp ha hb`. -/
theorem invariantSlice_one_subset_fixedPoints {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    invariantSlice 1 ⊆ fixedPoints (twoLocusOp ha hb) :=
  fun _ ht ↦ eqOn_twoLocusOp_id_invariantSlice_one ha hb ht

/-- A simplex state `t` belongs to `invariantSlice 0 ∪ invariantSlice 1` if and only if
`(t.weights 0 + t.weights 1) * (t.weights 2 + t.weights 3) = 0`. -/
theorem mem_invariantSlice_zero_union_one_iff (t : StdSimplex ℝ (Fin 4)) :
    t ∈ invariantSlice 0 ∪ invariantSlice 1 ↔
      (t.weights 0 + t.weights 1) * (t.weights 2 + t.weights 3) = 0 := by
  have hsum := sum_weights_fin_four t
  rw [mem_union, mem_invariantSlice_iff, mem_invariantSlice_iff, mul_eq_zero]
  constructor
  · rintro (⟨h0, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h0 | h23)
    · exact Or.inl ⟨h0, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-! ### Conjugacy with the planar reduction $W_\alpha$ -/

/-- Projection `t ↦ (x, u) = (t.weights 0, t.weights 2)` from `StdSimplex ℝ (Fin 4)` onto planar
coordinates `Fin 2 → ℝ`. -/
def sliceProj (t : StdSimplex ℝ (Fin 4)) : Fin 2 → ℝ :=
  ![t.weights 0, t.weights 2]

/-- Definitional unfolding of `sliceProj`. -/
theorem sliceProj_def (t : StdSimplex ℝ (Fin 4)) :
    sliceProj t = ![t.weights 0, t.weights 2] :=
  rfl

/-- First coordinate of `sliceProj`. -/
@[simp, grind =]
theorem sliceProj_zero (t : StdSimplex ℝ (Fin 4)) : sliceProj t 0 = t.weights 0 :=
  rfl

/-- Second coordinate of `sliceProj`. -/
@[simp, grind =]
theorem sliceProj_one (t : StdSimplex ℝ (Fin 4)) : sliceProj t 1 = t.weights 2 :=
  rfl

/-- Inverse lift `(x, u) ↦ (x, α - x, u, 1 - α - u)` from `reducedBox α` into `invariantSlice α`. -/
noncomputable def sliceLift {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    StdSimplex ℝ (Fin 4) :=
  mkSimplexFour (p 0) (α - p 0) (p 1) (1 - α - p 1)
    hp.1.1 (sub_nonneg.mpr hp.1.2) hp.2.1 (sub_nonneg.mpr hp.2.2) (by ring)

/-- First gamete coordinate of `sliceLift`. -/
@[simp, grind =]
theorem weights_sliceLift_zero {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    (sliceLift p hp).weights 0 = p 0 := by
  simp [sliceLift]

/-- Second gamete coordinate of `sliceLift`. -/
@[simp, grind =]
theorem weights_sliceLift_one {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    (sliceLift p hp).weights 1 = α - p 0 := by
  simp [sliceLift]

/-- Third gamete coordinate of `sliceLift`. -/
@[simp, grind =]
theorem weights_sliceLift_two {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    (sliceLift p hp).weights 2 = p 1 := by
  simp [sliceLift]

/-- Fourth gamete coordinate of `sliceLift`. -/
@[simp, grind =]
theorem weights_sliceLift_three {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    (sliceLift p hp).weights 3 = 1 - α - p 1 := by
  simp [sliceLift]

/-- Projecting any `t ∈ invariantSlice α` via `sliceProj` lands in `reducedBox α`. -/
theorem sliceProj_mem_reducedBox {α : ℝ} {t : StdSimplex ℝ (Fin 4)}
    (ht : t ∈ invariantSlice α) : sliceProj t ∈ reducedBox α := by
  rcases ht with ⟨h01, h23⟩
  rw [mem_reducedBox_iff, sliceProj_zero, sliceProj_one]
  exact ⟨⟨t.weights_nonneg 0, by linarith [t.weights_nonneg 1]⟩,
    ⟨t.weights_nonneg 2, by linarith [t.weights_nonneg 3]⟩⟩

/-- Lifting any `p ∈ reducedBox α` via `sliceLift` lands in `invariantSlice α`. -/
theorem sliceLift_mem_invariantSlice {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    sliceLift p hp ∈ invariantSlice α := by
  rw [mem_invariantSlice_iff, weights_sliceLift_zero, weights_sliceLift_one,
    weights_sliceLift_two, weights_sliceLift_three]
  exact ⟨by ring, by ring⟩

/-- `sliceProj` is a left inverse to `sliceLift` on `reducedBox α`. -/
@[simp]
theorem sliceProj_sliceLift {α : ℝ} (p : Fin 2 → ℝ) (hp : p ∈ reducedBox α) :
    sliceProj (sliceLift p hp) = p := by
  ext i
  fin_cases i <;> simp

/-- `sliceLift` is a left inverse to `sliceProj` on `invariantSlice α`. -/
@[simp]
theorem sliceLift_sliceProj {α : ℝ} {t : StdSimplex ℝ (Fin 4)} (ht : t ∈ invariantSlice α) :
    sliceLift (sliceProj t) (sliceProj_mem_reducedBox ht) = t := by
  rcases ht with ⟨h01, h23⟩
  ext i
  fin_cases i <;> dsimp
  · simp
  · simp only [weights_sliceLift_one, sliceProj_zero]
    linarith
  · simp
  · simp only [weights_sliceLift_three, sliceProj_one]
    linarith

/-- Semiconjugacy on `invariantSlice α`: `sliceProj` intertwines `twoLocusOp ha hb` with the planar
linear operator `reducedOp a b α`. -/
theorem sliceProj_twoLocusOp {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {t : StdSimplex ℝ (Fin 4)} (ht : t ∈ invariantSlice α) :
    sliceProj (twoLocusOp ha hb t) = reducedOp a b α (sliceProj t) := by
  rcases ht with ⟨h01, h23⟩
  have h1 : t.weights 1 = α - t.weights 0 := by linarith
  have h3 : t.weights 3 = 1 - α - t.weights 2 := by linarith
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sliceProj_zero, weights_twoLocusOp_apply,
      twoLocusVec_zero, linkageDisequilibrium_def, reducedOp_zero, sliceProj_one, h1, h3]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sliceProj_one, weights_twoLocusOp_apply,
      twoLocusVec_two, linkageDisequilibrium_def, reducedOp_one, sliceProj_zero, h1, h3]
    ring

/-- Iterate bridge on `invariantSlice α`: for every `t₀ ∈ invariantSlice α` and `n : ℕ`,
`sliceProj ((twoLocusOp ha hb)^[n] t₀) = (reducedMatrix a b α ^ n) *ᵥ sliceProj t₀`. -/
theorem sliceProj_iterate_twoLocusOp {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {t₀ : StdSimplex ℝ (Fin 4)} (ht₀ : t₀ ∈ invariantSlice α) (n : ℕ) :
    sliceProj ((twoLocusOp ha hb)^[n] t₀) = (reducedMatrix a b α ^ n) *ᵥ sliceProj t₀ := by
  rw [← iterate_reducedOp_eq_pow_mulVec]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sliceProj_twoLocusOp ha hb (iterate_twoLocusOp_mem_invariantSlice ha hb ht₀ n), ih]

/-! ### Trajectory convergence on interior slices $X_\alpha$ ($0 < \alpha < 1$) -/

/-- The planar limit coefficient $A(x, u) = \frac{b x + a u}{(1 - \alpha) a + \alpha b}$ on the
invariant slice $X_\alpha$. -/
noncomputable def sliceLimitCoeff (a b α x u : ℝ) : ℝ :=
  (b * x + a * u) / ((1 - α) * a + α * b)

/-- Definitional unfolding of `sliceLimitCoeff`. -/
theorem sliceLimitCoeff_def (a b α x u : ℝ) :
    sliceLimitCoeff a b α x u = (b * x + a * u) / ((1 - α) * a + α * b) :=
  rfl

private lemma sliceLimitCoeff_add_eq_one {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) {t₀ : StdSimplex ℝ (Fin 4)}
    (ht₀ : t₀ ∈ invariantSlice α) :
    sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) +
      sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) = 1 := by
  rcases ht₀ with ⟨h01, h23⟩
  have hden : (1 - α) * a + α * b ≠ 0 := by
    have hpos := limitDenom_pos ha hb hab hα
    rw [limitDenom_def] at hpos
    exact hpos.ne'
  rw [sliceLimitCoeff_def, sliceLimitCoeff_def, ← add_div]
  have hnum :
      b * t₀.weights 0 + a * t₀.weights 2 + (b * t₀.weights 1 + a * t₀.weights 3) =
        (1 - α) * a + α * b := by
    linear_combination b * h01 + a * h23
  rw [hnum, div_self hden]

/-- Nonnegativity of `sliceLimitCoeff a b α x u` when `a, b ∈ [0, 1]`, `a + b ≠ 0`,
`α ∈ (0, 1)`, and `0 ≤ x, u`. -/
theorem sliceLimitCoeff_nonneg {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    0 ≤ sliceLimitCoeff a b α x u := by
  have hden : 0 < (1 - α) * a + α * b := by
    simpa [limitDenom_def] using limitDenom_pos ha hb hab hα
  rw [sliceLimitCoeff_def]
  exact div_nonneg (add_nonneg (mul_nonneg hb.1 hx) (mul_nonneg ha.1 hu)) hden.le

/-- The explicit limit simplex point
`(A(x₀, u₀) α, A(y₀, v₀) α, A(x₀, u₀)(1 - α), A(y₀, v₀)(1 - α))` on an interior slice
`invariantSlice α` (`α ∈ (0, 1)`). -/
noncomputable def sliceLimitSimplex {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) : StdSimplex ℝ (Fin 4) :=
  mkSimplexFour
    (sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * α)
    (sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * α)
    (sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * (1 - α))
    (sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * (1 - α))
    (mul_nonneg (sliceLimitCoeff_nonneg ha hb hab hα (t₀.weights_nonneg 0) (t₀.weights_nonneg 2))
      hα.1.le)
    (mul_nonneg (sliceLimitCoeff_nonneg ha hb hab hα (t₀.weights_nonneg 1) (t₀.weights_nonneg 3))
      hα.1.le)
    (mul_nonneg (sliceLimitCoeff_nonneg ha hb hab hα (t₀.weights_nonneg 0) (t₀.weights_nonneg 2))
      (sub_nonneg.mpr hα.2.le))
    (mul_nonneg (sliceLimitCoeff_nonneg ha hb hab hα (t₀.weights_nonneg 1) (t₀.weights_nonneg 3))
      (sub_nonneg.mpr hα.2.le))
    (by
      have hadd := sliceLimitCoeff_add_eq_one ha hb hab hα ht₀
      calc
        sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * α +
            sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * α +
            sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * (1 - α) +
            sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * (1 - α)
          = sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) +
              sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) := by ring
        _ = 1 := hadd)

/-- First gamete coordinate of `sliceLimitSimplex`. -/
@[simp, grind =]
theorem weights_sliceLimitSimplex_zero {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) :
    (sliceLimitSimplex ha hb hab hα t₀ ht₀).weights 0 =
      sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * α := by
  simp [sliceLimitSimplex]

/-- Second gamete coordinate of `sliceLimitSimplex`. -/
@[simp, grind =]
theorem weights_sliceLimitSimplex_one {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) :
    (sliceLimitSimplex ha hb hab hα t₀ ht₀).weights 1 =
      sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * α := by
  simp [sliceLimitSimplex]

/-- Third gamete coordinate of `sliceLimitSimplex`. -/
@[simp, grind =]
theorem weights_sliceLimitSimplex_two {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) :
    (sliceLimitSimplex ha hb hab hα t₀ ht₀).weights 2 =
      sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * (1 - α) := by
  simp [sliceLimitSimplex]

/-- Fourth gamete coordinate of `sliceLimitSimplex`. -/
@[simp, grind =]
theorem weights_sliceLimitSimplex_three {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) :
    (sliceLimitSimplex ha hb hab hα t₀ ht₀).weights 3 =
      sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * (1 - α) := by
  simp [sliceLimitSimplex]

/-- `sliceLimitSimplex ha hb hab hα t₀ ht₀` is a fixed point of `twoLocusOp ha hb`. -/
theorem sliceLimitSimplex_mem_fixedPoints {a b α : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) :
    sliceLimitSimplex ha hb hab hα t₀ ht₀ ∈ fixedPoints (twoLocusOp ha hb) := by
  rw [mem_fixedPoints_twoLocusOp_iff ha hb hab]
  simp only [weights_sliceLimitSimplex_zero, weights_sliceLimitSimplex_one,
    weights_sliceLimitSimplex_two, weights_sliceLimitSimplex_three]
  ring

/-- Trajectory convergence on `invariantSlice α` (`α ∈ (0, 1)`): `(twoLocusOp ha hb)^[n] t₀`
converges to `sliceLimitSimplex ha hb hab hα t₀ ht₀`. -/
theorem tendsto_iterate_twoLocusOp_on_invariantSlice {a b α : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0) (hα : α ∈ Ioo 0 1) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∈ invariantSlice α) :
    Tendsto (fun n : ℕ ↦ (twoLocusOp ha hb)^[n] t₀) atTop
      (𝓝 (sliceLimitSimplex ha hb hab hα t₀ ht₀)) := by
  have hplanar :
      Tendsto (fun n : ℕ ↦ sliceProj ((twoLocusOp ha hb)^[n] t₀)) atTop
        (𝓝 (reducedLimitPoint a b α (sliceProj t₀))) := by
    refine (tendsto_reducedOp_iterate ha hb hab hα (sliceProj t₀)).congr fun n ↦ ?_
    rw [iterate_reducedOp_eq_pow_mulVec, sliceProj_iterate_twoLocusOp ha hb ht₀ n]
  have hp0 :
      Tendsto (fun n : ℕ ↦ ((twoLocusOp ha hb)^[n] t₀).weights 0) atTop
        (𝓝 (sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * α)) := by
    have h0 := ((continuous_apply (0 : Fin 2)).tendsto _).comp hplanar
    simpa [Function.comp_def, sliceProj_zero, sliceProj_one, reducedLimitPoint_zero,
      sliceLimitCoeff_def] using h0
  have hp2 :
      Tendsto (fun n : ℕ ↦ ((twoLocusOp ha hb)^[n] t₀).weights 2) atTop
        (𝓝 (sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * (1 - α))) := by
    have h1 := ((continuous_apply (1 : Fin 2)).tendsto _).comp hplanar
    simpa [Function.comp_def, sliceProj_zero, sliceProj_one, reducedLimitPoint_one,
      sliceLimitCoeff_def] using h1
  have hadd := sliceLimitCoeff_add_eq_one ha hb hab hα ht₀
  rw [Dynamics.tendsto_stdSimplex_iff_weights]
  intro i
  fin_cases i <;> dsimp
  · simpa using hp0
  · rw [weights_sliceLimitSimplex_one]
    have hrew :
        sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * α =
          α - sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * α := by
      have hc :
          sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) =
            1 - sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) := by linarith
      rw [hc]
      ring
    rw [hrew]
    refine (tendsto_const_nhds.sub hp0).congr fun n ↦ ?_
    have hslice := (iterate_twoLocusOp_mem_invariantSlice ha hb ht₀ n).1
    linarith
  · simpa using hp2
  · rw [weights_sliceLimitSimplex_three]
    have hrew :
        sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * (1 - α) =
          (1 - α) - sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * (1 - α) := by
      have hc :
          sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) =
            1 - sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) := by linarith
      rw [hc]
      ring
    rw [hrew]
    refine (tendsto_const_nhds.sub hp2).congr fun n ↦ ?_
    have hslice := (iterate_twoLocusOp_mem_invariantSlice ha hb ht₀ n).2
    linarith

/-- **Interior-slice trajectory convergence**: for every initial gamete state
`t₀ ∉ invariantSlice 0 ∪ invariantSlice 1` and parameters `a, b ∈ [0, 1]` with `a + b ≠ 0`, there
exists `α ∈ (0, 1)` with `t₀ ∈ invariantSlice α` such that `(twoLocusOp ha hb)^[n] t₀` converges to
`sliceLimitSimplex ha hb hab hα t₀ htα ∈ Fix(W)`. -/
theorem exists_invariantSlice_tendsto_of_notMem_zero_union_one {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : t₀ ∉ invariantSlice 0 ∪ invariantSlice 1) :
    ∃ α : ℝ, ∃ hα : α ∈ Ioo 0 1, ∃ htα : t₀ ∈ invariantSlice α,
      sliceLimitSimplex ha hb hab hα t₀ htα ∈ fixedPoints (twoLocusOp ha hb) ∧
        Tendsto (fun n : ℕ ↦ (twoLocusOp ha hb)^[n] t₀) atTop
          (𝓝 (sliceLimitSimplex ha hb hab hα t₀ htα)) := by
  let α : ℝ := t₀.weights 0 + t₀.weights 1
  have htα : t₀ ∈ invariantSlice α := mem_invariantSlice_self t₀
  have hα_Icc : α ∈ Icc 0 1 := mem_Icc_of_mem_invariantSlice htα
  have hα0 : α ≠ 0 := by
    intro h0
    apply ht₀
    exact Or.inl (h0 ▸ htα)
  have hα1 : α ≠ 1 := fun h1 ↦ ht₀ (Or.inr (h1 ▸ htα))
  have hα : α ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hα_Icc.1 hα0.symm, lt_of_le_of_ne hα_Icc.2 hα1⟩
  exact ⟨α, hα, htα, sliceLimitSimplex_mem_fixedPoints ha hb hab hα t₀ htα,
    tendsto_iterate_twoLocusOp_on_invariantSlice ha hb hab hα t₀ htα⟩

/-! ### Global trajectory dichotomy and invariant-chord uniqueness -/

/-- Initial-point limit coefficient $A(x, u) = \frac{b x + a u}{(u_0 + v_0) a + (x_0 + y_0) b}$
associated with an initial gamete state $t_0$. -/
noncomputable def limitCoeff (a b : ℝ) (t₀ : StdSimplex ℝ (Fin 4)) (x u : ℝ) : ℝ :=
  (b * x + a * u) / ((t₀.weights 2 + t₀.weights 3) * a + (t₀.weights 0 + t₀.weights 1) * b)

/-- Definitional unfolding of `limitCoeff`. -/
theorem limitCoeff_def (a b : ℝ) (t₀ : StdSimplex ℝ (Fin 4)) (x u : ℝ) :
    limitCoeff a b t₀ x u =
      (b * x + a * u) /
        ((t₀.weights 2 + t₀.weights 3) * a + (t₀.weights 0 + t₀.weights 1) * b) := rfl

/-- A simplex state `t₀` satisfies `(t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3)
≠ 0` only when `t₀.weights 0 + t₀.weights 1 ∈ Set.Ioo 0 1`. -/
theorem alpha_mem_Ioo_of_mul_ne_zero {t₀ : StdSimplex ℝ (Fin 4)}
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    t₀.weights 0 + t₀.weights 1 ∈ Ioo 0 1 := by
  have hnotMem : t₀ ∉ invariantSlice 0 ∪ invariantSlice 1 := by
    rwa [mem_invariantSlice_zero_union_one_iff]
  have hIcc := mem_Icc_of_mem_invariantSlice (mem_invariantSlice_self t₀)
  refine ⟨lt_of_le_of_ne hIcc.1 (fun h0 ↦ hnotMem (Or.inl (h0 ▸ mem_invariantSlice_self t₀))),
    lt_of_le_of_ne hIcc.2 (fun h1 ↦ hnotMem (Or.inr (h1.symm ▸ mem_invariantSlice_self t₀)))⟩

private lemma limitCoeff_eq_sliceLimitCoeff (a b : ℝ) (t₀ : StdSimplex ℝ (Fin 4)) (x u : ℝ) :
    limitCoeff a b t₀ x u = sliceLimitCoeff a b (t₀.weights 0 + t₀.weights 1) x u := by
  rw [limitCoeff_def, sliceLimitCoeff_def]
  have h23 : t₀.weights 2 + t₀.weights 3 = 1 - (t₀.weights 0 + t₀.weights 1) := by
    linarith [sum_weights_fin_four t₀]
  rw [h23]

/-- Positivity of the denominator `(u₀ + v₀) * a + (x₀ + y₀) * b` whenever `a, b ∈ [0, 1]`,
`a + b ≠ 0`, and `(x₀ + y₀) * (u₀ + v₀) ≠ 0`. -/
theorem limitDenom_init_pos {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0)
    {t₀ : StdSimplex ℝ (Fin 4)}
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    0 < (t₀.weights 2 + t₀.weights 3) * a + (t₀.weights 0 + t₀.weights 1) * b := by
  have hα := alpha_mem_Ioo_of_mul_ne_zero ht₀
  have hpos := limitDenom_pos ha hb hab hα
  rw [limitDenom_def] at hpos
  have h23 : t₀.weights 2 + t₀.weights 3 = 1 - (t₀.weights 0 + t₀.weights 1) := by
    linarith [sum_weights_fin_four t₀]
  rwa [h23]

/-- Explicit asymptotic limit distribution in `StdSimplex ℝ (Fin 4)` for an interior initial state
satisfying `(x₀ + y₀)(u₀ + v₀) ≠ 0`. -/
noncomputable def interiorLimit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0)
    (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    StdSimplex ℝ (Fin 4) :=
  sliceLimitSimplex ha hb hab (alpha_mem_Ioo_of_mul_ne_zero ht₀) t₀ (mem_invariantSlice_self t₀)

/-- First gamete coordinate of `interiorLimit`. -/
@[simp, grind =]
theorem weights_interiorLimit_zero {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    (interiorLimit ha hb hab t₀ ht₀).weights 0 =
      limitCoeff a b t₀ (t₀.weights 0) (t₀.weights 2) * (t₀.weights 0 + t₀.weights 1) := by
  rw [interiorLimit, weights_sliceLimitSimplex_zero, limitCoeff_eq_sliceLimitCoeff]

/-- Second gamete coordinate of `interiorLimit`. -/
@[simp, grind =]
theorem weights_interiorLimit_one {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    (interiorLimit ha hb hab t₀ ht₀).weights 1 =
      limitCoeff a b t₀ (t₀.weights 1) (t₀.weights 3) * (t₀.weights 0 + t₀.weights 1) := by
  rw [interiorLimit, weights_sliceLimitSimplex_one, limitCoeff_eq_sliceLimitCoeff]

/-- Third gamete coordinate of `interiorLimit`. -/
@[simp, grind =]
theorem weights_interiorLimit_two {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    (interiorLimit ha hb hab t₀ ht₀).weights 2 =
      limitCoeff a b t₀ (t₀.weights 0) (t₀.weights 2) * (t₀.weights 2 + t₀.weights 3) := by
  rw [interiorLimit, weights_sliceLimitSimplex_two, limitCoeff_eq_sliceLimitCoeff]
  have h23 : 1 - (t₀.weights 0 + t₀.weights 1) = t₀.weights 2 + t₀.weights 3 := by
    linarith [sum_weights_fin_four t₀]
  rw [h23]

/-- Fourth gamete coordinate of `interiorLimit`. -/
@[simp, grind =]
theorem weights_interiorLimit_three {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    (interiorLimit ha hb hab t₀ ht₀).weights 3 =
      limitCoeff a b t₀ (t₀.weights 1) (t₀.weights 3) * (t₀.weights 2 + t₀.weights 3) := by
  rw [interiorLimit, weights_sliceLimitSimplex_three, limitCoeff_eq_sliceLimitCoeff]
  have h23 : 1 - (t₀.weights 0 + t₀.weights 1) = t₀.weights 2 + t₀.weights 3 := by
    linarith [sum_weights_fin_four t₀]
  rw [h23]

/-- **Boundary equilibrium invariance**: if `(x₀ + y₀) * (u₀ + v₀) = 0`, then `t₀` is a fixed
point of `twoLocusOp ha hb`. -/
theorem isFixedPt_twoLocusOp_of_mul_eq_zero {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) = 0) :
    t₀ ∈ fixedPoints (twoLocusOp ha hb) := by
  rcases (mem_invariantSlice_zero_union_one_iff t₀).mpr ht₀ with h0 | h1
  · exact invariantSlice_zero_subset_fixedPoints ha hb h0
  · exact invariantSlice_one_subset_fixedPoints ha hb h1

/-- Constant trajectory on the boundary slices: if `(x₀ + y₀) * (u₀ + v₀) = 0`, then
`(twoLocusOp ha hb)^[n] t₀ = t₀` for every `n : ℕ`. -/
theorem iterate_twoLocusOp_eq_self_of_mul_eq_zero {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) = 0) (n : ℕ) :
    (twoLocusOp ha hb)^[n] t₀ = t₀ :=
  (isFixedPt_twoLocusOp_of_mul_eq_zero ha hb t₀ ht₀).iterate n

/-- **Interior limit equilibrium membership**: whenever `a + b ≠ 0` and
`(x₀ + y₀) * (u₀ + v₀) ≠ 0`, `interiorLimit ha hb hab t₀ ht₀` lies in
`Function.fixedPoints (twoLocusOp ha hb)`. -/
theorem interiorLimit_mem_fixedPoints {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    interiorLimit ha hb hab t₀ ht₀ ∈ fixedPoints (twoLocusOp ha hb) :=
  sliceLimitSimplex_mem_fixedPoints ha hb hab (alpha_mem_Ioo_of_mul_ne_zero ht₀) t₀
    (mem_invariantSlice_self t₀)

/-- **Interior trajectory simplex convergence**: whenever `a, b ∈ [0, 1]`, `a + b ≠ 0`, and
`(x₀ + y₀) * (u₀ + v₀) ≠ 0`, `(twoLocusOp ha hb)^[n] t₀` converges to
`interiorLimit ha hb hab t₀ ht₀` as `n → ∞`. -/
theorem tendsto_iterate_twoLocusOp_of_mul_ne_zero {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    Tendsto (fun n : ℕ ↦ (twoLocusOp ha hb)^[n] t₀) atTop
      (𝓝 (interiorLimit ha hb hab t₀ ht₀)) :=
  tendsto_iterate_twoLocusOp_on_invariantSlice ha hb hab (alpha_mem_Ioo_of_mul_ne_zero ht₀) t₀
    (mem_invariantSlice_self t₀)

/-- Coordinatewise convergence of interior trajectories: each gamete frequency coordinate
`((twoLocusOp ha hb)^[n] t₀).weights i` converges to `(interiorLimit ha hb hab t₀ ht₀).weights i`.
-/
theorem tendsto_weights_iterate_twoLocusOp_of_mul_ne_zero {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) (i : Fin 4) :
    Tendsto (fun n : ℕ ↦ ((twoLocusOp ha hb)^[n] t₀).weights i) atTop
      (𝓝 ((interiorLimit ha hb hab t₀ ht₀).weights i)) :=
  Dynamics.tendsto_stdSimplex_iff_weights.mp
    (tendsto_iterate_twoLocusOp_of_mul_ne_zero ha hb hab t₀ ht₀) i

/-- **Two-locus trajectory dichotomy**: complete asymptotic classification of trajectories
`(twoLocusOp ha hb)^[n] t₀` for every initial distribution `t₀ : StdSimplex ℝ (Fin 4)` when
`a, b ∈ [0, 1]` and `a + b ≠ 0`. -/
theorem twoLocusOp_trajectory_dichotomy {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4)) :
    ((t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) = 0 →
        t₀ ∈ fixedPoints (twoLocusOp ha hb)) ∧
      ∀ ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0,
        interiorLimit ha hb hab t₀ ht₀ ∈ fixedPoints (twoLocusOp ha hb) ∧
          Tendsto (fun n : ℕ ↦ (twoLocusOp ha hb)^[n] t₀) atTop
            (𝓝 (interiorLimit ha hb hab t₀ ht₀)) :=
  ⟨isFixedPt_twoLocusOp_of_mul_eq_zero ha hb t₀, fun ht₀ ↦
    ⟨interiorLimit_mem_fixedPoints ha hb hab t₀ ht₀,
      tendsto_iterate_twoLocusOp_of_mul_ne_zero ha hb hab t₀ ht₀⟩⟩

/-- The one-dimensional affine chord inside `invariantSlice (t₀.weights 0 + t₀.weights 1)` cut out
by the linear conservation law `b * x + a * u = b * x₀ + a * u₀`. -/
def invariantChord (a b : ℝ) (t₀ : StdSimplex ℝ (Fin 4)) : Set (StdSimplex ℝ (Fin 4)) :=
  {t ∈ invariantSlice (t₀.weights 0 + t₀.weights 1) |
    b * t.weights 0 + a * t.weights 2 = b * t₀.weights 0 + a * t₀.weights 2}

/-- Definitional unfolding of `invariantChord`. -/
theorem invariantChord_def (a b : ℝ) (t₀ : StdSimplex ℝ (Fin 4)) :
    invariantChord a b t₀ =
      {t ∈ invariantSlice (t₀.weights 0 + t₀.weights 1) |
        b * t.weights 0 + a * t.weights 2 = b * t₀.weights 0 + a * t₀.weights 2} :=
  rfl

/-- Every state `t₀` belongs to its own `invariantChord a b t₀`. -/
theorem mem_invariantChord_self (a b : ℝ) (t₀ : StdSimplex ℝ (Fin 4)) :
    t₀ ∈ invariantChord a b t₀ :=
  ⟨mem_invariantSlice_self t₀, rfl⟩

/-- `invariantChord a b t₀` is forward-invariant under `twoLocusOp ha hb`. -/
theorem mapsTo_twoLocusOp_invariantChord {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t₀ : StdSimplex ℝ (Fin 4)) :
    MapsTo (twoLocusOp ha hb) (invariantChord a b t₀) (invariantChord a b t₀) := by
  rintro t ⟨ht_slice, ht_cons⟩
  refine ⟨mapsTo_twoLocusOp_invariantSlice ha hb _ ht_slice, ?_⟩
  rw [weights_twoLocusOp_apply, weights_twoLocusOp_apply, twoLocusVec_zero, twoLocusVec_two,
    ← ht_cons]
  ring

/-- `interiorLimit ha hb hab t₀ ht₀` lies in `invariantSlice (t₀.weights 0 + t₀.weights 1)`. -/
theorem interiorLimit_mem_invariantSlice {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    interiorLimit ha hb hab t₀ ht₀ ∈ invariantSlice (t₀.weights 0 + t₀.weights 1) := by
  let α : ℝ := t₀.weights 0 + t₀.weights 1
  have hα : α ∈ Ioo 0 1 := alpha_mem_Ioo_of_mul_ne_zero ht₀
  have h23_t₀ : t₀.weights 2 + t₀.weights 3 = 1 - α := by linarith [sum_weights_fin_four t₀]
  have hadd := sliceLimitCoeff_add_eq_one ha hb hab hα (mem_invariantSlice_self t₀)
  refine ⟨?_, ?_⟩
  · rw [weights_interiorLimit_zero, weights_interiorLimit_one, limitCoeff_eq_sliceLimitCoeff,
      limitCoeff_eq_sliceLimitCoeff]
    calc
      sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * α +
          sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * α
        = (sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) +
            sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3)) * α := by ring
      _ = α := by rw [hadd, one_mul]
  · rw [weights_interiorLimit_two, weights_interiorLimit_three, limitCoeff_eq_sliceLimitCoeff,
      limitCoeff_eq_sliceLimitCoeff, h23_t₀]
    calc
      sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) * (1 - α) +
          sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3) * (1 - α)
        = (sliceLimitCoeff a b α (t₀.weights 0) (t₀.weights 2) +
            sliceLimitCoeff a b α (t₀.weights 1) (t₀.weights 3)) * (1 - α) := by ring
      _ = 1 - α := by rw [hadd, one_mul]

/-- For an interior initial state `(x₀ + y₀) * (u₀ + v₀) ≠ 0` with `a + b ≠ 0`,
`invariantChord a b t₀` intersects `Function.fixedPoints (twoLocusOp ha hb)` in the unique
singleton `{interiorLimit ha hb hab t₀ ht₀}`. -/
theorem invariantChord_inter_fixedPoints_eq_singleton {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4))
    (ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) ≠ 0) :
    invariantChord a b t₀ ∩ fixedPoints (twoLocusOp ha hb) =
      {interiorLimit ha hb hab t₀ ht₀} := by
  let α : ℝ := t₀.weights 0 + t₀.weights 1
  have hα : α ∈ Ioo 0 1 := alpha_mem_Ioo_of_mul_ne_zero ht₀
  have hden : (1 - α) * a + α * b ≠ 0 := by
    have hpos := limitDenom_pos ha hb hab hα
    rw [limitDenom_def] at hpos
    exact hpos.ne'
  have h23_t₀ : t₀.weights 2 + t₀.weights 3 = 1 - α := by
    linarith [sum_weights_fin_four t₀]
  have hlim_slice := interiorLimit_mem_invariantSlice ha hb hab t₀ ht₀
  ext t
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨ht01, ht23⟩, ht_cons⟩, ht_fix⟩
    have hD : t.weights 1 * t.weights 2 - t.weights 0 * t.weights 3 = 0 :=
      (mem_fixedPoints_twoLocusOp_iff ha hb hab t).mp ht_fix
    have ht1 : t.weights 1 = α - t.weights 0 := by linarith
    have ht3 : t.weights 3 = 1 - α - t.weights 2 := by linarith
    have hrel : α * t.weights 2 - (1 - α) * t.weights 0 = 0 := by
      rw [ht1, ht3] at hD
      linarith
    have hx_mul :
        t.weights 0 * ((1 - α) * a + α * b) =
          (b * t₀.weights 0 + a * t₀.weights 2) * α := by
      calc
        t.weights 0 * ((1 - α) * a + α * b)
          = α * (b * t.weights 0 + a * t.weights 2) -
              a * (α * t.weights 2 - (1 - α) * t.weights 0) := by ring
        _ = (b * t₀.weights 0 + a * t₀.weights 2) * α := by rw [ht_cons, hrel]; ring
    have hu_mul :
        t.weights 2 * ((1 - α) * a + α * b) =
          (b * t₀.weights 0 + a * t₀.weights 2) * (1 - α) := by
      calc
        t.weights 2 * ((1 - α) * a + α * b)
          = (1 - α) * (b * t.weights 0 + a * t.weights 2) +
              b * (α * t.weights 2 - (1 - α) * t.weights 0) := by ring
        _ = (b * t₀.weights 0 + a * t₀.weights 2) * (1 - α) := by rw [ht_cons, hrel]; ring
    have hx_eq : t.weights 0 = (interiorLimit ha hb hab t₀ ht₀).weights 0 := by
      apply mul_right_cancel₀ hden
      rw [hx_mul, weights_interiorLimit_zero, limitCoeff_def, h23_t₀]
      change (b * t₀.weights 0 + a * t₀.weights 2) * α =
        (b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) * α *
          ((1 - α) * a + α * b)
      rw [mul_right_comm, div_mul_cancel₀ _ hden]
    have hu_eq : t.weights 2 = (interiorLimit ha hb hab t₀ ht₀).weights 2 := by
      apply mul_right_cancel₀ hden
      rw [hu_mul, weights_interiorLimit_two, limitCoeff_def, h23_t₀]
      change (b * t₀.weights 0 + a * t₀.weights 2) * (1 - α) =
        (b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) * (1 - α) *
          ((1 - α) * a + α * b)
      rw [mul_right_comm, div_mul_cancel₀ _ hden]
    ext i
    fin_cases i <;> dsimp
    · exact hx_eq
    · linarith [hlim_slice.1, hx_eq]
    · exact hu_eq
    · linarith [hlim_slice.2, hu_eq]
  · rintro rfl
    refine ⟨⟨hlim_slice, ?_⟩, interiorLimit_mem_fixedPoints ha hb hab t₀ ht₀⟩
    rw [weights_interiorLimit_zero, weights_interiorLimit_two, limitCoeff_def, h23_t₀]
    change b * ((b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) * α) +
      a * ((b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) * (1 - α)) =
        b * t₀.weights 0 + a * t₀.weights 2
    have hmul :
        b * ((b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) * α) +
            a * ((b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) * (1 - α)) =
          (b * t₀.weights 0 + a * t₀.weights 2) / ((1 - α) * a + α * b) *
            ((1 - α) * a + α * b) := by ring
    rw [hmul, div_mul_cancel₀ _ hden]

/-- **Invariant set with unique equilibrium**: for any `a, b ∈ [0, 1]` with `a + b ≠ 0` and any
initial point `t₀ : StdSimplex ℝ (Fin 4)`, there exists a `twoLocusOp`-invariant subset `S ⊆ S^3`
containing `t₀` and a unique fixed point `t_lim ∈ S ∩ Fix(W)` such that
`(twoLocusOp ha hb)^[n] t₀ → t_lim` as `n → ∞`. -/
theorem exists_invariantSet_unique_fixedPoint_tendsto {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4)) :
    ∃ (S : Set (StdSimplex ℝ (Fin 4))) (t_lim : StdSimplex ℝ (Fin 4)),
      t₀ ∈ S ∧
        MapsTo (twoLocusOp ha hb) S S ∧
        S ∩ fixedPoints (twoLocusOp ha hb) = {t_lim} ∧
        Tendsto (fun n : ℕ ↦ (twoLocusOp ha hb)^[n] t₀) atTop (𝓝 t_lim) := by
  by_cases ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) = 0
  · have hfix : t₀ ∈ fixedPoints (twoLocusOp ha hb) :=
      isFixedPt_twoLocusOp_of_mul_eq_zero ha hb t₀ ht₀
    refine ⟨{t₀}, t₀, rfl, ?_, ?_, ?_⟩
    · rintro t rfl
      exact hfix
    · ext t
      simp only [mem_inter_iff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact hfix
    · exact tendsto_const_nhds.congr fun n ↦
        (iterate_twoLocusOp_eq_self_of_mul_eq_zero ha hb t₀ ht₀ n).symm
  · exact ⟨invariantChord a b t₀, interiorLimit ha hb hab t₀ ht₀,
      mem_invariantChord_self a b t₀,
      mapsTo_twoLocusOp_invariantChord ha hb t₀,
      invariantChord_inter_fixedPoints_eq_singleton ha hb hab t₀ ht₀,
      tendsto_iterate_twoLocusOp_of_mul_ne_zero ha hb hab t₀ ht₀⟩

/-- **Unconditional invariant set with unique equilibrium**: for any `a, b ∈ [0, 1]` (including
the identity boundary `a = b = 0`) and any initial point `t₀ : StdSimplex ℝ (Fin 4)`, there exists
a `twoLocusOp`-invariant subset `S ⊆ S^3` containing `t₀` and a unique fixed point
`t_lim ∈ S ∩ Fix(W)` such that `(twoLocusOp ha hb)^[n] t₀ → t_lim` as `n → ∞`. -/
theorem exists_invariantSet_unique_fixedPoint_tendsto_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (t₀ : StdSimplex ℝ (Fin 4)) :
    ∃ (S : Set (StdSimplex ℝ (Fin 4))) (t_lim : StdSimplex ℝ (Fin 4)),
      t₀ ∈ S ∧
        MapsTo (twoLocusOp ha hb) S S ∧
        S ∩ fixedPoints (twoLocusOp ha hb) = {t_lim} ∧
        Tendsto (fun n : ℕ ↦ (twoLocusOp ha hb)^[n] t₀) atTop (𝓝 t_lim) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith [ha.1, hb.1]
    have hb0 : b = 0 := by linarith [ha.1, hb.1]
    subst ha0 hb0
    have hfix : t₀ ∈ fixedPoints (twoLocusOp ha hb) := by
      simp [twoLocusOp_zero_zero]
    refine ⟨{t₀}, t₀, rfl, ?_, ?_, ?_⟩
    · rintro t rfl
      exact hfix
    · ext t
      simp only [mem_inter_iff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact hfix
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      simp [twoLocusOp_zero_zero]
  · exact exists_invariantSet_unique_fixedPoint_tendsto ha hb hab t₀

/-! ### Biological interpretations — asymptotic linkage equilibrium -/

/-- Exact one-step multiplicative scaling of linkage disequilibrium:
`D(twoLocusVec a b x) = (1 - (x 2 + x 3) * a - (x 0 + x 1) * b) * D(x)` for all `x : Fin 4 → ℝ`. -/
theorem linkageDisequilibrium_twoLocusVec (a b : ℝ) (x : Fin 4 → ℝ) :
    linkageDisequilibrium (twoLocusVec a b x) =
      (1 - (x 2 + x 3) * a - (x 0 + x 1) * b) * linkageDisequilibrium x := by
  rw [linkageDisequilibrium_def, twoLocusVec_zero, twoLocusVec_one, twoLocusVec_two,
    twoLocusVec_three, linkageDisequilibrium_def]
  ring

/-- Along every simplex trajectory `(twoLocusOp ha hb)^[n] t₀`, linkage disequilibrium decays
geometrically as `(secondEigenvalue a b (t₀.weights 0 + t₀.weights 1)) ^ n * D(t₀)`. -/
theorem linkageDisequilibrium_iterate_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t₀ : StdSimplex ℝ (Fin 4)) (n : ℕ) :
    linkageDisequilibrium (((twoLocusOp ha hb)^[n] t₀).weights) =
      secondEigenvalue a b (t₀.weights 0 + t₀.weights 1) ^ n *
        linkageDisequilibrium t₀.weights := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hslice := iterate_twoLocusOp_mem_invariantSlice ha hb (mem_invariantSlice_self t₀) n
    rw [Function.iterate_succ_apply', coe_weights_twoLocusOp, linkageDisequilibrium_twoLocusVec,
      hslice.1, hslice.2, ← secondEigenvalue_def, ih, pow_succ', mul_assoc]

/-- **Asymptotic linkage equilibrium**: for any `a, b ∈ [0, 1]` with `a + b ≠ 0` and any initial
gamete state `t₀ : StdSimplex ℝ (Fin 4)`, the linkage disequilibrium `yₙ uₙ - xₙ vₙ` along
`(twoLocusOp ha hb)^[n] t₀` converges to `0` as `n → ∞`. -/
theorem tendsto_linkageDisequilibrium_iterate_zero {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a + b ≠ 0) (t₀ : StdSimplex ℝ (Fin 4)) :
    Tendsto
      (fun n : ℕ ↦
        ((twoLocusOp ha hb)^[n] t₀).weights 1 * ((twoLocusOp ha hb)^[n] t₀).weights 2 -
          ((twoLocusOp ha hb)^[n] t₀).weights 0 * ((twoLocusOp ha hb)^[n] t₀).weights 3)
      atTop (𝓝 0) := by
  by_cases ht₀ : (t₀.weights 0 + t₀.weights 1) * (t₀.weights 2 + t₀.weights 3) = 0
  · have hfix := isFixedPt_twoLocusOp_of_mul_eq_zero ha hb t₀ ht₀
    have hD0 :
        t₀.weights 1 * t₀.weights 2 - t₀.weights 0 * t₀.weights 3 = 0 :=
      (mem_fixedPoints_twoLocusOp_iff ha hb hab t₀).mp hfix
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [iterate_twoLocusOp_eq_self_of_mul_eq_zero ha hb t₀ ht₀ n, hD0]
  · have hw := tendsto_weights_iterate_twoLocusOp_of_mul_ne_zero ha hb hab t₀ ht₀
    have hlim_zero :
        (interiorLimit ha hb hab t₀ ht₀).weights 1 *
            (interiorLimit ha hb hab t₀ ht₀).weights 2 -
          (interiorLimit ha hb hab t₀ ht₀).weights 0 *
            (interiorLimit ha hb hab t₀ ht₀).weights 3 = 0 :=
      (mem_fixedPoints_twoLocusOp_iff ha hb hab _).mp
        (interiorLimit_mem_fixedPoints ha hb hab t₀ ht₀)
    rw [← hlim_zero]
    exact ((hw 1).mul (hw 2)).sub ((hw 0).mul (hw 3))

/-! ### Concrete non-degenerate intended-domain witness -/

/-- Non-equilibrium four-gamete state `(1 / 2, 1 / 6, 1 / 6, 1 / 6)` in `StdSimplex ℝ (Fin 4)`. -/
noncomputable def sampleGameteState : StdSimplex ℝ (Fin 4) :=
  mkSimplexFour (1 / 2) (1 / 6) (1 / 6) (1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Joint intended-domain verification for `sampleGameteState` at `a = 1 / 2, b = 1 / 3`:
`sampleGameteState` is not in linkage equilibrium (`D = -1 / 18 ≠ 0`), lies in the interior slice
`α = 2 / 3` with `(x₀ + y₀)(u₀ + v₀) = 2 / 9 ≠ 0` and `secondEigenvalue = 11 / 18 ∈ (0, 1)`, and
its trajectory under `twoLocusOp` converges to the rational linkage-equilibrium state
`(3 / 7, 5 / 21, 3 / 14, 5 / 42)`. -/
theorem sampleGameteState_nonvacuity :
    ∃ (ha : (1 / 2 : ℝ) ∈ Icc 0 1) (hb : (1 / 3 : ℝ) ∈ Icc 0 1)
      (hab : (1 / 2 : ℝ) + 1 / 3 ≠ 0)
      (ht₀ :
        (sampleGameteState.weights 0 + sampleGameteState.weights 1) *
          (sampleGameteState.weights 2 + sampleGameteState.weights 3) ≠ 0),
      sampleGameteState ∉ fixedPoints (twoLocusOp ha hb) ∧
        (sampleGameteState.weights 0 + sampleGameteState.weights 1) *
            (sampleGameteState.weights 2 + sampleGameteState.weights 3) = 2 / 9 ∧
        0 < secondEigenvalue (1 / 2) (1 / 3) (2 / 3) ∧
        secondEigenvalue (1 / 2) (1 / 3) (2 / 3) < 1 ∧
        (interiorLimit ha hb hab sampleGameteState ht₀).weights 0 = 3 / 7 ∧
        (interiorLimit ha hb hab sampleGameteState ht₀).weights 1 = 5 / 21 ∧
        (interiorLimit ha hb hab sampleGameteState ht₀).weights 2 = 3 / 14 ∧
        (interiorLimit ha hb hab sampleGameteState ht₀).weights 3 = 5 / 42 := by
  have ha : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hb : (1 / 3 : ℝ) ∈ Icc 0 1 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 3 ≠ 0 := by norm_num
  have hmul :
      (sampleGameteState.weights 0 + sampleGameteState.weights 1) *
        (sampleGameteState.weights 2 + sampleGameteState.weights 3) = 2 / 9 := by
    norm_num [sampleGameteState]
  have ht₀ :
      (sampleGameteState.weights 0 + sampleGameteState.weights 1) *
        (sampleGameteState.weights 2 + sampleGameteState.weights 3) ≠ 0 := by
    rw [hmul]
    norm_num
  refine ⟨ha, hb, hab, ht₀, ?_, hmul, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_fixedPoints_twoLocusOp_iff ha hb hab]
    norm_num [sampleGameteState]
  · norm_num [secondEigenvalue_def]
  · norm_num [secondEigenvalue_def]
  · norm_num [weights_interiorLimit_zero, limitCoeff_def, sampleGameteState]
  · norm_num [weights_interiorLimit_one, limitCoeff_def, sampleGameteState]
  · norm_num [weights_interiorLimit_two, limitCoeff_def, sampleGameteState]
  · norm_num [weights_interiorLimit_three, limitCoeff_def, sampleGameteState]

end Papers.arxiv_2210_00247
