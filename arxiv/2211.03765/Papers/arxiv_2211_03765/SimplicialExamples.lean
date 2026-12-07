module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v2), https://arxiv.org/abs/2211.03765v2.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.StanleyReisner.EVector
public import Papers.arxiv_2211_03765.AnalyticExpHilbertSeries

/-!
# Simplicial Model Families, Exponential Hilbert Series Examples, and Dehn–Sommerville Witnesses

This module formalizes the paper-specific simplicial complex examples, closed-form coarse and fine
exponential Hilbert series, and Dehn–Sommerville witnesses from Sections 4–5 of Wayne A. Johnson's
*Exponential Hilbert series and hierarchical log-linear models* (`arXiv:2211.03765v2`), building
on the general `⊥`, `⊤`, and `simplexBoundaryUniv` theory in
`PaperLib.RingTheory.StanleyReisner.EVector`:

1. **Cyclic simplicial complex**:
   `cyclicEdge` and `cyclicComplex` construct the $m$-cycle complex $[12][23]\dots[(m-1)m][m1]$
   on `Fin m`. For $m \ge 3$, the $m$ cyclic edges have cardinality $2$ and are pairwise distinct,
   yielding face counts $(1, m, m)$, maximum face cardinality $2$, dimension $1$, $e$-vector
   $(1, -m, m)$, and Dehn–Sommerville symmetry (`isDehnSommerville_cyclicComplex`).
2. **Three-edge path complex**:
   `threeEdgePathComplex` constructs $[12][14][23]$ on `Fin 4` with facets $\{0, 1\}, \{0, 3\},
   \{1, 2\}$, face counts $(1, 4, 3)$, $e$-vector $(0, -2, 3)$, and non-Dehn–Sommerville witness
   (`not_isDehnSommerville_threeEdgePathComplex`).
3. **Main effect simplicial complex (`⊥`)**:
   Closed forms for the formal and real-analytic coarse and fine exponential Hilbert series of
   `⊥ : AbstractSimplicialComplex ι` (`coarseExpHilbertSeries_bot`,
   `evalCoarseExpHilbertSeries_bot`, `fineExpHilbertSeries_bot`, `evalFineExpHilbertSeries_bot`),
   plus the `m = 2` positive witness (`isDehnSommerville_bot_fin_two`) and `m ≠ 2` negative
   witnesses (`not_isDehnSommerville_bot_fin_of_ne_two`).
4. **Saturated simplicial complex (`⊤`)**:
   Closed forms for the formal and real-analytic coarse and fine exponential Hilbert series of
   `⊤ : AbstractSimplicialComplex ι` (`coarseExpHilbertSeries_top`, `fineExpHilbertSeries_top`,
   `evalCoarseExpHilbertSeries_top`, `evalFineExpHilbertSeries_top`).
5. **Boundary of the saturated model and tetrahedron boundary**:
   Identification `cyclicComplex_three_eq_simplexBoundaryUniv`, odd-$\lvert\iota\rvert$ sign
   counterexample on `Fin 3` (`erratum_eCoeff_simplexBoundaryUniv_fin_three`), and specialization to
   the tetrahedron boundary `simplexBoundaryUniv (Fin 4)` with face counts $(1, 4, 6, 4)$ and
   $e$-vector $(-1, 4, -6, 4)$.

## Main declarations

- **Cyclic complex**: `cyclicEdge`, `cyclicEdge_def`, `card_cyclicEdge`, `cyclicEdge_injective`,
  `cyclicComplex`, `cyclicComplex_def`, `mem_cyclicComplex_iff`, `cyclicEdge_mem_cyclicComplex`,
  `faceCount_cyclicComplex_zero`, `faceCount_cyclicComplex_one`, `faceCount_cyclicComplex_two`,
  `faceCount_cyclicComplex_eq_zero_of_ge`, `maxFaceCard_cyclicComplex`, `dimension_cyclicComplex`,
  `eCoeff_cyclicComplex_zero`, `eCoeff_cyclicComplex_one`, `eCoeff_cyclicComplex_two`,
  `isDehnSommerville_cyclicComplex`.
- **Three-edge path complex**: `threeEdgePathComplex`, `threeEdgePathComplex_def`,
  `mem_threeEdgePathComplex_iff`, `faceCount_threeEdgePathComplex_zero`,
  `faceCount_threeEdgePathComplex_one`, `faceCount_threeEdgePathComplex_two`,
  `faceCount_threeEdgePathComplex_eq_zero_of_ge`, `maxFaceCard_threeEdgePathComplex`,
  `dimension_threeEdgePathComplex`, `eCoeff_threeEdgePathComplex_zero`,
  `eCoeff_threeEdgePathComplex_one`, `eCoeff_threeEdgePathComplex_two`,
  `not_isDehnSommerville_threeEdgePathComplex`.
- **Main effect (`⊥`) and saturated (`⊤`) series**: `coarseExpHilbertSeries_bot`,
  `evalCoarseExpHilbertSeries_bot`, `fineExpHilbertSeries_bot`, `evalFineExpHilbertSeries_bot`,
  `isDehnSommerville_bot_fin_two`, `not_isDehnSommerville_bot_fin_of_ne_two`,
  `coarseExpHilbertSeries_top`, `fineExpHilbertSeries_top`, `evalCoarseExpHilbertSeries_top`,
  `evalFineExpHilbertSeries_top`.
- **Simplex boundary & tetrahedron boundary**: `eCoeff_simplexBoundaryUniv_fin_three_zero`,
  `erratum_eCoeff_simplexBoundaryUniv_fin_three`, `cyclicComplex_three_eq_simplexBoundaryUniv`,
  `faceCount_tetrahedronBoundary_zero`, `faceCount_tetrahedronBoundary_one`,
  `faceCount_tetrahedronBoundary_two`, `faceCount_tetrahedronBoundary_three`,
  `faceCount_tetrahedronBoundary_eq_zero_of_ge`, `maxFaceCard_tetrahedronBoundary`,
  `dimension_tetrahedronBoundary`, `eCoeff_tetrahedronBoundary_zero`,
  `eCoeff_tetrahedronBoundary_one`, `eCoeff_tetrahedronBoundary_two`,
  `eCoeff_tetrahedronBoundary_three`, `isDehnSommerville_tetrahedronBoundary`.

## Source correspondence

- `arXiv:2211.03765v2`, Section 4 (cyclic model $[12][23]\dots[(m-1)m][m1]$):
  `cyclicEdge`–`isDehnSommerville_cyclicComplex`.
- `arXiv:2211.03765v2`, Section 4 (three-edge path $[12][14][23]$, Eq. `(4.3)`):
  `threeEdgePathComplex`–`not_isDehnSommerville_threeEdgePathComplex`.
- `arXiv:2211.03765v2`, Section 4 (tetrahedron boundary):
  `faceCount_tetrahedronBoundary_zero`–`isDehnSommerville_tetrahedronBoundary`.
- `arXiv:2211.03765v2`, Section 5, Example 1 (Main Effect Model, Eqs. `(5.1)`–`(5.2)`):
  `coarseExpHilbertSeries_bot`, `evalCoarseExpHilbertSeries_bot`, `fineExpHilbertSeries_bot`,
  `evalFineExpHilbertSeries_bot`, `isDehnSommerville_bot_fin_two`,
  `not_isDehnSommerville_bot_fin_of_ne_two`.
- `arXiv:2211.03765v2`, Section 5, Example 2 (Saturated Model):
  `coarseExpHilbertSeries_top`, `fineExpHilbertSeries_top`, `evalCoarseExpHilbertSeries_top`,
  `evalFineExpHilbertSeries_top`.
- `arXiv:2211.03765v2`, Section 5, final example (boundary of the saturated model):
  `eCoeff_simplexBoundaryUniv_fin_three_zero`, `erratum_eCoeff_simplexBoundaryUniv_fin_three`,
  `cyclicComplex_three_eq_simplexBoundaryUniv`.

## Formalization notes

- **Section 5, opening remark on the main effect model ($m = 2$ edge case)**:
  Section 5 (p. 5) remarks unconditionally that the main effect model is not DS-hierarchical.
  On `Fin m` with $m \ge 1$, Dehn–Sommerville symmetry fails for $m = 1$ and every $m \ge 3$
  (`not_isDehnSommerville_bot_fin_of_ne_two`), while at $m = 2$ the two disjoint vertices form
  the $0$-sphere $\partial\Delta_1$ and satisfy `IsDehnSommerville`
  (`isDehnSommerville_bot_fin_two`, from `AbstractSimplicialComplex.isDehnSommerville_bot_iff`).
- **Section 5, final example ($e$-vector sign parity on the simplex boundary)**:
  Section 5 (p. 6) writes $E_k = (-1)^{k+1} f_{k-1}$ for $\partial\Delta_{m-1}$ ($m \ge 2$).
  In general, $E_k = (-1)^{m - 1 - k} \binom{m}{k}$, which matches $(-1)^{k+1}$ for even $m$
  (`AbstractSimplicialComplex.eCoeff_simplexBoundaryUniv_of_even`, including $m = 4$), whereas for
  odd $m$ the sign is negated; at $m = 3$, $k = 0$, $E_0 = 1 \ne -1$
  (`eCoeff_simplexBoundaryUniv_fin_three_zero`, `erratum_eCoeff_simplexBoundaryUniv_fin_three`).
-/

public section

namespace Papers.arxiv_2211_03765

open AbstractSimplicialComplex

/-! ### 1. Cyclic Simplicial Complex -/

section CyclicComplex

/-- The `i`-th cyclic edge `{i, (i + 1) mod m}` on `Fin m` for nonzero `m`. -/
def cyclicEdge (m : ℕ) [NeZero m] (i : Fin m) : Finset (Fin m) :=
  {i, ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩}

/-- Definitional formula for `cyclicEdge`. -/
theorem cyclicEdge_def (m : ℕ) [NeZero m] (i : Fin m) :
    cyclicEdge m i = {i, ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩} := by
  rfl

private theorem mod_succ_eq_ite {m a : ℕ} (ha : a < m) :
    (a + 1) % m = if a + 1 = m then 0 else a + 1 := by
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

/-- When `2 ≤ m`, every cyclic edge `cyclicEdge m i` has cardinality `2`. -/
theorem card_cyclicEdge {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) :
    (cyclicEdge m i).card = 2 := by
  rw [cyclicEdge_def]
  refine Finset.card_pair fun h ↦ ?_
  have hval : i.1 = (i.1 + 1) % m := congrArg Fin.val h
  rw [mod_succ_eq_ite i.2] at hval
  split_ifs at hval <;> omega

/-- When `3 ≤ m`, the cyclic edge map `i ↦ cyclicEdge m i` is injective on `Fin m`. -/
theorem cyclicEdge_injective {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (cyclicEdge m) := by
  intro i j hij
  by_contra hne
  have hi_mem : i ∈ cyclicEdge m j := hij ▸ Finset.mem_insert_self i _
  have hj_mem : j ∈ cyclicEdge m i := hij.symm ▸ Finset.mem_insert_self j _
  rw [cyclicEdge_def, Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
  have hij' : i.1 = (j.1 + 1) % m := congrArg Fin.val (hi_mem.resolve_left hne)
  have hji' : j.1 = (i.1 + 1) % m := congrArg Fin.val (hj_mem.resolve_left (Ne.symm hne))
  rw [mod_succ_eq_ite j.2] at hij'
  rw [mod_succ_eq_ite i.2] at hji'
  split_ifs at hij' hji' <;> omega

/-- The cyclic abstract simplicial complex on `Fin m`, whose faces are all singletons and all
cyclic edges `cyclicEdge m i`. -/
def cyclicComplex (m : ℕ) : AbstractSimplicialComplex (Fin m) where
  faces := {σ | σ.Nonempty ∧ (σ.card = 1 ∨ ∃ i : Fin m, σ = @cyclicEdge m ⟨i.pos.ne'⟩ i)}
  isRelLowerSet_faces := by
    intro σ ⟨hne, hσ⟩
    refine ⟨hne, fun {τ} hτσ hτ ↦ ⟨hτ, ?_⟩⟩
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτ
    rcases hσ with hc | ⟨i, rfl⟩
    · have hle : τ.card ≤ 1 := hc ▸ Finset.card_le_card hτσ
      exact Or.inl (by omega)
    · have hle2 : (@cyclicEdge m ⟨i.pos.ne'⟩ i).card ≤ 2 := Finset.card_insert_le _ _
      have hτle : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans hle2
      by_cases hc1 : τ.card = 1
      · exact Or.inl hc1
      · exact Or.inr ⟨i, Finset.eq_of_subset_of_card_le hτσ (by omega)⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inl (Finset.card_singleton v)⟩

/-- Underlying face set of `cyclicComplex`. -/
theorem cyclicComplex_def (m : ℕ) :
    (cyclicComplex m).faces =
      {σ | σ.Nonempty ∧ (σ.card = 1 ∨ ∃ i : Fin m, σ = @cyclicEdge m ⟨i.pos.ne'⟩ i)} := by
  rfl

/-- Membership characterization for `cyclicComplex m`: `σ` is nonempty and either a singleton or a
cyclic edge. -/
@[simp, grind =]
theorem mem_cyclicComplex_iff {m : ℕ} {σ : Finset (Fin m)} :
    σ ∈ cyclicComplex m ↔
      σ.Nonempty ∧ (σ.card = 1 ∨ ∃ i : Fin m, σ = @cyclicEdge m ⟨i.pos.ne'⟩ i) := by
  rfl

/-- Every cyclic edge `cyclicEdge m i` belongs to `cyclicComplex m`. -/
theorem cyclicEdge_mem_cyclicComplex (m : ℕ) [NeZero m] (i : Fin m) :
    cyclicEdge m i ∈ cyclicComplex m := by
  rw [mem_cyclicComplex_iff]
  exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨i, rfl⟩⟩

private theorem card_le_two_of_mem_cyclicComplex {m : ℕ} {F : Finset (Fin m)}
    (hF : F ∈ (cyclicComplex m).faceIdeal.ofSetLowerSet) : F.card ≤ 2 := by
  rcases mem_ofSetLowerSet_faceIdeal_iff.mp hF with rfl | hmem
  · simp
  · rcases (mem_cyclicComplex_iff.mp hmem).2 with hc | ⟨i, rfl⟩
    · omega
    · exact Finset.card_insert_le _ _

/-- The empty-face count `faceCount 0` of `cyclicComplex m` equals `1`. -/
theorem faceCount_cyclicComplex_zero (m : ℕ) :
    (cyclicComplex m).faceIdeal.ofSetLowerSet.faceCount 0 = 1 :=
  faceCount_ofSetLowerSet_zero (cyclicComplex m)

/-- The vertex count `faceCount 1` of `cyclicComplex m` equals `m`. -/
theorem faceCount_cyclicComplex_one (m : ℕ) :
    (cyclicComplex m).faceIdeal.ofSetLowerSet.faceCount 1 = m := by
  simp [faceCount_ofSetLowerSet_one]

/-- When `3 ≤ m`, the edge count `faceCount 2` of `cyclicComplex m` equals `m`. -/
theorem faceCount_cyclicComplex_two {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).faceIdeal.ofSetLowerSet.faceCount 2 = m := by
  have : NeZero m := ⟨by omega⟩
  have hfaces : (cyclicComplex m).faceIdeal.ofSetLowerSet.facesOfCard 2 =
      Finset.univ.image (cyclicEdge m) := by
    ext σ
    rw [LowerSet.mem_facesOfCard, mem_ofSetLowerSet_faceIdeal_iff, mem_cyclicComplex_iff,
      Finset.mem_image]
    constructor
    · rintro ⟨hσ, hcard⟩
      rcases hσ with rfl | ⟨_, hc | ⟨i, rfl⟩⟩
      · simp at hcard
      · omega
      · exact ⟨i, Finset.mem_univ i, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨Or.inr (cyclicEdge_mem_cyclicComplex m i), card_cyclicEdge (by omega) i⟩
  rw [LowerSet.faceCount_def, hfaces,
    Finset.card_image_of_injective _ (cyclicEdge_injective hm), Finset.card_univ, Fintype.card_fin]

/-- For `3 ≤ k`, `cyclicComplex m` has zero faces of cardinality `k`. -/
theorem faceCount_cyclicComplex_eq_zero_of_ge {m k : ℕ} (hk : 3 ≤ k) :
    (cyclicComplex m).faceIdeal.ofSetLowerSet.faceCount k = 0 :=
  LowerSet.faceCount_eq_zero_of_gt (fun _ hF ↦ card_le_two_of_mem_cyclicComplex hF) (by omega)

/-- When `3 ≤ m`, `(cyclicComplex m).maxFaceCard = 2`. -/
theorem maxFaceCard_cyclicComplex {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).maxFaceCard = 2 := by
  have : NeZero m := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hcard⟩ := exists_mem_card_eq_maxFaceCard (cyclicComplex m)
    exact hcard ▸ card_le_two_of_mem_cyclicComplex hF
  · have hmem := cyclicEdge_mem_cyclicComplex m ⟨0, by omega⟩
    simpa [card_cyclicEdge (m := m) (by omega)] using card_le_maxFaceCard_of_mem hmem

/-- When `3 ≤ m`, `(cyclicComplex m).dimension = 1`. -/
theorem dimension_cyclicComplex {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).dimension = (1 : WithBot ℕ∞) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [dimension_eq_maxFaceCard_sub_one, maxFaceCard_cyclicComplex hm]
  rfl

/-- When `3 ≤ m`, the `0`-th `e`-vector coefficient of `cyclicComplex m` equals `1`. -/
theorem eCoeff_cyclicComplex_zero {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).eCoeff 0 = 1 := by
  rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_cyclicComplex hm]; omega),
    maxFaceCard_cyclicComplex hm]
  have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    faceCount_cyclicComplex_zero, faceCount_cyclicComplex_one, faceCount_cyclicComplex_two hm]
  norm_num

/-- When `3 ≤ m`, the `1`-st `e`-vector coefficient of `cyclicComplex m` equals `-m`. -/
theorem eCoeff_cyclicComplex_one {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).eCoeff 1 = -(m : ℤ) := by
  rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_cyclicComplex hm]; omega),
    maxFaceCard_cyclicComplex hm]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton,
    faceCount_cyclicComplex_one, faceCount_cyclicComplex_two hm]
  norm_num
  ring

/-- When `3 ≤ m`, the `2`-nd `e`-vector coefficient of `cyclicComplex m` equals `m`. -/
theorem eCoeff_cyclicComplex_two {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).eCoeff 2 = (m : ℤ) := by
  rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_cyclicComplex hm]),
    maxFaceCard_cyclicComplex hm]
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton, faceCount_cyclicComplex_two hm]
  norm_num

/-- When `3 ≤ m`, `cyclicComplex m` satisfies `IsDehnSommerville`. -/
theorem isDehnSommerville_cyclicComplex {m : ℕ} (hm : 3 ≤ m) :
    (cyclicComplex m).IsDehnSommerville := by
  rw [isDehnSommerville_iff_eCoeff_eq]
  intro k hk
  rw [maxFaceCard_cyclicComplex hm] at hk ⊢
  interval_cases k
  · rw [eCoeff_cyclicComplex_zero hm, faceCount_cyclicComplex_zero]; norm_num
  · rw [eCoeff_cyclicComplex_one hm, faceCount_cyclicComplex_one]; norm_num
  · rw [eCoeff_cyclicComplex_two hm, faceCount_cyclicComplex_two hm]; norm_num

end CyclicComplex

/-! ### 2. Three-Edge Path Complex on `Fin 4` -/

section ThreeEdgePathComplex

/-- The three-edge path complex on `Fin 4` generated by the facets `{0, 1}`, `{0, 3}`, and
`{1, 2}` (representing the path `3 - 0 - 1 - 2`, i.e. `[12][14][23]` under `1`-based indexing). -/
def threeEdgePathComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ | σ.Nonempty ∧ (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {0, 3} ∨ σ = {1, 2})}
  isRelLowerSet_faces := by
    intro σ ⟨hne, hσ⟩
    refine ⟨hne, fun {τ} hτσ hτ ↦ ⟨hτ, ?_⟩⟩
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτ
    rcases hσ with hc | rfl | rfl | rfl
    · have hle : τ.card ≤ 1 := hc ▸ Finset.card_le_card hτσ
      exact Or.inl (by omega)
    · have hτle : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by decide)
      by_cases hc1 : τ.card = 1
      · exact Or.inl hc1
      · exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hτσ (by decide +revert)))
    · have hτle : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by decide)
      by_cases hc1 : τ.card = 1
      · exact Or.inl hc1
      · exact Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hτσ (by decide +revert))))
    · have hτle : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by decide)
      by_cases hc1 : τ.card = 1
      · exact Or.inl hc1
      · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hτσ (by decide +revert))))
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inl (Finset.card_singleton v)⟩

/-- Underlying face set of `threeEdgePathComplex`. -/
theorem threeEdgePathComplex_def :
    threeEdgePathComplex.faces =
      {σ | σ.Nonempty ∧ (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {0, 3} ∨ σ = {1, 2})} := by
  rfl

/-- Membership characterization for `threeEdgePathComplex`. -/
@[simp, grind =]
theorem mem_threeEdgePathComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ threeEdgePathComplex ↔
      σ.Nonempty ∧ (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {0, 3} ∨ σ = {1, 2}) := by
  rfl

private theorem card_le_two_of_mem_threeEdgePathComplex {F : Finset (Fin 4)}
    (hF : F ∈ threeEdgePathComplex.faceIdeal.ofSetLowerSet) : F.card ≤ 2 := by
  rcases mem_ofSetLowerSet_faceIdeal_iff.mp hF with rfl | hmem
  · simp
  · rcases (mem_threeEdgePathComplex_iff.mp hmem).2 with hc | rfl | rfl | rfl
    · omega
    all_goals decide

/-- The empty-face count `faceCount 0` of `threeEdgePathComplex` equals `1`. -/
theorem faceCount_threeEdgePathComplex_zero :
    threeEdgePathComplex.faceIdeal.ofSetLowerSet.faceCount 0 = 1 :=
  faceCount_ofSetLowerSet_zero threeEdgePathComplex

/-- The vertex count `faceCount 1` of `threeEdgePathComplex` equals `4`. -/
theorem faceCount_threeEdgePathComplex_one :
    threeEdgePathComplex.faceIdeal.ofSetLowerSet.faceCount 1 = 4 := by
  simp [faceCount_ofSetLowerSet_one]

/-- The edge count `faceCount 2` of `threeEdgePathComplex` equals `3`. -/
theorem faceCount_threeEdgePathComplex_two :
    threeEdgePathComplex.faceIdeal.ofSetLowerSet.faceCount 2 = 3 := by
  have hfaces : threeEdgePathComplex.faceIdeal.ofSetLowerSet.facesOfCard 2 =
      {{0, 1}, {0, 3}, {1, 2}} := by
    ext σ
    rw [LowerSet.mem_facesOfCard, mem_ofSetLowerSet_faceIdeal_iff, mem_threeEdgePathComplex_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hc | h⟩, hcard⟩
      · simp at hcard
      · omega
      · exact h
    · rintro (rfl | rfl | rfl) <;> decide
  rw [LowerSet.faceCount_def, hfaces]
  decide

/-- For `3 ≤ k`, `threeEdgePathComplex` has zero faces of cardinality `k`. -/
theorem faceCount_threeEdgePathComplex_eq_zero_of_ge {k : ℕ} (hk : 3 ≤ k) :
    threeEdgePathComplex.faceIdeal.ofSetLowerSet.faceCount k = 0 :=
  LowerSet.faceCount_eq_zero_of_gt (fun _ hF ↦ card_le_two_of_mem_threeEdgePathComplex hF)
    (by omega)

/-- `threeEdgePathComplex` has maximum face cardinality `2`. -/
theorem maxFaceCard_threeEdgePathComplex :
    threeEdgePathComplex.maxFaceCard = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hcard⟩ := exists_mem_card_eq_maxFaceCard threeEdgePathComplex
    exact hcard ▸ card_le_two_of_mem_threeEdgePathComplex hF
  · have h01 : ({0, 1} : Finset (Fin 4)) ∈ threeEdgePathComplex := by
      rw [mem_threeEdgePathComplex_iff]; decide
    simpa using card_le_maxFaceCard_of_mem h01

/-- `threeEdgePathComplex` has dimension `1`. -/
theorem dimension_threeEdgePathComplex :
    threeEdgePathComplex.dimension = (1 : WithBot ℕ∞) := by
  rw [dimension_eq_maxFaceCard_sub_one, maxFaceCard_threeEdgePathComplex]
  rfl

/-- The `0`-th `e`-vector coefficient of `threeEdgePathComplex` equals `0`. -/
theorem eCoeff_threeEdgePathComplex_zero :
    threeEdgePathComplex.eCoeff 0 = 0 := by
  rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_threeEdgePathComplex]; omega),
    maxFaceCard_threeEdgePathComplex]
  have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    faceCount_threeEdgePathComplex_zero, faceCount_threeEdgePathComplex_one,
    faceCount_threeEdgePathComplex_two]
  norm_num

/-- The `1`-st `e`-vector coefficient of `threeEdgePathComplex` equals `-2`. -/
theorem eCoeff_threeEdgePathComplex_one :
    threeEdgePathComplex.eCoeff 1 = -2 := by
  rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_threeEdgePathComplex]; omega),
    maxFaceCard_threeEdgePathComplex]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton,
    faceCount_threeEdgePathComplex_one, faceCount_threeEdgePathComplex_two]
  norm_num

/-- The `2`-nd `e`-vector coefficient of `threeEdgePathComplex` equals `3`. -/
theorem eCoeff_threeEdgePathComplex_two :
    threeEdgePathComplex.eCoeff 2 = 3 := by
  rw [eCoeff_eq_sum_faceCount (by rw [maxFaceCard_threeEdgePathComplex]),
    maxFaceCard_threeEdgePathComplex]
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [hIcc, Finset.sum_singleton, faceCount_threeEdgePathComplex_two]
  norm_num

/-- `threeEdgePathComplex` fails `IsDehnSommerville`. -/
theorem not_isDehnSommerville_threeEdgePathComplex :
    ¬ threeEdgePathComplex.IsDehnSommerville := by
  rw [isDehnSommerville_iff_eCoeff_eq, maxFaceCard_threeEdgePathComplex]
  intro hDS
  have h0 := hDS 0 (by omega)
  rw [eCoeff_threeEdgePathComplex_zero, faceCount_threeEdgePathComplex_zero] at h0
  norm_num at h0

end ThreeEdgePathComplex

/-! ### 3. Main Effect Simplicial Complex (`⊥`) -/

section MainEffectComplex

variable {ι : Type*}

private theorem sum_facesFinset_bot {M : Type*} [AddCommMonoid M] [Fintype ι]
    (g : Finset ι → M) :
    ∑ F ∈ (⊥ : AbstractSimplicialComplex ι).faceIdeal.ofSetLowerSet.facesFinset, g F =
      g ∅ + ∑ v : ι, g {v} := by
  classical
  have hfaces : (⊥ : AbstractSimplicialComplex ι).faceIdeal.ofSetLowerSet.facesFinset =
      insert ∅ (Finset.univ.image fun v : ι ↦ ({v} : Finset ι)) := by
    ext F
    simp only [LowerSet.mem_facesFinset, mem_ofSetLowerSet_faceIdeal_iff,
      TauCeti.AbstractSimplicialComplex.mem_bot, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.imp_right fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩,
      fun h ↦ h.imp_right fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
  have hnotMem : (∅ : Finset ι) ∉ Finset.univ.image (fun v : ι ↦ ({v} : Finset ι)) := by
    simp
  rw [hfaces, Finset.sum_insert hnotMem, Finset.sum_image fun _ _ _ _ h ↦
    Finset.singleton_injective h]

/-- Formal coarse exponential Hilbert series of `⊥ : AbstractSimplicialComplex ι`. -/
theorem coarseExpHilbertSeries_bot (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι] :
    coarseExpHilbertSeries R (⊥ : AbstractSimplicialComplex ι) =
      1 + ∑ v : ι, (MvPowerSeries.formalExp (MvPowerSeries.X v) - 1) := by
  rw [coarseExpHilbertSeries_eq_sum_faces, sum_facesFinset_bot]; simp

/-- Real-analytic coarse exponential Hilbert series of `⊥ : AbstractSimplicialComplex ι`. -/
theorem evalCoarseExpHilbertSeries_bot [Fintype ι] (x : ι → ℝ) :
    evalCoarseExpHilbertSeries (⊥ : AbstractSimplicialComplex ι) x =
      1 + ∑ v : ι, (Real.exp (x v) - 1) := by
  rw [evalCoarseExpHilbertSeries_eq_sum_faces, sum_facesFinset_bot]; simp

/-- Formal fine exponential Hilbert series of `⊥ : AbstractSimplicialComplex ι`. -/
theorem fineExpHilbertSeries_bot (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι] :
    fineExpHilbertSeries R (⊥ : AbstractSimplicialComplex ι) =
      1 + (Fintype.card ι : PowerSeries R) * (PowerSeries.exp R - 1) := by
  rw [fineExpHilbertSeries_eq_sum_faces, sum_facesFinset_bot]; simp; ring

/-- Real-analytic fine exponential Hilbert series of `⊥ : AbstractSimplicialComplex ι`. -/
theorem evalFineExpHilbertSeries_bot [Fintype ι] (t : ℝ) :
    evalFineExpHilbertSeries (⊥ : AbstractSimplicialComplex ι) t =
      1 + (Fintype.card ι : ℝ) * (Real.exp t - 1) := by
  rw [evalFineExpHilbertSeries_eq_sum_faces, sum_facesFinset_bot]; simp; ring

/-- On `Fin 2`, `⊥ : AbstractSimplicialComplex (Fin 2)` satisfies `IsDehnSommerville`. -/
theorem isDehnSommerville_bot_fin_two :
    (⊥ : AbstractSimplicialComplex (Fin 2)).IsDehnSommerville := by
  rw [isDehnSommerville_bot_iff]; simp

/-- For `1 ≤ m` and `m ≠ 2`, `⊥ : AbstractSimplicialComplex (Fin m)` fails `IsDehnSommerville`. -/
theorem not_isDehnSommerville_bot_fin_of_ne_two {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≠ 2) :
    ¬ (⊥ : AbstractSimplicialComplex (Fin m)).IsDehnSommerville := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [isDehnSommerville_bot_iff, Fintype.card_fin]; exact hm2

end MainEffectComplex

/-! ### 4. Saturated Simplicial Complex (`⊤`) -/

section SaturatedComplex

variable {ι : Type*}

/-- Formal coarse exponential Hilbert series of `⊤ : AbstractSimplicialComplex ι`. -/
theorem coarseExpHilbertSeries_top (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι] :
    coarseExpHilbertSeries R (⊤ : AbstractSimplicialComplex ι) =
      ∏ v : ι, MvPowerSeries.formalExp (MvPowerSeries.X v) := by
  classical
  have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
    ext F; simp
  rw [coarseExpHilbertSeries_eq_sum_faces, ofSetLowerSet_faceIdeal_top, LowerSet.facesFinset_top,
    hpow]
  have hprod := Finset.prod_add
    (fun v : ι ↦ MvPowerSeries.formalExp (MvPowerSeries.X v : MvPowerSeries ι R) - 1)
    (fun _ : ι ↦ (1 : MvPowerSeries ι R)) Finset.univ
  simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at hprod
  exact hprod.symm

/-- Formal fine exponential Hilbert series of `⊤ : AbstractSimplicialComplex ι`. -/
theorem fineExpHilbertSeries_top (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι] :
    fineExpHilbertSeries R (⊤ : AbstractSimplicialComplex ι) =
      (PowerSeries.exp R) ^ Fintype.card ι := by
  rw [fineExpHilbertSeries_eq_sum_eCoeff, maxFaceCard_top, Finset.sum_eq_single (Fintype.card ι)]
  · rw [eCoeff_top_self, map_one, one_mul]
  · intro k _ hk; rw [eCoeff_top_of_ne hk, map_zero, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

/-- Real-analytic coarse exponential Hilbert series of `⊤ : AbstractSimplicialComplex ι`. -/
theorem evalCoarseExpHilbertSeries_top [Fintype ι] (x : ι → ℝ) :
    evalCoarseExpHilbertSeries (⊤ : AbstractSimplicialComplex ι) x =
      ∏ v : ι, Real.exp (x v) := by
  classical
  have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
    ext F; simp
  rw [evalCoarseExpHilbertSeries_eq_sum_faces, ofSetLowerSet_faceIdeal_top,
    LowerSet.facesFinset_top, hpow]
  have hprod := Finset.prod_add
    (fun v : ι ↦ Real.exp (x v) - 1) (fun _ : ι ↦ (1 : ℝ)) Finset.univ
  simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at hprod
  exact hprod.symm

/-- Real-analytic fine exponential Hilbert series of `⊤ : AbstractSimplicialComplex ι`. -/
theorem evalFineExpHilbertSeries_top [Fintype ι] (t : ℝ) :
    evalFineExpHilbertSeries (⊤ : AbstractSimplicialComplex ι) t =
      (Real.exp t) ^ Fintype.card ι := by
  rw [evalFineExpHilbertSeries_eq_sum_eCoeff, maxFaceCard_top,
    Finset.sum_eq_single (Fintype.card ι)]
  · rw [eCoeff_top_self, Int.cast_one, one_mul]
  · intro k _ hk; rw [eCoeff_top_of_ne hk, Int.cast_zero, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

end SaturatedComplex

/-! ### 5. Boundary of the Saturated Complex and the Tetrahedron Boundary -/

section SimplexBoundary

/-- On `Fin 3`, `(simplexBoundaryUniv (Fin 3)).eCoeff 0 = 1`. -/
theorem eCoeff_simplexBoundaryUniv_fin_three_zero :
    (simplexBoundaryUniv (Fin 3)).eCoeff 0 = 1 := by
  rw [eCoeff_simplexBoundaryUniv (by simp)]; decide

/-- Odd-cardinality witness on `Fin 3`: `(simplexBoundaryUniv (Fin 3)).eCoeff 0 ≠ -1`. -/
theorem erratum_eCoeff_simplexBoundaryUniv_fin_three :
    (simplexBoundaryUniv (Fin 3)).eCoeff 0 ≠ (-1 : ℤ) ^ (0 + 1) * ((3 : ℕ).choose 0 : ℤ) := by
  rw [eCoeff_simplexBoundaryUniv_fin_three_zero]; decide

/-- On `Fin 3`, `cyclicComplex 3` coincides with `simplexBoundaryUniv (Fin 3)`. -/
theorem cyclicComplex_three_eq_simplexBoundaryUniv :
    cyclicComplex 3 = simplexBoundaryUniv (Fin 3) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_cyclicComplex_iff, mem_simplexBoundaryUniv_iff]
  revert σ; decide

/-- Empty-face count `faceCount 0` of `simplexBoundaryUniv (Fin 4)` equals `1`. -/
theorem faceCount_tetrahedronBoundary_zero :
    (simplexBoundaryUniv (Fin 4)).faceIdeal.ofSetLowerSet.faceCount 0 = 1 :=
  faceCount_ofSetLowerSet_zero _

/-- Vertex count `faceCount 1` of `simplexBoundaryUniv (Fin 4)` equals `4`. -/
theorem faceCount_tetrahedronBoundary_one :
    (simplexBoundaryUniv (Fin 4)).faceIdeal.ofSetLowerSet.faceCount 1 = 4 := by
  rw [faceCount_ofSetLowerSet_one]; simp

/-- Edge count `faceCount 2` of `simplexBoundaryUniv (Fin 4)` equals `6`. -/
theorem faceCount_tetrahedronBoundary_two :
    (simplexBoundaryUniv (Fin 4)).faceIdeal.ofSetLowerSet.faceCount 2 = 6 := by
  rw [faceCount_simplexBoundaryUniv_of_lt (by simp)]; decide

/-- Triangle count `faceCount 3` of `simplexBoundaryUniv (Fin 4)` equals `4`. -/
theorem faceCount_tetrahedronBoundary_three :
    (simplexBoundaryUniv (Fin 4)).faceIdeal.ofSetLowerSet.faceCount 3 = 4 := by
  rw [faceCount_simplexBoundaryUniv_of_lt (by simp)]; decide

/-- For `4 ≤ k`, `simplexBoundaryUniv (Fin 4)` has zero faces of cardinality `k`. -/
theorem faceCount_tetrahedronBoundary_eq_zero_of_ge {k : ℕ} (hk : 4 ≤ k) :
    (simplexBoundaryUniv (Fin 4)).faceIdeal.ofSetLowerSet.faceCount k = 0 :=
  faceCount_simplexBoundaryUniv_of_ge (by simpa using hk)

/-- The tetrahedron boundary `simplexBoundaryUniv (Fin 4)` has maximum face cardinality `3`. -/
theorem maxFaceCard_tetrahedronBoundary :
    (simplexBoundaryUniv (Fin 4)).maxFaceCard = 3 := by
  rw [maxFaceCard_simplexBoundaryUniv]; simp

/-- The tetrahedron boundary `simplexBoundaryUniv (Fin 4)` has dimension `2`. -/
theorem dimension_tetrahedronBoundary :
    (simplexBoundaryUniv (Fin 4)).dimension = (2 : WithBot ℕ∞) := by
  rw [dimension_simplexBoundaryUniv]; simp

/-- The `0`-th `e`-vector coefficient of `simplexBoundaryUniv (Fin 4)` equals `-1`. -/
theorem eCoeff_tetrahedronBoundary_zero :
    (simplexBoundaryUniv (Fin 4)).eCoeff 0 = -1 := by
  rw [eCoeff_simplexBoundaryUniv (by simp)]; decide

/-- The `1`-st `e`-vector coefficient of `simplexBoundaryUniv (Fin 4)` equals `4`. -/
theorem eCoeff_tetrahedronBoundary_one :
    (simplexBoundaryUniv (Fin 4)).eCoeff 1 = 4 := by
  rw [eCoeff_simplexBoundaryUniv (by simp)]; decide

/-- The `2`-nd `e`-vector coefficient of `simplexBoundaryUniv (Fin 4)` equals `-6`. -/
theorem eCoeff_tetrahedronBoundary_two :
    (simplexBoundaryUniv (Fin 4)).eCoeff 2 = -6 := by
  rw [eCoeff_simplexBoundaryUniv (by simp)]; decide

/-- The `3`-rd `e`-vector coefficient of `simplexBoundaryUniv (Fin 4)` equals `4`. -/
theorem eCoeff_tetrahedronBoundary_three :
    (simplexBoundaryUniv (Fin 4)).eCoeff 3 = 4 := by
  rw [eCoeff_simplexBoundaryUniv (by simp)]; decide

/-- The tetrahedron boundary `simplexBoundaryUniv (Fin 4)` satisfies `IsDehnSommerville`. -/
theorem isDehnSommerville_tetrahedronBoundary :
    (simplexBoundaryUniv (Fin 4)).IsDehnSommerville :=
  isDehnSommerville_simplexBoundaryUniv (Fin 4)

end SimplexBoundary

end Papers.arxiv_2211_03765
end
