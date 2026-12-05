module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, Michael Levin, Jeremy Siegert,
   "Mardesic factorization theorem for asymptotic dimension", arXiv:2203.03274,
   https://arxiv.org/abs/2203.03274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03274.Defs

/-!
# The Cover-Induced Metric $d_{\mathcal{F}}$ and Its Coarse Geometry (`arXiv:2203.03274v1`)

This module formalizes Proposition 2.5 of Jerzy Dydak, Michael Levin, and
Jeremy Siegert, *Mardesic factorization theorem for asymptotic dimension* (`arXiv:2203.03274v1`),
under standard Lean axioms:

1. **The cover-induced integer distance (`witnessDistNat`) and metric space
   (`witnessMetricSpace`)**:
   given a sequence of `(n + 1)`-colored covers `ℱ` defining `asdim ≤ n` on `X` and a subset
   `Z ⊆ X` whose points are separated by `ℱ 0`, `witnessDistNat hℱ x y` counts the initial
   segment of cover levels separating `x` and `y` (corresponding to the maximal 1-based index
   $i \ge 1$ such that $\mathcal{F}_i$ separates $x$ and $y$, or $0$ if none exists), inducing a
   metric `witnessMetricSpace hℱ hZ` on `Z`.
2. **Cover bounds and `asdim Z ≤ n` with respect to $d_{\mathcal{F}}$**:
   for every `i : ℕ` (corresponding to $i_{\text{paper}} = i + 1 \ge 1$), the restriction of
   `⋃ j, ℱ (i + 1) j` to `Z` is `(i + 1)`-bounded, has Lebesgue number at least `i`, and each
   color family `ℱ (i + 1) j` restricted to `Z` is `i`-disjoint; consequently `asdim Z ≤ n`
   under `witnessMetricSpace hℱ hZ`.
3. **Coarse equivalence with the ambient metric on `Z`**:
   whenever `ℱ` witnesses `asdim ≤ n` on a metric space `(X, d)`, the subspace metric `d` on `Z`
   and `witnessMetricSpace` are coarsely equivalent via the identity map `id : Z → Z`.

## Main declarations

- `Papers.arxiv_2203_03274.witnessDistNat`,
  `Papers.arxiv_2203_03274.lt_witnessDistNat_iff`,
  `Papers.arxiv_2203_03274.witnessDistNat_le_iff`,
  `Papers.arxiv_2203_03274.witnessDistNat_le_iff_mem_starSet`.
- `Papers.arxiv_2203_03274.witnessMetricSpace`,
  `Papers.arxiv_2203_03274.dist_witnessMetricSpace`.
- `Papers.arxiv_2203_03274.witnessCover_isBoundedCover`,
  `Papers.arxiv_2203_03274.witnessCover_hasLebesgueNumberGE`,
  `Papers.arxiv_2203_03274.witnessCover_isScaleDisjointFamily`,
  `Papers.arxiv_2203_03274.witnessMetric_hasAsdimLE`.
- `Papers.arxiv_2203_03274.witnessMetric_id_isCoarselyContinuous_to`,
  `Papers.arxiv_2203_03274.witnessMetric_id_isCoarselyContinuous_from`,
  `Papers.arxiv_2203_03274.witnessMetric_id_isCoarseEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2203_03274

open Set

section WitnessDistance

variable {X : Type*} {n : ℕ} {ℱ : ℕ → Fin (n + 1) → Set (Set X)}

private lemma not_separates_iff_mem_starSet {𝒰 : Set (Set X)} {x y : X} :
    ¬ Separates 𝒰 {x} {y} ↔ y ∈ starSet {x} 𝒰 := by
  rw [separates_iff, disjoint_singleton_right, not_not]

/-- At some level `m : ℕ`, `⋃ j, ℱ m j` fails to separate `{x}` and `{y}`. -/
theorem exists_not_separates (hℱ : DefinesAsymptoticDimLE n ℱ) (x y : X) :
    ∃ m : ℕ, ¬ Separates (⋃ j, ℱ m j) {x} {y} := by
  obtain ⟨m, hm⟩ := hℱ.exists_starSet_mem x y
  exact ⟨m, not_separates_iff_mem_starSet.mpr hm⟩

private lemma separates_pred_of_succ (hℱ : DefinesAsymptoticDimLE n ℱ) {i : ℕ} {x y : X}
    (h : Separates (⋃ j, ℱ (i + 1) j) {x} {y}) :
    Separates (⋃ j, ℱ i j) {x} {y} := by
  by_contra hnot
  have hy_star : y ∈ starSet {x} (⋃ j, ℱ i j) := not_separates_iff_mem_starSet.mp hnot
  obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp (hℱ.star_refines i)
    (starSet {x} (⋃ j, ℱ i j)) (mem_range_self x)
  have hxF : x ∈ F := hstarF (subset_starSet {x} _ (mem_singleton x))
  have hyF : y ∈ F := hstarF hy_star
  exact (not_separates_iff_mem_starSet.mpr
    (mem_starSet_singleton_iff.mpr (Or.inr ⟨F, hF, hxF, hyF⟩))) h

private lemma separates_of_le (hℱ : DefinesAsymptoticDimLE n ℱ) {m k : ℕ} (hmk : m ≤ k) {x y : X}
    (h : Separates (⋃ j, ℱ k j) {x} {y}) :
    Separates (⋃ j, ℱ m j) {x} {y} := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    exact h
  | succ k ih =>
    rcases Nat.of_le_succ hmk with hle | rfl
    · exact ih hle (separates_pred_of_succ hℱ h)
    · exact h

/-- The integer-valued cover distance $d_{\mathcal{F}}(x, y) \in \mathbb{N}$, equal to the least
`0`-based level `m : ℕ` where `⋃ j, ℱ m j` fails to separate `x` and `y` (which coincides with the
maximal `1`-based level $i \ge 1$ separating $x$ and $y$, or $0$ if none exists). -/
noncomputable def witnessDistNat (hℱ : DefinesAsymptoticDimLE n ℱ) (x y : X) : ℕ := by
  classical exact Nat.find (exists_not_separates hℱ x y)

/-- `k < witnessDistNat hℱ x y` if and only if `⋃ j, ℱ k j` separates `{x}` and `{y}`. -/
theorem lt_witnessDistNat_iff (hℱ : DefinesAsymptoticDimLE n ℱ) {k : ℕ} {x y : X} :
    k < witnessDistNat hℱ x y ↔ Separates (⋃ j, ℱ k j) {x} {y} := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hsep ↦ ?_⟩
  · have hnot : ¬ ¬ Separates (⋃ j, ℱ k j) {x} {y} := Nat.find_min (exists_not_separates hℱ x y) hlt
    exact not_not.mp hnot
  · by_contra hle
    push Not at hle
    have hnot : ¬ Separates (⋃ j, ℱ (witnessDistNat hℱ x y) j) {x} {y} :=
      Nat.find_spec (exists_not_separates hℱ x y)
    exact hnot (separates_of_le hℱ hle hsep)

/-- `witnessDistNat hℱ x y ≤ k` if and only if `⋃ j, ℱ k j` does not separate `{x}` and `{y}`. -/
theorem witnessDistNat_le_iff (hℱ : DefinesAsymptoticDimLE n ℱ) {k : ℕ} {x y : X} :
    witnessDistNat hℱ x y ≤ k ↔ ¬ Separates (⋃ j, ℱ k j) {x} {y} := by
  rw [← not_lt, lt_witnessDistNat_iff hℱ]

/-- `witnessDistNat hℱ x y ≤ k` if and only if `y ∈ starSet {x} (⋃ j, ℱ k j)`. -/
theorem witnessDistNat_le_iff_mem_starSet (hℱ : DefinesAsymptoticDimLE n ℱ) {k : ℕ} {x y : X} :
    witnessDistNat hℱ x y ≤ k ↔ y ∈ starSet {x} (⋃ j, ℱ k j) :=
  (witnessDistNat_le_iff hℱ).trans not_separates_iff_mem_starSet

/-- `witnessDistNat` vanishes on the diagonal. -/
@[simp]
theorem witnessDistNat_self (hℱ : DefinesAsymptoticDimLE n ℱ) (x : X) :
    witnessDistNat hℱ x x = 0 := by
  rw [← Nat.le_zero, witnessDistNat_le_iff_mem_starSet hℱ]
  exact subset_starSet {x} _ (mem_singleton x)

/-- `witnessDistNat` is symmetric. -/
theorem witnessDistNat_comm (hℱ : DefinesAsymptoticDimLE n ℱ) (x y : X) :
    witnessDistNat hℱ x y = witnessDistNat hℱ y x := by
  refine le_antisymm ?_ ?_
  · rw [witnessDistNat_le_iff hℱ, separates_singleton_symm]
    exact (witnessDistNat_le_iff hℱ).mp le_rfl
  · rw [witnessDistNat_le_iff hℱ, separates_singleton_symm]
    exact (witnessDistNat_le_iff hℱ).mp le_rfl

/-- For distinct points `x, y ∈ Z` in a subset `Z` separated by `ℱ`, `1 ≤ witnessDistNat hℱ x y`. -/
theorem one_le_witnessDistNat_of_ne {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y) :
    1 ≤ witnessDistNat hℱ x y :=
  (lt_witnessDistNat_iff hℱ).mpr (hZ x hx y hy hne)

/-- On a subset `Z` separated by `ℱ`, `witnessDistNat hℱ x y = 0` if and only if `x = y`. -/
theorem witnessDistNat_eq_zero_iff_of_mem {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) :
    witnessDistNat hℱ x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ witnessDistNat_self hℱ x⟩
  by_contra hne
  have h1 := one_le_witnessDistNat_of_ne hℱ hZ hx hy hne
  omega

/-- Triangle inequality for `witnessDistNat` on any subset `Z` separated by `ℱ`. -/
theorem witnessDistNat_triangle_of_mem {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) {x y z : X} (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) :
    witnessDistNat hℱ x y ≤ witnessDistNat hℱ x z + witnessDistNat hℱ z y := by
  by_cases hxz : witnessDistNat hℱ x z = 0
  · obtain rfl : x = z := (witnessDistNat_eq_zero_iff_of_mem hℱ hZ hx hz).mp hxz
    simp
  · by_cases hzy : witnessDistNat hℱ z y = 0
    · obtain rfl : z = y := (witnessDistNat_eq_zero_iff_of_mem hℱ hZ hz hy).mp hzy
      simp
    · let i : ℕ := max (witnessDistNat hℱ x z) (witnessDistNat hℱ z y)
      have hx_star : x ∈ starSet {z} (⋃ j, ℱ i j) := by
        rw [starSet_singleton_symm]
        exact (witnessDistNat_le_iff_mem_starSet hℱ).mp (le_max_left _ _)
      have hy_star : y ∈ starSet {z} (⋃ j, ℱ i j) :=
        (witnessDistNat_le_iff_mem_starSet hℱ).mp (le_max_right _ _)
      obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp (hℱ.star_refines i)
        (starSet {z} (⋃ j, ℱ i j)) (mem_range_self z)
      have hy_star1 : y ∈ starSet {x} (⋃ j, ℱ (i + 1) j) :=
        mem_starSet_singleton_iff.mpr (Or.inr ⟨F, hF, hstarF hx_star, hstarF hy_star⟩)
      have hle : witnessDistNat hℱ x y ≤ i + 1 :=
        (witnessDistNat_le_iff_mem_starSet hℱ).mpr hy_star1
      omega

/-- The cover-induced metric space structure $d_{\mathcal{F}}$ on any subset `Z ⊆ X` whose
points are separated by `ℱ`. -/
@[instance_reducible]
noncomputable def witnessMetricSpace {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) : MetricSpace Z where
  dist x y := (witnessDistNat hℱ x.1 y.1 : ℝ)
  dist_self x := by simp [witnessDistNat_self]
  dist_comm x y := by simp [witnessDistNat_comm]
  dist_triangle x y z := by
    exact_mod_cast witnessDistNat_triangle_of_mem hℱ hZ x.2 z.2 y.2
  eq_of_dist_eq_zero {x y} h := by
    apply Subtype.ext
    apply (witnessDistNat_eq_zero_iff_of_mem hℱ hZ x.2 y.2).mp
    exact_mod_cast h

/-- Distance in `witnessMetricSpace hℱ hZ` equals `(witnessDistNat hℱ x.1 y.1 : ℝ)`. -/
@[simp]
theorem dist_witnessMetricSpace {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) (x y : Z) :
    @Dist.dist Z (witnessMetricSpace hℱ hZ).toDist x y = (witnessDistNat hℱ x.1 y.1 : ℝ) :=
  rfl

/-- Restriction of a cover family `𝒰 : Set (Set X)` to a subset `Z ⊆ X`. -/
def restrictCover (Z : Set X) (𝒰 : Set (Set X)) : Set (Set Z) :=
  (fun F : Set X ↦ (Subtype.val : Z → X) ⁻¹' F) '' 𝒰

/-- Definitional unfolding of `restrictCover`. -/
theorem restrictCover_def (Z : Set X) (𝒰 : Set (Set X)) :
    restrictCover Z 𝒰 = (fun F : Set X ↦ (Subtype.val : Z → X) ⁻¹' F) '' 𝒰 := rfl

/-- Membership characterization for `restrictCover`. -/
@[simp, grind =]
theorem mem_restrictCover_iff {Z : Set X} {𝒰 : Set (Set X)} {V : Set Z} :
    V ∈ restrictCover Z 𝒰 ↔ ∃ F ∈ 𝒰, (Subtype.val : Z → X) ⁻¹' F = V := .rfl

/-- Proposition 2.5(ii), boundedness: for every `i : ℕ`, `restrictCover Z (⋃ j, ℱ (i + 1) j)` is
uniformly `(i + 1)`-bounded with respect to `witnessMetricSpace hℱ hZ`. -/
theorem witnessCover_isBoundedCover {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) (i : ℕ) :
    @Metric.IsBoundedCover Z (witnessMetricSpace hℱ hZ).toPseudoMetricSpace
      ((i + 1 : ℕ) : ℝ) (restrictCover Z (⋃ j, ℱ (i + 1) j)) := by
  let _instM : MetricSpace Z := witnessMetricSpace hℱ hZ
  rw [@Metric.isBoundedCover_def Z _instM.toPseudoMetricSpace]
  rintro _ ⟨F, hF, rfl⟩ x hx y hy
  change (witnessDistNat hℱ x.1 y.1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ)
  exact_mod_cast (witnessDistNat_le_iff_mem_starSet hℱ).mpr
    (mem_starSet_singleton_iff.mpr (Or.inr ⟨F, hF, hx, hy⟩))

/-- Proposition 2.5(ii), Lebesgue number: for every `i : ℕ`, `restrictCover Z (⋃ j, ℱ (i + 1) j)`
has Lebesgue number at least `i` with respect to `witnessMetricSpace hℱ hZ`. -/
theorem witnessCover_hasLebesgueNumberGE {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) (i : ℕ) :
    @Metric.HasLebesgueNumberGE Z (witnessMetricSpace hℱ hZ).toPseudoMetricSpace
      (i : ℝ) (restrictCover Z (⋃ j, ℱ (i + 1) j)) := by
  let _instM : MetricSpace Z := witnessMetricSpace hℱ hZ
  rw [@Metric.hasLebesgueNumberGE_def Z _instM.toPseudoMetricSpace]
  rintro B ⟨x₀, hx₀⟩ hB
  obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp (hℱ.star_refines i)
    (starSet {x₀.1} (⋃ j, ℱ i j)) (mem_range_self x₀.1)
  refine ⟨(Subtype.val : Z → X) ⁻¹' F, ⟨F, hF, rfl⟩, fun y hy ↦ hstarF ?_⟩
  apply (witnessDistNat_le_iff_mem_starSet hℱ).mp
  have hd : (witnessDistNat hℱ x₀.1 y.1 : ℝ) ≤ (i : ℝ) := hB x₀ hx₀ y hy
  exact_mod_cast hd

/-- Proposition 2.5(ii), scale disjointness: for every `i : ℕ` and `j : Fin (n + 1)`,
`restrictCover Z (ℱ (i + 1) j)` is `i`-disjoint with respect to `witnessMetricSpace hℱ hZ`. -/
theorem witnessCover_isScaleDisjointFamily {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) (i : ℕ) (j : Fin (n + 1)) :
    @Metric.IsScaleDisjointFamily Z (witnessMetricSpace hℱ hZ).toPseudoMetricSpace
      (i : ℝ) (restrictCover Z (ℱ (i + 1) j)) := by
  let _instM : MetricSpace Z := witnessMetricSpace hℱ hZ
  rw [@Metric.isScaleDisjointFamily_iff Z _instM.toPseudoMetricSpace]
  rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ hne x hx y hy
  have hUV : U ≠ V := fun heq ↦ hne (congrArg _ heq)
  have hsep₀ : Disjoint (starSet U (⋃ k, ℱ i k)) V :=
    separates_iff.mp (hℱ.separates_succ i j hU hV hUV)
  have hsep : Separates (⋃ k, ℱ i k) ({x.1} : Set X) ({y.1} : Set X) :=
    separates_iff.mpr ((hsep₀.mono_left (starSet_mono_left
      (singleton_subset_iff.mpr (show x.1 ∈ U from hx)) _)).mono_right
      (singleton_subset_iff.mpr (show y.1 ∈ V from hy)))
  change (i : ℝ) < (witnessDistNat hℱ x.1 y.1 : ℝ)
  exact_mod_cast (lt_witnessDistNat_iff hℱ).mpr hsep

/-- Proposition 2.5(ii), asymptotic dimension bound: `(Z, witnessMetricSpace hℱ hZ)` has
asymptotic dimension at most `n`. -/
theorem witnessMetric_hasAsdimLE {Z : Set X} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hZ : SeparatesPoints ℱ Z) :
    @HasAsdimLE n Z (witnessMetricSpace hℱ hZ) := by
  let _instM : MetricSpace Z := witnessMetricSpace hℱ hZ
  rw [@hasAsdimLE_def n Z _instM]
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_gt r
  let i : ℕ := k + 1
  have hi_gt : r < (i : ℝ) := by
    have : (k : ℝ) < (i : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    linarith
  refine ⟨((i + 1 : ℕ) : ℝ), by positivity, fun j ↦ restrictCover Z (ℱ (i + 1) j),
    fun j ↦ ?_,
    fun j ↦ @Metric.IsScaleDisjointFamily.anti_radius Z _instM.toPseudoMetricSpace _ _ _
      (witnessCover_isScaleDisjointFamily hℱ hZ i j) hi_gt.le,
    ?_⟩
  · refine @Metric.IsBoundedCover.subset Z _instM.toPseudoMetricSpace _ _ _
      (witnessCover_isBoundedCover hℱ hZ i) ?_
    rintro _ ⟨F, hF, rfl⟩
    exact ⟨F, mem_iUnion.mpr ⟨j, hF⟩, rfl⟩
  · have hcov := @Metric.HasLebesgueNumberGE.isCoverFamily Z _instM.toPseudoMetricSpace _ _
      (witnessCover_hasLebesgueNumberGE hℱ hZ i) (Nat.cast_nonneg i)
    refine hcov.mono ?_
    rintro _ ⟨F, hF, rfl⟩
    rcases mem_iUnion.mp hF with ⟨j, hFj⟩
    exact mem_iUnion.mpr ⟨j, ⟨F, hFj, rfl⟩⟩

end WitnessDistance

section CoarseEquivalenceWithAmbient

variable {X : Type*} [MetricSpace X] {n : ℕ}
variable {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}

/-- Proposition 2.5(iii), forward direction: when `ℱ` witnesses `asdim ≤ n` on `(X, d)`, the
identity map from `(Z, d)` to `(Z, witnessMetricSpace)` is coarsely continuous. -/
theorem witnessMetric_id_isCoarselyContinuous_to {Z : Set X}
    (hW : WitnessesAsymptoticDimLE n ℱ R r) (hZ : SeparatesPoints ℱ Z) :
    @IsCoarselyContinuous Z Z Subtype.metricSpace
      (witnessMetricSpace hW.definesAsymptoticDimLE hZ) id := by
  let _instM₁ : MetricSpace Z := Subtype.metricSpace
  let _instM₂ : MetricSpace Z := witnessMetricSpace hW.definesAsymptoticDimLE hZ
  rw [@isCoarselyContinuous_def Z Z _instM₁ _instM₂]
  intro D _ 𝒰 _ h𝒰
  obtain ⟨i, hi⟩ := hW.exists_r_gt D
  refine ⟨(i : ℝ), Nat.cast_nonneg i, ?_⟩
  rw [@Metric.isBoundedCover_def Z _instM₂.toPseudoMetricSpace]
  rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  by_cases hUne : (Subtype.val '' U : Set X).Nonempty
  · obtain ⟨F, hF, hUF⟩ := (Metric.hasLebesgueNumberGE_def _ _).mp
      (hW.hasLebesgueNumberGE i) (Subtype.val '' U) hUne fun a ha b hb ↦ by
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      exact ((@Metric.isBoundedCover_def Z _instM₁.toPseudoMetricSpace D 𝒰).mp
        h𝒰 U hU u hu v hv).trans hi.le
    change (witnessDistNat hW.definesAsymptoticDimLE x.1 y.1 : ℝ) ≤ (i : ℝ)
    exact_mod_cast (witnessDistNat_le_iff_mem_starSet hW.definesAsymptoticDimLE).mpr
      (mem_starSet_singleton_iff.mpr
        (Or.inr ⟨F, hF, hUF (mem_image_of_mem Subtype.val hx),
          hUF (mem_image_of_mem Subtype.val hy)⟩))
  · exact (hUne ⟨x.1, mem_image_of_mem Subtype.val hx⟩).elim

/-- Proposition 2.5(iii), backward direction: when `ℱ` witnesses `asdim ≤ n` on `(X, d)`, the
identity map from `(Z, witnessMetricSpace)` to `(Z, d)` is coarsely continuous. -/
theorem witnessMetric_id_isCoarselyContinuous_from {Z : Set X}
    (hW : WitnessesAsymptoticDimLE n ℱ R r) (hZ : SeparatesPoints ℱ Z) :
    @IsCoarselyContinuous Z Z (witnessMetricSpace hW.definesAsymptoticDimLE hZ)
      Subtype.metricSpace id := by
  let _instM₁ : MetricSpace Z := witnessMetricSpace hW.definesAsymptoticDimLE hZ
  let _instM₂ : MetricSpace Z := Subtype.metricSpace
  rw [@isCoarselyContinuous_def Z Z _instM₁ _instM₂]
  intro D _ 𝒰 _ h𝒰
  obtain ⟨i, hi⟩ := exists_nat_ge D
  refine ⟨R (i + 1), (hW.R_pos (i + 1)).le, ?_⟩
  rw [@Metric.isBoundedCover_def Z _instM₂.toPseudoMetricSpace]
  rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hd : (witnessDistNat hW.definesAsymptoticDimLE x.1 y.1 : ℝ) ≤ D :=
    (@Metric.isBoundedCover_def Z _instM₁.toPseudoMetricSpace D 𝒰).mp h𝒰 U hU x hx y hy
  have hle_i : witnessDistNat hW.definesAsymptoticDimLE x.1 y.1 ≤ i := by
    exact_mod_cast hd.trans hi
  have hy_star : y.1 ∈ starSet {x.1} (⋃ j, ℱ i j) :=
    (witnessDistNat_le_iff_mem_starSet hW.definesAsymptoticDimLE).mp hle_i
  obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp
    (hW.definesAsymptoticDimLE.star_refines i)
    (starSet {x.1} (⋃ j, ℱ i j)) (mem_range_self x.1)
  have hxF : x.1 ∈ F := hstarF (subset_starSet {x.1} _ (mem_singleton x.1))
  have hyF : y.1 ∈ F := hstarF hy_star
  exact (Metric.isBoundedCover_def _ _).mp (hW.isBoundedCover_iUnion (i + 1)) F hF x.1 hxF y.1 hyF

/-- Proposition 2.5(iii): when `ℱ` witnesses `asdim ≤ n` on `(X, d)`, the subspace metric `d` on `Z`
and `witnessMetricSpace` are coarsely equivalent via `id : Z → Z`. -/
theorem witnessMetric_id_isCoarseEquiv {Z : Set X}
    (hW : WitnessesAsymptoticDimLE n ℱ R r) (hZ : SeparatesPoints ℱ Z) :
    @IsCoarseEquiv Z Z Subtype.metricSpace
      (witnessMetricSpace hW.definesAsymptoticDimLE hZ) id := by
  let _instM₁ : MetricSpace Z := Subtype.metricSpace
  let _instM₂ : MetricSpace Z := witnessMetricSpace hW.definesAsymptoticDimLE hZ
  refine ⟨witnessMetric_id_isCoarselyContinuous_to hW hZ, id,
    witnessMetric_id_isCoarselyContinuous_from hW hZ,
    ⟨1, zero_lt_one, fun x ↦ ?_⟩,
    ⟨1, zero_lt_one, fun x ↦ ?_⟩⟩
  · change @Dist.dist Z _instM₁.toDist x x ≤ 1
    rw [@dist_self Z _instM₁.toPseudoMetricSpace]
    exact zero_le_one
  · change @Dist.dist Z _instM₂.toDist x x ≤ 1
    rw [@dist_self Z _instM₂.toPseudoMetricSpace]
    exact zero_le_one

end CoarseEquivalenceWithAmbient

end Papers.arxiv_2203_03274
