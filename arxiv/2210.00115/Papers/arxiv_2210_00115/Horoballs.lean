module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Alejandro Maass, Samuel
   Petite, "A geometric framework for asymptoticity and expansivity in topological dynamics",
   arXiv:2210.00115v2, https://arxiv.org/abs/2210.00115v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Group.WordMetric
public import PaperLib.Geometry.Horofunction.Compactification
public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani

/-!
# Horofunctions and Horoballs on Groups with Proper Right-Invariant Metrics

This module develops the geometric group theory preliminaries from Section 2 of
Sebastián Donoso, Alejandro Maass, and Samuel Petite, *A geometric framework for asymptoticity
and expansivity in topological dynamics* (`arXiv:2210.00115`), built on
`Metric.HorofunctionCompactification` and `TopologicalGroup.IsRightInvariantDist`:

1. **Sequential horoboundaries and horoballs**: `Papers.arxiv_2210_00115.subsetHoroboundary`,
   `Papers.arxiv_2210_00115.groupHoroboundary`, `Papers.arxiv_2210_00115.horoball`,
   `subsetHoroballs`, `groupHoroballs`, with compactness,
   nonemptiness for unbounded sets, subsequence extraction, and openness/convergence APIs.
2. **Right-invariant ball calculus**: identity-ball symmetry, right-translation formulas for
   open and closed balls, and the equivalence between `horofunctionEmb 1 g x < 0` and
   membership in `Metric.ball g (dist g 1)`.
3. **Large horoballs and finitely generated word metrics** (`lem:BigHoroball`): criterion
   for horoballs containing arbitrarily large balls
   (`exists_ball_subset_horoball_of_unbounded_below`), the right-invariant $\ell_1$ word metric
   `rightWordMetricSpace` on a finitely generated group, and proof that every word-metric horoball
   contains arbitrarily large balls (`exists_ball_subset_horoball_rightWordMetric`).
4. **Finitary nonemptiness and local-tangency lemmas** (`lem:NonemptyHoroball`,
   `lem:geomHoroball`, `lem:geomHoroball2`, `lem:geomHoroball3`): uniform ball intersection
   when no horoball is empty, local tangency of horoballs to balls at the identity, and
   shrinking of cone-ball intersections under translation.

## Main declarations

- `Papers.arxiv_2210_00115.subsetHoroboundary`, `Papers.arxiv_2210_00115.groupHoroboundary`,
  `Papers.arxiv_2210_00115.horoball`, `Papers.arxiv_2210_00115.subsetHoroballs`,
  `Papers.arxiv_2210_00115.groupHoroballs`.
- `Papers.arxiv_2210_00115.isCompact_subsetHoroboundary`,
  `Papers.arxiv_2210_00115.isCompact_groupHoroboundary`,
  `Papers.arxiv_2210_00115.nonempty_subsetHoroboundary_of_not_isBounded`,
  `Papers.arxiv_2210_00115.exists_subseq_tendsto_subsetHoroboundary`.
- `Papers.arxiv_2210_00115.exists_ball_subset_horoball_of_unbounded_below`,
  `Papers.arxiv_2210_00115.rightWordMetricSpace`,
  `Papers.arxiv_2210_00115.exists_ball_subset_horoball_rightWordMetric`.
- `Papers.arxiv_2210_00115.exists_inter_ball_nonempty_of_isCompact`,
  `Papers.arxiv_2210_00115.exists_horoball_inter_ball_nonempty`,
  `Papers.arxiv_2210_00115.exists_horoball_closure_inter_closedBall_mul_subset`,
  `Papers.arxiv_2210_00115.exists_horoball_closure_inter_closedBall_mul_subset_one`,
  `Papers.arxiv_2210_00115.exists_subset_inter_ball_mul_subset_ball`.

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Section 2 (`\label{sec:horoball}`): `subsetHoroboundary`, `groupHoroboundary`, `horoball`,
  `subsetHoroballs`, `groupHoroballs`, `rightWordMetricSpace`.
- Proposition (`\label{lem:BigHoroball}`): `exists_ball_subset_horoball_of_unbounded_below`,
  `exists_ball_subset_horoball_rightWordMetric`.
- Lemma (`\label{lem:NonemptyHoroball}`): `exists_inter_ball_nonempty_of_isCompact`,
  `exists_horoball_inter_ball_nonempty`.
- Lemma (`\label{lem:geomHoroball}`): `exists_horoball_closure_inter_closedBall_mul_subset_one`.
- Lemma (`\label{lem:geomHoroball2}`): `exists_horoball_closure_inter_closedBall_mul_subset`.
- Lemma (`\label{lem:geomHoroball3}`): `exists_subset_inter_ball_mul_subset_ball`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup
open scoped Pointwise Topology

namespace Papers.arxiv_2210_00115

/-! ### Sequential Horoboundaries and Horoballs -/

section BasicDefs

variable {G : Type*} [Group G] [MetricSpace G]

/-- The sequential horoboundary $\partial G_0$ of a subset $G_0 \subseteq G$: all horofunctions
in `Metric.HorofunctionCompactification (1 : G)` that arise as compact-open limits of
`Metric.horofunctionEmb (1 : G) (g n)` along a sequence `g : ℕ → G` in $G_0$ diverging to
infinity ($d(g_n, 1) \to \infty$). -/
def subsetHoroboundary (G₀ : Set G) : Set (Metric.HorofunctionCompactification (1 : G)) :=
  {j | ∃ g : ℕ → G, (∀ n, g n ∈ G₀) ∧
    Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop ∧
    Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 j)}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.subsetHoroboundary`. -/
lemma subsetHoroboundary_def (G₀ : Set G) :
    subsetHoroboundary G₀ =
      {j | ∃ g : ℕ → G, (∀ n, g n ∈ G₀) ∧
        Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop ∧
        Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 j)} := rfl

@[simp, grind =]
theorem mem_subsetHoroboundary_iff {G₀ : Set G}
    {j : Metric.HorofunctionCompactification (1 : G)} :
    j ∈ subsetHoroboundary G₀ ↔
      ∃ g : ℕ → G, (∀ n, g n ∈ G₀) ∧
        Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop ∧
        Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 j) := Iff.rfl

variable (G) in
/-- The sequential horoboundary $\partial G$ of the group $G$, defined as
`subsetHoroboundary (Set.univ : Set G)`. -/
def groupHoroboundary : Set (Metric.HorofunctionCompactification (1 : G)) :=
  subsetHoroboundary (Set.univ : Set G)

variable (G) in
/-- Definitional unfolding of `Papers.arxiv_2210_00115.groupHoroboundary`. -/
lemma groupHoroboundary_def :
    groupHoroboundary G = subsetHoroboundary (Set.univ : Set G) := rfl

@[simp, grind =]
theorem mem_groupHoroboundary_iff {j : Metric.HorofunctionCompactification (1 : G)} :
    j ∈ groupHoroboundary G ↔
      ∃ g : ℕ → G,
        Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop ∧
        Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 j) := by
  simp [groupHoroboundary_def, mem_subsetHoroboundary_iff]

/-- The open horoball $\{x \in G \mid j(x) < 0\}$ associated to a horofunction
$j \in \overline{G}^h_1$. -/
def horoball (j : Metric.HorofunctionCompactification (1 : G)) : Set G :=
  {x : G | j.1 x < 0}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.horoball`. -/
lemma horoball_def (j : Metric.HorofunctionCompactification (1 : G)) :
    horoball j = {x : G | j.1 x < 0} := rfl

@[simp, grind =]
theorem mem_horoball_iff {j : Metric.HorofunctionCompactification (1 : G)} {x : G} :
    x ∈ horoball j ↔ j.1 x < 0 := Iff.rfl

/-- Every horoball is open in $G$. -/
theorem isOpen_horoball (j : Metric.HorofunctionCompactification (1 : G)) :
    IsOpen (horoball j) :=
  isOpen_lt j.1.continuous continuous_const

/-- The identity element never belongs to a horoball since $j(1) = 0$. -/
theorem one_notMem_horoball (j : Metric.HorofunctionCompactification (1 : G)) :
    (1 : G) ∉ horoball j := by
  simp [mem_horoball_iff]

/-- The family $\mathcal{H}_{\partial G_0}$ of horoballs associated to horofunctions in
$\partial G_0$. -/
def subsetHoroballs (G₀ : Set G) : Set (Set G) :=
  horoball '' subsetHoroboundary G₀

/-- Definitional unfolding of `Papers.arxiv_2210_00115.subsetHoroballs`. -/
lemma subsetHoroballs_def (G₀ : Set G) :
    subsetHoroballs G₀ = horoball '' subsetHoroboundary G₀ := rfl

@[simp, grind =]
theorem mem_subsetHoroballs_iff {G₀ : Set G} {H : Set G} :
    H ∈ subsetHoroballs G₀ ↔ ∃ j ∈ subsetHoroboundary G₀, horoball j = H := Iff.rfl

variable (G) in
/-- The family $\mathcal{H}$ of all horoballs of $G$. -/
def groupHoroballs : Set (Set G) :=
  horoball '' groupHoroboundary G

variable (G) in
/-- Definitional unfolding of `Papers.arxiv_2210_00115.groupHoroballs`. -/
lemma groupHoroballs_def :
    groupHoroballs G = horoball '' groupHoroboundary G := rfl

@[simp, grind =]
theorem mem_groupHoroballs_iff {H : Set G} :
    H ∈ groupHoroballs G ↔ ∃ j ∈ groupHoroboundary G, horoball j = H := Iff.rfl

/-- Monotonicity of `subsetHoroboundary` in the subset $G_0 \subseteq G$. -/
theorem subsetHoroboundary_mono {A B : Set G} (hAB : A ⊆ B) :
    subsetHoroboundary A ⊆ subsetHoroboundary B := by
  rintro j ⟨g, hgA, hdiv, hlim⟩
  exact ⟨g, fun n ↦ hAB (hgA n), hdiv, hlim⟩

/-- Every element of `subsetHoroboundary G₀` belongs to `groupHoroboundary G`. -/
theorem subsetHoroboundary_subset_groupHoroboundary (G₀ : Set G) :
    subsetHoroboundary G₀ ⊆ groupHoroboundary G :=
  subsetHoroboundary_mono (subset_univ G₀)

/-- Pointwise evaluation at $x \in G$ is continuous on `HorofunctionCompactification (1 : G)`. -/
@[continuity, fun_prop]
theorem continuous_eval_horofunction (x : G) :
    Continuous (fun j : Metric.HorofunctionCompactification (1 : G) ↦ j.1 x) :=
  (continuous_eval_const x).comp continuous_subtype_val

/-- If $j_n \to j$ in `HorofunctionCompactification (1 : G)`, then $j_n(x) \to j(x)$ for every
$x \in G$. -/
theorem tendsto_eval_of_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Metric.HorofunctionCompactification (1 : G)}
    {j : Metric.HorofunctionCompactification (1 : G)}
    (hf : Tendsto f l (𝓝 j)) (x : G) :
    Tendsto (fun i ↦ (f i).1 x) l (𝓝 (j.1 x)) :=
  ((continuous_eval_horofunction x).tendsto j).comp hf

/-- If $j_n \to j$ and $x \in H_j$, then eventually $x \in H_{j_n}$. -/
theorem eventually_mem_horoball_of_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Metric.HorofunctionCompactification (1 : G)}
    {j : Metric.HorofunctionCompactification (1 : G)}
    (hf : Tendsto f l (𝓝 j)) {x : G} (hx : x ∈ horoball j) :
    ∀ᶠ i in l, x ∈ horoball (f i) :=
  (tendsto_eval_of_tendsto hf x).eventually (isOpen_gt' (0 : ℝ) |>.mem_nhds hx)

/-- An element $x \in G$ lies in `Metric.ball g (dist g 1)` iff `horofunctionEmb 1 g x < 0`. -/
private lemma mem_ball_dist_one_iff_horofunctionEmb_lt (g x : G) :
    x ∈ Metric.ball g (dist g (1 : G)) ↔ (Metric.horofunctionEmb (1 : G) g).1 x < 0 := by
  simp only [Metric.mem_ball, Metric.horofunctionEmb_apply, dist_comm (1 : G) g, sub_lt_zero]

/-- If `horofunctionEmb 1 (g n) → j` and `x ∈ horoball j`, then eventually
`x ∈ Metric.ball (g n) (dist (g n) 1)`. -/
theorem eventually_mem_ball_of_tendsto_horofunctionEmb {ι : Type*} {l : Filter ι}
    {g : ι → G} {j : Metric.HorofunctionCompactification (1 : G)}
    (hg : Tendsto (fun i ↦ Metric.horofunctionEmb (1 : G) (g i)) l (𝓝 j))
    {x : G} (hx : x ∈ horoball j) :
    ∀ᶠ i in l, x ∈ Metric.ball (g i) (dist (g i) (1 : G)) := by
  filter_upwards [eventually_mem_horoball_of_tendsto hg hx] with i hi
  exact (mem_ball_dist_one_iff_horofunctionEmb_lt (g i) x).mpr hi

end BasicDefs

/-! ### Compactness and Sequential Extraction for Horoboundaries -/

section Compactness

variable {G : Type*} [Group G] [MetricSpace G] [ProperSpace G]

/-- Characterization of `subsetHoroboundary G₀` as the decreasing intersection of closures of
tails `G₀ \ closedBall 1 R`. -/
theorem subsetHoroboundary_eq_iInter_closure (G₀ : Set G) :
    subsetHoroboundary G₀ =
      ⋂ R : ℕ, closure (Metric.horofunctionEmb (1 : G) '' (G₀ \ Metric.closedBall (1 : G) R)) := by
  ext j
  simp only [mem_subsetHoroboundary_iff, mem_iInter]
  constructor
  · rintro ⟨g, hgG₀, hdiv, hlim⟩ R
    have hev : ∀ᶠ n in atTop, (R : ℝ) < dist (g n) (1 : G) :=
      (Filter.tendsto_atTop.mp hdiv ((R : ℝ) + 1)).mono fun n hn ↦ by linarith
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hev] with n hn
    refine ⟨g n, ⟨hgG₀ n, ?_⟩, rfl⟩
    simp only [Metric.mem_closedBall, not_le]
    exact hn
  · intro hj
    have : FirstCountableTopology (Metric.HorofunctionCompactification (1 : G)) :=
      Metric.firstCountableTopology_horofunctionCompactification (1 : G)
    obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 j)
    have hstep : ∀ n : ℕ, ∃ g : G, g ∈ G₀ ∧ (n : ℝ) < dist g (1 : G) ∧
        Metric.horofunctionEmb (1 : G) g ∈ U n := by
      intro n
      have hmem : U n ∈ 𝓝 j := hU_basis.mem n
      obtain ⟨_, hUmem, g, ⟨hgG₀, hgout⟩, rfl⟩ := mem_closure_iff_nhds.mp (hj n) (U n) hmem
      refine ⟨g, hgG₀, ?_, hUmem⟩
      simpa only [Metric.mem_closedBall, not_le] using hgout
    choose g hgG₀ hgdist hgU using hstep
    refine ⟨g, hgG₀, ?_, ?_⟩
    · rw [Filter.tendsto_atTop]
      intro R
      obtain ⟨N, hN⟩ := exists_nat_gt R
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [hgdist n]⟩
    · exact hU_basis.tendsto_right_iff.mpr fun n _ ↦
        eventually_atTop.mpr ⟨n, fun m hm ↦ hU_basis.antitone hm (hgU m)⟩

/-- `subsetHoroboundary G₀` is closed in `Metric.HorofunctionCompactification (1 : G)`. -/
theorem isClosed_subsetHoroboundary (G₀ : Set G) :
    IsClosed (subsetHoroboundary G₀) := by
  rw [subsetHoroboundary_eq_iInter_closure]
  exact isClosed_iInter fun _ ↦ isClosed_closure

/-- `subsetHoroboundary G₀` is compact in `Metric.HorofunctionCompactification (1 : G)`. -/
theorem isCompact_subsetHoroboundary (G₀ : Set G) :
    IsCompact (subsetHoroboundary G₀) :=
  (isClosed_subsetHoroboundary G₀).isCompact

/-- `groupHoroboundary G` is closed in `Metric.HorofunctionCompactification (1 : G)`. -/
theorem isClosed_groupHoroboundary : IsClosed (groupHoroboundary G) :=
  isClosed_subsetHoroboundary Set.univ

/-- `groupHoroboundary G` is compact in `Metric.HorofunctionCompactification (1 : G)`. -/
theorem isCompact_groupHoroboundary : IsCompact (groupHoroboundary G) :=
  isCompact_subsetHoroboundary Set.univ

/-- Any sequence in $G_0$ diverging to infinity has a subsequence converging in
`HorofunctionCompactification (1 : G)` to an element of `subsetHoroboundary G₀`. -/
theorem exists_subseq_tendsto_subsetHoroboundary {G₀ : Set G} {g : ℕ → G}
    (hgG₀ : ∀ n, g n ∈ G₀) (hdiv : Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (j : Metric.HorofunctionCompactification (1 : G)),
      StrictMono φ ∧ j ∈ subsetHoroboundary G₀ ∧
      Tendsto (fun k ↦ Metric.horofunctionEmb (1 : G) (g (φ k))) atTop (𝓝 j) := by
  have : FirstCountableTopology (Metric.HorofunctionCompactification (1 : G)) :=
    Metric.firstCountableTopology_horofunctionCompactification (1 : G)
  obtain ⟨j, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n ↦ Metric.horofunctionEmb (1 : G) (g n))
      (fun _ ↦ mem_univ _)
  exact ⟨φ, j, hφ, ⟨g ∘ φ, fun k ↦ hgG₀ (φ k), hdiv.comp hφ.tendsto_atTop, hlim⟩, hlim⟩

/-- Every unbounded subset $G_0 \subseteq G$ has a nonempty sequential horoboundary
`subsetHoroboundary G₀`. -/
theorem nonempty_subsetHoroboundary_of_not_isBounded {G₀ : Set G}
    (hG₀ : ¬ Bornology.IsBounded G₀) :
    (subsetHoroboundary G₀).Nonempty := by
  have hstep : ∀ n : ℕ, ∃ g ∈ G₀, (n : ℝ) < dist g (1 : G) := by
    intro n
    by_contra h
    push Not at h
    exact hG₀ (isBounded_closedBall.subset fun x hx ↦ h x hx)
  choose g hgG₀ hgdist using hstep
  have hdiv : Tendsto (fun n ↦ dist (g n) (1 : G)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [hgdist n]⟩
  obtain ⟨_, j, _, hj, _⟩ := exists_subseq_tendsto_subsetHoroboundary hgG₀ hdiv
  exact ⟨j, hj⟩

/-- In a proper metric space, a non-compact group is unbounded. -/
theorem not_isBounded_univ_of_not_compactSpace (hnc : ¬ CompactSpace G) :
    ¬ Bornology.IsBounded (Set.univ : Set G) := by
  intro hbd
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (1 : G)
  exact hnc <| isCompact_univ_iff.mp <|
    (isCompact_closedBall (1 : G) R).of_isClosed_subset isClosed_univ hR

/-- Every discrete infinite group with a proper metric is unbounded. -/
theorem not_isBounded_univ_of_discrete_infinite [DiscreteTopology G] [Infinite G] :
    ¬ Bornology.IsBounded (Set.univ : Set G) :=
  not_isBounded_univ_of_not_compactSpace fun _ ↦
    Set.infinite_univ (isCompact_univ (X := G)).finite_of_discrete

/-- Every non-compact group with a proper metric has nonempty sequential horoboundary. -/
theorem nonempty_groupHoroboundary_of_not_compactSpace (hnc : ¬ CompactSpace G) :
    (groupHoroboundary G).Nonempty :=
  nonempty_subsetHoroboundary_of_not_isBounded (not_isBounded_univ_of_not_compactSpace hnc)

/-- Every element of `Metric.Horoboundary (1 : G)` belongs to `groupHoroboundary G`. -/
theorem horoboundary_subset_groupHoroboundary :
    Metric.Horoboundary (1 : G) ⊆ groupHoroboundary G := by
  intro j hj
  have : FirstCountableTopology (Metric.HorofunctionCompactification (1 : G)) :=
    Metric.firstCountableTopology_horofunctionCompactification (1 : G)
  have hmem : j ∈ closure (Set.range (Metric.horofunctionEmb (1 : G))) := by
    rw [(Metric.denseRange_horofunctionEmb (1 : G)).closure_eq]; exact mem_univ j
  obtain ⟨u, hu_range, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose g hg using hu_range
  have hlim' : Tendsto (fun n ↦ Metric.horofunctionEmb (1 : G) (g n)) atTop (𝓝 j) := by
    simpa only [hg] using hlim
  have hdiv : Tendsto (fun n ↦ dist (1 : G) (g n)) atTop atTop :=
    Metric.tendsto_dist_atTop_of_tendsto_horoboundary hlim' hj
  refine (mem_groupHoroboundary_iff).mpr ⟨g, ?_, hlim'⟩
  simpa only [dist_comm (1 : G)] using hdiv

end Compactness

/-! ### Right-Invariant Metric Ball Identities -/

section RightInvariantBalls

variable {G : Type*} [Group G] [MetricSpace G]

/-- Under a right-invariant distance, `dist g⁻¹ 1 = dist g 1`. -/
theorem dist_inv_one (hd : IsRightInvariantDist (dist : G → G → ℝ)) (g : G) :
    dist g⁻¹ (1 : G) = dist g (1 : G) := by
  calc
    dist g⁻¹ (1 : G) = dist (g⁻¹ * g) (1 * g) := (hd g⁻¹ 1 g).symm
    _ = dist (1 : G) g := by simp
    _ = dist g (1 : G) := dist_comm _ _

/-- Under a right-invariant distance, `x ∈ ball g r` iff `x * g⁻¹ ∈ ball 1 r`. -/
theorem mem_ball_iff_mul_inv (hd : IsRightInvariantDist (dist : G → G → ℝ)) (g x : G) (r : ℝ) :
    x ∈ Metric.ball g r ↔ x * g⁻¹ ∈ Metric.ball (1 : G) r := by
  simp only [Metric.mem_ball]
  rw [← hd x g g⁻¹, mul_inv_cancel]

/-- Under a right-invariant distance, `x ∈ closedBall g r` iff `x * g⁻¹ ∈ closedBall 1 r`. -/
theorem mem_closedBall_iff_mul_inv (hd : IsRightInvariantDist (dist : G → G → ℝ))
    (g x : G) (r : ℝ) :
    x ∈ Metric.closedBall g r ↔ x * g⁻¹ ∈ Metric.closedBall (1 : G) r := by
  simp only [Metric.mem_closedBall]
  rw [← hd x g g⁻¹, mul_inv_cancel]

/-- Under a right-invariant distance, `Metric.ball g r = (· * g) '' Metric.ball 1 r`. -/
theorem ball_eq_mul_right (hd : IsRightInvariantDist (dist : G → G → ℝ)) (g : G) (r : ℝ) :
    Metric.ball g r = (· * g) '' Metric.ball (1 : G) r := by
  ext x
  simp only [mem_image]
  constructor
  · intro hx
    exact ⟨x * g⁻¹, (mem_ball_iff_mul_inv hd g x r).mp hx, inv_mul_cancel_right x g⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_ball_iff_mul_inv hd g (u * g) r).mpr (by simpa using hu)

/-- Under a right-invariant distance, `Metric.closedBall g r = (· * g) '' Metric.closedBall 1 r`. -/
theorem closedBall_eq_mul_right (hd : IsRightInvariantDist (dist : G → G → ℝ)) (g : G) (r : ℝ) :
    Metric.closedBall g r = (· * g) '' Metric.closedBall (1 : G) r := by
  ext x
  simp only [mem_image]
  constructor
  · intro hx
    exact ⟨x * g⁻¹, (mem_closedBall_iff_mul_inv hd g x r).mp hx, inv_mul_cancel_right x g⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_closedBall_iff_mul_inv hd g (u * g) r).mpr (by simpa using hu)

/-- Under a right-invariant distance, open balls centered at the identity are symmetric. -/
theorem inv_ball_one (hd : IsRightInvariantDist (dist : G → G → ℝ)) (r : ℝ) :
    (Metric.ball (1 : G) r)⁻¹ = Metric.ball (1 : G) r := by
  ext x
  simp only [Set.mem_inv, Metric.mem_ball, dist_inv_one hd]

/-- Under a right-invariant distance, $y \in B_\varepsilon(1) S$ iff there exists $u \in S$
with $d(y, u) < \varepsilon$. -/
theorem mem_ball_one_mul_iff (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {ε : ℝ} {S : Set G} {y : G} :
    y ∈ Metric.ball (1 : G) ε * S ↔ ∃ u ∈ S, dist y u < ε := by
  rw [Set.mem_mul]
  constructor
  · rintro ⟨h, hh, u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [Metric.mem_ball] at hh
    have hmul : dist (h * u) u = dist h (1 : G) := by
      simpa only [one_mul] using hd h 1 u
    rwa [hmul]
  · rintro ⟨u, hu, hdist⟩
    refine ⟨y * u⁻¹, ?_, u, hu, inv_mul_cancel_right y u⟩
    rw [Metric.mem_ball, ← hd (y * u⁻¹) 1 u, inv_mul_cancel_right, one_mul]
    exact hdist

/-- Under a right-invariant distance, right translation commutes with left multiplication by
`Metric.ball 1 ε`: `(Metric.ball 1 ε * S) * {g} = Metric.ball 1 ε * ((· * g) '' S)`. -/
theorem image_mul_right_ball_one_mul (S : Set G) (ε : ℝ) (g : G) :
    (· * g) '' (Metric.ball (1 : G) ε * S) = Metric.ball (1 : G) ε * ((· * g) '' S) := by
  ext y
  simp only [mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨h, hh, u, hu, rfl⟩, rfl⟩
    exact ⟨h, hh, u * g, ⟨u, hu, rfl⟩, (mul_assoc h u g).symm⟩
  · rintro ⟨h, hh, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨h * u, ⟨h, hh, u, hu, rfl⟩, mul_assoc h u g⟩

/-- Under a right-invariant distance, `A` is unbounded iff `A⁻¹` is unbounded. -/
theorem not_isBounded_inv_iff (hd : IsRightInvariantDist (dist : G → G → ℝ)) {A : Set G} :
    ¬ Bornology.IsBounded A⁻¹ ↔ ¬ Bornology.IsBounded A := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨R, hR⟩ := h.subset_closedBall (1 : G)
    refine (isBounded_closedBall (x := (1 : G)) (r := R)).subset fun x hx ↦ ?_
    have hinv : x⁻¹ ∈ Metric.closedBall (1 : G) R := hR (by simpa using hx)
    simpa only [Metric.mem_closedBall, dist_inv_one hd] using hinv
  · obtain ⟨R, hR⟩ := h.subset_closedBall (1 : G)
    refine (isBounded_closedBall (x := (1 : G)) (r := R)).subset fun x hx ↦ ?_
    have hinv : x⁻¹ ∈ Metric.closedBall (1 : G) R := hR hx
    simpa only [Metric.mem_closedBall, dist_inv_one hd] using hinv

end RightInvariantBalls

/-! ### Proposition 2.1: Large Horoballs and Finitely Generated Word Metrics -/

section BigHoroballGeneral

variable {G : Type*} [Group G] [MetricSpace G]

/-- **Proposition 2.1 (`lem:BigHoroball`), Part 1**: If a horofunction $j \in \overline{G}^h_1$ is
unbounded below ($\inf_{g \in G} j(g) = -\infty$), then its horoball $\{j < 0\}$ contains
arbitrarily large open balls. -/
theorem exists_ball_subset_horoball_of_unbounded_below
    {j : Metric.HorofunctionCompactification (1 : G)}
    (hunb : ∀ M : ℝ, ∃ g : G, j.1 g < M) :
    ∀ R : ℝ, 0 < R → ∃ g : G, Metric.ball g R ⊆ horoball j := by
  intro R hR
  obtain ⟨g, hg⟩ := hunb (-2 * R)
  refine ⟨g, fun h hh ↦ ?_⟩
  rw [mem_horoball_iff]
  have hlip : dist (j.1 h) (j.1 g) ≤ dist h g := by
    simpa only [NNReal.coe_one, one_mul] using j.lipschitzWith_one_val.dist_le_mul h g
  have habs : j.1 h - j.1 g ≤ dist h g := by
    have := (Real.dist_eq (j.1 h) (j.1 g)).symm.le.trans hlip
    exact (le_abs_self _).trans this
  have hball : dist h g < R := Metric.mem_ball.mp hh
  linarith

/-- Reformulation of `exists_ball_subset_horoball_of_unbounded_below` using `¬ BddBelow`. -/
theorem exists_ball_subset_horoball_of_not_bddBelow
    {j : Metric.HorofunctionCompactification (1 : G)}
    (hunb : ¬ BddBelow (Set.range j.1)) :
    ∀ R : ℝ, 0 < R → ∃ g : G, Metric.ball g R ⊆ horoball j := by
  refine exists_ball_subset_horoball_of_unbounded_below fun M ↦ ?_
  by_contra h
  push Not at h
  exact hunb ⟨M, by rintro _ ⟨g, rfl⟩; exact h g⟩

end BigHoroballGeneral

section BigHoroballWordMetric

variable {G : Type*} [Group G]

/-- The right-invariant $\ell_1$ word metric $d_{\ell_1}(g, h) = \|g h^{-1}\|_1$ on a group $G$
generated by a family `P : Group.Generators G ι`. -/
@[instance_reducible]
noncomputable def rightWordMetricSpace {ι : Type*} (P : Group.Generators G ι) : MetricSpace G where
  dist g h := (P.wordLength (g * h⁻¹) : ℝ)
  dist_self g := by simp
  dist_comm g h := by
    have : (g * h⁻¹)⁻¹ = h * g⁻¹ := by simp [mul_inv_rev]
    rw [← P.wordLength_inv, this]
  dist_triangle g k h := by
    have hmul : g * h⁻¹ = (g * k⁻¹) * (k * h⁻¹) := by group
    rw [hmul]
    exact_mod_cast P.wordLength_mul_le (g * k⁻¹) (k * h⁻¹)
  eq_of_dist_eq_zero {g h} hgh := by
    have h0 : P.wordLength (g * h⁻¹) = 0 := by exact_mod_cast hgh
    exact mul_inv_eq_one.mp (P.wordLength_eq_zero_iff.mp h0)

/-- Explicit formula for the right-invariant word distance. -/
@[simp]
theorem rightWordMetricSpace_dist {ι : Type*} (P : Group.Generators G ι) (g h : G) :
    @dist G (rightWordMetricSpace P).toDist g h = (P.wordLength (g * h⁻¹) : ℝ) := rfl

/-- The right-invariant word metric is right-invariant. -/
theorem isRightInvariantDist_rightWordMetricSpace {ι : Type*} (P : Group.Generators G ι) :
    IsRightInvariantDist (@dist G (rightWordMetricSpace P).toDist) := by
  intro x y g
  simp [rightWordMetricSpace_dist, mul_inv_rev, mul_assoc]

/-- Under the right-invariant word metric, `dist g⁻¹ 1 = dist g 1`. -/
theorem rightWordMetricSpace_dist_inv_one {ι : Type*} (P : Group.Generators G ι) (g : G) :
    @dist G (rightWordMetricSpace P).toDist g⁻¹ (1 : G) =
      @dist G (rightWordMetricSpace P).toDist g (1 : G) := by
  let _ : MetricSpace G := rightWordMetricSpace P
  exact dist_inv_one (isRightInvariantDist_rightWordMetricSpace P) g

/-- The right-invariant word metric is discrete, hence closed balls are finite and the space is
proper whenever the generating family is finite. -/
theorem properSpace_rightWordMetricSpace {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    @ProperSpace G (rightWordMetricSpace P).toPseudoMetricSpace := by
  let _ : MetricSpace G := rightWordMetricSpace P
  have : DiscreteTopology G := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, rightWordMetricSpace_dist] at hy
    have h0 : P.wordLength (y * x⁻¹) = 0 := by
      have : (P.wordLength (y * x⁻¹) : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.mp (by exact_mod_cast this)
    have hyx : y = x := mul_inv_eq_one.mp (P.wordLength_eq_zero_iff.mp h0)
    rwa [hyx]
  refine ⟨fun x r ↦ Set.Finite.isCompact ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hsub : Metric.closedBall x r ⊆ (· * x) '' P.closedWordBall N := by
    intro y hy
    rw [Metric.mem_closedBall, rightWordMetricSpace_dist] at hy
    refine ⟨y * x⁻¹, ?_, inv_mul_cancel_right y x⟩
    rw [Group.Generators.mem_closedWordBall_iff]
    exact_mod_cast hy.trans hN
  exact ((P.finite_closedWordBall N).image (· * x)).subset hsub

/-- **Proposition 2.1 (`lem:BigHoroball`), Part 2 (unboundedness below)**: For the right-invariant
$\ell_1$ word metric of a finitely generated group, every horofunction $j \in \partial G$
satisfies $\inf_{g \in G} j(g) = -\infty$. -/
theorem exists_lt_of_mem_groupHoroboundary_rightWordMetric {ι : Type*} [Finite ι]
    (P : Group.Generators G ι) :
    let _ : MetricSpace G := rightWordMetricSpace P
    ∀ j ∈ groupHoroboundary G, ∀ M : ℝ, ∃ g : G, j.1 g < M := by
  intro _ j hj M
  have : ProperSpace G := properSpace_rightWordMetricSpace P
  obtain ⟨g, hdiv, hlim⟩ := (mem_groupHoroboundary_iff).mp hj
  obtain ⟨k, hk⟩ := exists_nat_gt (-M)
  have hgeo : ∀ n, ∃ l : List (ι × Bool), P.IsGeodesic l ∧ P.wordProd l = g n :=
    fun n ↦ P.exists_isGeodesic (g n)
  choose l hl_geo hl_prod using hgeo
  have hlen_ge : ∀ᶠ n in atTop, k ≤ (l n).length := by
    filter_upwards [Filter.tendsto_atTop.mp hdiv (k : ℝ)] with n hn
    have hdist : dist (g n) (1 : G) = ((l n).length : ℝ) := by
      rw [rightWordMetricSpace_dist, inv_one, mul_one, ← hl_prod n, (hl_geo n).eq]
    rw [hdist] at hn
    exact_mod_cast hn
  let suffixElem : ℕ → G := fun n ↦ P.wordProd ((l n).drop ((l n).length - k))
  have hmem_ball : ∀ n, suffixElem n ∈ P.closedWordBall k := by
    intro n
    rw [Group.Generators.mem_closedWordBall_iff]
    refine (P.wordLength_wordProd_le _).trans ?_
    simp only [List.length_drop]
    omega
  have hfin : (Set.range suffixElem).Finite :=
    (P.finite_closedWordBall k).subset (by rintro _ ⟨n, rfl⟩; exact hmem_ball n)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlen_ge
  have hinf : (Set.Ici N₀).Infinite := Set.Ici_infinite N₀
  have hcover : Set.Ici N₀ ⊆ ⋃ w ∈ Set.range suffixElem, {n ∈ Set.Ici N₀ | suffixElem n = w} := by
    intro n hn
    exact mem_biUnion (mem_range_self n) ⟨hn, rfl⟩
  have hex_inf : ∃ w ∈ Set.range suffixElem, {n ∈ Set.Ici N₀ | suffixElem n = w}.Infinite := by
    by_contra hall
    push Not at hall
    exact hinf ((hfin.biUnion hall).subset hcover)
  obtain ⟨w, -, hw_inf⟩ := hex_inf
  have hfreq : ∃ᶠ n in atTop, (Metric.horofunctionEmb (1 : G) (g n)).1 w ≤ -(k : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, ⟨hn₀, hnw⟩, hnN⟩ := hw_inf.exists_gt N
    refine ⟨n, hnN.le, ?_⟩
    have hkn : k ≤ (l n).length := hN₀ n hn₀
    have hprod_eq : g n = P.wordProd ((l n).take ((l n).length - k)) * w := by
      calc
        g n = P.wordProd (l n) := (hl_prod n).symm
        _ = P.wordProd ((l n).take ((l n).length - k) ++ (l n).drop ((l n).length - k)) := by
          rw [List.take_append_drop]
        _ = P.wordProd ((l n).take ((l n).length - k)) * w := by
          rw [P.wordProd_append]; exact congrArg (_ * ·) hnw
    have hquot : g n * w⁻¹ = P.wordProd ((l n).take ((l n).length - k)) := by
      rw [hprod_eq, mul_inv_cancel_right]
    have hdwg : dist w (g n) ≤ ((l n).length - k : ℕ) := by
      rw [dist_comm, rightWordMetricSpace_dist, hquot]
      exact_mod_cast (P.wordLength_wordProd_le _).trans (by simp [List.length_take])
    have hd1g : dist (1 : G) (g n) = ((l n).length : ℝ) := by
      rw [dist_comm, rightWordMetricSpace_dist, inv_one, mul_one, ← hl_prod n, (hl_geo n).eq]
    rw [Metric.horofunctionEmb_apply, hd1g]
    have hsub : (((l n).length - k : ℕ) : ℝ) = ((l n).length : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    linarith
  have hjw : j.1 w ≤ -(k : ℝ) := by
    have htend : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : G) (g n)).1 w) atTop (𝓝 (j.1 w)) :=
      tendsto_eval_of_tendsto hlim w
    exact le_of_tendsto_of_frequently htend hfreq
  exact ⟨w, by linarith⟩

/-- For the right-invariant word metric of a finitely generated group, every element of
`groupHoroboundary G` lies in `Metric.Horoboundary (1 : G)`, so the two boundaries coincide. -/
theorem groupHoroboundary_eq_horoboundary_rightWordMetric {ι : Type*} [Finite ι]
    (P : Group.Generators G ι) :
    let _ : MetricSpace G := rightWordMetricSpace P
    groupHoroboundary G = Metric.Horoboundary (1 : G) := by
  intro _
  have : ProperSpace G := properSpace_rightWordMetricSpace P
  refine subset_antisymm ?_ horoboundary_subset_groupHoroboundary
  intro j hj
  rw [Metric.mem_horoboundary_iff]
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := exists_lt_of_mem_groupHoroboundary_rightWordMetric P j hj (-dist (1 : G) y)
  rw [← hy, Metric.horofunctionEmb_apply] at hx
  linarith [dist_nonneg (x := x) (y := y)]

/-- **Proposition 2.1 (`lem:BigHoroball`), Part 2**: For the right-invariant $\ell_1$ word metric
of a finitely generated group, every horoball contains arbitrarily large balls. -/
theorem exists_ball_subset_horoball_rightWordMetric {ι : Type*} [Finite ι]
    (P : Group.Generators G ι) :
    let _ : MetricSpace G := rightWordMetricSpace P
    ∀ H ∈ groupHoroballs G, ∀ R : ℝ, 0 < R → ∃ g : G, Metric.ball g R ⊆ H := by
  intro _ H hH R hR
  rcases hH with ⟨j, hj, rfl⟩
  exact exists_ball_subset_horoball_of_unbounded_below
    (exists_lt_of_mem_groupHoroboundary_rightWordMetric P j hj) R hR

end BigHoroballWordMetric

/-! ### Lemma 2.2: Uniform Ball Intersection for Nonempty Horoballs -/

section NonemptyHoroball

variable {G : Type*} [Group G] [MetricSpace G] [ProperSpace G]

/-- General compact-family form of **Lemma 2.2 (`lem:NonemptyHoroball`)**: if $K$ is a compact
set of horofunctions none of whose horoballs is empty, then there exists $N > 0$ such that
every $j \in K$ has a horoball intersecting $B_N(1_G)$. -/
theorem exists_inter_ball_nonempty_of_isCompact
    {K : Set (Metric.HorofunctionCompactification (1 : G))} (hK : IsCompact K)
    (hne : ∀ j ∈ K, (horoball j).Nonempty) :
    ∃ N : ℕ, 0 < N ∧ ∀ j ∈ K, (horoball j ∩ Metric.ball (1 : G) (N : ℝ)).Nonempty := by
  have : FirstCountableTopology (Metric.HorofunctionCompactification (1 : G)) :=
    Metric.firstCountableTopology_horofunctionCompactification (1 : G)
  by_contra h
  push Not at h
  have hstep : ∀ n : ℕ, ∃ j ∈ K, horoball j ∩ Metric.ball (1 : G) ((n + 1 : ℕ) : ℝ) = ∅ := by
    intro n
    obtain ⟨j, hjK, hjemp⟩ := h (n + 1) (Nat.succ_pos n)
    exact ⟨j, hjK, hjemp⟩
  choose j hjK hjemp using hstep
  obtain ⟨j₀, hj₀K, φ, hφ, hlim⟩ := hK.tendsto_subseq hjK
  obtain ⟨x, hx⟩ := hne j₀ hj₀K
  have hev : ∀ᶠ k in atTop, x ∈ horoball (j (φ k)) :=
    eventually_mem_horoball_of_tendsto hlim hx
  obtain ⟨N, hN⟩ := exists_nat_gt (dist x (1 : G))
  have hbig : ∀ᶠ k in atTop, N ≤ φ k :=
    Filter.tendsto_atTop.mp hφ.tendsto_atTop N
  obtain ⟨k, hkx, hkN⟩ := (hev.and hbig).exists
  have hxball : x ∈ Metric.ball (1 : G) ((φ k + 1 : ℕ) : ℝ) := by
    rw [Metric.mem_ball]
    have h1 : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hkN
    push_cast
    linarith
  have hmem : x ∈ horoball (j (φ k)) ∩ Metric.ball (1 : G) ((φ k + 1 : ℕ) : ℝ) := ⟨hkx, hxball⟩
  rw [hjemp (φ k)] at hmem
  exact hmem

/-- **Lemma 2.2 (`lem:NonemptyHoroball`)**: if no horoball of $G$ is empty, there exists $N > 0$
such that $H \cap B_N(1_G) \neq \emptyset$ for all $H \in \mathcal{H}$. -/
theorem exists_horoball_inter_ball_nonempty
    (hne : ∀ H ∈ groupHoroballs G, H.Nonempty) :
    ∃ N : ℕ, 0 < N ∧ ∀ H ∈ groupHoroballs G, (H ∩ Metric.ball (1 : G) (N : ℝ)).Nonempty := by
  obtain ⟨N, hN, hball⟩ := exists_inter_ball_nonempty_of_isCompact isCompact_groupHoroboundary
    fun j hj ↦ hne (horoball j) ⟨j, hj, rfl⟩
  exact ⟨N, hN, fun H ⟨j, hj, hEq⟩ ↦ hEq ▸ hball j hj⟩

/-- Directed version of **Lemma 2.2** for $\mathcal{H}_{\partial G_0}$. -/
theorem exists_subsetHoroball_inter_ball_nonempty {G₀ : Set G}
    (hne : ∀ H ∈ subsetHoroballs G₀, H.Nonempty) :
    ∃ N : ℕ, 0 < N ∧ ∀ H ∈ subsetHoroballs G₀, (H ∩ Metric.ball (1 : G) (N : ℝ)).Nonempty := by
  obtain ⟨N, hN, hball⟩ := exists_inter_ball_nonempty_of_isCompact
    (isCompact_subsetHoroboundary G₀) fun j hj ↦ hne (horoball j) ⟨j, hj, rfl⟩
  exact ⟨N, hN, fun H ⟨j, hj, hEq⟩ ↦ hEq ▸ hball j hj⟩

end NonemptyHoroball

/-! ### Lemmas 2.3, 2.4, and 2.5: Local Tangency and Cone-Ball Contraction -/

section GeometricLemmas

variable {G : Type*} [Group G] [MetricSpace G] [ProperSpace G]

/-- Basepoint $\bar{g} = 1_G$ case of **Lemma 2.4 (`lem:geomHoroball2`)**. -/
private lemma exists_horoball_closure_inter_closedBall_mul_subset_aux
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {A : Set G} {M ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ g ∈ A, (n₀ : ℝ) ≤ dist g (1 : G) →
      ∃ j ∈ subsetHoroboundary A⁻¹,
        (· * g) '' (closure (horoball j) ∩ Metric.closedBall (1 : G) M) ⊆
          Metric.ball (1 : G) ε * Metric.ball (1 : G) (dist g (1 : G)) := by
  by_contra h
  push Not at h
  have hstep : ∀ n : ℕ, ∃ g ∈ A, (n : ℝ) ≤ dist g (1 : G) ∧
      ∀ j ∈ subsetHoroboundary A⁻¹,
        ¬ ((· * g) '' (closure (horoball j) ∩ Metric.closedBall (1 : G) M) ⊆
          Metric.ball (1 : G) ε * Metric.ball (1 : G) (dist g (1 : G))) :=
    fun n ↦ h n
  choose g hgA hgdist hgbad using hstep
  have hdiv_inv : Tendsto (fun n ↦ dist (g n)⁻¹ (1 : G)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_ge R
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      rw [dist_inv_one hd]
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [hgdist n]⟩
  obtain ⟨φ, j, hφ, hj, hlim⟩ :=
    exists_subseq_tendsto_subsetHoroboundary (G₀ := A⁻¹) (g := fun n ↦ (g n)⁻¹)
      (fun n ↦ by simpa using hgA n) hdiv_inv
  have hbad_k : ∀ k : ℕ, ∃ x ∈ closure (horoball j) ∩ Metric.closedBall (1 : G) M,
      ∀ u ∈ Metric.ball (g (φ k))⁻¹ (dist (g (φ k)) (1 : G)), ε ≤ dist x u := by
    intro k
    have hnot := hgbad (φ k) j hj
    rw [Set.not_subset] at hnot
    obtain ⟨_, ⟨x, hx, rfl⟩, hnotmem⟩ := hnot
    refine ⟨x, hx, fun u hu ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    apply hnotmem
    rw [mem_ball_one_mul_iff hd]
    refine ⟨u * g (φ k), ?_, ?_⟩
    · rw [Metric.mem_ball] at hu ⊢
      have heq : dist (u * g (φ k)) (1 : G) = dist u (g (φ k))⁻¹ := by
        simpa only [inv_mul_cancel] using hd u (g (φ k))⁻¹ (g (φ k))
      rwa [heq]
    · simpa only [hd x u (g (φ k))] using hlt
  choose x hxmem hxsep using hbad_k
  have hcomp : IsCompact (closure (horoball j) ∩ Metric.closedBall (1 : G) M) :=
    (isCompact_closedBall (1 : G) M).inter_left isClosed_closure
  obtain ⟨x₀, hx₀mem, ψ, hψ, hx_lim⟩ := hcomp.tendsto_subseq hxmem
  obtain ⟨z, hz_horo, hz_ball⟩ :=
    Metric.mem_closure_iff.mp hx₀mem.1 (ε / 2) (half_pos hε)
  have hlim_sub : Tendsto (fun m ↦ Metric.horofunctionEmb (1 : G) (g (φ (ψ m)))⁻¹) atTop (𝓝 j) :=
    hlim.comp hψ.tendsto_atTop
  have hev_z : ∀ᶠ m in atTop,
      z ∈ Metric.ball (g (φ (ψ m)))⁻¹ (dist (g (φ (ψ m)))⁻¹ (1 : G)) :=
    eventually_mem_ball_of_tendsto_horofunctionEmb hlim_sub hz_horo
  have hev_x : ∀ᶠ m in atTop, dist (x (ψ m)) x₀ < ε / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx_lim) (ε / 2) (half_pos hε)
    exact eventually_atTop.mpr ⟨N, fun m hm ↦ hN m hm⟩
  obtain ⟨m, hmz, hmx⟩ := (hev_z.and hev_x).exists
  rw [dist_inv_one hd] at hmz
  have hge : ε ≤ dist (x (ψ m)) z := hxsep (ψ m) z hmz
  have htri : dist (x (ψ m)) z ≤ dist (x (ψ m)) x₀ + dist x₀ z := dist_triangle _ _ _
  linarith

/-- **Lemma 2.4 (`lem:geomHoroball2`)**: Let $G$ be a group with a proper right-invariant distance
$d$ and $A \subseteq G$ a subset. For any $M > 0$ and $\varepsilon > 0$ there exists $n_0 \in \N$
such that for all $\bar{g} \in G$ and $g \in A \bar{g}$ with $d(g, \bar{g}) \ge n_0$, there exists
$j \in \partial A^{-1}$ whose horoball $H = \{j < 0\} \in \mathcal{H}_{\partial A^{-1}}$
satisfies $[\overline{H} \cap \overline{B_M(1_G)}] g \subseteq
B_\varepsilon(1_G) B_{d(g, \bar{g})}(\bar{g})$. -/
theorem exists_horoball_closure_inter_closedBall_mul_subset
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    (A : Set G) {M ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ g₀ : G, ∀ g ∈ (· * g₀) '' A, (n₀ : ℝ) ≤ dist g g₀ →
      ∃ j ∈ subsetHoroboundary A⁻¹,
        (· * g) '' (closure (horoball j) ∩ Metric.closedBall (1 : G) M) ⊆
          Metric.ball (1 : G) ε * Metric.ball g₀ (dist g g₀) := by
  obtain ⟨n₀, hn₀⟩ :=
    exists_horoball_closure_inter_closedBall_mul_subset_aux hd (A := A) (M := M) hε
  refine ⟨n₀, fun g₀ g hg hdist ↦ ?_⟩
  rcases hg with ⟨a, haA, rfl⟩
  have hda : dist (a * g₀) g₀ = dist a (1 : G) := by
    have := hd a 1 g₀; simpa only [one_mul] using this
  rw [hda] at hdist ⊢
  obtain ⟨j, hj, hsub⟩ := hn₀ a haA hdist
  refine ⟨j, hj, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxa : x * a ∈ Metric.ball (1 : G) ε * Metric.ball (1 : G) (dist a (1 : G)) :=
    hsub ⟨x, hx, rfl⟩
  rw [mem_ball_one_mul_iff hd] at hxa ⊢
  rcases hxa with ⟨u, hu, hxu⟩
  refine ⟨u * g₀, ?_, ?_⟩
  · rw [ball_eq_mul_right hd g₀]
    exact ⟨u, hu, rfl⟩
  · calc
      dist (x * (a * g₀)) (u * g₀) = dist ((x * a) * g₀) (u * g₀) := by rw [mul_assoc]
      _ = dist (x * a) u := hd (x * a) u g₀
      _ < ε := hxu

/-- **Lemma 2.3 (`lem:geomHoroball`)**: Local tangency of horoballs to balls at the identity:
for any $M > 0$ and $\varepsilon > 0$ there exists $n_0 \in \N$ such that for every $g \in G$ with
$d(g, 1_G) \ge n_0$, there exists $j \in \partial G$ with
$[\overline{H_j} \cap \overline{B_M(1_G)}] g \subseteq B_\varepsilon(1_G) B_{d(g, 1_G)}(1_G)$. -/
theorem exists_horoball_closure_inter_closedBall_mul_subset_one
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {M ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ g : G, (n₀ : ℝ) ≤ dist g (1 : G) →
      ∃ j ∈ groupHoroboundary G,
        (· * g) '' (closure (horoball j) ∩ Metric.closedBall (1 : G) M) ⊆
          Metric.ball (1 : G) ε * Metric.ball (1 : G) (dist g (1 : G)) := by
  obtain ⟨n₀, hn₀⟩ := exists_horoball_closure_inter_closedBall_mul_subset hd Set.univ (M := M) hε
  refine ⟨n₀, fun g hdist ↦ ?_⟩
  have hg : g ∈ (· * (1 : G)) '' (Set.univ : Set G) := ⟨g, mem_univ g, mul_one g⟩
  obtain ⟨j, hj, hsub⟩ := hn₀ (1 : G) g hg hdist
  have hjG : j ∈ groupHoroboundary G := by
    simpa only [Set.inv_univ, groupHoroboundary_def] using hj
  exact ⟨j, hjG, hsub⟩

/-- **Lemma 2.5 (`lem:geomHoroball3`)**: Let $G$ be a group with a proper right-invariant distance
$d$, $G_0 \subseteq G$, and $\eta > 0$. For any $g \in G$ satisfying $j(g^{-1}) < -\eta$ for all
$j \in \partial G_0$, there exists $n_1 \in \N$ such that for every $r \ge n_1$,
$[G_0 \cap B_{r+\eta}(1_G)] g \subseteq B_r(1_G)$. -/
theorem exists_subset_inter_ball_mul_subset_ball
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {G₀ : Set G} {η : ℝ} {g : G}
    (hj : ∀ j ∈ subsetHoroboundary G₀, j.1 g⁻¹ < -η) :
    ∃ n₁ : ℕ, ∀ r : ℝ, (n₁ : ℝ) ≤ r →
      (· * g) '' (G₀ ∩ Metric.ball (1 : G) (r + η)) ⊆ Metric.ball (1 : G) r := by
  by_contra h
  push Not at h
  have hstep : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧
      ∃ x ∈ G₀, dist x (1 : G) < r + η ∧ r ≤ dist (x * g) (1 : G) := by
    intro n
    obtain ⟨r, hnr, hnot⟩ := h n
    rw [Set.not_subset] at hnot
    obtain ⟨_, ⟨x, ⟨hxG₀, hxball⟩, rfl⟩, hnotball⟩ := hnot
    exact ⟨r, hnr, x, hxG₀, Metric.mem_ball.mp hxball,
      not_lt.mp (by simpa [Metric.mem_ball] using hnotball)⟩
  choose r hnr x hxG₀ hxlt hxge using hstep
  have hdiv : Tendsto (fun n ↦ dist (x n) (1 : G)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_ge (R + dist g (1 : G))
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have htri : dist (x n * g) (1 : G) ≤ dist (x n * g) g + dist g (1 : G) := dist_triangle _ _ _
      have hmul : dist (x n * g) g = dist (x n) (1 : G) := by
        simpa only [one_mul] using hd (x n) 1 g
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [hnr n, hxge n]⟩
  obtain ⟨φ, j, hφ, hjmem, hlim⟩ := exists_subseq_tendsto_subsetHoroboundary hxG₀ hdiv
  have hge_eval : ∀ k : ℕ, -η ≤ (Metric.horofunctionEmb (1 : G) (x (φ k))).1 g⁻¹ := by
    intro k
    rw [Metric.horofunctionEmb_apply, dist_comm (1 : G) (x (φ k))]
    have hdg : dist g⁻¹ (x (φ k)) = dist (x (φ k) * g) (1 : G) := by
      calc
        dist g⁻¹ (x (φ k)) = dist (x (φ k)) g⁻¹ := dist_comm _ _
        _ = dist (x (φ k) * g) (g⁻¹ * g) := (hd (x (φ k)) g⁻¹ g).symm
        _ = dist (x (φ k) * g) (1 : G) := by simp
    rw [hdg]
    linarith [hxlt (φ k), hxge (φ k)]
  have hjge : -η ≤ j.1 g⁻¹ :=
    ge_of_tendsto (tendsto_eval_of_tendsto hlim g⁻¹) (Eventually.of_forall hge_eval)
  linarith [hj j hjmem]

end GeometricLemmas

end Papers.arxiv_2210_00115
