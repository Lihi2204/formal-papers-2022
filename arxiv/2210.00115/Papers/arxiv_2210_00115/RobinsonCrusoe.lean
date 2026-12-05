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

public import Papers.arxiv_2210_00115.Horoballs

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# The Robinson Crusoe Theorem and Directed Robinson Crusoe Theorem

This module formalizes Section 3 of Sebastián Donoso, Alejandro Maass, and Samuel Petite,
*A geometric framework for asymptoticity and expansivity in topological dynamics*
(`arXiv:2210.00115`):

1. **Robinson Crusoe Theorem** (`theo:SchwartzmannVersionAbstraite` /
   `theo1:SchwartzmannVersionAbstraite`): for a continuous action of a non-compact group $G$
   equipped with a proper right-invariant metric on a compact metric space $X$, and any open,
   non-closed, $G$-invariant proper subset $O \subsetneq X$, for every neighborhood $U$ of
   $\partial O$ there exists a horofunction $j \in \partial G$ whose horoball $H = \{j < 0\}$
   satisfies $O \cap \bigcap_{g \in H} (g \cdot -)^{-1}(U) \neq \emptyset$.
2. **Pointwise semigroup repulsion** (`IsPointwiseRepulsed`): definition and API
   for an open $G$-invariant set $O$ being pointwise $S$-repulsed by its boundary $\partial O$
   along the submonoid $\langle S \rangle_+ = \mathrm{Submonoid.closure}\ S$, together with
   the pigeonhole characterization of non-repulsion.
3. **Directed Robinson Crusoe Theorem** (`thm:directed_RC`): if $G_0 \subseteq G$ is unbounded
   with unbounded complement $G \setminus G_0$, $O \subsetneq X$ is open, non-closed, and
   $G$-invariant, and $O$ is not pointwise $\tilde{S}$-repulsed by $\partial O$ for a finite
   subset $\tilde{S} \subseteq \bigcap_{j \in \partial G_0} H_j$, then for every neighborhood $U$
   of $\partial O$ there exists $j \in \partial (G \setminus G_0^{-1})$ whose horoball $H_j$
   satisfies $O \cap \bigcap_{g \in H_j} (g \cdot -)^{-1}(U) \neq \emptyset$.

## Main declarations

- `Papers.arxiv_2210_00115.robinson_crusoe`: Theorem 3.1 / Theorem 1.2
  (`theo:SchwartzmannVersionAbstraite`).
- `robinson_crusoe_dist`: metric $\varepsilon$-neighborhood form of Theorem 3.1.
- `IsPointwiseRepulsed`: Definition 3.3 (pointwise $S$-repulsion by $\partial O$).
- `Papers.arxiv_2210_00115.not_isPointwiseRepulsed_iff_exists_infinite_visits`:
  pigeonhole characterization.
- `Papers.arxiv_2210_00115.directed_robinson_crusoe`: Theorem 3.4 (`thm:directed_RC`).
- `Papers.arxiv_2210_00115.directed_robinson_crusoe_dist`: metric $\varepsilon$-neighborhood form of
  Theorem 3.4.

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Theorem 1.2 / Theorem 3.1 (`\label{theo1:SchwartzmannVersionAbstraite}`,
  `\label{theo:SchwartzmannVersionAbstraite}`): `robinson_crusoe`, `robinson_crusoe_dist`.
- Definition (Section 3, line 488): `IsPointwiseRepulsed`, `isPointwiseRepulsed_def`,
  `isPointwiseRepulsed_iff`, `not_isPointwiseRepulsed_iff_exists_infinite_visits`.
- Theorem 3.4 (`\label{thm:directed_RC}`): `directed_robinson_crusoe`,
  `directed_robinson_crusoe_dist`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup
open scoped Pointwise Topology

namespace Papers.arxiv_2210_00115

/-! ### Auxiliary Compact-Action Continuity and Boundary Lemmas -/

section ActionHelpers

variable {X : Type*} [MetricSpace X]

/-- If $O \subseteq X$ is open and not closed, then $\partial O = \mathrm{frontier}\ O$ is
nonempty. -/
private lemma frontier_nonempty_of_isOpen_not_isClosed {O : Set X}
    (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) : (frontier O).Nonempty := by
  have hsub : ¬ closure O ⊆ O := fun h ↦ hOnotcl (isClosed_of_closure_subset h)
  rw [Set.not_subset] at hsub
  obtain ⟨x, hxcl, hxnot⟩ := hsub
  refine ⟨x, hxcl, ?_⟩
  rwa [hOopen.interior_eq]

private lemma frontier_invariant_of_invariant {G : Type*} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {O : Set X}
    (hOinv : ∀ g : G, g • O = O) (g : G) : g • frontier O = frontier O := by
  let h : X ≃ₜ X := Homeomorph.smul g
  have h1 : h '' frontier O = frontier (h '' O) := h.image_frontier O
  have h2 : h '' O = O := hOinv g
  change h '' frontier O = frontier O
  rwa [h2] at h1

/-- Uniform equicontinuity on a compact subset $K \subseteq G$ of a jointly continuous action
$G \times X \to X$ on a compact metric space $X$. -/
private lemma exists_delta_uniform_compact {G : Type*} [MetricSpace G] [CompactSpace X]
    [SMul G X] [ContinuousSMul G X] {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ K, ∀ x y : X, dist x y < δ → dist (h • x) (h • y) < ε := by
  have hcomp : IsCompact (K ×ˢ (Set.univ : Set X)) := hK.prod isCompact_univ
  have huc : UniformContinuousOn (fun p : G × X ↦ p.1 • p.2) (K ×ˢ (Set.univ : Set X)) :=
    hcomp.uniformContinuousOn_of_continuous continuous_smul.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc ε hε
  refine ⟨δ, hδ, fun h hh x y hxy ↦ ?_⟩
  refine hdist (h, x) ⟨hh, mem_univ x⟩ (h, y) ⟨hh, mem_univ y⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hxy

/-- If $F \subseteq X$ is nonempty and closed, then any neighborhood $U$ of $F$ contains the
$\varepsilon$-thickening $\{x \mid \mathrm{infDist}(x, F) < \varepsilon\}$ for some
$\varepsilon > 0$. -/
private lemma exists_pos_infDist_lt_subset_of_mem_nhdsSet [CompactSpace X] {F U : Set X}
    (hFne : F.Nonempty) (hFcl : IsClosed F) (hU : U ∈ 𝓝ˢ F) :
    ∃ ε > 0, ∀ x : X, Metric.infDist x F < ε → x ∈ U := by
  obtain ⟨V, hVopen, hFV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
  by_contra h
  push Not at h
  have hstep : ∀ n : ℕ, ∃ x : X, Metric.infDist x F < 1 / ((n : ℝ) + 1) ∧ x ∉ U :=
    fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hxinf hxnotU using hstep
  obtain ⟨x₀, -, φ, hφ, hlim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ (X := X)) (x := x) (fun _ ↦ mem_univ _)
  have hinf0 : Metric.infDist x₀ F = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    have hcont : Continuous (fun z : X ↦ Metric.infDist z F) := Metric.continuous_infDist_pt F
    have hlim_inf : Tendsto (fun k ↦ Metric.infDist (x (φ k)) F) atTop
        (𝓝 (Metric.infDist x₀ F)) :=
      (hcont.tendsto x₀).comp hlim
    have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto hlim_inf hzero
      (Eventually.of_forall fun k ↦ (hxinf (φ k)).le)
  have hx₀F : x₀ ∈ F := (hFcl.mem_iff_infDist_zero hFne).mpr hinf0
  have hevV : ∀ᶠ k in atTop, x (φ k) ∈ V := hlim.eventually (hVopen.mem_nhds (hFV hx₀F))
  obtain ⟨k, hkV⟩ := hevV.exists
  exact hxnotU (φ k) (hVU hkV)

/-- For any compact $K \subseteq G$, invariant closed nonempty $F \subseteq X$, and
$\varepsilon > 0$, there exists $\delta > 0$ such that $\mathrm{infDist}(x, F) < \delta$ implies
$\mathrm{infDist}(g \cdot x, F) < \varepsilon$ for all $g \in K$. -/
private lemma exists_delta_infDist_compact {G : Type*} [MetricSpace G] [CompactSpace X]
    [SMul G X] [ContinuousSMul G X] {K : Set G} (hK : IsCompact K)
    {F : Set X} (hFne : F.Nonempty) (hFinv : ∀ g : G, g • F = F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g ∈ K, ∀ x : X, Metric.infDist x F < δ → Metric.infDist (g • x) F < ε := by
  obtain ⟨δ, hδ, hcont⟩ := exists_delta_uniform_compact (X := X) hK hε
  refine ⟨δ, hδ, fun g hg x hx ↦ ?_⟩
  obtain ⟨y, hyF, hxy⟩ := (Metric.infDist_lt_iff hFne).mp hx
  refine (Metric.infDist_lt_iff hFne).mpr ⟨g • y, ?_, hcont g hg x y hxy⟩
  rw [← hFinv g]
  exact ⟨y, hyF, rfl⟩

/-- If $O$ is open and not closed, then for every $\delta > 0$ there exists $x \in O$ with
$\mathrm{infDist}(x, \partial O) < \delta$. -/
private lemma exists_mem_open_infDist_frontier_lt {O : Set X}
    (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ O, Metric.infDist x (frontier O) < δ := by
  obtain ⟨z, hzfr⟩ := frontier_nonempty_of_isOpen_not_isClosed hOopen hOnotcl
  obtain ⟨x, hxO, hzx⟩ := Metric.mem_closure_iff.mp hzfr.1 δ hδ
  refine ⟨x, hxO, (Metric.infDist_lt_iff ⟨z, hzfr⟩).mpr ⟨z, hzfr, ?_⟩⟩
  rwa [dist_comm]

/-- If $x_n \in O$ converges to $x$ and $\mathrm{infDist}(x, \partial O) > 0$, then $x \in O$. -/
private lemma mem_of_tendsto_of_infDist_frontier_pos {O : Set X}
    (hOopen : IsOpen O) {x : X} {s : ℕ → X} (hs : ∀ n, s n ∈ O)
    (hlim : Tendsto s atTop (𝓝 x)) (hpos : 0 < Metric.infDist x (frontier O)) :
    x ∈ O := by
  have hxcl : x ∈ closure O := mem_closure_of_tendsto hlim (Eventually.of_forall hs)
  by_contra hxnot
  have hxfr : x ∈ frontier O := ⟨hxcl, by rwa [hOopen.interior_eq]⟩
  have hzero : Metric.infDist x (frontier O) = 0 := Metric.infDist_zero_of_mem hxfr
  linarith

end ActionHelpers

/-! ### Theorem 3.1 / Theorem 1.2: The Robinson Crusoe Theorem -/

section RobinsonCrusoe

variable {G X : Type*} [Group G] [MetricSpace G] [ProperSpace G]
  [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Finitary core lemma** shared by the Robinson Crusoe theorem and the Directed Robinson Crusoe
theorem: given a compact family $K \subseteq \partial G$ of horofunctions with all horoballs
nonempty, if $\inf_{x \in O, j \in K} \sup_{g \in H_j} d(g \cdot x, \partial O) \ge d_0 > 0$,
then for $\delta_0$ chosen uniformly on $\overline{B_1(1_G)}$ for $d_0 / 2$ and any
$0 < \varepsilon < \min(\delta_0, 1)$, there exists a finite bound $M \in \mathbb{N}$ (with
$M \ge N$, where every $H_j$ meets $B_N(1_G)$) such that no $x \in O$ with
$d(x, \partial O) \ge \varepsilon$ can satisfy: for all $g \in H_j \cap B_{M+1}(1_G)$ there exists
$h \in B_\varepsilon(1_G)$ with $d((h g) \cdot x, \partial O) < \delta_0$. -/
private lemma exists_finitary_bound_for_compact_horoboundary
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {O : Set X} (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) (hOinv : ∀ g : G, g • O = O)
    {K : Set (Metric.HorofunctionCompactification (1 : G))} (hK : IsCompact K)
    (hKne : ∀ j ∈ K, (horoball j).Nonempty)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hinf : ∀ x ∈ O, ∀ j ∈ K, ∃ g ∈ horoball j, d₀ ≤ Metric.infDist (g • x) (frontier O)) :
    ∃ δ₀ > 0, ∀ ε : ℝ, 0 < ε → ε < min δ₀ 1 →
      ∃ M : ℕ, (∀ j ∈ K, (horoball j ∩ Metric.ball (1 : G) (M : ℝ)).Nonempty) ∧
        ∀ x ∈ O, ∀ j ∈ K,
          (∀ g ∈ horoball j ∩ Metric.ball (1 : G) ((M + 1 : ℕ) : ℝ),
            ∃ h ∈ Metric.ball (1 : G) ε, Metric.infDist ((h * g) • x) (frontier O) < δ₀) →
          Metric.infDist x (frontier O) < ε := by
  have : FirstCountableTopology (Metric.HorofunctionCompactification (1 : G)) :=
    Metric.firstCountableTopology_horofunctionCompactification (1 : G)
  have hFne : (frontier O).Nonempty := frontier_nonempty_of_isOpen_not_isClosed hOopen hOnotcl
  have hFinv : ∀ g : G, g • frontier O = frontier O := frontier_invariant_of_invariant hOinv
  obtain ⟨δ₀, hδ₀, hcont_ball⟩ :=
    exists_delta_infDist_compact (isCompact_closedBall (1 : G) 1) hFne hFinv (half_pos hd₀)
  obtain ⟨N, -, hNball⟩ := exists_inter_ball_nonempty_of_isCompact hK hKne
  refine ⟨δ₀, hδ₀, fun ε hε hεlt ↦ ?_⟩
  -- Prove by contradiction that some M ≥ N works.
  by_contra h
  push Not at h
  have hstep : ∀ n : ℕ, ∃ x ∈ O, ∃ j ∈ K,
      (∀ g ∈ horoball j ∩ Metric.ball (1 : G) (((N + n) + 1 : ℕ) : ℝ),
        ∃ h ∈ Metric.ball (1 : G) ε, Metric.infDist ((h * g) • x) (frontier O) < δ₀) ∧
      ε ≤ Metric.infDist x (frontier O) := by
    intro n
    have hball_n : ∀ j ∈ K, (horoball j ∩ Metric.ball (1 : G) ((N + n : ℕ) : ℝ)).Nonempty := by
      intro j hj
      obtain ⟨g, hgH, hgb⟩ := hNball j hj
      exact ⟨g, hgH, Metric.ball_subset_ball (by exact_mod_cast Nat.le_add_right N n) hgb⟩
    exact h (N + n) hball_n
  choose x hxO j hjK hgood hxsep using hstep
  -- Extract a subsequence along which both x_n → x₀ and j_n → j₀.
  obtain ⟨x₀, -, φ₁, hφ₁, hlim_x₁⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ (X := X)) (x := x) (fun _ ↦ mem_univ _)
  obtain ⟨j₀, hj₀K, φ₂, hφ₂, hlim_j⟩ :=
    hK.tendsto_subseq (x := fun k ↦ j (φ₁ k)) (fun k ↦ hjK (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hlim_x : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 x₀) := hlim_x₁.comp hφ₂.tendsto_atTop
  -- Show ε ≤ infDist x₀ (frontier O), hence x₀ ∈ O.
  have hx₀_sep : ε ≤ Metric.infDist x₀ (frontier O) := by
    have hlim_d : Tendsto (fun k ↦ Metric.infDist (x (φ k)) (frontier O)) atTop
        (𝓝 (Metric.infDist x₀ (frontier O))) :=
      ((Metric.continuous_infDist_pt (frontier O)).tendsto x₀).comp hlim_x
    exact ge_of_tendsto hlim_d (Eventually.of_forall fun k ↦ hxsep (φ k))
  have hx₀O : x₀ ∈ O :=
    mem_of_tendsto_of_infDist_frontier_pos hOopen (fun k ↦ hxO (φ k)) hlim_x (hε.trans_le hx₀_sep)
  -- By assumption hinf, pick g ∈ horoball j₀ with d₀ ≤ infDist (g • x₀) (frontier O).
  obtain ⟨g, hgH₀, hgd₀⟩ := hinf x₀ hx₀O j₀ hj₀K
  -- For large k, g ∈ horoball (j (φ k)) ∩ ball 1 (N + φ k + 1).
  have hev_H : ∀ᶠ k in atTop, g ∈ horoball (j (φ k)) :=
    eventually_mem_horoball_of_tendsto hlim_j hgH₀
  obtain ⟨R, hR⟩ := exists_nat_gt (dist g (1 : G))
  have hev_R : ∀ᶠ k in atTop, R ≤ φ k := Filter.tendsto_atTop.mp hφ.tendsto_atTop R
  have hev_le : ∀ᶠ k in atTop, Metric.infDist (g • x (φ k)) (frontier O) < d₀ / 2 := by
    filter_upwards [hev_H, hev_R] with k hkH hkR
    have hgball : g ∈ Metric.ball (1 : G) (((N + φ k) + 1 : ℕ) : ℝ) := by
      rw [Metric.mem_ball]
      have h1 : (R : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hkR
      push_cast
      linarith
    obtain ⟨h, hhball, hdist_hg⟩ := hgood (φ k) g ⟨hkH, hgball⟩
    have hhinv : h⁻¹ ∈ Metric.closedBall (1 : G) 1 := by
      rw [Metric.mem_closedBall, dist_inv_one hd]
      have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
      exact (Metric.mem_ball.mp hhball).le.trans hε1.le
    have hstep_d := hcont_ball h⁻¹ hhinv ((h * g) • x (φ k)) hdist_hg
    simpa only [← mul_smul, inv_mul_cancel_left] using hstep_d
  have hlim_g : Tendsto (fun k ↦ Metric.infDist (g • x (φ k)) (frontier O)) atTop
      (𝓝 (Metric.infDist (g • x₀) (frontier O))) :=
    ((Metric.continuous_infDist_pt (frontier O)).comp (continuous_const_smul g)).tendsto x₀
      |>.comp hlim_x
  have hle_half : Metric.infDist (g • x₀) (frontier O) ≤ d₀ / 2 :=
    le_of_tendsto hlim_g (hev_le.mono fun _ h ↦ h.le)
  linarith

/-- **Robinson Crusoe Theorem (metric form, Theorem 3.1 / Theorem 1.2)**:
Let $(X, T, G)$ be a topological dynamical system where $G$ is a non-compact group with a proper
right-invariant metric, and let $O \subsetneq X$ be an open, non-closed, $G$-invariant subset.
Then for every $\eta > 0$, there exist $j \in \partial G$ and $x \in O$ such that
$\mathrm{infDist}(g \cdot x, \partial O) < \eta$ for all $g \in H_j$. -/
theorem robinson_crusoe_dist
    (hd : IsRightInvariantDist (dist : G → G → ℝ)) (hnc : ¬ CompactSpace G)
    {O : Set X} (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) (hOinv : ∀ g : G, g • O = O)
    {η : ℝ} (hη : 0 < η) :
    ∃ j ∈ groupHoroboundary G, ∃ x ∈ O,
      ∀ g ∈ horoball j, Metric.infDist (g • x) (frontier O) < η := by
  have hFne : (frontier O).Nonempty := frontier_nonempty_of_isOpen_not_isClosed hOopen hOnotcl
  have hFinv : ∀ g : G, g • frontier O = frontier O := frontier_invariant_of_invariant hOinv
  by_cases hemp : ∃ j ∈ groupHoroboundary G, horoball j = ∅
  · rcases hemp with ⟨j, hjG, hjemp⟩
    obtain ⟨x, hxO, -⟩ := exists_mem_open_infDist_frontier_lt hOopen hOnotcl hη
    exact ⟨j, hjG, x, hxO, fun g hg ↦ by rw [hjemp] at hg; exact hg.elim⟩
  push Not at hemp
  have hKne : ∀ j ∈ groupHoroboundary G, (horoball j).Nonempty := hemp
  by_contra hno
  push Not at hno
  have hinf : ∀ x ∈ O, ∀ j ∈ groupHoroboundary G,
      ∃ g ∈ horoball j, η ≤ Metric.infDist (g • x) (frontier O) := by
    intro x hxO j hjG
    exact hno j hjG x hxO
  obtain ⟨δ₀, hδ₀, hfin_bound⟩ :=
    exists_finitary_bound_for_compact_horoboundary hd hOopen hOnotcl hOinv
      isCompact_groupHoroboundary hKne hη hinf
  let ε : ℝ := min η (min δ₀ 1) / 2
  have hε : 0 < ε := by
    have : 0 < min η (min δ₀ 1) := lt_min hη (lt_min hδ₀ one_pos)
    positivity
  have hε_lt_min : ε < min δ₀ 1 := by
    have h1 : min η (min δ₀ 1) ≤ min δ₀ 1 := min_le_right _ _
    have h2 : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    change min η (min δ₀ 1) / 2 < min δ₀ 1
    linarith
  have hε_lt_η : ε < η := by
    have h1 : min η (min δ₀ 1) ≤ η := min_le_left _ _
    change min η (min δ₀ 1) / 2 < η
    linarith
  have hε_lt_δ₀ : ε < δ₀ := hε_lt_min.trans_le (min_le_left _ _)
  obtain ⟨M, _, hMprop⟩ := hfin_bound ε hε hε_lt_min
  obtain ⟨n₀, hn₀⟩ :=
    exists_horoball_closure_inter_closedBall_mul_subset_one hd (M := ((M + 1 : ℕ) : ℝ)) hε
  obtain ⟨δ, hδ, hδcont⟩ :=
    exists_delta_infDist_compact (isCompact_closedBall (1 : G) (n₀ : ℝ)) hFne hFinv hε
  obtain ⟨x, hxO, hxδ⟩ := exists_mem_open_infDist_frontier_lt hOopen hOnotcl hδ
  have hall : ∀ g : G, Metric.infDist (g • x) (frontier O) < ε := by
    by_contra hnotall
    push Not at hnotall
    obtain ⟨g₁, hg₁⟩ := hnotall
    let B : Set G := {g : G | ε ≤ Metric.infDist (g • x) (frontier O)}
    have hB_closed : IsClosed B :=
      isClosed_le continuous_const
        ((Metric.continuous_infDist_pt (frontier O)).comp
          (continuous_smul.comp (continuous_id.prodMk continuous_const)))
    let K_B : Set G := B ∩ Metric.closedBall (1 : G) (dist g₁ (1 : G))
    have hKB_comp : IsCompact K_B :=
      (isCompact_closedBall (1 : G) (dist g₁ (1 : G))).inter_left hB_closed
    have hKB_ne : K_B.Nonempty := ⟨g₁, hg₁, Metric.mem_closedBall.mpr le_rfl⟩
    obtain ⟨g_star, hg_star_mem, hg_star_min⟩ :=
      hKB_comp.exists_isMinOn hKB_ne
        (continuous_id.dist (continuous_const (y := (1 : G)))).continuousOn
    have hmin_all : ∀ g : G, dist g (1 : G) < dist g_star (1 : G) →
        Metric.infDist (g • x) (frontier O) < ε := by
      intro g hlt
      by_contra hge
      push Not at hge
      have hg_in_KB : g ∈ K_B := by
        refine ⟨hge, ?_⟩
        rw [Metric.mem_closedBall]
        exact hlt.le.trans (Metric.mem_closedBall.mp hg_star_mem.2)
      have hle_min : dist g_star (1 : G) ≤ dist g (1 : G) := hg_star_min hg_in_KB
      linarith
    have hgt_n₀ : (n₀ : ℝ) < dist g_star (1 : G) := by
      by_contra hle
      push Not at hle
      have hlt_ε := hδcont g_star (Metric.mem_closedBall.mpr hle) x hxδ
      exact not_lt_of_ge hg_star_mem.1 hlt_ε
    obtain ⟨j, hjG, hsub⟩ := hn₀ g_star hgt_n₀.le
    have hgxO : g_star • x ∈ O := by rw [← hOinv g_star]; exact ⟨x, hxO, rfl⟩
    have hlt_gstar : Metric.infDist (g_star • x) (frontier O) < ε := by
      refine hMprop (g_star • x) hgxO j hjG fun h hh ↦ ?_
      have hh_cl : h ∈ closure (horoball j) ∩ Metric.closedBall (1 : G) ((M + 1 : ℕ) : ℝ) :=
        ⟨subset_closure hh.1, Metric.ball_subset_closedBall hh.2⟩
      have hhg_mem :
          h * g_star ∈ Metric.ball (1 : G) ε * Metric.ball (1 : G) (dist g_star (1 : G)) :=
        hsub ⟨h, hh_cl, rfl⟩
      rw [mem_ball_one_mul_iff hd] at hhg_mem
      rcases hhg_mem with ⟨u, hu_ball, hdist_u⟩
      let hε_elem : G := u * (h * g_star)⁻¹
      have hhε_ball : hε_elem ∈ Metric.ball (1 : G) ε := by
        rw [Metric.mem_ball]
        calc
          dist (u * (h * g_star)⁻¹) (1 : G)
              = dist (u * (h * g_star)⁻¹ * (h * g_star)) (1 * (h * g_star)) :=
            (hd _ _ _).symm
          _ = dist u (h * g_star) := by rw [inv_mul_cancel_right, one_mul]
          _ = dist (h * g_star) u := dist_comm _ _
          _ < ε := hdist_u
      refine ⟨hε_elem, hhε_ball, ?_⟩
      have hmul_eq : (hε_elem * h) • (g_star • x) = u • x := by
        rw [← mul_smul, mul_assoc, show hε_elem * (h * g_star) = u from inv_mul_cancel_right u _]
      rw [hmul_eq]
      exact (hmin_all u (Metric.mem_ball.mp hu_ball)).trans hε_lt_δ₀
    exact not_lt_of_ge hg_star_mem.1 hlt_gstar
  obtain ⟨j₀, hj₀G⟩ := nonempty_groupHoroboundary_of_not_compactSpace hnc
  obtain ⟨g, -, hge⟩ := hinf x hxO j₀ hj₀G
  linarith [hall g]

/-- **Theorem 3.1 / Theorem 1.2 (`theo:SchwartzmannVersionAbstraite`, Robinson Crusoe theorem)**:
Let $(X, T, G)$ be a topological dynamical system where $G$ is a non-compact group with a proper
right-invariant metric. Let $O \subsetneq X$ be an open, not closed, and $G$-invariant subset.
Then for any neighborhood $U$ of $\partial O$, there exists $j \in \partial G$ whose horoball
$H = \{j < 0\}$ satisfies $O \cap \bigcap_{g \in H} (g \cdot -)^{-1}(U) \neq \emptyset$. -/
theorem robinson_crusoe
    (hd : IsRightInvariantDist (dist : G → G → ℝ)) (hnc : ¬ CompactSpace G)
    {O U : Set X} (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) (hOinv : ∀ g : G, g • O = O)
    (hU : U ∈ 𝓝ˢ (frontier O)) :
    ∃ j ∈ groupHoroboundary G, (O ∩ ⋂ g ∈ horoball j, (fun x : X ↦ g • x) ⁻¹' U).Nonempty := by
  have hFne : (frontier O).Nonempty := frontier_nonempty_of_isOpen_not_isClosed hOopen hOnotcl
  obtain ⟨η, hη, hηsub⟩ :=
    exists_pos_infDist_lt_subset_of_mem_nhdsSet hFne isClosed_frontier hU
  obtain ⟨j, hjG, x, hxO, hxj⟩ := robinson_crusoe_dist hd hnc hOopen hOnotcl hOinv hη
  refine ⟨j, hjG, x, hxO, ?_⟩
  simp only [mem_iInter, mem_preimage]
  exact fun g hg ↦ hηsub (g • x) (hxj g hg)

end RobinsonCrusoe

/-! ### Pointwise Semigroup Repulsion and Directed Robinson Crusoe Theorem -/

section PointwiseRepulsedDefs

/-- **Definition (Section 3)**: An open $G$-invariant subset $O \subseteq X$ is **pointwise
$S$-repulsed by its border** if there exists $\delta > 0$ such that for every finite subset
$F \subseteq O$, only finitely many $g \in \langle S \rangle_+$ satisfy
$\inf_{x \in F} d(g \cdot x, \partial O) \le \delta$, equivalently
`{g ∈ Submonoid.closure S | ∃ x ∈ F, infDist (g • x) (frontier O) ≤ δ}` is finite. -/
def IsPointwiseRepulsed (G : Type*) [Monoid G] {X : Type*} [MetricSpace X] [SMul G X]
    (S : Set G) (O : Set X) : Prop :=
  ∃ δ > 0, ∀ F : Finset X, (F : Set X) ⊆ O →
    {g : G | g ∈ Submonoid.closure S ∧ ∃ x ∈ F, Metric.infDist (g • x) (frontier O) ≤ δ}.Finite

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsPointwiseRepulsed`. -/
lemma isPointwiseRepulsed_def (G : Type*) [Monoid G] {X : Type*} [MetricSpace X] [SMul G X]
    (S : Set G) (O : Set X) :
    IsPointwiseRepulsed G S O =
      (∃ δ > 0, ∀ F : Finset X, (F : Set X) ⊆ O →
        {g : G | g ∈ Submonoid.closure S ∧
          ∃ x ∈ F, Metric.infDist (g • x) (frontier O) ≤ δ}.Finite) := rfl

@[simp, grind =]
theorem isPointwiseRepulsed_iff {G : Type*} [Monoid G] {X : Type*} [MetricSpace X] [SMul G X]
    {S : Set G} {O : Set X} :
    IsPointwiseRepulsed G S O ↔
      ∃ δ > 0, ∀ F : Finset X, (F : Set X) ⊆ O →
        {g : G | g ∈ Submonoid.closure S ∧
          ∃ x ∈ F, Metric.infDist (g • x) (frontier O) ≤ δ}.Finite := Iff.rfl

/-- **Pigeonhole characterization of non-repulsion**: $O$ is not pointwise $S$-repulsed by
$\partial O$ if and only if for every $\delta > 0$ there exists a single point $x \in O$ such that
$\{g \in \langle S \rangle_+ \mid \mathrm{infDist}(g \cdot x, \partial O) < \delta\}$ is
infinite. -/
theorem not_isPointwiseRepulsed_iff_exists_infinite_visits {G : Type*} [Monoid G]
    {X : Type*} [MetricSpace X] [SMul G X] {S : Set G} {O : Set X} :
    ¬ IsPointwiseRepulsed G S O ↔
      ∀ δ > 0, ∃ x ∈ O,
        {g : G | g ∈ Submonoid.closure S ∧ Metric.infDist (g • x) (frontier O) < δ}.Infinite := by
  rw [isPointwiseRepulsed_iff]
  push Not
  constructor
  · intro h δ hδ
    obtain ⟨F, hFO, hinf⟩ := h (δ / 2) (half_pos hδ)
    have hcover : {g : G | g ∈ Submonoid.closure S ∧
        ∃ x ∈ F, Metric.infDist (g • x) (frontier O) ≤ δ / 2} ⊆
        ⋃ x ∈ (F : Set X),
          {g : G | g ∈ Submonoid.closure S ∧ Metric.infDist (g • x) (frontier O) < δ} := by
      rintro g ⟨hgS, x, hxF, hle⟩
      exact mem_biUnion (Finset.mem_coe.mpr hxF) ⟨hgS, hle.trans_lt (by linarith)⟩
    have hex : ∃ x ∈ F,
        {g : G | g ∈ Submonoid.closure S ∧ Metric.infDist (g • x) (frontier O) < δ}.Infinite := by
      by_contra hall
      push Not at hall
      exact hinf ((F.finite_toSet.biUnion fun x hx ↦ hall x hx).subset hcover)
    obtain ⟨x, hxF, hxinf⟩ := hex
    exact ⟨x, hFO hxF, hxinf⟩
  · intro h δ hδ
    obtain ⟨x, hxO, hxinf⟩ := h δ hδ
    refine ⟨{x}, by simpa using hxO, ?_⟩
    have hsub : {g : G | g ∈ Submonoid.closure S ∧ Metric.infDist (g • x) (frontier O) < δ} ⊆
        {g : G | g ∈ Submonoid.closure S ∧
          ∃ y ∈ ({x} : Finset X), Metric.infDist (g • y) (frontier O) ≤ δ} := by
      rintro g ⟨hgS, hlt⟩
      exact ⟨hgS, x, Finset.mem_singleton_self x, hlt.le⟩
    exact hxinf.mono hsub

end PointwiseRepulsedDefs

section DirectedRobinsonCrusoe

variable {G X : Type*} [Group G] [MetricSpace G] [ProperSpace G]
  [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Directed Robinson Crusoe Theorem (metric form, Theorem 3.4)**:
Let $G_0 \subseteq G$ be unbounded with unbounded complement $G \setminus G_0$, let
$O \subsetneq X$ be open, not closed, and $G$-invariant, and suppose $O$ is not pointwise
$\tilde{S}$-repulsed by $\partial O$ for some finite subset
$\tilde{S} \subseteq \bigcap_{j \in \partial G_0} H_j$. Then for every $\eta > 0$ there exist
$j \in \partial(G \setminus G_0^{-1})$ and $x \in O$ such that
$\mathrm{infDist}(g \cdot x, \partial O) < \eta$ for all $g \in H_j$. -/
theorem directed_robinson_crusoe_dist
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {G₀ : Set G} (hG₀ : ¬ Bornology.IsBounded G₀)
    (hG₀c : ¬ Bornology.IsBounded (G₀ᶜ : Set G))
    {O : Set X} (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) (hOinv : ∀ g : G, g • O = O)
    {Stilde : Finset G} (hStilde : ∀ s ∈ Stilde, ∀ j ∈ subsetHoroboundary G₀, s ∈ horoball j)
    (hnotrep : ¬ IsPointwiseRepulsed G (Stilde : Set G) O)
    {η : ℝ} (hη : 0 < η) :
    ∃ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ, ∃ x ∈ O,
      ∀ g ∈ horoball j, Metric.infDist (g • x) (frontier O) < η := by
  classical
  have hFne : (frontier O).Nonempty := frontier_nonempty_of_isOpen_not_isClosed hOopen hOnotcl
  have hFinv : ∀ g : G, g • frontier O = frontier O := frontier_invariant_of_invariant hOinv
  let A : Set G := G₀ᶜ
  have hAinv : A⁻¹ = (G₀⁻¹)ᶜ := by
    ext g; simp [A]
  have hAc_unb : ¬ Bornology.IsBounded (G₀⁻¹)ᶜ := by
    rw [← hAinv, not_isBounded_inv_iff hd]; exact hG₀c
  by_cases hemp : ∃ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ, horoball j = ∅
  · rcases hemp with ⟨j, hj, hjemp⟩
    obtain ⟨x, hxO, -⟩ := exists_mem_open_infDist_frontier_lt hOopen hOnotcl hη
    exact ⟨j, hj, x, hxO, fun g hg ↦ by rw [hjemp] at hg; exact hg.elim⟩
  push Not at hemp
  have hKne : ∀ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ, (horoball j).Nonempty := hemp
  have hStilde_ne : Stilde.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨x, -, hinf⟩ := not_isPointwiseRepulsed_iff_exists_infinite_visits.mp hnotrep 1 one_pos
    have hsub : {g : G | g ∈ Submonoid.closure (Stilde : Set G) ∧
        Metric.infDist (g • x) (frontier O) < 1} ⊆ {(1 : G)} := by
      rintro g ⟨hg, -⟩
      rw [hempty, Finset.coe_empty, Submonoid.closure_empty] at hg
      exact hg
    exact hinf ((Set.finite_singleton (1 : G)).subset hsub)
  by_contra hno
  push Not at hno
  have hinf : ∀ x ∈ O, ∀ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ,
      ∃ g ∈ horoball j, η ≤ Metric.infDist (g • x) (frontier O) :=
    fun x hxO j hj ↦ hno j hj x hxO
  obtain ⟨δ₀, hδ₀, hfin_bound⟩ :=
    exists_finitary_bound_for_compact_horoboundary hd hOopen hOnotcl hOinv
      (isCompact_subsetHoroboundary (G₀⁻¹)ᶜ) hKne hη hinf
  let ε : ℝ := min η (min δ₀ 1) / 2
  have hε : 0 < ε := by
    have : 0 < min η (min δ₀ 1) := lt_min hη (lt_min hδ₀ one_pos)
    positivity
  have hε_lt_min : ε < min δ₀ 1 := by
    have h1 : min η (min δ₀ 1) ≤ min δ₀ 1 := min_le_right _ _
    have h2 : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    change min η (min δ₀ 1) / 2 < min δ₀ 1
    linarith
  have hε_lt_η : ε < η := by
    have h1 : min η (min δ₀ 1) ≤ η := min_le_left _ _
    change min η (min δ₀ 1) / 2 < η
    linarith
  have hε_lt_δ₀ : ε < δ₀ := hε_lt_min.trans_le (min_le_left _ _)
  obtain ⟨M, -, hMprop⟩ := hfin_bound ε hε hε_lt_min
  obtain ⟨n₀, hn₀⟩ :=
    exists_horoball_closure_inter_closedBall_mul_subset hd A (M := ((M + 1 : ℕ) : ℝ)) hε
  let S : Finset G := Stilde.image Inv.inv
  have hS_ne : S.Nonempty := hStilde_ne.image _
  have hG₀_comp : IsCompact (subsetHoroboundary G₀) := isCompact_subsetHoroboundary G₀
  have hG₀_ne : (subsetHoroboundary G₀).Nonempty := nonempty_subsetHoroboundary_of_not_isBounded hG₀
  have hex_eta_s : ∀ s ∈ S, ∃ ηs > 0, ∀ j ∈ subsetHoroboundary G₀, j.1 s⁻¹ < -ηs := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j_max, hj_max_mem, hj_max⟩ :=
      hG₀_comp.exists_isMaxOn hG₀_ne (continuous_eval_horofunction t).continuousOn
    have hneg : j_max.1 t < 0 := hStilde t ht j_max hj_max_mem
    refine ⟨-j_max.1 t / 2, by linarith, fun j hj ↦ ?_⟩
    rw [inv_inv]
    have hle : j.1 t ≤ j_max.1 t := hj_max hj
    linarith
  choose ηs hηs_pos hηs_bound using hex_eta_s
  let ηImg : Finset ℝ := S.attach.image fun s ↦ ηs s.1 s.2
  have hηImg_ne : ηImg.Nonempty := by simpa [ηImg] using hS_ne
  let η_step : ℝ := ηImg.min' hηImg_ne
  have hη_step_pos : 0 < η_step := by
    have hmem : η_step ∈ ηImg := Finset.min'_mem ηImg hηImg_ne
    rcases Finset.mem_image.mp hmem with ⟨s, -, hs_eq⟩
    rw [← hs_eq]
    exact hηs_pos s.1 s.2
  have hη_step_bound : ∀ s ∈ S, ∀ j ∈ subsetHoroboundary G₀, j.1 s⁻¹ < -η_step := by
    intro s hs j hj
    have hle : η_step ≤ ηs s hs :=
      Finset.min'_le ηImg (ηs s hs) (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    linarith [hηs_bound s hs j hj]
  have hex_n1_s : ∀ s ∈ S, ∃ n₁ : ℕ,
      (∀ r : ℝ, (n₁ : ℝ) ≤ r →
        (· * s) '' (G₀ ∩ Metric.ball (1 : G) (r + η_step)) ⊆ Metric.ball (1 : G) r) ∧
      Metric.closedBall s (n₀ : ℝ) ⊆ Metric.ball (1 : G) (n₁ : ℝ) := by
    intro s hs
    obtain ⟨m₁, hm₁⟩ := exists_subset_inter_ball_mul_subset_ball hd (hη_step_bound s hs)
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((n₀ : ℝ) + dist s (1 : G))
    refine ⟨max m₁ m₂, fun r hr ↦ hm₁ r ((Nat.cast_le.mpr (le_max_left m₁ m₂)).trans hr),
      fun z hz ↦ ?_⟩
    rw [Metric.mem_ball]
    have hz' : dist z s ≤ (n₀ : ℝ) := Metric.mem_closedBall.mp hz
    have htri : dist z (1 : G) ≤ dist z s + dist s (1 : G) := dist_triangle _ _ _
    have hmax : (m₂ : ℝ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_right m₁ m₂
    linarith
  choose n1s hn1s_lem hn1s_ball using hex_n1_s
  let n1Img : Finset ℕ := S.attach.image fun s ↦ n1s s.1 s.2
  have hn1Img_ne : n1Img.Nonempty := by simpa [n1Img] using hS_ne
  let n₁ : ℕ := n1Img.max' hn1Img_ne
  have hn1_lem : ∀ s ∈ S, ∀ r : ℝ, (n₁ : ℝ) ≤ r →
      (· * s) '' (G₀ ∩ Metric.ball (1 : G) (r + η_step)) ⊆ Metric.ball (1 : G) r := by
    intro s hs r hr
    have hle : (n1s s hs : ℝ) ≤ (n₁ : ℝ) := by
      exact_mod_cast Finset.le_max' n1Img (n1s s hs)
        (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    exact hn1s_lem s hs r (hle.trans hr)
  have hn1_ball : ∀ s ∈ S, Metric.closedBall s (n₀ : ℝ) ⊆ Metric.ball (1 : G) (n₁ : ℝ) := by
    intro s hs
    have hle : (n1s s hs : ℝ) ≤ (n₁ : ℝ) := by
      exact_mod_cast Finset.le_max' n1Img (n1s s hs)
        (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    exact (hn1s_ball s hs).trans (Metric.ball_subset_ball hle)
  obtain ⟨δ, hδ, hδcont⟩ :=
    exists_delta_infDist_compact (isCompact_closedBall (1 : G) (n₁ : ℝ)) hFne hFinv hε
  have hstep_ball : ∀ x ∈ O, ∀ R : ℝ, (n₁ : ℝ) ≤ R → ∀ g₀ : G,
      Metric.ball g₀ R ⊆ {g : G | Metric.infDist (g • x) (frontier O) < ε} →
      ∀ s ∈ S, Metric.ball (s * g₀) (R + η_step) ⊆
        {g : G | Metric.infDist (g • x) (frontier O) < ε} := by
    intro x hxO R hR g₀ hball s hs
    let C : Set G := {g : G | Metric.infDist (g • x) (frontier O) < ε}
    have hC_open : IsOpen C :=
      isOpen_lt ((Metric.continuous_infDist_pt (frontier O)).comp
        (continuous_smul.comp (continuous_id.prodMk continuous_const))) continuous_const
    have hP : ∀ g : G, (∃ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ,
        (· * g) '' (horoball j ∩ Metric.ball (1 : G) ((M + 1 : ℕ) : ℝ)) ⊆
          Metric.ball (1 : G) ε * C) → g ∈ C := by
      rintro g ⟨j, hj, hsub⟩
      have hgxO : g • x ∈ O := by rw [← hOinv g]; exact ⟨x, hxO, rfl⟩
      refine hMprop (g • x) hgxO j hj fun h hh ↦ ?_
      have hhg : h * g ∈ Metric.ball (1 : G) ε * C := hsub ⟨h, hh, rfl⟩
      rw [mem_ball_one_mul_iff hd] at hhg
      rcases hhg with ⟨u, huC, hdist_u⟩
      let hε_elem : G := u * (h * g)⁻¹
      have hhε_ball : hε_elem ∈ Metric.ball (1 : G) ε := by
        rw [Metric.mem_ball]
        calc
          dist (u * (h * g)⁻¹) (1 : G) = dist (u * (h * g)⁻¹ * (h * g)) (1 * (h * g)) :=
            (hd _ _ _).symm
          _ = dist u (h * g) := by rw [inv_mul_cancel_right, one_mul]
          _ = dist (h * g) u := dist_comm _ _
          _ < ε := hdist_u
      refine ⟨hε_elem, hhε_ball, ?_⟩
      have hmul_eq : (hε_elem * h) • (g • x) = u • x := by
        rw [← mul_smul, mul_assoc, show hε_elem * (h * g) = u from inv_mul_cancel_right u _]
      rw [hmul_eq]
      exact huC.trans hε_lt_δ₀
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨h₁, hh₁_ball, hh₁_notC⟩ := hnot
    let K_bad : Set G := Cᶜ ∩ Metric.closedBall (s * g₀) (dist h₁ (s * g₀))
    have hKbad_comp : IsCompact K_bad :=
      (isCompact_closedBall (s * g₀) (dist h₁ (s * g₀))).inter_left hC_open.isClosed_compl
    have hKbad_ne : K_bad.Nonempty := ⟨h₁, hh₁_notC, Metric.mem_closedBall.mpr le_rfl⟩
    obtain ⟨h_star, hh_star_mem, hh_star_min⟩ :=
      hKbad_comp.exists_isMinOn hKbad_ne
        (continuous_id.dist (continuous_const (y := s * g₀))).continuousOn
    have hball_sub_C : Metric.ball (s * g₀) (dist h_star (s * g₀)) ⊆ C := by
      intro z hz
      by_contra hznotC
      have hz_in : z ∈ K_bad :=
        ⟨hznotC, Metric.mem_closedBall.mpr
          ((Metric.mem_ball.mp hz).le.trans (Metric.mem_closedBall.mp hh_star_mem.2))⟩
      have hle_min : dist h_star (s * g₀) ≤ dist z (s * g₀) := hh_star_min hz_in
      linarith [Metric.mem_ball.mp hz]
    have hdist_lt_Reta : dist h_star (s * g₀) < R + η_step :=
      (Metric.mem_closedBall.mp hh_star_mem.2).trans_lt (Metric.mem_ball.mp hh₁_ball)
    have hcb_sub_C : Metric.closedBall (s * g₀) (n₀ : ℝ) ⊆ C := by
      intro z hz
      apply hball
      rw [mem_ball_iff_mul_inv hd]
      have hz' : z * g₀⁻¹ ∈ Metric.closedBall s (n₀ : ℝ) := by
        rw [Metric.mem_closedBall] at hz ⊢
        have heq : dist (z * g₀⁻¹) s = dist z (s * g₀) := by
          simpa only [mul_inv_cancel_right] using hd z (s * g₀) g₀⁻¹
        rwa [heq]
      exact Metric.ball_subset_ball hR (hn1_ball s hs hz')
    have hgt_n₀ : (n₀ : ℝ) < dist h_star (s * g₀) := by
      by_contra hle
      push Not at hle
      exact hh_star_mem.1 (hcb_sub_C (Metric.mem_closedBall.mpr hle))
    by_cases hA_mem : h_star * (s * g₀)⁻¹ ∈ A
    · have hh_star_in : h_star ∈ (· * (s * g₀)) '' A :=
        ⟨h_star * (s * g₀)⁻¹, hA_mem, inv_mul_cancel_right h_star (s * g₀)⟩
      obtain ⟨j, hjAinv, hsub⟩ := hn₀ (s * g₀) h_star hh_star_in hgt_n₀.le
      rw [hAinv] at hjAinv
      have hstar_in_C : h_star ∈ C := hP h_star ⟨j, hjAinv, by
        rintro _ ⟨h, hh, rfl⟩
        have h1 : h * h_star ∈
            Metric.ball (1 : G) ε * Metric.ball (s * g₀) (dist h_star (s * g₀)) :=
          hsub ⟨h, ⟨subset_closure hh.1, Metric.ball_subset_closedBall hh.2⟩, rfl⟩
        exact Set.mul_subset_mul_left hball_sub_C h1⟩
      exact hh_star_mem.1 hstar_in_C
    · have hG₀_mem : h_star * (s * g₀)⁻¹ ∈ G₀ := by
        simpa only [A, mem_compl_iff, not_not] using hA_mem
      have hball_mem : h_star * (s * g₀)⁻¹ ∈ Metric.ball (1 : G) (R + η_step) := by
        rw [← mem_ball_iff_mul_inv hd]
        exact hdist_lt_Reta
      have hprod_in : (h_star * (s * g₀)⁻¹) * s ∈ Metric.ball (1 : G) R :=
        hn1_lem s hs R hR ⟨h_star * (s * g₀)⁻¹, ⟨hG₀_mem, hball_mem⟩, rfl⟩
      have hmul_simp : (h_star * (s * g₀)⁻¹) * s = h_star * g₀⁻¹ := by group
      rw [hmul_simp, ← mem_ball_iff_mul_inv hd] at hprod_in
      exact hh_star_mem.1 (hball hprod_in)
  have hind : ∀ (w : List G), (∀ s ∈ w, s ∈ S) →
      ∀ x ∈ O, Metric.infDist x (frontier O) < δ →
      Metric.ball w.prod ((n₁ : ℝ) + (w.length : ℝ) * η_step) ⊆
        {g : G | Metric.infDist (g • x) (frontier O) < ε} := by
    intro w hw x hxO hxδ
    induction w with
    | nil =>
      simp only [List.prod_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      intro g hg
      exact hδcont g (Metric.ball_subset_closedBall hg) x hxδ
    | cons s ws ih =>
      have hs : s ∈ S := hw s List.mem_cons_self
      have hws : ∀ t ∈ ws, t ∈ S := fun t ht ↦ hw t (List.mem_cons_of_mem s ht)
      have hR_ge : (n₁ : ℝ) ≤ (n₁ : ℝ) + (ws.length : ℝ) * η_step := by
        have : 0 ≤ (ws.length : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_step_pos.le
        linarith
      have hstep :=
        hstep_ball x hxO ((n₁ : ℝ) + (ws.length : ℝ) * η_step) hR_ge ws.prod (ih hws) s hs
      have hrad : (n₁ : ℝ) + ((s :: ws).length : ℝ) * η_step =
          ((n₁ : ℝ) + (ws.length : ℝ) * η_step) + η_step := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [List.prod_cons, hrad]
      exact hstep
  obtain ⟨x, hxO, hinf_visits⟩ :=
    not_isPointwiseRepulsed_iff_exists_infinite_visits.mp hnotrep δ hδ
  have hall : ∀ h : G, Metric.infDist (h • x) (frontier O) < ε := by
    intro h
    obtain ⟨K_len, hK_len⟩ := exists_nat_gt ((dist h (1 : G) - (n₁ : ℝ)) / η_step)
    have hfin_short :
        {g : G | ∃ l : List G, (∀ t ∈ l, t ∈ Stilde) ∧ l.length ≤ K_len ∧ l.prod = g}.Finite := by
      have hlists_fin : {l : List G | (∀ t ∈ l, t ∈ Stilde) ∧ l.length ≤ K_len}.Finite := by
        have hsub : {l : List G | (∀ t ∈ l, t ∈ Stilde) ∧ l.length ≤ K_len} ⊆
            ⋃ m ∈ Finset.range (K_len + 1),
              (fun f : Fin m → Stilde ↦ List.ofFn fun i ↦ (f i).1) '' Set.univ := by
          rintro l ⟨hlS, hlen⟩
          refine mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)) ?_
          refine ⟨fun i ↦ ⟨l.get i, hlS _ (List.get_mem l i)⟩, mem_univ _, ?_⟩
          simp
        refine (Finset.finite_toSet _ |>.biUnion fun m _ ↦ ?_).subset hsub
        exact Set.finite_univ.image _
      exact (hlists_fin.image List.prod).subset
        (by rintro g ⟨l, hl1, hl2, rfl⟩; exact ⟨l, ⟨hl1, hl2⟩, rfl⟩)
    obtain ⟨g_tilde, ⟨hg_mem, hg_dist⟩, hg_long⟩ := (hinf_visits.sdiff hfin_short).nonempty
    have hex_word_gen : ∀ y : G, y ∈ Submonoid.closure (Stilde : Set G) →
        ∃ l : List G, (∀ t ∈ l, t ∈ Stilde) ∧ l.prod = y := by
      intro y hy
      induction hy using Submonoid.closure_induction with
      | mem t ht => exact ⟨[t], by simpa using ht, List.prod_singleton⟩
      | one => exact ⟨[], by simp, List.prod_nil⟩
      | mul a b _ _ iha ihb =>
        rcases iha with ⟨la, hla, rfl⟩
        rcases ihb with ⟨lb, hlb, rfl⟩
        exact ⟨la ++ lb, fun t ht ↦ (List.mem_append.mp ht).elim (hla t) (hlb t), List.prod_append⟩
    obtain ⟨l, hlS, hlprod⟩ := hex_word_gen g_tilde hg_mem
    have hlen_gt : K_len < l.length := by
      by_contra hle
      push Not at hle
      exact hg_long ⟨l, hlS, hle, hlprod⟩
    let w : List G := l.reverse.map Inv.inv
    have hwS : ∀ s ∈ w, s ∈ S := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      exact Finset.mem_image.mpr ⟨t, hlS t (List.mem_reverse.mp ht), rfl⟩
    have hw_prod_gen : ∀ ls : List G, (ls.reverse.map Inv.inv).prod = ls.prod⁻¹ := by
      intro ls
      induction ls with
      | nil => simp
      | cons a as ih =>
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
        rw [ih]
    have hw_prod : w.prod = g_tilde⁻¹ := by
      rw [← hlprod]; exact hw_prod_gen l
    have hw_len : w.length = l.length := by simp [w]
    have hyO : g_tilde • x ∈ O := by rw [← hOinv g_tilde]; exact ⟨x, hxO, rfl⟩
    have hball_y := hind w hwS (g_tilde • x) hyO hg_dist
    have hmem_ball : h * g_tilde⁻¹ ∈ Metric.ball w.prod ((n₁ : ℝ) + (w.length : ℝ) * η_step) := by
      rw [hw_prod, Metric.mem_ball]
      have hdist_eq : dist (h * g_tilde⁻¹) g_tilde⁻¹ = dist h (1 : G) := by
        simpa only [one_mul] using hd h 1 g_tilde⁻¹
      rw [hdist_eq, hw_len]
      have h1 : (K_len : ℝ) < (l.length : ℝ) := Nat.cast_lt.mpr hlen_gt
      have h2 : dist h (1 : G) - (n₁ : ℝ) < (K_len : ℝ) * η_step :=
        (div_lt_iff₀ hη_step_pos).mp hK_len
      nlinarith
    have hres : Metric.infDist ((h * g_tilde⁻¹) • (g_tilde • x)) (frontier O) < ε :=
      hball_y hmem_ball
    simpa only [← mul_smul, inv_mul_cancel_right] using hres
  obtain ⟨j₀, hj₀⟩ := nonempty_subsetHoroboundary_of_not_isBounded hAc_unb
  obtain ⟨g, -, hge⟩ := hinf x hxO j₀ hj₀
  linarith [hall g]

/-- **Theorem 3.4 (`thm:directed_RC`, Directed Robinson Crusoe theorem)**:
Let $(X, T, G)$ be a topological dynamical system where $G$ is a group with a proper
right-invariant metric, $G_0 \subseteq G$ is unbounded with unbounded complement $G \setminus G_0$,
$O \subsetneq X$ is open, not closed, and $G$-invariant, and $O$ is not pointwise
$\tilde{S}$-repulsed by $\partial O$ for a finite subset
$\tilde{S} \subseteq \bigcap_{j \in \partial G_0} H_j$. Then for any neighborhood $U$ of
$\partial O$, there exists $j \in \partial(G \setminus G_0^{-1})$ whose horoball $H_j$ satisfies
$O \cap \bigcap_{g \in H_j} (g \cdot -)^{-1}(U) \neq \emptyset$. -/
theorem directed_robinson_crusoe
    (hd : IsRightInvariantDist (dist : G → G → ℝ))
    {G₀ : Set G} (hG₀ : ¬ Bornology.IsBounded G₀)
    (hG₀c : ¬ Bornology.IsBounded (G₀ᶜ : Set G))
    {O U : Set X} (hOopen : IsOpen O) (hOnotcl : ¬ IsClosed O) (hOinv : ∀ g : G, g • O = O)
    {Stilde : Finset G} (hStilde : ∀ s ∈ Stilde, ∀ j ∈ subsetHoroboundary G₀, s ∈ horoball j)
    (hnotrep : ¬ IsPointwiseRepulsed G (Stilde : Set G) O)
    (hU : U ∈ 𝓝ˢ (frontier O)) :
    ∃ j ∈ subsetHoroboundary (G₀⁻¹)ᶜ,
      (O ∩ ⋂ g ∈ horoball j, (fun x : X ↦ g • x) ⁻¹' U).Nonempty := by
  have hFne : (frontier O).Nonempty := frontier_nonempty_of_isOpen_not_isClosed hOopen hOnotcl
  obtain ⟨η, hη, hηsub⟩ :=
    exists_pos_infDist_lt_subset_of_mem_nhdsSet hFne isClosed_frontier hU
  obtain ⟨j, hj, x, hxO, hxj⟩ :=
    directed_robinson_crusoe_dist hd hG₀ hG₀c hOopen hOnotcl hOinv hStilde hnotrep hη
  refine ⟨j, hj, x, hxO, ?_⟩
  simp only [mem_iInter, mem_preimage]
  exact fun g hg ↦ hηsub (g • x) (hxj g hg)

end DirectedRobinsonCrusoe

end Papers.arxiv_2210_00115
