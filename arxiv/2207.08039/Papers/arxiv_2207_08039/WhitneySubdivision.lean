module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2207_08039.Basic

import Mathlib.Analysis.Convex.PathConnected

/-!
# Generalized Whitney Subdivisions and Quasihyperbolic Integral Estimates

Formalization of the general Whitney subdivision framework in Section 4
of Shusen Ding, Dylan Helliwell, Gavin Pandya, and Arya Yae, *Further Study on Domains and
Quasihyperbolic Distances*, `arXiv:2207.08039v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.subdivisionDiam`,
  `Papers.arxiv_2207_08039.subdivisionBoundaryDist`,
  `Papers.arxiv_2207_08039.subdivisionBoundaryDist_le_boundaryDist`: diameter and boundary
  distance of subdivision pieces, and comparison with `Metric.boundaryDist`.
* `Papers.arxiv_2207_08039.IsValidSubdivision`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_le_sum_of_validSubdivision`: valid subdivisions
  and the chain estimate for `Metric.quasihyperbolicDist`.
* `Papers.arxiv_2207_08039.IsGeneralizedWhitneySubdivision`,
  `Papers.arxiv_2207_08039.HasSubdivisionChain`,
  `Papers.arxiv_2207_08039.SubdivisionLayer`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_le_of_mem_subdivisionLayer`,
  `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_rpow_le_of_whitney`:
  generalized Whitney subdivisions, distance layers, and pointwise and $L^s$-integral bounds.

## Source correspondence

* Section 4 ( of `domains.tex`):
  - Valid subdivision definition: `IsValidSubdivision`, `subdivisionDiam`,
    `subdivisionBoundaryDist`.
  - Chain estimate: `quasihyperbolicDist_le_sum_of_validSubdivision`.
  - Generalized Whitney subdivision and layers: `IsGeneralizedWhitneySubdivision`,
    `SubdivisionLayer`.
  - Layer-sum estimate: `quasihyperbolicDist_le_of_mem_subdivisionLayer`,
    `lintegral_quasihyperbolicDist_rpow_le_of_whitney`,
    `lintegral_quasihyperbolicDist_rpow_le_of_whitney_of_unique`.
  - The unit-cube triadic subdivision appears in
    `Papers.arxiv_2207_08039.UnitCubeWhitney`, and the measure-zero counterexample appears in
    `Papers.arxiv_2207_08039.WhitneyErrata`.

## Formalization Notes

* In `domains.tex` (, `arXiv:2207.08039v1`), the integral bound assumes
  $\bigcup_{j \ge 0} L_j$ covers $\Omega$ up to measure zero, where $L_j$ consists of sets
  $S \in \mathcal{S}$ reachable from $S_0$ by frontier-adjacent chains starting at $S_0$. However,
  the chain axiom of a valid subdivision connects points $z_0, z$ using *some* set containing
  $z_0$, not necessarily $S_0$. If $S_0$ has Lebesgue measure zero and lies inside the interior of
  another subdivision element (for example $S_0 = \{z_0\}$ added to the triadic subdivision of
  $(0, 1)^2$), all axioms of a generalized Whitney subdivision hold yet $L_j = \emptyset$ for
  $j \ge 1$, making the right-hand side $0$ while the left-hand side is strictly positive (proved
  explicitly in `Papers.arxiv_2207_08039.WhitneyErrata`). Adding $0 < \mathrm{volume}(S_0)$ (or
  uniqueness of $S_0$ at $z_0$) repairs the integral bound; the pointwise bound holds
  unconditionally.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Subdivision Parameters and Frontier Crossing -/

section SubdivisionParameters

variable {E : Type*}

/-- Diameter of a subdivision piece `S`. -/
noncomputable def subdivisionDiam [PseudoMetricSpace E] (S : Set E) : ℝ :=
  Metric.diam S

/-- Definitional unfolding of `subdivisionDiam`. -/
theorem subdivisionDiam_def [PseudoMetricSpace E] (S : Set E) :
    subdivisionDiam S = Metric.diam S :=
  rfl

/-- Nonnegativity of `subdivisionDiam`. -/
theorem subdivisionDiam_nonneg [PseudoMetricSpace E] (S : Set E) :
    0 ≤ subdivisionDiam S :=
  Metric.diam_nonneg

/-- Distance between a subdivision piece `S` and the topological frontier `frontier Ω`. -/
noncomputable def subdivisionBoundaryDist [PseudoMetricSpace E] (Ω S : Set E) : ℝ :=
  sInf ((fun p : E × E ↦ dist p.1 p.2) '' (S ×ˢ frontier Ω))

/-- Definitional unfolding of `subdivisionBoundaryDist`. -/
theorem subdivisionBoundaryDist_def [PseudoMetricSpace E] (Ω S : Set E) :
    subdivisionBoundaryDist Ω S = sInf ((fun p : E × E ↦ dist p.1 p.2) '' (S ×ˢ frontier Ω)) :=
  rfl

/-- Nonnegativity of `subdivisionBoundaryDist`. -/
theorem subdivisionBoundaryDist_nonneg [PseudoMetricSpace E] (Ω S : Set E) :
    0 ≤ subdivisionBoundaryDist Ω S :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg

/-- Pointwise upper bound on `subdivisionBoundaryDist` from any pair `(x, y) ∈ S × frontier Ω`. -/
theorem subdivisionBoundaryDist_le_dist [PseudoMetricSpace E] {Ω S : Set E} {x y : E}
    (hx : x ∈ S) (hy : y ∈ frontier Ω) :
    subdivisionBoundaryDist Ω S ≤ dist x y :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Lower bound on `subdivisionBoundaryDist` when `S` and `frontier Ω` are nonempty. -/
theorem le_subdivisionBoundaryDist [PseudoMetricSpace E] {Ω S : Set E} {c : ℝ}
    (hS : S.Nonempty) (hF : (frontier Ω).Nonempty) (hc : ∀ x ∈ S, ∀ y ∈ frontier Ω, c ≤ dist x y) :
    c ≤ subdivisionBoundaryDist Ω S :=
  le_csInf ((hS.prod hF).image _) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hc p.1 hp.1 p.2 hp.2

/-- The line segment from a point `z` in an open set `Ω` to a point `w ∈ Ωᶜ` meets `frontier Ω`
at some parameter `t₀ ∈ [0, 1]`, with distance from `z` at most `dist z w`. -/
theorem exists_mem_frontier_segment [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) {z w : E} (hz : z ∈ Ω) (hw : w ∈ Ωᶜ) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • z + t • w ∈ frontier Ω ∧ dist z ((1 - t) • z + t • w) ≤ dist z w := by
  let γ : ℝ → E := fun t ↦ (1 - t) • z + t • w
  let T : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Ωᶜ
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hT_ne : T.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [γ] using hw⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hT_cl : IsClosed T := isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
  let t₀ : ℝ := sInf T
  have ht₀_mem : t₀ ∈ T := hT_cl.csInf_mem hT_ne hT_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
    have hz_compl := ht₀_mem.2
    rw [mem_preimage, ← h0] at hz_compl
    simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at hz_compl
    exact hz_compl hz
  have hseg_mem : ∀ t ∈ Ico (0 : ℝ) t₀, γ t ∈ Ω := fun t ht ↦ by
    by_contra hnot
    have ht_T : t ∈ T := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hnot⟩
    exact absurd (csInf_le hT_bdd ht_T) (not_le.mpr ht.2)
  have ht₀_cl : γ t₀ ∈ closure Ω := by
    have ht₀_in : t₀ ∈ closure (Ico (0 : ℝ) t₀) := by
      rw [closure_Ico ht₀_pos.ne]
      exact right_mem_Icc.mpr ht₀_pos.le
    exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hseg_mem t ht)
      (image_closure_subset_closure_image hγ_cont (mem_image_of_mem γ ht₀_in))
  refine ⟨t₀, ht₀_mem.1, ?_, ?_⟩
  · rw [hΩ_open.frontier_eq]
    exact ⟨ht₀_cl, ht₀_mem.2⟩
  · have hdiff : γ t₀ - z = t₀ • (w - z) := by dsimp [γ]; module
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₀_mem.1.1,
      ← dist_eq_norm, dist_comm]
    exact mul_le_of_le_one_left dist_nonneg ht₀_mem.1.2

/-- An open proper nonempty subset of a real normed space has nonempty topological frontier. -/
theorem frontier_nonempty_of_isOpen [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩc : Ωᶜ.Nonempty) :
    (frontier Ω).Nonempty := by
  obtain ⟨z, hz⟩ := hΩ_ne
  obtain ⟨w, hw⟩ := hΩc
  obtain ⟨t, _, hfr, _⟩ := exists_mem_frontier_segment hΩ_open hz hw
  exact ⟨(1 - t) • z + t • w, hfr⟩

/-- On an open proper set `Ω`, the subdivision boundary distance of `S ⊆ Ω` is at most
`boundaryDist Ω z` for every `z ∈ S`. -/
theorem subdivisionBoundaryDist_le_boundaryDist [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω S : Set E} (hΩ_open : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (hS_sub : S ⊆ Ω)
    {z : E} (hz : z ∈ S) :
    subdivisionBoundaryDist Ω S ≤ boundaryDist Ω z := by
  rw [boundaryDist_def, Metric.le_infDist hΩc]
  intro w hw
  obtain ⟨t, _, hfr, hdist⟩ := exists_mem_frontier_segment hΩ_open (hS_sub hz) hw
  exact (subdivisionBoundaryDist_le_dist hz hfr).trans hdist

/-- A nonempty compact subset `S` of an open proper set `Ω` has strictly positive
`subdivisionBoundaryDist Ω S`. -/
theorem subdivisionBoundaryDist_pos_of_isCompact [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω S : Set E} (hΩ_open : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (hS_compact : IsCompact S)
    (hS_sub : S ⊆ Ω) (hS_ne : S.Nonempty) :
    0 < subdivisionBoundaryDist Ω S := by
  have hF_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen hΩ_open (hS_ne.mono hS_sub) hΩc
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hS_compact.exists_isMinOn hS_ne (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  have hx₀_not : x₀ ∉ frontier Ω := by
    rw [hΩ_open.frontier_eq]
    exact fun h ↦ h.2 (hS_sub hx₀)
  have hinf_pos : 0 < Metric.infDist x₀ (frontier Ω) :=
    (isClosed_frontier.notMem_iff_infDist_pos hF_ne).mp hx₀_not
  refine hinf_pos.trans_le (le_subdivisionBoundaryDist hS_ne hF_ne fun x hx y hy ↦ ?_)
  exact (hmin hx).trans (Metric.infDist_le_dist_of_mem hy)

/-- In a finite-dimensional real normed space, any nonempty closed subset `S` of a bounded open
proper set `Ω` has strictly positive `subdivisionBoundaryDist Ω S`. -/
theorem subdivisionBoundaryDist_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω S : Set E} (hΩ_open : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hS_cl : IsClosed S) (hS_sub : S ⊆ Ω) (hS_ne : S.Nonempty) :
    0 < subdivisionBoundaryDist Ω S :=
  subdivisionBoundaryDist_pos_of_isCompact hΩ_open hΩc
    (isCompact_of_isClosed_isBounded hS_cl (hΩ_bdd.subset hS_sub)) hS_sub hS_ne

end SubdivisionParameters

/-! ### 2. Valid Subdivisions and Chain Estimate -/

section ValidSubdivision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A collection `𝒮` of subsets of `Ω` is a **valid subdivision** if each piece is closed in `E`
and contained in `Ω`, each piece is star-shaped, distinct pieces overlap in measure zero, `𝒮` covers
`Ω` up to measure zero, and every pair of points in `⋃₀ 𝒮` is linked by a finite chain of
pieces in `𝒮` with consecutively intersecting frontiers. -/
def IsValidSubdivision (Ω : Set E) (𝒮 : Set (Set E)) : Prop :=
  (∀ S ∈ 𝒮, IsClosed S ∧ S ⊆ Ω) ∧
  (∀ S ∈ 𝒮, ∃ z_hat ∈ S, StarConvex ℝ z_hat S) ∧
  (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → (volume : Measure E) (S ∩ T) = 0) ∧
  (volume : Measure E) (Ω \ ⋃₀ 𝒮) = 0 ∧
  (∀ z₀ ∈ ⋃₀ 𝒮, ∀ z ∈ ⋃₀ 𝒮, ∃ (k : ℕ) (S : Fin (k + 1) → Set E),
    (∀ i, S i ∈ 𝒮) ∧ z₀ ∈ S 0 ∧ z ∈ S (Fin.last k) ∧
    ∀ i : Fin k, (frontier (S i.castSucc) ∩ frontier (S i.succ)).Nonempty)

/-- Definitional unfolding of `IsValidSubdivision`. -/
theorem isValidSubdivision_def (Ω : Set E) (𝒮 : Set (Set E)) :
    IsValidSubdivision Ω 𝒮 =
      ((∀ S ∈ 𝒮, IsClosed S ∧ S ⊆ Ω) ∧
      (∀ S ∈ 𝒮, ∃ z_hat ∈ S, StarConvex ℝ z_hat S) ∧
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → (volume : Measure E) (S ∩ T) = 0) ∧
      (volume : Measure E) (Ω \ ⋃₀ 𝒮) = 0 ∧
      (∀ z₀ ∈ ⋃₀ 𝒮, ∀ z ∈ ⋃₀ 𝒮, ∃ (k : ℕ) (S : Fin (k + 1) → Set E),
        (∀ i, S i ∈ 𝒮) ∧ z₀ ∈ S 0 ∧ z ∈ S (Fin.last k) ∧
        ∀ i : Fin k, (frontier (S i.castSucc) ∩ frontier (S i.succ)).Nonempty)) :=
  rfl

/-- Logical characterization of `IsValidSubdivision`. -/
@[simp, grind =]
theorem isValidSubdivision_iff {Ω : Set E} {𝒮 : Set (Set E)} :
    IsValidSubdivision Ω 𝒮 ↔
      (∀ S ∈ 𝒮, IsClosed S ∧ S ⊆ Ω) ∧
      (∀ S ∈ 𝒮, ∃ z_hat ∈ S, StarConvex ℝ z_hat S) ∧
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → (volume : Measure E) (S ∩ T) = 0) ∧
      (volume : Measure E) (Ω \ ⋃₀ 𝒮) = 0 ∧
      (∀ z₀ ∈ ⋃₀ 𝒮, ∀ z ∈ ⋃₀ 𝒮, ∃ (k : ℕ) (S : Fin (k + 1) → Set E),
        (∀ i, S i ∈ 𝒮) ∧ z₀ ∈ S 0 ∧ z ∈ S (Fin.last k) ∧
        ∀ i : Fin k, (frontier (S i.castSucc) ∩ frontier (S i.succ)).Nonempty) :=
  Iff.rfl

/-- Quasihyperbolic distance along a finite frontier-adjacent chain in a valid subdivision. -/
theorem quasihyperbolicDist_le_sum_of_validSubdivision {Ω : Set E} {𝒮 : Set (Set E)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩc : Ωᶜ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hvalid : IsValidSubdivision Ω 𝒮)
    {j : ℕ} (S : Fin (j + 1) → Set E) (hS : ∀ i, S i ∈ 𝒮) {z₀ z : E}
    (hz₀ : z₀ ∈ S 0) (hz : z ∈ S (Fin.last j))
    (hchain : ∀ i : Fin j, (frontier (S i.castSucc) ∩ frontier (S i.succ)).Nonempty) :
    quasihyperbolicDist Ω z₀ z ≤
      2 * ∑ i : Fin (j + 1), subdivisionDiam (S i) / subdivisionBoundaryDist Ω (S i) := by
  classical
  have hcl : ∀ i, IsClosed (S i) := fun i ↦ (hvalid.1 (S i) (hS i)).1
  have hsub : ∀ i, S i ⊆ Ω := fun i ↦ (hvalid.1 (S i) (hS i)).2
  let w : Fin j → E := fun i ↦ (hchain i).some
  have hw_left : ∀ i : Fin j, w i ∈ S i.castSucc := fun i ↦
    (hcl i.castSucc).frontier_subset (hchain i).some_mem.1
  have hw_right : ∀ i : Fin j, w i ∈ S i.succ := fun i ↦
    (hcl i.succ).frontier_subset (hchain i).some_mem.2
  let p : Fin (j + 2) → E := Fin.cons z₀ (Fin.snoc w z)
  have hp0 : p 0 = z₀ := rfl
  have hplast : p (Fin.last (j + 1)) = z := by
    simp [p, Fin.snoc_last]
  have hp_left : ∀ i : Fin (j + 1), p i.castSucc ∈ S i := fun i ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa [p] using hz₀
    · have hk : k.succ.castSucc = k.castSucc.succ := rfl
      rw [hk]
      simpa [p, Fin.cons_succ, Fin.snoc_castSucc] using hw_right k
  have hp_right : ∀ i : Fin (j + 1), p i.succ ∈ S i := fun i ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [p, Fin.succ_last] using hz
    · simpa [p, Fin.cons_succ, Fin.snoc_castSucc] using hw_left k
  have hp_mem : ∀ k : Fin (j + 2), p k ∈ Ω := fun k ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact hsub 0 (by simpa [p] using hz₀)
    · exact hsub i (hp_right i)
  have hstar_bd : ∀ i : Fin (j + 1), ∀ y ∈ S i,
      quasihyperbolicDist Ω (hvalid.2.1 (S i) (hS i)).choose y ≤
        subdivisionDiam (S i) / subdivisionBoundaryDist Ω (S i) := fun i y hy ↦ by
    obtain ⟨hz_hat, hstar⟩ := (hvalid.2.1 (S i) (hS i)).choose_spec
    let z_hat := (hvalid.2.1 (S i) (hS i)).choose
    have hδ_pos : 0 < subdivisionBoundaryDist Ω (S i) :=
      subdivisionBoundaryDist_pos hΩ_open hΩc hΩ_bdd (hcl i) (hsub i) ⟨z_hat, hz_hat⟩
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z_hat + t • y ∈ S i := fun t ht ↦
      hstar hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hsegΩ : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z_hat + t • y ∈ Ω := fun t ht ↦
      hsub i (hseg t ht)
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        subdivisionBoundaryDist Ω (S i) ≤ boundaryDist Ω ((1 - t) • z_hat + t • y) :=
      fun t ht ↦ subdivisionBoundaryDist_le_boundaryDist hΩ_open hΩc (hsub i) (hseg t ht)
    have hk := quasihyperbolicDist_segment_le hΩ_open hΩc hδ_pos hsegΩ hbd
    have hdiam : dist z_hat y ≤ subdivisionDiam (S i) :=
      Metric.dist_le_diam_of_mem (hΩ_bdd.subset (hsub i)) hz_hat hy
    exact hk.trans (div_le_div_of_nonneg_right hdiam hδ_pos.le)
  have hpiece : ∀ i : Fin (j + 1),
      quasihyperbolicDist Ω (p i.castSucc) (p i.succ) ≤
        2 * (subdivisionDiam (S i) / subdivisionBoundaryDist Ω (S i)) := fun i ↦ by
    let z_hat := (hvalid.2.1 (S i) (hS i)).choose
    have hz_hat : z_hat ∈ S i := (hvalid.2.1 (S i) (hS i)).choose_spec.1
    have htri := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩc
      (hsub i (hp_left i)) (hsub i hz_hat) (hsub i (hp_right i))
    rw [quasihyperbolicDist_comm Ω (p i.castSucc) z_hat] at htri
    have h1 := hstar_bd i (p i.castSucc) (hp_left i)
    have h2 := hstar_bd i (p i.succ) (hp_right i)
    linarith
  calc quasihyperbolicDist Ω z₀ z
    _ = quasihyperbolicDist Ω (p 0) (p (Fin.last (j + 1))) := by rw [hp0, hplast]
    _ ≤ ∑ i : Fin (j + 1), quasihyperbolicDist Ω (p i.castSucc) (p i.succ) :=
        quasihyperbolicDist_chain_le hΩ_open hΩ_conn hΩc p hp_mem
    _ ≤ ∑ i : Fin (j + 1), 2 * (subdivisionDiam (S i) / subdivisionBoundaryDist Ω (S i)) :=
        Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = 2 * ∑ i : Fin (j + 1), subdivisionDiam (S i) / subdivisionBoundaryDist Ω (S i) :=
        (Finset.mul_sum _ _ _).symm

/-- Symmetric form of `quasihyperbolicDist_le_sum_of_validSubdivision` with `z` and `z₀`
swapped. -/
theorem quasihyperbolicDist_le_sum_of_validSubdivision' {Ω : Set E} {𝒮 : Set (Set E)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩc : Ωᶜ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hvalid : IsValidSubdivision Ω 𝒮)
    {j : ℕ} (S : Fin (j + 1) → Set E) (hS : ∀ i, S i ∈ 𝒮) {z₀ z : E}
    (hz₀ : z₀ ∈ S 0) (hz : z ∈ S (Fin.last j))
    (hchain : ∀ i : Fin j, (frontier (S i.castSucc) ∩ frontier (S i.succ)).Nonempty) :
    quasihyperbolicDist Ω z z₀ ≤
      2 * ∑ i : Fin (j + 1), subdivisionDiam (S i) / subdivisionBoundaryDist Ω (S i) := by
  rw [quasihyperbolicDist_comm]
  exact quasihyperbolicDist_le_sum_of_validSubdivision
    hΩ_open hΩ_conn hΩc hΩ_bdd hvalid S hS hz₀ hz hchain

end ValidSubdivision

/-! ### 3. Chains, Layers, and Generalized Whitney Subdivisions -/

section SubdivisionLayers

variable {E : Type*} [TopologicalSpace E]

/-- Existence of a frontier-adjacent chain of length `k` in `𝒮` from `S₀` to `S₁`. -/
def HasSubdivisionChain (𝒮 : Set (Set E)) (S₀ S₁ : Set E) (k : ℕ) : Prop :=
  ∃ C : Fin (k + 1) → Set E,
    (∀ i, C i ∈ 𝒮) ∧ C 0 = S₀ ∧ C (Fin.last k) = S₁ ∧
    ∀ i : Fin k, (frontier (C i.castSucc) ∩ frontier (C i.succ)).Nonempty

/-- Definitional unfolding of `HasSubdivisionChain`. -/
theorem hasSubdivisionChain_def (𝒮 : Set (Set E)) (S₀ S₁ : Set E) (k : ℕ) :
    HasSubdivisionChain 𝒮 S₀ S₁ k =
      (∃ C : Fin (k + 1) → Set E,
        (∀ i, C i ∈ 𝒮) ∧ C 0 = S₀ ∧ C (Fin.last k) = S₁ ∧
        ∀ i : Fin k, (frontier (C i.castSucc) ∩ frontier (C i.succ)).Nonempty) :=
  rfl

/-- Every element `S₀ ∈ 𝒮` has a length-`0` chain to itself. -/
theorem hasSubdivisionChain_self {𝒮 : Set (Set E)} {S₀ : Set E} (hS₀ : S₀ ∈ 𝒮) :
    HasSubdivisionChain 𝒮 S₀ S₀ 0 :=
  ⟨fun _ ↦ S₀, fun _ ↦ hS₀, rfl, rfl, fun i ↦ Fin.elim0 i⟩

/-- Reversing a frontier-adjacent chain preserves `HasSubdivisionChain`. -/
theorem hasSubdivisionChain_symm {𝒮 : Set (Set E)} {S₀ S₁ : Set E} {k : ℕ}
    (h : HasSubdivisionChain 𝒮 S₀ S₁ k) :
    HasSubdivisionChain 𝒮 S₁ S₀ k := by
  obtain ⟨C, hmem, h0, hlast, hstep⟩ := h
  refine ⟨fun i ↦ C i.rev, fun i ↦ hmem i.rev, ?_, ?_, fun i ↦ ?_⟩
  · simpa [Fin.rev_zero] using hlast
  · simpa [Fin.rev_last] using h0
  · have hrev_cast : i.castSucc.rev = i.rev.succ := by
      ext; simp [Fin.rev]; omega
    have hrev_succ : i.succ.rev = i.rev.castSucc := by
      ext; simp [Fin.rev]
    dsimp only
    rw [hrev_cast, hrev_succ, inter_comm]
    exact hstep i.rev

/-- Prepending a frontier-adjacent set `S₀ ∈ 𝒮` to an existing chain increases its length by `1`. -/
theorem hasSubdivisionChain_cons {𝒮 : Set (Set E)} {S₀ S₁ S₂ : Set E} {k : ℕ}
    (hS₀ : S₀ ∈ 𝒮) (hfront : (frontier S₀ ∩ frontier S₁).Nonempty)
    (h : HasSubdivisionChain 𝒮 S₁ S₂ k) :
    HasSubdivisionChain 𝒮 S₀ S₂ (k + 1) := by
  obtain ⟨C, hmem, h0, hlast, hstep⟩ := h
  refine ⟨Fin.cons S₀ C, ?_, rfl, ?_, fun i ↦ ?_⟩
  · intro i
    refine Fin.cases hS₀ (fun j ↦ hmem j) i
  · simpa [Fin.cons_succ] using hlast
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [Fin.cons_zero, Fin.cons_succ, h0] using hfront
    · exact hstep j

/-- Appending a frontier-adjacent set `S₂ ∈ 𝒮` to an existing chain increases its length by `1`. -/
theorem hasSubdivisionChain_snoc {𝒮 : Set (Set E)} {S₀ S₁ S₂ : Set E} {k : ℕ}
    (hS₂ : S₂ ∈ 𝒮) (hfront : (frontier S₁ ∩ frontier S₂).Nonempty)
    (h : HasSubdivisionChain 𝒮 S₀ S₁ k) :
    HasSubdivisionChain 𝒮 S₀ S₂ (k + 1) :=
  hasSubdivisionChain_symm (hasSubdivisionChain_cons hS₂
    (inter_comm (frontier S₁) (frontier S₂) ▸ hfront) (hasSubdivisionChain_symm h))

/-- Concatenating two chains sharing an intermediate set. -/
theorem hasSubdivisionChain_trans {𝒮 : Set (Set E)} {S₀ S₁ S₂ : Set E} {k₁ k₂ : ℕ}
    (h₁ : HasSubdivisionChain 𝒮 S₀ S₁ k₁) (h₂ : HasSubdivisionChain 𝒮 S₁ S₂ k₂) :
    HasSubdivisionChain 𝒮 S₀ S₂ (k₁ + k₂) := by
  induction k₁ generalizing S₀ with
  | zero =>
    obtain ⟨C, _, h0, hlast, _⟩ := h₁
    have heq : S₀ = S₁ := h0.symm.trans hlast
    rw [zero_add, heq]
    exact h₂
  | succ m ih =>
    obtain ⟨C, hmem, h0, hlast, hstep⟩ := h₁
    have htail : HasSubdivisionChain 𝒮 (C 1) S₁ m := by
      refine ⟨Fin.tail C, fun i ↦ hmem i.succ, rfl, ?_, fun i ↦ ?_⟩
      · simpa [Fin.tail, Fin.succ_last] using hlast
      · exact hstep i.succ
    have hfront : (frontier S₀ ∩ frontier (C 1)).Nonempty := by
      simpa [h0] using hstep 0
    have hrest := ih htail
    rw [Nat.succ_add]
    exact hasSubdivisionChain_cons (h0 ▸ hmem 0) hfront hrest

/-- The `j`-th subdivision layer `L_j` from a base piece `S₀`: the union of all `S ∈ 𝒮` whose
minimum frontier-adjacent chain length from `S₀` is `j`. -/
def SubdivisionLayer (𝒮 : Set (Set E)) (S₀ : Set E) (j : ℕ) : Set E :=
  ⋃₀ {S ∈ 𝒮 | HasSubdivisionChain 𝒮 S₀ S j ∧ ∀ k < j, ¬ HasSubdivisionChain 𝒮 S₀ S k}

/-- Definitional unfolding of `SubdivisionLayer`. -/
theorem subdivisionLayer_def (𝒮 : Set (Set E)) (S₀ : Set E) (j : ℕ) :
    SubdivisionLayer 𝒮 S₀ j =
      ⋃₀ {S ∈ 𝒮 | HasSubdivisionChain 𝒮 S₀ S j ∧ ∀ k < j, ¬ HasSubdivisionChain 𝒮 S₀ S k} :=
  rfl

/-- Membership characterization of `SubdivisionLayer`. -/
theorem mem_subdivisionLayer_iff {𝒮 : Set (Set E)} {S₀ : Set E} {j : ℕ} {z : E} :
    z ∈ SubdivisionLayer 𝒮 S₀ j ↔
      ∃ S ∈ 𝒮, (HasSubdivisionChain 𝒮 S₀ S j ∧ ∀ k < j, ¬ HasSubdivisionChain 𝒮 S₀ S k) ∧
        z ∈ S := by
  simp only [SubdivisionLayer, mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, ⟨hS, hch⟩, hz⟩; exact ⟨S, hS, hch, hz⟩
  · rintro ⟨S, hS, hch, hz⟩; exact ⟨S, ⟨hS, hch⟩, hz⟩

/-- The zero-th subdivision layer `L₀` equals `S₀` whenever `S₀ ∈ 𝒮`. -/
theorem subdivisionLayer_zero {𝒮 : Set (Set E)} {S₀ : Set E} (hS₀ : S₀ ∈ 𝒮) :
    SubdivisionLayer 𝒮 S₀ 0 = S₀ := by
  ext z
  simp only [mem_subdivisionLayer_iff]
  constructor
  · rintro ⟨S, _, ⟨⟨C, _, h0, hlast, _⟩, _⟩, hz⟩
    have heq : S = S₀ := hlast.symm.trans (by simpa using h0)
    exact heq ▸ hz
  · intro hz
    exact ⟨S₀, hS₀, ⟨hasSubdivisionChain_self hS₀, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩, hz⟩

/-- Any set reachable from `S₀` by a chain of length `k` lies in `SubdivisionLayer 𝒮 S₀ j` for
some `j ≤ k`. -/
theorem exists_subdivisionLayer_of_hasSubdivisionChain {𝒮 : Set (Set E)} {S₀ S : Set E} {k : ℕ}
    (hS : S ∈ 𝒮) (hchain : HasSubdivisionChain 𝒮 S₀ S k) :
    ∃ j ≤ k, S ⊆ SubdivisionLayer 𝒮 S₀ j := by
  classical
  have hex : ∃ m, HasSubdivisionChain 𝒮 S₀ S m := ⟨k, hchain⟩
  refine ⟨Nat.find hex, Nat.find_le hchain, fun z hz ↦ ?_⟩
  rw [mem_subdivisionLayer_iff]
  exact ⟨S, hS, ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩, hz⟩

/-- Every subdivision layer is contained in `⋃₀ 𝒮`. -/
theorem iUnion_subdivisionLayer_subset_sUnion (𝒮 : Set (Set E)) (S₀ : Set E) :
    (⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j) ⊆ ⋃₀ 𝒮 := by
  intro z hz
  rw [mem_iUnion] at hz
  obtain ⟨j, hj⟩ := hz
  rw [mem_subdivisionLayer_iff] at hj
  obtain ⟨S, hS, _, hzS⟩ := hj
  exact mem_sUnion_of_mem hzS hS

end SubdivisionLayers

section GeneralizedWhitney

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A valid subdivision `𝒮` of `Ω` is a **generalized Whitney subdivision** with distance factor
`M ≥ 0` if `subdivisionDiam S ≤ M * subdivisionBoundaryDist Ω S` for every `S ∈ 𝒮`. -/
def IsGeneralizedWhitneySubdivision (Ω : Set E) (𝒮 : Set (Set E)) (M : ℝ) : Prop :=
  IsValidSubdivision Ω 𝒮 ∧ 0 ≤ M ∧
    ∀ S ∈ 𝒮, subdivisionDiam S ≤ M * subdivisionBoundaryDist Ω S

/-- Definitional unfolding of `IsGeneralizedWhitneySubdivision`. -/
theorem isGeneralizedWhitneySubdivision_def (Ω : Set E) (𝒮 : Set (Set E)) (M : ℝ) :
    IsGeneralizedWhitneySubdivision Ω 𝒮 M =
      (IsValidSubdivision Ω 𝒮 ∧ 0 ≤ M ∧
        ∀ S ∈ 𝒮, subdivisionDiam S ≤ M * subdivisionBoundaryDist Ω S) :=
  rfl

/-- Logical characterization of `IsGeneralizedWhitneySubdivision`. -/
@[simp, grind =]
theorem isGeneralizedWhitneySubdivision_iff {Ω : Set E} {𝒮 : Set (Set E)} {M : ℝ} :
    IsGeneralizedWhitneySubdivision Ω 𝒮 M ↔
      IsValidSubdivision Ω 𝒮 ∧ 0 ≤ M ∧
        ∀ S ∈ 𝒮, subdivisionDiam S ≤ M * subdivisionBoundaryDist Ω S :=
  Iff.rfl

/-- Two closed star-convex sets intersecting in measure zero whose intersection is nonempty must
have intersecting frontiers whenever `0 < volume A` and `¬ B ⊆ A`. -/
private lemma frontier_inter_nonempty_of_measure_zero {A B : Set E}
    (hA_cl : IsClosed A) (hB_cl : IsClosed B)
    (hA_star : ∃ a ∈ A, StarConvex ℝ a A) (hB_star : ∃ b ∈ B, StarConvex ℝ b B)
    (hA_pos : 0 < (volume : Measure E) A) (h_zero : (volume : Measure E) (A ∩ B) = 0)
    (h_inter : (A ∩ B).Nonempty) (h_nsub : ¬ B ⊆ A) :
    (frontier A ∩ frontier B).Nonempty := by
  obtain ⟨z, hzA, hzB⟩ := h_inter
  by_cases hz_intA : z ∈ interior A
  · obtain ⟨b, hbB, hb_notA⟩ := not_subset.mp h_nsub
    let K : Set E := closure (interior A)
    have hK_cl : IsClosed K := isClosed_closure
    have hK_sub : K ⊆ A := hA_cl.closure_subset_iff.mpr interior_subset
    have hzK : z ∈ interior K :=
      interior_maximal subset_closure isOpen_interior hz_intA
    have hb_notK : b ∉ K := fun hbK ↦ hb_notA (hK_sub hbK)
    have hB_conn : IsConnected B :=
      (hB_star.choose_spec.2.isPathConnected hB_star.choose_spec.1).isConnected
    have hB_front : (B ∩ frontier K).Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty] at h_empty
      have hcov : B ⊆ interior K ∪ (closure K)ᶜ := fun x _ ↦ by
        by_cases hxK : x ∈ closure K
        · by_cases hxint : x ∈ interior K
          · exact Or.inl hxint
          · exfalso
            have hxfr : x ∈ frontier K := ⟨hxK, hxint⟩
            exact h_empty.subset ⟨‹_›, hxfr⟩
        · exact Or.inr hxK
      have hsplit := hB_conn.isPreconnected (interior K) (closure K)ᶜ
        isOpen_interior isClosed_closure.isOpen_compl hcov
      have h1 : (B ∩ interior K).Nonempty := ⟨z, hzB, hzK⟩
      have h2 : (B ∩ (closure K)ᶜ).Nonempty := ⟨b, hbB, by rwa [hK_cl.closure_eq]⟩
      obtain ⟨x, hx⟩ := hsplit h1 h2
      exact hx.2.2 (subset_closure (interior_subset hx.2.1))
    obtain ⟨p, hpB, hp_frK⟩ := hB_front
    have hp_clA : p ∈ closure (interior A) := by
      simpa [K, hK_cl.closure_eq] using hp_frK.1
    have hpA : p ∈ A := hK_sub hp_clA
    have hp_frA : p ∈ frontier A := by
      rw [hA_cl.frontier_eq]
      refine ⟨hpA, fun hp_intA ↦ hp_frK.2 ?_⟩
      exact interior_maximal subset_closure isOpen_interior hp_intA
    have hp_frB : p ∈ frontier B := by
      rw [hB_cl.frontier_eq]
      refine ⟨hpB, fun hp_intB ↦ ?_⟩
      have hne_open : (interior B ∩ interior A).Nonempty :=
        mem_closure_iff.mp hp_clA (interior B) isOpen_interior hp_intB
      have hpos : 0 < (volume : Measure E) (interior B ∩ interior A) :=
        (isOpen_interior.inter isOpen_interior).measure_pos volume hne_open
      have hle : (volume : Measure E) (interior B ∩ interior A) ≤ (volume : Measure E) (A ∩ B) :=
        measure_mono fun _ hx ↦ ⟨interior_subset hx.2, interior_subset hx.1⟩
      rw [h_zero] at hle
      exact absurd hpos (not_lt.mpr (le_bot_iff.mp hle).le)
    exact ⟨p, hp_frA, hp_frB⟩
  · by_cases hz_intB : z ∈ interior B
    · have h_nsubA : ¬ A ⊆ B := fun hAB ↦ by
        have hle : (volume : Measure E) A ≤ (volume : Measure E) (A ∩ B) :=
          measure_mono (subset_inter Subset.rfl hAB)
        rw [h_zero] at hle
        exact absurd hA_pos (not_lt.mpr (le_bot_iff.mp hle).le)
      obtain ⟨a, haA, ha_notB⟩ := not_subset.mp h_nsubA
      let L : Set E := closure (interior B)
      have hL_cl : IsClosed L := isClosed_closure
      have hL_sub : L ⊆ B := hB_cl.closure_subset_iff.mpr interior_subset
      have hzL : z ∈ interior L :=
        interior_maximal subset_closure isOpen_interior hz_intB
      have ha_notL : a ∉ L := fun haL ↦ ha_notB (hL_sub haL)
      have hA_conn : IsConnected A :=
        (hA_star.choose_spec.2.isPathConnected hA_star.choose_spec.1).isConnected
      have hA_front : (A ∩ frontier L).Nonempty := by
        by_contra h_empty
        rw [not_nonempty_iff_eq_empty] at h_empty
        have hcov : A ⊆ interior L ∪ (closure L)ᶜ := fun x _ ↦ by
          by_cases hxL : x ∈ closure L
          · by_cases hxint : x ∈ interior L
            · exact Or.inl hxint
            · exfalso
              exact h_empty.subset ⟨‹_›, hxL, hxint⟩
          · exact Or.inr hxL
        have hsplit := hA_conn.isPreconnected (interior L) (closure L)ᶜ
          isOpen_interior isClosed_closure.isOpen_compl hcov
        have h1 : (A ∩ interior L).Nonempty := ⟨z, hzA, hzL⟩
        have h2 : (A ∩ (closure L)ᶜ).Nonempty := ⟨a, haA, by rwa [hL_cl.closure_eq]⟩
        obtain ⟨x, hx⟩ := hsplit h1 h2
        exact hx.2.2 (subset_closure (interior_subset hx.2.1))
      obtain ⟨p, hpA, hp_frL⟩ := hA_front
      have hp_clB : p ∈ closure (interior B) := by
        simpa [L, hL_cl.closure_eq] using hp_frL.1
      have hpB : p ∈ B := hL_sub hp_clB
      have hp_frB : p ∈ frontier B := by
        rw [hB_cl.frontier_eq]
        refine ⟨hpB, fun hp_intB ↦ hp_frL.2 ?_⟩
        exact interior_maximal subset_closure isOpen_interior hp_intB
      have hp_frA : p ∈ frontier A := by
        rw [hA_cl.frontier_eq]
        refine ⟨hpA, fun hp_intA ↦ ?_⟩
        have hne_open : (interior A ∩ interior B).Nonempty :=
          mem_closure_iff.mp hp_clB (interior A) isOpen_interior hp_intA
        have hpos : 0 < (volume : Measure E) (interior A ∩ interior B) :=
          (isOpen_interior.inter isOpen_interior).measure_pos volume hne_open
        have hle : (volume : Measure E) (interior A ∩ interior B) ≤
            (volume : Measure E) (A ∩ B) :=
          measure_mono fun _ hx ↦ ⟨interior_subset hx.1, interior_subset hx.2⟩
        rw [h_zero] at hle
        exact absurd hpos (not_lt.mpr (le_bot_iff.mp hle).le)
      exact ⟨p, hp_frA, hp_frB⟩
    · exact ⟨z, hA_cl.frontier_eq.symm ▸ ⟨hzA, hz_intA⟩, hB_cl.frontier_eq.symm ▸ ⟨hzB, hz_intB⟩⟩

/-- Every point of `⋃₀ 𝒮` lies in some `SubdivisionLayer 𝒮 S₀ j` when `0 < volume S₀`. -/
theorem sUnion_subset_iUnion_subdivisionLayer_of_volume_pos {Ω : Set E} {𝒮 : Set (Set E)}
    {S₀ : Set E} {z₀ : E} (hvalid : IsValidSubdivision Ω 𝒮) (hS₀ : S₀ ∈ 𝒮) (hz₀ : z₀ ∈ S₀)
    (hS₀_pos : 0 < (volume : Measure E) S₀) :
    ⋃₀ 𝒮 ⊆ ⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j := by
  classical
  intro z hz
  by_cases hzS₀ : z ∈ S₀
  · exact mem_iUnion.mpr ⟨0, (subdivisionLayer_zero hS₀).symm ▸ hzS₀⟩
  obtain ⟨k, C, hC_mem, hz₀_C0, hz_Ck, hC_step⟩ :=
    hvalid.2.2.2.2 z₀ (mem_sUnion_of_mem hz₀ hS₀) z hz
  have hlast_eq : C ⟨k, Nat.lt_succ_self k⟩ = C (Fin.last k) := rfl
  have hex : ∃ m : ℕ, ∃ hm : m < k + 1, ¬ C ⟨m, hm⟩ ⊆ S₀ :=
    ⟨k, Nat.lt_succ_self k, fun hsub ↦ hzS₀ (hsub (hlast_eq ▸ hz_Ck))⟩
  let m : ℕ := Nat.find hex
  have hm_spec : ∃ hm : m < k + 1, ¬ C ⟨m, hm⟩ ⊆ S₀ := Nat.find_spec hex
  have hm_lt : m < k + 1 := hm_spec.1
  have hm_nsub : ¬ C ⟨m, hm_lt⟩ ⊆ S₀ := hm_spec.2
  have htail_chain : ∀ i : ℕ, ∀ hi : i < k + 1,
      HasSubdivisionChain 𝒮 (C ⟨i, hi⟩) (C (Fin.last k)) (k - i) := by
    intro i hi
    have hdiff : i + (k - i) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)
    refine ⟨fun t ↦ C ⟨i + t.1, by omega⟩, fun t ↦ hC_mem _, rfl, ?_, fun t ↦ ?_⟩
    · exact congrArg C (Fin.ext (by simp [hdiff]))
    · have hlt_k : i + t.1 < k := by omega
      have h1 : (⟨i + t.1, by omega⟩ : Fin (k + 1)) = (⟨i + t.1, hlt_k⟩ : Fin k).castSucc :=
        Fin.ext rfl
      have h2 : (⟨i + (t.1 + 1), by omega⟩ : Fin (k + 1)) = (⟨i + t.1, hlt_k⟩ : Fin k).succ :=
        Fin.ext (by simp; omega)
      have h1' : (fun t : Fin (k - i + 1) ↦ C ⟨i + t.1, by omega⟩) t.castSucc =
          C ⟨i + t.1, by omega⟩ := rfl
      have h2' : (fun t : Fin (k - i + 1) ↦ C ⟨i + t.1, by omega⟩) t.succ =
          C ⟨i + (t.1 + 1), by omega⟩ := rfl
      rw [h1', h2', h1, h2]
      exact hC_step ⟨i + t.1, hlt_k⟩
  have hWm_chain : HasSubdivisionChain 𝒮 (C ⟨m, hm_lt⟩) (C (Fin.last k)) (k - m) :=
    htail_chain m hm_lt
  have hS₀_to_Ck : ∃ d : ℕ, HasSubdivisionChain 𝒮 S₀ (C (Fin.last k)) d := by
    cases hm0 : m with
    | zero =>
      have hlt0 : 0 < k + 1 := Nat.zero_lt_succ k
      have hW_eq : C ⟨m, hm_lt⟩ = C 0 := by congr 1; ext; simp [hm0]
      have hW_nsub0 : ¬ C 0 ⊆ S₀ := hW_eq ▸ hm_nsub
      have hW_ne : C 0 ≠ S₀ := fun heq ↦ hW_nsub0 (heq ▸ Subset.rfl)
      have hfront : (frontier S₀ ∩ frontier (C 0)).Nonempty :=
        frontier_inter_nonempty_of_measure_zero
          (hvalid.1 S₀ hS₀).1 (hvalid.1 (C 0) (hC_mem 0)).1
          (hvalid.2.1 S₀ hS₀) (hvalid.2.1 (C 0) (hC_mem 0))
          hS₀_pos (hvalid.2.2.1 S₀ hS₀ (C 0) (hC_mem 0) hW_ne.symm)
          ⟨z₀, hz₀, hz₀_C0⟩ hW_nsub0
      refine ⟨(k - 0) + 1, hasSubdivisionChain_cons hS₀ hfront ?_⟩
      simpa [hW_eq, hm0] using hWm_chain
    | succ m' =>
      have hm'_lt : m' < k + 1 := by omega
      have hm'_sub : C ⟨m', hm'_lt⟩ ⊆ S₀ := by
        by_contra hnot
        have hlt_m : m' < m := by omega
        exact Nat.find_min hex hlt_m ⟨hm'_lt, hnot⟩
      have hm'_lt_k : m' < k := by omega
      have hstep_m' := hC_step ⟨m', hm'_lt_k⟩
      have h1 : (⟨m', hm'_lt_k⟩ : Fin k).castSucc = ⟨m', hm'_lt⟩ := Fin.ext rfl
      have h2 : (⟨m', hm'_lt_k⟩ : Fin k).succ = ⟨m, hm_lt⟩ := Fin.ext (by simp [hm0])
      have h_adj : (frontier (C ⟨m', hm'_lt⟩) ∩ frontier (C ⟨m, hm_lt⟩)).Nonempty := by
        rw [← h1, ← h2]
        exact hstep_m'
      obtain ⟨y, hy_prev, hy_curr⟩ := h_adj
      have hy_S₀ : y ∈ S₀ := hm'_sub ((hvalid.1 _ (hC_mem _)).1.frontier_subset hy_prev)
      have hy_curr_mem : y ∈ C ⟨m, hm_lt⟩ := (hvalid.1 _ (hC_mem _)).1.frontier_subset hy_curr
      by_cases hy_int : y ∈ interior S₀
      · have hW_ne : C ⟨m, hm_lt⟩ ≠ S₀ := fun heq ↦ hm_nsub (heq ▸ Subset.rfl)
        have hfront : (frontier S₀ ∩ frontier (C ⟨m, hm_lt⟩)).Nonempty :=
          frontier_inter_nonempty_of_measure_zero
            (hvalid.1 S₀ hS₀).1 (hvalid.1 _ (hC_mem _)).1
            (hvalid.2.1 S₀ hS₀) (hvalid.2.1 _ (hC_mem _))
            hS₀_pos (hvalid.2.2.1 S₀ hS₀ _ (hC_mem _) hW_ne.symm)
            ⟨y, hy_S₀, hy_curr_mem⟩ hm_nsub
        exact ⟨(k - m) + 1, hasSubdivisionChain_cons hS₀ hfront hWm_chain⟩
      · have hy_frS₀ : y ∈ frontier S₀ := (hvalid.1 S₀ hS₀).1.frontier_eq.symm ▸ ⟨hy_S₀, hy_int⟩
        have hfront : (frontier S₀ ∩ frontier (C ⟨m', hm'_lt⟩)).Nonempty := ⟨y, hy_frS₀, hy_prev⟩
        exact ⟨(k - m') + 1, hasSubdivisionChain_cons hS₀ hfront (htail_chain m' hm'_lt)⟩
  obtain ⟨d, hd⟩ := hS₀_to_Ck
  obtain ⟨j, _, hj_sub⟩ := exists_subdivisionLayer_of_hasSubdivisionChain (hC_mem (Fin.last k)) hd
  exact mem_iUnion.mpr ⟨j, hj_sub hz_Ck⟩

/-- Every point of `⋃₀ 𝒮` lies in some `SubdivisionLayer 𝒮 S₀ j` when `S₀` is the unique piece
of `𝒮` containing `z₀`. -/
theorem sUnion_subset_iUnion_subdivisionLayer_of_unique {Ω : Set E} {𝒮 : Set (Set E)}
    {S₀ : Set E} {z₀ : E} (hvalid : IsValidSubdivision Ω 𝒮) (hS₀ : S₀ ∈ 𝒮) (hz₀ : z₀ ∈ S₀)
    (huniq : ∀ S ∈ 𝒮, z₀ ∈ S → S = S₀) :
    ⋃₀ 𝒮 ⊆ ⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j := by
  intro z hz
  obtain ⟨k, C, hC_mem, hz₀_C0, hz_Ck, hC_step⟩ :=
    hvalid.2.2.2.2 z₀ (mem_sUnion_of_mem hz₀ hS₀) z hz
  have h0 : C 0 = S₀ := huniq (C 0) (hC_mem 0) hz₀_C0
  have hchain : HasSubdivisionChain 𝒮 S₀ (C (Fin.last k)) k :=
    ⟨C, hC_mem, h0, rfl, hC_step⟩
  obtain ⟨j, _, hj_sub⟩ :=
    exists_subdivisionLayer_of_hasSubdivisionChain (hC_mem (Fin.last k)) hchain
  exact mem_iUnion.mpr ⟨j, hj_sub hz_Ck⟩

/-- Pointwise bound on quasihyperbolic distance from a base piece `S₀` in a generalized Whitney
subdivision: for `z ∈ SubdivisionLayer 𝒮 S₀ j`, `quasihyperbolicDist Ω z z₀ ≤ 2 * M * (j + 1)`. -/
theorem quasihyperbolicDist_le_of_mem_subdivisionLayer {Ω : Set E} {𝒮 : Set (Set E)} {M : ℝ}
    {S₀ : Set E} {z₀ : E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩc : Ωᶜ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hGW : IsGeneralizedWhitneySubdivision Ω 𝒮 M)
    (hz₀ : z₀ ∈ S₀) {j : ℕ} {z : E} (hz : z ∈ SubdivisionLayer 𝒮 S₀ j) :
    quasihyperbolicDist Ω z z₀ ≤ 2 * M * (j + 1 : ℝ) := by
  rw [mem_subdivisionLayer_iff] at hz
  obtain ⟨S, hS, ⟨⟨C, hC_mem, hC0, hClast, hCstep⟩, _⟩, hzS⟩ := hz
  have hbound := quasihyperbolicDist_le_sum_of_validSubdivision' hΩ_open hΩ_conn hΩc hΩ_bdd
    hGW.1 C hC_mem (hC0.symm ▸ hz₀) (hClast.symm ▸ hzS) hCstep
  have hterm : ∀ i : Fin (j + 1),
      subdivisionDiam (C i) / subdivisionBoundaryDist Ω (C i) ≤ M := fun i ↦ by
    have hCi := hC_mem i
    obtain ⟨zh, hzh, _⟩ := hGW.1.2.1 (C i) hCi
    have hpos : 0 < subdivisionBoundaryDist Ω (C i) :=
      subdivisionBoundaryDist_pos hΩ_open hΩc hΩ_bdd (hGW.1.1 (C i) hCi).1
        (hGW.1.1 (C i) hCi).2 ⟨zh, hzh⟩
    exact (div_le_iff₀ hpos).mpr (hGW.2.2 (C i) hCi)
  calc quasihyperbolicDist Ω z z₀
    _ ≤ 2 * ∑ i : Fin (j + 1), subdivisionDiam (C i) / subdivisionBoundaryDist Ω (C i) := hbound
    _ ≤ 2 * ∑ _i : Fin (j + 1), M := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le_two
    _ = 2 * M * (j + 1 : ℝ) := by simp [Finset.sum_const]; ring

/-- Core integral inequality from layer covering. -/
private lemma lintegral_quasihyperbolicDist_rpow_le_of_iUnion_layer {Ω : Set E} {𝒮 : Set (Set E)}
    {M : ℝ} {S₀ : Set E} {z₀ : E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩc : Ωᶜ.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hGW : IsGeneralizedWhitneySubdivision Ω 𝒮 M) (hz₀ : z₀ ∈ S₀)
    (hcov : ⋃₀ 𝒮 ⊆ ⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume ≤
      ENNReal.ofReal ((2 * M) ^ s) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j) := by
  have hM_nn : 0 ≤ M := hGW.2.1
  have h2M_nn : 0 ≤ 2 * M := by linarith
  have hΩ_sub : Ω ⊆ (Ω \ ⋃₀ 𝒮) ∪ ⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j := fun z hz ↦ by
    by_cases hzs : z ∈ ⋃₀ 𝒮
    · exact Or.inr (hcov hzs)
    · exact Or.inl ⟨hz, hzs⟩
  have hdiff_zero : (volume : Measure E) (Ω \ ⋃₀ 𝒮) = 0 := hGW.1.2.2.2.1
  have hstep_union :
      ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume ≤
        ∫⁻ z in ⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j,
          ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume := by
    refine (lintegral_mono_set hΩ_sub).trans ?_
    refine (lintegral_union_le _ _ _).trans_eq ?_
    simp [Measure.restrict_eq_zero.2 hdiff_zero]
  have hlayer : ∀ j : ℕ,
      ∫⁻ z in SubdivisionLayer 𝒮 S₀ j,
        ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume ≤
        ENNReal.ofReal ((2 * M) ^ s) *
          (ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j)) := fun j ↦ by
    have hj1_nn : (0 : ℝ) ≤ (j + 1 : ℝ) := by positivity
    have hpt : ∀ z ∈ SubdivisionLayer 𝒮 S₀ j,
        ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ≤
          ENNReal.ofReal ((2 * M) ^ s) * ENNReal.ofReal ((j + 1 : ℝ) ^ s) := fun z hz ↦ by
      have hk := quasihyperbolicDist_le_of_mem_subdivisionLayer
        hΩ_open hΩ_conn hΩc hΩ_bdd hGW hz₀ hz
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h2M_nn _), ← Real.mul_rpow h2M_nn hj1_nn,
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h2M_nn hj1_nn) hs.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk) hs.le
    calc ∫⁻ z in SubdivisionLayer 𝒮 S₀ j,
          ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume
      _ ≤ ∫⁻ _ in SubdivisionLayer 𝒮 S₀ j,
            ENNReal.ofReal ((2 * M) ^ s) * ENNReal.ofReal ((j + 1 : ℝ) ^ s) ∂volume :=
          setLIntegral_mono measurable_const hpt
      _ = (ENNReal.ofReal ((2 * M) ^ s) * ENNReal.ofReal ((j + 1 : ℝ) ^ s)) *
            volume (SubdivisionLayer 𝒮 S₀ j) := setLIntegral_const _ _
      _ = ENNReal.ofReal ((2 * M) ^ s) *
            (ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j)) := by ring
  calc ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume
    _ ≤ ∫⁻ z in ⋃ j : ℕ, SubdivisionLayer 𝒮 S₀ j,
          ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume := hstep_union
    _ ≤ ∑' j : ℕ, ∫⁻ z in SubdivisionLayer 𝒮 S₀ j,
          ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 * M) ^ s) *
          (ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j)) :=
        tsum_le_tsum hlayer
    _ = ENNReal.ofReal ((2 * M) ^ s) *
          ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j) :=
        ENNReal.tsum_mul_left

/-- Integral bound for `quasihyperbolicDist` over a generalized Whitney subdivision under the
non-degeneracy condition `0 < volume S₀`. -/
theorem lintegral_quasihyperbolicDist_rpow_le_of_whitney
    {Ω : Set E} {𝒮 : Set (Set E)} {M : ℝ} {S₀ : Set E} {z₀ : E} {s : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩc : Ωᶜ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hGW : IsGeneralizedWhitneySubdivision Ω 𝒮 M)
    (hS₀ : S₀ ∈ 𝒮) (hz₀ : z₀ ∈ S₀) (hS₀_pos : 0 < (volume : Measure E) S₀) (hs : 0 < s) :
    ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume ≤
      ENNReal.ofReal ((2 * M) ^ s) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j) :=
  lintegral_quasihyperbolicDist_rpow_le_of_iUnion_layer hΩ_open hΩ_conn hΩc hΩ_bdd hGW hz₀
    (sUnion_subset_iUnion_subdivisionLayer_of_volume_pos hGW.1 hS₀ hz₀ hS₀_pos) hs

/-- Variant of the integral bound when `S₀` is the unique piece of `𝒮` containing `z₀`. -/
theorem lintegral_quasihyperbolicDist_rpow_le_of_whitney_of_unique
    {Ω : Set E} {𝒮 : Set (Set E)} {M : ℝ} {S₀ : Set E} {z₀ : E} {s : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩc : Ωᶜ.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) (hGW : IsGeneralizedWhitneySubdivision Ω 𝒮 M)
    (hS₀ : S₀ ∈ 𝒮) (hz₀ : z₀ ∈ S₀) (huniq : ∀ S ∈ 𝒮, z₀ ∈ S → S = S₀) (hs : 0 < s) :
    ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume ≤
      ENNReal.ofReal ((2 * M) ^ s) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ s) * volume (SubdivisionLayer 𝒮 S₀ j) :=
  lintegral_quasihyperbolicDist_rpow_le_of_iUnion_layer hΩ_open hΩ_conn hΩc hΩ_bdd hGW hz₀
    (sUnion_subset_iUnion_subdivisionLayer_of_unique hGW.1 hS₀ hz₀ huniq) hs

end GeneralizedWhitney

end Papers.arxiv_2207_08039

end

