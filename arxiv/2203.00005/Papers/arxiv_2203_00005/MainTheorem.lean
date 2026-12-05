module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Tsirivas, "Uniform convergence of
   translation operators", arXiv:2203.00005, https://arxiv.org/abs/2203.00005. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00005.Costakis
public import Papers.arxiv_2203_00005.Lemmas

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Sequences

/-!
# Main Theorem, Orbit Identities, and Sharpness Witnesses for `arXiv:2203.00005v1`

This module completes the formalization of Nikolaos Tsirivas, *Uniform convergence of translation
operators*, `arXiv:2203.00005v1`, under standard Lean axioms:

1. **Taylor origin vanishing and minimal non-vanishing derivative order**:
   `isConstantEntire_of_forall_iteratedDeriv_zero`, `eq_zero_of_forall_iteratedDeriv_zero`, and
   `exists_min_pos_iteratedDeriv_zero_ne_zero` show that any non-constant entire function vanishing
   at `0` possesses a smallest positive order `ν₀ ≥ 1` with `iteratedDeriv (ν₀ - 1) G 0 = 0` and
   `iteratedDeriv ν₀ G 0 ≠ 0`.
2. **Main non-existence theorem and sharp dichotomy**:
   `uniformTransSet_eq_empty` and `entireUniformTransSet_eq_empty` (with `Filter.cocompact ℂ`
   counterparts) prove that `uniformTransSet lam θ G = ∅` whenever `∀ n, lam n ≠ 0`,
   `‖lam n‖ → +∞`, `θ ∈ (0, 1)`, and `G` is non-constant entire, yielding the sharp equivalence
   `entireUniformTransSet_nonempty_iff_mem_constantEntireSet`.
3. **Abstract metric convergence and Section 1 orbit / derived-set identities**:
   `not_exists_solution_compactOpenRho`, `exists_solution_compactOpenRho_iff_mem_constantEntireSet`,
   `constTimeLift_notMem_derivedSet_arcOrbit`,
   `iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq`, `arcOrbit_inter_derivedSet_eq_empty`,
   and `orbit_and_derivedSet_identities`.
4. **Concrete intended-domain non-vacuity and hypothesis-sharpness witnesses**:
   `intendedDomain_witness_nonempty_and_obstruction`, `uniformTransSet_nonempty_at_theta_zero`,
   `uniformTransSet_nonempty_of_periodic_shift`, and `uniformTransSet_nonempty_of_zero_term`.

## Main declarations

* `Papers.arxiv_2203_00005.isConstantEntire_of_forall_iteratedDeriv_zero`,
  `Papers.arxiv_2203_00005.eq_zero_of_forall_iteratedDeriv_zero`,
  `Papers.arxiv_2203_00005.exists_min_pos_iteratedDeriv_zero_ne_zero`
* `Papers.arxiv_2203_00005.uniformTransSet_eq_empty`,
  `Papers.arxiv_2203_00005.uniformTransSet_eq_empty_cocompact`,
  `Papers.arxiv_2203_00005.entireUniformTransSet_eq_empty`,
  `Papers.arxiv_2203_00005.entireUniformTransSet_eq_empty_cocompact`,
  `Papers.arxiv_2203_00005.entireUniformTransSet_nonempty_iff_mem_constantEntireSet`
* `Papers.arxiv_2203_00005.not_exists_solution_compactOpenRho`,
  `Papers.arxiv_2203_00005.exists_solution_compactOpenRho_iff_mem_constantEntireSet`,
  `Papers.arxiv_2203_00005.constTimeLift_notMem_derivedSet_arcOrbit`,
  `Papers.arxiv_2203_00005.iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq`,
  `Papers.arxiv_2203_00005.arcOrbit_inter_derivedSet_eq_empty`,
  `Papers.arxiv_2203_00005.orbit_and_derivedSet_identities`
* `Papers.arxiv_2203_00005.intendedDomain_witness_nonempty_and_obstruction`,
  `Papers.arxiv_2203_00005.uniformTransSet_nonempty_at_theta_zero`,
  `Papers.arxiv_2203_00005.uniformTransSet_nonempty_of_periodic_shift`,
  `Papers.arxiv_2203_00005.uniformTransSet_nonempty_of_zero_term`

## Source correspondence

In `main.tex`:

* Abstract (lines 136–146): `not_exists_solution_compactOpenRho`,
  `exists_solution_compactOpenRho_iff_mem_constantEntireSet`, `abstract_dichotomy_compactOpenRho`.
*  (lines 218–239): `constTimeLift_notMem_derivedSet_arcOrbit`,
  `iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq`, `arcOrbit_inter_derivedSet_eq_empty`,
  `orbit_and_derivedSet_identities`.
*  (lines 1061–1133): `isConstantEntire_of_forall_iteratedDeriv_zero`,
  `eq_zero_of_forall_iteratedDeriv_zero`, `exists_min_pos_iteratedDeriv_zero_ne_zero`,
  `uniformTransSet_eq_empty`, `entireUniformTransSet_eq_empty`,
  `entireUniformTransSet_nonempty_iff_mem_constantEntireSet`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2203_00005

/-! ### Section 1: Taylor Origin Vanishing and Minimal Non-Vanishing Derivative Order -/

section TaylorOrigin

/-- If an entire function `G : ℂ → ℂ` satisfies `iteratedDeriv ν G 0 = 0` for all `ν ≥ 1`, then
`G` is constant everywhere (`G z = G 0`). -/
theorem isConstantEntire_of_forall_iteratedDeriv_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hderiv : ∀ ν : ℕ, 1 ≤ ν → iteratedDeriv ν G 0 = 0) :
    IsConstantEntire G := by
  refine ⟨G 0, fun z ↦ ?_⟩
  have htaylor := Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hG
  have hsingle :
      ∑' ν : ℕ, ((Nat.factorial ν : ℂ)⁻¹ * iteratedDeriv ν G 0 * (z - 0) ^ ν) = G 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro ν hν
      have hν_ge : 1 ≤ ν := Nat.pos_of_ne_zero hν
      simp [hderiv ν hν_ge]
  exact htaylor.symm.trans hsingle

/-- Characterization of constant entire functions via vanishing of all positive-order derivatives at
the origin. -/
theorem isConstantEntire_iff_forall_iteratedDeriv_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    IsConstantEntire G ↔ ∀ ν : ℕ, 1 ≤ ν → iteratedDeriv ν G 0 = 0 := by
  constructor
  · rintro ⟨c, hc⟩ ν hν
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hν)
    have hGc : G = fun _ : ℂ ↦ c := funext hc
    have hderiv0 : deriv G = fun _ : ℂ ↦ (0 : ℂ) := by
      rw [hGc]
      funext w
      exact deriv_const w c
    rw [iteratedDeriv_succ', hderiv0]
    exact iteratedDeriv_const_zero (x := (0 : ℂ))
  · exact isConstantEntire_of_forall_iteratedDeriv_zero hG

/-- If an entire function `G : ℂ → ℂ` has `iteratedDeriv ν G 0 = 0` for all `ν : ℕ`, then `G`
vanishes identically on `ℂ`. -/
theorem eq_zero_of_forall_iteratedDeriv_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hderiv : ∀ ν : ℕ, iteratedDeriv ν G 0 = 0) (z : ℂ) : G z = 0 := by
  obtain ⟨c, hc⟩ := isConstantEntire_of_forall_iteratedDeriv_zero hG fun ν _ ↦ hderiv ν
  have h0 : G 0 = 0 := by simpa only [iteratedDeriv_zero] using hderiv 0
  rw [hc z, ← hc 0, h0]

/-- Every non-constant entire function `G : ℂ → ℂ` vanishing at `0` admits a smallest positive
order `ν₀ ≥ 1` with `iteratedDeriv (ν₀ - 1) G 0 = 0` and `iteratedDeriv ν₀ G 0 ≠ 0`. -/
theorem exists_min_pos_iteratedDeriv_zero_ne_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_nonconst : ¬ IsConstantEntire G) (hG0 : G 0 = 0) :
    ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧ iteratedDeriv (ν₀ - 1) G 0 = 0 ∧ iteratedDeriv ν₀ G 0 ≠ 0 := by
  classical
  have hex : ∃ ν : ℕ, 1 ≤ ν ∧ iteratedDeriv ν G 0 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hG_nonconst (isConstantEntire_of_forall_iteratedDeriv_zero hG hnone)
  let ν₀ : ℕ := Nat.find hex
  have hspec := Nat.find_spec hex
  have hprev : iteratedDeriv (ν₀ - 1) G 0 = 0 := by
    by_cases h1 : ν₀ = 1
    · rw [h1]
      simpa only [Nat.sub_self, iteratedDeriv_zero] using hG0
    · have hge : 1 ≤ ν₀ - 1 := by omega
      have hlt : ν₀ - 1 < ν₀ := by omega
      by_contra hne
      exact Nat.find_min hex hlt ⟨hge, hne⟩
  exact ⟨ν₀, hspec.1, hprev, hspec.2⟩

/-- Minimal-order reduction to a first-order non-vanishing derivative at `0`: for any non-constant
entire function `G` with `G 0 = 0`, some order `ν₀ ≥ 1` satisfies `iteratedDeriv (ν₀ - 1) G 0 = 0`
and `deriv (iteratedDeriv (ν₀ - 1) G) 0 ≠ 0`. -/
theorem exists_min_pos_iteratedDeriv_deriv_ne_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_nonconst : ¬ IsConstantEntire G) (hG0 : G 0 = 0) :
    ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧
      iteratedDeriv (ν₀ - 1) G 0 = 0 ∧ deriv (iteratedDeriv (ν₀ - 1) G) 0 ≠ 0 := by
  obtain ⟨ν₀, hν₀_pos, hprev, hne⟩ :=
    exists_min_pos_iteratedDeriv_zero_ne_zero hG hG_nonconst hG0
  refine ⟨ν₀, hν₀_pos, hprev, ?_⟩
  rwa [← iteratedDeriv_succ, Nat.sub_add_cancel hν₀_pos]

end TaylorOrigin

/-! ### Section 2: Main Non-Existence Result and Sharp Dichotomy -/

section MainNonExistence

private lemma uniformTransSet_eq_empty_of_apply_zero
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_nonconst : ¬ IsConstantEntire G) (hG0 : G 0 = 0) :
    uniformTransSet lam θ G = ∅ := by
  obtain ⟨ν₀, hν₀_pos, hprev, hderiv_ne⟩ :=
    exists_min_pos_iteratedDeriv_deriv_ne_zero hG hG_nonconst hG0
  have h_empty : uniformTransSet lam θ (iteratedDeriv (ν₀ - 1) G) = ∅ :=
    uniformTransSet_eq_empty_of_apply_zero_of_deriv_zero_ne_zero hlam_ne hlam_lim hθ
      (differentiable_iteratedDeriv hG (ν₀ - 1)) hprev hderiv_ne
  rw [Set.eq_empty_iff_forall_notMem]
  intro f hf
  have hmem := mem_uniformTransSet_iteratedDeriv hθ.1 hG hf (ν₀ - 1)
  rw [h_empty] at hmem
  exact Set.notMem_empty _ hmem

/-- **Main non-existence theorem**: if `lam : ℕ → ℂ` consists of nonzero terms with
`‖lam n‖ → +∞`, `θ ∈ (0, 1)`, and `G : ℂ → ℂ` is a non-constant entire function, then
`uniformTransSet lam θ G = ∅`. -/
theorem uniformTransSet_eq_empty {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_nonconst : ¬ IsConstantEntire G) :
    uniformTransSet lam θ G = ∅ := by
  by_cases hG0 : G 0 = 0
  · exact uniformTransSet_eq_empty_of_apply_zero hlam_ne hlam_lim hθ hG hG_nonconst hG0
  · let g : ℂ → ℂ := fun z ↦ G z - G 0
    have hg : Differentiable ℂ g := hG.sub_const (G 0)
    have hg_nonconst : ¬ IsConstantEntire g := by
      rintro ⟨c, hc⟩
      apply hG_nonconst
      refine ⟨c + G 0, fun z ↦ ?_⟩
      exact sub_eq_iff_eq_add.mp (hc z)
    have hg0 : g 0 = 0 := sub_self (G 0)
    have h_empty : uniformTransSet lam θ g = ∅ :=
      uniformTransSet_eq_empty_of_apply_zero hlam_ne hlam_lim hθ hg hg_nonconst hg0
    rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hf_diff, m, hm_range, hm_lim⟩ := hf
    let F : ℂ → ℂ := fun z ↦ f z - G 0
    have hF_diff : Differentiable ℂ F := hf_diff.sub_const (G 0)
    have hF_lim : HasArcUniformLimit m θ F g := by
      intro L hL
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hm_lim L hL) ε hε] with n hn p hp
      simpa only [F, g, dist_sub_right] using hn p hp
    have hF_mem : F ∈ uniformTransSet lam θ g := ⟨hF_diff, m, hm_range, hF_lim⟩
    rw [h_empty] at hF_mem
    exact Set.notMem_empty _ hF_mem

/-- Cocompact-convergence variant of `uniformTransSet_eq_empty`. -/
theorem uniformTransSet_eq_empty_cocompact {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_nonconst : ¬ IsConstantEntire G) :
    uniformTransSet lam θ G = ∅ :=
  uniformTransSet_eq_empty hlam_ne (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ hG
    hG_nonconst

/-- Bundled `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` form of the main non-existence theorem:
for every non-constant entire function `G ∉ constantEntireSet`, `entireUniformTransSet lam θ G = ∅`.
-/
theorem entireUniformTransSet_eq_empty {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∉ constantEntireSet) :
    entireUniformTransSet lam θ G = ∅ :=
  entireUniformTransSet_eq_empty_iff.mpr <|
    uniformTransSet_eq_empty hlam_ne hlam_lim hθ
      (TauCeti.HolomorphicFunctions.differentiable_extend G)
      (fun hc ↦ hG (mem_constantEntireSet_iff_isConstantEntire_extend.mpr hc))

/-- Cocompact-convergence variant of `entireUniformTransSet_eq_empty`. -/
theorem entireUniformTransSet_eq_empty_cocompact {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∉ constantEntireSet) :
    entireUniformTransSet lam θ G = ∅ :=
  entireUniformTransSet_eq_empty hlam_ne (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ
    hG

/-- **Sharp dichotomy for uniform arc-translate limits**: under `∀ n, lam n ≠ 0`,
`‖lam n‖ → +∞`, and `θ ∈ (0, 1)`, `entireUniformTransSet lam θ G` is nonempty if and only if
`G ∈ constantEntireSet`. -/
theorem entireUniformTransSet_nonempty_iff_mem_constantEntireSet
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    (entireUniformTransSet lam θ G).Nonempty ↔ G ∈ constantEntireSet := by
  constructor
  · intro hne
    by_contra hnc
    rw [entireUniformTransSet_eq_empty hlam_ne hlam_lim hθ hnc] at hne
    exact Set.not_nonempty_empty hne
  · intro hconst
    exact (infinite_entireUniformTransSet_of_mem_constantEntireSet hlam_lim hθ hconst).nonempty

/-- Cocompact-convergence variant of `entireUniformTransSet_nonempty_iff_mem_constantEntireSet`.
-/
theorem entireUniformTransSet_nonempty_iff_mem_constantEntireSet_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    (entireUniformTransSet lam θ G).Nonempty ↔ G ∈ constantEntireSet :=
  entireUniformTransSet_nonempty_iff_mem_constantEntireSet hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ

/-- Dual characterization of emptiness for `entireUniformTransSet`. -/
theorem entireUniformTransSet_eq_empty_iff_notMem_constantEntireSet
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    entireUniformTransSet lam θ G = ∅ ↔ G ∉ constantEntireSet := by
  rw [← Set.not_nonempty_iff_eq_empty,
    entireUniformTransSet_nonempty_iff_mem_constantEntireSet hlam_ne hlam_lim hθ]

/-- Unbundled sharp dichotomy: for an entire function `G : ℂ → ℂ`, `uniformTransSet lam θ G` is
nonempty if and only if `G` is constant. -/
theorem uniformTransSet_nonempty_iff_isConstantEntire
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    (uniformTransSet lam θ G).Nonempty ↔ IsConstantEntire G := by
  let G' : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) :=
    TauCeti.HolomorphicFunctions.ofEntire G hG
  have hG'_ext : TauCeti.HolomorphicFunctions.extend G' = G :=
    funext (TauCeti.HolomorphicFunctions.extend_ofEntire G hG)
  have hne_iff : (uniformTransSet lam θ G).Nonempty ↔
      (entireUniformTransSet lam θ G').Nonempty := by
    simp only [Set.nonempty_iff_ne_empty, ne_eq, ← hG'_ext, entireUniformTransSet_eq_empty_iff]
  rw [hne_iff, entireUniformTransSet_nonempty_iff_mem_constantEntireSet hlam_ne hlam_lim hθ,
    mem_constantEntireSet_iff_isConstantEntire_extend, hG'_ext]

end MainNonExistence

/-! ### Section 3: Abstract Metric Convergence and Orbit / Derived-Set Identities -/

section AbstractAndOrbits

/-- **Abstract metric non-existence theorem**: for `∀ n, lam n ≠ 0`, `‖lam n‖ → +∞`, `θ ∈ (0, 1)`,
and a non-constant entire function `f ∉ constantEntireSet`, there is no pair `(x, y)` consisting
of an entire function `x` and a strictly increasing sequence `y : ℕ → ℕ` such that
`compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f) → 0`. -/
theorem not_exists_solution_compactOpenRho {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hf : f ∉ constantEntireSet) :
    ¬ ∃ (x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) (y : ℕ → ℕ),
        StrictMono y ∧
          Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f))
            atTop (𝓝 0) := by
  rintro ⟨x, y, -, hrho⟩
  have htend :
      Tendsto (fun n ↦ arcTransOp θ lam (y n) x) atTop (𝓝 (constTimeLift θ f)) :=
    tendsto_compactOpenRho_zero_iff_tendsto.mp hrho
  have harc :
      HasArcUniformLimit (fun n ↦ lam (y n)) θ
        (TauCeti.HolomorphicFunctions.extend x) (TauCeti.HolomorphicFunctions.extend f) :=
    tendsto_arcTransOp_constTimeLift_iff_hasArcUniformLimit.mp htend
  have hx_mem : x ∈ entireUniformTransSet lam θ f :=
    mem_entireUniformTransSet_iff.mpr ⟨fun n ↦ lam (y n), fun n ↦ ⟨y n, rfl⟩, harc⟩
  rw [entireUniformTransSet_eq_empty hlam_ne hlam_lim hθ hf] at hx_mem
  exact Set.notMem_empty _ hx_mem

/-- Cocompact-convergence variant of `not_exists_solution_compactOpenRho`. -/
theorem not_exists_solution_compactOpenRho_cocompact {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hf : f ∉ constantEntireSet) :
    ¬ ∃ (x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) (y : ℕ → ℕ),
        StrictMono y ∧
          Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f))
            atTop (𝓝 0) :=
  not_exists_solution_compactOpenRho hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ hf

/-- **Abstract metric dichotomy**: the equation
`compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f) → 0` has a solution `(x, y)`
with `StrictMono y` if and only if `f ∈ constantEntireSet`. -/
theorem exists_solution_compactOpenRho_iff_mem_constantEntireSet
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    (∃ (x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) (y : ℕ → ℕ),
        StrictMono y ∧
          Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f))
            atTop (𝓝 0)) ↔
      f ∈ constantEntireSet := by
  constructor
  · intro hex
    by_contra hf
    exact not_exists_solution_compactOpenRho hlam_ne hlam_lim hθ hf hex
  · intro hf
    obtain ⟨x, hx⟩ :=
      (infinite_solutions_compactOpenRho_of_mem_constantEntireSet hlam_ne hlam_lim hθ hf).nonempty
    exact ⟨x, hx⟩

/-- Cocompact-convergence variant of `exists_solution_compactOpenRho_iff_mem_constantEntireSet`.
-/
theorem exists_solution_compactOpenRho_iff_mem_constantEntireSet_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    (∃ (x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) (y : ℕ → ℕ),
        StrictMono y ∧
          Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f))
            atTop (𝓝 0)) ↔
      f ∈ constantEntireSet :=
  exists_solution_compactOpenRho_iff_mem_constantEntireSet hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ

/-- **Combined abstract dichotomy**: no solution `(x, y)` exists for non-constant targets `f`,
whereas infinitely many entire solutions `x` exist whenever `f ∈ constantEntireSet`. -/
theorem abstract_dichotomy_compactOpenRho
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    (f ∉ constantEntireSet →
      ¬ ∃ (x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) (y : ℕ → ℕ),
        StrictMono y ∧
          Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f))
            atTop (𝓝 0)) ∧
      (f ∈ constantEntireSet →
        {x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) |
          ∃ y : ℕ → ℕ, StrictMono y ∧
            Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ f))
              atTop (𝓝 0)}.Infinite) :=
  ⟨fun hf ↦ not_exists_solution_compactOpenRho hlam_ne hlam_lim hθ hf,
   fun hf ↦ infinite_solutions_compactOpenRho_of_mem_constantEntireSet hlam_ne hlam_lim hθ hf⟩

/-- **Accumulation-point non-membership**: for every non-constant entire function
`G ∉ constantEntireSet` and every entire function `f`, the constant-time lift `constTimeLift θ G`
is not an accumulation point of `arcOrbit θ lam f`. -/
theorem constTimeLift_notMem_derivedSet_arcOrbit
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∉ constantEntireSet)
    (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    constTimeLift θ G ∉ derivedSet (arcOrbit θ lam f) := by
  classical
  have : CompactSpace (Set.Icc (0 : ℝ) θ) := isCompact_iff_compactSpace.mp isCompact_Icc
  intro hacc
  have hcl : constTimeLift θ G ∈ closure (arcOrbit θ lam f \ {constTimeLift θ G}) :=
    mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp (mem_derivedSet.mp hacc))
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  choose k hk using fun j : ℕ ↦ mem_arcOrbit_iff.mp (hu_mem j).1
  have hk_tend : Tendsto (fun j ↦ arcTransOp θ lam (k j) f) atTop (𝓝 (constTimeLift θ G)) := by
    simpa only [hk] using hu_tend
  have harc :
      HasArcUniformLimit (fun j ↦ lam (k j)) θ
        (TauCeti.HolomorphicFunctions.extend f) (TauCeti.HolomorphicFunctions.extend G) :=
    tendsto_arcTransOp_constTimeLift_iff_hasArcUniformLimit.mp hk_tend
  have hf_mem : f ∈ entireUniformTransSet lam θ G :=
    mem_entireUniformTransSet_iff.mpr ⟨fun j ↦ lam (k j), fun j ↦ ⟨k j, rfl⟩, harc⟩
  rw [entireUniformTransSet_eq_empty hlam_ne hlam_lim hθ hG] at hf_mem
  exact Set.notMem_empty _ hf_mem

/-- Cocompact-convergence variant of `constTimeLift_notMem_derivedSet_arcOrbit`. -/
theorem constTimeLift_notMem_derivedSet_arcOrbit_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∉ constantEntireSet)
    (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    constTimeLift θ G ∉ derivedSet (arcOrbit θ lam f) :=
  constTimeLift_notMem_derivedSet_arcOrbit hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ hG f

/-- **Derived-set intersection identity**: the union of all derived sets
`derivedSet (arcOrbit θ lam f)` meets `liftedEntireRange θ` precisely along `liftedConstantSet θ`.
-/
theorem iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), derivedSet (arcOrbit θ lam f)) ∩
        liftedEntireRange θ =
      liftedConstantSet θ := by
  refine Set.Subset.antisymm ?_
    (liftedConstantSet_subset_iUnion_derivedSet_arcOrbit_inter hlam_ne hlam_lim hθ)
  rintro g ⟨hg_union, ⟨G, rfl⟩⟩
  obtain ⟨f, hf_acc⟩ := Set.mem_iUnion.mp hg_union
  by_cases hG : G ∈ constantEntireSet
  · exact ⟨G, hG, rfl⟩
  · exact False.elim (constTimeLift_notMem_derivedSet_arcOrbit hlam_ne hlam_lim hθ hG f hf_acc)

/-- Cocompact-convergence variant of `iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq`. -/
theorem iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), derivedSet (arcOrbit θ lam f)) ∩
        liftedEntireRange θ =
      liftedConstantSet θ :=
  iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq hlam_ne
    (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ

/-- **Orbit-derived-set disjointness for non-constant entire functions**: whenever
`‖lam n‖ → +∞`, `θ ∈ (0, 1)`, and `f ∉ constantEntireSet`, the orbit `arcOrbit θ lam f` is
disjoint from its derived set `derivedSet (arcOrbit θ lam f)`. -/
theorem arcOrbit_inter_derivedSet_eq_empty
    {lam : ℕ → ℂ} (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hf : f ∉ constantEntireSet) :
    arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨μ, hμ_ne, hμ_lim, hf_mem⟩ :=
    exists_mem_entireUniformTransSet_of_mem_arcOrbit_inter_derivedSet hlam_lim hg
  rw [entireUniformTransSet_eq_empty hμ_ne hμ_lim hθ hf] at hf_mem
  exact Set.notMem_empty _ hf_mem

/-- Cocompact-convergence variant of `arcOrbit_inter_derivedSet_eq_empty`. -/
theorem arcOrbit_inter_derivedSet_eq_empty_cocompact
    {lam : ℕ → ℂ} (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hf : f ∉ constantEntireSet) :
    arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f) = ∅ :=
  arcOrbit_inter_derivedSet_eq_empty (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ hf

/-- **Combined orbit and derived-set identities**: for `∀ n, lam n ≠ 0`, `‖lam n‖ → +∞`, and
`θ ∈ (0, 1)`, both `(⋃ f, arcOrbit θ lam f) ∩ liftedEntireRange θ` and
`(⋃ f, derivedSet (arcOrbit θ lam f)) ∩ liftedEntireRange θ` equal `liftedConstantSet θ`, while
`arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f) = ∅` for every non-constant `f`. -/
theorem orbit_and_derivedSet_identities
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ((⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), arcOrbit θ lam f) ∩
        liftedEntireRange θ = liftedConstantSet θ) ∧
      ((⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), derivedSet (arcOrbit θ lam f)) ∩
          liftedEntireRange θ = liftedConstantSet θ) ∧
      (∀ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), f ∉ constantEntireSet →
        arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f) = ∅) :=
  ⟨iUnion_arcOrbit_inter_liftedEntireRange_eq hlam_ne hθ.1,
   iUnion_derivedSet_arcOrbit_inter_liftedEntireRange_eq hlam_ne hlam_lim hθ,
   fun _ hf ↦ arcOrbit_inter_derivedSet_eq_empty hlam_lim hθ hf⟩

/-- Cocompact-convergence variant of `orbit_and_derivedSet_identities`. -/
theorem orbit_and_derivedSet_identities_cocompact
    {lam : ℕ → ℂ} (hlam_ne : ∀ n, lam n ≠ 0)
    (hlam_lim : Tendsto lam atTop (Filter.cocompact ℂ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ((⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), arcOrbit θ lam f) ∩
        liftedEntireRange θ = liftedConstantSet θ) ∧
      ((⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), derivedSet (arcOrbit θ lam f)) ∩
          liftedEntireRange θ = liftedConstantSet θ) ∧
      (∀ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), f ∉ constantEntireSet →
        arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f) = ∅) :=
  orbit_and_derivedSet_identities hlam_ne (tendsto_cocompact_iff_tendsto_norm_atTop.mp hlam_lim) hθ

end AbstractAndOrbits

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section WitnessesAndSharpness

/-- **Joint intended-domain non-vacuity witness**: for `lam n = n + 1`, `θ = 1 / 2`, the
transcendental entire function `G(z) = exp z`, and the polynomial `P(z) = z`, all hypotheses of the
main non-existence theorem hold simultaneously alongside emptiness of `entireUniformTransSet`,
infinitude of `costakisUniversalSet lam`, and orbit/derived-set disjointness. -/
theorem intendedDomain_witness_nonempty_and_obstruction :
    let lam : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
    let θ : ℝ := 1 / 2
    let G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) := TauCeti.HolomorphicFunctions.expFun 1
    let P : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) :=
      TauCeti.HolomorphicFunctions.ofPoly Polynomial.X
    (∀ n : ℕ, lam n ≠ 0) ∧
      Tendsto (fun n ↦ ‖lam n‖) atTop atTop ∧
      θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      G ∉ constantEntireSet ∧
      P ∉ constantEntireSet ∧
      entireUniformTransSet lam θ G = ∅ ∧
      entireUniformTransSet lam θ P = ∅ ∧
      (costakisUniversalSet lam).Infinite ∧
      arcOrbit θ lam G ∩ derivedSet (arcOrbit θ lam G) = ∅ := by
  intro lam θ G P
  have hlam_ne : ∀ n : ℕ, lam n ≠ 0 := fun n ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hlam_norm : (fun n : ℕ ↦ ‖lam n‖) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    funext n
    dsimp [lam]
    rw [Nat.cast_add, Nat.cast_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop := by
    rw [hlam_norm]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : G ∉ constantEntireSet := by
    rw [mem_constantEntireSet_iff_isConstantEntire_extend]
    have hderiv : deriv (TauCeti.HolomorphicFunctions.extend G) 0 ≠ 0 := by
      have hext : TauCeti.HolomorphicFunctions.extend G = fun z : ℂ ↦ Complex.exp z := by
        funext z
        simp [G]
      rw [hext, Complex.deriv_exp]
      exact Complex.exp_ne_zero 0
    exact not_isConstantEntire_of_deriv_ne_zero hderiv
  have hP : P ∉ constantEntireSet := by
    rw [mem_constantEntireSet_iff_isConstantEntire_extend]
    rintro ⟨c, hc⟩
    have h0 : (0 : ℂ) = c := by simpa [P] using hc 0
    have h1 : (1 : ℂ) = c := by simpa [P] using hc 1
    exact zero_ne_one (h0.trans h1.symm)
  exact ⟨hlam_ne, hlam_lim, hθ, hG, hP,
    entireUniformTransSet_eq_empty hlam_ne hlam_lim hθ hG,
    entireUniformTransSet_eq_empty hlam_ne hlam_lim hθ hP,
    infinite_costakisUniversalSet hlam_lim,
    arcOrbit_inter_derivedSet_eq_empty hlam_lim hθ hG⟩

/-- **Hypothesis sharpness at `θ = 0`**: the strict positivity condition `0 < θ` cannot be
relaxed to `θ = 0`. With `lam n = 2πi (n + 1)` (`lam n ≠ 0` and `‖lam n‖ → +∞`) and
`G(z) = exp z` (non-constant entire), periodicity of `Complex.exp` gives
`Complex.exp ∈ uniformTransSet lam 0 Complex.exp`. -/
theorem uniformTransSet_nonempty_at_theta_zero :
    let lam : ℕ → ℂ := fun n ↦ 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ)
    let G : ℂ → ℂ := Complex.exp
    (∀ n : ℕ, lam n ≠ 0) ∧
      Tendsto (fun n ↦ ‖lam n‖) atTop atTop ∧
      Differentiable ℂ G ∧
      ¬ IsConstantEntire G ∧
      G ∈ uniformTransSet lam 0 G ∧
      (uniformTransSet lam 0 G).Nonempty := by
  intro lam G
  have hlam_ne : ∀ n : ℕ, lam n ≠ 0 := fun n ↦
    mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hlam_norm : (fun n : ℕ ↦ ‖lam n‖) = fun n : ℕ ↦ (2 * Real.pi) * ((n : ℝ) + 1) := by
    funext n
    dsimp [lam]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Nat.cast_add, Nat.cast_one,
      show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop := by
    rw [hlam_norm]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity : 0 < 2 * Real.pi)
  have hG_diff : Differentiable ℂ G := Complex.differentiable_exp
  have hG_nonconst : ¬ IsConstantEntire G :=
    not_isConstantEntire_of_deriv_ne_zero (z₀ := 0) (by simp [G, Complex.deriv_exp])
  have hG_mem : G ∈ uniformTransSet lam 0 G := by
    refine ⟨hG_diff, lam, fun n ↦ ⟨n, rfl⟩, fun L _ ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨0, fun n _ p hp ↦ ?_⟩
    have hp1 : p.1 = 0 := le_antisymm hp.1.2 hp.1.1
    have harg : p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) =
        p.2 + ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      dsimp [lam]
      ring
    have heq : G (p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) = G p.2 := by
      dsimp [G]
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    simpa only [heq, dist_self] using hε
  exact ⟨hlam_ne, hlam_lim, hG_diff, hG_nonconst, hG_mem, ⟨G, hG_mem⟩⟩

/-- **Hypothesis sharpness when `‖lam n‖ → +∞` is dropped**: even with `∀ n, lam n ≠ 0` and
`θ = 1 / 2 ∈ (0, 1)`, dropping `‖lam n‖ → +∞` (taking `lam n = (n + 1)⁻¹`) allows the
non-constant entire function `G(z) = z` to satisfy `G ∈ uniformTransSet lam (1 / 2) G`. -/
theorem uniformTransSet_nonempty_of_periodic_shift :
    let lam : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹
    let θ : ℝ := 1 / 2
    let G : ℂ → ℂ := fun z ↦ z
    (∀ n : ℕ, lam n ≠ 0) ∧
      θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Differentiable ℂ G ∧
      ¬ IsConstantEntire G ∧
      G ∈ uniformTransSet lam θ G ∧
      (uniformTransSet lam θ G).Nonempty := by
  intro lam θ G
  have hlam_ne : ∀ n : ℕ, lam n ≠ 0 := fun n ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG_diff : Differentiable ℂ G := differentiable_id
  have hG_nonconst : ¬ IsConstantEntire G :=
    not_isConstantEntire_of_deriv_ne_zero (z₀ := 0) (by simp [G])
  have hG_mem : G ∈ uniformTransSet lam θ G := by
    refine ⟨hG_diff, lam, fun n ↦ ⟨n, rfl⟩, fun L _ ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
    refine eventually_atTop.mpr ⟨N, fun n hn p _ ↦ ?_⟩
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) =
          ((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hlam_norm : ‖lam n‖ = ((n : ℝ) + 1)⁻¹ := by
      dsimp [lam]
      rw [norm_inv, Nat.cast_add, Nat.cast_one,
        show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hdist : dist (G p.2)
        (G (p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)))) =
        ((n : ℝ) + 1)⁻¹ := by
      dsimp [G]
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, hexp_norm, mul_one, hlam_norm]
    rw [hdist]
    exact hN n hn
  exact ⟨hlam_ne, hθ, hG_diff, hG_nonconst, hG_mem, ⟨G, hG_mem⟩⟩

/-- **Hypothesis sharpness when `∀ n, lam n ≠ 0` is dropped**: even when `‖lam n‖ → +∞` and
`θ = 1 / 2 ∈ (0, 1)`, a single zero term `lam 0 = 0` lets `G(z) = z` lie in
`uniformTransSet lam (1 / 2) G` via the constant sequence `m n = lam 0 = 0`. -/
theorem uniformTransSet_nonempty_of_zero_term :
    let lam : ℕ → ℂ := fun n ↦ (n : ℂ)
    let θ : ℝ := 1 / 2
    let G : ℂ → ℂ := fun z ↦ z
    Tendsto (fun n ↦ ‖lam n‖) atTop atTop ∧
      θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Differentiable ℂ G ∧
      ¬ IsConstantEntire G ∧
      G ∈ uniformTransSet lam θ G ∧
      (uniformTransSet lam θ G).Nonempty := by
  intro lam θ G
  have hlam_norm : (fun n : ℕ ↦ ‖lam n‖) = fun n : ℕ ↦ (n : ℝ) := by
    funext n
    dsimp [lam]
    rw [Complex.norm_natCast]
  have hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop := by
    rw [hlam_norm]
    exact tendsto_natCast_atTop_atTop
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG_diff : Differentiable ℂ G := differentiable_id
  have hG_nonconst : ¬ IsConstantEntire G :=
    not_isConstantEntire_of_deriv_ne_zero (z₀ := 0) (by simp [G])
  have hG_mem : G ∈ uniformTransSet lam θ G := by
    refine ⟨hG_diff, fun _ ↦ 0, fun _ ↦ ⟨0, by simp [lam]⟩, fun L _ ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨0, fun n _ p _ ↦ ?_⟩
    simpa only [G, zero_mul, add_zero, dist_self] using hε
  exact ⟨hlam_lim, hθ, hG_diff, hG_nonconst, hG_mem, ⟨G, hG_mem⟩⟩

end WitnessesAndSharpness

end Papers.arxiv_2203_00005
