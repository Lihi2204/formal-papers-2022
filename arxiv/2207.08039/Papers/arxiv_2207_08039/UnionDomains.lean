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

public import Papers.arxiv_2207_08039.Basic

import TauCeti.MeasureTheory.Integral.Average

/-!
# Unions of Weighted $L^s(\mu)$-Averaging Domains

Formalization of Section 7 (, `domains.tex` lines 869--1015) of Shusen Ding,
Dylan Helliwell, Gavin Pandya, and Arya Yae, *Further Study on Domains and Quasihyperbolic
Distances*, `arXiv:2207.08039v1`, in Lean under standard Lean axioms.

## Scope and standing conventions

The domain-restricted $A_r(\Omega)$ weight condition (`domains.tex` lines 873--879, `1 < r`) is
formalized via the canonical carrier `MeasureTheory.IsMuckenhouptWeightOn μ r Ω w` with subset
restriction `isMuckenhouptWeightOn_mono`. Two complementary formalization routes are provided:
1. Following Section 7's quasihyperbolic proof verbatim for ambient $A_r(\mu)$ weights (`1 < r`),
   `isLsAveraging_union_of_nonempty_inter_of_isMuckenhouptWeight`,
   `isLsAveraging_finset_biUnion_of_isMuckenhouptWeight`,
   `isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight`, and
   `isLsAveraging_finset_biUnion_min_of_isMuckenhouptWeight` chain directly through
   `isLsAveraging_iff_setLAverage_quasihyperbolicDist_le`,
   `quasihyperbolicDist_union_le`, `setLAverage_quasihyperbolicDist_union_le`, and
   `setLAverage_rpow_quasihyperbolicDist_mono`.
2. Under the exact domain-local `IsMuckenhouptWeightOn μ r (...) w` hypothesis (`1 < r`) and the
   finite-measure invariant of `MeasureTheory.IsLsAveraging` (`ν Ω ≠ ∞`),
   `isLsAveraging_union_of_nonempty_inter`, `isLsAveraging_finset_biUnion`,
   `isLsAveraging_fin_iUnion`, `isLsAveraging_of_lt_exponent`, `isLsAveraging_finset_biUnion_min`,
   and `isLsAveraging_fin_iUnion_min` establish the union and exponent-monotonicity results
   (`1 ≤ t < s`, matching Section 2's `1 ≤ t`).

## Main declarations

* `Papers.arxiv_2207_08039.isMuckenhouptWeightOn_mono`: subset restriction of the domain-local
  $A_r(\Omega)$ weight condition (`1 < r`, `domains.tex` line 879).
* `Papers.arxiv_2207_08039.isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top`,
  `Papers.arxiv_2207_08039.isLsAveraging_iff_setLAverage_quasihyperbolicDist_le`: weighted
  quasihyperbolic integrability and normalized average characterizations of $L^s(\nu)$-averaging
  domains.
* `Papers.arxiv_2207_08039.quasihyperbolicDist_subset_le`: domain monotonicity of
  quasihyperbolic distance.
* `Papers.arxiv_2207_08039.quasihyperbolicDistExt`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_union_le`,
  `Papers.arxiv_2207_08039.setLAverage_quasihyperbolicDist_union_le`,
  `Papers.arxiv_2207_08039.isLsAveraging_union_of_nonempty_inter_of_isMuckenhouptWeight`,
  `Papers.arxiv_2207_08039.isLsAveraging_union_of_nonempty_inter`: zero-extended
  quasihyperbolic distance $k^*_i$, explicit normalized average estimate on $G_1 \cup G_2$, and
  binary overlapping union closure.
* `Papers.arxiv_2207_08039.isLsAveraging_finset_biUnion_of_isMuckenhouptWeight`,
  `Papers.arxiv_2207_08039.isLsAveraging_fin_iUnion_of_isMuckenhouptWeight`,
  `Papers.arxiv_2207_08039.isLsAveraging_finset_biUnion`,
  `Papers.arxiv_2207_08039.isLsAveraging_fin_iUnion`: connected finite union closure for
  $L^s(\nu)$-averaging domains.
* `Papers.arxiv_2207_08039.setLAverage_rpow_quasihyperbolicDist_mono`,
  `Papers.arxiv_2207_08039.isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight`,
  `Papers.arxiv_2207_08039.isLsAveraging_of_lt_exponent`: Hölder monotonicity of normalized
  quasihyperbolic averages (, $0 < t < s$) and exponent monotonicity
  (, $1 \le t < s$).
* `Papers.arxiv_2207_08039.not_isLsAveraging_unitBall_half`,
  `Papers.arxiv_2207_08039.exists_counterexample_ltlscor_unitBall`: concrete counterexample on
  the planar unit ball showing that $t = 1/2$ violates the Section 2 lower bound $1 \le t$.
* `Papers.arxiv_2207_08039.isLsAveraging_finset_biUnion_min_of_isMuckenhouptWeight`,
  `Papers.arxiv_2207_08039.isLsAveraging_fin_iUnion_min_of_isMuckenhouptWeight`,
  `Papers.arxiv_2207_08039.isLsAveraging_finset_biUnion_min`,
  `Papers.arxiv_2207_08039.isLsAveraging_fin_iUnion_min`: mixed-exponent connected finite union
  closure at exponent $\min_i t_i$.

## Source correspondence

* Definition of $A_r(\Omega)$ and subset monotonicity (`domains.tex` lines 873--879):
  `MeasureTheory.IsMuckenhouptWeightOn`, `isMuckenhouptWeightOn_mono`.
* Lemma  (`domains.tex` lines 883--892):
  `isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top`,
  `isLsAveraging_iff_setLAverage_quasihyperbolicDist_le`.
* Equation  (`domains.tex` lines 900--902): `quasihyperbolicDist_subset_le`.
* Theorem  (`domains.tex` lines 894--979): `quasihyperbolicDistExt`,
  `quasihyperbolicDist_union_le`, `setLAverage_quasihyperbolicDist_union_le`,
  `isLsAveraging_union_of_nonempty_inter_of_isMuckenhouptWeight`,
  `isLsAveraging_union_of_nonempty_inter`.
* Theorem  (`domains.tex` lines 983--986):
  `isLsAveraging_finset_biUnion_of_isMuckenhouptWeight`,
  `isLsAveraging_fin_iUnion_of_isMuckenhouptWeight`, `isLsAveraging_finset_biUnion`,
  `isLsAveraging_fin_iUnion`.
* Equation  and Corollary  (`domains.tex` lines 988--1006):
  `setLAverage_rpow_quasihyperbolicDist_mono`,
  `isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight`, `isLsAveraging_of_lt_exponent`.
* Final mixed-exponent union theorem (`domains.tex` lines 1010--1014):
  `isLsAveraging_finset_biUnion_min_of_isMuckenhouptWeight`,
  `isLsAveraging_fin_iUnion_min_of_isMuckenhouptWeight`, `isLsAveraging_finset_biUnion_min`,
  `isLsAveraging_fin_iUnion_min`.

## Formalization Notes

* Corollary  (`domains.tex` line 1005) asserts $L^t(\mu)$-averaging for
  $0 < t < s$, whereas Section 2 (`domains.tex` line 75) defines $L^t(\mu)$-averaging domains
  only for $1 \le t < \infty$. Thus `isLsAveraging_of_lt_exponent` and
  `isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight` assume $1 \le t < s$; for $t = 1/2 < 2$,
  `not_isLsAveraging_unitBall_half` and `exists_counterexample_ltlscor_unitBall` show the literal
  $0 < t < s$ statement fails on the unit open ball in $\mathbb{R}^2$.
* The final theorem (`domains.tex` line 1011) writes $s_i > 0$, which automatically strengthens to
  $1 \le s_i$ under Section 2 so that $\min_i s_i \ge 1$ holds without extra hypotheses.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

section LocalMuckenhoupt

/-- Subset restriction of the domain-local Muckenhoupt $A_r$ condition: if
`IsMuckenhouptWeightOn μ r Ω w` and `G ⊆ Ω`, then `IsMuckenhouptWeightOn μ r G w`. -/
theorem isMuckenhouptWeightOn_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} {G Ω : Set X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeightOn μ r Ω w) (hsub : G ⊆ Ω) :
    IsMuckenhouptWeightOn μ r G w :=
  hw.mono hsub

end LocalMuckenhoupt

/-! ### 1. Weighted Quasihyperbolic Characterization -/

section WeightedCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A bounded connected open proper domain `Ω` is $L^s(\nu)$-averaging ($1 \le s$,
$\nu = w\,\mathrm{d}\mu$ with $w \in A_r(\mu)$, $1 < r$) if and only if
$\int_\Omega k(z, z_0; \Omega)^s\,\mathrm{d}\nu(z) < \infty$. -/
theorem isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω) :
    IsLsAveraging (μ.withDensity w) Ω s ↔
      ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂(μ.withDensity w) < ⊤ :=
  MeasureTheory.isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top hs hΩ_open hΩ_conn hΩ_bdd
    hΩ_compl hr hw hz₀

/-- Normalized $L^s(\nu)$-average characterization of weighted averaging domains: for a bounded
connected open proper domain `Ω` and $w \in A_r(\mu)$ ($1 < r$), `Ω` is $L^s(\nu)$-averaging
($1 \le s$) if and only if there exists `C : ℝ≥0` with `0 < C` bounding the normalized $L^s(\nu)$
quasihyperbolic average `(⨍⁻ z in Ω, k(z, z₀; Ω)^s ∂ν) ^ (1 / s) ≤ C`. -/
theorem isLsAveraging_iff_setLAverage_quasihyperbolicDist_le {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω) :
    IsLsAveraging (μ.withDensity w) Ω s ↔
      ∃ C : ℝ≥0, 0 < C ∧
        (⨍⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s
          ∂(μ.withDensity w)) ^ (1 / s) ≤ C := by
  let ν := μ.withDensity w
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨hνΩ_pos, hνΩ_top⟩ :=
    set_ball_subset_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_compl hr hw hz₀
  rw [isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top hs hΩ_open hΩ_conn hΩ_bdd hΩ_compl hr
    hw hz₀]
  constructor
  · intro hlt
    have havg_lt : (⨍⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν) ^ (1 / s) <
        ⊤ := by
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      rw [setLAverage_eq]
      exact (ENNReal.div_lt_top hlt.ne hνΩ_pos.ne').ne
    let A : ℝ≥0∞ :=
      (⨍⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν) ^ (1 / s)
    refine ⟨A.toNNReal + 1, add_pos_of_nonneg_of_pos zero_le one_pos, ?_⟩
    rw [← ENNReal.coe_toNNReal havg_lt.ne]
    exact_mod_cast le_self_add
  · rintro ⟨C, _, hC⟩
    have hrpow : ⨍⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν ≤
        (C : ℝ≥0∞) ^ s := by
      have hpow := ENNReal.rpow_le_rpow hC hs0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one] at hpow
    rw [setLAverage_eq] at hrpow
    have hmul := (ENNReal.div_le_iff_le_mul (.inl hνΩ_pos.ne') (.inl hνΩ_top.ne)).mp hrpow
    exact hmul.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.coe_ne_top) hνΩ_top)

end WeightedCharacterization

/-! ### 2. Subdomain Monotonicity and Binary Unions -/

section SubdomainAndBinaryUnion

/-- Quasihyperbolic distance decreases under open domain inclusion: if `D ⊆ G` are open with `D`
connected and `Gᶜ.Nonempty`, then `quasihyperbolicDist G z z₀ ≤ quasihyperbolicDist D z z₀` for
all `z, z₀ ∈ D`. -/
theorem quasihyperbolicDist_subset_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D G : Set E} (hD_open : IsOpen D) (hD_conn : IsConnected D) (hG_open : IsOpen G)
    (hGc : Gᶜ.Nonempty) (hDG : D ⊆ G) {z z₀ : E} (hz : z ∈ D) (hz₀ : z₀ ∈ D) :
    quasihyperbolicDist G z z₀ ≤ quasihyperbolicDist D z z₀ :=
  Metric.quasihyperbolicDist_mono_of_subset_of_isConnected hD_open hD_conn hG_open hGc hDG hz hz₀

/-- Extension of `z ↦ quasihyperbolicDist D z z₀` by `0` outside `D`. -/
noncomputable def quasihyperbolicDistExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (z₀ z : E) : ℝ :=
  D.indicator (fun w ↦ quasihyperbolicDist D w z₀) z

/-- Definitional unfolding of `quasihyperbolicDistExt`. -/
theorem quasihyperbolicDistExt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (z₀ z : E) :
    quasihyperbolicDistExt D z₀ z = D.indicator (fun w ↦ quasihyperbolicDist D w z₀) z :=
  rfl

/-- Evaluation of `quasihyperbolicDistExt` on points inside `D`. -/
@[simp, grind =]
theorem quasihyperbolicDistExt_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {z₀ z : E} (hz : z ∈ D) :
    quasihyperbolicDistExt D z₀ z = quasihyperbolicDist D z z₀ :=
  Set.indicator_of_mem hz _

/-- Evaluation of `quasihyperbolicDistExt` on points outside `D`. -/
@[simp, grind =]
theorem quasihyperbolicDistExt_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {z₀ z : E} (hz : z ∉ D) :
    quasihyperbolicDistExt D z₀ z = 0 :=
  Set.indicator_of_notMem hz _

/-- Nonnegativity of `quasihyperbolicDistExt`. -/
theorem quasihyperbolicDistExt_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (z₀ z : E) : 0 ≤ quasihyperbolicDistExt D z₀ z :=
  Set.indicator_nonneg (fun _ _ ↦ quasihyperbolicDist_nonneg _ _ _) _

private lemma measurable_quasihyperbolicDistExt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {D : Set E}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hDc : Dᶜ.Nonempty) {z₀ : E}
    (hz₀ : z₀ ∈ D) :
    Measurable (quasihyperbolicDistExt D z₀) := by
  have hcont := Metric.continuousOn_quasihyperbolicDist_right hD_open hD_conn hDc hz₀
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hU_open : IsOpen (D ∩ (fun z ↦ quasihyperbolicDist D z z₀) ⁻¹' U) :=
    hcont.isOpen_inter_preimage hD_open hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have heq : quasihyperbolicDistExt D z₀ ⁻¹' U =
        (D ∩ (fun z ↦ quasihyperbolicDist D z z₀) ⁻¹' U) ∪ Dᶜ := by
      ext z; by_cases hz : z ∈ D <;> simp [hz, h0]
    exact heq ▸ hU_open.measurableSet.union hD_open.measurableSet.compl
  · have heq : quasihyperbolicDistExt D z₀ ⁻¹' U =
        D ∩ (fun z ↦ quasihyperbolicDist D z z₀) ⁻¹' U := by
      ext z; by_cases hz : z ∈ D <;> simp [hz, h0]
    exact heq ▸ hU_open.measurableSet

/-- Pointwise upper bound for the quasihyperbolic distance on an overlapping union `G₁ ∪ G₂` in
terms of the zero-extended distances `quasihyperbolicDistExt G₁ z₀` and
`quasihyperbolicDistExt G₂ z₀`. -/
theorem quasihyperbolicDist_union_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G₁ G₂ : Set E} (hG₁_open : IsOpen G₁) (hG₁_conn : IsConnected G₁) (hG₂_open : IsOpen G₂)
    (hG₂_conn : IsConnected G₂) (hcompl : (G₁ ∪ G₂)ᶜ.Nonempty) {z₀ z : E} (hz₀₁ : z₀ ∈ G₁)
    (hz₀₂ : z₀ ∈ G₂) (hz : z ∈ G₁ ∪ G₂) :
    quasihyperbolicDist (G₁ ∪ G₂) z z₀ ≤
      quasihyperbolicDistExt G₁ z₀ z + quasihyperbolicDistExt G₂ z₀ z := by
  have hU_open := hG₁_open.union hG₂_open
  rcases hz with hz₁ | hz₂
  · calc quasihyperbolicDist (G₁ ∪ G₂) z z₀
      _ ≤ quasihyperbolicDist G₁ z z₀ := quasihyperbolicDist_subset_le hG₁_open hG₁_conn hU_open
            hcompl subset_union_left hz₁ hz₀₁
      _ = quasihyperbolicDistExt G₁ z₀ z := (quasihyperbolicDistExt_of_mem hz₁).symm
      _ ≤ quasihyperbolicDistExt G₁ z₀ z + quasihyperbolicDistExt G₂ z₀ z :=
          le_add_of_nonneg_right (quasihyperbolicDistExt_nonneg G₂ z₀ z)
  · calc quasihyperbolicDist (G₁ ∪ G₂) z z₀
      _ ≤ quasihyperbolicDist G₂ z z₀ := quasihyperbolicDist_subset_le hG₂_open hG₂_conn hU_open
            hcompl subset_union_right hz₂ hz₀₂
      _ = quasihyperbolicDistExt G₂ z₀ z := (quasihyperbolicDistExt_of_mem hz₂).symm
      _ ≤ quasihyperbolicDistExt G₁ z₀ z + quasihyperbolicDistExt G₂ z₀ z :=
          le_add_of_nonneg_left (quasihyperbolicDistExt_nonneg G₁ z₀ z)

/-- Explicit normalized $L^s(\nu)$-average bound on `G₁ ∪ G₂` via the zero extensions
`k*₁ = quasihyperbolicDistExt G₁ z₀` and `k*₂ = quasihyperbolicDistExt G₂ z₀`: if the
normalized averages of `k(·, z₀; Gᵢ)^s` over `G₁` and `G₂` are bounded by `C₁` and `C₂`
respectively, then the normalized $L^s(\nu)$ quasihyperbolic average on `G₁ ∪ G₂` is at most
`2 * (C₁ + C₂) ^ (1 / s)` for every `0 < s`. -/
theorem setLAverage_quasihyperbolicDist_union_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E)
    {G₁ G₂ : Set E} {s : ℝ} {z₀ : E} {C₁ C₂ : ℝ≥0} (hs : 0 < s) (hG₁_open : IsOpen G₁)
    (hG₁_conn : IsConnected G₁) (hG₂_open : IsOpen G₂) (hG₂_conn : IsConnected G₂)
    (hcompl : (G₁ ∪ G₂)ᶜ.Nonempty) (hz₀₁ : z₀ ∈ G₁) (hz₀₂ : z₀ ∈ G₂)
    (h1 : ⨍⁻ z in G₁, ENNReal.ofReal (quasihyperbolicDist G₁ z z₀) ^ s ∂ν ≤ C₁)
    (h2 : ⨍⁻ z in G₂, ENNReal.ofReal (quasihyperbolicDist G₂ z z₀) ^ s ∂ν ≤ C₂) :
    (⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ^ s ∂ν) ^
        (1 / s) ≤
      2 * ((C₁ : ℝ≥0∞) + C₂) ^ (1 / s) := by
  have hm₁ : Measurable fun z ↦ ENNReal.ofReal (quasihyperbolicDistExt G₁ z₀ z) ^ s :=
    (measurable_quasihyperbolicDistExt hG₁_open hG₁_conn
      (hcompl.mono (compl_subset_compl.mpr subset_union_left)) hz₀₁).ennreal_ofReal.pow_const s
  have hint_ext : ∀ {D : Set E}, D ⊆ G₁ ∪ G₂ → IsOpen D →
      ∫⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDistExt D z₀ z) ^ s ∂ν =
        ∫⁻ z in D, ENNReal.ofReal (quasihyperbolicDist D z z₀) ^ s ∂ν := by
    intro D hDU hD_open
    have hind : (fun z ↦ ENNReal.ofReal (quasihyperbolicDistExt D z₀ z) ^ s) =
        D.indicator fun z ↦ ENNReal.ofReal (quasihyperbolicDist D z z₀) ^ s := by
      ext z
      by_cases hz : z ∈ D
      · simp [hz]
      · simp [hz, hs]
    rw [hind, setLIntegral_indicator hD_open.measurableSet, inter_eq_left.mpr hDU]
  have havg_mono : ∀ {D : Set E} {C : ℝ≥0}, D ⊆ G₁ ∪ G₂ → IsOpen D →
      ⨍⁻ z in D, ENNReal.ofReal (quasihyperbolicDist D z z₀) ^ s ∂ν ≤ C →
      ⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDistExt D z₀ z) ^ s ∂ν ≤ C := by
    intro D C hDU hD_open hD_le
    rw [setLAverage_eq, hint_ext hDU hD_open]
    refine le_trans ?_ hD_le
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (measure_mono hDU)) _
  have havg_union :
      ⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ^ s ∂ν ≤
        (2 : ℝ≥0∞) ^ s * ((C₁ : ℝ≥0∞) + C₂) := by
    calc ⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ^ s ∂ν
      _ ≤ ⨍⁻ z in G₁ ∪ G₂, (2 : ℝ≥0∞) ^ s *
            (ENNReal.ofReal (quasihyperbolicDistExt G₁ z₀ z) ^ s +
              ENNReal.ofReal (quasihyperbolicDistExt G₂ z₀ z) ^ s) ∂ν := by
          rw [setLAverage_eq, setLAverage_eq]
          refine ENNReal.div_le_div_right (setLIntegral_mono_ae'
            (hG₁_open.union hG₂_open).measurableSet (.of_forall fun z hz ↦ ?_)) _
          have hpt := quasihyperbolicDist_union_le hG₁_open hG₁_conn hG₂_open hG₂_conn hcompl hz₀₁
            hz₀₂ hz
          have hof : ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ≤
              ENNReal.ofReal (quasihyperbolicDistExt G₁ z₀ z) +
                ENNReal.ofReal (quasihyperbolicDistExt G₂ z₀ z) := by
            rw [← ENNReal.ofReal_add (quasihyperbolicDistExt_nonneg G₁ z₀ z)
              (quasihyperbolicDistExt_nonneg G₂ z₀ z)]
            exact ENNReal.ofReal_le_ofReal hpt
          exact (ENNReal.rpow_le_rpow hof hs.le).trans
            (ennreal_add_rpow_le_two_rpow_mul_of_nonneg hs.le)
      _ = (2 : ℝ≥0∞) ^ s *
            (⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDistExt G₁ z₀ z) ^ s ∂ν +
              ⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDistExt G₂ z₀ z) ^ s ∂ν) := by
          rw [TauCeti.laverage_const_mul
            (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top), setLAverage_eq,
            lintegral_add_left hm₁, ENNReal.add_div, setLAverage_eq, setLAverage_eq]
      _ ≤ (2 : ℝ≥0∞) ^ s * ((C₁ : ℝ≥0∞) + C₂) := by
          gcongr
          · exact havg_mono subset_union_left hG₁_open h1
          · exact havg_mono subset_union_right hG₂_open h2
  calc (⨍⁻ z in G₁ ∪ G₂, ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ^ s ∂ν) ^ (1 / s)
    _ ≤ ((2 : ℝ≥0∞) ^ s * ((C₁ : ℝ≥0∞) + C₂)) ^ (1 / s) :=
        ENNReal.rpow_le_rpow havg_union (by positivity)
    _ = 2 * ((C₁ : ℝ≥0∞) + C₂) ^ (1 / s) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hs.ne', ENNReal.rpow_one]

/-- **Binary overlapping union of $L^s(\nu)$-averaging domains via Section 7 quasihyperbolic
averages**: if `G₁, G₂` are bounded connected open $L^s(\nu)$-averaging
domains with `(G₁ ∩ G₂).Nonempty` and `(G₁ ∪ G₂)ᶜ.Nonempty`, where $\nu = w\,\mathrm{d}\mu$ for a
global Muckenhoupt weight $w \in A_r(\mu)$ ($1 < r$), then `G₁ ∪ G₂` is $L^s(\nu)$-averaging. -/
theorem isLsAveraging_union_of_nonempty_inter_of_isMuckenhouptWeight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {G₁ G₂ : Set E} {s r : ℝ}
    {w : E → ℝ≥0∞} (hs : 1 ≤ s) (hG₁_open : IsOpen G₁) (hG₁_conn : IsConnected G₁)
    (hG₁_bdd : Bornology.IsBounded G₁) (hG₂_open : IsOpen G₂) (hG₂_conn : IsConnected G₂)
    (hG₂_bdd : Bornology.IsBounded G₂) (hinter : (G₁ ∩ G₂).Nonempty)
    (hcompl : (G₁ ∪ G₂)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (h1 : IsLsAveraging (μ.withDensity w) G₁ s) (h2 : IsLsAveraging (μ.withDensity w) G₂ s) :
    IsLsAveraging (μ.withDensity w) (G₁ ∪ G₂) s := by
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hinter
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hG₁c : G₁ᶜ.Nonempty := hcompl.mono (compl_subset_compl.mpr subset_union_left)
  have hG₂c : G₂ᶜ.Nonempty := hcompl.mono (compl_subset_compl.mpr subset_union_right)
  obtain ⟨C₁, _, hC₁⟩ := (isLsAveraging_iff_setLAverage_quasihyperbolicDist_le hs hG₁_open hG₁_conn
    hG₁_bdd hG₁c hr hw hz₀₁).mp h1
  obtain ⟨C₂, _, hC₂⟩ := (isLsAveraging_iff_setLAverage_quasihyperbolicDist_le hs hG₂_open hG₂_conn
    hG₂_bdd hG₂c hr hw hz₀₂).mp h2
  have hK₁ : ⨍⁻ z in G₁, ENNReal.ofReal (quasihyperbolicDist G₁ z z₀) ^ s ∂(μ.withDensity w) ≤
      ((C₁ ^ s : ℝ≥0) : ℝ≥0∞) := by
    have hpow := ENNReal.rpow_le_rpow hC₁ hs0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
      ← ENNReal.coe_rpow_of_nonneg _ hs0.le] at hpow
  have hK₂ : ⨍⁻ z in G₂, ENNReal.ofReal (quasihyperbolicDist G₂ z z₀) ^ s ∂(μ.withDensity w) ≤
      ((C₂ ^ s : ℝ≥0) : ℝ≥0∞) := by
    have hpow := ENNReal.rpow_le_rpow hC₂ hs0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
      ← ENNReal.coe_rpow_of_nonneg _ hs0.le] at hpow
  have hU_avg := setLAverage_quasihyperbolicDist_union_le (μ.withDensity w) hs0 hG₁_open hG₁_conn
    hG₂_open hG₂_conn hcompl hz₀₁ hz₀₂ hK₁ hK₂
  let C_U : ℝ≥0 := 2 * (C₁ ^ s + C₂ ^ s) ^ (1 / s) + 1
  have hC_U : 2 * (((C₁ ^ s : ℝ≥0) : ℝ≥0∞) + (C₂ ^ s : ℝ≥0)) ^ (1 / s) ≤ C_U := by
    calc 2 * (((C₁ ^ s : ℝ≥0) : ℝ≥0∞) + (C₂ ^ s : ℝ≥0)) ^ (1 / s)
      _ = ((2 * (C₁ ^ s + C₂ ^ s) ^ (1 / s) : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, ← ENNReal.coe_rpow_of_nonneg _ (by positivity),
            ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
      _ ≤ C_U := ENNReal.coe_le_coe.mpr le_self_add
  have hU_conn : IsConnected (G₁ ∪ G₂) :=
    ⟨⟨z₀, Or.inl hz₀₁⟩, hG₁_conn.isPreconnected.union' ⟨z₀, hz₀₁, hz₀₂⟩ hG₂_conn.isPreconnected⟩
  exact (isLsAveraging_iff_setLAverage_quasihyperbolicDist_le hs (hG₁_open.union hG₂_open) hU_conn
    (hG₁_bdd.union hG₂_bdd) hcompl hr hw (mem_union_left _ hz₀₁)).mpr
    ⟨C_U, add_pos_of_nonneg_of_pos zero_le one_pos, hU_avg.trans hC_U⟩

/-- If `G₁` and `G₂` are open $L^s(\nu)$-averaging domains with `(G₁ ∩ G₂).Nonempty`, where
$\nu = w\,\mathrm{d}\mu$ for a domain-local Muckenhoupt weight
`IsMuckenhouptWeightOn μ r (G₁ ∪ G₂) w` (`1 < r`), then `G₁ ∪ G₂` is also $L^s(\nu)$-averaging.
-/
theorem isLsAveraging_union_of_nonempty_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {G₁ G₂ : Set E} {s r : ℝ} {w : E → ℝ≥0∞} (hG₁_open : IsOpen G₁)
    (hG₂_open : IsOpen G₂) (hinter : (G₁ ∩ G₂).Nonempty)
    (hw : IsMuckenhouptWeightOn μ r (G₁ ∪ G₂) w) (h1 : IsLsAveraging (μ.withDensity w) G₁ s)
    (h2 : IsLsAveraging (μ.withDensity w) G₂ s) :
    IsLsAveraging (μ.withDensity w) (G₁ ∪ G₂) s :=
  MeasureTheory.isLsAveraging_union_of_isMuckenhouptWeightOn hG₁_open hG₂_open hinter hw h1 h2

end SubdomainAndBinaryUnion

/-! ### 3. Finite Connected Unions and Exponent Monotonicity -/

section HolderInequality

/-- Hölder monotonicity of normalized quasihyperbolic averages: for any `0 < t < s`,
`(⨍⁻ z in G, k(z, z₀; G)^t ∂ν) ^ (1 / t) ≤ (⨍⁻ z in G, k(z, z₀; G)^s ∂ν) ^ (1 / s)`. -/
theorem setLAverage_rpow_quasihyperbolicDist_mono {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (ν : Measure E) (G : Set E) (z₀ : E) {t s : ℝ}
    (ht : 0 < t) (hts : t < s) :
    (⨍⁻ z in G, ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ t ∂ν) ^ (1 / t) ≤
      (⨍⁻ z in G, ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ s ∂ν) ^ (1 / s) := by
  have hs0 : 0 < s := ht.trans hts
  have hp : 1 ≤ s / t := (one_le_div ht).mpr hts.le
  have hjens := TauCeti.rpow_laverage_le_laverage_rpow (μ := ν.restrict G)
    (u := fun z ↦ ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ t) hp
  have hpow : (fun z ↦ (ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ t) ^ (s / t)) =
      fun z ↦ ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ s := by
    ext z
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ ht.ne']
  rw [hpow] at hjens
  calc (⨍⁻ z in G, ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ t ∂ν) ^ (1 / t)
    _ = ((⨍⁻ z in G, ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ t ∂ν) ^ (s / t)) ^
          (1 / s) := by
        rw [← ENNReal.rpow_mul, show s / t * (1 / s) = 1 / t by field_simp [hs0.ne', ht.ne']]
    _ ≤ (⨍⁻ z in G, ENNReal.ofReal (quasihyperbolicDist G z z₀) ^ s ∂ν) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hjens (by positivity)

end HolderInequality

section FiniteUnionsAndExponents

section FiniteConnectedUnions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Finite connected union via Section 7 binary union induction**:
if `{G i | i ∈ I}` is a finite family of bounded connected open $L^s(\nu)$-averaging domains whose
union `⋃ i ∈ I, G i` is connected and proper, where $\nu = w\,\mathrm{d}\mu$ with
$w \in A_r(\mu)$ ($1 < r$), then `⋃ i ∈ I, G i` is $L^s(\nu)$-averaging. -/
theorem isLsAveraging_finset_biUnion_of_isMuckenhouptWeight {ι : Type*} {I : Finset ι}
    {G : ι → Set E} {μ : Measure E} [μ.IsAddHaarMeasure] {s r : ℝ} {w : E → ℝ≥0∞}
    (hs : 1 ≤ s) (hG_open : ∀ i ∈ I, IsOpen (G i)) (hG_conn : ∀ i ∈ I, IsConnected (G i))
    (hG_bdd : ∀ i ∈ I, Bornology.IsBounded (G i)) (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hU_compl : (⋃ i ∈ I, G i)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) s) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) s := by
  classical
  obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
  obtain ⟨i₀, hi₀I, _⟩ := mem_iUnion₂.mp hx₀
  have hstep : ∀ (d : ℕ) (S : Finset ι), S.Nonempty → S ⊆ I → (I \ S).card = d →
      IsOpen (⋃ i ∈ S, G i) → IsConnected (⋃ i ∈ S, G i) →
      Bornology.IsBounded (⋃ i ∈ S, G i) →
      IsLsAveraging (μ.withDensity w) (⋃ i ∈ S, G i) s →
      IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) s := by
    intro d
    induction d with
    | zero =>
      intro S _ hSI hcard _ _ _ hS_avg
      have hIS : I \ S = ∅ := Finset.card_eq_zero.mp hcard
      have hSI_eq : S = I := Finset.Subset.antisymm hSI (Finset.sdiff_eq_empty_iff_subset.mp hIS)
      rwa [← hSI_eq]
    | succ d ih =>
      intro S hS_ne hSI hcard hA_open hA_conn hA_bdd hA_avg
      have hdiff_ne : (I \ S).Nonempty := Finset.card_pos.mp (by omega)
      let A : Set E := ⋃ i ∈ S, G i
      let B : Set E := ⋃ i ∈ I \ S, G i
      have hB_open : IsOpen B := isOpen_biUnion fun i hi ↦ hG_open i (Finset.sdiff_subset hi)
      have hU_sub : (⋃ i ∈ I, G i) ⊆ A ∪ B := by
        intro x hx
        obtain ⟨i, hiI, hxi⟩ := mem_iUnion₂.mp hx
        by_cases hiS : i ∈ S
        · exact Or.inl (mem_biUnion hiS hxi)
        · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨hiI, hiS⟩) hxi)
      have hUA_ne : ((⋃ i ∈ I, G i) ∩ A).Nonempty := by
        obtain ⟨i, hiS⟩ := hS_ne
        obtain ⟨x, hx⟩ := (hG_conn i (hSI hiS)).nonempty
        exact ⟨x, mem_biUnion (hSI hiS) hx, mem_biUnion hiS hx⟩
      have hUB_ne : ((⋃ i ∈ I, G i) ∩ B).Nonempty := by
        obtain ⟨i, hiD⟩ := hdiff_ne
        obtain ⟨x, hx⟩ := (hG_conn i (Finset.sdiff_subset hiD)).nonempty
        exact ⟨x, mem_biUnion (Finset.sdiff_subset hiD) hx, mem_biUnion hiD hx⟩
      obtain ⟨x, _, hxA, hxB⟩ := hU_conn.isPreconnected A B hA_open hB_open hU_sub hUA_ne hUB_ne
      obtain ⟨k, hkD, hxk⟩ := mem_iUnion₂.mp hxB
      have hkI : k ∈ I := Finset.sdiff_subset hkD
      have hAG_sub : A ∪ G k ⊆ ⋃ i ∈ I, G i :=
        union_subset (iUnion₂_subset fun i hi ↦ subset_biUnion_of_mem (hSI hi))
          (subset_biUnion_of_mem hkI)
      have hAG_avg : IsLsAveraging (μ.withDensity w) (A ∪ G k) s :=
        isLsAveraging_union_of_nonempty_inter_of_isMuckenhouptWeight hs hA_open hA_conn hA_bdd
          (hG_open k hkI) (hG_conn k hkI) (hG_bdd k hkI) ⟨x, hxA, hxk⟩
          (hU_compl.mono (compl_subset_compl.mpr hAG_sub)) hr hw hA_avg (hG_avg k hkI)
      have hAG_conn : IsConnected (A ∪ G k) :=
        ⟨⟨x, Or.inl hxA⟩,
          hA_conn.isPreconnected.union' ⟨x, hxA, hxk⟩ (hG_conn k hkI).isPreconnected⟩
      have hins_eq : (⋃ i ∈ insert k S, G i) = A ∪ G k := by
        rw [Finset.set_biUnion_insert, union_comm]
      have hdiff_eq : I \ insert k S = (I \ S).erase k := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hcard' : (I \ insert k S).card = d := by
        rw [hdiff_eq, Finset.card_erase_of_mem hkD, hcard, Nat.add_sub_cancel]
      exact ih (insert k S) (Finset.insert_nonempty k S) (Finset.insert_subset_iff.mpr ⟨hkI, hSI⟩)
        hcard' (hins_eq ▸ hA_open.union (hG_open k hkI)) (hins_eq ▸ hAG_conn)
        (hins_eq ▸ hA_bdd.union (hG_bdd k hkI)) (hins_eq ▸ hAG_avg)
  refine hstep (I \ {i₀}).card {i₀} ⟨i₀, Finset.mem_singleton_self i₀⟩
    (Finset.singleton_subset_iff.mpr hi₀I) rfl ?_ ?_ ?_ ?_
  · simpa using hG_open i₀ hi₀I
  · simpa using hG_conn i₀ hi₀I
  · simpa using hG_bdd i₀ hi₀I
  · simpa using hG_avg i₀ hi₀I

/-- Indexed `Fin m → Set E` form of finite connected union closure for $L^s(\nu)$-averaging
domains with global Muckenhoupt $A_r(\mu)$ weight (`1 < r`). -/
theorem isLsAveraging_fin_iUnion_of_isMuckenhouptWeight {m : ℕ} {G : Fin m → Set E}
    {μ : Measure E} [μ.IsAddHaarMeasure] {s r : ℝ} {w : E → ℝ≥0∞} (hs : 1 ≤ s)
    (hG_open : ∀ i, IsOpen (G i)) (hG_conn : ∀ i, IsConnected (G i))
    (hG_bdd : ∀ i, Bornology.IsBounded (G i)) (hU_conn : IsConnected (⋃ i, G i))
    (hU_compl : (⋃ i, G i)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (hG_avg : ∀ i, IsLsAveraging (μ.withDensity w) (G i) s) :
    IsLsAveraging (μ.withDensity w) (⋃ i, G i) s := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin m)), G i) = ⋃ i, G i := by simp
  rw [← huniv]
  exact isLsAveraging_finset_biUnion_of_isMuckenhouptWeight hs (fun i _ ↦ hG_open i)
    (fun i _ ↦ hG_conn i) (fun i _ ↦ hG_bdd i) (huniv ▸ hU_conn) (huniv ▸ hU_compl) hr hw
    fun i _ ↦ hG_avg i

/-- If `{G i | i ∈ I}` is a finite family of open $L^s(\nu)$-averaging sets whose union
`⋃ i ∈ I, G i` is connected, where $\nu = w\,\mathrm{d}\mu$ with
`IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w` (`1 < r`), then `⋃ i ∈ I, G i` is
$L^s(\nu)$-averaging. -/
theorem isLsAveraging_finset_biUnion {ι : Type*} {I : Finset ι} {G : ι → Set E}
    {μ : Measure E} [μ.IsAddHaarMeasure] {s r : ℝ} {w : E → ℝ≥0∞}
    (hG_open : ∀ i ∈ I, IsOpen (G i)) (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hw : IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) s) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) s :=
  MeasureTheory.isLsAveraging_biUnion_of_isMuckenhouptWeightOn hG_open hU_conn hw hG_avg

/-- Indexed `Fin m → Set E` form of finite connected union closure for $L^s(\nu)$-averaging
domains under `IsMuckenhouptWeightOn μ r (⋃ i, G i) w` (`1 < r`). -/
theorem isLsAveraging_fin_iUnion {m : ℕ} {G : Fin m → Set E} {μ : Measure E} [μ.IsAddHaarMeasure]
    {s r : ℝ} {w : E → ℝ≥0∞} (hG_open : ∀ i, IsOpen (G i))
    (hU_conn : IsConnected (⋃ i, G i)) (hw : IsMuckenhouptWeightOn μ r (⋃ i, G i) w)
    (hG_avg : ∀ i, IsLsAveraging (μ.withDensity w) (G i) s) :
    IsLsAveraging (μ.withDensity w) (⋃ i, G i) s := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin m)), G i) = ⋃ i, G i := by simp
  rw [← huniv]
  exact isLsAveraging_finset_biUnion (fun i _ ↦ hG_open i) (huniv ▸ hU_conn) (huniv ▸ hw)
    fun i _ ↦ hG_avg i

end FiniteConnectedUnions

/-- **Exponent monotonicity via Section 7 quasihyperbolic averages**: if `G`
is a bounded connected open proper $L^s(\nu)$-averaging domain with $w \in A_r(\mu)$ ($1 < r$) and
`1 ≤ t < s`, then `G` is $L^t(\nu)$-averaging. -/
theorem isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {G : Set E} {s t r : ℝ} {w : E → ℝ≥0∞} (ht : 1 ≤ t) (hts : t < s)
    (hG_open : IsOpen G) (hG_conn : IsConnected G) (hG_bdd : Bornology.IsBounded G)
    (hG_compl : Gᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (havg : IsLsAveraging (μ.withDensity w) G s) :
    IsLsAveraging (μ.withDensity w) G t := by
  obtain ⟨z₀, hz₀⟩ := hG_conn.nonempty
  obtain ⟨C, hC_pos, hC⟩ := (isLsAveraging_iff_setLAverage_quasihyperbolicDist_le (ht.trans hts.le)
    hG_open hG_conn hG_bdd hG_compl hr hw hz₀).mp havg
  have hmono := setLAverage_rpow_quasihyperbolicDist_mono (μ.withDensity w) G z₀
    (zero_lt_one.trans_le ht) hts
  exact (isLsAveraging_iff_setLAverage_quasihyperbolicDist_le ht hG_open hG_conn hG_bdd hG_compl hr
    hw hz₀).mpr ⟨C, hC_pos, hmono.trans hC⟩

/-- General-measure nested exponent inclusion: if `G` is an $L^s(\nu)$-averaging set on a
second-countable pseudometric measure space and `1 ≤ t < s`, then `G` is also
$L^t(\nu)$-averaging. -/
theorem isLsAveraging_of_lt_exponent {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {ν : Measure X} {G : Set X} {s t : ℝ} (ht : 1 ≤ t) (hts : t < s)
    (havg : IsLsAveraging ν G s) :
    IsLsAveraging ν G t :=
  havg.mono_exponent ht hts.le

section MixedExponentUnions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Mixed-exponent connected finite union via Section 7 quasihyperbolic averages**: if `{G i |
i ∈ I}` ($I$ nonempty) is a finite family of bounded connected open $L^{t_i}(\nu)$-averaging
domains whose union `⋃ i ∈ I, G i` is connected and proper, where $\nu = w\,\mathrm{d}\mu$ with
$w \in A_r(\mu)$ ($1 < r$), then `⋃ i ∈ I, G i` is $L^s(\nu)$-averaging for $s = \min_{i \in I}
t_i$. -/
theorem isLsAveraging_finset_biUnion_min_of_isMuckenhouptWeight {ι : Type*} {I : Finset ι}
    (hI : I.Nonempty) {G : ι → Set E} {t : ι → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ}
    {w : E → ℝ≥0∞} (hG_open : ∀ i ∈ I, IsOpen (G i)) (hG_conn : ∀ i ∈ I, IsConnected (G i))
    (hG_bdd : ∀ i ∈ I, Bornology.IsBounded (G i)) (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hU_compl : (⋃ i ∈ I, G i)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) (t i)) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) (I.inf' hI t) := by
  have hs_ge1 : 1 ≤ I.inf' hI t := Finset.le_inf' hI _ fun i hi ↦ (hG_avg i hi).one_le
  refine isLsAveraging_finset_biUnion_of_isMuckenhouptWeight hs_ge1 hG_open hG_conn hG_bdd hU_conn
    hU_compl hr hw fun i hi ↦ ?_
  rcases (Finset.inf'_le t hi).eq_or_lt with heq | hlt
  · rw [heq]; exact hG_avg i hi
  · exact isLsAveraging_of_lt_exponent_of_isMuckenhouptWeight hs_ge1 hlt (hG_open i hi)
      (hG_conn i hi) (hG_bdd i hi)
      (hU_compl.mono (compl_subset_compl.mpr (subset_biUnion_of_mem hi))) hr hw (hG_avg i hi)

/-- Indexed `Fin m → Set E` (`[NeZero m]`) form of mixed-exponent finite connected union closure
with global Muckenhoupt $A_r(\mu)$ weight (`1 < r`). -/
theorem isLsAveraging_fin_iUnion_min_of_isMuckenhouptWeight {m : ℕ} [NeZero m] {G : Fin m → Set E}
    {t : Fin m → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} {w : E → ℝ≥0∞}
    (hG_open : ∀ i, IsOpen (G i)) (hG_conn : ∀ i, IsConnected (G i))
    (hG_bdd : ∀ i, Bornology.IsBounded (G i)) (hU_conn : IsConnected (⋃ i, G i))
    (hU_compl : (⋃ i, G i)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (hG_avg : ∀ i, IsLsAveraging (μ.withDensity w) (G i) (t i)) :
    IsLsAveraging (μ.withDensity w) (⋃ i, G i) (Finset.univ.inf' Finset.univ_nonempty t) := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin m)), G i) = ⋃ i, G i := by simp
  rw [← huniv]
  exact isLsAveraging_finset_biUnion_min_of_isMuckenhouptWeight Finset.univ_nonempty
    (fun i _ ↦ hG_open i) (fun i _ ↦ hG_conn i) (fun i _ ↦ hG_bdd i) (huniv ▸ hU_conn)
    (huniv ▸ hU_compl) hr hw fun i _ ↦ hG_avg i

/-- Mixed-exponent finite connected union closure: if `{G i | i ∈ I}` ($I$ nonempty) is a finite
family of open $L^{t_i}(\nu)$-averaging sets with connected union `⋃ i ∈ I, G i`, where
$\nu = w\,\mathrm{d}\mu$ and `IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w` (`1 < r`), then
`⋃ i ∈ I, G i` is $L^s(\nu)$-averaging for $s = \min_{i \in I} t_i$. -/
theorem isLsAveraging_finset_biUnion_min {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Set E} {t : ι → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} {w : E → ℝ≥0∞}
    (hG_open : ∀ i ∈ I, IsOpen (G i)) (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hw : IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) (t i)) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) (I.inf' hI t) :=
  MeasureTheory.isLsAveraging_biUnion_min_of_isMuckenhouptWeightOn hI hG_open hU_conn hw hG_avg

/-- Indexed `Fin m → Set E` (`[NeZero m]`) form of mixed-exponent finite connected union closure
at exponent `Finset.univ.inf' Finset.univ_nonempty t`. -/
theorem isLsAveraging_fin_iUnion_min {m : ℕ} [NeZero m] {G : Fin m → Set E} {t : Fin m → ℝ}
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} {w : E → ℝ≥0∞} (hG_open : ∀ i, IsOpen (G i))
    (hU_conn : IsConnected (⋃ i, G i)) (hw : IsMuckenhouptWeightOn μ r (⋃ i, G i) w)
    (hG_avg : ∀ i, IsLsAveraging (μ.withDensity w) (G i) (t i)) :
    IsLsAveraging (μ.withDensity w) (⋃ i, G i) (Finset.univ.inf' Finset.univ_nonempty t) := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin m)), G i) = ⋃ i, G i := by simp
  rw [← huniv]
  exact isLsAveraging_finset_biUnion_min Finset.univ_nonempty (fun i _ ↦ hG_open i)
    (huniv ▸ hU_conn) (huniv ▸ hw) fun i _ ↦ hG_avg i

end MixedExponentUnions

end FiniteUnionsAndExponents

section ExponentErratumWitness

/-- Erratum witness: the unit open ball in $\mathbb{R}^2$ is not
$L^{1/2}(\mathrm{volume})$-averaging because `MeasureTheory.IsLsAveraging` requires $1 \le t$. -/
theorem not_isLsAveraging_unitBall_half :
    ¬ IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) :=
  fun h ↦ by linarith [h.one_le]

/-- Full counterexample witness on the unit open ball in $\mathbb{R}^2$ satisfying all standing
hypotheses of the nested-exponent corollary ($s = 2$, $t = 1/2$, $w \equiv 1 \in A_2$) while
failing `IsLsAveraging` at $t = 1/2$. -/
theorem exists_counterexample_ltlscor_unitBall :
    ∃ (G : Set (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (s t r : ℝ),
      IsOpen G ∧ IsConnected G ∧ Bornology.IsBounded G ∧ Gᶜ.Nonempty ∧
      1 < r ∧ IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin 2))) r w ∧
      IsLsAveraging ((volume : Measure (EuclideanSpace ℝ (Fin 2))).withDensity w) G s ∧
      0 < t ∧ t < s ∧
      ¬ IsLsAveraging ((volume : Measure (EuclideanSpace ℝ (Fin 2))).withDensity w) G t := by
  let G : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let w : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun _ ↦ 1
  have hw : IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 w :=
    isMuckenhouptWeight_const volume one_lt_two one_pos ENNReal.one_lt_top
  have h1 : w = 1 := rfl
  have hcompl : Gᶜ.Nonempty := ⟨EuclideanSpace.single 0 (2 : ℝ), by
    simp [G, mem_ball, dist_zero_right]⟩
  refine ⟨G, w, 2, 1 / 2, 2, isOpen_ball,
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      ⟨0, mem_ball_self one_pos⟩ |>.isConnected,
    isBounded_ball, hcompl, one_lt_two, hw, ?_, by norm_num, by norm_num, ?_⟩
  · simpa only [h1, withDensity_one] using
      isLsAveraging_unitBall volume (by norm_num : (1 : ℝ) ≤ 2)
  · simpa only [h1, withDensity_one] using not_isLsAveraging_unitBall_half

end ExponentErratumWitness

end Papers.arxiv_2207_08039

end
