module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10618.UnsolvabilityDefs
public import Papers.arxiv_2204_10618.SpectralAndNorms
public import Papers.arxiv_2204_10618.InformationFlow

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sufficient Conditions for Patternwise Unsolvability

Formalizes Section 8 of Cassius Manuel's *"An Upper Bound of the Information
Flow From Children to Parent Node on Trees"* (`arXiv:2204.10618v1`): sufficient conditions for
patternwise unsolvability under general memory-vector contraction (Theorem 8.1), singular-value
contraction of the centered channel `P - Π` (Corollary 8.2), and reversible second-eigenvalue
contraction (Corollary 8.3).

## Main declarations

* `weightedL2Norm_memoryVec_le_of_isDaryDepth`, `isUnsolvable_of_contraction`: depth-`g`
  exponential decay and patternwise unsolvability criterion under general memory-vector
  contraction (Theorem 8.1).
* `isUnsolvable_of_singularValue_sub_stationaryProj`, `not_singularValue_zero_mul_lt_cor82`:
  singular-value unsolvability criterion on `P - stationaryProj π` and verification that
  `P.singularValue 0 * d ≥ 1` on any nonempty row-stochastic channel with `d ≥ 1` (Corollary 8.2).
* `isUnsolvable_of_secondEigenvalueAbs`: reversible spectral unsolvability criterion via
  `P.secondEigenvalueAbs` (Corollary 8.3).

## Source correspondence

* `aap-template.tex` (`arXiv:2204.10618v1`), Section 8:
  * Theorem 8.1 (, `aap-template.tex:700-733`):
    `weightedL2Norm_memoryVec_le_of_isDaryDepth`, `isUnsolvable_of_contraction`.
  * Corollary 8.2 (`aap-template.tex:737-739`):
    `isUnsolvable_of_singularValue_sub_stationaryProj`, `not_singularValue_zero_mul_lt_cor82`.
  * Corollary 8.3 (, `aap-template.tex:741-743`):
    `isUnsolvable_of_secondEigenvalueAbs`.

## Formalization notes

* In Corollary 8.2 (`aap-template.tex:737-739`), `σ₁` denotes the largest singular value of the
  centered matrix `P - Π` introduced in Subsection 4.6 rather
  than `P` itself; `not_singularValue_zero_mul_lt_cor82` proves `P.singularValue 0 * d ≥ 1` for
  every row-stochastic `P` and `d ≥ 1`, whereas the right-hand side is `≤ 1 / 3`.
* Theorem 8.1 preserves its exact published `C * d` threshold via the sharp direct single-level
  bounds `three_quarters_le_dependenceFactor_of_sum_le` and
  `weightedL2Norm_rootByChildren_direct_le` (`4 * (e - 1) / 3 * (1 / 3) < 1`) from
  `InformationFlow.lean`.
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

private lemma inf'_le_sup'_univ {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) :
    univ.inf' univ_nonempty f ≤ univ.sup' univ_nonempty f := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact (inf'_le f (mem_univ i₀)).trans (le_sup' f (mem_univ i₀))

/-! ### Bounds for Patternwise Unsolvability (Section 8) -/

section PatternwiseBounds

variable {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]

/-- Depth-`g` exponential decay bound: for any irreducible row-stochastic matrix `P` with
stationary probability distribution `π` and contraction factor `C ≥ 0` satisfying
`C * d < min (1 / 3) (π_min / √(1 - π_min))`, every pattern on every uniform-depth `d`-ary tree
whose edge channels all equal `P` is observable (`0 < ρ_∂ ⬝ᵥ π`) and satisfies
`‖\tilde{ρ}_∂ - 1‖_π ≤ ((4 * (e - 1) / 3) * C * d) ^ g * √(π_min⁻¹ - 1)`. -/
theorem weightedL2Norm_memoryVec_le_of_isDaryDepth {d : ℕ} {P : Matrix S S ℝ} {π : S → ℝ} {C : ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hπ_prob : IsProbDist π) (hstat : IsStationaryMeasure P π) (hC_nonneg : 0 ≤ C)
    (hC : ∀ v : S → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (P *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1))
    (hCd : C * (d : ℝ) <
      min (1 / 3 : ℝ) (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π))) :
    ∀ (g : ℕ) (T : ChannelTree S), T.IsDaryDepth d g → T.AllEqual P → ∀ pat : Pattern S T,
      0 < likelihood T pat ⬝ᵥ π ∧
        weightedL2Norm π (normLikelihood π (likelihood T pat) - 1) ≤
          ((4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ)) ^ g *
            √((univ.inf' univ_nonempty π)⁻¹ - 1) := by
  have hπ_pos := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  set pmin : ℝ := univ.inf' univ_nonempty π
  have hCd_pi : C * (d : ℝ) < pmin / √(1 - pmin) := lt_of_lt_of_le hCd (min_le_right _ _)
  have hratio_nn : 0 ≤ (4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ) := by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; positivity
  intro g; induction g with
  | zero =>
    intro T hT _ pat
    cases T with
    | leaf =>
      cases pat with
      | leaf s =>
        have hpos : 0 < likelihood (.leaf : ChannelTree S) (.leaf s) ⬝ᵥ π := by
          simpa [dotProduct, likelihood_leaf] using hπ_pos s
        refine ⟨hpos, ?_⟩; rw [pow_zero, one_mul]
        exact weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one hπ_prob hπ_pos
          (isNormalizedLikelihood_normLikelihood (likelihood_nonneg (by simp) (.leaf s)) hpos)
    | node _ _ _ => simp at hT
  | succ g ih =>
    intro T hT hEq pat
    cases T with
    | leaf => simp at hT
    | node deg ch child =>
      cases pat with
      | node sub =>
        rw [ChannelTree.isDaryDepth_succ_node] at hT; rw [ChannelTree.allEqual_node] at hEq
        have hchild_ih := fun c ↦ ih (child c) (hT.2.2 c) (hEq.2 c) (sub c)
        have hstoch_child : ∀ c : Fin deg, (child c).AllStochastic :=
          fun c ↦ (hEq.2 c).allChannels hP
        have hP_ch : ∀ c : Fin deg, IsStochasticMatrix (ch c) := fun c ↦ (hEq.1 c) ▸ hP
        have hstat_ch : ∀ c : Fin deg, IsStationaryMeasure (ch c) π := fun c ↦ (hEq.1 c) ▸ hstat
        have hα_nn : ∀ c : Fin deg, ∀ i : S, 0 ≤ likelihood (child c) (sub c) i :=
          fun c ↦ likelihood_nonneg (hstoch_child c) (sub c)
        have hα_pos : ∀ c : Fin deg, 0 < likelihood (child c) (sub c) ⬝ᵥ π :=
          fun c ↦ (hchild_ih c).1
        have hC_ch : ∀ (c : Fin deg) (v : S → ℝ), IsNormalizedLikelihood π v →
            weightedL2Norm π (ch c *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1) :=
          fun c v hv ↦ by rw [hEq.1 c]; exact hC v hv
        have hC_sum : ∑ _c : Fin deg, C ≤ pmin / √(1 - pmin) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h1 : (deg : ℝ) * C ≤ C * (d : ℝ) := by
            rw [mul_comm C (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT.2.1) hC_nonneg
          linarith
        have hpos_prod := (three_quarters_le_dependenceFactor_of_sum_le hπ_prob hπ_pos hstat_ch
          hα_nn hα_pos (fun _ ↦ hC_nonneg) hC_ch hC_sum).2
        have hlik_eq : likelihood (.node deg ch child) (.node sub) =
            fun i ↦ ∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i :=
          funext fun i ↦ likelihood_node deg ch child sub i
        refine ⟨by rwa [hlik_eq], ?_⟩; rw [hlik_eq]
        have hdirect := weightedL2Norm_rootByChildren_direct_le hπ_prob hπ_pos hP_ch hstat_ch
          hα_nn hα_pos (fun _ ↦ hC_nonneg) hC_ch hC_sum
        have hsum_step :
            ∑ c : Fin deg,
              C * weightedL2Norm π (normLikelihood π (likelihood (child c) (sub c)) - 1) ≤
              C * (d : ℝ) * (((4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1)) := by
          calc _ ≤ ∑ _c : Fin deg,
                  C * (((4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1)) :=
                sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hchild_ih c).2 hC_nonneg
            _ = (deg : ℝ) *
                  (C * (((4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1))) := by simp
            _ ≤ (d : ℝ) *
                  (C * (((4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hT.2.1)
                  (mul_nonneg hC_nonneg (mul_nonneg (pow_nonneg hratio_nn g) (Real.sqrt_nonneg _)))
            _ = _ := by ring
        have hcoef_nn : 0 ≤ 4 * (Real.exp 1 - 1) / 3 := by
          have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; positivity
        exact (hdirect.trans (mul_le_mul_of_nonneg_left hsum_step hcoef_nn)).trans_eq
          (by rw [pow_succ']; ring)

/-- Sufficient condition for patternwise unsolvability under contraction factor `C > 0`
(generalized to `0 ≤ C`): for any irreducible row-stochastic matrix `P` with stationary
distribution `π`, reconstruction on `d`-ary trees (`1 ≤ d`) with channel `P` is patternwise
unsolvable whenever `C * d < min (1 / 3) (π_min / √(1 - π_min))`. -/
theorem isUnsolvable_of_contraction {d : ℕ} (hd : 1 ≤ d) {P : Matrix S S ℝ} {π : S → ℝ} {C : ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hπ_prob : IsProbDist π) (hstat : IsStationaryMeasure P π) (hC_nonneg : 0 ≤ C)
    (hC : ∀ v : S → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (P *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1))
    (hCd : C * (d : ℝ) <
      min (1 / 3 : ℝ) (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π))) :
    IsUnsolvable d P π := by
  set r : ℝ := (4 * (Real.exp 1 - 1) / 3) * C * (d : ℝ)
  set B : ℝ := √((univ.inf' univ_nonempty π)⁻¹ - 1)
  have hr_nonneg : 0 ≤ r := by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; positivity
  have hr_lt1 : r < 1 := by
    have hexp : Real.exp 1 - 1 < 2 := by linarith [Real.exp_one_lt_d9]
    have hCd3 : C * (d : ℝ) < 1 / 3 := lt_of_lt_of_le hCd (min_le_left _ _)
    have h3 : (4 * (Real.exp 1 - 1) / 3) * (C * (d : ℝ)) ≤ (8 / 3 : ℝ) * (C * (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hr_eq : r = (4 * (Real.exp 1 - 1) / 3) * (C * (d : ℝ)) := by dsimp only [r]; ring
    linarith
  have hlim : Tendsto (fun g : ℕ ↦ r ^ g * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1).mul_const B
  intro T hTEq ε hε; obtain ⟨G, hG⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨G, fun g hg pat _ ↦ ?_⟩
  have hdecay := (weightedL2Norm_memoryVec_le_of_isDaryDepth hP hIrr hπ_prob hstat
    hC_nonneg hC hCd g (T g).1 (T g).2.1 (hTEq g) pat).2
  have hdist := hG g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nonneg g)
    (Real.sqrt_nonneg _))] at hdist
  exact lt_of_le_of_lt hdecay hdist

/-- Singular-value unsolvability criterion: for any irreducible row-stochastic matrix `P` with
stationary distribution `π`, if
`σ₁(P - Π) * d < (√π_min / √π_max) * min (1 / 3) (π_min / √(1 - π_min))` (`1 ≤ d`), then
reconstruction on `d`-ary trees with channel `P` is patternwise unsolvable. -/
theorem isUnsolvable_of_singularValue_sub_stationaryProj {d : ℕ} (hd : 1 ≤ d)
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hπ_prob : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (hσd : (P - stationaryProj π).singularValue 0 * (d : ℝ) <
      (√(univ.inf' univ_nonempty π) / √(univ.sup' univ_nonempty π)) *
        min (1 / 3 : ℝ) (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π))) :
    IsUnsolvable d P π := by
  have hπ_pos := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  set pmin : ℝ := univ.inf' univ_nonempty π; set pmax : ℝ := univ.sup' univ_nonempty π
  have hpmin_pos : 0 < pmin := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ_pos i
  have hpmax_pos : 0 < pmax := lt_of_lt_of_le hpmin_pos (inf'_le_sup'_univ π)
  set C : ℝ := (P - stationaryProj π).singularValue 0 * (√pmax / √pmin)
  have hC_nn : 0 ≤ C :=
    mul_nonneg (Matrix.singularValue_nonneg _ 0)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hCd : C * (d : ℝ) < min (1 / 3 : ℝ) (pmin / √(1 - pmin)) := by
    have hmul := mul_lt_mul_of_pos_left hσd
      (div_pos (Real.sqrt_pos.mpr hpmax_pos) (Real.sqrt_pos.mpr hpmin_pos))
    have hcancel : (√pmax / √pmin) * (√pmin / √pmax) = 1 := by
      field_simp [(Real.sqrt_pos.mpr hpmin_pos).ne', (Real.sqrt_pos.mpr hpmax_pos).ne']
    have hlhs : (√pmax / √pmin) * ((P - stationaryProj π).singularValue 0 * (d : ℝ)) =
        C * (d : ℝ) := by dsimp only [C]; ring
    rwa [hlhs, ← mul_assoc, hcancel, one_mul] at hmul
  exact isUnsolvable_of_contraction hd hP hIrr hπ_prob hstat hC_nn
    (fun _ hv ↦ weightedL2Norm_mulVec_sub_one_le_singularValue hP hπ_prob hπ_pos hv.2) hCd

/-- For every row-stochastic matrix `P` on a nonempty finite state space and every branching bound
`d ≥ 1`, `P.singularValue 0 * d ≥ 1`, whereas the right-hand side of the singular-value
unsolvability threshold is at most `1 / 3`; hence `σ₁` in that corollary must refer to the centered
matrix `P - stationaryProj π` rather than `P`. -/
theorem not_singularValue_zero_mul_lt_cor82 {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    {d : ℕ} (hd : 1 ≤ d) {P : Matrix T T ℝ} (hP : IsStochasticMatrix P) {π : T → ℝ}
    (hπ_pos : ∀ i, 0 < π i) :
    ¬ (P.singularValue 0 * (d : ℝ) <
      (√(univ.inf' univ_nonempty π) / √(univ.sup' univ_nonempty π)) *
        min (1 / 3 : ℝ) (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π))) := by
  have h1_le_sv : 1 ≤ P.singularValue 0 := by
    let u : EuclideanSpace ℝ T := WithLp.toLp 2 (fun _ : T ↦ (1 : ℝ))
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ by
      obtain ⟨i₀⟩ := ‹Nonempty T›
      have := congrArg (fun v : EuclideanSpace ℝ T ↦ v.ofLp i₀) hu0; simp [u] at this
    have hPu : P.toEuclideanLin u = u := by
      ext i; change (P *ᵥ (fun _ : T ↦ (1 : ℝ))) i = 1
      simp [Matrix.mulVec, dotProduct, hP.row_sum i]
    have hop := Matrix.norm_toEuclideanLin_le_spectralNorm P u
    rw [hPu, ← Matrix.singularValue_zero_eq_spectralNorm] at hop; nlinarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlhs_ge1 : 1 ≤ P.singularValue 0 * (d : ℝ) := by nlinarith
  set pmin : ℝ := univ.inf' univ_nonempty π; set pmax : ℝ := univ.sup' univ_nonempty π
  have hpmin_pos : 0 < pmin := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ_pos i
  have hpmax_pos : 0 < pmax := lt_of_lt_of_le hpmin_pos (inf'_le_sup'_univ π)
  have hratio_le1 : √pmin / √pmax ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hpmax_pos)).mpr (Real.sqrt_le_sqrt (inf'_le_sup'_univ π))
  have hrhs_le : (√pmin / √pmax) * min (1 / 3 : ℝ) (pmin / √(1 - pmin)) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_right hratio_le1
      (le_min (by norm_num) (div_nonneg hpmin_pos.le (Real.sqrt_nonneg _)))).trans
      (by rw [one_mul]; exact min_le_left _ _)
  linarith

/-- Reversible spectral unsolvability criterion: for any irreducible, reversible row-stochastic
matrix `P` with stationary distribution `π`, if
`P.secondEigenvalueAbs * d < min (1 / 3) (π_min / √(1 - π_min))` (`1 ≤ d`), then reconstruction
on `d`-ary trees with channel `P` is patternwise unsolvable. -/
theorem isUnsolvable_of_secondEigenvalueAbs {d : ℕ} (hd : 1 ≤ d)
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hθd : P.secondEigenvalueAbs * (d : ℝ) <
      min (1 / 3 : ℝ) (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π))) :
    IsUnsolvable d P π := by
  have hstat := hrev.isStationaryMeasure hP
  have hπ_pos := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  exact isUnsolvable_of_contraction hd hP hIrr hπ_prob hstat
    (Matrix.secondEigenvalueAbs_nonneg P)
    (fun _ hv ↦ weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs hP hrev hπ_prob hπ_pos hv.2)
    hθd

end PatternwiseBounds

end Papers.arxiv_2204_10618
