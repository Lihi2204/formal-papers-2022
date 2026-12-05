module

/- Source paper attribution (adapted work):
   Adapted from: Brett Leroux, Luis Rademacher, "Expansion of random 0/1 polytopes",
   arXiv:2207.03627 (https://arxiv.org/abs/2207.03627; published in Random Structures &
   Algorithms, 2023, https://doi.org/10.1002/rsa.21184). Copyright © 2022–2023 Brett Leroux
   and Luis Rademacher, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2207_03627.Models

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2207_03627.Projection

/-!
# High-Probability Edge and Vertex Expansion of Random $0/1$ Polytopes

Proofs of all five headline theorems on the expansion of random $0/1$ polytopes in
`EuclideanSpace ℝ (Fin d)`:

- **Edge expansion $\ge 1 / (12 d)$ w.h.p.** for the balls-into-bins, binomial, and uniform
  models individually and unified into a single function of $d$ converging to $1$ as
  $d \to \infty$.
- **Vertex expansion $\Omega(1 / d^{3/2})$ w.h.p.** (explicitly $\ge 1 / (48 d \sqrt{d})$) for
  all three models individually and unified.
- **Expansion predicates and isoperimetric numbers**: the general statements use
  `HasPolytopeEdgeExpansion` and `HasPolytopeVertexExpansion` (universal quantification over
  $1 \le |S| \le |V|/2$), avoiding the `sInf ∅ = 0` artifact on $0$- or $1$-vertex outcomes;
  whenever `2 ≤ (P.extremePoints ℝ).ncard`, these are equivalent to
  `α ≤ polytopeEdgeExpansion P _` and `α ≤ polytopeVertexExpansion P _` (exported directly in
  the non-degenerate regimes `2 ≤ n` for balls-into-bins, `d / 2 ^ d < p < 1` for binomial, and
  `2 ≤ n ≤ 2 ^ d` for uniform).
- **Concrete non-vacuity witness** at $d = 2$ exhibiting nontrivial probability measures and
  positive expansion probabilities on non-degenerate $0/1$ polytopes across all three models.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2207_03627`:

- **Balls-into-bins model**: `ballsIntoBins_edgeExpansion_whp`,
  `ballsIntoBins_polytopeEdgeExpansion_whp`,
  `ballsIntoBins_vertexExpansion_whp`,
  `ballsIntoBins_polytopeVertexExpansion_whp`.
- **Binomial model**: `binomialCube_edgeExpansion_whp`,
  `binomialCube_polytopeEdgeExpansion_whp`,
  `binomialCube_edgeExpansion_unitInterval_whp`,
  `binomialCube_vertexExpansion_whp`,
  `binomialCube_polytopeVertexExpansion_whp`,
  `binomialCube_vertexExpansion_unitInterval_whp`.
- **Uniform model**: `uniformCube_edgeExpansion_whp`,
  `uniformCube_polytopeEdgeExpansion_whp`,
  `uniformCube_vertexExpansion_whp`,
  `uniformCube_polytopeVertexExpansion_whp`.
- **Unified headline theorems**: `randomZeroOnePolytope_edgeExpansion_whp`,
  `randomZeroOnePolytope_polytopeEdgeExpansion_whp`,
  `randomZeroOnePolytope_vertexExpansion_whp`,
  `randomZeroOnePolytope_polytopeVertexExpansion_whp`.
- **Concrete intended-domain witness**:
  `exists_randomZeroOnePolytope_intended_domain_witness`.

## Source correspondence

- `main.tex` (`arXiv:2207.03627v1`):
  - : `ballsIntoBins_edgeExpansion_whp`,
    `ballsIntoBins_polytopeEdgeExpansion_whp`.
  - : `binomialCube_edgeExpansion_whp`,
    `binomialCube_polytopeEdgeExpansion_whp`,
    `binomialCube_edgeExpansion_unitInterval_whp`.
  - : `uniformCube_edgeExpansion_whp`,
    `uniformCube_polytopeEdgeExpansion_whp`.
  - : `randomZeroOnePolytope_edgeExpansion_whp`,
    `randomZeroOnePolytope_polytopeEdgeExpansion_whp`.
  - : `ballsIntoBins_vertexExpansion_whp`,
    `ballsIntoBins_polytopeVertexExpansion_whp`,
    `binomialCube_vertexExpansion_whp`,
    `binomialCube_polytopeVertexExpansion_whp`,
    `binomialCube_vertexExpansion_unitInterval_whp`,
    `uniformCube_vertexExpansion_whp`,
    `uniformCube_polytopeVertexExpansion_whp`,
    `randomZeroOnePolytope_vertexExpansion_whp`,
    `randomZeroOnePolytope_polytopeVertexExpansion_whp`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Convex
open scoped unitInterval

namespace Papers.arxiv_2207_03627

/-! ### Private deterministic and probabilistic helpers -/

section Helpers

private lemma hasPolytopeEdgeExpansion_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P Q : Set E} (hPQ : P = Q) {hP : IsPolytope P} {hQ : IsPolytope Q}
    {α : ℝ} (h : HasPolytopeEdgeExpansion Q hQ α) : HasPolytopeEdgeExpansion P hP α := by
  subst hPQ
  exact h

private lemma hasPolytopeVertexExpansion_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P Q : Set E} (hPQ : P = Q) {hP : IsPolytope P} {hQ : IsPolytope Q}
    {α : ℝ} (h : HasPolytopeVertexExpansion Q hQ α) : HasPolytopeVertexExpansion P hP α := by
  subst hPQ
  exact h

private lemma hasPolytopeExpansion_zeroOnePolytope_of_ncard_le {d : ℕ} (hd : 1 ≤ d)
    {V : Set (Fin d → Bool)} (hV : V.ncard ≤ 24 * d) :
    HasPolytopeEdgeExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V)
        (1 / (12 * (d : ℝ))) ∧
      HasPolytopeVertexExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V)
        (1 / (48 * (d : ℝ) * Real.sqrt d)) := by
  have hm : ((zeroOnePolytope V).extremePoints ℝ).ncard ≤ 24 * d := by
    rwa [ncard_extremePoints_zeroOnePolytope]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := by linarith
  have hα_edge : (1 / (12 * (d : ℝ))) * (((24 * d : ℕ) : ℝ) / 2) ≤ 1 := by
    have hmul : (1 / (12 * (d : ℝ))) * (((24 * d : ℕ) : ℝ) / 2) = 1 := by
      push_cast
      field_simp [hd_pos.ne']
      norm_num
    linarith
  have hα_vert : (1 / (48 * (d : ℝ) * Real.sqrt d)) * (((24 * d : ℕ) : ℝ) / 2) ≤ 1 := by
    have hmul :
        (1 / (48 * (d : ℝ) * Real.sqrt d)) * (((24 * d : ℕ) : ℝ) / 2) = 1 / (4 * Real.sqrt d) := by
      push_cast
      field_simp [hd_pos.ne', hsqrt_pos.ne']
      norm_num
    rw [hmul, div_le_one (by positivity)]
    linarith
  exact ⟨hasPolytopeEdgeExpansion_of_ncard_le (isPolytope_zeroOnePolytope V) hm hα_edge,
    hasPolytopeVertexExpansion_of_ncard_le (isPolytope_zeroOnePolytope V) hm hα_vert⟩

private lemma hasPolytopeExpansion_zeroOnePolytope_univ {d : ℕ} (hd : 1 ≤ d) :
    HasPolytopeEdgeExpansion (zeroOnePolytope (Set.univ : Set (Fin d → Bool)))
        (isPolytope_zeroOnePolytope Set.univ) (1 / (12 * (d : ℝ))) ∧
      HasPolytopeVertexExpansion (zeroOnePolytope (Set.univ : Set (Fin d → Bool)))
        (isPolytope_zeroOnePolytope Set.univ) (1 / (48 * (d : ℝ) * Real.sqrt d)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hedge_le : 1 / (12 * (d : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hvert_le : 1 / (48 * (d : ℝ) * Real.sqrt d) ≤ 1 / (4 * Real.sqrt d) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  exact ⟨hasPolytopeEdgeExpansion_congr (zeroOnePolytope_univ_eq_unitCube d)
      ((hasPolytopeEdgeExpansion_unitCube d).mono hedge_le),
    hasPolytopeVertexExpansion_congr (zeroOnePolytope_univ_eq_unitCube d)
      ((hasPolytopeVertexExpansion_unitCube hd).mono hvert_le)⟩

private lemma hasPolytopeExpansion_zeroOnePolytope_of_prefixProj {d k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) {V : Set (Fin d → Bool)} (hcov : CoversPrefixCube hkd V)
    (hfib : FiberCardLe hkd (6 * (d : ℝ)) V) :
    HasPolytopeEdgeExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V)
        (1 / (12 * (d : ℝ))) ∧
      HasPolytopeVertexExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V)
        (1 / (48 * (d : ℝ) * Real.sqrt d)) := by
  have hd : 1 ≤ d := hk.trans hkd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcov' : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ Fin.castLEEmb hkd = u := by
    rw [coversPrefixCube_def] at hcov
    exact hcov
  have hfib' : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ Fin.castLEEmb hkd = u}.ncard : ℝ) ≤
      6 * (d : ℝ) := by
    rw [fiberCardLe_def] at hfib
    exact hfib
  have hedge := hasPolytopeEdgeExpansion_of_coordProj (Fin.castLEEmb hkd) hcov' hfib'
  have h12 : (1 / (12 * (d : ℝ))) = 1 / (2 * (6 * (d : ℝ))) := by ring
  have hvert := hasPolytopeVertexExpansion_of_coordProj hk (Fin.castLEEmb hkd) hcov' hfib'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt_k_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqrt_le : Real.sqrt k ≤ Real.sqrt d := Real.sqrt_le_sqrt (Nat.cast_le.mpr hkd)
  have hvert_le : 1 / (48 * (d : ℝ) * Real.sqrt d) ≤ 1 / (8 * (6 * (d : ℝ)) * Real.sqrt k) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  exact ⟨h12 ▸ hedge, hvert.mono hvert_le⟩

private lemma one_sub_measureReal_le_of_compl_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {G B : Set α} (hG : MeasurableSet G)
    (hsub : Gᶜ ⊆ B) {b : ℝ} (hb : μ.real B ≤ b) :
    1 - b ≤ μ.real G := by
  have hcompl : μ.real Gᶜ = 1 - μ.real G := probReal_compl_eq_one_sub hG
  have hle : μ.real Gᶜ ≤ b := (measureReal_mono hsub).trans hb
  linarith

private noncomputable def ballsBinomErr (d : ℕ) : ℝ :=
  (2 / Real.exp 1) ^ kMin d + (2 * (Real.exp 2 / 27)) ^ kMin d

private lemma ballsBinomErr_mono_of_le {d k : ℕ} (hk : kMin d ≤ k) :
    (2 / Real.exp 1) ^ k + (2 * (Real.exp 2 / 27)) ^ k ≤ ballsBinomErr d :=
  add_le_add
    (pow_le_pow_of_le_one (by positivity) two_div_exp_one_lt_one.le hk)
    (pow_le_pow_of_le_one (by positivity) two_mul_exp_two_div_27_lt_one.le hk)

private noncomputable def ballsBinomLowerBound (d : ℕ) : ℝ :=
  if d < 2 then 0 else 1 - ballsBinomErr d

private lemma tendsto_ballsBinomLowerBound :
    Filter.Tendsto ballsBinomLowerBound Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun d ↦ (2 / Real.exp 1) ^ kMin d) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) two_div_exp_one_lt_one).comp
      tendsto_kMin_atTop
  have h2 : Filter.Tendsto (fun d ↦ (2 * (Real.exp 2 / 27)) ^ kMin d) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) two_mul_exp_two_div_27_lt_one).comp
      tendsto_kMin_atTop
  have herr : Filter.Tendsto (fun d ↦
      (2 / Real.exp 1) ^ kMin d + (2 * (Real.exp 2 / 27)) ^ kMin d) Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  have hsub : Filter.Tendsto (fun d ↦ 1 - ballsBinomErr d) Filter.atTop (nhds 1) := by
    simpa [ballsBinomErr] using tendsto_const_nhds.sub herr
  refine hsub.congr' (Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  have hnot : ¬ (d < 2) := by omega
  simp [ballsBinomLowerBound, hnot]

private noncomputable def uniformErr (d : ℕ) : ℝ :=
  2 * (2 * Real.exp (-(5 / 6 : ℝ))) ^ kMin d +
    2 * (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ kMin d

private noncomputable def uniformLowerBound (d : ℕ) : ℝ :=
  if d < 14 then 0 else 1 - uniformErr d

private lemma tendsto_uniformLowerBound :
    Filter.Tendsto uniformLowerBound Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun d ↦ (2 * Real.exp (-(5 / 6 : ℝ))) ^ kMin d)
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      two_mul_exp_neg_five_sixths_lt_one).comp tendsto_kMin_atTop
  have h2 : Filter.Tendsto
      (fun d ↦ (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ kMin d)
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      two_mul_exp_neg_bennettRate_three_halves_lt_one).comp tendsto_kMin_atTop
  have herr : Filter.Tendsto (fun d ↦
      2 * (2 * Real.exp (-(5 / 6 : ℝ))) ^ kMin d +
        2 * (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ kMin d)
      Filter.atTop (nhds 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul 2)
  have hsub : Filter.Tendsto (fun d ↦ 1 - uniformErr d) Filter.atTop (nhds 1) := by
    simpa [uniformErr] using tendsto_const_nhds.sub herr
  refine hsub.congr' (Filter.eventually_atTop.mpr ⟨14, fun d hd ↦ ?_⟩)
  have hnot : ¬ (d < 14) := by omega
  simp [uniformLowerBound, hnot]

private lemma ballsIntoBins_both_whp_bound (d n : ℕ) (hd : 1 ≤ d) :
    ballsBinomLowerBound d ≤
      (ballsIntoBinsMeasure d n).real
        {ω | HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
            (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ))) ∧
          HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
            (isPolytope_ballsIntoBinsPolytope ω) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  by_cases hd2 : d < 2
  · simp [ballsBinomLowerBound, hd2, measureReal_nonneg]
  · push Not at hd2
    have hnot : ¬ (d < 2) := by omega
    simp only [ballsBinomLowerBound, hnot, ↓reduceIte]
    have hprob : IsProbabilityMeasure (ballsIntoBinsMeasure d n) :=
      isProbabilityMeasure_ballsIntoBinsMeasure d n
    have herr_nn : 0 ≤ ballsBinomErr d := by dsimp only [ballsBinomErr]; positivity
    rcases le_or_gt n d with hnd | hdn
    · have huniv :
          {ω : Fin n → (Fin d → Bool) |
              HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
                  (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ))) ∧
                HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
                  (isPolytope_ballsIntoBinsPolytope ω) (1 / (48 * (d : ℝ) * Real.sqrt d))} =
            Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hrange_ncard : (Set.range ω).ncard ≤ n := by
          classical
          have hrange : Set.range ω = ↑(Finset.univ.image ω) := by ext x; simp
          rw [hrange, Set.ncard_coe_finset]
          exact Finset.card_image_le.trans (by simp)
        have hsmall :=
          hasPolytopeExpansion_zeroOnePolytope_of_ncard_le hd (hrange_ncard.trans (by omega))
        exact ⟨hasPolytopeEdgeExpansion_congr (ballsIntoBinsPolytope_def ω) hsmall.1,
          hasPolytopeVertexExpansion_congr (ballsIntoBinsPolytope_def ω) hsmall.2⟩
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    · rcases le_or_gt (d * 2 ^ d) n with hbig | hmid
      · have hsub :
            {ω : Fin n → (Fin d → Bool) |
                HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
                    (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ))) ∧
                  HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
                    (isPolytope_ballsIntoBinsPolytope ω)
                    (1 / (48 * (d : ℝ) * Real.sqrt d))}ᶜ ⊆
              {ω : Fin n → (Fin d → Bool) | Set.range ω ≠ Set.univ} := by
          intro ω hω hEq
          apply hω
          have hfull := hasPolytopeExpansion_zeroOnePolytope_univ hd
          have hPeq :
              ballsIntoBinsPolytope ω = zeroOnePolytope (Set.univ : Set (Fin d → Bool)) := by
            rw [ballsIntoBinsPolytope_def, hEq]
          exact ⟨hasPolytopeEdgeExpansion_congr hPeq hfull.1,
            hasPolytopeVertexExpansion_congr hPeq hfull.2⟩
        have hb : (ballsIntoBinsMeasure d n).real
            {ω : Fin n → (Fin d → Bool) | Set.range ω ≠ Set.univ} ≤ ballsBinomErr d := by
          refine (ballsIntoBins_fullCube_compl_le hbig).trans ?_
          have hpow : (2 / Real.exp 1) ^ d ≤ (2 / Real.exp 1) ^ kMin d :=
            pow_le_pow_of_le_one (by positivity) two_div_exp_one_lt_one.le (kMin_le_self d)
          have h2nn : 0 ≤ (2 * (Real.exp 2 / 27)) ^ kMin d := by positivity
          dsimp only [ballsBinomErr]
          linarith
        exact one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb
      · let k := projDim n
        have hkd : k ≤ d := (projDim_lt_of_lt hmid).le
        have hk1 : 1 ≤ k := one_le_projDim_of_two_le (by omega)
        have hsub :
            {ω : Fin n → (Fin d → Bool) |
                HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
                    (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ))) ∧
                  HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
                    (isPolytope_ballsIntoBinsPolytope ω)
                    (1 / (48 * (d : ℝ) * Real.sqrt d))}ᶜ ⊆
              {ω : Fin n → (Fin d → Bool) |
                ¬ (CoversPrefixCube hkd (Set.range ω) ∧
                  FiberCardLe hkd (6 * d : ℝ) (Set.range ω))} := by
          intro ω hω ⟨hcov, hfib⟩
          apply hω
          have hproj := hasPolytopeExpansion_zeroOnePolytope_of_prefixProj hk1 hkd hcov hfib
          exact ⟨hasPolytopeEdgeExpansion_congr (ballsIntoBinsPolytope_def ω) hproj.1,
            hasPolytopeVertexExpansion_congr (ballsIntoBinsPolytope_def ω) hproj.2⟩
        have hb : (ballsIntoBinsMeasure d n).real
              {ω : Fin n → (Fin d → Bool) |
                ¬ (CoversPrefixCube hkd (Set.range ω) ∧
                  FiberCardLe hkd (6 * d : ℝ) (Set.range ω))} ≤
            ballsBinomErr d := by
          refine (ballsIntoBins_proj_bad_le hmid).trans ?_
          exact ballsBinomErr_mono_of_le (kMin_le_projDim hdn)
        exact one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb

private lemma binomialCube_both_whp_bound (d : ℕ) (p : unitInterval) (hd : 1 ≤ d) :
    ballsBinomLowerBound d ≤
      (binomialCubeMeasure d p).real
        {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ))) ∧
          HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  by_cases hd2 : d < 2
  · simp [ballsBinomLowerBound, hd2, measureReal_nonneg]
  · push Not at hd2
    have hnot : ¬ (d < 2) := by omega
    simp only [ballsBinomLowerBound, hnot, ↓reduceIte]
    have hprob : IsProbabilityMeasure (binomialCubeMeasure d p) :=
      isProbabilityMeasure_binomialCubeMeasure d p
    rcases le_or_gt ((p : ℝ) * (2 : ℝ) ^ d) d with hp_sm | hp_lg
    · have hsub :
          {S : Set (Fin d → Bool) |
              HasPolytopeEdgeExpansion (zeroOnePolytope S)
                  (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ))) ∧
                HasPolytopeVertexExpansion (zeroOnePolytope S)
                  (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))}ᶜ ⊆
            {S : Set (Fin d → Bool) | (3 * d : ℝ) ≤ (S.ncard : ℝ)} := by
        intro S hS
        by_contra hlt
        simp only [Set.mem_ofPred_eq, not_le] at hlt
        apply hS
        have hnc : S.ncard ≤ 24 * d := by
          have h3 : (S.ncard : ℝ) < ((3 * d : ℕ) : ℝ) := by simpa using hlt
          have hnat : S.ncard < 3 * d := Nat.cast_lt.mp h3
          omega
        exact hasPolytopeExpansion_zeroOnePolytope_of_ncard_le hd hnc
      have hb : (binomialCubeMeasure d p).real
          {S : Set (Fin d → Bool) | (3 * d : ℝ) ≤ (S.ncard : ℝ)} ≤ ballsBinomErr d := by
        refine (binomialCube_small_p_bad_le hp_sm).trans ?_
        have hpow1 : (Real.exp 2 / 27) ^ d ≤ (2 * (Real.exp 2 / 27)) ^ d :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [show (0 : ℝ) ≤ Real.exp 2 / 27 by positivity]) d
        have hpow2 : (2 * (Real.exp 2 / 27)) ^ d ≤ (2 * (Real.exp 2 / 27)) ^ kMin d :=
          pow_le_pow_of_le_one (by positivity) two_mul_exp_two_div_27_lt_one.le (kMin_le_self d)
        have h1nn : 0 ≤ (2 / Real.exp 1) ^ kMin d := by positivity
        dsimp only [ballsBinomErr]
        linarith
      exact one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb
    · let m := Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)
      let k := projDim m
      have hkd : k ≤ d := (projDim_floor_lt hd2 p).le
      have hdm : d ≤ m := Nat.le_floor hp_lg.le
      have hk1 : 1 ≤ k := one_le_projDim_of_two_le (by omega)
      have hsub :
          {S : Set (Fin d → Bool) |
              HasPolytopeEdgeExpansion (zeroOnePolytope S)
                  (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ))) ∧
                HasPolytopeVertexExpansion (zeroOnePolytope S)
                  (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))}ᶜ ⊆
            {S : Set (Fin d → Bool) |
              ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} := by
        intro S hS ⟨hcov, hfib⟩
        exact hS (hasPolytopeExpansion_zeroOnePolytope_of_prefixProj hk1 hkd hcov hfib)
      have hb : (binomialCubeMeasure d p).real
            {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} ≤
          ballsBinomErr d := by
        refine (binomialCube_large_p_proj_bad_le hd2 p).trans ?_
        exact ballsBinomErr_mono_of_le (kMin_le_projDim_of_le hdm)
      exact one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb

private lemma ballsIntoBins_ncard_lt_two_le (d n : ℕ) (hn : 2 ≤ n) :
    (ballsIntoBinsMeasure d n).real
      {ω : Fin n → (Fin d → Bool) | (Set.range ω).ncard < 2} ≤ (1 / 2 : ℝ) ^ d := by
  let B : Set (Fin n → (Fin d → Bool)) := {ω | (Set.range ω).ncard < 2}
  let constFun : (Fin d → Bool) → (Fin n → (Fin d → Bool)) := fun v _ ↦ v
  have hsub : B ⊆ Set.range constFun := by
    intro ω hω
    simp only [B, Set.mem_ofPred_eq] at hω
    let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨ω i₀, funext fun i ↦ ?_⟩
    by_contra hne
    have hpair : ({ω i, ω i₀} : Set (Fin d → Bool)) ⊆ Set.range ω :=
      Set.pair_subset (Set.mem_range_self i) (Set.mem_range_self i₀)
    have h2 : 2 ≤ (Set.range ω).ncard :=
      (Set.ncard_pair (Ne.symm hne)).symm.trans_le (Set.ncard_le_ncard hpair (Set.toFinite _))
    omega
  have hrange_ncard : (Set.range constFun).ncard ≤ 2 ^ d := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le (Set.toFinite Set.univ)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hB_ncard : B.ncard ≤ 2 ^ d :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange_ncard
  have hmeas : (ballsIntoBinsMeasure d n).real B =
      (B.ncard : ℝ) / (((2 ^ d) ^ n : ℕ) : ℝ) := by
    rw [ballsIntoBinsMeasure_def, measureReal_def, ProbabilityTheory.uniformOn_univ,
      Measure.count_apply_finite _ (Set.toFinite B), ← Set.ncard_coe_finset,
      (Set.toFinite B).coe_toFinset, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
    simp only [Fintype.card_fin]
  rw [hmeas]
  have hnum : (B.ncard : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hB_ncard
  have hpow_le : 2 ^ d ≤ (2 ^ d) ^ (n - 1) := Nat.le_self_pow (by omega) (2 ^ d)
  have hsplit : (2 ^ d) ^ n = 2 ^ d * (2 ^ d) ^ (n - 1) := by
    calc (2 ^ d) ^ n = (2 ^ d) ^ (1 + (n - 1)) := by congr 1; omega
      _ = (2 ^ d) ^ 1 * (2 ^ d) ^ (n - 1) := pow_add _ _ _
      _ = 2 ^ d * (2 ^ d) ^ (n - 1) := by rw [pow_one]
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  calc (B.ncard : ℝ) / (((2 ^ d) ^ n : ℕ) : ℝ)
      ≤ ((2 ^ d : ℕ) : ℝ) / (((2 ^ d) ^ n : ℕ) : ℝ) := by gcongr
    _ = (2 : ℝ) ^ d / ((2 : ℝ) ^ d * (((2 ^ d) ^ (n - 1) : ℕ) : ℝ)) := by
        rw [hsplit]; push_cast; rfl
    _ = 1 / (((2 ^ d) ^ (n - 1) : ℕ) : ℝ) := by
        field_simp [h2d_pos.ne']
    _ ≤ 1 / (2 : ℝ) ^ d := by
        refine one_div_le_one_div_of_le h2d_pos ?_
        exact_mod_cast hpow_le
    _ = (1 / 2 : ℝ) ^ d := (one_div_pow (2 : ℝ) d).symm

private lemma ballsIntoBins_measureReal_ge_of_good {d n : ℕ} (hn : 2 ≤ n)
    {E G : Set (Fin n → (Fin d → Bool))}
    (hE : ballsBinomLowerBound d ≤ (ballsIntoBinsMeasure d n).real E)
    (hEG : ∀ ω, ω ∈ E → 2 ≤ (Set.range ω).ncard → ω ∈ G) :
    ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d ≤ (ballsIntoBinsMeasure d n).real G := by
  have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
  let B : Set (Fin n → (Fin d → Bool)) := {ω | (Set.range ω).ncard < 2}
  have hsub : Gᶜ ⊆ Eᶜ ∪ B := by
    intro ω hω
    by_cases hωE : ω ∈ E
    · refine Or.inr ?_
      by_contra hlt
      simp only [B, Set.mem_ofPred_eq, not_lt] at hlt
      exact hω (hEG ω hωE hlt)
    · exact Or.inl hωE
  have hcompl : (ballsIntoBinsMeasure d n).real Eᶜ = 1 - (ballsIntoBinsMeasure d n).real E :=
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
  have hB : (ballsIntoBinsMeasure d n).real B ≤ (1 / 2 : ℝ) ^ d :=
    ballsIntoBins_ncard_lt_two_le d n hn
  have hb : (ballsIntoBinsMeasure d n).real (Eᶜ ∪ B) ≤
      1 - (ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d) := by
    have hu := measureReal_union_le (μ := ballsIntoBinsMeasure d n) Eᶜ B
    linarith
  simpa using one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb

private lemma two_le_ncard_of_coversPrefixCube {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {S : Set (Fin d → Bool)} (hcov : CoversPrefixCube hkd S) :
    2 ≤ S.ncard := by
  rw [coversPrefixCube_def] at hcov
  obtain ⟨v₀, hv₀, hv₀u⟩ := hcov (fun _ ↦ false)
  obtain ⟨v₁, hv₁, hv₁u⟩ := hcov (fun _ ↦ true)
  have hne : v₀ ≠ v₁ := fun h ↦ by
    have h0 : (v₀ ∘ Fin.castLE hkd) ⟨0, hk⟩ = (v₁ ∘ Fin.castLE hkd) ⟨0, hk⟩ := by rw [h]
    rw [hv₀u, hv₁u] at h0
    simp at h0
  exact (Set.ncard_pair hne).symm.trans_le
    (Set.ncard_le_ncard (Set.pair_subset hv₀ hv₁) (Set.toFinite S))

private lemma binomialCube_large_p_both_whp_bound (d : ℕ) (p : unitInterval)
    (hp : (d : ℝ) / (2 : ℝ) ^ d < (p : ℝ)) :
    ballsBinomLowerBound d ≤
      (binomialCubeMeasure d p).real
        {S | 1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) ∧
          1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
  by_cases hd2 : d < 2
  · simp [ballsBinomLowerBound, hd2, measureReal_nonneg]
  · push Not at hd2
    have hnot : ¬ (d < 2) := by omega
    simp only [ballsBinomLowerBound, hnot, ↓reduceIte]
    have hprob : IsProbabilityMeasure (binomialCubeMeasure d p) :=
      isProbabilityMeasure_binomialCubeMeasure d p
    have hp_lg : (d : ℝ) < (p : ℝ) * (2 : ℝ) ^ d :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hp
    let m := Nat.floor ((p : ℝ) * (2 : ℝ) ^ d)
    let k := projDim m
    have hkd : k ≤ d := (projDim_floor_lt hd2 p).le
    have hdm : d ≤ m := Nat.le_floor hp_lg.le
    have hk1 : 1 ≤ k := one_le_projDim_of_two_le (by omega)
    have hsub :
        {S : Set (Fin d → Bool) |
            1 / (12 * (d : ℝ)) ≤
                polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) ∧
              1 / (48 * (d : ℝ) * Real.sqrt d) ≤
                polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)}ᶜ ⊆
          {S : Set (Fin d → Bool) |
            ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} := by
      intro S hS ⟨hcov, hfib⟩
      apply hS
      have hxp := hasPolytopeExpansion_zeroOnePolytope_of_prefixProj hk1 hkd hcov hfib
      have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
        rw [ncard_extremePoints_zeroOnePolytope]
        exact two_le_ncard_of_coversPrefixCube hk1 hkd hcov
      exact ⟨(hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
          (isPolytope_zeroOnePolytope S) hcard).mp hxp.1,
        (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
          (isPolytope_zeroOnePolytope S) hcard).mp hxp.2⟩
    have hb : (binomialCubeMeasure d p).real
          {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} ≤
        ballsBinomErr d := by
      refine (binomialCube_large_p_proj_bad_le hd2 p).trans ?_
      exact ballsBinomErr_mono_of_le (kMin_le_projDim_of_le hdm)
    exact one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb

private lemma uniformCubeMeasure_real_eq_one_of_ncard_eq {d n : ℕ} (hn : n ≤ 2 ^ d)
    {A : Set (Fin d → Bool) → Prop} (hA : ∀ S : Set (Fin d → Bool), S.ncard = n → A S) :
    (uniformCubeMeasure d n).real {S | A S} = 1 := by
  rw [uniformCubeMeasure_def, ProbabilityTheory.uniformSetMeasure_real_apply]
  have hset : {S ∈ {S : Set (Fin d → Bool) | A S} | S.ncard = n} =
      {S : Set (Fin d → Bool) | S.ncard = n} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA S h, h⟩⟩
  rw [hset, ProbabilityTheory.ncard_setOf_ncard_eq]
  have hcard : n ≤ Fintype.card (Fin d → Bool) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hn
  have hpos : (0 : ℝ) < ((Fintype.card (Fin d → Bool)).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hcard)
  exact div_self hpos.ne'

private lemma uniformCubeMeasure_real_congr_of_ncard_eq {d n : ℕ}
    {A B : Set (Set (Fin d → Bool))}
    (hAB : ∀ S : Set (Fin d → Bool), S.ncard = n → (S ∈ A ↔ S ∈ B)) :
    (uniformCubeMeasure d n).real A = (uniformCubeMeasure d n).real B := by
  rw [uniformCubeMeasure_def, ProbabilityTheory.uniformSetMeasure_real_apply,
    ProbabilityTheory.uniformSetMeasure_real_apply]
  have hset : {S ∈ A | S.ncard = n} = {S ∈ B | S.ncard = n} := by
    ext S
    simp only [Set.mem_sep_iff]
    exact ⟨fun ⟨hSA, hSn⟩ ↦ ⟨(hAB S hSn).mp hSA, hSn⟩,
      fun ⟨hSB, hSn⟩ ↦ ⟨(hAB S hSn).mpr hSB, hSn⟩⟩
  rw [hset]

private lemma uniformCube_both_whp_bound (d n : ℕ) (hd : 1 ≤ d) (hn2 : n ≤ 2 ^ d) :
    uniformLowerBound d ≤
      (uniformCubeMeasure d n).real
        {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ))) ∧
          HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  by_cases hd14 : d < 14
  · simp [uniformLowerBound, hd14, measureReal_nonneg]
  · push Not at hd14
    have hnot : ¬ (d < 14) := by omega
    simp only [uniformLowerBound, hnot, ↓reduceIte]
    have hprob : IsProbabilityMeasure (uniformCubeMeasure d n) :=
      isProbabilityMeasure_uniformCubeMeasure hn2
    rcases le_or_gt n (24 * d) with hsm | hlg
    · have herr_nn : 0 ≤ uniformErr d := by dsimp only [uniformErr]; positivity
      have heq1 := uniformCubeMeasure_real_eq_one_of_ncard_eq hn2 fun S hSn ↦
        hasPolytopeExpansion_zeroOnePolytope_of_ncard_le hd (hSn.symm ▸ hsm)
      rw [heq1]
      linarith
    · let k := projDim n
      have hkd : k ≤ d := (projDim_lt_of_le_two_pow (by omega) hn2).le
      have hk1 : 1 ≤ k := one_le_projDim_of_two_le (by omega)
      have hsub :
          {S : Set (Fin d → Bool) |
              HasPolytopeEdgeExpansion (zeroOnePolytope S)
                  (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ))) ∧
                HasPolytopeVertexExpansion (zeroOnePolytope S)
                  (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))}ᶜ ⊆
            {S : Set (Fin d → Bool) |
              ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} := by
        intro S hS ⟨hcov, hfib⟩
        exact hS (hasPolytopeExpansion_zeroOnePolytope_of_prefixProj hk1 hkd hcov hfib)
      have hb : (uniformCubeMeasure d n).real
            {S : Set (Fin d → Bool) | ¬ (CoversPrefixCube hkd S ∧ FiberCardLe hkd (6 * d : ℝ) S)} ≤
          uniformErr d := by
        refine (uniformCube_proj_bad_le hd14 hlg hn2).trans ?_
        have hkmin : kMin d ≤ k := kMin_le_projDim (by omega)
        have h1 : (2 * Real.exp (-(5 / 6 : ℝ))) ^ k ≤ (2 * Real.exp (-(5 / 6 : ℝ))) ^ kMin d :=
          pow_le_pow_of_le_one (by positivity) two_mul_exp_neg_five_sixths_lt_one.le hkmin
        have h2 : (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ k ≤
            (2 * Real.exp (-ProbabilityTheory.bennettRate (3 / 2 : ℝ))) ^ kMin d :=
          pow_le_pow_of_le_one (by positivity)
            two_mul_exp_neg_bennettRate_three_halves_lt_one.le hkmin
        dsimp only [uniformErr]
        linarith
      exact one_sub_measureReal_le_of_compl_subset (Set.toFinite _).measurableSet hsub hb

private lemma one_div_48_mul_sqrt_eq_rpow {d : ℕ} (hd : 1 ≤ d) :
    (1 / 48 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 2) = 1 / (48 * (d : ℝ) * Real.sqrt d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrpow : (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) * Real.sqrt d := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hd_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  ring

end Helpers

/-! ### High-probability edge expansion for the three random models -/

section EdgeExpansionTheorems

/-- **Balls-into-bins edge expansion**: there exists a function `f : ℕ → ℝ` converging to `1` as
`d → ∞` such that for every `d ≥ 1` and `n : ℕ`, the probability under `ballsIntoBinsMeasure d n`
that `ballsIntoBinsPolytope ω` has edge expansion at least `1 / (12 * d)` is at least `f d`. -/
theorem ballsIntoBins_edgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d →
        f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
            (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ)))} := by
  refine ⟨ballsBinomLowerBound, tendsto_ballsBinomLowerBound, fun d n hd ↦ ?_⟩
  have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
  exact (ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.1)

/-- **Balls-into-bins edge expansion (isoperimetric-number form)**: there exists `f : ℕ → ℝ`
converging to `1` as `d → ∞` such that for every `d ≥ 1` and `n ≥ 2`, the probability under
`ballsIntoBinsMeasure d n` that `1 / (12 * d) ≤ polytopeEdgeExpansion (ballsIntoBinsPolytope ω) _`
is at least `f d`. -/
theorem ballsIntoBins_polytopeEdgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d → 2 ≤ n →
        f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | 1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (ballsIntoBinsPolytope ω)
              (isPolytope_ballsIntoBinsPolytope ω)} := by
  refine ⟨fun d ↦ ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d, ?_, fun d n hd hn2 ↦ ?_⟩
  · simpa using tendsto_ballsBinomLowerBound.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  · have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
    have hE : ballsBinomLowerBound d ≤ (ballsIntoBinsMeasure d n).real
        {ω | HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
          (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ)))} :=
      (ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.1)
    refine ballsIntoBins_measureReal_ge_of_good hn2 hE fun ω hωE hnc ↦ ?_
    have hcard : 2 ≤ ((ballsIntoBinsPolytope ω).extremePoints ℝ).ncard := by
      rw [ballsIntoBinsPolytope_def, ncard_extremePoints_zeroOnePolytope]
      exact hnc
    exact (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
      (isPolytope_ballsIntoBinsPolytope ω) hcard).mp hωE

/-- **Binomial edge expansion (unconditional on `p : unitInterval`)**: there exists `f : ℕ → ℝ`
converging to `1` as `d → ∞` such that for every `d ≥ 1` and `p : unitInterval`, the probability
under `binomialCubeMeasure d p` that `zeroOnePolytope S` has edge expansion at least `1 / (12 * d)`
is at least `f d`. -/
theorem binomialCube_edgeExpansion_unitInterval_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d : ℕ) (p : unitInterval), 1 ≤ d →
        f d ≤ (binomialCubeMeasure d p).real
          {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} := by
  refine ⟨ballsBinomLowerBound, tendsto_ballsBinomLowerBound, fun d p hd ↦ ?_⟩
  have hprob := isProbabilityMeasure_binomialCubeMeasure d p
  exact (binomialCube_both_whp_bound d p hd).trans (measureReal_mono fun _ h ↦ h.1)

/-- **Binomial edge expansion**: there exists `f : ℕ → ℝ` converging to `1` as `d → ∞` such that
for every `d ≥ 1` and `p ∈ (0, 1)`, the probability under `binomialCubeMeasure d p` that
`zeroOnePolytope S` has edge expansion at least `1 / (12 * d)` is at least `f d`. -/
theorem binomialCube_edgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d : ℕ) (p : unitInterval), 1 ≤ d → 0 < (p : ℝ) → (p : ℝ) < 1 →
        f d ≤ (binomialCubeMeasure d p).real
          {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} := by
  obtain ⟨f, hf, hbound⟩ := binomialCube_edgeExpansion_unitInterval_whp
  exact ⟨f, hf, fun d p hd _ _ ↦ hbound d p hd⟩

/-- **Binomial edge expansion (isoperimetric-number form)**: there exists `f : ℕ → ℝ` converging
to `1` as `d → ∞` such that for every `d ≥ 1` and `p ∈ (d / 2 ^ d, 1)`, the probability under
`binomialCubeMeasure d p` that `1 / (12 * d) ≤ polytopeEdgeExpansion (zeroOnePolytope S) _` is at
least `f d`. -/
theorem binomialCube_polytopeEdgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d : ℕ) (p : unitInterval), 1 ≤ d → (d : ℝ) / (2 : ℝ) ^ d < (p : ℝ) → (p : ℝ) < 1 →
        f d ≤ (binomialCubeMeasure d p).real
          {S | 1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
  refine ⟨ballsBinomLowerBound, tendsto_ballsBinomLowerBound, fun d p _ hp _ ↦ ?_⟩
  have hprob := isProbabilityMeasure_binomialCubeMeasure d p
  exact (binomialCube_large_p_both_whp_bound d p hp).trans (measureReal_mono fun _ h ↦ h.1)

/-- **Uniform edge expansion**: there exists `f : ℕ → ℝ` converging to `1` as `d → ∞` such that
for every `d ≥ 1` and `1 ≤ n ≤ 2 ^ d`, the probability under `uniformCubeMeasure d n` that
`zeroOnePolytope S` has edge expansion at least `1 / (12 * d)` is at least `f d`. -/
theorem uniformCube_edgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → n ≤ 2 ^ d →
        f d ≤ (uniformCubeMeasure d n).real
          {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} := by
  refine ⟨uniformLowerBound, tendsto_uniformLowerBound, fun d n hd _ hn2 ↦ ?_⟩
  have hprob := isProbabilityMeasure_uniformCubeMeasure hn2
  exact (uniformCube_both_whp_bound d n hd hn2).trans (measureReal_mono fun _ h ↦ h.1)

/-- **Uniform edge expansion (isoperimetric-number form)**: there exists `f : ℕ → ℝ` converging to
`1` as `d → ∞` such that for every `d ≥ 1` and `2 ≤ n ≤ 2 ^ d`, the probability under
`uniformCubeMeasure d n` that `1 / (12 * d) ≤ polytopeEdgeExpansion (zeroOnePolytope S) _` is at
least `f d`. -/
theorem uniformCube_polytopeEdgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d → 2 ≤ n → n ≤ 2 ^ d →
        f d ≤ (uniformCubeMeasure d n).real
          {S | 1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
  refine ⟨uniformLowerBound, tendsto_uniformLowerBound, fun d n hd hn2 hn2d ↦ ?_⟩
  have hprob := isProbabilityMeasure_uniformCubeMeasure hn2d
  have h1 : uniformLowerBound d ≤
      (uniformCubeMeasure d n).real
        {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
          (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} :=
    (uniformCube_both_whp_bound d n hd hn2d).trans (measureReal_mono fun _ h ↦ h.1)
  have hcongr :
      (uniformCubeMeasure d n).real
          {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} =
        (uniformCubeMeasure d n).real
          {S | 1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
    refine uniformCubeMeasure_real_congr_of_ncard_eq fun S hSn ↦ ?_
    have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
      rw [ncard_extremePoints_zeroOnePolytope, hSn]
      exact hn2
    exact hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion (isPolytope_zeroOnePolytope S) hcard
  exact hcongr ▸ h1

/-- **Unified random $0/1$ polytope edge expansion**: there exists a single function `f : ℕ → ℝ`
converging to `1` as `d → ∞` such that for every `d ≥ 1`, a random $0/1$ polytope distributed
according to the balls-into-bins model (`n : ℕ`), the binomial model (`p ∈ (0, 1)`), or the uniform
model (`1 ≤ n ≤ 2 ^ d`) has edge expansion at least `1 / (12 * d)` with probability at least
`f d`. -/
theorem randomZeroOnePolytope_edgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ d : ℕ, 1 ≤ d →
        (∀ n : ℕ, f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
            (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ)))}) ∧
        (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
          f d ≤ (binomialCubeMeasure d p).real
            {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
              (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))}) ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ d →
          f d ≤ (uniformCubeMeasure d n).real
            {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
              (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))}) := by
  let f : ℕ → ℝ := fun d ↦ min (ballsBinomLowerBound d) (uniformLowerBound d)
  have hf : Filter.Tendsto f Filter.atTop (nhds 1) := by
    simpa only [f, min_self] using tendsto_ballsBinomLowerBound.min tendsto_uniformLowerBound
  refine ⟨f, hf, fun d hd ↦ ⟨?_, ?_, ?_⟩⟩
  · intro n
    have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
    exact (min_le_left _ _).trans
      ((ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.1))
  · intro p _ _
    have hprob := isProbabilityMeasure_binomialCubeMeasure d p
    exact (min_le_left _ _).trans
      ((binomialCube_both_whp_bound d p hd).trans (measureReal_mono fun _ h ↦ h.1))
  · intro n _ hn2d
    have hprob := isProbabilityMeasure_uniformCubeMeasure hn2d
    exact (min_le_right _ _).trans
      ((uniformCube_both_whp_bound d n hd hn2d).trans (measureReal_mono fun _ h ↦ h.1))

/-- **Unified random $0/1$ polytope edge expansion (isoperimetric-number form)**: there exists a
single function `f : ℕ → ℝ` converging to `1` as `d → ∞` such that for every `d ≥ 1`, a random
$0/1$ polytope in the non-degenerate regime under any of the three models (balls-into-bins with
`2 ≤ n`, binomial with `d / 2 ^ d < p < 1`, or uniform with `2 ≤ n ≤ 2 ^ d`) satisfies
`1 / (12 * d) ≤ polytopeEdgeExpansion P _` with probability at least `f d`. -/
theorem randomZeroOnePolytope_polytopeEdgeExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ d : ℕ, 1 ≤ d →
        (∀ n : ℕ, 2 ≤ n → f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | 1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (ballsIntoBinsPolytope ω)
              (isPolytope_ballsIntoBinsPolytope ω)}) ∧
        (∀ p : unitInterval, (d : ℝ) / (2 : ℝ) ^ d < (p : ℝ) → (p : ℝ) < 1 →
          f d ≤ (binomialCubeMeasure d p).real
            {S | 1 / (12 * (d : ℝ)) ≤
              polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)}) ∧
        (∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ d →
          f d ≤ (uniformCubeMeasure d n).real
            {S | 1 / (12 * (d : ℝ)) ≤
              polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)}) := by
  let f : ℕ → ℝ := fun d ↦ min (ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d) (uniformLowerBound d)
  have hf1 : Filter.Tendsto (fun d ↦ ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_ballsBinomLowerBound.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hf : Filter.Tendsto f Filter.atTop (nhds 1) := by
    simpa only [f, min_self] using hf1.min tendsto_uniformLowerBound
  refine ⟨f, hf, fun d hd ↦ ⟨?_, ?_, ?_⟩⟩
  · intro n hn2
    have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
    have hE : ballsBinomLowerBound d ≤ (ballsIntoBinsMeasure d n).real
        {ω | HasPolytopeEdgeExpansion (ballsIntoBinsPolytope ω)
          (isPolytope_ballsIntoBinsPolytope ω) (1 / (12 * (d : ℝ)))} :=
      (ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.1)
    refine (min_le_left _ _).trans (ballsIntoBins_measureReal_ge_of_good hn2 hE fun ω hωE hnc ↦ ?_)
    have hcard : 2 ≤ ((ballsIntoBinsPolytope ω).extremePoints ℝ).ncard := by
      rw [ballsIntoBinsPolytope_def, ncard_extremePoints_zeroOnePolytope]
      exact hnc
    exact (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
      (isPolytope_ballsIntoBinsPolytope ω) hcard).mp hωE
  · intro p hp _
    have hprob := isProbabilityMeasure_binomialCubeMeasure d p
    have hle : ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d ≤ ballsBinomLowerBound d :=
      sub_le_self _ (by positivity)
    exact (min_le_left _ _).trans
      (hle.trans
        ((binomialCube_large_p_both_whp_bound d p hp).trans (measureReal_mono fun _ h ↦ h.1)))
  · intro n hn2 hn2d
    have hprob := isProbabilityMeasure_uniformCubeMeasure hn2d
    have h1 : uniformLowerBound d ≤
        (uniformCubeMeasure d n).real
          {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} :=
      (uniformCube_both_whp_bound d n hd hn2d).trans (measureReal_mono fun _ h ↦ h.1)
    have hcongr :
        (uniformCubeMeasure d n).real
            {S | HasPolytopeEdgeExpansion (zeroOnePolytope S)
              (isPolytope_zeroOnePolytope S) (1 / (12 * (d : ℝ)))} =
          (uniformCubeMeasure d n).real
            {S | 1 / (12 * (d : ℝ)) ≤
              polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
      refine uniformCubeMeasure_real_congr_of_ncard_eq fun S hSn ↦ ?_
      have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
        rw [ncard_extremePoints_zeroOnePolytope, hSn]
        exact hn2
      exact hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
        (isPolytope_zeroOnePolytope S) hcard
    exact (min_le_right _ _).trans (hcongr ▸ h1)

end EdgeExpansionTheorems

/-! ### High-probability vertex expansion for the three random models -/

section VertexExpansionTheorems

/-- **Balls-into-bins vertex expansion**: there exists `f : ℕ → ℝ` converging to `1` as `d → ∞`
such that for every `d ≥ 1` and `n : ℕ`, the probability under `ballsIntoBinsMeasure d n` that
`ballsIntoBinsPolytope ω` has vertex expansion at least `1 / (48 * d * Real.sqrt d)` is at least
`f d`. -/
theorem ballsIntoBins_vertexExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d →
        f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
            (isPolytope_ballsIntoBinsPolytope ω) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  refine ⟨ballsBinomLowerBound, tendsto_ballsBinomLowerBound, fun d n hd ↦ ?_⟩
  have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
  exact (ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.2)

/-- **Balls-into-bins vertex expansion (isoperimetric-number form)**: there exists `f : ℕ → ℝ`
converging to `1` as `d → ∞` such that for every `d ≥ 1` and `n ≥ 2`, the probability under
`ballsIntoBinsMeasure d n` that
`1 / (48 * d * Real.sqrt d) ≤ polytopeVertexExpansion (ballsIntoBinsPolytope ω) _` is at least
`f d`. -/
theorem ballsIntoBins_polytopeVertexExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d → 2 ≤ n →
        f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (ballsIntoBinsPolytope ω)
              (isPolytope_ballsIntoBinsPolytope ω)} := by
  refine ⟨fun d ↦ ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d, ?_, fun d n hd hn2 ↦ ?_⟩
  · simpa using tendsto_ballsBinomLowerBound.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  · have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
    have hV : ballsBinomLowerBound d ≤ (ballsIntoBinsMeasure d n).real
        {ω | HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
          (isPolytope_ballsIntoBinsPolytope ω) (1 / (48 * (d : ℝ) * Real.sqrt d))} :=
      (ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.2)
    refine ballsIntoBins_measureReal_ge_of_good hn2 hV fun ω hωV hnc ↦ ?_
    have hcard : 2 ≤ ((ballsIntoBinsPolytope ω).extremePoints ℝ).ncard := by
      rw [ballsIntoBinsPolytope_def, ncard_extremePoints_zeroOnePolytope]
      exact hnc
    exact (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
      (isPolytope_ballsIntoBinsPolytope ω) hcard).mp hωV

/-- **Binomial vertex expansion (unconditional on `p : unitInterval`)**: there exists `f : ℕ → ℝ`
converging to `1` as `d → ∞` such that for every `d ≥ 1` and `p : unitInterval`, the probability
under `binomialCubeMeasure d p` that `zeroOnePolytope S` has vertex expansion at least
`1 / (48 * d * Real.sqrt d)` is at least `f d`. -/
theorem binomialCube_vertexExpansion_unitInterval_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d : ℕ) (p : unitInterval), 1 ≤ d →
        f d ≤ (binomialCubeMeasure d p).real
          {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  refine ⟨ballsBinomLowerBound, tendsto_ballsBinomLowerBound, fun d p hd ↦ ?_⟩
  have hprob := isProbabilityMeasure_binomialCubeMeasure d p
  exact (binomialCube_both_whp_bound d p hd).trans (measureReal_mono fun _ h ↦ h.2)

/-- **Binomial vertex expansion**: there exists `f : ℕ → ℝ` converging to `1` as `d → ∞` such that
for every `d ≥ 1` and `p ∈ (0, 1)`, the probability under `binomialCubeMeasure d p` that
`zeroOnePolytope S` has vertex expansion at least `1 / (48 * d * Real.sqrt d)` is at least
`f d`. -/
theorem binomialCube_vertexExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d : ℕ) (p : unitInterval), 1 ≤ d → 0 < (p : ℝ) → (p : ℝ) < 1 →
        f d ≤ (binomialCubeMeasure d p).real
          {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  obtain ⟨f, hf, hbound⟩ := binomialCube_vertexExpansion_unitInterval_whp
  exact ⟨f, hf, fun d p hd _ _ ↦ hbound d p hd⟩

/-- **Binomial vertex expansion (isoperimetric-number form)**: there exists `f : ℕ → ℝ` converging
to `1` as `d → ∞` such that for every `d ≥ 1` and `p ∈ (d / 2 ^ d, 1)`, the probability under
`binomialCubeMeasure d p` that
`1 / (48 * d * Real.sqrt d) ≤ polytopeVertexExpansion (zeroOnePolytope S) _` is at least
`f d`. -/
theorem binomialCube_polytopeVertexExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d : ℕ) (p : unitInterval), 1 ≤ d → (d : ℝ) / (2 : ℝ) ^ d < (p : ℝ) → (p : ℝ) < 1 →
        f d ≤ (binomialCubeMeasure d p).real
          {S | 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
  refine ⟨ballsBinomLowerBound, tendsto_ballsBinomLowerBound, fun d p _ hp _ ↦ ?_⟩
  have hprob := isProbabilityMeasure_binomialCubeMeasure d p
  exact (binomialCube_large_p_both_whp_bound d p hp).trans (measureReal_mono fun _ h ↦ h.2)

/-- **Uniform vertex expansion**: there exists `f : ℕ → ℝ` converging to `1` as `d → ∞` such that
for every `d ≥ 1` and `1 ≤ n ≤ 2 ^ d`, the probability under `uniformCubeMeasure d n` that
`zeroOnePolytope S` has vertex expansion at least `1 / (48 * d * Real.sqrt d)` is at least
`f d`. -/
theorem uniformCube_vertexExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → n ≤ 2 ^ d →
        f d ≤ (uniformCubeMeasure d n).real
          {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} := by
  refine ⟨uniformLowerBound, tendsto_uniformLowerBound, fun d n hd _ hn2 ↦ ?_⟩
  have hprob := isProbabilityMeasure_uniformCubeMeasure hn2
  exact (uniformCube_both_whp_bound d n hd hn2).trans (measureReal_mono fun _ h ↦ h.2)

/-- **Uniform vertex expansion (isoperimetric-number form)**: there exists `f : ℕ → ℝ` converging
to `1` as `d → ∞` such that for every `d ≥ 1` and `2 ≤ n ≤ 2 ^ d`, the probability under
`uniformCubeMeasure d n` that `1 / (48 * d * Real.sqrt d) ≤ polytopeVertexExpansion ...` is at
least `f d`. -/
theorem uniformCube_polytopeVertexExpansion_whp :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ (d n : ℕ), 1 ≤ d → 2 ≤ n → n ≤ 2 ^ d →
        f d ≤ (uniformCubeMeasure d n).real
          {S | 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
  refine ⟨uniformLowerBound, tendsto_uniformLowerBound, fun d n hd hn2 hn2d ↦ ?_⟩
  have hprob := isProbabilityMeasure_uniformCubeMeasure hn2d
  have h1 : uniformLowerBound d ≤
      (uniformCubeMeasure d n).real
        {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
          (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} :=
    (uniformCube_both_whp_bound d n hd hn2d).trans (measureReal_mono fun _ h ↦ h.2)
  have hcongr :
      (uniformCubeMeasure d n).real
          {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} =
        (uniformCubeMeasure d n).real
          {S | 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
    refine uniformCubeMeasure_real_congr_of_ncard_eq fun S hSn ↦ ?_
    have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
      rw [ncard_extremePoints_zeroOnePolytope, hSn]
      exact hn2
    exact hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
      (isPolytope_zeroOnePolytope S) hcard
  exact hcongr ▸ h1

/-- **Unified random $0/1$ polytope vertex expansion**: there exist a constant `c > 0` (explicitly
`1 / 48`) and a function `f : ℕ → ℝ` converging to `1` as `d → ∞` such that for every `d ≥ 1`,
the vertex expansion of a random $0/1$ polytope under any of the three models (balls-into-bins,
binomial with `p ∈ (0, 1)`, or uniform with `1 ≤ n ≤ 2 ^ d`) is at least `c / (d : ℝ) ^ (3 / 2)`
with probability at least `f d`. -/
theorem randomZeroOnePolytope_vertexExpansion_whp :
    ∃ c > 0, ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ d : ℕ, 1 ≤ d →
        (∀ n : ℕ, f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
            (isPolytope_ballsIntoBinsPolytope ω) (c / (d : ℝ) ^ ((3 : ℝ) / 2))}) ∧
        (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
          f d ≤ (binomialCubeMeasure d p).real
            {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
              (isPolytope_zeroOnePolytope S) (c / (d : ℝ) ^ ((3 : ℝ) / 2))}) ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ d →
          f d ≤ (uniformCubeMeasure d n).real
            {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
              (isPolytope_zeroOnePolytope S) (c / (d : ℝ) ^ ((3 : ℝ) / 2))}) := by
  let f : ℕ → ℝ := fun d ↦ min (ballsBinomLowerBound d) (uniformLowerBound d)
  have hf : Filter.Tendsto f Filter.atTop (nhds 1) := by
    simpa only [f, min_self] using tendsto_ballsBinomLowerBound.min tendsto_uniformLowerBound
  refine ⟨1 / 48, by norm_num, f, hf, fun d hd ↦ ?_⟩
  rw [one_div_48_mul_sqrt_eq_rpow hd]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
    exact (min_le_left _ _).trans
      ((ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.2))
  · intro p _ _
    have hprob := isProbabilityMeasure_binomialCubeMeasure d p
    exact (min_le_left _ _).trans
      ((binomialCube_both_whp_bound d p hd).trans (measureReal_mono fun _ h ↦ h.2))
  · intro n _ hn2d
    have hprob := isProbabilityMeasure_uniformCubeMeasure hn2d
    exact (min_le_right _ _).trans
      ((uniformCube_both_whp_bound d n hd hn2d).trans (measureReal_mono fun _ h ↦ h.2))

/-- **Unified random $0/1$ polytope vertex expansion (isoperimetric-number form)**: there exist a
constant `c > 0` (explicitly `1 / 48`) and a function `f : ℕ → ℝ` converging to `1` as `d → ∞`
such that for every `d ≥ 1`, a random $0/1$ polytope in the non-degenerate regime under any of
the three models (balls-into-bins with `2 ≤ n`, binomial with `d / 2 ^ d < p < 1`, or uniform
with `2 ≤ n ≤ 2 ^ d`) satisfies `c / (d : ℝ) ^ (3 / 2) ≤ polytopeVertexExpansion P _` with
probability at least `f d`. -/
theorem randomZeroOnePolytope_polytopeVertexExpansion_whp :
    ∃ c > 0, ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 1) ∧
      ∀ d : ℕ, 1 ≤ d →
        (∀ n : ℕ, 2 ≤ n → f d ≤ (ballsIntoBinsMeasure d n).real
          {ω | c / (d : ℝ) ^ ((3 : ℝ) / 2) ≤
            polytopeVertexExpansion (ballsIntoBinsPolytope ω)
              (isPolytope_ballsIntoBinsPolytope ω)}) ∧
        (∀ p : unitInterval, (d : ℝ) / (2 : ℝ) ^ d < (p : ℝ) → (p : ℝ) < 1 →
          f d ≤ (binomialCubeMeasure d p).real
            {S | c / (d : ℝ) ^ ((3 : ℝ) / 2) ≤
              polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)}) ∧
        (∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ d →
          f d ≤ (uniformCubeMeasure d n).real
            {S | c / (d : ℝ) ^ ((3 : ℝ) / 2) ≤
              polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)}) := by
  let f : ℕ → ℝ := fun d ↦ min (ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d) (uniformLowerBound d)
  have hf1 : Filter.Tendsto (fun d ↦ ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_ballsBinomLowerBound.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hf : Filter.Tendsto f Filter.atTop (nhds 1) := by
    simpa only [f, min_self] using hf1.min tendsto_uniformLowerBound
  refine ⟨1 / 48, by norm_num, f, hf, fun d hd ↦ ?_⟩
  rw [one_div_48_mul_sqrt_eq_rpow hd]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn2
    have hprob := isProbabilityMeasure_ballsIntoBinsMeasure d n
    have hV : ballsBinomLowerBound d ≤ (ballsIntoBinsMeasure d n).real
        {ω | HasPolytopeVertexExpansion (ballsIntoBinsPolytope ω)
          (isPolytope_ballsIntoBinsPolytope ω) (1 / (48 * (d : ℝ) * Real.sqrt d))} :=
      (ballsIntoBins_both_whp_bound d n hd).trans (measureReal_mono fun _ h ↦ h.2)
    refine (min_le_left _ _).trans (ballsIntoBins_measureReal_ge_of_good hn2 hV fun ω hωV hnc ↦ ?_)
    have hcard : 2 ≤ ((ballsIntoBinsPolytope ω).extremePoints ℝ).ncard := by
      rw [ballsIntoBinsPolytope_def, ncard_extremePoints_zeroOnePolytope]
      exact hnc
    exact (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
      (isPolytope_ballsIntoBinsPolytope ω) hcard).mp hωV
  · intro p hp _
    have hprob := isProbabilityMeasure_binomialCubeMeasure d p
    have hle : ballsBinomLowerBound d - (1 / 2 : ℝ) ^ d ≤ ballsBinomLowerBound d :=
      sub_le_self _ (by positivity)
    exact (min_le_left _ _).trans
      (hle.trans
        ((binomialCube_large_p_both_whp_bound d p hp).trans (measureReal_mono fun _ h ↦ h.2)))
  · intro n hn2 hn2d
    have hprob := isProbabilityMeasure_uniformCubeMeasure hn2d
    have h1 : uniformLowerBound d ≤
        (uniformCubeMeasure d n).real
          {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
            (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} :=
      (uniformCube_both_whp_bound d n hd hn2d).trans (measureReal_mono fun _ h ↦ h.2)
    have hcongr :
        (uniformCubeMeasure d n).real
            {S | HasPolytopeVertexExpansion (zeroOnePolytope S)
              (isPolytope_zeroOnePolytope S) (1 / (48 * (d : ℝ) * Real.sqrt d))} =
          (uniformCubeMeasure d n).real
            {S | 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
              polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} := by
      refine uniformCubeMeasure_real_congr_of_ncard_eq fun S hSn ↦ ?_
      have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
        rw [ncard_extremePoints_zeroOnePolytope, hSn]
        exact hn2
      exact hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
        (isPolytope_zeroOnePolytope S) hcard
    exact (min_le_right _ _).trans (hcongr ▸ h1)

end VertexExpansionTheorems

/-! ### Concrete intended-domain non-vacuity witness -/

section Witnesses

/-- Concrete intended-domain non-vacuity witness at dimension `d = 2`: with `n = 2`
(`2 ≤ n ≤ 2 ^ 2`) and `p = 1 / 2` (`0 < p < 1`), all three random $0/1$ polytope models define
genuine probability measures placing strictly positive probability on non-degenerate $0/1$
polytopes with at least two extreme points whose edge expansion is at least `1 / (12 * 2)` and
whose vertex expansion is at least `1 / (48 * 2 * Real.sqrt 2)`. -/
theorem exists_randomZeroOnePolytope_intended_domain_witness :
    let d : ℕ := 2
    let n : ℕ := 2
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    1 ≤ d ∧ 2 ≤ n ∧ n ≤ 2 ^ d ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      IsProbabilityMeasure (ballsIntoBinsMeasure d n) ∧
      IsProbabilityMeasure (binomialCubeMeasure d p) ∧
      IsProbabilityMeasure (uniformCubeMeasure d n) ∧
      0 < (ballsIntoBinsMeasure d n).real
        {ω | 2 ≤ ((ballsIntoBinsPolytope ω).extremePoints ℝ).ncard ∧
          1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (ballsIntoBinsPolytope ω) (isPolytope_ballsIntoBinsPolytope ω) ∧
          1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (ballsIntoBinsPolytope ω)
              (isPolytope_ballsIntoBinsPolytope ω)} ∧
      0 < (binomialCubeMeasure d p).real
        {S | 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard ∧
          affineSpan ℝ (zeroOnePolytope S) = ⊤ ∧
          1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) ∧
          1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} ∧
      (uniformCubeMeasure d n).real
        {S | 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard ∧
          1 / (12 * (d : ℝ)) ≤
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) ∧
          1 / (48 * (d : ℝ) * Real.sqrt d) ≤
            polytopeVertexExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)} = 1 := by
  intro d n p
  have hd : 1 ≤ d := by decide
  have hn2 : 2 ≤ n := by decide
  have hn2d : n ≤ 2 ^ d := by decide
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hprob_b : IsProbabilityMeasure (ballsIntoBinsMeasure d n) :=
    isProbabilityMeasure_ballsIntoBinsMeasure d n
  have hprob_p : IsProbabilityMeasure (binomialCubeMeasure d p) :=
    isProbabilityMeasure_binomialCubeMeasure d p
  have hprob_u : IsProbabilityMeasure (uniformCubeMeasure d n) :=
    isProbabilityMeasure_uniformCubeMeasure hn2d
  refine ⟨hd, hn2, hn2d, hp0, hp1, hprob_b, hprob_p, hprob_u, ?_, ?_, ?_⟩
  · let ω₀ : Fin n → (Fin d → Bool) :=
      fun i ↦ if i = 0 then (fun _ ↦ false) else (fun _ ↦ true)
    have hrange : Set.range ω₀ = {fun _ ↦ false, fun _ ↦ true} := by
      ext v
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, ω₀]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    have hne : (fun _ : Fin d ↦ false) ≠ (fun _ : Fin d ↦ true) := fun h ↦ by
      have := congrFun h 0
      simp at this
    have hnc : (Set.range ω₀).ncard = 2 := by
      rw [hrange, Set.ncard_pair hne]
    have hcard : 2 ≤ ((ballsIntoBinsPolytope ω₀).extremePoints ℝ).ncard := by
      rw [ballsIntoBinsPolytope_def, ncard_extremePoints_zeroOnePolytope, hnc]
    have hxp := hasPolytopeExpansion_zeroOnePolytope_of_ncard_le hd (V := Set.range ω₀) (by omega)
    have hedge : 1 / (12 * (d : ℝ)) ≤
        polytopeEdgeExpansion (ballsIntoBinsPolytope ω₀) (isPolytope_ballsIntoBinsPolytope ω₀) :=
      (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
        (isPolytope_ballsIntoBinsPolytope ω₀) hcard).mp
        (hasPolytopeEdgeExpansion_congr (ballsIntoBinsPolytope_def ω₀) hxp.1)
    have hvert : 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
        polytopeVertexExpansion (ballsIntoBinsPolytope ω₀)
          (isPolytope_ballsIntoBinsPolytope ω₀) :=
      (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
        (isPolytope_ballsIntoBinsPolytope ω₀) hcard).mp
        (hasPolytopeVertexExpansion_congr (ballsIntoBinsPolytope_def ω₀) hxp.2)
    have hsing_pos : 0 < (ballsIntoBinsMeasure d n).real {ω₀} := by
      rw [ballsIntoBinsMeasure_def, measureReal_def, ProbabilityTheory.uniformOn_univ,
        Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      positivity
    exact hsing_pos.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr ⟨hcard, hedge, hvert⟩))
  · have huniv_card :
        2 ≤ ((zeroOnePolytope (Set.univ : Set (Fin d → Bool))).extremePoints ℝ).ncard := by
      rw [zeroOnePolytope_univ_eq_unitCube, ncard_extremePoints_unitCube]
      norm_num [d]
    have huniv_aff : affineSpan ℝ (zeroOnePolytope (Set.univ : Set (Fin d → Bool))) = ⊤ := by
      rw [zeroOnePolytope_univ_eq_unitCube]
      exact affineSpan_unitCube_eq_top d
    have hxp := hasPolytopeExpansion_zeroOnePolytope_univ hd
    have hedge : 1 / (12 * (d : ℝ)) ≤
        polytopeEdgeExpansion (zeroOnePolytope (Set.univ : Set (Fin d → Bool)))
          (isPolytope_zeroOnePolytope Set.univ) :=
      (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
        (isPolytope_zeroOnePolytope Set.univ) huniv_card).mp hxp.1
    have hvert : 1 / (48 * (d : ℝ) * Real.sqrt d) ≤
        polytopeVertexExpansion (zeroOnePolytope (Set.univ : Set (Fin d → Bool)))
          (isPolytope_zeroOnePolytope Set.univ) :=
      (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
        (isPolytope_zeroOnePolytope Set.univ) huniv_card).mp hxp.2
    have hsing_eq : ({Set.univ} : Set (Set (Fin d → Bool))) =
        {S : Set (Fin d → Bool) | ((Finset.univ : Finset (Fin d → Bool)) : Set _) ⊆ S} := by
      ext S
      simp [Set.eq_univ_iff_forall]
    have hsing_pos : 0 < (binomialCubeMeasure d p).real {Set.univ} := by
      rw [hsing_eq, binomialCubeMeasure_def,
        ProbabilityTheory.setBernoulli_real_subset_finset p (Set.subset_univ _)]
      exact pow_pos hp0 _
    exact hsing_pos.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr ⟨huniv_card, huniv_aff, hedge, hvert⟩))
  · refine uniformCubeMeasure_real_eq_one_of_ncard_eq hn2d fun S hSn ↦ ?_
    have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
      rw [ncard_extremePoints_zeroOnePolytope, hSn]
    have hSn_le : S.ncard ≤ 24 * d := by
      dsimp only [d, n] at hSn ⊢
      omega
    have hxp := hasPolytopeExpansion_zeroOnePolytope_of_ncard_le hd hSn_le
    exact ⟨hcard,
      (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
        (isPolytope_zeroOnePolytope S) hcard).mp hxp.1,
      (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
        (isPolytope_zeroOnePolytope S) hcard).mp hxp.2⟩

end Witnesses

end Papers.arxiv_2207_03627
