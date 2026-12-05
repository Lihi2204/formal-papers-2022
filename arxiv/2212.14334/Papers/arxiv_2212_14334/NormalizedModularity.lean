module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Łącki, Vahab Mirrokni, Christian
   Sohler, "Constant Approximation for Normalized Modularity and Associations Clustering",
   arXiv:2212.14334, https://arxiv.org/abs/2212.14334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14334.MainAlgorithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Modularity and Non-Vacuity Witnesses

This module formalizes Section 3.2 (`main.tex:594-630`) and the normalized modularity main theorem
(`main.tex:184-188`) of Jakub Łącki, Vahab Mirrokni, and Christian Sohler, *Constant Approximation
for Normalized Modularity and Associations Clustering* (`arXiv:2212.14334`), together with:

1. Standard Newman modularity and normalized modularity (`clusterModularity`, `modularity`,
   `normModularity`, `optNormModularity`) and the exact identity
   `normModularity G 𝒞 = (clusteringQualityDeg G 0 𝒞 - 1) / (2 * edgeCard G)`.
2. The deterministic and expected-value normalized modularity approximation lemma
   (`main.tex:609-630`) and the linear-time `1 / 336`-approximation algorithm under the
   clusterability condition `NCut(𝒞') ≤ k - 336` (`main.tex:184-188`).
3. Case-1 formalization-note counterexamples on connected graphs (`K_2` and `P_16`) demonstrating
   why the literal normalization factor omitted at `main.tex:597` (`vol(C)^2 / m` instead of
   standard Newman `vol(C)^2 / (4m)`) invalidates literal Equation `eq:nmod` (`main.tex:605-606`)
   and the literal Lemma (`main.tex:609-613`) under both literal formulas.
4. Joint non-vacuity witnesses on connected graphs for the headline theorems.

## Main definitions

- `clusterModularity`, `modularity`, `normModularity`, `optNormModularity`: standard Newman
  modularity and volume-normalized modularity objectives.
- `normModularityAlgM`: linear-time `TimeM ℕ` randomized algorithm for normalized modularity.
- `clusterModularityPrintedL597`, `normModularityPrintedL597`, `normModularityPrintedRHS`:
  literal printed formulas from `main.tex:597` and `main.tex:606`.
- `pathGraph`, `cliqueChainGraph`: explicit connected graph families for counterexamples and
  non-vacuity witnesses.

## Main results

- `normModularity_eq`: `normModularity G 𝒞 = (clusteringQualityDeg G 0 𝒞 - 1) / (2 * edgeCard G)`.
- `normModularity_approx_of_qualityDeg_approx`,
  `expected_normModularity_approx_of_qualityDeg_approx`: Section 3.2 Lemma (`main.tex:609-630`).
- `normModularity_const_approx`: normalized modularity constant-factor linear-time approximation
  theorem (`main.tex:184-188`) with explicit `T = 336` and approximation ratio `1 / 336`.
- `literal_eq_nmod_false`, `literal_nmod_lemma_false`: public counterexamples refuting the literal
  unrepaired expressions of `main.tex:597` and `main.tex:606`.
- `exists_connected_clusterable_witness`, `exists_nondegenerate_main_witness`: joint non-vacuity
  witnesses on connected graphs.
-/

public section

namespace Papers.arxiv_2212_14334

open Finset SimpleGraph Cslib.Algorithms.Lean

section NormalizedModularityDefs

variable {V : Type*} [Fintype V]

/-- `degWeight G v` equals `(vertexDeg G v : ℝ)`. -/
lemma degWeight_eq_cast (G : SimpleGraph V) (v : V) :
    degWeight G v = (vertexDeg G v : ℝ) := by
  have h := weightSum_degWeight G {v}
  rw [weightSum_singleton, volume_singleton] at h
  exact h

/-- Under `NoIsolatedVertices G` on a nonempty finite vertex set, `0 < edgeCard G`. -/
lemma edgeCard_pos_of_noIsolatedVertices [Nonempty V] {G : SimpleGraph V}
    (hno : NoIsolatedVertices G) : 0 < edgeCard G := by
  classical
  rw [edgeCard_eq_card_edgeFinset]
  have hv_pos : 0 < volume G Finset.univ := volume_pos hno Finset.univ_nonempty
  rw [volume_univ G] at hv_pos
  omega

/-- Standard Newman modularity (`[newman]`, `main.tex:595`) of a single cluster `C`:
`M(C) = |E(C)| / m - (vol(C) / (2m))^2 = (1 / m) * (|E(C)| - vol(C)^2 / (4m))`. -/
noncomputable def clusterModularity (G : SimpleGraph V) (C : Finset V) : ℝ :=
  ((innerEdges G C).card : ℝ) / (edgeCard G : ℝ) -
    ((volume G C : ℝ) / (2 * (edgeCard G : ℝ))) ^ 2

/-- Explicit formula for `clusterModularity G C`. -/
lemma clusterModularity_eq (G : SimpleGraph V) (C : Finset V) :
    clusterModularity G C =
      ((innerEdges G C).card : ℝ) / (edgeCard G : ℝ) -
        ((volume G C : ℝ) / (2 * (edgeCard G : ℝ))) ^ 2 := by rfl

/-- Standard Newman modularity of a clustering `𝒞` (`main.tex:601`):
`Mod(𝒞) = ∑ C ∈ 𝒞, M(C)`. -/
noncomputable def modularity [DecidableEq V] (G : SimpleGraph V) (𝒞 : Clustering V) : ℝ :=
  ∑ C ∈ 𝒞.parts, clusterModularity G C

/-- Normalized modularity of a clustering `𝒞` (`main.tex:603-606`):
`NMod(𝒞) = ∑ C ∈ 𝒞, M(C) / vol(C)`. -/
noncomputable def normModularity [DecidableEq V] (G : SimpleGraph V) (𝒞 : Clustering V) : ℝ :=
  ∑ C ∈ 𝒞.parts, clusterModularity G C / (volume G C : ℝ)

/-- Optimal normalized modularity `NMod(Opt_NMod)` over all clusterings of `G`. -/
noncomputable def optNormModularity [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup (Set.range (normModularity G))

/-- Explicit formula for `modularity G 𝒞`. -/
lemma modularity_eq [DecidableEq V] (G : SimpleGraph V) (𝒞 : Clustering V) :
    modularity G 𝒞 = ∑ C ∈ 𝒞.parts, clusterModularity G C := by rfl

/-- Explicit formula for `normModularity G 𝒞`. -/
lemma normModularity_eq_sum [DecidableEq V] (G : SimpleGraph V) (𝒞 : Clustering V) :
    normModularity G 𝒞 = ∑ C ∈ 𝒞.parts, clusterModularity G C / (volume G C : ℝ) := by rfl

/-- Every clustering achieves normalized modularity at most `optNormModularity G`. -/
lemma normModularity_le_optNormModularity [DecidableEq V] (G : SimpleGraph V)
    (𝒞 : Clustering V) : normModularity G 𝒞 ≤ optNormModularity G := by
  have _ : Finite (Clustering V) := finite_clustering V
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self 𝒞)

/-- The supremum `optNormModularity G` is attained by some clustering `𝒞`. -/
lemma exists_optNormModularity [DecidableEq V] (G : SimpleGraph V) :
    ∃ 𝒞 : Clustering V, normModularity G 𝒞 = optNormModularity G := by
  have _ : Finite (Clustering V) := finite_clustering V
  have hne : (Set.range (normModularity G)).Nonempty :=
    ⟨normModularity G (singletonClustering V), Set.mem_range_self _⟩
  obtain ⟨𝒞, h𝒞⟩ := Set.Nonempty.csSup_mem hne (Set.finite_range (normModularity G))
  exact ⟨𝒞, h𝒞⟩

/-- Repaired Equation `eq:nmod` (`main.tex:604-606`): under standard Newman modularity
`M(C) = |E(C)| / m - (vol(C) / (2m))^2`, for any graph without isolated vertices and with `m > 0`
edges, `NMod(𝒞) = (Q_deg^0(𝒞) - 1) / (2 * m)`. -/
theorem normModularity_eq [DecidableEq V] {G : SimpleGraph V}
    (hno : NoIsolatedVertices G) (hm : 0 < edgeCard G) (𝒞 : Clustering V) :
    normModularity G 𝒞 =
      (clusteringQualityDeg G 0 𝒞 - 1) / (2 * (edgeCard G : ℝ)) := by
  classical
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  have hsum_vol : ∑ C ∈ 𝒞.parts, (volume G C : ℝ) = 2 * (edgeCard G : ℝ) := by
    have hnat := sum_volume_eq_two_mul_card_edgeFinset G 𝒞
    rw [← edgeCard_eq_card_edgeFinset] at hnat
    exact_mod_cast hnat
  have hterm : ∀ C ∈ 𝒞.parts,
      clusterModularity G C / (volume G C : ℝ) =
        clusterQuality G (degWeight G) C / (2 * (edgeCard G : ℝ)) -
          (volume G C : ℝ) / (4 * (edgeCard G : ℝ) ^ 2) := by
    intro C hC
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (𝒞.ne_bot hC)
    have hvR : (0 : ℝ) < (volume G C : ℝ) := by exact_mod_cast volume_pos hno hCne
    rw [clusterModularity_eq, clusterQuality_eq, weightSum_degWeight]
    field_simp [hmR.ne', hvR.ne']
    ring
  rw [normModularity_eq_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div, hsum_vol]
  have hQ0 : ∑ C ∈ 𝒞.parts, clusterQuality G (degWeight G) C = clusteringQualityDeg G 0 𝒞 := by
    rw [clusteringQualityDeg_eq, clusteringQuality_zero_eq]
  rw [hQ0]
  field_simp [hmR.ne']
  ring

/-- Optimal normalized modularity is an affine increasing function of `optQualityDeg G 0`:
`optNormModularity G = (optQualityDeg G 0 - 1) / (2 * m)`. -/
theorem optNormModularity_eq [DecidableEq V] {G : SimpleGraph V}
    (hno : NoIsolatedVertices G) (hm : 0 < edgeCard G) :
    optNormModularity G = (optQualityDeg G 0 - 1) / (2 * (edgeCard G : ℝ)) := by
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  apply le_antisymm
  · obtain ⟨𝒞, h𝒞⟩ := exists_optNormModularity G
    rw [← h𝒞, normModularity_eq hno hm 𝒞]
    have hle : clusteringQualityDeg G 0 𝒞 ≤ optQualityDeg G 0 := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact clusteringQuality_le_optQuality G (degWeight G) 0 𝒞
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨𝒞, h𝒞⟩ := exists_optClustering G (degWeight G) 0
    have hopt : clusteringQualityDeg G 0 𝒞 = optQualityDeg G 0 := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq, h𝒞]
    rw [← hopt, ← normModularity_eq hno hm 𝒞]
    exact normModularity_le_optNormModularity G 𝒞

end NormalizedModularityDefs

section NormalizedModularityApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `clusteringQualityDeg G 0 = clusteringQuality G (degWeight G) 0`. -/
private lemma clusteringQualityDeg_zero_fun (G : SimpleGraph V) :
    clusteringQualityDeg G 0 = clusteringQuality G (degWeight G) 0 :=
  funext fun 𝒞 ↦ clusteringQualityDeg_eq G 0 𝒞

/-- Section 3.2 Lemma (`main.tex:609-630`, deterministic form): if `𝒞` is `α`-approximate for
`Q_deg^0` and there exists a clustering `𝒞'` with `NCut(𝒞') ≤ |𝒞'| - (1 + ε) / α`, then
`NMod(𝒞) ≥ (ε * α / (1 + ε)) * NMod(Opt_NMod)`. -/
theorem normModularity_approx_of_qualityDeg_approx [Nonempty V] {G : SimpleGraph V}
    (hno : NoIsolatedVertices G) {alpha eps : ℝ} (halpha : 0 < alpha) (heps : 0 < eps)
    {𝒞 : Clustering V} (happrox : IsApproxClustering (clusteringQualityDeg G 0) alpha 𝒞)
    (hclust : ∃ 𝒞' : Clustering V, normCut G 𝒞' ≤ (𝒞'.parts.card : ℝ) - (1 + eps) / alpha) :
    (eps * alpha / (1 + eps)) * optNormModularity G ≤ normModularity G 𝒞 := by
  have hm : 0 < edgeCard G := edgeCard_pos_of_noIsolatedVertices hno
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  obtain ⟨𝒞', h𝒞'⟩ := hclust
  have hQ'_ge : (1 + eps) / alpha ≤ clusteringQualityDeg G 0 𝒞' := by
    have hnc := clusteringQualityDeg_eq_sub_normCut G hno 0 𝒞'
    rw [zero_add, one_mul] at hnc
    linarith
  have hQ_ge_opt : alpha * optQualityDeg G 0 ≤ clusteringQualityDeg G 0 𝒞 := by
    rw [clusteringQualityDeg_zero_fun G] at happrox
    have h := (isApproxClustering_iff_le_optQuality G (degWeight G) 0 halpha.le 𝒞).mp happrox
    rwa [← clusteringQualityDeg_eq, ← optQualityDeg_eq] at h
  have hQ_ge_1pe : 1 + eps ≤ clusteringQualityDeg G 0 𝒞 := by
    have hle : clusteringQualityDeg G 0 𝒞' ≤ optQualityDeg G 0 := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact clusteringQuality_le_optQuality G (degWeight G) 0 𝒞'
    have h2 : 1 + eps = alpha * ((1 + eps) / alpha) := by field_simp [halpha.ne']
    have h3 : alpha * ((1 + eps) / alpha) ≤ alpha * optQualityDeg G 0 :=
      mul_le_mul_of_nonneg_left (hQ'_ge.trans hle) halpha.le
    linarith
  have h1pe : 0 < 1 + eps := by linarith
  have hstep1 : (eps / (1 + eps)) * clusteringQualityDeg G 0 𝒞 ≤
      clusteringQualityDeg G 0 𝒞 - 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1pe]
    nlinarith
  have hstep2 : (eps * alpha / (1 + eps)) * optQualityDeg G 0 ≤
      (eps / (1 + eps)) * clusteringQualityDeg G 0 𝒞 := by
    have hmul := mul_le_mul_of_nonneg_left hQ_ge_opt (div_nonneg heps.le h1pe.le)
    have hrew : (eps / (1 + eps)) * (alpha * optQualityDeg G 0) =
        (eps * alpha / (1 + eps)) * optQualityDeg G 0 := by ring
    linarith
  have hstep3 : (eps * alpha / (1 + eps)) * (optQualityDeg G 0 - 1) ≤
      (eps * alpha / (1 + eps)) * optQualityDeg G 0 := by
    have hc : 0 ≤ eps * alpha / (1 + eps) := by positivity
    nlinarith
  rw [normModularity_eq hno hm 𝒞, optNormModularity_eq hno hm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hstep3.trans (hstep2.trans hstep1)) (by positivity)

/-- Section 3.2 Lemma (`main.tex:609-630`, expected-value form): if a randomized algorithm `alg`
achieves expected `α`-approximation for `Q_deg^0` and `∃ 𝒞', NCut(𝒞') ≤ |𝒞'| - (1 + ε) / α`,
then `E[NMod(alg)] ≥ (ε * α / (1 + ε)) * NMod(Opt_NMod)`. -/
theorem expected_normModularity_approx_of_qualityDeg_approx {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    [Nonempty V] {G : SimpleGraph V} (hno : NoIsolatedVertices G)
    {alpha eps : ℝ} (halpha : 0 < alpha) (heps : 0 < eps) (alg : Ω → Clustering V)
    (happrox : alpha * optQualityDeg G 0 ≤
      pmfExpect μ (fun ω ↦ clusteringQualityDeg G 0 (alg ω)))
    (hclust : ∃ 𝒞' : Clustering V, normCut G 𝒞' ≤ (𝒞'.parts.card : ℝ) - (1 + eps) / alpha) :
    (eps * alpha / (1 + eps)) * optNormModularity G ≤
      pmfExpect μ (fun ω ↦ normModularity G (alg ω)) := by
  have hm : 0 < edgeCard G := edgeCard_pos_of_noIsolatedVertices hno
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  obtain ⟨𝒞', h𝒞'⟩ := hclust
  have hQ'_ge : (1 + eps) / alpha ≤ clusteringQualityDeg G 0 𝒞' := by
    have hnc := clusteringQualityDeg_eq_sub_normCut G hno 0 𝒞'
    rw [zero_add, one_mul] at hnc
    linarith
  have hopt_ge : (1 + eps) / alpha ≤ optQualityDeg G 0 := by
    have hle : clusteringQualityDeg G 0 𝒞' ≤ optQualityDeg G 0 := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact clusteringQuality_le_optQuality G (degWeight G) 0 𝒞'
    exact hQ'_ge.trans hle
  set X : ℝ := pmfExpect μ (fun ω ↦ clusteringQualityDeg G 0 (alg ω))
  have hX_ge_1pe : 1 + eps ≤ X := by
    have h2 : 1 + eps = alpha * ((1 + eps) / alpha) := by field_simp [halpha.ne']
    have h3 : alpha * ((1 + eps) / alpha) ≤ alpha * optQualityDeg G 0 :=
      mul_le_mul_of_nonneg_left hopt_ge halpha.le
    linarith
  have h1pe : 0 < 1 + eps := by linarith
  have hstep1 : (eps / (1 + eps)) * X ≤ X - 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1pe]
    nlinarith
  have hstep2 : (eps * alpha / (1 + eps)) * optQualityDeg G 0 ≤ (eps / (1 + eps)) * X := by
    have hmul := mul_le_mul_of_nonneg_left happrox (div_nonneg heps.le h1pe.le)
    have hrew : (eps / (1 + eps)) * (alpha * optQualityDeg G 0) =
        (eps * alpha / (1 + eps)) * optQualityDeg G 0 := by ring
    linarith
  have hstep3 : (eps * alpha / (1 + eps)) * (optQualityDeg G 0 - 1) ≤
      (eps * alpha / (1 + eps)) * optQualityDeg G 0 := by
    have hc : 0 ≤ eps * alpha / (1 + eps) := by positivity
    nlinarith
  have hexp_nmod : pmfExpect μ (fun ω ↦ normModularity G (alg ω)) =
      (X - 1) / (2 * (edgeCard G : ℝ)) := by
    rw [pmfExpect_eq]
    have hterm : ∀ ω : Ω, (μ ω).toReal * normModularity G (alg ω) =
        (μ ω).toReal * clusteringQualityDeg G 0 (alg ω) / (2 * (edgeCard G : ℝ)) -
          (μ ω).toReal / (2 * (edgeCard G : ℝ)) := by
      intro ω
      rw [normModularity_eq hno hm (alg ω)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_pmf_toReal]
    have hXeq : ∑ ω : Ω, (μ ω).toReal * clusteringQualityDeg G 0 (alg ω) = X := by
      rw [← pmfExpect_eq]
    rw [hXeq]
    ring
  rw [hexp_nmod, optNormModularity_eq hno hm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hstep3.trans (hstep2.trans hstep1)) (by positivity)

/-- Linear-time `TimeM ℕ` randomized algorithm for maximizing normalized modularity
(`main.tex:184-188`): computes vertex degrees in `|V| + |E|` time and invokes the radix-sort
`Q_deg^0` algorithm `mainZeroAlgPolyIntM` with `digits = 4` (since `1 ≤ deg(v) ≤ |V|`). -/
noncomputable def normModularityAlgM (G : SimpleGraph V) (cb : (V → Bool) × Bool) :
    TimeM ℕ (Clustering V) := do
  TimeM.tick (Fintype.card V + edgeCard G)
  mainZeroAlgPolyIntM G (vertexDeg G) 4 cb

/-- Main normalized modularity theorem (`main.tex:184-188`): with explicit universal constant
`T = 336`, whenever a graph `G` without isolated vertices admits a clustering `𝒞'` with
`NCut(𝒞') ≤ |𝒞'| - 336`, `normModularityAlgM` computes in linear time `O(|V| + |E|)` a clustering
whose expected normalized modularity is at least `(1 / 336) * NMod(Opt_NMod)`. -/
theorem normModularity_const_approx [Nonempty V] (G : SimpleGraph V)
    (hno : NoIsolatedVertices G)
    (hclust : ∃ 𝒞' : Clustering V, normCut G 𝒞' ≤ (𝒞'.parts.card : ℝ) - 336) :
    ((1 : ℝ) / 336) * optNormModularity G ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ normModularity G (normModularityAlgM G cb).ret) ∧
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ normModularity G (normModularityAlgM G cb).ret) ≤
      optNormModularity G ∧
    (∀ cb : (V → Bool) × Bool,
      (normModularityAlgM G cb).time ≤
        8 * edgeCard G + 8 * max 2 (Fintype.card V) + 1) := by
  have hw_pos : ∀ v : V, 1 ≤ vertexDeg G v :=
    fun v ↦ (vertexDeg_pos_iff G v).mpr ((noIsolatedVertices_iff G).mp hno v)
  have hw_bound : ∀ v : V, vertexDeg G v ≤ 1 * (Fintype.card V) ^ 1 := by
    intro v
    classical
    rw [one_mul, pow_one, vertexDeg_eq_degree]
    exact (G.degree_lt_card_verts v).le
  have hdigits : 1 + Nat.clog 2 (2 * 1 + 1) + 1 = 4 := by decide
  have h0 := main_approx_zero_polyInt G hw_pos hw_bound
  have hw_eq : (fun v : V ↦ (vertexDeg G v : ℝ)) = degWeight G := by
    funext v
    exact (degWeight_eq_cast G v).symm
  have hret : ∀ cb, (normModularityAlgM G cb).ret =
      (mainZeroAlgPolyIntM G (vertexDeg G) 4 cb).ret := by
    intro cb
    simp [normModularityAlgM]
  have h0_apx : ((1 : ℝ) / 168) * optQualityDeg G 0 ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQualityDeg G 0 (normModularityAlgM G cb).ret) := by
    have h1 := h0.1
    rw [hdigits, hw_eq] at h1
    simpa only [hret, clusteringQualityDeg_eq, optQualityDeg_eq] using h1
  refine ⟨?_, ?_, fun cb ↦ ?_⟩
  · have hratio : (1 : ℝ) / 336 = 1 * ((1 : ℝ) / 168) / (1 + 1) := by norm_num
    have h336 : (1 + (1 : ℝ)) / ((1 : ℝ) / 168) = 336 := by norm_num
    rw [hratio]
    exact expected_normModularity_approx_of_qualityDeg_approx _ hno
      (alpha := (1 : ℝ) / 168) (eps := 1) (by norm_num) (by norm_num)
      (fun cb ↦ (normModularityAlgM G cb).ret) h0_apx (by rwa [h336])
  · calc
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
          (fun cb ↦ normModularity G (normModularityAlgM G cb).ret)
          ≤ pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
              (fun _ ↦ optNormModularity G) :=
            pmfExpect_mono _ fun cb ↦ normModularity_le_optNormModularity G _
      _ = optNormModularity G := pmfExpect_const _ _
  · simp only [normModularityAlgM, TimeM.time_bind, TimeM.time_tick]
    have ht0 := h0.2.2 cb
    rw [hdigits] at ht0
    have hB_ge : Fintype.card V ≤ max 2 (Fintype.card V) := le_max_right 2 _
    omega

end NormalizedModularityApprox

section Case1Counterexamples

/-- Literal cluster modularity printed at `main.tex:597` (omitting the factor of `4` in `4m`):
`M_lit(C) = (1 / m) * (|E(C)| - vol(C)^2 / m)`. -/
noncomputable def clusterModularityPrintedL597 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Finset V) : ℝ :=
  (1 / (edgeCard G : ℝ)) * (((innerEdges G C).card : ℝ) - (volume G C : ℝ) ^ 2 / (edgeCard G : ℝ))

/-- Normalized modularity induced by `clusterModularityPrintedL597` (`main.tex:597`, `605`). -/
noncomputable def normModularityPrintedL597 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒞 : Clustering V) : ℝ :=
  ∑ C ∈ 𝒞.parts, clusterModularityPrintedL597 G C / (volume G C : ℝ)

/-- Right-hand side printed at `main.tex:606`: `(1 / m) * (Q_deg^0(𝒞) / 2 - 1)`. -/
noncomputable def normModularityPrintedRHS {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒞 : Clustering V) : ℝ :=
  (1 / (edgeCard G : ℝ)) * (clusteringQualityDeg G 0 𝒞 / 2 - 1)

/-- Algebraic identity for `normModularityPrintedL597`: normalizing `main.tex:597` by `vol(C)`
actually evaluates to `(1 / m) * (Q_deg^0(𝒞) / 2 - 2)` (not `- 1` as written at `main.tex:606`). -/
theorem normModularityPrintedL597_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hno : NoIsolatedVertices G) (hm : 0 < edgeCard G) (𝒞 : Clustering V) :
    normModularityPrintedL597 G 𝒞 =
      (1 / (edgeCard G : ℝ)) * (clusteringQualityDeg G 0 𝒞 / 2 - 2) := by
  classical
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  have hsum_vol : ∑ C ∈ 𝒞.parts, (volume G C : ℝ) = 2 * (edgeCard G : ℝ) := by
    have hnat := sum_volume_eq_two_mul_card_edgeFinset G 𝒞
    rw [← edgeCard_eq_card_edgeFinset] at hnat
    exact_mod_cast hnat
  have hterm : ∀ C ∈ 𝒞.parts,
      clusterModularityPrintedL597 G C / (volume G C : ℝ) =
        clusterQuality G (degWeight G) C / (2 * (edgeCard G : ℝ)) -
          (volume G C : ℝ) / ((edgeCard G : ℝ) ^ 2) := by
    intro C hC
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (𝒞.ne_bot hC)
    have hvR : (0 : ℝ) < (volume G C : ℝ) := by exact_mod_cast volume_pos hno hCne
    unfold clusterModularityPrintedL597
    rw [clusterQuality_eq, weightSum_degWeight]
    field_simp [hmR.ne', hvR.ne']
  unfold normModularityPrintedL597
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div, hsum_vol]
  have hQ0 : ∑ C ∈ 𝒞.parts, clusterQuality G (degWeight G) C = clusteringQualityDeg G 0 𝒞 := by
    rw [clusteringQualityDeg_eq, clusteringQuality_zero_eq]
  rw [hQ0]
  field_simp [hmR.ne']

/-- Counterexample refuting literal Equation `eq:nmod` (`main.tex:605-606`): on the connected
graph `K_2` (`⊤ : SimpleGraph (Fin 2)`), `normModularityPrintedL597` and
`normModularityPrintedRHS` disagree on the indiscrete clustering `{V}` (`-3/2 ≠ -1/2`). -/
theorem literal_eq_nmod_false :
    let G : SimpleGraph (Fin 2) := ⊤
    let 𝒞 : Clustering (Fin 2) := indiscreteClustering (Fin 2)
    G.Connected ∧ NoIsolatedVertices G ∧
      normModularityPrintedL597 G 𝒞 ≠ normModularityPrintedRHS G 𝒞 := by
  intro G 𝒞
  have hno : NoIsolatedVertices G := (noIsolatedVertices_iff G).mpr fun v ↦ by
    refine ⟨if v = 0 then 1 else 0, ?_⟩
    fin_cases v <;> decide
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  have hm : 0 < edgeCard G := edgeCard_pos_of_noIsolatedVertices hno
  refine ⟨hconn, hno, ?_⟩
  rw [normModularityPrintedL597_eq hno hm 𝒞]
  unfold normModularityPrintedRHS
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  intro heq
  have hcancel := mul_left_cancel₀ (one_div_ne_zero hmR.ne') heq
  linarith

/-- Path graph `P_n` on `Fin n` with edges between `i` and `i + 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

private instance pathGraphDecidableRel (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun i j ↦ by unfold pathGraph; infer_instance

/-- `pathGraph n` is connected whenever `0 < n`. -/
lemma pathGraph_connected {n : ℕ} (hn : 0 < n) : (pathGraph n).Connected := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach0 : ∀ k : ℕ, (hk : k < n) → (pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hlt : k < n := by omega
      have hadj : (pathGraph n).Adj ⟨k, hlt⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact (ih hlt).trans hadj.reachable
  exact (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)

/-- `pathGraph n` has no isolated vertices whenever `2 ≤ n`. -/
lemma pathGraph_noIsolated {n : ℕ} (hn : 2 ≤ n) : NoIsolatedVertices (pathGraph n) := by
  rw [noIsolatedVertices_iff]
  intro i
  by_cases h0 : i.1 = 0
  · exact ⟨⟨1, by omega⟩, Or.inl (by dsimp only; omega)⟩
  · exact ⟨⟨i.1 - 1, by omega⟩, Or.inr (by dsimp only; omega)⟩

/-- Exact vertex degree in `pathGraph n` for `2 ≤ n`: endpoints have degree `1` and interior
vertices have degree `2`. -/
private lemma pathGraph_vertexDeg {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    vertexDeg (pathGraph n) i = if i.1 = 0 ∨ i.1 + 1 = n then 1 else 2 := by
  rw [vertexDeg_eq_degree]
  simp only [SimpleGraph.degree]
  by_cases h0 : i.1 = 0
  · have hN : (pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
      ext j
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
      change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔ j.1 = 1
      omega
    rw [hN, Finset.card_singleton]
    simp [h0]
  · by_cases hlast : i.1 + 1 = n
    · have hN : (pathGraph n).neighborFinset i = {⟨i.1 - 1, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff]
        change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔ j.1 = i.1 - 1
        omega
      rw [hN, Finset.card_singleton]
      simp [hlast]
    · have hN : (pathGraph n).neighborFinset i =
          {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
        ext j
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          Fin.ext_iff]
        change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔ j.1 = i.1 - 1 ∨ j.1 = i.1 + 1
        omega
      rw [hN, Finset.card_pair]
      · simp [h0, hlast]
      · intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega

/-- In `pathGraph n`, any nonempty subset `C` has at most `C.card - 1` inner edges (mapping each
edge `{a, a + 1}` injectively to its larger endpoint `a + 1 ∈ C \ {min C}`). -/
private lemma pathGraph_card_innerEdges_le (n : ℕ) {C : Finset (Fin n)} (hC : C.Nonempty) :
    (innerEdges (pathGraph n) C).card ≤ C.card - 1 := by
  let m := C.min' hC
  have hm : m ∈ C := Finset.min'_mem C hC
  have hcard_erase : (C.erase m).card = C.card - 1 := Finset.card_erase_of_mem hm
  rw [← hcard_erase]
  refine Finset.card_le_card_of_injOn
    (fun e : Sym2 (Fin n) ↦
      e.lift ⟨fun u v ↦ if u.1 < v.1 then v else u, fun u v ↦ by
        by_cases h1 : u.1 < v.1
        · have h2 : ¬ v.1 < u.1 := by omega
          simp [h1, h2]
        · by_cases h2 : v.1 < u.1
          · simp [h1, h2]
          · have heq : u = v := Fin.ext (by omega)
            subst heq; simp⟩) ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hu, hv⟩ := (mem_innerEdges_mk_iff (pathGraph n) C u v).mp he
      change (if u.1 < v.1 then v else u) ∈ C.erase m
      rcases hadj with hlt | hgt
      · have hcond : u.1 < v.1 := by omega
        simp only [hcond, ↓reduceIte, Finset.mem_erase]
        refine ⟨?_, hv⟩
        intro hvm
        have hmu : m ≤ u := Finset.min'_le C u hu
        have hmuv : m.1 ≤ u.1 := hmu
        have hvme : v.1 = m.1 := congrArg Fin.val hvm
        omega
      · have hcond : ¬ u.1 < v.1 := by omega
        simp only [hcond, ↓reduceIte, Finset.mem_erase]
        refine ⟨?_, hu⟩
        intro hum
        have hmv : m ≤ v := Finset.min'_le C v hv
        have hmv' : m.1 ≤ v.1 := hmv
        have hume : u.1 = m.1 := congrArg Fin.val hum
        omega
  · intro e₁ h₁ e₂ h₂ heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        obtain ⟨hadj₁, _, _⟩ := (mem_innerEdges_mk_iff (pathGraph n) C u₁ v₁).mp h₁
        obtain ⟨hadj₂, _, _⟩ := (mem_innerEdges_mk_iff (pathGraph n) C u₂ v₂).mp h₂
        change (if u₁.1 < v₁.1 then v₁ else u₁) = (if u₂.1 < v₂.1 then v₂ else u₂) at heq
        rcases hadj₁ with h1 | h1 <;> rcases hadj₂ with h2 | h2
        · have hc1 : u₁.1 < v₁.1 := by omega
          have hc2 : u₂.1 < v₂.1 := by omega
          simp only [hc1, hc2, ↓reduceIte] at heq
          have hv : v₁ = v₂ := heq
          have hu : u₁ = u₂ := Fin.ext (by have := congrArg Fin.val hv; omega)
          rw [hu, hv]
        · have hc1 : u₁.1 < v₁.1 := by omega
          have hc2 : ¬ u₂.1 < v₂.1 := by omega
          simp only [hc1, hc2, ↓reduceIte] at heq
          have hv : v₁ = u₂ := heq
          have hu : u₁ = v₂ := Fin.ext (by have := congrArg Fin.val hv; omega)
          rw [hu, hv, Sym2.eq_swap]
        · have hc1 : ¬ u₁.1 < v₁.1 := by omega
          have hc2 : u₂.1 < v₂.1 := by omega
          simp only [hc1, hc2, ↓reduceIte] at heq
          have hu : u₁ = v₂ := heq
          have hv : v₁ = u₂ := Fin.ext (by have := congrArg Fin.val hu; omega)
          rw [hu, hv, Sym2.eq_swap]
        · have hc1 : ¬ u₁.1 < v₁.1 := by omega
          have hc2 : ¬ u₂.1 < v₂.1 := by omega
          simp only [hc1, hc2, ↓reduceIte] at heq
          have hu : u₁ = u₂ := heq
          have hv : v₁ = v₂ := Fin.ext (by have := congrArg Fin.val hu; omega)
          rw [hu, hv]

/-- Exact volume formula for a subset `C ⊆ Fin n` in `pathGraph n` (`n ≥ 3`). -/
private lemma pathGraph_volume_eq {n : ℕ} (hn : 3 ≤ n) (C : Finset (Fin n)) :
    (volume (pathGraph n) C : ℝ) =
      2 * (C.card : ℝ) -
        (if (⟨0, by omega⟩ : Fin n) ∈ C then (1 : ℝ) else 0) -
        (if (⟨n - 1, by omega⟩ : Fin n) ∈ C then (1 : ℝ) else 0) := by
  have hn2 : 2 ≤ n := by omega
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hzne : z0 ≠ zn := by
    intro h
    have := congrArg Fin.val h
    dsimp only [z0, zn] at this
    omega
  rw [volume_eq_sum]
  have hrew : ∑ i ∈ C, (vertexDeg (pathGraph n) i : ℝ) =
      ∑ i ∈ C, ((2 : ℝ) - (if i = z0 then 1 else 0) - (if i = zn then 1 else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pathGraph_vertexDeg hn2 i]
    by_cases h0 : i = z0
    · subst h0
      have hlast : ¬ (z0.1 + 1 = n) := by dsimp [z0]; omega
      simp only [z0, hzne, hlast, or_false, ↓reduceIte, Nat.cast_one]
      norm_num
    · by_cases hl : i = zn
      · subst hl
        have h0' : ¬ (zn.1 = 0) := by dsimp [zn]; omega
        have hl' : zn.1 + 1 = n := by dsimp [zn]; omega
        simp only [zn, hzne.symm, h0', hl', or_true, ↓reduceIte, Nat.cast_one]
        norm_num
      · have h0' : ¬ (i.1 = 0) := fun h ↦ h0 (Fin.ext h)
        have hl' : ¬ (i.1 + 1 = n) := fun h ↦ hl (Fin.ext (by dsimp [zn]; omega))
        simp [h0, hl, h0', hl']
  push_cast
  rw [hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  have hs0 : ∑ i ∈ C, (if i = z0 then (1 : ℝ) else 0) = if z0 ∈ C then 1 else 0 := by
    simp
  have hsn : ∑ i ∈ C, (if i = zn then (1 : ℝ) else 0) = if zn ∈ C then 1 else 0 := by
    simp
  rw [hs0, hsn]

/-- Per-cluster upper bound on `pathGraph n` (`n ≥ 3`): for every nonempty cluster `C`,
`q_deg(C) ≤ |C| / 4 + (1_{0 ∈ C} + 1_{n-1 ∈ C}) / 6`. -/
private lemma pathGraph_clusterQuality_le {n : ℕ} (hn : 3 ≤ n) {C : Finset (Fin n)}
    (hC : C.Nonempty) :
    clusterQuality (pathGraph n) (degWeight (pathGraph n)) C ≤
      (C.card : ℝ) / 4 +
        ((if (⟨0, by omega⟩ : Fin n) ∈ C then (1 : ℝ) else 0) +
          (if (⟨n - 1, by omega⟩ : Fin n) ∈ C then (1 : ℝ) else 0)) / 6 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  set e0 : ℝ := if z0 ∈ C then 1 else 0
  set e1 : ℝ := if zn ∈ C then 1 else 0
  have he0_01 : e0 = 0 ∨ e0 = 1 := by by_cases h : z0 ∈ C <;> simp [e0, h]
  have he1_01 : e1 = 0 ∨ e1 = 1 := by by_cases h : zn ∈ C <;> simp [e1, h]
  have hvol : (volume (pathGraph n) C : ℝ) = 2 * (C.card : ℝ) - e0 - e1 :=
    pathGraph_volume_eq hn C
  have hvol_pos : (0 : ℝ) < (volume (pathGraph n) C : ℝ) := by
    exact_mod_cast volume_pos (pathGraph_noIsolated (by omega)) hC
  rw [clusterQuality_eq, weightSum_degWeight, div_le_iff₀ hvol_pos]
  by_cases hc1 : C.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [innerEdges_singleton, Finset.card_empty]
    have hrhs_nonneg : 0 ≤ (({v} : Finset (Fin n)).card : ℝ) / 4 + (e0 + e1) / 6 := by
      rcases he0_01 with h0 | h0 <;> rcases he1_01 with h1 | h1 <;> (rw [h0, h1]; positivity)
    nlinarith
  · by_cases hc2 : C.card = 2
    · by_cases hboth : z0 ∈ C ∧ zn ∈ C
      · have hCeq : C = {z0, zn} := by
          have hsub : ({z0, zn} : Finset (Fin n)) ⊆ C := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hboth.1
            · rw [Finset.mem_singleton.mp hx']; exact hboth.2
          have hne : z0 ≠ zn := by
            intro h; have := congrArg Fin.val h; dsimp [z0, zn] at this; omega
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc2])).symm
        have hemp : innerEdges (pathGraph n) C = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            obtain ⟨hadj, hu, hv⟩ := (mem_innerEdges_mk_iff (pathGraph n) C u v).mp he
            rw [hCeq] at hu hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              dsimp [pathGraph, z0, zn] at hadj <;> omega
        rw [hemp, Finset.card_empty]
        have hrhs_nonneg : 0 ≤ (C.card : ℝ) / 4 + (e0 + e1) / 6 := by
          rcases he0_01 with h0 | h0 <;> rcases he1_01 with h1 | h1 <;> (rw [h0, h1]; positivity)
        nlinarith
      · have hedge_le : ((innerEdges (pathGraph n) C).card : ℝ) ≤ 1 := by
          have hle := pathGraph_card_innerEdges_le n hC
          rw [hc2] at hle
          exact_mod_cast hle
        have hs_le : e0 + e1 ≤ 1 := by
          by_cases h0 : z0 ∈ C
          · have h1 : zn ∉ C := fun h1 ↦ hboth ⟨h0, h1⟩
            simp [e0, e1, h0, h1]
          · by_cases h1 : zn ∈ C <;> simp [e0, e1, h0, h1]
        have hcr : (C.card : ℝ) = 2 := by exact_mod_cast hc2
        rw [hvol, hcr]
        rcases he0_01 with h0 | h0 <;> rcases he1_01 with h1 | h1 <;> nlinarith
    · have hc3 : 3 ≤ C.card := by
        have := Finset.card_pos.mpr hC
        omega
      have hedge_le : ((innerEdges (pathGraph n) C).card : ℝ) ≤ (C.card : ℝ) - 1 := by
        have hle := pathGraph_card_innerEdges_le n hC
        have hnat : (innerEdges (pathGraph n) C).card + 1 ≤ C.card := by omega
        have hR : ((innerEdges (pathGraph n) C).card : ℝ) + 1 ≤ (C.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hcr : (3 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hc3
      rw [hvol]
      rcases he0_01 with h0 | h0 <;> rcases he1_01 with h1 | h1 <;> nlinarith

/-- Global upper bound `Q_deg^0(𝒞) ≤ n / 4 + 1 / 3` on `pathGraph n` (`n ≥ 3`). -/
private lemma pathGraph_clusteringQualityDeg_le {n : ℕ} (hn : 3 ≤ n) (𝒞 : Clustering (Fin n)) :
    clusteringQualityDeg (pathGraph n) 0 𝒞 ≤ (n : ℝ) / 4 + 1 / 3 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  rw [clusteringQualityDeg_eq, clusteringQuality_zero_eq]
  have hsum_le : ∑ C ∈ 𝒞.parts, clusterQuality (pathGraph n) (degWeight (pathGraph n)) C ≤
      ∑ C ∈ 𝒞.parts, ((C.card : ℝ) / 4 +
        ((if z0 ∈ C then (1 : ℝ) else 0) + (if zn ∈ C then (1 : ℝ) else 0)) / 6) := by
    refine Finset.sum_le_sum fun C hC ↦
      pathGraph_clusterQuality_le hn (Finset.nonempty_iff_ne_empty.mpr (𝒞.ne_bot hC))
  have hcard_sum : ∑ C ∈ 𝒞.parts, (C.card : ℝ) = (n : ℝ) := by
    have hnat : ∑ C ∈ 𝒞.parts, C.card = n := by
      have := 𝒞.sum_card_parts
      simpa [Finset.card_univ, Fintype.card_fin] using this
    exact_mod_cast hnat
  have hind_one : ∀ x : Fin n, ∑ C ∈ 𝒞.parts, (if x ∈ C then (1 : ℝ) else 0) = 1 := by
    intro x
    obtain ⟨Cx, hCx_mem, hxCx⟩ := 𝒞.exists_mem (Finset.mem_univ x)
    rw [Finset.sum_eq_single Cx]
    · simp [hxCx]
    · intro C hC hne
      have hnot : x ∉ C := fun hxC ↦ hne (𝒞.eq_of_mem_parts hC hCx_mem hxC hxCx)
      simp [hnot]
    · intro h; exact absurd hCx_mem h
  have hsum_eq : ∑ C ∈ 𝒞.parts, ((C.card : ℝ) / 4 +
        ((if z0 ∈ C then (1 : ℝ) else 0) + (if zn ∈ C then (1 : ℝ) else 0)) / 6) =
      (n : ℝ) / 4 + 1 / 3 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, hcard_sum, hind_one z0, hind_one zn]
    ring
  linarith

/-- `k`-th adjacent pair `{2k, 2k+1}` in `Fin 16`. -/
private def pairPart16 (k : Fin 8) : Finset (Fin 16) :=
  {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩}

/-- Explicit 8-pair clustering `{{0,1}, {2,3}, ..., {14,15}}` of `Fin 16`. -/
private def pairClustering16 : Clustering (Fin 16) :=
  Finpartition.ofExistsUnique
    (parts := (Finset.univ : Finset (Fin 8)).image pairPart16)
    (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro x _
      let kx : Fin 8 := ⟨x.1 / 2, by omega⟩
      refine ⟨pairPart16 kx, ?_, ?_⟩
      · refine ⟨Finset.mem_image.mpr ⟨kx, Finset.mem_univ _, rfl⟩, ?_⟩
        simp only [pairPart16, kx, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      · rintro C ⟨hC, hxC⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC
        simp only [pairPart16, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxC
        have hk : k = kx := Fin.ext (by dsimp only [kx]; omega)
        rw [hk])
    (by
      intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      exact Finset.insert_ne_empty _ _ hk)

/-- Explicit 2-cluster partition `{{0,1}, {2,...,15}}` of `Fin 16`. -/
private def twoCluster16 : Clustering (Fin 16) :=
  let A : Finset (Fin 16) := Finset.univ.filter (fun i : Fin 16 ↦ i.1 < 2)
  let B : Finset (Fin 16) := Finset.univ.filter (fun i : Fin 16 ↦ 2 ≤ i.1)
  Finpartition.ofExistsUnique
    (parts := {A, B})
    (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro x _
      by_cases hx : x.1 < 2
      · refine ⟨A, ⟨Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, ?_⟩
        rintro C ⟨hC, hxC⟩
        rcases Finset.mem_insert.mp hC with rfl | hCB
        · rfl
        · rw [Finset.mem_singleton.mp hCB] at hxC
          have := (Finset.mem_filter.mp hxC).2
          omega
      · refine ⟨B, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩, ?_⟩
        rintro C ⟨hC, hxC⟩
        rcases Finset.mem_insert.mp hC with rfl | hCB
        · have := (Finset.mem_filter.mp hxC).2
          omega
        · exact Finset.mem_singleton.mp hCB)
    (by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · have h0 : (0 : Fin 16) ∈ A := by decide
        rw [← h] at h0; exact Finset.notMem_empty _ h0
      · have h2 : (2 : Fin 16) ∈ B := by decide
        rw [← Finset.mem_singleton.mp h] at h2; exact Finset.notMem_empty _ h2)

/-- Helper computing `(innerEdges (pathGraph 16) C).card` for contiguous intervals `[a, b]`
with `b < 16`. -/
private lemma pathGraph16_innerEdges_interval (a b : ℕ) (hb : b < 16) :
    (innerEdges (pathGraph 16)
      (Finset.univ.filter (fun i : Fin 16 ↦ a ≤ i.1 ∧ i.1 ≤ b))).card = b - a := by
  let C : Finset (Fin 16) := Finset.univ.filter (fun i : Fin 16 ↦ a ≤ i.1 ∧ i.1 ≤ b)
  let rng : Finset ℕ := Finset.Ico a b
  have hbij : innerEdges (pathGraph 16) C =
      rng.image (fun k ↦ if hk : k + 1 < 16 then s(⟨k, by omega⟩, ⟨k + 1, hk⟩) else s(0, 0)) := by
    ext e
    rw [mem_innerEdges_iff, Finset.mem_image]
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨hadj, hall⟩
        have hu : a ≤ u.1 ∧ u.1 ≤ b :=
          (Finset.mem_filter.mp (hall u (Sym2.mem_mk_left u v))).2
        have hv : a ≤ v.1 ∧ v.1 ≤ b :=
          (Finset.mem_filter.mp (hall v (Sym2.mem_mk_right u v))).2
        have hadj' : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := hadj
        rcases hadj' with huv | hvu
        · refine ⟨u.1, Finset.mem_Ico.mpr ⟨hu.1, by omega⟩, ?_⟩
          have hk : u.1 + 1 < 16 := by omega
          simp only [hk, ↓reduceDIte]
          have hv' : (⟨u.1 + 1, hk⟩ : Fin 16) = v := Fin.ext huv
          rw [hv']
        · refine ⟨v.1, Finset.mem_Ico.mpr ⟨hv.1, by omega⟩, ?_⟩
          have hk : v.1 + 1 < 16 := by omega
          simp only [hk, ↓reduceDIte]
          have hu' : (⟨v.1 + 1, hk⟩ : Fin 16) = u := Fin.ext hvu
          rw [hu', Sym2.eq_swap]
      · rintro ⟨k, hk, heq⟩
        obtain ⟨hka, hkb⟩ := Finset.mem_Ico.mp hk
        have hk16 : k + 1 < 16 := by omega
        simp only [hk16, ↓reduceDIte] at heq
        rw [← heq]
        refine ⟨Or.inl rfl, fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, by dsimp only; omega⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
  rw [hbij, Finset.card_image_of_injOn]
  · simp [rng, Nat.card_Ico]
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ + 1 < 16 := by have := (Finset.mem_Ico.mp hk₁).2; omega
    have h2 : k₂ + 1 < 16 := by have := (Finset.mem_Ico.mp hk₂).2; omega
    simp only [h1, h2, ↓reduceDIte] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, h'⟩
    · have := congrArg Fin.val h; dsimp only at this; omega
    · have hval1 := congrArg Fin.val h
      have hval2 := congrArg Fin.val h'
      dsimp only at hval1 hval2
      omega

/-- Exact `Q_deg^0` value of `pairClustering16` on `pathGraph 16` is `13 / 3`. -/
private lemma pathGraph16_pairClustering_quality :
    clusteringQualityDeg (pathGraph 16) 0 pairClustering16 = 13 / 3 := by
  rw [clusteringQualityDeg_eq, clusteringQuality_zero_eq]
  change ∑ C ∈ (Finset.univ : Finset (Fin 8)).image pairPart16,
    clusterQuality (pathGraph 16) (degWeight (pathGraph 16)) C = 13 / 3
  have hinj : Set.InjOn pairPart16 ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)) := by
    intro k₁ _ k₂ _ heq
    have hmem : (⟨2 * k₁.1, by omega⟩ : Fin 16) ∈ pairPart16 k₂ := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    simp only [pairPart16, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    exact Fin.ext (by omega)
  rw [Finset.sum_image hinj]
  have hterm : ∀ k : Fin 8,
      clusterQuality (pathGraph 16) (degWeight (pathGraph 16)) (pairPart16 k) =
      if k.1 = 0 ∨ k.1 = 7 then (2 : ℝ) / 3 else 1 / 2 := by
    intro k
    let C : Finset (Fin 16) := pairPart16 k
    have hC_int : C = Finset.univ.filter (fun i : Fin 16 ↦ 2 * k.1 ≤ i.1 ∧ i.1 ≤ 2 * k.1 + 1) := by
      ext i
      simp only [C, pairPart16, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    have hin : (innerEdges (pathGraph 16) C).card = 1 := by
      rw [hC_int]
      have := pathGraph16_innerEdges_interval (2 * k.1) (2 * k.1 + 1) (by omega)
      omega
    have hne : (⟨2 * k.1, by omega⟩ : Fin 16) ≠ ⟨2 * k.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hvol : volume (pathGraph 16) C = if k.1 = 0 ∨ k.1 = 7 then 3 else 4 := by
      rw [volume_eq_sum]
      change ∑ v ∈ ({⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩} : Finset (Fin 16)),
        vertexDeg (pathGraph 16) v = _
      rw [Finset.sum_pair hne,
        pathGraph_vertexDeg (by omega), pathGraph_vertexDeg (by omega)]
      fin_cases k <;> decide
    rw [clusterQuality_eq, weightSum_degWeight, hin, hvol]
    by_cases hk : k.1 = 0 ∨ k.1 = 7
    · simp only [hk, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]; norm_num
    · simp only [hk, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]; norm_num
  simp_rw [hterm]
  rw [Fin.sum_univ_eight]
  norm_num

/-- Exact `Q_deg^0` value of `twoCluster16` on `pathGraph 16` is `44 / 27`. -/
private lemma pathGraph16_twoCluster_quality :
    clusteringQualityDeg (pathGraph 16) 0 twoCluster16 = 44 / 27 := by
  let A : Finset (Fin 16) := Finset.univ.filter (fun i : Fin 16 ↦ i.1 < 2)
  let B : Finset (Fin 16) := Finset.univ.filter (fun i : Fin 16 ↦ 2 ≤ i.1)
  have hAB : A ≠ B := by
    intro h
    have h0 : (0 : Fin 16) ∈ A := by decide
    rw [h] at h0
    have := (Finset.mem_filter.mp h0).2
    omega
  rw [clusteringQualityDeg_eq, clusteringQuality_zero_eq]
  change ∑ C ∈ ({A, B} : Finset (Finset (Fin 16))),
    clusterQuality (pathGraph 16) (degWeight (pathGraph 16)) C = 44 / 27
  rw [Finset.sum_pair hAB]
  have hA_eq : A = Finset.univ.filter (fun i : Fin 16 ↦ 0 ≤ i.1 ∧ i.1 ≤ 1) := by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hB_eq : B = Finset.univ.filter (fun i : Fin 16 ↦ 2 ≤ i.1 ∧ i.1 ≤ 15) := by
    ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hAin : (innerEdges (pathGraph 16) A).card = 1 := by
    rw [hA_eq]; exact pathGraph16_innerEdges_interval 0 1 (by omega)
  have hBin : (innerEdges (pathGraph 16) B).card = 13 := by
    rw [hB_eq]; exact pathGraph16_innerEdges_interval 2 15 (by omega)
  have hAcard : A.card = 2 := by decide
  have hBcard : B.card = 14 := by decide
  have hAvol : (volume (pathGraph 16) A : ℝ) = 3 := by
    rw [pathGraph_volume_eq (by omega) A, hAcard]
    have h0 : (⟨0, by omega⟩ : Fin 16) ∈ A := by decide
    have h15 : (⟨15, by omega⟩ : Fin 16) ∉ A := by decide
    simp only [h0, h15, ↓reduceIte, Nat.cast_ofNat]; norm_num
  have hBvol : (volume (pathGraph 16) B : ℝ) = 27 := by
    rw [pathGraph_volume_eq (by omega) B, hBcard]
    have h0 : (⟨0, by omega⟩ : Fin 16) ∉ B := by decide
    have h15 : (⟨15, by omega⟩ : Fin 16) ∈ B := by decide
    simp only [h0, h15, ↓reduceIte, Nat.cast_ofNat]; norm_num
  rw [clusterQuality_eq, clusterQuality_eq, weightSum_degWeight, weightSum_degWeight,
    hAin, hBin, hAvol, hBvol]
  norm_num

/-- Counterexample refuting the literal Lemma at `main.tex:609-613` under BOTH the literal
formula of `main.tex:597` (`normModularityPrintedL597`) AND the literal RHS of `main.tex:606`
(`normModularityPrintedRHS`). On the connected path graph `P_16`, `twoCluster16` is an exact
`44/117`-approximation to `Q_deg^0` (`Opt = 13/3`), `pairClustering16` witnesses
`NCut(𝒞') ≤ |𝒞'| - (1 + ε) / α` with `ε = 17/27 > 0`, yet both literal normalized modularity
scores of `twoCluster16` are strictly negative while their optimal values are strictly positive. -/
theorem literal_nmod_lemma_false :
    let G := pathGraph 16
    let alpha : ℝ := 44 / 117
    let eps : ℝ := 17 / 27
    ∃ (𝒞 𝒞' : Clustering (Fin 16)),
      G.Connected ∧
      NoIsolatedVertices G ∧
      (0 < alpha ∧ alpha ≤ 1) ∧
      0 < eps ∧
      IsApproxClustering (clusteringQualityDeg G 0) alpha 𝒞 ∧
      normCut G 𝒞' ≤ (𝒞'.parts.card : ℝ) - (1 + eps) / alpha ∧
      ¬ ((eps * alpha / (1 + eps)) * sSup (Set.range (normModularityPrintedL597 G)) ≤
          normModularityPrintedL597 G 𝒞) ∧
      ¬ ((eps * alpha / (1 + eps)) * sSup (Set.range (normModularityPrintedRHS G)) ≤
          normModularityPrintedRHS G 𝒞) := by
  intro G alpha eps
  refine ⟨twoCluster16, pairClustering16, ?_⟩
  let 𝒞 := twoCluster16
  let 𝒞' := pairClustering16
  have hconn : G.Connected := pathGraph_connected (by omega)
  have hno : NoIsolatedVertices G := pathGraph_noIsolated (by omega)
  have hm : 0 < edgeCard G := edgeCard_pos_of_noIsolatedVertices hno
  have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
  have hQ𝒞 : clusteringQualityDeg G 0 𝒞 = 44 / 27 := pathGraph16_twoCluster_quality
  have hQ𝒞' : clusteringQualityDeg G 0 𝒞' = 13 / 3 := pathGraph16_pairClustering_quality
  have hopt_le : optQualityDeg G 0 ≤ 13 / 3 := by
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G (degWeight G) 0
    have h1 : clusteringQualityDeg G 0 𝒞opt = optQualityDeg G 0 := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq, hopt]
    rw [← h1]
    have hle := pathGraph_clusteringQualityDeg_le (n := 16) (by omega) 𝒞opt
    linarith
  have hapx : IsApproxClustering (clusteringQualityDeg G 0) alpha 𝒞 := by
    rw [clusteringQualityDeg_zero_fun G,
      isApproxClustering_iff_le_optQuality G (degWeight G) 0 (by dsimp [alpha]; norm_num) 𝒞,
      ← clusteringQualityDeg_eq, ← optQualityDeg_eq, hQ𝒞]
    dsimp [alpha]
    linarith
  have hnc : normCut G 𝒞' ≤ (𝒞'.parts.card : ℝ) - (1 + eps) / alpha := by
    have heq := clusteringQualityDeg_eq_sub_normCut G hno 0 𝒞'
    rw [zero_add, one_mul, hQ𝒞'] at heq
    dsimp [alpha, eps]
    linarith
  have _ : Finite (Clustering (Fin 16)) := finite_clustering (Fin 16)
  have h597_𝒞 : normModularityPrintedL597 G 𝒞 < 0 := by
    rw [normModularityPrintedL597_eq hno hm 𝒞, hQ𝒞]
    have h1 : (0 : ℝ) < 1 / (edgeCard G : ℝ) := one_div_pos.mpr hmR
    nlinarith
  have h597_opt : 0 < sSup (Set.range (normModularityPrintedL597 G)) := by
    have hle : normModularityPrintedL597 G 𝒞' ≤ sSup (Set.range (normModularityPrintedL597 G)) :=
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self 𝒞')
    have hpos : 0 < normModularityPrintedL597 G 𝒞' := by
      rw [normModularityPrintedL597_eq hno hm 𝒞', hQ𝒞']
      have h1 : (0 : ℝ) < 1 / (edgeCard G : ℝ) := one_div_pos.mpr hmR
      nlinarith
    linarith
  have hRHS_𝒞 : normModularityPrintedRHS G 𝒞 < 0 := by
    unfold normModularityPrintedRHS
    rw [hQ𝒞]
    have h1 : (0 : ℝ) < 1 / (edgeCard G : ℝ) := one_div_pos.mpr hmR
    nlinarith
  have hRHS_opt : 0 < sSup (Set.range (normModularityPrintedRHS G)) := by
    have hle : normModularityPrintedRHS G 𝒞' ≤ sSup (Set.range (normModularityPrintedRHS G)) :=
      le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self 𝒞')
    have hpos : 0 < normModularityPrintedRHS G 𝒞' := by
      unfold normModularityPrintedRHS
      rw [hQ𝒞']
      have h1 : (0 : ℝ) < 1 / (edgeCard G : ℝ) := one_div_pos.mpr hmR
      nlinarith
    linarith
  have hc_pos : 0 < eps * alpha / (1 + eps) := by dsimp [alpha, eps]; norm_num
  refine ⟨hconn, hno, ⟨by dsimp [alpha]; norm_num, by dsimp [alpha]; norm_num⟩,
    by dsimp [eps]; norm_num, hapx, hnc, ?_, ?_⟩
  · intro h; nlinarith
  · intro h; nlinarith

end Case1Counterexamples

section NonVacuityWitnesses

/-- Chain of `M` cliques `K_K` joined by single bridge edges between hub vertices `(i, 0)` and
`(i + 1, 0)`. Used to construct a connected, non-degenerate clusterable graph satisfying
`NCut(𝒞') ≤ |𝒞'| - 336`. -/
def cliqueChainGraph (M K : ℕ) : SimpleGraph (Fin M × Fin K) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.2.1 = 0 ∧ v.2.1 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, _, h3⟩
    · exact h2 rfl
    · omega⟩

/-- Every vertex in `cliqueChainGraph M K` has degree at least `K - 1`. -/
private lemma cliqueChainGraph_vertexDeg_ge (M K : ℕ) (u : Fin M × Fin K) :
    K - 1 ≤ vertexDeg (cliqueChainGraph M K) u := by
  classical
  rw [vertexDeg_eq_degree]
  simp only [SimpleGraph.degree]
  have hle : (Finset.univ.erase u.2).card ≤ ((cliqueChainGraph M K).neighborFinset u).card :=
    Finset.card_le_card_of_injOn (fun b : Fin K ↦ (u.1, b))
      (fun b hb ↦ ((cliqueChainGraph M K).mem_neighborFinset u (u.1, b)).mpr
        (Or.inl ⟨rfl, (Finset.mem_erase.mp hb).1.symm⟩))
      (fun _ _ _ _ h ↦ congrArg Prod.snd h)
  have hcard : (Finset.univ.erase u.2).card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- `cliqueChainGraph M K` is connected whenever `0 < M` and `0 < K`. -/
lemma cliqueChainGraph_connected {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    (cliqueChainGraph M K).Connected := by
  have _ : Nonempty (Fin M × Fin K) := ⟨(⟨0, hM⟩, ⟨0, hK⟩)⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have htoHub : ∀ w : Fin M × Fin K, (cliqueChainGraph M K).Reachable w (w.1, ⟨0, hK⟩) := by
    intro w
    by_cases h0 : w.2 = ⟨0, hK⟩
    · have hw : (w.1, ⟨0, hK⟩) = w := Prod.ext rfl h0.symm
      rw [hw]
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h0⟩)
  have hhub0 : ∀ i : ℕ, (hi : i < M) →
      (cliqueChainGraph M K).Reachable (⟨0, hM⟩, ⟨0, hK⟩) (⟨i, hi⟩, ⟨0, hK⟩) := by
    intro i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have hlt : i < M := by omega
      have hadj : (cliqueChainGraph M K).Adj (⟨i, hlt⟩, ⟨0, hK⟩) (⟨i + 1, hi⟩, ⟨0, hK⟩) :=
        Or.inr ⟨rfl, rfl, Or.inl rfl⟩
      exact (ih hlt).trans hadj.reachable
  exact (htoHub u).trans
    ((hhub0 u.1.1 u.1.2).symm.trans ((hhub0 v.1.1 v.1.2).trans (htoHub v).symm))

/-- `cliqueChainGraph M K` has no isolated vertices whenever `2 ≤ K`. -/
lemma cliqueChainGraph_noIsolated {M K : ℕ} (hK : 2 ≤ K) :
    NoIsolatedVertices (cliqueChainGraph M K) := by
  rw [noIsolatedVertices_iff]
  intro u
  by_cases h0 : u.2.1 = 0
  · refine ⟨(u.1, ⟨1, by omega⟩), Or.inl ⟨rfl, fun h ↦ ?_⟩⟩
    have := congrArg Fin.val h; dsimp at this; omega
  · refine ⟨(u.1, ⟨0, by omega⟩), Or.inl ⟨rfl, fun h ↦ ?_⟩⟩
    have := congrArg Fin.val h; dsimp at this; omega

/-- Natural `M`-clique clustering of `cliqueChainGraph M K`. -/
private def cliqueChainClustering {M K : ℕ} (hK : 0 < K) : Clustering (Fin M × Fin K) :=
  Finpartition.ofExistsUnique
    (parts := (Finset.univ : Finset (Fin M)).image
      (fun i : Fin M ↦ ({i} : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin K))))
    (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro u _
      refine ⟨({u.1} : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin K)),
        ⟨Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩⟩, ?_⟩
      rintro C ⟨hC, huC⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      have hui : u.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp huC).1
      subst hui; rfl)
    (by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hm : (i, ⟨0, hK⟩) ∈ ({i} : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin K)) :=
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_univ _⟩
      rw [hi] at hm
      exact Finset.notMem_empty _ hm)

/-- Joint non-vacuity witness for `normModularity_const_approx` (`main.tex:184-188`):
the connected clique-chain graph `cliqueChainGraph 400 5` (`2000` vertices) has no isolated
vertices, satisfies `NCut(𝒞') ≤ |𝒞'| - 336`, and strictly positive optimal normalized
modularity. -/
theorem exists_connected_clusterable_witness :
    let G := cliqueChainGraph 400 5
    G.Connected ∧ NoIsolatedVertices G ∧
      (∃ 𝒞' : Clustering (Fin 400 × Fin 5), normCut G 𝒞' ≤ (𝒞'.parts.card : ℝ) - 336) ∧
      0 < optNormModularity G := by
  intro G
  have hconn : G.Connected := cliqueChainGraph_connected (by omega) (by omega)
  have hno : NoIsolatedVertices G := cliqueChainGraph_noIsolated (by omega)
  let 𝒞' : Clustering (Fin 400 × Fin 5) := cliqueChainClustering (by omega)
  have hinj : Set.InjOn
      (fun i : Fin 400 ↦ ({i} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5)))
      ((Finset.univ : Finset (Fin 400)) : Set (Fin 400)) := by
    intro i₁ _ i₂ _ heq
    dsimp only at heq
    have hm : (i₁, (0 : Fin 5)) ∈ ({i₂} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5)) := by
      rw [← heq]
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩
    exact Finset.mem_singleton.mp (Finset.mem_product.mp hm).1
  have hcard : 𝒞'.parts.card = 400 := by
    change ((Finset.univ : Finset (Fin 400)).image _).card = 400
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  have hnc_le : normCut G 𝒞' ≤ 40 := by
    rw [normCut_eq]
    change ∑ C ∈ (Finset.univ : Finset (Fin 400)).image _,
      ((outEdges G C).card : ℝ) / (volume G C : ℝ) ≤ 40
    rw [Finset.sum_image hinj]
    have hterm : ∀ i : Fin 400,
        ((outEdges G (({i} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5)))).card : ℝ) /
          (volume G (({i} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5))) : ℝ) ≤
        (1 : ℝ) / 10 := by
      intro i
      let Ci : Finset (Fin 400 × Fin 5) :=
        ({i} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5))
      have hdeg_ge : ∀ u ∈ Ci, 4 ≤ vertexDeg G u :=
        fun u _ ↦ cliqueChainGraph_vertexDeg_ge 400 5 u
      have hvol_ge : 20 ≤ volume G Ci := by
        rw [volume_eq_sum]
        have hsum := Finset.sum_le_sum hdeg_ge
        rw [Finset.sum_const, smul_eq_mul] at hsum
        have hCi_card : Ci.card = 5 := by
          simp [Ci]
        rw [hCi_card] at hsum
        omega
      have hout_le : (outEdges G Ci).card ≤ 2 := by
        let eL : Sym2 (Fin 400 × Fin 5) :=
          s((i, (0 : Fin 5)), (⟨i.1 - 1, by omega⟩, (0 : Fin 5)))
        let eR : Sym2 (Fin 400 × Fin 5) :=
          s((i, (0 : Fin 5)), (⟨min (i.1 + 1) 399, by omega⟩, (0 : Fin 5)))
        have hsub : outEdges G Ci ⊆ {eL, eR} := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            obtain ⟨hadj, hcross⟩ := (mem_outEdges_mk_iff G Ci u v).mp he
            have hcross_ne : u.1 ≠ v.1 := by
              rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · intro heq
                apply hv
                exact Finset.mem_product.mpr
                  ⟨heq ▸ (Finset.mem_product.mp hu).1, Finset.mem_univ _⟩
              · intro heq
                apply hu
                exact Finset.mem_product.mpr
                  ⟨heq.symm ▸ (Finset.mem_product.mp hv).1, Finset.mem_univ _⟩
            rcases hadj with ⟨heq, _⟩ | ⟨hu0, hv0, hstep⟩
            · exact absurd heq hcross_ne
            · have hu2 : u.2 = 0 := Fin.ext hu0
              have hv2 : v.2 = 0 := Fin.ext hv0
              rcases hcross with ⟨hu, _⟩ | ⟨_, hv⟩
              · have hui : u.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hu).1
                have hui_val : u.1.1 = i.1 := congrArg Fin.val hui
                have hu_eq : u = (i, 0) := Prod.ext hui hu2
                rcases hstep with hplus | hminus
                · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
                  have hv_eq : v = (⟨min (i.1 + 1) 399, by omega⟩, (0 : Fin 5)) :=
                    Prod.ext (Fin.ext (by dsimp only; omega)) hv2
                  exact congrArg₂ (fun a b ↦ s(a, b)) hu_eq hv_eq
                · refine Finset.mem_insert.mpr (Or.inl ?_)
                  have hv_eq : v = (⟨i.1 - 1, by omega⟩, (0 : Fin 5)) :=
                    Prod.ext (Fin.ext (by dsimp only; omega)) hv2
                  exact congrArg₂ (fun a b ↦ s(a, b)) hu_eq hv_eq
              · have hvi : v.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hv).1
                have hvi_val : v.1.1 = i.1 := congrArg Fin.val hvi
                have hv_eq : v = (i, 0) := Prod.ext hvi hv2
                rcases hstep with hplus | hminus
                · refine Finset.mem_insert.mpr (Or.inl ?_)
                  have hu_eq : u = (⟨i.1 - 1, by omega⟩, (0 : Fin 5)) :=
                    Prod.ext (Fin.ext (by dsimp only; omega)) hu2
                  rw [Sym2.eq_swap]
                  exact congrArg₂ (fun a b ↦ s(a, b)) hv_eq hu_eq
                · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
                  have hu_eq : u = (⟨min (i.1 + 1) 399, by omega⟩, (0 : Fin 5)) :=
                    Prod.ext (Fin.ext (by dsimp only; omega)) hu2
                  rw [Sym2.eq_swap]
                  exact congrArg₂ (fun a b ↦ s(a, b)) hv_eq hu_eq
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hvolR : (20 : ℝ) ≤ (volume G Ci : ℝ) := by exact_mod_cast hvol_ge
      have houtR : ((outEdges G Ci).card : ℝ) ≤ 2 := by exact_mod_cast hout_le
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (volume G Ci : ℝ))]
      linarith
    calc
      ∑ i : Fin 400,
          ((outEdges G (({i} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5)))).card : ℝ) /
            (volume G (({i} : Finset (Fin 400)) ×ˢ (Finset.univ : Finset (Fin 5))) : ℝ)
          ≤ ∑ _i : Fin 400, ((1 : ℝ) / 10) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 40 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
  have hclust : ∃ 𝒞'' : Clustering (Fin 400 × Fin 5), normCut G 𝒞'' ≤ (𝒞''.parts.card : ℝ) - 336 :=
    ⟨𝒞', by rw [hcard]; norm_num; linarith⟩
  have hopt_pos : 0 < optNormModularity G := by
    have hm : 0 < edgeCard G := edgeCard_pos_of_noIsolatedVertices hno
    have hmR : (0 : ℝ) < (edgeCard G : ℝ) := by exact_mod_cast hm
    rw [optNormModularity_eq hno hm]
    have hQ : 336 ≤ clusteringQualityDeg G 0 𝒞' := by
      have heq := clusteringQualityDeg_eq_sub_normCut G hno 0 𝒞'
      rw [zero_add, one_mul, hcard] at heq
      norm_num at heq
      linarith
    have hle : clusteringQualityDeg G 0 𝒞' ≤ optQualityDeg G 0 := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact clusteringQuality_le_optQuality G (degWeight G) 0 𝒞'
    exact div_pos (by linarith) (by positivity)
  exact ⟨hconn, hno, hclust, hopt_pos⟩

/-- Joint non-vacuity witness on the connected path graph `pathGraph 4` with non-constant positive
integer weights `wNat i = i + 1` (`1 ≤ wNat i ≤ 4 * 4^0`), demonstrating that the hypotheses of
`maxSpanningForest_bounds_optQualityDeg`, `main_approx_general`, and `main_approx_polyInt` are
jointly inhabited with strictly positive optimal quality. -/
theorem exists_nondegenerate_main_witness :
    let G := pathGraph 4
    let wNat : Fin 4 → ℕ := fun i ↦ i.1 + 1
    let w : Fin 4 → ℝ := fun i ↦ (wNat i : ℝ)
    G.Connected ∧ NoIsolatedVertices G ∧
      (∀ v, 1 ≤ wNat v) ∧ (∀ v, wNat v ≤ 4 * (Fintype.card (Fin 4)) ^ 0) ∧
      (∀ v, 0 < w v) ∧
      0 < optQuality G w 0 ∧ 0 < optQualityDeg G 0 := by
  intro G wNat w
  have hconn : G.Connected := pathGraph_connected (by omega)
  have hno : NoIsolatedVertices G := pathGraph_noIsolated (by omega)
  have hw1 : ∀ v : Fin 4, 1 ≤ wNat v := fun v ↦ by dsimp [wNat]; omega
  have hwb : ∀ v : Fin 4, wNat v ≤ 4 * (Fintype.card (Fin 4)) ^ 0 := fun v ↦ by
    dsimp only [wNat]
    have h4 : 4 * (Fintype.card (Fin 4)) ^ 0 = 4 := by simp
    omega
  have hwR : ∀ v : Fin 4, 0 < w v := fun v ↦ by
    dsimp [w, wNat]; positivity
  have hpos_w : 0 < optQuality G w 0 := by
    have hle := clusteringQuality_le_optQuality G w 0 (indiscreteClustering (Fin 4))
    have hval : 0 < clusteringQuality G w 0 (indiscreteClustering (Fin 4)) := by
      rw [clusteringQuality_zero_eq, indiscreteClustering_parts, Finset.sum_singleton,
        clusterQuality_eq]
      have hedge : s((0 : Fin 4), (1 : Fin 4)) ∈ innerEdges G Finset.univ :=
        (mem_innerEdges_mk_iff G Finset.univ 0 1).mpr
          ⟨Or.inl rfl, Finset.mem_univ _, Finset.mem_univ _⟩
      have hcard_pos : (0 : ℝ) < ((innerEdges G Finset.univ).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨_, hedge⟩
      have hw_pos : 0 < weightSum w Finset.univ := weightSum_pos hwR Finset.univ_nonempty
      positivity
    linarith
  have hpos_deg : 0 < optQualityDeg G 0 := by
    rw [optQualityDeg_eq]
    have hle := clusteringQuality_le_optQuality G (degWeight G) 0 (indiscreteClustering (Fin 4))
    have hval : 0 < clusteringQuality G (degWeight G) 0 (indiscreteClustering (Fin 4)) := by
      rw [clusteringQuality_zero_eq, indiscreteClustering_parts, Finset.sum_singleton,
        clusterQuality_eq]
      have hedge : s((0 : Fin 4), (1 : Fin 4)) ∈ innerEdges G Finset.univ :=
        (mem_innerEdges_mk_iff G Finset.univ 0 1).mpr
          ⟨Or.inl rfl, Finset.mem_univ _, Finset.mem_univ _⟩
      have hcard_pos : (0 : ℝ) < ((innerEdges G Finset.univ).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨_, hedge⟩
      have hw_pos : 0 < weightSum (degWeight G) Finset.univ :=
        weightSum_pos (degWeight_pos hno) Finset.univ_nonempty
      positivity
    linarith
  exact ⟨hconn, hno, hw1, hwb, hwR, hpos_w, hpos_deg⟩

end NonVacuityWitnesses

end Papers.arxiv_2212_14334
