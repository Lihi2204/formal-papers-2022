module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08232.DistributedKMeans
public import Papers.arxiv_2207_08232.ResetSpineBootstrap

/-!
# Exponential Lower Bound Counterexample for Algorithm 1 and Theorem 2

This module combines the reset-spine digraph family (`Papers.arxiv_2207_08232.ResetSpineDigraph`),
inductive packet transport (`Papers.arxiv_2207_08232.ResetSpineTransport`), and bootstrap
invariance (`Papers.arxiv_2207_08232.ResetSpineBootstrap`) to prove the exponential lower bound
`3 ^ (L - 1)` on the convergence time of Algorithm 1 for all `4 ≤ L` under standard Lean axioms.
At `L = 10` (`n = 13 > 2`, `m = 33`, `n * m ^ 2 = 14157`), this yields explicit counterexamples
and direct universal negations refuting the polynomial `n * m ^ 2` convergence-time claim in
Theorem 1, the polynomial network-size bound in Problem **P1**,
and the `T * (D' + n * m ^ 2)` bound in Theorem 2 of Apostolos
I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite
Time $k$-means Clustering with Quantized Communucation and Transmission Stopping"*
(`arXiv:2207.08232v1`).

## Main declarations

- `Papers.arxiv_2207_08232.alg1_exponential_lower_bound`: exponential lower bound `3 ^ (L - 1)`
  for Algorithm 1 on `resetSpineDigraph L` (`4 ≤ L`).
- `Papers.arxiv_2207_08232.thm1_nm_sq_bound_counterexample`: explicit `L = 10` counterexample
  (`n = 13 > 2`, `m = 33`, `n * m ^ 2 = 14157`) refuting Theorem 1's `n * m ^ 2` bound.
- `Papers.arxiv_2207_08232.not_thm1_nm_sq_bound`: universal negation of Theorem 1's literal
  `n * m ^ 2` bound under all standing and Setup 1 hypotheses.
- `Papers.arxiv_2207_08232.not_alg1_poly_step_bound`: super-polynomial refutation showing that
  no polynomial bound `C * (n + m) ^ p` holds for Algorithm 1 across strongly connected loopless
  digraphs with `n > 2`.
- `Papers.arxiv_2207_08232.thm2_kmeans_nm_sq_bound_counterexample`: explicit `L = 10`
  counterexample refuting Theorem 2's `T * (D + n * m ^ 2)` bound.
- `Papers.arxiv_2207_08232.not_thm2_nm_sq_bound`: universal negation of Theorem 2's literal
  `T * (D' + n * m ^ 2)` bound in terms of `alg2FirstStopStep` and `alg2RoundConsensusSteps`.

## Source correspondence

- `Paper.tex`:
  - Section IV, Problem **P1** (polynomial convergence-time claim):
    `not_alg1_poly_step_bound`.
  - Section V-A, Theorem 1:
    `alg1_exponential_lower_bound`, `thm1_nm_sq_bound_counterexample`, `not_thm1_nm_sq_bound`.
  - Section V-B, Theorem 2:
    `thm2_kmeans_nm_sq_bound_counterexample`, `not_thm2_nm_sq_bound`.

## Formalization Notes

See `Papers.arxiv_2207_08232.QuantizedConsensus`,
`Papers.arxiv_2207_08232.DistributedKMeans`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function

section ExponentialLowerBoundAndCounterexamples

/-- **Exponential lower bound for Algorithm 1**: for every `4 ≤ L`, on the strongly connected
loopless digraph `resetSpineDigraph L` (`n = L + 3`, `m = 3 * L + 3`) with round-robin order
`resetSpineOrder L` and initial state `resetSpineInitY L`, Algorithm 1 fails to converge within
`3 ^ (L - 1) - 1` steps. -/
theorem alg1_exponential_lower_bound (L : ℕ) (hL : 4 ≤ L) :
    ¬ ConvergesWithinSteps (resetSpineDigraph L) (resetSpineOrder L).target
        (resetSpineInitY L) (3 ^ (L - 1) - 1) := by
  intro hconv
  rw [convergesWithinSteps_iff] at hconv
  rcases hconv with ⟨S_t, hS, hconv⟩
  let μ := 3 ^ (L - 1) - 1
  have hμ_le : μ ≤ reachSpineSteps (L - 2) := by
    have h1 : 1 ≤ L - 2 := by omega
    have h2 : L - 1 = (L - 2) + 1 := by omega
    have h3 : 3 ^ (L - 1) ≤ spineFromZeroSteps (L - 2) := by
      rw [h2]; exact pow_three_le_spineFromZeroSteps (L - 2)
    have h4 : spineFromZeroSteps (L - 2) ≤ reachSpineSteps (L - 2) :=
      spineFromZeroSteps_le_reachSpineSteps h1
    omega
  have hst := weighted_zState_final_unchanged_le_reachSpineSteps hL (resetSpineInitY L)
    (fun _ ↦ 1) (fun _ _ ↦ rfl) (by norm_num) le_rfl
    (fun j hj ↦ by
      ext a
      simp [resetSpineInitY_apply, show j.1 ≠ L by omega, show (0 : ℕ) ≠ L by omega])
    hμ_le
  have hq : (alg1Run (resetSpineDigraph L) (resetSpineOrder L).target
      (resetSpineInitY L) μ).qState ⟨L, by omega⟩ = exactAverage (resetSpineInitY L) :=
    hconv μ hS ⟨L, by omega⟩
  have hq0 := congrFun hq 0
  rw [QuantizedConsensusState.qState_apply, alg1Run_def, hst.1, hst.2,
    exactAverage_resetSpineInitY L] at hq0
  have hLval : (if (0 : ℤ) < 1 then resetSpineInitY L ⟨L, by omega⟩ else 0) 0 = 1 := by
    simp [resetSpineInitY_apply]
  rw [hLval] at hq0
  have hpos : (1 : ℝ) < ((L + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < L + 3)
  have hne : (1 : ℝ) ≠ 1 / ((L + 3 : ℕ) : ℝ) := by
    intro heq
    have : ((L + 3 : ℕ) : ℝ) = 1 := by
      calc ((L + 3 : ℕ) : ℝ) = ((L + 3 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ = ((L + 3 : ℕ) : ℝ) * (1 / ((L + 3 : ℕ) : ℝ)) := by rw [← heq]
      _ = 1 := mul_div_cancel₀ 1 (by positivity)
    linarith
  exact hne (by simpa using hq0)

private lemma reachSpineSteps_eight_val : reachSpineSteps 8 = 73814 := by
  simp only [reachSpineSteps_zero, reachSpineSteps_succ, spineFromZeroSteps_zero,
    spineFromZeroSteps_succ]

/-- **Counterexample refuting the `n * m ^ 2` bound in Theorem 1**: on `resetSpineDigraph 10`
(`n = 13 > 2`, `m = 33`,
`n * m ^ 2 = 14157`), Algorithm 1 satisfies `HasComponentwiseLeadingMass` (Setup 1) at every step
since `d = 1`, yet fails to converge within `14157` steps. -/
theorem thm1_nm_sq_bound_counterexample :
    let G := resetSpineDigraph 10
    let P := resetSpineOrder 10
    let y₀ := resetSpineInitY 10
    G.IsStronglyConnected ∧ G.IsLoopless ∧ 2 < Fintype.card (Fin 13) ∧
      G.arcCount = 33 ∧ Fintype.card (Fin 13) * G.arcCount ^ 2 = 14157 ∧
      (∀ μ, HasComponentwiseLeadingMass
        (alg1PostReceiveZ G (alg1Run G P.target y₀ μ))
        (alg1PostReceiveY G (alg1Run G P.target y₀ μ))) ∧
      ¬ ConvergesWithinSteps G P.target y₀ (Fintype.card (Fin 13) * G.arcCount ^ 2) := by
  intro G P y₀
  have hSC : G.IsStronglyConnected := isStronglyConnected_resetSpineDigraph (by omega)
  have hL : G.IsLoopless := isLoopless_resetSpineDigraph (by omega)
  have hArc : G.arcCount = 33 := arcCount_resetSpineDigraph 10
  have hNm : Fintype.card (Fin 13) * G.arcCount ^ 2 = 14157 := by rw [hArc]; decide
  have hLead : ∀ μ, HasComponentwiseLeadingMass
      (alg1PostReceiveZ G (alg1Run G P.target y₀ μ))
      (alg1PostReceiveY G (alg1Run G P.target y₀ μ)) := fun μ ↦
    (hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton _ _).mpr
      (exists_hasLexLeadingMass _ _)
  have hNotConv :
      ¬ ConvergesWithinSteps G P.target y₀ (Fintype.card (Fin 13) * G.arcCount ^ 2) := by
    intro hconv
    have hpow : Fintype.card (Fin 13) * G.arcCount ^ 2 ≤ 3 ^ (10 - 1) - 1 := by
      rw [hNm]; decide
    rw [convergesWithinSteps_iff] at hconv
    rcases hconv with ⟨S_t, hS, hconv⟩
    exact alg1_exponential_lower_bound 10 (by omega)
      ((convergesWithinSteps_iff _ _ _ _).mpr ⟨S_t, hS.trans hpow, hconv⟩)
  exact ⟨hSC, hL, by decide, hArc, hNm, hLead, hNotConv⟩

private lemma fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact .inl rfl; exact .inr rfl]

private lemma norm_sq_fin_one (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Finset.univ_unique, Real.norm_eq_abs]

private lemma nearest_two_fin13 {x : Fin 13 → EuclideanSpace ℝ (Fin 1)}
    {c : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hc0 : c 0 0 ≤ 1) (hc0nn : 0 ≤ c 0 0)
    (hc1 : c 1 0 = 100) (hx10 : ∀ j : Fin 13, x j 0 = if j.1 = 10 then 100 else 1) :
    ∀ j : Fin 13, nearestClusterIndex x c j = if j.1 = 10 then 1 else 0 := by
  intro j
  have hnear := (isNearestAssignment_iff _ _ _).mp (isNearestAssignment_nearestClusterIndex x c) j
  by_cases hj : j.1 = 10
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have hx : x j 0 = 100 := by rw [hx10 j]; simp [hj]
    have h0 := hnear 1
    rcases fin_two_eq (nearestClusterIndex x c j) with ha | ha
    · exfalso; rw [ha, norm_sq_fin_one, norm_sq_fin_one, hx, hc1] at h0; nlinarith
    · exact ha
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hx : x j 0 = 1 := by rw [hx10 j]; simp [hj]
    have h0 := hnear 0
    rcases fin_two_eq (nearestClusterIndex x c j) with ha | ha
    · exact ha
    · exfalso; rw [ha, norm_sq_fin_one, norm_sq_fin_one, hx, hc1] at h0; nlinarith

/-- **Counterexample refuting the `T * (D + n * m ^ 2)` bound in Theorem 2**: on
`resetSpineDigraph 10` (`n = 13 > 2`, `m = 33`, `D ≤ 12`,
`n * m ^ 2 = 14157`) with `k = 2 < 13` clusters, quantized observations `![100]` at node `10` and
`![1]` elsewhere, and initial centroids `![0, 100]`, the outer loop stops at `T = 1` with a
locally optimal solution to Problem **P1**, yet cluster `0` fails to reach exact consensus at node
`10` for every step `μ ≤ G.diam + 14157`, forcing `C_t = G.diam + S_t 0 > 1 * (G.diam + n * m ^ 2)`
for every valid consensus stopping time `S_t`. -/
theorem thm2_kmeans_nm_sq_bound_counterexample :
    let G := resetSpineDigraph 10
    let P := resetSpineOrder 10
    let xℤ : Fin 13 → Fin 1 → ℤ := fun j ↦ if j.1 = 10 then ![100] else ![1]
    let x : Fin 13 → EuclideanSpace ℝ (Fin 1) := fun j ↦ quantizedToEuclidean (xℤ j)
    let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ quantizedToEuclidean (![![0], ![100]] i)
    let assign₀ := nearestClusterIndex x c₀
    let c₁ := refinementCentroid assign₀ x c₀
    let assign₁ := nearestClusterIndex x c₁
    let c₂ := refinementCentroid assign₁ x c₁
    let yCl0 : Fin 13 → Fin 1 → ℤ := fun j ↦ if assign₀ j = 0 then xℤ j else 0
    let zCl0 : Fin 13 → ℤ := associationMatrixOfAssign assign₀ 0
    G.IsStronglyConnected ∧ G.IsLoopless ∧ 2 < Fintype.card (Fin 13) ∧ (0 : ℕ) < 2 ∧
      G.arcCount = 33 ∧ G.diam ≤ 12 ∧
      Fintype.card (Fin 13) * G.arcCount ^ 2 = 14157 ∧
      c₁ ≠ c₀ ∧ c₂ = c₁ ∧
      IsLocallyOptimalKMeansSolution (associationMatrixOfAssign assign₁) x c₁ ∧
      (clusterMemberFinset assign₀ 0).Nonempty ∧
      (clusterMemberFinset assign₀ 1).Nonempty ∧
      (∀ μ ≤ G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2,
        (alg1WeightedRun G P.target yCl0 zCl0 μ).qState ⟨10, by decide⟩ ≠
          exactWeightedAverage yCl0 zCl0) ∧
      ¬ WeightedConvergesWithinSteps G P.target yCl0 zCl0
          (G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2) ∧
      (∀ S_t : ℕ → ℕ,
        (∀ μ ≥ S_t 0, ∀ j : Fin 13,
          (alg1WeightedRun G P.target yCl0 zCl0 μ).qState j =
            exactWeightedAverage yCl0 zCl0) →
        1 * (G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2) <
          ∑ t ∈ Finset.range 1, (G.diam + S_t t)) := by
  intro G P xℤ x c₀ assign₀ c₁ assign₁ c₂ yCl0 zCl0
  have hSC : G.IsStronglyConnected := isStronglyConnected_resetSpineDigraph (by omega)
  have hL : G.IsLoopless := isLoopless_resetSpineDigraph (by omega)
  have hArc : G.arcCount = 33 := arcCount_resetSpineDigraph 10
  have hDiam : G.diam ≤ 12 := diam_le_card_sub_one_of_isStronglyConnected hSC
  have hNm : Fintype.card (Fin 13) * G.arcCount ^ 2 = 14157 := by rw [hArc]; decide
  have hc0_0 : c₀ 0 0 = 0 := by simp [c₀]
  have hc0_1 : c₀ 1 0 = 100 := by simp [c₀]
  have hx10 : ∀ j : Fin 13, x j 0 = if j.1 = 10 then 100 else 1 := fun j ↦ by
    by_cases hj : j.1 = 10 <;> simp [x, xℤ, hj]
  have hassign0 : ∀ j : Fin 13, assign₀ j = if j.1 = 10 then 1 else 0 :=
    nearest_two_fin13 (by rw [hc0_0]; norm_num) (by rw [hc0_0]) hc0_1 hx10
  have hmem0 : (clusterMemberFinset assign₀ 0).Nonempty :=
    ⟨0, (mem_clusterMemberFinset_iff).mpr (by rw [hassign0 0]; decide)⟩
  have hmem1 : (clusterMemberFinset assign₀ 1).Nonempty :=
    ⟨⟨10, by decide⟩, (mem_clusterMemberFinset_iff).mpr (by rw [hassign0 ⟨10, by decide⟩]; decide)⟩
  have hset0 : clusterMemberFinset assign₀ 0 =
      Finset.univ.filter (fun j : Fin 13 ↦ j.1 ≠ 10) := by
    ext j; simp only [mem_clusterMemberFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      hassign0 j]
    split_ifs with hj <;> simp [hj]
  have hset1 : clusterMemberFinset assign₀ 1 = {⟨10, by decide⟩} := by
    ext j; simp only [mem_clusterMemberFinset_iff, Finset.mem_singleton, hassign0 j, Fin.ext_iff]
    split_ifs with hj <;> simp [hj]
  have hcard0 : (clusterMemberFinset assign₀ 0).card = 12 := by rw [hset0]; decide
  have hc1_0 : c₁ 0 0 = 1 := by
    dsimp [c₁]
    rw [refinementCentroid_quantized_coord_eq_div assign₀ xℤ c₀ hmem0 0, hcard0, hset0]
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 13 ↦ j.1 ≠ 10), xℤ j 0) = 12 := by
      have heq : ∀ j ∈ Finset.univ.filter (fun j : Fin 13 ↦ j.1 ≠ 10), xℤ j 0 = 1 := fun j hj ↦ by
        rw [Finset.mem_filter] at hj; simp [xℤ, hj.2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun j : Fin 13 ↦ j.1 ≠ 10)).card = 12 := by decide
      rw [hcard]; rfl
    have hsumR :
        (∑ j ∈ Finset.univ.filter (fun j : Fin 13 ↦ j.1 ≠ 10), (xℤ j 0 : ℝ)) = 12 := by
      exact_mod_cast hsum
    rw [hsumR]; norm_num
  have hc1_1 : c₁ 1 0 = 100 := by
    dsimp [c₁]
    rw [refinementCentroid_quantized_coord_eq_div assign₀ xℤ c₀ hmem1 0, hset1]; simp [xℤ]
  have hc1_ne : c₁ ≠ c₀ := by
    intro heq
    have := congrFun (congrArg WithLp.ofLp (congrFun heq 0)) 0
    change c₁ 0 0 = c₀ 0 0 at this; rw [hc1_0, hc0_0] at this; norm_num at this
  have hassign1 : assign₁ = assign₀ := by
    funext j; rw [hassign0 j]
    exact nearest_two_fin13 (by rw [hc1_0]) (by rw [hc1_0]; norm_num) hc1_1 hx10 j
  have hc2_eq : c₂ = c₁ := by
    dsimp [c₂]; rw [hassign1]; ext i a
    have ha : a = 0 := Subsingleton.elim a 0; subst ha
    rcases fin_two_eq i with rfl | rfl
    · rw [refinementCentroid_quantized_coord_eq_div assign₀ xℤ c₁ hmem0 0,
        ← refinementCentroid_quantized_coord_eq_div assign₀ xℤ c₀ hmem0 0]
    · rw [refinementCentroid_quantized_coord_eq_div assign₀ xℤ c₁ hmem1 0,
        ← refinementCentroid_quantized_coord_eq_div assign₀ xℤ c₀ hmem1 0]
  have hopt : IsLocallyOptimalKMeansSolution (associationMatrixOfAssign assign₁) x c₁ :=
    isLocallyOptimalKMeansSolution_of_fixedPoint (isNearestAssignment_nearestClusterIndex x c₁)
      hc2_eq
  have hz_eq : zCl0 = fun j : Fin 13 ↦ if j.1 = 10 then 0 else 1 := by
    funext j; dsimp [zCl0]; rw [associationMatrixOfAssign_apply, hassign0 j]
    by_cases hj : j.1 = 10 <;> simp [hj]
  have hy_eq : yCl0 = fun j : Fin 13 ↦ if j.1 = 10 then ![0] else ![1] := by
    funext j; ext a; have ha : a = 0 := Subsingleton.elim a 0; subst ha
    dsimp [yCl0]; rw [hassign0 j]; by_cases hj : j.1 = 10 <;> simp [xℤ, hj]
  have havg : exactWeightedAverage yCl0 zCl0 0 = 1 := by
    rw [exactWeightedAverage_apply, hy_eq, hz_eq]
    have hsumZ : (∑ l : Fin 13, if l.1 = 10 then (0 : ℤ) else 1) = 12 := by decide
    have hsumR : (∑ l : Fin 13, if l.1 = 10 then (0 : ℝ) else 1) = 12 := by exact_mod_cast hsumZ
    have hnum : (∑ l : Fin 13, ((if l.1 = 10 then (![0] : Fin 1 → ℤ) else ![1]) 0 : ℝ)) = 12 := by
      simpa only [apply_ite (fun v : Fin 1 → ℤ ↦ (v 0 : ℝ)), Matrix.cons_val_zero,
        Int.cast_zero, Int.cast_one] using hsumR
    have hden : (∑ l : Fin 13, (Int.cast (if l.1 = 10 then (0 : ℤ) else 1) : ℝ)) = 12 := by
      exact_mod_cast hsumZ
    dsimp only; rw [hnum, hden]; norm_num
  have hfail : ∀ μ ≤ G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2,
      (alg1WeightedRun G P.target yCl0 zCl0 μ).qState ⟨10, by decide⟩ ≠
        exactWeightedAverage yCl0 zCl0 := by
    intro μ hμ
    have hμ_le : μ ≤ reachSpineSteps (10 - 2) := by
      have : reachSpineSteps (10 - 2) = 73814 := reachSpineSteps_eight_val; omega
    have hst := weighted_zState_final_unchanged_le_reachSpineSteps (L := 10) (by omega)
      yCl0 zCl0 (fun j hj ↦ by rw [hz_eq]; simp [hj])
      (by rw [hz_eq]; simp) (by rw [hz_eq]; simp)
      (fun j hj ↦ by rw [hy_eq]; simp [show j.1 ≠ 10 by omega]) hμ_le
    intro heq
    have heq0 := congrFun heq 0
    rw [QuantizedConsensusState.qState_apply, hst.1, havg] at heq0
    have hz10 : zCl0 ⟨10, by decide⟩ = 0 := by rw [hz_eq]; simp
    rw [hz10] at heq0; simp at heq0
  have hNotConv : ¬ WeightedConvergesWithinSteps G P.target yCl0 zCl0
      (G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2) := by
    intro hconv
    rw [weightedConvergesWithinSteps_iff] at hconv
    rcases hconv with ⟨_, S_t, hS, hconv⟩
    exact hfail (G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2) le_rfl
      (hconv _ hS ⟨10, by decide⟩).2
  have hGt : ∀ S_t : ℕ → ℕ,
      (∀ μ ≥ S_t 0, ∀ j : Fin 13,
        (alg1WeightedRun G P.target yCl0 zCl0 μ).qState j = exactWeightedAverage yCl0 zCl0) →
      1 * (G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2) <
        ∑ t ∈ Finset.range 1, (G.diam + S_t t) := by
    intro S_t hS
    have hlt : G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2 < S_t 0 := by
      by_contra hle
      have hS_le : S_t 0 ≤ G.diam + Fintype.card (Fin 13) * G.arcCount ^ 2 :=
        Nat.le_of_not_lt hle
      exact hfail _ le_rfl (hS _ hS_le ⟨10, by decide⟩)
    rw [Finset.sum_range_one, one_mul]; omega
  exact ⟨hSC, hL, by decide, by decide, hArc, hDiam, hNm, hc1_ne, hc2_eq, hopt,
    hmem0, hmem1, hfail, hNotConv, hGt⟩

/-- **Direct universal negation of Theorem 1's `n * m ^ 2` step bound**: even under all standing
assumptions (`G.IsStronglyConnected`,
`G.IsLoopless`, `2 < n`, `0 < d`) and literal componentwise Setup 1 (`HasComponentwiseLeadingMass`
at every step), `ConvergesWithinSteps G P.target y₀ (n * G.arcCount ^ 2)` does not hold universally.
-/
theorem not_thm1_nm_sq_bound :
    ¬ (∀ (n d : ℕ) (G : Digraph (Fin n)) (P : RoundRobinOrder G) (y₀ : Fin n → Fin d → ℤ),
        G.IsStronglyConnected → G.IsLoopless → 2 < n → 0 < d →
        (∀ μ, HasComponentwiseLeadingMass
          (alg1PostReceiveZ G (alg1Run G P.target y₀ μ))
          (alg1PostReceiveY G (alg1Run G P.target y₀ μ))) →
        ConvergesWithinSteps G P.target y₀ (n * G.arcCount ^ 2)) := by
  intro hall
  obtain ⟨hSC, hL, hn, _, _, hLead, hNotConv⟩ := thm1_nm_sq_bound_counterexample
  exact hNotConv (by
    simpa only [Fintype.card_fin] using
      hall 13 1 (resetSpineDigraph 10) (resetSpineOrder 10) (resetSpineInitY 10)
        hSC hL (by decide) (by decide) hLead)

private lemma poly_lt_three_pow (C p : ℕ) :
    ∃ L : ℕ, 4 ≤ L ∧ C * (4 * L + 6) ^ p ≤ 3 ^ (L - 1) - 1 := by
  let B := C * (10 * (p + 2)) ^ p
  let k := max 4 (B + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hBk : B < k := lt_of_lt_of_le (Nat.lt_succ_self B) (le_max_right _ _)
  let L := (p + 1) * k + 1
  have hL4 : 4 ≤ L := by
    have : 1 * 4 ≤ (p + 1) * k := Nat.mul_le_mul (Nat.succ_pos p) hk4
    omega
  have hLsub : L - 1 = (p + 1) * k := by omega
  have hlin : 4 * L + 6 ≤ 10 * (p + 2) * k := by
    have hk1 : 1 ≤ k := by omega
    have h1 : 4 * L + 6 = 4 * p * k + 4 * k + 10 := by dsimp [L]; ring
    have h2 : 10 * (p + 2) * k = 10 * p * k + 20 * k := by ring
    have h3 : 4 * p * k ≤ 10 * p * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_right p (by omega))
    omega
  have hpow1 : C * (4 * L + 6) ^ p ≤ B * k ^ p := by
    calc C * (4 * L + 6) ^ p
      _ ≤ C * (10 * (p + 2) * k) ^ p := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlin p)
      _ = C * ((10 * (p + 2)) ^ p * k ^ p) := by rw [Nat.mul_pow]
      _ = B * k ^ p := by dsimp [B]; ring
  have hk_lt_3k : k < 3 ^ k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) k)
  have hB_lt_3k : B < 3 ^ k := lt_trans hBk hk_lt_3k
  have hkp_le : k ^ p ≤ 3 ^ (p * k) := by
    calc k ^ p
      _ ≤ (3 ^ k) ^ p := Nat.pow_le_pow_left (le_of_lt hk_lt_3k) p
      _ = 3 ^ (k * p) := (Nat.pow_mul 3 k p).symm
      _ = 3 ^ (p * k) := by rw [Nat.mul_comm]
  have hlt : C * (4 * L + 6) ^ p < 3 ^ (L - 1) := by
    calc C * (4 * L + 6) ^ p
      _ ≤ B * k ^ p := hpow1
      _ ≤ B * 3 ^ (p * k) := Nat.mul_le_mul_left B hkp_le
      _ < 3 ^ k * 3 ^ (p * k) :=
        Nat.mul_lt_mul_of_pos_right hB_lt_3k (Nat.pow_pos (by omega))
      _ = 3 ^ (k + p * k) := (Nat.pow_add 3 k (p * k)).symm
      _ = 3 ^ (L - 1) := by rw [hLsub]; congr 1; ring
  exact ⟨L, hL4, Nat.le_sub_one_of_lt hlt⟩

/-- **Super-polynomial refutation of Problem P1's polynomial convergence-time claim**
(`Paper.tex` Section IV, Problem **P1**): for every polynomial bound `C * (n + m) ^ p` in the
network size `(n, m)`, there exists a strongly connected loopless digraph on `n > 2` nodes in
dimension `d = 1` (satisfying `HasComponentwiseLeadingMass` at every step) on which Algorithm 1
fails to converge within `C * (n + m) ^ p` steps. -/
theorem not_alg1_poly_step_bound (C p : ℕ) :
    ∃ (n d : ℕ) (G : Digraph (Fin n)) (P : RoundRobinOrder G) (y₀ : Fin n → Fin d → ℤ),
      G.IsStronglyConnected ∧ G.IsLoopless ∧ 2 < n ∧ 0 < d ∧
      (∀ μ, HasComponentwiseLeadingMass
        (alg1PostReceiveZ G (alg1Run G P.target y₀ μ))
        (alg1PostReceiveY G (alg1Run G P.target y₀ μ))) ∧
      ¬ ConvergesWithinSteps G P.target y₀ (C * (n + G.arcCount) ^ p) := by
  obtain ⟨L, hL, hbound⟩ := poly_lt_three_pow C p
  let G := resetSpineDigraph L
  let P := resetSpineOrder L
  let y₀ := resetSpineInitY L
  refine ⟨L + 3, 1, G, P, y₀, isStronglyConnected_resetSpineDigraph (by omega),
    isLoopless_resetSpineDigraph (by omega), by omega, by omega,
    fun μ ↦ (hasComponentwiseLeadingMass_iff_hasLexLeadingMass_of_subsingleton _ _).mpr
      (exists_hasLexLeadingMass _ _), ?_⟩
  intro hconv
  have hArc : G.arcCount = 3 * L + 3 := arcCount_resetSpineDigraph L
  have hsum : L + 3 + G.arcCount = 4 * L + 6 := by omega
  rw [hsum, convergesWithinSteps_iff] at hconv
  rcases hconv with ⟨S_t, hS, hconv⟩
  exact alg1_exponential_lower_bound L hL
    ((convergesWithinSteps_iff _ _ _ _).mpr ⟨S_t, hS.trans hbound, hconv⟩)

/-- **Direct universal negation of Theorem 2's `T * (D' + n * m ^ 2)` step bound**: even under
all standing assumptions (`G.IsStronglyConnected`,
`G.IsLoopless`, `2 < n`, `0 < d`, `0 < k < n`, `IsDiameterBound G D'`, and quantized initial
centroids `c₀`), the total step count `∑ t ∈ Finset.range T, (D' + S_t t)` with canonical outer
termination step `T = alg2FirstStopStep x c₀` and inner consensus step count
`S_t = alg2RoundConsensusSteps G P.target xℤ c₀` is not universally bounded above by
`T * (D' + n * m ^ 2)`. -/
theorem not_thm2_nm_sq_bound :
    ¬ (∀ (n d k D' : ℕ) [NeZero k] (G : Digraph (Fin n)) (P : RoundRobinOrder G)
        (xℤ : Fin n → Fin d → ℤ) (c₀ℤ : Fin k → Fin d → ℤ),
        G.IsStronglyConnected → G.IsLoopless → 2 < n → 0 < d → k < n →
        IsDiameterBound G D' →
        let x := fun j ↦ quantizedToEuclidean (xℤ j)
        let c₀ := fun i ↦ quantizedToEuclidean (c₀ℤ i)
        let T := alg2FirstStopStep x c₀
        let S_t := alg2RoundConsensusSteps G P.target xℤ c₀
        ∑ t ∈ Finset.range T, (D' + S_t t) ≤ T * (D' + n * G.arcCount ^ 2)) := by
  intro hall
  let G := resetSpineDigraph 10
  let P := resetSpineOrder 10
  let xℤ : Fin 13 → Fin 1 → ℤ := fun j ↦ if j.1 = 10 then ![100] else ![1]
  let c₀ℤ : Fin 2 → Fin 1 → ℤ := ![![0], ![100]]
  let x : Fin 13 → EuclideanSpace ℝ (Fin 1) := fun j ↦ quantizedToEuclidean (xℤ j)
  let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ quantizedToEuclidean (c₀ℤ i)
  obtain ⟨hSC, hL, _, _, _, _, _, hc1_ne, hc2_eq, _, hmem0, _, _, _, hGt⟩ :=
    thm2_kmeans_nm_sq_bound_counterexample
  have hNotStop0 : ¬ alg2StoppingCondition x c₀ 0 := by
    rw [alg2StoppingCondition_iff, alg2IterCentroids_succ_eq_refinementCentroid,
      alg2IterAssign_def, alg2IterCentroids_zero]
    exact hc1_ne
  have hStop1 : alg2StoppingCondition x c₀ 1 := by
    rw [alg2StoppingCondition_iff, alg2IterCentroids_succ_eq_refinementCentroid,
      alg2IterAssign_def, alg2IterCentroids_succ_eq_refinementCentroid, alg2IterAssign_def,
      alg2IterCentroids_zero]
    exact hc2_eq
  have hT1 : alg2FirstStopStep x c₀ = 1 := by
    have hle : alg2FirstStopStep x c₀ ≤ 1 := alg2FirstStopStep_le_of_alg2StoppingCondition hStop1
    have hne0 : alg2FirstStopStep x c₀ ≠ 0 := fun h0 ↦
      hNotStop0 (h0 ▸ alg2StoppingCondition_alg2FirstStopStep x c₀)
    omega
  have hSpec0 : ∀ μ ≥ alg2RoundConsensusSteps G P.target xℤ c₀ 0, ∀ j : Fin 13,
      (alg1WeightedRun G P.target
        (fun j ↦ if nearestClusterIndex x c₀ j = 0 then xℤ j else 0)
        (associationMatrixOfAssign (nearestClusterIndex x c₀) 0) μ).qState j =
        exactWeightedAverage
          (fun j ↦ if nearestClusterIndex x c₀ j = 0 then xℤ j else 0)
          (associationMatrixOfAssign (nearestClusterIndex x c₀) 0) := by
    intro μ hμ j
    have hspec := (alg2RoundConsensusSteps_spec hSC P xℤ c₀ 0 hμ 0
      (by simpa [alg2IterAssign_def, alg2IterCentroids_zero] using hmem0) j).2
    have hy : clusterInitialY (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ 0) xℤ 0 =
        fun j ↦ if nearestClusterIndex x c₀ j = 0 then xℤ j else 0 := by
      ext i a; simp [alg2IterAssign_def, alg2IterCentroids_zero, x]
    have hz : clusterInitialZ (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ 0) 0 =
        associationMatrixOfAssign (nearestClusterIndex x c₀) 0 := by
      ext i; simp [alg2IterAssign_def, alg2IterCentroids_zero, x]
    rw [alg2aClusterRun_def, hy, hz] at hspec
    exact hspec
  have hLt := hGt (alg2RoundConsensusSteps G P.target xℤ c₀) hSpec0
  have hLe := hall 13 1 2 G.diam G P xℤ c₀ℤ hSC hL (by decide) (by decide) (by decide)
    ((isDiameterBound_iff G G.diam).mpr le_rfl)
  dsimp only at hLe
  rw [hT1] at hLe
  have hLt' : 1 * (G.diam + 13 * G.arcCount ^ 2) <
      ∑ t ∈ Finset.range 1, (G.diam + alg2RoundConsensusSteps G P.target xℤ c₀ t) := by
    simpa only [Fintype.card_fin] using hLt
  exact not_le_of_gt hLt' hLe

end ExponentialLowerBoundAndCounterexamples

end Papers.arxiv_2207_08232

