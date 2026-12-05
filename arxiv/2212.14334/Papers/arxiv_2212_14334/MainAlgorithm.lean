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

public import Papers.arxiv_2212_14334.CVWAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Factor Approximation Algorithms for `Q_w^λ`

This module formalizes Lemma `lem:apxr` (`main.tex:495-502`, proof `main.tex:731-759`),
Lemma `lem:gt` (`main.tex:557-572`), and Theorem `thm:main-result` (`main.tex:165-168`, proof
`main.tex:577-592`) of Jakub Łącki, Vahab Mirrokni, and Christian Sohler, *Constant Approximation
for Normalized Modularity and Associations Clustering* (`arXiv:2212.14334`).

## Main definitions

- `partialAlgFromCVWAPM`: randomized reduction from `Q_w^0` to a CVWAP solver (`lem:apxr`).
- `bestOfTwo`, `liftZeroToPosLambdaM`: constructive lifting from `λ = 0` to `λ ≥ 0` (`lem:gt`).
- `mainClusterAlgGeneralM`: `O(|V| + |E| log |V|)` randomized algorithm for arbitrary positive
  vertex weights (`thm:main-result`).
- `mainClusterAlgPolyIntM`: linear-time `O(|V| + |E|)` randomized algorithm for polynomially
  bounded positive integer vertex weights (`thm:main-result`).

## Main results

- `approx_from_cvwap_alg`: Lemma `lem:apxr`, reducing `Q_w^0` to an `α`-approximate CVWAP
  algorithm with expected approximation ratio `α / 84`.
- `approx_pos_lambda_of_zero` and `expected_approx_pos_lambda_of_zero`: Lemma `lem:gt`,
  lifting an `α`-approximation for `Q_w^0` to an `α / (1 + α)`-approximation for `Q_w^λ` (`λ ≥ 0`).
- `main_approx_zero_general`, `main_approx_general`: Theorem `thm:main-result` for general
  positive weights (`1/168` at `λ = 0`, `1/169` for all `λ ∈ [0, 1]`, time `O(|V| + |E| log |V|)`).
- `main_approx_zero_polyInt`, `main_approx_polyInt`: Theorem `thm:main-result` for positive
  integer weights bounded by `C * |V|^d` (`1/168` at `λ = 0`, `1/169` for all `λ ∈ [0, 1]`,
  linear time `O(|V| + |E|)`).
-/

public section

namespace Papers.arxiv_2212_14334

open Finset SimpleGraph Cslib.Algorithms.Lean

section ReductionFromCVWAP

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Extract the underlying `IsBipartiteSplit` from `IsOrientedBipartite`. -/
private lemma isOrientedBipartite_split {H : SimpleGraph V} {w : V → ℝ} {S T : Finset V}
    (hor : IsOrientedBipartite H w S T) : IsBipartiteSplit H S T :=
  ((isOrientedBipartite_iff H w S T).mp hor).1

/-- Helper bounding `Q_w^0(Opt_H) / 21 ≤ cvwapOptValue H w S T` on an oriented bipartite graph `H`
via Lemma `lem:stars` and `exists_validCVWAP_of_starClustering` (`main.tex:755-757`). -/
theorem optQuality_div_21_le_cvwapOptValue {H : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V} (hor : IsOrientedBipartite H w S T) :
    optQuality H w 0 / 21 ≤ cvwapOptValue H w S T := by
  obtain ⟨P, hS, hwt, hadj, h7⟩ := exists_star_partialClustering hw hor
  obtain ⟨M, hM_valid, h3⟩ :=
    exists_validCVWAP_of_starClustering hw (isOrientedBipartite_split hor) hS hwt hadj
  have hM_opt := cvwapValue_le_opt hM_valid
  linarith

/-- Randomized reduction of Lemma `lem:apxr` (`main.tex:495-502`, proof `main.tex:731-759`):
given a CVWAP solver `cvwapAlg` for bipartite subgraphs of `G`, sample an oriented bipartite
subgraph `H = ((S, T), E_H, w)` via `bipartiteRandomAlgM`, run `cvwapAlg`, and return the
induced star partial clustering (using `PartialClustering.empty V` if `cvwapAlg` returns an
invalid edge set). -/
noncomputable def partialAlgFromCVWAPM (G : SimpleGraph V) (w : V → ℝ)
    (cvwapAlg : (H : SimpleGraph V) → (S T : Finset V) → TimeM ℕ (Finset (V × V)))
    (cb : (V → Bool) × Bool) : TimeM ℕ (PartialClustering V) := by
  classical
  let outRes := bipartiteRandomAlgM G w cb
  let out := outRes.ret
  let MRes := cvwapAlg out.graph out.S out.T
  let res : PartialClustering V :=
    if h : IsValidCVWAP out.graph w out.S out.T MRes.ret then
      have hor : IsOrientedBipartite out.graph w out.S out.T := by
        have hret : out = orientedBipartiteOfColoring G w cb.1 cb.2 :=
          ret_bipartiteRandomAlgM G w cb
        rw [hret]
        exact orientedBipartiteOfColoring_isOriented G w cb.1 cb.2
      starClusteringOfCVWAP (isOrientedBipartite_split hor) h
    else
      PartialClustering.empty V
  exact ⟨res, outRes.time + MRes.time + (Fintype.card V + edgeCard G)⟩

/-- Lemma `lem:apxr` (`main.tex:495-502`, proof `main.tex:731-759`):
an `α`-approximate algorithm for CVWAP yields a randomized algorithm finding a partial clustering
`P` of `G` with `E[Q_w^0(P)] ≥ (α / 84) * Q_w^0(Opt_G)` and total time equal to the CVWAP call
plus `2(|V| + |E|) + 1`. -/
theorem approx_from_cvwap_alg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {alpha : ℝ} (halpha : 0 ≤ alpha)
    (cvwapAlg : (H : SimpleGraph V) → (S T : Finset V) → TimeM ℕ (Finset (V × V)))
    (hvalid : ∀ (H : SimpleGraph V) (S T : Finset V),
      IsOrientedBipartite H w S T → IsValidCVWAP H w S T (cvwapAlg H S T).ret)
    (happrox : ∀ (H : SimpleGraph V) (S T : Finset V),
      IsOrientedBipartite H w S T →
        alpha * cvwapOptValue H w S T ≤ cvwapValue w (cvwapAlg H S T).ret) :
    (alpha / 84) * optQuality G w 0 ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ partialClusteringQuality G w (partialAlgFromCVWAPM G w cvwapAlg cb).ret) ∧
    (∀ cb : (V → Bool) × Bool,
      let out := (bipartiteRandomAlgM G w cb).ret
      (partialAlgFromCVWAPM G w cvwapAlg cb).time =
        (cvwapAlg out.graph out.S out.T).time + 2 * Fintype.card V + 2 * edgeCard G + 1) := by
  classical
  have hbip := bipartiteRandom_guarantees G hw
  refine ⟨?_, fun cb ↦ ?_⟩
  · let μ := Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool)
    have hpoint : ∀ cb : (V → Bool) × Bool,
        (alpha / 21) * optQuality (bipartiteRandomAlgM G w cb).ret.graph w 0 ≤
          partialClusteringQuality G w (partialAlgFromCVWAPM G w cvwapAlg cb).ret := by
      intro cb
      let out := (bipartiteRandomAlgM G w cb).ret
      have hleG : out.graph ≤ G := hbip.1 cb
      have hor : IsOrientedBipartite out.graph w out.S out.T := hbip.2.1 cb
      have hsplit : IsBipartiteSplit out.graph out.S out.T := isOrientedBipartite_split hor
      have hMv : IsValidCVWAP out.graph w out.S out.T (cvwapAlg out.graph out.S out.T).ret :=
        hvalid out.graph out.S out.T hor
      have hMa := happrox out.graph out.S out.T hor
      have hret : (partialAlgFromCVWAPM G w cvwapAlg cb).ret =
          starClusteringOfCVWAP hsplit hMv := by
        unfold partialAlgFromCVWAPM
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd hMv h
      rw [hret]
      have h1 : optQuality out.graph w 0 / 21 ≤ cvwapOptValue out.graph w out.S out.T :=
        optQuality_div_21_le_cvwapOptValue hw hor
      have h2 : cvwapValue w (cvwapAlg out.graph out.S out.T).ret ≤
          partialClusteringQuality out.graph w (starClusteringOfCVWAP hsplit hMv) :=
        (cvwapValue_compare_starClustering hw hsplit hMv).1
      have h3 : partialClusteringQuality out.graph w (starClusteringOfCVWAP hsplit hMv) ≤
          partialClusteringQuality G w (starClusteringOfCVWAP hsplit hMv) :=
        partialClusteringQuality_mono_graph hleG hw _
      have h4 : (alpha / 21) * optQuality out.graph w 0 ≤
          alpha * cvwapOptValue out.graph w out.S out.T := by
        have hmul := mul_le_mul_of_nonneg_left h1 halpha
        linarith
      linarith
    have hexp_mono := pmfExpect_mono μ hpoint
    rw [pmfExpect_const_mul] at hexp_mono
    have h4 : (alpha / 84) * optQuality G w 0 ≤
        (alpha / 21) *
          pmfExpect μ (fun cb ↦ optQuality (bipartiteRandomAlgM G w cb).ret.graph w 0) := by
      have hmul := mul_le_mul_of_nonneg_left hbip.2.2.1 (show 0 ≤ alpha / 21 by positivity)
      linarith
    exact h4.trans hexp_mono
  · unfold partialAlgFromCVWAPM
    dsimp only
    rw [time_bipartiteRandomAlgM]
    omega

end ReductionFromCVWAP

section PositiveLambdaReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Constructive choice for Lemma `lem:gt` (`main.tex:557-572`): compare a clustering `𝒞₀` with
the all-singletons clustering under `Q_w^λ` and return the higher-quality one. -/
noncomputable def bestOfTwo (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞₀ : Clustering V) : Clustering V := by
  classical
  exact if clusteringQuality G w lam (singletonClustering V) ≤ clusteringQuality G w lam 𝒞₀
    then 𝒞₀
    else singletonClustering V

/-- `bestOfTwo` achieves at least the quality of `𝒞₀`. -/
lemma clusteringQuality_le_bestOfTwo (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞₀ : Clustering V) :
    clusteringQuality G w lam 𝒞₀ ≤ clusteringQuality G w lam (bestOfTwo G w lam 𝒞₀) := by
  classical
  unfold bestOfTwo
  split_ifs with h
  · exact le_rfl
  · linarith

/-- `bestOfTwo` achieves at least the quality `λ * |V|` of `singletonClustering V`. -/
lemma clusteringQuality_singleton_le_bestOfTwo (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞₀ : Clustering V) :
    clusteringQuality G w lam (singletonClustering V) ≤
      clusteringQuality G w lam (bestOfTwo G w lam 𝒞₀) := by
  classical
  unfold bestOfTwo
  split_ifs with h
  · exact h
  · exact le_rfl

/-- `TimeM ℕ`-instrumented linear-time lifting from `λ = 0` to `λ ≥ 0` (Lemma `lem:gt`). -/
noncomputable def liftZeroToPosLambdaM (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (𝒞₀ : Clustering V) : TimeM ℕ (Clustering V) := do
  TimeM.tick (Fintype.card V + edgeCard G)
  pure (bestOfTwo G w lam 𝒞₀)

/-- Return value of `liftZeroToPosLambdaM`. -/
lemma ret_liftZeroToPosLambdaM (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) (𝒞₀ : Clustering V) :
    (liftZeroToPosLambdaM G w lam 𝒞₀).ret = bestOfTwo G w lam 𝒞₀ := by
  simp [liftZeroToPosLambdaM]

/-- Running time of `liftZeroToPosLambdaM` is `|V| + |E|`. -/
lemma time_liftZeroToPosLambdaM (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ) (𝒞₀ : Clustering V) :
    (liftZeroToPosLambdaM G w lam 𝒞₀).time = Fintype.card V + edgeCard G := by
  simp [liftZeroToPosLambdaM]

/-- Lemma `lem:gt` (deterministic form, `main.tex:557-572`): for `λ ≥ 0` (in particular `λ > 0`),
if `𝒞₀` is `α`-approximate for `Q_w^0`, then `bestOfTwo G w lam 𝒞₀` is `α / (1 + α)`-approximate
for `Q_w^λ`. -/
theorem approx_pos_lambda_of_zero (G : SimpleGraph V) {w : V → ℝ}
    {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 0 ≤ alpha) {𝒞₀ : Clustering V}
    (happrox : IsApproxClustering (clusteringQuality G w 0) alpha 𝒞₀) :
    IsApproxClustering (clusteringQuality G w lam) (alpha / (1 + alpha))
      (bestOfTwo G w lam 𝒞₀) := by
  have h1a : 0 < 1 + alpha := by linarith
  have hratio_nonneg : 0 ≤ alpha / (1 + alpha) := div_nonneg halpha h1a.le
  rw [isApproxClustering_iff_le_optQuality G w lam hratio_nonneg]
  obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w lam
  rw [← hopt]
  have hdecomp : clusteringQuality G w lam 𝒞opt =
      lam * (𝒞opt.parts.card : ℝ) + clusteringQuality G w 0 𝒞opt :=
    clusteringQuality_eq_mul_card_add_zero G w lam 𝒞opt
  by_cases hcase : alpha / (1 + alpha) * clusteringQuality G w lam 𝒞opt ≤
      lam * (𝒞opt.parts.card : ℝ)
  · have hk_le : (𝒞opt.parts.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by simpa [Finset.card_univ] using 𝒞opt.card_parts_le_card)
    have hsing : lam * (𝒞opt.parts.card : ℝ) ≤
        clusteringQuality G w lam (singletonClustering V) := by
      rw [clusteringQuality_singletonClustering]
      exact mul_le_mul_of_nonneg_left hk_le hlam
    exact (hcase.trans hsing).trans (clusteringQuality_singleton_le_bestOfTwo G w lam 𝒞₀)
  · push Not at hcase
    have hQ0_ge : (1 / (1 + alpha)) * clusteringQuality G w lam 𝒞opt ≤
        clusteringQuality G w 0 𝒞opt := by
      have h1 : 1 - alpha / (1 + alpha) = 1 / (1 + alpha) := by field_simp [h1a.ne']; ring
      rw [← h1, sub_mul, one_mul]
      linarith
    have hC0_ge : (alpha / (1 + alpha)) * clusteringQuality G w lam 𝒞opt ≤
        clusteringQuality G w 0 𝒞₀ := by
      have h1 := mul_le_mul_of_nonneg_left hQ0_ge halpha
      have h2 : alpha * optQuality G w 0 ≤ clusteringQuality G w 0 𝒞₀ :=
        (isApproxClustering_iff_le_optQuality G w 0 halpha 𝒞₀).mp happrox
      have hopt0 : clusteringQuality G w 0 𝒞opt ≤ optQuality G w 0 :=
        clusteringQuality_le_optQuality G w 0 𝒞opt
      have h3 : alpha * clusteringQuality G w 0 𝒞opt ≤ alpha * optQuality G w 0 :=
        mul_le_mul_of_nonneg_left hopt0 halpha
      have heq : alpha * (1 / (1 + alpha) * clusteringQuality G w lam 𝒞opt) =
          alpha / (1 + alpha) * clusteringQuality G w lam 𝒞opt := by ring
      linarith
    have hC0_lam : clusteringQuality G w 0 𝒞₀ ≤ clusteringQuality G w lam 𝒞₀ := by
      conv_rhs => rw [clusteringQuality_eq_mul_card_add_zero]
      have : 0 ≤ lam * (𝒞₀.parts.card : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
      linarith
    exact (hC0_ge.trans hC0_lam).trans (clusteringQuality_le_bestOfTwo G w lam 𝒞₀)

/-- Lemma `lem:gt` (expected-value randomized form, `main.tex:557-572`, `main.tex:590-591`):
for `λ ≥ 0`, if a randomized algorithm `alg₀` achieves expected `α`-approximation for `Q_w^0`,
then applying `bestOfTwo G w lam` pointwise achieves expected `α / (1 + α)`-approximation for
`Q_w^λ`. -/
theorem expected_approx_pos_lambda_of_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (G : SimpleGraph V) {w : V → ℝ}
    {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 0 ≤ alpha) (alg₀ : Ω → Clustering V)
    (happrox : alpha * optQuality G w 0 ≤
      pmfExpect μ (fun ω ↦ clusteringQuality G w 0 (alg₀ ω))) :
    (alpha / (1 + alpha)) * optQuality G w lam ≤
      pmfExpect μ (fun ω ↦ clusteringQuality G w lam (bestOfTwo G w lam (alg₀ ω))) := by
  have h1a : 0 < 1 + alpha := by linarith
  obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w lam
  rw [← hopt]
  have hdecomp : clusteringQuality G w lam 𝒞opt =
      lam * (𝒞opt.parts.card : ℝ) + clusteringQuality G w 0 𝒞opt :=
    clusteringQuality_eq_mul_card_add_zero G w lam 𝒞opt
  by_cases hcase : alpha / (1 + alpha) * clusteringQuality G w lam 𝒞opt ≤
      lam * (𝒞opt.parts.card : ℝ)
  · have hk_le : (𝒞opt.parts.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by simpa [Finset.card_univ] using 𝒞opt.card_parts_le_card)
    have hsing : lam * (𝒞opt.parts.card : ℝ) ≤
        clusteringQuality G w lam (singletonClustering V) := by
      rw [clusteringQuality_singletonClustering]
      exact mul_le_mul_of_nonneg_left hk_le hlam
    calc
      (alpha / (1 + alpha)) * clusteringQuality G w lam 𝒞opt
          ≤ clusteringQuality G w lam (singletonClustering V) := hcase.trans hsing
      _ = pmfExpect μ (fun _ ↦ clusteringQuality G w lam (singletonClustering V)) :=
            (pmfExpect_const μ _).symm
      _ ≤ pmfExpect μ (fun ω ↦ clusteringQuality G w lam (bestOfTwo G w lam (alg₀ ω))) :=
            pmfExpect_mono μ fun ω ↦ clusteringQuality_singleton_le_bestOfTwo G w lam (alg₀ ω)
  · push Not at hcase
    have hQ0_ge : (1 / (1 + alpha)) * clusteringQuality G w lam 𝒞opt ≤
        clusteringQuality G w 0 𝒞opt := by
      have h1 : 1 - alpha / (1 + alpha) = 1 / (1 + alpha) := by field_simp [h1a.ne']; ring
      rw [← h1, sub_mul, one_mul]
      linarith
    have hopt0 : clusteringQuality G w 0 𝒞opt ≤ optQuality G w 0 :=
      clusteringQuality_le_optQuality G w 0 𝒞opt
    have hexp0 : (alpha / (1 + alpha)) * clusteringQuality G w lam 𝒞opt ≤
        pmfExpect μ (fun ω ↦ clusteringQuality G w 0 (alg₀ ω)) := by
      have h1 := mul_le_mul_of_nonneg_left (hQ0_ge.trans hopt0) halpha
      have heq : alpha * (1 / (1 + alpha) * clusteringQuality G w lam 𝒞opt) =
          alpha / (1 + alpha) * clusteringQuality G w lam 𝒞opt := by ring
      linarith
    have hexp_lam : pmfExpect μ (fun ω ↦ clusteringQuality G w 0 (alg₀ ω)) ≤
        pmfExpect μ (fun ω ↦ clusteringQuality G w lam (bestOfTwo G w lam (alg₀ ω))) := by
      refine pmfExpect_mono μ fun ω ↦ ?_
      have h0 : clusteringQuality G w 0 (alg₀ ω) ≤ clusteringQuality G w lam (alg₀ ω) := by
        conv_rhs => rw [clusteringQuality_eq_mul_card_add_zero]
        have : 0 ≤ lam * ((alg₀ ω).parts.card : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
        linarith
      exact h0.trans (clusteringQuality_le_bestOfTwo G w lam (alg₀ ω))
    exact hexp0.trans hexp_lam

end PositiveLambdaReduction

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full randomized `1/168`-approximate `Q_w^0` algorithm for general positive weights `w`,
using `bipartiteRandomAlgM` + `greedyCVWAPMergeSortM` (`O(|V| + |E| log |V|)` time). -/
noncomputable def mainZeroAlgGeneralM (G : SimpleGraph V) (w : V → ℝ)
    (cb : (V → Bool) × Bool) : TimeM ℕ (Clustering V) := do
  let P ← partialAlgFromCVWAPM G w (fun H S T ↦ greedyCVWAPMergeSortM H w S T) cb
  TimeM.tick (Fintype.card V)
  pure P.extendToClustering

/-- Full randomized `1/169`-approximate `Q_w^λ` algorithm for general positive weights `w` and
`λ ≥ 0` (`O(|V| + |E| log |V|)` time, Theorem `thm:main-result`). -/
noncomputable def mainClusterAlgGeneralM (G : SimpleGraph V) (w : V → ℝ) (lam : ℝ)
    (cb : (V → Bool) × Bool) : TimeM ℕ (Clustering V) := do
  let 𝒞₀ ← mainZeroAlgGeneralM G w cb
  liftZeroToPosLambdaM G w lam 𝒞₀

/-- Full randomized `1/168`-approximate `Q_w^0` algorithm for polynomially bounded integer
weights `wNat : V → ℕ`, using `bipartiteRandomAlgM` + `greedyCVWAPRadixSortM` (linear time). -/
noncomputable def mainZeroAlgPolyIntM (G : SimpleGraph V) (wNat : V → ℕ) (digits : ℕ)
    (cb : (V → Bool) × Bool) : TimeM ℕ (Clustering V) := do
  let P ← partialAlgFromCVWAPM G (fun v ↦ (wNat v : ℝ))
    (fun H S T ↦ greedyCVWAPRadixSortM H wNat S T digits) cb
  TimeM.tick (Fintype.card V)
  pure P.extendToClustering

/-- Full randomized `1/169`-approximate `Q_w^λ` algorithm for polynomially bounded integer
weights `wNat : V → ℕ` and `λ ≥ 0` (linear time, Theorem `thm:main-result`). -/
noncomputable def mainClusterAlgPolyIntM (G : SimpleGraph V) (wNat : V → ℕ) (digits : ℕ)
    (lam : ℝ) (cb : (V → Bool) × Bool) : TimeM ℕ (Clustering V) := do
  let 𝒞₀ ← mainZeroAlgPolyIntM G wNat digits cb
  liftZeroToPosLambdaM G (fun v ↦ (wNat v : ℝ)) lam 𝒞₀

omit [DecidableEq V] in
/-- Subgraph edge count bound: `H ≤ G → edgeCard H ≤ edgeCard G`. -/
lemma edgeCard_mono {H G : SimpleGraph V} (hle : H ≤ G) : edgeCard H ≤ edgeCard G := by
  classical
  rw [edgeCard_eq_card_edgeFinset, edgeCard_eq_card_edgeFinset]
  apply Finset.card_le_card
  intro e he
  rw [mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono hle he

/-- Theorem `thm:main-result` at `λ = 0` for general positive weights (`main.tex:588`):
expected `1/168`-approximation in `O(|V| + |E| log |V|)` time. -/
theorem main_approx_zero_general (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    ((1 : ℝ) / 168) * optQuality G w 0 ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w 0 (mainZeroAlgGeneralM G w cb).ret) ∧
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w 0 (mainZeroAlgGeneralM G w cb).ret) ≤
      optQuality G w 0 ∧
    (∀ cb : (V → Bool) × Bool,
      (mainZeroAlgGeneralM G w cb).time ≤
        2 * edgeCard G * Nat.clog 2 (Fintype.card V) +
          3 * edgeCard G + 3 * Fintype.card V + 1) := by
  have hapx := approx_from_cvwap_alg G hw (alpha := (1 : ℝ) / 2) (by norm_num)
    (fun H S T ↦ greedyCVWAPMergeSortM H w S T)
    (fun H S T hor ↦ (greedyCVWAPMergeSortM_correct hw (isOrientedBipartite_split hor)).1)
    (fun H S T hor ↦ by
      have h := (greedyCVWAPMergeSortM_correct hw (isOrientedBipartite_split hor)).2.1
      linarith)
  have hret : ∀ cb, clusteringQuality G w 0 (mainZeroAlgGeneralM G w cb).ret =
      partialClusteringQuality G w
        (partialAlgFromCVWAPM G w (fun H S T ↦ greedyCVWAPMergeSortM H w S T) cb).ret := by
    intro cb
    simp only [mainZeroAlgGeneralM, TimeM.ret_bind, TimeM.ret_pure]
    exact PartialClustering.quality_extendToClustering_eq G w _
  refine ⟨?_, ?_, fun cb ↦ ?_⟩
  · simp_rw [hret]
    have hconst : (1 : ℝ) / 168 = ((1 : ℝ) / 2) / 84 := by norm_num
    rw [hconst]
    exact hapx.1
  · calc
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
          (fun cb ↦ clusteringQuality G w 0 (mainZeroAlgGeneralM G w cb).ret)
          ≤ pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
              (fun _ ↦ optQuality G w 0) :=
            pmfExpect_mono _ fun cb ↦ clusteringQuality_le_optQuality G w 0 _
      _ = optQuality G w 0 := pmfExpect_const _ _
  · simp only [mainZeroAlgGeneralM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have ht1 := hapx.2 cb
    have hbip := bipartiteRandom_guarantees G hw
    have hor := hbip.2.1 cb
    have hle := hbip.1 cb
    have ht2 := (greedyCVWAPMergeSortM_correct hw (isOrientedBipartite_split hor)).2.2
    have hm : edgeCard (bipartiteRandomAlgM G w cb).ret.graph ≤ edgeCard G := edgeCard_mono hle
    have hmul : 2 * edgeCard (bipartiteRandomAlgM G w cb).ret.graph * Nat.clog 2 (Fintype.card V) ≤
        2 * edgeCard G * Nat.clog 2 (Fintype.card V) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)
    omega

/-- Theorem `thm:main-result` (`main.tex:165-168`, `main.tex:577-592`) for general positive vertex
weights `w` and any `λ ∈ [0, 1]` (in fact any `λ ≥ 0`):
`1/169 * Q_w^λ(Opt_G^λ) ≤ E[Q_w^λ(𝒞)] ≤ Q_w^λ(Opt_G^λ)`, running in `O(|V| + |E| log |V|)`
time. -/
theorem main_approx_general (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((1 : ℝ) / 169) * optQuality G w lam ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w lam (mainClusterAlgGeneralM G w lam cb).ret) ∧
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w lam (mainClusterAlgGeneralM G w lam cb).ret) ≤
      optQuality G w lam ∧
    (∀ cb : (V → Bool) × Bool,
      (mainClusterAlgGeneralM G w lam cb).time ≤
        2 * edgeCard G * Nat.clog 2 (Fintype.card V) +
          4 * edgeCard G + 4 * Fintype.card V + 1) := by
  have h0 := main_approx_zero_general G hw
  have hret : ∀ cb, (mainClusterAlgGeneralM G w lam cb).ret =
      bestOfTwo G w lam (mainZeroAlgGeneralM G w cb).ret := by
    intro cb
    simp [mainClusterAlgGeneralM, ret_liftZeroToPosLambdaM]
  refine ⟨?_, ?_, fun cb ↦ ?_⟩
  · simp_rw [hret]
    have hratio : ((1 : ℝ) / 168) / (1 + (1 : ℝ) / 168) = (1 : ℝ) / 169 := by norm_num
    rw [← hratio]
    exact expected_approx_pos_lambda_of_zero _ G hlam (by norm_num)
      (fun cb ↦ (mainZeroAlgGeneralM G w cb).ret) h0.1
  · calc
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
          (fun cb ↦ clusteringQuality G w lam (mainClusterAlgGeneralM G w lam cb).ret)
          ≤ pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
              (fun _ ↦ optQuality G w lam) :=
            pmfExpect_mono _ fun cb ↦ clusteringQuality_le_optQuality G w lam _
      _ = optQuality G w lam := pmfExpect_const _ _
  · simp only [mainClusterAlgGeneralM, TimeM.time_bind, time_liftZeroToPosLambdaM]
    have ht0 := h0.2.2 cb
    omega

/-- Theorem `thm:main-result` at `λ = 0` for polynomially bounded integer vertex weights
`1 ≤ wNat v ≤ C * |V|^d` (`main.tex:167`, `main.tex:585-588`):
expected `1/168`-approximation in linear time `O(|V| + |E|)` (with constant depending only on
`C` and `d`). -/
theorem main_approx_zero_polyInt (G : SimpleGraph V) {wNat : V → ℕ}
    (hw_pos : ∀ v, 1 ≤ wNat v) {C d : ℕ} (hw_bound : ∀ v, wNat v ≤ C * (Fintype.card V) ^ d) :
    let digits := d + Nat.clog 2 (2 * C + 1) + 1
    let w : V → ℝ := fun v ↦ (wNat v : ℝ)
    ((1 : ℝ) / 168) * optQuality G w 0 ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w 0 (mainZeroAlgPolyIntM G wNat digits cb).ret) ∧
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w 0 (mainZeroAlgPolyIntM G wNat digits cb).ret) ≤
      optQuality G w 0 ∧
    (∀ cb : (V → Bool) × Bool,
      (mainZeroAlgPolyIntM G wNat digits cb).time ≤
        (digits + 3) * edgeCard G + (digits + 3) * max 2 (Fintype.card V) + 1) := by
  intro digits w
  have hwR : ∀ v, 0 < w v := fun v ↦
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw_pos v))
  have hapx := approx_from_cvwap_alg G hwR (alpha := (1 : ℝ) / 2) (by norm_num)
    (fun H S T ↦ greedyCVWAPRadixSortM H wNat S T digits)
    (fun H S T hor ↦
      (greedyCVWAPRadixSortM_correct hw_pos hw_bound (isOrientedBipartite_split hor)).1)
    (fun H S T hor ↦ by
      have h :=
        (greedyCVWAPRadixSortM_correct hw_pos hw_bound (isOrientedBipartite_split hor)).2.1
      linarith)
  have hret : ∀ cb, clusteringQuality G w 0 (mainZeroAlgPolyIntM G wNat digits cb).ret =
      partialClusteringQuality G w (partialAlgFromCVWAPM G w
        (fun H S T ↦ greedyCVWAPRadixSortM H wNat S T digits) cb).ret := by
    intro cb
    simp only [mainZeroAlgPolyIntM, TimeM.ret_bind, TimeM.ret_pure]
    exact PartialClustering.quality_extendToClustering_eq G w _
  refine ⟨?_, ?_, fun cb ↦ ?_⟩
  · simp_rw [hret]
    have hconst : (1 : ℝ) / 168 = ((1 : ℝ) / 2) / 84 := by norm_num
    rw [hconst]
    exact hapx.1
  · calc
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
          (fun cb ↦ clusteringQuality G w 0 (mainZeroAlgPolyIntM G wNat digits cb).ret)
          ≤ pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
              (fun _ ↦ optQuality G w 0) :=
            pmfExpect_mono _ fun cb ↦ clusteringQuality_le_optQuality G w 0 _
      _ = optQuality G w 0 := pmfExpect_const _ _
  · simp only [mainZeroAlgPolyIntM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have ht1 : (partialAlgFromCVWAPM G (fun v ↦ (wNat v : ℝ))
          (fun H S T ↦ greedyCVWAPRadixSortM H wNat S T digits) cb).time =
        (greedyCVWAPRadixSortM (bipartiteRandomAlgM G w cb).ret.graph wNat
          (bipartiteRandomAlgM G w cb).ret.S (bipartiteRandomAlgM G w cb).ret.T digits).time +
          2 * Fintype.card V + 2 * edgeCard G + 1 := hapx.2 cb
    have hbip := bipartiteRandom_guarantees G hwR
    have hor := hbip.2.1 cb
    have hle := hbip.1 cb
    have ht2 : (greedyCVWAPRadixSortM (bipartiteRandomAlgM G w cb).ret.graph wNat
          (bipartiteRandomAlgM G w cb).ret.S (bipartiteRandomAlgM G w cb).ret.T digits).time =
        digits * (edgeCard (bipartiteRandomAlgM G w cb).ret.graph + max 2 (Fintype.card V)) +
          edgeCard (bipartiteRandomAlgM G w cb).ret.graph :=
      (greedyCVWAPRadixSortM_correct hw_pos hw_bound (isOrientedBipartite_split hor)).2.2
    have hm : edgeCard (bipartiteRandomAlgM G w cb).ret.graph ≤ edgeCard G := edgeCard_mono hle
    have hB_ge : Fintype.card V ≤ max 2 (Fintype.card V) := le_max_right 2 _
    have hmul : digits * edgeCard (bipartiteRandomAlgM G w cb).ret.graph ≤ digits * edgeCard G :=
      Nat.mul_le_mul_left digits hm
    have hmul2 :
        digits * (edgeCard (bipartiteRandomAlgM G w cb).ret.graph + max 2 (Fintype.card V)) =
        digits * edgeCard (bipartiteRandomAlgM G w cb).ret.graph +
          digits * max 2 (Fintype.card V) :=
      Nat.mul_add _ _ _
    have hmul3 : (digits + 3) * edgeCard G = digits * edgeCard G + 3 * edgeCard G :=
      Nat.add_mul _ _ _
    have hmul4 : (digits + 3) * max 2 (Fintype.card V) =
        digits * max 2 (Fintype.card V) + 3 * max 2 (Fintype.card V) :=
      Nat.add_mul _ _ _
    omega

/-- Theorem `thm:main-result` (`main.tex:165-168`, `main.tex:577-592`) for polynomially bounded
positive integer vertex weights `1 ≤ wNat v ≤ C * |V|^d` and any `λ ∈ [0, 1]` (in fact `λ ≥ 0`):
`1/169 * Q_w^λ(Opt_G^λ) ≤ E[Q_w^λ(𝒞)] ≤ Q_w^λ(Opt_G^λ)` in linear time `O(|V| + |E|)`. -/
theorem main_approx_polyInt (G : SimpleGraph V) {wNat : V → ℕ}
    (hw_pos : ∀ v, 1 ≤ wNat v) {C d : ℕ} (hw_bound : ∀ v, wNat v ≤ C * (Fintype.card V) ^ d)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let digits := d + Nat.clog 2 (2 * C + 1) + 1
    let w : V → ℝ := fun v ↦ (wNat v : ℝ)
    ((1 : ℝ) / 169) * optQuality G w lam ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w lam (mainClusterAlgPolyIntM G wNat digits lam cb).ret) ∧
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ clusteringQuality G w lam (mainClusterAlgPolyIntM G wNat digits lam cb).ret) ≤
      optQuality G w lam ∧
    (∀ cb : (V → Bool) × Bool,
      (mainClusterAlgPolyIntM G wNat digits lam cb).time ≤
        (digits + 4) * edgeCard G + (digits + 4) * max 2 (Fintype.card V) + 1) := by
  intro digits w
  have h0 := main_approx_zero_polyInt G hw_pos hw_bound
  have hret : ∀ cb, (mainClusterAlgPolyIntM G wNat digits lam cb).ret =
      bestOfTwo G w lam (mainZeroAlgPolyIntM G wNat digits cb).ret := by
    intro cb
    simp only [mainClusterAlgPolyIntM, TimeM.ret_bind, ret_liftZeroToPosLambdaM]
    rfl
  refine ⟨?_, ?_, fun cb ↦ ?_⟩
  · simp_rw [hret]
    have hratio : ((1 : ℝ) / 168) / (1 + (1 : ℝ) / 168) = (1 : ℝ) / 169 := by norm_num
    rw [← hratio]
    exact expected_approx_pos_lambda_of_zero _ G hlam (by norm_num)
      (fun cb ↦ (mainZeroAlgPolyIntM G wNat digits cb).ret) h0.1
  · calc
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
          (fun cb ↦ clusteringQuality G w lam (mainClusterAlgPolyIntM G wNat digits lam cb).ret)
          ≤ pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
              (fun _ ↦ optQuality G w lam) :=
            pmfExpect_mono _ fun cb ↦ clusteringQuality_le_optQuality G w lam _
      _ = optQuality G w lam := pmfExpect_const _ _
  · simp only [mainClusterAlgPolyIntM, TimeM.time_bind, time_liftZeroToPosLambdaM]
    have ht0 : (mainZeroAlgPolyIntM G wNat digits cb).time ≤
        (digits + 3) * edgeCard G + (digits + 3) * max 2 (Fintype.card V) + 1 := h0.2.2 cb
    have hB_ge : Fintype.card V ≤ max 2 (Fintype.card V) := le_max_right 2 _
    have h1 : (digits + 4) * edgeCard G = (digits + 3) * edgeCard G + edgeCard G := by ring
    have h2 : (digits + 4) * max 2 (Fintype.card V) =
        (digits + 3) * max 2 (Fintype.card V) + max 2 (Fintype.card V) := by ring
    omega

end MainTheorem

end Papers.arxiv_2212_14334
