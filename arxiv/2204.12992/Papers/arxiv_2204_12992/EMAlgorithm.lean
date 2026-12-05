module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Mai, The Viet Bui, Quoc Phong Nguyen,
   Tho V. Le, "Estimation of Recursive Route Choice Models with Incomplete Trip Observations",
   arXiv:2204.12992 (v1), https://arxiv.org/abs/2204.12992. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Papers.arxiv_2204_12992.RecursiveModels

/-!
# The Expectation-Maximization Algorithm for Recursive Route Choice Models

Formalizes Section 3 (`\label{sec:EM}`, Equations (5)–(11) and Algorithm 1, lines 433–524) of Tien
Mai, The Viet Bui, Quoc Phong Nguyen, and Tho V. Le, *"Estimation of Recursive Route Choice Models
with Incomplete Trip Observations"* (`arXiv:2204.12992v1`) under standard Lean axioms (with
Proposition 1 concavity and the 4-link diamond non-vacuity witness formalized in
`Papers.arxiv_2204_12992.EMConcavity`):

1. **Partition & stitching**: `connectedLinkPairs` ($\sigma_n^1$), `unconnectedLinkPairs`
   ($\sigma_n^2$), `nfxpConnectedLogLikelihood`, plus `stitchPathList` / `stitchIncompletePath`
   endpoints, completeness, permutation, probability factorization, and utility additivity.
2. **Exact expected log-likelihood** $R(\boldsymbol{\theta} \mid \bar{\boldsymbol{\theta}})$
   (Eqs. 5–6): general `MeasureTheory` probability-space formulation
   (`completeRealizationLogProb`, `discreteProbMeasure`, `expectedLogLikelihoodJoint`,
   `expectedLogLikelihoodMarginal`, `expectedLogLikelihoodJoint_eq_expectedLogLikelihoodMarginal`,
   plus product and discrete `tsum` corollaries).
3. **Sampled surrogate $\widehat{R}$ & Algorithm 1** (Eqs. 7–8): `totalSampleProb`,
   `normalizedSampleWeight`, `sampledExpectedLogLikelihood`,
   `sampledExpectedLogLikelihoodFromProbs`, `IsEMMaxStep`, and `emHasConverged`.
4. **Product-simplex expansion** (Eqs. 9–11): `tupleSampleWeight`,
   `sum_tupleSampleWeight_filter_eq_prod_erase_mul`, `mul_log_eq_mul_prod_erase_sum`,
   `mul_log_eq_sum_tupleSampleWeight_filter`, and `stitchIncompletePath` expansions.
-/

namespace Papers.arxiv_2204_12992

public section

variable {L Θ : Type*}

/-! ### 1. Connected vs. Unconnected Link-Pair Partition of Path Observations -/

private theorem forall₂_ofFn_of_gap {α β : Type*} {xs : List α} (R : α → β → Prop)
    (γ : Fin xs.length → β) (h : ∀ i : Fin xs.length, R (xs.get i) (γ i)) :
    List.Forall₂ R xs (List.ofFn γ) := by
  rw [List.forall₂_iff_get]
  exact ⟨(List.length_ofFn).symm, fun i h₁ _ ↦ by rw [List.get_ofFn]; exact h ⟨i, h₁⟩⟩

section ConnectedPartition

variable [DecidableEq L]

/-- Membership characterization for `connectedLinkPairs net σ`. -/
@[simp, grind =]
theorem mem_connectedLinkPairs_iff {net : RouteNetwork L} {σ : List L} {p : L × L} :
    p ∈ connectedLinkPairs net σ ↔ p ∈ pathTransitionPairs σ ∧ p.2 ∈ net.outgoing p.1 := by
  simp [connectedLinkPairs_def]

/-- Membership characterization for `unconnectedLinkPairs net σ`. -/
@[simp, grind =]
theorem mem_unconnectedLinkPairs_iff {net : RouteNetwork L} {σ : List L} {p : L × L} :
    p ∈ unconnectedLinkPairs net σ ↔ p ∈ pathTransitionPairs σ ∧ p.2 ∉ net.outgoing p.1 := by
  simp [unconnectedLinkPairs_def]

/-- No link pair belongs to both `connectedLinkPairs net σ` and `unconnectedLinkPairs net σ`. -/
theorem not_mem_unconnectedLinkPairs_of_mem_connectedLinkPairs {net : RouteNetwork L}
    {σ : List L} {p : L × L} (hp : p ∈ connectedLinkPairs net σ) :
    p ∉ unconnectedLinkPairs net σ := fun h ↦
  (mem_unconnectedLinkPairs_iff.mp h).2 (mem_connectedLinkPairs_iff.mp hp).2

/-- The lists `connectedLinkPairs net σ` and `unconnectedLinkPairs net σ` are disjoint. -/
theorem disjoint_connectedLinkPairs_unconnectedLinkPairs (net : RouteNetwork L) (σ : List L) :
    List.Disjoint (connectedLinkPairs net σ) (unconnectedLinkPairs net σ) :=
  fun _ hp ↦ not_mem_unconnectedLinkPairs_of_mem_connectedLinkPairs hp

private theorem length_filter_add_length_filter_not {α : Type*} (P : α → Prop) [DecidablePred P]
    (xs : List α) :
    (xs.filter (fun x ↦ P x)).length + (xs.filter (fun x ↦ ¬ P x)).length = xs.length := by
  induction xs with | nil => rfl | cons x xs ih => by_cases hx : P x <;> simp [hx, ← ih] <;> omega

/-- Lengths of `connectedLinkPairs` and `unconnectedLinkPairs` sum to total pairs. -/
theorem length_connectedLinkPairs_add_length_unconnectedLinkPairs (net : RouteNetwork L)
    (σ : List L) : (connectedLinkPairs net σ).length + (unconnectedLinkPairs net σ).length =
      (pathTransitionPairs σ).length := by
  rw [connectedLinkPairs_def, unconnectedLinkPairs_def]
  exact length_filter_add_length_filter_not (fun p : L × L ↦ p.2 ∈ net.outgoing p.1) _

private theorem sum_map_eq_sum_map_filter_add_sum_map_filter_not {α : Type*} (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) (xs : List α) :
    (xs.map f).sum =
      ((xs.filter (fun x ↦ P x)).map f).sum + ((xs.filter (fun x ↦ ¬ P x)).map f).sum := by
  induction xs with | nil => simp | cons x xs ih => by_cases hx : P x <;> simp [hx, ih] <;> ring

/-- Additive sum decomposition of `pathTransitionPairs σ` into $\sigma_n^1$ and $\sigma_n^2$. -/
theorem sum_map_pathTransitionPairs_eq_add (net : RouteNetwork L) (σ : List L) (f : L × L → ℝ) :
    ((pathTransitionPairs σ).map f).sum =
      ((connectedLinkPairs net σ).map f).sum + ((unconnectedLinkPairs net σ).map f).sum := by
  rw [connectedLinkPairs_def, unconnectedLinkPairs_def]
  exact sum_map_eq_sum_map_filter_add_sum_map_filter_not (fun p ↦ p.2 ∈ net.outgoing p.1) f _

/-- A path observation $\sigma$ is complete iff `unconnectedLinkPairs net σ = []`. -/
theorem isCompletePath_iff_unconnectedLinkPairs_eq_nil (net : RouteNetwork L) (σ : List L) :
    net.IsCompletePath σ ↔ unconnectedLinkPairs net σ = [] := by
  rw [RouteNetwork.isCompletePath_iff, unconnectedLinkPairs_def, List.filter_eq_nil_iff]
  exact forall₂_congr fun _ _ ↦ by simp

/-- If $\sigma$ is complete in `net`, then `connectedLinkPairs net σ = pathTransitionPairs σ`. -/
theorem connectedLinkPairs_eq_pathTransitionPairs_of_isCompletePath (net : RouteNetwork L)
    {σ : List L} (hσ : net.IsCompletePath σ) :
    connectedLinkPairs net σ = pathTransitionPairs σ := by
  rw [connectedLinkPairs_def, List.filter_eq_self]; exact fun p hp ↦ decide_eq_true
    (RouteNetwork.isConnectedPair_iff.mp (RouteNetwork.isCompletePath_iff.mp hσ p hp))

/-- A path $\sigma$ is complete iff `connectedLinkPairs net σ = pathTransitionPairs σ`. -/
theorem isCompletePath_iff_connectedLinkPairs_eq_pathTransitionPairs (net : RouteNetwork L)
    (σ : List L) : net.IsCompletePath σ ↔ connectedLinkPairs net σ = pathTransitionPairs σ := by
  refine ⟨connectedLinkPairs_eq_pathTransitionPairs_of_isCompletePath net, fun h ↦ ?_⟩
  rw [RouteNetwork.isCompletePath_iff]; intro p hp; rw [RouteNetwork.isConnectedPair_iff]
  exact (mem_connectedLinkPairs_iff.mp (h.symm ▸ hp)).2

/-- A path observation $\sigma$ is incomplete iff `unconnectedLinkPairs net σ ≠ []`. -/
theorem isIncompletePath_iff_unconnectedLinkPairs_ne_nil (net : RouteNetwork L) (σ : List L) :
    net.IsIncompletePath σ ↔ unconnectedLinkPairs net σ ≠ [] := by
  rw [net.isIncompletePath_iff_not_isCompletePath, isCompletePath_iff_unconnectedLinkPairs_eq_nil]

/-- `nfxpConnectedLogLikelihood` sums log transition probabilities over `connectedLinkPairs`. -/
theorem nfxpConnectedLogLikelihood_eq_sum_connectedLinkPairs (net : RouteNetwork L)
    (P : L → L → ℝ) (Φ : List (List L)) : nfxpConnectedLogLikelihood net P Φ =
      (Φ.map (fun σ ↦ ((connectedLinkPairs net σ).map
        (fun p ↦ Real.log (P p.1 p.2))).sum)).sum := nfxpConnectedLogLikelihood_def net P Φ

/-- On complete paths, `nfxpConnectedLogLikelihood` equals `nfxpCompleteLogLikelihood`. -/
theorem nfxpConnectedLogLikelihood_eq_nfxpCompleteLogLikelihood_of_complete (net : RouteNetwork L)
    (P : L → L → ℝ) (Φ : List (List L)) (hΦ : ∀ σ ∈ Φ, net.IsCompletePath σ) :
    nfxpConnectedLogLikelihood net P Φ = nfxpCompleteLogLikelihood P Φ := by
  rw [nfxpConnectedLogLikelihood_def, nfxpCompleteLogLikelihood_def]; congr 1
  exact List.map_congr_left fun σ hσ ↦ by
    rw [connectedLinkPairs_eq_pathTransitionPairs_of_isCompletePath net (hΦ σ hσ)]

/-! ### 1a. Path-Stitching Decomposition (`stitchPathList` and `stitchIncompletePath`) -/

private theorem forall₂_gapEndpoints (net : RouteNetwork L) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hh : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hl : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2) :
    List.Forall₂ (fun p g ↦ g.head? = some p.1 ∧ g.getLast? = some p.2)
      (unconnectedLinkPairs net σ) (List.ofFn γ) :=
  forall₂_ofFn_of_gap _ γ fun i ↦ ⟨hh i, hl i⟩

/-- Stitching preserves `head?` of nonempty $\sigma$ when `gs` matches gap endpoints. -/
theorem head?_stitchPathList (net : RouteNetwork L) {σ : List L} {gs : List (List L)}
    (hgs : List.Forall₂ (fun p g ↦ g.head? = some p.1 ∧ g.getLast? = some p.2)
      (unconnectedLinkPairs net σ) gs) (hσ : σ ≠ []) :
    (stitchPathList net σ gs).head? = σ.head? := by
  induction σ generalizing gs with
  | nil => exact (hσ rfl).elim
  | cons k₀ rest ih =>
    cases rest with
    | nil => rw [stitchPathList_singleton]
    | cons k₁ rest' =>
      by_cases hmem : k₁ ∈ net.outgoing k₀
      · rw [stitchPathList_cons_cons_of_mem net rest' gs hmem]; rfl
      · cases gs with
        | nil => rw [unconnectedLinkPairs_cons_cons_of_notMem net rest' hmem] at hgs; cases hgs
        | cons g gs' =>
          rw [unconnectedLinkPairs_cons_cons_of_notMem net rest' hmem] at hgs
          cases hgs with | cons hg hrest =>
            rw [stitchPathList_cons_cons_of_notMem net rest' _ _ hmem]
            have hdrop := List.dropLast_append_getLast? k₁ hg.2
            by_cases hd : g.dropLast = []
            · have hk_eq : k₁ = k₀ := by
                have h := hg.1; rw [← hdrop, hd, List.nil_append] at h; exact Option.some.inj h
              rw [hd, List.nil_append, ih hrest (List.cons_ne_nil k₁ rest'), hk_eq]; rfl
            · rw [List.head?_append_of_ne_nil _ hd,
                ← List.head?_append_of_ne_nil g.dropLast (l₂ := [k₁]) hd, hdrop, hg.1]; rfl

private theorem stitchPathList_cons_eq_cons (net : RouteNetwork L) {k : L} {r : List L}
    {gs : List (List L)}
    (h : List.Forall₂ (fun p g ↦ g.head? = some p.1 ∧ g.getLast? = some p.2)
      (unconnectedLinkPairs net (k :: r)) gs) :
    ∃ t', stitchPathList net (k :: r) gs = k :: t' :=
  List.head?_eq_some_iff.mp ((head?_stitchPathList net h (List.cons_ne_nil k r)).trans rfl)

/-- Stitching preserves `getLast?` of nonempty $\sigma$ when `gs` matches gap endpoints. -/
theorem getLast?_stitchPathList (net : RouteNetwork L) {σ : List L} {gs : List (List L)}
    (hgs : List.Forall₂ (fun p g ↦ g.head? = some p.1 ∧ g.getLast? = some p.2)
      (unconnectedLinkPairs net σ) gs) (hσ : σ ≠ []) :
    (stitchPathList net σ gs).getLast? = σ.getLast? := by
  induction σ generalizing gs with
  | nil => exact (hσ rfl).elim
  | cons k₀ rest ih =>
    cases rest with
    | nil => rw [stitchPathList_singleton]
    | cons k₁ rest' =>
      by_cases hmem : k₁ ∈ net.outgoing k₀
      · rw [unconnectedLinkPairs_cons_cons_of_mem net rest' hmem] at hgs
        rw [stitchPathList_cons_cons_of_mem net rest' gs hmem]
        rcases stitchPathList_cons_eq_cons net hgs with ⟨t', ht'⟩
        rw [ht', List.getLast?_cons_cons, ← ht', ih hgs (List.cons_ne_nil k₁ rest'),
          List.getLast?_cons_cons]
      · rw [unconnectedLinkPairs_cons_cons_of_notMem net rest' hmem] at hgs
        cases hgs with | cons _ hrest =>
          rcases stitchPathList_cons_eq_cons net hrest with ⟨t', ht'⟩
          rw [stitchPathList_cons_cons_of_notMem net rest' _ _ hmem,
            List.getLast?_append_of_ne_nil _ (by rw [ht']; exact List.cons_ne_nil _ _),
            ih hrest (List.cons_ne_nil k₁ rest'), List.getLast?_cons_cons]

/-- Stitching complete endpoint-matched filling paths `gs` yields a complete path in `net`. -/
theorem isCompletePath_stitchPathList (net : RouteNetwork L) {σ : List L} {gs : List (List L)}
    (hgs : List.Forall₂
      (fun p g ↦ g.head? = some p.1 ∧ g.getLast? = some p.2 ∧ net.IsCompletePath g)
      (unconnectedLinkPairs net σ) gs) : net.IsCompletePath (stitchPathList net σ gs) := by
  induction σ generalizing gs with
  | nil => rw [stitchPathList_nil]; exact net.isCompletePath_nil
  | cons k₀ rest ih =>
    cases rest with
    | nil => rw [stitchPathList_singleton]; exact net.isCompletePath_singleton k₀
    | cons k₁ rest' =>
      by_cases hmem : k₁ ∈ net.outgoing k₀
      · rw [unconnectedLinkPairs_cons_cons_of_mem net rest' hmem] at hgs
        rw [stitchPathList_cons_cons_of_mem net rest' gs hmem]
        rcases stitchPathList_cons_eq_cons net (hgs.imp fun _ _ h ↦ ⟨h.1, h.2.1⟩) with ⟨t', ht'⟩
        rw [ht']; exact (net.isCompletePath_cons_cons_iff k₀ k₁ t').mpr ⟨hmem, ht' ▸ ih hgs⟩
      · rw [unconnectedLinkPairs_cons_cons_of_notMem net rest' hmem] at hgs
        cases hgs with | cons hg hrest =>
          rcases stitchPathList_cons_eq_cons net (hrest.imp fun _ _ h ↦ ⟨h.1, h.2.1⟩) with
            ⟨t', ht'⟩
          rw [stitchPathList_cons_cons_of_notMem net rest' _ _ hmem, ht',
            net.isCompletePath_append_cons_iff, List.dropLast_append_getLast? k₁ hg.2.1]
          exact ⟨hg.2.2, ht' ▸ ih hrest⟩

/-- Permutation identity for `pathTransitionPairs (stitchPathList net σ gs)`. -/
theorem pathTransitionPairs_stitchPathList_perm (net : RouteNetwork L) {σ : List L}
    {gs : List (List L)}
    (hgs : List.Forall₂ (fun p g ↦ g.head? = some p.1 ∧ g.getLast? = some p.2)
      (unconnectedLinkPairs net σ) gs) :
    (pathTransitionPairs (stitchPathList net σ gs)).Perm
      (connectedLinkPairs net σ ++ gs.flatMap pathTransitionPairs) := by
  induction σ generalizing gs with
  | nil => rw [unconnectedLinkPairs_nil] at hgs; cases hgs; simp [stitchPathList_nil]
  | cons k₀ rest ih =>
    cases rest with
    | nil =>
      rw [unconnectedLinkPairs_singleton] at hgs; cases hgs; simp [stitchPathList_singleton]
    | cons k₁ rest' =>
      by_cases hmem : k₁ ∈ net.outgoing k₀
      · rw [unconnectedLinkPairs_cons_cons_of_mem net rest' hmem] at hgs
        rw [stitchPathList_cons_cons_of_mem net rest' gs hmem,
          connectedLinkPairs_cons_cons_of_mem net rest' hmem]
        rcases stitchPathList_cons_eq_cons net hgs with ⟨t', ht'⟩
        rw [ht', pathTransitionPairs_cons_cons, ← ht', List.cons_append]
        exact (ih hgs).cons (k₀, k₁)
      · rw [unconnectedLinkPairs_cons_cons_of_notMem net rest' hmem] at hgs
        cases hgs with | cons hg hrest =>
          rw [stitchPathList_cons_cons_of_notMem net rest' _ _ hmem,
            connectedLinkPairs_cons_cons_of_notMem net rest' hmem, List.flatMap_cons]
          rcases stitchPathList_cons_eq_cons net hrest with ⟨t', ht'⟩
          rw [ht', pathTransitionPairs_append_cons, List.dropLast_append_getLast? k₁ hg.2, ← ht']
          refine ((ih hrest).append_left _).trans ?_
          rw [← List.append_assoc]
          exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc])

/-- `stitchIncompletePath` preserves `head?` of any nonempty $\sigma$. -/
theorem head?_stitchIncompletePath (net : RouteNetwork L) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L) (hσ : σ ≠ [])
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2) :
    (stitchIncompletePath net σ γ).head? = σ.head? :=
  stitchIncompletePath_def net σ γ ▸
    head?_stitchPathList net (forall₂_gapEndpoints net γ hhead_gap hlast_gap) hσ

/-- `stitchIncompletePath` preserves `getLast?` of any nonempty $\sigma$. -/
theorem getLast?_stitchIncompletePath (net : RouteNetwork L) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L) (hσ : σ ≠ [])
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2) :
    (stitchIncompletePath net σ γ).getLast? = σ.getLast? :=
  stitchIncompletePath_def net σ γ ▸
    getLast?_stitchPathList net (forall₂_gapEndpoints net γ hhead_gap hlast_gap) hσ

/-- `stitchIncompletePath` yields a complete path when each `γ i` is complete and matched. -/
theorem isCompletePath_stitchIncompletePath (net : RouteNetwork L) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2)
    (hcomp_gap : ∀ i, net.IsCompletePath (γ i)) :
    net.IsCompletePath (stitchIncompletePath net σ γ) :=
  stitchIncompletePath_def net σ γ ▸ isCompletePath_stitchPathList net
    (forall₂_ofFn_of_gap _ γ fun i ↦ ⟨hhead_gap i, hlast_gap i, hcomp_gap i⟩)

/-- Permutation decomposition of `pathTransitionPairs (stitchIncompletePath net σ γ)`. -/
theorem pathTransitionPairs_stitchIncompletePath_perm (net : RouteNetwork L) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2) :
    (pathTransitionPairs (stitchIncompletePath net σ γ)).Perm
      (connectedLinkPairs net σ ++ (List.ofFn γ).flatMap pathTransitionPairs) :=
  stitchIncompletePath_def net σ γ ▸ pathTransitionPairs_stitchPathList_perm net
    (forall₂_gapEndpoints net γ hhead_gap hlast_gap)

private theorem prod_map_flatMap {α β : Type*} (f : β → ℝ) (h : α → List β) (xs : List α) :
    ((xs.flatMap h).map f).prod = (xs.map (fun x ↦ ((h x).map f).prod)).prod := by
  induction xs with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]

private theorem sum_map_flatMap {α β : Type*} (f : β → ℝ) (h : α → List β) (xs : List α) :
    ((xs.flatMap h).map f).sum = (xs.map (fun x ↦ ((h x).map f).sum)).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]

/-- Multiplicative factorization of `pathChoiceProb P` along `stitchIncompletePath net σ γ`. -/
theorem pathChoiceProb_stitchIncompletePath (net : RouteNetwork L) (P : L → L → ℝ) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2) :
    pathChoiceProb P (stitchIncompletePath net σ γ) =
      ((connectedLinkPairs net σ).map (fun p ↦ P p.1 p.2)).prod *
        ∏ i, pathChoiceProb P (γ i) := by
  have hperm := (pathTransitionPairs_stitchIncompletePath_perm net γ hhead_gap hlast_gap).map
    (fun p ↦ P p.1 p.2)
  rw [pathChoiceProb_def, hperm.prod_eq, List.map_append, List.prod_append, prod_map_flatMap,
    List.map_ofFn, Fin.prod_ofFn]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ (pathChoiceProb_def P (γ i)).symm)

/-- Additive decomposition of `pathUtility v` along `stitchIncompletePath net σ γ`. -/
theorem pathUtility_stitchIncompletePath (net : RouteNetwork L) (v : L → L → ℝ) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2) :
    pathUtility v (stitchIncompletePath net σ γ) =
      ((connectedLinkPairs net σ).map (fun p ↦ v p.1 p.2)).sum + ∑ i, pathUtility v (γ i) := by
  have hperm := (pathTransitionPairs_stitchIncompletePath_perm net γ hhead_gap hlast_gap).map
    (fun p ↦ v p.1 p.2)
  rw [pathUtility_def, hperm.sum_eq, List.map_append, List.sum_append, sum_map_flatMap,
    List.map_ofFn, Fin.sum_ofFn]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (pathUtility_def v (γ i)).symm)

/-- Logarithmic decomposition of `pathChoiceProb P` along `stitchIncompletePath net σ γ`. -/
theorem log_pathChoiceProb_stitchIncompletePath (net : RouteNetwork L) (P : L → L → ℝ)
    {σ : List L} (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2)
    (hpos_conn : ∀ p ∈ connectedLinkPairs net σ, 0 < P p.1 p.2)
    (hpos_gap : ∀ i p, p ∈ pathTransitionPairs (γ i) → 0 < P p.1 p.2) :
    Real.log (pathChoiceProb P (stitchIncompletePath net σ γ)) =
      ((connectedLinkPairs net σ).map (fun p ↦ Real.log (P p.1 p.2))).sum +
        ∑ i, Real.log (pathChoiceProb P (γ i)) := by
  rw [pathChoiceProb_stitchIncompletePath net P γ hhead_gap hlast_gap]
  have hc : 0 < ((connectedLinkPairs net σ).map (fun p ↦ P p.1 p.2)).prod :=
    List.prod_pos fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hpos_conn p hp
  have hg (i : _) : 0 < pathChoiceProb P (γ i) := by
    rw [pathChoiceProb_def]; exact List.prod_pos fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hpos_gap i p hp
  rw [Real.log_mul hc.ne' (Finset.prod_pos fun i _ ↦ hg i).ne', Real.log_prod fun i _ ↦
    (hg i).ne', Real.log_list_prod fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact (hpos_conn p hp).ne']
  simp [List.map_map, Function.comp_def]

/-- Specialization of `log_pathChoiceProb_stitchIncompletePath` to `rlLinkProb net v μ V`. -/
theorem log_pathChoiceProb_rlLinkProb_stitchIncompletePath (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) {σ : List L}
    (γ : Fin (unconnectedLinkPairs net σ).length → List L)
    (hhead_gap : ∀ i, (γ i).head? = some ((unconnectedLinkPairs net σ).get i).1)
    (hlast_gap : ∀ i, (γ i).getLast? = some ((unconnectedLinkPairs net σ).get i).2)
    (hcomp_gap : ∀ i, net.IsCompletePath (γ i)) :
    Real.log (pathChoiceProb (rlLinkProb net v μ V) (stitchIncompletePath net σ γ)) =
      ((connectedLinkPairs net σ).map (fun p ↦ Real.log (rlLinkProb net v μ V p.1 p.2))).sum +
        ∑ i, Real.log (pathChoiceProb (rlLinkProb net v μ V) (γ i)) :=
  log_pathChoiceProb_stitchIncompletePath net (rlLinkProb net v μ V) γ hhead_gap hlast_gap
    (fun _ hp ↦ rlLinkProb_pos_of_mem net v μ V (mem_connectedLinkPairs_iff.mp hp).2)
    (fun i p hp ↦ rlLinkProb_pos_of_mem net v μ V (RouteNetwork.isConnectedPair_iff.mp
      (RouteNetwork.isCompletePath_iff.mp (hcomp_gap i) p hp)))

end ConnectedPartition

/-! ### 2. Exact Expected Log-Likelihood $R(\theta \mid \bar{\theta})$ -/

/-- Complete-observation log-likelihood for connected pairs `σ1` and gap realizations `γ`. -/
noncomputable def completeRealizationLogProb (P : Θ → L → L → ℝ) (σ1 : List (L × L)) {K : ℕ}
    {Ω : Fin K → Type*} (γ : ∀ i, Ω i → List L) (θ : Θ) (ω : ∀ i, Ω i) : ℝ :=
  ((σ1.map (fun p ↦ Real.log (P θ p.1 p.2))).sum) +
    ∑ i : Fin K, Real.log (pathChoiceProb (P θ) (γ i (ω i)))

/-- Definitional expansion of `completeRealizationLogProb`. -/
theorem completeRealizationLogProb_def (P : Θ → L → L → ℝ) (σ1 : List (L × L)) {K : ℕ}
    {Ω : Fin K → Type*} (γ : ∀ i, Ω i → List L) (θ : Θ) (ω : ∀ i, Ω i) :
    completeRealizationLogProb P σ1 γ θ ω = ((σ1.map (fun p ↦ Real.log (P θ p.1 p.2))).sum) +
      ∑ i : Fin K, Real.log (pathChoiceProb (P θ) (γ i (ω i))) := by rfl

/-- For zero gaps ($K = 0$), `completeRealizationLogProb` reduces to the connected-pair sum. -/
@[simp, grind =]
theorem completeRealizationLogProb_zero_gaps (P : Θ → L → L → ℝ) (σ1 : List (L × L))
    {Ω : Fin 0 → Type*} (γ : ∀ i, Ω i → List L) (θ : Θ) (ω : ∀ i, Ω i) :
    completeRealizationLogProb P σ1 γ θ ω = (σ1.map (fun p ↦ Real.log (P θ p.1 p.2))).sum := by
  simp [completeRealizationLogProb_def]

/-- Discrete probability measure on `α` induced by weights `q : α → ℝ`. -/
noncomputable def discreteProbMeasure {α : Type*} [MeasurableSpace α] (q : α → ℝ) :
    MeasureTheory.Measure α :=
  MeasureTheory.Measure.sum (fun x ↦ ENNReal.ofReal (q x) • MeasureTheory.Measure.dirac x)

private theorem hasSum_ofReal_one {α : Type*} (q : α → ℝ) (hq : ∀ x, 0 ≤ q x) (hsum : HasSum q 1) :
    HasSum (fun x ↦ ENNReal.ofReal (q x)) 1 := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  refine Filter.Tendsto.congr (f₁ := ENNReal.ofReal ∘ fun s ↦ ∑ x ∈ s, q x)
    (fun s ↦ ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq x) ?_
  simpa only [ENNReal.ofReal_one] using ht

/-- If `q ≥ 0` has `HasSum q 1`, then `discreteProbMeasure q` is a probability measure. -/
theorem isProbabilityMeasure_discreteProbMeasure {α : Type*} [MeasurableSpace α]
    (q : α → ℝ) (hq : ∀ x, 0 ≤ q x) (hsum : HasSum q 1) :
    MeasureTheory.IsProbabilityMeasure (discreteProbMeasure q) := by
  rw [MeasureTheory.isProbabilityMeasure_iff, discreteProbMeasure,
    MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  exact (hasSum_ofReal_one q hq hsum).tsum_eq

/-- Expectation under `discreteProbMeasure q` evaluates to `∑' x, q x * f x`. -/
theorem integral_discreteProbMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : α → ℝ) (hq : ∀ x, 0 ≤ q x) (f : α → ℝ)
    (hf : MeasureTheory.Integrable f (discreteProbMeasure q)) :
    ∫ x, f x ∂(discreteProbMeasure q) = ∑' x, q x * f x := by
  rw [discreteProbMeasure, MeasureTheory.integral_sum_measure hf]
  refine tsum_congr fun x ↦ ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (hq x), smul_eq_mul]

private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add (hf i (Finset.mem_insert_self i t))
        (integrable_finset_sum' t f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Joint expectation form of $R(\boldsymbol{\theta} \mid \bar{\boldsymbol{\theta}})$ over
arbitrary conditional probability measures `μ n` on hidden gap path tuples. -/
noncomputable def expectedLogLikelihoodJoint (P : Θ → L → L → ℝ) {N : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*)
    [∀ n i, MeasurableSpace (Ω n i)] (γ : ∀ n i, Ω n i → List L)
    (μ : ∀ n, MeasureTheory.Measure (∀ i : Fin (K n), Ω n i)) (θ : Θ) : ℝ :=
  ∑ n : Fin N, ∫ ω, completeRealizationLogProb P (σ1 n) (γ n) θ ω ∂(μ n)

/-- Definitional expansion of `expectedLogLikelihoodJoint`. -/
theorem expectedLogLikelihoodJoint_def (P : Θ → L → L → ℝ) {N : ℕ} (σ1 : Fin N → List (L × L))
    (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*) [∀ n i, MeasurableSpace (Ω n i)]
    (γ : ∀ n i, Ω n i → List L) (μ : ∀ n, MeasureTheory.Measure (∀ i : Fin (K n), Ω n i))
    (θ : Θ) : expectedLogLikelihoodJoint P σ1 K Ω γ μ θ =
      ∑ n : Fin N, ∫ ω, completeRealizationLogProb P (σ1 n) (γ n) θ ω ∂(μ n) := by rfl

/-- Marginal expectation form of $R(\boldsymbol{\theta} \mid \bar{\boldsymbol{\theta}})$ over
arbitrary (possibly infinite) gap probability measures `μ_marg n i`. -/
noncomputable def expectedLogLikelihoodMarginal (P : Θ → L → L → ℝ) {N : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*)
    [∀ n i, MeasurableSpace (Ω n i)] (γ : ∀ n i, Ω n i → List L)
    (μ_marg : ∀ n (i : Fin (K n)), MeasureTheory.Measure (Ω n i)) (θ : Θ) : ℝ :=
  ∑ n : Fin N, (((σ1 n).map (fun p ↦ Real.log (P θ p.1 p.2))).sum +
    ∑ i : Fin (K n), ∫ ω_i, Real.log (pathChoiceProb (P θ) (γ n i ω_i)) ∂(μ_marg n i))

/-- Definitional expansion of `expectedLogLikelihoodMarginal`. -/
theorem expectedLogLikelihoodMarginal_def (P : Θ → L → L → ℝ) {N : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*)
    [∀ n i, MeasurableSpace (Ω n i)] (γ : ∀ n i, Ω n i → List L)
    (μ_marg : ∀ n (i : Fin (K n)), MeasureTheory.Measure (Ω n i)) (θ : Θ) :
    expectedLogLikelihoodMarginal P σ1 K Ω γ μ_marg θ = ∑ n : Fin N,
      (((σ1 n).map (fun p ↦ Real.log (P θ p.1 p.2))).sum + ∑ i : Fin (K n),
        ∫ ω_i, Real.log (pathChoiceProb (P θ) (γ n i ω_i)) ∂(μ_marg n i)) := by rfl

/-- **Equations (5)–(6)**: for any joint probability measures `μ n` on arbitrary (possibly infinite)
gap spaces `∀ i, Ω n i`, `expectedLogLikelihoodJoint` equals `expectedLogLikelihoodMarginal`
against the coordinate marginals `(μ n).map (fun ω ↦ ω i)`. -/
theorem expectedLogLikelihoodJoint_eq_expectedLogLikelihoodMarginal (P : Θ → L → L → ℝ) {N : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*)
    [∀ n i, MeasurableSpace (Ω n i)] (γ : ∀ n i, Ω n i → List L)
    (μ : ∀ n, MeasureTheory.Measure (∀ i : Fin (K n), Ω n i))
    [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)] (θ : Θ)
    (hint : ∀ n i, MeasureTheory.Integrable
      (fun ω_i ↦ Real.log (pathChoiceProb (P θ) (γ n i ω_i))) ((μ n).map (fun ω ↦ ω i))) :
    expectedLogLikelihoodJoint P σ1 K Ω γ μ θ =
      expectedLogLikelihoodMarginal P σ1 K Ω γ (fun n i ↦ (μ n).map (fun ω ↦ ω i)) θ := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hint_coord (i : Fin (K n)) : MeasureTheory.Integrable
      (fun ω : (∀ j, Ω n j) ↦ Real.log (pathChoiceProb (P θ) (γ n i (ω i)))) (μ n) :=
    (hint n i).comp_aemeasurable (measurable_pi_apply i).aemeasurable
  have hsum_int : MeasureTheory.Integrable
      (fun ω : (∀ j, Ω n j) ↦
        ∑ i : Fin (K n), Real.log (pathChoiceProb (P θ) (γ n i (ω i)))) (μ n) :=
    integrable_finset_sum' Finset.univ _ fun i _ ↦ hint_coord i
  calc ∫ ω, completeRealizationLogProb P (σ1 n) (γ n) θ ω ∂(μ n)
      = ∫ _, ((σ1 n).map (fun p ↦ Real.log (P θ p.1 p.2))).sum ∂(μ n) +
          ∫ ω, ∑ i : Fin (K n), Real.log (pathChoiceProb (P θ) (γ n i (ω i))) ∂(μ n) :=
        MeasureTheory.integral_add (MeasureTheory.integrable_const _) hsum_int
    _ = ((σ1 n).map (fun p ↦ Real.log (P θ p.1 p.2))).sum +
          ∑ i : Fin (K n), ∫ ω, Real.log (pathChoiceProb (P θ) (γ n i (ω i))) ∂(μ n) := by
        rw [MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
          MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul,
          integral_finset_sum' Finset.univ _ fun i _ ↦ hint_coord i]
    _ = ((σ1 n).map (fun p ↦ Real.log (P θ p.1 p.2))).sum + ∑ i : Fin (K n),
          ∫ ω_i, Real.log (pathChoiceProb (P θ) (γ n i ω_i)) ∂((μ n).map (fun ω ↦ ω i)) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          (hint n i).aestronglyMeasurable).symm

/-- Product-measure specialization of `expectedLogLikelihoodJoint_eq_expectedLogLikelihoodMarginal`
for independent gap distributions `MeasureTheory.Measure.pi (ν n)`. -/
theorem expectedLogLikelihoodJoint_pi_eq_expectedLogLikelihoodMarginal (P : Θ → L → L → ℝ) {N : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*)
    [∀ n i, MeasurableSpace (Ω n i)] (γ : ∀ n i, Ω n i → List L)
    (ν : ∀ n i, MeasureTheory.Measure (Ω n i))
    [∀ n i, MeasureTheory.IsProbabilityMeasure (ν n i)] (θ : Θ)
    (hint : ∀ n i,
      MeasureTheory.Integrable (fun ω_i ↦ Real.log (pathChoiceProb (P θ) (γ n i ω_i))) (ν n i)) :
    expectedLogLikelihoodJoint P σ1 K Ω γ (fun n ↦ MeasureTheory.Measure.pi (ν n)) θ =
      expectedLogLikelihoodMarginal P σ1 K Ω γ ν θ := by
  have hmap (n : Fin N) (i : Fin (K n)) :
      (MeasureTheory.Measure.pi (ν n)).map (fun ω ↦ ω i) = ν n i :=
    (MeasureTheory.measurePreserving_eval (ν n) i).map_eq
  rw [expectedLogLikelihoodJoint_eq_expectedLogLikelihoodMarginal P σ1 K Ω γ _ θ
    (fun n i ↦ by rw [hmap n i]; exact hint n i)]
  simp_rw [hmap]

/-- Infinite discrete `tsum` corollary of Eqs. (5)–(6) over arbitrary discrete gap spaces `Ω n i`.
-/
theorem expectedLogLikelihoodJoint_discrete_eq_expectedLogLikelihoodMarginal (P : Θ → L → L → ℝ)
    {N : ℕ} (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (Ω : ∀ n, Fin (K n) → Type*)
    [∀ n i, MeasurableSpace (Ω n i)] [∀ n i, MeasurableSingletonClass (Ω n i)]
    (γ : ∀ n i, Ω n i → List L) (q : ∀ n i, Ω n i → ℝ) (hq_nonneg : ∀ n i ω_i, 0 ≤ q n i ω_i)
    (hq_sum : ∀ n i, HasSum (q n i) 1) (θ : Θ)
    (hint : ∀ n i, MeasureTheory.Integrable
      (fun ω_i ↦ Real.log (pathChoiceProb (P θ) (γ n i ω_i))) (discreteProbMeasure (q n i))) :
    expectedLogLikelihoodJoint P σ1 K Ω γ
        (fun n ↦ MeasureTheory.Measure.pi (fun i ↦ discreteProbMeasure (q n i))) θ =
      ∑ n : Fin N, (((σ1 n).map (fun p ↦ Real.log (P θ p.1 p.2))).sum + ∑ i : Fin (K n),
        ∑' ω_i, q n i ω_i * Real.log (pathChoiceProb (P θ) (γ n i ω_i))) := by
  have (n : Fin N) (i : Fin (K n)) :
      MeasureTheory.IsProbabilityMeasure (discreteProbMeasure (q n i)) :=
    isProbabilityMeasure_discreteProbMeasure (q n i) (hq_nonneg n i) (hq_sum n i)
  rw [expectedLogLikelihoodJoint_pi_eq_expectedLogLikelihoodMarginal P σ1 K Ω γ _ θ hint,
    expectedLogLikelihoodMarginal_def]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦
    integral_discreteProbMeasure (q n i) (hq_nonneg n i) _ (hint n i))

/-! ### 3. Sampled Expected Log-Likelihood $\widehat{R}$ and Algorithm 1 -/

/-- Total sampled path probability $\mathcal{P}^{n,\varsigma}(\boldsymbol{\theta}^t)$. -/
def totalSampleProb {S : ℕ} (W : Fin S → ℝ) : ℝ := ∑ s : Fin S, W s

/-- Definitional expansion of `totalSampleProb`. -/
theorem totalSampleProb_def {S : ℕ} (W : Fin S → ℝ) :
    totalSampleProb W = ∑ s : Fin S, W s := by rfl

/-- Nonnegativity of `totalSampleProb W` for nonnegative `W`. -/
theorem totalSampleProb_nonneg {S : ℕ} {W : Fin S → ℝ} (hW : ∀ s, 0 ≤ W s) :
    0 ≤ totalSampleProb W := Finset.sum_nonneg fun s _ ↦ hW s

/-- Strict positivity of `totalSampleProb W` when `W` is nonnegative and positive somewhere. -/
theorem totalSampleProb_pos {S : ℕ} {W : Fin S → ℝ} (hW : ∀ s, 0 ≤ W s) (hpos : ∃ s, 0 < W s) :
    0 < totalSampleProb W :=
  let ⟨s₀, hs₀⟩ := hpos; Finset.sum_pos' (fun s _ ↦ hW s) ⟨s₀, Finset.mem_univ s₀, hs₀⟩

/-- Normalized sample weight $p_s^{n,\varsigma} = W(s) / \mathrm{totalSampleProb}(W)$. -/
noncomputable def normalizedSampleWeight {S : ℕ} (W : Fin S → ℝ) (s : Fin S) : ℝ :=
  W s / totalSampleProb W

/-- Function-level definitional expansion of `normalizedSampleWeight`. -/
theorem normalizedSampleWeight_def {S : ℕ} (W : Fin S → ℝ) :
    normalizedSampleWeight W = fun s ↦ W s / totalSampleProb W := by rfl

/-- Pointwise evaluation of `normalizedSampleWeight`. -/
@[simp, grind =]
theorem normalizedSampleWeight_apply {S : ℕ} (W : Fin S → ℝ) (s : Fin S) :
    normalizedSampleWeight W s = W s / totalSampleProb W := by rfl

/-- Nonnegativity of `normalizedSampleWeight W s` when `W` is nonnegative. -/
theorem normalizedSampleWeight_nonneg {S : ℕ} {W : Fin S → ℝ} (hW : ∀ s, 0 ≤ W s) (s : Fin S) :
    0 ≤ normalizedSampleWeight W s := div_nonneg (hW s) (totalSampleProb_nonneg hW)

/-- When `0 < totalSampleProb W`, `normalizedSampleWeight W` sums to $1$ over `Fin S`. -/
theorem sum_normalizedSampleWeight_eq_one {S : ℕ} {W : Fin S → ℝ} (hW : 0 < totalSampleProb W) :
    ∑ s : Fin S, normalizedSampleWeight W s = 1 := by
  simp_rw [normalizedSampleWeight_apply, ← Finset.sum_div, ← totalSampleProb_def]
  exact div_self hW.ne'

/-- Nonnegative `W` with `0 < totalSampleProb W` induces a simplex weight. -/
theorem isSimplexWeightOn_normalizedSampleWeight {S : ℕ} {W : Fin S → ℝ}
    (hW_nonneg : ∀ s, 0 ≤ W s) (hW_pos : 0 < totalSampleProb W) :
    (Finset.univ : Finset (Fin S)).IsSimplexWeightOn (normalizedSampleWeight W) :=
  ⟨fun s _ ↦ normalizedSampleWeight_nonneg hW_nonneg s, sum_normalizedSampleWeight_eq_one hW_pos⟩

/-- Sampled expected log-likelihood $\widehat{R}(\theta \mid \theta^t)$. -/
noncomputable def sampledExpectedLogLikelihood (P : Θ → L → L → ℝ) {N S : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (γ : ∀ n, Fin (K n) → Fin S → List L)
    (p : ∀ n, Fin (K n) → Fin S → ℝ) (θ : Θ) : ℝ :=
  ∑ n : Fin N, (((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum +
    ∑ i : Fin (K n), ∑ s : Fin S, p n i s * Real.log (pathChoiceProb (P θ) (γ n i s)))

/-- Definitional expansion of `sampledExpectedLogLikelihood`. -/
theorem sampledExpectedLogLikelihood_def (P : Θ → L → L → ℝ) {N S : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (γ : ∀ n, Fin (K n) → Fin S → List L)
    (p : ∀ n, Fin (K n) → Fin S → ℝ) (θ : Θ) :
    sampledExpectedLogLikelihood P σ1 K γ p θ = ∑ n : Fin N,
      (((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum + ∑ i : Fin (K n), ∑ s : Fin S,
        p n i s * Real.log (pathChoiceProb (P θ) (γ n i s))) := by rfl

/-- `sampledExpectedLogLikelihood` equals `expectedLogLikelihoodMarginal` under discrete
empirical measures `discreteProbMeasure (p n i)`. -/
theorem sampledExpectedLogLikelihood_eq_expectedLogLikelihoodMarginal (P : Θ → L → L → ℝ)
    {N S : ℕ} (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (γ : ∀ n, Fin (K n) → Fin S → List L)
    (p : ∀ n, Fin (K n) → Fin S → ℝ) (hp_nonneg : ∀ n i s, 0 ≤ p n i s)
    (hp_sum : ∀ n i, ∑ s : Fin S, p n i s = 1) (θ : Θ) :
    sampledExpectedLogLikelihood P σ1 K γ p θ =
      @expectedLogLikelihoodMarginal L Θ P N σ1 K (fun _ _ ↦ Fin S)
        (fun _ _ ↦ ⊤) γ (fun n i ↦ @discreteProbMeasure (Fin S) ⊤ (p n i)) θ := by
  let _ : ∀ (n : Fin N) (i : Fin (K n)), MeasurableSpace (Fin S) := fun _ _ ↦ ⊤
  have _ (n : Fin N) (i : Fin (K n)) : MeasurableSingletonClass (Fin S) := ⟨fun _ ↦ trivial⟩
  have hint (n : Fin N) (i : Fin (K n)) : MeasureTheory.Integrable
      (fun s : Fin S ↦ Real.log (pathChoiceProb (P θ) (γ n i s)))
      (discreteProbMeasure (p n i)) := by
    have : MeasureTheory.IsProbabilityMeasure (discreteProbMeasure (p n i)) :=
      isProbabilityMeasure_discreteProbMeasure (p n i) (hp_nonneg n i)
        (hp_sum n i ▸ hasSum_fintype (p n i))
    exact MeasureTheory.Integrable.of_finite
  rw [sampledExpectedLogLikelihood_def, expectedLogLikelihoodMarginal_def]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [integral_discreteProbMeasure (p n i) (hp_nonneg n i) _ (hint n i), tsum_fintype]

/-- Sampled expected log-likelihood $\widehat{R}$ from unnormalized sample weights `W`. -/
noncomputable def sampledExpectedLogLikelihoodFromProbs (P : Θ → L → L → ℝ) {N S : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (γ : ∀ n, Fin (K n) → Fin S → List L)
    (W : ∀ n, Fin (K n) → Fin S → ℝ) (θ : Θ) : ℝ :=
  ∑ n : Fin N, (((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum +
    ∑ i : Fin (K n), ∑ s : Fin S,
      Real.log (pathChoiceProb (P θ) (γ n i s)) * W n i s / totalSampleProb (W n i))

/-- Definitional expansion of `sampledExpectedLogLikelihoodFromProbs`. -/
theorem sampledExpectedLogLikelihoodFromProbs_def (P : Θ → L → L → ℝ) {N S : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (γ : ∀ n, Fin (K n) → Fin S → List L)
    (W : ∀ n, Fin (K n) → Fin S → ℝ) (θ : Θ) :
    sampledExpectedLogLikelihoodFromProbs P σ1 K γ W θ = ∑ n : Fin N,
      (((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum + ∑ i : Fin (K n), ∑ s : Fin S,
        Real.log (pathChoiceProb (P θ) (γ n i s)) * W n i s / totalSampleProb (W n i)) := by rfl

/-- `sampledExpectedLogLikelihoodFromProbs` uses normalized weights `normalizedSampleWeight`. -/
theorem sampledExpectedLogLikelihoodFromProbs_eq_sampledExpectedLogLikelihood
    (P : Θ → L → L → ℝ) {N S : ℕ} (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ)
    (γ : ∀ n, Fin (K n) → Fin S → List L) (W : ∀ n, Fin (K n) → Fin S → ℝ) (θ : Θ) :
    sampledExpectedLogLikelihoodFromProbs P σ1 K γ W θ =
      sampledExpectedLogLikelihood P σ1 K γ (fun n i ↦ normalizedSampleWeight (W n i)) θ := by
  rw [sampledExpectedLogLikelihoodFromProbs_def, sampledExpectedLogLikelihood_def]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun s _ ↦ by rw [normalizedSampleWeight_apply]; ring)

/-- Nonnegativity of normalized weights induced by nonnegative `W`. -/
theorem sampledExpectedLogLikelihoodFromProbs_nonneg_weights {N S : ℕ} {K : Fin N → ℕ}
    {W : ∀ n, Fin (K n) → Fin S → ℝ} (hW_nonneg : ∀ n i s, 0 ≤ W n i s) :
    ∀ n (i : Fin (K n)) (s : Fin S), 0 ≤ normalizedSampleWeight (W n i) s :=
  fun n i s ↦ normalizedSampleWeight_nonneg (hW_nonneg n i) s

/-- When each gap has positive total sampled probability, normalized weights sum to $1$. -/
theorem sampledExpectedLogLikelihoodFromProbs_sum_weights_eq_one {N S : ℕ} {K : Fin N → ℕ}
    {W : ∀ n, Fin (K n) → Fin S → ℝ} (hW_pos : ∀ n (i : Fin (K n)), 0 < totalSampleProb (W n i)) :
    ∀ n (i : Fin (K n)), ∑ s : Fin S, normalizedSampleWeight (W n i) s = 1 :=
  fun n i ↦ sum_normalizedSampleWeight_eq_one (hW_pos n i)

/-- EM M-step optimality: $\boldsymbol{\theta}^{t+1} \in \mathrm{argmax}\,\widehat{R}$. -/
def IsEMMaxStep (R_hat : Θ → ℝ) (θ_next : Θ) : Prop := ∀ θ : Θ, R_hat θ ≤ R_hat θ_next

/-- Definitional expansion of `IsEMMaxStep`. -/
theorem isEMMaxStep_def (R_hat : Θ → ℝ) (θ_next : Θ) :
    IsEMMaxStep R_hat θ_next = (∀ θ : Θ, R_hat θ ≤ R_hat θ_next) := by rfl

/-- Unfolding equivalence for `IsEMMaxStep`. -/
@[simp, grind =] theorem isEMMaxStep_iff {R_hat : Θ → ℝ} {θ_next : Θ} :
    IsEMMaxStep R_hat θ_next ↔ ∀ θ : Θ, R_hat θ ≤ R_hat θ_next := by exact Iff.rfl

/-- An M-step maximizer $\boldsymbol{\theta}^{t+1}$ never decreases the surrogate objective. -/
theorem IsEMMaxStep.self_le {R_hat : Θ → ℝ} {θ_next : Θ} (h : IsEMMaxStep R_hat θ_next)
    (θ_curr : Θ) : R_hat θ_curr ≤ R_hat θ_next := h θ_curr

/-- EM convergence criterion $\|\boldsymbol{\theta}^t - \boldsymbol{\theta}^{t+1}\| < \xi$. -/
def emHasConverged [SeminormedAddCommGroup Θ] (ξ : ℝ) (θ_curr θ_next : Θ) : Prop :=
  ‖θ_curr - θ_next‖ < ξ

/-- Definitional expansion of `emHasConverged`. -/
theorem emHasConverged_def [SeminormedAddCommGroup Θ] (ξ : ℝ) (θ_curr θ_next : Θ) :
    emHasConverged ξ θ_curr θ_next = (‖θ_curr - θ_next‖ < ξ) := by rfl

/-- Unfolding equivalence for `emHasConverged`. -/
@[simp, grind =] theorem emHasConverged_iff [SeminormedAddCommGroup Θ] {ξ : ℝ}
    {θ_curr θ_next : Θ} : emHasConverged ξ θ_curr θ_next ↔ ‖θ_curr - θ_next‖ < ξ := by
  exact Iff.rfl

/-- At a fixed point, `emHasConverged ξ θ θ` holds for any $\xi > 0$. -/
theorem emHasConverged_self [SeminormedAddCommGroup Θ] {ξ : ℝ} (hξ : 0 < ξ) (θ : Θ) :
    emHasConverged ξ θ θ := by simpa [emHasConverged_def] using hξ

/-- Negation of `emHasConverged` gives $\xi \le \|\theta^t - \theta^{t+1}\|$. -/
theorem not_emHasConverged_iff [SeminormedAddCommGroup Θ] {ξ : ℝ} {θ_curr θ_next : Θ} :
    ¬ emHasConverged ξ θ_curr θ_next ↔ ξ ≤ ‖θ_curr - θ_next‖ := not_lt

/-! ### 4. Product-Simplex Algebraic Expansion in the Proof of Proposition 1 -/

/-- Joint sample tuple weight $\prod_{j \in [K]} p_{s_j}^{n,\varsigma_j^n}$ for $s \in [S]^K$. -/
def tupleSampleWeight {K S : ℕ} (p : Fin K → Fin S → ℝ) (s : Fin K → Fin S) : ℝ :=
  ∏ j : Fin K, p j (s j)

/-- Function-level definitional expansion of `tupleSampleWeight`. -/
theorem tupleSampleWeight_def {K S : ℕ} (p : Fin K → Fin S → ℝ) :
    tupleSampleWeight p = fun s ↦ ∏ j : Fin K, p j (s j) := by rfl

/-- Pointwise evaluation of `tupleSampleWeight`. -/
@[simp, grind =] theorem tupleSampleWeight_apply {K S : ℕ} (p : Fin K → Fin S → ℝ)
    (s : Fin K → Fin S) : tupleSampleWeight p s = ∏ j : Fin K, p j (s j) := by rfl

/-- Nonnegativity of `tupleSampleWeight p s` when marginal weights `p j s'` are nonnegative. -/
theorem tupleSampleWeight_nonneg {K S : ℕ} {p : Fin K → Fin S → ℝ} (hp : ∀ j s', 0 ≤ p j s')
    (s : Fin K → Fin S) : 0 ≤ tupleSampleWeight p s := Finset.prod_nonneg fun j _ ↦ hp j (s j)

/-- The sum of `tupleSampleWeight p s` over $[S]^K$ factors as $\prod_j \sum_{s'} p_j(s')$. -/
theorem sum_tupleSampleWeight_eq_prod_sum {K S : ℕ} (p : Fin K → Fin S → ℝ) :
    ∑ s : (Fin K → Fin S), tupleSampleWeight p s = ∏ j : Fin K, ∑ s' : Fin S, p j s' :=
  (Fintype.prod_sum p).symm

/-- When each `p j` sums to $1$, `tupleSampleWeight p` sums to $1$ over $[S]^K$. -/
theorem sum_tupleSampleWeight_eq_one {K S : ℕ} {p : Fin K → Fin S → ℝ}
    (hp : ∀ j : Fin K, ∑ s' : Fin S, p j s' = 1) :
    ∑ s : (Fin K → Fin S), tupleSampleWeight p s = 1 := by
  rw [sum_tupleSampleWeight_eq_prod_sum]; exact Finset.prod_eq_one fun j _ ↦ hp j

/-- Nonnegative marginal weights summing to $1$ induce a simplex weight on $[S]^K$. -/
theorem isSimplexWeightOn_tupleSampleWeight {K S : ℕ} {p : Fin K → Fin S → ℝ}
    (hp_nonneg : ∀ j s', 0 ≤ p j s') (hp_sum : ∀ j : Fin K, ∑ s' : Fin S, p j s' = 1) :
    (Finset.univ : Finset (Fin K → Fin S)).IsSimplexWeightOn (tupleSampleWeight p) :=
  ⟨fun s _ ↦ tupleSampleWeight_nonneg hp_nonneg s, sum_tupleSampleWeight_eq_one hp_sum⟩

/-- Marginalization of `tupleSampleWeight p` over $\{s \in [S]^K \mid s_i = s_0\}$. -/
theorem sum_tupleSampleWeight_filter_eq_prod_erase_mul {K S : ℕ} (p : Fin K → Fin S → ℝ)
    (i : Fin K) (s₀ : Fin S) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin K → Fin S ↦ s i = s₀), tupleSampleWeight p s =
      (∏ j ∈ Finset.univ.erase i, ∑ s' : Fin S, p j s') * p i s₀ := by
  let q' : Fin K → Fin S → ℝ := fun j x ↦
    if j = i then (if x = s₀ then p i s₀ else 0) else p j x
  have hpt (s : Fin K → Fin S) :
      (if s i = s₀ then tupleSampleWeight p s else 0) = ∏ j : Fin K, q' j (s j) := by
    rw [tupleSampleWeight_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ q' j (s j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ p j (s j)) (Finset.mem_univ i),
      show ∏ j ∈ Finset.univ.erase i, q' j (s j) = ∏ j ∈ Finset.univ.erase i, p j (s j) from
        Finset.prod_congr rfl fun j hj ↦ by simp [q', Finset.ne_of_mem_erase hj]]
    by_cases hs : s i = s₀ <;> simp [q', hs]
  rw [Finset.sum_filter]; simp_rw [hpt, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ x : Fin S, q' j x) (Finset.mem_univ i),
    show ∑ x : Fin S, q' i x = p i s₀ by simp [q'], mul_comm]
  exact congrArg (· * p i s₀) (Finset.prod_congr rfl fun j hj ↦
    Finset.sum_congr rfl fun x _ ↦ by simp [q', Finset.ne_of_mem_erase hj])

/-- Summing `tupleSampleWeight p s` over $\{s \in [S]^K \mid s_i = s_0\}$ recovers $p_i(s_0)$. -/
theorem sum_tupleSampleWeight_filter_eq {K S : ℕ} {p : Fin K → Fin S → ℝ}
    (hp : ∀ j : Fin K, ∑ s' : Fin S, p j s' = 1) (i : Fin K) (s₀ : Fin S) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin K → Fin S ↦ s i = s₀), tupleSampleWeight p s =
      p i s₀ := by
  rw [sum_tupleSampleWeight_filter_eq_prod_erase_mul, Finset.prod_eq_one fun j _ ↦ hp j, one_mul]

/-- Intermediate factorization $p_i(s_0) v = v (\prod_{j \ne i} \sum_{s'} p_j(s')) p_i(s_0)$. -/
theorem mul_log_eq_mul_prod_erase_sum {K S : ℕ} {p : Fin K → Fin S → ℝ}
    (hp : ∀ j : Fin K, ∑ s' : Fin S, p j s' = 1) (i : Fin K) (s₀ : Fin S) (val : ℝ) :
    p i s₀ * val = val * (∏ j ∈ Finset.univ.erase i, ∑ s' : Fin S, p j s') * p i s₀ := by
  rw [Finset.prod_eq_one fun j _ ↦ hp j, mul_one, mul_comm]

/-- Fiber expansion identity $p_i(s_0) v = v \sum_{s \in [S]^K,\, s_i = s_0} \prod_j p_j(s_j)$. -/
theorem mul_log_eq_sum_tupleSampleWeight_filter {K S : ℕ} {p : Fin K → Fin S → ℝ}
    (hp : ∀ j : Fin K, ∑ s' : Fin S, p j s' = 1) (i : Fin K) (s₀ : Fin S) (val : ℝ) :
    p i s₀ * val = val * ∑ s ∈ Finset.univ.filter (fun s : Fin K → Fin S ↦ s i = s₀),
      tupleSampleWeight p s := by
  rw [sum_tupleSampleWeight_filter_eq hp, mul_comm]

/-- Connected-pair product-simplex identity: $C = C \sum_{s \in [S]^K} \prod_j p_j(s_j)$. -/
theorem connectedLogProb_eq_mul_sum_tupleSampleWeight {K S : ℕ} {p : Fin K → Fin S → ℝ}
    (hp : ∀ j : Fin K, ∑ s' : Fin S, p j s' = 1) (C : ℝ) :
    C = C * ∑ s : (Fin K → Fin S), tupleSampleWeight p s := by
  rw [sum_tupleSampleWeight_eq_one hp, mul_one]

/-- Complete-tuple expansion of $\widehat{R}$ over $s \in \mathcal{S}^n = [S]^{K_n}$. -/
theorem sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight (P : Θ → L → L → ℝ) {N S : ℕ}
    (σ1 : Fin N → List (L × L)) (K : Fin N → ℕ) (γ : ∀ n, Fin (K n) → Fin S → List L)
    (p : ∀ n, Fin (K n) → Fin S → ℝ) (hp : ∀ n (i : Fin (K n)), ∑ s : Fin S, p n i s = 1)
    (θ : Θ) :
    sampledExpectedLogLikelihood P σ1 K γ p θ =
      ∑ n : Fin N, ∑ s : (Fin (K n) → Fin S), tupleSampleWeight (p n) s *
        (((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum +
          ∑ i : Fin (K n), Real.log (pathChoiceProb (P θ) (γ n i (s i)))) := by
  rw [sampledExpectedLogLikelihood_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconst : ∑ s : (Fin (K n) → Fin S), tupleSampleWeight (p n) s *
      ((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum =
      ((σ1 n).map (fun pair ↦ Real.log (P θ pair.1 pair.2))).sum := by
    rw [← Finset.sum_mul, sum_tupleSampleWeight_eq_one (hp n), one_mul]
  have hgap : ∑ s : (Fin (K n) → Fin S), ∑ i : Fin (K n),
      tupleSampleWeight (p n) s * Real.log (pathChoiceProb (P θ) (γ n i (s i))) =
      ∑ i : Fin (K n), ∑ s₀ : Fin S,
        p n i s₀ * Real.log (pathChoiceProb (P θ) (γ n i s₀)) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (K n) → Fin S)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin (K n) → Fin S ↦ s i)]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [← sum_tupleSampleWeight_filter_eq (hp n) i s₀, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hconst, hgap]

/-- Complete-path tuple expansion of $\widehat{R}$ via `stitchIncompletePath`. -/
theorem sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight_stitch [DecidableEq L]
    (net : RouteNetwork L) (P : Θ → L → L → ℝ) {N S : ℕ} (σ : Fin N → List L)
    (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hp : ∀ n i, ∑ s : Fin S, p n i s = 1)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (θ : Θ) (hpos_conn : ∀ n, ∀ pair ∈ connectedLinkPairs net (σ n), 0 < P θ pair.1 pair.2)
    (hpos_gap : ∀ n i s, ∀ pair ∈ pathTransitionPairs (γ n i s), 0 < P θ pair.1 pair.2) :
    sampledExpectedLogLikelihood P (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ =
      ∑ n : Fin N, ∑ s : (Fin (unconnectedLinkPairs net (σ n)).length → Fin S),
        tupleSampleWeight (p n) s * Real.log (pathChoiceProb (P θ)
          (stitchIncompletePath net (σ n) (fun i ↦ γ n i (s i)))) := by
  rw [sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight P _ _ γ p hp θ]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [log_pathChoiceProb_stitchIncompletePath net (P θ) (fun i ↦ γ n i (s i))
    (fun i ↦ hhead_gap n i (s i)) (fun i ↦ hlast_gap n i (s i)) (hpos_conn n)
    (fun i pair hpair ↦ hpos_gap n i (s i) pair hpair)]

/-- Stitched tuple expansion of $\widehat{R}$ for `rlLinkProb`. -/
theorem sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight_completePath [DecidableEq L]
    (net : RouteNetwork L) (v : Θ → L → L → ℝ) (μ : ℝ) (V : Θ → L → ℝ) {N S : ℕ}
    (σ : Fin N → List L)
    (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hp : ∀ n i, ∑ s : Fin S, p n i s = 1)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s)) (θ : Θ) :
    sampledExpectedLogLikelihood (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ =
      ∑ n : Fin N, ∑ s : (Fin (unconnectedLinkPairs net (σ n)).length → Fin S),
        tupleSampleWeight (p n) s * Real.log (pathChoiceProb (rlLinkProb net (v θ) μ (V θ))
          (stitchIncompletePath net (σ n) (fun i ↦ γ n i (s i)))) := by
  rw [sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight _ _ _ γ p hp θ]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [log_pathChoiceProb_rlLinkProb_stitchIncompletePath net (v θ) μ (V θ)
    (fun i ↦ γ n i (s i)) (fun i ↦ hhead_gap n i (s i)) (fun i ↦ hlast_gap n i (s i))
    (fun i ↦ hcomp_gap n i (s i))]

end

end Papers.arxiv_2204_12992

