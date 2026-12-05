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

public import Papers.arxiv_2212_14334.BipartiteReduction
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Algorithms.Sorting.Counting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacitated Vertex-Weighted Assignment Problem (CVWAP) and Greedy 1/2-Approximation

This module formalizes Section 3.1 (`main.tex:316-318`, `main.tex:504-553`) of Jakub Łącki,
Vahab Mirrokni, and Christian Sohler, *Constant Approximation for Normalized Modularity and
Associations Clustering* (`arXiv:2212.14334`).

## Main definitions

- `cvwapEdges`, `IsValidCVWAP`, `cvwapValue`, `cvwapOptValue`: edge-set formulation of CVWAP
  (matching `main.tex:507-511`).
- `starClusteringOfCVWAP`: conversion from valid CVWAP edge sets to restricted star partial
  clusterings.
- `countingSortPassM`, `radixSortM`: LSD radix sort in `Cslib.Algorithms.Lean.TimeM` built on
  `Cslib.Algorithms.CountingSort`.
- `greedyCVWAPScan`, `greedyCVWAPScanM`, `greedyCVWAPMergeSortM`, `greedyCVWAPRadixSortM`:
  greedy `1/2`-approximate CVWAP algorithms with `O(|V| + |E| log |V|)` comparison-sort
  (`Cslib.Algorithms.Lean.TimeM.mergeSort`) and `O(d * (|V| + |E|))` radix-sort backends.

## Main results

- `cvwapValue_compare_starClustering`: two-sided comparison
  `v(𝒞) ≤ Q_w^0(𝒞) ≤ 3 v(𝒞)` (`main.tex:749-754`).
- `exists_validCVWAP_of_starClustering`: extraction of a valid CVWAP solution from a star
  partial clustering (`main.tex:753-756`).
- `greedyCVWAPScan_half_approx`: Lemma `cvwapapx` (`main.tex:518-553`), showing that scanning
  edges in nondecreasing `w(s) + w(t)` order yields a `1/2`-approximate CVWAP solution.
- `greedyCVWAPMergeSortM_correct` and `greedyCVWAPRadixSortM_correct`: correctness and exact
  `TimeM ℕ` time complexity bounds for general and polynomially bounded integer vertex weights.
-/

public section

namespace Papers.arxiv_2212_14334

open Finset SimpleGraph Cslib.Algorithms.Lean

section CVWAPDefs

variable {V : Type*}

/-- Directed cross-edges `(s, t) ∈ S × T` of a bipartite graph `H`. -/
noncomputable def cvwapEdges (H : SimpleGraph V) (S T : Finset V) : Finset (V × V) := by
  classical
  exact (S ×ˢ T).filter (fun e ↦ H.Adj e.1 e.2)

/-- Membership criterion for `cvwapEdges H S T`. -/
lemma mem_cvwapEdges_iff (H : SimpleGraph V) (S T : Finset V) (e : V × V) :
    e ∈ cvwapEdges H S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ H.Adj e.1 e.2 := by
  classical
  simp [cvwapEdges, and_assoc]

/-- For a bipartite split `(S, T)` of `H`, `|cvwapEdges H S T| = edgeCard H`. -/
lemma card_cvwapEdges_eq_edgeCard [Fintype V] {H : SimpleGraph V} {S T : Finset V}
    (hsplit : IsBipartiteSplit H S T) :
    (cvwapEdges H S T).card = edgeCard H := by
  classical
  obtain ⟨hdisj, _, hadj_split⟩ := (isBipartiteSplit_iff H S T).mp hsplit
  rw [edgeCard_eq_card_edgeFinset]
  have hmap : H.edgeFinset = (cvwapEdges H S T).image (fun e ↦ s(e.1, e.2)) := by
    ext e
    rw [mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro huv
        rcases hadj_split u v huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
        · exact ⟨(u, v), (mem_cvwapEdges_iff H S T (u, v)).mpr ⟨huS, hvT, huv⟩, rfl⟩
        · exact ⟨(v, u), (mem_cvwapEdges_iff H S T (v, u)).mpr ⟨hvS, huT, huv.symm⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨s, t⟩, hst, hmk⟩
        obtain ⟨_, _, hadj⟩ := (mem_cvwapEdges_iff H S T (s, t)).mp hst
        rw [← hmk]
        exact hadj
  rw [hmap, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨hs₁, _, _⟩ := (mem_cvwapEdges_iff H S T e₁).mp he₁
  obtain ⟨_, ht₂, _⟩ := (mem_cvwapEdges_iff H S T e₂).mp he₂
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exfalso
    exact Finset.disjoint_left.mp hdisj hs₁ (h1 ▸ ht₂)

/-- A subset `M ⊆ cvwapEdges H S T` is a valid CVWAP solution if every `t ∈ T` has at most one
incident edge in `M` and every `s ∈ S` has total assigned `T`-weight at most `2 w(s)`. -/
def IsValidCVWAP [DecidableEq V] (H : SimpleGraph V) (w : V → ℝ) (S T : Finset V)
    (M : Finset (V × V)) : Prop :=
  M ⊆ cvwapEdges H S T ∧
    (∀ t ∈ T, (M.filter (fun e ↦ e.2 = t)).card ≤ 1) ∧
    (∀ s ∈ S, ∑ e ∈ M.filter (fun e ↦ e.1 = s), w e.2 ≤ 2 * w s)

/-- Objective value `v(M) = ∑ (s, t) ∈ M, 2 / (3 w(s))` of a CVWAP edge set `M`. -/
noncomputable def cvwapValue (w : V → ℝ) (M : Finset (V × V)) : ℝ :=
  ∑ e ∈ M, 2 / (3 * w e.1)

/-- Explicit sum formula for `cvwapValue`. -/
lemma cvwapValue_eq (w : V → ℝ) (M : Finset (V × V)) :
    cvwapValue w M = ∑ e ∈ M, 2 / (3 * w e.1) := by rfl

/-- Optimal CVWAP value over all valid solutions `M`. -/
noncomputable def cvwapOptValue [DecidableEq V] (H : SimpleGraph V) (w : V → ℝ)
    (S T : Finset V) : ℝ :=
  sSup {r : ℝ | ∃ M : Finset (V × V), IsValidCVWAP H w S T M ∧ cvwapValue w M = r}

/-- The empty edge set is a valid CVWAP solution under positive weights. -/
lemma isValidCVWAP_empty [DecidableEq V] (H : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 < w v) (S T : Finset V) :
    IsValidCVWAP H w S T ∅ := by
  refine ⟨Finset.empty_subset _, by simp, fun s _ ↦ ?_⟩
  simp only [Finset.filter_empty, Finset.sum_empty]
  linarith [hw s]

/-- Any subset of a valid CVWAP solution is valid under positive weights. -/
lemma isValidCVWAP_subset [DecidableEq V] {H : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V}
    {M₁ M₂ : Finset (V × V)} (hsub : M₁ ⊆ M₂) (hM₂ : IsValidCVWAP H w S T M₂) :
    IsValidCVWAP H w S T M₁ := by
  refine ⟨hsub.trans hM₂.1, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hM₂.2.1 t ht)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
      fun e _ _ ↦ (hw e.2).le).trans (hM₂.2.2 s hs)

/-- The set of CVWAP values over valid solutions is finite. -/
private lemma finite_cvwapValues [DecidableEq V] (H : SimpleGraph V) (w : V → ℝ)
    (S T : Finset V) :
    ({r : ℝ | ∃ M : Finset (V × V), IsValidCVWAP H w S T M ∧ cvwapValue w M = r}).Finite := by
  refine ((cvwapEdges H S T).powerset.finite_toSet.image (cvwapValue w)).subset ?_
  rintro r ⟨M, hM, rfl⟩
  exact ⟨M, Finset.mem_powerset.mpr hM.1, rfl⟩

/-- Every valid CVWAP solution has value at most `cvwapOptValue`. -/
lemma cvwapValue_le_opt [DecidableEq V] {H : SimpleGraph V} {w : V → ℝ} {S T : Finset V}
    {M : Finset (V × V)} (hM : IsValidCVWAP H w S T M) :
    cvwapValue w M ≤ cvwapOptValue H w S T :=
  le_csSup (finite_cvwapValues H w S T).bddAbove ⟨M, hM, rfl⟩

/-- Every CVWAP instance admits an optimal valid solution attaining `cvwapOptValue`. -/
theorem exists_optCVWAP [DecidableEq V] (H : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (S T : Finset V) :
    ∃ M : Finset (V × V), IsValidCVWAP H w S T M ∧ cvwapValue w M = cvwapOptValue H w S T := by
  have hne : ({r : ℝ | ∃ M', IsValidCVWAP H w S T M' ∧ cvwapValue w M' = r}).Nonempty :=
    ⟨cvwapValue w ∅, ∅, isValidCVWAP_empty H hw S T, rfl⟩
  exact Set.Nonempty.csSup_mem hne (finite_cvwapValues H w S T)

/-- `cvwapValue` is nonnegative under positive weights. -/
lemma cvwapValue_nonneg {w : V → ℝ} (hw : ∀ v, 0 < w v) (M : Finset (V × V)) :
    0 ≤ cvwapValue w M :=
  Finset.sum_nonneg fun e _ ↦ by have := hw e.1; positivity

/-- Convert a valid CVWAP edge set `M` into a restricted star partial clustering (one cluster
`C_s = {s} ∪ {t | (s, t) ∈ M}` for each `s ∈ S`). -/
def starClusteringOfCVWAP [DecidableEq V] {H : SimpleGraph V} {w : V → ℝ}
    {S T : Finset V} (hsplit : IsBipartiteSplit H S T) {M : Finset (V × V)}
    (hM : IsValidCVWAP H w S T M) :
    PartialClustering V where
  parts := S.image (fun s ↦ insert s ((M.filter (fun e ↦ e.1 = s)).image Prod.snd))
  pairwiseDisjoint := by
    have hdisjST : Disjoint S T := ((isBipartiteSplit_iff H S T).mp hsplit).1
    intro A hA B hB hAB
    change Disjoint A B
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hB
    have hsne : s₁ ≠ s₂ := fun h ↦ hAB (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
      rcases Finset.mem_insert.mp hx₂ with h2 | hx₂'
    · exact hsne h2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx₂'
      have heT := ((mem_cvwapEdges_iff H S T e).mp (hM.1 (Finset.mem_filter.mp he).1)).2.1
      exact Finset.disjoint_left.mp hdisjST hs₁ heT
    · obtain ⟨e, he, hxe⟩ := Finset.mem_image.mp hx₁'
      have heT := ((mem_cvwapEdges_iff H S T e).mp (hM.1 (Finset.mem_filter.mp he).1)).2.1
      exact Finset.disjoint_left.mp hdisjST hs₂ (h2 ▸ hxe ▸ heT)
    · obtain ⟨e₁, he₁, hxe₁⟩ := Finset.mem_image.mp hx₁'
      obtain ⟨e₂, he₂, hxe₂⟩ := Finset.mem_image.mp hx₂'
      obtain ⟨he₁M, he₁s⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂M, he₂s⟩ := Finset.mem_filter.mp he₂
      have htT : x ∈ T :=
        hxe₁ ▸ ((mem_cvwapEdges_iff H S T e₁).mp (hM.1 he₁M)).2.1
      have hcard1 := hM.2.1 x htT
      have hmem1 : e₁ ∈ M.filter (fun e ↦ e.2 = x) := Finset.mem_filter.mpr ⟨he₁M, hxe₁⟩
      have hmem2 : e₂ ∈ M.filter (fun e ↦ e.2 = x) := Finset.mem_filter.mpr ⟨he₂M, hxe₂⟩
      have heq : e₁ = e₂ := Finset.card_le_one.mp hcard1 e₁ hmem1 e₂ hmem2
      exact hsne (he₁s.symm.trans ((congrArg Prod.fst heq).trans he₂s))
  nonempty_of_mem := by
    intro C hC
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨s, Finset.mem_insert_self _ _⟩

/-- Two-sided comparison (`main.tex:749-754`): for any valid CVWAP solution `M`,
`v(M) ≤ Q_w^0(starClusteringOfCVWAP M) ≤ 3 v(M)`. -/
theorem cvwapValue_compare_starClustering [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {w : V → ℝ} (hw : ∀ v, 0 < w v) {S T : Finset V} (hsplit : IsBipartiteSplit H S T)
    {M : Finset (V × V)} (hM : IsValidCVWAP H w S T M) :
    cvwapValue w M ≤ partialClusteringQuality H w (starClusteringOfCVWAP hsplit hM) ∧
      partialClusteringQuality H w (starClusteringOfCVWAP hsplit hM) ≤ 3 * cvwapValue w M := by
  obtain ⟨hdisjST, _, hadj_split⟩ := (isBipartiteSplit_iff H S T).mp hsplit
  let cl (s : V) : Finset V := insert s ((M.filter (fun e ↦ e.1 = s)).image Prod.snd)
  have hcl_inj : Set.InjOn cl (S : Set V) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁_in : s₁ ∈ cl s₂ := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hs₁_in with h | h
    · exact h
    · obtain ⟨e, he, hse⟩ := Finset.mem_image.mp h
      have heT := ((mem_cvwapEdges_iff H S T e).mp (hM.1 (Finset.mem_filter.mp he).1)).2.1
      exact absurd (hse ▸ heT) (Finset.disjoint_left.mp hdisjST hs₁)
  have hM_part : cvwapValue w M =
      ∑ s ∈ S, 2 * ((M.filter (fun e ↦ e.1 = s)).card : ℝ) / (3 * w s) := by
    rw [cvwapValue_eq]
    have hdisj : Set.PairwiseDisjoint (S : Set V) (fun s ↦ M.filter (fun e ↦ e.1 = s)) := by
      intro s₁ _ s₂ _ hne
      change Disjoint (M.filter (fun e ↦ e.1 = s₁)) (M.filter (fun e ↦ e.1 = s₂))
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbiU : S.biUnion (fun s ↦ M.filter (fun e ↦ e.1 = s)) = M := by
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, he⟩; exact (Finset.mem_filter.mp he).1
      · intro he
        exact ⟨e.1, ((mem_cvwapEdges_iff H S T e).mp (hM.1 he)).1, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    conv_lhs => rw [← hbiU]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcongr : ∑ e ∈ M.filter (fun e ↦ e.1 = s), 2 / (3 * w e.1) =
        ∑ _e ∈ M.filter (fun e ↦ e.1 = s), 2 / (3 * w s) :=
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  have hQ_eq : partialClusteringQuality H w (starClusteringOfCVWAP hsplit hM) =
      ∑ s ∈ S, clusterQuality H w (cl s) := by
    rw [partialClusteringQuality_eq]
    exact Finset.sum_image hcl_inj
  have hterm : ∀ s ∈ S,
      2 * ((M.filter (fun e ↦ e.1 = s)).card : ℝ) / (3 * w s) ≤ clusterQuality H w (cl s) ∧
        clusterQuality H w (cl s) ≤
          3 * (2 * ((M.filter (fun e ↦ e.1 = s)).card : ℝ) / (3 * w s)) := by
    intro s hs
    let Ms := M.filter (fun e ↦ e.1 = s)
    let Ts := Ms.image Prod.snd
    have hsnd_inj : Set.InjOn Prod.snd (Ms : Set (V × V)) := by
      intro e₁ h₁ e₂ h₂ h2
      exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h2
    have hTs_card : Ts.card = Ms.card := Finset.card_image_of_injOn hsnd_inj
    have hs_not_Ts : s ∉ Ts := by
      intro hmem
      obtain ⟨e, he, hse⟩ := Finset.mem_image.mp hmem
      have heT := ((mem_cvwapEdges_iff H S T e).mp (hM.1 (Finset.mem_filter.mp he).1)).2.1
      exact Finset.disjoint_left.mp hdisjST hs (hse ▸ heT)
    have hinner : (innerEdges H (cl s)).card = Ms.card := by
      have heq : innerEdges H (cl s) = Ts.image (fun t ↦ s(s, t)) := by
        ext e
        rw [mem_innerEdges_iff, Finset.mem_image]
        induction e using Sym2.ind with
        | _ u v =>
          constructor
          · rintro ⟨huv, hall⟩
            have hu := hall u (Sym2.mem_mk_left u v)
            have hv := hall v (Sym2.mem_mk_right u v)
            have hcl_S : ∀ x ∈ cl s, x ∈ S → x = s := by
              intro x hx hxS
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · rfl
              · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx'
                have heT :=
                  ((mem_cvwapEdges_iff H S T e').mp (hM.1 (Finset.mem_filter.mp he').1)).2.1
                exact absurd hxS (Finset.disjoint_right.mp hdisjST heT)
            have hcl_T : ∀ x ∈ cl s, x ∈ T → x ∈ Ts := by
              intro x hx hxT
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact absurd hxT (Finset.disjoint_left.mp hdisjST hs)
              · exact hx'
            rcases hadj_split u v huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
            · exact ⟨v, hcl_T v hv hvT, by rw [hcl_S u hu huS]⟩
            · exact ⟨u, hcl_T u hu huT, by rw [hcl_S v hv hvS, Sym2.eq_swap]⟩
          · rintro ⟨t, ht, hmk⟩
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp ht
            obtain ⟨he'M, he's⟩ := Finset.mem_filter.mp he'
            have hadj := ((mem_cvwapEdges_iff H S T e').mp (hM.1 he'M)).2.2
            rw [he's] at hadj
            rw [← hmk]
            refine ⟨hadj, fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd he')
      rw [heq, Finset.card_image_of_injOn, hTs_card]
      intro t₁ _ t₂ _ h12
      rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hw_cl : weightSum w (cl s) = w s + ∑ e ∈ Ms, w e.2 := by
      rw [weightSum_eq]
      change ∑ x ∈ insert s Ts, w x = _
      rw [Finset.sum_insert hs_not_Ts, Finset.sum_image hsnd_inj]
    have hw_lo : w s ≤ weightSum w (cl s) := by
      rw [hw_cl]
      have : 0 ≤ ∑ e ∈ Ms, w e.2 := Finset.sum_nonneg fun e _ ↦ (hw e.2).le
      linarith
    have hw_hi : weightSum w (cl s) ≤ 3 * w s := by
      rw [hw_cl]
      have hcap := hM.2.2 s hs
      linarith
    have hws_pos : 0 < w s := hw s
    have hwcl_pos : 0 < weightSum w (cl s) := lt_of_lt_of_le hws_pos hw_lo
    rw [clusterQuality_eq, hinner]
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) hwcl_pos hw_hi
    · have hrew : 3 * (2 * (Ms.card : ℝ) / (3 * w s)) = 2 * (Ms.card : ℝ) / w s := by
        field_simp [hws_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left (by positivity) hws_pos hw_lo
  rw [hM_part, hQ_eq, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun s hs ↦ (hterm s hs).1,
    Finset.sum_le_sum fun s hs ↦ (hterm s hs).2⟩

/-- Extract the edge set of a restricted star partial clustering `P` (where each `C ∈ P` has
`|C ∩ S| = 1`, `w(C ∩ T) ≤ 2 w(C ∩ S)`, and every `t ∈ C ∩ T` is adjacent to the center in
`C ∩ S`), producing a valid CVWAP solution `M` with `Q_w^0(P) ≤ 3 v(M)`. -/
theorem exists_validCVWAP_of_starClustering [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {w : V → ℝ} (hw : ∀ v, 0 < w v) {S T : Finset V} (hsplit : IsBipartiteSplit H S T)
    {P : PartialClustering V}
    (hS : ∀ C ∈ P.parts, (C ∩ S).card = 1)
    (hwt : ∀ C ∈ P.parts, weightSum w (C ∩ T) ≤ 2 * weightSum w (C ∩ S))
    (hadj : ∀ C ∈ P.parts, ∀ s ∈ C ∩ S, ∀ t ∈ C ∩ T, H.Adj s t) :
    ∃ M : Finset (V × V), IsValidCVWAP H w S T M ∧
      partialClusteringQuality H w P ≤ 3 * cvwapValue w M := by
  have hadj_split := ((isBipartiteSplit_iff H S T).mp hsplit).2.2
  let edgeOf (C : Finset V) : Finset (V × V) := (C ∩ S) ×ˢ (C ∩ T)
  let M : Finset (V × V) := P.parts.biUnion edgeOf
  have hdisj : Set.PairwiseDisjoint (P.parts : Set (Finset V)) edgeOf := by
    intro C₁ h₁ C₂ h₂ hne
    change Disjoint (edgeOf C₁) (edgeOf C₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Finset.disjoint_left.mp (P.disjoint_of_ne h₁ h₂ hne)
      (Finset.mem_inter.mp (Finset.mem_product.mp he₁).1).1
      (Finset.mem_inter.mp (Finset.mem_product.mp he₂).1).1
  have hM_valid : IsValidCVWAP H w S T M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hs, ht⟩ := Finset.mem_product.mp heC
      exact (mem_cvwapEdges_iff H S T e).mpr
        ⟨(Finset.mem_inter.mp hs).2, (Finset.mem_inter.mp ht).2, hadj C hC e.1 hs e.2 ht⟩
    · intro t _
      refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ ?_
      obtain ⟨he₁M, he₁t⟩ := Finset.mem_filter.mp h₁
      obtain ⟨he₂M, he₂t⟩ := Finset.mem_filter.mp h₂
      obtain ⟨C₁, hC₁, he₁C⟩ := Finset.mem_biUnion.mp he₁M
      obtain ⟨C₂, hC₂, he₂C⟩ := Finset.mem_biUnion.mp he₂M
      have hv1 : e₁.2 ∈ C₁ := (Finset.mem_inter.mp (Finset.mem_product.mp he₁C).2).1
      have hv2 : e₁.2 ∈ C₂ := by
        rw [he₁t, ← he₂t]
        exact (Finset.mem_inter.mp (Finset.mem_product.mp he₂C).2).1
      have hCeq : C₁ = C₂ := P.eq_of_mem hC₁ hC₂ hv1 hv2
      subst hCeq
      have hs1 := (Finset.mem_product.mp he₁C).1
      have hs2 := (Finset.mem_product.mp he₂C).1
      have hseq : e₁.1 = e₂.1 := Finset.card_le_one.mp (hS C₁ hC₁).le e₁.1 hs1 e₂.1 hs2
      exact Prod.ext hseq (he₁t.trans he₂t.symm)
    · intro s hsS
      by_cases hex : ∃ C ∈ P.parts, s ∈ C
      · obtain ⟨C, hC, hsC⟩ := hex
        obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp (hS C hC)
        have hM_filt : M.filter (fun e ↦ e.1 = s) ⊆ ({s} : Finset V) ×ˢ (C ∩ T) := by
          intro e he
          obtain ⟨heM, hes⟩ := Finset.mem_filter.mp he
          obtain ⟨D, hD, heD⟩ := Finset.mem_biUnion.mp heM
          have hDC : D = C := P.eq_of_mem hD hC
            (hes ▸ (Finset.mem_inter.mp (Finset.mem_product.mp heD).1).1) hsC
          subst hDC
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hes, (Finset.mem_product.mp heD).2⟩
        have hsum_le : ∑ e ∈ M.filter (fun e ↦ e.1 = s), w e.2 ≤ weightSum w (C ∩ T) := by
          calc
            ∑ e ∈ M.filter (fun e ↦ e.1 = s), w e.2
                ≤ ∑ e ∈ ({s} : Finset V) ×ˢ (C ∩ T), w e.2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hM_filt fun e _ _ ↦ (hw e.2).le
            _ = weightSum w (C ∩ T) := by
                  rw [Finset.sum_product, Finset.sum_singleton, weightSum_eq]
        have hs_in_S : s ∈ C ∩ S := Finset.mem_inter.mpr ⟨hsC, hsS⟩
        have hCS_eq : C ∩ S = {s} := by
          have : s = s₀ := Finset.mem_singleton.mp (hs₀ ▸ hs_in_S)
          rw [hs₀, this]
        have hcap := hwt C hC
        rw [hCS_eq, weightSum_singleton] at hcap
        exact hsum_le.trans hcap
      · have hemp : M.filter (fun e ↦ e.1 = s) = ∅ := by
          ext e
          simp only [Finset.mem_filter, notMem_empty, iff_false, not_and]
          intro heM hes
          obtain ⟨D, hD, heD⟩ := Finset.mem_biUnion.mp heM
          exact hex ⟨D, hD, hes ▸ (Finset.mem_inter.mp (Finset.mem_product.mp heD).1).1⟩
        rw [hemp, Finset.sum_empty]
        linarith [hw s]
  refine ⟨M, hM_valid, ?_⟩
  rw [partialClusteringQuality_eq, cvwapValue_eq, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp (hS C hC)
  have hsC : s ∈ C := (Finset.mem_inter.mp (hs_eq ▸ Finset.mem_singleton_self s)).1
  have hsum_edge : 3 * ∑ e ∈ edgeOf C, 2 / (3 * w e.1) = 2 * ((C ∩ T).card : ℝ) / w s := by
    have hws_ne : w s ≠ 0 := (hw s).ne'
    change 3 * ∑ e ∈ (C ∩ S) ×ˢ (C ∩ T), 2 / (3 * w e.1) = _
    rw [hs_eq, Finset.sum_product, Finset.sum_singleton]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hws_ne]
  rw [hsum_edge, clusterQuality_eq]
  have hinner_le : (innerEdges H C).card ≤ (C ∩ T).card := by
    have hsub : innerEdges H C ⊆ (C ∩ T).image (fun t ↦ s(s, t)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨huv, huC, hvC⟩ := (mem_innerEdges_mk_iff H C u v).mp he
        rcases hadj_split u v huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
        · have hus : u = s := Finset.mem_singleton.mp (hs_eq ▸ Finset.mem_inter.mpr ⟨huC, huS⟩)
          exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hvC, hvT⟩, by rw [hus]⟩
        · have hvs : v = s := Finset.mem_singleton.mp (hs_eq ▸ Finset.mem_inter.mpr ⟨hvC, hvS⟩)
          exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨huC, huT⟩, by rw [hvs, Sym2.eq_swap]⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hwC_ge : w s ≤ weightSum w C := by
    rw [← weightSum_singleton w s]
    exact weightSum_mono hw (Finset.singleton_subset_iff.mpr hsC)
  have hinner_leR : ((innerEdges H C).card : ℝ) ≤ ((C ∩ T).card : ℝ) := by
    exact_mod_cast hinner_le
  calc
    2 * ((innerEdges H C).card : ℝ) / weightSum w C
        ≤ 2 * ((innerEdges H C).card : ℝ) / w s :=
          div_le_div_of_nonneg_left (by positivity) (hw s) hwC_ge
    _ ≤ 2 * ((C ∩ T).card : ℝ) / w s :=
          div_le_div_of_nonneg_right (by linarith) (hw s).le

end CVWAPDefs

section GreedyCVWAP

variable {V : Type*} [DecidableEq V]

/-- One greedy step for CVWAP: add edge `e = (s, t)` to `M` iff `t` has no incident edge in `M`
and adding `w(t)` does not exceed capacity `2 w(s)` at `s`. -/
noncomputable def greedyCVWAPStep (w : V → ℝ) (M : Finset (V × V)) (e : V × V) :
    Finset (V × V) := by
  classical
  exact if (M.filter (fun x ↦ x.2 = e.2)).card = 0 ∧
      (∑ x ∈ M.filter (fun x ↦ x.1 = e.1), w x.2) + w e.2 ≤ 2 * w e.1
    then insert e M
    else M

/-- Greedy CVWAP scan over a pre-sorted edge list `L` (left fold starting from `∅`). -/
noncomputable def greedyCVWAPScan (w : V → ℝ) (L : List (V × V)) : Finset (V × V) :=
  L.foldl (greedyCVWAPStep w) ∅

/-- `TimeM ℕ`-instrumented greedy CVWAP scan (1 step per edge in `L`). -/
noncomputable def greedyCVWAPScanM (w : V → ℝ) (L : List (V × V)) : TimeM ℕ (Finset (V × V)) := do
  TimeM.tick L.length
  pure (greedyCVWAPScan w L)

/-- Return value of `greedyCVWAPScanM`. -/
lemma ret_greedyCVWAPScanM (w : V → ℝ) (L : List (V × V)) :
    (greedyCVWAPScanM w L).ret = greedyCVWAPScan w L := by
  simp [greedyCVWAPScanM]

/-- Running time of `greedyCVWAPScanM` equals `L.length`. -/
lemma time_greedyCVWAPScanM (w : V → ℝ) (L : List (V × V)) :
    (greedyCVWAPScanM w L).time = L.length := by
  simp [greedyCVWAPScanM]

/-- Single greedy step preserves `IsValidCVWAP`. -/
private lemma isValidCVWAP_greedyCVWAPStep {H : SimpleGraph V} {w : V → ℝ}
    {S T : Finset V} {M : Finset (V × V)} (hM : IsValidCVWAP H w S T M)
    {e : V × V} (he : e ∈ cvwapEdges H S T) :
    IsValidCVWAP H w S T (greedyCVWAPStep w M e) := by
  classical
  unfold greedyCVWAPStep
  split_ifs with hcond
  · obtain ⟨ht0, hcap⟩ := hcond
    have he_not : e ∉ M := by
      intro hmem
      have hpos : 0 < (M.filter (fun x ↦ x.2 = e.2)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
      omega
    refine ⟨Finset.insert_subset he hM.1, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
    · by_cases hte : e.2 = t
      · rw [Finset.filter_insert]
        simp only [hte, ↓reduceIte]
        rw [Finset.card_insert_of_notMem]
        · rw [← hte, ht0]
        · intro hmem; exact he_not (Finset.mem_filter.mp hmem).1
      · rw [Finset.filter_insert]
        simp only [hte, ↓reduceIte]
        exact hM.2.1 t ht
    · by_cases hse : e.1 = s
      · rw [Finset.filter_insert]
        simp only [hse, ↓reduceIte]
        rw [Finset.sum_insert]
        · rw [← hse]; linarith
        · intro hmem; exact he_not (Finset.mem_filter.mp hmem).1
      · rw [Finset.filter_insert]
        simp only [hse, ↓reduceIte]
        exact hM.2.2 s hs
  · exact hM

/-- `greedyCVWAPScan` always returns a valid CVWAP solution when all edges of `L` lie in
`cvwapEdges H S T`. -/
theorem greedyCVWAPScan_valid {H : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {S T : Finset V} {L : List (V × V)} (hL : ∀ e ∈ L, e ∈ cvwapEdges H S T) :
    IsValidCVWAP H w S T (greedyCVWAPScan w L) := by
  unfold greedyCVWAPScan
  suffices ∀ (M : Finset (V × V)), IsValidCVWAP H w S T M →
      IsValidCVWAP H w S T (L.foldl (greedyCVWAPStep w) M) from
    this ∅ (isValidCVWAP_empty H hw S T)
  induction L with
  | nil => intro M hM; exact hM
  | cons e rest ih =>
    intro M hM
    exact ih (fun x hx ↦ hL x (List.mem_cons_of_mem e hx))
      (greedyCVWAPStep w M e) (isValidCVWAP_greedyCVWAPStep hM (hL e List.mem_cons_self))

/-- Loop invariant step for the `1/2`-approximation proof of greedy CVWAP (`main.tex:522-553`). -/
private lemma greedyCVWAP_invariant_step {H : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {S T : Finset V} {M O : Finset (V × V)} {e : V × V} {rest : List (V × V)}
    (he : e ∈ cvwapEdges H S T)
    (hdisj : Disjoint M O)
    (hvalid : IsValidCVWAP H w S T (M ∪ O))
    (hsub_O : ∀ x ∈ O, x ∈ e :: rest)
    (hsort : ∀ x ∈ rest, w e.1 + w e.2 ≤ w x.1 + w x.2) :
    ∃ O' ⊆ O,
      Disjoint (greedyCVWAPStep w M e) O' ∧
      IsValidCVWAP H w S T (greedyCVWAPStep w M e ∪ O') ∧
      (∀ x ∈ O', x ∈ rest) ∧
      cvwapValue w O - cvwapValue w O' ≤
        2 * (cvwapValue w (greedyCVWAPStep w M e) - cvwapValue w M) := by
  classical
  have hM_valid : IsValidCVWAP H w S T M :=
    isValidCVWAP_subset hw Finset.subset_union_left hvalid
  have hO_valid : IsValidCVWAP H w S T O :=
    isValidCVWAP_subset hw Finset.subset_union_right hvalid
  by_cases hcond : (M.filter (fun x ↦ x.2 = e.2)).card = 0 ∧
      (∑ x ∈ M.filter (fun x ↦ x.1 = e.1), w x.2) + w e.2 ≤ 2 * w e.1
  · have hstep : greedyCVWAPStep w M e = insert e M := by
      unfold greedyCVWAPStep; simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    have he_not_M : e ∉ M := by
      intro hmem
      have hpos : 0 < (M.filter (fun x ↦ x.2 = e.2)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
      omega
    have hval_M : cvwapValue w (insert e M) - cvwapValue w M = 2 / (3 * w e.1) := by
      rw [cvwapValue_eq, cvwapValue_eq, Finset.sum_insert he_not_M]
      ring
    by_cases heO : e ∈ O
    · refine ⟨O.erase e, Finset.erase_subset e O, ?_, ?_, ?_, ?_⟩
      · rw [hstep, Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase e O, hdisj.mono_right (Finset.erase_subset e O)⟩
      · rw [hstep]
        have hunion : insert e M ∪ O.erase e = M ∪ O := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hxe : x = e
          · subst hxe; simp [heO]
          · simp [hxe]
        rw [hunion]
        exact hvalid
      · intro x hx
        obtain ⟨hne, hxO⟩ := Finset.mem_erase.mp hx
        rcases List.mem_cons.mp (hsub_O x hxO) with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
      · rw [hstep, hval_M, cvwapValue_eq, cvwapValue_eq, ← Finset.add_sum_erase O _ heO]
        have hpos : 0 < 2 / (3 * w e.1) := by have := hw e.1; positivity
        linarith
    · let O_t := O.filter (fun x ↦ x.2 = e.2)
      let O_s := O.filter (fun x ↦ x.1 = e.1)
      have hOt_le : O_t.card ≤ 1 := hO_valid.2.1 e.2 ((mem_cvwapEdges_iff H S T e).mp he).2.1
      let rem_s : Finset (V × V) := if h : O_s.Nonempty then {h.choose} else ∅
      let rem : Finset (V × V) := O_t ∪ rem_s
      let O' : Finset (V × V) := O \ rem
      have hO_all_rest : ∀ x ∈ O, x ∈ rest := fun x hx ↦
        (List.mem_cons.mp (hsub_O x hx)).resolve_left (fun h ↦ heO (h ▸ hx))
      have hO'_sub : O' ⊆ O := Finset.sdiff_subset
      have hdisj' : Disjoint (insert e M) O' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun h ↦ heO (hO'_sub h), hdisj.mono_right hO'_sub⟩
      have hvalid' : IsValidCVWAP H w S T (insert e M ∪ O') := by
        refine ⟨Finset.union_subset (Finset.insert_subset he hM_valid.1) (hO'_sub.trans hO_valid.1),
          fun t ht ↦ ?_, fun s hs ↦ ?_⟩
        · by_cases hte : e.2 = t
          · subst hte
            have hfilt_eq : (insert e M ∪ O').filter (fun x ↦ x.2 = e.2) = {e} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | hxM) | hxO', hxt⟩
                · rfl
                · exfalso
                  have hpos : 0 < (M.filter (fun y ↦ y.2 = e.2)).card :=
                    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxM, hxt⟩⟩
                  omega
                · exfalso
                  obtain ⟨hxO, hx_not⟩ := Finset.mem_sdiff.mp hxO'
                  exact hx_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxO, hxt⟩))
              · rintro rfl
                exact ⟨Or.inl (Or.inl rfl), rfl⟩
            rw [hfilt_eq, Finset.card_singleton]
          · have hsub_t : (insert e M ∪ O').filter (fun x ↦ x.2 = t) ⊆
                (M ∪ O).filter (fun x ↦ x.2 = t) := by
              intro x hx
              obtain ⟨hxU, hxt⟩ := Finset.mem_filter.mp hx
              refine Finset.mem_filter.mpr ⟨?_, hxt⟩
              rcases Finset.mem_union.mp hxU with hx1 | hx2
              · rcases Finset.mem_insert.mp hx1 with rfl | hxM
                · exact absurd hxt hte
                · exact Finset.mem_union_left _ hxM
              · exact Finset.mem_union_right _ (hO'_sub hx2)
            exact (Finset.card_le_card hsub_t).trans (hvalid.2.1 t ht)
        · by_cases hse : e.1 = s
          · subst hse
            by_cases hOs_ne : O_s.Nonempty
            · let e₂ := hOs_ne.choose
              have he₂_mem : e₂ ∈ O_s := hOs_ne.choose_spec
              have he₂_O : e₂ ∈ O := (Finset.mem_filter.mp he₂_mem).1
              have he₂_s : e₂.1 = e.1 := (Finset.mem_filter.mp he₂_mem).2
              have he₂_rem : e₂ ∈ rem := Finset.mem_union_right _ (by simp [rem_s, hOs_ne, e₂])
              have he₂_not_O' : e₂ ∉ O' := fun h ↦ (Finset.mem_sdiff.mp h).2 he₂_rem
              have he₂_not_M : e₂ ∉ M := Finset.disjoint_right.mp hdisj he₂_O
              have hw_le : w e.2 ≤ w e₂.2 := by
                have hs := hsort e₂ (hO_all_rest e₂ he₂_O)
                rw [he₂_s] at hs
                linarith
              have hsub_s : (insert e M ∪ O').filter (fun x ↦ x.1 = e.1) ⊆
                  insert e (((M ∪ O).filter (fun x ↦ x.1 = e.1)).erase e₂) := by
                intro x hx
                obtain ⟨hxU, hxs⟩ := Finset.mem_filter.mp hx
                rcases Finset.mem_union.mp hxU with hx1 | hx2
                · rcases Finset.mem_insert.mp hx1 with rfl | hxM
                  · exact Finset.mem_insert_self _ _
                  · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨fun h ↦ he₂_not_M (h ▸ hxM),
                        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxM, hxs⟩⟩)
                · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                    ⟨fun h ↦ he₂_not_O' (h ▸ hx2),
                      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (hO'_sub hx2), hxs⟩⟩)
              have he_not_er : e ∉ ((M ∪ O).filter (fun x ↦ x.1 = e.1)).erase e₂ := by
                intro hmem
                have hU := (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).1
                rcases Finset.mem_union.mp hU with hM' | hO'
                · exact he_not_M hM'
                · exact heO hO'
              have he₂_in_MO : e₂ ∈ (M ∪ O).filter (fun x ↦ x.1 = e.1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_union_right _ he₂_O, he₂_s⟩
              have hsum_MO := hvalid.2.2 e.1 hs
              have hsum_er :
                  w e₂.2 + ∑ x ∈ ((M ∪ O).filter (fun x ↦ x.1 = e.1)).erase e₂, w x.2 =
                    ∑ x ∈ (M ∪ O).filter (fun x ↦ x.1 = e.1), w x.2 :=
                Finset.add_sum_erase _ (fun x ↦ w x.2) he₂_in_MO
              calc
                ∑ x ∈ (insert e M ∪ O').filter (fun x ↦ x.1 = e.1), w x.2
                    ≤ ∑ x ∈ insert e (((M ∪ O).filter (fun x ↦ x.1 = e.1)).erase e₂), w x.2 :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun x _ _ ↦ (hw x.2).le
                _ = w e.2 + ∑ x ∈ ((M ∪ O).filter (fun x ↦ x.1 = e.1)).erase e₂, w x.2 :=
                      Finset.sum_insert he_not_er
                _ ≤ w e₂.2 + ∑ x ∈ ((M ∪ O).filter (fun x ↦ x.1 = e.1)).erase e₂, w x.2 := by
                      linarith
                _ = ∑ x ∈ (M ∪ O).filter (fun x ↦ x.1 = e.1), w x.2 := hsum_er
                _ ≤ 2 * w e.1 := hsum_MO
            · have hfilt_eq : (insert e M ∪ O').filter (fun x ↦ x.1 = e.1) =
                  insert e (M.filter (fun x ↦ x.1 = e.1)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
                constructor
                · rintro ⟨(rfl | hxM) | hxO', hxs⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxM, hxs⟩
                  · exfalso
                    exact hOs_ne ⟨x, Finset.mem_filter.mpr ⟨hO'_sub hxO', hxs⟩⟩
                · rintro (rfl | ⟨hxM, hxs⟩)
                  · exact ⟨Or.inl (Or.inl rfl), rfl⟩
                  · exact ⟨Or.inl (Or.inr hxM), hxs⟩
              rw [hfilt_eq, Finset.sum_insert (fun h ↦ he_not_M (Finset.mem_filter.mp h).1)]
              linarith
          · have hsub_s : (insert e M ∪ O').filter (fun x ↦ x.1 = s) ⊆
                (M ∪ O).filter (fun x ↦ x.1 = s) := by
              intro x hx
              obtain ⟨hxU, hxs⟩ := Finset.mem_filter.mp hx
              refine Finset.mem_filter.mpr ⟨?_, hxs⟩
              rcases Finset.mem_union.mp hxU with hx1 | hx2
              · rcases Finset.mem_insert.mp hx1 with rfl | hxM
                · exact absurd hxs hse
                · exact Finset.mem_union_left _ hxM
              · exact Finset.mem_union_right _ (hO'_sub hx2)
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_s
              fun x _ _ ↦ (hw x.2).le).trans (hvalid.2.2 s hs)
      have hrem_sub : rem ⊆ O := Finset.union_subset (Finset.filter_subset _ _) (by
        by_cases hOs_ne : O_s.Nonempty
        · simp only [rem_s, hOs_ne, ↓reduceDIte, Finset.singleton_subset_iff]
          exact (Finset.mem_filter.mp hOs_ne.choose_spec).1
        · simp [rem_s, hOs_ne])
      have hrem_card : rem.card ≤ 2 := by
        have h1 : rem_s.card ≤ 1 := by
          by_cases hOs_ne : O_s.Nonempty <;> simp [rem_s, hOs_ne]
        calc
          rem.card ≤ O_t.card + rem_s.card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := by omega
      have hrem_term : ∀ x ∈ rem, 2 / (3 * w x.1) ≤ 2 / (3 * w e.1) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx_t | hx_s
        · obtain ⟨hxO, hxt⟩ := Finset.mem_filter.mp hx_t
          have hord := hsort x (hO_all_rest x hxO)
          rw [hxt] at hord
          have hw_le : w e.1 ≤ w x.1 := by linarith
          exact div_le_div_of_nonneg_left (by norm_num) (by have := hw e.1; positivity)
            (by linarith)
        · by_cases hOs_ne : O_s.Nonempty
          · simp only [rem_s, hOs_ne, ↓reduceDIte, Finset.mem_singleton] at hx_s
            have hxs : x.1 = e.1 := hx_s ▸ (Finset.mem_filter.mp hOs_ne.choose_spec).2
            rw [hxs]
          · simp [rem_s, hOs_ne] at hx_s
      have hdiff_O : cvwapValue w O - cvwapValue w O' = cvwapValue w rem := by
        rw [cvwapValue_eq, cvwapValue_eq, cvwapValue_eq]
        have hunion : O' ∪ rem = O := Finset.sdiff_union_of_subset hrem_sub
        have hsum : ∑ x ∈ O, 2 / (3 * w x.1) =
            ∑ x ∈ O', 2 / (3 * w x.1) + ∑ x ∈ rem, 2 / (3 * w x.1) := by
          rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
        linarith
      have hrem_val : cvwapValue w rem ≤ 2 * (2 / (3 * w e.1)) := by
        rw [cvwapValue_eq]
        have hcardR : (rem.card : ℝ) ≤ 2 := by exact_mod_cast hrem_card
        calc
          ∑ x ∈ rem, 2 / (3 * w x.1)
              ≤ ∑ _x ∈ rem, 2 / (3 * w e.1) := Finset.sum_le_sum hrem_term
          _ = (rem.card : ℝ) * (2 / (3 * w e.1)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (2 / (3 * w e.1)) :=
                mul_le_mul_of_nonneg_right hcardR (by have := hw e.1; positivity)
      refine ⟨O', hO'_sub, ?_, ?_, fun x hx ↦ hO_all_rest x (hO'_sub hx), ?_⟩
      · rw [hstep]; exact hdisj'
      · rw [hstep]; exact hvalid'
      · rw [hstep, hval_M, hdiff_O]; exact hrem_val
  · have hstep : greedyCVWAPStep w M e = M := by
      unfold greedyCVWAPStep; simp only [hcond, ↓reduceIte]
    have he_not_O : e ∉ O := by
      intro heO
      apply hcond
      constructor
      · by_contra hne0
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        obtain ⟨hxM, hxt⟩ := Finset.mem_filter.mp hx
        have hxe : x ≠ e := fun h ↦ Finset.disjoint_left.mp hdisj hxM (h ▸ heO)
        have hcard1 := hvalid.2.1 e.2 ((mem_cvwapEdges_iff H S T e).mp he).2.1
        have h1 : x ∈ (M ∪ O).filter (fun y ↦ y.2 = e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxM, hxt⟩
        have h2 : e ∈ (M ∪ O).filter (fun y ↦ y.2 = e.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heO, rfl⟩
        exact hxe (Finset.card_le_one.mp hcard1 x h1 e h2)
      · have he_not_M : e ∉ M := Finset.disjoint_right.mp hdisj heO
        have hsub : insert e (M.filter (fun x ↦ x.1 = e.1)) ⊆
            (M ∪ O).filter (fun x ↦ x.1 = e.1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxM
          · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heO, rfl⟩
          · obtain ⟨hxM', hxs⟩ := Finset.mem_filter.mp hxM
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxM', hxs⟩
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hw x.2).le
        rw [Finset.sum_insert (fun h ↦ he_not_M (Finset.mem_filter.mp h).1)] at hsum_le
        have hcap := hvalid.2.2 e.1 ((mem_cvwapEdges_iff H S T e).mp he).1
        linarith
    rw [hstep]
    refine ⟨O, Finset.Subset.rfl, hdisj, hvalid, ?_, by simp⟩
    intro x hx
    exact (List.mem_cons.mp (hsub_O x hx)).resolve_left (fun h ↦ he_not_O (h ▸ hx))

/-- Lemma `cvwapapx` (`main.tex:518-553`): scanning the edges of `cvwapEdges H S T` in
nondecreasing order of `w(s) + w(t)` (equivalently nonincreasing `1 / (w(s) + w(t))`) computes a
`1/2`-approximate CVWAP solution. -/
theorem greedyCVWAPScan_half_approx {H : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {S T : Finset V} {L : List (V × V)}
    (hL_mem : ∀ e : V × V, e ∈ L ↔ e ∈ cvwapEdges H S T)
    (hL_sorted : L.Pairwise (fun e₁ e₂ ↦ w e₁.1 + w e₁.2 ≤ w e₂.1 + w e₂.2)) :
    IsValidCVWAP H w S T (greedyCVWAPScan w L) ∧
      ∀ O : Finset (V × V), IsValidCVWAP H w S T O →
        cvwapValue w O / 2 ≤ cvwapValue w (greedyCVWAPScan w L) := by
  refine ⟨greedyCVWAPScan_valid hw (fun e he ↦ (hL_mem e).mp he), fun O hO ↦ ?_⟩
  unfold greedyCVWAPScan
  suffices hmain : ∀ (L' : List (V × V)) (M Ocur : Finset (V × V)),
      (∀ e ∈ L', e ∈ cvwapEdges H S T) →
      L'.Pairwise (fun e₁ e₂ ↦ w e₁.1 + w e₁.2 ≤ w e₂.1 + w e₂.2) →
      Disjoint M Ocur →
      IsValidCVWAP H w S T (M ∪ Ocur) →
      (∀ x ∈ Ocur, x ∈ L') →
      cvwapValue w Ocur ≤
        2 * (cvwapValue w (L'.foldl (greedyCVWAPStep w) M) - cvwapValue w M) by
    have h0 := hmain L ∅ O (fun e he ↦ (hL_mem e).mp he) hL_sorted
      (Finset.disjoint_empty_left O) (by simpa using hO) (fun x hx ↦ (hL_mem x).mpr (hO.1 hx))
    have hemp : cvwapValue w (∅ : Finset (V × V)) = 0 := by simp [cvwapValue]
    rw [hemp, sub_zero] at h0
    linarith
  intro L'
  induction L' with
  | nil =>
    intro M Ocur _ _ _ _ hsub
    have hemp : Ocur = ∅ := by
      ext x; simp only [notMem_empty, iff_false]
      intro hx; exact List.not_mem_nil (hsub x hx)
    rw [hemp, List.foldl_nil, sub_self, mul_zero]
    simp [cvwapValue]
  | cons e rest ih =>
    intro M Ocur hL' hpair hdisj hvalid hsub
    obtain ⟨hsort_e, hpair_rest⟩ := List.pairwise_cons.mp hpair
    obtain ⟨O', _, hdisj', hvalid', hsub', hstep_val⟩ :=
      greedyCVWAP_invariant_step hw (hL' e List.mem_cons_self) hdisj hvalid hsub hsort_e
    have hih := ih (greedyCVWAPStep w M e) O'
      (fun x hx ↦ hL' x (List.mem_cons_of_mem e hx)) hpair_rest hdisj' hvalid' hsub'
    rw [List.foldl_cons]
    linarith

end GreedyCVWAP

section RadixSort

open Cslib.Algorithms.CountingSort

/-- One stable counting-sort pass on a list `xs` using `Cslib.Algorithms.CountingSort.position`,
instrumented in `TimeM ℕ` with cost `xs.length + B` (counting buckets `0, ..., B - 1` and
scattering `xs.length` elements). -/
noncomputable def countingSortPassM {α : Type*} (B : ℕ) (key : α → ℕ) (xs : List α) :
    TimeM ℕ (List α) := do
  TimeM.tick (xs.length + B)
  let kFn : ℕ → ℕ := fun i ↦ if h : i < xs.length then key (xs[i]'h) else 0
  let e : Fin xs.length ≃ Fin xs.length :=
    Equiv.ofBijective
      (fun i : Fin xs.length ↦ ⟨position kFn xs.length i.1, position_lt kFn i.2⟩)
      (position_bijective kFn xs.length)
  pure (List.ofFn (fun p : Fin xs.length ↦ xs[(e.symm p).1]'(e.symm p).2))

/-- Running time of one counting-sort pass is `xs.length + B`. -/
lemma time_countingSortPassM {α : Type*} (B : ℕ) (key : α → ℕ) (xs : List α) :
    (countingSortPassM B key xs).time = xs.length + B := by
  simp [countingSortPassM]

/-- Output length of one counting-sort pass equals input length. -/
lemma length_countingSortPassM {α : Type*} (B : ℕ) (key : α → ℕ) (xs : List α) :
    (countingSortPassM B key xs).ret.length = xs.length := by
  simp [countingSortPassM]

/-- Permuting indices of `List.ofFn` by a bijection produces a permutation of the list. -/
private lemma list_ofFn_comp_equiv_perm {α : Type*} {n : ℕ} (f : Fin n → α) (e : Fin n ≃ Fin n) :
    (List.ofFn (f ∘ e)).Perm (List.ofFn f) := by
  classical
  rw [List.perm_iff_count]
  intro a
  have hcount : ∀ g : Fin n → α,
      (List.ofFn g).count a = (Finset.univ.filter (fun i : Fin n ↦ g i = a)).card := by
    intro g
    rw [List.count_eq_length_filter]
    have h1 : (List.ofFn g).filter (fun x ↦ x == a) =
        ((List.finRange n).filter (fun i ↦ g i == a)).map g := by
      rw [List.ofFn_eq_map, List.filter_map]
      rfl
    rw [h1, List.length_map]
    have hnd : ((List.finRange n).filter (fun i ↦ g i == a)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  rw [hcount (f ∘ e), hcount f]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- One counting-sort pass returns a permutation of `xs`. -/
lemma perm_countingSortPassM {α : Type*} (B : ℕ) (key : α → ℕ) (xs : List α) :
    (countingSortPassM B key xs).ret.Perm xs := by
  simp only [countingSortPassM, TimeM.ret_bind, TimeM.ret_pure]
  let kFn : ℕ → ℕ := fun i ↦ if h : i < xs.length then key (xs[i]'h) else 0
  let e : Fin xs.length ≃ Fin xs.length :=
    Equiv.ofBijective
      (fun i : Fin xs.length ↦ ⟨position kFn xs.length i.1, position_lt kFn i.2⟩)
      (position_bijective kFn xs.length)
  have h1 := list_ofFn_comp_equiv_perm (fun i : Fin xs.length ↦ xs[i.1]'i.2) e.symm
  change (List.ofFn ((fun i : Fin xs.length ↦ xs[i.1]'i.2) ∘ e.symm)).Perm xs
  simpa using h1

/-- Stability of `countingSortPassM`: if `xs` is already sorted by `prevKey`, then
`(countingSortPassM B key xs).ret` is sorted lexicographically by `(key, prevKey)`. -/
lemma pairwise_countingSortPassM {α : Type*} (B : ℕ) (key prevKey : α → ℕ) {xs : List α}
    (hprev : xs.Pairwise (fun a b ↦ prevKey a ≤ prevKey b)) :
    (countingSortPassM B key xs).ret.Pairwise
      (fun a b ↦ key a < key b ∨ (key a = key b ∧ prevKey a ≤ prevKey b)) := by
  simp only [countingSortPassM, TimeM.ret_bind, TimeM.ret_pure]
  let kFn : ℕ → ℕ := fun i ↦ if h : i < xs.length then key (xs[i]'h) else 0
  let e : Fin xs.length ≃ Fin xs.length :=
    Equiv.ofBijective
      (fun i : Fin xs.length ↦ ⟨position kFn xs.length i.1, position_lt kFn i.2⟩)
      (position_bijective kFn xs.length)
  rw [List.pairwise_iff_getElem]
  intro p₁ p₂ hp₁ hp₂ hlt
  simp only [List.length_ofFn] at hp₁ hp₂
  simp only [List.getElem_ofFn]
  let i₁ : Fin xs.length := e.symm ⟨p₁, hp₁⟩
  let i₂ : Fin xs.length := e.symm ⟨p₂, hp₂⟩
  have hpos_lt : position kFn xs.length i₁.1 < position kFn xs.length i₂.1 := by
    have h1 : (e i₁).1 = p₁ := congrArg Fin.val (e.apply_symm_apply ⟨p₁, hp₁⟩)
    have h2 : (e i₂).1 = p₂ := congrArg Fin.val (e.apply_symm_apply ⟨p₂, hp₂⟩)
    change (e i₁).1 < (e i₂).1
    omega
  have hk₁ : kFn i₁.1 = key (xs[i₁.1]'i₁.2) := by simp only [kFn, i₁.2, ↓reduceDIte]
  have hk₂ : kFn i₂.1 = key (xs[i₂.1]'i₂.2) := by simp only [kFn, i₂.2, ↓reduceDIte]
  rcases lt_trichotomy (kFn i₁.1) (kFn i₂.1) with hkl | hke | hkg
  · left; rwa [← hk₁, ← hk₂]
  · right
    refine ⟨by rwa [← hk₁, ← hk₂], ?_⟩
    have hi_lt : i₁.1 < i₂.1 := by
      rcases lt_trichotomy i₁.1 i₂.1 with h | h | h
      · exact h
      · exfalso
        have : i₁ = i₂ := Fin.ext h
        rw [this] at hpos_lt
        omega
      · exfalso
        have := position_lt_same kFn xs.length h hke.symm
        omega
    exact (List.pairwise_iff_getElem.mp hprev) i₁.1 i₂.1 i₁.2 i₂.2 hi_lt
  · exfalso
    have := position_lt_key kFn i₂.2 hkg
    omega

/-- LSD radix sort over `digits` base-`B` passes (from digit `0` up to `digits - 1`) in
`TimeM ℕ`. -/
noncomputable def radixSortM {α : Type*} (B : ℕ) (key : α → ℕ) :
    ℕ → List α → TimeM ℕ (List α)
  | 0, xs => pure xs
  | d + 1, xs => do
    let ys ← radixSortM B key d xs
    countingSortPassM B (fun x ↦ (key x / B ^ d) % B) ys

/-- Running time of `radixSortM B key d xs` is `d * (xs.length + B)`. -/
lemma time_radixSortM {α : Type*} (B : ℕ) (key : α → ℕ) (d : ℕ) (xs : List α) :
    (radixSortM B key d xs).time = d * (xs.length + B) ∧
      (radixSortM B key d xs).ret.length = xs.length := by
  induction d with
  | zero => simp [radixSortM]
  | succ d ih =>
    constructor
    · simp only [radixSortM, TimeM.time_bind, time_countingSortPassM, ih.1, ih.2]
      ring
    · simp only [radixSortM, TimeM.ret_bind, length_countingSortPassM, ih.2]

/-- `radixSortM` returns a permutation of `xs`. -/
lemma perm_radixSortM {α : Type*} (B : ℕ) (key : α → ℕ) (d : ℕ) (xs : List α) :
    (radixSortM B key d xs).ret.Perm xs := by
  induction d with
  | zero => simp [radixSortM]
  | succ d ih =>
    simp only [radixSortM, TimeM.ret_bind]
    exact (perm_countingSortPassM B _ _).trans ih

/-- After `d` base-`B` LSD passes, `(radixSortM B key d xs).ret` is sorted by `key x % B^d`. -/
lemma pairwise_mod_radixSortM {α : Type*} {B : ℕ} (hB : 0 < B) (key : α → ℕ) (d : ℕ)
    (xs : List α) :
    (radixSortM B key d xs).ret.Pairwise (fun a b ↦ key a % B ^ d ≤ key b % B ^ d) := by
  induction d with
  | zero =>
    simp only [radixSortM, TimeM.ret_pure, pow_zero, Nat.mod_one]
    exact List.pairwise_of_forall fun _ _ ↦ le_rfl
  | succ d ih =>
    simp only [radixSortM, TimeM.ret_bind]
    have hlex := pairwise_countingSortPassM B (fun x ↦ (key x / B ^ d) % B)
      (fun x ↦ key x % B ^ d) ih
    refine hlex.imp fun {a b} h ↦ ?_
    have hdecomp : ∀ x : α, key x % B ^ (d + 1) =
        ((key x / B ^ d) % B) * B ^ d + key x % B ^ d := by
      intro x
      rw [pow_succ]
      have h1 := Nat.mod_add_div (key x) (B ^ d)
      have hrem_lt : key x % B ^ d < B ^ d := Nat.mod_lt _ (pow_pos hB d)
      have hq_lt : (key x / B ^ d) % B < B := Nat.mod_lt _ hB
      have hmul_lt : ((key x / B ^ d) % B) * B ^ d + key x % B ^ d < B ^ d * B := by
        have hstep : ((key x / B ^ d) % B + 1) * B ^ d ≤ B * B ^ d :=
          Nat.mul_le_mul_right _ hq_lt
        rw [Nat.add_mul, one_mul] at hstep
        have hcomm : B * B ^ d = B ^ d * B := Nat.mul_comm _ _
        omega
      have hmod_eq : key x =
          (key x / B ^ d / B) * (B ^ d * B) + (((key x / B ^ d) % B) * B ^ d + key x % B ^ d) := by
        have h2 := Nat.mod_add_div (key x / B ^ d) B
        have h2' : key x / B ^ d = B * (key x / B ^ d / B) + (key x / B ^ d) % B := by omega
        have hmul_eq : B ^ d * (key x / B ^ d) =
            B ^ d * (B * (key x / B ^ d / B) + (key x / B ^ d) % B) :=
          congrArg (B ^ d * ·) h2'
        calc
          key x = key x % B ^ d + B ^ d * (key x / B ^ d) := h1.symm
          _ = key x % B ^ d + B ^ d * (B * (key x / B ^ d / B) + (key x / B ^ d) % B) :=
                congrArg (key x % B ^ d + ·) hmul_eq
          _ = (key x / B ^ d / B) * (B ^ d * B) +
                (((key x / B ^ d) % B) * B ^ d + key x % B ^ d) := by ring
      conv_lhs => rw [hmod_eq]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmul_lt]
    rw [hdecomp a, hdecomp b]
    have hpow_pos : 0 < B ^ d := pow_pos hB d
    rcases h with hlt | ⟨heq, hle⟩
    · have ha_lt : key a % B ^ d < B ^ d := Nat.mod_lt _ hpow_pos
      have hmul : ((key a / B ^ d) % B + 1) * B ^ d ≤ ((key b / B ^ d) % B) * B ^ d :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at hmul
      calc
        ((key a / B ^ d) % B) * B ^ d + key a % B ^ d
            ≤ ((key a / B ^ d) % B) * B ^ d + B ^ d := Nat.add_le_add_left ha_lt.le _
        _ ≤ ((key b / B ^ d) % B) * B ^ d := hmul
        _ ≤ ((key b / B ^ d) % B) * B ^ d + key b % B ^ d := Nat.le_add_right _ _
    · rw [heq]; omega

/-- If all keys in `xs` are strictly below `B ^ d`, `radixSortM B key d xs` returns a list sorted
by `key`. -/
theorem pairwise_radixSortM {α : Type*} {B : ℕ} (hB : 0 < B) (key : α → ℕ) (d : ℕ)
    {xs : List α} (hbound : ∀ x ∈ xs, key x < B ^ d) :
    (radixSortM B key d xs).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  have hmod := pairwise_mod_radixSortM hB key d xs
  have hperm := perm_radixSortM B key d xs
  have hbound' : ∀ x ∈ (radixSortM B key d xs).ret, key x < B ^ d :=
    fun x hx ↦ hbound x (hperm.subset hx)
  rw [List.pairwise_iff_getElem] at hmod ⊢
  intro i j hi hj hij
  have h1 := hmod i j hi hj hij
  have ha : key ((radixSortM B key d xs).ret[i]'hi) < B ^ d := hbound' _ (List.getElem_mem hi)
  have hb : key ((radixSortM B key d xs).ret[j]'hj) < B ^ d := hbound' _ (List.getElem_mem hj)
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1

end RadixSort

section FullCVWAPAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Comparison-sort greedy CVWAP algorithm in `TimeM ℕ`, sorting edges via
`Cslib.Algorithms.Lean.TimeM.mergeSort` in `O(|E| log |V|)` time and running `greedyCVWAPScanM`
in `O(|E|)` time (`main.tex:583-588`). -/
noncomputable def greedyCVWAPMergeSortM (H : SimpleGraph V) (w : V → ℝ) (S T : Finset V) :
    TimeM ℕ (Finset (V × V)) := by
  classical
  let raw : List (V × V) := (cvwapEdges H S T).toList
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let toTuple (e : V × V) : ℝ ×ₗ (ℕ ×ₗ ℕ) :=
    toLex (w e.1 + w e.2, toLex ((idx e.1).1, (idx e.2).1))
  let sortRes : TimeM ℕ (List (ℝ ×ₗ (ℕ ×ₗ ℕ))) := TimeM.mergeSort (raw.map toTuple)
  let decodeOpt (k : ℝ ×ₗ (ℕ ×ₗ ℕ)) : Option (V × V) :=
    let p := ofLex (ofLex k).2
    if h1 : p.1 < Fintype.card V then
      if h2 : p.2 < Fintype.card V then some (idx.symm ⟨p.1, h1⟩, idx.symm ⟨p.2, h2⟩)
      else none
    else none
  let sortedEdges : List (V × V) := sortRes.ret.filterMap decodeOpt
  let scanRes : TimeM ℕ (Finset (V × V)) := greedyCVWAPScanM w sortedEdges
  exact ⟨scanRes.ret, sortRes.time + scanRes.time⟩

/-- Correctness and `O(|E| log |V|)` time complexity of `greedyCVWAPMergeSortM` (`main.tex:518-520`,
`main.tex:583-588`). -/
theorem greedyCVWAPMergeSortM_correct {H : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {S T : Finset V} (hsplit : IsBipartiteSplit H S T) :
    IsValidCVWAP H w S T (greedyCVWAPMergeSortM H w S T).ret ∧
    (cvwapOptValue H w S T / 2 ≤ cvwapValue w (greedyCVWAPMergeSortM H w S T).ret) ∧
    ((greedyCVWAPMergeSortM H w S T).time ≤
      2 * edgeCard H * Nat.clog 2 (Fintype.card V) + edgeCard H) := by
  classical
  let raw : List (V × V) := (cvwapEdges H S T).toList
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let toTuple (e : V × V) : ℝ ×ₗ (ℕ ×ₗ ℕ) :=
    toLex (w e.1 + w e.2, toLex ((idx e.1).1, (idx e.2).1))
  let sortRes : TimeM ℕ (List (ℝ ×ₗ (ℕ ×ₗ ℕ))) := TimeM.mergeSort (raw.map toTuple)
  let decodeOpt (k : ℝ ×ₗ (ℕ ×ₗ ℕ)) : Option (V × V) :=
    let p := ofLex (ofLex k).2
    if h1 : p.1 < Fintype.card V then
      if h2 : p.2 < Fintype.card V then some (idx.symm ⟨p.1, h1⟩, idx.symm ⟨p.2, h2⟩)
      else none
    else none
  have hdec_left : ∀ e : V × V, decodeOpt (toTuple e) = some e := by
    intro ⟨u, v⟩
    simp [decodeOpt, toTuple, (idx u).2, (idx v).2]
  have hsorted := TimeM.mergeSort_correct (raw.map toTuple)
  let L : List (V × V) := sortRes.ret.filterMap decodeOpt
  have hL_perm : L.Perm raw := by
    have h1 : L.Perm ((raw.map toTuple).filterMap decodeOpt) := hsorted.2.filterMap decodeOpt
    have h2 : (raw.map toTuple).filterMap decodeOpt = raw := by
      rw [List.filterMap_map]
      simp [hdec_left]
    rwa [h2] at h1
  have hL_mem : ∀ e : V × V, e ∈ L ↔ e ∈ cvwapEdges H S T := by
    intro e
    rw [hL_perm.mem_iff]
    exact Finset.mem_toList
  have hL_sorted : L.Pairwise (fun e₁ e₂ ↦ w e₁.1 + w e₁.2 ≤ w e₂.1 + w e₂.2) := by
    have hpair : sortRes.ret.Pairwise (· ≤ ·) := hsorted.1
    have hsub_map : ∀ k ∈ sortRes.ret, ∃ e ∈ raw, toTuple e = k := by
      intro k hk
      exact List.mem_map.mp (hsorted.2.subset hk)
    suffices ∀ (ks : List (ℝ ×ₗ (ℕ ×ₗ ℕ))),
        ks.Pairwise (· ≤ ·) → (∀ k ∈ ks, ∃ e ∈ raw, toTuple e = k) →
        (ks.filterMap decodeOpt).Pairwise (fun e₁ e₂ ↦ w e₁.1 + w e₁.2 ≤ w e₂.1 + w e₂.2) from
      this sortRes.ret hpair hsub_map
    intro ks
    induction ks with
    | nil => intro _ _; simp
    | cons k rest ih =>
      intro hpk hmk
      obtain ⟨hkle, hprest⟩ := List.pairwise_cons.mp hpk
      obtain ⟨e, _, rfl⟩ := hmk k List.mem_cons_self
      rw [List.filterMap_cons, hdec_left e]
      refine List.pairwise_cons.mpr
        ⟨?_, ih hprest (fun k' hk' ↦ hmk k' (List.mem_cons_of_mem _ hk'))⟩
      intro e' he'
      obtain ⟨k', hk'_mem, hk'_dec⟩ := List.mem_filterMap.mp he'
      obtain ⟨e'', _, rfl⟩ := hmk k' (List.mem_cons_of_mem _ hk'_mem)
      rw [hdec_left e''] at hk'_dec
      injection hk'_dec with h_eq
      subst h_eq
      rcases Prod.Lex.le_iff.mp (hkle _ hk'_mem) with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  have hscan := greedyCVWAPScan_half_approx hw hL_mem hL_sorted
  have hret_eq : (greedyCVWAPMergeSortM H w S T).ret = greedyCVWAPScan w L := by
    unfold greedyCVWAPMergeSortM
    exact ret_greedyCVWAPScanM w L
  refine ⟨hret_eq ▸ hscan.1, ?_, ?_⟩
  · obtain ⟨Oopt, hOopt_val, hOopt_eq⟩ := exists_optCVWAP H hw S T
    rw [← hOopt_eq, hret_eq]
    exact hscan.2 Oopt hOopt_val
  · have htime_eq : (greedyCVWAPMergeSortM H w S T).time = sortRes.time + L.length := by
      unfold greedyCVWAPMergeSortM
      exact congrArg (sortRes.time + ·) (time_greedyCVWAPScanM w L)
    rw [htime_eq]
    have hm_eq : raw.length = edgeCard H := by
      rw [Finset.length_toList, card_cvwapEdges_eq_edgeCard hsplit]
    have hL_len : L.length = edgeCard H := by
      rw [hL_perm.length_eq, hm_eq]
    have hms_time : sortRes.time ≤ edgeCard H * Nat.clog 2 (edgeCard H) := by
      have h := TimeM.mergeSort_time (raw.map toTuple)
      simpa [sortRes, List.length_map, hm_eq] using h
    have hm_le_sq : edgeCard H ≤ (Fintype.card V) ^ 2 := by
      rw [← card_cvwapEdges_eq_edgeCard hsplit]
      calc
        (cvwapEdges H S T).card ≤ (S ×ˢ T).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = S.card * T.card := Finset.card_product S T
        _ ≤ Fintype.card V * Fintype.card V :=
              Nat.mul_le_mul (Finset.card_le_univ S) (Finset.card_le_univ T)
        _ = (Fintype.card V) ^ 2 := by ring
    have hclog_le : Nat.clog 2 (edgeCard H) ≤ 2 * Nat.clog 2 (Fintype.card V) := by
      have h1 : Nat.clog 2 (edgeCard H) ≤ Nat.clog 2 ((Fintype.card V) ^ 2) :=
        Nat.clog_mono_right 2 hm_le_sq
      have h2 : Nat.clog 2 ((Fintype.card V) ^ 2) ≤ 2 * Nat.clog 2 (Fintype.card V) := by
        rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
        have hpow : (Fintype.card V) ≤ 2 ^ Nat.clog 2 (Fintype.card V) :=
          Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card V)
        calc
          (Fintype.card V) ^ 2 ≤ (2 ^ Nat.clog 2 (Fintype.card V)) ^ 2 :=
            Nat.pow_le_pow_left hpow 2
          _ = 2 ^ (2 * Nat.clog 2 (Fintype.card V)) := by rw [← pow_mul, mul_comm]
      exact h1.trans h2
    have hmul_le : edgeCard H * Nat.clog 2 (edgeCard H) ≤
        2 * edgeCard H * Nat.clog 2 (Fintype.card V) := by
      have := Nat.mul_le_mul_left (edgeCard H) hclog_le
      linarith
    omega

/-- Linear-time radix-sort greedy CVWAP algorithm in `TimeM ℕ` for polynomially bounded integer
vertex weights `wNat : V → ℕ` with `1 ≤ wNat v ≤ C * |V|^d` (`main.tex:167`, `main.tex:585-588`),
built on `Cslib.Algorithms.CountingSort`. -/
noncomputable def greedyCVWAPRadixSortM (H : SimpleGraph V) (wNat : V → ℕ) (S T : Finset V)
    (digits : ℕ) : TimeM ℕ (Finset (V × V)) := by
  classical
  let raw : List (V × V) := (cvwapEdges H S T).toList
  let B : ℕ := max 2 (Fintype.card V)
  exact do
    let sorted ← radixSortM B (fun e : V × V ↦ wNat e.1 + wNat e.2) digits raw
    greedyCVWAPScanM (fun v ↦ (wNat v : ℝ)) sorted

/-- Correctness and linear `O(d * (|V| + |E|))` time complexity of `greedyCVWAPRadixSortM` when
vertex weights are positive integers bounded by `C * |V|^d` (`main.tex:167`, `main.tex:585-588`). -/
theorem greedyCVWAPRadixSortM_correct {H : SimpleGraph V} {wNat : V → ℕ}
    (hw_pos : ∀ v, 1 ≤ wNat v) {C d : ℕ} (hw_bound : ∀ v, wNat v ≤ C * (Fintype.card V) ^ d)
    {S T : Finset V} (hsplit : IsBipartiteSplit H S T) :
    let digits := d + Nat.clog 2 (2 * C + 1) + 1
    IsValidCVWAP H (fun v ↦ (wNat v : ℝ)) S T (greedyCVWAPRadixSortM H wNat S T digits).ret ∧
    (cvwapOptValue H (fun v ↦ (wNat v : ℝ)) S T / 2 ≤
      cvwapValue (fun v ↦ (wNat v : ℝ)) (greedyCVWAPRadixSortM H wNat S T digits).ret) ∧
    ((greedyCVWAPRadixSortM H wNat S T digits).time =
      digits * (edgeCard H + max 2 (Fintype.card V)) + edgeCard H) := by
  classical
  intro digits
  let raw : List (V × V) := (cvwapEdges H S T).toList
  let B : ℕ := max 2 (Fintype.card V)
  have hB2 : 2 ≤ B := le_max_left 2 _
  have hB_pos : 0 < B := by omega
  have hwR : ∀ v : V, (0 : ℝ) < (wNat v : ℝ) := fun v ↦ by exact_mod_cast (hw_pos v)
  have hkey_lt : ∀ e ∈ raw, wNat e.1 + wNat e.2 < B ^ digits := by
    intro e _
    have h1 : wNat e.1 + wNat e.2 ≤ 2 * C * (Fintype.card V) ^ d := by
      have ha := hw_bound e.1
      have hb := hw_bound e.2
      linarith
    have h2 : 2 * C + 1 ≤ 2 ^ Nat.clog 2 (2 * C + 1) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) (2 * C + 1)
    have h3 : (2 * C + 1) ≤ B ^ Nat.clog 2 (2 * C + 1) :=
      h2.trans (Nat.pow_le_pow_left hB2 _)
    have h4 : (Fintype.card V) ^ d ≤ B ^ d := Nat.pow_le_pow_left (le_max_right 2 _) d
    have h5 : (2 * C) * (Fintype.card V) ^ d < (2 * C + 1) * B ^ d := by
      have hB_pow_pos : 0 < B ^ d := pow_pos hB_pos d
      have hmul : (2 * C) * (Fintype.card V) ^ d ≤ (2 * C) * B ^ d := Nat.mul_le_mul_left _ h4
      have hlt : (2 * C) * B ^ d < (2 * C + 1) * B ^ d := by
        rw [Nat.add_mul, one_mul]; omega
      exact lt_of_le_of_lt hmul hlt
    have h6 : (2 * C + 1) * B ^ d ≤ B ^ digits := by
      calc
        (2 * C + 1) * B ^ d ≤ B ^ Nat.clog 2 (2 * C + 1) * B ^ d := Nat.mul_le_mul_right _ h3
        _ = B ^ (d + Nat.clog 2 (2 * C + 1)) := by rw [← pow_add, add_comm]
        _ ≤ B ^ digits := Nat.pow_le_pow_right hB_pos (by omega)
    omega
  let L := (radixSortM B (fun e : V × V ↦ wNat e.1 + wNat e.2) digits raw).ret
  have hL_perm : L.Perm raw := perm_radixSortM B _ digits raw
  have hL_mem : ∀ e : V × V, e ∈ L ↔ e ∈ cvwapEdges H S T := fun e ↦ by
    rw [hL_perm.mem_iff]; exact Finset.mem_toList
  have hL_sorted_nat := pairwise_radixSortM hB_pos (fun e : V × V ↦ wNat e.1 + wNat e.2)
    digits hkey_lt
  have hL_sorted : L.Pairwise (fun e₁ e₂ ↦
      (wNat e₁.1 : ℝ) + (wNat e₁.2 : ℝ) ≤ (wNat e₂.1 : ℝ) + (wNat e₂.2 : ℝ)) :=
    hL_sorted_nat.imp fun h ↦ by exact_mod_cast h
  have hscan := greedyCVWAPScan_half_approx hwR hL_mem hL_sorted
  have hret_eq : (greedyCVWAPRadixSortM H wNat S T digits).ret =
      greedyCVWAPScan (fun v ↦ (wNat v : ℝ)) L := by
    unfold greedyCVWAPRadixSortM
    simp only [TimeM.ret_bind, ret_greedyCVWAPScanM]
    rfl
  refine ⟨hret_eq ▸ hscan.1, ?_, ?_⟩
  · obtain ⟨Oopt, hOopt_val, hOopt_eq⟩ := exists_optCVWAP H hwR S T
    rw [← hOopt_eq, hret_eq]
    exact hscan.2 Oopt hOopt_val
  · unfold greedyCVWAPRadixSortM
    simp only [TimeM.time_bind, time_greedyCVWAPScanM]
    have htr := time_radixSortM B (fun e : V × V ↦ wNat e.1 + wNat e.2) digits raw
    have hm_eq : raw.length = edgeCard H := by
      rw [Finset.length_toList, card_cvwapEdges_eq_edgeCard hsplit]
    rw [htr.1, htr.2, hm_eq]

end FullCVWAPAlgorithms

end Papers.arxiv_2212_14334
