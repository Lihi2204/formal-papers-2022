module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changpeng Yang, Jintao You, Xiaoming Yuan,
   Pengxiang Zhao, "Network Bandwidth Allocation Problem For Cloud Computing", arXiv:2203.06725
   (v1), https://arxiv.org/abs/2203.06725. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06725.BandwidthModel
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

import Mathlib.Tactic.NormNum

/-!
# Cloud Computing Bandwidth Allocation Scenarios: CDN, LVDN, and RTCN

This module formalizes under standard Lean axioms the three cloud-computing Network Bandwidth
Allocation (NBA) scenario models from Section 4.1–4.3 of Changpeng Yang, Jintao You,
Xiaoming Yuan, and Pengxiang Zhao, *Network Bandwidth Allocation Problem For Cloud Computing*
(`arXiv:2203.06725v1`):

1. **Content Delivery Network (`CDN-BA`)**: binary edge-server-to-customer assignments
   `IsCdnBinaryPlan`, edge-server egress `cdnEdgeEgress`, recursive tree egress
   `cdnRecursiveEgress`, unified server egress `cdnServerEgress`, 95th-percentile billing cost
   `cdnTotalCost` (with edge/internal decomposition), feasibility `IsCdnFeasible`, optimality
   `IsCdnOptimal`, finite attainment `exists_isCdnOptimal_of_feasible`, and Remarks 1–2 via
   unique root-to-edge-server paths and `cdnDeliverySubdigraph`.
2. **Live Video Delivery Network (`LVDN-BA`)**: binary routing `IsLvdnBinaryPlan` on `lvdnAvail`,
   server egress/ingress `lvdnServerEgress`/`lvdnServerIngress`, egress-only objective
   `lvdnTotalCost`, feasibility `IsLvdnFeasible`, optimality `IsLvdnOptimal`, finite attainment,
   exact egress-billing reduction `nbaServerBilling_eq_lvdnTotalCost`, and Remark 3 two-stage
   synthesis/decomposition (`lvdnTwoStagePlan`, `exists_twoStageDecomposition_of_isLvdnFeasible`).
3. **Real-Time Communication Network (`RTCN-BA`)**: conference-group plans `IsRtcnBinaryPlan`,
   `rtcnTotalCost`, `IsRtcnFeasible`, `IsRtcnOptimal`, finite attainment, egress-billing reduction
   `nbaServerBilling_eq_rtcnTotalCost`, and exact group-to-peer equivalence with `LVDN-BA` under
   `rtcnPeerDests` (`isRtcnFeasible_iff_isLvdnFeasible`, `isRtcnOptimal_iff_isLvdnOptimal`).

Non-degenerate intended-domain witnesses for all three scenarios are given in
`Papers.arxiv_2203_06725.ScenarioWitnesses`.

## Source correspondence

- `main.tex` (`arXiv:2203.06725v1`):
  - Section 4.1 (`CDN-BA`, `main.tex:348–466`): `IsCdnBinaryPlan`, `cdnEdgeEgress`,
    `cdnRecursiveEgress`, `cdnRecursiveEgress_of_children_isSink`, `cdnServerEgress`,
    `cdnTotalCost_eq_edge_add_internal`, `IsCdnFeasible`, `IsCdnOptimal`,
    `exists_isCdnOptimal_of_feasible`, and Remarks 1–2 (`main.tex:445–451`).
  - Section 4.2 (`LVDN-BA`, `main.tex:468–561`): `lvdnNodes`, `lvdnAvail`, `IsLvdnBinaryPlan`,
    `lvdnServerEgress`, `lvdnServerIngress`, `lvdnTotalCost`, `IsLvdnFeasible`, `IsLvdnOptimal`,
    `exists_isLvdnOptimal_of_feasible`, `nbaServerBilling_eq_lvdnTotalCost`, and Remark 3
    (`main.tex:559–561`).
  - Section 4.3 (`RTCN-BA`, `main.tex:563–645`): `rtcnNodes`, `rtcnAvail`, `IsRtcnBinaryPlan`,
    `rtcnTotalCost`, `IsRtcnFeasible`, `IsRtcnOptimal`, `rtcnPeerDests`,
    `isRtcnFeasible_iff_isLvdnFeasible`, and `nbaServerBilling_eq_rtcnTotalCost`.

## Formalization Notes

- In Section 4.1 (`main.tex:409–426`), the informal recursive operator `R` is concretely
  specified as `cdnRecursiveEgress` (bottom-up dynamic programming over `G`), recovering the
  explicit two-layer formula (`cdnRecursiveEgress_of_children_isSink`) when internal servers'
  children are edge servers. CDN Remark 1 (`main.tex:445–448`) explicitly assumes `[Nontrivial V]`
  and `(customers t).Nonempty` so the root is not an edge server and the delivery subdigraph is
  nonempty.
- In Section 4.2–4.3 (`main.tex:503–504, 559–561, 591`), index-range disjointness is stated via
  `Disjoint servers (producers t)`, `Disjoint servers (viewers t s)`, and `A ⊆ participants t`;
  LVDN Remark 3 decomposition (`exists_twoStageDecomposition_of_isLvdnFeasible`) explicitly assumes
  the 3-tier arc-architecture hypothesis `harch` restricting active arcs to producer-to-server,
  server-to-server, and server-to-viewer links.
-/

public section

open Finset Function

namespace Papers.arxiv_2203_06725

/-! ### 1. Content Delivery Network (`CDN-BA`) -/

section ContentDeliveryNetwork

section CdnBinaryPlan

variable {V C : Type*} {p : ℕ}

/-- Binary edge-server-to-customer assignment plan for `CDN-BA`: every indicator `f t i j` lies
in `{0, 1}` and can be nonzero only when `i` is an edge server (`G.IsSink i`) and customer `j` is
active in slot `t`. -/
@[expose]
def IsCdnBinaryPlan (G : Digraph V) (customers : Fin p → Set C) (f : Fin p → V → C → ℕ) : Prop :=
  (∀ t i j, f t i j ≤ 1) ∧ (∀ t i j, f t i j ≠ 0 → G.IsSink i ∧ j ∈ customers t)
/-- Definitional unfolding of `IsCdnBinaryPlan`. -/
lemma isCdnBinaryPlan_def (G : Digraph V) (customers : Fin p → Set C) (f : Fin p → V → C → ℕ) :
    IsCdnBinaryPlan G customers f =
      ((∀ t i j, f t i j ≤ 1) ∧ (∀ t i j, f t i j ≠ 0 → G.IsSink i ∧ j ∈ customers t)) := rfl
/-- Characterization of `IsCdnBinaryPlan`. -/
@[simp, grind =] theorem isCdnBinaryPlan_iff {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} :
    IsCdnBinaryPlan G customers f ↔
      (∀ t i j, f t i j ≤ 1) ∧ (∀ t i j, f t i j ≠ 0 → G.IsSink i ∧ j ∈ customers t) := .rfl
/-- Every entry of a CDN binary plan is at most `1`. -/
theorem IsCdnBinaryPlan.le_one {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f) (t : Fin p) (i : V) (j : C) :
    f t i j ≤ 1 := hf.1 t i j
/-- Every entry of a CDN binary plan equals either `0` or `1`. -/
theorem IsCdnBinaryPlan.eq_zero_or_eq_one {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f) (t : Fin p) (i : V) (j : C) :
    f t i j = 0 ∨ f t i j = 1 := by have := hf.le_one t i j; omega
/-- Nonzero CDN assignment indicators originate from edge servers (`G.IsSink`). -/
theorem IsCdnBinaryPlan.isSink_of_ne_zero {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f) {t : Fin p} {i : V} {j : C}
    (hne : f t i j ≠ 0) : G.IsSink i := (hf.2 t i j hne).1
/-- Nonzero CDN assignment indicators target active customers `j ∈ customers t`. -/
theorem IsCdnBinaryPlan.mem_customers_of_ne_zero {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f) {t : Fin p} {i : V} {j : C}
    (hne : f t i j ≠ 0) : j ∈ customers t := (hf.2 t i j hne).2
/-- CDN assignment indicators vanish at internal/source servers (`¬ G.IsSink i`). -/
theorem IsCdnBinaryPlan.eq_zero_of_not_isSink {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f) (t : Fin p) {i : V}
    (hi : ¬ G.IsSink i) (j : C) : f t i j = 0 := by
  by_contra hne; exact hi (hf.isSink_of_ne_zero hne)
/-- CDN assignment indicators vanish for inactive customers `j ∉ customers t`. -/
theorem IsCdnBinaryPlan.eq_zero_of_notMem_customers {G : Digraph V} {customers : Fin p → Set C}
    {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f) (t : Fin p) (i : V) {j : C}
    (hj : j ∉ customers t) : f t i j = 0 := by
  by_contra hne; exact hj (hf.mem_customers_of_ne_zero hne)

end CdnBinaryPlan

section CdnEdgeEgress

variable {V C : Type*} [Fintype C] {p : ℕ}

/-- Egress bandwidth load of server `i` to customers in slot `t` under demands `w` and assignment
plan `f`. -/
@[expose] def cdnEdgeEgress (w : Fin p → C → ℝ) (f : Fin p → V → C → ℕ) (i : V) (t : Fin p) : ℝ :=
  ∑ j : C, w t j * (f t i j : ℝ)
/-- Definitional unfolding of `cdnEdgeEgress`. -/
lemma cdnEdgeEgress_def (w : Fin p → C → ℝ) (f : Fin p → V → C → ℕ) :
    cdnEdgeEgress w f = fun i t ↦ ∑ j : C, w t j * (f t i j : ℝ) := rfl
/-- Pointwise evaluation of `cdnEdgeEgress`. -/
@[simp, grind =] theorem cdnEdgeEgress_apply (w : Fin p → C → ℝ) (f : Fin p → V → C → ℕ) (i : V)
    (t : Fin p) :
    cdnEdgeEgress w f i t = ∑ j : C, w t j * (f t i j : ℝ) := rfl
/-- Under `IsCdnBinaryPlan`, `cdnEdgeEgress` vanishes at non-edge servers. -/
theorem IsCdnBinaryPlan.cdnEdgeEgress_eq_zero_of_not_isSink {G : Digraph V}
    {customers : Fin p → Set C} {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f)
    (w : Fin p → C → ℝ) {i : V} (hi : ¬ G.IsSink i) (t : Fin p) :
    cdnEdgeEgress w f i t = 0 := by
  simp [cdnEdgeEgress_apply, hf.eq_zero_of_not_isSink t hi]
/-- Edge-server egress is nonnegative under nonnegative active customer demands. -/
theorem cdnEdgeEgress_nonneg {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {f : Fin p → V → C → ℕ} (hf : IsCdnBinaryPlan G customers f)
    {t : Fin p} (hw : ∀ j ∈ customers t, 0 ≤ w t j) (i : V) :
    0 ≤ cdnEdgeEgress w f i t := by
  rw [cdnEdgeEgress_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hj : j ∈ customers t
  · exact mul_nonneg (hw j hj) (Nat.cast_nonneg _)
  · simp [hf.eq_zero_of_notMem_customers t i hj]

end CdnEdgeEgress

section RecursiveEgress

variable {V : Type*}

private noncomputable def cdnEgressAux [Fintype V] (G : Digraph V)
    (edgeLoad missProb : V → ℝ) : ℕ → V → ℝ :=
  Nat.rec edgeLoad fun _ prev k ↦ by
    classical
    exact if G.IsSink k then edgeLoad k else
      ∑ i : V, if G.Adj k i then missProb i * prev i else 0

private lemma cdnEgressAux_succ_of_isSink [Fintype V] (G : Digraph V) (edgeLoad missProb : V → ℝ)
    (n : ℕ) {k : V} (hk : G.IsSink k) :
    cdnEgressAux G edgeLoad missProb (n + 1) k = edgeLoad k := by
  classical simp [cdnEgressAux, hk]

private lemma cdnEgressAux_succ_of_not_isSink [Fintype V] (G : Digraph V)
    (edgeLoad missProb : V → ℝ) (n : ℕ) {k : V} (hk : ¬ G.IsSink k) :
    cdnEgressAux G edgeLoad missProb (n + 1) k =
      ∑ i : V, (G.outNeighborSet k).indicator
        (fun i ↦ missProb i * cdnEgressAux G edgeLoad missProb n i) i := by
  classical
  change (if G.IsSink k then edgeLoad k else
    ∑ i : V, if G.Adj k i then missProb i * cdnEgressAux G edgeLoad missProb n i else 0) = _
  rw [ite_eq_right hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hadj : G.Adj k i <;> simp [hadj]

private lemma cdnEgressAux_eq_of_vertexHeight_le [Fintype V] {G : Digraph V} (hAcyc : G.IsAcyclic)
    (edgeLoad missProb : V → ℝ) :
    ∀ n m : ℕ, n ≤ m → ∀ k : V, G.vertexHeight k ≤ n →
      cdnEgressAux G edgeLoad missProb m k = cdnEgressAux G edgeLoad missProb n k
  | 0, m, _, k, hk => by
    have hsink := (G.vertexHeight_eq_zero_iff_isSink hAcyc).mp (Nat.eq_zero_of_le_zero hk)
    cases m with
    | zero => rfl
    | succ m' => exact cdnEgressAux_succ_of_isSink G edgeLoad missProb m' hsink
  | n + 1, m, hnm, k, hk => by
    cases m with
    | zero => exact (Nat.not_succ_le_zero n hnm).elim
    | succ m' =>
      by_cases hsink : G.IsSink k
      · rw [cdnEgressAux_succ_of_isSink G edgeLoad missProb m' hsink,
          cdnEgressAux_succ_of_isSink G edgeLoad missProb n hsink]
      · rw [cdnEgressAux_succ_of_not_isSink G edgeLoad missProb m' hsink,
          cdnEgressAux_succ_of_not_isSink G edgeLoad missProb n hsink]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hadj : G.Adj k i
        · have hhi : G.vertexHeight i ≤ n := by
            have := G.succ_vertexHeight_le_of_adj hAcyc hadj; omega
          have ih := cdnEgressAux_eq_of_vertexHeight_le hAcyc edgeLoad missProb n m'
            (Nat.le_of_succ_le_succ hnm) i hhi
          simp [hadj, ih]
        · simp [hadj]

private lemma vertexHeight_add_one_le_card [Fintype V] {G : Digraph V} (hAcyc : G.IsAcyclic)
    (k : V) : G.vertexHeight k + 1 ≤ Fintype.card V := by
  obtain ⟨l, p, _, hp⟩ := G.exists_isSink_arrowWalk_length_eq_vertexHeight hAcyc k
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hAcyc.isPath_arrowWalk p)
  have hle : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ k l p
  omega

private lemma cdnEgressAux_nonneg [Fintype V] (G : Digraph V) (edgeLoad missProb : V → ℝ)
    (hedge : ∀ i, 0 ≤ edgeLoad i) (hmiss : ∀ i, 0 ≤ missProb i) :
    ∀ n k, 0 ≤ cdnEgressAux G edgeLoad missProb n k
  | 0, k => hedge k
  | n + 1, k => by
    by_cases hk : G.IsSink k
    · rw [cdnEgressAux_succ_of_isSink G edgeLoad missProb n hk]; exact hedge k
    · rw [cdnEgressAux_succ_of_not_isSink G edgeLoad missProb n hk]
      refine Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun i _ ↦ ?_) i
      exact mul_nonneg (hmiss i) (cdnEgressAux_nonneg G edgeLoad missProb hedge hmiss n i)

private lemma cdnEgressAux_mono [Fintype V] (G : Digraph V)
    (edgeLoad edgeLoad' missProb missProb' : V → ℝ)
    (hedge0 : ∀ i, 0 ≤ edgeLoad i) (hmiss0 : ∀ i, 0 ≤ missProb i)
    (hedge : ∀ i, edgeLoad i ≤ edgeLoad' i) (hmiss : ∀ i, missProb i ≤ missProb' i) :
    ∀ n k, cdnEgressAux G edgeLoad missProb n k ≤ cdnEgressAux G edgeLoad' missProb' n k
  | 0, k => hedge k
  | n + 1, k => by
    by_cases hk : G.IsSink k
    · rw [cdnEgressAux_succ_of_isSink G edgeLoad missProb n hk,
        cdnEgressAux_succ_of_isSink G edgeLoad' missProb' n hk]; exact hedge k
    · rw [cdnEgressAux_succ_of_not_isSink G edgeLoad missProb n hk,
        cdnEgressAux_succ_of_not_isSink G edgeLoad' missProb' n hk]
      refine Finset.sum_le_sum fun i _ ↦ Set.indicator_le_indicator ?_
      exact mul_le_mul (hmiss i)
        (cdnEgressAux_mono G edgeLoad edgeLoad' missProb missProb' hedge0 hmiss0 hedge hmiss n i)
        (cdnEgressAux_nonneg G edgeLoad missProb hedge0 hmiss0 n i) ((hmiss0 i).trans (hmiss i))

/-- Concrete recursive CDN egress bandwidth operator at server `k : V`, evaluating `edgeLoad k` at
edge servers (`G.IsSink k`) and summing `missProb i * cdnRecursiveEgress G edgeLoad missProb i`
over child servers `i` (`G.Adj k i`) at source and central servers. -/
@[expose]
noncomputable def cdnRecursiveEgress [Finite V] (G : Digraph V) (edgeLoad missProb : V → ℝ)
    (k : V) : ℝ :=
  let _ : Fintype V := Fintype.ofFinite V
  Nat.rec edgeLoad (fun _ prev v ↦ by
    classical
    exact if G.IsSink v then edgeLoad v else
      ∑ i : V, if G.Adj v i then missProb i * prev i else 0)
    (Fintype.card V) k

private lemma cdnRecursiveEgress_eq_aux [Fintype V] (G : Digraph V) (edgeLoad missProb : V → ℝ)
    (k : V) :
    cdnRecursiveEgress G edgeLoad missProb k =
      cdnEgressAux G edgeLoad missProb (Fintype.card V) k := by
  rw [cdnRecursiveEgress, Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›]; rfl

/-- At an edge server (`G.IsSink k`), `cdnRecursiveEgress` returns `edgeLoad k`. -/
theorem cdnRecursiveEgress_of_isSink [Finite V] (G : Digraph V) (edgeLoad missProb : V → ℝ)
    {k : V} (hk : G.IsSink k) :
    cdnRecursiveEgress G edgeLoad missProb k = edgeLoad k := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [cdnRecursiveEgress_eq_aux]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨k⟩).ne'
  rw [hm]; exact cdnEgressAux_succ_of_isSink G edgeLoad missProb m hk

/-- Recursive unfolding of `cdnRecursiveEgress` at a source or central server (`¬ G.IsSink k`)
in any acyclic digraph `G`. -/
theorem cdnRecursiveEgress_of_not_isSink [Fintype V] {G : Digraph V} (hAcyc : G.IsAcyclic)
    (edgeLoad missProb : V → ℝ) {k : V} (hk : ¬ G.IsSink k) :
    cdnRecursiveEgress G edgeLoad missProb k =
      ∑ i : V, (G.outNeighborSet k).indicator
        (fun i ↦ missProb i * cdnRecursiveEgress G edgeLoad missProb i) i := by
  rw [cdnRecursiveEgress_eq_aux]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨k⟩).ne'
  have hhk : G.vertexHeight k ≤ m := by have := vertexHeight_add_one_le_card hAcyc k; omega
  rw [hm, cdnEgressAux_succ_of_not_isSink G edgeLoad missProb m hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hadj : G.Adj k i
  · have hhi : G.vertexHeight i ≤ m := by
      have := G.succ_vertexHeight_le_of_adj hAcyc hadj; omega
    have h1 := cdnEgressAux_eq_of_vertexHeight_le hAcyc edgeLoad missProb
      (G.vertexHeight i) m hhi i le_rfl
    have h2 := cdnEgressAux_eq_of_vertexHeight_le hAcyc edgeLoad missProb
      (G.vertexHeight i) (Fintype.card V) (hhi.trans (by omega)) i le_rfl
    simp only [Set.indicator_of_mem (G.mem_outNeighborSet_iff.mpr hadj)]
    rw [cdnRecursiveEgress_eq_aux, h1, ← h2]
  · simp [hadj]

/-- Exact recovery of the two-layer CDN egress formula: when every child of an internal server `k`
is an edge server (`G.IsSink`), `cdnRecursiveEgress` equals the direct weighted sum of child
edge-server loads. -/
theorem cdnRecursiveEgress_of_children_isSink [Fintype V] {G : Digraph V} (hAcyc : G.IsAcyclic)
    (edgeLoad missProb : V → ℝ) {k : V} (hk : ¬ G.IsSink k)
    (hch : ∀ i, G.Adj k i → G.IsSink i) :
    cdnRecursiveEgress G edgeLoad missProb k =
      ∑ i : V, (G.outNeighborSet k).indicator (fun i ↦ missProb i * edgeLoad i) i := by
  rw [cdnRecursiveEgress_of_not_isSink hAcyc edgeLoad missProb hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hadj : G.Adj k i
  · simp [hadj, cdnRecursiveEgress_of_isSink G edgeLoad missProb (hch i hadj)]
  · simp [hadj]

/-- Nonnegativity of `cdnRecursiveEgress` under nonnegative leaf loads and cache-miss rates. -/
theorem cdnRecursiveEgress_nonneg [Finite V] (G : Digraph V) (edgeLoad missProb : V → ℝ)
    (hedge : ∀ i, 0 ≤ edgeLoad i) (hmiss : ∀ i, 0 ≤ missProb i) (k : V) :
    0 ≤ cdnRecursiveEgress G edgeLoad missProb k := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [cdnRecursiveEgress_eq_aux]
  exact cdnEgressAux_nonneg G edgeLoad missProb hedge hmiss (Fintype.card V) k

/-- Monotonicity of `cdnRecursiveEgress` in both leaf edge-server loads and cache-miss
probabilities. -/
theorem cdnRecursiveEgress_le_cdnRecursiveEgress [Finite V] (G : Digraph V)
    {edgeLoad edgeLoad' missProb missProb' : V → ℝ}
    (hedge0 : ∀ i, 0 ≤ edgeLoad i) (hmiss0 : ∀ i, 0 ≤ missProb i)
    (hedge : ∀ i, edgeLoad i ≤ edgeLoad' i) (hmiss : ∀ i, missProb i ≤ missProb' i) (k : V) :
    cdnRecursiveEgress G edgeLoad missProb k ≤ cdnRecursiveEgress G edgeLoad' missProb' k := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [cdnRecursiveEgress_eq_aux, cdnRecursiveEgress_eq_aux]
  exact cdnEgressAux_mono G edgeLoad edgeLoad' missProb missProb' hedge0 hmiss0 hedge hmiss
    (Fintype.card V) k

end RecursiveEgress

section CdnFormulation

section WithFiniteV

variable {V C : Type*} [Finite V] [Fintype C] {p : ℕ}

/-- Unified server egress bandwidth profile for `CDN-BA`, returning `cdnEdgeEgress w f v t` at
edge servers `v` (`G.IsSink v`) and `cdnRecursiveEgress` at source and central servers. -/
@[expose] noncomputable def cdnServerEgress (G : Digraph V) (w : Fin p → C → ℝ)
    (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) (v : V) (t : Fin p) : ℝ :=
  cdnRecursiveEgress G (fun i ↦ cdnEdgeEgress w f i t) (missProb t) v
/-- Definitional unfolding of `cdnServerEgress`. -/
lemma cdnServerEgress_def (G : Digraph V) (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ)
    (f : Fin p → V → C → ℕ) : cdnServerEgress G w missProb f =
      fun v t ↦ cdnRecursiveEgress G (fun i ↦ cdnEdgeEgress w f i t) (missProb t) v := rfl
/-- Pointwise evaluation of `cdnServerEgress`. -/
@[simp, grind =] theorem cdnServerEgress_apply (G : Digraph V) (w : Fin p → C → ℝ)
    (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) (v : V) (t : Fin p) :
    cdnServerEgress G w missProb f v t =
      cdnRecursiveEgress G (fun i ↦ cdnEdgeEgress w f i t) (missProb t) v := rfl
/-- At an edge server `i` (`G.IsSink i`), `cdnServerEgress` equals `cdnEdgeEgress`. -/
theorem cdnServerEgress_of_isSink (G : Digraph V) (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ)
    (f : Fin p → V → C → ℕ) {i : V} (hi : G.IsSink i) (t : Fin p) :
    cdnServerEgress G w missProb f i t = cdnEdgeEgress w f i t :=
  cdnRecursiveEgress_of_isSink G (fun v ↦ cdnEdgeEgress w f v t) (missProb t) hi
/-- Nonnegativity of `cdnServerEgress` under a binary CDN plan, nonnegative active customer
demands, and nonnegative cache-miss probabilities. -/
theorem cdnServerEgress_nonneg {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnBinaryPlan G customers f) {t : Fin p} (hw : ∀ j ∈ customers t, 0 ≤ w t j)
    (hmiss : ∀ v, 0 ≤ missProb t v) (v : V) :
    0 ≤ cdnServerEgress G w missProb f v t :=
  cdnRecursiveEgress_nonneg G (fun i ↦ cdnEdgeEgress w f i t) (missProb t)
    (cdnEdgeEgress_nonneg hf hw) hmiss v

end WithFiniteV

section WithFintypeV

variable {V C : Type*} [Fintype V] [Fintype C] {p : ℕ}

/-- Exact recovery of the two-layer CDN server egress equation when every child of internal server
`k` is an edge server. -/
theorem cdnServerEgress_of_children_isSink {G : Digraph V} (hAcyc : G.IsAcyclic)
    (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) {k : V}
    (hk : ¬ G.IsSink k) (hch : ∀ i, G.Adj k i → G.IsSink i) (t : Fin p) :
    cdnServerEgress G w missProb f k t =
      ∑ i : V, (G.outNeighborSet k).indicator
        (fun i ↦ missProb t i * cdnEdgeEgress w f i t) i :=
  cdnRecursiveEgress_of_children_isSink hAcyc (fun v ↦ cdnEdgeEgress w f v t) (missProb t) hk hch

/-- Total 95th-percentile billing cost across all CDN servers (edge, central, and source). -/
@[expose] noncomputable def cdnTotalCost [NeZero p] (u : V → ℝ) (G : Digraph V) (w : Fin p → C → ℝ)
    (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) : ℝ :=
  ∑ v : V, u v * percentile95 (cdnServerEgress G w missProb f v)
/-- Definitional unfolding of `cdnTotalCost`. -/
lemma cdnTotalCost_def [NeZero p] (u : V → ℝ) (G : Digraph V) (w : Fin p → C → ℝ)
    (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) : cdnTotalCost u G w missProb f =
      ∑ v : V, u v * percentile95 (cdnServerEgress G w missProb f v) := rfl
/-- Pointwise sum formula for `cdnTotalCost`. -/
@[simp, grind =] theorem cdnTotalCost_apply [NeZero p] (u : V → ℝ) (G : Digraph V)
    (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) :
    cdnTotalCost u G w missProb f =
      ∑ v : V, u v * percentile95 (cdnServerEgress G w missProb f v) := rfl

/-- Exact decomposition of `cdnTotalCost` into edge-server billing cost (`G.IsSink i`) plus
source/central-server billing cost (`¬ G.IsSink k`). -/
theorem cdnTotalCost_eq_edge_add_internal [NeZero p] (u : V → ℝ) (G : Digraph V)
    (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (f : Fin p → V → C → ℕ) :
    cdnTotalCost u G w missProb f =
      (∑ i : V, {i : V | G.IsSink i}.indicator
        (fun i ↦ u i * percentile95 (fun t ↦ cdnEdgeEgress w f i t)) i) +
      (∑ k : V, {k : V | ¬ G.IsSink k}.indicator
        (fun k ↦ u k * percentile95 (cdnServerEgress G w missProb f k)) k) := by
  rw [cdnTotalCost_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : G.IsSink v
  · have hprof : cdnServerEgress G w missProb f v = fun t ↦ cdnEdgeEgress w f v t :=
      funext fun t ↦ cdnServerEgress_of_isSink G w missProb f hv t
    simp [hv, hprof]
  · simp [hv]

/-- Feasibility predicate for `CDN-BA`: `f` is a binary edge-server-to-customer plan assigning
every active customer `j ∈ customers t` to exactly one edge server and respecting egress capacities
`c v` at all servers `v : V`. -/
@[expose] def IsCdnFeasible (G : Digraph V) (customers : Fin p → Set C) (w : Fin p → C → ℝ)
    (missProb : Fin p → V → ℝ) (c : V → ℝ) (f : Fin p → V → C → ℕ) : Prop :=
  IsCdnBinaryPlan G customers f ∧ (∀ t, ∀ j ∈ customers t, ∑ i : V, f t i j = 1) ∧
    (∀ t v, cdnServerEgress G w missProb f v t ≤ c v)
/-- Definitional unfolding of `IsCdnFeasible`. -/
lemma isCdnFeasible_def (G : Digraph V) (customers : Fin p → Set C) (w : Fin p → C → ℝ)
    (missProb : Fin p → V → ℝ) (c : V → ℝ) (f : Fin p → V → C → ℕ) :
    IsCdnFeasible G customers w missProb c f = (IsCdnBinaryPlan G customers f ∧
      (∀ t, ∀ j ∈ customers t, ∑ i : V, f t i j = 1) ∧
      (∀ t v, cdnServerEgress G w missProb f v t ≤ c v)) := rfl
/-- Characterization of `IsCdnFeasible`. -/
@[simp, grind =] theorem isCdnFeasible_iff {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ} :
    IsCdnFeasible G customers w missProb c f ↔ IsCdnBinaryPlan G customers f ∧
      (∀ t, ∀ j ∈ customers t, ∑ i : V, f t i j = 1) ∧
      (∀ t v, cdnServerEgress G w missProb f v t ≤ c v) := .rfl
/-- Every CDN-feasible plan is a CDN binary plan. -/
theorem IsCdnFeasible.isCdnBinaryPlan {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) : IsCdnBinaryPlan G customers f := hf.1
/-- Customer assignment constraint extracted from `IsCdnFeasible`. -/
theorem IsCdnFeasible.customer_assign_eq_one {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) (t : Fin p) {j : C} (hj : j ∈ customers t) :
    ∑ i : V, f t i j = 1 := hf.2.1 t j hj
/-- Server egress capacity constraint extracted from `IsCdnFeasible`. -/
theorem IsCdnFeasible.server_egress_le {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) (t : Fin p) (v : V) :
    cdnServerEgress G w missProb f v t ≤ c v := hf.2.2 t v

/-- Equivalence between unified `IsCdnFeasible` and explicitly separated edge-server and
internal-server capacity constraints. -/
theorem cdnFeasible_iff_edge_and_internal {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ} :
    IsCdnFeasible G customers w missProb c f ↔
      IsCdnBinaryPlan G customers f ∧ (∀ t, ∀ j ∈ customers t, ∑ i : V, f t i j = 1) ∧
        (∀ t i, G.IsSink i → cdnEdgeEgress w f i t ≤ c i) ∧
        (∀ t k, ¬ G.IsSink k → cdnServerEgress G w missProb f k t ≤ c k) := by
  rw [isCdnFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨he, hi⟩ t v ↦ ?_⟩
  · refine ⟨fun t i hsink ↦ ?_, fun t k hnsink ↦ h t k⟩
    rw [← cdnServerEgress_of_isSink G w missProb f hsink t]; exact h t i
  · by_cases hsink : G.IsSink v
    · rw [cdnServerEgress_of_isSink G w missProb f hsink t]; exact he t v hsink
    · exact hi t v hsink

/-- Optimality predicate for `CDN-BA`. -/
@[expose] def IsCdnOptimal [NeZero p] (u : V → ℝ) (G : Digraph V) (customers : Fin p → Set C)
    (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (c : V → ℝ) (f : Fin p → V → C → ℕ) : Prop :=
  IsCdnFeasible G customers w missProb c f ∧ ∀ f', IsCdnFeasible G customers w missProb c f' →
    cdnTotalCost u G w missProb f ≤ cdnTotalCost u G w missProb f'
/-- Definitional unfolding of `IsCdnOptimal`. -/
lemma isCdnOptimal_def [NeZero p] (u : V → ℝ) (G : Digraph V) (customers : Fin p → Set C)
    (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (c : V → ℝ) (f : Fin p → V → C → ℕ) :
    IsCdnOptimal u G customers w missProb c f = (IsCdnFeasible G customers w missProb c f ∧
      ∀ f', IsCdnFeasible G customers w missProb c f' →
        cdnTotalCost u G w missProb f ≤ cdnTotalCost u G w missProb f') := rfl
/-- Characterization of `IsCdnOptimal`. -/
@[simp, grind =] theorem isCdnOptimal_iff [NeZero p] {u : V → ℝ} {G : Digraph V}
    {customers : Fin p → Set C} {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ}
    {f : Fin p → V → C → ℕ} :
    IsCdnOptimal u G customers w missProb c f ↔ IsCdnFeasible G customers w missProb c f ∧
      ∀ f', IsCdnFeasible G customers w missProb c f' →
        cdnTotalCost u G w missProb f ≤ cdnTotalCost u G w missProb f' := .rfl
/-- Every CDN-optimal plan is CDN-feasible. -/
theorem IsCdnOptimal.isCdnFeasible [NeZero p] {u : V → ℝ} {G : Digraph V}
    {customers : Fin p → Set C} {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ}
    {f : Fin p → V → C → ℕ} (hf : IsCdnOptimal u G customers w missProb c f) :
    IsCdnFeasible G customers w missProb c f := hf.1
/-- Total cost optimality bound extracted from `IsCdnOptimal`. -/
theorem IsCdnOptimal.totalCost_le [NeZero p] {u : V → ℝ} {G : Digraph V}
    {customers : Fin p → Set C} {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ}
    {f f' : Fin p → V → C → ℕ} (hf : IsCdnOptimal u G customers w missProb c f)
    (hf' : IsCdnFeasible G customers w missProb c f') :
    cdnTotalCost u G w missProb f ≤ cdnTotalCost u G w missProb f' := hf.2 f' hf'

/-- On finite server and customer types, the set of CDN-feasible plans is finite. -/
theorem finite_setOf_isCdnFeasible (G : Digraph V) (customers : Fin p → Set C)
    (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (c : V → ℝ) :
    {f : Fin p → V → C → ℕ | IsCdnFeasible G customers w missProb c f}.Finite := by
  let toNatPlan : (Fin p → V → C → Fin 2) → (Fin p → V → C → ℕ) := fun g t i j ↦ (g t i j : ℕ)
  refine (Set.finite_range toNatPlan).subset fun f hf ↦ ?_
  refine ⟨fun t i j ↦ ⟨f t i j, by have := hf.isCdnBinaryPlan.le_one t i j; omega⟩, ?_⟩
  ext t i j; rfl

/-- Finite attainment for `CDN-BA`: whenever a CDN-feasible plan exists, a CDN-optimal plan exists.
-/
theorem exists_isCdnOptimal_of_feasible [NeZero p] (u : V → ℝ) (G : Digraph V)
    (customers : Fin p → Set C) (w : Fin p → C → ℝ) (missProb : Fin p → V → ℝ) (c : V → ℝ)
    (hfeas : ∃ f, IsCdnFeasible G customers w missProb c f) :
    ∃ f, IsCdnOptimal u G customers w missProb c f := by
  have hfin := finite_setOf_isCdnFeasible G customers w missProb c
  obtain ⟨f₀, hf₀⟩ := hfeas
  obtain ⟨f, hf_mem, hf_min⟩ :=
    hfin.toFinset.exists_min_image (cdnTotalCost u G w missProb) ⟨f₀, hfin.mem_toFinset.mpr hf₀⟩
  exact ⟨f, hfin.mem_toFinset.mp hf_mem, fun f' hf' ↦ hf_min f' (hfin.mem_toFinset.mpr hf')⟩

end WithFintypeV

end CdnFormulation

section CdnFinitePlan

/-- On finite server and customer types, the set of CDN binary plans is finite. -/
theorem finite_setOf_isCdnBinaryPlan {V C : Type*} [Finite V] [Finite C] {p : ℕ}
    (G : Digraph V) (customers : Fin p → Set C) :
    {f : Fin p → V → C → ℕ | IsCdnBinaryPlan G customers f}.Finite := by
  let toNatPlan : (Fin p → V → C → Fin 2) → (Fin p → V → C → ℕ) :=
    fun g t i j ↦ (g t i j : ℕ)
  refine (Set.finite_range toNatPlan).subset fun f hf ↦ ?_
  refine ⟨fun t i j ↦ ⟨f t i j, by have := hf.le_one t i j; omega⟩, ?_⟩
  ext t i j; rfl

end CdnFinitePlan

section CdnTreeStructure

private lemma isOutForest_of_isRootedTree {V : Type*} {G : Digraph V} (hG : G.IsRootedTree) :
    G.IsOutForest := ⟨hG.isAcyclic, fun _ _ _ h₁ h₂ ↦ hG.isRootedForest.eq_of_adj_right h₁ h₂⟩
private lemma isRootedForest_of_isOutForest {V : Type*} {F : Digraph V} (hF : F.IsOutForest) :
    F.IsRootedForest :=
  ⟨⟨hF.isOriented, hF.isAcyclic_toSimpleGraphInclusive⟩, hF.inNeighborSet_subsingleton⟩

section CdnDeliverySubdigraph

variable {V C : Type*} {p : ℕ}

/-- Spanning delivery digraph formed by the union of all root-to-assigned-edge-server paths for
active customers in time slot `t`. -/
@[expose] def cdnDeliverySubdigraph (G : Digraph V) (customers : Fin p → Set C)
    (f : Fin p → V → C → ℕ) (t : Fin p) : Digraph V where
  Adj u v := G.Adj u v ∧ ∃ i : V, (∃ j ∈ customers t, f t i j = 1) ∧
    Relation.ReflTransGen G.Adj v i
/-- Definitional unfolding of `cdnDeliverySubdigraph`. -/
lemma cdnDeliverySubdigraph_def (G : Digraph V) (customers : Fin p → Set C)
    (f : Fin p → V → C → ℕ) (t : Fin p) :
    cdnDeliverySubdigraph G customers f t =
      ⟨fun u v ↦ G.Adj u v ∧ ∃ i : V, (∃ j ∈ customers t, f t i j = 1) ∧
        Relation.ReflTransGen G.Adj v i⟩ := rfl
/-- Adjacency characterization for `cdnDeliverySubdigraph`. -/
@[simp, grind =] theorem cdnDeliverySubdigraph_adj (G : Digraph V) (customers : Fin p → Set C)
    (f : Fin p → V → C → ℕ) (t : Fin p) (u v : V) :
    (cdnDeliverySubdigraph G customers f t).Adj u v ↔
      G.Adj u v ∧ ∃ i : V, (∃ j ∈ customers t, f t i j = 1) ∧
        Relation.ReflTransGen G.Adj v i := .rfl
/-- Every arc of `cdnDeliverySubdigraph` belongs to the server tree `G`. -/
theorem cdnDeliverySubdigraph_le (G : Digraph V) (customers : Fin p → Set C)
    (f : Fin p → V → C → ℕ) (t : Fin p) : cdnDeliverySubdigraph G customers f t ≤ G :=
  fun _ _ h ↦ h.1
/-- The delivery subdigraph of a rooted tree `G` is a rooted out-forest (`Digraph.IsRootedForest`).
-/
theorem isRootedForest_cdnDeliverySubdigraph {G : Digraph V} (hG : G.IsRootedTree)
    (customers : Fin p → Set C) (f : Fin p → V → C → ℕ) (t : Fin p) :
    (cdnDeliverySubdigraph G customers f t).IsRootedForest :=
  hG.isRootedForest.anti (cdnDeliverySubdigraph_le G customers f t)
/-- The active induced delivery subgraph of a rooted tree `G` is also a rooted out-forest
(`Digraph.IsRootedForest`). -/
theorem isRootedForest_induce_active_cdnDeliverySubdigraph {G : Digraph V} (hG : G.IsRootedTree)
    (customers : Fin p → Set C) (f : Fin p → V → C → ℕ) (t : Fin p) :
    ((cdnDeliverySubdigraph G customers f t).induce
      {v : V | (cdnDeliverySubdigraph G customers f t).IsActive v}).IsRootedForest :=
  isRootedForest_of_isOutForest
    ((isOutForest_of_isRootedTree hG).anti (cdnDeliverySubdigraph_le G customers f t) |>.induce _)

end CdnDeliverySubdigraph

section CdnTreeRemarks

variable {V C : Type*} [Fintype V] [Fintype C] {p : ℕ}

/-- In a feasible CDN plan, every active customer `j ∈ customers t` is served by a unique edge
server `i : V` (`G.IsSink i` and `f t i j = 1`). -/
theorem existsUnique_edgeServer_of_isCdnFeasible {G : Digraph V} {customers : Fin p → Set C}
    {w : Fin p → C → ℝ} {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) (t : Fin p) {j : C} (hj : j ∈ customers t) :
    ∃! i : V, G.IsSink i ∧ f t i j = 1 := by
  classical
  have hsum : ∑ i : V, f t i j = 1 := hf.customer_assign_eq_one t hj
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : V, f t i j ≠ 0)
  have hi1 : f t i j = 1 := by have := hf.isCdnBinaryPlan.le_one t i j; omega
  refine ⟨i, ⟨hf.isCdnBinaryPlan.isSink_of_ne_zero hi, hi1⟩, fun i' ⟨_, hi'1⟩ ↦ ?_⟩
  by_contra hne_ii'
  have hle : f t i j + f t i' j ≤ ∑ v : V, f t v j := by
    rw [← Finset.sum_pair (f := fun v ↦ f t v j) (Ne.symm hne_ii')]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- On a nonempty rooted CDN server tree `G`, every feasible plan assigns each active customer
`j ∈ customers t` to an edge server `i` reached from the unique root `r` of `G` by a unique
directed walk `TauCeti.ArrowWalk G.AdjHom r i`. -/
theorem existsUnique_arrowWalk_root_to_edgeServer [Nonempty V] {G : Digraph V}
    (hG : G.IsRootedTree) {customers : Fin p → Set C} {w : Fin p → C → ℝ}
    {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) (t : Fin p) {j : C} (hj : j ∈ customers t) :
    ∃! r : V, G.IsSource r ∧
      ∃! i : V, G.IsSink i ∧ f t i j = 1 ∧ Nonempty (TauCeti.ArrowWalk G.AdjHom r i) ∧
        Subsingleton (TauCeti.ArrowWalk G.AdjHom r i) := by
  obtain ⟨r, ⟨hrsrc, hrreach⟩, _⟩ := hG.existsUnique_root
  obtain ⟨i, ⟨hisink, hi1⟩, hiuniq⟩ := existsUnique_edgeServer_of_isCdnFeasible hf t hj
  have hout : G.IsOutForest := isOutForest_of_isRootedTree hG
  refine ⟨r, ⟨hrsrc, ?_⟩, fun r' ⟨hr'src, hi'⟩ ↦ ?_⟩
  · refine ⟨i, ⟨hisink, hi1, Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hrreach i),
      hout.arrowWalk_subsingleton r i⟩, fun i' ⟨hisink', hi'1, _⟩ ↦ hiuniq i' ⟨hisink', hi'1⟩⟩
  · obtain ⟨i', ⟨hisink', hi'1, ⟨p'⟩, _⟩, -⟩ := hi'
    have hr'i : Relation.ReflTransGen G.Adj r' i :=
      (hiuniq i' ⟨hisink', hi'1⟩) ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p'⟩
    rcases hout.comparable_of_reflTransGen_right hr'i (hrreach i) with hr'r | hrr'
    · exact hrsrc.eq_of_reflTransGen hr'r
    · exact (hr'src.eq_of_reflTransGen hrr').symm

/-- **Remark 2 (flow replication at internal servers)**: in any feasible CDN plan on a rooted tree
`G`, every internal/source server (`¬ G.IsSink v`) automatically satisfies
`inDegree ≤ outDegree` in the active delivery subdigraph. -/
theorem inDegree_le_outDegree_cdnDeliverySubdigraph_of_not_isSink {G : Digraph V}
    (hG : G.IsRootedTree) {customers : Fin p → Set C} {w : Fin p → C → ℝ}
    {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) (t : Fin p) {v : V} (hv : ¬ G.IsSink v) :
    (cdnDeliverySubdigraph G customers f t).inDegree v ≤
      (cdnDeliverySubdigraph G customers f t).outDegree v := by
  let D := cdnDeliverySubdigraph G customers f t
  have hin : D.inDegree v ≤ 1 :=
    (isRootedForest_cdnDeliverySubdigraph hG customers f t).inDegree_le_one v
  by_cases h0 : D.inDegree v = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨u, _, i, ⟨j, hj, hij1⟩, hvi⟩ := D.inDegree_pos_iff.mp (Nat.pos_of_ne_zero h0)
    have hvne : v ≠ i := fun heq ↦
      hv (heq ▸ hf.isCdnBinaryPlan.isSink_of_ne_zero (hij1 ▸ one_ne_zero))
    obtain ⟨w', hvw', hw'i⟩ := (Relation.ReflTransGen.cases_head hvi).resolve_left hvne
    have hout : 1 ≤ D.outDegree v := D.outDegree_pos_iff.mpr ⟨w', hvw', i, ⟨j, hj, hij1⟩, hw'i⟩
    change D.inDegree v ≤ D.outDegree v; omega

/-- **Remark 1 (source transmission from root)**: on a nontrivial rooted CDN tree `G`, whenever at
least one customer is active in slot `t`, the unique root server `r` has positive outdegree
(`1 ≤ outDegree r`) in the delivery subdigraph. -/
theorem one_le_outDegree_root_cdnDeliverySubdigraph [Nontrivial V] {G : Digraph V}
    (hG : G.IsRootedTree) {customers : Fin p → Set C} {w : Fin p → C → ℝ}
    {missProb : Fin p → V → ℝ} {c : V → ℝ} {f : Fin p → V → C → ℕ}
    (hf : IsCdnFeasible G customers w missProb c f) {t : Fin p} (hne : (customers t).Nonempty)
    {r : V} (hr : G.IsSource r) :
    1 ≤ (cdnDeliverySubdigraph G customers f t).outDegree r := by
  obtain ⟨r₀, ⟨_, hr₀reach⟩, -⟩ := hG.existsUnique_root
  have hr₀r : r₀ = r := hr.eq_of_reflTransGen (hr₀reach r)
  subst hr₀r
  obtain ⟨j, hj⟩ := hne
  obtain ⟨i, ⟨hisink, hij1⟩, -⟩ := existsUnique_edgeServer_of_isCdnFeasible hf t hj
  have hne_ri : r₀ ≠ i := by
    rintro rfl; obtain ⟨v, hv⟩ := exists_ne r₀; exact hv (hisink.eq_of_reflTransGen (hr₀reach v))
  obtain ⟨w', hrw', hw'i⟩ := (Relation.ReflTransGen.cases_head (hr₀reach i)).resolve_left hne_ri
  exact (cdnDeliverySubdigraph G customers f t).outDegree_pos_iff.mpr
    ⟨w', hrw', i, ⟨j, hj, hij1⟩, hw'i⟩

end CdnTreeRemarks

end CdnTreeStructure

end ContentDeliveryNetwork

/-! ### 2. Live Video Delivery Network (`LVDN-BA`) -/

section LiveVideoDeliveryNetwork

section LvdnGraphAndPlan

variable {U : Type*} {p : ℕ}

/-- Active node universe `V^{(t)} = V ∪ S^{(t)} ∪ ⋃_{s ∈ S^{(t)}} D_s^{(t)}` for `LVDN-BA` in
time slot `t`. -/
@[expose] def lvdnNodes (servers : Set U) (producers : Fin p → Set U) (viewers : Fin p → U → Set U)
    (t : Fin p) : Set U := servers ∪ producers t ∪ ⋃ s ∈ producers t, viewers t s
/-- Definitional unfolding of `lvdnNodes`. -/
lemma lvdnNodes_def (servers : Set U) (producers : Fin p → Set U) (viewers : Fin p → U → Set U)
    (t : Fin p) :
    lvdnNodes servers producers viewers t =
      servers ∪ producers t ∪ ⋃ s ∈ producers t, viewers t s := rfl
/-- Membership characterization for `lvdnNodes`. -/
@[simp, grind =] theorem mem_lvdnNodes_iff {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {t : Fin p} {x : U} :
    x ∈ lvdnNodes servers producers viewers t ↔
      x ∈ servers ∨ x ∈ producers t ∨ ∃ s ∈ producers t, x ∈ viewers t s := by
  simp [lvdnNodes_def, or_assoc]

/-- Available loopless link digraph on `lvdnNodes servers producers viewers t` in slot `t`. -/
@[expose] def lvdnAvail (servers : Set U) (producers : Fin p → Set U) (viewers : Fin p → U → Set U)
    (t : Fin p) : Digraph U where
  Adj i j := i ∈ lvdnNodes servers producers viewers t ∧
    j ∈ lvdnNodes servers producers viewers t ∧ i ≠ j
/-- Definitional unfolding of `lvdnAvail`. -/
lemma lvdnAvail_def (servers : Set U) (producers : Fin p → Set U) (viewers : Fin p → U → Set U)
    (t : Fin p) :
    lvdnAvail servers producers viewers t =
      ⟨fun i j ↦ i ∈ lvdnNodes servers producers viewers t ∧
        j ∈ lvdnNodes servers producers viewers t ∧ i ≠ j⟩ := rfl
/-- Adjacency characterization for `lvdnAvail`. -/
@[simp, grind =] theorem lvdnAvail_adj (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (t : Fin p) (i j : U) :
    (lvdnAvail servers producers viewers t).Adj i j ↔
      i ∈ lvdnNodes servers producers viewers t ∧
        j ∈ lvdnNodes servers producers viewers t ∧ i ≠ j := .rfl
/-- `lvdnAvail` is loopless in every time slot `t`. -/
theorem isLoopless_lvdnAvail (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (t : Fin p) :
    (lvdnAvail servers producers viewers t).IsLoopless := fun _ h ↦ h.2.2 rfl

/-- Binary routing plan predicate for `LVDN-BA`, reusing `IsBinaryPlan` on `lvdnAvail`. -/
@[expose] def IsLvdnBinaryPlan (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (f : Fin p → U → U → U → ℕ) : Prop :=
  IsBinaryPlan (lvdnAvail servers producers viewers) producers f
/-- Definitional unfolding of `IsLvdnBinaryPlan`. -/
lemma isLvdnBinaryPlan_def (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (f : Fin p → U → U → U → ℕ) :
    IsLvdnBinaryPlan servers producers viewers f =
      IsBinaryPlan (lvdnAvail servers producers viewers) producers f := rfl
/-- Characterization of `IsLvdnBinaryPlan` via `IsBinaryPlan`. -/
theorem isLvdnBinaryPlan_iff_isBinaryPlan {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {f : Fin p → U → U → U → ℕ} :
    IsLvdnBinaryPlan servers producers viewers f ↔
      IsBinaryPlan (lvdnAvail servers producers viewers) producers f := .rfl
/-- Expanded characterization of `IsLvdnBinaryPlan`. -/
@[simp, grind =] theorem isLvdnBinaryPlan_iff {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {f : Fin p → U → U → U → ℕ} :
    IsLvdnBinaryPlan servers producers viewers f ↔
      (∀ t s i j, f t s i j ≤ 1) ∧
        (∀ t s i j, f t s i j ≠ 0 → s ∈ producers t ∧
          (lvdnAvail servers producers viewers t).Adj i j) := isBinaryPlan_iff

/-- Internal server-to-server routing subplan extracted from a full LVDN plan `f`. -/
@[expose] noncomputable def lvdnInternalServerPlan (servers : Set U) (f : Fin p → U → U → U → ℕ) :
    Fin p → U → U → U → ℕ :=
  fun t s i j ↦ by classical exact if i ∈ servers ∧ j ∈ servers then f t s i j else 0
/-- Definitional unfolding of `lvdnInternalServerPlan`. -/
lemma lvdnInternalServerPlan_def (servers : Set U) (f : Fin p → U → U → U → ℕ) :
    lvdnInternalServerPlan servers f =
      fun t s i j ↦ by classical exact if i ∈ servers ∧ j ∈ servers then f t s i j else 0 := rfl

/-- Two-stage divide-and-conquer synthesis (Remark 3): combine Step 1 access assignments
(`upload`, `delivery`) and Step 2 internal server routing (`g`) into an LVDN routing plan. -/
@[expose] noncomputable def lvdnTwoStagePlan (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (upload : Fin p → U → U) (delivery : Fin p → U → U → U)
    (g : Fin p → U → U → U → ℕ) : Fin p → U → U → U → ℕ :=
  fun t s i j ↦ by
    classical
    exact if s ∈ producers t then
      (if i = s ∧ j = upload t s then 1 else if i ∈ servers ∧ j ∈ servers then g t s i j
        else if j ∈ viewers t s ∧ i = delivery t s j then 1 else 0)
    else 0

end LvdnGraphAndPlan

section LvdnFormulation

variable {U : Type*} [Fintype U] {p : ℕ}

/-- Server egress bandwidth in `LVDN-BA`, coinciding with `nbaEgress`. -/
@[expose]
def lvdnServerEgress (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) (i : U) (t : Fin p) : ℝ :=
  nbaEgress w f i t
/-- Definitional unfolding of `lvdnServerEgress`. -/
lemma lvdnServerEgress_def (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) :
    lvdnServerEgress w f = nbaEgress w f := rfl
/-- Pointwise evaluation of `lvdnServerEgress`. -/
@[simp, grind =] theorem lvdnServerEgress_apply (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ)
    (i : U) (t : Fin p) :
    lvdnServerEgress w f i t = ∑ s : U, w t s * (∑ j : U, (f t s i j : ℝ)) :=
  nbaEgress_apply w f i t
/-- Server ingress bandwidth in `LVDN-BA`, coinciding with `nbaIngress`. -/
@[expose]
def lvdnServerIngress (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) (i : U) (t : Fin p) : ℝ :=
  nbaIngress w f i t
/-- Definitional unfolding of `lvdnServerIngress`. -/
lemma lvdnServerIngress_def (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) :
    lvdnServerIngress w f = nbaIngress w f := rfl
/-- Pointwise evaluation of `lvdnServerIngress`. -/
@[simp, grind =] theorem lvdnServerIngress_apply (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ)
    (i : U) (t : Fin p) :
    lvdnServerIngress w f i t = ∑ s : U, w t s * (∑ h : U, (f t s h i : ℝ)) :=
  nbaIngress_apply w f i t
/-- Total 95th-percentile server egress billing cost for `LVDN-BA`. -/
@[expose]
noncomputable def lvdnTotalCost [NeZero p] (u : U → ℝ) (servers : Set U) (w : Fin p → U → ℝ)
    (f : Fin p → U → U → U → ℕ) : ℝ :=
  ∑ i : U, servers.indicator (fun i ↦ u i * percentile95 (lvdnServerEgress w f i)) i
/-- Definitional unfolding of `lvdnTotalCost`. -/
lemma lvdnTotalCost_def [NeZero p] (u : U → ℝ) (servers : Set U) (w : Fin p → U → ℝ)
    (f : Fin p → U → U → U → ℕ) : lvdnTotalCost u servers w f =
      ∑ i : U, servers.indicator (fun i ↦ u i * percentile95 (lvdnServerEgress w f i)) i := rfl
/-- Pointwise evaluation of `lvdnTotalCost`. -/
@[simp, grind =] theorem lvdnTotalCost_apply [NeZero p] (u : U → ℝ) (servers : Set U)
    (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) : lvdnTotalCost u servers w f =
      ∑ i : U, servers.indicator (fun i ↦ u i * percentile95 (lvdnServerEgress w f i)) i := rfl

/-- Feasibility predicate for `LVDN-BA`: binary routing on `lvdnAvail`, single-server upload per
producer, single-server delivery per viewer, server egress capacities, and server replication flow
inequality `inDegree ≤ outDegree`. -/
@[expose]
def IsLvdnFeasible (servers : Set U) (producers : Fin p → Set U) (viewers : Fin p → U → Set U)
    (w : Fin p → U → ℝ) (c : U → ℝ) (f : Fin p → U → U → U → ℕ) : Prop :=
  IsLvdnBinaryPlan servers producers viewers f ∧
    (∀ t, ∀ s ∈ producers t, (∑ j : U, servers.indicator (fun j ↦ f t s s j) j) = 1) ∧
    (∀ t, ∀ s ∈ producers t, ∀ j ∈ viewers t s,
      (∑ i : U, servers.indicator (fun i ↦ f t s i j) i) = 1) ∧
    (∀ t, ∀ i ∈ servers, lvdnServerEgress w f i t ≤ c i) ∧
    (∀ t, ∀ s ∈ producers t, ∀ j ∈ servers, ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k)
/-- Definitional unfolding of `IsLvdnFeasible`. -/
lemma isLvdnFeasible_def (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (w : Fin p → U → ℝ) (c : U → ℝ) (f : Fin p → U → U → U → ℕ) :
    IsLvdnFeasible servers producers viewers w c f =
      (IsLvdnBinaryPlan servers producers viewers f ∧
        (∀ t, ∀ s ∈ producers t, (∑ j : U, servers.indicator (fun j ↦ f t s s j) j) = 1) ∧
        (∀ t, ∀ s ∈ producers t, ∀ j ∈ viewers t s,
          (∑ i : U, servers.indicator (fun i ↦ f t s i j) i) = 1) ∧
        (∀ t, ∀ i ∈ servers, lvdnServerEgress w f i t ≤ c i) ∧
        (∀ t, ∀ s ∈ producers t, ∀ j ∈ servers, ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k)) := rfl
/-- Characterization of `IsLvdnFeasible`. -/
@[simp, grind =] theorem isLvdnFeasible_iff {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ} :
    IsLvdnFeasible servers producers viewers w c f ↔
      IsLvdnBinaryPlan servers producers viewers f ∧
        (∀ t, ∀ s ∈ producers t, (∑ j : U, servers.indicator (fun j ↦ f t s s j) j) = 1) ∧
        (∀ t, ∀ s ∈ producers t, ∀ j ∈ viewers t s,
          (∑ i : U, servers.indicator (fun i ↦ f t s i j) i) = 1) ∧
        (∀ t, ∀ i ∈ servers, lvdnServerEgress w f i t ≤ c i) ∧
        (∀ t, ∀ s ∈ producers t, ∀ j ∈ servers, ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k) := .rfl
/-- Every LVDN-feasible plan is an LVDN binary plan. -/
theorem IsLvdnFeasible.isLvdnBinaryPlan {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsLvdnFeasible servers producers viewers w c f) :
    IsLvdnBinaryPlan servers producers viewers f := hf.1
/-- Server replication flow inequality extracted from `IsLvdnFeasible`. -/
theorem IsLvdnFeasible.server_flow_le {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsLvdnFeasible servers producers viewers w c f) (t : Fin p) {s : U} (hs : s ∈ producers t)
    {j : U} (hj : j ∈ servers) : ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k := hf.2.2.2.2 t s hs j hj
/-- Optimality predicate for `LVDN-BA`. -/
@[expose] def IsLvdnOptimal [NeZero p] (u : U → ℝ) (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (w : Fin p → U → ℝ) (c : U → ℝ)
    (f : Fin p → U → U → U → ℕ) : Prop :=
  IsLvdnFeasible servers producers viewers w c f ∧
    ∀ f', IsLvdnFeasible servers producers viewers w c f' →
      lvdnTotalCost u servers w f ≤ lvdnTotalCost u servers w f'
/-- Definitional unfolding of `IsLvdnOptimal`. -/
lemma isLvdnOptimal_def [NeZero p] (u : U → ℝ) (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (w : Fin p → U → ℝ) (c : U → ℝ) (f : Fin p → U → U → U → ℕ) :
    IsLvdnOptimal u servers producers viewers w c f =
      (IsLvdnFeasible servers producers viewers w c f ∧
        ∀ f', IsLvdnFeasible servers producers viewers w c f' →
          lvdnTotalCost u servers w f ≤ lvdnTotalCost u servers w f') := rfl
/-- Characterization of `IsLvdnOptimal`. -/
@[simp, grind =] theorem isLvdnOptimal_iff [NeZero p] {u : U → ℝ} {servers : Set U}
    {producers : Fin p → Set U} {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ}
    {f : Fin p → U → U → U → ℕ} :
    IsLvdnOptimal u servers producers viewers w c f ↔
      IsLvdnFeasible servers producers viewers w c f ∧
        ∀ f', IsLvdnFeasible servers producers viewers w c f' →
          lvdnTotalCost u servers w f ≤ lvdnTotalCost u servers w f' := .rfl

/-- On a finite node set, the set of LVDN-feasible plans is finite. -/
theorem finite_setOf_isLvdnFeasible (servers : Set U) (producers : Fin p → Set U)
    (viewers : Fin p → U → Set U) (w : Fin p → U → ℝ) (c : U → ℝ) :
    {f : Fin p → U → U → U → ℕ | IsLvdnFeasible servers producers viewers w c f}.Finite :=
  (finite_setOf_isBinaryPlan (lvdnAvail servers producers viewers) producers).subset
    fun _ hf ↦ hf.isLvdnBinaryPlan

/-- Finite attainment for `LVDN-BA`: whenever an LVDN-feasible plan exists, an LVDN-optimal plan
exists. -/
theorem exists_isLvdnOptimal_of_feasible [NeZero p] (u : U → ℝ) (servers : Set U)
    (producers : Fin p → Set U) (viewers : Fin p → U → Set U) (w : Fin p → U → ℝ) (c : U → ℝ)
    (hfeas : ∃ f, IsLvdnFeasible servers producers viewers w c f) :
    ∃ f, IsLvdnOptimal u servers producers viewers w c f := by
  have hfin := finite_setOf_isLvdnFeasible servers producers viewers w c
  obtain ⟨f₀, hf₀⟩ := hfeas
  obtain ⟨f, hf_mem, hf_min⟩ :=
    hfin.toFinset.exists_min_image (lvdnTotalCost u servers w) ⟨f₀, hfin.mem_toFinset.mpr hf₀⟩
  exact ⟨f, hfin.mem_toFinset.mp hf_mem, fun f' hf' ↦ hf_min f' (hfin.mem_toFinset.mpr hf')⟩

/-- **LVDN ingress-below-egress theorem**: in every feasible LVDN plan with nonnegative producer
weights, every server's ingress bandwidth is at most its egress bandwidth in each time slot. -/
theorem lvdnServerIngress_le_lvdnServerEgress {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ}
    {f : Fin p → U → U → U → ℕ} (hf : IsLvdnFeasible servers producers viewers w c f)
    {t : Fin p} (hw : ∀ s ∈ producers t, 0 ≤ w t s) {j : U} (hj : j ∈ servers) :
    lvdnServerIngress w f j t ≤ lvdnServerEgress w f j t := by
  rw [lvdnServerIngress_apply, lvdnServerEgress_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s ∈ producers t
  · refine mul_le_mul_of_nonneg_left ?_ (hw s hs)
    exact_mod_cast hf.server_flow_le t hs hj
  · have hbin : IsBinaryPlan (lvdnAvail servers producers viewers) producers f := hf.1
    simp [hbin.eq_zero_of_notMem_sources hs]

/-- **95th-percentile ingress-below-egress bound**: for every server `j ∈ servers` in a feasible
LVDN plan, the 95th percentile of ingress bandwidth is at most that of egress bandwidth. -/
theorem percentile95_lvdnServerIngress_le_egress [NeZero p] {servers : Set U}
    {producers : Fin p → Set U} {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ}
    {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsLvdnFeasible servers producers viewers w c f)
    (hw : ∀ t, ∀ s ∈ producers t, 0 ≤ w t s) {j : U} (hj : j ∈ servers) :
    percentile95 (lvdnServerIngress w f j) ≤ percentile95 (lvdnServerEgress w f j) :=
  percentile95_le_percentile95 fun t ↦ lvdnServerIngress_le_lvdnServerEgress hf (hw t) hj

/-- **Exact Egress-Billing Reduction Theorem**: the two-sided NBA server billing objective
`∑ i ∈ servers, u i * max (Q95 egress) (Q95 ingress)` reduces identically to `lvdnTotalCost` on
every LVDN-feasible plan with nonnegative producer demands. -/
theorem nbaServerBilling_eq_lvdnTotalCost [NeZero p] (u : U → ℝ) {servers : Set U}
    {producers : Fin p → Set U} {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ}
    {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsLvdnFeasible servers producers viewers w c f)
    (hw : ∀ t, ∀ s ∈ producers t, 0 ≤ w t s) :
    (∑ i : U, servers.indicator
      (fun i ↦ u i * max (percentile95 (lvdnServerEgress w f i))
        (percentile95 (lvdnServerIngress w f i))) i) =
      lvdnTotalCost u servers w f := by
  rw [lvdnTotalCost_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ servers
  · simp [hi, max_eq_left (percentile95_lvdnServerIngress_le_egress hf hw hi)]
  · simp [hi]

private lemma existsUnique_of_sum_indicator_eq_one (S : Set U) (a : U → ℕ)
    (hle : ∀ x, a x ≤ 1) (hsum : (∑ x : U, S.indicator a x) = 1) :
    ∃! x : U, x ∈ S ∧ a x = 1 := by
  classical
  have hne : ∑ x : U, S.indicator a x ≠ 0 := by omega
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hxS : x ∈ S := by by_contra hnot; simp [hnot] at hx
  have hax1 : a x = 1 := by have := hle x; rw [Set.indicator_of_mem hxS] at hx; omega
  refine ⟨x, ⟨hxS, hax1⟩, fun y ⟨hyS, hay1⟩ ↦ ?_⟩
  by_contra hxy
  have hpair : S.indicator a x + S.indicator a y ≤ ∑ z : U, S.indicator a z := by
    rw [← Finset.sum_pair (f := fun z ↦ S.indicator a z) (Ne.symm hxy)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp [hxS, hyS, hax1, hay1] at hpair; omega

/-- **Remark 3 (Step 1a — unique producer upload server)**: in every feasible LVDN plan, each
active producer `s ∈ producers t` uploads to a unique server `j ∈ servers`. -/
theorem existsUnique_uploadServer_of_isLvdnFeasible {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ}
    {f : Fin p → U → U → U → ℕ} (hf : IsLvdnFeasible servers producers viewers w c f)
    (t : Fin p) {s : U} (hs : s ∈ producers t) :
    ∃! j : U, j ∈ servers ∧ f t s s j = 1 :=
  existsUnique_of_sum_indicator_eq_one servers (fun j ↦ f t s s j)
    (fun j ↦ hf.isLvdnBinaryPlan.le_one t s s j) (hf.2.1 t s hs)

/-- **Remark 3 (Step 1b — unique viewer delivery server)**: in every feasible LVDN plan, each
active viewer `j ∈ viewers t s` receives video from a unique server `i ∈ servers`. -/
theorem existsUnique_deliveryServer_of_isLvdnFeasible {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ}
    {f : Fin p → U → U → U → ℕ} (hf : IsLvdnFeasible servers producers viewers w c f)
    (t : Fin p) {s : U} (hs : s ∈ producers t) {j : U} (hj : j ∈ viewers t s) :
    ∃! i : U, i ∈ servers ∧ f t s i j = 1 :=
  existsUnique_of_sum_indicator_eq_one servers (fun i ↦ f t s i j)
    (fun i ↦ hf.isLvdnBinaryPlan.le_one t s i j) (hf.2.2.1 t s hs j hj)

/-- **Remark 3 (two-stage synthesis)**: combining Step 1 producer/viewer access assignments with a
Step 2 server-to-server routing plan satisfying server flow balance and egress capacities produces
an `IsLvdnFeasible` plan. -/
theorem isLvdnFeasible_lvdnTwoStagePlan {servers : Set U} {producers : Fin p → Set U}
    {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ} {c : U → ℝ}
    {upload : Fin p → U → U} {delivery : Fin p → U → U → U} {g : Fin p → U → U → U → ℕ}
    (hdisj_sp : ∀ t, Disjoint servers (producers t))
    (hdisj_sv : ∀ t, ∀ s ∈ producers t, Disjoint servers (viewers t s))
    (hup : ∀ t, ∀ s ∈ producers t, upload t s ∈ servers)
    (hdel : ∀ t, ∀ s ∈ producers t, ∀ j ∈ viewers t s, delivery t s j ∈ servers)
    (hg_bin : ∀ t s i j, g t s i j ≤ 1)
    (hg_supp : ∀ t s i j, g t s i j ≠ 0 → s ∈ producers t ∧ i ∈ servers ∧ j ∈ servers ∧ i ≠ j)
    (hg_flow : ∀ t, ∀ s ∈ producers t, ∀ j ∈ servers,
      ({upload t s} : Set U).indicator (fun _ ↦ 1) j +
          (∑ i : U, servers.indicator (fun i ↦ g t s i j) i) ≤
        (∑ k : U, servers.indicator (fun k ↦ g t s j k) k) +
          ∑ v : U, ({v ∈ viewers t s | delivery t s v = j} : Set U).indicator (fun _ ↦ 1) v)
    (hg_cap : ∀ t, ∀ i ∈ servers,
      (∑ s : U, (producers t).indicator (fun s ↦ w t s *
        (((∑ k : U, servers.indicator (fun k ↦ g t s i k) k : ℕ) : ℝ) +
          ((∑ v : U, ({v ∈ viewers t s | delivery t s v = i} : Set U).indicator
            (fun _ ↦ 1) v : ℕ) : ℝ))) s) ≤ c i) :
    IsLvdnFeasible servers producers viewers w c
      (lvdnTwoStagePlan servers producers viewers upload delivery g) := by
  classical
  let f := lvdnTwoStagePlan servers producers viewers upload delivery g
  have hf_bin : IsLvdnBinaryPlan servers producers viewers f := by
    refine ⟨fun t s i j ↦ by dsimp [f, lvdnTwoStagePlan]; split_ifs <;> simp [hg_bin], ?_⟩
    intro t s i j hne; dsimp [f, lvdnTwoStagePlan] at hne
    by_cases hs : s ∈ producers t
    · rw [ite_eq_left hs] at hne; split_ifs at hne with h1 h2 h3
      · have hsu : s ≠ upload t s := fun he ↦
          Set.disjoint_left.mp (hdisj_sp t) (hup t s hs) (he ▸ hs)
        exact ⟨hs, mem_lvdnNodes_iff.mpr (.inr (.inl (h1.1 ▸ hs))),
          mem_lvdnNodes_iff.mpr (.inl (h1.2 ▸ hup t s hs)), h1.1 ▸ h1.2 ▸ hsu⟩
      · obtain ⟨_, hiS, hjS, hij⟩ := hg_supp t s i j hne
        exact ⟨hs, mem_lvdnNodes_iff.mpr (.inl hiS), mem_lvdnNodes_iff.mpr (.inl hjS), hij⟩
      · have hjV := h3.1; have hiS : i ∈ servers := h3.2 ▸ hdel t s hs j hjV
        have hij : i ≠ j := fun he ↦ Set.disjoint_left.mp (hdisj_sv t s hs) hiS (he ▸ hjV)
        exact ⟨hs, mem_lvdnNodes_iff.mpr (.inl hiS),
          mem_lvdnNodes_iff.mpr (.inr (.inr ⟨s, hs, hjV⟩)), hij⟩
      · exact (hne rfl).elim
    · rw [ite_eq_right hs] at hne; exact (hne rfl).elim
  have hsrv_out : ∀ t, ∀ s ∈ producers t, ∀ j ∈ servers, ∑ k : U, f t s j k =
      (∑ k : U, servers.indicator (fun k ↦ g t s j k) k) +
        ∑ v : U, ({v ∈ viewers t s | delivery t s v = j} : Set U).indicator (fun _ ↦ 1) v := by
    intro t s hs j hj
    have hjp : j ≠ s := fun heq ↦ Set.disjoint_left.mp (hdisj_sp t) hj (heq ▸ hs)
    have hsplit : ∀ k : U, f t s j k = servers.indicator (fun k ↦ g t s j k) k +
        ({v ∈ viewers t s | delivery t s v = j} : Set U).indicator (fun _ ↦ 1) k := by
      intro k; dsimp [f, lvdnTwoStagePlan]; rw [ite_eq_left hs]
      by_cases hkS : k ∈ servers
      · have hkV := Set.disjoint_left.mp (hdisj_sv t s hs) hkS; simp [hjp, hj, hkS, hkV]
      · by_cases hkV : k ∈ viewers t s
        · by_cases hd : delivery t s k = j
          · simp [hjp, hkS, hkV, hd]
          · simp [hjp, hkS, hkV, hd, Ne.symm hd]
        · simp [hjp, hkS, hkV]
    simp_rw [hsplit, Finset.sum_add_distrib]
  refine ⟨hf_bin, ?_, ?_, ?_, ?_⟩
  · intro t s hs
    have hsS : s ∉ servers := fun hS ↦ Set.disjoint_left.mp (hdisj_sp t) hS hs
    have hterm : ∀ j : U, servers.indicator (fun j ↦ f t s s j) j =
        ({upload t s} : Set U).indicator (fun _ ↦ 1) j := by
      intro j; dsimp [f, lvdnTwoStagePlan]
      by_cases hjS : j ∈ servers
      · rw [Set.indicator_of_mem hjS]; have hjV := Set.disjoint_left.mp (hdisj_sv t s hs) hjS
        by_cases hju : j = upload t s <;> simp [hs, hsS, hjV, hju]
      · have hne : j ≠ upload t s := fun heq ↦ hjS (heq ▸ hup t s hs)
        rw [Set.indicator_of_notMem hjS,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_eq_single (upload t s)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro t s hs j hj
    have hjS : j ∉ servers := Set.disjoint_right.mp (hdisj_sv t s hs) hj
    have hterm : ∀ i : U, servers.indicator (fun i ↦ f t s i j) i =
        ({delivery t s j} : Set U).indicator (fun _ ↦ 1) i := by
      intro i; dsimp [f, lvdnTwoStagePlan]
      by_cases hiS : i ∈ servers
      · rw [Set.indicator_of_mem hiS]
        have his : i ≠ s := fun heq ↦ Set.disjoint_left.mp (hdisj_sp t) hiS (heq ▸ hs)
        by_cases hid : i = delivery t s j
        · simp [hs, hj, hjS, hid]
        · simp [hs, hj, hjS, his, hid]
      · have hne : i ≠ delivery t s j := fun heq ↦ hiS (heq ▸ hdel t s hs j hj)
        rw [Set.indicator_of_notMem hiS,
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_eq_single (delivery t s j)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro t i hi; rw [lvdnServerEgress_apply]
    have heq : (∑ s : U, w t s * (∑ k : U, (f t s i k : ℝ))) =
        ∑ s : U, (producers t).indicator (fun s ↦ w t s *
          (((∑ k : U, servers.indicator (fun k ↦ g t s i k) k : ℕ) : ℝ) +
            ((∑ v : U, ({v ∈ viewers t s | delivery t s v = i} : Set U).indicator
              (fun _ ↦ 1) v : ℕ) : ℝ))) s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ∈ producers t
      · simp only [Set.indicator_of_mem hs]; congr 1; exact_mod_cast hsrv_out t s hs i hi
      · simp [hf_bin.eq_zero_of_notMem_sources hs, hs]
    rw [heq]; exact hg_cap t i hi
  · intro t s hs j hj
    have hsS : s ∉ servers := fun hS ↦ Set.disjoint_left.mp (hdisj_sp t) hS hs
    have hjV : j ∉ viewers t s := Set.disjoint_left.mp (hdisj_sv t s hs) hj
    have hin : ∑ i : U, f t s i j = ({upload t s} : Set U).indicator (fun _ ↦ 1) j +
        ∑ i : U, servers.indicator (fun i ↦ g t s i j) i := by
      have hsplit : ∀ i : U, f t s i j =
          ({s} : Set U).indicator (fun _ ↦ ({upload t s} : Set U).indicator (fun _ ↦ 1) j) i +
            servers.indicator (fun i ↦ g t s i j) i := by
        intro i; dsimp [f, lvdnTwoStagePlan]; rw [ite_eq_left hs]
        by_cases hiS : i ∈ servers
        · have his : i ≠ s := fun heq ↦ Set.disjoint_left.mp (hdisj_sp t) hiS (heq ▸ hs)
          simp [his, hiS, hj]
        · by_cases his : i = s
          · by_cases hju : j = upload t s <;> simp [his, hju, hsS, hjV]
          · simp [his, hiS, hjV]
      simp_rw [hsplit, Finset.sum_add_distrib]; simp
    rw [hin, hsrv_out t s hs j hj]; exact hg_flow t s hs j hj

/-- **Remark 3 (two-stage decomposition)**: any feasible LVDN plan `f` whose active arcs follow
the producer-to-server, server-to-server, and server-to-viewer architecture splits cleanly into its
unique upload/delivery access assignments (`upload`, `delivery`) and the internal server routing
plan `g := lvdnInternalServerPlan servers f`, satisfying internal server flow balance. -/
theorem exists_twoStageDecomposition_of_isLvdnFeasible {servers : Set U}
    {producers : Fin p → Set U} {viewers : Fin p → U → Set U} {w : Fin p → U → ℝ}
    {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsLvdnFeasible servers producers viewers w c f)
    (hdisj_sp : ∀ t, Disjoint servers (producers t))
    (harch : ∀ t s i j, f t s i j ≠ 0 →
      (i = s ∧ j ∈ servers) ∨ (i ∈ servers ∧ j ∈ servers) ∨ (i ∈ servers ∧ j ∈ viewers t s)) :
    ∃ (upload : Fin p → U → U) (delivery : Fin p → U → U → U),
      (∀ t, ∀ s ∈ producers t, upload t s ∈ servers ∧ f t s s (upload t s) = 1) ∧
      (∀ t, ∀ s ∈ producers t, ∀ j ∈ viewers t s,
        delivery t s j ∈ servers ∧ f t s (delivery t s j) j = 1) ∧
      (∀ t, ∀ s ∈ producers t, ∀ j ∈ servers,
        ({upload t s} : Set U).indicator (fun _ ↦ 1) j +
            (∑ i : U, servers.indicator (fun i ↦ lvdnInternalServerPlan servers f t s i j) i) ≤
          (∑ k : U, servers.indicator (fun k ↦ lvdnInternalServerPlan servers f t s j k) k) +
            ∑ v : U, ({v ∈ viewers t s | delivery t s v = j} : Set U).indicator
              (fun _ ↦ 1) v) := by
  classical
  let upload : Fin p → U → U := fun t s ↦
    if hs : s ∈ producers t then (existsUnique_uploadServer_of_isLvdnFeasible hf t hs).choose else s
  let delivery : Fin p → U → U → U := fun t s j ↦
    if hs : s ∈ producers t then
      if hj : j ∈ viewers t s then
        (existsUnique_deliveryServer_of_isLvdnFeasible hf t hs hj).choose
      else j
    else j
  have hup : ∀ t, ∀ s ∈ producers t, upload t s ∈ servers ∧ f t s s (upload t s) = 1 :=
    fun t s hs ↦ by
      simpa [upload, hs] using (existsUnique_uploadServer_of_isLvdnFeasible hf t hs).choose_spec.1
  have hdel : ∀ t, ∀ s ∈ producers t, ∀ j ∈ viewers t s,
      delivery t s j ∈ servers ∧ f t s (delivery t s j) j = 1 := fun t s hs j hj ↦ by
    simpa [delivery, hs, hj] using
      (existsUnique_deliveryServer_of_isLvdnFeasible hf t hs hj).choose_spec.1
  refine ⟨upload, delivery, hup, hdel, fun t s hs j hj ↦ ?_⟩
  have hflow := hf.server_flow_le t hs hj
  have hin_eq : ∑ i : U, f t s i j = ({upload t s} : Set U).indicator (fun _ ↦ 1) j +
      ∑ i : U, servers.indicator (fun i ↦ lvdnInternalServerPlan servers f t s i j) i := by
    have hsplit : ∀ i : U, f t s i j =
        ({s} : Set U).indicator (fun _ ↦ ({upload t s} : Set U).indicator (fun _ ↦ 1) j) i +
          servers.indicator (fun i ↦ lvdnInternalServerPlan servers f t s i j) i := by
      intro i
      by_cases hiS : i ∈ servers
      · have his : i ≠ s := fun heq ↦ Set.disjoint_left.mp (hdisj_sp t) hiS (heq ▸ hs)
        simp [lvdnInternalServerPlan, hiS, hj, his]
      · by_cases his : i = s
        · by_cases hju : j = upload t s
          · rw [Set.indicator_of_mem his, Set.indicator_of_mem hju, Set.indicator_of_notMem hiS,
              his, hju, (hup t s hs).2, add_zero]
          · have h0 : f t s i j = 0 := by
              by_contra hne
              rcases harch t s i j hne with ⟨_, hjS⟩ | ⟨hiS', _⟩ | ⟨hiS', _⟩
              · have hu := (existsUnique_uploadServer_of_isLvdnFeasible hf t hs).choose_spec.2 j
                  ⟨hjS, by have := hf.isLvdnBinaryPlan.le_one t s i j; rw [his] at this hne; omega⟩
                exact hju (hu.trans (by simp [upload, hs]))
              · exact hiS hiS'
              · exact hiS hiS'
            rw [h0, Set.indicator_of_mem his, Set.indicator_of_notMem hju,
              Set.indicator_of_notMem hiS, add_zero]
        · have h0 : f t s i j = 0 := by
            by_contra hne
            rcases harch t s i j hne with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact his h; exact hiS h;
              exact hiS h]
          simp [hiS, his, h0]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  have hout_le : ∑ k : U, f t s j k ≤
      (∑ k : U, servers.indicator (fun k ↦ lvdnInternalServerPlan servers f t s j k) k) +
        ∑ v : U, ({v ∈ viewers t s | delivery t s v = j} : Set U).indicator (fun _ ↦ 1) v := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq Finset.sum_add_distrib
    by_cases hkS : k ∈ servers
    · simp [lvdnInternalServerPlan, hj, hkS]
    · by_cases hkV : k ∈ viewers t s
      · by_cases hdelk : delivery t s k = j
        · simp [lvdnInternalServerPlan, hkS, hkV, hdelk, hf.isLvdnBinaryPlan.le_one t s j k]
        · have h0 : f t s j k = 0 := by
            by_contra hne
            have hd := (existsUnique_deliveryServer_of_isLvdnFeasible hf t hs hkV).choose_spec.2 j
              ⟨hj, by have := hf.isLvdnBinaryPlan.le_one t s j k; omega⟩
            exact hdelk ((by simp [delivery, hs, hkV] : delivery t s k = _).trans hd.symm)
          simp [lvdnInternalServerPlan, hkS, hkV, hdelk, h0]
      · have h0 : f t s j k = 0 := by
          by_contra hne
          rcases harch t s j k hne with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact Set.disjoint_left.mp (hdisj_sp t) hj (h ▸ hs)
          · exact hkS h
          · exact hkV h
        simp [lvdnInternalServerPlan, hkS, hkV, h0]
  exact hin_eq ▸ hflow.trans hout_le

end LvdnFormulation

end LiveVideoDeliveryNetwork

/-! ### 3. Real-Time Communication Network (`RTCN-BA`) -/

section RealTimeCommunicationNetwork

section RtcnGraphAndPlan

variable {U : Type*} {p : ℕ}

/-- Active node universe `V^{(t)} = V ∪ S^{(t)}` for `RTCN-BA` in time slot `t`. -/
@[expose] def rtcnNodes (servers : Set U) (participants : Fin p → Set U) (t : Fin p) : Set U :=
  servers ∪ participants t
/-- Definitional unfolding of `rtcnNodes`. -/
lemma rtcnNodes_def (servers : Set U) (participants : Fin p → Set U) (t : Fin p) :
    rtcnNodes servers participants t = servers ∪ participants t := rfl
/-- Membership characterization for `rtcnNodes`. -/
@[simp, grind =] theorem mem_rtcnNodes_iff {servers : Set U} {participants : Fin p → Set U}
    {t : Fin p} {x : U} :
    x ∈ rtcnNodes servers participants t ↔ x ∈ servers ∨ x ∈ participants t := .rfl

/-- Available loopless link digraph on `rtcnNodes servers participants t` in slot `t`. -/
@[expose]
def rtcnAvail (servers : Set U) (participants : Fin p → Set U) (t : Fin p) : Digraph U where
  Adj i j := i ∈ rtcnNodes servers participants t ∧ j ∈ rtcnNodes servers participants t ∧ i ≠ j
/-- Definitional unfolding of `rtcnAvail`. -/
lemma rtcnAvail_def (servers : Set U) (participants : Fin p → Set U) (t : Fin p) :
    rtcnAvail servers participants t =
      ⟨fun i j ↦ i ∈ rtcnNodes servers participants t ∧
        j ∈ rtcnNodes servers participants t ∧ i ≠ j⟩ := rfl
/-- Adjacency characterization for `rtcnAvail`. -/
@[simp, grind =] theorem rtcnAvail_adj (servers : Set U) (participants : Fin p → Set U)
    (t : Fin p) (i j : U) :
    (rtcnAvail servers participants t).Adj i j ↔
      i ∈ rtcnNodes servers participants t ∧
        j ∈ rtcnNodes servers participants t ∧ i ≠ j := .rfl
/-- `rtcnAvail` is loopless in every time slot `t`. -/
theorem isLoopless_rtcnAvail (servers : Set U) (participants : Fin p → Set U) (t : Fin p) :
    (rtcnAvail servers participants t).IsLoopless := fun _ h ↦ h.2.2 rfl

/-- Binary routing plan predicate for `RTCN-BA`, reusing `IsBinaryPlan` on `rtcnAvail`. -/
@[expose] def IsRtcnBinaryPlan (servers : Set U) (participants : Fin p → Set U)
    (f : Fin p → U → U → U → ℕ) : Prop :=
  IsBinaryPlan (rtcnAvail servers participants) participants f
/-- Definitional unfolding of `IsRtcnBinaryPlan`. -/
lemma isRtcnBinaryPlan_def (servers : Set U) (participants : Fin p → Set U)
    (f : Fin p → U → U → U → ℕ) :
    IsRtcnBinaryPlan servers participants f =
      IsBinaryPlan (rtcnAvail servers participants) participants f := rfl
/-- Characterization of `IsRtcnBinaryPlan` via `IsBinaryPlan`. -/
theorem isRtcnBinaryPlan_iff_isBinaryPlan {servers : Set U} {participants : Fin p → Set U}
    {f : Fin p → U → U → U → ℕ} :
    IsRtcnBinaryPlan servers participants f ↔
      IsBinaryPlan (rtcnAvail servers participants) participants f := .rfl
/-- Expanded characterization of `IsRtcnBinaryPlan`. -/
@[simp, grind =] theorem isRtcnBinaryPlan_iff {servers : Set U} {participants : Fin p → Set U}
    {f : Fin p → U → U → U → ℕ} :
    IsRtcnBinaryPlan servers participants f ↔
      (∀ t s i j, f t s i j ≤ 1) ∧
        (∀ t s i j, f t s i j ≠ 0 → s ∈ participants t ∧
          (rtcnAvail servers participants t).Adj i j) := isBinaryPlan_iff

/-- Peer destination set induced by conference groups: `j ∈ rtcnPeerDests groups t s` iff `s`
and `j` share a conference group `A ∈ groups t` with `j ≠ s`. -/
@[expose] def rtcnPeerDests (groups : Fin p → Set (Set U)) (t : Fin p) (s : U) : Set U :=
  {j : U | ∃ A ∈ groups t, s ∈ A ∧ j ∈ A ∧ j ≠ s}
/-- Definitional unfolding of `rtcnPeerDests`. -/
lemma rtcnPeerDests_def (groups : Fin p → Set (Set U)) (t : Fin p) (s : U) :
    rtcnPeerDests groups t s = {j : U | ∃ A ∈ groups t, s ∈ A ∧ j ∈ A ∧ j ≠ s} := rfl
/-- Membership characterization for `rtcnPeerDests`. -/
@[simp, grind =] theorem mem_rtcnPeerDests_iff {groups : Fin p → Set (Set U)} {t : Fin p}
    {s j : U} :
    j ∈ rtcnPeerDests groups t s ↔ ∃ A ∈ groups t, s ∈ A ∧ j ∈ A ∧ j ≠ s := .rfl

/-- Under `∀ A ∈ groups t, A ⊆ participants t`, the induced LVDN node set coincides with
`rtcnNodes`. -/
theorem lvdnNodes_rtcnPeerDests {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} (hgroups : ∀ t, ∀ A ∈ groups t, A ⊆ participants t)
    (t : Fin p) :
    lvdnNodes servers participants (rtcnPeerDests groups) t =
      rtcnNodes servers participants t := by
  ext x; simp only [mem_lvdnNodes_iff, mem_rtcnNodes_iff, mem_rtcnPeerDests_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h | ⟨s, _, A, hA, _, hxA, _⟩)
    · exact .inl h
    · exact .inr h
    · exact .inr (hgroups t A hA hxA)
  · rintro (h | h) <;> [exact .inl h; exact .inr (.inl h)]

/-- Under `∀ A ∈ groups t, A ⊆ participants t`, the induced LVDN link digraph coincides with
`rtcnAvail`. -/
theorem lvdnAvail_rtcnPeerDests {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} (hgroups : ∀ t, ∀ A ∈ groups t, A ⊆ participants t)
    (t : Fin p) :
    lvdnAvail servers participants (rtcnPeerDests groups) t = rtcnAvail servers participants t := by
  ext i j; simp [lvdnNodes_rtcnPeerDests hgroups t]

/-- Under `∀ A ∈ groups t, A ⊆ participants t`, RTCN binary plans coincide with LVDN binary plans
for `rtcnPeerDests groups`. -/
theorem isRtcnBinaryPlan_iff_isLvdnBinaryPlan {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} (hgroups : ∀ t, ∀ A ∈ groups t, A ⊆ participants t)
    {f : Fin p → U → U → U → ℕ} :
    IsRtcnBinaryPlan servers participants f ↔
      IsLvdnBinaryPlan servers participants (rtcnPeerDests groups) f := by
  simp [isRtcnBinaryPlan_iff, isLvdnBinaryPlan_iff, lvdnAvail_rtcnPeerDests hgroups]

end RtcnGraphAndPlan

section RtcnFormulation

variable {U : Type*} [Fintype U] {p : ℕ}

/-- Server egress bandwidth in `RTCN-BA`, coinciding with `nbaEgress`. -/
@[expose]
def rtcnServerEgress (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) (i : U) (t : Fin p) : ℝ :=
  nbaEgress w f i t
/-- Definitional unfolding of `rtcnServerEgress`. -/
lemma rtcnServerEgress_def (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) :
    rtcnServerEgress w f = nbaEgress w f := rfl
/-- Pointwise evaluation of `rtcnServerEgress`. -/
@[simp, grind =] theorem rtcnServerEgress_apply (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ)
    (i : U) (t : Fin p) :
    rtcnServerEgress w f i t = ∑ s : U, w t s * (∑ j : U, (f t s i j : ℝ)) :=
  nbaEgress_apply w f i t
/-- Server ingress bandwidth in `RTCN-BA`, coinciding with `nbaIngress`. -/
@[expose]
def rtcnServerIngress (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) (i : U) (t : Fin p) : ℝ :=
  nbaIngress w f i t
/-- Definitional unfolding of `rtcnServerIngress`. -/
lemma rtcnServerIngress_def (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) :
    rtcnServerIngress w f = nbaIngress w f := rfl
/-- Pointwise evaluation of `rtcnServerIngress`. -/
@[simp, grind =] theorem rtcnServerIngress_apply (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ)
    (i : U) (t : Fin p) :
    rtcnServerIngress w f i t = ∑ s : U, w t s * (∑ h : U, (f t s h i : ℝ)) :=
  nbaIngress_apply w f i t
/-- Total 95th-percentile server egress billing cost for `RTCN-BA`. -/
@[expose]
noncomputable def rtcnTotalCost [NeZero p] (u : U → ℝ) (servers : Set U) (w : Fin p → U → ℝ)
    (f : Fin p → U → U → U → ℕ) : ℝ :=
  ∑ i : U, servers.indicator (fun i ↦ u i * percentile95 (rtcnServerEgress w f i)) i
/-- Definitional unfolding of `rtcnTotalCost`. -/
lemma rtcnTotalCost_def [NeZero p] (u : U → ℝ) (servers : Set U) (w : Fin p → U → ℝ)
    (f : Fin p → U → U → U → ℕ) : rtcnTotalCost u servers w f =
      ∑ i : U, servers.indicator (fun i ↦ u i * percentile95 (rtcnServerEgress w f i)) i := rfl
/-- Pointwise evaluation of `rtcnTotalCost`. -/
@[simp, grind =] theorem rtcnTotalCost_apply [NeZero p] (u : U → ℝ) (servers : Set U)
    (w : Fin p → U → ℝ) (f : Fin p → U → U → U → ℕ) : rtcnTotalCost u servers w f =
      ∑ i : U, servers.indicator (fun i ↦ u i * percentile95 (rtcnServerEgress w f i)) i := rfl

/-- Feasibility predicate for `RTCN-BA`: binary routing on `rtcnAvail`, single-server upload per
participant, single-server delivery to every distinct peer in each conference group, server egress
capacities, and server flow replication `inDegree ≤ outDegree`. -/
@[expose]
def IsRtcnFeasible (servers : Set U) (participants : Fin p → Set U) (groups : Fin p → Set (Set U))
    (w : Fin p → U → ℝ) (c : U → ℝ) (f : Fin p → U → U → U → ℕ) : Prop :=
  IsRtcnBinaryPlan servers participants f ∧
    (∀ t, ∀ s ∈ participants t, (∑ j : U, servers.indicator (fun j ↦ f t s s j) j) = 1) ∧
    (∀ t, ∀ A ∈ groups t, ∀ s ∈ A, ∀ j ∈ A, j ≠ s →
      (∑ i : U, servers.indicator (fun i ↦ f t s i j) i) = 1) ∧
    (∀ t, ∀ i ∈ servers, rtcnServerEgress w f i t ≤ c i) ∧
    (∀ t, ∀ s ∈ participants t, ∀ j ∈ servers, ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k)
/-- Definitional unfolding of `IsRtcnFeasible`. -/
lemma isRtcnFeasible_def (servers : Set U) (participants : Fin p → Set U)
    (groups : Fin p → Set (Set U)) (w : Fin p → U → ℝ) (c : U → ℝ) (f : Fin p → U → U → U → ℕ) :
    IsRtcnFeasible servers participants groups w c f =
      (IsRtcnBinaryPlan servers participants f ∧
        (∀ t, ∀ s ∈ participants t, (∑ j : U, servers.indicator (fun j ↦ f t s s j) j) = 1) ∧
        (∀ t, ∀ A ∈ groups t, ∀ s ∈ A, ∀ j ∈ A, j ≠ s →
          (∑ i : U, servers.indicator (fun i ↦ f t s i j) i) = 1) ∧
        (∀ t, ∀ i ∈ servers, rtcnServerEgress w f i t ≤ c i) ∧
        (∀ t, ∀ s ∈ participants t, ∀ j ∈ servers, ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k)) := rfl
/-- Characterization of `IsRtcnFeasible`. -/
@[simp, grind =] theorem isRtcnFeasible_iff {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ} :
    IsRtcnFeasible servers participants groups w c f ↔
      IsRtcnBinaryPlan servers participants f ∧
        (∀ t, ∀ s ∈ participants t, (∑ j : U, servers.indicator (fun j ↦ f t s s j) j) = 1) ∧
        (∀ t, ∀ A ∈ groups t, ∀ s ∈ A, ∀ j ∈ A, j ≠ s →
          (∑ i : U, servers.indicator (fun i ↦ f t s i j) i) = 1) ∧
        (∀ t, ∀ i ∈ servers, rtcnServerEgress w f i t ≤ c i) ∧
        (∀ t, ∀ s ∈ participants t, ∀ j ∈ servers, ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k) := .rfl
/-- Every RTCN-feasible plan is an RTCN binary plan. -/
theorem IsRtcnFeasible.isRtcnBinaryPlan {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsRtcnFeasible servers participants groups w c f) :
    IsRtcnBinaryPlan servers participants f := hf.1
/-- Server replication flow inequality extracted from `IsRtcnFeasible`. -/
theorem IsRtcnFeasible.server_flow_le {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsRtcnFeasible servers participants groups w c f) (t : Fin p) {s : U}
    (hs : s ∈ participants t) {j : U} (hj : j ∈ servers) :
    ∑ i : U, f t s i j ≤ ∑ k : U, f t s j k := hf.2.2.2.2 t s hs j hj
/-- Optimality predicate for `RTCN-BA`. -/
@[expose] def IsRtcnOptimal [NeZero p] (u : U → ℝ) (servers : Set U) (participants : Fin p → Set U)
    (groups : Fin p → Set (Set U)) (w : Fin p → U → ℝ) (c : U → ℝ)
    (f : Fin p → U → U → U → ℕ) : Prop :=
  IsRtcnFeasible servers participants groups w c f ∧
    ∀ f', IsRtcnFeasible servers participants groups w c f' →
      rtcnTotalCost u servers w f ≤ rtcnTotalCost u servers w f'
/-- Definitional unfolding of `IsRtcnOptimal`. -/
lemma isRtcnOptimal_def [NeZero p] (u : U → ℝ) (servers : Set U) (participants : Fin p → Set U)
    (groups : Fin p → Set (Set U)) (w : Fin p → U → ℝ) (c : U → ℝ) (f : Fin p → U → U → U → ℕ) :
    IsRtcnOptimal u servers participants groups w c f =
      (IsRtcnFeasible servers participants groups w c f ∧
        ∀ f', IsRtcnFeasible servers participants groups w c f' →
          rtcnTotalCost u servers w f ≤ rtcnTotalCost u servers w f') := rfl
/-- Characterization of `IsRtcnOptimal`. -/
@[simp, grind =] theorem isRtcnOptimal_iff [NeZero p] {u : U → ℝ} {servers : Set U}
    {participants : Fin p → Set U} {groups : Fin p → Set (Set U)} {w : Fin p → U → ℝ}
    {c : U → ℝ} {f : Fin p → U → U → U → ℕ} :
    IsRtcnOptimal u servers participants groups w c f ↔
      IsRtcnFeasible servers participants groups w c f ∧
        ∀ f', IsRtcnFeasible servers participants groups w c f' →
          rtcnTotalCost u servers w f ≤ rtcnTotalCost u servers w f' := .rfl

/-- On a finite node set, the set of RTCN-feasible plans is finite. -/
theorem finite_setOf_isRtcnFeasible (servers : Set U) (participants : Fin p → Set U)
    (groups : Fin p → Set (Set U)) (w : Fin p → U → ℝ) (c : U → ℝ) :
    {f : Fin p → U → U → U → ℕ | IsRtcnFeasible servers participants groups w c f}.Finite :=
  (finite_setOf_isBinaryPlan (rtcnAvail servers participants) participants).subset
    fun _ hf ↦ hf.isRtcnBinaryPlan

/-- Finite attainment for `RTCN-BA`: whenever an RTCN-feasible plan exists, an RTCN-optimal plan
exists. -/
theorem exists_isRtcnOptimal_of_feasible [NeZero p] (u : U → ℝ) (servers : Set U)
    (participants : Fin p → Set U) (groups : Fin p → Set (Set U)) (w : Fin p → U → ℝ)
    (c : U → ℝ) (hfeas : ∃ f, IsRtcnFeasible servers participants groups w c f) :
    ∃ f, IsRtcnOptimal u servers participants groups w c f := by
  have hfin := finite_setOf_isRtcnFeasible servers participants groups w c
  obtain ⟨f₀, hf₀⟩ := hfeas
  obtain ⟨f, hf_mem, hf_min⟩ :=
    hfin.toFinset.exists_min_image (rtcnTotalCost u servers w) ⟨f₀, hfin.mem_toFinset.mpr hf₀⟩
  exact ⟨f, hfin.mem_toFinset.mp hf_mem, fun f' hf' ↦ hf_min f' (hfin.mem_toFinset.mpr hf')⟩

/-- **Exact Group-to-Peer Reduction Theorem (Feasibility)**: whenever all conference groups
`A ∈ groups t` consist of active participants (`A ⊆ participants t`), `RTCN-BA` feasibility is
equivalent to `LVDN-BA` feasibility with `viewers := rtcnPeerDests groups`. -/
theorem isRtcnFeasible_iff_isLvdnFeasible {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} (hgroups : ∀ t, ∀ A ∈ groups t, A ⊆ participants t)
    {w : Fin p → U → ℝ} {c : U → ℝ} {f : Fin p → U → U → U → ℕ} :
    IsRtcnFeasible servers participants groups w c f ↔
      IsLvdnFeasible servers participants (rtcnPeerDests groups) w c f := by
  rw [isRtcnFeasible_iff, isLvdnFeasible_iff, isRtcnBinaryPlan_iff_isLvdnBinaryPlan hgroups]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hegr : ∀ i t, rtcnServerEgress w f i t = lvdnServerEgress w f i t := fun _ _ ↦ rfl
  simp_rw [hegr]; refine and_congr ?_ .rfl
  exact ⟨fun h t s _ j ⟨A, hA, hsA, hjA, hne⟩ ↦ h t A hA s hsA j hjA hne,
    fun h t A hA s hsA j hjA hne ↦ h t s (hgroups t A hA hsA) j ⟨A, hA, hsA, hjA, hne⟩⟩

/-- **Exact Group-to-Peer Reduction Theorem (Optimality)**: under `A ⊆ participants t`,
`RTCN-BA` optimality coincides identically with `LVDN-BA` optimality for `rtcnPeerDests groups`. -/
theorem isRtcnOptimal_iff_isLvdnOptimal [NeZero p] {u : U → ℝ} {servers : Set U}
    {participants : Fin p → Set U} {groups : Fin p → Set (Set U)}
    (hgroups : ∀ t, ∀ A ∈ groups t, A ⊆ participants t) {w : Fin p → U → ℝ} {c : U → ℝ}
    {f : Fin p → U → U → U → ℕ} :
    IsRtcnOptimal u servers participants groups w c f ↔
      IsLvdnOptimal u servers participants (rtcnPeerDests groups) w c f := by
  simp only [isRtcnOptimal_iff, isLvdnOptimal_iff, isRtcnFeasible_iff_isLvdnFeasible hgroups]; rfl

/-- **RTCN ingress-below-egress theorem**: in every feasible RTCN plan with nonnegative participant
weights, every server's ingress bandwidth is at most its egress bandwidth in each time slot. -/
theorem rtcnServerIngress_le_rtcnServerEgress {servers : Set U} {participants : Fin p → Set U}
    {groups : Fin p → Set (Set U)} {w : Fin p → U → ℝ} {c : U → ℝ}
    {f : Fin p → U → U → U → ℕ} (hf : IsRtcnFeasible servers participants groups w c f)
    {t : Fin p} (hw : ∀ s ∈ participants t, 0 ≤ w t s) {j : U} (hj : j ∈ servers) :
    rtcnServerIngress w f j t ≤ rtcnServerEgress w f j t := by
  rw [rtcnServerIngress_apply, rtcnServerEgress_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s ∈ participants t
  · refine mul_le_mul_of_nonneg_left ?_ (hw s hs); exact_mod_cast hf.server_flow_le t hs hj
  · have hbin : IsBinaryPlan (rtcnAvail servers participants) participants f := hf.1
    simp [hbin.eq_zero_of_notMem_sources hs]

/-- **RTCN Egress-Billing Reduction Theorem**: the two-sided NBA server billing objective equals
`rtcnTotalCost` on every RTCN-feasible plan with nonnegative participant demands. -/
theorem nbaServerBilling_eq_rtcnTotalCost [NeZero p] (u : U → ℝ) {servers : Set U}
    {participants : Fin p → Set U} {groups : Fin p → Set (Set U)} {w : Fin p → U → ℝ}
    {c : U → ℝ} {f : Fin p → U → U → U → ℕ}
    (hf : IsRtcnFeasible servers participants groups w c f)
    (hw : ∀ t, ∀ s ∈ participants t, 0 ≤ w t s) :
    (∑ i : U, servers.indicator
      (fun i ↦ u i * max (percentile95 (rtcnServerEgress w f i))
        (percentile95 (rtcnServerIngress w f i))) i) =
      rtcnTotalCost u servers w f := by
  rw [rtcnTotalCost_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ servers
  · simp only [Set.indicator_of_mem hi, max_eq_left (percentile95_le_percentile95 fun t ↦
      rtcnServerIngress_le_rtcnServerEgress hf (hw t) hi)]
  · simp [hi]

end RtcnFormulation

end RealTimeCommunicationNetwork

end Papers.arxiv_2203_06725
