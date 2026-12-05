module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2204_11987.SymmetricDecomposition
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
/-!
# Tour Bounds, Four-Cycle Extraction, Extensions, and Triangle Inequality in $\mathbb{G}_S^n$
Tour bounds, negative-edge bounds, four-cycle coordinate peeling, walk and incomplete-graph
extensions, and metric/non-crossing regions on $\mathcal{G}^n_{S, \mathrm{cpi}}$ and
$\mathcal{G}^4_S$, from Sections 3.2–3.4 of Donald Saari, *Inherent Symmetries of graphs, paths,
and Traveling Salesperson Problems* (`arXiv:2204.11987v1`, under standard Lean axioms).
## Main declarations
- `symEdgeWeight`, `cyclicAdjustmentS`, `cyclicAdjustmentS_eq_sum_take_mergeSort`,
  `negEdgeCountS`, `avgHamiltonianS_add_cyclicAdjustmentS_le_walkLength`,
  `cyclicAdjustmentS_lt_zero_iff`, `exists_hamiltonianCycle_walkLength_le_avgHamiltonianS`,
  `card_div_two_le_negEdgeCountS_and_le`, `fourCycleBasisS_repr_inl_of_three_le`,
  `fourCycleBasisS_repr_inr`, `fourCycleBasisS_repr_inl_two`, `peelStage_apply_eq_zero_of_gt`,
  `fourCycleBasisS_repr_inr_peelStage`, `peelSteps_all_eq_zero`,
  `walkLength_eq_cyclicPartS_add_cpiVertexWeight`, `walkLength_hamiltonian_incompleteS`,
  `zeroCompletionS_mem_symEdgeSubmodule`, `vertexSumS_zeroCompletionS`, `SatisfiesTriangleIneq`,
  `walkLength_hamiltonian_zeroCompletionS`, `satisfiesTriangleIneq_iff_forall`, `zeroCompletionS`,
  `satisfiesTriangleIneq_add_weights_iff`, `satisfiesTriangleIneq_cpiPartS_iff`,
  `peelSingleVertex`, `existsUnique_coords_cyclicSubmoduleS_fin4`,
  `satisfiesTriangleIneq_symEdge_fin4_iff_forall`, `satisfiesTriangleIneq_symEdge_fin4_iff`,
  `perimeter_shorter_than_diagonals_fin4_iff`,
  `not_satisfiesTriangleIneq_of_cpiVertexWeight_lt_zero_fin4`, `peelTopA`, `peelAfterB`,
  `satisfiesTriangleIneq_iff_eq_zero_of_min_eq_zero_fin4`, `peelSteps`, `peelStage`,
  `triangleIneq_and_perimeter_shorter_fin4_iff`.
## Source correspondence
`main.tex` (`arXiv:2204.11987v1`):
(L1687–1689);  (L1797–1804);
(L1815);  (L1832–1839); negative-edge bounds (L1996);
 (L2161); $\mathcal{G}^4_S$ regions (L2170–2287).
## Formalization Notes
None. -/
public section
namespace Papers.arxiv_2204_11987
open WeightedGraph Finset
open scoped InnerProductSpace
variable {V : Type*}
private abbrev NonDiag (V : Type*) := {e : Sym2 V // ¬e.IsDiag}
private abbrev EdgeSp (V : Type*) := EuclideanSpace ℝ (V × V)
private noncomputable abbrev CycS (n : ℕ) := cyclicSubmoduleS (Fin n)
private abbrev Idx (n : ℕ) := FourCycleBasisIdx n
private noncomputable abbrev bVec {n : ℕ} := @fourCycleBasisVecS n
private lemma coe_sum_finset_apply {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → EdgeSp V)
    (a b : V) : (∑ idx ∈ s, c idx • f idx) (a, b) = ∑ idx ∈ s, c idx * f idx (a, b) := by
  classical induction s using Finset.induction with
  | empty => simp | @insert _ _ hx ih => simp [Finset.sum_insert hx, ih]
private lemma card_le_nonDiag [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) :
    Fintype.card V ≤ Fintype.card (NonDiag V) := by
  rw [Sym2.card_subtype_not_diag, Nat.choose_two_right]
  calc Fintype.card V = Fintype.card V * 2 / 2 := (Nat.mul_div_cancel _ (by norm_num)).symm
    _ ≤ Fintype.card V * (Fintype.card V - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
private lemma card_lt_nonDiag [Fintype V] [DecidableEq V] (hn : 4 ≤ Fintype.card V) :
    Fintype.card V < Fintype.card (NonDiag V) := by
  rw [Sym2.card_subtype_not_diag, Nat.choose_two_right]
  have : 2 * (Fintype.card V + 1) ≤ Fintype.card V * (Fintype.card V - 1) :=
    (by omega : 2 * (Fintype.card V + 1) ≤ Fintype.card V * 3).trans
      (Nat.mul_le_mul_left _ (by omega)); omega
private lemma sum_offDiag_two_mul [Fintype V] [DecidableEq V] (g : Sym2 V → ℝ) :
    ∑ uv ∈ univ.offDiag, g s(uv.1, uv.2) = 2 * ∑ e : NonDiag V, g e.1 := by
  let fib (e : NonDiag V) := univ.filter fun uv : V × V ↦ s(uv.1, uv.2) = e.1
  have hbi : (univ : Finset (NonDiag V)).biUnion fib = univ.offDiag := by
    ext ⟨u, v⟩; simp only [mem_biUnion, mem_univ, true_and, fib, Finset.mem_filter, mem_offDiag]
    refine ⟨?_, fun huv ↦ ⟨⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩, rfl⟩⟩
    rintro ⟨⟨e, he⟩, huv⟩; change s(u, v) = e at huv
    exact fun h ↦ he (by rw [← huv, h]; exact Sym2.diag_isDiag v)
  have hdf : ((univ : Finset (NonDiag V)) : Set (NonDiag V)).PairwiseDisjoint fib :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne <| Subtype.ext <|
      (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  rw [← hbi, sum_biUnion hdf, mul_sum]; refine sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hne : a ≠ b := fun h ↦ he (h ▸ Sym2.diag_isDiag b)
  rw [show fib ⟨s(a, b), he⟩ = {(a, b), (b, a)} by ext ⟨x, y⟩; simp [fib],
    sum_pair (fun h ↦ hne (Prod.mk.inj h).1)]; dsimp; rw [Sym2.eq_swap (a := b)]; ring
/-- Unordered off-diagonal edge weight $(w(a, b) + w(b, a)) / 2$. -/
@[expose] noncomputable def symEdgeWeight (w : V → V → ℝ) (e : {e : Sym2 V // ¬e.IsDiag}) : ℝ :=
  Sym2.lift ⟨fun a b ↦ (w a b + w b a) / 2, fun a b ↦ by ring⟩ e.1
lemma symEdgeWeight_def (w : V → V → ℝ) (e : {e : Sym2 V // ¬e.IsDiag}) :
    symEdgeWeight w e = Sym2.lift ⟨fun a b ↦ (w a b + w b a) / 2, fun a b ↦ by ring⟩ e.1 := rfl
@[simp] lemma symEdgeWeight_mk (w : V → V → ℝ) {a b : V} (h : ¬(s(a, b) : Sym2 V).IsDiag) :
    symEdgeWeight w ⟨s(a, b), h⟩ = (w a b + w b a) / 2 := rfl
lemma symEdgeWeight_mk_of_symm {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a) {a b : V}
    (h : ¬(s(a, b) : Sym2 V).IsDiag) : symEdgeWeight w ⟨s(a, b), h⟩ = w a b := by
  simp only [symEdgeWeight_mk, hw b a]; ring
/-- Minimum sum of $|V|$ distinct unordered off-diagonal edge weights in `cyclicPartS V p`. -/
@[expose] noncomputable def cyclicAdjustmentS [Fintype V] (p : EuclideanSpace ℝ (V × V)) : ℝ := by
  classical let S := (univ : Finset {e : Sym2 V // ¬e.IsDiag}).powersetCard (Fintype.card V)
  exact if h : S.Nonempty then (S.image fun E ↦ ∑ e ∈ E, symEdgeWeight (fun a b ↦ (cyclicPartS V p
    : EuclideanSpace ℝ (V × V)) (a, b)) e).min' (h.image _) else 0
lemma cyclicAdjustmentS_eq_min' [Fintype V] [inst : DecidableEq V] (hn : 3 ≤ Fintype.card V)
    (p : EuclideanSpace ℝ (V × V)) :
    let S := (Finset.univ : Finset {e : Sym2 V // ¬e.IsDiag}).powersetCard (Fintype.card V)
    have hS : S.Nonempty := powersetCard_nonempty.mpr
      (by rw [card_univ]; exact card_le_nonDiag hn)
    cyclicAdjustmentS p = (S.image fun E ↦ ∑ e ∈ E, symEdgeWeight
      (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) e).min' (hS.image _) := by
  have hS : ((univ : Finset (NonDiag V)).powersetCard (Fintype.card V)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; exact card_le_nonDiag hn)
  obtain rfl : inst = (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  classical dsimp only [cyclicAdjustmentS]; rw [dite_eq_left_of_eq_true (eq_true hS)]
private lemma min_card_sum {α : Type*} [Fintype α] (f : α → ℝ) {k : ℕ} (hk : k ≤ Fintype.card α) :
    let S := (univ : Finset α).powersetCard k
    have hS : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
    ∃ A ∈ S, (∀ x ∈ A, ∀ y, y ∉ A → f x ≤ f y) ∧
      (∑ a ∈ A, f a) = ((((univ : Finset α).toList.map f).mergeSort (· ≤ ·)).take k).sum ∧
      (S.image fun E ↦ ∑ a ∈ E, f a).min' (hS.image _) = ∑ a ∈ A, f a := by
  classical
  let l := (univ : Finset α).toList; let r : α → α → Prop := fun a b ↦ f a ≤ f b
  let ls := l.insertionSort r; have hp := List.perm_insertionSort r l
  have hnd : ls.Nodup := hp.nodup_iff.mpr (nodup_toList _)
  have hmem : ∀ a, a ∈ ls := fun a ↦ hp.mem_iff.mpr (mem_toList.mpr (mem_univ a))
  have hlen : ls.length = Fintype.card α := hp.length_eq.trans (length_toList _)
  let L₁ := ls.take k; let A := L₁.toFinset; have hnd₁ := hnd.sublist (List.take_sublist k ls)
  have hAm : A ∈ (univ : Finset α).powersetCard k := mem_powersetCard.mpr ⟨subset_univ _, by
    rw [List.toFinset_card_of_nodup hnd₁, List.length_take, hlen, min_eq_left hk]⟩
  have hsp : L₁ ++ ls.drop k = ls := List.take_append_drop k ls
  have hpw0 : ls.Pairwise r := List.pairwise_insertionSort r l; rw [← hsp] at hpw0
  have hsep : ∀ x ∈ A, ∀ y, y ∉ A → f x ≤ f y := fun x hx y hy ↦
    (List.pairwise_append.mp hpw0).2.2 x (List.mem_toFinset.mp hx) y
      ((List.mem_append.mp (hsp.symm ▸ hmem y)).resolve_left fun h ↦ hy (List.mem_toFinset.mpr h))
  have hsum : (∑ a ∈ A, f a) = (((l.map f).mergeSort (· ≤ ·)).take k).sum := by
    rw [List.sum_toFinset f hnd₁, List.map_take, (List.map_insertionSort (r := r) (s := (· ≤ ·)) f
      l fun _ _ _ _ ↦ Iff.rfl).trans (List.mergeSort_eq_insertionSort _ _).symm]
  have hle : ∀ E ∈ (univ : Finset α).powersetCard k, ∑ a ∈ A, f a ≤ ∑ a ∈ E, f a := fun E hE ↦ by
    have hc : (A \ E).card = (E \ A).card := by
      have h1 := card_sdiff_add_card_inter A E; have h2 := card_sdiff_add_card_inter E A
      rw [inter_comm] at h2; have := (mem_powersetCard.mp hAm).2
      have := (mem_powersetCard.mp hE).2; omega
    have hd : ∑ x ∈ A \ E, f x ≤ ∑ z ∈ E \ A, f z := by
      rcases (E \ A).eq_empty_or_nonempty with h0 | hne
      · simp [card_eq_zero.mp (hc.trans (card_eq_zero.mpr h0)), h0]
      · exact (sum_le_card_nsmul _ _ ((E \ A).inf' hne f) fun x hx ↦ le_inf' hne _ fun z hz ↦
          hsep x (sdiff_subset hx) z (mem_sdiff.mp hz).2).trans
          (hc ▸ card_nsmul_le_sum _ _ _ fun _ hz ↦ inf'_le _ hz)
    have hAu := sum_union (disjoint_sdiff_inter A E) (f := f)
    have hEu := sum_union (disjoint_sdiff_inter E A) (f := f)
    rw [sdiff_union_inter] at hAu hEu; rw [inter_comm] at hEu; linarith
  have hS : ((univ : Finset α).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨E₀, hE₀, hmE₀⟩ := Finset.mem_image.mp (min'_mem
    (((univ : Finset α).powersetCard k).image fun E ↦ ∑ a ∈ E, f a) (hS.image _))
  exact ⟨A, hAm, hsep, hsum, le_antisymm (min'_le _ _ (mem_image_of_mem _ hAm))
    (hmE₀ ▸ hle E₀ hE₀)⟩
/-- For $3 \le |V|$, `cyclicAdjustmentS p` sums the $|V|$ smallest cyclic edge weights. -/
theorem cyclicAdjustmentS_eq_sum_take_mergeSort [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (p : EuclideanSpace ℝ (V × V)) :
    cyclicAdjustmentS p = ((((Finset.univ : Finset {e : Sym2 V // ¬e.IsDiag}).toList.map
      (symEdgeWeight fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b))).mergeSort
      (· ≤ ·)).take (Fintype.card V)).sum := by
  obtain ⟨_, _, _, hsum, hmin⟩ := min_card_sum
    (symEdgeWeight fun a b ↦ (cyclicPartS V p).1 (a, b)) (card_le_nonDiag hn)
  rw [cyclicAdjustmentS_eq_min' hn p, hmin, hsum]
/-- Every Hamiltonian cycle has length at least `avgHamiltonianS` plus `cyclicAdjustmentS p`. -/
theorem avgHamiltonianS_add_cyclicAdjustmentS_le_walkLength [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) {u : V}
    (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsHamiltonianCycle) : avgHamiltonianS
    (fun a b ↦ p (a, b)) + cyclicAdjustmentS p ≤ walkLength (fun a b ↦ p (a, b)) c := by
  rw [walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS hn hp c hc]
  suffices cyclicAdjustmentS p ≤ walkLength (fun a b ↦ (cyclicPartS V p).1 (a, b)) c by linarith
  let q : V → V → ℝ := fun a b ↦ (cyclicPartS V p).1 (a, b)
  let L : List (NonDiag V) := c.darts.map fun d ↦
    ⟨s(d.fst, d.snd), SimpleGraph.not_isDiag_of_mem_edgeSet _ d.edge_mem⟩
  have hLv : L.map Subtype.val = c.edges := by
    change (c.darts.map _).map _ = c.darts.map _; rw [List.map_map]; rfl
  have hnd : L.Nodup := List.Nodup.of_map Subtype.val (hLv ▸ hc.isCycle.isTrail.edges_nodup)
  have hEm : L.toFinset ∈ (univ : Finset (NonDiag V)).powersetCard (Fintype.card V) :=
    mem_powersetCard.mpr ⟨subset_univ _, by rw [List.toFinset_card_of_nodup hnd,
      ← List.length_map (f := Subtype.val), hLv, SimpleGraph.Walk.length_edges, hc.length_eq]⟩
  have hEs : ∑ e ∈ L.toFinset, symEdgeWeight q e = walkLength q c := by
    rw [List.sum_toFinset _ hnd, walkLength_def]; dsimp only [L]; rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun d _ ↦
      symEdgeWeight_mk_of_symm (cyclicPartS V p).2.2.1 _)
  rw [cyclicAdjustmentS_eq_min' hn p, ← hEs]; exact min'_le _ _ (mem_image_of_mem _ hEm)
/-- For $3 \le |V|$ and $p \in \mathbb{G}_S^n$, some Hamiltonian tour has length $\le T(p)$. -/
theorem exists_hamiltonianCycle_walkLength_le_avgHamiltonianS [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) :
    ∃ (u : V) (c : (⊤ : SimpleGraph V).Walk u u), c.IsHamiltonianCycle ∧
      walkLength (fun a b ↦ p (a, b)) c ≤ avgHamiltonianS (fun a b ↦ p (a, b)) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let cPart := cyclicPartS V p; let q : V → V → ℝ := fun a b ↦ cPart.1 (a, b)
  have hdiag : ∀ a, q a a = 0 := cPart.2.2.2
  have hvsum : ∀ a, ∑ b : V, q a b = 0 := fun a ↦ (vertexSumS_eq_sum (hdiag a)).symm.trans
    ((mem_cyclicSubmoduleS_iff_vertexSumS_eq_zero cPart.2.2).mpr cPart.2 a)
  have hsum0 : ∑ π : Equiv.Perm V, walkLength q (cycleOfEquiv hn (e.trans π)) = 0 := by
    simp_rw [walkLength_cycleOfEquiv q hn]; rw [Finset.sum_comm]; refine sum_eq_zero fun k _ ↦ ?_
    let u₀ := e k; let v₀ := e ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩
    have hne : u₀ ≠ v₀ := e.injective.ne fun h ↦ by
      have hval : k.1 = (k.1 + 1) % Fintype.card V := congrArg Fin.val h; have := k.2
      by_cases hl : k.1 + 1 < Fintype.card V
      · rw [Nat.mod_eq_of_lt hl] at hval; omega
      · rw [show k.1 + 1 = Fintype.card V by omega, Nat.mod_self] at hval; omega
    have hconst : ∀ b ∈ univ.erase u₀,
        ∑ π : Equiv.Perm V, q (π u₀) (π b) = ∑ π : Equiv.Perm V, q (π u₀) (π v₀) := fun b hb ↦ by
      let τ := Equiv.swap v₀ b; exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π ↦ by
        change q (π u₀) (π b) = q (π (τ u₀)) (π (τ v₀))
        rw [Equiv.swap_apply_of_ne_of_ne hne (ne_of_mem_erase hb).symm, Equiv.swap_apply_left]
    have hsum : ∑ b ∈ univ.erase u₀, ∑ π : Equiv.Perm V, q (π u₀) (π b) = 0 := by
      rw [Finset.sum_comm]; refine sum_eq_zero fun π _ ↦ ?_
      have h0 := (Equiv.sum_comp π (fun b ↦ q (π u₀) b)).trans (hvsum (π u₀))
      rw [← add_sum_erase _ _ (mem_univ u₀), hdiag (π u₀), zero_add] at h0; exact h0
    rw [sum_congr rfl hconst, sum_const, card_erase_of_mem (mem_univ u₀), card_univ,
      nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm V, walkLength q (cycleOfEquiv hn (e.trans π)) ≤ 0 := by
    by_contra! hpos; linarith [sum_pos (fun π _ ↦ hpos π) (univ_nonempty (α := Equiv.Perm V))]
  refine ⟨(e.trans π) ⟨0, by omega⟩, cycleOfEquiv hn (e.trans π),
    isHamiltonianCycle_cycleOfEquiv hn (e.trans π), ?_⟩
  rw [walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS hn hp _
    (isHamiltonianCycle_cycleOfEquiv hn (e.trans π))]; linarith
/-- For $3 \le |V|$, `cyclicAdjustmentS p < 0` if and only if `cyclicPartS V p ≠ 0`. -/
theorem cyclicAdjustmentS_lt_zero_iff [Fintype V] (hn : 3 ≤ Fintype.card V)
    (p : EuclideanSpace ℝ (V × V)) : cyclicAdjustmentS p < 0 ↔ cyclicPartS V p ≠ 0 := by
  classical
  let q := (cyclicPartS V p).1; have hqm : q ∈ symEdgeSubmodule V := (cyclicPartS V p).2.2
  let f : NonDiag V → ℝ := symEdgeWeight fun a b ↦ q (a, b)
  obtain ⟨A, hAm, hsep, _, hmin⟩ := min_card_sum f (card_le_nonDiag hn)
  have hadj : cyclicAdjustmentS p = ∑ e ∈ A, f e := by rw [cyclicAdjustmentS_eq_min' hn p, hmin]
  refine ⟨fun hlt h0 ↦ ?_, fun hnz ↦ ?_⟩
  · have hq0 : q = 0 := congrArg Subtype.val h0
    rw [hadj, sum_eq_zero fun ⟨e, _⟩ _ ↦ by
      induction e using Sym2.ind with | _ a b => simp [f, q, hq0]] at hlt; exact lt_irrefl 0 hlt
  · have hn4 : 4 ≤ Fintype.card V := by
      by_contra hlt4; have hbot : cyclicSubmoduleS V = ⊥ := Submodule.finrank_eq_zero.mp
        (by rw [finrank_cyclicSubmoduleS hn, show Fintype.card V = 3 by omega])
      exact hnz (Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ (cyclicPartS V p).2)))
    have hsu : ∑ e : NonDiag V, f e = 0 := by
      let g : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ (q (a, b) + q (b, a)) / 2, fun a b ↦ by ring⟩
      have h2 : 2 * ∑ e : NonDiag V, g e.1 = ∑ a : V, vertexSumS (fun a b ↦ q (a, b)) a := by
        rw [← sum_offDiag_two_mul g, show univ.offDiag = univ.filter fun uv : V × V ↦ uv.1 ≠ uv.2
          by ext ⟨a, b⟩; simp [mem_offDiag], Finset.sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ ↦ ?_; rw [vertexSumS_eq_sum (hqm.2 a)]
        refine sum_congr rfl fun b _ ↦ ?_; by_cases hab : a = b; · subst hab; simp [hqm.2]
        · simp only [ne_eq, hab, not_false_eq_true, ↓reduceIte]
          change (q (a, b) + q (b, a)) / 2 = q (a, b); rw [hqm.1 b a]; ring
      rw [sum_vertexSumS_cyclicPartS_eq_zero p] at h2; change ∑ e : NonDiag V, g e.1 = 0; linarith
    have hex_neg : ∃ e₁ : NonDiag V, f e₁ < 0 := by
      by_contra! hnn; apply hnz; apply Subtype.ext; ext ⟨a, b⟩
      by_cases hab : a = b; · subst hab; exact hqm.2 a
      · let e₀ : NonDiag V := ⟨s(a, b), by simpa [Sym2.mk_isDiag_iff] using hab⟩
        have h0 := (sum_eq_zero_iff_of_nonneg fun e _ ↦ hnn e).mp hsu e₀ (mem_univ _)
        dsimp only [f, e₀] at h0; rw [symEdgeWeight_mk_of_symm hqm.1] at h0; simpa using h0
    have hAc : A.card = Fintype.card V := (mem_powersetCard.mp hAm).2
    have hAne : A.Nonempty := card_pos.mp (by omega); have hAcne : (univ \ A).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ, card_univ]; have := card_lt_nonDiag hn4; omega
    rw [hadj]; by_contra! hge; by_cases hposA : ∃ x ∈ A, 0 < f x
    · obtain ⟨x, hxA, hfx⟩ := hposA; have := sum_pos
        (fun y hy ↦ lt_of_lt_of_le hfx (hsep x hxA y (mem_sdiff.mp hy).2)) hAcne
      linarith [sum_sdiff (subset_univ A) (f := f)]
    · push Not at hposA; obtain ⟨e₁, he₁⟩ := hex_neg; by_cases he₁A : e₁ ∈ A
      · have h1 := single_le_sum (f := fun x ↦ -f x) (fun x hx ↦ neg_nonneg.mpr (hposA x hx)) he₁A
        rw [sum_neg_distrib] at h1; linarith
      · linarith [sum_neg (fun x hx ↦ lt_of_le_of_lt (hsep x hx e₁ he₁A) he₁) hAne]
/-- Number of unordered off-diagonal edges on which `p` has strictly negative symmetric weight. -/
@[expose] noncomputable def negEdgeCountS [Fintype V] (p : EuclideanSpace ℝ (V × V)) : ℕ := by
  classical exact (Finset.univ.filter fun e : {e : Sym2 V // ¬e.IsDiag} ↦
    symEdgeWeight (fun a b ↦ p (a, b)) e < 0).card
private lemma offDiag_neg_ge [Fintype V] [DecidableEq V] {f : V → V → ℝ} (hvsum : ∀ u : V, ∑ v ∈
    univ.erase u, f u v = 0) (hnz : ∀ u : V, ∃ v : V, v ≠ u ∧ f u v ≠ 0) : Fintype.card V ≤
    (univ.offDiag.filter fun uv : V × V ↦ f uv.1 uv.2 < 0).card := by
  let P := univ.offDiag.filter fun uv : V × V ↦ f uv.1 uv.2 < 0
  have hsub : (univ : Finset V) ⊆ P.image Prod.fst := fun u _ ↦ by
    obtain ⟨v, hv, hlt⟩ : ∃ v ∈ univ.erase u, f u v < 0 := by
      by_contra! hnn; obtain ⟨v, hvu, hfuv⟩ := hnz u
      exact hfuv ((sum_eq_zero_iff_of_nonneg hnn).mp (hvsum u) v
        (Finset.mem_erase.mpr ⟨hvu, mem_univ v⟩))
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨mem_univ u, mem_univ v, (ne_of_mem_erase hv).symm⟩, hlt⟩, rfl⟩
  exact (card_univ (α := V)) ▸ (card_le_card hsub).trans card_image_le
/-- Bounds $|V|/2 \le \text{negEdgeCountS}(p) \le |V|(|V|-2)/2$ on $\mathbb{C}_S^n$. -/
theorem card_div_two_le_negEdgeCountS_and_le [Fintype V] {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleS V) (hnz : ∀ u : V, ∃ v : V, v ≠ u ∧ p (u, v) ≠ 0) :
    (Fintype.card V : ℝ) / 2 ≤ (negEdgeCountS p : ℝ) ∧
      (negEdgeCountS p : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 2) / 2 := by
  classical
  have hvsum : ∀ u : V, ∑ v ∈ univ.erase u, p (u, v) = 0 := fun u ↦ (vertexSumS_eq_sum_erase (fun
    a b ↦ p (a, b)) u).symm.trans ((mem_cyclicSubmoduleS_iff_vertexSumS_eq_zero hp.2).mpr hp u)
  let Pneg := univ.offDiag.filter fun uv : V × V ↦ p uv < 0
  let Ppos := univ.offDiag.filter fun uv : V × V ↦ 0 < p uv
  have hcn : (Fintype.card V : ℝ) ≤ Pneg.card := by exact_mod_cast offDiag_neg_ge hvsum hnz
  have hcp0 : Fintype.card V ≤ Ppos.card := by
    simpa only [neg_lt_zero] using offDiag_neg_ge (f := fun a b ↦ -p (a, b))
      (fun u ↦ by rw [sum_neg_distrib, hvsum u, neg_zero])
      (fun u ↦ by obtain ⟨v, hvu, hpv⟩ := hnz u; exact ⟨v, hvu, neg_ne_zero.mpr hpv⟩)
  have hcp : (Fintype.card V : ℝ) ≤ Ppos.card := by exact_mod_cast hcp0
  let g : Sym2 V → ℝ := Sym2.lift
    ⟨fun a b ↦ if (p (a, b) + p (b, a)) / 2 < 0 then 1 else 0, fun a b ↦ by simp [add_comm]⟩
  have hP2 : (Pneg.card : ℝ) = 2 * (negEdgeCountS p : ℝ) := by
    have hl : ∑ uv ∈ univ.offDiag, g s(uv.1, uv.2) = Pneg.card := by
      rw [← sum_boole (p := fun uv : V × V ↦ p uv < 0)]; refine sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      change (if (p (a, b) + p (b, a)) / 2 < 0 then (1 : ℝ) else 0) = _
      rw [hp.2.1 b a, show (p (a, b) + p (a, b)) / 2 = p (a, b) by ring]
    have hr : ∑ e : NonDiag V, g e.1 = negEdgeCountS p := by
      dsimp only [negEdgeCountS]; rw [← sum_boole]; refine sum_congr rfl ?_
      rintro ⟨e, he⟩ _; induction e using Sym2.ind with | _ a b => rfl
    linarith [sum_offDiag_two_mul (V := V) g]
  have hdnp : Disjoint Pneg Ppos := disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hul : (Pneg.card : ℝ) + Ppos.card + Fintype.card V ≤ Fintype.card V * Fintype.card V := by
    have h : (Pneg ∪ Ppos).card ≤ (univ : Finset V).offDiag.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hdnp, offDiag_card, card_univ] at h
    exact_mod_cast (show Pneg.card + Ppos.card + Fintype.card V ≤ _ by omega)
  exact ⟨by linarith, by linarith⟩
private lemma sym2_fin_ne' {n : ℕ} {a b c d : Fin n}
    (h : ¬((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1))) : s(a, b) ≠ s(c, d) := fun heq ↦
  h (by rwa [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff] at heq)
private lemma nodup_inl {n : ℕ} {j k : Fin n} (hj : 2 ≤ j.1) (hjk : j < k) :
    [⟨0, by have := k.2; omega⟩, ⟨1, by have := k.2; omega⟩, j, k].Nodup := by
  have : j.1 < k.1 := hjk; simp [List.nodup_cons, Fin.ext_iff]; omega
private lemma nodup_inr {n : ℕ} {s : Fin n} (hs : 3 ≤ s.1) : [⟨0, by have := s.2; omega⟩,
    ⟨1, by have := s.2; omega⟩, s, ⟨2, by have := s.2; omega⟩].Nodup := by
  simp [List.nodup_cons, Fin.ext_iff]; omega
private lemma inl_eq_iff {n : ℕ} {p₁ p₂ : {p : Fin n × Fin n // 2 ≤ p.1.1 ∧ p.1 < p.2}} :
    (.inl p₁ : Idx n) = .inl p₂ ↔ p₁.1.1.1 = p₂.1.1.1 ∧ p₁.1.2.1 = p₂.1.2.1 :=
  ⟨fun h ↦ by injection h with h; have := congrArg Subtype.val h; exact
    ⟨congrArg (·.1.1) this, congrArg (·.2.1) this⟩,
   fun ⟨h1, h2⟩ ↦ congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))⟩
private lemma inr_eq_iff {n : ℕ} {s₁ s₂ : {s : Fin n // 3 ≤ s.1}} :
    (.inr s₁ : Idx n) = .inr s₂ ↔ s₁.1.1 = s₂.1.1 :=
  ⟨fun h ↦ by injection h with h; exact congrArg (fun x : {s : Fin n // 3 ≤ s.1} ↦ x.1.1) h,
   fun h ↦ congrArg Sum.inr (Subtype.ext (Fin.ext h))⟩
private lemma bVec_inl0 {n : ℕ} (j k : Fin n) {u v : Fin n} (hj : 2 ≤ j.1) (hjk : j < k)
    (h01 : ¬((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) := by (try dsimp only); omega)
    (h1j : ¬((u.1 = 1 ∧ v.1 = j.1) ∨ (u.1 = j.1 ∧ v.1 = 1)) := by (try dsimp only); omega)
    (hjk' : ¬((u.1 = j.1 ∧ v.1 = k.1) ∨ (u.1 = k.1 ∧ v.1 = j.1)) := by (try dsimp only); omega)
    (hk0 : ¬((u.1 = k.1 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = k.1)) := by (try dsimp only); omega) :
    (bVec (.inl ⟨(j, k), hj, hjk⟩)).1 (u, v) = 0 :=
  (fourCycleBasisVecS_inl_apply hj hjk u v).trans (fourCycleFunS_eq_zero_of_ne _ _ _ _
    (sym2_fin_ne' h01) (sym2_fin_ne' h1j) (sym2_fin_ne' hjk') (sym2_fin_ne' hk0))
private lemma bVec_inr0 {n : ℕ} (s : Fin n) {u v : Fin n} (hs : 3 ≤ s.1)
    (h01 : ¬((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) := by (try dsimp only); omega)
    (h1s : ¬((u.1 = 1 ∧ v.1 = s.1) ∨ (u.1 = s.1 ∧ v.1 = 1)) := by (try dsimp only); omega)
    (hs2 : ¬((u.1 = s.1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = s.1)) := by (try dsimp only); omega)
    (h20 : ¬((u.1 = 2 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 2)) := by (try dsimp only); omega) :
    (bVec (.inr ⟨s, hs⟩)).1 (u, v) = 0 :=
  (fourCycleBasisVecS_inr_apply hs u v).trans (fourCycleFunS_eq_zero_of_ne _ _ _ _
    (sym2_fin_ne' h01) (sym2_fin_ne' h1s) (sym2_fin_ne' hs2) (sym2_fin_ne' h20))
private lemma eval_bVec {n : ℕ} (S : Finset (Idx n)) (c : Idx n → ℝ) (u v : Fin n) (idx₀ : Idx n)
    (hmem : idx₀ ∈ S) (hzero : ∀ idx ∈ S, idx ≠ idx₀ → (bVec idx).1 (u, v) = 0) :
    (∑ idx ∈ S, c idx • bVec idx : CycS n).1 (u, v) = c idx₀ * (bVec idx₀).1 (u, v) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_sum_finset_apply]
  exact Finset.sum_eq_single idx₀ (fun i hi hne ↦ by rw [hzero i hi hne, mul_zero])
    fun h ↦ (h hmem).elim
/-- Basis coordinate along $\mathbf{b}^n_{0, 1, j, k}$ for $3 \le j < k$ equals $p(j, k)$. -/
theorem fourCycleBasisS_repr_inl_of_three_le {n : ℕ} (hn : 4 ≤ n) (p : cyclicSubmoduleS (Fin n))
    {j k : Fin n} (hj3 : 3 ≤ j.1) (hjk : j < k) : (fourCycleBasisS hn).repr p
    (.inl ⟨(j, k), by dsimp; omega, hjk⟩) = (p : EuclideanSpace ℝ (Fin n × Fin n)) (j, k) := by
  have hlt : j.1 < k.1 := hjk; let idx₀ : Idx n := .inl ⟨(j, k), by dsimp; omega, hjk⟩
  have hrep := congrArg (fun q : CycS n ↦ q.1 (j, k)) ((fourCycleBasisS hn).sum_repr p)
  simp only [fourCycleBasisS_apply] at hrep
  rw [eval_bVec univ (fun i ↦ (fourCycleBasisS hn).repr p i) j k idx₀ (mem_univ _)] at hrep
  · rw [fourCycleBasisVecS_inl_apply (by omega) hjk,
      fourCycleFunS_thd (nodup_inl (by omega) hjk), mul_one] at hrep; exact hrep
  · intro idx _ hne; rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
    · dsimp only at hj' hjk'; have hlt' : j'.1 < k'.1 := hjk'
      refine bVec_inl0 j' k' hj' hjk' (hjk' := ?_)
      rintro (⟨h1, h2⟩ | ⟨_, _⟩) <;> [exact hne (inl_eq_iff.mpr ⟨h1.symm, h2.symm⟩); omega]
    · exact bVec_inr0 s' hs'
/-- Residual cyclic field subtracting $p(j, k)\mathbf{b}^n_{0, 1, j, k}$ for $3 \le j < k$. -/
noncomputable def peelTopA {n : ℕ} (p : cyclicSubmoduleS (Fin n)) : cyclicSubmoduleS (Fin n) :=
  p - ∑ q : {q : Fin n × Fin n // 3 ≤ q.1.1 ∧ q.1 < q.2}, p.1 (q.1.1, q.1.2) •
    fourCycleBasisVecS (.inl ⟨q.1, by have := q.2.1; omega, q.2.2⟩)
/-- Residual cyclic field at $s \ge 3$ after subtracting $\mathbf{b}^n_{0, 1, s, 2}$. -/
noncomputable def peelAfterB {n : ℕ} (p : cyclicSubmoduleS (Fin n)) (s : Fin n) (hs : 3 ≤ s.1) :
    cyclicSubmoduleS (Fin n) :=
  peelTopA p - (-(peelTopA p).1 (⟨1, by have := s.2; omega⟩, s)) • bVec (.inr ⟨s, hs⟩)
/-- Single peeling step at $m \ge 3$ removing the two stage-$m$ basis four-cycles. -/
noncomputable def peelSingleVertex {n : ℕ} (m : Fin n) (hm : 3 ≤ m.1)
    (q : cyclicSubmoduleS (Fin n)) : cyclicSubmoduleS (Fin n) :=
  let qB := q - (-q.1 (⟨1, by have := m.2; omega⟩, m)) • bVec (.inr ⟨m, hm⟩)
  qB - qB.1 (⟨2, by have := m.2; omega⟩, m) •
    bVec (.inl ⟨(⟨2, by have := m.2; omega⟩, m), by simp, hm⟩)
/-- Iterative descending-index peeling of `peelTopA p` for `r` steps from `n - 1` downward. -/
noncomputable def peelSteps {n : ℕ} (p : cyclicSubmoduleS (Fin n)) : ℕ → cyclicSubmoduleS (Fin n)
  | 0 => peelTopA p
  | r + 1 => if h : 3 ≤ n - 1 - r ∧ n - 1 - r < n then
      peelSingleVertex ⟨n - 1 - r, h.2⟩ h.1 (peelSteps p r) else peelSteps p r
/-- Reduced cyclic edge field at stage $s$, after peeling all basis four-cycles above $s$. -/
noncomputable def peelStage {n : ℕ} (p : cyclicSubmoduleS (Fin n)) (s : Fin n) :
    cyclicSubmoduleS (Fin n) := peelSteps p (n - 1 - s.1)
private def isBelowB {n : ℕ} (b : ℕ) : Idx n → Bool
  | .inl ⟨(j, k), _, _⟩ => decide (j.1 = 2 ∧ k.1 ≤ b) | .inr ⟨s, _⟩ => decide (s.1 ≤ b)
private def belowSet {n : ℕ} (b : ℕ) : Finset (Idx n) := univ.filter fun i ↦ isBelowB b i = true
private lemma mem_below_inl {n b : ℕ} (j k : Fin n) (hj : 2 ≤ j.1) (hjk : j < k) :
    (.inl ⟨(j, k), hj, hjk⟩ : Idx n) ∈ belowSet b ↔ j.1 = 2 ∧ k.1 ≤ b := by
  let idx : Idx n := .inl ⟨(j, k), hj, hjk⟩; change idx ∈ univ.filter _ ↔ _
  rw [Finset.mem_filter]; simp only [mem_univ, true_and]; simp [idx, isBelowB]
private lemma mem_below_inr {n b : ℕ} (s : Fin n) (hs : 3 ≤ s.1) :
    (.inr ⟨s, hs⟩ : Idx n) ∈ belowSet b ↔ s.1 ≤ b := by
  let idx : Idx n := .inr ⟨s, hs⟩; change idx ∈ univ.filter _ ↔ _
  rw [Finset.mem_filter]; simp only [mem_univ, true_and]; simp [idx, isBelowB]
private lemma peelTopA_sum {n : ℕ} (hn : 4 ≤ n) (p : CycS n) :
    peelTopA p = ∑ idx ∈ belowSet (n - 1), (fourCycleBasisS hn).repr p idx • bVec idx := by
  let c := (fourCycleBasisS hn).repr p; have hfull : p = ∑ idx : Idx n, c idx • bVec idx := by
    simpa only [fourCycleBasisS_apply] using ((fourCycleBasisS hn).sum_repr p).symm
  have hsplit := (sum_filter_add_sum_filter_not (univ : Finset (Idx n))
    (fun idx ↦ isBelowB (n - 1) idx = true) (fun idx ↦ c idx • bVec idx)).symm
  let emb : {q : Fin n × Fin n // 3 ≤ q.1.1 ∧ q.1 < q.2} ↪ Idx n := ⟨fun q ↦
    .inl ⟨q.1, by have := q.2.1; omega, q.2.2⟩,
    fun _ _ h ↦ Subtype.ext (by injection h with h'; injection h')⟩
  have hmap : univ.map emb = univ.filter (fun idx ↦ ¬isBelowB (n - 1) idx = true) := by
    ext idx; simp only [Finset.mem_map, mem_univ, true_and, Finset.mem_filter]
    rcases idx with ⟨⟨j, k⟩, hj, hjk⟩ | ⟨s, hs⟩
    · dsimp only at hj hjk; have := k.2; simp only [isBelowB, decide_eq_true_eq, not_and]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hnot ↦ ⟨⟨(j, k), ?_, hjk⟩, rfl⟩⟩
      · have := (inl_eq_iff.mp hq).1; have := q.2.1; dsimp only at *; omega
      · dsimp only; by_contra hlt; exact absurd (by omega : k.1 ≤ n - 1) (hnot (by omega))
    · have := s.2; simp only [isBelowB, decide_eq_true_eq]
      exact ⟨fun ⟨_, h⟩ ↦ (by cases h), fun _ ↦ by omega⟩
  have htop : ∑ q : {q : Fin n × Fin n // 3 ≤ q.1.1 ∧ q.1 < q.2},
      p.1 (q.1.1, q.1.2) • bVec (.inl ⟨q.1, by have := q.2.1; omega, q.2.2⟩) =
      ∑ idx ∈ univ.filter (fun idx ↦ ¬isBelowB (n - 1) idx = true), c idx • bVec idx := by
    rw [← hmap, Finset.sum_map]; refine sum_congr rfl fun ⟨⟨j, k⟩, hq⟩ _ ↦ ?_
    have hj3 : 3 ≤ j.1 := hq.1; have hjk : j < k := hq.2
    change p.1 (j, k) • bVec (.inl ⟨(j, k), by dsimp; omega, hjk⟩) =
      c (.inl ⟨(j, k), by dsimp; omega, hjk⟩) • bVec (.inl ⟨(j, k), by dsimp; omega, hjk⟩)
    rw [fourCycleBasisS_repr_inl_of_three_le hn p hj3 hjk]
  rw [peelTopA, belowSet, htop]; exact (eq_sub_of_add_eq (hfull.trans hsplit).symm).symm
private lemma repr_below {n b : ℕ} (hn : 4 ≤ n) (p q : CycS n) {s : Fin n} (hs : 3 ≤ s.1)
    (hsb : s.1 ≤ b) (hq : q = ∑ idx ∈ belowSet b, (fourCycleBasisS hn).repr p idx • bVec idx) :
    let c := (fourCycleBasisS hn).repr p
    let qB := q - (-q.1 (⟨1, by omega⟩, s)) • bVec (.inr ⟨s, hs⟩)
    c (.inr ⟨s, hs⟩) = -q.1 (⟨1, by omega⟩, s) ∧
      qB = ∑ idx ∈ (belowSet b).erase (.inr ⟨s, hs⟩), c idx • bVec idx ∧
      c (.inl ⟨(⟨2, by omega⟩, s), by simp, hs⟩) = qB.1 (⟨2, by omega⟩, s) := by
  intro c qB; let idx₀ : Idx n := .inr ⟨s, hs⟩
  let idx₁ : Idx n := .inl ⟨(⟨2, by omega⟩, s), by simp, hs⟩
  have hev1 : q.1 (⟨1, by omega⟩, s) = -c idx₀ := by
    rw [hq, eval_bVec (belowSet b) (fun i ↦ c i) ⟨1, by omega⟩ s idx₀
      ((mem_below_inr s hs).mpr hsb)]
    · rw [fourCycleBasisVecS_inr_apply hs, fourCycleFunS_snd (nodup_inr hs)]; ring
    · intro idx hmem hne; rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
      · dsimp only at hj' hjk'; have hj2 := ((mem_below_inl j' k' hj' hjk').mp hmem).1
        have hlt' : j'.1 < k'.1 := hjk'; exact bVec_inl0 j' k' hj' hjk'
      · refine bVec_inr0 s' hs' (h1s := ?_); dsimp only
        rintro (⟨_, h2⟩ | ⟨_, _⟩) <;> [exact hne (inr_eq_iff.mpr h2.symm); omega]
  have h1 : c idx₀ = -q.1 (⟨1, by omega⟩, s) := by linarith
  have hqB : qB = ∑ idx ∈ (belowSet b).erase idx₀, c idx • bVec idx := by
    dsimp only [qB]; rw [← h1, hq]; exact (eq_sub_of_add_eq' (add_sum_erase (belowSet b)
      (fun idx ↦ c idx • bVec idx) ((mem_below_inr s hs).mpr hsb))).symm
  have hev2 : qB.1 (⟨2, by omega⟩, s) = c idx₁ := by
    rw [hqB, eval_bVec _ (fun i ↦ c i) ⟨2, by omega⟩ s idx₁
      (Finset.mem_erase.mpr ⟨(by dsimp only [idx₀, idx₁]; rintro h; cases h),
        (mem_below_inl ⟨2, by omega⟩ s (by simp) hs).mpr ⟨rfl, hsb⟩⟩)]
    · rw [fourCycleBasisVecS_inl_apply (by simp) hs,
        fourCycleFunS_thd (nodup_inl (by simp) hs), mul_one]
    · intro idx hmem hne; obtain ⟨hne_inr, hbf⟩ := Finset.mem_erase.mp hmem
      rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
      · dsimp only at hj' hjk'; have hj2 := ((mem_below_inl j' k' hj' hjk').mp hbf).1
        have hlt' : j'.1 < k'.1 := hjk'; refine bVec_inl0 j' k' hj' hjk' (hjk' := ?_); dsimp only
        rintro (⟨_, h2⟩ | ⟨_, _⟩) <;> [exact hne (inl_eq_iff.mpr ⟨hj2, h2.symm⟩); omega]
      · refine bVec_inr0 s' hs' (hs2 := ?_); dsimp only
        rintro (⟨_, _⟩ | ⟨_, h2⟩) <;> [omega; exact hne_inr (inr_eq_iff.mpr h2.symm)]
  exact ⟨h1, hqB, hev2.symm⟩
/-- Basis coordinate along $\mathbf{b}^n_{0, 1, s, 2}$ equals $-(\text{peelTopA } p)(1, s)$. -/
theorem fourCycleBasisS_repr_inr {n : ℕ} (hn : 4 ≤ n) (p : cyclicSubmoduleS (Fin n))
    {s : Fin n} (hs : 3 ≤ s.1) : (fourCycleBasisS hn).repr p (.inr ⟨s, hs⟩) =
      -(peelTopA p : EuclideanSpace ℝ (Fin n × Fin n)) (⟨1, by omega⟩, s) :=
  (repr_below hn p (peelTopA p) hs (by have := s.2; omega) (peelTopA_sum hn p)).1
/-- Basis coordinate along $\mathbf{b}^n_{0, 1, 2, s}$ equals `peelAfterB p s hs (2, s)`. -/
theorem fourCycleBasisS_repr_inl_two {n : ℕ} (hn : 4 ≤ n) (p : cyclicSubmoduleS (Fin n))
    {s : Fin n} (hs : 3 ≤ s.1) :
    (fourCycleBasisS hn).repr p (.inl ⟨(⟨2, by omega⟩, s), by simp, hs⟩) =
      (peelAfterB p s hs : EuclideanSpace ℝ (Fin n × Fin n)) (⟨2, by omega⟩, s) :=
  (repr_below hn p (peelTopA p) hs (by have := s.2; omega) (peelTopA_sum hn p)).2.2
private lemma peelSteps_sum {n : ℕ} (hn : 4 ≤ n) (p : CycS n) : ∀ r : ℕ, r ≤ n - 3 →
    peelSteps p r = ∑ idx ∈ belowSet (n - 1 - r), (fourCycleBasisS hn).repr p idx • bVec idx
  | 0, _ => peelTopA_sum hn p
  | r + 1, hr => by
    let c := (fourCycleBasisS hn).repr p
    have hcond : 3 ≤ n - 1 - r ∧ n - 1 - r < n := ⟨by omega, by omega⟩
    dsimp only [peelSteps]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
    let m : Fin n := ⟨n - 1 - r, hcond.2⟩; have hm : 3 ≤ m.1 := hcond.1
    obtain ⟨_, hqB, hq2⟩ := repr_below hn p (peelSteps p r) hm le_rfl
      (peelSteps_sum hn p r (by omega)); dsimp only [peelSingleVertex]; rw [← hq2, hqB]
    let idx₁ : Idx n := .inr ⟨m, hm⟩; let S₁ : Finset (Idx n) := (belowSet (n - 1 - r)).erase idx₁
    let idx₂ : Idx n := .inl ⟨(⟨2, by omega⟩, m), by simp, hm⟩
    have hmem₂ : idx₂ ∈ S₁ := Finset.mem_erase.mpr
      ⟨nofun, (mem_below_inl ⟨2, by omega⟩ m (by simp) hm).mpr ⟨rfl, le_rfl⟩⟩
    have herase : S₁.erase idx₂ = belowSet (n - 1 - (r + 1)) := by
      ext idx; dsimp only [S₁]; rw [Finset.mem_erase, Finset.mem_erase]
      rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
      · dsimp only at hj' hjk'; refine ⟨fun ⟨hne, _, hm0⟩ ↦ ?_, fun hm0 ↦ ?_⟩
        · obtain ⟨hj2, _⟩ := (mem_below_inl j' k' hj' hjk').mp hm0
          refine (mem_below_inl j' k' hj' hjk').mpr ⟨hj2, ?_⟩
          by_contra h; exact hne (inl_eq_iff.mpr ⟨hj2, by dsimp only [m]; omega⟩)
        · obtain ⟨hj2, _⟩ := (mem_below_inl j' k' hj' hjk').mp hm0
          refine ⟨fun h ↦ ?_, nofun, (mem_below_inl j' k' hj' hjk').mpr ⟨hj2, by omega⟩⟩
          have := (inl_eq_iff.mp h).2; dsimp only [m] at this; omega
      · refine ⟨fun ⟨_, hne, hm0⟩ ↦ (mem_below_inr s' hs').mpr ?_, fun hm0 ↦ ?_⟩
        · have := (mem_below_inr s' hs').mp hm0
          by_contra h; exact hne (inr_eq_iff.mpr (by dsimp only [m]; omega))
        · have := (mem_below_inr s' hs').mp hm0
          refine ⟨nofun, fun h ↦ ?_, (mem_below_inr s' hs').mpr (by omega)⟩
          have := inr_eq_iff.mp h; dsimp only [m] at this; omega
    rw [← herase]; exact (eq_sub_of_add_eq' (add_sum_erase S₁ (fun i ↦ c i • bVec i) hmem₂)).symm
/-- After peeling to stage $s \ge 2$, every edge of `peelStage p s` above $s$ vanishes. -/
theorem peelStage_apply_eq_zero_of_gt {n : ℕ} (hn : 4 ≤ n) (p : cyclicSubmoduleS (Fin n))
    {s a b : Fin n} (hs2 : 2 ≤ s.1) (hab : s < a ∨ s < b) :
    (peelStage p s : EuclideanSpace ℝ (Fin n × Fin n)) (a, b) = 0 := by
  have hslt := s.2; have hgt : s.1 < a.1 ∨ s.1 < b.1 := hab
  have hst := congrArg (fun q : CycS n ↦ q.1 (a, b)) (peelSteps_sum hn p (n - 1 - s.1) (by omega))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
    show n - 1 - (n - 1 - s.1) = s.1 by omega] at hst
  rw [peelStage, hst, coe_sum_finset_apply]; refine sum_eq_zero fun idx hmem ↦ ?_
  rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
  · dsimp only at hj' hjk'; obtain ⟨hj2, hk⟩ := (mem_below_inl j' k' hj' hjk').mp hmem
    have hlt' : j'.1 < k'.1 := hjk'; rw [bVec_inl0 j' k' hj' hjk', mul_zero]
  · have hs_le := (mem_below_inr s' hs').mp hmem; rw [bVec_inr0 s' hs', mul_zero]
/-- Stage-$s$ recovery of the two stage-$s$ four-cycle basis coordinates from `peelStage`. -/
theorem fourCycleBasisS_repr_inr_peelStage {n : ℕ} (hn : 4 ≤ n)
    (p : cyclicSubmoduleS (Fin n)) {s : Fin n} (hs : 3 ≤ s.1) :
    (fourCycleBasisS hn).repr p (.inr ⟨s, hs⟩) =
      -(peelStage p s : EuclideanSpace ℝ (Fin n × Fin n)) (⟨1, by omega⟩, s) ∧
    (fourCycleBasisS hn).repr p (.inl ⟨(⟨2, by omega⟩, s), by simp, hs⟩) =
      ((peelStage p s - (-(peelStage p s : EuclideanSpace ℝ (Fin n × Fin n))
        (⟨1, by omega⟩, s)) • fourCycleBasisVecS (.inr ⟨s, hs⟩) :
        cyclicSubmoduleS (Fin n)) : EuclideanSpace ℝ (Fin n × Fin n)) (⟨2, by omega⟩, s) := by
  have hslt := s.2; have hst : peelStage p s = ∑ idx ∈ belowSet s.1,
      (fourCycleBasisS hn).repr p idx • bVec idx := by
    rw [peelStage, peelSteps_sum hn p _ (by omega), show n - 1 - (n - 1 - s.1) = s.1 by omega]
  obtain ⟨h1, _, h2⟩ := repr_below hn p (peelStage p s) hs le_rfl hst; exact ⟨h1, h2⟩
/-- Completing all $n - 3$ descending peeling steps reduces `peelSteps p (n - 3)` to $0$. -/
theorem peelSteps_all_eq_zero {n : ℕ} (hn : 4 ≤ n) (p : cyclicSubmoduleS (Fin n)) :
    peelSteps p (n - 3) = 0 := by
  rw [peelSteps_sum hn p (n - 3) le_rfl, show n - 1 - (n - 3) = 2 by omega]
  refine sum_eq_zero fun idx hmem ↦ False.elim ?_
  rcases idx with ⟨⟨j', k'⟩, hj', hjk'⟩ | ⟨s', hs'⟩
  · dsimp only at hj' hjk'; obtain ⟨hj2, hk2⟩ := (mem_below_inl j' k' hj' hjk').mp hmem
    have hlt : j'.1 < k'.1 := hjk'; omega
  · have := (mem_below_inr s' hs').mp hmem; omega
/-- Decomposition of the length of any non-nil walk into `cyclicPartS` and `cpiVertexWeight`. -/
theorem walkLength_eq_cyclicPartS_add_cpiVertexWeight [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V)
    {j k : V} (q : (⊤ : SimpleGraph V).Walk j k) (hq : ¬q.Nil) : walkLength (fun a b ↦ p (a, b)) q
    = walkLength (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) q +
    (cpiVertexWeight (fun a b ↦ p (a, b)) j + cpiVertexWeight (fun a b ↦ p (a, b)) k + 2 * ∑ i :
    V, (q.support.tail.dropLast.count i : ℝ) * cpiVertexWeight (fun a b ↦ p (a, b)) i) := by
  have hsplit : (fun a b ↦ p (a, b)) =
      (fun a b ↦ (cpiPartS V p).1 (a, b)) + (fun a b ↦ (cyclicPartS V p).1 (a, b)) := by
    ext a b; simpa [Pi.add_apply, PiLp.add_apply] using
      congrArg (fun x : EdgeSp V ↦ x (a, b)) (cpiPartS_add_cyclicPartS_of_mem_symEdge hp).symm
  have hcpi := walkLength_add_weights_count (w := fun a b ↦ (cpiPartS V p).1 (a, b))
    (fun _ _ hij ↦ cpiPartS_apply_of_ne hn hp hij) q hq
  conv_lhs => rw [hsplit, walkLength_add, hcpi, add_comm]
private lemma isHam_mapLe [DecidableEq V] {G G' : SimpleGraph V} (h : G ≤ G') {u : V}
    {c : G.Walk u u} (hc : c.IsHamiltonianCycle) : (c.mapLe h).IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support] at hc ⊢
  have hsupp : (c.mapLe h).support = c.support := by simp
  refine ⟨?_, fun v ↦ hsupp ▸ hc.2 v⟩; rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨SimpleGraph.Walk.edges_mapLe_eq_edges h c ▸ hc.1.isTrail.edges_nodup⟩, ?_,
    hsupp ▸ hc.1.support_nodup⟩; intro hnil
  have hlen : (c.mapLe h).length = 0 := by rw [hnil]; rfl
  rw [SimpleGraph.Walk.length_map] at hlen
  exact hc.1.not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen)
/-- Hamiltonian tour length on an incomplete graph $G$ via any symmetric completion $p$. -/
theorem walkLength_hamiltonian_incompleteS [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {G : SimpleGraph V} (w : V → V → ℝ) {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ symEdgeSubmodule V) (hagree : ∀ i j : V, G.Adj i j → p (i, j) = w i j) {u : V}
    (c : G.Walk u u) (hc : c.IsHamiltonianCycle) : walkLength w c = avgHamiltonianS
    (fun a b ↦ p (a, b)) + walkLength (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a,
    b)) (c.mapLe le_top) := by
  have hwalk_eq : ∀ {x y : V} (q : G.Walk x y),
      walkLength w q = walkLength (fun a b ↦ p (a, b)) q := fun q ↦ by
    induction q with | nil => rfl | @cons a b _ hadj _ ih =>
      rw [walkLength_cons, walkLength_cons, hagree a b hadj, ih]
  rw [hwalk_eq c, ← walkLength_mapLe (fun a b ↦ p (a, b)) le_top c]
  exact walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS hn hp (c.mapLe le_top)
    (isHam_mapLe le_top hc)
/-- Zero-extension completion $\tilde{\mathcal{G}}_S^n$ equal to $w$ on $G$ and $0$ elsewhere. -/
@[expose] def zeroCompletionS (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    EuclideanSpace ℝ (V × V) := edgeVec fun i j ↦ if G.Adj i j then w i j else 0
lemma zeroCompletionS_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    zeroCompletionS G w = edgeVec fun i j ↦ if G.Adj i j then w i j else 0 := rfl
@[simp] lemma zeroCompletionS_apply (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (i j : V) : zeroCompletionS G w (i, j) = if G.Adj i j then w i j else 0 := rfl
lemma zeroCompletionS_apply_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    {i j : V} (h : G.Adj i j) : zeroCompletionS G w (i, j) = w i j := by simp [h]
/-- If $w$ is symmetric on the edges of $G$, then `zeroCompletionS G w ∈ symEdgeSubmodule V`. -/
theorem zeroCompletionS_mem_symEdgeSubmodule (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j : V, G.Adj i j → w i j = w j i) :
    zeroCompletionS G w ∈ symEdgeSubmodule V := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp⟩; by_cases hij : G.Adj i j
  · simp [hij, G.adj_symm hij, hw i j hij]
  · simp [hij, show ¬G.Adj j i from fun h ↦ hij (G.adj_symm h)]
/-- For `zeroCompletionS G w`, `vertexSumS` at $j$ equals $\sum_{k \in N_G(j)} w(j, k)$. -/
theorem vertexSumS_zeroCompletionS [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (j : V) :
    vertexSumS (fun a b ↦ zeroCompletionS G w (a, b)) j = ∑ k ∈ G.neighborFinset j, w j k := by
  rw [vertexSumS_eq_sum (by simp)]; simp only [zeroCompletionS_apply, ← Finset.sum_filter]
  congr 1; ext k; simp [SimpleGraph.mem_neighborFinset]
/-- Hamiltonian tour decomposition for an incomplete symmetric graph via `zeroCompletionS G w`. -/
theorem walkLength_hamiltonian_zeroCompletionS [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ i j
    : V, G.Adj i j → w i j = w j i) {u : V} (c : G.Walk u u) (hc : c.IsHamiltonianCycle) :
    walkLength w c = avgHamiltonianS (fun a b ↦ zeroCompletionS G w (a, b)) + walkLength (fun a b
    ↦ (cyclicPartS V (zeroCompletionS G w) : EuclideanSpace ℝ (V × V)) (a, b)) (c.mapLe le_top) :=
  walkLength_hamiltonian_incompleteS hn w (zeroCompletionS_mem_symEdgeSubmodule G hw)
    (fun _ _ h ↦ zeroCompletionS_apply_of_adj G w h) c hc
/-- Triangle inequality $w(i, k) \le w(i, j) + w(j, k)$ on pairwise distinct vertices. -/
@[expose] def SatisfiesTriangleIneq (w : V → V → ℝ) : Prop :=
  ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k
lemma satisfiesTriangleIneq_def (w : V → V → ℝ) :
    SatisfiesTriangleIneq w = ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k := rfl
@[simp] lemma satisfiesTriangleIneq_iff (w : V → V → ℝ) :
    SatisfiesTriangleIneq w ↔ ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → w i k ≤ w i j + w j k :=
  Iff.rfl
/-- For $3 \le |V|$ and symmetric zero-diagonal $w$, triangle inequality holds for all triples. -/
theorem satisfiesTriangleIneq_iff_forall [Fintype V] (hn : 3 ≤ Fintype.card V) {w : V → V → ℝ}
    (hw : IsSymEdgeField w) : SatisfiesTriangleIneq w ↔ ∀ i j k : V, w i k ≤ w i j + w j k := by
  refine ⟨fun h i j k ↦ ?_, fun h i j k _ _ _ ↦ h i j k⟩
  rcases eq_or_ne i j with rfl | hij; · simp [hw.diag i]
  rcases eq_or_ne j k with rfl | hjk; · simp [hw.diag j]
  rcases eq_or_ne i k with rfl | hik
  · classical
    have h1 : ((univ.erase i).erase j).card ≥ (univ.erase i).card - 1 := pred_card_le_card_erase
    rw [card_erase_of_mem (mem_univ i), card_univ] at h1
    obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < ((univ.erase i).erase j).card)
    rw [Finset.mem_erase, Finset.mem_erase] at hm; rw [hw.diag i]
    linarith [h m j i hm.1 hij.symm hm.2.1, h m i j hm.2.1 hij hm.1]
  · exact h i j k hij hjk hik
/-- Off-diagonal sum $\omega_i + \omega_j$ satisfies triangle inequality iff $\omega \ge 0$. -/
theorem satisfiesTriangleIneq_add_weights_iff [Fintype V] (hn : 3 ≤ Fintype.card V)
    {w : V → V → ℝ} {ω : V → ℝ} (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) :
    SatisfiesTriangleIneq w ↔ ∀ j : V, 0 ≤ ω j := by
  refine ⟨fun h j ↦ ?_, fun h i j k hij hjk hik ↦ by
    rw [hw i k hik, hw i j hij, hw j k hjk]; linarith [h j]⟩
  classical
  have hcard : 1 < (univ.erase j).card := by rw [card_erase_of_mem (mem_univ j), card_univ]; omega
  obtain ⟨i, hi, k, hk, hik⟩ := one_lt_card.mp hcard
  have hij := ne_of_mem_erase hi; have hjk := (ne_of_mem_erase hk).symm
  have htri := h i j k hij hjk hik; rw [hw i k hik, hw i j hij, hw j k hjk] at htri; linarith
/-- For $3 \le |V|$ and $p \in \mathbb{G}_S^n$, `cpiPartS V p` is metric iff $\omega \ge 0$. -/
theorem satisfiesTriangleIneq_cpiPartS_iff [Fintype V] (hn : 3 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) :
    SatisfiesTriangleIneq (fun a b ↦ (cpiPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) ↔
      ∀ j : V, 0 ≤ cpiVertexWeight (fun a b ↦ p (a, b)) j :=
  satisfiesTriangleIneq_add_weights_iff hn (fun _ _ hij ↦ cpiPartS_apply_of_ne hn hp hij)
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin4_apply {q : CycS 4} {u v : ℝ} (hu : u = -q.1 (0, 2)) (hv : v = q.1 (0, 1))
    (i j : Fin 4) : q.1 (i, j) = if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then v else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -u else u - v := by
  let f : Fin 4 → Fin 4 → ℝ := fun a b ↦ q.1 (a, b)
  have hsym : ∀ a b, f a b = f b a := q.2.2.1; have hdiag : ∀ a, f a a = 0 := q.2.2.2
  have hvsum : ∀ a : Fin 4, f a 0 + f a 1 + f a 2 + f a 3 = 0 := fun a ↦ by
    have h0 := (mem_cyclicSubmoduleS_iff_vertexSumS_eq_zero q.2.2).mpr q.2 a
    rw [vertexSumS_eq_sum (hdiag a), Fin.sum_univ_four] at h0; linarith
  change f i j = _; change u = -f 0 2 at hu; change v = f 0 1 at hv
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp <;>
    linarith [hvsum 0, hvsum 1, hvsum 2, hvsum 3, hdiag 0, hdiag 1, hdiag 2, hdiag 3, hsym 1 0,
      hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2]
private lemma eq_smul_fin4 (q : CycS 4) : q = (-q.1 (0, 2)) • fourCycleVecS (0 : Fin 4) 3 1 2
    (by decide) + q.1 (0, 1) • fourCycleVecS (0 : Fin 4) 1 2 3 (by decide) := by
  let u := -q.1 (0, 2); let v := q.1 (0, 1)
  have hfa := fin4_apply (q := q) (u := u) (v := v) rfl rfl
  change q = u • _ + v • _; apply Subtype.ext; ext ⟨i, j⟩
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, fourCycleVecS_apply, fourCycleFunS_eq_ite]
  rw [hfa]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp <;> ring
/-- Unique coordinate expansion of $q \in \mathbb{C}_S^4$ in the two standard four-cycles. -/
theorem existsUnique_coords_cyclicSubmoduleS_fin4 (q : cyclicSubmoduleS (Fin 4)) :
    ∃! uv : ℝ × ℝ, q = uv.1 • fourCycleVecS (0 : Fin 4) 3 1 2 (by decide) +
      uv.2 • fourCycleVecS (0 : Fin 4) 1 2 3 (by decide) := by
  refine ⟨(-q.1 (0, 2), q.1 (0, 1)), eq_smul_fin4 q, ?_⟩; rintro ⟨u', v'⟩ huv
  have hev02 := congrArg (·.1 (0, 2)) huv; have hev01 := congrArg (·.1 (0, 1)) huv
  simp [fourCycleVecS_apply, fourCycleFunS_eq_ite] at hev02 hev01; ext <;> dsimp <;> linarith
private lemma fin4_tri_sum (q : CycS 4) {i j k : Fin 4}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : q.1 (i, j) + q.1 (j, k) + q.1 (k, i) = 0 := by
  let u := -q.1 (0, 2); let v := q.1 (0, 1)
  have hfa := fin4_apply (q := q) (u := u) (v := v) rfl rfl
  rw [hfa i j, hfa j k, hfa k i]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      first | contradiction | (simp; done) | (simp; ring)
/-- Pointwise vertex characterization of the triangle inequality on $\mathcal{G}^4_S$. -/
theorem satisfiesTriangleIneq_symEdge_fin4_iff_forall
    {p : EuclideanSpace ℝ (Fin 4 × Fin 4)} (hp : p ∈ symEdgeSubmodule (Fin 4)) :
    let ω := cpiVertexWeight (fun a b ↦ p (a, b))
    let q := (cyclicPartS (Fin 4) p : EuclideanSpace ℝ (Fin 4 × Fin 4))
    let u := -q (0, 2); let v := q (0, 1)
    SatisfiesTriangleIneq (fun a b ↦ p (a, b)) ↔
      ∀ k : Fin 4, -u ≤ ω k ∧ v ≤ ω k ∧ u - v ≤ ω k := by
  intro ω q u v; have hn : 3 ≤ Fintype.card (Fin 4) := by simp
  have hp_split : ∀ a b : Fin 4, a ≠ b → p (a, b) = ω a + ω b + q (a, b) := fun a b hab ↦ by
    have h := congrArg (fun x : EdgeSp (Fin 4) ↦ x (a, b))
      (cpiPartS_add_cyclicPartS_of_mem_symEdge hp).symm
    simp only [PiLp.add_apply] at h; rw [h, cpiPartS_apply_of_ne hn hp hab]
  have htri_iff : ∀ i k j : Fin 4, i ≠ k → k ≠ j → i ≠ j →
      (p (i, j) ≤ p (i, k) + p (k, j) ↔ q (i, j) ≤ ω k) := fun i k j hik hkj hij ↦ by
    rw [hp_split i j hij, hp_split i k hik, hp_split k j hkj]
    constructor <;> intro h <;> linarith [fin4_tri_sum (cyclicPartS (Fin 4) p) hik hkj hij,
      ((cyclicPartS (Fin 4) p).2.2.1 j i : q (j, i) = q (i, j))]
  have hfa := fin4_apply (q := cyclicPartS (Fin 4) p) (u := u) (v := v) rfl rfl
  refine ⟨fun h k ↦ ?_, fun h i k j hik hkj hij ↦ (htri_iff i k j hik hkj hij).mpr ?_⟩
  · have ht (i m j : Fin 4) (h1 : i ≠ m := by decide) (h2 : m ≠ j := by decide)
        (h3 : i ≠ j := by decide) := by
      have h0 := (htri_iff i m j h1 h2 h3).mp (h i m j h1 h2 h3)
      dsimp only [q] at h0; rwa [hfa] at h0
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    exacts [⟨by simpa using ht 1 0 3, by simpa using ht 2 0 3, by simpa using ht 1 0 2⟩,
      ⟨by simpa using ht 0 1 2, by simpa using ht 2 1 3, by simpa using ht 0 1 3⟩,
      ⟨by simpa using ht 1 2 3, by simpa using ht 0 2 1, by simpa using ht 0 2 3⟩,
      ⟨by simpa using ht 0 3 2, by simpa using ht 0 3 1, by simpa using ht 1 3 2⟩]
  · obtain ⟨_, _, _⟩ := h k
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | contradiction | (dsimp only [q]; rw [hfa]; simp; linarith)
/-- Closed triangular region for the triangle inequality on $\mathcal{G}^4_S$. -/
theorem satisfiesTriangleIneq_symEdge_fin4_iff
    {p : EuclideanSpace ℝ (Fin 4 × Fin 4)} (hp : p ∈ symEdgeSubmodule (Fin 4)) :
    let ω := cpiVertexWeight (fun a b ↦ p (a, b))
    let q := (cyclicPartS (Fin 4) p : EuclideanSpace ℝ (Fin 4 × Fin 4))
    let u := -q (0, 2); let v := q (0, 1); let ω_min := Finset.univ.inf' Finset.univ_nonempty ω
    SatisfiesTriangleIneq (fun a b ↦ p (a, b)) ↔ -u ≤ ω_min ∧ v ≤ ω_min ∧ u - v ≤ ω_min := by
  intro ω q u v ω_min
  have hiff : SatisfiesTriangleIneq (fun a b ↦ p (a, b)) ↔
      ∀ k : Fin 4, -u ≤ ω k ∧ v ≤ ω k ∧ u - v ≤ ω k :=
    satisfiesTriangleIneq_symEdge_fin4_iff_forall hp
  rw [hiff]; simp only [ω_min, le_inf'_iff, mem_univ, forall_true_left, forall_and]
/-- On $\mathcal{G}^4_S$, if any $\omega_j < 0$, then $p$ fails the triangle inequality. -/
theorem not_satisfiesTriangleIneq_of_cpiVertexWeight_lt_zero_fin4
    {p : EuclideanSpace ℝ (Fin 4 × Fin 4)} (hp : p ∈ symEdgeSubmodule (Fin 4))
    (hneg : ∃ j : Fin 4, cpiVertexWeight (fun a b ↦ p (a, b)) j < 0) :
    ¬SatisfiesTriangleIneq (fun a b ↦ p (a, b)) := fun htri ↦ by
  obtain ⟨j, hj⟩ := hneg
  obtain ⟨_, _, _⟩ := (satisfiesTriangleIneq_symEdge_fin4_iff_forall hp).mp htri j; linarith
/-- For $\min_k \omega_k = 0$ on $\mathcal{G}^4_S$, triangle inequality iff `cyclicPartS = 0`. -/
theorem satisfiesTriangleIneq_iff_eq_zero_of_min_eq_zero_fin4
    {p : EuclideanSpace ℝ (Fin 4 × Fin 4)} (hp : p ∈ symEdgeSubmodule (Fin 4))
    (hmin : Finset.univ.inf' Finset.univ_nonempty (cpiVertexWeight fun a b ↦ p (a, b)) = 0) :
    SatisfiesTriangleIneq (fun a b ↦ p (a, b)) ↔ cyclicPartS (Fin 4) p = 0 := by
  let q := cyclicPartS (Fin 4) p; let u := -q.1 (0, 2); let v := q.1 (0, 1)
  let m := univ.inf' univ_nonempty (cpiVertexWeight fun a b ↦ p (a, b))
  have h : SatisfiesTriangleIneq (fun a b ↦ p (a, b)) ↔ -u ≤ m ∧ v ≤ m ∧ u - v ≤ m :=
    satisfiesTriangleIneq_symEdge_fin4_iff hp
  dsimp only [m] at h; rw [hmin] at h; rw [h]; refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun hq0 ↦ ?_⟩
  · rw [eq_smul_fin4 (cyclicPartS (Fin 4) p)]
    simp [show -(cyclicPartS (Fin 4) p).1 (0, 2) = 0 by dsimp [u, q] at h1 h3; linarith,
      show (cyclicPartS (Fin 4) p).1 (0, 1) = 0 by dsimp [v, q] at h2 h3; linarith]
  · have hval : (q : EdgeSp (Fin 4)) = 0 := congrArg Subtype.val hq0; simp [u, v, hval]
private lemma isHam4 (a b c d : Fin 4) (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide)
    (hcd : c ≠ d := by decide) (hda : d ≠ a := by decide) (hac : a ≠ c := by decide)
    (hbd : b ≠ d := by decide) :
    (completeFourCycle a b c d hab hbc hcd hda).IsHamiltonianCycle := by
  have hlen := SimpleGraph.Walk.length_support (completeFourCycle a b c d hab hbc hcd hda)
  rw [support_completeFourCycle] at hlen; simp only [List.length_cons, List.length_nil] at hlen
  exact SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨isCycle_completeFourCycle a b c d hab hbc hcd hda hac hbd, by simp [Fintype.card_fin]; omega⟩
/-- Perimeter tour on $\mathcal{G}^4_S$ beats both diagonal tours iff $v, u - v < -u$. -/
theorem perimeter_shorter_than_diagonals_fin4_iff
    {p : EuclideanSpace ℝ (Fin 4 × Fin 4)} (hp : p ∈ symEdgeSubmodule (Fin 4)) :
    let q := (cyclicPartS (Fin 4) p : EuclideanSpace ℝ (Fin 4 × Fin 4))
    let u := -q (0, 2); let v := q (0, 1)
    let c₀ := completeFourCycle (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide)
    let c₁ := completeFourCycle (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide) (by decide)
    let c₂ := completeFourCycle (0 : Fin 4) 2 3 1 (by decide) (by decide) (by decide) (by decide)
    (walkLength (fun a b ↦ p (a, b)) c₀ < walkLength (fun a b ↦ p (a, b)) c₁ ∧ walkLength
      (fun a b ↦ p (a, b)) c₀ < walkLength (fun a b ↦ p (a, b)) c₂) ↔ v < -u ∧ u - v < -u := by
  intro q u v c₀ c₁ c₂; have hn : 3 ≤ Fintype.card (Fin 4) := by simp
  have hfa := fin4_apply (q := cyclicPartS (Fin 4) p) (u := u) (v := v) rfl rfl
  rw [walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS hn hp c₀ (isHam4 0 1 2 3),
    walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS hn hp c₁ (isHam4 0 2 1 3),
    walkLength_hamiltonian_eq_avgHamiltonianS_add_cyclicPartS hn hp c₂ (isHam4 0 2 3 1)]
  simp only [c₀, c₁, c₂, walkLength_completeFourCycle, hfa]
  constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> (simp at h1 h2 ⊢; linarith)
/-- Joint triangle-inequality and perimeter-optimality region on $\mathcal{G}^4_S$. -/
theorem triangleIneq_and_perimeter_shorter_fin4_iff
    {p : EuclideanSpace ℝ (Fin 4 × Fin 4)} (hp : p ∈ symEdgeSubmodule (Fin 4)) :
    let ω_min := Finset.univ.inf' Finset.univ_nonempty (cpiVertexWeight fun a b ↦ p (a, b))
    let q := (cyclicPartS (Fin 4) p : EuclideanSpace ℝ (Fin 4 × Fin 4))
    let u := -q (0, 2); let v := q (0, 1)
    let c₀ := completeFourCycle (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide)
    let c₁ := completeFourCycle (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide) (by decide)
    let c₂ := completeFourCycle (0 : Fin 4) 2 3 1 (by decide) (by decide) (by decide) (by decide)
    (SatisfiesTriangleIneq (fun a b ↦ p (a, b)) ∧ walkLength (fun a b ↦ p (a, b)) c₀ <
      walkLength (fun a b ↦ p (a, b)) c₁ ∧ walkLength (fun a b ↦ p (a, b)) c₀ <
      walkLength (fun a b ↦ p (a, b)) c₂) ↔ -ω_min ≤ u ∧ v < -u ∧ u - v < -u := by
  intro ω_min q u v c₀ c₁ c₂
  have htri : SatisfiesTriangleIneq _ ↔ _ := satisfiesTriangleIneq_symEdge_fin4_iff hp
  have hper : (_ ∧ _) ↔ _ := perimeter_shorter_than_diagonals_fin4_iff hp
  rw [htri, hper]; exact ⟨fun ⟨⟨h1, _, _⟩, h4, h5⟩ ↦ ⟨by linarith, h4, h5⟩,
    fun ⟨h1, h4, h5⟩ ↦ ⟨⟨by linarith, by linarith, by linarith⟩, h4, h5⟩⟩
end Papers.arxiv_2204_11987
