module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.MatroidExchanges
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walk Structure, Shortest-Path Existence, and Section 3.3 Weight Bounds

This module proves structural properties of walks and shortest least-edge paths in the weighted
exchange multi-graph `G_{w^ε, S}`, existence of shortest `sx`-walks and `st`-paths, distance
potential tightness, and the Section 3.3 augmentation weight bounds (`eq:abs_bound_1`,
`eq:abs_bound_2`, `main.tex:816-832`) for Ta-Wei Tu, *Subquadratic Weighted Matroid Intersection
Under Rank Oracles* (`arXiv:2212.00508`).

## Main definitions

* `walkVertex`: the `i`-th vertex along a directed walk `(v₀, es)`.

## Main results

* `exists_shortest_sx_walk`, `exists_shortest_st_path`: existence of shortest least-edge walks.
* `IsShortestSTPath.nodup`, `IsShortestSXWalk.nodup`: shortest walks are vertex-simple.
* `IsValidDistPotential.eq_walkWeight_take`, `IsValidDistPotential.edge_tight_of_shortestSTPath`:
  shortest-path tightness of valid distance potentials.
* `augment_weight_bound_e1`, `augment_weight_bound_e2` (`main.tex:816-832`): Section 3.3
  absolute-value bounds `|ŵ^ε_i(x)| ≤ |w^ε_j(v₁)| + 2 n W`.
-/

public section

namespace Papers.arxiv_2212_00508

section WalkStructure

variable {α β : Type*}

/-- The `i`-th vertex along a walk `(v₀, es)`, defined as `walkEnd v₀ (es.take i)`. -/
def walkVertex (v₀ : α) (es : List (ExchEdge α)) (i : ℕ) : α :=
  walkEnd v₀ (es.take i)

@[simp] theorem walkVertex_zero (v₀ : α) (es : List (ExchEdge α)) :
    walkVertex v₀ es 0 = v₀ := by
  simp [walkVertex]

theorem walkVertex_eq_end_of_le (v₀ : α) (es : List (ExchEdge α)) {i : ℕ} (hi : es.length ≤ i) :
    walkVertex v₀ es i = walkEnd v₀ es := by
  simp [walkVertex, List.take_of_length_le hi]

theorem walkVertex_succ (v₀ : α) (es : List (ExchEdge α)) {i : ℕ} (hi : i < es.length) :
    walkVertex v₀ es (i + 1) = (es[i]'hi).head := by
  induction es generalizing v₀ i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [walkVertex, walkEnd_cons]
    | succ i =>
      simp only [walkVertex, List.take_succ_cons, walkEnd_cons]
      exact ih e.head (Nat.lt_of_succ_lt_succ hi)

theorem walkVertices_getElem (v₀ : α) (es : List (ExchEdge α)) {i : ℕ}
    (hi : i < (walkVertices v₀ es).length) :
    (walkVertices v₀ es)[i]'hi = walkVertex v₀ es i := by
  cases i with
  | zero =>
    simp [walkVertices_eq]
  | succ i =>
    have hi' : i < es.length := by simp at hi; omega
    simp [walkVertices_eq, walkVertex_succ v₀ es hi']

theorem IsValidWalk.walkEnd_drop {v₀ : α} (es : List (ExchEdge α)) (i : ℕ) :
    walkEnd (walkVertex v₀ es i) (es.drop i) = walkEnd v₀ es := by
  rw [walkVertex, ← IsValidWalk.walkEnd_append (es.take i) (es.drop i), List.take_append_drop]

section DecidableWalks

variable [DecidableEq α]

theorem IsValidWalk.take {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) (i : ℕ) :
    IsValidWalk M₁ M₂ V S₁ S₂ v₀ (es.take i) := by
  induction es generalizing v₀ i with
  | nil => simpa using h
  | cons e es ih =>
    cases i with
    | zero => exact isValidWalk_nil_iff.mpr h.start_mem
    | succ i =>
      rw [isValidWalk_cons_iff] at h
      exact isValidWalk_cons_iff.mpr ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 i⟩

theorem IsValidWalk.drop {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) (i : ℕ) :
    IsValidWalk M₁ M₂ V S₁ S₂ (walkVertex v₀ es i) (es.drop i) := by
  induction es generalizing v₀ i with
  | nil => simpa [walkVertex] using h
  | cons e es ih =>
    cases i with
    | zero => simpa [walkVertex] using h
    | succ i =>
      rw [isValidWalk_cons_iff] at h
      simpa [walkVertex, walkEnd_cons] using ih h.2.2.2 i

theorem IsValidWalk.tail_eq_walkVertex {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es)
    {i : ℕ} (hi : i < es.length) :
    (es[i]'hi).tail = walkVertex v₀ es i := by
  induction es generalizing v₀ i with
  | nil => simp at hi
  | cons e es ih =>
    rw [isValidWalk_cons_iff] at h
    cases i with
    | zero => simpa using h.2.1
    | succ i =>
      simpa [walkVertex, walkEnd_cons] using ih h.2.2.2 (Nat.lt_of_succ_lt_succ hi)

theorem IsValidWalk.walkVertex_mem {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) (i : ℕ) :
    walkVertex v₀ es i ∈ V :=
  (h.take i).end_mem

/-- Deleting a cycle between indices `i < j` with `walkVertex v₀ es i = walkVertex v₀ es j`
preserves validity and endpoints. -/
theorem IsValidWalk.delete_cycle {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es)
    {i j : ℕ} (heq : walkVertex v₀ es i = walkVertex v₀ es j) :
    IsValidWalk M₁ M₂ V S₁ S₂ v₀ (es.take i ++ es.drop j) ∧
      walkEnd v₀ (es.take i ++ es.drop j) = walkEnd v₀ es := by
  have h1 := h.take i
  have h2 := h.drop j
  rw [← heq] at h2
  refine ⟨h1.append h2, ?_⟩
  rw [IsValidWalk.walkEnd_append, ← walkVertex, heq, IsValidWalk.walkEnd_drop]

/-- Deleting a cycle does not increase walk weight when all edge weights are nonnegative. -/
theorem walkWeight_delete_cycle_le
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es)
    {i j : ℕ} (hij : i ≤ j) :
    walkWeight w₁ w₂ (es.take i ++ es.drop j) ≤ walkWeight w₁ w₂ es := by
  have hsplit : es = es.take i ++ ((es.drop i).take (j - i) ++ es.drop j) := by
    have h1 : (es.drop i).drop (j - i) = es.drop j := by
      rw [List.drop_drop, show i + (j - i) = j by omega]
    rw [← h1, List.take_append_drop, List.take_append_drop]
  have hmid_valid : IsValidWalk M₁ M₂ V S₁ S₂ (walkVertex v₀ es i) ((es.drop i).take (j - i)) :=
    (h.drop i).take (j - i)
  have hmid_nonneg : 0 ≤ walkWeight w₁ w₂ ((es.drop i).take (j - i)) :=
    hmid_valid.walkWeight_nonneg hS₁ hS₂
  conv_rhs => rw [hsplit]
  simp only [walkWeight_append]
  have hle : walkWeight w₁ w₂ (es.take i) + (0 + walkWeight w₁ w₂ (es.drop j)) ≤
      walkWeight w₁ w₂ (es.take i) +
        (walkWeight w₁ w₂ ((es.drop i).take (j - i)) + walkWeight w₁ w₂ (es.drop j)) :=
    add_le_add le_rfl (add_le_add hmid_nonneg le_rfl)
  simpa using hle

/-- Every valid walk can be shortened to a vertex-simple valid walk with the same endpoints,
no greater edge count, and no greater weight. -/
theorem IsValidWalk.exists_simple
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) :
    ∃ es' : List (ExchEdge α),
      IsValidWalk M₁ M₂ V S₁ S₂ v₀ es' ∧
      walkEnd v₀ es' = walkEnd v₀ es ∧
      (walkVertices v₀ es').Nodup ∧
      walkWeight w₁ w₂ es' ≤ walkWeight w₁ w₂ es ∧
      es'.length ≤ es.length := by
  suffices ∀ n (es : List (ExchEdge α)), es.length ≤ n →
      IsValidWalk M₁ M₂ V S₁ S₂ v₀ es →
      ∃ es', IsValidWalk M₁ M₂ V S₁ S₂ v₀ es' ∧
        walkEnd v₀ es' = walkEnd v₀ es ∧
        (walkVertices v₀ es').Nodup ∧
        walkWeight w₁ w₂ es' ≤ walkWeight w₁ w₂ es ∧
        es'.length ≤ es.length from
    this es.length es le_rfl h
  intro n
  induction n with
  | zero =>
    intro es hlen hvalid
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hes
    exact ⟨[], hvalid, rfl, by simp [walkVertices_nil], le_rfl, le_rfl⟩
  | succ n ih =>
    intro es hlen hvalid
    by_cases hnd : (walkVertices v₀ es).Nodup
    · exact ⟨es, hvalid, rfl, hnd, le_rfl, le_rfl⟩
    · rw [List.nodup_iff_injective_getElem, Function.Injective] at hnd
      push Not at hnd
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
      have hij_ne : i ≠ j := fun h ↦ hne (Fin.ext h)
      have hswap : ∃ a b, a < b ∧ b ≤ es.length ∧ walkVertex v₀ es a = walkVertex v₀ es b := by
        rw [walkVertices_getElem, walkVertices_getElem] at heq
        simp only [length_walkVertices] at hi hj
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact ⟨i, j, hlt, by omega, heq⟩
        · exact ⟨j, i, hgt, by omega, heq.symm⟩
      obtain ⟨a, b, hab, hb, hveq⟩ := hswap
      obtain ⟨hvalid', hend'⟩ := hvalid.delete_cycle hveq
      have hlen' : (es.take a ++ es.drop b).length < es.length := by
        rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        omega
      have hw' : walkWeight w₁ w₂ (es.take a ++ es.drop b) ≤ walkWeight w₁ w₂ es :=
        walkWeight_delete_cycle_le hS₁ hS₂ hvalid hab.le
      obtain ⟨es', hv', he', hnd', hwe', hl'⟩ := ih (es.take a ++ es.drop b) (by omega) hvalid'
      exact ⟨es', hv', he'.trans hend', hnd', hwe'.trans hw', hl'.trans hlen'.le⟩

/-- Any vertex-simple valid walk in `V` has length strictly less than `V.card` (hence at most
`V.card`). -/
theorem IsValidWalk.length_lt_card_of_nodup {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)}
    (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) (hnd : (walkVertices v₀ es).Nodup) :
    es.length < V.card := by
  have hsub : (walkVertices v₀ es).toFinset ⊆ V := by
    intro z hz
    rw [List.mem_toFinset] at hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [walkVertices_getElem]
    exact h.walkVertex_mem i
  have hcard : (walkVertices v₀ es).length ≤ V.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  rw [length_walkVertices] at hcard
  omega

/-- Finite list of all valid walks of length `≤ k` over `V`. -/
private noncomputable def boundedWalks (V : Finset α) : ℕ → Finset (α × List (ExchEdge α))
  | 0 => V.image fun v ↦ (v, [])
  | k + 1 =>
    let prev := boundedWalks V k
    let edges : Finset (ExchEdge α) :=
      (V ×ˢ V).biUnion fun p ↦ {⟨p.1, p.2, .e1⟩, ⟨p.1, p.2, .e2⟩}
    prev ∪ (edges ×ˢ prev).image fun ⟨e, _, es⟩ ↦ (e.tail, e :: es)

private theorem mem_boundedWalks_of_valid {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} :
    ∀ k {v₀ : α} {es : List (ExchEdge α)},
      IsValidWalk M₁ M₂ V S₁ S₂ v₀ es → es.length ≤ k → (v₀, es) ∈ boundedWalks V k := by
  intro k
  induction k with
  | zero =>
    intro v₀ es hv hlen
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hes
    exact Finset.mem_image.mpr ⟨v₀, hv.start_mem, rfl⟩
  | succ k ih =>
    intro v₀ es hv hlen
    cases es with
    | nil =>
      exact Finset.mem_union_left _ (ih hv (by simp))
    | cons e es =>
      rw [isValidWalk_cons_iff] at hv
      have hprev : (e.head, es) ∈ boundedWalks V k := ih hv.2.2.2 (by simpa using hlen)
      have he_mem : e ∈ (V ×ˢ V).biUnion fun p ↦
          ({⟨p.1, p.2, .e1⟩, ⟨p.1, p.2, .e2⟩} : Finset (ExchEdge α)) := by
        refine Finset.mem_biUnion.mpr ⟨(e.tail, e.head), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact hv.2.1 ▸ hv.1
        · exact hv.2.2.2.start_mem
        · cases e with
          | mk u v kind =>
            cases kind <;> simp
      refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(e, e.head, es), Finset.mem_product.mpr ⟨he_mem, hprev⟩, ?_⟩)
      simp [hv.2.1]

/-- Existence of a shortest least-edge `sx`-walk whenever `x` is reachable from `s`. -/
theorem exists_shortest_sx_walk
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {x : α} (hreach : ∃ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es) :
    ∃ v₀ es, IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es := by
  classical
  let C : Finset (α × List (ExchEdge α)) :=
    (boundedWalks V V.card).filter fun p ↦ IsSXWalk M₁ M₂ V S₁ S₂ x p.1 p.2
  have hCne : C.Nonempty := by
    obtain ⟨v₀, es, hwx⟩ := hreach
    obtain ⟨hv₀, hvalid, hend⟩ := isSXWalk_iff.mp hwx
    obtain ⟨es', hv', he', hnd', -, -⟩ := hvalid.exists_simple hS₁ hS₂
    have hlen : es'.length ≤ V.card := (hv'.length_lt_card_of_nodup hnd').le
    refine ⟨(v₀, es'), Finset.mem_filter.mpr ⟨mem_boundedWalks_of_valid V.card hv' hlen,
      isSXWalk_iff.mpr ⟨hv₀, hv', he'.trans hend⟩⟩⟩
  obtain ⟨⟨v₀, es⟩, hmem, hmin⟩ :=
    Finset.exists_min_image C (fun p ↦ walkLexKey w₁ w₂ p.2) hCne
  refine ⟨v₀, es, isShortestSXWalk_iff.mpr ⟨(Finset.mem_filter.mp hmem).2, fun u₀ es' hwx' ↦ ?_⟩⟩
  obtain ⟨hu₀, hvalid', hend'⟩ := isSXWalk_iff.mp hwx'
  obtain ⟨es'', hv'', he'', hnd'', hw'', hl''⟩ := hvalid'.exists_simple hS₁ hS₂
  have hmem'' : (u₀, es'') ∈ C :=
    Finset.mem_filter.mpr ⟨mem_boundedWalks_of_valid V.card hv''
      (hv''.length_lt_card_of_nodup hnd'').le, isSXWalk_iff.mpr ⟨hu₀, hv'', he''.trans hend'⟩⟩
  have h1 : walkLexKey w₁ w₂ es ≤ walkLexKey w₁ w₂ es'' := hmin (u₀, es'') hmem''
  have h2 : walkLexKey w₁ w₂ es'' ≤ walkLexKey w₁ w₂ es' := by
    rw [walkLexKey_eq, walkLexKey_eq]
    rcases lt_or_eq_of_le hw'' with hlt | heq
    · exact le_of_lt (Prod.Lex.left _ _ hlt)
    · rw [heq]
      rcases lt_or_eq_of_le hl'' with hlt | heq'
      · exact le_of_lt (Prod.Lex.right _ hlt)
      · rw [heq']
  exact h1.trans h2

/-- Existence of a shortest least-edge `st`-path whenever any `st`-path exists. -/
theorem exists_shortest_st_path
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hreach : ∃ v₀ es, IsSTPath M₁ M₂ V S₁ S₂ v₀ es) :
    ∃ v₀ es, IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es := by
  classical
  let C : Finset (α × List (ExchEdge α)) :=
    (boundedWalks V V.card).filter fun p ↦ IsSTPath M₁ M₂ V S₁ S₂ p.1 p.2
  have hCne : C.Nonempty := by
    obtain ⟨v₀, es, hst⟩ := hreach
    obtain ⟨hv₀, hvalid, hend⟩ := isSTPath_iff.mp hst
    obtain ⟨es', hv', he', hnd', -, -⟩ := hvalid.exists_simple hS₁ hS₂
    have hlen : es'.length ≤ V.card := (hv'.length_lt_card_of_nodup hnd').le
    refine ⟨(v₀, es'), Finset.mem_filter.mpr ⟨mem_boundedWalks_of_valid V.card hv' hlen,
      isSTPath_iff.mpr ⟨hv₀, hv', he'.symm ▸ hend⟩⟩⟩
  obtain ⟨⟨v₀, es⟩, hmem, hmin⟩ :=
    Finset.exists_min_image C (fun p ↦ walkLexKey w₁ w₂ p.2) hCne
  refine ⟨v₀, es, isShortestSTPath_iff.mpr ⟨(Finset.mem_filter.mp hmem).2, fun u₀ es' hst' ↦ ?_⟩⟩
  obtain ⟨hu₀, hvalid', hend'⟩ := isSTPath_iff.mp hst'
  obtain ⟨es'', hv'', he'', hnd'', hw'', hl''⟩ := hvalid'.exists_simple hS₁ hS₂
  have hmem'' : (u₀, es'') ∈ C :=
    Finset.mem_filter.mpr ⟨mem_boundedWalks_of_valid V.card hv''
      (hv''.length_lt_card_of_nodup hnd'').le, isSTPath_iff.mpr ⟨hu₀, hv'', he''.symm ▸ hend'⟩⟩
  have h1 : walkLexKey w₁ w₂ es ≤ walkLexKey w₁ w₂ es'' := hmin (u₀, es'') hmem''
  have h2 : walkLexKey w₁ w₂ es'' ≤ walkLexKey w₁ w₂ es' := by
    rw [walkLexKey_eq, walkLexKey_eq]
    rcases lt_or_eq_of_le hw'' with hlt | heq
    · exact le_of_lt (Prod.Lex.left _ _ hlt)
    · rw [heq]
      rcases lt_or_eq_of_le hl'' with hlt | heq'
      · exact le_of_lt (Prod.Lex.right _ hlt)
      · rw [heq']
  exact h1.trans h2

/-- A shortest least-edge `st`-path is vertex-simple. -/
theorem IsShortestSTPath.nodup
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    (walkVertices v₀ es).Nodup := by
  obtain ⟨hst, hmin⟩ := isShortestSTPath_iff.mp hshort
  obtain ⟨hv₀, hvalid, hend⟩ := isSTPath_iff.mp hst
  by_contra hnd
  rw [List.nodup_iff_injective_getElem, Function.Injective] at hnd
  push Not at hnd
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
  have hij_ne : i ≠ j := fun h ↦ hne (Fin.ext h)
  rw [walkVertices_getElem, walkVertices_getElem] at heq
  simp only [length_walkVertices] at hi hj
  have hswap : ∃ a b, a < b ∧ b ≤ es.length ∧ walkVertex v₀ es a = walkVertex v₀ es b := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i, j, hlt, by omega, heq⟩
    · exact ⟨j, i, hgt, by omega, heq.symm⟩
  obtain ⟨a, b, hab, hb, hveq⟩ := hswap
  obtain ⟨hvalid', hend'⟩ := hvalid.delete_cycle hveq
  have hst' : IsSTPath M₁ M₂ V S₁ S₂ v₀ (es.take a ++ es.drop b) :=
    isSTPath_iff.mpr ⟨hv₀, hvalid', hend'.symm ▸ hend⟩
  have hle := hmin v₀ (es.take a ++ es.drop b) hst'
  have hw' := walkWeight_delete_cycle_le hS₁ hS₂ hvalid hab.le
  have hlen' : (es.take a ++ es.drop b).length < es.length := by
    rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    omega
  have hlt_key : walkLexKey w₁ w₂ (es.take a ++ es.drop b) < walkLexKey w₁ w₂ es := by
    rw [walkLexKey_eq, walkLexKey_eq]
    rcases lt_or_eq_of_le hw' with hlt | heq'
    · exact Prod.Lex.left _ _ hlt
    · rw [heq']
      exact Prod.Lex.right _ hlen'
  exact not_lt_of_ge hle hlt_key

/-- A shortest least-edge `sx`-walk is vertex-simple. -/
theorem IsShortestSXWalk.nodup
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {x v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es) :
    (walkVertices v₀ es).Nodup := by
  obtain ⟨hwx, hmin⟩ := isShortestSXWalk_iff.mp hshort
  obtain ⟨hv₀, hvalid, hend⟩ := isSXWalk_iff.mp hwx
  by_contra hnd
  rw [List.nodup_iff_injective_getElem, Function.Injective] at hnd
  push Not at hnd
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnd
  have hij_ne : i ≠ j := fun h ↦ hne (Fin.ext h)
  rw [walkVertices_getElem, walkVertices_getElem] at heq
  simp only [length_walkVertices] at hi hj
  have hswap : ∃ a b, a < b ∧ b ≤ es.length ∧ walkVertex v₀ es a = walkVertex v₀ es b := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i, j, hlt, by omega, heq⟩
    · exact ⟨j, i, hgt, by omega, heq.symm⟩
  obtain ⟨a, b, hab, hb, hveq⟩ := hswap
  obtain ⟨hvalid', hend'⟩ := hvalid.delete_cycle hveq
  have hwx' : IsSXWalk M₁ M₂ V S₁ S₂ x v₀ (es.take a ++ es.drop b) :=
    isSXWalk_iff.mpr ⟨hv₀, hvalid', hend'.trans hend⟩
  have hle := hmin v₀ (es.take a ++ es.drop b) hwx'
  have hw' := walkWeight_delete_cycle_le hS₁ hS₂ hvalid hab.le
  have hlen' : (es.take a ++ es.drop b).length < es.length := by
    rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    omega
  have hlt_key : walkLexKey w₁ w₂ (es.take a ++ es.drop b) < walkLexKey w₁ w₂ es := by
    rw [walkLexKey_eq, walkLexKey_eq]
    rcases lt_or_eq_of_le hw' with hlt | heq'
    · exact Prod.Lex.left _ _ hlt
    · rw [heq']
      exact Prod.Lex.right _ hlen'
  exact not_lt_of_ge hle hlt_key

/-- A shortest least-edge `st`-path has at least one edge (since `S₁ \ S₂` and `S₂ \ S₁` are
disjoint) and every internal vertex lies in `(S₁ ∩ S₂) ∪ (V \ (S₁ ∪ S₂))`. -/
theorem IsShortestSTPath.internal_mem_inter_or_compl
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    1 ≤ es.length ∧
      ∀ i, 0 < i → i < es.length →
        (walkVertex v₀ es i ∈ S₁ ∧ walkVertex v₀ es i ∈ S₂) ∨
          (walkVertex v₀ es i ∉ S₁ ∧ walkVertex v₀ es i ∉ S₂) := by
  obtain ⟨hst, hmin⟩ := isShortestSTPath_iff.mp hshort
  obtain ⟨hv₀, hvalid, hend⟩ := isSTPath_iff.mp hst
  refine ⟨?_, ?_⟩
  · by_contra h0
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hes
    rw [walkEnd_nil] at hend
    exact (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_sdiff.mp hend).1
  · intro i hi0 hilt
    set v := walkVertex v₀ es i
    by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂
    · exact .inl ⟨hv1, hv2⟩
    · exfalso
      have hst' : IsSTPath M₁ M₂ V S₁ S₂ v (es.drop i) :=
        isSTPath_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv1, hv2⟩, hvalid.drop i,
          by rw [IsValidWalk.walkEnd_drop]; exact hend⟩
      have hle := hmin v (es.drop i) hst'
      have htake_nn : 0 ≤ walkWeight w₁ w₂ (es.take i) := (hvalid.take i).walkWeight_nonneg hS₁ hS₂
      have hw_le : walkWeight w₁ w₂ (es.drop i) ≤ walkWeight w₁ w₂ es := by
        conv_rhs => rw [← List.take_append_drop i es, walkWeight_append]
        exact le_add_of_nonneg_left htake_nn
      have hlen_lt : (es.drop i).length < es.length := by rw [List.length_drop]; omega
      have hlt_key : walkLexKey w₁ w₂ (es.drop i) < walkLexKey w₁ w₂ es := by
        rw [walkLexKey_eq, walkLexKey_eq]
        rcases lt_or_eq_of_le hw_le with hlt | heq
        · exact Prod.Lex.left _ _ hlt
        · rw [heq]; exact Prod.Lex.right _ hlen_lt
      exact not_lt_of_ge hle hlt_key
    · exfalso
      have hst' : IsSTPath M₁ M₂ V S₁ S₂ v₀ (es.take i) :=
        isSTPath_iff.mpr ⟨hv₀, hvalid.take i, Finset.mem_sdiff.mpr ⟨hv2, hv1⟩⟩
      have hle := hmin v₀ (es.take i) hst'
      have hdrop_nn : 0 ≤ walkWeight w₁ w₂ (es.drop i) := (hvalid.drop i).walkWeight_nonneg hS₁ hS₂
      have hw_le : walkWeight w₁ w₂ (es.take i) ≤ walkWeight w₁ w₂ es := by
        conv_rhs => rw [← List.take_append_drop i es, walkWeight_append]
        exact le_add_of_nonneg_right hdrop_nn
      have hlen_lt : (es.take i).length < es.length := by rw [List.length_take]; omega
      have hlt_key : walkLexKey w₁ w₂ (es.take i) < walkLexKey w₁ w₂ es := by
        rw [walkLexKey_eq, walkLexKey_eq]
        rcases lt_or_eq_of_le hw_le with hlt | heq
        · exact Prod.Lex.left _ _ hlt
        · rw [heq]; exact Prod.Lex.right _ hlen_lt
      exact not_lt_of_ge hle hlt_key
    · exact .inr ⟨hv1, hv2⟩

/-- Helper: edge kind `.e1` unpacks membership and independence in `M₁`. -/
theorem edge_e1_mem {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {e : ExchEdge α}
    (he : IsExchEdge M₁ M₂ V S₁ S₂ e) (hk : e.kind = .e1) :
    e.tail ∈ S₁ ∧ e.head ∈ V \ S₁ ∧
      M₁.Indep ((insert e.head (S₁.erase e.tail) : Finset α) : Set α) := by
  cases e with
  | mk u v k =>
    cases hk
    exact isExchEdge_e1_iff.mp he

/-- Helper: edge kind `.e2` unpacks membership and independence in `M₂`. -/
theorem edge_e2_mem {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {e : ExchEdge α}
    (he : IsExchEdge M₁ M₂ V S₁ S₂ e) (hk : e.kind = .e2) :
    e.tail ∈ V \ S₂ ∧ e.head ∈ S₂ ∧
      M₂.Indep ((insert e.tail (S₂.erase e.head) : Finset α) : Set α) := by
  cases e with
  | mk u v k =>
    cases hk
    exact isExchEdge_e2_iff.mp he

/-- Every vertex in `S₂ \ S₁` has no outgoing edges in `E₁ ∪ E₂`, so every internal vertex of a
shortest least-edge `sx`-walk also lies in `(S₁ ∩ S₂) ∪ (V \ (S₁ ∪ S₂))`. -/
theorem IsShortestSXWalk.internal_mem_inter_or_compl
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {x v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es)
    {i : ℕ} (hi0 : 0 < i) (hilt : i < es.length) :
    (walkVertex v₀ es i ∈ S₁ ∧ walkVertex v₀ es i ∈ S₂) ∨
      (walkVertex v₀ es i ∉ S₁ ∧ walkVertex v₀ es i ∉ S₂) := by
  obtain ⟨hwx, hmin⟩ := isShortestSXWalk_iff.mp hshort
  obtain ⟨hv₀, hvalid, hend⟩ := isSXWalk_iff.mp hwx
  set v := walkVertex v₀ es i
  by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂
  · exact .inl ⟨hv1, hv2⟩
  · exfalso
    have hwx' : IsSXWalk M₁ M₂ V S₁ S₂ x v (es.drop i) :=
      isSXWalk_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv1, hv2⟩, hvalid.drop i,
        by rw [IsValidWalk.walkEnd_drop]; exact hend⟩
    have hle := hmin v (es.drop i) hwx'
    have htake_nn : 0 ≤ walkWeight w₁ w₂ (es.take i) := (hvalid.take i).walkWeight_nonneg hS₁ hS₂
    have hw_le : walkWeight w₁ w₂ (es.drop i) ≤ walkWeight w₁ w₂ es := by
      conv_rhs => rw [← List.take_append_drop i es, walkWeight_append]
      exact le_add_of_nonneg_left htake_nn
    have hlen_lt : (es.drop i).length < es.length := by rw [List.length_drop]; omega
    have hlt_key : walkLexKey w₁ w₂ (es.drop i) < walkLexKey w₁ w₂ es := by
      rw [walkLexKey_eq, walkLexKey_eq]
      rcases lt_or_eq_of_le hw_le with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · rw [heq]; exact Prod.Lex.right _ hlen_lt
    exact not_lt_of_ge hle hlt_key
  · exfalso
    have hedge := hvalid.all_edges (es[i]'hilt) (List.getElem_mem hilt)
    have htail : (es[i]'hilt).tail = v := hvalid.tail_eq_walkVertex hilt
    cases hk : (es[i]'hilt).kind with
    | e1 => exact hv1 (htail ▸ (edge_e1_mem hedge hk).1)
    | e2 => exact (Finset.mem_sdiff.mp (edge_e2_mem hedge hk).1).2 (htail.symm ▸ hv2)
  · exact .inr ⟨hv1, hv2⟩

/-- Consecutive edges along any valid walk in `G_{w^ε, S}` strictly alternate between `.e1` and
`.e2`. -/
theorem consecutive_edges_alternate {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (hvalid : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es)
    {i : ℕ} (hi : i + 1 < es.length) :
    (es[i]'(by omega)).kind ≠ (es[i + 1]'hi).kind := by
  have he1 := hvalid.all_edges (es[i]'(by omega)) (List.getElem_mem _)
  have he2 := hvalid.all_edges (es[i + 1]'hi) (List.getElem_mem _)
  have hhead : (es[i]'(by omega)).head = walkVertex v₀ es (i + 1) :=
    (walkVertex_succ v₀ es (by omega)).symm
  have htail : (es[i + 1]'hi).tail = walkVertex v₀ es (i + 1) :=
    hvalid.tail_eq_walkVertex hi
  intro hsame
  cases hk : (es[i]'(by omega)).kind with
  | e1 =>
    have hm1 := (edge_e1_mem he1 hk).2.1
    have hm2 := (edge_e1_mem he2 (hsame.symm.trans hk)).1
    exact (Finset.mem_sdiff.mp hm1).2 (hhead.symm ▸ htail ▸ hm2)
  | e2 =>
    have hm1 := (edge_e2_mem he1 hk).2.1
    have hm2 := (edge_e2_mem he2 (hsame.symm.trans hk)).1
    exact (Finset.mem_sdiff.mp hm2).2 (htail.symm ▸ hhead ▸ hm1)

/-- Tightness of a valid distance potential along a shortest `st`-path:
`d (walkVertex v₀ es i) = walkWeight w₁ w₂ (es.take i)` for all `i ≤ es.length`. -/
theorem IsValidDistPotential.eq_walkWeight_take
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) (i : ℕ) :
    d (walkVertex v₀ es i) = walkWeight w₁ w₂ (es.take i) := by
  obtain ⟨hd0, hdtri, -, hdreach⟩ := isValidDistPotential_iff.mp hd
  obtain ⟨hst, hmin⟩ := isShortestSTPath_iff.mp hshort
  obtain ⟨hv₀, hvalid, hend⟩ := isSTPath_iff.mp hst
  have htri : ∀ (u₀ : α) (qs : List (ExchEdge α)),
      IsValidWalk M₁ M₂ V S₁ S₂ u₀ qs → d (walkEnd u₀ qs) ≤ d u₀ + walkWeight w₁ w₂ qs := by
    intro u₀ qs
    induction qs generalizing u₀ with
    | nil => intro _; simp
    | cons e qs ih =>
      intro hq
      rw [isValidWalk_cons_iff] at hq
      have h1 : d e.head ≤ d u₀ + exchEdgeWeight w₁ w₂ e := by
        have := hdtri e hq.2.2.1
        rwa [hq.2.1] at this
      have h2 := ih e.head hq.2.2.2
      rw [walkEnd_cons, walkWeight_cons, ← add_assoc]
      exact h2.trans (add_le_add h1 le_rfl)
  have hle_take : d (walkVertex v₀ es i) ≤ walkWeight w₁ w₂ (es.take i) := by
    have := htri v₀ (es.take i) (hvalid.take i)
    rw [hd0 v₀ hv₀, zero_add] at this
    exact this
  have hle_drop : d (walkEnd v₀ es) ≤ d (walkVertex v₀ es i) + walkWeight w₁ w₂ (es.drop i) := by
    have := htri (walkVertex v₀ es i) (es.drop i) (hvalid.drop i)
    rwa [IsValidWalk.walkEnd_drop] at this
  have hend_ge : walkWeight w₁ w₂ es ≤ d (walkEnd v₀ es) := by
    obtain ⟨u₀, qs, hqs_short, hqs_w⟩ := hdreach (walkEnd v₀ es) hvalid.end_mem
      ⟨v₀, es, isSXWalk_iff.mpr ⟨hv₀, hvalid, rfl⟩⟩
    obtain ⟨hu₀, hqvalid, hqend⟩ := isSXWalk_iff.mp (isShortestSXWalk_iff.mp hqs_short).1
    have hst_q : IsSTPath M₁ M₂ V S₁ S₂ u₀ qs :=
      isSTPath_iff.mpr ⟨hu₀, hqvalid, hqend.symm ▸ hend⟩
    have hkey := hmin u₀ qs hst_q
    rw [walkLexKey_eq, walkLexKey_eq] at hkey
    have hw_le : walkWeight w₁ w₂ es ≤ walkWeight w₁ w₂ qs :=
      (Prod.Lex.le_iff.mp hkey).elim (fun h ↦ h.le) (fun ⟨h, _⟩ ↦ h.le)
    exact hqs_w ▸ hw_le
  have hsum : walkWeight w₁ w₂ (es.take i) + walkWeight w₁ w₂ (es.drop i) =
      walkWeight w₁ w₂ es := by
    rw [← walkWeight_append, List.take_append_drop]
  refine le_antisymm hle_take ?_
  have hcomb : walkWeight w₁ w₂ (es.take i) + walkWeight w₁ w₂ (es.drop i) ≤
      d (walkVertex v₀ es i) + walkWeight w₁ w₂ (es.drop i) :=
    hsum.le.trans (hend_ge.trans hle_drop)
  exact le_of_add_le_add_right hcomb

/-- Every edge on a shortest `st`-path is tight with respect to any valid distance potential `d`. -/
theorem IsValidDistPotential.edge_tight_of_shortestSTPath
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es)
    {i : ℕ} (hi : i < es.length) :
    d (es[i]'hi).tail + exchEdgeWeight w₁ w₂ (es[i]'hi) = d (es[i]'hi).head := by
  have hvalid := (isSTPath_iff.mp (isShortestSTPath_iff.mp hshort).1).2.1
  have h1 := hd.eq_walkWeight_take hshort i
  have h2 := hd.eq_walkWeight_take hshort (i + 1)
  rw [hvalid.tail_eq_walkVertex hi, ← walkVertex_succ v₀ es hi, h1, h2,
    List.take_succ_eq_append_getElem hi, walkWeight_append, walkWeight_cons, walkWeight_nil,
    add_zero]

end DecidableWalks

end WalkStructure

/-! ### Section 3.3: Bounding the Numbers (`main.tex:800-833`, Eqs. (1) and (2)) -/

section BoundingNumbers

variable {α β : Type*} [DecidableEq α]

/-- Exact telescoping bound along any nonempty alternating valid walk `(v₀, es)`:
the sum of edge weights differs from `startTerm + endTerm` by at most `(es.length - 1) * B`,
where `|w₁ v + w₂ v| ≤ B` for every `v ∈ V`. -/
private theorem alternating_walk_telescope
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β} {B : β}
    (hsumB : ∀ v ∈ V, |w₁ v + w₂ v| ≤ B) :
    ∀ (es : List (ExchEdge α)) (hne : es ≠ []) (v₀ : α),
      IsValidWalk M₁ M₂ V S₁ S₂ v₀ es →
      (∀ i (hi : i + 1 < es.length), (es[i]'(by omega)).kind ≠ (es[i + 1]'hi).kind) →
      let startTerm : β := match (es.head hne).kind with | .e1 => w₁ v₀ | .e2 => -w₂ v₀
      let endTerm : β := match (es.getLast hne).kind with
        | .e1 => -w₁ (walkEnd v₀ es)
        | .e2 => w₂ (walkEnd v₀ es)
      |walkWeight w₁ w₂ es - (startTerm + endTerm)| ≤ ((es.length - 1 : ℕ) : β) * B := by
  intro es
  induction es with
  | nil => intro h; exact (h rfl).elim
  | cons e rest ih =>
    intro hne v₀ hvalid halt
    rw [isValidWalk_cons_iff] at hvalid
    cases rest with
    | nil =>
      dsimp only
      have hw : walkWeight w₁ w₂ [e] = exchEdgeWeight w₁ w₂ e := by simp
      have hend : walkEnd v₀ [e] = e.head := by simp [walkEnd_cons]
      rw [hw, hend, List.length_singleton, Nat.sub_self, Nat.cast_zero, zero_mul,
        List.head_cons, List.getLast_singleton]
      cases e with
      | mk u v k =>
        dsimp only at hvalid ⊢
        rw [hvalid.2.1]
        cases k <;> simp [sub_eq_add_neg, add_comm]
    | cons e' rest' =>
      have hne' : e' :: rest' ≠ [] := List.cons_ne_nil e' rest'
      have halt' : ∀ i (hi : i + 1 < (e' :: rest').length),
          ((e' :: rest')[i]'(by omega)).kind ≠ ((e' :: rest')[i + 1]'hi).kind := fun i hi ↦
        halt (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hih := ih hne' e.head hvalid.2.2.2 halt'
      have hdiff_k : e.kind ≠ e'.kind := by
        simpa using halt 0 (by simp)
      have hheadB : |w₁ e.head + w₂ e.head| ≤ B := hsumB e.head hvalid.2.2.2.start_mem
      have hlen_cast : (((e :: e' :: rest').length - 1 : ℕ) : β) =
          (((e' :: rest').length - 1 : ℕ) : β) + 1 := by
        simp [Nat.cast_add]
      have hlast : (e :: e' :: rest').getLast hne = (e' :: rest').getLast hne' :=
        List.getLast_cons hne'
      have hend : walkEnd v₀ (e :: e' :: rest') = walkEnd e.head (e' :: rest') :=
        walkEnd_cons v₀ e (e' :: rest')
      dsimp only at hih ⊢
      rw [walkWeight_cons, hend, hlast, hlen_cast, add_mul, one_mul]
      cases hk : e.kind with
      | e1 =>
        have hk' : e'.kind = .e2 := by
          cases hke' : e'.kind
          · exact absurd (hk.trans hke'.symm) hdiff_k
          · rfl
        have hwe : exchEdgeWeight w₁ w₂ e = w₁ v₀ - w₁ e.head := by
          cases e; simp_all
        simp only [List.head_cons, hk, hk'] at hih ⊢
        rw [hwe]
        set E := match ((e' :: rest').getLast hne').kind with
          | .e1 => -w₁ (walkEnd e.head (e' :: rest'))
          | .e2 => w₂ (walkEnd e.head (e' :: rest'))
        have hrewrite : w₁ v₀ - w₁ e.head + walkWeight w₁ w₂ (e' :: rest') - (w₁ v₀ + E) =
            (walkWeight w₁ w₂ (e' :: rest') - (-w₂ e.head + E)) - (w₁ e.head + w₂ e.head) := by
          ring
        rw [hrewrite]
        calc |(walkWeight w₁ w₂ (e' :: rest') - (-w₂ e.head + E)) - (w₁ e.head + w₂ e.head)|
            ≤ |walkWeight w₁ w₂ (e' :: rest') - (-w₂ e.head + E)| + |w₁ e.head + w₂ e.head| :=
              abs_sub _ _
          _ ≤ (((e' :: rest').length - 1 : ℕ) : β) * B + B := add_le_add hih hheadB
      | e2 =>
        have hk' : e'.kind = .e1 := by
          cases hke' : e'.kind
          · rfl
          · exact absurd (hk.trans hke'.symm) hdiff_k
        have hwe : exchEdgeWeight w₁ w₂ e = w₂ e.head - w₂ v₀ := by
          cases e; simp_all
        simp only [List.head_cons, hk, hk'] at hih ⊢
        rw [hwe]
        set E := match ((e' :: rest').getLast hne').kind with
          | .e1 => -w₁ (walkEnd e.head (e' :: rest'))
          | .e2 => w₂ (walkEnd e.head (e' :: rest'))
        have hrewrite : w₂ e.head - w₂ v₀ + walkWeight w₁ w₂ (e' :: rest') - (-w₂ v₀ + E) =
            (walkWeight w₁ w₂ (e' :: rest') - (w₁ e.head + E)) + (w₁ e.head + w₂ e.head) := by
          ring
        rw [hrewrite]
        calc |(walkWeight w₁ w₂ (e' :: rest') - (w₁ e.head + E)) + (w₁ e.head + w₂ e.head)|
            ≤ |walkWeight w₁ w₂ (e' :: rest') - (w₁ e.head + E)| + |w₁ e.head + w₂ e.head| :=
              abs_add_le _ _
          _ ≤ (((e' :: rest').length - 1 : ℕ) : β) * B + B := add_le_add hih hheadB

/-- **Section 3.3, Equation (1) (`eq:abs_bound_1`, `main.tex:816-827`)**: along a shortest
least-edge `sx`-path `P_x = (s, v₁, ..., v_k = x)` in `G_{w^ε, S}` whose first edge in `V` lies
in `E₁` (or with `k = 1`, i.e., `es = []`), we have
`|\hat{w}^ε_1(x)| ≤ |w^ε_1(v₁)| + 2 n W` and `|\hat{w}^ε_2(x)| ≤ |w^ε_1(v₁)| + 2 n W`. -/
theorem augment_weight_bound_e1
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w w₁ w₂ d : α → β} {ε W : β}
    (hpart : IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S₁ S₂)
    (hW : 0 ≤ W) (hεW : ε ≤ W)
    (hwW : ∀ v ∈ V, |w v| ≤ W)
    {x v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es)
    (hdx : d x = walkWeight w₁ w₂ es)
    (hfirst : ∀ hne : es ≠ [], (es.head hne).kind = .e1) :
    |shiftWeight₁ w₁ d x| ≤ |w₁ v₀| + 2 * (V.card : β) * W ∧
      |shiftWeight₂ w₂ d x| ≤ |w₁ v₀| + 2 * (V.card : β) * W := by
  obtain ⟨hv₀, hvalid, hend⟩ := isSXWalk_iff.mp (isShortestSXWalk_iff.mp hshort).1
  have hsumB : ∀ v ∈ V, |w₁ v + w₂ v| ≤ 2 * W := fun v hv ↦ by
    have ⟨hlo, hhi⟩ := (isEpsSplitting_iff.mp (isEpsPartialSolution_iff.mp hpart).1) v hv
    have hwv := abs_le.mp (hwW v hv)
    rw [abs_le]
    constructor <;> linarith
  have hnd := hshort.nodup (isEpsPartialSolution_iff.mp hpart).2.1
    (isEpsPartialSolution_iff.mp hpart).2.2
  have hlen_lt : es.length < V.card := hvalid.length_lt_card_of_nodup hnd
  have hxV : x ∈ V := hend ▸ hvalid.end_mem
  have hsum_x : |w₁ x + w₂ x| ≤ 2 * W := hsumB x hxV
  cases es with
  | nil =>
    rw [walkEnd_nil] at hend
    subst hend
    rw [walkWeight_nil] at hdx
    simp only [shiftWeight₁_apply, shiftWeight₂_apply, hdx, add_zero, sub_zero]
    have hV1 : (1 : β) ≤ (V.card : β) := by
      have : 1 ≤ V.card := Finset.card_pos.mpr ⟨v₀, hxV⟩
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · nlinarith [abs_nonneg (w₁ v₀)]
    · have h2 : w₂ v₀ = (w₁ v₀ + w₂ v₀) - w₁ v₀ := by ring
      rw [h2]
      calc |(w₁ v₀ + w₂ v₀) - w₁ v₀| ≤ |w₁ v₀ + w₂ v₀| + |w₁ v₀| := abs_sub _ _
        _ ≤ 2 * W + |w₁ v₀| := add_le_add hsum_x le_rfl
        _ ≤ |w₁ v₀| + 2 * (V.card : β) * W := by nlinarith
  | cons e rest =>
    have hne : e :: rest ≠ [] := List.cons_ne_nil e rest
    have halt : ∀ i (hi : i + 1 < (e :: rest).length),
        ((e :: rest)[i]'(by omega)).kind ≠ ((e :: rest)[i + 1]'hi).kind := fun i hi ↦
      consecutive_edges_alternate hvalid hi
    have htel := alternating_walk_telescope hsumB (e :: rest) hne v₀ hvalid halt
    dsimp only at htel
    rw [hfirst hne, hend] at htel
    have hlen_le : ((e :: rest).length : β) ≤ (V.card : β) := by exact_mod_cast hlen_lt.le
    have hlen_sub : (((e :: rest).length - 1 : ℕ) : β) + 1 = ((e :: rest).length : β) := by
      have : 1 ≤ (e :: rest).length := by simp
      have : (e :: rest).length - 1 + 1 = (e :: rest).length := Nat.sub_add_cancel this
      exact_mod_cast this
    simp only [shiftWeight₁_apply, shiftWeight₂_apply, hdx]
    cases hlast : ((e :: rest).getLast hne).kind with
    | e1 =>
      simp only [hlast] at htel
      have h1 : w₁ x + walkWeight w₁ w₂ (e :: rest) =
          w₁ v₀ + (walkWeight w₁ w₂ (e :: rest) - (w₁ v₀ + -w₁ x)) := by ring
      have hb1 : |w₁ x + walkWeight w₁ w₂ (e :: rest)| ≤
          |w₁ v₀| + (((e :: rest).length - 1 : ℕ) : β) * (2 * W) := by
        rw [h1]
        exact (abs_add_le _ _).trans (add_le_add le_rfl htel)
      have h2 : w₂ x - walkWeight w₁ w₂ (e :: rest) =
          (w₁ x + w₂ x) - (w₁ x + walkWeight w₁ w₂ (e :: rest)) := by ring
      have hb2 : |w₂ x - walkWeight w₁ w₂ (e :: rest)| ≤
          |w₁ v₀| + ((e :: rest).length : β) * (2 * W) := by
        rw [h2]
        calc |(w₁ x + w₂ x) - (w₁ x + walkWeight w₁ w₂ (e :: rest))|
            ≤ |w₁ x + w₂ x| + |w₁ x + walkWeight w₁ w₂ (e :: rest)| := abs_sub _ _
          _ ≤ 2 * W + (|w₁ v₀| + (((e :: rest).length - 1 : ℕ) : β) * (2 * W)) :=
              add_le_add hsum_x hb1
          _ = |w₁ v₀| + ((((e :: rest).length - 1 : ℕ) : β) + 1) * (2 * W) := by ring
          _ = |w₁ v₀| + ((e :: rest).length : β) * (2 * W) := by rw [hlen_sub]
      constructor <;> nlinarith
    | e2 =>
      simp only [hlast] at htel
      have h2 : w₂ x - walkWeight w₁ w₂ (e :: rest) =
          -w₁ v₀ - (walkWeight w₁ w₂ (e :: rest) - (w₁ v₀ + w₂ x)) := by ring
      have hb2 : |w₂ x - walkWeight w₁ w₂ (e :: rest)| ≤
          |w₁ v₀| + (((e :: rest).length - 1 : ℕ) : β) * (2 * W) := by
        rw [h2]
        calc |-w₁ v₀ - (walkWeight w₁ w₂ (e :: rest) - (w₁ v₀ + w₂ x))|
            ≤ |-w₁ v₀| + |walkWeight w₁ w₂ (e :: rest) - (w₁ v₀ + w₂ x)| := abs_sub _ _
          _ = |w₁ v₀| + |walkWeight w₁ w₂ (e :: rest) - (w₁ v₀ + w₂ x)| := by rw [abs_neg]
          _ ≤ |w₁ v₀| + (((e :: rest).length - 1 : ℕ) : β) * (2 * W) := add_le_add le_rfl htel
      have h1 : w₁ x + walkWeight w₁ w₂ (e :: rest) =
          (w₁ x + w₂ x) - (w₂ x - walkWeight w₁ w₂ (e :: rest)) := by ring
      have hb1 : |w₁ x + walkWeight w₁ w₂ (e :: rest)| ≤
          |w₁ v₀| + ((e :: rest).length : β) * (2 * W) := by
        rw [h1]
        calc |(w₁ x + w₂ x) - (w₂ x - walkWeight w₁ w₂ (e :: rest))|
            ≤ |w₁ x + w₂ x| + |w₂ x - walkWeight w₁ w₂ (e :: rest)| := abs_sub _ _
          _ ≤ 2 * W + (|w₁ v₀| + (((e :: rest).length - 1 : ℕ) : β) * (2 * W)) :=
              add_le_add hsum_x hb2
          _ = |w₁ v₀| + ((((e :: rest).length - 1 : ℕ) : β) + 1) * (2 * W) := by ring
          _ = |w₁ v₀| + ((e :: rest).length : β) * (2 * W) := by rw [hlen_sub]
      constructor <;> nlinarith

/-- **Section 3.3, Equation (2) (`eq:abs_bound_2`, `main.tex:828-832`)**: along a shortest
least-edge `sx`-path `P_x = (s, v₁, ..., v_k = x)` in `G_{w^ε, S}` whose first edge in `V` lies
in `E₂`, we have
`|\hat{w}^ε_1(x)| ≤ |w^ε_2(v₁)| + 2 n W` and `|\hat{w}^ε_2(x)| ≤ |w^ε_2(v₁)| + 2 n W`. -/
theorem augment_weight_bound_e2
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w w₁ w₂ d : α → β} {ε W : β}
    (hpart : IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S₁ S₂)
    (hW : 0 ≤ W) (hεW : ε ≤ W)
    (hwW : ∀ v ∈ V, |w v| ≤ W)
    {x v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es)
    (hdx : d x = walkWeight w₁ w₂ es)
    (hne : es ≠ []) (hfirst : (es.head hne).kind = .e2) :
    |shiftWeight₁ w₁ d x| ≤ |w₂ v₀| + 2 * (V.card : β) * W ∧
      |shiftWeight₂ w₂ d x| ≤ |w₂ v₀| + 2 * (V.card : β) * W := by
  obtain ⟨hv₀, hvalid, hend⟩ := isSXWalk_iff.mp (isShortestSXWalk_iff.mp hshort).1
  have hsumB : ∀ v ∈ V, |w₁ v + w₂ v| ≤ 2 * W := fun v hv ↦ by
    have ⟨hlo, hhi⟩ := (isEpsSplitting_iff.mp (isEpsPartialSolution_iff.mp hpart).1) v hv
    have hwv := abs_le.mp (hwW v hv)
    rw [abs_le]
    constructor <;> linarith
  have hnd := hshort.nodup (isEpsPartialSolution_iff.mp hpart).2.1
    (isEpsPartialSolution_iff.mp hpart).2.2
  have hlen_lt : es.length < V.card := hvalid.length_lt_card_of_nodup hnd
  have hxV : x ∈ V := hend ▸ hvalid.end_mem
  have hsum_x : |w₁ x + w₂ x| ≤ 2 * W := hsumB x hxV
  have halt : ∀ i (hi : i + 1 < es.length),
      (es[i]'(by omega)).kind ≠ (es[i + 1]'hi).kind := fun i hi ↦
    consecutive_edges_alternate hvalid hi
  have htel := alternating_walk_telescope hsumB es hne v₀ hvalid halt
  dsimp only at htel
  rw [hfirst, hend] at htel
  have hlen_le : (es.length : β) ≤ (V.card : β) := by exact_mod_cast hlen_lt.le
  have hlen_pos : 1 ≤ es.length := List.length_pos_of_ne_nil hne
  have hlen_sub : ((es.length - 1 : ℕ) : β) + 1 = (es.length : β) := by
    have : es.length - 1 + 1 = es.length := Nat.sub_add_cancel hlen_pos
    exact_mod_cast this
  simp only [shiftWeight₁_apply, shiftWeight₂_apply, hdx]
  cases hlast : (es.getLast hne).kind with
  | e1 =>
    simp only [hlast] at htel
    have h1 : w₁ x + walkWeight w₁ w₂ es =
        -w₂ v₀ + (walkWeight w₁ w₂ es - (-w₂ v₀ + -w₁ x)) := by ring
    have hb1 : |w₁ x + walkWeight w₁ w₂ es| ≤
        |w₂ v₀| + ((es.length - 1 : ℕ) : β) * (2 * W) := by
      rw [h1]
      calc |-w₂ v₀ + (walkWeight w₁ w₂ es - (-w₂ v₀ + -w₁ x))|
          ≤ |-w₂ v₀| + |walkWeight w₁ w₂ es - (-w₂ v₀ + -w₁ x)| := abs_add_le _ _
        _ = |w₂ v₀| + |walkWeight w₁ w₂ es - (-w₂ v₀ + -w₁ x)| := by rw [abs_neg]
        _ ≤ |w₂ v₀| + ((es.length - 1 : ℕ) : β) * (2 * W) := add_le_add le_rfl htel
    have h2 : w₂ x - walkWeight w₁ w₂ es =
        (w₁ x + w₂ x) - (w₁ x + walkWeight w₁ w₂ es) := by ring
    have hb2 : |w₂ x - walkWeight w₁ w₂ es| ≤ |w₂ v₀| + (es.length : β) * (2 * W) := by
      rw [h2]
      calc |(w₁ x + w₂ x) - (w₁ x + walkWeight w₁ w₂ es)|
          ≤ |w₁ x + w₂ x| + |w₁ x + walkWeight w₁ w₂ es| := abs_sub _ _
        _ ≤ 2 * W + (|w₂ v₀| + ((es.length - 1 : ℕ) : β) * (2 * W)) := add_le_add hsum_x hb1
        _ = |w₂ v₀| + (((es.length - 1 : ℕ) : β) + 1) * (2 * W) := by ring
        _ = |w₂ v₀| + (es.length : β) * (2 * W) := by rw [hlen_sub]
    constructor <;> nlinarith
  | e2 =>
    simp only [hlast] at htel
    have h2 : w₂ x - walkWeight w₁ w₂ es =
        w₂ v₀ - (walkWeight w₁ w₂ es - (-w₂ v₀ + w₂ x)) := by ring
    have hb2 : |w₂ x - walkWeight w₁ w₂ es| ≤
        |w₂ v₀| + ((es.length - 1 : ℕ) : β) * (2 * W) := by
      rw [h2]
      exact (abs_sub _ _).trans (add_le_add le_rfl htel)
    have h1 : w₁ x + walkWeight w₁ w₂ es =
        (w₁ x + w₂ x) - (w₂ x - walkWeight w₁ w₂ es) := by ring
    have hb1 : |w₁ x + walkWeight w₁ w₂ es| ≤ |w₂ v₀| + (es.length : β) * (2 * W) := by
      rw [h1]
      calc |(w₁ x + w₂ x) - (w₂ x - walkWeight w₁ w₂ es)|
          ≤ |w₁ x + w₂ x| + |w₂ x - walkWeight w₁ w₂ es| := abs_sub _ _
        _ ≤ 2 * W + (|w₂ v₀| + ((es.length - 1 : ℕ) : β) * (2 * W)) := add_le_add hsum_x hb2
        _ = |w₂ v₀| + (((es.length - 1 : ℕ) : β) + 1) * (2 * W) := by ring
        _ = |w₂ v₀| + (es.length : β) * (2 * W) := by rw [hlen_sub]
    constructor <;> nlinarith

end BoundingNumbers

end Papers.arxiv_2212_00508
