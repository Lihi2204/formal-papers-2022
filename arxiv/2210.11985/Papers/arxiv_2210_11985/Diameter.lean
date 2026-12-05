module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2210_11985.Topology

/-!
# Diameter Bounds, Functorial Diagram, Counterexample, and Star Graphs

Formalizes the diameter theory of $k$-particle graphs `tokenGraph L k` in `arXiv:2210.11985v2`
under standard Lean axioms:

- Outer-boundary diameter lower bound `k + tokenDeltaTwo L k ≤ (tokenGraph L k).diam` and the
  arithmetic equivalence `2 * k - Int.natAbs ((k : ℤ) - tokenDeltaTwo L k) = k + tokenDeltaTwo L k`.
- Section 6 (Outlook) diameter upper bound `(tokenGraph L k).diam ≤ k * L.diam` and Figure 5
  functorial diagram commutation linking `L ↪g C`,
  `tokenGraphMap`, `johnsonGraphMap`, and `johnsonGraph`.
- Counterexample `diamCounterexampleGraph : SimpleGraph (Fin 6)` showing strict inequality
  `3 + 0 < 4 = (tokenGraph L 3).diam` at `L.diam = 2` (`thm36_counterexample_fin_six`, and literal
  refutation `not_forall_diam_tokenGraph_eq` of Theorem 3.7, ).
- Corollary 3.8 star-graph diameter exact evaluation
  `(tokenGraph (starGraph r) k).diam = 2 * k` for `1 ≤ k` and `2 * k ≤ Fintype.card V - 1`.

## Formalization notes

Verified refutation `not_forall_diam_tokenGraph_eq` and counterexample `diamCounterexampleGraph` for
Theorem 3.7 are documented in `Papers/arxiv_2210_11985/README.md`.
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

section Diameter

/-- Arithmetic equivalence from the diameter identity:
`2 * k - Int.natAbs ((k : ℤ) - tokenDeltaTwo L k) = k + tokenDeltaTwo L k`. -/
theorem two_mul_sub_natAbs_sub_tokenDeltaTwo {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    2 * k - Int.natAbs ((k : ℤ) - tokenDeltaTwo L k) = k + tokenDeltaTwo L k := by
  have h := tokenDeltaTwo_le L k; omega

private lemma walk_potential_le {V : Type*} [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    (φ : V → ℕ) (hφ : ∀ {x y : V}, L.Adj x y → (φ y : ℤ) - φ x ≤ 1)
    {u v : {s : Finset V // s.card = k}} (q : (tokenGraph L k).Walk u v) :
    (∑ x ∈ v.1, (φ x : ℤ)) - ∑ x ∈ u.1, (φ x : ℤ) ≤ q.length := by
  induction q with
  | nil => simp
  | @cons a b c hadj _ ih =>
    obtain ⟨x, hx, y, hy, hadjL, hb⟩ := tokenGraph_adj_iff_exists_mem.mp hadj
    have hsb : ∑ z ∈ b.1, (φ z : ℤ) = (φ y : ℤ) + ∑ z ∈ a.1.erase x, (φ z : ℤ) := by
      rw [hb, Finset.sum_insert (fun h ↦ hy (Finset.mem_of_mem_erase h))]
    have hsa := Finset.add_sum_erase a.1 (fun z ↦ (φ z : ℤ)) hx
    have hstep := hφ hadjL; simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma le_diam_of_potential {V : Type*} [Finite V] [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} (hconn : (tokenGraph L k).Connected) (φ : V → ℕ)
    (hφ : ∀ {x y : V}, L.Adj x y → (φ y : ℤ) - φ x ≤ 1)
    {s t : {s : Finset V // s.card = k}} {m : ℕ}
    (hm : (m : ℤ) ≤ (∑ x ∈ t.1, (φ x : ℤ)) - ∑ x ∈ s.1, (φ x : ℤ)) :
    m ≤ (tokenGraph L k).diam := by
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty {s : Finset V // s.card = k} := hconn.nonempty
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist s t
  have hle := walk_potential_le φ hφ q
  exact le_trans (by omega) (hq ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hconn))

/-- Outer-boundary diameter lower bound: when `L` is connected, `1 ≤ k`, and
`2 * k ≤ Fintype.card V`, `k + tokenDeltaTwo L k ≤ (tokenGraph L k).diam`. -/
theorem le_diam_tokenGraph {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ}
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V) :
    k + tokenDeltaTwo L k ≤ (tokenGraph L k).diam := by
  classical
  have hconn := connected_tokenGraph hL hk1 (by omega)
  obtain ⟨s, hs⟩ := exists_card_tokenOuterBoundary_eq_minTokenOuterBoundary L (k := k) (by omega)
  let B := tokenOuterBoundary L s.1
  let A := Finset.univ \ (s.1 ∪ B)
  have hA_card : A.card = Fintype.card V - minTokenOuterBoundary L k - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint (disjoint_tokenOuterBoundary L s.1), s.2, hs]; omega
  set d := tokenDeltaTwo L k
  have hd_le_k : d ≤ k := tokenDeltaTwo_le L k
  obtain ⟨X, hXA, hX_card⟩ := Finset.exists_subset_card_eq (hA_card ▸ tokenDeltaTwo_le_sub L k)
  have hX_disj_s : Disjoint X s.1 := Finset.disjoint_left.mpr fun _ hxX hxs ↦
    (Finset.mem_sdiff.mp (hXA hxX)).2 (Finset.mem_union_left _ hxs)
  have hY_le : k - d ≤ (Finset.univ \ (s.1 ∪ X)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hX_disj_s.symm, s.2, hX_card]; omega
  obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq hY_le
  have hXY_disj : Disjoint X Y := Finset.disjoint_left.mpr fun _ hxX hxY ↦
    (Finset.mem_sdiff.mp (hY_sub hxY)).2 (Finset.mem_union_right _ hxX)
  let t : {u : Finset V // u.card = k} :=
    ⟨X ∪ Y, by rw [Finset.card_union_of_disjoint hXY_disj, hX_card, hY_card]; omega⟩
  let φ : V → ℕ := fun x ↦ if x ∈ s.1 then 0 else if x ∈ B then 1 else 2
  have hφ : ∀ {x y : V}, L.Adj x y → (φ y : ℤ) - φ x ≤ 1 := fun {x y} hxy ↦ by
    dsimp only [φ]
    by_cases hx : x ∈ s.1
    · by_cases hy : y ∈ s.1
      · simp [hx, hy]
      · simp [hx, hy, show y ∈ B from (mem_tokenOuterBoundary L s.1 y).mpr ⟨hy, x, hx, hxy⟩]
    · split_ifs <;> omega
  have hs0 : ∑ x ∈ s.1, (φ x : ℤ) = 0 := Finset.sum_eq_zero fun x hx ↦ by simp [φ, hx]
  have hX_sum : ∑ x ∈ X, (φ x : ℤ) = 2 * d := by
    have hterm : ∀ x ∈ X, (φ x : ℤ) = 2 := fun x hx ↦ by
      have hnot := (Finset.mem_sdiff.mp (hXA hx)).2
      simp only [Finset.mem_union, not_or] at hnot; simp [φ, hnot.1, hnot.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hX_card, nsmul_eq_mul]; ring
  have hY_sum : ((k - d : ℕ) : ℤ) ≤ ∑ y ∈ Y, (φ y : ℤ) :=
    (by rw [Finset.sum_const, hY_card, nsmul_eq_mul, mul_one] :
      ((k - d : ℕ) : ℤ) = ∑ _ ∈ Y, (1 : ℤ)).trans_le <| Finset.sum_le_sum fun y hy ↦ by
      have : y ∉ s.1 := fun h ↦ (Finset.mem_sdiff.mp (hY_sub hy)).2 (Finset.mem_union_left _ h)
      dsimp only [φ]; split_ifs <;> omega
  have ht_sum : ((k + d : ℕ) : ℤ) ≤ ∑ x ∈ t.1, (φ x : ℤ) := by
    change ((k + d : ℕ) : ℤ) ≤ ∑ x ∈ X ∪ Y, (φ x : ℤ)
    rw [Finset.sum_union hXY_disj, hX_sum, Int.ofNat_sub hd_le_k] at *; omega
  exact le_diam_of_potential hconn φ hφ (s := s) (t := t) (by rw [hs0, sub_zero]; exact ht_sum)

private lemma edist_tokenGraph_le_card_sdiff_mul_diam {V : Type*} [Finite V] [DecidableEq V]
    {L : SimpleGraph V} (hL : L.Connected) {k : ℕ} :
    ∀ d : ℕ, ∀ (s t : {s : Finset V // s.card = k}), (s.1 \ t.1).card = d →
      (tokenGraph L k).edist s t ≤ (d * L.diam : ℕ)
  | 0, s, t, hd => by
    have heq : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)) (by rw [s.2, t.2]))
    simp [heq]
  | d + 1, s, t, hd => by
    have : Nonempty V := hL.nonempty
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (s.1 \ t.1).card)
    obtain ⟨hvs, _⟩ := Finset.mem_sdiff.mp hv
    have hcard_ts : 0 < (t.1 \ s.1).card := by
      have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
      have h2 := Finset.card_sdiff_add_card_inter t.1 s.1
      rw [s.2] at h1; rw [t.2, Finset.inter_comm] at h2; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_ts
    obtain ⟨_, hws⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨p, hp⟩ := hL.exists_walk_length_eq_dist v w
    obtain ⟨q, hq⟩ := exists_walk_tokenGraph_erase_insert_le s hvs hws p
    let s' : {u : Finset V // u.card = k} := ⟨insert w (s.1.erase v), by
      rw [Finset.card_insert_of_notMem (fun h ↦ hws (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hvs, s.2]⟩
    have hs'_sdiff : s'.1 \ t.1 = (s.1 \ t.1).erase v := by
      ext x; simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; grind
    have hs'_card : (s'.1 \ t.1).card = d := by
      have := Finset.card_erase_add_one hv; rw [hs'_sdiff]; omega
    have hL_diam : p.length ≤ L.diam := hp ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hL)
    have hed1 : (tokenGraph L k).edist s s' ≤ (L.diam : ℕ) :=
      (edist_le q).trans (Nat.cast_le.mpr (hq.trans hL_diam))
    calc (tokenGraph L k).edist s t
        ≤ (tokenGraph L k).edist s s' + (tokenGraph L k).edist s' t := SimpleGraph.edist_triangle
      _ ≤ (L.diam : ℕ) + (d * L.diam : ℕ) :=
          add_le_add hed1 (edist_tokenGraph_le_card_sdiff_mul_diam hL d s' t hs'_card)
      _ = ((d + 1) * L.diam : ℕ) := by rw [← Nat.cast_add, add_mul, one_mul, add_comm]

/-- Section 6 (Outlook) diameter upper bound: when `L` is connected and
`1 ≤ k ≤ Fintype.card V - 1`, `(tokenGraph L k).diam ≤ k * L.diam`. -/
theorem diam_tokenGraph_le_mul_diam {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    (hL : L.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    (tokenGraph L k).diam ≤ k * L.diam := by
  have hconn := connected_tokenGraph hL hk1 hkn
  have : Nonempty {s : Finset V // s.card = k} := hconn.nonempty
  obtain ⟨s, t, hst⟩ := exists_dist_eq_diam (G := tokenGraph L k)
  have hmul : (s.1 \ t.1).card * L.diam ≤ k * L.diam :=
    Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans_eq s.2)
  rw [← hst, ← Nat.cast_le (α := ℕ∞), (hconn s t).coe_dist_eq_edist]
  exact (edist_tokenGraph_le_card_sdiff_mul_diam hL _ s t rfl).trans (Nat.cast_le.mpr hmul)

/-- Section 6 Figure 5: naturality of the functorial diagram for
induced-subgraph embeddings `f : L ↪g C` (distinct from Figure 1's spanning inclusion `L ≤ L_c`
in `Defs.lean`), linking `tokenGraphMap f k`, `johnsonGraphMap f.toEmbedding k`, and the
spanning inclusions into Johnson graphs. -/
theorem tokenGraph_diagram_comm {V W : Type*} [DecidableEq V] [DecidableEq W]
    {L : SimpleGraph V} {C : SimpleGraph W} (f : L ↪g C) (k : ℕ) :
    (Copy.ofLE _ _ (tokenGraph_le_johnsonGraph C k)).comp (tokenGraphMap f k).toCopy =
        (johnsonGraphMap f.toEmbedding k).toCopy.comp
          (Copy.ofLE _ _ (tokenGraph_le_johnsonGraph L k)) ∧
      tokenGraph L k ⊑ johnsonGraph W k := by
  refine ⟨Copy.ext fun s ↦ Subtype.ext ?_,
    ⟨(Copy.ofLE _ _ (tokenGraph_le_johnsonGraph C k)).comp (tokenGraphMap f k).toCopy⟩⟩
  simp [johnsonGraphMap_apply_val]

/-- The $6$-vertex graph with `{1, 3}` universal plus edges `(0, 2)` and `(4, 5)`, witnessing
strict inequality `k + tokenDeltaTwo L k < (tokenGraph L k).diam` at `k = 3`, `L.diam = 2`. -/
@[expose] def diamCounterexampleGraph : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧
    (x = 1 ∨ y = 1 ∨ x = 3 ∨ y = 3 ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4))
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `diamCounterexampleGraph`. -/
theorem diamCounterexampleGraph_def :
    diamCounterexampleGraph.Adj = fun x y : Fin 6 ↦ x ≠ y ∧
      (x = 1 ∨ y = 1 ∨ x = 3 ∨ y = 3 ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
        (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) := rfl

@[simp, grind =]
theorem diamCounterexampleGraph_adj (x y : Fin 6) :
    diamCounterexampleGraph.Adj x y ↔ x ≠ y ∧
      (x = 1 ∨ y = 1 ∨ x = 3 ∨ y = 3 ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
        (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 4)) := Iff.rfl

/-- Decidable adjacency for `diamCounterexampleGraph`. -/
scoped instance instDecidableRelDiamCounterexampleGraphAdj :
    DecidableRel diamCounterexampleGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (diamCounterexampleGraph_adj x y).symm

/-- Counterexample to equality in the diameter formula at `L.diam = 2`: on
`diamCounterexampleGraph : SimpleGraph (Fin 6)`, `L` is connected of diameter `2`,
`tokenDeltaTwo L 3 = 0`, yet `(tokenGraph L 3).diam = 4 ≠ 3 + 0`. -/
theorem thm36_counterexample_fin_six :
    diamCounterexampleGraph.Connected ∧
      diamCounterexampleGraph.diam = 2 ∧
      tokenDeltaTwo diamCounterexampleGraph 3 = 0 ∧
      (tokenGraph diamCounterexampleGraph 3).diam = 4 := by
  have h1u : diamCounterexampleGraph.IsUniversal 1 := fun _ hv ↦ by simp [hv]
  have h3u : diamCounterexampleGraph.IsUniversal 3 := fun _ hv ↦ by simp [hv]
  have hconn : diamCounterexampleGraph.Connected := Connected.of_isUniversal h1u
  have hediamL : diamCounterexampleGraph.ediam ≤ 2 := by
    have hecc : diamCounterexampleGraph.eccent 1 ≤ 1 := (eccent_le_one_iff 1).mpr h1u
    exact (ediam_le_two_mul_eccent 1).trans (by
      rw [two_mul, ← one_add_one_eq_two]; exact add_le_add hecc hecc)
  have hdiamL : diamCounterexampleGraph.diam = 2 := by
    have h2 : 2 ≤ diamCounterexampleGraph.dist 0 4 :=
      hconn.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    exact le_antisymm (ENat.toNat_le_toNat hediamL (by simp))
      (h2.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)))
  have hall3 : ∀ s : {s : Finset (Fin 6) // s.card = 3},
      3 ≤ (tokenOuterBoundary diamCounterexampleGraph s.1).card := fun s ↦ by
    have hcard : (Finset.univ \ s.1).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, s.2]
    refine hcard.symm.le.trans (Finset.card_le_card fun w hw ↦ ?_)
    have hws : w ∉ s.1 := (Finset.mem_sdiff.mp hw).2
    refine (mem_tokenOuterBoundary _ _ _).mpr ⟨hws, ?_⟩
    by_cases h1 : (1 : Fin 6) ∈ s.1; · exact ⟨1, h1, h1u fun h : 1 = w ↦ hws (h ▸ h1)⟩
    by_cases h3 : (3 : Fin 6) ∈ s.1; · exact ⟨3, h3, h3u fun h : 3 = w ↦ hws (h ▸ h3)⟩
    have hsub4 : ∀ (a : Fin 6) (T : Finset (Fin 6)), T.card ≤ 2 →
        (∀ z : Fin 6, z ≠ 1 → z ≠ 3 → z ≠ w → z ≠ a → z ∈ T) → a ∈ s.1 := fun a T hT hc ↦ by
      by_contra ha
      have hle := Finset.card_le_card fun z hz ↦ hc z (fun h ↦ h1 (h ▸ hz))
        (fun h ↦ h3 (h ▸ hz)) (fun h ↦ hws (h ▸ hz)) (fun h ↦ ha (h ▸ hz))
      rw [s.2] at hle; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [s.2]; omega : 0 < s.1.card)
    fin_cases w
    · exact ⟨2, hsub4 2 {4, 5} (by decide) (by decide), by decide⟩
    · exact ⟨v, hv, (h1u (fun h ↦ h1 (h ▸ hv))).symm⟩
    · exact ⟨0, hsub4 0 {4, 5} (by decide) (by decide), by decide⟩
    · exact ⟨v, hv, (h3u (fun h ↦ h3 (h ▸ hv))).symm⟩
    · exact ⟨5, hsub4 5 {0, 2} (by decide) (by decide), by decide⟩
    · exact ⟨4, hsub4 4 {0, 2} (by decide) (by decide), by decide⟩
  have hmin_ge : 3 ≤ minTokenOuterBoundary diamCounterexampleGraph 3 :=
    (le_minTokenOuterBoundary_iff diamCounterexampleGraph (by decide)).mpr hall3
  have hmin_le : 3 + minTokenOuterBoundary diamCounterexampleGraph 3 ≤ Fintype.card (Fin 6) :=
    minTokenOuterBoundary_add_le diamCounterexampleGraph (by decide)
  have hdelta : tokenDeltaTwo diamCounterexampleGraph 3 = 0 := by
    have hmin3 : minTokenOuterBoundary diamCounterexampleGraph 3 = 3 := by
      rw [Fintype.card_fin] at hmin_le; omega
    rw [tokenDeltaTwo_def, hmin3, Fintype.card_fin]; decide
  let φ : Fin 6 → ℕ := fun x ↦ if x = 0 ∨ x = 2 then 0 else if x = 1 ∨ x = 3 then 1 else 2
  have hφ : ∀ {x y : Fin 6}, diamCounterexampleGraph.Adj x y → (φ y : ℤ) - φ x ≤ 1 := by decide
  let s₀ : {s : Finset (Fin 6) // s.card = 3} := ⟨{0, 1, 2}, by decide⟩
  let t₀ : {s : Finset (Fin 6) // s.card = 3} := ⟨{1, 4, 5}, by decide⟩
  have hconn_tok := connected_tokenGraph hconn (by omega : 1 ≤ 3) (by decide)
  have h4_le : 4 ≤ (tokenGraph diamCounterexampleGraph 3).diam :=
    le_diam_of_potential hconn_tok φ hφ (s := s₀) (t := t₀) (by decide)
  have hdiam_le : (tokenGraph diamCounterexampleGraph 3).diam ≤ 4 := by
    have : Nonempty {s : Finset (Fin 6) // s.card = 3} := hconn_tok.nonempty
    obtain ⟨x, y, hxy_dist⟩ := exists_dist_eq_diam (G := tokenGraph diamCounterexampleGraph 3)
    rw [← hxy_dist, ← Nat.cast_le (α := ℕ∞), (hconn_tok x y).coe_dist_eq_edist]
    by_cases hsd : (x.1 \ y.1).card ≤ 2
    · exact (edist_tokenGraph_le_card_sdiff_mul_diam hconn _ x y rfl).trans
        (Nat.cast_le.mpr (by rw [hdiamL]; omega))
    · have hsd3 : (x.1 \ y.1).card = 3 := by
        have := Finset.card_le_card (Finset.sdiff_subset (s := x.1) (t := y.1))
        rw [x.2] at this; omega
      have hdisj : Disjoint x.1 y.1 := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp <| by
          have h := Finset.card_sdiff_add_card_inter x.1 y.1; rw [hsd3, x.2] at h; omega)
      have huniv : x.1 ∪ y.1 = Finset.univ := Finset.eq_univ_of_card _
        (by rw [Finset.card_union_of_disjoint hdisj, x.2, y.2]; decide)
      have hdj : ∀ {p q}, p ∈ x.1 → q ∈ y.1 → p ≠ q := fun hp hq h ↦
        Finset.disjoint_left.mp hdisj hp (h ▸ hq)
      have hex : ∃ a ∈ x.1, ∃ b ∈ x.1, ∃ u ∈ y.1, ∃ w ∈ y.1, a ≠ b ∧ u ≠ w ∧
          diamCounterexampleGraph.Adj a u ∧ diamCounterexampleGraph.Adj b w := by
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (1 : Fin 6)) with h1x | h1y <;>
          rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (3 : Fin 6)) with h3x | h3y
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [y.2]; omega)
          obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (s := y.1) (by rw [y.2]; omega) u
          exact ⟨1, h1x, 3, h3x, u, hu, w, hw, by decide, hwu.symm,
            h1u (hdj h1x hu), h3u (hdj h3x hw)⟩
        · obtain ⟨b, hb, hb1⟩ := Finset.exists_mem_ne (s := x.1) (by rw [x.2]; omega) (1 : Fin 6)
          obtain ⟨u, hu, hu3⟩ := Finset.exists_mem_ne (s := y.1) (by rw [y.2]; omega) (3 : Fin 6)
          exact ⟨1, h1x, b, hb, u, hu, 3, h3y, hb1.symm, hu3,
            h1u (hdj h1x hu), (h3u (hdj hb h3y).symm).symm⟩
        · obtain ⟨b, hb, hb3⟩ := Finset.exists_mem_ne (s := x.1) (by rw [x.2]; omega) (3 : Fin 6)
          obtain ⟨u, hu, hu1⟩ := Finset.exists_mem_ne (s := y.1) (by rw [y.2]; omega) (1 : Fin 6)
          exact ⟨3, h3x, b, hb, u, hu, 1, h1y, hb3.symm, hu1,
            h3u (hdj h3x hu), (h1u (hdj hb h1y).symm).symm⟩
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [x.2]; omega)
          obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (s := x.1) (by rw [x.2]; omega) a
          exact ⟨a, ha, b, hb, 1, h1y, 3, h3y, hba.symm, by decide,
            (h1u (hdj ha h1y).symm).symm, (h3u (hdj hb h3y).symm).symm⟩
      obtain ⟨a, hax, b, hbx, u, huy, w, hwy, hab, huw, hau, hbw⟩ := hex
      have hu_nx : u ∉ x.1 := Finset.disjoint_right.mp hdisj huy
      let x₁ : {s : Finset (Fin 6) // s.card = 3} := ⟨insert u (x.1.erase a), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hu_nx (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hax, x.2]⟩
      have hb_x₁ : b ∈ x₁.1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbx⟩)
      have hw_nx₁ : w ∉ x₁.1 := by
        simp only [x₁, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨huw.symm, fun h ↦ Finset.disjoint_right.mp hdisj hwy h.2⟩
      let x₂ : {s : Finset (Fin 6) // s.card = 3} := ⟨insert w (x₁.1.erase b), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hw_nx₁ (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hb_x₁, x₁.2]⟩
      have hx₂_sdiff : (x₂.1 \ y.1).card = 1 := by
        have hsub : x₂.1 \ y.1 = (x.1.erase a).erase b := by
          ext z; simp only [x₂, x₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hz, hzy⟩ ↦ by rcases hz with rfl | ⟨hzb, rfl | ⟨hza, hzx⟩⟩ <;>
              first | exact (hzy hwy).elim | exact (hzy huy).elim | exact ⟨hzb, hza, hzx⟩,
            fun ⟨hzb, hza, hzx⟩ ↦ ⟨Or.inr ⟨hzb, Or.inr ⟨hza, hzx⟩⟩,
              fun h ↦ Finset.disjoint_left.mp hdisj hzx h⟩⟩
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbx⟩),
          Finset.card_erase_of_mem hax, x.2]
      have h1 : (tokenGraph diamCounterexampleGraph 3).edist x x₁ ≤ 1 :=
        (edist_le (tokenGraph_adj_erase_insert x hax hu_nx hau).toWalk).trans (by simp)
      have h2 : (tokenGraph diamCounterexampleGraph 3).edist x₁ x₂ ≤ 1 :=
        (edist_le (tokenGraph_adj_erase_insert x₁ hb_x₁ hw_nx₁ hbw).toWalk).trans (by simp)
      have h3 : (tokenGraph diamCounterexampleGraph 3).edist x₂ y ≤ 2 := by
        have := edist_tokenGraph_le_card_sdiff_mul_diam hconn 1 x₂ y hx₂_sdiff
        rwa [one_mul, hdiamL] at this
      calc (tokenGraph diamCounterexampleGraph 3).edist x y
          ≤ _ + _ := SimpleGraph.edist_triangle
        _ ≤ _ + (_ + _) := add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ 1 + (1 + 2) := add_le_add h1 (add_le_add h2 h3)
        _ = 4 := by norm_num
  exact ⟨hconn, hdiamL, hdelta, le_antisymm hdiam_le h4_le⟩

/-- Literal refutation of Theorem 3.7 under all standing and
local hypotheses (`L` connected finite simple graph, `L.diam = 2`,
`1 ≤ k ≤ Fintype.card V / 2`). -/
theorem not_forall_diam_tokenGraph_eq :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
        (_ : L.Connected) (_ : L.diam = 2) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Fintype.card V / 2),
        (tokenGraph L k).diam = 2 * k - Int.natAbs ((k : ℤ) - tokenDeltaTwo L k) ∧
          (tokenGraph L k).diam = k + tokenDeltaTwo L k) := by
  intro h
  have hce := h (Fin 6) diamCounterexampleGraph thm36_counterexample_fin_six.1
    thm36_counterexample_fin_six.2.1 3 (by omega) (by decide)
  have h4 := thm36_counterexample_fin_six.2.2.2
  have hdt := thm36_counterexample_fin_six.2.2.1
  omega

/-- For `1 ≤ k ≤ Fintype.card V - 1`, the minimum outer boundary of a $k$-subset in `starGraph r`
is `1`. -/
theorem minTokenOuterBoundary_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    minTokenOuterBoundary (starGraph r) k = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := Finset.exists_subset_card_eq (n := k) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; exact hkn)
    have hsub : tokenOuterBoundary (starGraph r) s₀ ⊆ {r} := fun w hw ↦ by
      obtain ⟨-, v, hvs, hadj⟩ := (mem_tokenOuterBoundary (starGraph r) s₀ w).mp hw
      rw [starGraph_adj] at hadj
      exact Finset.mem_singleton.mpr (hadj.2.resolve_left (Finset.mem_erase.mp (hs₀_sub hvs)).1)
    exact (minTokenOuterBoundary_le (starGraph r) ⟨s₀, hs₀_card⟩).trans
      ((Finset.card_le_card hsub).trans (Finset.card_singleton r).le)
  · refine (le_minTokenOuterBoundary_iff (starGraph r) (by omega)).mpr fun s ↦ ?_
    by_cases hrs : r ∈ s.1
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, s.2]; omega :
        0 < (Finset.univ \ s.1).card)
      have hws : w ∉ s.1 := (Finset.mem_sdiff.mp hw).2
      exact Finset.card_pos.mpr ⟨w, (mem_tokenOuterBoundary _ _ _).mpr
        ⟨hws, r, hrs, starGraph_adj.mpr ⟨fun h ↦ hws (h ▸ hrs), Or.inl rfl⟩⟩⟩
    · obtain ⟨v, hvs⟩ := Finset.card_pos.mp (by rw [s.2]; omega : 0 < s.1.card)
      exact Finset.card_pos.mpr ⟨r, (mem_tokenOuterBoundary _ _ _).mpr
        ⟨hrs, v, hvs, starGraph_adj.mpr ⟨fun h ↦ hrs (h ▸ hvs), Or.inr rfl⟩⟩⟩

/-- Corollary 3.8: for `1 ≤ k` and
`2 * k ≤ Fintype.card V - 1`, the diameter of `tokenGraph (starGraph r) k` is `2 * k`. -/
theorem diam_tokenGraph_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V - 1) :
    (tokenGraph (starGraph r) k).diam = 2 * k := by
  have hecc : (starGraph r).eccent r ≤ 1 := (eccent_le_one_iff r).mpr isUniversal_starGraph_self
  have hediam : (starGraph r).ediam ≤ 2 := (ediam_le_two_mul_eccent r).trans (by
    rw [two_mul, ← one_add_one_eq_two]; exact add_le_add hecc hecc)
  have hub : (tokenGraph (starGraph r) k).diam ≤ 2 * k :=
    (diam_tokenGraph_le_mul_diam (connected_starGraph r) hk1 (by omega)).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_right k (ENat.toNat_le_toNat hediam (by simp)))
  have hlb : 2 * k ≤ (tokenGraph (starGraph r) k).diam := by
    have h1 := le_diam_tokenGraph (starGraph r) (connected_starGraph r) hk1 (by omega)
    rw [tokenDeltaTwo_def, minTokenOuterBoundary_starGraph r hk1 (by omega)] at h1
    have hdt : min (Fintype.card V - 1 - k) k = k := min_eq_right (by omega)
    omega
  exact le_antisymm hub hlb

end Diameter

end Papers.arxiv_2210_11985
