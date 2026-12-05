module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Adriaens, Aristides Gionis,
   "Diameter Minimization by Shortcutting with Degree Constraints", arXiv:2209.00370,
   https://arxiv.org/abs/2209.00370, DOI: https://doi.org/10.1109/ICDM54844.2022.00095. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00370.Defs
import Mathlib.Tactic.NormNum

/-!
# Set Cover Reduction for Matching Diameter Minimization (`arXiv:2209.00370`, Section 6)

This module formalizes the combinatorial Set Cover reduction graph `H` and Proposition 3
(`prop:red`, `main.tex:878–999`) of Florian Adriaens and Aristides Gionis,
*"Diameter Minimization by Shortcutting with Degree Constraints"* (`arXiv:2209.00370`):

* `ReductionVert`, `reductionAdj`, `reductionSimpleGraph`: construction of `H` with bridge vertices
  `a, b`, a `(k + 1)`-clique `x_0, …, x_k`, a `p`-clique of set vertices `s_0, …, s_{p-1}`, and
  `l` item vertices `u_0, …, u_{l-1}`.
* `reductionSimpleGraph_connected` and `reductionSimpleGraph_ediam_eq_four`: `H` is connected and
  has diameter exactly `4` whenever `0 < l` and every item belongs to at least one set.
* `exists_matching_shortcut_ediam_le_three_iff_setCover` (**Proposition 3**, `prop:red`):
  `H` admits a valid matching shortcut of size at most `k` reducing the diameter to at most `3`
  if and only if the underlying Set Cover instance has a cover of size at most `k`.
-/

namespace Papers.arxiv_2209_00370

public section

section Reduction

/-- Vertex type of the reduction graph `H` (`main.tex:880–887`) for a Set Cover instance with `p`
sets, `l` items, and target budget `k`: two bridge vertices `a`, `b`, a `(k + 1)`-clique
`x 0, …, x k`, a `p`-clique of set vertices `s 0, …, s (p - 1)`, and `l` item vertices
`u 0, …, u (l - 1)`. -/
inductive ReductionVert (p l k : ℕ) : Type
  | a
  | b
  | x (r : Fin (k + 1))
  | s (i : Fin p)
  | u (j : Fin l)
  deriving DecidableEq

instance instFiniteReductionVert (p l k : ℕ) : Finite (ReductionVert p l k) := by
  let e : ReductionVert p l k ≃ Unit ⊕ Unit ⊕ Fin (k + 1) ⊕ Fin p ⊕ Fin l :=
    { toFun
        | .a => .inl ()
        | .b => .inr (.inl ())
        | .x r => .inr (.inr (.inl r))
        | .s i => .inr (.inr (.inr (.inl i)))
        | .u j => .inr (.inr (.inr (.inr j)))
      invFun
        | .inl () => .a
        | .inr (.inl ()) => .b
        | .inr (.inr (.inl r)) => .x r
        | .inr (.inr (.inr (.inl i))) => .s i
        | .inr (.inr (.inr (.inr j))) => .u j
      left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- Adjacency predicate of the reduction graph `H` (`main.tex:881–887`). -/
def reductionAdj {p l : ℕ} (k : ℕ) (mem : Fin p → Fin l → Prop) :
    ReductionVert p l k → ReductionVert p l k → Prop
  | .a, .b => True
  | .b, .a => True
  | .b, .x _ => True
  | .x _, .b => True
  | .x r₁, .x r₂ => r₁ ≠ r₂
  | .a, .s _ => True
  | .s _, .a => True
  | .s i₁, .s i₂ => i₁ ≠ i₂
  | .s i, .u j => mem i j
  | .u j, .s i => mem i j
  | _, _ => False

/-- The reduction graph `H` (`main.tex:880–887`) associated with a Set Cover incidence relation
`mem : Fin p → Fin l → Prop` and budget `k`. -/
def reductionSimpleGraph {p l : ℕ} (k : ℕ) (mem : Fin p → Fin l → Prop) :
    SimpleGraph (ReductionVert p l k) where
  Adj := reductionAdj k mem
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [reductionAdj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [reductionAdj] at h
    all_goals exact h rfl⟩

/-- Semantic adjacency characterization for `reductionSimpleGraph`. -/
theorem reductionSimpleGraph_adj_iff {p l : ℕ} (k : ℕ) (mem : Fin p → Fin l → Prop)
    (v w : ReductionVert p l k) :
    (reductionSimpleGraph k mem).Adj v w ↔
      (v = .a ∧ w = .b) ∨ (v = .b ∧ w = .a) ∨
      (∃ r, v = .b ∧ w = .x r) ∨ (∃ r, v = .x r ∧ w = .b) ∨
      (∃ r₁ r₂, r₁ ≠ r₂ ∧ v = .x r₁ ∧ w = .x r₂) ∨
      (∃ i, v = .a ∧ w = .s i) ∨ (∃ i, v = .s i ∧ w = .a) ∨
      (∃ i₁ i₂, i₁ ≠ i₂ ∧ v = .s i₁ ∧ w = .s i₂) ∨
      (∃ i j, mem i j ∧ v = .s i ∧ w = .u j) ∨
      (∃ i j, mem i j ∧ v = .u j ∧ w = .s i) := by
  cases v <;> cases w <;> simp [reductionSimpleGraph, reductionAdj]

/-- Distance-layer coordinate on `ReductionVert`: `u ↦ 0, s ↦ 1, a ↦ 2, b ↦ 3, x ↦ 4`. -/
private def reductionCoord {p l k : ℕ} : ReductionVert p l k → ℕ
  | .u _ => 0
  | .s _ => 1
  | .a => 2
  | .b => 3
  | .x _ => 4

private theorem reductionCoord_step {p l : ℕ} {k : ℕ} {mem : Fin p → Fin l → Prop}
    {v w : ReductionVert p l k} (h : (reductionSimpleGraph k mem).Adj v w) :
    reductionCoord w ≤ reductionCoord v + 1 := by
  cases v <;> cases w <;> simp only [reductionSimpleGraph, reductionAdj] at h
  all_goals simp only [reductionCoord]
  all_goals omega

private theorem reductionCoord_walk {p l : ℕ} {k : ℕ} {mem : Fin p → Fin l → Prop}
    {v w : ReductionVert p l k} (q : (reductionSimpleGraph k mem).Walk v w) :
    reductionCoord w ≤ reductionCoord v + q.length := by
  induction q with
  | nil => simp
  | cons hab _ ih =>
    have := reductionCoord_step hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- When every item belongs to at least one set, the reduction graph `H` is connected. -/
theorem reductionSimpleGraph_connected {p l : ℕ} (k : ℕ) {mem : Fin p → Fin l → Prop}
    (hcov : ∀ j : Fin l, ∃ i : Fin p, mem i j) :
    (reductionSimpleGraph k mem).Connected := by
  have : Nonempty (ReductionVert p l k) := ⟨.a⟩
  have hreach : ∀ v : ReductionVert p l k, (reductionSimpleGraph k mem).Reachable v .a := by
    intro v
    cases v with
    | a => exact .refl _
    | b => exact SimpleGraph.Adj.reachable (by simp [reductionSimpleGraph, reductionAdj])
    | x r =>
      exact (SimpleGraph.Adj.reachable
        (show (reductionSimpleGraph k mem).Adj (.x r) .b by
          simp [reductionSimpleGraph, reductionAdj])).trans
        (SimpleGraph.Adj.reachable (by simp [reductionSimpleGraph, reductionAdj]))
    | s i => exact SimpleGraph.Adj.reachable (by simp [reductionSimpleGraph, reductionAdj])
    | u j =>
      obtain ⟨i, hij⟩ := hcov j
      exact (SimpleGraph.Adj.reachable
        (show (reductionSimpleGraph k mem).Adj (.u j) (.s i) from hij)).trans
        (SimpleGraph.Adj.reachable (by simp [reductionSimpleGraph, reductionAdj]))
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

/-- Every pair of vertices in `H` not consisting of one `u`-vertex and one `x`-vertex has distance
at most `3` in `H` (`main.tex:897–901`). -/
private theorem reductionSimpleGraph_edist_le_three_of_not_ux {p l : ℕ} (k : ℕ)
    {mem : Fin p → Fin l → Prop} (hcov : ∀ j : Fin l, ∃ i : Fin p, mem i j)
    {v w : ReductionVert p l k}
    (hnot : ¬ ((∃ j, v = .u j) ∧ (∃ r, w = .x r)) ∧
            ¬ ((∃ r, v = .x r) ∧ (∃ j, w = .u j))) :
    (reductionSimpleGraph k mem).edist v w ≤ 3 := by
  let H := reductionSimpleGraph k mem
  have step : ∀ {x y : ReductionVert p l k}, H.Adj x y → H.edist x y ≤ 1 := fun h => by
    simpa using (SimpleGraph.Walk.cons h .nil).edist_le
  have hab : H.edist .a .b ≤ 1 := step (by simp [H, reductionSimpleGraph, reductionAdj])
  have hba : H.edist .b .a ≤ 1 := step (by simp [H, reductionSimpleGraph, reductionAdj])
  have hbx : ∀ r, H.edist .b (.x r) ≤ 1 := fun r =>
    step (by simp [H, reductionSimpleGraph, reductionAdj])
  have hxb : ∀ r, H.edist (.x r) .b ≤ 1 := fun r =>
    step (by simp [H, reductionSimpleGraph, reductionAdj])
  have has : ∀ i, H.edist .a (.s i) ≤ 1 := fun i =>
    step (by simp [H, reductionSimpleGraph, reductionAdj])
  have hsa : ∀ i, H.edist (.s i) .a ≤ 1 := fun i =>
    step (by simp [H, reductionSimpleGraph, reductionAdj])
  have hss : ∀ i₁ i₂, H.edist (.s i₁) (.s i₂) ≤ 1 := fun i₁ i₂ => by
    by_cases h : i₁ = i₂
    · subst h; simp
    · exact step (show H.Adj (.s i₁) (.s i₂) from h)
  have hxx : ∀ r₁ r₂, H.edist (.x r₁) (.x r₂) ≤ 1 := fun r₁ r₂ => by
    by_cases h : r₁ = r₂
    · subst h; simp
    · exact step (show H.Adj (.x r₁) (.x r₂) from h)
  have hua : ∀ j, H.edist (.u j) .a ≤ 2 := fun j => by
    obtain ⟨i, hij⟩ := hcov j
    calc H.edist (.u j) .a ≤ H.edist (.u j) (.s i) + H.edist (.s i) .a :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (step hij) (hsa i)
      _ = 2 := by norm_num
  have hau : ∀ j, H.edist .a (.u j) ≤ 2 := fun j => by
    rw [SimpleGraph.edist_comm]; exact hua j
  cases v with
  | a =>
    cases w with
    | a => simp
    | b => exact hab.trans (by norm_num)
    | x r =>
      calc H.edist .a (.x r) ≤ H.edist .a .b + H.edist .b (.x r) := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add hab (hbx r)
        _ ≤ 3 := by norm_num
    | s i => exact (has i).trans (by norm_num)
    | u j => exact (hau j).trans (by norm_num)
  | b =>
    cases w with
    | a => exact hba.trans (by norm_num)
    | b => simp
    | x r => exact (hbx r).trans (by norm_num)
    | s i =>
      calc H.edist .b (.s i) ≤ H.edist .b .a + H.edist .a (.s i) := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add hba (has i)
        _ ≤ 3 := by norm_num
    | u j =>
      calc H.edist .b (.u j) ≤ H.edist .b .a + H.edist .a (.u j) := SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add hba (hau j)
        _ = 3 := by norm_num
  | x r =>
    cases w with
    | a =>
      calc H.edist (.x r) .a ≤ H.edist (.x r) .b + H.edist .b .a := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (hxb r) hba
        _ ≤ 3 := by norm_num
    | b => exact (hxb r).trans (by norm_num)
    | x r' => exact (hxx r r').trans (by norm_num)
    | s i =>
      calc H.edist (.x r) (.s i) ≤ H.edist (.x r) .b + H.edist .b (.s i) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + (H.edist .b .a + H.edist .a (.s i)) :=
            add_le_add (hxb r) SimpleGraph.edist_triangle
        _ ≤ 1 + (1 + 1) := add_le_add le_rfl (add_le_add hba (has i))
        _ = 3 := by norm_num
    | u j => exact absurd ⟨⟨r, rfl⟩, ⟨j, rfl⟩⟩ hnot.2
  | s i =>
    cases w with
    | a => exact (hsa i).trans (by norm_num)
    | b =>
      calc H.edist (.s i) .b ≤ H.edist (.s i) .a + H.edist .a .b := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (hsa i) hab
        _ ≤ 3 := by norm_num
    | x r =>
      calc H.edist (.s i) (.x r) ≤ H.edist (.s i) .a + H.edist .a (.x r) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + (H.edist .a .b + H.edist .b (.x r)) :=
            add_le_add (hsa i) SimpleGraph.edist_triangle
        _ ≤ 1 + (1 + 1) := add_le_add le_rfl (add_le_add hab (hbx r))
        _ = 3 := by norm_num
    | s i' => exact (hss i i').trans (by norm_num)
    | u j =>
      obtain ⟨i', hi'j⟩ := hcov j
      calc H.edist (.s i) (.u j) ≤ H.edist (.s i) (.s i') + H.edist (.s i') (.u j) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (hss i i') (step hi'j)
        _ ≤ 3 := by norm_num
  | u j =>
    cases w with
    | a => exact (hua j).trans (by norm_num)
    | b =>
      calc H.edist (.u j) .b ≤ H.edist (.u j) .a + H.edist .a .b := SimpleGraph.edist_triangle
        _ ≤ 2 + 1 := add_le_add (hua j) hab
        _ = 3 := by norm_num
    | x r => exact absurd ⟨⟨j, rfl⟩, ⟨r, rfl⟩⟩ hnot.1
    | s i =>
      obtain ⟨i', hi'j⟩ := hcov j
      calc H.edist (.u j) (.s i) ≤ H.edist (.u j) (.s i') + H.edist (.s i') (.s i) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (step hi'j) (hss i' i)
        _ ≤ 3 := by norm_num
    | u j' =>
      obtain ⟨i₁, hi₁⟩ := hcov j
      obtain ⟨i₂, hi₂⟩ := hcov j'
      calc H.edist (.u j) (.u j')
          ≤ H.edist (.u j) (.s i₁) + H.edist (.s i₁) (.u j') := SimpleGraph.edist_triangle
        _ ≤ 1 + (H.edist (.s i₁) (.s i₂) + H.edist (.s i₂) (.u j')) :=
            add_le_add (step hi₁) SimpleGraph.edist_triangle
        _ ≤ 1 + (1 + 1) := add_le_add le_rfl (add_le_add (hss i₁ i₂) (step hi₂))
        _ = 3 := by norm_num

/-- **Diameter of the reduction graph `H` (`main.tex:896–901`)**:
Whenever `0 < l` and every item belongs to at least one set, `H.ediam = 4`. -/
theorem reductionSimpleGraph_ediam_eq_four {p l : ℕ} (k : ℕ) {mem : Fin p → Fin l → Prop}
    (hl : 0 < l) (hcov : ∀ j : Fin l, ∃ i : Fin p, mem i j) :
    (reductionSimpleGraph k mem).ediam = 4 := by
  let H := reductionSimpleGraph k mem
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    have hto_a : ∀ v : ReductionVert p l k, H.edist v .a ≤ 2 := fun v => by
      have step : ∀ {x y : ReductionVert p l k}, H.Adj x y → H.edist x y ≤ 1 := fun h => by
        simpa using (SimpleGraph.Walk.cons h .nil).edist_le
      cases v with
      | a => simp
      | b => exact (step (by simp [H, reductionSimpleGraph, reductionAdj])).trans (by norm_num)
      | x r =>
        calc H.edist (.x r) .a ≤ H.edist (.x r) .b + H.edist .b .a := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (step (by simp [H, reductionSimpleGraph, reductionAdj]))
              (step (by simp [H, reductionSimpleGraph, reductionAdj]))
          _ = 2 := by norm_num
      | s i => exact (step (by simp [H, reductionSimpleGraph, reductionAdj])).trans (by norm_num)
      | u j =>
        obtain ⟨i, hij⟩ := hcov j
        calc H.edist (.u j) .a ≤ H.edist (.u j) (.s i) + H.edist (.s i) .a :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (step hij)
              (step (by simp [H, reductionSimpleGraph, reductionAdj]))
          _ = 2 := by norm_num
    intro v w
    have hv := hto_a v
    have hw := hto_a w
    rw [SimpleGraph.edist_comm] at hw
    calc H.edist v w ≤ H.edist v .a + H.edist .a w := SimpleGraph.edist_triangle
      _ ≤ 2 + 2 := add_le_add hv hw
      _ = 4 := by norm_num
  · refine le_trans ?_ (SimpleGraph.edist_le_ediam (G := H) (u := .u ⟨0, hl⟩) (v := .x 0))
    rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    have hle := reductionCoord_walk w
    simp only [reductionCoord, zero_add] at hle
    simpa using ENat.natCast_le_natCast.mpr hle

/-- **Proposition 3 (`prop:red`, `main.tex:906–999`)**:
Given a coverable Set Cover instance `(p, l, mem)` and budget `k`, the reduction graph `H` admits
a valid matching shortcut `M` of size at most `k` reducing the diameter to at most `3` if and only
if there exists a set cover `C ⊆ Fin p` of cardinality at most `k`. -/
theorem exists_matching_shortcut_ediam_le_three_iff_setCover {p l : ℕ} (k : ℕ)
    {mem : Fin p → Fin l → Prop} (hcov : ∀ j : Fin l, ∃ i : Fin p, mem i j) :
    (∃ M : SimpleGraph (ReductionVert p l k),
      IsValidMatchingShortcut (reductionSimpleGraph k mem) k M ∧
      (reductionSimpleGraph k mem ⊔ M).ediam ≤ 3) ↔
    (∃ C : Finset (Fin p), C.card ≤ k ∧ ∀ j : Fin l, ∃ i ∈ C, mem i j) := by
  classical
  let H := reductionSimpleGraph k mem
  constructor
  · rintro ⟨M, hM, hdiam⟩
    have hex_unmatched :
        ∃ rStar : Fin (k + 1), ∀ w : ReductionVert p l k, ¬ M.Adj (.x rStar) w := by
      by_contra hall
      push Not at hall
      let f : Fin (k + 1) → Sym2 (ReductionVert p l k) := fun r =>
        s(.x r, Classical.choose (hall r))
      have hf_mem : ∀ r : Fin (k + 1), f r ∈ M.edgeSet := fun r =>
        Classical.choose_spec (hall r)
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hx1, hx2⟩
        · exact ReductionVert.x.inj hx
        · by_contra hne
          have hMxx : M.Adj (.x r₁) (.x r₂) := hx2 ▸ Classical.choose_spec (hall r₁)
          have hHxx : H.Adj (.x r₁) (.x r₂) := hne
          exact (disjoint_iff_inf_le.mp hM.disjoint) ⟨hHxx, hMxx⟩
      have hsub : Set.range f ⊆ M.edgeSet := by
        rintro _ ⟨r, rfl⟩; exact hf_mem r
      have hcard : k + 1 ≤ M.edgeSet.ncard := by
        calc k + 1 = (Set.univ : Set (Fin (k + 1))).ncard := by simp [Set.ncard_univ]
          _ = (f '' Set.univ).ncard := (hf_inj.injOn.ncard_image).symm
          _ = (Set.range f).ncard := by rw [Set.image_univ]
          _ ≤ M.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle := hM.card_le
      omega
    obtain ⟨rStar, hrStar⟩ := hex_unmatched
    have hM_deg1 : ∀ {v w₁ w₂ : ReductionVert p l k}, M.Adj v w₁ → M.Adj v w₂ → w₁ = w₂ := by
      intro v w₁ w₂ h1 h2
      by_contra hne
      have hsub : ({w₁, w₂} : Set (ReductionVert p l k)) ⊆ M.neighborSet v := by
        intro z hz
        rcases hz with rfl | rfl <;> assumption
      have h2le : 2 ≤ (M.neighborSet v).ncard := by
        calc 2 = ({w₁, w₂} : Set (ReductionVert p l k)).ncard := (Set.ncard_pair hne).symm
          _ ≤ (M.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle1 := hM.degree_le v
      omega
    have hitem_edge : ∀ j : Fin l,
        (∃ w : ReductionVert p l k, (w = .a ∨ w = .b ∨ ∃ r, w = .x r) ∧ M.Adj (.u j) w) ∨
        (∃ i : Fin p, mem i j ∧
          ∃ w : ReductionVert p l k, (w = .b ∨ ∃ r, w = .x r) ∧ M.Adj (.s i) w) := by
      intro j
      have hed : (H ⊔ M).edist (.u j) (.x rStar) ≤ 3 :=
        SimpleGraph.edist_le_ediam.trans hdiam
      obtain ⟨q, hqlen⟩ : ∃ q : (H ⊔ M).Walk (.u j) (.x rStar), q.length ≤ 3 := by
        have hne : (H ⊔ M).edist (.u j) (.x rStar) ≠ ⊤ :=
          ne_top_of_le_ne_top (by simp) hed
        have hreach : (H ⊔ M).Reachable (.u j) (.x rStar) :=
          SimpleGraph.edist_ne_top_iff_reachable.mp hne
        obtain ⟨q, hqeq⟩ := hreach.exists_walk_length_eq_edist
        exact ⟨q, ENat.natCast_le_natCast.mp (hqeq.symm ▸ hed)⟩
      have hlast_H : ∀ {v : ReductionVert p l k},
          (H ⊔ M).Adj v (.x rStar) → v = .b ∨ ∃ r, v = .x r := by
        intro v h
        rcases h with hH | hMv
        · cases v with
          | b => exact Or.inl rfl
          | x r => exact Or.inr ⟨r, rfl⟩
          | a | s _ | u _ => simp [H, reductionSimpleGraph, reductionAdj] at hH
        · exact absurd hMv.symm (hrStar v)
      cases q with
      | @cons _ v₁ _ h1 q1 =>
        cases q1 with
        | nil =>
          rcases hlast_H h1 with h | ⟨_, h⟩ <;> cases h
        | @cons _ v₂ _ h2 q2 =>
          cases q2 with
          | nil =>
            rcases hlast_H h2 with rfl | ⟨r, rfl⟩
            · rcases h1 with hH | hM1
              · simp [H, reductionSimpleGraph, reductionAdj] at hH
              · exact Or.inl ⟨.b, Or.inr (Or.inl rfl), hM1⟩
            · rcases h1 with hH | hM1
              · simp [H, reductionSimpleGraph, reductionAdj] at hH
              · exact Or.inl ⟨.x r, Or.inr (Or.inr ⟨r, rfl⟩), hM1⟩
          | @cons _ v₃ _ h3 q3 =>
            cases q3 with
            | nil =>
              rcases hlast_H h3 with rfl | ⟨r', rfl⟩
              · rcases h1 with hH1 | hM1
                · cases v₁ with
                  | s i =>
                    rcases h2 with hH2 | hM2
                    · simp [H, reductionSimpleGraph, reductionAdj] at hH2
                    · exact Or.inr ⟨i, hH1, .b, Or.inl rfl, hM2⟩
                  | a | b | x _ | u _ => simp [H, reductionSimpleGraph, reductionAdj] at hH1
                · rcases h2 with hH2 | hM2
                  · cases v₁ with
                    | a => exact Or.inl ⟨.a, Or.inl rfl, hM1⟩
                    | x r => exact Or.inl ⟨.x r, Or.inr (Or.inr ⟨r, rfl⟩), hM1⟩
                    | b | s _ | u _ => simp [H, reductionSimpleGraph, reductionAdj] at hH2
                  · have := hM_deg1 hM1.symm hM2
                    cases this
              · rcases h1 with hH1 | hM1
                · cases v₁ with
                  | s i =>
                    rcases h2 with hH2 | hM2
                    · simp [H, reductionSimpleGraph, reductionAdj] at hH2
                    · exact Or.inr ⟨i, hH1, .x r', Or.inr ⟨r', rfl⟩, hM2⟩
                  | a | b | x _ | u _ => simp [H, reductionSimpleGraph, reductionAdj] at hH1
                · rcases h2 with hH2 | hM2
                  · cases v₁ with
                    | b => exact Or.inl ⟨.b, Or.inr (Or.inl rfl), hM1⟩
                    | x r => exact Or.inl ⟨.x r, Or.inr (Or.inr ⟨r, rfl⟩), hM1⟩
                    | a | s _ | u _ => simp [H, reductionSimpleGraph, reductionAdj] at hH2
                  · have := hM_deg1 hM1.symm hM2
                    cases this
            | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons] at hqlen
              omega
    let covSet : Fin l → Fin p := fun j => Classical.choose (hcov j)
    let edgeToSet : Sym2 (ReductionVert p l k) → Option (Fin p) := fun e =>
      if h1 : ∃ j : Fin l, ∃ w : ReductionVert p l k,
          (w = .a ∨ w = .b ∨ ∃ r, w = .x r) ∧ e = s(.u j, w) then
        some (covSet (Classical.choose h1))
      else if h2 : ∃ i : Fin p, ∃ w : ReductionVert p l k,
          (w = .b ∨ ∃ r, w = .x r) ∧ e = s(.s i, w) then
        some (Classical.choose h2)
      else
        none
    let Cset : Set (Fin p) := {i : Fin p | ∃ e ∈ M.edgeSet, edgeToSet e = some i}
    have hCfin : Cset.Finite := Set.toFinite Cset
    let C : Finset (Fin p) := hCfin.toFinset
    have hC_card : C.card ≤ k := by
      have hsub : Option.some '' Cset ⊆ edgeToSet '' M.edgeSet := by
        rintro _ ⟨i, ⟨e, heM, heq⟩, rfl⟩
        exact ⟨e, heM, heq⟩
      have hcoe : (C : Set (Fin p)) = Cset := hCfin.coe_toFinset
      calc C.card = Cset.ncard := by rw [← hcoe, Set.ncard_coe_finset]
        _ = (Option.some '' Cset).ncard :=
            ((Option.some_injective (Fin p)).injOn.ncard_image).symm
        _ ≤ (edgeToSet '' M.edgeSet).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ M.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ k := hM.card_le
    refine ⟨C, hC_card, ?_⟩
    intro j
    rcases hitem_edge j with ⟨w, hw, hMw⟩ | ⟨i, hij, w, hw, hMw⟩
    · have hex1 : ∃ j' : Fin l, ∃ w' : ReductionVert p l k,
          (w' = .a ∨ w' = .b ∨ ∃ r, w' = .x r) ∧ s(.u j, w) = s(.u j', w') :=
        ⟨j, w, hw, rfl⟩
      have huniq : Classical.choose hex1 = j := by
        obtain ⟨w', hw', heq⟩ := Classical.choose_spec hex1
        rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact (ReductionVert.u.inj hu).symm
        · rcases hw' with rfl | rfl | ⟨_, rfl⟩ <;> cases hu
      have heval : edgeToSet s(.u j, w) = some (covSet j) := by
        simp only [edgeToSet, hex1, ↓reduceDIte, huniq]
      refine ⟨covSet j, ?_, Classical.choose_spec (hcov j)⟩
      exact hCfin.mem_toFinset.mpr ⟨s(.u j, w), hMw, heval⟩
    · have hnot1 : ¬ ∃ j' : Fin l, ∃ w' : ReductionVert p l k,
          (w' = .a ∨ w' = .b ∨ ∃ r, w' = .x r) ∧ s(.s i, w) = s(.u j', w') := by
        rintro ⟨j', w', hw', heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · rcases hw with rfl | ⟨_, rfl⟩ <;> cases h2
      have hex2 : ∃ i' : Fin p, ∃ w' : ReductionVert p l k,
          (w' = .b ∨ ∃ r, w' = .x r) ∧ s(.s i, w) = s(.s i', w') :=
        ⟨i, w, hw, rfl⟩
      have huniq : Classical.choose hex2 = i := by
        obtain ⟨w', hw', heq⟩ := Classical.choose_spec hex2
        rcases Sym2.eq_iff.mp heq with ⟨hs, _⟩ | ⟨hs, _⟩
        · exact (ReductionVert.s.inj hs).symm
        · rcases hw' with rfl | ⟨_, rfl⟩ <;> cases hs
      have heval : edgeToSet s(.s i, w) = some i := by
        simp only [edgeToSet, hnot1, hex2, ↓reduceDIte, huniq]
      refine ⟨i, ?_, hij⟩
      exact hCfin.mem_toFinset.mpr ⟨s(.s i, w), hMw, heval⟩
  · rintro ⟨C, hCk, hCcov⟩
    have heqC : Nonempty (Fin C.card ≃ {i : Fin p // i ∈ C}) :=
      ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm⟩
    let eC := Classical.choice heqC
    let M : SimpleGraph (ReductionVert p l k) :=
      { Adj := fun v w =>
          ∃ r : Fin C.card,
            (v = .s (eC r).1 ∧ w = .x ⟨r.val, by omega⟩) ∨
            (v = .x ⟨r.val, by omega⟩ ∧ w = .s (eC r).1)
        symm := ⟨fun _ _ ⟨r, hr⟩ => by
          rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨r, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨r, Or.inl ⟨rfl, rfl⟩⟩⟩
        loopless := ⟨fun _ ⟨r, hr⟩ => by
          rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
    refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro v w ⟨hH, r, hr⟩
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [reductionSimpleGraph, reductionAdj] at hH
    · let ef : Fin C.card → Sym2 (ReductionVert p l k) := fun r =>
        s(.s (eC r).1, .x ⟨r.val, by omega⟩)
      have hsub : M.edgeSet ⊆ Set.range ef := by
        intro e he
        induction e using Sym2.ind with
        | _ v w =>
          rcases he with ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨r, rfl⟩
          · exact ⟨r, Sym2.eq_swap⟩
      calc M.edgeSet.ncard ≤ (Set.range ef).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (ef '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin C.card)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = C.card := by simp [Set.ncard_univ]
        _ ≤ k := hCk
    · intro v
      have hsub : Set.Subsingleton (M.neighborSet v) := by
        intro w₁ hw₁ w₂ hw₂
        rcases hw₁ with ⟨r₁, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · rcases hw₂ with ⟨r₂, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩
          · have : r₁ = r₂ := eC.injective (Subtype.ext (ReductionVert.s.inj (h1.symm.trans h2)))
            subst this; rfl
          · cases h1.symm.trans h2
        · rcases hw₂ with ⟨r₂, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩
          · cases h1.symm.trans h2
          · have hv := congrArg Fin.val (ReductionVert.x.inj (h1.symm.trans h2))
            have : r₁ = r₂ := Fin.ext hv
            subst this; rfl
      rcases (M.neighborSet v).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
      · simp [hemp]
      · have heq : M.neighborSet v = {w} :=
          Set.Subset.antisymm (fun z hz => hsub hz hw) (Set.singleton_subset_iff.mpr hw)
        rw [heq, Set.ncard_singleton]
    · rw [SimpleGraph.ediam_le_iff]
      intro v w
      have hux : ∀ (j : Fin l) (r : Fin (k + 1)), (H ⊔ M).edist (.u j) (.x r) ≤ 3 := by
        intro j r
        obtain ⟨i, hiC, hij⟩ := hCcov j
        let t : Fin C.card := eC.symm ⟨i, hiC⟩
        have ht_eq : (eC t).1 = i := by simp [t]
        have h1 : (H ⊔ M).edist (.u j) (.s i) ≤ 1 := by
          have hadj : (H ⊔ M).Adj (.u j) (.s i) := Or.inl hij
          simpa using (SimpleGraph.Walk.cons hadj .nil).edist_le
        have h2 : (H ⊔ M).edist (.s i) (.x ⟨t.val, by omega⟩) ≤ 1 := by
          have hadj : (H ⊔ M).Adj (.s i) (.x ⟨t.val, by omega⟩) :=
            Or.inr ⟨t, Or.inl ⟨congrArg ReductionVert.s ht_eq.symm, rfl⟩⟩
          simpa using (SimpleGraph.Walk.cons hadj .nil).edist_le
        have h3 : (H ⊔ M).edist (.x ⟨t.val, by omega⟩) (.x r) ≤ 1 := by
          by_cases heq : (⟨t.val, by omega⟩ : Fin (k + 1)) = r
          · rw [heq]; simp
          · have hadj : (H ⊔ M).Adj (.x ⟨t.val, by omega⟩) (.x r) := Or.inl heq
            simpa using (SimpleGraph.Walk.cons hadj .nil).edist_le
        calc (H ⊔ M).edist (.u j) (.x r)
            ≤ (H ⊔ M).edist (.u j) (.s i) + (H ⊔ M).edist (.s i) (.x r) :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + ((H ⊔ M).edist (.s i) (.x ⟨t.val, by omega⟩) +
              (H ⊔ M).edist (.x ⟨t.val, by omega⟩) (.x r)) :=
              add_le_add h1 SimpleGraph.edist_triangle
          _ ≤ 1 + (1 + 1) := add_le_add le_rfl (add_le_add h2 h3)
          _ = 3 := by norm_num
      by_cases h1 : (∃ j, v = .u j) ∧ (∃ r, w = .x r)
      · obtain ⟨⟨j, rfl⟩, ⟨r, rfl⟩⟩ := h1
        exact hux j r
      · by_cases h2 : (∃ r, v = .x r) ∧ (∃ j, w = .u j)
        · obtain ⟨⟨r, rfl⟩, ⟨j, rfl⟩⟩ := h2
          rw [SimpleGraph.edist_comm]
          exact hux j r
        · exact (SimpleGraph.edist_anti le_sup_left).trans
            (reductionSimpleGraph_edist_le_three_of_not_ux k hcov ⟨h1, h2⟩)

end Reduction

end

end Papers.arxiv_2209_00370
