module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Papers.arxiv_2209_01377.WeightedQuiver
public import Papers.arxiv_2209_01377.WalkSeries
public import Papers.arxiv_2209_01377.CommonNodeDigraph
public import Papers.arxiv_2209_01377.ErrantLoopBijection

import Mathlib.Tactic.Ring

/-!
# Pseudo-Common-Node Plain/Non-Plain Classification and First-Return Bijection

Classification of inner cycles and common circuits into plain (avoiding the errant-loop vertex
`⟨v_e⟩`) and non-plain components, single-visit bounds on `⟨v_e⟩` in `WithoutLoopVertex V e₀`,
automatic exclusion of common circuits visiting `v_e` in both halves when all outer cycles are
plain, and the full first-return cycle equivalence `firstReturnPseudoEquiv` supporting the
Appendix (Theorem `\label{T:PCN}`) of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.PlainInnerCycle`, `Papers.arxiv_2209_01377.NonPlainInnerCycle`,
  `Papers.arxiv_2209_01377.PlainCommonCircuit`,
  `Papers.arxiv_2209_01377.NonPlainCommonCircuit`: plain and non-plain inner cycles and common
  circuits relative to `e₀ : v_e ⟶ v_e`.
- `Papers.arxiv_2209_01377.count_ve_le_one_of_innerCycle`,
  `Papers.arxiv_2209_01377.count_ve_le_one_of_firstHalf`,
  `Papers.arxiv_2209_01377.count_ve_le_one_of_secondHalf`: single-visit bounds on `⟨v_e⟩` in
  `WithoutLoopVertex V e₀`.
- `Papers.arxiv_2209_01377.not_mem_both_halves_of_outer_plain`: proof that no common circuit
  visits `v_e` in both halves when every outer cycle is plain.
- `Papers.arxiv_2209_01377.firstReturnPseudoEquiv`,
  `Papers.arxiv_2209_01377.firstReturnPseudoEquiv_symm_inl_weights`,
  `Papers.arxiv_2209_01377.firstReturnPseudoEquiv_symm_inr_weights`: bijection decomposing
  first-return cycles at `v₀` into outer cycles and factored plain/non-plain components with
  exact path-length and comb-count decompositions.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Appendix (lines 1245–1542): plain/non-plain cycle terminology and Theorem `\label{T:PCN}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_01377

/-! ### Plain and Non-Plain Cycles and Common Circuits -/

/-- A plain inner cycle relative to errant loop `e₀ : v_e ⟶ v_e`: an inner cycle at `v_p` in
`WithoutLoopVertex V e₀` avoiding `⟨v_e⟩` and `⟨v₀⟩`. -/
abbrev PlainInnerCycle {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) : Type _ :=
  { r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
    (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices }

/-- Unfolding lemma for `PlainInnerCycle`. -/
theorem plainInnerCycle_def {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) :
    PlainInnerCycle e₀ v₀ v_p =
      { r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
        (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices } := rfl

/-- A non-plain inner cycle relative to errant loop `e₀ : v_e ⟶ v_e`: an inner cycle at `v_p`
in `WithoutLoopVertex V e₀` visiting `⟨v_e⟩`. -/
abbrev NonPlainInnerCycle {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) : Type _ :=
  { r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
    (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices }

/-- Unfolding lemma for `NonPlainInnerCycle`. -/
theorem nonPlainInnerCycle_def {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) :
    NonPlainInnerCycle e₀ v₀ v_p =
      { r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
        (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices } := rfl

/-- A plain common circuit relative to errant loop `e₀ : v_e ⟶ v_e`: a common circuit whose
first and second halves both avoid `⟨v_e⟩`. -/
abbrev PlainCommonCircuit {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) : Type _ :=
  { cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
    (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ cc.1.1.vertices ∧
    (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ cc.2.1.vertices }

/-- Unfolding lemma for `PlainCommonCircuit`. -/
theorem plainCommonCircuit_def {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) :
    PlainCommonCircuit e₀ v₀ v_p =
      { cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
        (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ cc.1.1.vertices ∧
        (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ cc.2.1.vertices } := rfl

/-- A non-plain common circuit relative to errant loop `e₀ : v_e ⟶ v_e`: a common circuit
visiting `⟨v_e⟩` in at least one half. -/
abbrev NonPlainCommonCircuit {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) : Type _ :=
  { cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
    (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ cc.1.1.vertices ∨
    (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ cc.2.1.vertices }

/-- Unfolding lemma for `NonPlainCommonCircuit`. -/
theorem nonPlainCommonCircuit_def {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) :
    NonPlainCommonCircuit e₀ v₀ v_p =
      { cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ //
        (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ cc.1.1.vertices ∨
        (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ cc.2.1.vertices } := rfl

/-! ### Single-Visit Bounds on `⟨v_e⟩` Under `HasCommonNode` -/

section SingleVisit

variable {V : Type*} [Quiver V]

private lemma vertices_eq_cons_tail_dropLast_concat {α : Type*} {L : List α} (hL : 2 ≤ L.length) :
    L = [L.head (List.ne_nil_of_length_pos (by omega))] ++ L.tail.dropLast ++
      [L.getLast (List.ne_nil_of_length_pos (by omega))] := by
  match L, hL with
  | a :: b :: t, _ =>
    simp only [List.head_cons, List.tail_cons, List.cons_append, List.nil_append]
    conv_rhs => rw [List.getLast_cons (List.cons_ne_nil b t)]
    conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil b t)]

private lemma exists_closed_subpath_of_not_nodup :
    ∀ {a b : V} (p : Quiver.Path a b), ¬ p.vertices.Nodup →
      ∃ (x : V) (c : Quiver.Path x x), 0 < c.length ∧ ∀ z ∈ c.vertices, z ∈ p.vertices
  | _, _, .nil, hnod => by simp [Quiver.Path.vertices_nil] at hnod
  | _, b, .cons p e, hnod => by
    by_cases hp : p.vertices.Nodup
    · have hb : b ∈ p.vertices := by
        by_contra hnb
        apply hnod
        rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
        exact ⟨hp, List.nodup_singleton b, fun _ hx _ hy hxy ↦ by
          rw [List.mem_singleton] at hy; exact hnb (hy ▸ hxy ▸ hx)⟩
      obtain ⟨_, p₂, hp_eq⟩ := p.exists_eq_comp_of_mem_vertices hb
      refine ⟨b, p₂.cons e, Nat.succ_pos _, fun z hz ↦ ?_⟩
      rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append] at hz ⊢
      exact hz.elim (fun h ↦ Or.inl (by
        rw [hp_eq, Quiver.Path.vertices_comp]; exact List.mem_append_right _ h)) Or.inr
    · obtain ⟨x, c, hc, hsub⟩ := exists_closed_subpath_of_not_nodup p hp
      exact ⟨x, c, hc, fun z hz ↦ (Quiver.Path.mem_vertices_cons p e).mpr (Or.inl (hsub z hz))⟩

private lemma nodup_vertices_of_avoid {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    {a b : V} (p : Quiver.Path a b) (hv0 : v₀ ∉ p.vertices) (hvc : v_c ∉ p.vertices) :
    p.vertices.Nodup := by
  by_contra hnot
  obtain ⟨x, c, hcpos, hcsub⟩ := exists_closed_subpath_of_not_nodup p hnot
  rcases hCN.2 x (fun h ↦ hv0 (h ▸ hcsub x (Quiver.Path.start_mem_vertices c)))
      (fun h ↦ hvc (h ▸ hcsub x (Quiver.Path.start_mem_vertices c))) c hcpos with h0 | hc
  · exact hv0 (hcsub v₀ h0)
  · exact hvc (hcsub v_c hc)

private lemma nodup_tail_dropLast_innerCycle {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    (r : InnerCycle v₀ v_c) : r.1.1.vertices.tail.dropLast.Nodup := by
  have hv0 : v₀ ∉ r.1.1.vertices.tail.dropLast :=
    fun h ↦ r.2 (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))
  have hvc := r.1.notMem_internal
  cases hlen : r.1.1.length with
  | zero => exact absurd hlen r.1.length_pos.ne'
  | succ k =>
    obtain ⟨w, e, q, _, hq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ r.1.1 hlen
    rw [hq, vertices_toPath_comp, List.tail_cons] at hv0 hvc ⊢
    cases q with
    | nil => simp [Quiver.Path.vertices_nil]
    | cons p' e' =>
      rw [Quiver.Path.vertices_cons, List.concat_eq_append,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil v_c []), List.dropLast_singleton,
        List.append_nil] at hv0 hvc ⊢
      exact nodup_vertices_of_avoid hCN p' hv0 hvc

private lemma nodup_vertices_between {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    {a b : V} (hab : a ≠ b) (p : Quiver.Path a b) (ha_not : a ∉ p.vertices.tail)
    (hb_not : b ∉ p.vertices.dropLast) (ha_in : a = v₀ ∨ a = v_c)
    (hv0 : v₀ ∉ p.vertices.tail.dropLast) (hvc : v_c ∉ p.vertices.tail.dropLast) :
    p.vertices.Nodup := by
  obtain ⟨w, e, q, rfl⟩ := exists_firstEdge_of_ne hab p
  rw [vertices_toPath_comp, List.tail_cons] at ha_not hv0 hvc
  rw [vertices_toPath_comp, List.nodup_cons]
  refine ⟨ha_not, ?_⟩
  cases q with
  | nil => simp [Quiver.Path.vertices_nil]
  | cons r' e' =>
    rw [vertices_toPath_comp, Quiver.Path.vertices_cons, List.concat_eq_append] at hb_not
    rw [Quiver.Path.vertices_cons, List.concat_eq_append,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil b []), List.dropLast_singleton,
      List.append_nil] at hv0 hvc
    rw [Quiver.Path.vertices_cons, List.concat_eq_append] at ha_not ⊢
    have hb_r : b ∉ r'.vertices := fun hmem ↦ hb_not (by
      rw [List.dropLast_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b [])),
        List.dropLast_append_of_ne_nil (List.cons_ne_nil b []), List.dropLast_singleton,
        List.append_nil]
      exact List.mem_cons_of_mem a hmem)
    rw [List.nodup_append]
    refine ⟨nodup_vertices_of_avoid hCN r'
        (fun h ↦ ha_in.elim (fun ha ↦ ha_not (ha ▸ List.mem_append_left _ h)) (fun _ ↦ hv0 h))
        (fun h ↦ ha_in.elim (fun _ ↦ hvc h) (fun ha ↦ ha_not (ha ▸ List.mem_append_left _ h))),
      List.nodup_singleton b, fun _ hx _ hy ↦ by
        rw [List.mem_singleton] at hy; exact fun h ↦ hb_r (hy ▸ h ▸ hx)⟩

variable [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]

/-- In `WithoutLoopVertex V e₀`, any inner cycle visits `⟨v_e⟩` at most once when
`HasCommonNode ⟨v₀⟩ ⟨v_p⟩` and `v_e ≠ v_p`. -/
theorem count_ve_le_one_of_innerCycle {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hne_ep : v_e ≠ v_p) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    r.1.1.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) ≤ 1 := by
  have hnod := nodup_tail_dropLast_innerCycle hCN r
  have hsplit := vertices_eq_cons_tail_dropLast_concat (L := r.1.1.vertices)
    (by rw [Quiver.Path.vertices_length]; have := r.1.length_pos; omega)
  simp only [Quiver.Path.vertices_head_eq, Quiver.Path.vertices_getLast] at hsplit
  have hne : (⟨v_p⟩ : WithoutLoopVertex V e₀) ≠ ⟨v_e⟩ :=
    fun h ↦ hne_ep.symm (congrArg WithoutLoopVertex.val h)
  conv_lhs => rw [hsplit]
  simp only [List.count_append, List.count_singleton, beq_iff_eq,
    ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), zero_add, add_zero]
  exact List.nodup_iff_count_le_one.mp hnod _

/-- In `WithoutLoopVertex V e₀`, any first half of a common circuit visits `⟨v_e⟩` at most
once under `HasCommonNode ⟨v₀⟩ ⟨v_p⟩`. -/
theorem count_ve_le_one_of_firstHalf {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (a : FirstHalf (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    a.1.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) ≤ 1 :=
  List.nodup_iff_count_le_one.mp (nodup_vertices_between hCN hCN.ne.symm a.1 a.2.1 a.2.2
    (Or.inl rfl) (fun h ↦ a.2.1 (List.mem_of_mem_dropLast h))
    (fun h ↦ a.2.2 (List.mem_of_mem_tail (List.tail_dropLast (l := a.1.vertices) ▸ h)))) _

/-- In `WithoutLoopVertex V e₀`, any second half of a common circuit visits `⟨v_e⟩` at most
once under `HasCommonNode ⟨v₀⟩ ⟨v_p⟩`. -/
theorem count_ve_le_one_of_secondHalf {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (b : SecondHalf (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    b.1.vertices.count (⟨v_e⟩ : WithoutLoopVertex V e₀) ≤ 1 :=
  List.nodup_iff_count_le_one.mp (nodup_vertices_between hCN hCN.ne b.1 b.2.1 b.2.2 (Or.inr rfl)
    (fun h ↦ b.2.2 (List.mem_of_mem_tail (List.tail_dropLast (l := b.1.vertices) ▸ h)))
    (fun h ↦ b.2.1 (List.mem_of_mem_dropLast h))) _

end SingleVisit

/-! ### Exclusion of Two-Half Visits When All Outer Cycles Are Plain -/

section OuterPlainImpliesSingle

private lemma mem_vertices_comp_tail_dropLast {W : Type*} [Quiver W] {a b c : W}
    (p : Quiver.Path a b) (q : Quiver.Path b c) (hp : 0 < p.length) (hq : 0 < q.length)
    (x : W) :
    x ∈ (p.comp q).vertices.tail.dropLast ↔ x ∈ p.vertices.tail ∨ x ∈ q.vertices.dropLast := by
  have hpd : p.vertices.dropLast ≠ [] := List.ne_nil_of_length_pos
    (by rw [List.length_dropLast, Quiver.Path.vertices_length]; omega)
  rw [Quiver.Path.vertices_comp, List.tail_append_of_ne_nil hpd,
    List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil q)]
  have htail : p.vertices.dropLast.tail ++ [b] = p.vertices.tail := by
    have h1 := Quiver.Path.dropLast_append_end_eq p
    cases h : p.vertices.dropLast with
    | nil => exact absurd h hpd
    | cons _ _ => rw [h, List.cons_append] at h1; rw [← h1, List.tail_cons, List.tail_cons]
  have hb_q : b ∈ q.vertices.dropLast := by
    have hlen : 1 < q.vertices.length := by rw [Quiver.Path.vertices_length]; omega
    cases hq_v : q.vertices with
    | nil => exact absurd hq_v (Quiver.Path.vertices_ne_nil q)
    | cons _ _ =>
      have hy := Quiver.Path.getElem_vertices_zero q
      simp only [hq_v, List.getElem_cons_zero] at hy
      rw [hq_v] at hlen
      rw [List.dropLast_cons_of_ne_nil (List.ne_nil_of_length_pos (by simp at hlen; omega)), hy]
      exact List.mem_cons_self
  rw [← htail, List.mem_append, List.mem_append, List.mem_singleton]
  exact ⟨fun | .inl h => .inl (.inl h) | .inr h => .inr h,
    fun | .inl (.inl h) => .inl h | .inl (.inr rfl) => .inr hb_q | .inr h => .inr h⟩

/-- If every outer cycle at `v₀` avoiding `v_p` also avoids `v_e` (with `v_e ≠ v₀`, `v_e ≠ v_p`),
then no common circuit can visit `v_e` in both its first and second halves (since splicing the
prefix `v₀ → v_e` of the first half with the suffix `v_e → v₀` of the second half produces a
non-plain outer cycle). -/
theorem not_mem_both_halves_of_outer_plain {W : Type*} [Quiver W] {v_e v₀ v_p : W}
    (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p)
    (hO_plain : ∀ o : OuterCycle v₀ v_p, v_e ∉ o.1.1.vertices)
    (cc : CommonCircuit v₀ v_p) : ¬ (v_e ∈ cc.1.1.vertices ∧ v_e ∈ cc.2.1.vertices) := by
  intro ⟨ha_mem, hb_mem⟩
  obtain ⟨a₁, a₂, ha_eq⟩ := cc.1.1.exists_eq_comp_of_mem_vertices ha_mem
  obtain ⟨b₁, b₂, hb_eq⟩ := cc.2.1.exists_eq_comp_of_mem_vertices hb_mem
  have ha₁_pos : 0 < a₁.length := by
    by_contra h0
    obtain rfl := Quiver.Path.eq_of_length_zero a₁ (by omega)
    exact hne_e0 rfl
  have ha₂_pos : 0 < a₂.length := by
    by_contra h0
    obtain rfl := Quiver.Path.eq_of_length_zero a₂ (by omega)
    exact hne_ep rfl
  have hb₁_pos : 0 < b₁.length := by
    by_contra h0
    obtain rfl := Quiver.Path.eq_of_length_zero b₁ (by omega)
    exact hne_ep.symm rfl
  have hb₂_pos : 0 < b₂.length := by
    by_contra h0
    obtain rfl := Quiver.Path.eq_of_length_zero b₂ (by omega)
    exact hne_e0.symm rfl
  have ha₁_drop_ne : a₁.vertices.dropLast ≠ [] := List.ne_nil_of_length_pos
    (by rw [List.length_dropLast, Quiver.Path.vertices_length]; omega)
  have hb₁_drop_ne : b₁.vertices.dropLast ≠ [] := List.ne_nil_of_length_pos
    (by rw [List.length_dropLast, Quiver.Path.vertices_length]; omega)
  have ha_tail : (a₁.comp a₂).vertices.tail = a₁.vertices.dropLast.tail ++ a₂.vertices := by
    rw [Quiver.Path.vertices_comp, List.tail_append_of_ne_nil ha₁_drop_ne]
  have ha₁_tail : a₁.vertices.tail = a₁.vertices.dropLast.tail ++ [v_e] := by
    conv_lhs => rw [← a₁.dropLast_append_end_eq]
    rw [List.tail_append_of_ne_nil ha₁_drop_ne]
  have hv0_a1 : v₀ ∉ a₁.vertices.tail := by
    have ha := cc.1.2.1
    rw [ha_eq, ha_tail, List.mem_append, not_or] at ha
    rw [ha₁_tail, List.mem_append, List.mem_singleton, not_or]
    exact ⟨ha.1, hne_e0.symm⟩
  have hvp_a1 : v_p ∉ a₁.vertices.dropLast := by
    have ha := cc.1.2.2
    rw [ha_eq, Quiver.Path.vertices_comp,
      List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil a₂),
      List.mem_append, not_or] at ha
    exact ha.1
  have hv0_b2 : v₀ ∉ b₂.vertices.dropLast := by
    have hb := cc.2.2.2
    rw [hb_eq, Quiver.Path.vertices_comp,
      List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil b₂),
      List.mem_append, not_or] at hb
    exact hb.2
  have hvp_b2 : v_p ∉ b₂.vertices := by
    have hb := cc.2.2.1
    rw [hb_eq, Quiver.Path.vertices_comp, List.tail_append_of_ne_nil hb₁_drop_ne,
      List.mem_append, not_or] at hb
    exact hb.2
  have hp_pos : 0 < (a₁.comp b₂).length := by rw [Quiver.Path.length_comp]; omega
  have hv0_not : v₀ ∉ (a₁.comp b₂).vertices.tail.dropLast := by
    rw [mem_vertices_comp_tail_dropLast a₁ b₂ ha₁_pos hb₂_pos, not_or]
    exact ⟨hv0_a1, hv0_b2⟩
  have hvp_not : v_p ∉ (a₁.comp b₂).vertices := by
    rw [Quiver.Path.vertices_comp, List.mem_append, not_or]
    exact ⟨hvp_a1, hvp_b2⟩
  apply hO_plain ⟨⟨a₁.comp b₂, hp_pos, hv0_not⟩, hvp_not⟩
  rw [Quiver.Path.vertices_comp, List.mem_append]
  exact Or.inr (Quiver.Path.start_mem_vertices b₂)

end OuterPlainImpliesSingle

/-! ### Full Pseudo-Common-Node First-Return Equivalence -/

section PseudoEquivs

private abbrev WLV (V : Type*) [Quiver V] {v_e : V} (e₀ : v_e ⟶ v_e) := WithoutLoopVertex V e₀

variable {V : Type*} [Quiver V] [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]

private abbrev IC {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) := InnerCycle (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩
private abbrev OC {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) := OuterCycle (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩
private abbrev FH {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) := FirstHalf (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩
private abbrev SH {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) := SecondHalf (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩
private abbrev CC {v_e : V} (e₀ : v_e ⟶ v_e) (v₀ v_p : V) := CommonCircuit (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩
private abbrev WalkList {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ v_p : V} (L : List (IC e₀ v₀ v_p)) :=
  WeightedQuiver.listFirstReturnToWalk (⟨v_p⟩ : WLV V e₀) (L.map Subtype.val)

private lemma count_ve_eq_one_of_mem {α : Type*} [DecidableEq α] {x : α} {L : List α}
    (hmem : x ∈ L) (hle : L.count x ≤ 1) : L.count x = 1 :=
  Nat.le_antisymm hle (List.count_pos_iff.mpr hmem)

private lemma expandPath_cast {v_e : V} (e₀ : v_e ⟶ v_e) {a b : WLV V e₀}
    {p q : Quiver.Path a b} (h : p = q) (s : LoopSpec p) :
    expandPath e₀ q (cast (congrArg LoopSpec h) s) = expandPath e₀ p s := by
  subst h; rfl

private def loopSpecProdEquivUnit {v_e : V} {e₀ : v_e ⟶ v_e}
    {a₁ b₁ a₂ b₂ : WLV V e₀} (p : Quiver.Path a₁ b₁) (q : Quiver.Path a₂ b₂)
    (hp : (⟨v_e⟩ : WLV V e₀) ∉ p.vertices) (hq : (⟨v_e⟩ : WLV V e₀) ∉ q.vertices) :
    LoopSpec p × LoopSpec q ≃ Unit :=
  ((loopSpecEquivUnit p hp).prodCongr (loopSpecEquivUnit q hq)).trans (Equiv.prodPUnit Unit)

private lemma sumSpec_loopSpecProdEquivUnit {v_e : V} {e₀ : v_e ⟶ v_e}
    {a₁ b₁ a₂ b₂ : WLV V e₀} (p : Quiver.Path a₁ b₁) (q : Quiver.Path a₂ b₂)
    (hp : (⟨v_e⟩ : WLV V e₀) ∉ p.vertices) (hq : (⟨v_e⟩ : WLV V e₀) ∉ q.vertices)
    (sp : LoopSpec p × LoopSpec q) : sumSpec sp.1 + sumSpec sp.2 = 0 := by simp [hp, hq]

private def loopSpecProdEquivNat {v_e : V} {e₀ : v_e ⟶ v_e}
    {a₁ b₁ a₂ b₂ : WLV V e₀} (p : Quiver.Path a₁ b₁) (q : Quiver.Path a₂ b₂)
    (hp_cnt : p.vertices.count (⟨v_e⟩ : WLV V e₀) ≤ 1)
    (hq_cnt : q.vertices.count (⟨v_e⟩ : WLV V e₀) ≤ 1)
    (hnb : ¬ ((⟨v_e⟩ : WLV V e₀) ∈ p.vertices ∧ (⟨v_e⟩ : WLV V e₀) ∈ q.vertices))
    (hor : (⟨v_e⟩ : WLV V e₀) ∈ p.vertices ∨ (⟨v_e⟩ : WLV V e₀) ∈ q.vertices) :
    LoopSpec p × LoopSpec q ≃ ℕ :=
  if hp : (⟨v_e⟩ : WLV V e₀) ∈ p.vertices then
    ((loopSpecEquivNat p (count_ve_eq_one_of_mem hp hp_cnt)).prodCongr
      (loopSpecEquivUnit q fun hq' ↦ hnb ⟨hp, hq'⟩)).trans (Equiv.prodPUnit ℕ)
  else
    ((loopSpecEquivUnit p hp).prodCongr
      (loopSpecEquivNat q (count_ve_eq_one_of_mem (hor.resolve_left hp) hq_cnt))).trans
        (Equiv.punitProd ℕ)

private lemma sumSpec_loopSpecProdEquivNat_symm {v_e : V} {e₀ : v_e ⟶ v_e}
    {a₁ b₁ a₂ b₂ : WLV V e₀} (p : Quiver.Path a₁ b₁) (q : Quiver.Path a₂ b₂)
    (hp_cnt : p.vertices.count (⟨v_e⟩ : WLV V e₀) ≤ 1)
    (hq_cnt : q.vertices.count (⟨v_e⟩ : WLV V e₀) ≤ 1)
    (hnb : ¬ ((⟨v_e⟩ : WLV V e₀) ∈ p.vertices ∧ (⟨v_e⟩ : WLV V e₀) ∈ q.vertices))
    (hor : (⟨v_e⟩ : WLV V e₀) ∈ p.vertices ∨ (⟨v_e⟩ : WLV V e₀) ∈ q.vertices) (k : ℕ) :
    let sp := (loopSpecProdEquivNat p q hp_cnt hq_cnt hnb hor).symm k
    sumSpec sp.1 + sumSpec sp.2 = k := by
  dsimp only [loopSpecProdEquivNat]
  by_cases hp : (⟨v_e⟩ : WLV V e₀) ∈ p.vertices
  · have hnq : (⟨v_e⟩ : WLV V e₀) ∉ q.vertices := fun hq' ↦ hnb ⟨hp, hq'⟩
    simp [hp, hnq, sumSpec_loopSpecEquivNat_symm]
  · simp [hp, sumSpec_loopSpecEquivNat_symm]

private def expInnerEquiv {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hne_ep : v_e ≠ v_p) (hCN : HasCommonNode (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩) :
    ((r : IC e₀ v₀ v_p) × LoopSpec r.1.1) ≃
      PlainInnerCycle e₀ v₀ v_p ⊕ (NonPlainInnerCycle e₀ v₀ v_p × ℕ) where
  toFun x := if h : (⟨v_e⟩ : WLV V e₀) ∈ x.1.1.1.vertices then
    Sum.inr (⟨x.1, h⟩, loopSpecEquivNat x.1.1.1
      (count_ve_eq_one_of_mem h (count_ve_le_one_of_innerCycle hne_ep hCN x.1)) x.2)
    else Sum.inl ⟨x.1, h⟩
  invFun
    | Sum.inl r => ⟨r.1, (loopSpecEquivUnit r.1.1.1 r.2).symm ()⟩
    | Sum.inr (r, k) => ⟨r.1, (loopSpecEquivNat r.1.1.1
        (count_ve_eq_one_of_mem r.2 (count_ve_le_one_of_innerCycle hne_ep hCN r.1))).symm k⟩
  left_inv := fun ⟨r, sr⟩ ↦ by
    dsimp only
    by_cases h : (⟨v_e⟩ : WLV V e₀) ∈ r.1.1.vertices
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq ((loopSpecEquivUnit r.1.1 h).left_inv sr))
  right_inv y := by rcases y with ⟨_, hr⟩ | ⟨⟨_, hr⟩, _⟩ <;> simp [hr]

private lemma sumSpec_expInnerEquiv_symm {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hne_ep : v_e ≠ v_p) (hCN : HasCommonNode (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩)
    (y : PlainInnerCycle e₀ v₀ v_p ⊕ (NonPlainInnerCycle e₀ v₀ v_p × ℕ)) :
    sumSpec ((expInnerEquiv hne_ep hCN).symm y).2 =
      match y with | Sum.inl _ => 0 | Sum.inr (_, k) => k := by
  rcases y with ⟨r, hr⟩ | ⟨⟨r, _⟩, k⟩
  · exact sumSpec_eq_zero_of_notMem r.1.1 hr _
  · exact sumSpec_loopSpecEquivNat_symm r.1.1 _ k

private def expCommonCircuitEquiv {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hCN : HasCommonNode (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩)
    (hCC_single : ∀ cc : CC e₀ v₀ v_p,
      ¬ ((⟨v_e⟩ : WLV V e₀) ∈ cc.1.1.vertices ∧ (⟨v_e⟩ : WLV V e₀) ∈ cc.2.1.vertices)) :
    ((cc : CC e₀ v₀ v_p) × (LoopSpec cc.1.1 × LoopSpec cc.2.1)) ≃
      PlainCommonCircuit e₀ v₀ v_p ⊕ (NonPlainCommonCircuit e₀ v₀ v_p × ℕ) where
  toFun x :=
    if h : (⟨v_e⟩ : WLV V e₀) ∈ x.1.1.1.vertices ∨ (⟨v_e⟩ : WLV V e₀) ∈ x.1.2.1.vertices then
      Sum.inr (⟨x.1, h⟩, loopSpecProdEquivNat x.1.1.1 x.1.2.1
        (count_ve_le_one_of_firstHalf hCN x.1.1) (count_ve_le_one_of_secondHalf hCN x.1.2)
        (hCC_single x.1) h x.2)
    else Sum.inl ⟨x.1, not_or.mp h⟩
  invFun
    | Sum.inl cc => ⟨cc.1, (loopSpecProdEquivUnit cc.1.1.1 cc.1.2.1 cc.2.1 cc.2.2).symm ()⟩
    | Sum.inr (cc, k) => ⟨cc.1, (loopSpecProdEquivNat cc.1.1.1 cc.1.2.1
        (count_ve_le_one_of_firstHalf hCN cc.1.1) (count_ve_le_one_of_secondHalf hCN cc.1.2)
        (hCC_single cc.1) cc.2).symm k⟩
  left_inv := fun ⟨cc, sp⟩ ↦ by
    dsimp only
    by_cases h : (⟨v_e⟩ : WLV V e₀) ∈ cc.1.1.vertices ∨ (⟨v_e⟩ : WLV V e₀) ∈ cc.2.1.vertices
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hn := not_or.mp h
      exact Sigma.ext rfl (heq_of_eq ((loopSpecProdEquivUnit cc.1.1 cc.2.1 hn.1 hn.2).left_inv sp))
  right_inv y := by rcases y with ⟨_, hcc⟩ | ⟨⟨_, hcc⟩, _⟩ <;> simp [hcc]

private lemma sumSpec_expCommonCircuitEquiv_symm {v_e : V} {e₀ : v_e ⟶ v_e} {v₀ v_p : V}
    (hCN : HasCommonNode (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩)
    (hCC_single : ∀ cc : CC e₀ v₀ v_p,
      ¬ ((⟨v_e⟩ : WLV V e₀) ∈ cc.1.1.vertices ∧ (⟨v_e⟩ : WLV V e₀) ∈ cc.2.1.vertices))
    (y : PlainCommonCircuit e₀ v₀ v_p ⊕ (NonPlainCommonCircuit e₀ v₀ v_p × ℕ)) :
    let sp := ((expCommonCircuitEquiv hCN hCC_single).symm y).2
    sumSpec sp.1 + sumSpec sp.2 = match y with | Sum.inl _ => 0 | Sum.inr (_, k) => k := by
  rcases y with ⟨cc, hcc⟩ | ⟨⟨cc, hcc⟩, k⟩
  · exact sumSpec_loopSpecProdEquivUnit cc.1.1 cc.2.1 hcc.1 hcc.2 _
  · exact sumSpec_loopSpecProdEquivNat_symm cc.1.1 cc.2.1 _ _ (hCC_single cc) hcc k

private def listEquiv {α β : Type*} (e : α ≃ β) : List α ≃ List β :=
  ⟨List.map e, List.map e.symm, fun _ ↦ by simp [List.map_map], fun _ ↦ by simp [List.map_map]⟩

private lemma pathLen_listFirstReturnToWalk_inner {W : Type*} [Quiver W]
    (G : WeightedQuiver W) {v₀ v_c : W} (L : List (InnerCycle v₀ v_c)) :
    G.pathLen (WeightedQuiver.listFirstReturnToWalk v_c (L.map Subtype.val)) =
      listLen (fun r : InnerCycle v₀ v_c ↦ G.pathLen r.1.1) L := by
  induction L <;> simp [*, WeightedQuiver.listFirstReturnToWalk_cons]

private lemma pathCombs_listFirstReturnToWalk_inner {W : Type*} [Quiver W]
    (G : WeightedQuiver W) {v₀ v_c : W} (L : List (InnerCycle v₀ v_c)) :
    G.pathCombs (WeightedQuiver.listFirstReturnToWalk v_c (L.map Subtype.val)) =
      listCombs (fun r : InnerCycle v₀ v_c ↦ G.pathCombs r.1.1) L := by
  induction L <;> simp [*, WeightedQuiver.listFirstReturnToWalk_cons]

private lemma listLen_map {α β : Type*} (f : α → β) (g : β → ℕ) (L : List α) :
    listLen g (L.map f) = listLen (fun a ↦ g (f a)) L := by induction L <;> simp [*]

private lemma listCombs_map {α β : Type*} (f : α → β) (g : β → ℕ) (L : List α) :
    listCombs g (L.map f) = listCombs (fun a ↦ g (f a)) L := by induction L <;> simp [*]

private lemma listLen_add {α : Type*} (f g : α → ℕ) (L : List α) :
    listLen f L + listLen g L = listLen (fun a ↦ f a + g a) L := by
  induction L with | nil => rfl | cons _ _ ih => simp [*, Nat.add_assoc, Nat.add_left_comm]

private lemma listCombs_add {α : Type*} (f g : α → ℕ) (L : List α) :
    listCombs f L + listCombs g L = listCombs (fun a ↦ f a + g a) L := by
  induction L with | nil => rfl | cons _ _ ih => simp [*, Nat.add_assoc, Nat.add_left_comm]

private lemma hCC_single_of_outer_plain {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ v_p : V}
    (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p)
    (hO_plain : ∀ o : OC e₀ v₀ v_p, (⟨v_e⟩ : WLV V e₀) ∉ o.1.1.vertices) :
    ∀ cc : CC e₀ v₀ v_p,
      ¬ ((⟨v_e⟩ : WLV V e₀) ∈ cc.1.1.vertices ∧ (⟨v_e⟩ : WLV V e₀) ∈ cc.2.1.vertices) :=
  not_mem_both_halves_of_outer_plain
    (fun h ↦ hne_e0 (congrArg WithoutLoopVertex.val h))
    (fun h ↦ hne_ep (congrArg WithoutLoopVertex.val h)) hO_plain

/-- Canonical bijection decomposing first-return cycles at `v₀` in `V` into plain outer cycles
and factored `(common circuit, inner cycle list)` pairs with explicit errant-loop multiplicities,
assuming all outer cycles avoid `v_e`. -/
noncomputable def firstReturnPseudoEquiv {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ v_p : V}
    (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p)
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices) :
    FirstReturnCycle v₀ ≃ OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ ⊕
      ((PlainCommonCircuit e₀ v₀ v_p ⊕ (NonPlainCommonCircuit e₀ v₀ v_p × ℕ)) ×
        List (PlainInnerCycle e₀ v₀ v_p ⊕ (NonPlainInnerCycle e₀ v₀ v_p × ℕ))) :=
  let eCN := firstReturnEquivOuterOrCommon (V := WLV V e₀) hCN.ne
  let e1 := firstReturnEquivLoopSpec e₀ hne_e0
  let e2 : ((c' : FirstReturnCycle (⟨v₀⟩ : WLV V e₀)) × LoopSpec c'.1) ≃
      ((z : OC e₀ v₀ v_p ⊕ (FH e₀ v₀ v_p × List (IC e₀ v₀ v_p) × SH e₀ v₀ v_p)) ×
        LoopSpec (eCN.symm z).1) :=
    ⟨fun ⟨c', s⟩ ↦ ⟨eCN c', cast (congrArg (fun u : FirstReturnCycle _ ↦ LoopSpec u.1)
        (eCN.left_inv c').symm) s⟩, fun ⟨z, s⟩ ↦ ⟨eCN.symm z, s⟩,
      fun ⟨c', s⟩ ↦ Sigma.ext (eCN.left_inv c') (cast_heq _ s),
      fun ⟨z, s⟩ ↦ Sigma.ext (eCN.right_inv z) (cast_heq _ s)⟩
  let hInl : ∀ o : OC e₀ v₀ v_p, (eCN.symm (Sum.inl o)).1 = o.1.1 :=
    fun o ↦ val_firstReturnEquivOuterOrCommon_symm_inl hCN.ne o
  let hInr : ∀ x : FH e₀ v₀ v_p × List (IC e₀ v₀ v_p) × SH e₀ v₀ v_p,
      (eCN.symm (Sum.inr x)).1 = x.1.1.comp ((WalkList e₀ x.2.1).comp x.2.2.1) :=
    fun x ↦ val_firstReturnEquivOuterOrCommon_symm_inr hCN.ne x
  let e3 : ((z : OC e₀ v₀ v_p ⊕ (FH e₀ v₀ v_p × List (IC e₀ v₀ v_p) × SH e₀ v₀ v_p)) ×
        LoopSpec (eCN.symm z).1) ≃
      ((o : OC e₀ v₀ v_p) × LoopSpec o.1.1) ⊕
      ((x : FH e₀ v₀ v_p × List (IC e₀ v₀ v_p) × SH e₀ v₀ v_p) ×
        LoopSpec (x.1.1.comp ((WalkList e₀ x.2.1).comp x.2.2.1))) :=
    ⟨fun | ⟨Sum.inl o, s⟩ => Sum.inl ⟨o, cast (congrArg LoopSpec (hInl o)) s⟩
         | ⟨Sum.inr x, s⟩ => Sum.inr ⟨x, cast (congrArg LoopSpec (hInr x)) s⟩,
      fun | Sum.inl ⟨o, s⟩ => ⟨Sum.inl o, cast (congrArg LoopSpec (hInl o).symm) s⟩
          | Sum.inr ⟨x, s⟩ => ⟨Sum.inr x, cast (congrArg LoopSpec (hInr x).symm) s⟩,
      fun | ⟨Sum.inl o, s⟩ => by simp
          | ⟨Sum.inr x, s⟩ => by simp,
      fun | Sum.inl ⟨o, s⟩ => by simp
          | Sum.inr ⟨x, s⟩ => by simp⟩
  let eOut : ((o : OC e₀ v₀ v_p) × LoopSpec o.1.1) ≃ OC e₀ v₀ v_p :=
    ⟨fun ⟨o, _⟩ ↦ o, fun o ↦ ⟨o, (loopSpecEquivUnit o.1.1 (hO_plain o)).symm ()⟩,
      fun ⟨o, s⟩ ↦ Sigma.ext rfl (heq_of_eq ((loopSpecEquivUnit o.1.1 (hO_plain o)).left_inv s)),
      fun _ ↦ rfl⟩
  let eSplit : ((x : FH e₀ v₀ v_p × List (IC e₀ v₀ v_p) × SH e₀ v₀ v_p) ×
        LoopSpec (x.1.1.comp ((WalkList e₀ x.2.1).comp x.2.2.1))) ≃
      ((cc : CC e₀ v₀ v_p) × (LoopSpec cc.1.1 × LoopSpec cc.2.1)) ×
      ((L : List (IC e₀ v₀ v_p)) × LoopSpec (WalkList e₀ L)) :=
    ⟨fun ⟨⟨a, L, b⟩, s⟩ ↦
        let p₁ := loopSpecCompEquiv hne_ep.symm a.1 ((WalkList e₀ L).comp b.1) s
        let p₂ := loopSpecCompEquiv hne_ep.symm (WalkList e₀ L) b.1 p₁.2
        (⟨(a, b), (p₁.1, p₂.2)⟩, ⟨L, p₂.1⟩),
      fun ⟨⟨⟨a, b⟩, ⟨sa, sb⟩⟩, ⟨L, sm⟩⟩ ↦
        ⟨(a, L, b), (loopSpecCompEquiv hne_ep.symm a.1 ((WalkList e₀ L).comp b.1)).symm
          (sa, (loopSpecCompEquiv hne_ep.symm (WalkList e₀ L) b.1).symm (sm, sb))⟩,
      fun ⟨⟨_, _, _⟩, _⟩ ↦ by simp, fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ by simp⟩
  let hCC_single := hCC_single_of_outer_plain e₀ hne_e0 hne_ep hO_plain
  let eMid := eSplit.trans (Equiv.prodCongr (expCommonCircuitEquiv hCN hCC_single)
    ((loopSpecListEquiv hne_ep).trans (listEquiv (expInnerEquiv hne_ep hCN))))
  e1.trans ((e2.trans e3).trans (Equiv.sumCongr eOut eMid))

private lemma firstReturnPseudoEquiv_symm_inl {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ v_p : V}
    (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p) (hCN : HasCommonNode (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OC e₀ v₀ v_p, (⟨v_e⟩ : WLV V e₀) ∉ o.1.1.vertices)
    (o : OC e₀ v₀ v_p) :
    ((firstReturnPseudoEquiv e₀ hne_e0 hne_ep hCN hO_plain).symm (Sum.inl o)).1 =
      expandPath e₀ o.1.1 ((loopSpecEquivUnit o.1.1 (hO_plain o)).symm ()) := by
  simp only [firstReturnPseudoEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_symm_mk, firstReturnEquivLoopSpec_symm_val]
  rw [expandPath_cast]
  exact (val_firstReturnEquivOuterOrCommon_symm_inl hCN.ne o).symm

private lemma firstReturnPseudoEquiv_symm_inr {v_e : V} (e₀ : v_e ⟶ v_e) {v₀ v_p : V}
    (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p) (hCN : HasCommonNode (⟨v₀⟩ : WLV V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OC e₀ v₀ v_p, (⟨v_e⟩ : WLV V e₀) ∉ o.1.1.vertices)
    (c : PlainCommonCircuit e₀ v₀ v_p ⊕ (NonPlainCommonCircuit e₀ v₀ v_p × ℕ))
    (L : List (PlainInnerCycle e₀ v₀ v_p ⊕ (NonPlainInnerCycle e₀ v₀ v_p × ℕ))) :
    let hCC_single := hCC_single_of_outer_plain e₀ hne_e0 hne_ep hO_plain
    let Lp := (loopSpecListEquiv hne_ep).symm (L.map (expInnerEquiv hne_ep hCN).symm)
    let cc := (expCommonCircuitEquiv hCN hCC_single).symm c
    ((firstReturnPseudoEquiv e₀ hne_e0 hne_ep hCN hO_plain).symm (Sum.inr (c, L))).1 =
      expandPath e₀ (cc.1.1.1.comp ((WalkList e₀ Lp.1).comp cc.1.2.1))
        ((loopSpecCompEquiv hne_ep.symm cc.1.1.1 _).symm (cc.2.1,
          (loopSpecCompEquiv hne_ep.symm _ cc.1.2.1).symm (Lp.2, cc.2.2))) := by
  intro hCC_single Lp cc
  simp only [firstReturnPseudoEquiv, listEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_fn_symm_mk, firstReturnEquivLoopSpec_symm_val]
  rw [expandPath_cast]
  exact (val_firstReturnEquivOuterOrCommon_symm_inr hCN.ne (cc.1.1, Lp.1, cc.1.2)).symm

/-- Path length and comb count of `(firstReturnPseudoEquiv ...).symm (Sum.inl o)`. -/
theorem firstReturnPseudoEquiv_symm_inl_weights (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p)
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    let x := ((firstReturnPseudoEquiv e₀ hne_e0 hne_ep hCN hO_plain).symm (Sum.inl o)).1
    G.pathLen x = (G.withoutLoop e₀).pathLen o.1.1 ∧
      G.pathCombs x = (G.withoutLoop e₀).pathCombs o.1.1 := by
  have heq := firstReturnPseudoEquiv_symm_inl e₀ hne_e0 hne_ep hCN hO_plain o
  exact ⟨by rw [heq, pathLen_expandPath, sumSpec_eq_zero_of_notMem o.1.1 (hO_plain o)]; simp,
    by rw [heq, pathCombs_expandPath, sumSpec_eq_zero_of_notMem o.1.1 (hO_plain o)]; simp⟩

/-- Path length and comb count of `(firstReturnPseudoEquiv ...).symm (Sum.inr (c, L))`. -/
theorem firstReturnPseudoEquiv_symm_inr_weights (G : WeightedQuiver V) {v_e : V}
    (e₀ : v_e ⟶ v_e) {v₀ v_p : V} (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p)
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (c : PlainCommonCircuit e₀ v₀ v_p ⊕ (NonPlainCommonCircuit e₀ v₀ v_p × ℕ))
    (L : List (PlainInnerCycle e₀ v₀ v_p ⊕ (NonPlainInnerCycle e₀ v₀ v_p × ℕ))) :
    let G' := G.withoutLoop e₀
    let x := ((firstReturnPseudoEquiv e₀ hne_e0 hne_ep hCN hO_plain).symm (Sum.inr (c, L))).1
    let lenC := Sum.elim (fun cc : PlainCommonCircuit e₀ v₀ v_p ↦
        G'.pathLen cc.1.1.1 + G'.pathLen cc.1.2.1)
      (fun p : NonPlainCommonCircuit e₀ v₀ v_p × ℕ ↦
        G'.pathLen p.1.1.1.1 + G'.pathLen p.1.1.2.1 + p.2 * G.len e₀)
    let combsC := Sum.elim (fun cc : PlainCommonCircuit e₀ v₀ v_p ↦
        G'.pathCombs cc.1.1.1 + G'.pathCombs cc.1.2.1)
      (fun p : NonPlainCommonCircuit e₀ v₀ v_p × ℕ ↦
        G'.pathCombs p.1.1.1.1 + G'.pathCombs p.1.1.2.1 + p.2 * G.combs e₀)
    let lenI := Sum.elim (fun r : PlainInnerCycle e₀ v₀ v_p ↦ G'.pathLen r.1.1.1)
      (fun p : NonPlainInnerCycle e₀ v₀ v_p × ℕ ↦ G'.pathLen p.1.1.1.1 + p.2 * G.len e₀)
    let combsI := Sum.elim (fun r : PlainInnerCycle e₀ v₀ v_p ↦ G'.pathCombs r.1.1.1)
      (fun p : NonPlainInnerCycle e₀ v₀ v_p × ℕ ↦ G'.pathCombs p.1.1.1.1 + p.2 * G.combs e₀)
    G.pathLen x = lenC c + listLen lenI L ∧
      G.pathCombs x = combsC c + listCombs combsI L := by
  intro G' x lenC combsC lenI combsI
  let hCC_single := hCC_single_of_outer_plain e₀ hne_e0 hne_ep hO_plain
  set Lexp := L.map (expInnerEquiv hne_ep hCN).symm
  set Lp := (loopSpecListEquiv hne_ep).symm Lexp
  set cc := (expCommonCircuitEquiv hCN hCC_single).symm c
  have hx := firstReturnPseudoEquiv_symm_inr e₀ hne_e0 hne_ep hCN hO_plain c L
  have hLp_fst : Lp.1 = Lexp.map Sigma.fst := fst_loopSpecListEquiv_symm hne_ep Lexp
  have hspec_c := sumSpec_expCommonCircuitEquiv_symm hCN hCC_single c
  change sumSpec cc.2.1 + sumSpec cc.2.2 = _ at hspec_c
  have hsum_s : sumSpec ((loopSpecCompEquiv hne_ep.symm cc.1.1.1 _).symm (cc.2.1,
      (loopSpecCompEquiv hne_ep.symm _ cc.1.2.1).symm (Lp.2, cc.2.2))) =
      sumSpec cc.2.1 + sumSpec cc.2.2 + listLen (fun y ↦ sumSpec y.2) Lexp := by
    rw [sumSpec_loopSpecCompEquiv_symm, sumSpec_loopSpecCompEquiv_symm,
      ← sumSpec_loopSpecListEquiv hne_ep Lp, (loopSpecListEquiv hne_ep).apply_symm_apply]
    ring
  have hmul : ∀ (k : ℕ) (M : List ((r : IC e₀ v₀ v_p) × LoopSpec r.1.1)),
      listLen (fun y ↦ sumSpec y.2) M * k = listLen (fun y ↦ sumSpec y.2 * k) M := fun k M ↦ by
    induction M <;> simp [*, Nat.add_mul]
  change x = _ at hx
  dsimp only [WalkList] at hx
  rw [hx]
  constructor
  · rw [pathLen_expandPath, G'.pathLen_comp, G'.pathLen_comp, hsum_s,
      pathLen_listFirstReturnToWalk_inner, hLp_fst, listLen_map]
    have hL : listLen (fun y ↦ G'.pathLen y.1.1.1) Lexp +
        listLen (fun y ↦ sumSpec y.2) Lexp * G.len e₀ = listLen lenI L := by
      rw [hmul, listLen_add]
      simp only [Lexp, listLen_map]
      congr 1; ext z
      rw [sumSpec_expInnerEquiv_symm hne_ep hCN z]
      rcases z with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> simp [expInnerEquiv, lenI, G']
    have hc : G'.pathLen cc.1.1.1 + G'.pathLen cc.1.2.1 +
        (sumSpec cc.2.1 + sumSpec cc.2.2) * G.len e₀ = lenC c := by
      rw [hspec_c]
      rcases c with ⟨⟨_, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _⟩, _⟩ <;>
        simp [cc, expCommonCircuitEquiv, lenC, G']
    rw [← hL, ← hc]
    ring
  · rw [pathCombs_expandPath, G'.pathCombs_comp, G'.pathCombs_comp, hsum_s,
      pathCombs_listFirstReturnToWalk_inner, hLp_fst, listCombs_map]
    have hlc : ∀ M : List ((r : IC e₀ v₀ v_p) × LoopSpec r.1.1),
        listLen (fun y ↦ sumSpec y.2 * G.combs e₀) M =
          listCombs (fun y ↦ sumSpec y.2 * G.combs e₀) M := fun M ↦ by
      induction M with
      | nil => rfl
      | cons _ _ ih => simp only [listLen_cons, listCombs_cons, ih]
    have hL : listCombs (fun y ↦ G'.pathCombs y.1.1.1) Lexp +
        listLen (fun y ↦ sumSpec y.2) Lexp * G.combs e₀ = listCombs combsI L := by
      rw [hmul, hlc, listCombs_add]
      simp only [Lexp, listCombs_map]
      congr 1; ext z
      rw [sumSpec_expInnerEquiv_symm hne_ep hCN z]
      rcases z with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> simp [expInnerEquiv, combsI, G']
    have hc : G'.pathCombs cc.1.1.1 + G'.pathCombs cc.1.2.1 +
        (sumSpec cc.2.1 + sumSpec cc.2.2) * G.combs e₀ = combsC c := by
      rw [hspec_c]
      rcases c with ⟨⟨_, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _⟩, _⟩ <;>
        simp [cc, expCommonCircuitEquiv, combsC, G']
    rw [← hL, ← hc]
    ring

end PseudoEquivs

end Papers.arxiv_2209_01377
