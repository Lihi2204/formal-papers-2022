module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.TerminalLogic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Neighborhood Similarity and Terminal-Graph Locality

This module formalizes Section 3.2 of Michael Lampis, *First Order Logic on Pathwidth Revisited
Again* (`arXiv:2210.09899`, `fopathwidth.tex:664–841`):

* Non-terminal-internal walks and radius-`r` balls `B_r^G(v)` (`fopathwidth.tex:685–691`).
* `r`-similarity `IsRSimilar` and radius monotonicity `IsRSimilar.mono` (,
  , `fopathwidth.tex:693–710`).
* The radius-`(2 ^ q - 1)` terminal-graph Hanf locality lemma `models_iff_of_isRSimilar_equiv` and
  its same-carrier and quantifier-instantiation corollaries (,
  `fopathwidth.tex:721–841`).
-/

public section

namespace Papers.arxiv_2210_09899

open FirstOrder Language Cslib.Logic.FO

/-! ### Section 3.2: Similar neighborhoods and locality (`fopathwidth.tex:664–841`) -/

/-- A walk `w : G.Walk u v` is *non-terminal-internal* if all its internal vertices lie in
`V \ T` (`fopathwidth.tex:689–691`). -/
def IsNonterminalInternalWalk {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ} (T : Fin k → V)
    {u v : V} (w : G.Walk u v) : Prop :=
  ∀ x ∈ w.support.tail.dropLast, x ∉ terminalSet T

/-- The length-`0` walk is always non-terminal-internal. -/
@[simp]
theorem isNonterminalInternalWalk_nil {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    (T : Fin k → V) (v : V) : IsNonterminalInternalWalk T (.nil : G.Walk v v) := by
  simp [IsNonterminalInternalWalk]

/-- Single-step characterization of `IsNonterminalInternalWalk`. -/
theorem isNonterminalInternalWalk_cons_iff {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {u y v : V} {h : G.Adj u y} {w : G.Walk y v} :
    IsNonterminalInternalWalk T (.cons h w) ↔
      (w.Nil ∨ (y ∉ terminalSet T ∧ IsNonterminalInternalWalk T w)) := by
  cases w with
  | nil => simp [IsNonterminalInternalWalk]
  | cons h' w' =>
    simp only [IsNonterminalInternalWalk, _root_.SimpleGraph.Walk.support_cons, List.tail_cons,
      _root_.SimpleGraph.Walk.not_nil_cons, false_or]
    rw [List.dropLast_cons_of_ne_nil (_root_.SimpleGraph.Walk.support_ne_nil _)]
    simp only [List.mem_cons]
    exact ⟨fun hall ↦ ⟨hall y (Or.inl rfl), fun x hx ↦ hall x (Or.inr hx)⟩,
      fun ⟨hy, hrest⟩ x hx ↦ hx.elim (fun heq ↦ heq ▸ hy) (hrest x)⟩

/-- Every vertex on a non-terminal-internal walk `w : G.Walk v u` is itself reachable from `v`
by a non-terminal-internal walk of length at most `w.length`. -/
theorem exists_prefix_of_mem_support {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {v u z : V} {w : G.Walk v u} (hw : IsNonterminalInternalWalk T w)
    (hz : z ∈ w.support) :
    ∃ w' : G.Walk v z, w'.length ≤ w.length ∧ IsNonterminalInternalWalk T w' := by
  induction w with
  | @nil a =>
    simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨.nil, le_rfl, isNonterminalInternalWalk_nil T _⟩
  | @cons a b c hab w' ih =>
    simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨.nil, Nat.zero_le _, isNonterminalInternalWalk_nil T _⟩
    · rcases isNonterminalInternalWalk_cons_iff.mp hw with hnil | ⟨hb, hw'⟩
      · cases w' with
        | nil =>
          simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
          subst hz'
          exact ⟨.cons hab .nil, le_rfl, by simp [IsNonterminalInternalWalk]⟩
        | cons _ _ => cases hnil
      · obtain ⟨p, hplen, hp⟩ := ih hw' hz'
        refine ⟨.cons hab p, Nat.succ_le_succ hplen,
          isNonterminalInternalWalk_cons_iff.mpr ?_⟩
        cases p with
        | nil => exact Or.inl _root_.SimpleGraph.Walk.Nil.nil
        | cons _ _ => exact Or.inr ⟨hb, hp⟩

/-- Concatenating two non-terminal-internal walks across a non-terminal midpoint yields a
non-terminal-internal walk. -/
theorem IsNonterminalInternalWalk.append {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {u y v : V} {w₁ : G.Walk u y} {w₂ : G.Walk y v}
    (h₁ : IsNonterminalInternalWalk T w₁) (h₂ : IsNonterminalInternalWalk T w₂)
    (hy : y ∉ terminalSet T) : IsNonterminalInternalWalk T (w₁.append w₂) := by
  induction w₁ with
  | nil => simpa using h₂
  | @cons a b _ hab w₁' ih =>
    rw [_root_.SimpleGraph.Walk.cons_append, isNonterminalInternalWalk_cons_iff]
    rcases isNonterminalInternalWalk_cons_iff.mp h₁ with hnil | ⟨hb, hw₁'⟩
    · cases w₁' with
      | nil =>
        cases w₂ with
        | nil => exact Or.inl _root_.SimpleGraph.Walk.Nil.nil
        | cons _ _ => exact Or.inr ⟨hy, h₂⟩
      | cons _ _ => cases hnil
    · exact Or.inr ⟨hb, ih hw₁' h₂ hy⟩

/-- Reversing a non-terminal-internal walk preserves `IsNonterminalInternalWalk`. -/
theorem IsNonterminalInternalWalk.reverse {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {u v : V} {w : G.Walk u v} (hw : IsNonterminalInternalWalk T w) :
    IsNonterminalInternalWalk T w.reverse := by
  intro x hx
  rw [_root_.SimpleGraph.Walk.support_reverse] at hx
  have hrev : ∀ (l : List V), l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
    intro l
    cases l with
    | nil => simp
    | cons a ls =>
      induction ls using List.reverseRecOn with
      | nil => simp
      | append_singleton mid b _ => simp
  rw [hrev, List.mem_reverse] at hx
  exact hw x hx

/-- When both endpoints `u, v` are non-terminals, a walk is non-terminal-internal iff every
vertex in its support is non-terminal. -/
theorem isNonterminalInternalWalk_iff_forall_support {V : Type*} {G : _root_.SimpleGraph V}
    {k : ℕ} {T : Fin k → V} {u v : V} (hu : u ∉ terminalSet T) (hv : v ∉ terminalSet T)
    (w : G.Walk u v) :
    IsNonterminalInternalWalk T w ↔ ∀ x ∈ w.support, x ∉ terminalSet T := by
  induction w with
  | nil =>
    simp [IsNonterminalInternalWalk, hu]
  | @cons a b c hab w' ih =>
    rw [isNonterminalInternalWalk_cons_iff]
    cases w' with
    | nil =>
      simp only [_root_.SimpleGraph.Walk.Nil.nil, true_or, _root_.SimpleGraph.Walk.support_cons,
        _root_.SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, true_iff]
      rintro x (rfl | rfl)
      · exact hu
      · exact hv
    | cons h' w'' =>
      simp only [_root_.SimpleGraph.Walk.not_nil_cons, false_or]
      constructor
      · rintro ⟨hb, hrest⟩
        have hall := (ih hb hv).mp hrest
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu
        · exact hall x hx'
      · intro hall
        have hb : b ∉ terminalSet T := hall b (List.mem_cons_of_mem a List.mem_cons_self)
        exact ⟨hb, (ih hb hv).mpr fun x hx ↦ hall x (List.mem_cons_of_mem a hx)⟩

/-- Reachability by a non-terminal-internal walk of length at most `r` is equivalent to
reachability by a simple path (`w.IsPath`) of length at most `r` with non-terminal internal
vertices (`fopathwidth.tex:689–691`). -/
theorem exists_isNonterminalInternalPath_iff {V : Type*}
    (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V) (r : ℕ) (v u : V) :
    (∃ p : G.Walk v u, p.IsPath ∧ p.length ≤ r ∧ IsNonterminalInternalWalk T p) ↔
      (∃ w : G.Walk v u, w.length ≤ r ∧ IsNonterminalInternalWalk T w) := by
  classical
  refine ⟨fun ⟨p, _, hlen, hp⟩ ↦ ⟨p, hlen, hp⟩, fun ⟨w, hlen, hw⟩ ↦ ?_⟩
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans hlen, ?_⟩
  have hmem_internal : ∀ {a b : V} (q : G.Walk a b) {x : V},
      x ∈ q.support → x ≠ a → x ≠ b → x ∈ q.support.tail.dropLast := by
    intro a b q x hx hxa hxb
    cases q with
    | nil =>
      simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact absurd hx hxa
    | cons _ q' =>
      simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hx ⊢
      have hxq : x ∈ q'.support := hx.resolve_left hxa
      have hlast : q'.support.getLast q'.support_ne_nil = b := q'.getLast_support
      exact List.mem_dropLast_of_mem_of_ne_getLast hxq (hlast.symm ▸ hxb)
  intro x hx
  have hnd : w.bypass.support.Nodup := w.bypass_isPath.support_nodup
  cases hbp : w.bypass with
  | nil => simp [hbp] at hx
  | @cons _ y _ _ q =>
    rw [hbp] at hx hnd
    simp only [_root_.SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hx hnd
    have hxq : x ∈ q.support := List.dropLast_subset _ hx
    have hxv : x ≠ v := fun heq ↦ hnd.1 (heq ▸ hxq)
    have hxu : x ≠ u := by
      have hnd2 := hnd.2
      rw [← List.dropLast_append_getLast q.support_ne_nil, q.getLast_support] at hnd2
      exact (List.nodup_append.mp hnd2).2.2 x hx u (List.mem_singleton.mpr rfl)
    have hxw : x ∈ w.support := w.support_bypass_subset_support (by simp [hbp, hxq])
    exact hw x (hmem_internal w hxw hxv hxu)

/-- Auxiliary reachability set `V'` of vertices reachable from `v` via a non-terminal-internal
walk of length at most `r` (`fopathwidth.tex:689–691`). -/
@[expose]
def nonterminalReachSet {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (r : ℕ) (v : V) : Set V :=
  {u : V | ∃ w : G.Walk v u, w.length ≤ r ∧ IsNonterminalInternalWalk T w}

/-- Membership characterization of `nonterminalReachSet`. -/
@[simp]
theorem mem_nonterminalReachSet_iff {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {r : ℕ} {v u : V} :
    u ∈ nonterminalReachSet G T r v ↔
      ∃ w : G.Walk v u, w.length ≤ r ∧ IsNonterminalInternalWalk T w := Iff.rfl

/-- Vertex set `T ∪ V'` of the radius-`r` non-terminal-internal ball `B_r^G(v)`
(Definition, `fopathwidth.tex:685–691`). -/
@[expose]
def nonterminalBallSet {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (r : ℕ) (v : V) : Set V :=
  terminalSet T ∪ nonterminalReachSet G T r v

/-- Membership characterization of `nonterminalBallSet`. -/
theorem mem_nonterminalBallSet_iff {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {r : ℕ} {v u : V} :
    u ∈ nonterminalBallSet G T r v ↔
      u ∈ terminalSet T ∨ ∃ w : G.Walk v u, w.length ≤ r ∧ IsNonterminalInternalWalk T w := Iff.rfl

/-- The `k`-terminal induced subgraph `B_r^G(v) = G[T ∪ V']`
(Definition, `fopathwidth.tex:685–691`). -/
@[expose]
def nonterminalBall {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (r : ℕ) (v : V) : _root_.SimpleGraph (nonterminalBallSet G T r v) :=
  G.induce (nonterminalBallSet G T r v)

/-- Terminal labeling `𝒯` of `B_r^G(v)` (`fopathwidth.tex:688–689`). -/
def nonterminalBallTerminals {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (r : ℕ) (v : V) (i : Fin k) : nonterminalBallSet G T r v :=
  ⟨T i, Or.inl ⟨i, rfl⟩⟩

/-- Underlying vertex of `nonterminalBallTerminals`. -/
@[simp]
theorem nonterminalBallTerminals_val {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ}
    (T : Fin k → V) (r : ℕ) (v : V) (i : Fin k) :
    (nonterminalBallTerminals G T r v i).val = T i := by
  simp [nonterminalBallTerminals]

/-- The center vertex `v` inside `B_r^G(v)`. -/
def nonterminalBallCenter {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (r : ℕ) (v : V) : nonterminalBallSet G T r v :=
  ⟨v, Or.inr ⟨.nil, Nat.zero_le r, isNonterminalInternalWalk_nil T v⟩⟩

/-- Underlying vertex of `nonterminalBallCenter`. -/
@[simp]
theorem nonterminalBallCenter_val {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ}
    (T : Fin k → V) (r : ℕ) (v : V) :
    (nonterminalBallCenter G T r v).val = v := by
  simp [nonterminalBallCenter]

/-- Every vertex belongs to its own `nonterminalBallSet`. -/
theorem mem_nonterminalBallSet_self {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ}
    (T : Fin k → V) (r : ℕ) (v : V) : v ∈ nonterminalBallSet G T r v :=
  (nonterminalBallCenter G T r v).2

/-- At radius `r = 0`, `nonterminalBallSet G T 0 v = T ∪ {v}` (`fopathwidth.tex:702–704`). -/
theorem nonterminalBallSet_zero {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (v : V) : nonterminalBallSet G T 0 v = terminalSet T ∪ {v} := by
  ext u
  simp only [mem_nonterminalBallSet_iff, Set.mem_union, Set.mem_singleton_iff]
  refine or_congr_right ⟨fun ⟨w, hlen, _⟩ ↦ ?_, ?_⟩
  · cases w with
    | nil => rfl
    | cons _ _ => simp at hlen
  · rintro rfl
    exact ⟨.nil, le_rfl, isNonterminalInternalWalk_nil T _⟩

/-- Monotonicity of `nonterminalBallSet` in the radius `r`. -/
theorem nonterminalBallSet_mono {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    {r' r : ℕ} (hr : r' ≤ r) (v : V) :
    nonterminalBallSet G T r' v ⊆ nonterminalBallSet G T r v := by
  rintro u (hu | ⟨w, hlen, hw⟩)
  · exact Or.inl hu
  · exact Or.inr ⟨w, hlen.trans hr, hw⟩

/-- For a non-terminal center `v ∉ T`, membership of `u` in `B_r^G(v)` means `u ∈ T` or `u` is
reachable from `v` by a walk of length at most `r` lying entirely in `V \ T`. -/
theorem mem_nonterminalBallSet_of_notMem {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {r : ℕ} {v u : V} (hv : v ∉ terminalSet T) :
    u ∈ nonterminalBallSet G T r v ↔
      u ∈ terminalSet T ∨
        (∃ w : G.Walk v u, w.length ≤ r ∧ ∀ x ∈ w.support, x ∉ terminalSet T) := by
  by_cases hu : u ∈ terminalSet T
  · exact iff_of_true (Or.inl hu) (Or.inl hu)
  · simp only [mem_nonterminalBallSet_iff, hu, false_or]
    exact exists_congr fun w ↦ and_congr_right fun _ ↦
      isNonterminalInternalWalk_iff_forall_support hv hu w

/-- **Definition (, `fopathwidth.tex:693–698`)**: `v₁ ∈ V₁` is `r`-*similar*
to `v₂ ∈ V₂` if there exists a terminal-respecting isomorphism `B_r^{G₁}(v₁) ≃g B_r^{G₂}(v₂)`
mapping `v₁` to `v₂`. -/
@[expose]
def IsRSimilar {V₁ V₂ : Type*} (G₁ : _root_.SimpleGraph V₁) {k : ℕ} (T₁ : Fin k → V₁)
    (G₂ : _root_.SimpleGraph V₂) (T₂ : Fin k → V₂) (r : ℕ) (v₁ : V₁) (v₂ : V₂) : Prop :=
  ∃ f : nonterminalBall G₁ T₁ r v₁ ≃g nonterminalBall G₂ T₂ r v₂,
    IsTerminalIso _ (nonterminalBallTerminals G₁ T₁ r v₁)
      _ (nonterminalBallTerminals G₂ T₂ r v₂) f ∧
    f (nonterminalBallCenter G₁ T₁ r v₁) = nonterminalBallCenter G₂ T₂ r v₂

/-- Reflexivity of `IsRSimilar` (`fopathwidth.tex:700–702`). -/
theorem IsRSimilar.refl {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (r : ℕ) (v : V) : IsRSimilar G T G T r v v :=
  ⟨_root_.SimpleGraph.Iso.refl, IsTerminalIso.refl _ _, rfl⟩

/-- Symmetry of `IsRSimilar` (`fopathwidth.tex:700–702`). -/
theorem IsRSimilar.symm {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂} {r : ℕ}
    {v₁ : V₁} {v₂ : V₂} (h : IsRSimilar G₁ T₁ G₂ T₂ r v₁ v₂) :
    IsRSimilar G₂ T₂ G₁ T₁ r v₂ v₁ := by
  obtain ⟨f, hfT, hfv⟩ := h
  exact ⟨f.symm, hfT.symm, by rw [← hfv, f.symm_apply_apply]⟩

/-- Transitivity of `IsRSimilar` (`fopathwidth.tex:700–702`). -/
theorem IsRSimilar.trans {V₁ V₂ V₃ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {G₃ : _root_.SimpleGraph V₃} {k : ℕ}
    {T₁ : Fin k → V₁} {T₂ : Fin k → V₂} {T₃ : Fin k → V₃} {r : ℕ}
    {v₁ : V₁} {v₂ : V₂} {v₃ : V₃}
    (h12 : IsRSimilar G₁ T₁ G₂ T₂ r v₁ v₂) (h23 : IsRSimilar G₂ T₂ G₃ T₃ r v₂ v₃) :
    IsRSimilar G₁ T₁ G₃ T₃ r v₁ v₃ := by
  obtain ⟨f, hfT, hfv⟩ := h12
  obtain ⟨g, hgT, hgv⟩ := h23
  exact ⟨f.trans g, hfT.trans hgT, by simp [hfv, hgv]⟩

/-- Restricting an induced-subgraph isomorphism `G₁[B₁] ≃g G₂[B₂]` to invariant subsets
`A₁ ⊆ B₁` and `A₂ ⊆ B₂` yields an isomorphism `G₁[A₁] ≃g G₂[A₂]`. -/
def restrictIsoOnSets {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {A₁ B₁ : Set V₁} {A₂ B₂ : Set V₂}
    (hA₁ : A₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂) (f : G₁.induce B₁ ≃g G₂.induce B₂)
    (hfwd : ∀ x (hx : x ∈ A₁), (f ⟨x, hA₁ hx⟩).val ∈ A₂)
    (hbwd : ∀ y (hy : y ∈ A₂), (f.symm ⟨y, hA₂ hy⟩).val ∈ A₁) :
    G₁.induce A₁ ≃g G₂.induce A₂ where
  toFun x := ⟨(f ⟨x.val, hA₁ x.2⟩).val, hfwd x.val x.2⟩
  invFun y := ⟨(f.symm ⟨y.val, hA₂ y.2⟩).val, hbwd y.val y.2⟩
  left_inv x := Subtype.ext <| by simp
  right_inv y := Subtype.ext <| by simp
  map_rel_iff' {x₁ x₂} :=
    @_root_.SimpleGraph.Iso.map_adj_iff _ _ (G₁.induce B₁) (G₂.induce B₂) f
      ⟨x₁.val, hA₁ x₁.2⟩ ⟨x₂.val, hA₁ x₂.2⟩

@[simp]
private lemma restrictIsoOnSets_val {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {A₁ B₁ : Set V₁} {A₂ B₂ : Set V₂}
    (hA₁ : A₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂) (f : G₁.induce B₁ ≃g G₂.induce B₂)
    (hfwd : ∀ x (hx : x ∈ A₁), (f ⟨x, hA₁ hx⟩).val ∈ A₂)
    (hbwd : ∀ y (hy : y ∈ A₂), (f.symm ⟨y, hA₂ hy⟩).val ∈ A₁) (x : A₁) :
    (restrictIsoOnSets hA₁ hA₂ f hfwd hbwd x).val = (f ⟨x.val, hA₁ x.2⟩).val := rfl

/-- Image of a non-terminal-internal walk inside `B_r^{G₁}(v₁)` along a terminal-respecting
isomorphism `f : B_r^{G₁}(v₁) ≃g B_r^{G₂}(v₂)`. -/
private lemma map_ball_walk {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k r : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {v₁ : V₁} {v₂ : V₂}
    (f : nonterminalBall G₁ T₁ r v₁ ≃g nonterminalBall G₂ T₂ r v₂)
    (hfT : IsTerminalIso _ (nonterminalBallTerminals G₁ T₁ r v₁)
      _ (nonterminalBallTerminals G₂ T₂ r v₂) f)
    {a b : V₁} (w : G₁.Walk a b)
    (hsub : ∀ z ∈ w.support, z ∈ nonterminalBallSet G₁ T₁ r v₁) :
    ∃ w' : G₂.Walk
        (f ⟨a, hsub a w.start_mem_support⟩).val (f ⟨b, hsub b w.end_mem_support⟩).val,
      w'.length = w.length ∧
      (∀ y ∈ w'.support, ∃ (z : V₁) (hz : z ∈ w.support),
        y = (f ⟨z, hsub z hz⟩).val) ∧
      (IsNonterminalInternalWalk T₁ w → IsNonterminalInternalWalk T₂ w') := by
  have hnotT {z : V₁} (hz : z ∈ nonterminalBallSet G₁ T₁ r v₁) (hzT : z ∉ terminalSet T₁) :
      (f ⟨z, hz⟩).val ∉ terminalSet T₂ := by
    rintro ⟨i, hi⟩
    have hft : (f (nonterminalBallTerminals G₁ T₁ r v₁ i)).val = T₂ i :=
      congrArg Subtype.val (hfT i)
    have heq : f ⟨z, hz⟩ = f (nonterminalBallTerminals G₁ T₁ r v₁ i) :=
      Subtype.ext (hi.symm.trans hft.symm)
    exact hzT ⟨i, (congrArg Subtype.val (f.injective heq)).symm⟩
  induction w with
  | @nil a =>
    refine ⟨.nil, rfl, fun y hy ↦ ?_, fun _ ↦ isNonterminalInternalWalk_nil T₂ _⟩
    simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
    exact ⟨a, by simp, hy⟩
  | @cons a c b hac w₁ ih =>
    have hsub₁ : ∀ z ∈ w₁.support, z ∈ nonterminalBallSet G₁ T₁ r v₁ :=
      fun z hz ↦ hsub z (by simp [hz])
    obtain ⟨w₁', hlen₁, hsup₁, hint₁⟩ := ih hsub₁
    have hac' : G₂.Adj (f ⟨a, hsub a (by simp)⟩).val (f ⟨c, hsub₁ c w₁.start_mem_support⟩).val :=
      f.map_adj_iff.mpr hac
    refine ⟨.cons hac' w₁', by simp [hlen₁], ?_, ?_⟩
    · intro y hy
      simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hsup₁ y hy'
        exact ⟨z, by simp [hz], rfl⟩
    · intro hw
      rw [isNonterminalInternalWalk_cons_iff] at hw ⊢
      rcases hw with hnil | ⟨hc, hw₁⟩
      · cases w₁ with
        | nil =>
          cases w₁' with
          | nil => exact Or.inl _root_.SimpleGraph.Walk.Nil.nil
          | cons _ _ => simp at hlen₁
        | cons _ _ => cases hnil
      · exact Or.inr ⟨hnotT (hsub₁ c w₁.start_mem_support) hc, hint₁ hw₁⟩

/-- Forward mapping of sub-balls under a larger-radius ball isomorphism. -/
private lemma ball_map_mem_mono {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k r' r : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {v₁ : V₁} {v₂ : V₂} (hr : r' ≤ r)
    (g : nonterminalBall G₁ T₁ r v₁ ≃g nonterminalBall G₂ T₂ r v₂)
    (hgT : IsTerminalIso _ (nonterminalBallTerminals G₁ T₁ r v₁)
      _ (nonterminalBallTerminals G₂ T₂ r v₂) g)
    (hgv : g (nonterminalBallCenter G₁ T₁ r v₁) = nonterminalBallCenter G₂ T₂ r v₂)
    (x : V₁) (hx : x ∈ nonterminalBallSet G₁ T₁ r' v₁) :
    (g ⟨x, nonterminalBallSet_mono G₁ T₁ hr v₁ hx⟩).val ∈ nonterminalBallSet G₂ T₂ r' v₂ := by
  rcases hx with ⟨i, rfl⟩ | ⟨w, hlen, hw⟩
  · have hgi : (g (nonterminalBallTerminals G₁ T₁ r v₁ i)).val = T₂ i :=
      congrArg Subtype.val (hgT i)
    exact Or.inl ⟨i, hgi.symm⟩
  · have hsub : ∀ z ∈ w.support, z ∈ nonterminalBallSet G₁ T₁ r v₁ := fun z hz ↦ by
      obtain ⟨p, hpl, hp⟩ := exists_prefix_of_mem_support hw hz
      exact Or.inr ⟨p, hpl.trans (hlen.trans hr), hp⟩
    obtain ⟨w', hlen', _, hint'⟩ := map_ball_walk g hgT w hsub
    have hstart : (g ⟨v₁, hsub v₁ w.start_mem_support⟩).val = v₂ :=
      congrArg Subtype.val hgv
    refine Or.inr ⟨w'.copy hstart rfl, by simp [hlen', hlen], ?_⟩
    intro z hz
    rw [_root_.SimpleGraph.Walk.support_copy] at hz
    exact hint' hw z hz

/-- **Observation (, `fopathwidth.tex:707–710`)**: If `v₁` and `v₂` are
`r`-similar, then for every `r' ≤ r`, `v₁` and `v₂` are `r'`-similar. -/
theorem IsRSimilar.mono {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {r' r : ℕ} {v₁ : V₁} {v₂ : V₂} (h : IsRSimilar G₁ T₁ G₂ T₂ r v₁ v₂) (hr : r' ≤ r) :
    IsRSimilar G₁ T₁ G₂ T₂ r' v₁ v₂ := by
  obtain ⟨f, hfT, hfv⟩ := h
  have hfv_symm : f.symm (nonterminalBallCenter G₂ T₂ r v₂) = nonterminalBallCenter G₁ T₁ r v₁ := by
    rw [← hfv, f.symm_apply_apply]
  refine ⟨restrictIsoOnSets (nonterminalBallSet_mono G₁ T₁ hr v₁)
      (nonterminalBallSet_mono G₂ T₂ hr v₂) f
      (ball_map_mem_mono hr f hfT hfv) (ball_map_mem_mono hr f.symm hfT.symm hfv_symm),
    fun i ↦ Subtype.ext <| by
      exact (congrArg Subtype.val (hfT i)).trans (nonterminalBallTerminals_val _ _ _ _ _),
    Subtype.ext <| by
      exact (congrArg Subtype.val hfv).trans (nonterminalBallCenter_val _ _ _ _)⟩

/-- Sub-ball restriction along a `(2 * r' + 1)`-similarity (`fopathwidth.tex:814–823`). -/
private lemma isRSimilar_of_close {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k r' : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∉ terminalSet T₁) (hv₂ : v₂ ∉ terminalSet T₂)
    (f : nonterminalBall G₁ T₁ (2 * r' + 1) v₁ ≃g nonterminalBall G₂ T₂ (2 * r' + 1) v₂)
    (hfT : IsTerminalIso _ (nonterminalBallTerminals G₁ T₁ (2 * r' + 1) v₁)
      _ (nonterminalBallTerminals G₂ T₂ (2 * r' + 1) v₂) f)
    (hfv : f (nonterminalBallCenter G₁ T₁ (2 * r' + 1) v₁) =
      nonterminalBallCenter G₂ T₂ (2 * r' + 1) v₂)
    {u : V₁} (huT : u ∉ terminalSet T₁)
    (hu_close : ∃ p : G₁.Walk v₁ u, p.length ≤ r' + 1 ∧ ∀ x ∈ p.support, x ∉ terminalSet T₁) :
    have hu_mem : u ∈ nonterminalBallSet G₁ T₁ (2 * r' + 1) v₁ :=
      (mem_nonterminalBallSet_of_notMem hv₁).mpr
        (Or.inr (let ⟨p, _, hp⟩ := hu_close; ⟨p, by omega, hp⟩))
    (f ⟨u, hu_mem⟩).val ∉ terminalSet T₂ ∧
    (∃ q : G₂.Walk v₂ (f ⟨u, hu_mem⟩).val,
      q.length ≤ r' + 1 ∧ ∀ y ∈ q.support, y ∉ terminalSet T₂) ∧
    IsRSimilar G₁ T₁ G₂ T₂ r' u (f ⟨u, hu_mem⟩).val ∧
    (u ≠ v₁ → IsRSimilar G₁ (Fin.snoc T₁ v₁) G₂ (Fin.snoc T₂ v₂) r' u (f ⟨u, hu_mem⟩).val) := by
  let r := 2 * r' + 1
  have hnotT₁ {z : V₁} (hz : z ∈ nonterminalBallSet G₁ T₁ r v₁) (hzT : z ∉ terminalSet T₁) :
      (f ⟨z, hz⟩).val ∉ terminalSet T₂ := by
    rintro ⟨i, hi⟩
    have hft : (f (nonterminalBallTerminals G₁ T₁ r v₁ i)).val = T₂ i := by
      simpa using congrArg Subtype.val (hfT i)
    have heq : f ⟨z, hz⟩ = f (nonterminalBallTerminals G₁ T₁ r v₁ i) :=
      Subtype.ext (by simpa using hi.symm.trans hft.symm)
    exact hzT ⟨i, by simpa using (congrArg Subtype.val (f.injective heq)).symm⟩
  have hnotT₂ {y : V₂} (hy : y ∈ nonterminalBallSet G₂ T₂ r v₂) (hyT : y ∉ terminalSet T₂) :
      (f.symm ⟨y, hy⟩).val ∉ terminalSet T₁ := by
    rintro ⟨i, hi⟩
    have hft : (f.symm (nonterminalBallTerminals G₂ T₂ r v₂ i)).val = T₁ i := by
      simpa using congrArg Subtype.val (hfT.symm i)
    have heq : f.symm ⟨y, hy⟩ = f.symm (nonterminalBallTerminals G₂ T₂ r v₂ i) :=
      Subtype.ext (by simpa using hi.symm.trans hft.symm)
    exact hyT ⟨i, by simpa using (congrArg Subtype.val (f.symm.injective heq)).symm⟩
  have hmem_snoc₁ {z : V₁} (h : z ∈ terminalSet T₁) : z ∈ terminalSet (Fin.snoc T₁ v₁) := by
    rw [terminalSet_snoc]; exact Or.inr h
  have hmem_snoc₂ {z : V₂} (h : z ∈ terminalSet T₂) : z ∈ terminalSet (Fin.snoc T₂ v₂) := by
    rw [terminalSet_snoc]; exact Or.inr h
  have hself_snoc₁ : v₁ ∈ terminalSet (Fin.snoc T₁ v₁) := by
    rw [terminalSet_snoc]; exact Or.inl rfl
  have hself_snoc₂ : v₂ ∈ terminalSet (Fin.snoc T₂ v₂) := by
    rw [terminalSet_snoc]; exact Or.inl rfl
  obtain ⟨p, hplen, hpsup⟩ := hu_close
  have hu_mem : u ∈ nonterminalBallSet G₁ T₁ r v₁ :=
    (mem_nonterminalBallSet_of_notMem hv₁).mpr (Or.inr ⟨p, by omega, hpsup⟩)
  let u₂ : V₂ := (f ⟨u, hu_mem⟩).val
  have hu₂T : u₂ ∉ terminalSet T₂ := hnotT₁ hu_mem huT
  have hpsub : ∀ z ∈ p.support, z ∈ nonterminalBallSet G₁ T₁ r v₁ := fun z hz ↦ by
    have hint : IsNonterminalInternalWalk T₁ p :=
      (isNonterminalInternalWalk_iff_forall_support hv₁ huT p).mpr hpsup
    obtain ⟨p₀, hp₀l, hp₀⟩ := exists_prefix_of_mem_support hint hz
    exact Or.inr ⟨p₀, by omega, hp₀⟩
  obtain ⟨q₀, hq₀len, hq₀sup, _⟩ := map_ball_walk f hfT p hpsub
  have hstart : (f ⟨v₁, hpsub v₁ p.start_mem_support⟩).val = v₂ := congrArg Subtype.val hfv
  let q : G₂.Walk v₂ u₂ := q₀.copy hstart rfl
  have hq_close : q.length ≤ r' + 1 ∧ ∀ y ∈ q.support, y ∉ terminalSet T₂ := by
    refine ⟨by simp [q, hq₀len, hplen], fun y hy ↦ ?_⟩
    have hy' : y ∈ q₀.support := by simpa [q] using hy
    obtain ⟨z, hz, rfl⟩ := hq₀sup y hy'
    exact hnotT₁ (hpsub z hz) (hpsup z hz)
  have hsub₁ : nonterminalBallSet G₁ T₁ r' u ⊆ nonterminalBallSet G₁ T₁ r v₁ := by
    intro x hx
    rcases (mem_nonterminalBallSet_of_notMem huT).mp hx with hxT | ⟨w, hwl, hws⟩
    · exact Or.inl hxT
    · refine (mem_nonterminalBallSet_of_notMem hv₁).mpr (Or.inr ⟨p.append w,
        by rw [_root_.SimpleGraph.Walk.length_append]; omega, fun z hz ↦ ?_⟩)
      rw [_root_.SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hzp | hzw
      · exact hpsup z hzp
      · exact hws z (List.tail_subset _ hzw)
  have hsub₂ : nonterminalBallSet G₂ T₂ r' u₂ ⊆ nonterminalBallSet G₂ T₂ r v₂ := by
    intro y hy
    rcases (mem_nonterminalBallSet_of_notMem hu₂T).mp hy with hyT | ⟨w, hwl, hws⟩
    · exact Or.inl hyT
    · refine (mem_nonterminalBallSet_of_notMem hv₂).mpr (Or.inr ⟨q.append w,
        by rw [_root_.SimpleGraph.Walk.length_append]; omega, fun z hz ↦ ?_⟩)
      rw [_root_.SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hzq | hzw
      · exact hq_close.2 z hzq
      · exact hws z (List.tail_subset _ hzw)
  have hfwd_old : ∀ x (hx : x ∈ nonterminalBallSet G₁ T₁ r' u),
      (f ⟨x, hsub₁ hx⟩).val ∈ nonterminalBallSet G₂ T₂ r' u₂ := by
    intro x hx
    rcases (mem_nonterminalBallSet_of_notMem huT).mp hx with ⟨i, rfl⟩ | ⟨w, hwl, hws⟩
    · have hfi : (f (nonterminalBallTerminals G₁ T₁ r v₁ i)).val = T₂ i := by
        simpa using congrArg Subtype.val (hfT i)
      exact Or.inl ⟨i, hfi.symm⟩
    · have hwsub : ∀ z ∈ w.support, z ∈ nonterminalBallSet G₁ T₁ r v₁ := fun z hz ↦ by
        have hint : IsNonterminalInternalWalk T₁ w :=
          (isNonterminalInternalWalk_iff_forall_support huT (hws x w.end_mem_support) w).mpr hws
        obtain ⟨w₀, hw₀l, hw₀⟩ := exists_prefix_of_mem_support hint hz
        exact hsub₁ (Or.inr ⟨w₀, hw₀l.trans hwl, hw₀⟩)
      obtain ⟨w', hwl', hws', _⟩ := map_ball_walk f hfT w hwsub
      refine (mem_nonterminalBallSet_of_notMem hu₂T).mpr
        (Or.inr ⟨w', hwl'.trans_le hwl, fun y hy ↦ ?_⟩)
      obtain ⟨z, hz, rfl⟩ := hws' y hy
      exact hnotT₁ (hwsub z hz) (hws z hz)
  have hbwd_old : ∀ y (hy : y ∈ nonterminalBallSet G₂ T₂ r' u₂),
      (f.symm ⟨y, hsub₂ hy⟩).val ∈ nonterminalBallSet G₁ T₁ r' u := by
    intro y hy
    rcases (mem_nonterminalBallSet_of_notMem hu₂T).mp hy with ⟨i, rfl⟩ | ⟨w, hwl, hws⟩
    · have hfi : (f.symm (nonterminalBallTerminals G₂ T₂ r v₂ i)).val = T₁ i := by
        simpa using congrArg Subtype.val (hfT.symm i)
      exact Or.inl ⟨i, hfi.symm⟩
    · have hwsub : ∀ z ∈ w.support, z ∈ nonterminalBallSet G₂ T₂ r v₂ := fun z hz ↦ by
        have hint : IsNonterminalInternalWalk T₂ w :=
          (isNonterminalInternalWalk_iff_forall_support hu₂T (hws y w.end_mem_support) w).mpr hws
        obtain ⟨w₀, hw₀l, hw₀⟩ := exists_prefix_of_mem_support hint hz
        exact hsub₂ (Or.inr ⟨w₀, hw₀l.trans hwl, hw₀⟩)
      obtain ⟨w', hwl', hws', _⟩ := map_ball_walk f.symm hfT.symm w hwsub
      have hst : (f.symm ⟨u₂, hwsub u₂ w.start_mem_support⟩).val = u :=
        congrArg Subtype.val (f.symm_apply_apply (⟨u, hu_mem⟩ : nonterminalBallSet G₁ T₁ r v₁))
      refine (mem_nonterminalBallSet_of_notMem huT).mpr
        (Or.inr ⟨w'.copy hst rfl, by simp [hwl', hwl], fun z hz ↦ ?_⟩)
      have hz' : z ∈ w'.support := by simpa using hz
      obtain ⟨z₂, hz₂, rfl⟩ := hws' z hz'
      exact hnotT₂ (hwsub z₂ hz₂) (hws z₂ hz₂)
  have hsim_old : IsRSimilar G₁ T₁ G₂ T₂ r' u u₂ :=
    ⟨restrictIsoOnSets hsub₁ hsub₂ f hfwd_old hbwd_old,
      fun i ↦ Subtype.ext <|
        (congrArg Subtype.val (hfT i)).trans (nonterminalBallTerminals_val _ _ _ _ _),
      Subtype.ext rfl⟩
  refine ⟨hu₂T, ⟨q, hq_close⟩, hsim_old, fun huv₁ ↦ ?_⟩
  have huT' : u ∉ terminalSet (Fin.snoc T₁ v₁) := by
    rw [terminalSet_snoc]
    rintro (h | h)
    · exact huv₁ h
    · exact huT h
  have hfv_val : (f (nonterminalBallCenter G₁ T₁ r v₁)).val = v₂ := by
    simpa using congrArg Subtype.val hfv
  have hu₂v₂ : u₂ ≠ v₂ := fun heq ↦ huv₁ <|
    congrArg Subtype.val (f.injective (Subtype.ext (heq.trans hfv_val.symm)))
  have hu₂T' : u₂ ∉ terminalSet (Fin.snoc T₂ v₂) := by
    rw [terminalSet_snoc]
    rintro (h | h)
    · exact hu₂v₂ h
    · exact hu₂T h
  have hsub₁' : nonterminalBallSet G₁ (Fin.snoc T₁ v₁) r' u ⊆ nonterminalBallSet G₁ T₁ r v₁ := by
    intro x hx
    rcases (mem_nonterminalBallSet_of_notMem huT').mp hx with hxT' | ⟨w, hwl, hws⟩
    · rw [terminalSet_snoc] at hxT'
      rcases hxT' with hxv | hxT
      · rw [hxv]; exact mem_nonterminalBallSet_self G₁ T₁ r v₁
      · exact Or.inl hxT
    · exact hsub₁ ((mem_nonterminalBallSet_of_notMem huT).mpr (Or.inr
        ⟨w, hwl, fun z hz hT ↦ hws z hz (hmem_snoc₁ hT)⟩))
  have hsub₂' : nonterminalBallSet G₂ (Fin.snoc T₂ v₂) r' u₂ ⊆ nonterminalBallSet G₂ T₂ r v₂ := by
    intro y hy
    rcases (mem_nonterminalBallSet_of_notMem hu₂T').mp hy with hyT' | ⟨w, hwl, hws⟩
    · rw [terminalSet_snoc] at hyT'
      rcases hyT' with hyv | hyT
      · rw [hyv]; exact mem_nonterminalBallSet_self G₂ T₂ r v₂
      · exact Or.inl hyT
    · exact hsub₂ ((mem_nonterminalBallSet_of_notMem hu₂T).mpr (Or.inr
        ⟨w, hwl, fun z hz hT ↦ hws z hz (hmem_snoc₂ hT)⟩))
  have hfwd_new : ∀ x (hx : x ∈ nonterminalBallSet G₁ (Fin.snoc T₁ v₁) r' u),
      (f ⟨x, hsub₁' hx⟩).val ∈ nonterminalBallSet G₂ (Fin.snoc T₂ v₂) r' u₂ := by
    intro x hx
    rcases (mem_nonterminalBallSet_of_notMem huT').mp hx with hxT' | ⟨w, hwl, hws⟩
    · rw [terminalSet_snoc] at hxT'
      rcases hxT' with hxv | ⟨i, hxi⟩
      · have hfv' : (f ⟨x, hsub₁' hx⟩).val = v₂ := by
          have hx_eq : (⟨x, hsub₁' hx⟩ : nonterminalBallSet G₁ T₁ r v₁) =
              nonterminalBallCenter G₁ T₁ r v₁ := Subtype.ext (by simp [hxv])
          rw [hx_eq]; exact hfv_val
        rw [hfv']; exact Or.inl hself_snoc₂
      · have hfi : (f ⟨x, hsub₁' hx⟩).val = T₂ i := by
          have hx_eq : (⟨x, hsub₁' hx⟩ : nonterminalBallSet G₁ T₁ r v₁) =
              nonterminalBallTerminals G₁ T₁ r v₁ i := Subtype.ext (by simp [hxi.symm])
          rw [hx_eq]
          exact (congrArg Subtype.val (hfT i)).trans (nonterminalBallTerminals_val _ _ _ _ _)
        rw [hfi]; exact Or.inl (hmem_snoc₂ (terminal_mem_terminalSet T₂ i))
    · have hwsub : ∀ z ∈ w.support, z ∈ nonterminalBallSet G₁ T₁ r v₁ := fun z hz ↦ by
        have hint : IsNonterminalInternalWalk (Fin.snoc T₁ v₁) w :=
          (isNonterminalInternalWalk_iff_forall_support huT' (hws x w.end_mem_support) w).mpr hws
        obtain ⟨w₀, hw₀l, hw₀⟩ := exists_prefix_of_mem_support hint hz
        exact hsub₁' (Or.inr ⟨w₀, hw₀l.trans hwl, hw₀⟩)
      obtain ⟨w', hwl', hws', _⟩ := map_ball_walk f hfT w hwsub
      refine (mem_nonterminalBallSet_of_notMem hu₂T').mpr
        (Or.inr ⟨w', hwl'.trans_le hwl, fun y hy ↦ ?_⟩)
      obtain ⟨z, hz, rfl⟩ := hws' y hy
      rw [terminalSet_snoc]
      rintro (heq | hT₂)
      · have hzv : z = v₁ := congrArg Subtype.val
          (f.injective (Subtype.ext (heq.trans hfv_val.symm)))
        exact hws z hz (hzv ▸ hself_snoc₁)
      · exact hnotT₁ (hwsub z hz) (fun hT₁ ↦ hws z hz (hmem_snoc₁ hT₁)) hT₂
  have hbwd_new : ∀ y (hy : y ∈ nonterminalBallSet G₂ (Fin.snoc T₂ v₂) r' u₂),
      (f.symm ⟨y, hsub₂' hy⟩).val ∈ nonterminalBallSet G₁ (Fin.snoc T₁ v₁) r' u := by
    intro y hy
    rcases (mem_nonterminalBallSet_of_notMem hu₂T').mp hy with hyT' | ⟨w, hwl, hws⟩
    · rw [terminalSet_snoc] at hyT'
      rcases hyT' with hyv | ⟨i, hyi⟩
      · have hfv' : (f.symm ⟨y, hsub₂' hy⟩).val = v₁ := by
          have hy_eq : (⟨y, hsub₂' hy⟩ : nonterminalBallSet G₂ T₂ r v₂) =
              nonterminalBallCenter G₂ T₂ r v₂ := Subtype.ext (by simp [hyv])
          have hsym : f.symm (nonterminalBallCenter G₂ T₂ r v₂) =
              nonterminalBallCenter G₁ T₁ r v₁ := by rw [← hfv, f.symm_apply_apply]
          rw [hy_eq, hsym, nonterminalBallCenter_val]
        rw [hfv']; exact Or.inl hself_snoc₁
      · have hfi : (f.symm ⟨y, hsub₂' hy⟩).val = T₁ i := by
          have hy_eq : (⟨y, hsub₂' hy⟩ : nonterminalBallSet G₂ T₂ r v₂) =
              nonterminalBallTerminals G₂ T₂ r v₂ i := Subtype.ext (by simp [hyi.symm])
          rw [hy_eq]
          exact (congrArg Subtype.val (hfT.symm i)).trans (nonterminalBallTerminals_val _ _ _ _ _)
        rw [hfi]; exact Or.inl (hmem_snoc₁ (terminal_mem_terminalSet T₁ i))
    · have hwsub : ∀ z ∈ w.support, z ∈ nonterminalBallSet G₂ T₂ r v₂ := fun z hz ↦ by
        have hint : IsNonterminalInternalWalk (Fin.snoc T₂ v₂) w :=
          (isNonterminalInternalWalk_iff_forall_support hu₂T' (hws y w.end_mem_support) w).mpr hws
        obtain ⟨w₀, hw₀l, hw₀⟩ := exists_prefix_of_mem_support hint hz
        exact hsub₂' (Or.inr ⟨w₀, hw₀l.trans hwl, hw₀⟩)
      obtain ⟨w', hwl', hws', _⟩ := map_ball_walk f.symm hfT.symm w hwsub
      have hst : (f.symm ⟨u₂, hwsub u₂ w.start_mem_support⟩).val = u :=
        congrArg Subtype.val (f.symm_apply_apply (⟨u, hu_mem⟩ : nonterminalBallSet G₁ T₁ r v₁))
      refine (mem_nonterminalBallSet_of_notMem huT').mpr
        (Or.inr ⟨w'.copy hst rfl, by simp [hwl', hwl], fun z hz ↦ ?_⟩)
      have hz' : z ∈ w'.support := by simpa using hz
      obtain ⟨z₂, hz₂, rfl⟩ := hws' z hz'
      rw [terminalSet_snoc]
      rintro (heq | hT₁)
      · have hzv : z₂ = v₂ := by
          have h1 : f.symm ⟨z₂, hwsub z₂ hz₂⟩ = nonterminalBallCenter G₁ T₁ r v₁ := Subtype.ext heq
          have h2 := congrArg f h1
          rw [f.apply_symm_apply, hfv] at h2
          simpa [nonterminalBallCenter] using congrArg Subtype.val h2
        exact hws z₂ hz₂ (hzv ▸ hself_snoc₂)
      · exact hnotT₂ (hwsub z₂ hz₂) (fun hT₂ ↦ hws z₂ hz₂ (hmem_snoc₂ hT₂)) hT₁
  refine ⟨restrictIsoOnSets hsub₁' hsub₂' f hfwd_new hbwd_new, ?_, Subtype.ext rfl⟩
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · apply Subtype.ext
    change (f ⟨(nonterminalBallTerminals G₁ (Fin.snoc T₁ v₁) r' u (Fin.last k)).val, _⟩).val =
      (nonterminalBallTerminals G₂ (Fin.snoc T₂ v₂) r' u₂ (Fin.last k)).val
    have hlast : (⟨(nonterminalBallTerminals G₁ (Fin.snoc T₁ v₁) r' u (Fin.last k)).val,
        hsub₁' (nonterminalBallTerminals G₁ (Fin.snoc T₁ v₁) r' u (Fin.last k)).2⟩ :
        nonterminalBallSet G₁ T₁ r v₁) = nonterminalBallCenter G₁ T₁ r v₁ :=
      Subtype.ext (by simp)
    rw [hlast, hfv_val, nonterminalBallTerminals_val, Fin.snoc_last]
  · apply Subtype.ext
    change (f ⟨(nonterminalBallTerminals G₁ (Fin.snoc T₁ v₁) r' u i.castSucc).val, _⟩).val =
      (nonterminalBallTerminals G₂ (Fin.snoc T₂ v₂) r' u₂ i.castSucc).val
    have hcs : (⟨(nonterminalBallTerminals G₁ (Fin.snoc T₁ v₁) r' u i.castSucc).val,
        hsub₁' (nonterminalBallTerminals G₁ (Fin.snoc T₁ v₁) r' u i.castSucc).2⟩ :
        nonterminalBallSet G₁ T₁ r v₁) = nonterminalBallTerminals G₁ T₁ r v₁ i :=
      Subtype.ext (by simp)
    rw [hcs, nonterminalBallTerminals_val, Fin.snoc_castSucc]
    exact (congrArg Subtype.val (hfT i)).trans (nonterminalBallTerminals_val _ _ _ _ _)

/-- Far-vertex extension lemma (`fopathwidth.tex:836–841`): if `u₁ ∉ T₁` is at non-terminal
distance `≥ r' + 2` from `v₁ ∉ T₁`, `u₂ ∉ T₂` is at non-terminal distance `≥ r' + 2` from
`v₂ ∉ T₂`, `u₁` and `u₂` are `r'`-similar under `(T₁, T₂)`, and `v₁, v₂` have identical
adjacencies to `(T₁, T₂)`, then `u₁` and `u₂` remain `r'`-similar under
`(snoc T₁ v₁, snoc T₂ v₂)`. -/
private lemma isRSimilar_snoc_of_far {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k r' : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {v₁ u₁ : V₁} {v₂ u₂ : V₂}
    (hv₁ : v₁ ∉ terminalSet T₁) (hv₂ : v₂ ∉ terminalSet T₂)
    (hu₁ : u₁ ∉ terminalSet T₁) (hu₂ : u₂ ∉ terminalSet T₂)
    (hfar₁ : ¬ ∃ p : G₁.Walk v₁ u₁, p.length ≤ r' + 1 ∧ ∀ x ∈ p.support, x ∉ terminalSet T₁)
    (hfar₂ : ¬ ∃ q : G₂.Walk v₂ u₂, q.length ≤ r' + 1 ∧ ∀ y ∈ q.support, y ∉ terminalSet T₂)
    (hvT : ∀ i : Fin k, G₁.Adj v₁ (T₁ i) ↔ G₂.Adj v₂ (T₂ i))
    (hsim : IsRSimilar G₁ T₁ G₂ T₂ r' u₁ u₂) :
    IsRSimilar G₁ (Fin.snoc T₁ v₁) G₂ (Fin.snoc T₂ v₂) r' u₁ u₂ := by
  classical
  have hv₁_not_ball : v₁ ∉ nonterminalBallSet G₁ T₁ r' u₁ := by
    intro hm
    rcases (mem_nonterminalBallSet_of_notMem hu₁).mp hm with hT | ⟨w, hwl, hws⟩
    · exact hv₁ hT
    · exact hfar₁ ⟨w.reverse, by simp; omega, fun x hx ↦ hws x (by simpa using hx)⟩
  have hv₂_not_ball : v₂ ∉ nonterminalBallSet G₂ T₂ r' u₂ := by
    intro hm
    rcases (mem_nonterminalBallSet_of_notMem hu₂).mp hm with hT | ⟨w, hwl, hws⟩
    · exact hv₂ hT
    · exact hfar₂ ⟨w.reverse, by simp; omega, fun y hy ↦ hws y (by simpa using hy)⟩
  have hno_adj₁ {x : V₁} (hx : x ∈ nonterminalBallSet G₁ T₁ r' u₁) (hxT : x ∉ terminalSet T₁) :
      ¬ G₁.Adj v₁ x := by
    intro hadj
    rcases (mem_nonterminalBallSet_of_notMem hu₁).mp hx with hT | ⟨w, hwl, hws⟩
    · exact hxT hT
    · refine hfar₁ ⟨.cons hadj w.reverse, by simp; omega, fun z hz ↦ ?_⟩
      simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons,
        _root_.SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact hz.elim (fun h ↦ h ▸ hv₁) (hws z)
  have hno_adj₂ {y : V₂} (hy : y ∈ nonterminalBallSet G₂ T₂ r' u₂) (hyT : y ∉ terminalSet T₂) :
      ¬ G₂.Adj v₂ y := by
    intro hadj
    rcases (mem_nonterminalBallSet_of_notMem hu₂).mp hy with hT | ⟨w, hwl, hws⟩
    · exact hyT hT
    · refine hfar₂ ⟨.cons hadj w.reverse, by simp; omega, fun z hz ↦ ?_⟩
      simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons,
        _root_.SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact hz.elim (fun h ↦ h ▸ hv₂) (hws z)
  have hu₁T' : u₁ ∉ terminalSet (Fin.snoc T₁ v₁) := by
    rw [terminalSet_snoc]
    rintro (rfl | h)
    · exact hv₁_not_ball (mem_nonterminalBallSet_self G₁ T₁ r' u₁)
    · exact hu₁ h
  have hu₂T' : u₂ ∉ terminalSet (Fin.snoc T₂ v₂) := by
    rw [terminalSet_snoc]
    rintro (rfl | h)
    · exact hv₂_not_ball (mem_nonterminalBallSet_self G₂ T₂ r' u₂)
    · exact hu₂ h
  have hball₁ (x : V₁) : x ∈ nonterminalBallSet G₁ (Fin.snoc T₁ v₁) r' u₁ ↔
      x = v₁ ∨ x ∈ nonterminalBallSet G₁ T₁ r' u₁ := by
    rw [mem_nonterminalBallSet_of_notMem hu₁T', mem_nonterminalBallSet_of_notMem hu₁,
      terminalSet_snoc, Set.mem_insert_iff]
    constructor
    · rintro ((rfl | hxT) | ⟨w, hwl, hws⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxT)
      · refine Or.inr (Or.inr ⟨w, hwl, fun z hz hT ↦ hws z hz ?_⟩)
        exact Set.mem_insert_of_mem _ hT
    · rintro (rfl | hxT | ⟨w, hwl, hws⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hxT)
      · refine Or.inr ⟨w, hwl, fun z hz hT' ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hT' with rfl | hT
        · have hint : IsNonterminalInternalWalk T₁ w :=
            (isNonterminalInternalWalk_iff_forall_support hu₁ (hws x w.end_mem_support) w).mpr hws
          obtain ⟨p, hpl, hp⟩ := exists_prefix_of_mem_support hint hz
          exact hv₁_not_ball (Or.inr ⟨p, hpl.trans hwl, hp⟩)
        · exact hws z hz hT
  have hball₂ (y : V₂) : y ∈ nonterminalBallSet G₂ (Fin.snoc T₂ v₂) r' u₂ ↔
      y = v₂ ∨ y ∈ nonterminalBallSet G₂ T₂ r' u₂ := by
    rw [mem_nonterminalBallSet_of_notMem hu₂T', mem_nonterminalBallSet_of_notMem hu₂,
      terminalSet_snoc, Set.mem_insert_iff]
    constructor
    · rintro ((rfl | hyT) | ⟨w, hwl, hws⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hyT)
      · refine Or.inr (Or.inr ⟨w, hwl, fun z hz hT ↦ hws z hz ?_⟩)
        exact Set.mem_insert_of_mem _ hT
    · rintro (rfl | hyT | ⟨w, hwl, hws⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hyT)
      · refine Or.inr ⟨w, hwl, fun z hz hT' ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hT' with rfl | hT
        · have hint : IsNonterminalInternalWalk T₂ w :=
            (isNonterminalInternalWalk_iff_forall_support hu₂ (hws y w.end_mem_support) w).mpr hws
          obtain ⟨p, hpl, hp⟩ := exists_prefix_of_mem_support hint hz
          exact hv₂_not_ball (Or.inr ⟨p, hpl.trans hwl, hp⟩)
        · exact hws z hz hT
  obtain ⟨g, hgT, hgu⟩ := hsim
  let toF (x : nonterminalBallSet G₁ (Fin.snoc T₁ v₁) r' u₁) :
      nonterminalBallSet G₂ (Fin.snoc T₂ v₂) r' u₂ :=
    if hx : x.val = v₁ then ⟨v₂, (hball₂ v₂).mpr (Or.inl rfl)⟩
    else
      let y := g ⟨x.val, ((hball₁ x.val).mp x.2).resolve_left hx⟩
      ⟨y.val, (hball₂ y.val).mpr (Or.inr y.2)⟩
  let invF (y : nonterminalBallSet G₂ (Fin.snoc T₂ v₂) r' u₂) :
      nonterminalBallSet G₁ (Fin.snoc T₁ v₁) r' u₁ :=
    if hy : y.val = v₂ then ⟨v₁, (hball₁ v₁).mpr (Or.inl rfl)⟩
    else
      let x := g.symm ⟨y.val, ((hball₂ y.val).mp y.2).resolve_left hy⟩
      ⟨x.val, (hball₁ x.val).mpr (Or.inr x.2)⟩
  let iso : nonterminalBall G₁ (Fin.snoc T₁ v₁) r' u₁ ≃g
      nonterminalBall G₂ (Fin.snoc T₂ v₂) r' u₂ :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        by_cases hx : x.val = v₁
        · apply Subtype.ext; simp [toF, invF, hx]
        · have hxm := ((hball₁ x.val).mp x.2).resolve_left hx
          have hne : (g ⟨x.val, hxm⟩).val ≠ v₂ := fun heq ↦ hv₂_not_ball (heq ▸ (g _).2)
          apply Subtype.ext
          simp only [toF, invF, dite_eq_right hx, dite_eq_right hne]
          exact congrArg Subtype.val
            (g.symm_apply_apply (⟨x.val, hxm⟩ : nonterminalBallSet G₁ T₁ r' u₁))
      right_inv := fun y ↦ by
        by_cases hy : y.val = v₂
        · apply Subtype.ext; simp [toF, invF, hy]
        · have hym := ((hball₂ y.val).mp y.2).resolve_left hy
          have hne : (g.symm ⟨y.val, hym⟩).val ≠ v₁ := fun heq ↦ hv₁_not_ball (heq ▸ (g.symm _).2)
          apply Subtype.ext
          simp only [toF, invF, dite_eq_right hy, dite_eq_right hne]
          exact congrArg Subtype.val
            (g.apply_symm_apply (⟨y.val, hym⟩ : nonterminalBallSet G₂ T₂ r' u₂))
      map_rel_iff' := fun {a b} ↦ by
        change G₂.Adj (toF a).val (toF b).val ↔ G₁.Adj a.val b.val
        by_cases ha : a.val = v₁ <;> by_cases hb : b.val = v₁
        · simp [toF, ha, hb]
        · have hb_mem : b.val ∈ nonterminalBallSet G₁ T₁ r' u₁ :=
            ((hball₁ b.val).mp b.2).resolve_left hb
          simp only [toF, dite_eq_left ha, dite_eq_right hb, ha]
          by_cases hbT : b.val ∈ terminalSet T₁
          · obtain ⟨i, hbi⟩ := hbT
            have hgb : (g ⟨b.val, hb_mem⟩).val = T₂ i := by
              have : (⟨b.val, hb_mem⟩ : nonterminalBallSet G₁ T₁ r' u₁) =
                  nonterminalBallTerminals G₁ T₁ r' u₁ i := Subtype.ext hbi.symm
              rw [this]; exact congrArg Subtype.val (hgT i)
            rw [hgb, ← hbi, hvT i]
          · have hgbT : (g ⟨b.val, hb_mem⟩).val ∉ terminalSet T₂ := by
              rintro ⟨i, hi⟩
              have hgi : (g (nonterminalBallTerminals G₁ T₁ r' u₁ i)).val = T₂ i :=
                congrArg Subtype.val (hgT i)
              have : g ⟨b.val, hb_mem⟩ = g (nonterminalBallTerminals G₁ T₁ r' u₁ i) :=
                Subtype.ext (hi.symm.trans hgi.symm)
              exact hbT ⟨i, (congrArg Subtype.val (g.injective this)).symm⟩
            exact iff_of_false (hno_adj₂ (g _).2 hgbT) (hno_adj₁ hb_mem hbT)
        · have ha_mem : a.val ∈ nonterminalBallSet G₁ T₁ r' u₁ :=
            ((hball₁ a.val).mp a.2).resolve_left ha
          simp only [toF, dite_eq_right ha, dite_eq_left hb, hb]
          rw [G₂.adj_comm, G₁.adj_comm]
          by_cases haT : a.val ∈ terminalSet T₁
          · obtain ⟨i, hai⟩ := haT
            have hga : (g ⟨a.val, ha_mem⟩).val = T₂ i := by
              have : (⟨a.val, ha_mem⟩ : nonterminalBallSet G₁ T₁ r' u₁) =
                  nonterminalBallTerminals G₁ T₁ r' u₁ i := Subtype.ext hai.symm
              rw [this]; exact congrArg Subtype.val (hgT i)
            rw [hga, ← hai, hvT i]
          · have hgaT : (g ⟨a.val, ha_mem⟩).val ∉ terminalSet T₂ := by
              rintro ⟨i, hi⟩
              have hgi : (g (nonterminalBallTerminals G₁ T₁ r' u₁ i)).val = T₂ i :=
                congrArg Subtype.val (hgT i)
              have : g ⟨a.val, ha_mem⟩ = g (nonterminalBallTerminals G₁ T₁ r' u₁ i) :=
                Subtype.ext (hi.symm.trans hgi.symm)
              exact haT ⟨i, (congrArg Subtype.val (g.injective this)).symm⟩
            exact iff_of_false (hno_adj₂ (g _).2 hgaT) (hno_adj₁ ha_mem haT)
        · simp only [toF, dite_eq_right ha, dite_eq_right hb]
          exact g.map_adj_iff }
  refine ⟨iso, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · apply Subtype.ext
      simp [iso, toF, nonterminalBallTerminals]
    · have hne : T₁ i ≠ v₁ := fun h ↦ hv₁ ⟨i, h⟩
      apply Subtype.ext
      simpa [iso, toF, nonterminalBallTerminals, hne] using congrArg Subtype.val (hgT i)
  · have hne : u₁ ≠ v₁ := fun h ↦ hv₁_not_ball (h ▸ mem_nonterminalBallSet_self G₁ T₁ r' u₁)
    apply Subtype.ext
    simpa [iso, toF, nonterminalBallCenter, hne] using congrArg Subtype.val hgu

/-- Finite partial-equivalence-relation complement matching (encoding the red-blue alternating-path
matching of `fopathwidth.tex:789–841`). -/
private lemma exists_compl_equiv_of_per {α β : Type*} [Finite α] [Finite β]
    {R : α → β → Prop}
    (hper : ∀ {a₁ a₂ : α} {b₁ b₂ : β}, R a₁ b₁ → R a₂ b₁ → R a₂ b₂ → R a₁ b₂)
    (e : α ≃ β) (he : ∀ a : α, R a (e a))
    {C₁ : Set α} {C₂ : Set β} (g : C₁ ≃ C₂) (hg : ∀ x : C₁, R x.val (g x).val) :
    ∃ h : (C₁ᶜ : Set α) ≃ (C₂ᶜ : Set β), ∀ x : (C₁ᶜ : Set α), R x.val (h x).val := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let s : Setoid (C₁ᶜ : Set α) :=
    { r := fun x y ↦ R x.val (e y.val)
      iseqv :=
        { refl := fun x ↦ he x.val
          symm := fun {x y} hxy ↦ hper (he y.val) hxy (he x.val)
          trans := fun {x y z} hxy hyz ↦ hper hxy (he y.val) hyz } }
  have hfiber_ne (q : Quotient s) :
      Nonempty ({x : (C₁ᶜ : Set α) // Quotient.mk s x = q} ≃
        {y : (C₂ᶜ : Set β) // ∃ x : (C₁ᶜ : Set α), Quotient.mk s x = q ∧ R x.val y.val}) := by
    refine Quotient.inductionOn q fun x₀ ↦ ?_
    let A : Finset α := Finset.univ.filter fun a ↦ R x₀.val (e a)
    let B : Finset β := Finset.univ.filter fun b ↦ R x₀.val b
    have hAB : A.card = B.card := by
      refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun b hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hb).2
    let AC : Finset α := A.filter (· ∈ C₁)
    let BC : Finset β := B.filter (· ∈ C₂)
    have hACBC : AC.card = BC.card := by
      refine Finset.card_bij (fun a ha ↦ (g ⟨a, (Finset.mem_filter.mp ha).2⟩).val)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val (g.injective (Subtype.ext h)))
        (fun b hb ↦ ?_)
      · have ⟨haA, haC⟩ := Finset.mem_filter.mp ha
        have hx₀a : R x₀.val (e a) := (Finset.mem_filter.mp haA).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hper hx₀a (he a) (hg ⟨a, haC⟩)⟩, (g ⟨a, haC⟩).2⟩
      · have ⟨hbB, hbC⟩ := Finset.mem_filter.mp hb
        let a := g.symm ⟨b, hbC⟩
        have hga : (g a).val = b := congrArg Subtype.val (g.apply_symm_apply ⟨b, hbC⟩)
        have hRa : R a.val b := by have := hg a; rwa [hga] at this
        exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hper (Finset.mem_filter.mp hbB).2 hRa (he a.val)⟩, a.2⟩, hga⟩
    have hdiff : (A \ AC).card = (B \ BC).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ A),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ B), hAB, hACBC]
    let eL : {x : (C₁ᶜ : Set α) // Quotient.mk s x = Quotient.mk s x₀} ≃ {a // a ∈ A \ AC} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hper (he x₀.val) (Quotient.exact hx) (he x.val)⟩,
           fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩⟩
        invFun := fun ⟨a, ha⟩ ↦
          let ⟨haA, haAC⟩ := Finset.mem_sdiff.mp ha
          have haC : a ∉ C₁ := fun hc ↦ haAC (Finset.mem_filter.mpr ⟨haA, hc⟩)
          ⟨⟨a, haC⟩, Quotient.sound (hper (he a) (Finset.mem_filter.mp haA).2 (he x₀.val))⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let eR : {y : (C₂ᶜ : Set β) // ∃ x : (C₁ᶜ : Set α),
        Quotient.mk s x = Quotient.mk s x₀ ∧ R x.val y.val} ≃ {b // b ∈ B \ BC} :=
      { toFun := fun ⟨y, hex⟩ ↦ ⟨y.val, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            let ⟨_, hx, hxy⟩ := hex; hper (he x₀.val) (Quotient.exact hx) hxy⟩,
           fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩⟩
        invFun := fun ⟨b, hb⟩ ↦
          let ⟨hbB, hbBC⟩ := Finset.mem_sdiff.mp hb
          have hbC : b ∉ C₂ := fun hc ↦ hbBC (Finset.mem_filter.mpr ⟨hbB, hc⟩)
          ⟨⟨b, hbC⟩, x₀, rfl, (Finset.mem_filter.mp hbB).2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcard_coe : Fintype.card {a // a ∈ A \ AC} = Fintype.card {b // b ∈ B \ BC} := by
      rw [Fintype.card_coe, Fintype.card_coe, hdiff]
    exact ⟨eL.trans ((Fintype.equivOfCardEq hcard_coe).trans eR.symm)⟩
  let hfiber_equiv (q : Quotient s) := (hfiber_ne q).some
  have hpart (y : (C₂ᶜ : Set β)) :
      ∃! q : Quotient s, ∃ x : (C₁ᶜ : Set α), Quotient.mk s x = q ∧ R x.val y.val := by
    let By : Finset β := Finset.univ.filter fun b ↦ R (e.symm y.val) b
    let Ay : Finset α := Finset.univ.filter fun a ↦ R (e.symm y.val) (e a)
    have hAyBy : Ay.card = By.card := by
      refine Finset.card_bij (fun a _ ↦ e a)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)
    have hACBC : (Ay.filter (· ∈ C₁)).card = (By.filter (· ∈ C₂)).card := by
      refine Finset.card_bij (fun a ha ↦ (g ⟨a, (Finset.mem_filter.mp ha).2⟩).val)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hper (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 (he a)
            (hg ⟨a, (Finset.mem_filter.mp ha).2⟩)⟩, (g _).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (g.injective (Subtype.ext h)))
        (fun b hb ↦ by
          have ⟨hbB, hbC⟩ := Finset.mem_filter.mp hb
          let a := g.symm ⟨b, hbC⟩
          have hga : (g a).val = b := congrArg Subtype.val (g.apply_symm_apply ⟨b, hbC⟩)
          have hRa : R a.val b := by have := hg a; rwa [hga] at this
          exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hper (Finset.mem_filter.mp hbB).2 hRa (he a.val)⟩, a.2⟩, hga⟩)
    have hy_mem : y.val ∈ By \ By.filter (· ∈ C₂) := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he (e.symm y.val)⟩,
       fun h ↦ y.2 (Finset.mem_filter.mp h).2⟩
    have hposB : 0 < (By \ By.filter (· ∈ C₂)).card := Finset.card_pos.mpr ⟨y.val, hy_mem⟩
    have hcard_eq : (Ay \ Ay.filter (· ∈ C₁)).card = (By \ By.filter (· ∈ C₂)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ Ay),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ By), hAyBy, hACBC]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hcard_eq.symm ▸ hposB)
    obtain ⟨haA, haC'⟩ := Finset.mem_sdiff.mp ha
    have haC : a ∉ C₁ := fun hc ↦ haC' (Finset.mem_filter.mpr ⟨haA, hc⟩)
    have hRay : R a y.val :=
      hper (he a) (Finset.mem_filter.mp haA).2 (by simpa using he (e.symm y.val))
    refine ⟨Quotient.mk s ⟨a, haC⟩, ⟨⟨a, haC⟩, rfl, hRay⟩, ?_⟩
    rintro _ ⟨x', rfl, hx'y⟩
    exact Quotient.sound (hper hx'y hRay (he a))
  let toQ (y : (C₂ᶜ : Set β)) : Quotient s := (hpart y).choose
  let sigmaL : (C₁ᶜ : Set α) ≃ Σ q : Quotient s, {x : (C₁ᶜ : Set α) // Quotient.mk s x = q} :=
    (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm
  let sigmaR : (Σ q : Quotient s,
      {y : (C₂ᶜ : Set β) // ∃ x : (C₁ᶜ : Set α), Quotient.mk s x = q ∧ R x.val y.val}) ≃
      (C₂ᶜ : Set β) :=
    { toFun := fun ⟨_, y, _⟩ ↦ y
      invFun := fun y ↦ ⟨toQ y, y, (hpart y).choose_spec.1⟩
      left_inv := fun ⟨q, y, hq⟩ ↦ by
        have heq : toQ y = q := ((hpart y).choose_spec.2 q hq).symm
        cases heq; rfl
      right_inv := fun _ ↦ rfl }
  let h : (C₁ᶜ : Set α) ≃ (C₂ᶜ : Set β) :=
    sigmaL.trans ((Equiv.sigmaCongrRight hfiber_equiv).trans sigmaR)
  refine ⟨h, fun x ↦ ?_⟩
  obtain ⟨x', hx', hRx'⟩ := (hfiber_equiv (Quotient.mk s x) ⟨x, rfl⟩).2
  have hxx' : R x.val (e x'.val) := Quotient.exact hx'.symm
  exact hper hxx' (he x'.val) hRx'

/-- Red-blue step of  (`fopathwidth.tex:776–841`): given a `(2 ^ (q + 1) - 1)`-
similarity bijection `f : V₁ ≃ V₂` and any two `(2 ^ (q + 1) - 1)`-similar non-terminals `v₁ ∉ T₁`,
`v₂ ∉ T₂`, there exists a `(2 ^ q - 1)`-similarity bijection `f' : V₁ ≃ V₂` for
`(snoc T₁ v₁, snoc T₂ v₂)`. -/
private lemma exists_rSimilar_equiv_snoc {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} {k q : ℕ}
    {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    (f : V₁ ≃ V₂) (hfT : ∀ i : Fin k, f (T₁ i) = T₂ i)
    (hfsim : ∀ v ∈ nonterminalSet T₁, IsRSimilar G₁ T₁ G₂ T₂ (2 ^ (q + 1) - 1) v (f v))
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∉ terminalSet T₁) (hv₂ : v₂ ∉ terminalSet T₂)
    (hvsim : IsRSimilar G₁ T₁ G₂ T₂ (2 ^ (q + 1) - 1) v₁ v₂) :
    let S₁ : Fin (k + 1) → V₁ := Fin.snoc T₁ v₁
    let S₂ : Fin (k + 1) → V₂ := Fin.snoc T₂ v₂
    (∀ i j : Fin (k + 1), (S₁ i = S₁ j ↔ S₂ i = S₂ j) ∧ (G₁.Adj (S₁ i) (S₁ j) ↔
      G₂.Adj (S₂ i) (S₂ j))) ∧
    ∃ f' : V₁ ≃ V₂,
      (∀ i : Fin (k + 1), f' (S₁ i) = S₂ i) ∧
      (∀ v ∈ nonterminalSet S₁, IsRSimilar G₁ S₁ G₂ S₂ (2 ^ q - 1) v (f' v)) := by
  classical
  let r' : ℕ := 2 ^ q - 1
  have hr_eq : 2 ^ (q + 1) - 1 = 2 * r' + 1 := by
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have h2 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    omega
  rw [hr_eq] at hvsim hfsim
  obtain ⟨fStar, hfStarT, hfStarV⟩ := hvsim
  have hsnoc_ball (j : Fin (k + 1)) :
      ∃ x : nonterminalBallSet G₁ T₁ (2 * r' + 1) v₁,
        x.val = (Fin.snoc T₁ v₁ : Fin (k + 1) → V₁) j ∧
        (fStar x).val = (Fin.snoc T₂ v₂ : Fin (k + 1) → V₂) j := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact ⟨nonterminalBallCenter G₁ T₁ (2 * r' + 1) v₁, by simp,
        by simpa using congrArg Subtype.val hfStarV⟩
    · exact ⟨nonterminalBallTerminals G₁ T₁ (2 * r' + 1) v₁ i, by simp,
        by simpa using congrArg Subtype.val (hfStarT i)⟩
  have hterm_iso : ∀ i j : Fin (k + 1),
      ((Fin.snoc T₁ v₁ : Fin (k + 1) → V₁) i = (Fin.snoc T₁ v₁ : Fin (k + 1) → V₁) j ↔
        (Fin.snoc T₂ v₂ : Fin (k + 1) → V₂) i = (Fin.snoc T₂ v₂ : Fin (k + 1) → V₂) j) ∧
      (G₁.Adj ((Fin.snoc T₁ v₁ : Fin (k + 1) → V₁) i) ((Fin.snoc T₁ v₁ : Fin (k + 1) → V₁) j) ↔
        G₂.Adj ((Fin.snoc T₂ v₂ : Fin (k + 1) → V₂) i) ((Fin.snoc T₂ v₂ : Fin (k + 1) →
          V₂) j)) := by
    intro i j
    obtain ⟨xi, hxi1, hxi2⟩ := hsnoc_ball i
    obtain ⟨xj, hxj1, hxj2⟩ := hsnoc_ball j
    rw [← hxi1, ← hxj1, ← hxi2, ← hxj2]
    exact ⟨⟨fun h ↦ congrArg (fun z ↦ (fStar z).val) (Subtype.ext h),
        fun h ↦ congrArg Subtype.val (fStar.injective (Subtype.ext h))⟩,
      fStar.map_adj_iff.symm⟩
  have hvT : ∀ i : Fin k, G₁.Adj v₁ (T₁ i) ↔ G₂.Adj v₂ (T₂ i) := fun i ↦ by
    simpa using (hterm_iso (Fin.last k) i.castSucc).2
  let N₁ := nonterminalSet T₁
  let N₂ := nonterminalSet T₂
  have hf_memT (x : V₁) : f x ∈ terminalSet T₂ ↔ x ∈ terminalSet T₁ := by
    simp only [mem_terminalSet_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, f.injective (by rw [hfT i, hi])⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, hfT i]⟩⟩
  let eN : N₁ ≃ N₂ :=
    { toFun := fun x ↦ ⟨f x.val, fun h ↦ x.2 ((hf_memT x.val).mp h)⟩
      invFun := fun y ↦ ⟨f.symm y.val, fun h ↦ by
        have := (hf_memT (f.symm y.val)).mpr h
        rw [f.apply_symm_apply] at this
        exact y.2 this⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.val) }
  let Close₁ : Set N₁ := {x : N₁ | ∃ p : G₁.Walk v₁ x.val,
    p.length ≤ r' + 1 ∧ ∀ z ∈ p.support, z ∉ terminalSet T₁}
  let Close₂ : Set N₂ := {y : N₂ | ∃ q : G₂.Walk v₂ y.val,
    q.length ≤ r' + 1 ∧ ∀ z ∈ q.support, z ∉ terminalSet T₂}
  have hclose₁_ball (x : Close₁) : x.1.val ∈ nonterminalBallSet G₁ T₁ (2 * r' + 1) v₁ :=
    let ⟨p, _, hps⟩ := x.2
    (mem_nonterminalBallSet_of_notMem hv₁).mpr (Or.inr ⟨p, by omega, hps⟩)
  have hclose₂_ball (y : Close₂) : y.1.val ∈ nonterminalBallSet G₂ T₂ (2 * r' + 1) v₂ :=
    let ⟨q, _, hqs⟩ := y.2
    (mem_nonterminalBallSet_of_notMem hv₂).mpr (Or.inr ⟨q, by omega, hqs⟩)
  have hfStarV_symm : fStar.symm (nonterminalBallCenter G₂ T₂ (2 * r' + 1) v₂) =
      nonterminalBallCenter G₁ T₁ (2 * r' + 1) v₁ := by
    rw [← hfStarV, fStar.symm_apply_apply]
  let gRed : Close₁ ≃ Close₂ :=
    { toFun := fun x ↦
        let hc := isRSimilar_of_close hv₁ hv₂ fStar hfStarT hfStarV x.1.2 x.2
        ⟨⟨(fStar ⟨x.1.val, hclose₁_ball x⟩).val, hc.1⟩, hc.2.1⟩
      invFun := fun y ↦
        let hc := isRSimilar_of_close hv₂ hv₁ fStar.symm hfStarT.symm hfStarV_symm y.1.2 y.2
        ⟨⟨(fStar.symm ⟨y.1.val, hclose₂_ball y⟩).val, hc.1⟩, hc.2.1⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (by simp))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by simp)) }
  let R (x : N₁) (y : N₂) : Prop := IsRSimilar G₁ T₁ G₂ T₂ r' x.val y.val
  obtain ⟨hFar, hhFar⟩ := exists_compl_equiv_of_per (R := R)
    (fun h1 h2 h3 ↦ h1.trans (h2.symm.trans h3)) eN
    (fun x ↦ (hfsim x.val x.2).mono (by omega)) gRed
    (fun x ↦ (isRSimilar_of_close hv₁ hv₂ fStar hfStarT hfStarV x.1.2 x.2).2.2.1)
  let eN' : N₁ ≃ N₂ :=
    (Equiv.Set.sumCompl Close₁).symm.trans
      ((Equiv.sumCongr gRed hFar).trans (Equiv.Set.sumCompl Close₂))
  let f' : V₁ ≃ V₂ :=
    { toFun := fun x ↦ if hx : x ∈ terminalSet T₁ then f x else (eN' ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y ∈ terminalSet T₂ then f.symm y else (eN'.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        by_cases hx : x ∈ terminalSet T₁
        · have hfx : f x ∈ terminalSet T₂ := (hf_memT x).mpr hx
          simp [hx, hfx]
        · have hfx : (eN' ⟨x, hx⟩).val ∉ terminalSet T₂ := (eN' ⟨x, hx⟩).2
          simp [hx, hfx]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ terminalSet T₂
        · have hfy : f.symm y ∈ terminalSet T₁ := (hf_memT _).mp (by simpa using hy)
          simp [hy, hfy]
        · have hfy : (eN'.symm ⟨y, hy⟩).val ∉ terminalSet T₁ := (eN'.symm ⟨y, hy⟩).2
          simp [hy, hfy] }
  have hv₁_close : (⟨v₁, hv₁⟩ : N₁) ∈ Close₁ :=
    ⟨.nil, Nat.zero_le _, by simp [hv₁]⟩
  refine ⟨hterm_iso, f', ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, f', Equiv.coe_fn_mk, dite_eq_right hv₁, eN', Equiv.trans_apply]
      have hsum : (Equiv.Set.sumCompl Close₁).symm ⟨v₁, hv₁⟩ =
          Sum.inl ⟨⟨v₁, hv₁⟩, hv₁_close⟩ := by
        apply (Equiv.Set.sumCompl Close₁).injective
        simp
      rw [hsum]
      exact (congrArg Subtype.val hfStarV).trans (nonterminalBallCenter_val _ _ _ _)
    · simp only [Fin.snoc_castSucc, f', Equiv.coe_fn_mk,
        dite_eq_left (terminal_mem_terminalSet T₁ i), hfT i]
  · intro u hu'
    rw [mem_nonterminalSet_iff, terminalSet_snoc] at hu'
    have huv₁ : u ≠ v₁ := fun h ↦ hu' (Or.inl h)
    have huT : u ∉ terminalSet T₁ := fun h ↦ hu' (Or.inr h)
    simp only [f', Equiv.coe_fn_mk, dite_eq_right huT]
    by_cases huc : (⟨u, huT⟩ : N₁) ∈ Close₁
    · have hsum : (Equiv.Set.sumCompl Close₁).symm ⟨u, huT⟩ = Sum.inl ⟨⟨u, huT⟩, huc⟩ := by
        apply (Equiv.Set.sumCompl Close₁).injective; simp
      have hval : (eN' ⟨u, huT⟩).val = (gRed ⟨⟨u, huT⟩, huc⟩).1.val := by
        simp [eN', hsum]
      rw [hval]
      exact (isRSimilar_of_close hv₁ hv₂ fStar hfStarT hfStarV huT huc).2.2.2 huv₁
    · have hsum : (Equiv.Set.sumCompl Close₁).symm ⟨u, huT⟩ = Sum.inr ⟨⟨u, huT⟩, huc⟩ := by
        apply (Equiv.Set.sumCompl Close₁).injective; simp
      let yFar : (Close₂ᶜ : Set N₂) := hFar ⟨⟨u, huT⟩, huc⟩
      have hval : (eN' ⟨u, huT⟩).val = yFar.1.val := by simp [eN', hsum, yFar]
      rw [hval]
      exact isRSimilar_snoc_of_far hv₁ hv₂ huT yFar.1.2 huc yFar.2 hvT (hhFar ⟨⟨u, huT⟩, huc⟩)

/-- Strengthened inductive form of  maintaining terminal-subgraph isomorphism
across quantifier steps even when all vertices become terminals. -/
private lemma models_iff_of_isRSimilar_aux {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : _root_.SimpleGraph V₁) (G₂ : _root_.SimpleGraph V₂) :
    ∀ (q k : ℕ) (T₁ : Fin k → V₁) (T₂ : Fin k → V₂)
      (_hterm : ∀ i j : Fin k, (T₁ i = T₁ j ↔ T₂ i = T₂ j) ∧
        (G₁.Adj (T₁ i) (T₁ j) ↔ G₂.Adj (T₂ i) (T₂ j)))
      (f : V₁ ≃ V₂) (_hfT : ∀ i : Fin k, f (T₁ i) = T₂ i)
      (_hfsim : ∀ v ∈ nonterminalSet T₁, IsRSimilar G₁ T₁ G₂ T₂ (2 ^ q - 1) v (f v))
      (φ : Language.graph.BoundedFormula Empty k),
      quantifierRank φ ≤ q → (models G₁ T₁ φ ↔ models G₂ T₂ φ) := by
  intro q k T₁ T₂ hterm f hfT hfsim φ hφ
  induction φ generalizing q f with
  | falsum => simp
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := eq_var_inr t₁
    obtain ⟨j, rfl⟩ := eq_var_inr t₂
    rw [models_equal_raw, models_equal_raw]
    exact (hterm i j).1
  | @rel _ l R ts =>
    exact models_iff_of_quantifierRank_zero (fun i j ↦ (hterm i j).1) (fun i j ↦ (hterm i j).2)
      (quantifierRank_rel R ts)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [quantifierRank_imp] at hφ
    rw [models_imp, models_imp,
      ih₁ q T₁ T₂ hterm f hfT hfsim ((le_max_left _ _).trans hφ),
      ih₂ q T₁ T₂ hterm f hfT hfsim ((le_max_right _ _).trans hφ)]
  | @all k ψ ih =>
    rw [quantifierRank_all] at hφ
    cases q with
    | zero => omega
    | succ q' =>
      have hψ : quantifierRank ψ ≤ q' := by omega
      have hstep (v₁ : V₁) : models G₁ (Fin.snoc T₁ v₁) ψ ↔
          models G₂ (Fin.snoc T₂ (f v₁)) ψ := by
        by_cases hv₁ : v₁ ∈ terminalSet T₁
        · obtain ⟨i₀, rfl⟩ := hv₁
          have hT₁_eq : terminalSet (Fin.snoc T₁ (T₁ i₀)) = terminalSet T₁ := by
            rw [terminalSet_snoc, Set.insert_eq_of_mem (terminal_mem_terminalSet T₁ i₀)]
          have hT₂_eq : terminalSet (Fin.snoc T₂ (f (T₁ i₀))) = terminalSet T₂ := by
            rw [hfT i₀, terminalSet_snoc, Set.insert_eq_of_mem (terminal_mem_terminalSet T₂ i₀)]
          let T₁' : Fin (k + 1) → V₁ := Fin.snoc T₁ (T₁ i₀)
          let T₂' : Fin (k + 1) → V₂ := Fin.snoc T₂ (f (T₁ i₀))
          have hterm' : ∀ a b : Fin (k + 1),
              (T₁' a = T₁' b ↔ T₂' a = T₂' b) ∧
              (G₁.Adj (T₁' a) (T₁' b) ↔ G₂.Adj (T₂' a) (T₂' b)) := by
            intro a b
            let idx : Fin (k + 1) → Fin k := Fin.lastCases i₀ id
            have h1 (c : Fin (k + 1)) : T₁' c = T₁ (idx c) :=
              Fin.lastCases (by simp [T₁', idx]) (fun j ↦ by simp [T₁', idx]) c
            have h2 (c : Fin (k + 1)) : T₂' c = T₂ (idx c) :=
              Fin.lastCases (by simp [T₂', idx, hfT i₀]) (fun j ↦ by simp [T₂', idx]) c
            rw [h1 a, h1 b, h2 a, h2 b]
            exact hterm (idx a) (idx b)
          have hfT' : ∀ a : Fin (k + 1), f (T₁' a) = T₂' a :=
            Fin.lastCases (by simp [T₁', T₂']) fun j ↦ by simp [T₁', T₂', hfT j]
          have hfsim' : ∀ v ∈ nonterminalSet (Fin.snoc T₁ (T₁ i₀)),
              IsRSimilar G₁ (Fin.snoc T₁ (T₁ i₀)) G₂ (Fin.snoc T₂ (f (T₁ i₀)))
                (2 ^ q' - 1) v (f v) := by
            intro v hv
            have hv0 : v ∈ nonterminalSet T₁ := by
              rwa [nonterminalSet_congr hT₁_eq] at hv
            have hr_le : 2 ^ q' - 1 ≤ 2 ^ (q' + 1) - 1 :=
              Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ q')) 1
            obtain ⟨g, hgT, hgv⟩ := (hfsim v hv0).mono hr_le
            have hb1 : nonterminalBallSet G₁ (Fin.snoc T₁ (T₁ i₀)) (2 ^ q' - 1) v =
                nonterminalBallSet G₁ T₁ (2 ^ q' - 1) v := by
              simp [nonterminalBallSet, nonterminalReachSet, IsNonterminalInternalWalk, hT₁_eq]
            have hb2 : nonterminalBallSet G₂ (Fin.snoc T₂ (f (T₁ i₀))) (2 ^ q' - 1) (f v) =
                nonterminalBallSet G₂ T₂ (2 ^ q' - 1) (f v) := by
              simp [nonterminalBallSet, nonterminalReachSet, IsNonterminalInternalWalk, hT₂_eq]
            refine ⟨restrictIsoOnSets hb1.le hb2.le g
                (fun x hx ↦ hb2.symm ▸ (g ⟨x, hb1.le hx⟩).2)
                (fun y hy ↦ hb1.symm ▸ (g.symm ⟨y, hb2.le hy⟩).2),
              Fin.lastCases ?_ (fun j ↦ Subtype.ext <| by
                change (g ⟨(nonterminalBallTerminals G₁ _ (2 ^ q' - 1) v j.castSucc).val, _⟩).val =
                  (nonterminalBallTerminals G₂ _ (2 ^ q' - 1) (f v) j.castSucc).val
                have hcs : (⟨(nonterminalBallTerminals G₁ (Fin.snoc T₁ (T₁ i₀)) _ v
                    j.castSucc).val,
                    hb1.le (nonterminalBallTerminals G₁ (Fin.snoc T₁ (T₁ i₀)) _ v j.castSucc).2⟩ :
                    nonterminalBallSet G₁ T₁ (2 ^ q' - 1) v) =
                  nonterminalBallTerminals G₁ T₁ (2 ^ q' - 1) v j := Subtype.ext (by simp)
                rw [hcs, nonterminalBallTerminals_val, Fin.snoc_castSucc]
                exact (congrArg Subtype.val (hgT j)).trans
                  (nonterminalBallTerminals_val _ _ _ _ _)),
              Subtype.ext <|
                (congrArg Subtype.val hgv).trans (nonterminalBallCenter_val _ _ _ _)⟩
            apply Subtype.ext
            change (g ⟨(nonterminalBallTerminals G₁ _ (2 ^ q' - 1) v (Fin.last k)).val, _⟩).val =
              (nonterminalBallTerminals G₂ _ (2 ^ q' - 1) (f v) (Fin.last k)).val
            have hlast : (⟨(nonterminalBallTerminals G₁ (Fin.snoc T₁ (T₁ i₀)) _ v
                (Fin.last k)).val,
                hb1.le (nonterminalBallTerminals G₁ (Fin.snoc T₁ (T₁ i₀)) _ v (Fin.last k)).2⟩ :
                nonterminalBallSet G₁ T₁ (2 ^ q' - 1) v) =
              nonterminalBallTerminals G₁ T₁ (2 ^ q' - 1) v i₀ := Subtype.ext (by simp)
            rw [hlast, nonterminalBallTerminals_val, Fin.snoc_last, hfT i₀]
            exact (congrArg Subtype.val (hgT i₀)).trans (nonterminalBallTerminals_val _ _ _ _ _)
          exact ih q' _ _ hterm' f hfT' hfsim' hψ
        · have hv₂ : f v₁ ∉ terminalSet T₂ := by
            rintro ⟨i, hi⟩
            exact hv₁ ⟨i, f.injective (by rw [hfT i, hi])⟩
          obtain ⟨hterm', f', hfT', hfsim'⟩ :=
            exists_rSimilar_equiv_snoc f hfT hfsim hv₁ hv₂ (hfsim v₁ hv₁)
          exact ih q' _ _ hterm' f' hfT' hfsim' hψ
      rw [models_all, models_all]
      refine ⟨fun h w ↦ ?_, fun h v ↦ (hstep v).mpr (h (f v))⟩
      simpa only [f.apply_symm_apply] using (hstep (f.symm w)).mp (h (f.symm w))

/-- **Lemma (, `fopathwidth.tex:721–730`)**: Let `G₁, G₂` be finite
`k`-terminal graphs containing at least one non-terminal vertex, and set `r = 2 ^ q - 1`. If
`f : V₁ ≃ V₂` satisfies `f (T₁ i) = T₂ i` for all `i : Fin k` and `v` is `r`-similar to `f v`
for every non-terminal `v ∉ T₁`, then `G₁, T₁ ⊨ φ ↔ G₂, T₂ ⊨ φ` for all FO formulas `φ` of
quantifier rank at most `q`. -/
theorem models_iff_of_isRSimilar_equiv {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} {q k : ℕ}
    {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    (hnonterm : (nonterminalSet T₁).Nonempty)
    (f : V₁ ≃ V₂) (hfT : ∀ i : Fin k, f (T₁ i) = T₂ i)
    (hfsim : ∀ v ∈ nonterminalSet T₁, IsRSimilar G₁ T₁ G₂ T₂ (2 ^ q - 1) v (f v))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierRank φ ≤ q) :
    models G₁ T₁ φ ↔ models G₂ T₂ φ := by
  obtain ⟨v₀, hv₀⟩ := hnonterm
  obtain ⟨g, hgT, _⟩ := (hfsim v₀ hv₀).mono (Nat.zero_le _)
  have hterm : ∀ i j : Fin k, (T₁ i = T₁ j ↔ T₂ i = T₂ j) ∧
      (G₁.Adj (T₁ i) (T₁ j) ↔ G₂.Adj (T₂ i) (T₂ j)) := fun i j ↦ by
    refine ⟨⟨fun h ↦ by rw [← hfT i, ← hfT j, h],
      fun h ↦ f.injective (by rw [hfT i, hfT j, h])⟩, ?_⟩
    have hmap := @_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ g
      (nonterminalBallTerminals G₁ T₁ 0 v₀ i) (nonterminalBallTerminals G₁ T₁ 0 v₀ j)
    rw [hgT i, hgT j] at hmap
    exact hmap.symm
  exact models_iff_of_isRSimilar_aux G₁ G₂ q k T₁ T₂ hterm f hfT hfsim φ hφ

/-- Direct specialization of  to formulas with at most `q` total quantifiers
(`quantifierCount φ ≤ q`). -/
theorem models_iff_of_isRSimilar_equiv_quantifierCount {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} {q k : ℕ}
    {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    (hnonterm : (nonterminalSet T₁).Nonempty)
    (f : V₁ ≃ V₂) (hfT : ∀ i : Fin k, f (T₁ i) = T₂ i)
    (hfsim : ∀ v ∈ nonterminalSet T₁, IsRSimilar G₁ T₁ G₂ T₂ (2 ^ q - 1) v (f v))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierCount φ ≤ q) :
    models G₁ T₁ φ ↔ models G₂ T₂ φ :=
  models_iff_of_isRSimilar_equiv hnonterm f hfT hfsim
    ((quantifierRank_le_quantifierCount φ).trans hφ)

/-- Same-carrier specialization of  (working even when `nonterminalSet T = ∅`,
provided `G₁` and `G₂` agree on `T`): if `G₁` and `G₂` agree on edges inside `T` and every
non-terminal `v ∉ T` is `(2 ^ q - 1)`-similar to itself in `G₁` and `G₂`, then
`G₁, T ⊨ φ ↔ G₂, T ⊨ φ` for all `φ` with `quantifierRank φ ≤ q`. -/
theorem models_iff_of_same_carrier_isRSimilar {V : Type*} [Finite V]
    {G₁ G₂ : _root_.SimpleGraph V} {q k : ℕ} {T : Fin k → V}
    (hterm : ∀ i j : Fin k, G₁.Adj (T i) (T j) ↔ G₂.Adj (T i) (T j))
    (hfsim : ∀ v ∈ nonterminalSet T, IsRSimilar G₁ T G₂ T (2 ^ q - 1) v v)
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierRank φ ≤ q) :
    models G₁ T φ ↔ models G₂ T φ :=
  models_iff_of_isRSimilar_aux G₁ G₂ q k T T (fun i j ↦ ⟨Iff.rfl, hterm i j⟩)
    (Equiv.refl V) (fun _ ↦ rfl) hfsim φ hφ

/-- Single-graph quantifier-instantiation corollary of : in a finite
`k`-terminal graph `(G, T)`, if two non-terminals `v₁, v₂ ∉ T` are `(2 ^ (q + 1) - 1)`-similar,
then `(G, snoc T v₁)` and `(G, snoc T v₂)` satisfy the exact same formulas of quantifier rank at
most `q`. -/
theorem models_snoc_iff_of_isRSimilar {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    {q k : ℕ} (T : Fin k → V) {v₁ v₂ : V}
    (hv₁ : v₁ ∉ terminalSet T) (hv₂ : v₂ ∉ terminalSet T)
    (hsim : IsRSimilar G T G T (2 ^ (q + 1) - 1) v₁ v₂)
    {ψ : Language.graph.BoundedFormula Empty (k + 1)} (hψ : quantifierRank ψ ≤ q) :
    models G (Fin.snoc T v₁) ψ ↔ models G (Fin.snoc T v₂) ψ := by
  obtain ⟨hterm', f', hfT', hfsim'⟩ :=
    exists_rSimilar_equiv_snoc (Equiv.refl V) (fun _ ↦ rfl)
      (fun v _ ↦ IsRSimilar.refl G T _ v) hv₁ hv₂ hsim
  exact models_iff_of_isRSimilar_aux G G q (k + 1) (Fin.snoc T v₁) (Fin.snoc T v₂)
    hterm' f' hfT' hfsim' ψ hψ

end Papers.arxiv_2210_09899
