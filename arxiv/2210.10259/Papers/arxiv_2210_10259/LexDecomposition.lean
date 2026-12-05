module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2210_10259.CyclicDecomposition

import PaperLib.Combinatorics.Digraph.Eulerian
import Mathlib.Tactic.Linarith

/-!
# Lexicographically Minimal Cyclic Dipath Decompositions

This module proves that every minimally Eulerian finite digraph `D` on `n > 1` vertices admits a
lexicographically minimal cyclic edge-disjoint directed-path decomposition, and establishes the
local rerouting inequality governing its path lengths:

1. **Automatic path-simplicity of cyclic trail covers (`isPath_of_cyclicTrailCover`,
   `cyclicDipathDecompositionOfTrails`)**: in a minimally Eulerian digraph `D` with `1 < |V|`, any
   arc-partitioning family of arrow-simple walks `T i` from `order i` to `order (cyclicNext i)`
   consists automatically of simple directed paths.
2. **Existence of lexicographically minimal decompositions (`nonempty_cyclicDipathDecomposition`,
   `exists_isLexMinimal_cyclicDipathDecomposition`)**: slicing a closed Eulerian trail of `D` at
   the first-departure times of the `n` vertices produces a cyclic dipath decomposition, and
   well-foundedness of `List.Lex (· < ·)` on length-`n` lists yields a lexicographically minimal
   decomposition.
3. **Incident-path rerouting bounds (`length_le_add_incident_of_isLexMinimal`,
   `exists_incident_ge_half_of_isLexMinimal`)**: for any lexicographically minimal decomposition
   `d` and any vertex `u` visited by `d.path i`, the two decomposition paths incident to `u` have
   combined length at least `(d.path i).length`, so one of them has length at least `B / 2` for
   any `B ≤ (d.path i).length`.

## Main declarations

- `isPath_of_cyclicTrailCover`, `cyclicDipathDecompositionOfTrails`
- `nonempty_cyclicDipathDecomposition`, `exists_isLexMinimal_cyclicDipathDecomposition`
- `CyclicDipathDecomposition.length_le_add_incident_of_isLexMinimal`,
  `CyclicDipathDecomposition.exists_incident_ge_half_of_isLexMinimal`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  -  (existence of a cyclic `n`-dipath decomposition minimizing path
    lengths lexicographically and the incident-dipath halving step, lines 147–156):
    `exists_isLexMinimal_cyclicDipathDecomposition`,
    `CyclicDipathDecomposition.length_le_add_incident_of_isLexMinimal`,
    `CyclicDipathDecomposition.exists_incident_ge_half_of_isLexMinimal`.

## Formalization Notes

None. All results in this module are proved under standard Lean axioms.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2210_10259

section TrailCover

private def castEndpoints {V : Type*} {Q : V → V → Type*} {s s' t t' : V}
    (p : TauCeti.ArrowWalk Q s t) (hs : s = s') (ht : t = t') : TauCeti.ArrowWalk Q s' t' :=
  hs ▸ ht ▸ p

@[simp] private lemma arrows_castEndpoints {V : Type*} {Q : V → V → Type*} {s s' t t' : V}
    (p : TauCeti.ArrowWalk Q s t) (hs : s = s') (ht : t = t') :
    (castEndpoints p hs ht).arrows = p.arrows := by subst hs; subst ht; rfl

@[simp] private lemma length_castEndpoints {V : Type*} {Q : V → V → Type*} {s s' t t' : V}
    (p : TauCeti.ArrowWalk Q s t) (hs : s = s') (ht : t = t') :
    (castEndpoints p hs ht).length = p.length := by subst hs; subst ht; rfl

@[simp] private lemma vertices_castEndpoints {V : Type*} {Q : V → V → Type*} {s s' t t' : V}
    (p : TauCeti.ArrowWalk Q s t) (hs : s = s') (ht : t = t') :
    (castEndpoints p hs ht).vertices = p.vertices := by subst hs; subst ht; rfl

private lemma isPath_castEndpoints {V : Type*} {Q : V → V → Type*} {s s' t t' : V}
    {p : TauCeti.ArrowWalk Q s t} (hp : p.IsPath) (hs : s = s') (ht : t = t') :
    (castEndpoints p hs ht).IsPath := by subst hs; subst ht; exact hp

private lemma eq_of_isPath_of_arrows_subset {V : Type*} {Q : V → V → Type*} {s v : V}
    {p w : TauCeti.ArrowWalk Q s v} (hp : p.IsPath) (hw : w.arrows.Nodup)
    (hsub : w.arrows ⊆ p.arrows) : w = p := by
  induction p with
  | nil =>
    cases w with
    | nil => rfl
    | cons w' e =>
      have hmem := hsub (by simp : ⟨_, _, e⟩ ∈ (TauCeti.ArrowWalk.cons (Q := Q) w' e).arrows)
      simp at hmem
  | @cons z u p' e ih =>
    change Q z u at e
    have hp' : TauCeti.ArrowWalk.IsPath (Q := Q) p' := hp.of_cons
    have hu_notMem : u ∉ TauCeti.ArrowWalk.vertices (Q := Q) p' :=
      hp.target_notMem_vertices_of_cons
    cases w with
    | nil => exact False.elim (hu_notMem (@Quiver.Path.start_mem_vertices V ⟨Q⟩ s z p'))
    | @cons z' _ w' e' =>
      change Q z' u at e'
      have hlast : (⟨z', u, e'⟩ : Σ x y, Q x y) ∈
          (TauCeti.ArrowWalk.cons (Q := Q) p' e).arrows :=
        hsub (by simp [TauCeti.ArrowWalk.arrows_cons])
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hlast
      rcases hlast with h_in | h_eq
      · exfalso; apply hu_notMem
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) h_in)
      · obtain ⟨hz, hrest⟩ := Sigma.mk.inj_iff.mp h_eq; subst hz
        obtain ⟨-, he_heq⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hrest)
        have he_eq : e' = e := eq_of_heq he_heq; subst he_eq
        rw [TauCeti.ArrowWalk.arrows_cons, List.nodup_append] at hw
        have hnot : (⟨z', u, e'⟩ : Σ x y, Q x y) ∉ TauCeti.ArrowWalk.arrows (Q := Q) w' :=
          fun hm ↦ hw.2.2 _ hm _ (List.mem_singleton_self _) rfl
        have hsub' : TauCeti.ArrowWalk.arrows (Q := Q) w' ⊆
            TauCeti.ArrowWalk.arrows (Q := Q) p' := fun a ha ↦ by
          have ha' : a ∈ (TauCeti.ArrowWalk.cons (Q := Q) p' e').arrows :=
            hsub (by rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl ha)
          rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha'
          exact ha'.resolve_right fun hEq ↦ hnot (hEq ▸ ha)
        rw [ih hp' hw.1 hsub']

private def walkUpTo {V : Type*} {H : Digraph V} {n : ℕ} (hn0 : 0 < n) (order : Fin n ≃ V)
    (S : ∀ r : Fin n, TauCeti.ArrowWalk H.AdjHom (order r) (order (cyclicNext r))) :
    ∀ (k : ℕ), k ≤ n →
      TauCeti.ArrowWalk H.AdjHom (order ⟨0, hn0⟩) (order ⟨k % n, Nat.mod_lt k hn0⟩)
  | 0, _ => castEndpoints (TauCeti.ArrowWalk.nil (order ⟨0, hn0⟩)) rfl
      (congrArg order (Fin.ext (Nat.zero_mod n).symm))
  | k + 1, hk1 =>
    let hk : k < n := Nat.lt_of_succ_le hk1
    (castEndpoints (walkUpTo hn0 order S k (Nat.le_of_lt hk)) rfl
      (congrArg order (Fin.ext (Nat.mod_eq_of_lt hk)))).comp
      (castEndpoints (S ⟨k, hk⟩) rfl (congrArg order (Fin.ext (cyclicNext_val ⟨k, hk⟩))))

private lemma mem_arrows_walkUpTo {V : Type*} {H : Digraph V} {n : ℕ} (hn0 : 0 < n)
    (order : Fin n ≃ V)
    (S : ∀ r : Fin n, TauCeti.ArrowWalk H.AdjHom (order r) (order (cyclicNext r)))
    (k : ℕ) (hk : k ≤ n) (a : Σ x y, H.AdjHom x y) :
    a ∈ (walkUpTo hn0 order S k hk).arrows ↔ ∃ r : Fin n, r.val < k ∧ a ∈ (S r).arrows := by
  induction k with
  | zero => unfold walkUpTo; rw [arrows_castEndpoints, TauCeti.ArrowWalk.arrows_nil]; simp
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    unfold walkUpTo
    rw [TauCeti.ArrowWalk.arrows_comp, arrows_castEndpoints, arrows_castEndpoints,
      List.mem_append, ih (Nat.le_of_lt hlt)]
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr, ha⟩ | ha)
      exacts [⟨r, Nat.lt_succ_of_lt hr, ha⟩, ⟨⟨k, hlt⟩, Nat.lt_succ_self k, ha⟩]
    · rintro ⟨r, hr, ha⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | heq
      exacts [Or.inl ⟨r, hr', ha⟩, Or.inr ((Fin.ext heq : r = ⟨k, hlt⟩) ▸ ha)]

private lemma nodup_arrows_walkUpTo {V : Type*} {H : Digraph V} {n : ℕ} (hn0 : 0 < n)
    (order : Fin n ≃ V)
    (S : ∀ r : Fin n, TauCeti.ArrowWalk H.AdjHom (order r) (order (cyclicNext r)))
    (hnodup : ∀ r : Fin n, (S r).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (S i).arrows.Disjoint (S j).arrows) (k : ℕ) (hk : k ≤ n) :
    (walkUpTo hn0 order S k hk).arrows.Nodup := by
  induction k with
  | zero => unfold walkUpTo; rw [arrows_castEndpoints, TauCeti.ArrowWalk.arrows_nil]; simp
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    unfold walkUpTo
    rw [TauCeti.ArrowWalk.arrows_comp, arrows_castEndpoints, arrows_castEndpoints]
    refine (ih (Nat.le_of_lt hlt)).append (hnodup ⟨k, hlt⟩) fun a ha₁ ha₂ ↦ ?_
    obtain ⟨r, hr, har⟩ := (mem_arrows_walkUpTo hn0 order S k (Nat.le_of_lt hlt) a).mp ha₁
    exact hdisj (fun hEq ↦ Nat.ne_of_lt hr (congrArg Fin.val hEq)) har ha₂

private def liftDeleteArrows {V : Type*} {D : Digraph V}
    {F : Set (Σ x y, D.AdjHom x y)} {s : V} :
    ∀ {t : V} (w : TauCeti.ArrowWalk D.AdjHom s t),
      (∀ a ∈ w.arrows, a ∉ F) → TauCeti.ArrowWalk (D.deleteArrows F).AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ z y w e, hw =>
    (liftDeleteArrows w (fun a ha ↦ hw a (by simp [TauCeti.ArrowWalk.arrows_cons, ha]))).cons
      ⟨Digraph.deleteArrows_adj.mpr ⟨e, hw ⟨z, y, e⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])⟩⟩

private lemma deleteArrows_le {V : Type*} (D : Digraph V) (F : Set (Σ x y, D.AdjHom x y)) :
    D.deleteArrows F ≤ D := fun _ _ h ↦ (Digraph.deleteArrows_adj.mp h).choose.down

private def arrowInclusion {V : Type*} {D : Digraph V} {F : Set (Σ x y, D.AdjHom x y)}
    (b : Σ x y, (D.deleteArrows F).AdjHom x y) : Σ x y, D.AdjHom x y :=
  ⟨b.1, b.2.1, ⟨deleteArrows_le D F b.2.2.down⟩⟩

private lemma arrowInclusion_injective {V : Type*} {D : Digraph V}
    {F : Set (Σ x y, D.AdjHom x y)} : Injective (arrowInclusion (D := D) (F := F)) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  simp [Subsingleton.elim e₁ e₂]

private lemma map_arrowInclusion_liftDeleteArrows {V : Type*} {D : Digraph V}
    {F : Set (Σ x y, D.AdjHom x y)} {s t : V} (w : TauCeti.ArrowWalk D.AdjHom s t)
    (hw : ∀ a ∈ w.arrows, a ∉ F) :
    ((liftDeleteArrows w hw).arrows).map arrowInclusion = w.arrows := by
  induction w with
  | nil => simp [liftDeleteArrows]
  | @cons z y w e ih =>
    change D.AdjHom z y at e
    simp only [liftDeleteArrows, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      List.map_singleton, ih, arrowInclusion]

/-- In a minimally Eulerian finite digraph `D` on more than one vertex, every walk `T i` in an
arc-partitioning cyclic family of arrow-simple walks from `order i` to `order (cyclicNext i)` is
automatically a simple directed path. -/
theorem isPath_of_cyclicTrailCover {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V)
    (order : Fin (Fintype.card V) ≃ V)
    (T : ∀ i : Fin (Fintype.card V),
      TauCeti.ArrowWalk D.AdjHom (order i) (order (cyclicNext i)))
    (hnodup : ∀ i : Fin (Fintype.card V), (T i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (T i).arrows.Disjoint (T j).arrows)
    (hcov : ∀ a : Σ x y, D.AdjHom x y, ∃ i : Fin (Fintype.card V), a ∈ (T i).arrows)
    (i : Fin (Fintype.card V)) :
    (T i).IsPath := by
  classical
  by_contra hnotPath
  obtain ⟨p', hp', hsub⟩ := (T i).exists_isPath_arrows_subset
  have hnotSub : ¬ (T i).arrows ⊆ p'.arrows := fun hrev ↦
    hnotPath ((eq_of_isPath_of_arrows_subset hp' (hnodup i) hrev) ▸ hp')
  obtain ⟨⟨x₀, y₀, e₀⟩, ha₀_T, ha₀_not_p⟩ : ∃ a₀ ∈ (T i).arrows, a₀ ∉ p'.arrows := by
    by_contra hall; push Not at hall; exact hnotSub hall
  let F : Set (Σ x y, D.AdjHom x y) := {a | a ∈ (T i).arrows ∧ a ∉ p'.arrows}
  let H : Digraph V := D.deleteArrows F
  have hHD_lt : H < D := by
    refine lt_of_le_not_ge (deleteArrows_le D F) fun hDH ↦ ?_
    obtain ⟨e, he⟩ := Digraph.deleteArrows_adj.mp (hDH e₀.down)
    exact (Subsingleton.elim e e₀ ▸ he) ⟨ha₀_T, ha₀_not_p⟩
  have hp'_F : ∀ a ∈ p'.arrows, a ∉ F := fun a ha hF ↦ hF.2 ha
  have hTr_F : ∀ r : Fin (Fintype.card V), r ≠ i → ∀ a ∈ (T r).arrows, a ∉ F :=
    fun r hri a ha hF ↦ hdisj hri ha hF.1
  let S : ∀ r : Fin (Fintype.card V),
      TauCeti.ArrowWalk H.AdjHom (order r) (order (cyclicNext r)) :=
    fun r ↦ if hri : r = i then hri ▸ liftDeleteArrows p' hp'_F
      else liftDeleteArrows (T r) (hTr_F r hri)
  have hS_map : ∀ r : Fin (Fintype.card V),
      ((S r).arrows).map arrowInclusion = if r = i then p'.arrows else (T r).arrows := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp [S, map_arrowInclusion_liftDeleteArrows]
    · simp [S, hri, map_arrowInclusion_liftDeleteArrows]
  have hS_nodup : ∀ r : Fin (Fintype.card V), (S r).arrows.Nodup := fun r ↦ by
    refine List.Nodup.of_map arrowInclusion ?_
    rw [hS_map r]; split_ifs; exacts [hp'.nodup_arrows, hnodup r]
  have hS_disj : Pairwise fun r₁ r₂ ↦ (S r₁).arrows.Disjoint (S r₂).arrows := by
    intro r₁ r₂ hne b hb₁ hb₂
    have hm₁ := hS_map r₁ ▸ List.mem_map_of_mem (f := arrowInclusion) hb₁
    have hm₂ := hS_map r₂ ▸ List.mem_map_of_mem (f := arrowInclusion) hb₂
    by_cases h₁ : r₁ = i <;> by_cases h₂ : r₂ = i <;> simp only [h₁, h₂, ↓reduceIte] at hm₁ hm₂
    · exact hne (h₁.trans h₂.symm)
    · exact hdisj (fun h ↦ h₂ (h.symm.trans h₁)) (h₁.symm ▸ hsub hm₁) hm₂
    · exact hdisj (fun h ↦ h₁ (h.trans h₂)) hm₁ (h₂.symm ▸ hsub hm₂)
    · exact hdisj hne hm₁ hm₂
  have hS_cov : ∀ b : Σ x y, H.AdjHom x y, ∃ r : Fin (Fintype.card V), b ∈ (S r).arrows := by
    intro b
    obtain ⟨e, he⟩ := Digraph.deleteArrows_adj.mp b.2.2.down
    have hb_not_F : arrowInclusion b ∉ F := by simpa [arrowInclusion] using he
    obtain ⟨r, hr⟩ := hcov (arrowInclusion b)
    have hin : arrowInclusion b ∈ ((S r).arrows).map arrowInclusion := by
      rw [hS_map r]; by_cases hri : r = i <;> simp only [hri, ↓reduceIte]
      · exact Classical.byContradiction fun hnp ↦ hb_not_F ⟨hri ▸ hr, hnp⟩
      · exact hr
    obtain ⟨b', hb', hb_eq⟩ := List.mem_map.mp hin
    exact ⟨r, arrowInclusion_injective hb_eq ▸ hb'⟩
  let n := Fintype.card V
  have hn0 : 0 < n := by omega
  have hH_qsc : H.IsQuasiStronglyConnected := by
    refine Digraph.isQuasiStronglyConnected_iff.mpr ⟨order ⟨0, hn0⟩, fun v ↦ ?_⟩
    let r := order.symm v
    refine Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
      ⟨castEndpoints (walkUpTo hn0 order S r.val (Nat.le_of_lt r.isLt)) rfl ?_⟩
    have hfin : (⟨r.val % n, Nat.mod_lt r.val hn0⟩ : Fin n) = r :=
      Fin.ext (Nat.mod_eq_of_lt r.isLt)
    rw [hfin, order.apply_symm_apply]
  have : Nonempty V := hD.nonempty
  have hH_conn : H.toSimpleGraphInclusive.Connected := ⟨hH_qsc.preconnected⟩
  let W_H : TauCeti.ArrowWalk H.AdjHom (order ⟨0, hn0⟩) (order ⟨0, hn0⟩) :=
    castEndpoints (walkUpTo hn0 order S n le_rfl) rfl
      (congrArg order (Fin.ext (Nat.mod_self n)))
  have hW_eul : H.IsEulerianTrail W_H := by
    rw [Digraph.isEulerianTrail_iff]
    refine ⟨?_, fun b ↦ ?_⟩
    · dsimp only [W_H]; rw [arrows_castEndpoints]
      exact nodup_arrows_walkUpTo hn0 order S hS_nodup hS_disj n le_rfl
    · dsimp only [W_H]; rw [arrows_castEndpoints, mem_arrows_walkUpTo]
      obtain ⟨r, hr⟩ := hS_cov b; exact ⟨r, r.isLt, hr⟩
  have hH_bal : H.IsBalanced :=
    ((Digraph.exists_closed_isEulerianTrail_iff H (order ⟨0, hn0⟩)).mp ⟨W_H, hW_eul⟩).1
  exact (Digraph.isMinimallyEulerian_iff.mp hD).2.2 H hHD_lt ⟨hH_conn, hH_bal⟩

/-- Construct a `CyclicDipathDecomposition` of a minimally Eulerian digraph `D` (`1 < |V|`) from
any arc-partitioning cyclic family of arrow-simple directed walks. -/
def cyclicDipathDecompositionOfTrails {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V)
    (order : Fin (Fintype.card V) ≃ V)
    (T : ∀ i : Fin (Fintype.card V),
      TauCeti.ArrowWalk D.AdjHom (order i) (order (cyclicNext i)))
    (hnodup : ∀ i : Fin (Fintype.card V), (T i).arrows.Nodup)
    (hdisj : Pairwise fun i j ↦ (T i).arrows.Disjoint (T j).arrows)
    (hcov : ∀ a : Σ x y, D.AdjHom x y, ∃ i : Fin (Fintype.card V), a ∈ (T i).arrows) :
    CyclicDipathDecomposition D where
  order := order
  path := T
  isPath := isPath_of_cyclicTrailCover hD hn order T hnodup hdisj hcov
  pairwise_disjoint := hdisj
  mem_arrows := hcov

end TrailCover

section Existence

private def vertexAt {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) (k : ℕ) : V :=
  if hk : k < w.arrows.length then (w.arrows[k]).1 else t

private lemma getElem_of_getElem? {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) {x : α}
    (h : l[i]? = some x) : l[i]'hi = x :=
  Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)

private lemma vertexAt_lt {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) {k : ℕ} (hk : k < w.arrows.length) :
    vertexAt w k = (w.arrows[k]).1 := by
  dsimp only [vertexAt]; split_ifs; rfl

private lemma vertexAt_length {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) : vertexAt w w.arrows.length = t := by simp [vertexAt]

private lemma vertexAt_zero {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) : vertexAt w 0 = s := by
  induction w with
  | nil => simp [vertexAt]
  | @cons z y w' e ih =>
    change Q z y at e
    let wc : TauCeti.ArrowWalk Q s y := TauCeti.ArrowWalk.cons (Q := Q) w' e
    have hwc_arr : wc.arrows = TauCeti.ArrowWalk.arrows (Q := Q) w' ++ [⟨z, y, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons w' e
    change vertexAt wc 0 = s
    by_cases h0 : (TauCeti.ArrowWalk.arrows (Q := Q) w').length = 0
    · have hw0 : TauCeti.ArrowWalk.length (Q := Q) w' = 0 := by simpa using h0
      have hsz : s = z := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ s z w' hw0
      have hnil : TauCeti.ArrowWalk.arrows (Q := Q) w' = [] := List.eq_nil_of_length_eq_zero h0
      simp [vertexAt, hwc_arr, hnil, hsz]
    · have hpos : 0 < (TauCeti.ArrowWalk.arrows (Q := Q) w').length := Nat.pos_of_ne_zero h0
      have hpos' : 0 < wc.arrows.length := by rw [hwc_arr]; simp
      rw [vertexAt_lt wc hpos']
      refine (congrArg Sigma.fst (getElem_of_getElem? hpos' ?_)).trans
        ((vertexAt_lt _ hpos).symm.trans ih)
      rw [hwc_arr, List.getElem?_append_left hpos, List.getElem?_eq_getElem hpos]

private lemma arrows_snd_eq_vertexAt_succ {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) (k : ℕ) (hk : k < w.arrows.length) :
    (w.arrows[k]).2.1 = vertexAt w (k + 1) := by
  induction w with
  | nil => simp at hk
  | @cons z y w' e ih =>
    change Q z y at e
    let wc : TauCeti.ArrowWalk Q s y := TauCeti.ArrowWalk.cons (Q := Q) w' e
    let m := (TauCeti.ArrowWalk.arrows (Q := Q) w').length
    have hwc_arr : wc.arrows = TauCeti.ArrowWalk.arrows (Q := Q) w' ++ [⟨z, y, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons w' e
    have hwc_len : wc.arrows.length = m + 1 := by rw [hwc_arr, List.length_append]; rfl
    change (wc.arrows[k]'hk).2.1 = vertexAt wc (k + 1)
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hwc_len ▸ hk) with hkm | rfl
    · have h1 : wc.arrows[k]'hk = (TauCeti.ArrowWalk.arrows (Q := Q) w')[k]'hkm :=
        getElem_of_getElem? hk
          (by rw [hwc_arr, List.getElem?_append_left hkm, List.getElem?_eq_getElem hkm])
      rw [congrArg (fun a ↦ a.2.1) h1, ih hkm]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hkm) with hk1 | hk1
      · have hlt_wc : k + 1 < wc.arrows.length := by omega
        rw [vertexAt_lt _ hk1, vertexAt_lt wc hlt_wc]
        exact (congrArg Sigma.fst (getElem_of_getElem? hlt_wc
          (by rw [hwc_arr, List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1]))).symm
      · have hlt_wc : m < wc.arrows.length := by omega
        have hk1' : k + 1 = m := hk1
        rw [hk1', vertexAt_length, vertexAt_lt wc hlt_wc]
        exact (congrArg Sigma.fst (getElem_of_getElem? hlt_wc (x := ⟨z, y, e⟩)
          (by rw [hwc_arr, List.getElem?_append_right (le_rfl : m ≤ m)]; simp [m]))).symm
    · have hk_ge : ¬ m + 1 < wc.arrows.length := by omega
      have hlast : wc.arrows[m]'hk = ⟨z, y, e⟩ :=
        getElem_of_getElem? hk
          (by rw [hwc_arr, List.getElem?_append_right (le_rfl : m ≤ m)]; simp [m])
      rw [congrArg (fun a ↦ a.2.1) hlast]
      dsimp only [vertexAt]; split_ifs; rfl

private def castArrow {V : Type*} {Q : V → V → Type*} (a : Σ x y, Q x y) {x' y' : V}
    (hx : a.1 = x') (hy : a.2.1 = y') : Q x' y' := hx ▸ hy ▸ a.2.2

private lemma sigma_castArrow {V : Type*} {Q : V → V → Type*} (a : Σ x y, Q x y) {x' y' : V}
    (hx : a.1 = x') (hy : a.2.1 = y') :
    (⟨x', y', castArrow a hx hy⟩ : Σ x y, Q x y) = a := by
  rcases a with ⟨x, y, e⟩; dsimp at hx hy; subst hx; subst hy; rfl

private def sliceWalk {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) (a : ℕ) :
    ∀ (b : ℕ), a ≤ b → b ≤ w.arrows.length → TauCeti.ArrowWalk Q (vertexAt w a) (vertexAt w b)
  | 0, hab, _ =>
    castEndpoints (TauCeti.ArrowWalk.nil _) rfl (by rw [Nat.eq_zero_of_le_zero hab])
  | b + 1, hab, hb =>
    if hEq : a = b + 1 then
      castEndpoints (TauCeti.ArrowWalk.nil _) rfl (by rw [hEq])
    else
      (sliceWalk w a b (by omega) (Nat.le_of_lt hb)).cons
        (castArrow (w.arrows[b]'hb) (vertexAt_lt w hb).symm
          (arrows_snd_eq_vertexAt_succ w b hb))

private lemma arrows_sliceWalk {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : TauCeti.ArrowWalk Q s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.arrows.length) :
    (sliceWalk w a b hab hb).arrows = (w.arrows.take b).drop a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [sliceWalk]
  | succ b ih =>
    simp only [sliceWalk]
    split_ifs with hEq
    · subst hEq; simp [List.drop_eq_nil_of_le (List.length_take_le _ _)]
    · have hab' : a ≤ b := by omega
      have hlen_take : a ≤ (w.arrows.take b).length := by
        rw [List.length_take]; omega
      rw [TauCeti.ArrowWalk.arrows_cons, ih hab' (Nat.le_of_lt hb), sigma_castArrow,
        List.take_succ_eq_append_getElem hb, List.drop_append_of_le_length hlen_take]

private lemma mem_take_drop_iff {α : Type*} (l : List α) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ l.length) (x : α) :
    x ∈ (l.take b).drop a ↔ ∃ (k : ℕ) (hk : k < l.length), a ≤ k ∧ k < b ∧ l[k] = x := by
  rw [List.mem_iff_getElem]
  have hlen : ((l.take b).drop a).length = b - a := by simp [Nat.min_eq_left hb]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩; rw [hlen] at hi
    refine ⟨a + i, by omega, by omega, by omega, ?_⟩
    rw [List.getElem_drop, List.getElem_take]
  · rintro ⟨k, hk, hak, hkb, rfl⟩
    refine ⟨k - a, by omega, ?_⟩
    rw [List.getElem_drop, List.getElem_take]; congr 1; omega

/-- Every minimally Eulerian finite digraph on more than one vertex admits a cyclic edge-disjoint
directed-path decomposition. -/
theorem nonempty_cyclicDipathDecomposition {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V) :
    Nonempty (CyclicDipathDecomposition D) := by
  classical
  obtain ⟨v₀⟩ := hD.nonempty
  obtain ⟨W, hW⟩ := (Digraph.exists_closed_isEulerianTrail_iff D v₀).mpr
    ⟨hD.isBalanced, fun u _ ↦ hD.connected.preconnected v₀ u⟩
  obtain ⟨hW_nd, hW_cov⟩ := Digraph.isEulerianTrail_iff.mp hW
  let M := W.arrows.length
  let arrFst (idx : Fin M) : V := (W.arrows[idx.val]'idx.isLt).1
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hex_arrow : ∀ u : V, ∃ idx : Fin M, arrFst idx = u := fun u ↦ by
    obtain ⟨w, hwu⟩ := exists_ne u
    rcases Relation.ReflTransGen.cases_head (hD.isStronglyConnected.reflTransGen u w) with
      rfl | ⟨y, huy, -⟩
    · exact absurd rfl hwu
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hW_cov ⟨u, y, ⟨huy⟩⟩)
      exact ⟨⟨k, hk⟩, congrArg Sigma.fst hget⟩
  have hM0 : 0 < M := Fin.pos (hex_arrow v₀).choose
  let idxSet (u : V) : Finset (Fin M) := Finset.univ.filter fun idx ↦ arrFst idx = u
  have hidx_ne : ∀ u : V, (idxSet u).Nonempty := fun u ↦
    let ⟨idx, hidx⟩ := hex_arrow u; ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
  let firstIdx (u : V) : Fin M := (idxSet u).min' (hidx_ne u)
  have hfirst_fst : ∀ u : V, arrFst (firstIdx u) = u := fun u ↦
    (Finset.mem_filter.mp ((idxSet u).min'_mem (hidx_ne u))).2
  have hfirst_inj : Injective firstIdx := fun u₁ u₂ h ↦
    (hfirst_fst u₁).symm.trans ((congrArg arrFst h).trans (hfirst_fst u₂))
  have hfirst_v₀ : firstIdx v₀ = ⟨0, hM0⟩ := by
    have h0_mem : (⟨0, hM0⟩ : Fin M) ∈ idxSet v₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [arrFst]; rw [← vertexAt_lt W hM0, vertexAt_zero]
    exact Fin.ext (Nat.eq_zero_of_le_zero ((idxSet v₀).min'_le ⟨0, hM0⟩ h0_mem))
  let S : Finset (Fin M) := Finset.univ.image firstIdx
  let n := Fintype.card V
  have hn0 : 0 < n := by omega
  have hcardS : #S = n := by
    dsimp only [S, n]; rw [Finset.card_image_of_injective _ hfirst_inj, Finset.card_univ]
  let iso : Fin n ≃o S := S.orderIsoOfFin hcardS
  let equivSV : S ≃ V :=
    { toFun := fun s ↦ arrFst s.1
      invFun := fun u ↦ ⟨firstIdx u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      left_inv := fun ⟨idx, hidx⟩ ↦ by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hidx
        exact Subtype.ext (congrArg firstIdx (hfirst_fst u))
      right_inv := hfirst_fst }
  let order : Fin n ≃ V := iso.toEquiv.trans equivSV
  have horder_eq : ∀ i : Fin n, order i = vertexAt W (iso i).1.val := fun i ↦
    (vertexAt_lt W (iso i).1.isLt).symm
  have hiso0 : (iso ⟨0, hn0⟩).1 = ⟨0, hM0⟩ := by
    let s₀ : S := ⟨firstIdx v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
    have h0le : (⟨0, hn0⟩ : Fin n) ≤ iso.symm s₀ := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    have hle' : iso ⟨0, hn0⟩ ≤ s₀ := (iso.apply_symm_apply s₀) ▸ iso.monotone h0le
    have hle : (iso ⟨0, hn0⟩).1 ≤ firstIdx v₀ := hle'
    rw [hfirst_v₀] at hle
    exact Fin.ext (Nat.eq_zero_of_le_zero hle)
  let endPos (i : Fin n) : ℕ := if i.val + 1 < n then (iso (cyclicNext i)).1.val else M
  have hstart_lt_end : ∀ i : Fin n, (iso i).1.val < endPos i := fun i ↦ by
    dsimp only [endPos]; split_ifs with hlt
    · exact iso.strictMono (by rw [Fin.lt_def, cyclicNext_val, Nat.mod_eq_of_lt hlt]; omega)
    · exact (iso i).1.isLt
  have hend_le_M : ∀ i : Fin n, endPos i ≤ M := fun i ↦ by
    dsimp only [endPos]; split_ifs with hlt
    · exact Nat.le_of_lt (iso (cyclicNext i)).1.isLt
    · exact le_rfl
  have hend_vertex : ∀ i : Fin n, vertexAt W (endPos i) = order (cyclicNext i) := fun i ↦ by
    dsimp only [endPos]; split_ifs with hlt
    · exact (horder_eq (cyclicNext i)).symm
    · have hlast : i.val + 1 = n := by omega
      have hnext0 : cyclicNext i = ⟨0, hn0⟩ := by ext; simp [cyclicNext_val, hlast]
      rw [vertexAt_length, hnext0, horder_eq ⟨0, hn0⟩, congrArg Fin.val hiso0, vertexAt_zero]
  let T : ∀ i : Fin n, TauCeti.ArrowWalk D.AdjHom (order i) (order (cyclicNext i)) :=
    fun i ↦ castEndpoints
      (sliceWalk W (iso i).1.val (endPos i) (Nat.le_of_lt (hstart_lt_end i)) (hend_le_M i))
      (horder_eq i).symm (hend_vertex i)
  have hT_arrows : ∀ i : Fin n,
      (T i).arrows = (W.arrows.take (endPos i)).drop (iso i).1.val := fun i ↦ by
    simp [T, arrows_sliceWalk]
  have hT_nodup : ∀ i : Fin n, (T i).arrows.Nodup := fun i ↦ by
    rw [hT_arrows i]; exact hW_nd.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  have hT_disj : Pairwise fun i j ↦ (T i).arrows.Disjoint (T j).arrows := by
    intro i j hij a hai haj
    rw [hT_arrows i, mem_take_drop_iff W.arrows (Nat.le_of_lt (hstart_lt_end i)) (hend_le_M i)]
      at hai
    rw [hT_arrows j, mem_take_drop_iff W.arrows (Nat.le_of_lt (hstart_lt_end j)) (hend_le_M j)]
      at haj
    obtain ⟨k₁, hk₁, hlo₁, hhi₁, rfl⟩ := hai
    obtain ⟨k₂, hk₂, hlo₂, hhi₂, heq⟩ := haj
    have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff hW_nd).mp heq.symm; subst hk_eq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hil : i.val + 1 < n := by omega
      have hend_le : endPos i ≤ (iso j).1.val := by
        simp only [endPos, hil, ↓reduceIte]
        refine iso.monotone ?_
        rw [Fin.le_iff_val_le_val, cyclicNext_val, Nat.mod_eq_of_lt hil]
        exact hlt
      omega
    · have hjl : j.val + 1 < n := by omega
      have hend_le : endPos j ≤ (iso i).1.val := by
        simp only [endPos, hjl, ↓reduceIte]
        refine iso.monotone ?_
        rw [Fin.le_iff_val_le_val, cyclicNext_val, Nat.mod_eq_of_lt hjl]
        exact hgt
      omega
  have hT_cov : ∀ a : Σ x y, D.AdjHom x y, ∃ i : Fin n, a ∈ (T i).arrows := fun a ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hW_cov a)
    let leSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (iso i).1.val ≤ k
    have hle_ne : leSet.Nonempty := ⟨⟨0, hn0⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [congrArg Fin.val hiso0]; exact Nat.zero_le k⟩⟩
    let i := leSet.max' hle_ne
    have hi_le : (iso i).1.val ≤ k := (Finset.mem_filter.mp (leSet.max'_mem hle_ne)).2
    have hk_lt : k < endPos i := by
      dsimp only [endPos]; split_ifs with hil
      · by_contra hge
        have hle_max := leSet.le_max' (cyclicNext i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
        rw [Fin.le_iff_val_le_val, cyclicNext_val, Nat.mod_eq_of_lt hil] at hle_max; omega
      · omega
    refine ⟨i, ?_⟩
    rw [hT_arrows i, mem_take_drop_iff W.arrows (Nat.le_of_lt (hstart_lt_end i)) (hend_le_M i)]
    exact ⟨k, hk, hi_le, hk_lt, rfl⟩
  exact ⟨cyclicDipathDecompositionOfTrails hD hn order T hT_nodup hT_disj hT_cov⟩

private lemma wf_lex_fixedLength :
    ∀ k : ℕ, WellFounded
      (InvImage (List.Lex (· < ·)) (Subtype.val : {l : List ℕ // l.length = k} → List ℕ))
  | 0 => WellFounded.intro fun ⟨l, hl⟩ ↦ Acc.intro _ fun ⟨l', hl'⟩ hlex ↦ by
      cases l <;> cases l' <;> simp at hl hl'; cases hlex
  | k + 1 => by
    let splitHead : {l : List ℕ // l.length = k + 1} → ℕ × {l : List ℕ // l.length = k} :=
      fun ⟨l, hl⟩ ↦ (l.head (List.ne_nil_of_length_eq_add_one hl), ⟨l.tail, by simp [hl]⟩)
    have hwf_prod := WellFounded.prod_lex
      (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop)) (wf_lex_fixedLength k)
    refine Subrelation.wf (fun {x y} hlex ↦ ?_) (InvImage.wf splitHead hwf_prod)
    rcases x with ⟨_ | ⟨a, xs⟩, hx⟩ <;> rcases y with ⟨_ | ⟨b, ys⟩, hy⟩
    · simp at hx
    · simp at hx
    · simp at hy
    · cases hlex with
      | rel hab => exact Prod.Lex.left _ _ hab
      | cons htail => exact Prod.Lex.right _ htail

/-- Every minimally Eulerian finite digraph `D` on more than one vertex admits a lexicographically
minimal cyclic dipath decomposition. -/
theorem exists_isLexMinimal_cyclicDipathDecomposition {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V) :
    ∃ d : CyclicDipathDecomposition D, d.IsLexMinimal := by
  obtain ⟨d₀⟩ := nonempty_cyclicDipathDecomposition hD hn
  let toFixed (d : CyclicDipathDecomposition D) : {l : List ℕ // l.length = Fintype.card V} :=
    ⟨d.sortedLengths, d.length_sortedLengths⟩
  have hwf := InvImage.wf toFixed (wf_lex_fixedLength (Fintype.card V))
  obtain ⟨d, -, hd_min⟩ := hwf.has_min Set.univ ⟨d₀, Set.mem_univ d₀⟩
  exact ⟨d, d.isLexMinimal_iff.mpr fun d' ↦ hd_min d' (Set.mem_univ d')⟩

end Existence

section Rerouting

private lemma exists_comp_of_mem_vertices {V : Type*} {Q : V → V → Type*} {s t u : V}
    (p : TauCeti.ArrowWalk Q s t) (hu : u ∈ p.vertices) :
    ∃ (p₁ : TauCeti.ArrowWalk Q s u) (p₂ : TauCeti.ArrowWalk Q u t), p = p₁.comp p₂ := by
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hu; subst hu
    exact ⟨TauCeti.ArrowWalk.nil (Q := Q) u, TauCeti.ArrowWalk.nil (Q := Q) u, rfl⟩
  | @cons z y p' e ih =>
    change Q z y at e
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with hu' | h_eq
    · obtain ⟨p₁, p₂, rfl⟩ := ih hu'; exact ⟨p₁, TauCeti.ArrowWalk.cons (Q := Q) p₂ e, rfl⟩
    · subst h_eq
      exact ⟨TauCeti.ArrowWalk.cons (Q := Q) p' e, TauCeti.ArrowWalk.nil (Q := Q) u, rfl⟩

private def shiftIndex {n : ℕ} (i : Fin n) : Fin n ≃ Fin n where
  toFun t := ⟨(i.val + t.val) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun s := ⟨(s.val + (n - i.val)) % n, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv t := by
    ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + t.val + (n - i.val) = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  right_inv s := by
    ext; dsimp only
    rw [Nat.add_mod i.val, Nat.mod_mod, ← Nat.add_mod,
      show i.val + (s.val + (n - i.val)) = s.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

private lemma shiftIndex_cyclicNext {n : ℕ} (i t : Fin n) :
    shiftIndex i (cyclicNext t) = cyclicNext (shiftIndex i t) := by
  ext; simp only [shiftIndex, Equiv.coe_fn_mk, cyclicNext_val]
  rw [Nat.add_mod i.val, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((i.val + t.val) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma shiftIndex_cyclicPrev {n : ℕ} (i t : Fin n) :
    shiftIndex i (cyclicPrev t) = cyclicPrev (shiftIndex i t) :=
  (cyclicNextEquiv n).injective (by simp [← shiftIndex_cyclicNext])

private lemma eq_of_perm_of_pairwise_ge {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂)
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a xs ih =>
    cases l₂ with
    | nil => have hlen := hp.length_eq; simp at hlen
    | cons b ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hba : a ≤ b := (List.mem_cons.mp (hp.subset List.mem_cons_self)).elim
        le_of_eq (h₂.1 a)
      have hab : b ≤ a := (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim
        le_of_eq (h₁.1 b)
      obtain rfl : a = b := le_antisymm hba hab
      rw [ih (List.Perm.cons_inv hp) h₁.2 h₂.2]

private def shiftDecomposition {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (i : Fin (Fintype.card V)) :
    CyclicDipathDecomposition D where
  order := (shiftIndex i).trans d.order
  path t := castEndpoints (d.path (shiftIndex i t))
    (Equiv.trans_apply (shiftIndex i) d.order t).symm
    ((congrArg d.order (shiftIndex_cyclicNext i t).symm).trans
      (Equiv.trans_apply (shiftIndex i) d.order (cyclicNext t)).symm)
  isPath t := isPath_castEndpoints (d.isPath (shiftIndex i t)) _ _
  pairwise_disjoint t₁ t₂ hne := by
    simp only [arrows_castEndpoints]
    exact d.pairwise_disjoint ((shiftIndex i).injective.ne hne)
  mem_arrows a := by
    obtain ⟨s, hs⟩ := d.mem_arrows a
    refine ⟨(shiftIndex i).symm s, ?_⟩
    simp only [arrows_castEndpoints]
    rw [(shiftIndex i).apply_symm_apply]
    exact hs

private lemma length_path_shiftDecomposition {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (i t : Fin (Fintype.card V)) :
    ((shiftDecomposition d i).path t).length = (d.path (shiftIndex i t)).length := by
  dsimp only [shiftDecomposition]; rw [length_castEndpoints]

private lemma vertices_path_shiftDecomposition {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (i t : Fin (Fintype.card V)) :
    ((shiftDecomposition d i).path t).vertices = (d.path (shiftIndex i t)).vertices := by
  dsimp only [shiftDecomposition]; rw [vertices_castEndpoints]

private lemma sortedLengths_shiftDecomposition {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (i : Fin (Fintype.card V)) :
    (shiftDecomposition d i).sortedLengths = d.sortedLengths := by
  let n := Fintype.card V
  have hperm_idx : List.Perm ((List.finRange n).map (shiftIndex i)) (List.finRange n) := by
    refine List.perm_of_nodup_nodup_toFinset_eq
      ((List.nodup_finRange n).map (shiftIndex i).injective) (List.nodup_finRange n) ?_
    ext s; simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨(shiftIndex i).symm s, (shiftIndex i).apply_symm_apply s⟩
  have hperm_len : List.Perm (shiftDecomposition d i).lengthList d.lengthList := by
    rw [CyclicDipathDecomposition.lengthList_def, CyclicDipathDecomposition.lengthList_def]
    have hmap : ((List.finRange n).map fun t ↦ ((shiftDecomposition d i).path t).length) =
        ((List.finRange n).map (shiftIndex i)).map (fun s ↦ (d.path s).length) := by
      simp [length_path_shiftDecomposition, List.map_map]
    rw [hmap]; exact hperm_idx.map _
  exact eq_of_perm_of_pairwise_ge
    (((shiftDecomposition d i).sortedLengths_perm_lengthList.trans hperm_len).trans
      d.sortedLengths_perm_lengthList.symm)
    (shiftDecomposition d i).pairwise_ge_sortedLengths d.pairwise_ge_sortedLengths

private lemma count_map_eq_sum {α : Type*} (xs : List α) (f : α → ℕ) (m : ℕ) :
    (xs.map f).count m = (xs.map fun x ↦ if f x = m then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, List.sum_cons, ih, beq_iff_eq]
    split_ifs <;> omega

private lemma count_lengthList_eq_sum {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (m : ℕ) :
    d.lengthList.count m =
      ∑ t : Fin (Fintype.card V), if (d.path t).length = m then 1 else 0 := by
  rw [CyclicDipathDecomposition.lengthList_def, count_map_eq_sum, Fin.sum_univ_def]

private lemma count_eq_zero_of_pairwise_ge_of_lt {a m : ℕ} {xs : List ℕ}
    (hp : (a :: xs).Pairwise (· ≥ ·)) (hlt : a < m) : (a :: xs).count m = 0 := by
  rw [List.count_eq_zero]; intro hm; rw [List.pairwise_cons] at hp
  rcases List.mem_cons.mp hm with rfl | hy'
  · omega
  · have := hp.1 m hy'; omega

private lemma lex_of_pairwise_ge_of_count_lt {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)) {L : ℕ}
    (hgt : ∀ m > L, l₁.count m = l₂.count m) (hlt : l₁.count L < l₂.count L) :
    List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp at hlt hlen
  | cons a xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b ys =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact List.Lex.rel hab
      · rw [List.pairwise_cons] at h₁ h₂
        have hgt' : ∀ m > L, xs.count m = ys.count m := fun m hm ↦ by
          have h := hgt m hm; simp only [List.count_cons] at h; omega
        have hlt' : xs.count L < ys.count L := by simp only [List.count_cons] at hlt; omega
        exact List.Lex.cons (ih (Nat.succ.inj hlen) h₁.2 h₂.2 hgt' hlt')
      · exfalso
        have hc₂ : (b :: ys).count a = 0 := count_eq_zero_of_pairwise_ge_of_lt h₂ hba
        have hc₁ : 1 ≤ (a :: xs).count a := by simp
        rcases lt_trichotomy L a with hLa | rfl | haL
        · have := hgt a hLa; omega
        · omega
        · have := count_eq_zero_of_pairwise_ge_of_lt h₂ (hba.trans haL); omega

private def reroutePerm {n : ℕ} (hn : 1 < n) (r : Fin n) (hr : 2 ≤ r.val) : Fin n ≃ Fin n where
  toFun t :=
    if t.val = 0 then ⟨0, by omega⟩
    else if t.val = 1 then r
    else if htr : t.val ≤ r.val then ⟨t.val - 1, by have := r.isLt; omega⟩
    else t
  invFun s :=
    if s.val = 0 then ⟨0, by omega⟩
    else if s.val = r.val then ⟨1, hn⟩
    else if hsr : s.val < r.val then ⟨s.val + 1, by have := r.isLt; omega⟩
    else s
  left_inv t := by
    have := t.isLt; have := r.isLt; dsimp only; split_ifs <;> ext <;> simp_all <;> omega
  right_inv s := by
    have := s.isLt; have := r.isLt; dsimp only; split_ifs <;> ext <;> simp_all <;> omega

private lemma length_zero_le_add_incident_of_isLexMinimal {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V) {d : CyclicDipathDecomposition D}
    (hlex : d.IsLexMinimal) {u : V} (hu : u ∈ (d.path ⟨0, by omega⟩).vertices) :
    (d.path ⟨0, by omega⟩).length ≤
      (d.path (cyclicPrev (d.order.symm u))).length + (d.path (d.order.symm u)).length := by
  classical
  let n := Fintype.card V
  have hn0 : 0 < n := by omega
  let z₀ : Fin n := ⟨0, hn0⟩
  let z₁ : Fin n := ⟨1, hn⟩
  have hz₁_eq : cyclicNext z₀ = z₁ := Fin.ext (by rw [cyclicNext_val]; exact Nat.mod_eq_of_lt hn)
  let r : Fin n := d.order.symm u
  have hr_ord : d.order r = u := d.order.apply_symm_apply u
  change (d.path z₀).length ≤ (d.path (cyclicPrev r)).length + (d.path r).length
  by_cases hr0 : r = z₀
  · rw [hr0]; omega
  by_cases hr1 : r = z₁
  · have hprev : cyclicPrev r = z₀ := by rw [hr1, ← hz₁_eq, cyclicPrev_cyclicNext]
    rw [hprev]; omega
  have hr_ge2 : 2 ≤ r.val := by
    have h0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
    have h1 : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h); omega
  have hn3 : 3 ≤ n := by have := r.isLt; omega
  let rm1 : Fin n := cyclicPrev r
  have hrm1_val : rm1.val = r.val - 1 := by
    dsimp only [rm1]
    rw [cyclicPrev_val, show r.val + n - 1 = (r.val - 1) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < n)]
  by_contra hlt_sum; push Not at hlt_sum
  obtain ⟨P₁_raw, P₂_raw, hcomp⟩ := exists_comp_of_mem_vertices (d.path z₀) hu
  let P₁ : TauCeti.ArrowWalk D.AdjHom (d.order z₀) (d.order r) :=
    castEndpoints P₁_raw rfl hr_ord.symm
  let P₂ : TauCeti.ArrowWalk D.AdjHom (d.order r) (d.order z₁) :=
    castEndpoints P₂_raw hr_ord.symm (congrArg d.order hz₁_eq)
  have hP_arrows : (d.path z₀).arrows = P₁.arrows ++ P₂.arrows := by
    simp [P₁, P₂, hcomp, TauCeti.ArrowWalk.arrows_comp]
  have hP_len : (d.path z₀).length = P₁.length + P₂.length := by
    rw [← TauCeti.ArrowWalk.length_arrows, hP_arrows, List.length_append,
      TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.length_arrows]
  have hP₁_pos : 0 < P₁.length := Nat.pos_of_ne_zero fun h0 ↦
    hr0 (d.order.injective (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ _ _ P₁ h0).symm)
  have hP₂_pos : 0 < P₂.length := Nat.pos_of_ne_zero fun h0 ↦
    hr1 (d.order.injective (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ _ _ P₂ h0))
  have hP_nd := List.nodup_append.mp (hP_arrows ▸ d.nodup_arrows z₀)
  let Qr : TauCeti.ArrowWalk D.AdjHom (d.order rm1) (d.order (cyclicNext r)) :=
    (castEndpoints (d.path rm1) rfl (congrArg d.order (cyclicNext_cyclicPrev r))).comp (d.path r)
  have hQr_arrows : Qr.arrows = (d.path rm1).arrows ++ (d.path r).arrows := by
    simp [Qr, TauCeti.ArrowWalk.arrows_comp]
  have hrm1_ne_r : rm1 ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
  have hQr_nd : Qr.arrows.Nodup :=
    hQr_arrows ▸ (d.nodup_arrows rm1).append (d.nodup_arrows r) (d.pairwise_disjoint hrm1_ne_r)
  have hQr_len : Qr.length = (d.path rm1).length + (d.path r).length := by
    rw [← TauCeti.ArrowWalk.length_arrows, hQr_arrows, List.length_append,
      TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.length_arrows]
  let perm := reroutePerm hn r hr_ge2
  let order' : Fin n ≃ V := perm.trans d.order
  have hperm_zero : perm z₀ = z₀ := by simp [perm, reroutePerm, z₀]
  have hperm_one : perm z₁ = r := by simp [perm, reroutePerm, z₁]
  have hperm_two : perm ⟨2, hn3⟩ = z₁ := by
    ext; dsimp only [perm, reroutePerm, Equiv.coe_fn_mk, z₁]; split_ifs <;> simp_all
  have hperm_mid : ∀ t : Fin n, 2 ≤ t.val → t.val ≤ r.val →
      perm t = ⟨t.val - 1, by omega⟩ := fun t ht2 htr ↦ by
    ext; simp only [perm, reroutePerm, Equiv.coe_fn_mk]; split_ifs <;> simp_all
  have hperm_gt : ∀ t : Fin n, r.val < t.val → perm t = t := fun t htr ↦ by
    ext; simp only [perm, reroutePerm, Equiv.coe_fn_mk]; split_ifs <;> simp_all <;> omega
  have hperm_r : perm r = rm1 := by rw [hperm_mid r hr_ge2 le_rfl]; ext; simp [hrm1_val]
  have hperm_next_ge_r : ∀ t : Fin n, r.val ≤ t.val → perm (cyclicNext t) = cyclicNext t := by
    intro t htr
    by_cases hlast : t.val + 1 = n
    · have hnx : cyclicNext t = z₀ := by ext; simp [z₀, cyclicNext_val, hlast]
      rw [hnx, hperm_zero]
    · have hnx_val : (cyclicNext t).val = t.val + 1 := by
        rw [cyclicNext_val, Nat.mod_eq_of_lt (by omega : t.val + 1 < n)]
      exact hperm_gt (cyclicNext t) (by omega)
  have hperm_next_outside : ∀ t : Fin n, t ≠ z₀ → t ≠ z₁ → t ≠ r →
      perm (cyclicNext t) = cyclicNext (perm t) := by
    intro t ht0 ht1 htr
    have ht0v : t.val ≠ 0 := fun h ↦ ht0 (Fin.ext h)
    have ht1v : t.val ≠ 1 := fun h ↦ ht1 (Fin.ext h)
    have htrv : t.val ≠ r.val := fun h ↦ htr (Fin.ext h)
    by_cases hlt : t.val < r.val
    · have hpm : perm t = ⟨t.val - 1, by omega⟩ := hperm_mid t (by omega) (by omega)
      have hnx : cyclicNext t = ⟨t.val + 1, by have := r.isLt; omega⟩ := Fin.ext (by
        rw [cyclicNext_val]; exact Nat.mod_eq_of_lt (by have := r.isLt; omega))
      rw [hnx, hperm_mid _ (by dsimp; omega) (by dsimp; omega), hpm]
      ext; rw [cyclicNext_val]; dsimp only
      rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]; omega
    · rw [hperm_gt t (by omega), hperm_next_ge_r t (by omega)]
  let T' : ∀ t : Fin n, TauCeti.ArrowWalk D.AdjHom (order' t) (order' (cyclicNext t)) :=
    fun t ↦
      if ht0 : t = z₀ then
        castEndpoints P₁ (by simp [order', ht0, hperm_zero])
          (by simp [order', ht0, hz₁_eq, hperm_one])
      else if ht1 : t = z₁ then
        castEndpoints P₂ (by simp [order', ht1, hperm_one])
          (by
            have hnx2 : cyclicNext z₁ = ⟨2, hn3⟩ := Fin.ext (by
              rw [cyclicNext_val]; exact Nat.mod_eq_of_lt hn3)
            simp [order', ht1, hnx2, hperm_two])
      else if htr : t = r then
        castEndpoints Qr (by simp [order', htr, hperm_r])
          (by simp [order', htr, hperm_next_ge_r r le_rfl])
      else
        castEndpoints (d.path (perm t)) (Equiv.trans_apply perm d.order t).symm
          ((congrArg d.order (hperm_next_outside t ht0 ht1 htr).symm).trans
            (Equiv.trans_apply perm d.order (cyclicNext t)).symm)
  have hT'_arrows : ∀ t : Fin n, (T' t).arrows =
      if t = z₀ then P₁.arrows else if t = z₁ then P₂.arrows
      else if t = r then Qr.arrows else (d.path (perm t)).arrows := by
    intro t; dsimp only [T']; split_ifs <;> simp
  have hT'_nodup : ∀ t : Fin n, (T' t).arrows.Nodup := by
    intro t; rw [hT'_arrows t]; split_ifs
    exacts [hP_nd.1, hP_nd.2.1, hQr_nd, d.nodup_arrows (perm t)]
  let A : Finset (Fin n) := {z₀, z₁, r}
  let B : Finset (Fin n) := {z₀, rm1, r}
  have hperm_not_B : ∀ t : Fin n, t ≠ z₀ → t ≠ z₁ → t ≠ r →
      perm t ≠ z₀ ∧ perm t ≠ rm1 ∧ perm t ≠ r := fun t ht0 ht1 htr ↦
    ⟨fun h ↦ ht0 (perm.injective (h.trans hperm_zero.symm)),
     fun h ↦ htr (perm.injective (h.trans hperm_r.symm)),
     fun h ↦ ht1 (perm.injective (h.trans hperm_one.symm))⟩
  have hz₀_ne_z₁ : z₀ ≠ z₁ := fun h ↦ by have := congrArg Fin.val h; simp [z₀, z₁] at this
  have hz₀_ne_rm1 : z₀ ≠ rm1 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [z₀, hrm1_val] at hv; omega
  have hT'_disj : Pairwise fun t₁ t₂ ↦ (T' t₁).arrows.Disjoint (T' t₂).arrows := by
    intro t₁ t₂ hne a ha₁ ha₂
    have bucket : ∀ t : Fin n, a ∈ (T' t).arrows →
        (t = z₀ ∧ a ∈ P₁.arrows ∧ a ∈ (d.path z₀).arrows) ∨
        (t = z₁ ∧ a ∈ P₂.arrows ∧ a ∈ (d.path z₀).arrows) ∨
        (t = r ∧ (a ∈ (d.path rm1).arrows ∨ a ∈ (d.path r).arrows)) ∨
        (t ≠ z₀ ∧ t ≠ z₁ ∧ t ≠ r ∧ a ∈ (d.path (perm t)).arrows) := by
      intro t ha; rw [hT'_arrows t] at ha
      by_cases h0 : t = z₀
      · subst h0; simp only [↓reduceIte] at ha
        exact Or.inl ⟨rfl, ha, hP_arrows ▸ List.mem_append_left _ ha⟩
      by_cases h1 : t = z₁
      · subst h1; simp only [hz₀_ne_z₁.symm, ↓reduceIte] at ha
        exact Or.inr (Or.inl ⟨rfl, ha, hP_arrows ▸ List.mem_append_right _ ha⟩)
      by_cases hr' : t = r
      · subst hr'; simp only [hr0, hr1, ↓reduceIte, hQr_arrows, List.mem_append] at ha
        exact Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩))
      · simp only [h0, h1, hr', ↓reduceIte] at ha
        exact Or.inr (Or.inr (Or.inr ⟨h0, h1, hr', ha⟩))
    rcases bucket t₁ ha₁ with ⟨rfl, hp₁, hz₁_m⟩ | ⟨rfl, hp₁, hz₁_m⟩ | ⟨rfl, hqr₁⟩ |
      ⟨h10, h11, h1r, hm₁⟩ <;>
    rcases bucket t₂ ha₂ with ⟨rfl, hp₂, hz₂_m⟩ | ⟨rfl, hp₂, hz₂_m⟩ | ⟨rfl, hqr₂⟩ |
      ⟨h20, h21, h2r, hm₂⟩
    · exact hne rfl
    · exact hP_nd.2.2 a hp₁ a hp₂ rfl
    · exact hqr₂.elim (fun hm ↦ hz₀_ne_rm1 (d.eq_of_mem_arrows hz₁_m hm))
        (fun hm ↦ hr0 (d.eq_of_mem_arrows hz₁_m hm).symm)
    · exact (hperm_not_B t₂ h20 h21 h2r).1 (d.eq_of_mem_arrows hz₁_m hm₂).symm
    · exact hP_nd.2.2 a hp₂ a hp₁ rfl
    · exact hne rfl
    · exact hqr₂.elim (fun hm ↦ hz₀_ne_rm1 (d.eq_of_mem_arrows hz₁_m hm))
        (fun hm ↦ hr0 (d.eq_of_mem_arrows hz₁_m hm).symm)
    · exact (hperm_not_B t₂ h20 h21 h2r).1 (d.eq_of_mem_arrows hz₁_m hm₂).symm
    · exact hqr₁.elim (fun hm ↦ hz₀_ne_rm1 (d.eq_of_mem_arrows hz₂_m hm))
        (fun hm ↦ hr0 (d.eq_of_mem_arrows hz₂_m hm).symm)
    · exact hqr₁.elim (fun hm ↦ hz₀_ne_rm1 (d.eq_of_mem_arrows hz₂_m hm))
        (fun hm ↦ hr0 (d.eq_of_mem_arrows hz₂_m hm).symm)
    · exact hne rfl
    · exact hqr₁.elim
        (fun hm ↦ (hperm_not_B t₂ h20 h21 h2r).2.1 (d.eq_of_mem_arrows hm hm₂).symm)
        (fun hm ↦ (hperm_not_B t₂ h20 h21 h2r).2.2 (d.eq_of_mem_arrows hm hm₂).symm)
    · exact (hperm_not_B t₁ h10 h11 h1r).1 (d.eq_of_mem_arrows hz₂_m hm₁).symm
    · exact (hperm_not_B t₁ h10 h11 h1r).1 (d.eq_of_mem_arrows hz₂_m hm₁).symm
    · exact hqr₂.elim
        (fun hm ↦ (hperm_not_B t₁ h10 h11 h1r).2.1 (d.eq_of_mem_arrows hm hm₁).symm)
        (fun hm ↦ (hperm_not_B t₁ h10 h11 h1r).2.2 (d.eq_of_mem_arrows hm hm₁).symm)
    · exact hne (perm.injective (d.eq_of_mem_arrows hm₁ hm₂))
  have hT'_cov : ∀ a : Σ x y, D.AdjHom x y, ∃ t : Fin n, a ∈ (T' t).arrows := by
    intro a; obtain ⟨s, hs⟩ := d.mem_arrows a
    by_cases hs0 : s = z₀
    · rw [hs0, hP_arrows, List.mem_append] at hs
      rcases hs with hp₁ | hp₂
      · exact ⟨z₀, by rw [hT'_arrows z₀]; simp [hp₁]⟩
      · exact ⟨z₁, by rw [hT'_arrows z₁]; simp [hz₀_ne_z₁.symm, hp₂]⟩
    by_cases hsrm : s = rm1
    · exact ⟨r, by rw [hT'_arrows r]; simp [hr0, hr1, hQr_arrows, hsrm ▸ hs]⟩
    by_cases hsr : s = r
    · exact ⟨r, by rw [hT'_arrows r]; simp [hr0, hr1, hQr_arrows, hsr ▸ hs]⟩
    · let t := perm.symm s
      have ht0 : t ≠ z₀ := fun h ↦ hs0 ((perm.symm_apply_eq.mp h).trans hperm_zero)
      have ht1 : t ≠ z₁ := fun h ↦ hsr ((perm.symm_apply_eq.mp h).trans hperm_one)
      have htr : t ≠ r := fun h ↦ hsrm ((perm.symm_apply_eq.mp h).trans hperm_r)
      refine ⟨t, ?_⟩
      rw [hT'_arrows t]; simp only [ht0, ht1, htr, ↓reduceIte]
      dsimp only [t]; rw [perm.apply_symm_apply]; exact hs
  let d' := cyclicDipathDecompositionOfTrails hD hn order' T' hT'_nodup hT'_disj hT'_cov
  have hd'_len : ∀ t : Fin n, (d'.path t).length =
      if t = z₀ then P₁.length else if t = z₁ then P₂.length
      else if t = r then Qr.length else (d.path (perm t)).length := by
    intro t; rw [← TauCeti.ArrowWalk.length_arrows]
    change (T' t).arrows.length = _; rw [hT'_arrows t]; split_ifs <;> simp
  have hperm_sdiff : ∀ t ∈ Finset.univ \ A, perm t ∈ Finset.univ \ B := by
    intro t ht
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_or] at ht ⊢
    exact ⟨Finset.mem_univ _, hperm_not_B t ht.2.1 ht.2.2.1 ht.2.2.2⟩
  have hB_sub : ∀ s ∈ Finset.univ \ B, perm.symm s ∈ Finset.univ \ A := by
    intro s hs
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_or] at hs ⊢
    refine ⟨Finset.mem_univ _,
      fun h ↦ hs.2.1 ((perm.symm_apply_eq.mp h).trans hperm_zero),
      fun h ↦ hs.2.2.2 ((perm.symm_apply_eq.mp h).trans hperm_one),
      fun h ↦ hs.2.2.1 ((perm.symm_apply_eq.mp h).trans hperm_r)⟩
  have hsum_outside : ∀ m : ℕ,
      (∑ t ∈ Finset.univ \ A, if (d'.path t).length = m then 1 else 0) =
      (∑ s ∈ Finset.univ \ B, if (d.path s).length = m then 1 else 0) := fun m ↦
    Finset.sum_nbij perm hperm_sdiff (fun _ _ _ _ h ↦ perm.injective h)
      (fun s hs ↦ ⟨perm.symm s, hB_sub s hs, perm.apply_symm_apply s⟩) fun t ht ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
          not_or, not_or] at ht
        simp [hd'_len t, ht.2.1, ht.2.2.1, ht.2.2.2]
  have hsum_A : ∀ m : ℕ,
      (∑ t ∈ A, if (d'.path t).length = m then 1 else 0) =
      (if P₁.length = m then 1 else 0) + (if P₂.length = m then 1 else 0) +
        (if Qr.length = m then 1 else 0) := fun m ↦ by
    dsimp only [A]
    rw [Finset.sum_insert (by simp [hz₀_ne_z₁, Ne.symm hr0]),
      Finset.sum_insert (by simp [Ne.symm hr1]), Finset.sum_singleton]
    simp only [hd'_len, ↓reduceIte, hz₀_ne_z₁.symm, hr0, hr1]; omega
  have hsum_B : ∀ m : ℕ,
      (∑ s ∈ B, if (d.path s).length = m then 1 else 0) =
      (if (d.path z₀).length = m then 1 else 0) + (if (d.path rm1).length = m then 1 else 0) +
        (if (d.path r).length = m then 1 else 0) := fun m ↦ by
    dsimp only [B]
    rw [Finset.sum_insert (by simp [hz₀_ne_rm1, Ne.symm hr0]),
      Finset.sum_insert (by simp [hrm1_ne_r]), Finset.sum_singleton]; omega
  let L := (d.path z₀).length
  have hQr_lt : Qr.length < L := by dsimp [L]; rw [hQr_len]; exact hlt_sum
  have hcount_gt : ∀ m > L, d'.sortedLengths.count m = d.sortedLengths.count m := fun m hm ↦ by
    rw [d'.sortedLengths_perm_lengthList.count_eq, d.sortedLengths_perm_lengthList.count_eq,
      count_lengthList_eq_sum, count_lengthList_eq_sum,
      ← Finset.sum_sdiff (Finset.subset_univ A), ← Finset.sum_sdiff (Finset.subset_univ B),
      hsum_outside m, hsum_A m, hsum_B m]
    have hL_ne : L ≠ m := by omega
    simp [show P₁.length ≠ m by omega, show P₂.length ≠ m by omega, show Qr.length ≠ m by omega,
      show (d.path z₀).length ≠ m from hL_ne, show (d.path rm1).length ≠ m by omega,
      show (d.path r).length ≠ m by omega]
  have hcount_L : d'.sortedLengths.count L < d.sortedLengths.count L := by
    rw [d'.sortedLengths_perm_lengthList.count_eq, d.sortedLengths_perm_lengthList.count_eq,
      count_lengthList_eq_sum, count_lengthList_eq_sum,
      ← Finset.sum_sdiff (Finset.subset_univ A), ← Finset.sum_sdiff (Finset.subset_univ B),
      hsum_outside L, hsum_A L, hsum_B L]
    simp [show P₁.length ≠ L by omega, show P₂.length ≠ L by omega, show Qr.length ≠ L by omega,
      show (d.path z₀).length = L from rfl, show (d.path rm1).length ≠ L by omega,
      show (d.path r).length ≠ L by omega]
  exact d.isLexMinimal_iff.mp hlex d'
    (lex_of_pairwise_ge_of_count_lt
      (by rw [d'.length_sortedLengths, d.length_sortedLengths])
      d'.pairwise_ge_sortedLengths d.pairwise_ge_sortedLengths hcount_gt hcount_L)

namespace CyclicDipathDecomposition

/-- For a lexicographically minimal cyclic dipath decomposition `d` of a minimally Eulerian
digraph `D` on more than one vertex, the length of any path `d.path i` is bounded above by the
sum of the lengths of the two decomposition paths incident to any vertex `u` on `d.path i`. -/
theorem length_le_add_incident_of_isLexMinimal
    {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsMinimallyEulerian)
    (hn : 1 < Fintype.card V) {d : CyclicDipathDecomposition D} (hlex : d.IsLexMinimal)
    {i : Fin (Fintype.card V)} {u : V} (hu : u ∈ (d.path i).vertices) :
    (d.path i).length ≤
      (d.path (cyclicPrev (d.order.symm u))).length + (d.path (d.order.symm u)).length := by
  let n := Fintype.card V
  have hn0 : 0 < n := by omega
  let d₀ := shiftDecomposition d i
  have hlex₀ : d₀.IsLexMinimal := by
    rw [d₀.isLexMinimal_iff]; intro d'
    rw [sortedLengths_shiftDecomposition d i]
    exact d.isLexMinimal_iff.mp hlex d'
  have hz₀_shift : shiftIndex i ⟨0, hn0⟩ = i := by
    ext; simp [shiftIndex, Nat.mod_eq_of_lt i.isLt]
  have hu₀ : u ∈ (d₀.path ⟨0, hn0⟩).vertices := by
    rw [vertices_path_shiftDecomposition, hz₀_shift]; exact hu
  have hbound := length_zero_le_add_incident_of_isLexMinimal hD hn hlex₀ hu₀
  have hsymm_eq : shiftIndex i (d₀.order.symm u) = d.order.symm u := by
    dsimp only [d₀, shiftDecomposition]; simp
  rw [length_path_shiftDecomposition, hz₀_shift,
    length_path_shiftDecomposition, shiftIndex_cyclicPrev, hsymm_eq,
    length_path_shiftDecomposition, hsymm_eq] at hbound
  exact hbound

/-- For any lexicographically minimal cyclic dipath decomposition `d` of a minimally Eulerian
digraph `D` on more than one vertex, any vertex `u` on `d.path i`, and any real lower bound
`B ≤ (d.path i).length`, at least one decomposition path starting or ending at `u` has length at
least `B / 2`. -/
theorem exists_incident_ge_half_of_isLexMinimal
    {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsMinimallyEulerian)
    (hn : 1 < Fintype.card V) {d : CyclicDipathDecomposition D} (hlex : d.IsLexMinimal)
    {i : Fin (Fintype.card V)} {u : V} (hu : u ∈ (d.path i).vertices)
    {B : ℝ} (hB : B ≤ ((d.path i).length : ℝ)) :
    ∃ r : Fin (Fintype.card V),
      (d.order r = u ∨ d.order (cyclicNext r) = u) ∧ B / 2 ≤ ((d.path r).length : ℝ) := by
  have hsum_nat := d.length_le_add_incident_of_isLexMinimal hD hn hlex hu
  have hsum : ((d.path i).length : ℝ) ≤
      ((d.path (cyclicPrev (d.order.symm u))).length : ℝ) +
        ((d.path (d.order.symm u)).length : ℝ) := by exact_mod_cast hsum_nat
  let r := d.order.symm u
  by_cases hr : B / 2 ≤ ((d.path r).length : ℝ)
  · exact ⟨r, Or.inl (d.order.apply_symm_apply u), hr⟩
  · refine ⟨cyclicPrev r, Or.inr ?_, by linarith⟩
    rw [cyclicNext_cyclicPrev]; exact d.order.apply_symm_apply u

end CyclicDipathDecomposition

end Rerouting

end Papers.arxiv_2210_10259
