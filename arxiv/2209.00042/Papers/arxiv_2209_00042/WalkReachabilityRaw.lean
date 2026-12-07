module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.Network

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Raw Walk Reachability ILP Characterization

Formalizes Section 3.3 walk-reachability foundations of Dias, Williams, Mumey, and
Tomescu (`arXiv:2209.00042v4`):

1. **Reachability characterization of $s$–$t$ walks (Lemma 2, )**:
   `exists_arrowWalk_iff_unit_balance_of_reachable` and `reach_source_iff_active_vertex_reachable`.
2. **Raw reachability ILP correctness (Lemma 3, )**:
   `SatisfiesWalkReachRaw`, `satisfiesWalkReachRaw_iff_zero_or_walk`, and
   `satisfiesWalkReachRaw_iff_walk_of_out_eq_one`.
3. **Shared sum and excess helpers** used across the linearized, repaired ILP, and exact-$k$
   modules.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Section 3.3 (lines 514–661).
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section Helpers

private lemma int_cast_isBinary_iff (y : ℤ) :
    Optimization.IsBinary (y : ℝ) ↔ y = 0 ∨ y = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Int.cast_eq_zero.mp h)
    · exact Or.inr (by exact_mod_cast h)
  · rintro (rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

private lemma excessAt_eq_of_forall_eq {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] {f g : Assignment D.AdjHom ℤ}
    (h : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), f e = g e) (v : V) :
    excessAt f v = excessAt g v := by
  simp only [excessAt_def]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ h e

/-- Cast an incoming edge-sum over `ℕ` into `ℤ`. -/
lemma natCast_sum_in_eq {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (x : Assignment D.AdjHom ℕ) (v : V) :
    ((∑ u : V, ∑ e : D.AdjHom u v, x e : ℕ) : ℤ) =
      ∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ) := by
  push_cast
  rfl

/-- Cast an outgoing edge-sum over `ℕ` into `ℤ`. -/
lemma natCast_sum_out_eq {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (x : Assignment D.AdjHom ℕ) (v : V) :
    ((∑ w : V, ∑ e : D.AdjHom v w, x e : ℕ) : ℤ) =
      ∑ w : V, ∑ e : D.AdjHom v w, (x e : ℤ) := by
  push_cast
  rfl

/-- Excess at a source vertex equals minus the outgoing sum. -/
lemma excessAt_isSource {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {s : V} (hs : D.IsSource s) (f : Assignment D.AdjHom ℤ) :
    excessAt f s = -(∑ v : V, ∑ e : D.AdjHom s v, f e) := by
  rw [excessAt_def]
  have hin : (∑ u : V, ∑ e : D.AdjHom u s, f e) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ absurd e.down (hs u)
  rw [hin, zero_sub]

/-- Excess at a sink vertex equals the incoming sum. -/
lemma excessAt_isSink {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {t : V} (ht : D.IsSink t) (f : Assignment D.AdjHom ℤ) :
    excessAt f t = ∑ u : V, ∑ e : D.AdjHom u t, f e := by
  rw [excessAt_def]
  have hout : (∑ w : V, ∑ e : D.AdjHom t w, f e) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ absurd e.down (ht w)
  rw [hout, sub_zero]

/-- If `f` is conserved at all vertices other than distinct `s` and `t`, then
`excessAt f t = -excessAt f s`. -/
lemma excessAt_sink_eq_neg_source {V : Type*} [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] {s t : V} (hst : s ≠ t)
    (f : Assignment D.AdjHom ℤ)
    (hcons : ∀ v : V, v ≠ s → v ≠ t → excessAt f v = 0) :
    excessAt f t = -excessAt f s := by
  classical
  have htot := sum_excessAt f
  have hsub : (∑ v : V, excessAt f v) = excessAt f s + excessAt f t := by
    rw [← Finset.add_sum_erase Finset.univ (excessAt f) (Finset.mem_univ s)]
    have htmem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase s) (excessAt f) htmem]
    have hzero : (∑ v ∈ (Finset.univ.erase s).erase t, excessAt f v) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hv
      exact hcons v hv.2.1 hv.1
    rw [hzero, add_zero]
  omega

/-- When binary incoming-edge variables at `v` sum to `1`, there is a unique incoming edge
`(u₀, e₀)` with value `1`, and all other incoming edges have value `0`. -/
lemma unique_of_sum_binary_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] (y : Assignment D.AdjHom ℤ)
    (hy_bin : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ))
    (v : V) (hsum : (∑ u : V, ∑ e : D.AdjHom u v, y e) = 1) :
    ∃ (u₀ : V) (e₀ : D.AdjHom u₀ v), y e₀ = 1 ∧
      ∀ ⦃u : V⦄ (e : D.AdjHom u v),
        (⟨u, e⟩ : Σ a : V, D.AdjHom a v) ≠ ⟨u₀, e₀⟩ → y e = 0 := by
  classical
  have hy_nn : ∀ u : V, ∀ e : D.AdjHom u v, 0 ≤ y e := fun u e ↦ by
    rcases (int_cast_isBinary_iff (y e)).mp (hy_bin e) with h | h <;> omega
  have hne_zero : ∃ u₀ : V, ∃ e₀ : D.AdjHom u₀ v, y e₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ u : V, ∑ e : D.AdjHom u v, y e) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ hall u e
    omega
  obtain ⟨u₀, e₀, he₀_ne⟩ := hne_zero
  have he₀_one : y e₀ = 1 := by
    rcases (int_cast_isBinary_iff (y e₀)).mp (hy_bin e₀) with h | h
    · exact absurd h he₀_ne
    · exact h
  refine ⟨u₀, e₀, he₀_one, fun u e hne ↦ ?_⟩
  have hsigma : (∑ p : Σ a : V, D.AdjHom a v, y p.2) = 1 := by
    simpa only [Fintype.sum_sigma] using hsum
  let p₀ : Σ a : V, D.AdjHom a v := ⟨u₀, e₀⟩
  let p : Σ a : V, D.AdjHom a v := ⟨u, e⟩
  have hadd : y p₀.2 + ∑ q ∈ Finset.univ.erase p₀, y q.2 = 1 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun q : Σ a : V, D.AdjHom a v ↦ y q.2) (Finset.mem_univ p₀)
    exact h.trans hsigma
  have hle : y p.2 ≤ ∑ q ∈ Finset.univ.erase p₀, y q.2 :=
    Finset.single_le_sum (fun q _ ↦ hy_nn q.1 q.2)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩)
  have hp_nn : 0 ≤ y p.2 := hy_nn u e
  have hp₀_eq : y p₀.2 = 1 := he₀_one
  change y p.2 = 0
  omega

/-- Collapse an incoming sum weighted by `y` when only `⟨u₀, e₀⟩` can be nonzero. -/
lemma sum_in_mul_eq_single {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (y : Assignment D.AdjHom ℤ) (v u₀ : V) (e₀ : D.AdjHom u₀ v)
    (hother : ∀ ⦃u : V⦄ (e : D.AdjHom u v),
      (⟨u, e⟩ : Σ a : V, D.AdjHom a v) ≠ ⟨u₀, e₀⟩ → y e = 0)
    (g : V → ℤ) :
    (∑ u : V, ∑ e : D.AdjHom u v, y e * g u) = y e₀ * g u₀ := by
  classical
  rw [← Fintype.sum_sigma (f := fun p : Σ a : V, D.AdjHom a v ↦ y p.2 * g p.1)]
  refine Finset.sum_eq_single (⟨u₀, e₀⟩ : Σ a : V, D.AdjHom a v) ?_
    (fun h ↦ absurd (Finset.mem_univ _) h)
  intro p _ hp_ne
  rw [hother p.2 hp_ne, zero_mul]

end Helpers

section ReachabilityCharacterization

/-- Reachability characterization of $s$–$t$ directed walks (Lemma 2,
): an assignment `m : Assignment D.AdjHom ℕ` is the edge
multiplicity vector of some `s`–$t$ walk if and only if `m` has net balance `-1` at `s`, `+1` at
`t` (or `0` everywhere when `s = t`), and every positive-multiplicity edge starts at a vertex
reachable from `s` along positive-multiplicity edges. -/
theorem exists_arrowWalk_iff_unit_balance_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {s t : V} (m : Assignment D.AdjHom ℕ) :
    (∃ w : ArrowWalk D.AdjHom s t,
      ∀ a : Σ u v : V, D.AdjHom u v, w.arrows.count a = m a.2.2) ↔
      (∀ v : V, excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (m e : ℤ)) v =
        (if v = s then -1 else 0) + (if v = t then 1 else 0)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), 0 < m e →
        ReflTransGen (fun x y ↦ ∃ e' : D.AdjHom x y, 0 < m e') s u) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun v ↦ ?_, fun u v e hme ↦ ?_⟩
    · have hex : excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (m e : ℤ)) v =
          excessAt (walkAssignment w (1 : ℤ)) v := by
        refine excessAt_eq_of_forall_eq (fun a b e ↦ ?_) v
        rw [walkAssignment_eq_count', hw ⟨a, b, e⟩, one_mul]
      rw [hex, excessAt_walkAssignment]
      split_ifs <;> omega
    · have hmem : (⟨u, v, e⟩ : Σ a b : V, D.AdjHom a b) ∈ w.arrows := by
        rw [← List.count_pos_iff, hw ⟨u, v, e⟩]
        exact hme
      obtain ⟨p₁, _, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
      refine positiveReachable_iff_reflTransGen.mp (positiveReachable_def.mpr ⟨p₁, fun a ha ↦ ?_⟩)
      rw [← hw a, List.count_pos_iff]
      simp only [ArrowWalk.arrows_comp, List.mem_append]
      exact Or.inl ha
  · rintro ⟨hbal, hreach⟩
    exact exists_arrowWalk_of_unit_balance_of_reachable m hbal hreach

/-- Equivalence between source reachability of tails of positive-weight edges and source
reachability of all vertices incident to at least one positive-weight edge. -/
theorem reach_source_iff_active_vertex_reachable {V : Type*} {D : Digraph V} {s : V}
    (m : Assignment D.AdjHom ℕ) :
    (∀ ⦃u v : V⦄ (e : D.AdjHom u v), 0 < m e →
      ReflTransGen (fun x y ↦ ∃ e' : D.AdjHom x y, 0 < m e') s u) ↔
    (∀ z : V, (∃ u v : V, ∃ e : D.AdjHom u v, 0 < m e ∧ (z = u ∨ z = v)) →
      ReflTransGen (fun x y ↦ ∃ e' : D.AdjHom x y, 0 < m e') s z) := by
  constructor
  · rintro h z ⟨u, v, e, hme, rfl | rfl⟩
    · exact h e hme
    · exact (h e hme).tail ⟨e, hme⟩
  · intro h u v e hme
    exact h u ⟨u, v, e, hme, Or.inl rfl⟩

end ReachabilityCharacterization

section WalkReachRaw

/-- Unlinearized reachability ILP constraints `\eqref{eqn:flow-conservation-walk}`,
`\eqref{reach1}`, and `\eqref{reach2}` for a single `s`–`t` walk (or zero assignment). -/
def SatisfiesWalkReachRaw {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (x : Assignment D.AdjHom ℕ) (d : V → ℕ) (y : Assignment D.AdjHom ℤ) : Prop :=
  (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
  (∀ v : V, v ≠ s → v ≠ t →
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
  d s = 1 ∧
  (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0 → d v = 0) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), y e = 1 → 1 ≤ x e) ∧
  (∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
    (∑ u : V, ∑ e : D.AdjHom u v, y e) = 1) ∧
  (∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
    1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, y e * ((d v : ℤ) - (d u : ℤ)))

/-- Definitional equality for `SatisfiesWalkReachRaw`. -/
theorem satisfiesWalkReachRaw_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (x : Assignment D.AdjHom ℕ) (d : V → ℕ) (y : Assignment D.AdjHom ℤ) :
    SatisfiesWalkReachRaw D s t x d y =
      ((∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
        (∀ v : V, v ≠ s → v ≠ t →
          excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
        d s = 1 ∧
        (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0 → d v = 0) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), y e = 1 → 1 ≤ x e) ∧
        (∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
          (∑ u : V, ∑ e : D.AdjHom u v, y e) = 1) ∧
        (∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
          1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, y e * ((d v : ℤ) - (d u : ℤ)))) := by rfl

/-- Biconditional characterization for `SatisfiesWalkReachRaw`. -/
theorem satisfiesWalkReachRaw_iff {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (x : Assignment D.AdjHom ℕ) (d : V → ℕ) (y : Assignment D.AdjHom ℤ) :
    SatisfiesWalkReachRaw D s t x d y ↔
      (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
      (∀ v : V, v ≠ s → v ≠ t →
        excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
      d s = 1 ∧
      (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0 → d v = 0) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), y e = 1 → 1 ≤ x e) ∧
      (∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
        (∑ u : V, ∑ e : D.AdjHom u v, y e) = 1) ∧
      (∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
        1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, y e * ((d v : ℤ) - (d u : ℤ))) := by rfl

private lemma shortest_pos_walk_dist_props {V : Type*} [Fintype V]
    {D : Digraph V} (s : V) (x : Assignment D.AdjHom ℕ) :
    ∃ d : V → ℕ,
      d s = 1 ∧
      (∀ v : V, d v ≤ Fintype.card V) ∧
      (∀ v : V, ¬ ReflTransGen (fun a b ↦ ∃ e : D.AdjHom a b, 0 < x e) s v → d v = 0) ∧
      (∀ v : V, v ≠ s → ReflTransGen (fun a b ↦ ∃ e : D.AdjHom a b, 0 < x e) s v →
        ∃ (u : V) (e : D.AdjHom u v), 0 < x e ∧ d v = d u + 1) := by
  classical
  let R : V → V → Prop := fun a b ↦ ∃ e : D.AdjHom a b, 0 < x e
  let dist : V → ℕ := fun v ↦
    if ReflTransGen R s v then
      sInf {L : ℕ | ∃ p : ArrowWalk (PositiveHom x) s v, p.length = L} + 1
    else 0
  have hmem_len : ∀ {v : V}, ReflTransGen R s v →
      ∃ p : ArrowWalk (PositiveHom x) s v,
        p.length = sInf {L : ℕ | ∃ q : ArrowWalk (PositiveHom x) s v, q.length = L} := by
    intro v hrv
    have hne : {L : ℕ | ∃ q : ArrowWalk (PositiveHom x) s v, q.length = L}.Nonempty := by
      obtain ⟨p⟩ := positiveReachable_iff_nonempty_arrowWalk.mp
        (positiveReachable_iff_reflTransGen.mpr hrv)
      exact ⟨p.length, p, rfl⟩
    exact Nat.sInf_mem hne
  refine ⟨dist, ?_, ?_, ?_, ?_⟩
  · have hnil : (ArrowWalk.nil s : ArrowWalk (PositiveHom x) s s).length = 0 := rfl
    have h0 : sInf {L : ℕ | ∃ q : ArrowWalk (PositiveHom x) s s, q.length = L} = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨ArrowWalk.nil s, hnil⟩)
    simp [dist, ReflTransGen.refl, h0]
  · intro v
    by_cases hrv : ReflTransGen R s v
    · obtain ⟨p⟩ := positiveReachable_iff_nonempty_arrowWalk.mp
        (positiveReachable_iff_reflTransGen.mpr hrv)
      obtain ⟨p', hp', _⟩ := p.exists_isPath_arrows_subset
      have hlen_le : sInf {L : ℕ | ∃ q : ArrowWalk (PositiveHom x) s v, q.length = L} ≤
          p'.length := Nat.sInf_le ⟨p', rfl⟩
      have hcard : p'.vertices.length ≤ Fintype.card V :=
        ((ArrowWalk.isPath_def p').mp hp').length_le_card
      have hvlen : p'.vertices.length = p'.length + 1 := by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
          ArrowWalk.length_arrows]
      dsimp only [dist]
      simp only [hrv, ↓reduceIte]
      omega
    · have hnr' : ¬ ReflTransGen R s v := hrv
      simp [dist, hnr']
  · intro v hnr
    have hnr' : ¬ ReflTransGen R s v := hnr
    simp [dist, hnr']
  · intro v hvs hrv
    obtain ⟨p₀, hp₀⟩ := hmem_len hrv
    cases p₀ with
    | nil => exact absurd rfl hvs
    | @cons u _ q e =>
      have hru : ReflTransGen R s u :=
        positiveReachable_iff_reflTransGen.mp
          (positiveReachable_iff_nonempty_arrowWalk.mpr ⟨q⟩)
      have hle_u : sInf {L : ℕ | ∃ p : ArrowWalk (PositiveHom x) s u, p.length = L} ≤
          ArrowWalk.length q := Nat.sInf_le ⟨q, rfl⟩
      have hge_u : ArrowWalk.length q ≤
          sInf {L : ℕ | ∃ p : ArrowWalk (PositiveHom x) s u, p.length = L} := by
        obtain ⟨q', hq'⟩ := hmem_len hru
        have hle_v := Nat.sInf_le
          (s := {L : ℕ | ∃ p : ArrowWalk (PositiveHom x) s v, p.length = L})
          ⟨ArrowWalk.cons q' e, rfl⟩
        change sInf {L : ℕ | ∃ p : ArrowWalk (PositiveHom x) s v, p.length = L} ≤
          ArrowWalk.length q' + 1 at hle_v
        have hlen_cons : ArrowWalk.length (ArrowWalk.cons q e) = ArrowWalk.length q + 1 := rfl
        change ArrowWalk.length (ArrowWalk.cons q e) =
          sInf {L : ℕ | ∃ q : ArrowWalk (PositiveHom x) s v, q.length = L} at hp₀
        rw [← hp₀, hlen_cons, hq'] at hle_v
        omega
      refine ⟨u, e.1, e.2, ?_⟩
      have hrv' : ReflTransGen R s v := hrv
      have hru' : ReflTransGen R s u := hru
      dsimp only [dist]
      simp only [hrv', hru', ↓reduceIte]
      change ArrowWalk.length (ArrowWalk.cons q e) = _ at hp₀
      have hlen_cons : ArrowWalk.length (ArrowWalk.cons q e) = ArrowWalk.length q + 1 := rfl
      rw [← hp₀, hlen_cons, Nat.le_antisymm hle_u hge_u]

/-- Soundness and completeness of the raw reachability ILP constraints (Lemma 3,
): `x` is feasible for `SatisfiesWalkReachRaw` if and only if
either `x = 0` or `x` encodes an `s`–`t` directed walk. -/
theorem satisfiesWalkReachRaw_iff_zero_or_walk {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {s t : V} (hst : s ≠ t)
    (hs : D.IsSource s) (ht : D.IsSink t) (x : Assignment D.AdjHom ℕ) :
    (∃ d y, SatisfiesWalkReachRaw D s t x d y) ↔
      x = 0 ∨ ∃ w : ArrowWalk D.AdjHom s t,
        ∀ a : Σ u v : V, D.AdjHom u v, w.arrows.count a = x a.2.2 := by
  constructor
  · rintro ⟨d, y, hout_le, hcons, _, _, hy_bin, hy_x, hy_sum, hy_diff⟩
    let R : V → V → Prop := fun a b ↦ ∃ e : D.AdjHom a b, 0 < x e
    have hreach_node : ∀ N : ℕ, ∀ v : V, d v = N → v ≠ s →
        1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) → ReflTransGen R s v := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro v hvN hvs hvin
        obtain ⟨u₀, e₀, he₀_one, he₀_other⟩ :=
          unique_of_sum_binary_eq_one y hy_bin v (hy_sum v hvs hvin)
        have hx₀ : 0 < x e₀ := hy_x e₀ he₀_one
        have hsum_diff := hy_diff v hvs hvin
        rw [sum_in_mul_eq_single y v u₀ e₀ he₀_other (fun a ↦ (d v : ℤ) - (d a : ℤ)),
          he₀_one, one_mul] at hsum_diff
        have hdu_lt : d u₀ < d v := by omega
        by_cases hus : u₀ = s
        · subst hus
          exact ReflTransGen.tail .refl ⟨e₀, hx₀⟩
        · have hut : u₀ ≠ t := fun h ↦ ht v (h ▸ e₀.down)
          have hcu := hcons u₀ hus hut
          rw [excessAt_def] at hcu
          have hout_pos : (1 : ℤ) ≤ ∑ w : V, ∑ e : D.AdjHom u₀ w, (x e : ℤ) := by
            have hle : (x e₀ : ℤ) ≤ ∑ w : V, ∑ e : D.AdjHom u₀ w, (x e : ℤ) :=
              le_trans (Finset.single_le_sum (fun e _ ↦ Int.natCast_nonneg (x e))
                (Finset.mem_univ e₀))
                (Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun e _ ↦
                  Int.natCast_nonneg (x e)) (Finset.mem_univ v))
            omega
          have hin_pos : 1 ≤ ∑ a : V, ∑ e : D.AdjHom a u₀, x e := by
            have hcast : (1 : ℤ) ≤ ((∑ a : V, ∑ e : D.AdjHom a u₀, x e : ℕ) : ℤ) := by
              rw [natCast_sum_in_eq]
              omega
            exact Int.ofNat_le.mp hcast
          exact (ih (d u₀) (hvN ▸ hdu_lt) u₀ rfl hus hin_pos).tail ⟨e₀, hx₀⟩
    by_cases hout_zero : (∑ v : V, ∑ e : D.AdjHom s v, x e) = 0
    · left
      ext u v e
      by_contra hx_ne
      have hxp : 0 < x e := Nat.pos_of_ne_zero hx_ne
      have hvs : v ≠ s := fun h ↦ hs u (h ▸ e.down)
      have hvin : 1 ≤ ∑ a : V, ∑ e' : D.AdjHom a v, x e' :=
        le_trans hxp (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e))
          (Finset.single_le_sum (f := fun a : V ↦ ∑ e' : D.AdjHom a v, x e')
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)))
      have hrv := hreach_node (d v) v rfl hvs hvin
      rcases Relation.ReflTransGen.cases_head hrv with h_eq | ⟨w, ⟨ew, hew⟩, _⟩
      · exact hvs h_eq.symm
      · have hle : x ew ≤ ∑ z : V, ∑ e' : D.AdjHom s z, x e' :=
          le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ew))
            (Finset.single_le_sum (f := fun z : V ↦ ∑ e' : D.AdjHom s z, x e')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))
        omega
    · right
      have hout_one : (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) = 1 := by
        have hcast : 0 < ∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ) := by
          rw [← natCast_sum_out_eq]
          exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hout_zero)
        omega
      let f : Assignment D.AdjHom ℤ := fun ⦃u w⦄ e ↦ (x e : ℤ)
      have hfs : excessAt f s = -1 := by
        rw [excessAt_isSource hs f]
        exact neg_eq_iff_eq_neg.mpr (by simpa [f] using hout_one)
      have hft : excessAt f t = 1 := by
        rw [excessAt_sink_eq_neg_source hst f hcons, hfs]
        norm_num
      have hbal : ∀ v : V,
          excessAt f v = (if v = s then -1 else 0) + (if v = t then 1 else 0) := by
        intro v
        by_cases hvs : v = s
        · subst hvs; simp [hfs, hst]
        · by_cases hvt : v = t
          · subst hvt; simp [hft, hst.symm]
          · rw [hcons v hvs hvt]
            simp [hvs, hvt]
      have hreach_edge : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), 0 < x e → ReflTransGen R s u := by
        intro u v e hxe
        by_cases hus : u = s
        · subst hus; exact .refl
        · have hut : u ≠ t := fun h ↦ ht v (h ▸ e.down)
          have hcu := hcons u hus hut
          rw [excessAt_def] at hcu
          have hout_pos : (1 : ℤ) ≤ ∑ w : V, ∑ e' : D.AdjHom u w, (x e' : ℤ) := by
            have hle : (x e : ℤ) ≤ ∑ w : V, ∑ e' : D.AdjHom u w, (x e' : ℤ) :=
              le_trans (Finset.single_le_sum (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_univ e))
                (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Int.natCast_nonneg _) (Finset.mem_univ v))
            omega
          have hin_pos : 1 ≤ ∑ a : V, ∑ e' : D.AdjHom a u, x e' := by
            have hcast : (1 : ℤ) ≤ ((∑ a : V, ∑ e' : D.AdjHom a u, x e' : ℕ) : ℤ) := by
              rw [natCast_sum_in_eq]; omega
            exact Int.ofNat_le.mp hcast
          exact hreach_node (d u) u rfl hus hin_pos
      exact exists_arrowWalk_of_unit_balance_of_reachable x hbal hreach_edge
  · rintro (rfl | ⟨w, hw⟩)
    · refine ⟨fun v ↦ if v = s then 1 else 0, fun _ _ _ ↦ 0, ?_⟩
      rw [satisfiesWalkReachRaw_iff]
      refine ⟨by simp, fun v _ _ ↦ by simp [excessAt_def], by simp,
        fun v hv _ ↦ by simp [hv], fun _ _ _ ↦ by simp,
        fun _ _ _ h ↦ by simp at h, fun v _ h ↦ by simp at h, fun v _ h ↦ by simp at h⟩
    · obtain ⟨hbal, hreach⟩ := (exists_arrowWalk_iff_unit_balance_of_reachable x).mp ⟨w, hw⟩
      obtain ⟨d, hd_s, _, hd_nr, hd_step⟩ := shortest_pos_walk_dist_props s x
      have hreach_in : ∀ v : V, 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
          ReflTransGen (fun a b ↦ ∃ e : D.AdjHom a b, 0 < x e) s v := by
        intro v hvin
        by_contra hall
        have hpos_e : ∃ u : V, ∃ e : D.AdjHom u v, 0 < x e := by
          by_contra hno
          push Not at hno
          have h0 : (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0 :=
            Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦
              Nat.eq_zero_of_le_zero (hno u e)
          omega
        obtain ⟨u, e, hxe⟩ := hpos_e
        exact hall ((hreach e hxe).tail ⟨e, hxe⟩)
      have hparent : ∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
          ∃ u : V, ∃ e : D.AdjHom u v, 0 < x e ∧ d v = d u + 1 :=
        fun v hvs hvin ↦ hd_step v hvs (hreach_in v hvin)
      let y : Assignment D.AdjHom ℤ := fun ⦃u v⦄ e ↦
        if h : v ≠ s ∧ 1 ≤ (∑ a : V, ∑ e' : D.AdjHom a v, x e') then
          if (⟨u, e⟩ : Σ a : V, D.AdjHom a v) =
              ⟨(hparent v h.1 h.2).choose, (hparent v h.1 h.2).choose_spec.choose⟩
          then 1 else 0
        else 0
      refine ⟨d, y, ?_⟩
      rw [satisfiesWalkReachRaw_iff]
      refine ⟨?_, ?_, hd_s, ?_, ?_, ?_, ?_, ?_⟩
      · have hs_bal := hbal s
        rw [excessAt_isSource hs] at hs_bal
        simp only [hst, ↓reduceIte, add_zero] at hs_bal
        omega
      · intro v hvs hvt
        simpa [hvs, hvt] using hbal v
      · intro v hvs hvin0
        refine hd_nr v fun hrv ↦ ?_
        rcases Relation.ReflTransGen.cases_tail hrv with h_eq | ⟨u, _, ⟨e, hxe⟩⟩
        · exact hvs h_eq
        · have hle : x e ≤ ∑ a : V, ∑ e' : D.AdjHom a v, x e' :=
            le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e))
              (Finset.single_le_sum (f := fun a : V ↦ ∑ e' : D.AdjHom a v, x e')
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
          omega
      · intro u v e
        dsimp only [y]
        split_ifs <;> simp
      · intro u v e hye
        dsimp only [y] at hye
        split_ifs at hye with h1 h2
        · have hspec := (hparent v h1.1 h1.2).choose_spec.choose_spec.1
          change 1 ≤ (fun p : Σ a : V, D.AdjHom a v ↦ x p.2) ⟨u, e⟩
          rw [h2]
          exact hspec
        · norm_num at hye
        · norm_num at hye
      · intro v hvs hvin
        rw [← Fintype.sum_sigma (f := fun p : Σ a : V, D.AdjHom a v ↦ y p.2)]
        let p₀ : Σ a : V, D.AdjHom a v :=
          ⟨(hparent v hvs hvin).choose, (hparent v hvs hvin).choose_spec.choose⟩
        have hcond : v ≠ s ∧ 1 ≤ ∑ a : V, ∑ e' : D.AdjHom a v, x e' := ⟨hvs, hvin⟩
        rw [Finset.sum_eq_single p₀]
        · dsimp only [y, p₀]
          split_ifs <;> first | rfl | exact absurd rfl ‹_›
        · intro p _ hpne
          rcases p with ⟨u, e⟩
          dsimp only [p₀] at hpne
          dsimp only [y]
          split_ifs; rfl
        · intro h
          exact absurd (Finset.mem_univ p₀) h
      · intro v hvs hvin
        rw [← Fintype.sum_sigma
          (f := fun p : Σ a : V, D.AdjHom a v ↦ y p.2 * ((d v : ℤ) - (d p.1 : ℤ)))]
        let p₀ : Σ a : V, D.AdjHom a v :=
          ⟨(hparent v hvs hvin).choose, (hparent v hvs hvin).choose_spec.choose⟩
        have hcond : v ≠ s ∧ 1 ≤ ∑ a : V, ∑ e' : D.AdjHom a v, x e' := ⟨hvs, hvin⟩
        rw [Finset.sum_eq_single p₀]
        · have hdv := (hparent v hvs hvin).choose_spec.choose_spec.2
          have hy1 : y p₀.2 = 1 := by
            dsimp only [y, p₀]
            split_ifs <;> first | rfl | exact absurd rfl ‹_›
          change 1 ≤ y p₀.2 * ((d v : ℤ) - (d p₀.1 : ℤ))
          rw [hy1, one_mul]
          dsimp only [p₀]
          omega
        · intro p _ hpne
          rcases p with ⟨u, e⟩
          dsimp only [p₀] at hpne
          have hy0 : y e = 0 := by
            dsimp only [y]
            split_ifs; rfl
          change y e * ((d v : ℤ) - (d u : ℤ)) = 0
          rw [hy0, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ p₀) h

/-- When `x` sends unit flow out of `s`, feasibility of `SatisfiesWalkReachRaw` holds if and
only if `x` encodes an `s`–`t` directed walk (Lemma 3, ). -/
theorem satisfiesWalkReachRaw_iff_walk_of_out_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {s t : V} (hst : s ≠ t)
    (hs : D.IsSource s) (ht : D.IsSink t) (x : Assignment D.AdjHom ℕ)
    (hout : (∑ v : V, ∑ e : D.AdjHom s v, x e) = 1) :
    (∃ d y, SatisfiesWalkReachRaw D s t x d y) ↔
      ∃ w : ArrowWalk D.AdjHom s t,
        ∀ a : Σ u v : V, D.AdjHom u v, w.arrows.count a = x a.2.2 := by
  rw [satisfiesWalkReachRaw_iff_zero_or_walk hst hs ht]
  constructor
  · rintro (rfl | hw)
    · simp at hout
    · exact hw
  · exact Or.inr

end WalkReachRaw

end Papers.arxiv_2209_00042
