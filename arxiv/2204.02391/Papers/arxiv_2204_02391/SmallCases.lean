module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2204_02391.TorusDefs

/-!
# Small Cases for Pushed Directed Tori (`arXiv:2204.02391v1`, Remark 1.3(1))

This module formalizes the small-parameter cases `m = 2, n ≥ 2` of Hamiltonicity of the pushed
directed torus `(torus 2 n).pushed` from Remark 1.3(1) of Dave Witte Morris, *Hamiltonicity after
reversing the directed edges at a vertex of a Cartesian product* (`arXiv:2204.02391v1`), proving
the Klerlein–Carr classification `(torus 2 n).pushed.HasDirectedHamiltonCycle ↔ n = 2 ∨ n = 3`
for all `n ≥ 2` in Lean with standard axioms. All declarations live in
`namespace Papers.arxiv_2204_02391`.

## Main declarations

- **Explicit small Hamiltonicity witnesses**: `torus_two_two_hamiltonian`,
  `pushedTorus_two_two_hamiltonian`, `torus_two_two_and_pushed_hamiltonian`,
  `pushedTorus_two_three_hamiltonian`.
- **Non-Hamiltonicity for `m = 2, n ≥ 4` and complete `m = 2` characterization**:
  `not_pushedTorus_two_of_four_le`, `pushedTorus_two_hamiltonian_iff`.

## Source correspondence

- Remark 1.3(1) (`\label{mainRems}`, `HCPushedVertex.tex`, lines 183–185):
  `torus_two_two_hamiltonian`, `pushedTorus_two_two_hamiltonian`,
  `torus_two_two_and_pushed_hamiltonian`, `pushedTorus_two_three_hamiltonian`,
  `not_pushedTorus_two_of_four_le`, and `pushedTorus_two_hamiltonian_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_02391

/-! ### Explicit Hamiltonicity witnesses for `m = 2, n ∈ {2, 3}` -/

/-- The unpushed directed torus `torus 2 2` is Hamiltonian via the 4-cycle
`[(0, 0), (1, 0), (1, 1), (0, 1)]`. -/
theorem torus_two_two_hamiltonian : (torus 2 2).HasDirectedHamiltonCycle := by
  let C : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (1, 1), (0, 1)]
  have hC : (torus 2 2).IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true, torus_adj_iff_add]
      decide
    · simp only [C, List.head_cons, torus_adj_iff_add]
      decide
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by decide)

/-- The pushed directed torus `(torus 2 2).pushed` is Hamiltonian (witnessed at `(0, 0)` by the
same 4-cycle `[(0, 0), (1, 0), (1, 1), (0, 1)]`). -/
theorem pushedTorus_two_two_hamiltonian : (torus 2 2).pushed.HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_torus_pushed_iff 2 2 (0, 0)]
  let D := (torus 2 2).pushVertex (0, 0)
  let C : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (1, 1), (0, 1)]
  have hC : D.IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [D, C, List.isChain_cons_cons, List.isChain_singleton, and_true,
        Digraph.pushVertex_adj, torus_adj_iff_add]
      decide
    · simp only [D, C, List.head_cons, Digraph.pushVertex_adj, torus_adj_iff_add]
      decide
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by decide)

/-- Both the unpushed torus `torus 2 2` and the pushed torus `(torus 2 2).pushed` have
directed Hamilton cycles (showing that the `m, n ≥ 3` obstruction fails when `m = n = 2`). -/
theorem torus_two_two_and_pushed_hamiltonian :
    (torus 2 2).HasDirectedHamiltonCycle ∧ (torus 2 2).pushed.HasDirectedHamiltonCycle :=
  ⟨torus_two_two_hamiltonian, pushedTorus_two_two_hamiltonian⟩

/-- The pushed directed torus `(torus 2 3).pushed` is Hamiltonian (witnessed at `(0, 0)` by the
6-cycle `[(1, 1), (0, 1), (0, 0), (0, 2), (1, 2), (1, 0)]`). -/
theorem pushedTorus_two_three_hamiltonian : (torus 2 3).pushed.HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_torus_pushed_iff 2 3 (0, 0)]
  let D := (torus 2 3).pushVertex (0, 0)
  let C : List (Fin 2 × Fin 3) := [(1, 1), (0, 1), (0, 0), (0, 2), (1, 2), (1, 0)]
  have hC : D.IsDirectedCycle C := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [D, C, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        · simp only [Digraph.pushVertex_adj, torus_adj_iff_add]
          decide
    · simp only [D, C, List.head_cons, Digraph.pushVertex_adj, torus_adj_iff_add]
      decide
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by decide)

/-! ### Non-Hamiltonicity for `m = 2, n ≥ 4` and Remark 1.3(1) classification -/

private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma nsmul_one_eq_zero_iff {n a : ℕ} [NeZero n] (ha : a < n) :
    a • (1 : Fin n) = 0 ↔ a = 0 := by
  rw [Fin.ext_iff, nsmul_one_val, Nat.mod_eq_of_lt ha, Fin.val_zero]

private lemma nsmul_one_ne_zero {n a : ℕ} [NeZero n] (ha0 : 0 < a) (han : a < n) :
    a • (1 : Fin n) ≠ 0 :=
  fun h ↦ by have := (nsmul_one_eq_zero_iff han).mp h; omega

private lemma nsmul_one_ne_one {n a : ℕ} [NeZero n] (ha1 : 1 < a) (han : a < n) :
    a • (1 : Fin n) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [nsmul_one_val, Nat.mod_eq_of_lt han, Fin.val_one' n, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_neg_one_eq_nsmul_sub {n : ℕ} [NeZero n] :
    (-1 : Fin n) = (n - 1) • (1 : Fin n) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply Fin.ext
  rw [fin_val_neg_one, nsmul_one_val, Nat.mod_eq_of_lt (by omega)]

private lemma torus_two_adj_in_iff {n : ℕ} [NeZero n] (u v : Fin 2 × Fin n) :
    (torus 2 n).Adj u v ↔ u = v - (1, 0) ∨ u = v - (0, 1) := by
  rw [torus_adj_iff_add]
  constructor <;> rintro (h | h)
  · exact .inl (eq_sub_iff_add_eq.mpr h.symm)
  · exact .inr (eq_sub_iff_add_eq.mpr h.symm)
  · exact .inl (eq_add_of_sub_eq h.symm)
  · exact .inr (eq_add_of_sub_eq h.symm)

private lemma push_adj_zero_one_in {n : ℕ} [NeZero n] (hn : 4 ≤ n) {u : Fin 2 × Fin n}
    (hu : ((torus 2 n).pushVertex (0, 0)).Adj u (0, 1)) : u = (1, 1) := by
  have h10 : (1 : Fin n) ≠ 0 := by
    simpa [one_nsmul] using nsmul_one_ne_zero (n := n) (a := 1) (by omega) (by omega)
  have h01_ne : ((0 : Fin 2), (1 : Fin n)) ≠ (0, 0) := fun h ↦ h10 (Prod.mk.inj h).2
  by_cases hu0 : u = (0, 0)
  · subst hu0
    rw [Digraph.pushVertex_adj_left h01_ne, torus_adj_iff_add] at hu
    rcases hu with h | h
    · exact absurd (congrArg Prod.fst h) fin2_zero_ne_one
    · have h20 : 2 • (1 : Fin n) = 0 := by
        have h' := (Prod.mk.inj h).2
        simpa [two_nsmul] using h'.symm
      exact absurd h20 (nsmul_one_ne_zero (a := 2) (by omega) (by omega))
  · rw [Digraph.pushVertex_adj_of_ne hu0 h01_ne, torus_two_adj_in_iff] at hu
    rcases hu with rfl | rfl
    · exact Prod.ext rfl (sub_zero _)
    · exfalso; apply hu0; exact Prod.ext (sub_zero _) (sub_self _)

private lemma push_adj_zero_neg_one_out {n : ℕ} [NeZero n] (hn : 4 ≤ n) {w : Fin 2 × Fin n}
    (hw : ((torus 2 n).pushVertex (0, 0)).Adj (0, -1) w) : w = (1, -1) := by
  have hm1_ne : (-1 : Fin n) ≠ 0 := by
    rw [fin_neg_one_eq_nsmul_sub]
    exact nsmul_one_ne_zero (a := n - 1) (by omega) (by omega)
  have hne : ((0 : Fin 2), (-1 : Fin n)) ≠ (0, 0) := fun h ↦ hm1_ne (Prod.mk.inj h).2
  by_cases hw0 : w = (0, 0)
  · subst hw0
    rw [Digraph.pushVertex_adj_right hne, torus_adj_iff_add] at hw
    rcases hw with h | h
    · exact absurd (congrArg Prod.fst h) fin2_zero_ne_one
    · have hm1_1 : (-1 : Fin n) = 1 := by simpa using (Prod.mk.inj h).2
      have hv := congrArg Fin.val hm1_1
      rw [fin_val_neg_one, Fin.val_one' n, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  · rw [Digraph.pushVertex_adj_of_ne hne hw0, torus_adj_iff_add] at hw
    rcases hw with rfl | rfl
    · exact Prod.ext rfl (add_zero _)
    · exfalso; apply hw0; exact Prod.ext (add_zero _) (neg_add_cancel _)

private lemma push_adj_one_out {n : ℕ} [NeZero n] {k : Fin n} (hk : k ≠ 0)
    {w : Fin 2 × Fin n} (hw : ((torus 2 n).pushVertex (0, 0)).Adj (1, k) w) :
    w = (0, k) ∨ w = (1, k + 1) := by
  have hne : ((1 : Fin 2), k) ≠ (0, 0) := fun h ↦ fin2_one_ne_zero (Prod.mk.inj h).1
  by_cases hw0 : w = (0, 0)
  · subst hw0
    rw [Digraph.pushVertex_adj_right hne, torus_adj_iff_add] at hw
    rcases hw with h | h
    · exact absurd (add_zero (0 : Fin n) ▸ congrArg Prod.snd h) hk
    · exact absurd (congrArg Prod.fst h) fin2_one_ne_zero
  · rw [Digraph.pushVertex_adj_of_ne hne hw0, torus_adj_iff_add] at hw
    rcases hw with rfl | rfl
    · exact .inl (Prod.ext rfl (add_zero k))
    · exact .inr (Prod.ext (add_zero _) rfl)

private lemma push_adj_one_in {n : ℕ} [NeZero n] {k : Fin n} (hk : k ≠ 0)
    {u : Fin 2 × Fin n} (hu : ((torus 2 n).pushVertex (0, 0)).Adj u (1, k)) :
    u = (0, k) ∨ u = (1, k - 1) := by
  have hne : ((1 : Fin 2), k) ≠ (0, 0) := fun h ↦ fin2_one_ne_zero (Prod.mk.inj h).1
  by_cases hu0 : u = (0, 0)
  · subst hu0
    rw [Digraph.pushVertex_adj_left hne, torus_adj_iff_add] at hu
    rcases hu with h | h
    · exact absurd (add_zero k ▸ (congrArg Prod.snd h).symm) hk
    · exact absurd (congrArg Prod.fst h) fin2_zero_ne_one
  · rw [Digraph.pushVertex_adj_of_ne hu0 hne, torus_two_adj_in_iff] at hu
    rcases hu with rfl | rfl
    · exact .inl (Prod.ext rfl (sub_zero k))
    · exact .inr (Prod.ext (sub_zero _) rfl)

private lemma push_adj_zero_out {n : ℕ} [NeZero n] {k : Fin n} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    {w : Fin 2 × Fin n} (hw : ((torus 2 n).pushVertex (0, 0)).Adj (0, k) w) :
    w = (1, k) ∨ w = (0, k + 1) := by
  have hne : ((0 : Fin 2), k) ≠ (0, 0) := fun h ↦ hk0 (Prod.mk.inj h).2
  by_cases hw0 : w = (0, 0)
  · subst hw0
    rw [Digraph.pushVertex_adj_right hne, torus_adj_iff_add] at hw
    rcases hw with h | h
    · exact absurd (congrArg Prod.fst h) fin2_zero_ne_one
    · exact absurd (zero_add (1 : Fin n) ▸ (congrArg Prod.snd h)) hk1
  · rw [Digraph.pushVertex_adj_of_ne hne hw0, torus_adj_iff_add] at hw
    rcases hw with rfl | rfl
    · exact .inl (Prod.ext rfl (add_zero k))
    · exact .inr (Prod.ext (add_zero _) rfl)

private lemma push_adj_zero_in {n : ℕ} [NeZero n] {k : Fin n} (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0)
    {u : Fin 2 × Fin n} (hu : ((torus 2 n).pushVertex (0, 0)).Adj u (0, k)) :
    u = (1, k) ∨ u = (0, k - 1) := by
  have hne : ((0 : Fin 2), k) ≠ (0, 0) := fun h ↦ hk0 (Prod.mk.inj h).2
  by_cases hu0 : u = (0, 0)
  · subst hu0
    rw [Digraph.pushVertex_adj_left hne, torus_adj_iff_add] at hu
    rcases hu with h | h
    · exact absurd (congrArg Prod.fst h) fin2_zero_ne_one
    · exact absurd (congrArg Prod.snd h).symm hk1
  · rw [Digraph.pushVertex_adj_of_ne hu0 hne, torus_two_adj_in_iff] at hu
    rcases hu with rfl | rfl
    · exact .inl (Prod.ext rfl (sub_zero k))
    · exact .inr (Prod.ext (sub_zero _) rfl)

private lemma push_adj_zero_zero_in {n : ℕ} [NeZero n] (hn : 4 ≤ n) {u : Fin 2 × Fin n}
    (hu : ((torus 2 n).pushVertex (0, 0)).Adj u (0, 0)) :
    u = (1, 0) ∨ u = (0, 1) := by
  by_cases hu0 : u = (0, 0)
  · subst hu0
    rw [Digraph.pushVertex_adj_self] at hu
    exact (isLoopless_torus (by decide) (by omega) (0, 0) hu).elim
  · rw [Digraph.pushVertex_adj_right hu0, torus_adj_iff_add] at hu
    rcases hu with rfl | rfl
    · exact .inl (Prod.ext rfl (add_zero _))
    · exact .inr (Prod.ext (add_zero _) (zero_add _))

private lemma push_adj_zero_zero_out {n : ℕ} [NeZero n] (hn : 4 ≤ n) {w : Fin 2 × Fin n}
    (hw : ((torus 2 n).pushVertex (0, 0)).Adj (0, 0) w) :
    w = (1, 0) ∨ w = (0, -1) := by
  by_cases hw0 : w = (0, 0)
  · subst hw0
    rw [Digraph.pushVertex_adj_self] at hw
    exact (isLoopless_torus (by decide) (by omega) (0, 0) hw).elim
  · rw [Digraph.pushVertex_adj_left hw0, torus_two_adj_in_iff] at hw
    rcases hw with rfl | rfl
    · exact .inl (Prod.ext rfl (sub_zero _))
    · exact .inr (Prod.ext (sub_zero _) (zero_sub _))

private theorem not_pushVertex_zero_zero_two_of_four_le {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ ((torus 2 n).pushVertex (0, 0)).HasDirectedHamiltonCycle := by
  intro hham
  obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp hham
  let N : ℕ := Fintype.card (Fin 2 × Fin n)
  have hN : 8 ≤ N := by
    dsimp [N]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  let next : Fin 2 × Fin n → Fin 2 × Fin n := fun v ↦ ψ (ψ.symm v + 1)
  let prev : Fin 2 × Fin n → Fin 2 × Fin n := fun v ↦ ψ (ψ.symm v - 1)
  have next_prev : ∀ v, next (prev v) = v := fun v ↦ by simp [next, prev]
  have prev_next : ∀ v, prev (next v) = v := fun v ↦ by simp [next, prev]
  have next_inj : Function.Injective next := fun u v h ↦ by
    have := congrArg prev h
    simpa [prev_next] using this
  have next_eq_iff : ∀ u v, next u = v ↔ u = prev v := fun u v ↦
    ⟨fun h ↦ by subst h; exact (prev_next u).symm, fun h ↦ by subst h; exact next_prev v⟩
  have adj_next : ∀ v, ((torus 2 n).pushVertex (0, 0)).Adj v (next v) := fun v ↦ by
    simpa [next] using hψ (ψ.symm v)
  have adj_prev : ∀ v, ((torus 2 n).pushVertex (0, 0)).Adj (prev v) v := fun v ↦ by
    simpa [prev] using hψ (ψ.symm v - 1)
  have no_two_cycle : ∀ v, next (next v) ≠ v := fun v h ↦ by
    have h2 : ψ (ψ.symm v + 2) = ψ (ψ.symm v) := by
      simpa [next, add_assoc, one_add_one_eq_two] using h
    have hzero : (2 : ZMod N) = 0 := by
      have := ψ.injective h2
      simpa using add_eq_left.mp this
    have hv := congrArg ZMod.val hzero
    rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) from rfl,
      ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have h11 : next (1, (1 : Fin n)) = (0, 1) :=
    (next_eq_iff _ _).mpr (push_adj_zero_one_in hn (adj_prev (0, 1))).symm
  have h_end : next (0, (-1 : Fin n)) = (1, (-1 : Fin n)) :=
    push_adj_zero_neg_one_out hn (adj_next (0, -1))
  have step_even : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n - 2 →
      next (1, k • (1 : Fin n)) = (0, k • (1 : Fin n)) →
      next (0, (k + 1) • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n)) ∧
        next (1, (k + 1) • (1 : Fin n)) = (1, (k + 2) • (1 : Fin n)) := by
    intro k hk1 hkn hk_next
    have hk_succ_ne : (k + 1) • (1 : Fin n) ≠ 0 :=
      nsmul_one_ne_zero (by omega) (by omega)
    have hprev1 : prev (1, (k + 1) • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n)) ∨
        prev (1, (k + 1) • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n) - 1) :=
      push_adj_one_in hk_succ_ne (adj_prev _)
    have hk_sub : (k + 1) • (1 : Fin n) - 1 = k • (1 : Fin n) := by
      rw [succ_nsmul, add_sub_cancel_right]
    rw [hk_sub] at hprev1
    have h0k1 : next (0, (k + 1) • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n)) := by
      rcases hprev1 with h | h
      · exact (next_eq_iff _ _).mpr h.symm
      · have hbad : next (1, k • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n)) :=
          (next_eq_iff _ _).mpr h.symm
        rw [hk_next] at hbad
        exact absurd (Prod.mk.inj hbad).1 (by decide)
    have hnext1 : next (1, (k + 1) • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n)) ∨
        next (1, (k + 1) • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n) + 1) :=
      push_adj_one_out hk_succ_ne (adj_next _)
    have h1k1 : next (1, (k + 1) • (1 : Fin n)) = (1, (k + 2) • (1 : Fin n)) := by
      rcases hnext1 with h | h
      · exfalso; apply no_two_cycle (0, (k + 1) • (1 : Fin n)); rw [h0k1, h]
      · simpa [succ_nsmul] using h
    exact ⟨h0k1, h1k1⟩
  have step_odd : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ n - 2 →
      next (0, k • (1 : Fin n)) = (1, k • (1 : Fin n)) →
      next (1, (k + 1) • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n)) ∧
        next (0, (k + 1) • (1 : Fin n)) = (0, (k + 2) • (1 : Fin n)) := by
    intro k hk2 hkn hk_next
    have hk_succ_ne0 : (k + 1) • (1 : Fin n) ≠ 0 :=
      nsmul_one_ne_zero (by omega) (by omega)
    have hk_succ_ne1 : (k + 1) • (1 : Fin n) ≠ 1 :=
      nsmul_one_ne_one (by omega) (by omega)
    have hk_succ2_ne0 : (k + 1) • (1 : Fin n) + 1 ≠ 0 := by
      rw [← succ_nsmul]
      exact nsmul_one_ne_zero (by omega) (by omega)
    have hprev0 : prev (0, (k + 1) • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n)) ∨
        prev (0, (k + 1) • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n) - 1) :=
      push_adj_zero_in hk_succ_ne0 hk_succ2_ne0 (adj_prev _)
    have hk_sub : (k + 1) • (1 : Fin n) - 1 = k • (1 : Fin n) := by
      rw [succ_nsmul, add_sub_cancel_right]
    rw [hk_sub] at hprev0
    have h1k1 : next (1, (k + 1) • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n)) := by
      rcases hprev0 with h | h
      · exact (next_eq_iff _ _).mpr h.symm
      · have hbad : next (0, k • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n)) :=
          (next_eq_iff _ _).mpr h.symm
        rw [hk_next] at hbad
        exact absurd (Prod.mk.inj hbad).1 (by decide)
    have hnext0 : next (0, (k + 1) • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n)) ∨
        next (0, (k + 1) • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n) + 1) :=
      push_adj_zero_out hk_succ_ne0 hk_succ_ne1 (adj_next _)
    have h0k1 : next (0, (k + 1) • (1 : Fin n)) = (0, (k + 2) • (1 : Fin n)) := by
      rcases hnext0 with h | h
      · exfalso; apply no_two_cycle (1, (k + 1) • (1 : Fin n)); rw [h1k1, h]
      · simpa [succ_nsmul] using h
    exact ⟨h1k1, h0k1⟩
  have h2_pair := step_even 1 (le_rfl) (by omega) (by simpa [one_nsmul] using h11)
  have h01_out : next (0, (1 : Fin n)) = (0, 2 • (1 : Fin n)) := by
    have h2_ne0 : 2 • (1 : Fin n) ≠ 0 := nsmul_one_ne_zero (by omega) (by omega)
    have h3_ne0 : 2 • (1 : Fin n) + 1 ≠ 0 := by
      rw [← succ_nsmul]
      exact nsmul_one_ne_zero (by omega) (by omega)
    have hprev02 : prev (0, 2 • (1 : Fin n)) = (1, 2 • (1 : Fin n)) ∨
        prev (0, 2 • (1 : Fin n)) = (0, 2 • (1 : Fin n) - 1) :=
      push_adj_zero_in h2_ne0 h3_ne0 (adj_prev _)
    have hsub2 : 2 • (1 : Fin n) - 1 = 1 := by
      rw [two_nsmul, add_sub_cancel_right]
    rw [hsub2] at hprev02
    rcases hprev02 with h | h
    · exfalso
      have hbad : next (1, 2 • (1 : Fin n)) = (0, 2 • (1 : Fin n)) :=
        (next_eq_iff _ _).mpr h.symm
      rw [h2_pair.2] at hbad
      exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj hbad).1
    · exact (next_eq_iff _ _).mpr h.symm
  have zig : ∀ k : ℕ, 1 ≤ k → k ≤ n - 2 →
      (k % 2 = 1 → next (1, k • (1 : Fin n)) = (0, k • (1 : Fin n)) ∧
        next (0, k • (1 : Fin n)) = (0, (k + 1) • (1 : Fin n))) ∧
      (k % 2 = 0 → next (0, k • (1 : Fin n)) = (1, k • (1 : Fin n)) ∧
        next (1, k • (1 : Fin n)) = (1, (k + 1) • (1 : Fin n))) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · refine ⟨fun _ ↦ ⟨by simpa [one_nsmul] using h11,
          by simpa [one_nsmul] using h01_out⟩, fun h ↦ by omega⟩
      · have ih' := ih hmpos (by omega)
        constructor
        · intro hodd
          have hmeven : m % 2 = 0 := by omega
          exact step_odd m (by omega) hkn (ih'.2 hmeven).1
        · intro heven
          have hmodd : m % 2 = 1 := by omega
          exact step_even m hmpos hkn (ih'.1 hmodd).1
  have hzig_end := zig (n - 2) (by omega) (le_rfl)
  rcases Nat.mod_two_eq_zero_or_one n with hn_even | hn_odd
  · have h_even : (n - 2) % 2 = 0 := by omega
    have h1_last : next (1, (n - 2) • (1 : Fin n)) = (1, (n - 1) • (1 : Fin n)) := by
      have := (hzig_end.2 h_even).2
      rwa [show n - 2 + 1 = n - 1 by omega] at this
    have h0_last : next (0, (n - 1) • (1 : Fin n)) = (1, (n - 1) • (1 : Fin n)) := by
      rwa [← fin_neg_one_eq_nsmul_sub]
    have heq := next_inj (h1_last.trans h0_last.symm)
    exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj heq).1
  · have hn5 : 5 ≤ n := by omega
    have h_odd : (n - 2) % 2 = 1 := by omega
    have h0_last : next (0, (n - 2) • (1 : Fin n)) = (0, (n - 1) • (1 : Fin n)) := by
      have := (hzig_end.1 h_odd).2
      rwa [show n - 2 + 1 = n - 1 by omega] at this
    have hprev00 : prev (0, (0 : Fin n)) = (1, 0) ∨ prev (0, (0 : Fin n)) = (0, 1) :=
      push_adj_zero_zero_in hn (adj_prev (0, 0))
    have h10_out : next (1, (0 : Fin n)) = (0, 0) := by
      rcases hprev00 with h | h
      · exact (next_eq_iff _ _).mpr h.symm
      · exfalso
        have hbad : next (0, (1 : Fin n)) = (0, 0) := (next_eq_iff _ _).mpr h.symm
        rw [h01_out] at hbad
        have h20 : 2 • (1 : Fin n) = 0 := (Prod.mk.inj hbad).2
        exact nsmul_one_ne_zero (by omega) (by omega) h20
    have hnext00 : next (0, (0 : Fin n)) = (1, 0) ∨ next (0, (0 : Fin n)) = (0, -1) :=
      push_adj_zero_zero_out hn (adj_next (0, 0))
    have h00_out : next (0, (0 : Fin n)) = (0, (n - 1) • (1 : Fin n)) := by
      rcases hnext00 with h | h
      · exfalso; apply no_two_cycle (1, (0 : Fin n)); rw [h10_out, h]
      · rwa [fin_neg_one_eq_nsmul_sub] at h
    have heq := next_inj (h0_last.trans h00_out.symm)
    have hzero : (n - 2) • (1 : Fin n) = 0 := (Prod.mk.inj heq).2
    exact nsmul_one_ne_zero (by omega) (by omega) hzero

/-- For `n ≥ 4`, the pushed directed torus `(torus 2 n).pushed` has no directed Hamilton
cycle. -/
theorem not_pushedTorus_two_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (torus 2 n).pushed.HasDirectedHamiltonCycle := by
  have : NeZero n := ⟨by omega⟩
  rw [hasDirectedHamiltonCycle_torus_pushed_iff 2 n (0, 0)]
  exact not_pushVertex_zero_zero_two_of_four_le hn

/-- Klerlein–Carr classification for `m = 2`: for `n ≥ 2`, `(torus 2 n).pushed` has a directed
Hamilton cycle if and only if `n = 2 ∨ n = 3`. -/
theorem pushedTorus_two_hamiltonian_iff {n : ℕ} (hn : 2 ≤ n) :
    (torus 2 n).pushed.HasDirectedHamiltonCycle ↔ n = 2 ∨ n = 3 := by
  constructor
  · intro hham
    by_contra hne
    have hn4 : 4 ≤ n := by omega
    exact not_pushedTorus_two_of_four_le hn4 hham
  · rintro (rfl | rfl)
    · exact pushedTorus_two_two_hamiltonian
    · exact pushedTorus_two_three_hamiltonian

end Papers.arxiv_2204_02391
