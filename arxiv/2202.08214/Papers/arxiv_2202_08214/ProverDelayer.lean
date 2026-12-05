module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.SplittingSystems

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prover–Delayer Games for `LinTrees^(p)` and Tree-Like `Res(lin_{𝔽_p})`

This module formalizes Section 3.1 (`gacr.tex:549-605`) of Fedor Part, *Lower Bounds for Subset
Sum in Resolution with Modular Counting* (`arXiv:2202.08214`):

1. **`LinTreeDelayer`** (`gacr.tex:564-577`): Delayer strategy in the `LinTrees^(p)`
   Prover–Delayer game guaranteeing `h` branching points, together with the exponential size lower
   bound `two_pow_le_linTree_size_of_delayer` (`2 ^ h ≤ T.leafCount ≤ T.size`).
2. **`TreeResLinDelayer`** (`gacr.tex:554-563`, `575-577`): Delayer strategy in the tree-like
   `Res(lin_{𝔽_p})` Prover–Delayer game guaranteeing `h` branching points, together with the
   exponential size lower bound `two_pow_le_treeResLin_size_of_delayer`
   (`2 ^ h ≤ d.leafCount ≤ d.size`).
3. **Theorem `\ref{delayerEquiv}` (`gacr.tex:580-605`)**: `treeResLinDelayer_of_linTreeDelayer`
   lifts any `LinTrees^(p)` Delayer strategy guaranteeing `h` branching points to a tree-like
   `Res(lin_{𝔽_p})` Delayer strategy guaranteeing `h` branching points.
-/

public section

namespace Papers.arxiv_2202_08214

open Finset

/-! ### `LinTrees^(p)` Prover–Delayer game (`gacr.tex:564-577`) -/

/-- A Delayer strategy guaranteeing at least `h` branching points in the `LinTrees^(p)`
Prover–Delayer game on a linear system `F` (`gacr.tex:564-577`). -/
structure LinTreeDelayer (p n : ℕ) (F : Set (LinEq p n)) (h : ℕ) where
  /-- Internal memory state of Delayer. -/
  State : Type
  /-- Invariant relating state `st`, current equation set `H`, and branching count `k`. -/
  inv : State → Set (LinEq p n) → ℕ → Prop
  /-- Initial state at starting position `H = F`, `k = 0`. -/
  initState : State
  /-- The invariant holds initially. -/
  init_inv : inv initState F 0
  /-- Before `h` branching points are collected, `H` is not an endgame position (`FieldSat H`). -/
  not_endgame : ∀ st H k, inv st H k → k < h → FieldSat H
  /-- Against any Prover linear form `f` at `k < h`, Delayer either chooses one `a ∈ f({0, 1}^n)`
  or declares a branching point with two distinct `a₁ ≠ a₂ ∈ f({0, 1}^n)`. -/
  step : ∀ st H k, inv st H k → k < h → ∀ f : Fin n → ZMod p,
    (∃ a ∈ boolImage p f, ∃ st', inv st' (insert (LinEq.mk f a) H) k) ∨
    (∃ a₁ ∈ boolImage p f, ∃ a₂ ∈ boolImage p f, a₁ ≠ a₂ ∧
      (∃ st₁, inv st₁ (insert (LinEq.mk f a₁) H) (k + 1)) ∧
      (∃ st₂, inv st₂ (insert (LinEq.mk f a₂) H) (k + 1)))

private theorem linTree_leafCount_pos {p n : ℕ} : ∀ T : LinTree p n, 1 ≤ T.leafCount
  | .leaf => by simp
  | .branch f ch => by
    simp only [LinTree.leafCount_branch]
    obtain ⟨a₀, ha₀⟩ := boolImage_nonempty (p := p) f
    have hmem : (⟨a₀, ha₀⟩ : {x // x ∈ boolImage p f}) ∈ (boolImage p f).attach :=
      Finset.mem_attach _ _
    have h1 := linTree_leafCount_pos (ch a₀ ha₀)
    have h2 := Finset.single_le_sum (f := fun x : {x // x ∈ boolImage p f} ↦ (ch x.1 x.2).leafCount)
      (fun _ _ ↦ Nat.zero_le _) hmem
    dsimp only at h2
    omega

/-- Exponential lower bound from a `LinTrees^(p)` Delayer strategy (`gacr.tex:575-577`): if
Delayer guarantees `h` branching points on `F`, then every `LinTrees^(p)` refutation `T` of `F`
has at least `2 ^ h` leaves (and hence size at least `2 ^ h`). -/
theorem two_pow_le_linTree_leafCount_of_delayer {p n h : ℕ} {F : Set (LinEq p n)}
    (D : LinTreeDelayer p n F h) {T : LinTree p n} (hT : T.IsRefutation F) :
    2 ^ h ≤ T.leafCount := by
  have hgen : ∀ (U : LinTree p n) (st : D.State) (H : Set (LinEq p n)) (k : ℕ),
      D.inv st H k → U.IsRefutation H → 2 ^ (h - k) ≤ U.leafCount := by
    intro U
    induction U with
    | leaf =>
      intro st H k hinv hU
      rw [LinTree.isRefutation_leaf] at hU
      by_cases hk : k < h
      · exact absurd (D.not_endgame st H k hinv hk) hU
      · have h0 : h - k = 0 := by omega
        rw [h0, pow_zero, LinTree.leafCount_leaf]
    | branch f ch ih =>
      intro st H k hinv hU
      obtain ⟨_, hch⟩ := (LinTree.isRefutation_branch H f ch).mp hU
      by_cases hk : k < h
      · rcases D.step st H k hinv hk f with
          ⟨a, ha, st', hinv'⟩ | ⟨a₁, ha₁, a₂, ha₂, hne, ⟨st₁, hinv₁⟩, ⟨st₂, hinv₂⟩⟩
        · have h1 := ih a ha st' _ k hinv' (hch a ha)
          simp only [LinTree.leafCount_branch]
          have hmem : (⟨a, ha⟩ : {x // x ∈ boolImage p f}) ∈ (boolImage p f).attach :=
            Finset.mem_attach _ _
          have h2 := Finset.single_le_sum
            (f := fun x : {x // x ∈ boolImage p f} ↦ (ch x.1 x.2).leafCount)
            (fun _ _ ↦ Nat.zero_le _) hmem
          dsimp only at h2
          omega
        · have h1 := ih a₁ ha₁ st₁ _ (k + 1) hinv₁ (hch a₁ ha₁)
          have h2 := ih a₂ ha₂ st₂ _ (k + 1) hinv₂ (hch a₂ ha₂)
          simp only [LinTree.leafCount_branch]
          let x₁ : {x // x ∈ boolImage p f} := ⟨a₁, ha₁⟩
          let x₂ : {x // x ∈ boolImage p f} := ⟨a₂, ha₂⟩
          have hxne : x₁ ≠ x₂ := fun heq ↦ hne (congrArg Subtype.val heq)
          have hpair_sub : ({x₁, x₂} : Finset {x // x ∈ boolImage p f}) ⊆ (boolImage p f).attach :=
            fun x _ ↦ Finset.mem_attach _ x
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun x : {x // x ∈ boolImage p f} ↦ (ch x.1 x.2).leafCount) hpair_sub
            (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair hxne] at hsum
          dsimp only [x₁, x₂] at hsum
          have hpow : 2 ^ (h - k) = 2 ^ (h - (k + 1)) + 2 ^ (h - (k + 1)) := by
            have hsub : h - k = (h - (k + 1)) + 1 := by omega
            rw [hsub, pow_succ]
            ring
          omega
      · have h0 : h - k = 0 := by omega
        rw [h0, pow_zero]
        exact linTree_leafCount_pos (.branch f ch)
  simpa using hgen T D.initState F 0 D.init_inv hT

theorem two_pow_le_linTree_size_of_delayer {p n h : ℕ} {F : Set (LinEq p n)}
    (D : LinTreeDelayer p n F h) {T : LinTree p n} (hT : T.IsRefutation F) :
    2 ^ h ≤ T.size :=
  (two_pow_le_linTree_leafCount_of_delayer D hT).trans T.leafCount_le_size

/-! ### Tree-like `Res(lin_{𝔽_p})` Prover–Delayer game (`gacr.tex:554-563`, `575-577`) -/

/-- Starting inequality set `{0 ≠ a | a ≠ 0}` of the tree-like `Res(lin_{𝔽_p})` game
(`gacr.tex:557`). -/
def treeResLinInitSet (p n : ℕ) : Set (LinEq p n) :=
  {e | e.coeff = 0 ∧ e.rhs ≠ 0}

theorem mem_treeResLinInitSet_iff {p n : ℕ} (e : LinEq p n) :
    e ∈ treeResLinInitSet p n ↔ e.coeff = 0 ∧ e.rhs ≠ 0 := Iff.rfl

/-- Endgame condition of the tree-like `Res(lin_{𝔽_p})` Prover–Delayer game (`gacr.tex:561-562`):
`H_≠` contains both `x_i ≠ 0` and `x_i ≠ 1` for some variable `i`, contains some `f ≠ a` with
`(f = a) ∈ F`, or contains `0 ≠ 0`. -/
def IsTreeResLinEndgame {p n : ℕ} (F H_neq : Set (LinEq p n)) : Prop :=
  (∃ i : Fin n, LinEq.varEq i 0 ∈ H_neq ∧ LinEq.varEq i 1 ∈ H_neq) ∨
  (∃ e ∈ F, e ∈ H_neq) ∨
  ((0 : LinEq p n) ∈ H_neq)

theorem isTreeResLinEndgame_iff {p n : ℕ} (F H_neq : Set (LinEq p n)) :
    IsTreeResLinEndgame F H_neq ↔
      (∃ i : Fin n, LinEq.varEq i 0 ∈ H_neq ∧ LinEq.varEq i 1 ∈ H_neq) ∨
      (∃ e ∈ F, e ∈ H_neq) ∨
      ((0 : LinEq p n) ∈ H_neq) := Iff.rfl

/-- A Delayer strategy guaranteeing at least `h` branching points in the tree-like
`Res(lin_{𝔽_p})` Prover–Delayer game on `F` (`gacr.tex:554-563`). -/
structure TreeResLinDelayer (p n : ℕ) (F : Set (LinEq p n)) (h : ℕ) where
  /-- Internal memory state of Delayer. -/
  State : Type
  /-- Invariant relating state `st`, current inequality set `H_neq`, and branching count `k`. -/
  inv : State → Set (LinEq p n) → ℕ → Prop
  /-- Initial state at `H_neq = {0 ≠ a | a ≠ 0}`, `k = 0`. -/
  initState : State
  /-- Invariant holds at the starting position. -/
  init_inv : inv initState (treeResLinInitSet p n) 0
  /-- Before `h` branching points are collected, `H_neq` is not an endgame position. -/
  not_endgame : ∀ st H_neq k, inv st H_neq k → k < h → ¬ IsTreeResLinEndgame F H_neq
  /-- Against any resolution decomposition `α • e₁ + β • e₂ = e` with `e ∈ H_neq` at `k < h`,
  Delayer either picks `e₁`, picks `e₂`, or declares a branching point (advancing `k` to `k + 1`
  in both branches). -/
  step : ∀ st H_neq k, inv st H_neq k → k < h →
    ∀ e ∈ H_neq, ∀ (e₁ e₂ : LinEq p n) (α β : ZMod p), α • e₁ + β • e₂ = e →
      (∃ st₁, inv st₁ (insert e₁ H_neq) k) ∨
      (∃ st₂, inv st₂ (insert e₂ H_neq) k) ∨
      ((∃ st₁, inv st₁ (insert e₁ H_neq) (k + 1)) ∧
       (∃ st₂, inv st₂ (insert e₂ H_neq) (k + 1)))

private theorem treeResLin_leafCount_pos {p n : ℕ} {Φ : Set (ResLinClause p n)} :
    ∀ {C} (d : TreeResLinDeriv Φ C), 1 ≤ d.leafCount
  | _, .axiom_mem _ => by simp
  | _, .boolAxiom _ => by simp
  | _, .resolution _ _ d₁ d₂ => by
    have h1 := treeResLin_leafCount_pos d₁
    simp only [TreeResLinDeriv.leafCount_resolution]; omega
  | _, .simplify _ _ d => by
    simp only [TreeResLinDeriv.leafCount_simplify]; exact treeResLin_leafCount_pos d
  | _, .weaken _ d => by
    simp only [TreeResLinDeriv.leafCount_weaken]; exact treeResLin_leafCount_pos d

/-- Exponential lower bound from a tree-like `Res(lin_{𝔽_p})` Delayer strategy (`gacr.tex:575-577`):
if Delayer guarantees `h` branching points on `F`, then every tree-like `Res(lin_{𝔽_p})` refutation
`d` of `F` has at least `2 ^ h` leaves (and hence size at least `2 ^ h`). -/
theorem two_pow_le_treeResLin_leafCount_of_delayer {p n h : ℕ} {F : Set (LinEq p n)}
    (D : TreeResLinDelayer p n F h)
    (d : TreeResLinRefutation (eqSetToResLinClauses F)) :
    2 ^ h ≤ d.leafCount := by
  have hgen : ∀ {C : ResLinClause p n} (t : TreeResLinDeriv (eqSetToResLinClauses F) C)
      (st : D.State) (H_neq : Set (LinEq p n)) (k : ℕ),
      D.inv st H_neq k → treeResLinInitSet p n ⊆ H_neq → (∀ e ∈ C, e ∈ H_neq) →
      2 ^ (h - k) ≤ t.leafCount := by
    intro C t
    induction t with
    | @axiom_mem C hC =>
      intro st H_neq k hinv _ hsub
      by_cases hk : k < h
      · exfalso
        apply D.not_endgame st H_neq k hinv hk
        obtain ⟨e, heF, rfl⟩ := (mem_eqSetToResLinClauses_iff F C).mp hC
        exact Or.inr (Or.inl ⟨e, heF, hsub e (Finset.mem_singleton_self e)⟩)
      · have h0 : h - k = 0 := by omega
        rw [h0, pow_zero, TreeResLinDeriv.leafCount_axiom_mem]
    | boolAxiom i =>
      intro st H_neq k hinv _ hsub
      by_cases hk : k < h
      · exfalso
        apply D.not_endgame st H_neq k hinv hk
        refine Or.inl ⟨i, hsub _ ?_, hsub _ ?_⟩
        · rw [ResLinClause.boolAxiom_eq]; exact Finset.mem_insert_self _ _
        · rw [ResLinClause.boolAxiom_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have h0 : h - k = 0 := by omega
        rw [h0, pow_zero, TreeResLinDeriv.leafCount_boolAxiom]
    | @resolution C₁ C₂ e₁ e₂ α β d₁ d₂ ih₁ ih₂ =>
      intro st H_neq k hinv hinit hsub
      by_cases hk : k < h
      · have he_mem : α • e₁ + β • e₂ ∈ H_neq := hsub _ (Finset.mem_insert_self _ _)
        have hsub₁ : ∀ d ∈ insert e₁ C₁, d ∈ insert e₁ H_neq := by
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (hsub d (Finset.mem_insert_of_mem (Finset.mem_union_left _ hd')))
        have hsub₂ : ∀ d ∈ insert e₂ C₂, d ∈ insert e₂ H_neq := by
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (hsub d (Finset.mem_insert_of_mem (Finset.mem_union_right _ hd')))
        rcases D.step st H_neq k hinv hk _ he_mem e₁ e₂ α β rfl with
          ⟨st₁, hinv₁⟩ | ⟨st₂, hinv₂⟩ | ⟨⟨st₁, hinv₁⟩, ⟨st₂, hinv₂⟩⟩
        · have h1 := ih₁ st₁ _ k hinv₁ (hinit.trans (Set.subset_insert _ _)) hsub₁
          simp only [TreeResLinDeriv.leafCount_resolution]; omega
        · have h2 := ih₂ st₂ _ k hinv₂ (hinit.trans (Set.subset_insert _ _)) hsub₂
          simp only [TreeResLinDeriv.leafCount_resolution]; omega
        · have h1 := ih₁ st₁ _ (k + 1) hinv₁ (hinit.trans (Set.subset_insert _ _)) hsub₁
          have h2 := ih₂ st₂ _ (k + 1) hinv₂ (hinit.trans (Set.subset_insert _ _)) hsub₂
          have hpow : 2 ^ (h - k) = 2 ^ (h - (k + 1)) + 2 ^ (h - (k + 1)) := by
            have hsub' : h - k = (h - (k + 1)) + 1 := by omega
            rw [hsub', pow_succ]; ring
          simp only [TreeResLinDeriv.leafCount_resolution]; omega
      · have h0 : h - k = 0 := by omega
        rw [h0, pow_zero]
        exact treeResLin_leafCount_pos (.resolution α β d₁ d₂)
    | @simplify C e hc hr d₀ ih =>
      intro st H_neq k hinv hinit hsub
      simp only [TreeResLinDeriv.leafCount_simplify]
      refine ih st H_neq k hinv hinit fun d hd ↦ ?_
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact hinit ⟨hc, hr⟩
      · exact hsub d hd'
    | @weaken C e d₀ ih =>
      intro st H_neq k hinv hinit hsub
      simp only [TreeResLinDeriv.leafCount_weaken]
      exact ih st H_neq k hinv hinit fun d hd ↦ hsub d (Finset.mem_insert_of_mem hd)
  simpa using hgen d D.initState (treeResLinInitSet p n) 0 D.init_inv Set.Subset.rfl
    (fun _ h ↦ absurd h (Finset.notMem_empty _))

theorem two_pow_le_treeResLin_size_of_delayer {p n h : ℕ} {F : Set (LinEq p n)}
    (D : TreeResLinDelayer p n F h)
    (d : TreeResLinRefutation (eqSetToResLinClauses F)) :
    2 ^ h ≤ d.size :=
  (two_pow_le_treeResLin_leafCount_of_delayer D d).trans d.leafCount_le_size

/-! ### Theorem `\ref{delayerEquiv}` (`gacr.tex:580-605`) -/

/-- Key helper for Theorem `\ref{delayerEquiv}`: in any `LinTrees^(p)` game position with
`k + 1 < h`, if `x_i = b` is implied by `H` over `𝔽_p`, then `b ∈ {0, 1}` (otherwise Prover
could query `x_i` and end the game in at most one more branching point, contradicting that Delayer
guarantees `h` branching points). -/
private theorem varEq_rhs_bool_of_linTreeDelayer {p n h : ℕ} [Fact p.Prime] {F : Set (LinEq p n)}
    (D : LinTreeDelayer p n F h) {st : D.State} {H : Set (LinEq p n)} {k : ℕ}
    (hinv : D.inv st H k) (hk : k + 1 < h) {i : Fin n} {b : ZMod p}
    (hmem : LinEq.varEq i b ∈ Submodule.span (ZMod p) H) :
    b = 0 ∨ b = 1 := by
  by_contra hnot
  push Not at hnot
  have hcontra : ∀ a ∈ boolImage p (Pi.single i (1 : ZMod p)),
      ¬ FieldSat (insert (LinEq.mk (Pi.single i 1) a) H) := by
    intro a ha hsat
    obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat
    have hxa : x i = a := by
      have h1 := (LinEq.eval_iff _ _).mp (hx (LinEq.mk (Pi.single i 1) a) (Set.mem_insert _ _))
      simpa [LinEq.evalForm_eq_sum, Pi.single_apply] using h1
    have hxb : x i = b := by
      have hH : ∀ u ∈ H, u.Eval x := fun u hu ↦ hx u (Set.mem_insert_of_mem _ hu)
      have hspan := (LinEq.eval_iff _ _).mp (LinEq.eval_mem_span hH hmem)
      simpa [LinEq.evalForm_varEq] using hspan
    rw [boolImage_single] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · exact hnot.1 (hxb.symm.trans hxa)
    · rw [Finset.mem_singleton] at ha1; subst ha1
      exact hnot.2 (hxb.symm.trans hxa)
  rcases D.step st H k hinv (by omega) (Pi.single i 1) with
    ⟨a, ha, st', hinv'⟩ | ⟨a₁, ha₁, _, _, _, ⟨st₁, hinv₁⟩, _⟩
  · exact hcontra a ha (D.not_endgame st' _ k hinv' (by omega))
  · exact hcontra a₁ ha₁ (D.not_endgame st₁ _ (k + 1) hinv₁ hk)

/-- **Theorem `\ref{delayerEquiv}` (`gacr.tex:580-605`)**: if Delayer has a strategy guaranteeing
`h` branching points in the `LinTrees^(p)` Prover–Delayer game on `F`, then Delayer also has a
strategy guaranteeing `h` branching points in the tree-like `Res(lin_{𝔽_p})` Prover–Delayer game
on `F`. -/
noncomputable def treeResLinDelayer_of_linTreeDelayer {p n h : ℕ} [Fact p.Prime]
    {F : Set (LinEq p n)} (D : LinTreeDelayer p n F h) :
    TreeResLinDelayer p n F h where
  State := D.State × Set (LinEq p n)
  inv q H_neq k :=
    h ≤ k ∨
    (D.inv q.1 q.2 k ∧ F ⊆ q.2 ∧
      (∀ e ∈ H_neq, ∃ c' : ZMod p, c' ≠ e.rhs ∧
        LinEq.mk e.coeff c' ∈ Submodule.span (ZMod p) q.2) ∧
      (∀ i : Fin n, ¬ (LinEq.varEq i 0 ∈ H_neq ∧ LinEq.varEq i 1 ∈ H_neq)))
  initState := (D.initState, F)
  init_inv := Or.inr ⟨D.init_inv, Set.Subset.rfl,
    fun e he ↦ ⟨0, he.2.symm, by
      have : LinEq.mk e.coeff 0 = 0 := LinEq.ext he.1 rfl
      rw [this]
      exact Submodule.zero_mem _⟩,
    fun i ⟨h0, _⟩ ↦ by
      have h1 : (LinEq.varEq (p := p) i 0).coeff = 0 := h0.1
      have h2 : (1 : ZMod p) = 0 := by simpa [LinEq.varEq_coeff] using congrFun h1 i
      exact one_ne_zero h2⟩
  not_endgame q H_neq k hinv hk hend := by
    rcases hinv with hge | ⟨hD, hFH, hinv1, hinv2⟩
    · omega
    · obtain ⟨x, hx⟩ := (fieldSat_iff _).mp (D.not_endgame q.1 q.2 k hD hk)
      rcases hend with ⟨i, h0, h1⟩ | ⟨e, heF, heH⟩ | h0
      · exact hinv2 i ⟨h0, h1⟩
      · obtain ⟨c', hc', hmem⟩ := hinv1 e heH
        have h1 := (LinEq.eval_iff _ _).mp (hx e (hFH heF))
        have h2 := (LinEq.eval_iff _ _).mp (LinEq.eval_mem_span hx hmem)
        simp only [LinEq.evalForm_eq_sum] at h1 h2
        exact hc' (h2.symm.trans h1)
      · obtain ⟨c', hc', hmem⟩ := hinv1 0 h0
        have h2 := (LinEq.eval_iff _ _).mp (LinEq.eval_mem_span hx hmem)
        simp only [LinEq.zero_coeff, LinEq.evalForm_eq_sum, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero] at h2
        exact hc' h2.symm
  step q H_neq k hinv hk e he e₁ e₂ α β hlin := by
    rcases hinv with hge | ⟨hD, hFH, hinv1, hinv2⟩
    · omega
    · -- If `k + 1 = h`, declare a branching point immediately to reach `h` branching points!
      by_cases hlast : k + 1 = h
      · exact Or.inr <| Or.inr ⟨⟨q, Or.inl (by omega)⟩, ⟨q, Or.inl (by omega)⟩⟩
      · have hk1 : k + 1 < h := by omega
        -- Helper: transitioning to `(st', H', insert e_new H_neq, k')` with `k' < h`, `q.2 ⊆ H'`,
        -- `D.inv st' H' k'`, and `c' ≠ e_new.rhs` with `LinEq.mk e_new.coeff c' ∈ span H'`
        -- preserves `¬ (varEq i 0 ∈ _ ∧ varEq i 1 ∈ _)` via `varEq_rhs_bool_of_linTreeDelayer`.
        have hmk : ∀ (st' : D.State) (H' : Set (LinEq p n)) (e_new : LinEq p n) (k' : ℕ),
            D.inv st' H' k' → k' < h → q.2 ⊆ H' →
            (∃ c' : ZMod p, c' ≠ e_new.rhs ∧
              LinEq.mk e_new.coeff c' ∈ Submodule.span (ZMod p) H') →
            (h ≤ k' ∨ (D.inv st' H' k' ∧ F ⊆ H' ∧
              (∀ d ∈ insert e_new H_neq, ∃ c' : ZMod p, c' ≠ d.rhs ∧
                LinEq.mk d.coeff c' ∈ Submodule.span (ZMod p) H') ∧
              (∀ i : Fin n, ¬ (LinEq.varEq i 0 ∈ insert e_new H_neq ∧
                LinEq.varEq i 1 ∈ insert e_new H_neq)))) := by
          intro st' H' e_new k' hD' hk' hsub ⟨c_new, hc_new, hmem_new⟩
          refine Or.inr ⟨hD', hFH.trans hsub, fun d hd ↦ ?_, fun i ⟨h0, h1⟩ ↦ ?_⟩
          · rcases Set.mem_insert_iff.mp hd with rfl | hd'
            · exact ⟨c_new, hc_new, hmem_new⟩
            · obtain ⟨c', hc', hmem'⟩ := hinv1 d hd'
              exact ⟨c', hc', Submodule.span_mono hsub hmem'⟩
          · obtain ⟨x', hx'⟩ := (fieldSat_iff _).mp (D.not_endgame st' H' k' hD' hk')
            rcases Set.mem_insert_iff.mp h0 with h0eq | h0old
            · rcases Set.mem_insert_iff.mp h1 with h1eq | h1old
              · have h01 : LinEq.varEq (p := p) i 0 = LinEq.varEq i 1 := h0eq.trans h1eq.symm
                have h01' := congrArg LinEq.rhs h01
                simp only [LinEq.varEq_rhs] at h01'
                exact zero_ne_one h01'
              · obtain ⟨c1, hc1, hmem1⟩ := hinv1 _ h1old
                rw [LinEq.varEq_rhs] at hc1
                rw [LinEq.varEq_coeff, ← LinEq.varEq_eq_mk] at hmem1
                have hc1_bool := varEq_rhs_bool_of_linTreeDelayer D hD hk1 hmem1
                have hc1_zero : c1 = 0 := hc1_bool.resolve_right hc1
                subst hc1_zero
                have hx0 : x' i = 0 := by
                  have h := (LinEq.eval_iff _ _).mp
                    (LinEq.eval_mem_span hx' (Submodule.span_mono hsub hmem1))
                  simpa [LinEq.evalForm_varEq] using h
                have hxc : x' i = c_new := by
                  have h := (LinEq.eval_iff _ _).mp (LinEq.eval_mem_span hx' hmem_new)
                  have heq_coeff : e_new.coeff = Pi.single i 1 := by
                    rw [← h0eq, LinEq.varEq_coeff]
                  simpa [LinEq.evalForm_eq_sum, heq_coeff, Pi.single_apply] using h
                have hrhs : e_new.rhs = 0 := by rw [← h0eq, LinEq.varEq_rhs]
                exact hc_new (by rw [hrhs, ← hx0, hxc])
            · rcases Set.mem_insert_iff.mp h1 with h1eq | h1old
              · obtain ⟨c0, hc0, hmem0⟩ := hinv1 _ h0old
                rw [LinEq.varEq_rhs] at hc0
                rw [LinEq.varEq_coeff, ← LinEq.varEq_eq_mk] at hmem0
                have hc0_bool := varEq_rhs_bool_of_linTreeDelayer D hD hk1 hmem0
                have hc0_one : c0 = 1 := hc0_bool.resolve_left hc0
                subst hc0_one
                have hx1 : x' i = 1 := by
                  have h := (LinEq.eval_iff _ _).mp
                    (LinEq.eval_mem_span hx' (Submodule.span_mono hsub hmem0))
                  simpa [LinEq.evalForm_varEq] using h
                have hxc : x' i = c_new := by
                  have h := (LinEq.eval_iff _ _).mp (LinEq.eval_mem_span hx' hmem_new)
                  have heq_coeff : e_new.coeff = Pi.single i 1 := by
                    rw [← h1eq, LinEq.varEq_coeff]
                  simpa [LinEq.evalForm_eq_sum, heq_coeff, Pi.single_apply] using h
                have hrhs : e_new.rhs = 1 := by rw [← h1eq, LinEq.varEq_rhs]
                exact hc_new (by rw [hrhs, ← hx1, hxc])
              · exact hinv2 i ⟨h0old, h1old⟩
        obtain ⟨c', hc'_ne, hc'_mem⟩ := hinv1 e he
        -- Handle degenerate scalar cases `α = 0` or `β = 0` first.
        by_cases hα : α = 0
        · by_cases hβ : β = 0
          · -- `e = 0`, contradicting `FieldSat q.2` and `0 = c' ∈ span q.2` (`c' ≠ 0`)!
            exfalso
            have he0 : e = 0 := by simpa [hα, hβ] using hlin.symm
            subst he0
            obtain ⟨x, hx⟩ := (fieldSat_iff _).mp (D.not_endgame q.1 q.2 k hD hk)
            have h := (LinEq.eval_iff _ _).mp (LinEq.eval_mem_span hx hc'_mem)
            simp only [LinEq.zero_coeff, LinEq.evalForm_eq_sum, Pi.zero_apply, zero_mul,
              Finset.sum_const_zero] at h
            exact hc'_ne h.symm
          · -- `β • e₂ = e`, so `e₂.coeff = β⁻¹ * c'` lies in `span q.2` with `β⁻¹ * c' ≠ e₂.rhs`!
            have he2_eq : LinEq.mk e₂.coeff (β⁻¹ * c') = β⁻¹ • LinEq.mk e.coeff c' := by
              have hcoeff : e.coeff = β • e₂.coeff := by
                have := congrArg LinEq.coeff hlin
                simpa [hα] using this.symm
              ext j
              · simp [hcoeff, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hβ]
              · simp
            have hne2 : β⁻¹ * c' ≠ e₂.rhs := by
              intro heq
              apply hc'_ne
              have hrhs : e.rhs = β * e₂.rhs := by
                have := congrArg LinEq.rhs hlin; simpa [hα] using this.symm
              rw [hrhs, ← heq, mul_inv_cancel_left₀ hβ]
            refine Or.inr <| Or.inl ⟨q, hmk q.1 q.2 e₂ k hD hk Set.Subset.rfl
              ⟨β⁻¹ * c', hne2, he2_eq ▸ Submodule.smul_mem _ _ hc'_mem⟩⟩
        · by_cases hβ : β = 0
          · -- `α • e₁ = e`, symmetric to above!
            have he1_eq : LinEq.mk e₁.coeff (α⁻¹ * c') = α⁻¹ • LinEq.mk e.coeff c' := by
              have hcoeff : e.coeff = α • e₁.coeff := by
                have := congrArg LinEq.coeff hlin; simpa [hβ] using this.symm
              ext j
              · simp [hcoeff, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hα]
              · simp
            have hne1 : α⁻¹ * c' ≠ e₁.rhs := by
              intro heq
              apply hc'_ne
              have hrhs : e.rhs = α * e₁.rhs := by
                have := congrArg LinEq.rhs hlin; simpa [hβ] using this.symm
              rw [hrhs, ← heq, mul_inv_cancel_left₀ hα]
            refine Or.inl ⟨q, hmk q.1 q.2 e₁ k hD hk Set.Subset.rfl
              ⟨α⁻¹ * c', hne1, he1_eq ▸ Submodule.smul_mem _ _ hc'_mem⟩⟩
          · -- General case `α ≠ 0 ∧ β ≠ 0`: query `e₁.coeff` in the `LinTrees` game!
            -- Helper: if `LinEq.mk e₁.coeff e₁.rhs ∈ span H'`, then `e₂` is refuted in `H'`.
            have href_e2 : ∀ {H' : Set (LinEq p n)}, q.2 ⊆ H' →
                LinEq.mk e₁.coeff e₁.rhs ∈ Submodule.span (ZMod p) H' →
                ∃ c₂ : ZMod p, c₂ ≠ e₂.rhs ∧ LinEq.mk e₂.coeff c₂ ∈ Submodule.span (ZMod p) H' := by
              intro H' hsub he1_mem
              refine ⟨β⁻¹ * (c' - α * e₁.rhs), ?_, ?_⟩
              · intro heq
                apply hc'_ne
                have hrhs : α * e₁.rhs + β * e₂.rhs = e.rhs := by
                  simpa using congrArg LinEq.rhs hlin
                have hmul : c' - α * e₁.rhs = β * e₂.rhs := by
                  rw [← heq, mul_inv_cancel_left₀ hβ]
                linear_combination hmul + hrhs
              · have heq : LinEq.mk e₂.coeff (β⁻¹ * (c' - α * e₁.rhs)) =
                    β⁻¹ • (LinEq.mk e.coeff c' - α • LinEq.mk e₁.coeff e₁.rhs) := by
                  have hcoeff : α • e₁.coeff + β • e₂.coeff = e.coeff := by
                    simpa using congrArg LinEq.coeff hlin
                  ext j
                  · have hj := congrFun hcoeff j
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
                    simp only [LinEq.smul_coeff, LinEq.sub_coeff, Pi.smul_apply, Pi.sub_apply,
                      smul_eq_mul]
                    rw [← hj]
                    have : α * e₁.coeff j + β * e₂.coeff j - α * e₁.coeff j = β * e₂.coeff j := by
                      ring
                    rw [this, inv_mul_cancel_left₀ hβ]
                  · simp
                rw [heq]
                exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                  (Submodule.span_mono hsub hc'_mem) (Submodule.smul_mem _ _ he1_mem))
            rcases D.step q.1 q.2 k hD hk e₁.coeff with
              ⟨a₁, _, st', hD'⟩ | ⟨a₁, _, a₂, _, ha_ne, ⟨st₁, hD₁⟩, ⟨st₂, hD₂⟩⟩
            · by_cases ha₁ : a₁ = e₁.rhs
              · subst ha₁
                refine Or.inr <| Or.inl ⟨(st', insert (LinEq.mk e₁.coeff e₁.rhs) q.2),
                  hmk st' _ e₂ k hD' hk (Set.subset_insert _ _)
                    (href_e2 (Set.subset_insert _ _) (Submodule.subset_span (Set.mem_insert _ _)))⟩
              · refine Or.inl ⟨(st', insert (LinEq.mk e₁.coeff a₁) q.2),
                  hmk st' _ e₁ k hD' hk (Set.subset_insert _ _)
                    ⟨a₁, ha₁, Submodule.subset_span (Set.mem_insert _ _)⟩⟩
            · -- `LinTrees` Delayer branched on `a₁ ≠ a₂`!
              -- At least one `a_i ≠ e₁.rhs`, and if the other equals `e₁.rhs`, it refutes `e₂`;
              -- if BOTH `≠ e₁.rhs`, wait: for `e₂`, does one of `a₁, a₂` refute `e₂`?!
              -- CHECK!! For ANY `a ∈ {a₁, a₂}`, in `H ∪ {e₁.coeff = a}`, we have
              -- `β • e₂.coeff = (e.coeff - α • e₁.coeff) = c' - α * a`, so
              -- `e₂.coeff = β⁻¹ * (c' - α * a)` lies in `span (insert (e₁.coeff = a) H)`!
              -- Since `a₁ ≠ a₂` and `α ≠ 0, β ≠ 0`, the two values
              -- `β⁻¹ * (c' - α * a₁)` and `β⁻¹ * (c' - α * a₂)` are DISTINCT!
              -- So at least one of them is `≠ e₂.rhs`!!
              -- Therefore: one of `(st₁, a₁), (st₂, a₂)` refutes `e₁`, AND one refutes `e₂`!!
              have href_e2_any : ∀ (a : ZMod p),
                  LinEq.mk e₂.coeff (β⁻¹ * (c' - α * a)) ∈
                    Submodule.span (ZMod p) (insert (LinEq.mk e₁.coeff a) q.2) := by
                intro a
                have heq : LinEq.mk e₂.coeff (β⁻¹ * (c' - α * a)) =
                    β⁻¹ • (LinEq.mk e.coeff c' - α • LinEq.mk e₁.coeff a) := by
                  have hcoeff : α • e₁.coeff + β • e₂.coeff = e.coeff := by
                    simpa using congrArg LinEq.coeff hlin
                  ext j
                  · have hj := congrFun hcoeff j
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
                    simp only [LinEq.smul_coeff, LinEq.sub_coeff, Pi.smul_apply, Pi.sub_apply,
                      smul_eq_mul]
                    rw [← hj]
                    have : α * e₁.coeff j + β * e₂.coeff j - α * e₁.coeff j = β * e₂.coeff j := by
                      ring
                    rw [this, inv_mul_cancel_left₀ hβ]
                  · simp
                rw [heq]
                exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                  (Submodule.span_mono (Set.subset_insert _ _) hc'_mem)
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))
              have hex1 : ∃ st' : D.State × Set (LinEq p n),
                  (h ≤ k + 1 ∨ (D.inv st'.1 st'.2 (k + 1) ∧ F ⊆ st'.2 ∧
                  (∀ d ∈ insert e₁ H_neq, ∃ c' : ZMod p, c' ≠ d.rhs ∧
                    LinEq.mk d.coeff c' ∈ Submodule.span (ZMod p) st'.2) ∧
                  (∀ i : Fin n, ¬ (LinEq.varEq i 0 ∈ insert e₁ H_neq ∧
                    LinEq.varEq i 1 ∈ insert e₁ H_neq)))) := by
                by_cases h1 : a₁ ≠ e₁.rhs
                · exact ⟨(st₁, insert (LinEq.mk e₁.coeff a₁) q.2),
                    hmk st₁ _ e₁ (k + 1) hD₁ hk1 (Set.subset_insert _ _)
                      ⟨a₁, h1, Submodule.subset_span (Set.mem_insert _ _)⟩⟩
                · push Not at h1
                  have h2 : a₂ ≠ e₁.rhs := fun h2' ↦ ha_ne (h1.trans h2'.symm)
                  exact ⟨(st₂, insert (LinEq.mk e₁.coeff a₂) q.2),
                    hmk st₂ _ e₁ (k + 1) hD₂ hk1 (Set.subset_insert _ _)
                      ⟨a₂, h2, Submodule.subset_span (Set.mem_insert _ _)⟩⟩
              have hex2 : ∃ st' : D.State × Set (LinEq p n),
                  (h ≤ k + 1 ∨ (D.inv st'.1 st'.2 (k + 1) ∧ F ⊆ st'.2 ∧
                  (∀ d ∈ insert e₂ H_neq, ∃ c' : ZMod p, c' ≠ d.rhs ∧
                    LinEq.mk d.coeff c' ∈ Submodule.span (ZMod p) st'.2) ∧
                  (∀ i : Fin n, ¬ (LinEq.varEq i 0 ∈ insert e₂ H_neq ∧
                    LinEq.varEq i 1 ∈ insert e₂ H_neq)))) := by
                by_cases h1 : β⁻¹ * (c' - α * a₁) ≠ e₂.rhs
                · exact ⟨(st₁, insert (LinEq.mk e₁.coeff a₁) q.2),
                    hmk st₁ _ e₂ (k + 1) hD₁ hk1 (Set.subset_insert _ _)
                      ⟨β⁻¹ * (c' - α * a₁), h1, href_e2_any a₁⟩⟩
                · push Not at h1
                  have h2 : β⁻¹ * (c' - α * a₂) ≠ e₂.rhs := by
                    intro h2'
                    apply ha_ne
                    have hmul : c' - α * a₁ = c' - α * a₂ := by
                      have h12 : β⁻¹ * (c' - α * a₁) = β⁻¹ * (c' - α * a₂) := h1.trans h2'.symm
                      exact mul_left_cancel₀ (inv_ne_zero hβ) h12
                    have hαa : α * a₁ = α * a₂ := by linear_combination -hmul
                    exact mul_left_cancel₀ hα hαa
                  exact ⟨(st₂, insert (LinEq.mk e₁.coeff a₂) q.2),
                    hmk st₂ _ e₂ (k + 1) hD₂ hk1 (Set.subset_insert _ _)
                      ⟨β⁻¹ * (c' - α * a₂), h2, href_e2_any a₂⟩⟩
              exact Or.inr <| Or.inr ⟨hex1, hex2⟩

end Papers.arxiv_2202_08214
