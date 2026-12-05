module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Kozachinskiy, "Energy Games over Totally Ordered Groups", arXiv:2205.04508,
https://arxiv.org/abs/2205.04508. Original paper copyright (c) 2022 Alexander Kozachinskiy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2205_04508.EnergyConditions

/-!
# Periodic Characterization of Bi-Positionality and Free-Group Conjecture Reduction

This module formalizes the period characterization, strict-positivity refinement, and free-group
conjecture equivalence from Section 1 and Section 6 of
Alexander Kozachinskiy's paper *Energy Games over Totally Ordered Groups* (`arXiv:2205.04508`),
proven under standard Lean axioms:

* **Period Characterization of Prefix-Independent Bi-Positional Conditions**: `P ⊆ C^+` equals
  `periods W` for some prefix-independent bi-positional winning condition `W ⊆ C^ω` if and only if
  both `P` and `C^+ \ P` are closed under concatenation and cyclic shifts.
* **Periods of Energy Conditions**: for any valuation `val : C → G` into a bi-ordered group,
  `periods (EnergyCondition val) = {x ∈ C^+ | wordVal val x < 0}`.
* **Conjecture Equivalence and Strict-Positivity Refinement**: equivalence between the periodic
  coincidence conjecture (`KozachinskiyPeriodicConjecture`) and its period-set formulation
  (`KozachinskiyPeriodSetConjecture`), together with the `G ×ₗ ℤ` valuation refinement making
  every word in `C^+ \ P` strictly positive (`exists_strictPos_compl_valuation`).
* **Reduction to Invariant Subsemigroups of Free Groups**: conjugation-invariant subsemigroups
  `IsInvariantSubsemigroup`, embedding `freeGroupWord : List C → FreeGroup C`, the free-group
  conjecture `KozachinskiyFreeGroupConjecture`, and its equivalence
  `kozachinskiyPeriodSetConjecture_iff_freeGroupConjecture` with `KozachinskiyPeriodSetConjecture`.

## Main declarations

* `Papers.arxiv_2205_04508.periods_characterization`: characterization of period sets of
  prefix-independent bi-positional winning conditions.
* `Papers.arxiv_2205_04508.periods_energyCondition`: exact period set of an energy condition
  over a totally ordered group.
* `Papers.arxiv_2205_04508.KozachinskiyPeriodicConjecture`,
  `Papers.arxiv_2205_04508.KozachinskiyPeriodSetConjecture`,
  `Papers.arxiv_2205_04508.kozachinskiyPeriodicConjecture_iff_periodSetConjecture`: the
  periodic coincidence conjecture, its period-set reformulation, and their equivalence.
* `Papers.arxiv_2205_04508.exists_strictPos_compl_valuation`: lexicographic `G ×ₗ ℤ` valuation
  refinement separating `P` (`< 0`) from `C^+ \ P` (`> 0`).
* `Papers.arxiv_2205_04508.IsInvariantSubsemigroup`, `freeGroupWord`,
  `KozachinskiyFreeGroupConjecture`, `kozachinskiyPeriodSetConjecture_iff_freeGroupConjecture`:
  invariant subsemigroups of groups, the free-group conjecture, and its
  equivalence with `KozachinskiyPeriodSetConjecture`.

## Source correspondence

* `main.tex` (`arXiv:2205.04508`, Sections 1 and 6):
  * Section 1: `KozachinskiyPeriodicConjecture`
  * Section 6: `periods_characterization`, `periods_energyCondition`,
     (`KozachinskiyPeriodSetConjecture`), `exists_strictPos_compl_valuation`,
    `IsInvariantSubsemigroup`,  (`KozachinskiyFreeGroupConjecture`), and
    `kozachinskiyPeriodSetConjecture_iff_freeGroupConjecture`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04508

/-! ### 1. Period Sets of Prefix-Independent Bi-Positional Winning Conditions -/

section PeriodCharacterization

variable {C : Type*}

private def twoLoopVertex (x y : List C) : Type :=
  Unit ⊕ Fin (x.length - 1) ⊕ Fin (y.length - 1)

private instance instFiniteTwoLoopVertex (x y : List C) : Finite (twoLoopVertex x y) := by
  unfold twoLoopVertex; infer_instance

private def twoLoopVX {x y : List C} (i : Fin x.length) : twoLoopVertex x y :=
  match h : i.val with
  | 0 => Sum.inl ()
  | k + 1 => Sum.inr (Sum.inl ⟨k, by have := i.isLt; omega⟩)

private def twoLoopVY {x y : List C} (j : Fin y.length) : twoLoopVertex x y :=
  match h : j.val with
  | 0 => Sum.inl ()
  | k + 1 => Sum.inr (Sum.inr ⟨k, by have := j.isLt; omega⟩)

private lemma twoLoopVX_zero {x y : List C} (hx : 0 < x.length) :
    (twoLoopVX ⟨0, hx⟩ : twoLoopVertex x y) = Sum.inl () := rfl

private lemma twoLoopVY_zero {x y : List C} (hy : 0 < y.length) :
    (twoLoopVY ⟨0, hy⟩ : twoLoopVertex x y) = Sum.inl () := rfl

private lemma twoLoopVX_ne_twoLoopVY {x y : List C} {i : Fin x.length} {j : Fin y.length}
    (hj : j.val ≠ 0) : (twoLoopVX i : twoLoopVertex x y) ≠ twoLoopVY j := by
  dsimp only [twoLoopVX, twoLoopVY]
  split
  · split
    · rename_i _ hj0; exact False.elim (hj hj0)
    · intro h; cases h
  · split
    · rename_i _ hj0; exact False.elim (hj hj0)
    · intro h; cases h

private lemma twoLoopVX_eq_inl_iff {x y : List C} {i : Fin x.length} :
    (twoLoopVX i : twoLoopVertex x y) = Sum.inl () ↔ i.val = 0 := by
  dsimp only [twoLoopVX]; split
  · rename_i hi0; exact ⟨fun _ ↦ hi0, fun _ ↦ rfl⟩
  · rename_i hi0; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩

private lemma twoLoopVY_eq_inl_iff {x y : List C} {j : Fin y.length} :
    (twoLoopVY j : twoLoopVertex x y) = Sum.inl () ↔ j.val = 0 := by
  dsimp only [twoLoopVY]; split
  · rename_i hj0; exact ⟨fun _ ↦ hj0, fun _ ↦ rfl⟩
  · rename_i hj0; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩

private lemma twoLoopVX_injective {x y : List C} :
    Function.Injective (twoLoopVX (x := x) (y := y)) := by
  intro i₁ i₂ h
  dsimp only [twoLoopVX] at h
  split at h <;> split at h <;> simp_all [Fin.ext_iff]
  cases h; rfl

private lemma twoLoopVY_injective {x y : List C} :
    Function.Injective (twoLoopVY (x := x) (y := y)) := by
  intro j₁ j₂ h
  dsimp only [twoLoopVY] at h
  split at h <;> split at h <;> simp_all [Fin.ext_iff]
  cases h; rfl

private def twoLoopEdgeX {x y : List C} (hx : 0 < x.length) (k : Fin x.length) :
    Edge (twoLoopVertex x y) C :=
  (twoLoopVX k, x[k], twoLoopVX ⟨(k.val + 1) % x.length, Nat.mod_lt _ hx⟩)

private def twoLoopEdgeY {x y : List C} (hy : 0 < y.length) (k : Fin y.length) :
    Edge (twoLoopVertex x y) C :=
  (twoLoopVY k, y[k], twoLoopVY ⟨(k.val + 1) % y.length, Nat.mod_lt _ hy⟩)

private def twoLoopArena {x y : List C} (hx : 0 < x.length) (hy : 0 < y.length) :
    Arena (twoLoopVertex x y) C where
  owner _ := .adam
  edges := Set.range (twoLoopEdgeX hx) ∪ Set.range (twoLoopEdgeY hy)

private lemma twoLoopArena_isSinkFree {x y : List C} (hx : 0 < x.length) (hy : 0 < y.length) :
    (twoLoopArena hx hy).IsSinkFree := by
  rintro (u | m | m)
  · exact ⟨twoLoopEdgeX hx ⟨0, hx⟩, Or.inl ⟨⟨0, hx⟩, rfl⟩, twoLoopVX_zero hx⟩
  · exact ⟨twoLoopEdgeX hx ⟨m.val + 1, by omega⟩, Or.inl ⟨_, rfl⟩, rfl⟩
  · exact ⟨twoLoopEdgeY hy ⟨m.val + 1, by omega⟩, Or.inr ⟨_, rfl⟩, rfl⟩

private lemma twoLoopArena_out_inl {x y : List C} (hx : 0 < x.length) (hy : 0 < y.length)
    {e : Edge (twoLoopVertex x y) C} (he : e ∈ (twoLoopArena hx hy).edges)
    (hsrc : e.source = Sum.inl ()) :
    e = twoLoopEdgeX hx ⟨0, hx⟩ ∨ e = twoLoopEdgeY hy ⟨0, hy⟩ := by
  rcases he with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk0 : k.val = 0 := twoLoopVX_eq_inl_iff.mp hsrc
    exact Or.inl (congrArg (twoLoopEdgeX hx) (Fin.ext hk0))
  · have hk0 : k.val = 0 := twoLoopVY_eq_inl_iff.mp hsrc
    exact Or.inr (congrArg (twoLoopEdgeY hy) (Fin.ext hk0))

private lemma twoLoopArena_out_x {x y : List C} (hx : 0 < x.length) (hy : 0 < y.length)
    {k : Fin x.length} (hk : k.val ≠ 0) {e : Edge (twoLoopVertex x y) C}
    (he : e ∈ (twoLoopArena hx hy).edges) (hsrc : e.source = twoLoopVX k) :
    e = twoLoopEdgeX hx k := by
  rcases he with ⟨k', rfl⟩ | ⟨j, rfl⟩
  · exact congrArg (twoLoopEdgeX hx) (twoLoopVX_injective hsrc)
  · exfalso
    by_cases hj : j.val = 0
    · have h1 : (twoLoopVX k : twoLoopVertex x y) = Sum.inl () := by
        rw [← hsrc]; exact twoLoopVY_eq_inl_iff.mpr hj
      exact hk (twoLoopVX_eq_inl_iff.mp h1)
    · exact twoLoopVX_ne_twoLoopVY hj hsrc.symm

private lemma twoLoopArena_out_y {x y : List C} (hx : 0 < x.length) (hy : 0 < y.length)
    {j : Fin y.length} (hj : j.val ≠ 0) {e : Edge (twoLoopVertex x y) C}
    (he : e ∈ (twoLoopArena hx hy).edges) (hsrc : e.source = twoLoopVY j) :
    e = twoLoopEdgeY hy j := by
  rcases he with ⟨k, rfl⟩ | ⟨j', rfl⟩
  · exfalso
    by_cases hk : k.val = 0
    · have h1 : (twoLoopVY j : twoLoopVertex x y) = Sum.inl () := by
        rw [← hsrc]; exact twoLoopVX_eq_inl_iff.mpr hk
      exact hj (twoLoopVY_eq_inl_iff.mp h1)
    · exact twoLoopVX_ne_twoLoopVY hj hsrc
  · exact congrArg (twoLoopEdgeY hy) (twoLoopVY_injective hsrc)

private lemma isClosedUnderConcat_periods_of_biPositional
    {W : Set (ℕ → C)} (hBiPos : BiPositional W) :
    IsClosedUnderConcat (periods W) := by
  rintro x y ⟨hx, hperx⟩ ⟨hy, hpery⟩
  have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
  have hypos : 0 < y.length := List.length_pos_of_ne_nil hy
  have hxy : x ++ y ≠ [] := List.append_ne_nil_of_left_ne_nil hx y
  refine ⟨hxy, ?_⟩
  let A := twoLoopArena hxpos hypos
  have hSink : A.IsSinkFree := twoLoopArena_isSinkFree hxpos hypos
  let v₀ : twoLoopVertex x y := Sum.inl ()
  have hNoPos : ∀ τ : PositionalStrategy (twoLoopVertex x y) C,
      ¬ A.IsWinningPositionalStrategyFrom .adam W τ v₀ := by
    intro τ hτ
    obtain ⟨hτ_leg, hτ_win⟩ := (A.isWinningPositionalStrategyFrom_adam_iff W τ v₀).mp hτ
    have hv₀_edge := twoLoopArena_out_inl hxpos hypos (hτ_leg v₀ rfl).1 (hτ_leg v₀ rfl).2
    rcases hv₀_edge with hτX | hτY
    · let pX : ℕ → Edge (twoLoopVertex x y) C :=
        fun n ↦ twoLoopEdgeX hxpos ⟨n % x.length, Nat.mod_lt n hxpos⟩
      have hpX_play : A.IsPlayFrom v₀ pX := by
        refine ⟨twoLoopVX_zero hxpos, fun n ↦ ⟨Or.inl ⟨_, rfl⟩, ?_⟩⟩
        dsimp only [pX, twoLoopEdgeX]; simp only [Edge.source_mk, Edge.target_mk]
        congr 1; apply Fin.ext; simp [Nat.add_mod]
      have hpX_fol : A.FollowsPositionalStrategy .adam τ pX := by
        intro n _
        let k : Fin x.length := ⟨n % x.length, Nat.mod_lt n hxpos⟩
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, hxpos⟩ := Fin.ext hk0
          have hsrc : (pX n).source = v₀ := by
            change twoLoopVX k = v₀; rw [hk_eq]; exact twoLoopVX_zero hxpos
          rw [hsrc, hτX]; exact congrArg (twoLoopEdgeX hxpos) hk_eq
        · have hleg := hτ_leg (pX n).source rfl
          exact (twoLoopArena_out_x hxpos hypos hk0 hleg.1 hleg.2).symm
      have hpX_col : playColors pX = periodicWord x hx := funext fun _ ↦ rfl
      exact hτ_win pX hpX_play hpX_fol (hpX_col ▸ hperx)
    · let pY : ℕ → Edge (twoLoopVertex x y) C :=
        fun n ↦ twoLoopEdgeY hypos ⟨n % y.length, Nat.mod_lt n hypos⟩
      have hpY_play : A.IsPlayFrom v₀ pY := by
        refine ⟨twoLoopVY_zero hypos, fun n ↦ ⟨Or.inr ⟨_, rfl⟩, ?_⟩⟩
        dsimp only [pY, twoLoopEdgeY]; simp only [Edge.source_mk, Edge.target_mk]
        congr 1; apply Fin.ext; simp [Nat.add_mod]
      have hpY_fol : A.FollowsPositionalStrategy .adam τ pY := by
        intro n _
        let j : Fin y.length := ⟨n % y.length, Nat.mod_lt n hypos⟩
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, hypos⟩ := Fin.ext hj0
          have hsrc : (pY n).source = v₀ := by
            change twoLoopVY j = v₀; rw [hj_eq]; exact twoLoopVY_zero hypos
          rw [hsrc, hτY]; exact congrArg (twoLoopEdgeY hypos) hj_eq
        · have hleg := hτ_leg (pY n).source rfl
          exact (twoLoopArena_out_y hxpos hypos hj0 hleg.1 hleg.2).symm
      have hpY_col : playColors pY = periodicWord y hy := funext fun _ ↦ rfl
      exact hτ_win pY hpY_play hpY_fol (hpY_col ▸ hpery)
  obtain ⟨τ, _, hτ_imp⟩ := hBiPos.2.of_finite (A := A.swapPlayers) hSink
  have hNotPosSwap : ¬ A.swapPlayers.IsWinningPositionalStrategyFrom .eve Wᶜ τ v₀ := by
    rw [A.isWinningPositionalStrategyFrom_swapPlayers_eve_iff]; exact hNoPos τ
  obtain ⟨σ, _, hσ_win⟩ := hτ_imp v₀ hNotPosSwap
  let L : ℕ := x.length + y.length
  have hLpos : 0 < L := by omega
  let pXY : ℕ → Edge (twoLoopVertex x y) C := fun n ↦
    if hr : n % L < x.length then twoLoopEdgeX hxpos ⟨n % L, hr⟩
    else twoLoopEdgeY hypos ⟨n % L - x.length, by have := Nat.mod_lt n hLpos; omega⟩
  have hpXY_play : A.IsPlayFrom v₀ pXY := by
    refine ⟨?_, fun n ↦ ⟨?_, ?_⟩⟩
    · dsimp only [pXY]
      split_ifs with hr
      · exact twoLoopVX_zero hxpos
      · exfalso; apply hr; simp [Nat.zero_mod, hxpos]
    · dsimp only [pXY]
      split_ifs with hr
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · dsimp only [pXY]
      have hmod_succ : (n + 1) % L = (n % L + 1) % L := by simp [Nat.add_mod]
      have hmod_lt : n % L < L := Nat.mod_lt n hLpos
      split_ifs with hsucc hr hr
      · dsimp only [twoLoopEdgeX]; simp only [Edge.source_mk, Edge.target_mk]
        congr 1; apply Fin.ext
        have hr1 : n % L + 1 < x.length := by
          by_contra hge
          have h1 : n % L + 1 < L := by omega
          rw [hmod_succ, Nat.mod_eq_of_lt h1] at hsucc
          omega
        simp only [Nat.mod_eq_of_lt hr1]
        rw [hmod_succ, Nat.mod_eq_of_lt (by omega)]
      · dsimp only [twoLoopEdgeX, twoLoopEdgeY]; simp only [Edge.source_mk, Edge.target_mk]
        have hr1 : n % L + 1 = L := by
          by_contra hne
          have h1 : n % L + 1 < L := by omega
          rw [hmod_succ, Nat.mod_eq_of_lt h1] at hsucc
          omega
        have hsucc_eq : (n + 1) % L = 0 := by rw [hmod_succ, hr1, Nat.mod_self]
        have h1 : (n % L - x.length + 1) % y.length = 0 := by
          have : n % L - x.length + 1 = y.length := by omega
          rw [this, Nat.mod_self]
        have hfin1 : (⟨(n + 1) % L, hsucc⟩ : Fin x.length) = ⟨0, hxpos⟩ := Fin.ext hsucc_eq
        have hfin2 : (⟨(n % L - x.length + 1) % y.length, Nat.mod_lt _ hypos⟩ : Fin y.length) =
            ⟨0, hypos⟩ := Fin.ext h1
        rw [hfin1, hfin2, twoLoopVX_zero hxpos, twoLoopVY_zero hypos]
      · dsimp only [twoLoopEdgeX, twoLoopEdgeY]; simp only [Edge.source_mk, Edge.target_mk]
        have hr1 : n % L + 1 = x.length := by
          by_contra hne
          have h1 : n % L + 1 < x.length := by omega
          apply hsucc; rw [hmod_succ, Nat.mod_eq_of_lt (by omega)]; exact h1
        have hsucc_eq : (n + 1) % L = x.length := by
          rw [hmod_succ, hr1, Nat.mod_eq_of_lt (by omega)]
        have h1 : (n % L + 1) % x.length = 0 := by rw [hr1, Nat.mod_self]
        have h2 : (n + 1) % L - x.length = 0 := by omega
        have hfin1 : (⟨(n % L + 1) % x.length, Nat.mod_lt _ hxpos⟩ : Fin x.length) =
            ⟨0, hxpos⟩ := Fin.ext h1
        have hfin2 : (⟨(n + 1) % L - x.length, by
            have := Nat.mod_lt (n + 1) hLpos; omega⟩ : Fin y.length) = ⟨0, hypos⟩ := Fin.ext h2
        rw [hfin1, hfin2, twoLoopVX_zero hxpos, twoLoopVY_zero hypos]
      · dsimp only [twoLoopEdgeY]; simp only [Edge.source_mk, Edge.target_mk]
        congr 1; apply Fin.ext
        have hr1 : n % L + 1 < L := by
          by_contra hge
          have h1 : n % L + 1 = L := by omega
          apply hsucc; rw [hmod_succ, h1, Nat.mod_self]; exact hxpos
        have hsub_lt : n % L - x.length + 1 < y.length := by omega
        simp only [Nat.mod_eq_of_lt hsub_lt, hmod_succ, Nat.mod_eq_of_lt hr1]
        omega
  have hpXY_fol : A.swapPlayers.FollowsStrategy .adam σ pXY := fun n hown ↦ by
    rw [Arena.swapPlayers_owner] at hown
    cases hown
  have hpXY_not_compl : playColors pXY ∉ Wᶜ := hσ_win pXY hpXY_play hpXY_fol
  have hpXY_col : playColors pXY = periodicWord (x ++ y) hxy := by
    funext n
    have hlen : (x ++ y).length = L := List.length_append
    simp only [playColors_apply, periodicWord_def, pXY]
    split_ifs with hr
    · simp only [twoLoopEdgeX, Edge.color_mk]
      have hidx : n % (x ++ y).length = n % L := by simp [hlen]
      simp only [hidx]
      exact (List.getElem_append_left hr).symm
    · simp only [twoLoopEdgeY, Edge.color_mk]
      have hidx : n % (x ++ y).length = n % L := by simp [hlen]
      simp only [hidx]
      exact (List.getElem_append_right (Nat.not_lt.mp hr)).symm
  rw [hpXY_col] at hpXY_not_compl
  exact Classical.not_not.mp hpXY_not_compl

private lemma periods_compl (W : Set (ℕ → C)) :
    periods Wᶜ = {x : List C | x ≠ []} \ periods W := by
  ext x
  simp only [mem_periods_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun ⟨_, hmem⟩ ↦ hnot hmem⟩,
    fun ⟨hx, hnot⟩ ↦ ⟨hx, fun hmem ↦ hnot ⟨hx, hmem⟩⟩⟩

/-- Characterization of period sets of prefix-independent bi-positional winning conditions:
`P ⊆ C^+` equals `periods W` for some prefix-independent bi-positional `W ⊆ C^ω` iff both `P`
and `C^+ \ P` are closed under concatenation and cyclic shifts. -/
theorem periods_characterization [Finite C] (P : Set (List C)) :
    (∃ W : Set (ℕ → C), PrefixIndependent W ∧ BiPositional W ∧ periods W = P) ↔
      (P ⊆ {x : List C | x ≠ []} ∧ IsClosedUnderConcat P ∧ IsClosedUnderCyclicShift P ∧
        IsClosedUnderConcat ({x : List C | x ≠ []} \ P)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hPI, hBiPos, rfl⟩
    refine ⟨fun _ hx ↦ ne_nil_of_mem_periods hx,
      isClosedUnderConcat_periods_of_biPositional hBiPos,
      ?_,
      periods_compl W ▸ isClosedUnderConcat_periods_of_biPositional hBiPos.compl⟩
    rintro x y ⟨hx, hperx⟩ hxy
    have hy : y ≠ [] := hxy.ne_nil hx
    obtain ⟨u, v, rfl, rfl⟩ := hxy
    refine ⟨hy, (hPI u (periodicWord (v ++ u) hy)).mpr ?_⟩
    rwa [prependWord_periodicWord_cyclicShift hx hy]
  · rintro ⟨hSub, hCatP, hShiftP, hCatCompl⟩
    have hNe : ∀ x ∈ P, x ≠ [] := fun x hx ↦ hSub hx
    have hShiftCompl : IsClosedUnderCyclicShift ({x : List C | x ≠ []} \ P) := by
      rintro x y ⟨hx, hxnotP⟩ hxy
      exact ⟨hxy.ne_nil hx, fun hyP ↦ hxnotP (hShiftP y x hyP hxy.symm)⟩
    refine ⟨wordLanguage P, wordLanguage_prefixIndependent P, ?_,
      periods_wordLanguage hNe hCatP hShiftP hCatCompl⟩
    exact (wordLanguage_fairlyMixing hNe hCatP hShiftP hCatCompl hShiftCompl).biPositional

end PeriodCharacterization

/-! ### 2. Periods of Energy Conditions and Conjecture Equivalence -/

section ConjectureEquivalence

/-- The period set of an energy condition `EnergyCondition val` over a totally ordered group
consists of all nonempty finite words of strictly negative valuation. -/
theorem periods_energyCondition {C G : Type*} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] (val : C → G) :
    periods (EnergyCondition val) = {x : List C | x ≠ [] ∧ wordVal val x < 0} := by
  rw [energyCondition_eq_wordLanguage val]
  have hshift_iff : ∀ u v : List C, wordVal val (u ++ v) < 0 ↔ wordVal val (v ++ u) < 0 := by
    suffices h : ∀ u v : List C, wordVal val (u ++ v) < 0 → wordVal val (v ++ u) < 0 from
      fun u v ↦ ⟨h u v, h v u⟩
    intro u v huv; rw [wordVal_append] at huv ⊢
    simpa [add_assoc] using
      add_lt_add_right (add_lt_add_left huv (wordVal val u)) (-(wordVal val u))
  have hcomm_ne : ∀ u v : List C, u ++ v ≠ [] → v ++ u ≠ [] := fun u v h ↦ by
    simp only [ne_eq, List.append_eq_nil_iff, not_and] at h ⊢; exact fun hv hu ↦ h hu hv
  refine periods_wordLanguage (fun _ hy ↦ hy.1)
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ ⟨List.append_ne_nil_of_left_ne_nil hx1 y, by
      rw [wordVal_append]; simpa using add_lt_add hx2 hy2⟩)
    (fun x y ⟨hx1, hx2⟩ ⟨u, v, hu, hv⟩ ↦ by
      subst hu hv; exact ⟨hcomm_ne u v hx1, (hshift_iff u v).mp hx2⟩)
    (fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ ?_)
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt] at hx2 hy2 ⊢
  refine ⟨List.append_ne_nil_of_left_ne_nil hx1 y, fun _ ↦ ?_⟩
  rw [wordVal_append]; exact add_nonneg (hx2 hx1) (hy2 hy1)

/-- Kozachinskiy's periodic coincidence conjecture: every bi-positional prefix-independent winning
condition over a finite nonempty color set agrees on periodic words with an energy condition over
some totally ordered group. -/
def KozachinskiyPeriodicConjecture : Prop :=
  ∀ (C : Type) [Finite C] [Nonempty C] (W : Set (ℕ → C)),
    PrefixIndependent W → BiPositional W →
      ∃ (G : Type) (_ : AddGroup G) (_ : LinearOrder G) (_ : AddLeftMono G) (_ : AddRightMono G)
        (val : C → G), periods W = periods (EnergyCondition val)

/-- Definitional unfolding of `KozachinskiyPeriodicConjecture`. -/
lemma kozachinskiyPeriodicConjecture_def :
    KozachinskiyPeriodicConjecture =
      (∀ (C : Type) [Finite C] [Nonempty C] (W : Set (ℕ → C)),
        PrefixIndependent W → BiPositional W →
          ∃ (G : Type) (_ : AddGroup G) (_ : LinearOrder G) (_ : AddLeftMono G) (_ : AddRightMono G)
            (val : C → G), periods W = periods (EnergyCondition val)) := rfl

/-- Period-set formulation of Kozachinskiy's conjecture: every `P ⊆ C^+` such that `P` and
`C^+ \ P` are closed under concatenation and cyclic shifts is realized as `{x ∈ C^+ | val(x) < 0}`
for some valuation `val : C → G` into a totally ordered group. -/
def KozachinskiyPeriodSetConjecture : Prop :=
  ∀ (C : Type) [Finite C] [Nonempty C] (P : Set (List C)),
    P ⊆ {x : List C | x ≠ []} → IsClosedUnderConcat P → IsClosedUnderCyclicShift P →
      IsClosedUnderConcat ({x : List C | x ≠ []} \ P) →
      ∃ (G : Type) (_ : AddGroup G) (_ : LinearOrder G) (_ : AddLeftMono G) (_ : AddRightMono G)
        (val : C → G), P = {x : List C | x ≠ [] ∧ wordVal val x < 0}

/-- Definitional unfolding of `KozachinskiyPeriodSetConjecture`. -/
lemma kozachinskiyPeriodSetConjecture_def :
    KozachinskiyPeriodSetConjecture =
      (∀ (C : Type) [Finite C] [Nonempty C] (P : Set (List C)),
        P ⊆ {x : List C | x ≠ []} → IsClosedUnderConcat P → IsClosedUnderCyclicShift P →
          IsClosedUnderConcat ({x : List C | x ≠ []} \ P) →
          ∃ (G : Type) (_ : AddGroup G) (_ : LinearOrder G) (_ : AddLeftMono G) (_ : AddRightMono G)
            (val : C → G), P = {x : List C | x ≠ [] ∧ wordVal val x < 0}) := rfl

/-- Equivalence between Kozachinskiy's periodic coincidence conjecture and its period-set
formulation. -/
theorem kozachinskiyPeriodicConjecture_iff_periodSetConjecture :
    KozachinskiyPeriodicConjecture ↔ KozachinskiyPeriodSetConjecture := by
  refine ⟨fun hPer C _ _ P hSub hCatP hShiftP hCatCompl ↦ ?_,
    fun hSet C _ _ W hPI hBiPos ↦ ?_⟩
  · obtain ⟨W, hPI, hBiPos, hPW⟩ :=
      (periods_characterization P).mpr ⟨hSub, hCatP, hShiftP, hCatCompl⟩
    obtain ⟨G, hGrp, hLO, hLM, hRM, val, hEq⟩ := hPer C W hPI hBiPos
    exact ⟨G, hGrp, hLO, hLM, hRM, val, hPW.symm.trans (hEq.trans (periods_energyCondition val))⟩
  · obtain ⟨hSub, hCatP, hShiftP, hCatCompl⟩ :=
      (periods_characterization (periods W)).mp ⟨W, hPI, hBiPos, rfl⟩
    obtain ⟨G, hGrp, hLO, hLM, hRM, val, hEq⟩ := hSet C (periods W) hSub hCatP hShiftP hCatCompl
    exact ⟨G, hGrp, hLO, hLM, hRM, val, hEq.trans (periods_energyCondition val).symm⟩

/-- Strict-positivity refinement on `C^+ \ P`: replacing `G` with the lexicographic product
`G ×ₗ ℤ` and `val c` with `(val c, 1)` preserves negativity on `C^+` while making all
non-negative nonempty words strictly positive. -/
theorem exists_strictPos_compl_valuation {C G : Type*} [AddGroup G] [LinearOrder G]
    (val : C → G) :
    ∃ (val' : C → G ×ₗ ℤ),
      (∀ x : List C, x ≠ [] → (wordVal val x < 0 ↔ wordVal val' x < 0)) ∧
      (∀ x : List C, x ≠ [] → ¬ (wordVal val x < 0) → 0 < wordVal val' x) := by
  let val' : C → G ×ₗ ℤ := fun c ↦ toLex (val c, (1 : ℤ))
  have hval' : ∀ x : List C, wordVal val' x = toLex (wordVal val x, (x.length : ℤ)) := by
    intro x; induction x with
    | nil => rfl
    | cons c xs ih =>
      rw [wordVal_cons, wordVal_cons, ih]
      change toLex (val c + wordVal val xs, (1 : ℤ) + xs.length) = _
      congr 2; simp [add_comm]
  refine ⟨val', fun x hx ↦ ?_, fun x hx hnonneg ↦ ?_⟩
  · have hlen_pos : (0 : ℤ) < x.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hx)
    rw [hval' x]
    change wordVal val x < 0 ↔ toLex (wordVal val x, (x.length : ℤ)) < toLex ((0 : G), (0 : ℤ))
    rw [Prod.Lex.lt_iff]
    simp only [ofLex_toLex]
    refine ⟨fun hlt ↦ Or.inl hlt, ?_⟩
    rintro (hlt | ⟨_, hlen_lt⟩)
    · exact hlt
    · exfalso; omega
  · have hlen_pos : (0 : ℤ) < x.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hx)
    rw [hval' x]
    change toLex ((0 : G), (0 : ℤ)) < toLex (wordVal val x, (x.length : ℤ))
    rw [Prod.Lex.lt_iff]
    simp only [ofLex_toLex]
    rcases lt_or_eq_of_le (le_of_not_gt hnonneg) with hpos | heq
    · exact Or.inl hpos
    · exact Or.inr ⟨heq, hlen_pos⟩

end ConjectureEquivalence

/-! ### 3. Reduction to Invariant Subsemigroups of Free Groups -/

section FreeGroupReduction

/-- A subset `S` of a group `G` is an **invariant subsemigroup** if it is closed under group
multiplication and under conjugation by arbitrary elements of `G`. -/
def IsInvariantSubsemigroup {G : Type*} [Group G] (S : Set G) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S)

/-- Definitional unfolding of `IsInvariantSubsemigroup`. -/
lemma isInvariantSubsemigroup_def {G : Type*} [Group G] (S : Set G) :
    IsInvariantSubsemigroup S =
      ((∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S)) := rfl

/-- Characterization of `IsInvariantSubsemigroup`. -/
@[simp, grind =] lemma isInvariantSubsemigroup_iff {G : Type*} [Group G] (S : Set G) :
    IsInvariantSubsemigroup S ↔
      (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S) := Iff.rfl

/-- An invariant subsemigroup is closed under multiplication. -/
lemma IsInvariantSubsemigroup.mul_mem {G : Type*} [Group G] {S : Set G}
    (hS : IsInvariantSubsemigroup S) {x y : G} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  hS.1 x hx y hy

/-- An invariant subsemigroup is closed under conjugation `g * x * g⁻¹`. -/
lemma IsInvariantSubsemigroup.conj_mem {G : Type*} [Group G] {S : Set G}
    (hS : IsInvariantSubsemigroup S) (g : G) {x : G} (hx : x ∈ S) : g * x * g⁻¹ ∈ S :=
  hS.2 g x hx

/-- Any subset `S` satisfying `∀ g, g ∈ S ∨ g⁻¹ ∈ S` contains the identity element `1`. -/
lemma IsInvariantSubsemigroup.one_mem_of_total {G : Type*} [Group G] {S : Set G}
    (hTot : ∀ g : G, g ∈ S ∨ g⁻¹ ∈ S) : (1 : G) ∈ S := by
  rcases hTot 1 with h1 | h1
  · exact h1
  · simpa using h1

/-- Embeds a finite word `x : List C` as a positive word in the free group `FreeGroup C`. -/
def freeGroupWord {C : Type*} (x : List C) : FreeGroup C :=
  FreeGroup.mk (x.map fun c ↦ (c, true))

/-- Definitional unfolding of `freeGroupWord`. -/
lemma freeGroupWord_def {C : Type*} (x : List C) :
    freeGroupWord x = FreeGroup.mk (x.map fun c ↦ (c, true)) := rfl

/-- Embedding of the empty word in `FreeGroup C` is `1`. -/
@[simp, grind =] lemma freeGroupWord_nil {C : Type*} :
    freeGroupWord ([] : List C) = 1 := rfl

/-- Embedding of `c :: x` in `FreeGroup C` factors as `FreeGroup.of c * freeGroupWord x`. -/
@[simp, grind =] lemma freeGroupWord_cons {C : Type*} (c : C) (x : List C) :
    freeGroupWord (c :: x) = FreeGroup.of c * freeGroupWord x := rfl

/-- Embedding `freeGroupWord : List C → FreeGroup C` sends concatenation to multiplication. -/
@[simp, grind =] lemma freeGroupWord_append {C : Type*} (x y : List C) :
    freeGroupWord (x ++ y) = freeGroupWord x * freeGroupWord y := by
  simp [freeGroupWord, FreeGroup.mul_mk]

/-- Free-group formulation of Kozachinskiy's conjecture: for every `P ⊆ C^+` such that `P` and
`C^+ \ P` are closed under concatenation and cyclic shifts, there exists an invariant subsemigroup
`S` of `FreeGroup C` containing `C^+ \ P`, disjoint from `P`, and satisfying `g ∈ S ∨ g⁻¹ ∈ S`
for all `g : FreeGroup C`. -/
def KozachinskiyFreeGroupConjecture : Prop :=
  ∀ (C : Type) [Finite C] [Nonempty C] (P : Set (List C)),
    P ⊆ {x : List C | x ≠ []} → IsClosedUnderConcat P → IsClosedUnderCyclicShift P →
      IsClosedUnderConcat ({x : List C | x ≠ []} \ P) →
      ∃ S : Set (FreeGroup C), IsInvariantSubsemigroup S ∧
        (∀ x : List C, x ≠ [] → x ∉ P → freeGroupWord x ∈ S) ∧
        (∀ x ∈ P, freeGroupWord x ∉ S) ∧
        (∀ g : FreeGroup C, g ∈ S ∨ g⁻¹ ∈ S)

/-- Definitional unfolding of `KozachinskiyFreeGroupConjecture`. -/
lemma kozachinskiyFreeGroupConjecture_def :
    KozachinskiyFreeGroupConjecture =
      (∀ (C : Type) [Finite C] [Nonempty C] (P : Set (List C)),
        P ⊆ {x : List C | x ≠ []} → IsClosedUnderConcat P → IsClosedUnderCyclicShift P →
          IsClosedUnderConcat ({x : List C | x ≠ []} \ P) →
          ∃ S : Set (FreeGroup C), IsInvariantSubsemigroup S ∧
            (∀ x : List C, x ≠ [] → x ∉ P → freeGroupWord x ∈ S) ∧
            (∀ x ∈ P, freeGroupWord x ∉ S) ∧
            (∀ g : FreeGroup C, g ∈ S ∨ g⁻¹ ∈ S)) := rfl

/-- Equivalence between `KozachinskiyPeriodSetConjecture` and `KozachinskiyFreeGroupConjecture`. -/
theorem kozachinskiyPeriodSetConjecture_iff_freeGroupConjecture :
    KozachinskiyPeriodSetConjecture ↔ KozachinskiyFreeGroupConjecture := by
  refine ⟨fun hPeriodSet C _ _ P hSub hCatP hShiftP hCatCompl ↦ ?_,
    fun hFreeGrp C _ _ P hSub hCatP hShiftP hCatCompl ↦ ?_⟩
  · obtain ⟨G, hGrp, hLO, hLM, hRM, val, hP_eq⟩ :=
      hPeriodSet C P hSub hCatP hShiftP hCatCompl
    let φ : FreeGroup C →* Multiplicative G :=
      FreeGroup.lift fun c ↦ Multiplicative.ofAdd (val c)
    have hφ_of : ∀ c : C, φ (FreeGroup.of c) = Multiplicative.ofAdd (val c) := by
      intro c; simp [φ, FreeGroup.of]
    have hφ_word : ∀ x : List C, Multiplicative.toAdd (φ (freeGroupWord x)) = wordVal val x := by
      intro x; induction x with
      | nil => simp
      | cons c xs ih =>
        rw [freeGroupWord_cons, map_mul, toAdd_mul (α := G), hφ_of, toAdd_ofAdd, ih, wordVal_cons]
    let S : Set (FreeGroup C) := {g : FreeGroup C | (0 : G) ≤ Multiplicative.toAdd (φ g)}
    refine ⟨S, ⟨fun x hx y hy ↦ ?_, fun g x hx ↦ ?_⟩, fun x hx_ne hx_notP ↦ ?_,
      fun x hxP hmem ↦ ?_, fun g ↦ ?_⟩
    · change (0 : G) ≤ Multiplicative.toAdd (φ (x * y))
      rw [map_mul, toAdd_mul (α := G)]
      exact add_nonneg hx hy
    · change (0 : G) ≤ Multiplicative.toAdd (φ (g * x * g⁻¹))
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
      have h1 : Multiplicative.toAdd (φ g) + 0 ≤
          Multiplicative.toAdd (φ g) + Multiplicative.toAdd (φ x) :=
        add_le_add_right hx (Multiplicative.toAdd (φ g))
      have h2 := add_le_add_left h1 (-Multiplicative.toAdd (φ g))
      simpa [add_assoc] using h2
    · change (0 : G) ≤ Multiplicative.toAdd (φ (freeGroupWord x))
      rw [hφ_word x]
      rw [hP_eq] at hx_notP
      exact le_of_not_gt fun hlt ↦ hx_notP ⟨hx_ne, hlt⟩
    · have hmem' : (0 : G) ≤ wordVal val x := by
        rw [← hφ_word x]; exact hmem
      rw [hP_eq] at hxP
      exact not_lt_of_ge hmem' hxP.2
    · change (0 : G) ≤ Multiplicative.toAdd (φ g) ∨ (0 : G) ≤ Multiplicative.toAdd (φ g⁻¹)
      rw [map_inv, toAdd_inv (α := G), Left.nonneg_neg_iff]
      exact le_total 0 (Multiplicative.toAdd (φ g))
  · obtain ⟨S, hS, hComplS, hPS, hTot⟩ :=
      hFreeGrp C P hSub hCatP hShiftP hCatCompl
    have h1S : (1 : FreeGroup C) ∈ S := IsInvariantSubsemigroup.one_mem_of_total hTot
    let N : Subgroup (FreeGroup C) :=
      { carrier := {g : FreeGroup C | g ∈ S ∧ g⁻¹ ∈ S}
        one_mem' := ⟨h1S, by simpa using h1S⟩
        mul_mem' := fun {a b} ha hb ↦ ⟨hS.mul_mem ha.1 hb.1, by
          rw [mul_inv_rev]; exact hS.mul_mem hb.2 ha.2⟩
        inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
    have hN_normal : N.Normal :=
      ⟨fun n hn g ↦ ⟨hS.conj_mem g hn.1, by
        have hconj : (g * n * g⁻¹)⁻¹ = g * n⁻¹ * g⁻¹ := by group
        rw [hconj]; exact hS.conj_mem g hn.2⟩⟩
    let Q : Set (FreeGroup C) := {g : FreeGroup C | g ∈ S ∧ g⁻¹ ∉ S}
    have hQ_disj : ∀ r ∈ N, r ∉ Q := fun r hrN hrQ ↦ hrQ.2 hrN.2
    have hQ_mul : ∀ {u v : FreeGroup C}, u ∈ Q → v ∈ Q → u * v ∈ Q := fun {u v} hu hv ↦ by
      refine ⟨hS.mul_mem hu.1 hv.1, fun huv_inv ↦ hu.2 ?_⟩
      have hu_inv : u⁻¹ = v * (u * v)⁻¹ := by group
      rw [hu_inv]; exact hS.mul_mem hv.1 huv_inv
    have hQ_tot : ∀ u : FreeGroup C, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q := fun u huN ↦ by
      rcases hTot u with huS | huinvS
      · exact Or.inl ⟨huS, fun huinvS ↦ huN ⟨huS, huinvS⟩⟩
      · exact Or.inr ⟨huinvS, fun huinv2 ↦ huN ⟨by simpa using huinv2, huinvS⟩⟩
    have hQ_conj : ∀ (v : FreeGroup C) {u : FreeGroup C}, u ∈ Q → v * u * v⁻¹ ∈ Q :=
      fun v {u} hu ↦ by
        refine ⟨hS.conj_mem v hu.1, fun hconj_inv ↦ hu.2 ?_⟩
        have hu_inv : u⁻¹ = v⁻¹ * (v * u * v⁻¹)⁻¹ * (v⁻¹)⁻¹ := by group
        rw [hu_inv]; exact hS.conj_mem v⁻¹ hconj_inv
    let B : Group.BiPositiveCone (FreeGroup C ⧸ N) :=
      QuotientGroup.biPositiveConeOfPreimage Q hQ_disj hQ_mul hQ_tot hQ_conj
    let _ : LinearOrder (FreeGroup C ⧸ N) := B.toLeftPositiveCone.toLinearOrder
    let hMulL : MulLeftMono (FreeGroup C ⧸ N) := B.toLeftPositiveCone.mulLeftMono_toLinearOrder
    let hMulR : MulRightMono (FreeGroup C ⧸ N) := B.mulRightMono_toLinearOrder
    let G := Additive (FreeGroup C ⧸ N)
    let instAddLeftMonoG : AddLeftMono G := ⟨fun c _ _ hab ↦ hMulL.elim c hab⟩
    let instAddRightMonoG : AddRightMono G := ⟨fun c _ _ hab ↦ hMulR.elim c hab⟩
    let val : C → G := fun c ↦ Additive.ofMul (QuotientGroup.mk (FreeGroup.of c))
    have hval_word : ∀ x : List C,
        wordVal val x = Additive.ofMul (QuotientGroup.mk (freeGroupWord x)) := by
      intro x; induction x with
      | nil => rfl
      | cons c xs ih =>
        rw [wordVal_cons, ih, freeGroupWord_cons, QuotientGroup.mk_mul, ofMul_mul]
    have hlt_iff_notMem : ∀ x : List C, wordVal val x < (0 : G) ↔ freeGroupWord x ∉ S := by
      intro x
      rw [hval_word x]
      change (QuotientGroup.mk (freeGroupWord x) : FreeGroup C ⧸ N) < 1 ↔ freeGroupWord x ∉ S
      rw [← Left.one_lt_inv_iff, ← QuotientGroup.mk_inv,
        ← Group.LeftPositiveCone.mem_ofLinearOrder_iff,
        Group.LeftPositiveCone.ofLinearOrder_toLinearOrder,
        Group.BiPositiveCone.mem_toLeftPositiveCone_iff,
        QuotientGroup.mem_biPositiveConeOfPreimage_iff]
      refine ⟨?_, fun hnotS ↦ ?_⟩
      · rintro ⟨u, huQ, hu_eq⟩ hmemS
        have huN : u⁻¹ * (freeGroupWord x)⁻¹ ∈ N := QuotientGroup.eq.mp hu_eq
        have hu_inv : u⁻¹ = (u⁻¹ * (freeGroupWord x)⁻¹) * freeGroupWord x := by group
        exact huQ.2 (hu_inv ▸ hS.mul_mem huN.1 hmemS)
      · rcases hTot (freeGroupWord x) with hmemS | hinvS
        · exact False.elim (hnotS hmemS)
        · exact ⟨(freeGroupWord x)⁻¹, ⟨hinvS, by simpa using hnotS⟩, rfl⟩
    refine ⟨G, inferInstance, inferInstance, instAddLeftMonoG, instAddRightMonoG, val, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hxP ↦ ⟨hSub hxP, (hlt_iff_notMem x).mpr (hPS x hxP)⟩, fun ⟨hx_ne, hlt⟩ ↦ ?_⟩
    by_contra hx_notP
    exact (hlt_iff_notMem x).mp hlt (hComplS x hx_ne hx_notP)

end FreeGroupReduction

end Papers.arxiv_2205_04508
