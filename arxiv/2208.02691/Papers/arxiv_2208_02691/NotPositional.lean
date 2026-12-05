module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02691.RopeLadder

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Fact 1: The Rope Ladder Condition Is Not Half-Positional (`arXiv:2208.02691`, Section 3)

Defines the monotone functions `shiftUp` (`u`), `shiftFlip` (`v`), and `trapFun` (`f_0, f_1`)
(`main.tex:359-366`), constructs the two-vertex arena (`main.tex:415-441`), and proves Fact 1
(`main.tex:319-322`): `1 < chrMem ropeLadder` (and `1 < genMem ropeLadder`).

## Main definitions

- `shiftUp`, `shiftFlip`: incremental monotone maps `u, v : Ω →o Ω` (`main.tex:359`).
- `trapFun`: the monotone maps `f_0, f_1 : Ω →o Ω` (`main.tex:362-366`).
- `notPositionalArena`: the 2-vertex arena refuting positional optimality (`main.tex:415-441`).

## Main results

- `genMem_ropeLadder_gt_one`: `1 < genMem ropeLadder`.
- `chrMem_ropeLadder_gt_one`: Fact 1 (, `main.tex:319-322`),
  `1 < chrMem ropeLadder`.
-/

public section

namespace Papers.arxiv_2208_02691

/-! ### Monotone Building-Block Functions (`main.tex:359-366`) -/

/-- The map `u((n, a)) = (n + 1, a)` (`main.tex:359`). -/
def shiftUp : MonotoneMap where
  toFun x := ⟨x.layer + 1, x.side⟩
  monotone' := IsIncremental.monotone (isIncremental_iff.mpr fun _ ↦ rfl)

/-- The map `v((n, a)) = (n + 1, 1 - a)` (`main.tex:359`). -/
def shiftFlip : MonotoneMap where
  toFun x := ⟨x.layer + 1, !x.side⟩
  monotone' := IsIncremental.monotone (isIncremental_iff.mpr fun _ ↦ rfl)

/-- Underlying function of `f_b` (`main.tex:362-366`): fixes `(0, 0)`, `(0, 1)`, and `(1, b)`,
and increases the layer by `1` on all other points. -/
private def trapFunRaw (b : Bool) (x : Omega) : Omega :=
  if x.layer = 0 ∨ (x.layer = 1 ∧ x.side = b) then x else ⟨x.layer + 1, x.side⟩

private theorem trapFunRaw_monotone (b : Bool) : Monotone (trapFunRaw b) := by
  intro x y hxy
  rw [Omega.le_iff] at hxy
  rcases hxy with rfl | hlt
  · exact le_rfl
  · by_cases hx0 : x.layer = 0
    · have hfx : trapFunRaw b x = x := by simp [trapFunRaw, hx0]
      have hy_le : y.layer ≤ (trapFunRaw b y).layer := by
        unfold trapFunRaw
        split_ifs
        · exact le_rfl
        · exact Nat.le_succ _
      exact Omega.le_of_layer_lt (by rw [hfx]; omega)
    · by_cases hx1 : x.layer = 1
      · have hy2 : 2 ≤ y.layer := by omega
        have hfy : trapFunRaw b y = ⟨y.layer + 1, y.side⟩ := by
          unfold trapFunRaw
          have hnot : ¬ (y.layer = 0 ∨ y.layer = 1 ∧ y.side = b) := by omega
          simp [hnot]
        have hfx_le : (trapFunRaw b x).layer ≤ 2 := by
          unfold trapFunRaw
          split_ifs
          · omega
          · change x.layer + 1 ≤ 2; omega
        exact Omega.le_of_layer_lt (by rw [hfy]; dsimp only; omega)
      · have hxnot : ¬ (x.layer = 0 ∨ x.layer = 1 ∧ x.side = b) := by omega
        have hynot : ¬ (y.layer = 0 ∨ y.layer = 1 ∧ y.side = b) := by omega
        have hfx : trapFunRaw b x = ⟨x.layer + 1, x.side⟩ := by simp [trapFunRaw, hxnot]
        have hfy : trapFunRaw b y = ⟨y.layer + 1, y.side⟩ := by simp [trapFunRaw, hynot]
        exact Omega.le_of_layer_lt (by rw [hfx, hfy]; dsimp only; omega)

/-- The monotone map `f_b : Ω →o Ω` (`main.tex:362-366`), fixing `(0, 0)`, `(0, 1)`, `(1, b)`
and shifting all other points up by one layer. -/
def trapFun (b : Bool) : MonotoneMap where
  toFun := trapFunRaw b
  monotone' := trapFunRaw_monotone b

/-- Action of `shiftUp` (`u`). -/
theorem shiftUp_apply (x : Omega) : shiftUp x = ⟨x.layer + 1, x.side⟩ := by rfl

/-- Action of `shiftFlip` (`v`). -/
theorem shiftFlip_apply (x : Omega) : shiftFlip x = ⟨x.layer + 1, !x.side⟩ := by rfl

/-- `trapFun b` fixes `0̄`. -/
theorem trapFun_zero (b : Bool) : trapFun b Omega.zero = Omega.zero := by
  simp [trapFun, trapFunRaw]

/-- `trapFun b` fixes `(1, b)`. -/
theorem trapFun_layer_one_self (b : Bool) : trapFun b ⟨1, b⟩ = ⟨1, b⟩ := by
  simp [trapFun, trapFunRaw]

/-- `trapFun b` sends `(1, !b)` to `(2, !b)`. -/
theorem trapFun_layer_one_not (b : Bool) : trapFun b ⟨1, !b⟩ = ⟨2, !b⟩ := by
  cases b <;> simp [trapFun, trapFunRaw]

/-- On layer `≥ 2`, `trapFun b` increments the layer by `1`. -/
theorem trapFun_of_two_le (b : Bool) {x : Omega} (hx : 2 ≤ x.layer) :
    trapFun b x = ⟨x.layer + 1, x.side⟩ := by
  have hnot : ¬ (x.layer = 0 ∨ x.layer = 1 ∧ x.side = b) := by omega
  simp [trapFun, trapFunRaw, hnot]

/-- Applying any sequence of `trapFun` maps starting from a point of layer at least `2` increases
the layer by `1` at every step (`main.tex:684`). -/
theorem layer_foldl_trapFun_of_two_le {x : Omega} (hx : 2 ≤ x.layer) (bs : List Bool) :
    (bs.foldl (fun y b ↦ trapFun b y) x).layer = x.layer + bs.length := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [trapFun_of_two_le b hx]
    have hx' : 2 ≤ (⟨x.layer + 1, x.side⟩ : Omega).layer := by dsimp only; omega
    rw [ih hx']
    dsimp only
    omega

/-! ### Two-Vertex Counterexample Arena and Proof of Fact 1 (`main.tex:415-447`) -/

/-- The two-vertex arena witnessing `1 < chrMem ropeLadder` (`main.tex:415-441`):
vertex `false` is Antagonist's circle and vertex `true` is Protagonist's square. -/
def notPositionalArena : Arena MonotoneMap Bool where
  finiteV := inferInstance
  nonemptyV := ⟨false⟩
  protagonist := {true}
  edges :=
    { ArenaEdge.mk false shiftUp true,
      ArenaEdge.mk false shiftFlip true,
      ArenaEdge.mk true (trapFun false) true,
      ArenaEdge.mk true (trapFun true) true }
  finite_edges := by
    refine Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  total := by
    intro s
    cases s with
    | false => exact ⟨shiftUp, true, by simp⟩
    | true => exact ⟨trapFun false, true, by simp⟩

private def npEdgeU : notPositionalArena.Edge :=
  ⟨false, shiftUp, true, by simp [notPositionalArena]⟩
private def npEdgeV : notPositionalArena.Edge :=
  ⟨false, shiftFlip, true, by simp [notPositionalArena]⟩
private def npEdgeF0 : notPositionalArena.Edge :=
  ⟨true, trapFun false, true, by simp [notPositionalArena]⟩
private def npEdgeF1 : notPositionalArena.Edge :=
  ⟨true, trapFun true, true, by simp [notPositionalArena]⟩

private theorem np_edge_from_false (e : notPositionalArena.Edge) (hs : e.source = false) :
    e = npEdgeU ∨ e = npEdgeV := by
  rcases e with ⟨s, c, t, hmem⟩
  simp only at hs
  subst hs
  simp only [notPositionalArena, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · left; cases h; rfl
  · right; cases h; rfl
  · cases h
  · cases h

private theorem np_edge_from_true (e : notPositionalArena.Edge) (hs : e.source = true) :
    e = npEdgeF0 ∨ e = npEdgeF1 := by
  rcases e with ⟨s, c, t, hmem⟩
  simp only at hs
  subst hs
  simp only [notPositionalArena, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · cases h
  · cases h
  · left; cases h; rfl
  · right; cases h; rfl

/-- Protagonist has a winning strategy from the Antagonist node `false` in
`notPositionalArena` (`main.tex:444`). -/
theorem exists_winning_notPositionalArena :
    ∃ S : Strategy notPositionalArena, S.IsWinningFrom ropeLadder false := by
  let S : Strategy notPositionalArena :=
    { move := fun p _ ↦ if (antPos p.colors).side then npEdgeF1 else npEdgeF0
      source_move := fun p hp ↦ by
        have ht : p.target = true := hp
        rw [ht]
        split_ifs <;> rfl }
  refine ⟨S, ?_⟩
  rw [Strategy.isWinningFrom_iff]
  intro P hsrc hcons
  rw [Strategy.isConsistentInf_iff] at hcons
  rw [mem_ropeLadder_iff_layer_bdd]
  refine ⟨1, fun n ↦ ?_⟩
  rw [← InfPath.colors_take_eq_ωTake]
  cases n with
  | zero => simp
  | succ k =>
    have h0_src : (P.edges 0).source = false := (InfPath.source_eq P).symm.trans hsrc
    have h0_cases := np_edge_from_false (P.edges 0) h0_src
    have hstay : ∀ m, (P.take (m + 1)).target = true ∧
        antPos (P.take (m + 1)).colors = ⟨1, (antPos (P.take 1).colors).side⟩ := by
      intro m
      induction m with
      | zero =>
        rw [InfPath.take_succ, FinPath.target_snoc, FinPath.colors_snoc, antPos_snoc,
          InfPath.take_zero, FinPath.colors_nil, antPos_nil]
        rcases h0_cases with hU | hV
        · rw [hU]
          simp [npEdgeU, shiftUp_apply]
        · rw [hV]
          simp [npEdgeV, shiftFlip_apply]
      | succ j ih =>
        have hprot : (P.take (j + 1)).target ∈ notPositionalArena.protagonist := ih.1
        have hstep : P.edges (j + 1) = S.move (P.take (j + 1)) hprot := hcons (j + 1) hprot
        rw [InfPath.take_succ, FinPath.target_snoc, FinPath.colors_snoc, antPos_snoc, hstep]
        simp only [S, ih.2]
        cases hside : (antPos (P.take 1).colors).side with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, npEdgeF0]
          exact ⟨trivial, trapFun_layer_one_self false⟩
        | true =>
          simp only [↓reduceIte, npEdgeF1]
          exact ⟨trivial, trapFun_layer_one_self true⟩
    rw [(hstay k).2]

/-- No 1-state strategy (general or chromatic) is winning from `false` in
`notPositionalArena` (`main.tex:446`). -/
theorem not_exists_one_state_winning_notPositionalArena :
    ¬ ∃ S : Strategy notPositionalArena,
      S.HasGeneralMemory 1 ∧ S.IsWinningFrom ropeLadder false := by
  rintro ⟨S, hmem, hwin⟩
  rw [Strategy.hasGeneralMemory_iff] at hmem
  rcases hmem with ⟨M, hFin, 𝓜, hcard, hbuilt⟩
  rw [Strategy.isBuiltOn_iff] at hbuilt
  rw [Strategy.isWinningFrom_iff] at hwin
  have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hU_src : npEdgeU.source = (FinPath.nil (A := notPositionalArena) false).target :=
    (FinPath.target_nil (A := notPositionalArena) false).symm
  have hV_src : npEdgeV.source = (FinPath.nil (A := notPositionalArena) false).target :=
    (FinPath.target_nil (A := notPositionalArena) false).symm
  let pU : FinPath notPositionalArena :=
    (FinPath.nil (A := notPositionalArena) false).snoc npEdgeU hU_src
  let pV : FinPath notPositionalArena :=
    (FinPath.nil (A := notPositionalArena) false).snoc npEdgeV hV_src
  have hU_tgt : pU.target ∈ notPositionalArena.protagonist := by
    change ((FinPath.nil false).snoc npEdgeU hU_src).target ∈ notPositionalArena.protagonist
    rw [FinPath.target_snoc]
    rfl
  have hconst : ∀ (q : FinPath notPositionalArena) (hq : q.target ∈ notPositionalArena.protagonist),
      S.move q hq = S.move pU hU_tgt := fun q hq ↦
    hbuilt q pU hq hU_tgt (hq.trans hU_tgt.symm) (Subsingleton.elim _ _)
  have hchoice := np_edge_from_true (S.move pU hU_tgt)
    ((S.source_move pU hU_tgt).trans hU_tgt)
  have hconsU : S.IsConsistentFin pU :=
    (Strategy.isConsistentFin_snoc_iff S (FinPath.nil false) npEdgeU hU_src).mpr
      ⟨S.isConsistentFin_nil false, fun hp ↦ by simp [notPositionalArena] at hp⟩
  have hconsV : S.IsConsistentFin pV :=
    (Strategy.isConsistentFin_snoc_iff S (FinPath.nil false) npEdgeV hV_src).mpr
      ⟨S.isConsistentFin_nil false, fun hp ↦ by simp [notPositionalArena] at hp⟩
  have hpU_len : pU.length = 1 := by simp [pU]
  have hpV_len : pV.length = 1 := by simp [pV]
  have hpU_start : pU.start = false := by simp [pU]
  have hpV_start : pV.start = false := by simp [pV]
  rcases hchoice with hF0 | hF1
  · obtain ⟨P, hPtake, hPcons⟩ := S.exists_infPath_consistent_extending pV hconsV
    have hPsrc : P.source = false :=
      (InfPath.start_take P pV.length).symm.trans ((congrArg FinPath.start hPtake).trans hpV_start)
    have hPwin := hwin P hPsrc hPcons
    rw [Strategy.isConsistentInf_iff] at hPcons
    rw [mem_ropeLadder_iff_layer_bdd] at hPwin
    obtain ⟨N, hN⟩ := hPwin
    have h1 : P.take 1 = pV := by rwa [hpV_len] at hPtake
    have hstep_all : ∀ k : ℕ, P.edges (1 + k) = npEdgeF0 ∧ (P.take (1 + k)).target = true := by
      intro k
      induction k with
      | zero =>
        have ht : (P.take 1).target = true := by rw [h1]; simp [pV, npEdgeV]
        have he : P.edges 1 = npEdgeF0 := (hPcons 1 ht).trans ((hconst _ ht).trans hF0)
        exact ⟨he, ht⟩
      | succ k ih =>
        have ht : (P.take (1 + (k + 1))).target = true := by
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega, InfPath.take_succ, FinPath.target_snoc, ih.1]
          rfl
        have he : P.edges (1 + (k + 1)) = npEdgeF0 :=
          (hPcons (1 + (k + 1)) ht).trans ((hconst _ ht).trans hF0)
        exact ⟨he, ht⟩
    have hant : ∀ k : ℕ, antPos (P.take (2 + k)).colors = ⟨2 + k, true⟩ := by
      intro k
      induction k with
      | zero =>
        rw [show 2 + 0 = 1 + 1 by omega, InfPath.take_succ, FinPath.colors_snoc, antPos_snoc,
          h1, (hstep_all 0).1]
        simpa [pV, npEdgeV, npEdgeF0, shiftFlip_apply] using trapFun_layer_one_not false
      | succ k ih =>
        rw [show 2 + (k + 1) = (2 + k) + 1 by omega, InfPath.take_succ, FinPath.colors_snoc,
          antPos_snoc, ih, show 2 + k = 1 + (k + 1) by omega, (hstep_all (k + 1)).1]
        have hge : 2 ≤ (⟨1 + (k + 1), true⟩ : Omega).layer := by dsimp only; omega
        rw [show npEdgeF0.color = trapFun false from rfl, trapFun_of_two_le false hge]
    have hbound := hN (2 + N)
    rw [← InfPath.colors_take_eq_ωTake, hant N] at hbound
    dsimp only at hbound
    omega
  · obtain ⟨P, hPtake, hPcons⟩ := S.exists_infPath_consistent_extending pU hconsU
    have hPsrc : P.source = false :=
      (InfPath.start_take P pU.length).symm.trans ((congrArg FinPath.start hPtake).trans hpU_start)
    have hPwin := hwin P hPsrc hPcons
    rw [Strategy.isConsistentInf_iff] at hPcons
    rw [mem_ropeLadder_iff_layer_bdd] at hPwin
    obtain ⟨N, hN⟩ := hPwin
    have h1 : P.take 1 = pU := by rwa [hpU_len] at hPtake
    have hstep_all : ∀ k : ℕ, P.edges (1 + k) = npEdgeF1 ∧ (P.take (1 + k)).target = true := by
      intro k
      induction k with
      | zero =>
        have ht : (P.take 1).target = true := by rw [h1]; simp [pU, npEdgeU]
        have he : P.edges 1 = npEdgeF1 := (hPcons 1 ht).trans ((hconst _ ht).trans hF1)
        exact ⟨he, ht⟩
      | succ k ih =>
        have ht : (P.take (1 + (k + 1))).target = true := by
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega, InfPath.take_succ, FinPath.target_snoc, ih.1]
          rfl
        have he : P.edges (1 + (k + 1)) = npEdgeF1 :=
          (hPcons (1 + (k + 1)) ht).trans ((hconst _ ht).trans hF1)
        exact ⟨he, ht⟩
    have hant : ∀ k : ℕ, antPos (P.take (2 + k)).colors = ⟨2 + k, false⟩ := by
      intro k
      induction k with
      | zero =>
        rw [show 2 + 0 = 1 + 1 by omega, InfPath.take_succ, FinPath.colors_snoc, antPos_snoc,
          h1, (hstep_all 0).1]
        simpa [pU, npEdgeU, npEdgeF1, shiftUp_apply] using trapFun_layer_one_not true
      | succ k ih =>
        rw [show 2 + (k + 1) = (2 + k) + 1 by omega, InfPath.take_succ, FinPath.colors_snoc,
          antPos_snoc, ih, show 2 + k = 1 + (k + 1) by omega, (hstep_all (k + 1)).1]
        have hge : 2 ≤ (⟨1 + (k + 1), false⟩ : Omega).layer := by dsimp only; omega
        rw [show npEdgeF1.color = trapFun true from rfl, trapFun_of_two_le true hge]
    have hbound := hN (2 + N)
    rw [← InfPath.colors_take_eq_ωTake, hant N] at hbound
    dsimp only at hbound
    omega

/-- `1 < GenMem(RL)`: no 1-state general memory strategy is optimal for `RL`. -/
theorem genMem_ropeLadder_gt_one : (1 : ℕ∞) < genMem ropeLadder := by
  refine lt_genMem_of_not_bound fun n hn hbound ↦ ?_
  rw [hasGeneralMemoryBound_iff] at hbound
  have hn1 : n = 1 := Nat.le_antisymm hn hbound.1
  subst hn1
  obtain ⟨S, hmem, hopt⟩ := hbound.2 Bool notPositionalArena
  rw [Strategy.isOptimal_iff] at hopt
  exact not_exists_one_state_winning_notPositionalArena
    ⟨S, hmem, hopt false exists_winning_notPositionalArena⟩

/-- Fact 1 (, `main.tex:319-322`): `1 < ChrMem(RL)`. -/
theorem chrMem_ropeLadder_gt_one : (1 : ℕ∞) < chrMem ropeLadder :=
  lt_of_lt_of_le genMem_ropeLadder_gt_one (genMem_le_chrMem ropeLadder)

end Papers.arxiv_2208_02691
