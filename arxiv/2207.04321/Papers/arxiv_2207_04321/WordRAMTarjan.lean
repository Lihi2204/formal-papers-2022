module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2207_04321.WordRAMTarjanDFS

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Articulation-Point Detection on the Word-RAM

This module combines `tarjanDFSProg` with a read-only `O(n)` post-DFS scan over the computed
`(disc, low, par)` arrays to detect a cut vertex of a connected undirected graph `U` (or certify
`IsBiconnected U`) in `O(n + evCount)` time.

## Main definitions

- `tarjanCutProg`: `O(n + evCount)` articulation-point test returning `cut < c.n` (a cut vertex)
  or `c.n` (certifying `IsBiconnected U`).

## Main results

- `tarjanCutProg_realizes`, `memoryCost_tarjanCutProg_le`, `validHistory_tarjanCutProg`,
  `preservesAt_tarjanCutProg`, `tarjanCutProg_spec`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

section TarjanCut

/-- One read-only post-DFS scan step testing non-root cut vertices `disc[par[v]] ≤ low[v]`. -/
private def tarjanCheckStep (d : Algo1Ctx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (v, cutFound)) := d
  let _ ← Memory.read 0
  if v < c.n then
    if 0 < v ∧ cutFound = c.n then
      let pv ← Memory.read (parAddr c v)
      if 0 < pv ∧ pv < c.n then
        let lv ← Memory.read (lowAddr c v)
        let dp ← Memory.read (discAddr c pv)
        if dp ≤ lv then pure (v + 1, pv) else pure (v + 1, cutFound)
      else pure (v + 1, cutFound)
    else pure (v + 1, cutFound)
  else pure (v, cutFound)

/-- `O(n + evCount)` iterative Tarjan articulation-point test on `(uOff, uAdj)`
(`d = (c, evCount)`). Returns `cut < c.n` witnessing a cut vertex of `U`, or `c.n` when `U` is
biconnected. -/
def tarjanCutProg (d : Algo1Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, evCount) := d
  let rch ← tarjanDFSProg (c, evCount)
  if 2 ≤ c.n then
    if 2 ≤ rch then pure 0
    else
      let chk ← iterate tarjanCheckStep c c.n (0, c.n)
      pure chk.2
  else pure c.n

private theorem tarjanCheckStep_realizes :
    Realizes .exact tarjanCheckStep (WordEncoding.encode (α := Algo1Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2.1 ≤ d.1.n) (fun _ _ => 0) := by
  unfold tarjanCheckStep
  realize
  all_goals
    rcases d with ⟨c, v, cf⟩
    obtain ⟨⟨_, _, hw⟩, hv⟩ := h
    apply hw.of_le
    dsimp only at *
    rw [algo1Scratch_eq] at *
    omega

/-- Compilation of `tarjanCutProg` to `Basis.exact`. -/
theorem tarjanCutProg_realizes :
    Realizes .exact tarjanCutProg (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 ≤ d.1.evCap) (fun _ _ => 0) := by
  unfold tarjanCutProg
  realize [tarjanDFSProg_realizes, tarjanCheckStep_realizes]
  all_goals
    rcases d with ⟨c, evCount⟩
    dsimp only at *
    try exact h.1
    try exact h.2
    try exact h.1.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ (st : ℕ × ℕ) _ => st.1 ≤ c.n) ?_ (Nat.zero_le _)
    intro _ st _ hv
    rcases st with ⟨v, cf⟩
    dsimp only at hv ⊢
    refine ⟨⟨h.1, hv⟩, ?_⟩
    unfold tarjanCheckStep
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read, clientResult_bind_read]
        split_ifs <;> rw [clientResult_pure] <;> omega
      · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega

/-- Memory-cost bound for `tarjanCutProg`: `O(n + evCount)`. -/
theorem memoryCost_tarjanCutProg_le (c : Algo1Ctx) (evCount : ℕ) (s : Memory.State) :
    memoryCost (tarjanCutProg (c, evCount)) s ≤ 18 * c.n + 22 * evCount + 4 := by
  have hchk : ∀ st t, memoryCost (tarjanCheckStep (c, st)) t ≤ 4 := fun st t => by
    unfold tarjanCheckStep
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (by simp) (by simp)
  unfold tarjanCutProg
  refine (memoryCost_bind_le (k₂ := 4 * c.n)
    (memoryCost_tarjanDFSProg_le c evCount s) fun _ t1 => ?_).trans (by omega)
  refine memoryCost_ite_le ?_ (by simp)
  refine memoryCost_ite_le (by simp) ?_
  exact (memoryCost_bind_le (k₂ := 0)
    (memoryCost_iterate_le_of tarjanCheckStep 4 c hchk c.n (0, c.n) t1)
    fun _ t2 => (memoryCost_pure _ t2).le).trans (by omega)

/-- Admissibility of `tarjanCutProg`. -/
theorem validHistory_tarjanCutProg {w : ℕ} {c : Algo1Ctx} {evCount : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c) (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (tarjanCutProg (c, evCount))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold tarjanCutProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_tarjanDFSProg hfit hwf hfr) fun hinv1 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => ?_)
  refine validHistory_bind_inv_step (Inv := Inv) hinv1
    (validHistory_iterate_inv Inv tarjanCheckStep c
      (fun _ _ ht => ?_) c.n (0, c.n) hinv1)
    fun _ => validHistory_pure _ _ _
  unfold tarjanCheckStep
  refine validHistory_read_bind
    (by have := ht.2; simp only [algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_ite (fun hv => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := ht.2; simp only [parAddr_eq, algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_ite (fun hpv => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := ht.2; simp only [lowAddr_eq, algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_read_bind
    (by have := ht.2; simp only [discAddr_eq, algo1End_eq] at this ⊢; omega) ?_
  exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)

/-- `tarjanCutProg` preserves every address below `discAddr c 0` (including input CSR, `evSrc`,
`evDst`, `revOff`, `revArc`, `uOff`, `uAdj`). -/
theorem preservesAt_tarjanCutProg {a : ℕ} {c : Algo1Ctx} {evCount : ℕ}
    (ha : a < discAddr c 0) : PreservesAt a (tarjanCutProg (c, evCount)) := fun s => by
  unfold tarjanCutProg
  refine preservesAt_bind (preservesAt_tarjanDFSProg ha) (fun rch => ?_) s
  by_cases hn2 : 2 ≤ c.n
  · rw [ite_eq_left hn2]
    by_cases hr2 : 2 ≤ rch
    · rw [ite_eq_left hr2]; exact preservesAt_pure a 0
    · rw [ite_eq_right hr2]
      refine preservesAt_bind ?_ (fun _ => preservesAt_pure a _)
      exact preservesAt_iterate (body := tarjanCheckStep) (d := c) (m := c.n) (st₀ := (0, c.n))
        fun _ t => by
          unfold tarjanCheckStep
          refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_) t
          split_ifs
          · refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_)
            split_ifs
            · refine preservesAt_bind (preservesAt_read a _) (fun _ =>
                preservesAt_bind (preservesAt_read a _) (fun _ => by
                  split_ifs <;> exact preservesAt_pure a _))
            · exact preservesAt_pure a _
          · exact preservesAt_pure a _
          · exact preservesAt_pure a _
  · rw [ite_eq_right hn2]; exact preservesAt_pure a c.n

/-- Correctness of `tarjanCutProg`: given `UndirCSRSpec c evCount s.mem` for a connected graph
`U` on `Fin c.n` (`2 ≤ c.n`, `evCount ≤ c.evCap`), returns `cut ≤ c.n` such that
`cut < c.n → U.IsCutVertex ⟨cut, _⟩` and `c.n ≤ cut → IsBiconnected U`. -/
theorem tarjanCutProg_spec {c : Algo1Ctx} {evCount : ℕ} {s : Memory.State}
    (hn : 2 ≤ c.n) (hev : evCount ≤ c.evCap)
    (hucsr : UndirCSRSpec c evCount s.mem)
    (hconn : (underlyingGraph (arcListDigraph c.n
      (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)).Connected) :
    let cut := (Memory.spec 0).clientResult s (tarjanCutProg (c, evCount))
    let U := underlyingGraph (arcListDigraph c.n
      (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)
    (∀ hlt : cut < c.n, U.IsCutVertex ⟨cut, hlt⟩) ∧
    (c.n ≤ cut → IsBiconnected U) := by
  obtain ⟨T, hdisc, hlow, hpar, hrch⟩ := tarjanDFSProg_spec hn hev hucsr hconn
  let U := underlyingGraph (arcListDigraph c.n
    (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)
  unfold tarjanCutProg
  rw [clientResult_bind, ite_eq_left hn]
  set rch := (Memory.spec 0).clientResult s (tarjanDFSProg (c, evCount))
  set sf := (Memory.spec 0).clientState s (tarjanDFSProg (c, evCount))
  by_cases hroot2 : 2 ≤ rch
  · rw [ite_eq_left hroot2, clientResult_pure]
    exact ⟨fun _ => T.isCutVertex_zero_of_two_children (hrch ▸ hroot2), fun h => by omega⟩
  · rw [ite_eq_right hroot2, clientResult_bind, clientResult_pure]
    let J : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun rem st t =>
      t = sf ∧
      st.1 + rem = c.n ∧
      st.2 ≤ c.n ∧
      (∀ hlt : st.2 < c.n, U.IsCutVertex ⟨st.2, hlt⟩) ∧
      (st.2 = c.n → ∀ u w : Fin c.n, w.val < st.1 → u.val ≠ 0 → w.val ≠ 0 →
        T.par w = u.val → T.low w < T.disc u)
    have hj := iterate_invariant_of tarjanCheckStep c J
      (fun rem st t ⟨hteq, hsum, hcf_le, hcf_cut, hcf_none⟩ => by
        rcases hteq.symm with rfl
        rcases st with ⟨v, cf⟩
        dsimp only at hsum hcf_le hcf_cut hcf_none
        have hv_lt : v < c.n := by omega
        unfold tarjanCheckStep
        rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hv_lt]
        by_cases hchk : 0 < v ∧ cf = c.n
        · rw [ite_eq_left hchk, clientResult_bind_read, clientState_bind_read]
          let wFin : Fin c.n := ⟨v, hv_lt⟩
          have hw0 : wFin.val ≠ 0 := by dsimp only [wFin]; omega
          have hpw_eq : sf.mem (parAddr c v) = T.par wFin := (hpar wFin).symm
          have hpw_lt : T.par wFin < c.n := T.par_lt wFin hw0
          by_cases hp0' : 0 < sf.mem (parAddr c v) ∧ sf.mem (parAddr c v) < c.n
          · rw [ite_eq_left hp0', clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            let uFin : Fin c.n := ⟨sf.mem (parAddr c v), hp0'.2⟩
            by_cases hlow_ge : sf.mem (discAddr c (sf.mem (parAddr c v))) ≤ sf.mem (lowAddr c v)
            · rw [ite_eq_left hlow_ge, clientResult_pure, clientState_pure]
              dsimp only [J]
              refine ⟨rfl, by omega, by omega, fun _ => ?_, fun h => by omega⟩
              have hlow_ge' : T.disc uFin ≤ T.low wFin := by
                rw [hdisc uFin, hlow wFin]; exact hlow_ge
              exact T.isCutVertex_of_low_ge_disc (by dsimp only [uFin]; omega) hw0 hpw_eq.symm
                hlow_ge'
            · rw [ite_eq_right hlow_ge, clientResult_pure, clientState_pure]
              dsimp only [J]
              refine ⟨rfl, by omega, hcf_le, hcf_cut, fun hcf_n x y hy hx0 hy0 hpar_yx => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | hy_eq
              · exact hcf_none hcf_n x y hlt hx0 hy0 hpar_yx
              · have hyw : y = wFin := Fin.ext hy_eq
                subst hyw
                have hxu : x = uFin := Fin.ext (hpar_yx.symm.trans hpw_eq.symm)
                subst hxu
                rw [hlow wFin, hdisc uFin]
                exact Nat.lt_of_not_ge hlow_ge
          · rw [ite_eq_right hp0', clientResult_pure, clientState_pure]
            have hpw_zero : T.par wFin = 0 := by omega
            dsimp only [J]
            refine ⟨rfl, by omega, hcf_le, hcf_cut, fun hcf_n x y hy hx0 hy0 hpar_yx => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | hy_eq
            · exact hcf_none hcf_n x y hlt hx0 hy0 hpar_yx
            · have hyw : y = wFin := Fin.ext hy_eq
              subst hyw
              omega
        · rw [ite_eq_right hchk, clientResult_pure, clientState_pure]
          dsimp only [J]
          refine ⟨rfl, by omega, hcf_le, hcf_cut, fun hcf_n x y hy hx0 hy0 hpar_yx => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | hy_eq
          · exact hcf_none hcf_n x y hlt hx0 hy0 hpar_yx
          · omega)
      (n := c.n) (a := (0, c.n)) (s := sf)
      (by dsimp only [J]; exact ⟨rfl, Nat.zero_add _, le_rfl, fun h => by omega,
        fun _ _ _ hw => by omega⟩)
    generalize (Memory.spec 0).clientResult sf (iterate tarjanCheckStep c c.n (0, c.n)) =
      chk at hj ⊢
    obtain ⟨_, hsum, hcf_le, hcf_cut, hcf_none⟩ := hj
    refine ⟨hcf_cut, fun hge => ?_⟩
    have hcf_eq : chk.2 = c.n := by omega
    exact T.isBiconnected_of_no_cut (by omega)
      (fun u w hu0 hw0 hpw => hcf_none hcf_eq u w (by omega) hu0 hw0 hpw)

end TarjanCut

end Papers.arxiv_2207_04321
