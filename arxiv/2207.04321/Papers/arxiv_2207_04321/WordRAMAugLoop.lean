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

public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import Papers.arxiv_2207_04321.WordRAMAugStep
public import Papers.arxiv_2207_04321.WordRAMTarjan

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Augmentation Loop and Input Encodings on the Word-RAM

This module implements the `O(n (n + m + evCap))` augmentation loop (`augmentRoundProg`,
`augmentLoopProg`) shared by Algorithm 1 (Theorem 2.4) and the standalone augmentation procedure
(Lemma 2.5), together with the CSR + arc-list input encoding (`encodeAugInput`) and its memory
layout lemmas.

## Main definitions

- `augmentRoundProg`: single `O(n + m + evCap)` augmentation round (undirected CSR construction,
  Tarjan articulation-point detection, cut-avoiding reachability DFS, crossing-arc scan, and arc
  append).
- `augmentLoopProg`: `n`-round iteration of `augmentRoundProg`.
- `encodeAugInput`: combined CSR + initial-arc-list input encoding for Lemma 2.5.

## Main results

- `augmentRoundProg_realizes`, `memoryCost_augmentRoundProg_le`, `validHistory_augmentRoundProg`,
  `preservesAt_augmentRoundProg`, `augmentRoundProg_spec`.
- `augmentLoopProg_realizes`, `memoryCost_augmentLoopProg_le`, `validHistory_augmentLoopProg`,
  `augmentLoopProg_spec`.
- `csrAt_init_append`, `encodeCSR_length`, `init_mem_one_two`, `encodeAugInput_length`,
  `inputFits_encodeAugInput`, `init_encodeAugInput_arcs`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 1. Augmentation Round and Loop (`augmentRoundProg`, `augmentLoopProg`) -/

section AugmentLoop

/-- One `O(n + m + evCap)` augmentation round: builds the undirected CSR of the current `ev` arcs,
tests for a cut vertex via `tarjanCutProg`, and if a cut vertex `cut < c.n` is found, computes
cut-avoiding reachability via `compAvoidProg`, scans `G` for a crossing arc via `scanCrossArcProg`,
and appends it to `(evSrc, evDst)`. -/
def augmentRoundProg (d : Algo1Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, ev) := d
  let _ ← Memory.read 0
  if ev ≤ c.evCap then
    buildUndirCSRProg (c, ev)
    let cut ← tarjanCutProg (c, ev)
    if cut < c.n then
      compAvoidProg ((c, ev), cut)
      let res ← scanCrossArcProg (c, cut)
      if res.1 = 1 ∧ ev < c.evCap ∧ res.2.1 < c.n ∧ res.2.2 < c.n then
        Memory.write (evSrcAddr c ev) res.2.1
        Memory.write (evDstAddr c ev) res.2.2
        pure (ev + 1)
      else pure ev
    else pure ev
  else pure ev

/-- `n`-round augmentation loop (`O(n (n + m + evCap))` time). -/
def augmentLoopProg (d : Algo1Ctx × ℕ) : Memory.Prog ℕ :=
  iterate augmentRoundProg d.1 d.1.n d.2

/-- Compilation of `augmentRoundProg` to `Basis.exact`. -/
theorem augmentRoundProg_realizes :
    Realizes .exact augmentRoundProg (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 ≤ d.1.evCap) (fun _ _ => 0) := by
  unfold augmentRoundProg
  realize [buildUndirCSRProg_realizes, tarjanCutProg_realizes, compAvoidProg_realizes,
    scanCrossArcProg_realizes]
  all_goals
    rcases d with ⟨c, ev⟩
    dsimp only at *
    try exact h.1
    try exact h.2
  all_goals
    apply h.1.2.2.of_le
    rw [algo1Scratch_eq] at *
    omega

/-- Compilation of `augmentLoopProg` to `Basis.exact`. -/
theorem augmentLoopProg_realizes :
    Realizes .exact augmentLoopProg (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 ≤ d.1.evCap) (fun _ _ => 0) := by
  unfold augmentLoopProg
  realize [augmentRoundProg_realizes]
  rcases d with ⟨c, ev0⟩
  dsimp only at *
  refine iterationSafe_of_stepInv _ _ w _ (fun _ (ev : ℕ) _ => ev ≤ c.evCap) ?_ h.2
  intro _ ev s0 hev
  refine ⟨⟨h.1, hev⟩, ?_⟩
  unfold augmentRoundProg
  rw [clientResult_bind_read, ite_eq_left hev, clientResult_bind, clientResult_bind]
  set s1 := (Memory.spec 0).clientState s0 (buildUndirCSRProg (c, ev))
  set cut := (Memory.spec 0).clientResult s1 (tarjanCutProg (c, ev))
  by_cases hcut : cut < c.n
  · rw [ite_eq_left hcut, clientResult_bind, clientResult_bind]
    set s2 := (Memory.spec 0).clientState s1 (tarjanCutProg (c, ev))
    set s3 := (Memory.spec 0).clientState s2 (compAvoidProg ((c, ev), cut))
    set res := (Memory.spec 0).clientResult s3 (scanCrossArcProg (c, cut))
    by_cases hres : res.1 = 1 ∧ ev < c.evCap ∧ res.2.1 < c.n ∧ res.2.2 < c.n
    · rw [ite_eq_left hres, clientResult_bind_write, clientResult_bind_write, clientResult_pure]
      omega
    · rw [ite_eq_right hres, clientResult_pure]; exact hev
  · rw [ite_eq_right hcut, clientResult_pure]; exact hev

/-- Memory-cost bound for one augmentation round: `O(n + m + evCap)`. -/
theorem memoryCost_augmentRoundProg_le (c : Algo1Ctx) (ev : ℕ) (s : Memory.State) :
    memoryCost (augmentRoundProg (c, ev)) s ≤ 39 * c.n + 5 * c.m + 54 * c.evCap + 10 := by
  unfold augmentRoundProg
  refine memoryCost_read_bind_le fun _ t0 => ?_
  by_cases hev : ev ≤ c.evCap
  · rw [memoryCost_ite, ite_eq_left hev]
    refine (memoryCost_bind_le (k₁ := 4 * c.n + 14 * c.evCap + 1)
      (k₂ := 35 * c.n + 5 * c.m + 40 * c.evCap + 8)
      ((memoryCost_buildUndirCSRProg_le c ev t0).trans (by omega)) fun _ t1 => ?_).trans (by omega)
    refine (memoryCost_bind_le (k₁ := 18 * c.n + 22 * c.evCap + 4)
      (k₂ := 17 * c.n + 5 * c.m + 18 * c.evCap + 4)
      ((memoryCost_tarjanCutProg_le c ev t1).trans (by omega)) fun cut t2 => ?_).trans (by omega)
    refine memoryCost_ite_le ?_ (by simp)
    refine (memoryCost_bind_le (k₁ := 12 * c.n + 18 * c.evCap + 2) (k₂ := 5 * c.n + 5 * c.m + 2)
      ((memoryCost_compAvoidProg_le c ev cut t2).trans (by omega)) fun _ t3 => ?_).trans (by omega)
    refine (memoryCost_bind_le (k₁ := 5 * c.n + 5 * c.m) (k₂ := 2)
      ((memoryCost_scanCrossArcProg_le c cut t3).trans (by omega)) fun _ _ => ?_).trans (by omega)
    exact memoryCost_ite_le
      (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp) (by simp)
  · rw [memoryCost_ite, ite_eq_right hev]; simp

/-- Memory-cost bound for `augmentLoopProg`: `O(n (n + m + evCap))`. -/
theorem memoryCost_augmentLoopProg_le (c : Algo1Ctx) (ev0 : ℕ) (s : Memory.State) :
    memoryCost (augmentLoopProg (c, ev0)) s ≤
      c.n * (39 * c.n + 5 * c.m + 54 * c.evCap + 10) := by
  unfold augmentLoopProg
  exact (memoryCost_iterate_le_of augmentRoundProg (39 * c.n + 5 * c.m + 54 * c.evCap + 10) c
    (fun ev t => memoryCost_augmentRoundProg_le c ev t) c.n ev0 s).trans_eq (Nat.mul_comm _ _)

/-- Admissibility of `augmentRoundProg`. -/
theorem validHistory_augmentRoundProg {w : ℕ} {c : Algo1Ctx} {ev : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c) (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (augmentRoundProg (c, ev))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold augmentRoundProg
  refine validHistory_read_bind (by simp only [algo1End_eq] at hfr ⊢; omega) ?_
  refine validHistory_ite (fun hev => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_buildUndirCSRProg hfit hev hwf hfr) fun h1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) h1
    (validHistory_tarjanCutProg hfit h1.1 h1.2) fun h2 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) h2
    (validHistory_compAvoidProg hfit h2.1 h2.2) fun h3 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) h3
    (validHistory_scanCrossArcProg hfit h3.1 h3.2) fun h4 => ?_
  refine validHistory_ite (fun hcond => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) h4
    (validHistory_write (by
        have := h4.2; simp only [evSrcAddr_eq, algo1End_eq] at this ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega))) fun h5 => ?_
  exact validHistory_bind_inv_step (Inv := Inv) h5
    (validHistory_write (by
        have := h5.2; simp only [evDstAddr_eq, algo1End_eq] at this ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)))
    fun _ => validHistory_pure _ _ _

/-- Admissibility of `augmentLoopProg`. -/
theorem validHistory_augmentLoopProg {w : ℕ} {c : Algo1Ctx} {ev0 : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c) (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (augmentLoopProg (c, ev0))) :=
  validHistory_iterate_inv (fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier)
    augmentRoundProg c (fun _ _ ht => validHistory_augmentRoundProg hfit ht.1 ht.2)
    c.n ev0 ⟨hwf, hfr⟩

/-- `augmentRoundProg` preserves every address below `c.base`. -/
theorem preservesAt_augmentRoundProg {a : ℕ} {c : Algo1Ctx} {ev : ℕ} (ha : a < c.base) :
    PreservesAt a (augmentRoundProg (c, ev)) := fun s => by
  have hau : a < uOffAddr c 0 := by simp only [uOffAddr_eq]; omega
  have had : a < discAddr c 0 := by simp only [discAddr_eq]; omega
  unfold augmentRoundProg
  refine preservesAt_bind (preservesAt_read a 0) (fun _ => ?_) s
  by_cases hev : ev ≤ c.evCap
  · rw [ite_eq_left hev]
    refine preservesAt_bind (preservesAt_buildUndirCSRProg hau) (fun _ =>
      preservesAt_bind (preservesAt_tarjanCutProg had) (fun cut => ?_))
    by_cases hcut : cut < c.n
    · rw [ite_eq_left hcut]
      refine preservesAt_bind (preservesAt_compAvoidProg had) (fun _ =>
        preservesAt_bind (fun t => congrArg (fun st => st.mem a)
          (clientState_scanCrossArcProg c cut t)) (fun res => ?_))
      split_ifs
      · refine preservesAt_bind
          (preservesAt_write _ (by simp only [evSrcAddr_eq]; omega)) (fun _ =>
          preservesAt_bind (preservesAt_write _ (by simp only [evDstAddr_eq]; omega))
            (fun _ => preservesAt_pure a _))
      · exact preservesAt_pure a _
    · rw [ite_eq_right hcut]; exact preservesAt_pure a _
  · rw [ite_eq_right hev]; exact preservesAt_pure a _

/-- Helper: adding at most `d` new arcs to an arc list increases `arcCount` by at most `d`. -/
private theorem arcCount_arcListDigraph_le_add {n : ℕ} {src dst src' dst' : ℕ → ℕ} {k₁ k₂ : ℕ}
    (hsrc : ∀ i < k₁, src' i = src i) (hdst : ∀ i < k₁, dst' i = dst i) :
    arcCount (arcListDigraph n src' dst' k₂) ≤
      arcCount (arcListDigraph n src dst k₁) + (k₂ - k₁) := by
  classical
  let H₁ := arcListDigraph n src dst k₁
  let H₂ := arcListDigraph n src' dst' k₂
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.filter fun p => H₁.Adj p.1 p.2
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.filter fun p => H₂.Adj p.1 p.2
  rw [arcCount_eq_card_filter H₂, arcCount_eq_card_filter H₁]
  change S₂.card ≤ S₁.card + (k₂ - k₁)
  let f : Fin n × Fin n → ℕ × ℕ := fun p => (p.1.val, p.2.val)
  have hfinj : Function.Injective f := fun p q h => by
    cases p; cases q; simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hsub : S₂ ⊆ S₁ ∪ (S₂ \ S₁) := fun x hx => by
    by_cases h1 : x ∈ S₁
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h1⟩)
  have hdiff_sub : (S₂ \ S₁).image f ⊆
      (Finset.Ico k₁ k₂).image (fun i => (src' i, dst' i)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_sdiff] at hp
    have h2 : (arcListDigraph n src' dst' k₂).Adj p.1 p.2 := (Finset.mem_filter.mp hp.1).2
    rw [arcListDigraph_adj] at h2
    rcases h2.2 with ⟨i, hi, hs, hd⟩
    have hi_ge : k₁ ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, arcListDigraph_adj.mpr
        ⟨h2.1, i, hlt, (hsrc i hlt).symm.trans hs, (hdst i hlt).symm.trans hd⟩⟩)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi_ge, hi⟩, Prod.ext hs hd⟩
  have hdiff_card : (S₂ \ S₁).card ≤ k₂ - k₁ := calc
    (S₂ \ S₁).card = ((S₂ \ S₁).image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ ((Finset.Ico k₁ k₂).image (fun i => (src' i, dst' i))).card := Finset.card_le_card hdiff_sub
    _ ≤ (Finset.Ico k₁ k₂).card := Finset.card_image_le
    _ = k₂ - k₁ := Nat.card_Ico k₁ k₂
  calc
    S₂.card ≤ (S₁ ∪ (S₂ \ S₁)).card := Finset.card_le_card hsub
    _ ≤ S₁.card + (S₂ \ S₁).card := Finset.card_union_le _ _
    _ ≤ S₁.card + (k₂ - k₁) := Nat.add_le_add_left hdiff_card _

/-- Specification of one augmentation round (`augmentRoundProg`): preserves `< c.base` and all
prior `ev` arcs, keeps `H' ≤ csrDigraph G` strongly connected, leaves `(ev, H)` unchanged when
`underlyingGraph H` is already biconnected, and appends a crossing arc strictly decreasing
`blockCount` when `underlyingGraph H` is not yet biconnected. -/
theorem augmentRoundProg_spec {c : Algo1Ctx} {G : Cslib.Algorithms.WordRAM.DFS.Graph} {ev : ℕ}
    {s : Memory.State} (hn : 2 ≤ G.n) (hcn : c.n = G.n) (hcm : c.m = G.m)
    (hsep1 : c.inOff + c.n + 1 ≤ c.inArc) (hsep2 : c.inArc + c.m ≤ c.base)
    (hcsr : CSRAt G.adj c.inOff c.inArc s.mem)
    (hG_sb : IsStronglyBiconnected (csrDigraph G))
    (hev : ev ≤ c.evCap)
    (hvalid : ∀ i < ev, s.mem (evSrcAddr c i) < G.n ∧ s.mem (evDstAddr c i) < G.n ∧
      s.mem (evSrcAddr c i) ≠ s.mem (evDstAddr c i))
    (hsub : arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev ≤ csrDigraph G)
    (hsc : IsStronglyConnected (arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev))
    (hcap : ¬IsBiconnected (underlyingGraph (arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev)) → ev < c.evCap) :
    let ev' := (Memory.spec 0).clientResult s (augmentRoundProg (c, ev))
    let s' := (Memory.spec 0).clientState s (augmentRoundProg (c, ev))
    let H := arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev
    let H' := arcListDigraph G.n (fun i => s'.mem (evSrcAddr c i))
      (fun i => s'.mem (evDstAddr c i)) ev'
    (∀ a < c.base, s'.mem a = s.mem a) ∧
    (∀ i < ev, s'.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
      s'.mem (evDstAddr c i) = s.mem (evDstAddr c i)) ∧
    (∀ i < ev', s'.mem (evSrcAddr c i) < G.n ∧ s'.mem (evDstAddr c i) < G.n ∧
      s'.mem (evSrcAddr c i) ≠ s'.mem (evDstAddr c i)) ∧
    H' ≤ csrDigraph G ∧
    IsStronglyConnected H' ∧
    (IsBiconnected (underlyingGraph H) → ev' = ev ∧ H' = H) ∧
    (¬IsBiconnected (underlyingGraph H) →
      ev' = ev + 1 ∧ blockCount (underlyingGraph H') < blockCount (underlyingGraph H)) := by
  rcases c with ⟨cn, cm, evCap, inOff, inArc, base⟩
  dsimp only at hcn hcm hsep1 hsep2 hcsr hev hvalid hsub hsc hcap ⊢
  subst hcn hcm
  let c : Algo1Ctx := ⟨G.n, G.m, evCap, inOff, inArc, base⟩
  have : Nonempty (Fin G.n) := ⟨⟨0, by omega⟩⟩
  let H := arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
    (fun i => s.mem (evDstAddr c i)) ev
  have hconn_G : (underlyingGraph H).Connected := hsc.connected_underlyingGraph
  unfold augmentRoundProg
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hev,
    clientResult_bind, clientState_bind]
  set s1 := (Memory.spec 0).clientState s (buildUndirCSRProg (c, ev))
  have hs1_pres : ∀ a < uOffAddr c 0, s1.mem a = s.mem a :=
    fun a ha => preservesAt_buildUndirCSRProg ha s
  have hucsr1 : UndirCSRSpec c ev s1.mem := buildUndirCSRProg_spec hev hvalid
  have hs1_ev : ∀ i < ev, s1.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
      s1.mem (evDstAddr c i) = s.mem (evDstAddr c i) := fun i hi =>
    ⟨hs1_pres _ (by simp only [c, evSrcAddr_eq, uOffAddr_eq]; omega),
     hs1_pres _ (by simp only [c, evDstAddr_eq, uOffAddr_eq]; omega)⟩
  have hH_s1 : arcListDigraph G.n (fun i => s1.mem (evSrcAddr c i))
      (fun i => s1.mem (evDstAddr c i)) ev = H :=
    arcListDigraph_congr (fun i hi => (hs1_ev i hi).1) (fun i hi => (hs1_ev i hi).2)
  have hconn_s1 : (underlyingGraph (arcListDigraph c.n (fun i => s1.mem (evSrcAddr c i))
      (fun i => s1.mem (evDstAddr c i)) ev)).Connected := by
    change (underlyingGraph (arcListDigraph G.n (fun i => s1.mem (evSrcAddr c i))
      (fun i => s1.mem (evDstAddr c i)) ev)).Connected
    rwa [hH_s1]
  rw [clientResult_bind, clientState_bind]
  set cut := (Memory.spec 0).clientResult s1 (tarjanCutProg (c, ev))
  set s2 := (Memory.spec 0).clientState s1 (tarjanCutProg (c, ev))
  have htarjan := tarjanCutProg_spec hn hev hucsr1 hconn_s1
  have hs2_pres : ∀ a < discAddr c 0, s2.mem a = s1.mem a :=
    fun a ha => preservesAt_tarjanCutProg ha s1
  have hs2_uoff : ∀ a < uOffAddr c 0, s2.mem a = s.mem a := fun a ha =>
    (hs2_pres a (by simp only [c, uOffAddr_eq, discAddr_eq] at ha ⊢; omega)).trans (hs1_pres a ha)
  by_cases hcut : cut < G.n
  · rw [ite_eq_left hcut]
    have hcut_U1 : (underlyingGraph H).IsCutVertex ⟨cut, hcut⟩ := by
      have h := htarjan.1 hcut
      change (underlyingGraph (arcListDigraph G.n _ _ ev)).IsCutVertex _ at h
      rwa [hH_s1] at h
    have hnot_bi : ¬IsBiconnected (underlyingGraph H) :=
      fun hbi => hbi.not_isCutVertex ⟨cut, hcut⟩ hcut_U1
    have hev_lt : ev < evCap := hcap hnot_bi
    have hucsr2 : UndirCSRSpec c ev s2.mem := by
      obtain ⟨h0, hm, h2e, hlt, hadj⟩ := hucsr1
      have hpe : ∀ i < ev, s2.mem (evSrcAddr c i) = s1.mem (evSrcAddr c i) ∧
          s2.mem (evDstAddr c i) = s1.mem (evDstAddr c i) := fun i hi =>
        ⟨hs2_pres _ (by simp only [c, evSrcAddr_eq, discAddr_eq]; omega),
         hs2_pres _ (by simp only [c, evDstAddr_eq, discAddr_eq]; omega)⟩
      have hpo : ∀ u ≤ c.n, s2.mem (uOffAddr c u) = s1.mem (uOffAddr c u) :=
        fun u hu => hs2_pres _ (by simp only [c, uOffAddr_eq, discAddr_eq] at hu ⊢; omega)
      have hpa : ∀ p < 2 * ev, s2.mem (uAdjAddr c p) = s1.mem (uAdjAddr c p) :=
        fun p hp => hs2_pres _ (by simp only [c, uAdjAddr_eq, discAddr_eq]; omega)
      have hu_le : ∀ u ≤ c.n, s1.mem (uOffAddr c u) ≤ 2 * ev := fun u hu => by
        suffices ∀ a b, a ≤ b → b ≤ c.n → s1.mem (uOffAddr c a) ≤ s1.mem (uOffAddr c b) from
          (this u c.n hu le_rfl).trans (le_of_eq h2e)
        intro a b hab hb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          exact Nat.le_trans (ih (by omega))
            (by simpa only [Nat.add_assoc] using hm (a + d) (by omega))
      refine ⟨(hpo 0 (Nat.zero_le _)).trans h0,
        fun u hu => by rw [hpo u (by omega), hpo (u + 1) (by omega)]; exact hm u hu,
        (hpo c.n le_rfl).trans h2e,
        fun p hp => by rw [hpa p hp]; exact hlt p hp,
        fun u v => ?_⟩
      rw [arcListDigraph_congr (fun i hi => (hpe i hi).1) (fun i hi => (hpe i hi).2)]
      rw [hpo u.val (by omega), hpo (u.val + 1) (by omega)]
      constructor
      · rintro ⟨p, hp1, hp2, hpval⟩
        have hp_lt : p < 2 * ev := lt_of_lt_of_le hp2 (hu_le (u.val + 1) (by omega))
        exact (hadj u v).mp ⟨p, hp1, hp2, (hpa p hp_lt).symm.trans hpval⟩
      · intro huv
        obtain ⟨p, hp1, hp2, hpval⟩ := (hadj u v).mpr huv
        have hp_lt : p < 2 * ev := lt_of_lt_of_le hp2 (hu_le (u.val + 1) (by omega))
        exact ⟨p, hp1, hp2, (hpa p hp_lt).trans hpval⟩
    rw [clientResult_bind, clientState_bind]
    set s3 := (Memory.spec 0).clientState s2 (compAvoidProg ((c, ev), cut))
    have hcomp := compAvoidProg_spec hn hev hcut hucsr2
    have hs3_pres : ∀ a < discAddr c 0, s3.mem a = s2.mem a :=
      fun a ha => preservesAt_compAvoidProg ha s2
    have hs3_uoff : ∀ a < uOffAddr c 0, s3.mem a = s.mem a := fun a ha =>
      (hs3_pres a (by simp only [c, uOffAddr_eq, discAddr_eq] at ha ⊢; omega)).trans (hs2_uoff a ha)
    have hcsr3 : CSRAt G.adj inOff inArc s3.mem := by
      refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
      · rw [hs3_uoff _ (by simp only [c, uOffAddr_eq]; omega)]; exact hcsr.1 u hu
      · have hkm : csrOffset G.adj u.val + k < G.m := by
          have := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
          have hstep : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
            simp [csrOffset_succ]
          change csrOffset G.adj u.val + k < csrOffset G.adj G.n; omega
        rw [hs3_uoff _ (by simp only [c, uOffAddr_eq]; omega)]; exact hcsr.2 u k hk
    rw [clientResult_bind, clientState_bind]
    set res := (Memory.spec 0).clientResult s3 (scanCrossArcProg (c, cut))
    rw [clientState_scanCrossArcProg c cut s3]
    have hscan := scanCrossArcProg_spec (c := c) (cut := cut) rfl rfl hcsr3
    have hH_s2 : arcListDigraph G.n (fun i => s2.mem (evSrcAddr c i))
        (fun i => s2.mem (evDstAddr c i)) ev = H :=
      arcListDigraph_congr
        (fun i hi => hs2_uoff _ (by simp only [c, evSrcAddr_eq, uOffAddr_eq]; omega))
        (fun i hi => hs2_uoff _ (by simp only [c, evDstAddr_eq, uOffAddr_eq]; omega))
    let r : Fin G.n := ⟨if cut = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hr : r ≠ ⟨cut, hcut⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only [r] at hv; split_ifs at hv <;> omega
    have hcomp_H : ∀ v : Fin G.n, (hv : v ≠ ⟨cut, hcut⟩) →
        (s3.mem (compAddr c v.val) = 1 ↔
          ((underlyingGraph H).induce ({⟨cut, hcut⟩}ᶜ : Set (Fin G.n))).Reachable
            ⟨r, hr⟩ ⟨v, hv⟩) := fun v hv => by
      have h := hcomp.2 v hv
      change s3.mem (compAddr c v.val) = 1 ↔
        ((underlyingGraph (arcListDigraph G.n _ _ ev)).induce _).Reachable _ _ at h
      rwa [hH_s2] at h
    have hres1 : res.1 = 1 := by
      apply hscan.2
      obtain ⟨u, w, hadj, hne, huc, hwc, hcmp⟩ :=
        exists_cross_arc_of_cutVertex hG_sb hcut_U1 hr
          (fun v : Fin G.n => s3.mem (compAddr c v.val)) hcomp_H
      exact ⟨u, w, hadj, hne, fun h => huc (Fin.ext h), fun h => hwc (Fin.ext h), hcmp⟩
    obtain ⟨hbu_lt, hbw_lt, hG_adj, hbuw_ne, hbu_cut, hbw_cut, hcomp_ne⟩ := hscan.1 hres1
    have hcond_ok : res.1 = 1 ∧ ev < evCap ∧ res.2.1 < G.n ∧ res.2.2 < G.n :=
      ⟨hres1, hev_lt, hbu_lt, hbw_lt⟩
    rw [ite_eq_left hcond_ok, clientResult_bind_write, clientState_bind_write,
      clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
    set m' := Function.update (Function.update s3.mem (evSrcAddr c ev) res.2.1)
      (evDstAddr c ev) res.2.2
    have hm'_base : ∀ a < base, m' a = s.mem a := fun a ha => by
      dsimp only [m']
      rw [Function.update_of_ne (by simp only [c, evDstAddr_eq]; omega),
        Function.update_of_ne (by simp only [c, evSrcAddr_eq]; omega)]
      exact hs3_uoff a (by simp only [c, uOffAddr_eq]; omega)
    have hm'_old : ∀ i < ev, m' (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
        m' (evDstAddr c i) = s.mem (evDstAddr c i) := fun i hi => by
      dsimp only [m']
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by simp only [c, evDstAddr_eq, evSrcAddr_eq]; omega),
          Function.update_of_ne (by simp only [c, evSrcAddr_eq]; omega)]
        exact hs3_uoff _ (by simp only [c, evSrcAddr_eq, uOffAddr_eq]; omega)
      · rw [Function.update_of_ne (by simp only [c, evDstAddr_eq]; omega),
          Function.update_of_ne (by simp only [c, evSrcAddr_eq, evDstAddr_eq]; omega)]
        exact hs3_uoff _ (by simp only [c, evDstAddr_eq, uOffAddr_eq]; omega)
    have hm'_new_s : m' (evSrcAddr c ev) = res.2.1 := by
      dsimp only [m']
      rw [Function.update_of_ne (by simp only [c, evDstAddr_eq, evSrcAddr_eq]; omega),
        Function.update_self]
    have hm'_new_d : m' (evDstAddr c ev) = res.2.2 := Function.update_self _ _ _
    have hm'_valid : ∀ i < ev + 1, m' (evSrcAddr c i) < G.n ∧ m' (evDstAddr c i) < G.n ∧
        m' (evSrcAddr c i) ≠ m' (evDstAddr c i) := fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [(hm'_old i hlt).1, (hm'_old i hlt).2]; exact hvalid i hlt
      · rw [hm'_new_s, hm'_new_d]; exact ⟨hbu_lt, hbw_lt, hbuw_ne⟩
    have hH_le : H ≤ arcListDigraph G.n (fun i => m' (evSrcAddr c i))
        (fun i => m' (evDstAddr c i)) (ev + 1) :=
      arcListDigraph_mono (Nat.le_succ ev)
        (fun i hi => (hm'_old i hi).1.symm) (fun i hi => (hm'_old i hi).2.symm)
    have hH'_sub : arcListDigraph G.n (fun i => m' (evSrcAddr c i))
        (fun i => m' (evDstAddr c i)) (ev + 1) ≤ csrDigraph G := by
      intro x y hxy
      rw [arcListDigraph_adj] at hxy
      obtain ⟨hne, i, hi, hs, hd⟩ := hxy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hsub (arcListDigraph_adj.mpr ⟨hne, i, hlt,
          (hm'_old i hlt).1.symm.trans hs, (hm'_old i hlt).2.symm.trans hd⟩)
      · rw [hm'_new_s] at hs; rw [hm'_new_d] at hd
        have hx : (⟨res.2.1, hbu_lt⟩ : Fin G.n) = x := Fin.ext hs
        have hy : (⟨res.2.2, hbw_lt⟩ : Fin G.n) = y := Fin.ext hd
        subst hx hy; exact hG_adj
    have hblock_lt : blockCount (underlyingGraph (arcListDigraph G.n (fun i => m' (evSrcAddr c i))
        (fun i => m' (evDstAddr c i)) (ev + 1))) < blockCount (underlyingGraph H) := by
      have hne_fin : (⟨res.2.1, hbu_lt⟩ : Fin G.n) ≠ ⟨res.2.2, hbw_lt⟩ :=
        fun h => hbuw_ne (congrArg Fin.val h)
      rw [underlyingGraph_arcListDigraph_append (u := ⟨res.2.1, hbu_lt⟩) (v := ⟨res.2.2, hbw_lt⟩)
        hne_fin (fun i hi => (hm'_old i hi).1) (fun i hi => (hm'_old i hi).2) hm'_new_s hm'_new_d]
      exact blockCount_addEdge_lt hconn_G (not_same_block_of_comp_ne hr
        (fun h => hbu_cut (congrArg Fin.val h)) (fun h => hbw_cut (congrArg Fin.val h))
        (fun v : Fin G.n => s3.mem (compAddr c v.val)) hcomp_H hcomp.1 hcomp_ne)
    exact ⟨hm'_base, hm'_old, hm'_valid, hH'_sub, hsc.mono hH_le,
      fun hbi => absurd hbi hnot_bi, fun _ => ⟨rfl, hblock_lt⟩⟩
  · rw [ite_eq_right hcut, clientResult_pure, clientState_pure]
    have hbi : IsBiconnected (underlyingGraph H) := by
      have h := htarjan.2 (Nat.le_of_not_lt hcut)
      change IsBiconnected (underlyingGraph (arcListDigraph G.n _ _ ev)) at h
      rwa [hH_s1] at h
    have hs2_old : ∀ i < ev, s2.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
        s2.mem (evDstAddr c i) = s.mem (evDstAddr c i) := fun i hi =>
      ⟨hs2_uoff _ (by simp only [c, evSrcAddr_eq, uOffAddr_eq]; omega),
       hs2_uoff _ (by simp only [c, evDstAddr_eq, uOffAddr_eq]; omega)⟩
    have hHeq : arcListDigraph G.n (fun i => s2.mem (evSrcAddr c i))
        (fun i => s2.mem (evDstAddr c i)) ev = H :=
      arcListDigraph_congr (fun i hi => (hs2_old i hi).1) (fun i hi => (hs2_old i hi).2)
    refine ⟨fun a ha => hs2_uoff a (by simp only [c, uOffAddr_eq]; omega), hs2_old,
      fun i hi => by rw [(hs2_old i hi).1, (hs2_old i hi).2]; exact hvalid i hi,
      by rw [hHeq]; exact hsub, by rw [hHeq]; exact hsc,
      fun _ => ⟨rfl, hHeq⟩, fun hn => absurd hbi hn⟩

/-- Specification of `augmentLoopProg`: starting from any strongly connected spanning subgraph
`H₀ ≤ csrDigraph G` in `(evSrc, evDst)[0..ev0)` with `ev0 + (G.n - 1) ≤ c.evCap`, produces a
strongly biconnected spanning subgraph `H_out` with `H₀ ≤ H_out ≤ csrDigraph G`,
`ev0 ≤ evFinal ≤ ev0 + (G.n - 1)`, and `arcCount H_out ≤ arcCount H₀ + (G.n - 1)`. -/
theorem augmentLoopProg_spec {c : Algo1Ctx} {G : Cslib.Algorithms.WordRAM.DFS.Graph} {ev0 : ℕ}
    {s : Memory.State} (hn : 2 ≤ G.n) (hcn : c.n = G.n) (hcm : c.m = G.m)
    (hsep1 : c.inOff + c.n + 1 ≤ c.inArc) (hsep2 : c.inArc + c.m ≤ c.base)
    (hcsr : CSRAt G.adj c.inOff c.inArc s.mem)
    (hG_sb : IsStronglyBiconnected (csrDigraph G))
    (hev0 : ev0 + (G.n - 1) ≤ c.evCap)
    (hvalid : ∀ i < ev0, s.mem (evSrcAddr c i) < G.n ∧ s.mem (evDstAddr c i) < G.n ∧
      s.mem (evSrcAddr c i) ≠ s.mem (evDstAddr c i))
    (hsub : arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev0 ≤ csrDigraph G)
    (hsc : IsStronglyConnected (arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev0)) :
    let evF := (Memory.spec 0).clientResult s (augmentLoopProg (c, ev0))
    let sf := (Memory.spec 0).clientState s (augmentLoopProg (c, ev0))
    let H₀ := arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev0
    let Hf := arcListDigraph G.n (fun i => sf.mem (evSrcAddr c i))
      (fun i => sf.mem (evDstAddr c i)) evF
    ev0 ≤ evF ∧ evF ≤ ev0 + (G.n - 1) ∧
    H₀ ≤ Hf ∧ Hf ≤ csrDigraph G ∧
    IsStronglyBiconnected Hf ∧
    arcCount Hf ≤ arcCount H₀ + (G.n - 1) ∧
    arcCount Hf ≤ evF := by
  have : Nonempty (Fin G.n) := ⟨⟨0, by omega⟩⟩
  let HOf : Memory.State → ℕ → Digraph (Fin G.n) := fun t ev =>
    arcListDigraph G.n (fun i => t.mem (evSrcAddr c i)) (fun i => t.mem (evDstAddr c i)) ev
  let I : ℕ → ℕ → Memory.State → Prop := fun rem ev t =>
    (∀ a < c.base, t.mem a = s.mem a) ∧
    ev0 ≤ ev ∧
    (∀ i < ev0, t.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
      t.mem (evDstAddr c i) = s.mem (evDstAddr c i)) ∧
    ev + (blockCount (underlyingGraph (HOf t ev)) - 1) ≤ ev0 + (G.n - 1) ∧
    blockCount (underlyingGraph (HOf t ev)) - 1 ≤ rem ∧
    (∀ i < ev, t.mem (evSrcAddr c i) < G.n ∧ t.mem (evDstAddr c i) < G.n ∧
      t.mem (evSrcAddr c i) ≠ t.mem (evDstAddr c i)) ∧
    HOf t ev ≤ csrDigraph G ∧
    IsStronglyConnected (HOf t ev)
  have hinv := iterate_invariant_of augmentRoundProg c I
    (fun rem ev t ⟨hbase, hev0_le, hold0, hpot, hrem, hv, hsb, hsc_t⟩ => by
      have hcsr_t : CSRAt G.adj c.inOff c.inArc t.mem := by
        refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
        · rw [hbase _ (by omega)]; exact hcsr.1 u hu
        · have hkm : csrOffset G.adj u.val + k < G.m := by
            have := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
            have hstep : csrOffset G.adj (u.val + 1) =
                csrOffset G.adj u.val + (G.adj u).length := by simp [csrOffset_succ]
            change csrOffset G.adj u.val + k < csrOffset G.adj G.n; omega
          rw [hbase _ (by omega)]; exact hcsr.2 u k hk
      have hconn_t : (underlyingGraph (HOf t ev)).Connected := hsc_t.connected_underlyingGraph
      have hev_le_cap : ev ≤ c.evCap := by omega
      have hcap : ¬IsBiconnected (underlyingGraph (HOf t ev)) → ev < c.evCap := fun hnbi => by
        have hbc : ¬blockCount (underlyingGraph (HOf t ev)) ≤ 1 := fun h1 =>
          hnbi ((isBiconnected_iff_blockCount_le_one hconn_t).mpr h1)
        omega
      have hstep := augmentRoundProg_spec hn hcn hcm hsep1 hsep2 hcsr_t hG_sb hev_le_cap
        hv hsb hsc_t hcap
      obtain ⟨hb', hold', hv', hsb', hsc', hbi_case, hnbi_case⟩ := hstep
      set ev' := (Memory.spec 0).clientResult t (augmentRoundProg (c, ev))
      set t' := (Memory.spec 0).clientState t (augmentRoundProg (c, ev))
      dsimp only [I]
      refine ⟨fun a ha => (hb' a ha).trans (hbase a ha), ?_,
        fun i hi => ⟨((hold' i (lt_of_lt_of_le hi hev0_le)).1).trans (hold0 i hi).1,
          ((hold' i (lt_of_lt_of_le hi hev0_le)).2).trans (hold0 i hi).2⟩,
        ?_, ?_, hv', hsb', hsc'⟩
      · by_cases hbi : IsBiconnected (underlyingGraph (HOf t ev))
        · rw [(hbi_case hbi).1]; exact hev0_le
        · rw [(hnbi_case hbi).1]; omega
      · by_cases hbi : IsBiconnected (underlyingGraph (HOf t ev))
        · obtain ⟨hev_eq, hHeq⟩ := hbi_case hbi
          have hHeq' : HOf t' ev' = HOf t ev := hHeq
          rw [hHeq', hev_eq]; exact hpot
        · obtain ⟨hev_eq, hblt⟩ := hnbi_case hbi
          have hbc : ¬blockCount (underlyingGraph (HOf t ev)) ≤ 1 := fun h1 =>
            hbi ((isBiconnected_iff_blockCount_le_one hconn_t).mpr h1)
          have hblt' : blockCount (underlyingGraph (HOf t' ev')) <
              blockCount (underlyingGraph (HOf t ev)) := hblt
          rw [hev_eq] at hblt' ⊢; omega
      · by_cases hbi : IsBiconnected (underlyingGraph (HOf t ev))
        · obtain ⟨_, hHeq⟩ := hbi_case hbi
          have hHeq' : HOf t' ev' = HOf t ev := hHeq
          rw [hHeq']
          have h1 := (isBiconnected_iff_blockCount_le_one hconn_t).mp hbi
          omega
        · obtain ⟨_, hblt⟩ := hnbi_case hbi
          have hbc : ¬blockCount (underlyingGraph (HOf t ev)) ≤ 1 := fun h1 =>
            hbi ((isBiconnected_iff_blockCount_le_one hconn_t).mpr h1)
          have hblt' : blockCount (underlyingGraph (HOf t' ev')) <
              blockCount (underlyingGraph (HOf t ev)) := hblt
          omega)
    (n := c.n) (a := ev0) (s := s)
    (by
      have hconn0 : (underlyingGraph (HOf s ev0)).Connected := hsc.connected_underlyingGraph
      have hb_le := (blockCount_le_card_sub_one hconn0 (by simpa using hn)).2
      rw [Fintype.card_fin] at hb_le
      exact ⟨fun _ _ => rfl, le_rfl, fun _ _ => ⟨rfl, rfl⟩, by omega, by omega,
        hvalid, hsub, hsc⟩)
  unfold augmentLoopProg
  generalize (Memory.spec 0).clientResult s (iterate augmentRoundProg c c.n ev0) = evF at hinv ⊢
  generalize (Memory.spec 0).clientState s (iterate augmentRoundProg c c.n ev0) = sf at hinv ⊢
  obtain ⟨_, hev0_le, hold0, hpot, hrem, _, hsb, hsc_f⟩ := hinv
  have hbi_f : IsBiconnected (underlyingGraph (HOf sf evF)) :=
    (isBiconnected_iff_blockCount_le_one hsc_f.connected_underlyingGraph).mpr (by omega)
  refine ⟨hev0_le, by omega,
    arcListDigraph_mono hev0_le (fun i hi => (hold0 i hi).1.symm) (fun i hi => (hold0 i hi).2.symm),
    hsb, isStronglyBiconnected_iff.mpr ⟨hsc_f, hbi_f⟩, ?_, arcCount_arcListDigraph_le _ _ _ _⟩
  exact (arcCount_arcListDigraph_le_add (fun i hi => (hold0 i hi).1)
    (fun i hi => (hold0 i hi).2)).trans (by omega)

end AugmentLoop

/-! ### 2. Input Encoding Helpers for `G.encodeCSR` and `encodeAugInput` -/

section InputEncoding

/-- Exact word length of `G.encodeCSR`: `G.n + G.m + 3`. -/
theorem encodeCSR_length (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    G.encodeCSR.length = G.n + G.m + 3 := by
  have harcs : ((List.finRange G.n).flatMap fun v => (G.adj v).map Fin.val).length = G.m := by
    simp only [Graph.m, csrOffset, List.length_flatMap, List.length_map]
    rw [List.take_of_length_le (by simp)]
  simp [Graph.encodeCSR, harcs]; omega

/-- Appending extra words after `G.encodeCSR` preserves the CSR layout at `(3, 4 + G.n)` in
`Memory.State.init`. -/
theorem csrAt_init_append (G : Cslib.Algorithms.WordRAM.DFS.Graph) (extra : List ℕ) :
    CSRAt G.adj 3 (4 + G.n) (Memory.State.init (G.encodeCSR ++ extra)).mem := by
  have hbase := G.csrAt_init
  have hlen := encodeCSR_length G
  refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
  · have h0 := hbase.1 u hu
    have hidx : 2 + u < G.encodeCSR.length := by omega
    have hmem : (Memory.State.init (G.encodeCSR ++ extra)).mem (3 + u) =
        (Data.init (r := 28) G.encodeCSR).mem (kOffAddr 3 + u) := by
      have ha : 3 + u = (2 + u) + 1 := by omega
      have hb : kOffAddr 3 + u = (2 + u) + 1 := by simp [kOffAddr]; omega
      rw [ha, hb]; simp only [Memory.State.init, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]
    exact hmem.trans h0
  · have h0 := hbase.2 u k hk
    have hkm : csrOffset G.adj u.val + k < G.m := by
      have := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
      have hstep : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
        simp [csrOffset_succ]
      change csrOffset G.adj u.val + k < csrOffset G.adj G.n; omega
    have hidx : 3 + G.n + csrOffset G.adj u.val + k < G.encodeCSR.length := by omega
    have hmem : (Memory.State.init (G.encodeCSR ++ extra)).mem
        (4 + G.n + csrOffset G.adj u.val + k) =
        (Data.init (r := 28) G.encodeCSR).mem (kEdgeAddr 3 G.n + csrOffset G.adj u.val + k) := by
      have ha : 4 + G.n + csrOffset G.adj u.val + k =
          (3 + G.n + csrOffset G.adj u.val + k) + 1 := by omega
      have hb : kEdgeAddr 3 G.n + csrOffset G.adj u.val + k =
          (3 + G.n + csrOffset G.adj u.val + k) + 1 := by simp [kEdgeAddr]; omega
      rw [ha, hb]; simp only [Memory.State.init, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]
    exact hmem.trans h0

/-- Addresses `1` and `2` of `Memory.State.init (G.encodeCSR ++ extra)` hold `G.n` and `G.m`. -/
theorem init_mem_one_two (G : Cslib.Algorithms.WordRAM.DFS.Graph) (extra : List ℕ) :
    (Memory.State.init (G.encodeCSR ++ extra)).mem 1 = G.n ∧
    (Memory.State.init (G.encodeCSR ++ extra)).mem 2 = G.m := by
  simp [Memory.State.init, Graph.encodeCSR, Data.init_mem_succ]

/-- Combined Word-RAM input encoding for Lemma 2.5: CSR of `G` followed by `arcs.length` and the
`2 * arcs.length` endpoint pairs `[u₀, v₀, u₁, v₁, …]`. -/
@[expose] def encodeAugInput (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) : List ℕ :=
  G.encodeCSR ++ arcs.length :: arcs.flatMap fun e => [e.1.val, e.2.val]

private theorem flatMap_pair_length {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.flatMap fun e => [f e, g e]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem flatMap_pair_getElem? {α : Type*} (l : List α) (f g : α → ℕ) (i : ℕ)
    (hi : i < l.length) :
    (l.flatMap fun e => [f e, g e])[2 * i]? = some (f (l[i]'hi)) ∧
    (l.flatMap fun e => [f e, g e])[2 * i + 1]? = some (g (l[i]'hi)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < t.length := by simp at hi; omega
      have h1 : 2 * (j + 1) = (2 * j) + 2 := by omega
      have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      simpa [h1, h2] using ih j hj

/-- Exact word length of `encodeAugInput G arcs`: `G.n + G.m + 2 * arcs.length + 4`. -/
theorem encodeAugInput_length (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) :
    (encodeAugInput G arcs).length = G.n + G.m + 2 * arcs.length + 4 := by
  simp only [encodeAugInput, List.length_append, encodeCSR_length, List.length_cons,
    flatMap_pair_length]
  omega

/-- Every word of `encodeAugInput G arcs`, and its length, fits any width admitting
`24 * (G.n + G.m + 1)` when `arcs.length ≤ G.m`. -/
theorem inputFits_encodeAugInput (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) {w : ℕ} (hk : arcs.length ≤ G.m)
    (hfit : Fits w (24 * (G.n + G.m + 1))) :
    InputFits w (encodeAugInput G arcs) := by
  have hcsr := G.inputFits_encodeCSR (hfit.of_le (by unfold Graph.wordBound; omega))
  refine ⟨hfit.of_le (by rw [encodeAugInput_length]; omega), fun v hv => ?_⟩
  simp only [encodeAugInput, List.mem_append, List.mem_cons, List.mem_flatMap] at hv
  rcases hv with hv1 | rfl | ⟨e, _, hv2⟩
  · exact hcsr.2 v hv1
  · exact hfit.of_le (by omega)
  · simp only [List.not_mem_nil, or_false] at hv2
    rcases hv2 with rfl | rfl
    · exact hfit.of_le (by have := e.1.isLt; omega)
    · exact hfit.of_le (by have := e.2.isLt; omega)

/-- Reading `arcs.length` and every `(u, v)` pair from
`Memory.State.init (encodeAugInput G arcs)`. -/
theorem init_encodeAugInput_arcs (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) :
    (Memory.State.init (encodeAugInput G arcs)).mem (4 + G.n + G.m) = arcs.length ∧
    ∀ (i : ℕ) (hi : i < arcs.length),
      (Memory.State.init (encodeAugInput G arcs)).mem (5 + G.n + G.m + 2 * i) =
        (arcs[i]'hi).1.val ∧
      (Memory.State.init (encodeAugInput G arcs)).mem (5 + G.n + G.m + 2 * i + 1) =
        (arcs[i]'hi).2.val := by
  have hlen := encodeCSR_length G
  refine ⟨?_, fun i hi => ⟨?_, ?_⟩⟩
  · have ha : 4 + G.n + G.m = (G.n + G.m + 3) + 1 := by omega
    rw [ha]; simp only [Memory.State.init, encodeAugInput, Data.init_mem_succ,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self,
      List.getElem?_cons_zero]
    rfl
  · have ha : 5 + G.n + G.m + 2 * i = (G.n + G.m + 3 + (2 * i + 1)) + 1 := by omega
    rw [ha]; simp only [Memory.State.init, encodeAugInput, Data.init_mem_succ,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ,
      (flatMap_pair_getElem? arcs (fun e => e.1.val) (fun e => e.2.val) i hi).1]
    rfl
  · have ha : 5 + G.n + G.m + 2 * i + 1 = (G.n + G.m + 3 + (2 * i + 1 + 1)) + 1 := by omega
    rw [ha]; simp only [Memory.State.init, encodeAugInput, Data.init_mem_succ,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ,
      (flatMap_pair_getElem? arcs (fun e => e.1.val) (fun e => e.2.val) i hi).2]
    rfl

end InputEncoding

end Papers.arxiv_2207_04321
