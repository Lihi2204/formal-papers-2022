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

public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import Papers.arxiv_2207_04321.WordRAMDFSArb
public import Papers.arxiv_2207_04321.WordRAMAugLoop

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# `O(n m)` Word-RAM Time Bounds for Algorithm 1 (Theorem 2.4) and Augmentation (Lemma 2.5)

This module assembles the linear-time Word-RAM subroutines (`transposeCSRProg`, `dfsArbProg`, and
`augmentLoopProg`) into deterministic, width-blind standard-basis Word-RAM implementations of:

- **Theorem 2.4** (`algorithm1_wordRAM_time`): Algorithm 1 runs in `O(n m)` time on the Word-RAM
  from CSR input `G.encodeCSR` and outputs a strongly biconnected spanning subgraph
  `H ≤ csrDigraph G` with at most `3 (n - 1) ≤ 3 · optSBSS (csrDigraph G)` arcs.
- **Lemma 2.5** (`augmentLoop_wordRAM_time`): given `G` and any strongly connected spanning subgraph
  `H₁` encoded as `encodeAugInput G arcs`, the augmentation loop runs in `O(n m)` time on the
  Word-RAM and adds at most `n - 1` arcs from `G` to obtain a strongly biconnected spanning subgraph
  `H_out` with `H₁ ≤ H_out ≤ csrDigraph G`.

## Main definitions

- `algo1Prog`: end-to-end Word-RAM `Memory.Prog` implementing Algorithm 1.
- `augmentOnlyProg`: standalone Word-RAM `Memory.Prog` implementing Lemma 2.5.

## Main results

- `algorithm1_wordRAM_time`: formalization of Theorem 2.4 on the standard-basis Word-RAM.
- `augmentLoop_wordRAM_time`: formalization of Lemma 2.5 on the standard-basis Word-RAM.
- `wordRAM_nonvacuity`: concrete 3-cycle witness satisfying all hypotheses of both theorems.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty

/-! ### 1. Algorithm 1 End-to-End Word-RAM Program (Theorem 2.4) -/

section Algorithm1WordRAM

/-- Phase 1 + Phase 2 body of Algorithm 1 given an already-allocated `Algo1Ctx`. -/
private def algo1Body (c : Algo1Ctx) : Memory.Prog ℕ := do
  transposeCSRProg c
  let ev1 ← dfsArbProg ((c, (3, 4 + c.n)), (0, 0))
  if ev1 ≤ c.evCap then
    let ev2 ← dfsArbProg ((c, (revOffAddr c 0, revArcAddr c 0)), (1, ev1))
    if ev2 ≤ c.evCap then
      augmentLoopProg (c, ev2)
    else pure ev2
  else pure ev1

/-- End-to-end Word-RAM `Memory.Prog` implementing Algorithm 1 from CSR input `G.encodeCSR`.
Reads `n = mem[1]`, `m = mem[2]`, allocates scratch space at `base = frontier`, runs CSR
transposition, out- and in-arborescence DFS, and the `n`-round augmentation loop, returning
`evCount`. -/
def algo1Prog (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m ← Memory.read 2
  let evCap := 3 * n
  let base ← Memory.allocDirty (algo1Scratch n m evCap)
  if 2 ≤ n ∧ 4 + n + m ≤ base then
    algo1Body ⟨n, m, evCap, 3, 4 + n, base⟩
  else pure 0

private theorem algo1Body_realizes :
    Realizes .exact algo1Body (WordEncoding.encode (α := Algo1Ctx))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => Algo1Fits w c ∧ c.inOff = 3 ∧ c.inArc = 4 + c.n) (fun _ _ => 0) := by
  unfold algo1Body
  realize [transposeCSRProg_realizes, dfsArbProg_realizes, augmentLoopProg_realizes]
  all_goals
    obtain ⟨hfit, hoff, harc⟩ := h
    try exact hfit
    try (rw [algo1End_eq] at *; omega)
    try omega
  all_goals
    apply hfit.2.2.of_le
    rw [algo1Scratch_eq] at *
    omega

private abbrev Algo1Safe (w : ℕ) (_ : Unit) (s : Memory.State) : Prop :=
  let n := s.mem 1
  let m := s.mem 2
  4 + n + m ≤ s.frontier ∧ Fits w (s.frontier + algo1Scratch n m (3 * n) + 16)

private theorem algo1Prog_realizes :
    Realizes .exact algo1Prog (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) Algo1Safe (fun _ _ => 0) := by
  unfold algo1Prog
  realize [algo1Body_realizes]
  all_goals
    obtain ⟨hfr, hfit⟩ := h
    try (simp only [algo1Fits_iff]; exact ⟨by omega, by omega, hfit⟩)
  all_goals
    apply hfit.of_le
    rw [algo1Scratch_eq] at *
    omega

private theorem init_encodeCSR_header (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    (Memory.State.init G.encodeCSR).mem 1 = G.n ∧
    (Memory.State.init G.encodeCSR).mem 2 = G.m ∧
    (Memory.State.init G.encodeCSR).frontier = G.n + G.m + 4 := by
  have h12 := init_mem_one_two G []
  simp only [List.append_nil] at h12
  exact ⟨h12.1, h12.2, by simp [Memory.State.init, encodeCSR_length]⟩

private theorem memoryCost_algo1Prog_le (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hn : 2 ≤ G.n) (hnm : G.n ≤ G.m) :
    memoryCost (algo1Prog ()) (Memory.State.init G.encodeCSR) ≤ 290 * (G.n * G.m + 1) := by
  obtain ⟨h1, h2, hfr⟩ := init_encodeCSR_header G
  set s0 := Memory.State.init G.encodeCSR
  unfold algo1Prog
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    h1, h2, memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
    clientState_allocDirty, hfr]
  let c : Algo1Ctx := ⟨G.n, G.m, 3 * G.n, 3, 4 + G.n, G.n + G.m + 4⟩
  have hcond : 2 ≤ G.n ∧ 4 + G.n + G.m ≤ G.n + G.m + 4 := ⟨hn, by omega⟩
  rw [memoryCost_ite, ite_eq_left hcond]
  have hbody : memoryCost (algo1Body c)
      ⟨s0.mem, G.n + G.m + 4 + algo1Scratch G.n G.m (3 * G.n)⟩ ≤ 280 * (G.n * G.m + 1) := by
    unfold algo1Body
    refine (memoryCost_bind_le (k₂ := 28 * c.n + 22 * c.m + 4 +
        c.n * (39 * c.n + 5 * c.m + 54 * c.evCap + 10))
      (memoryCost_transposeCSRProg_le c _) fun _ t1 => ?_).trans ?_
    · refine (memoryCost_bind_le (k₂ := 14 * c.n + 11 * c.m + 2 +
          c.n * (39 * c.n + 5 * c.m + 54 * c.evCap + 10))
        (memoryCost_dfsArbProg_le c 3 (4 + c.n) 0 0 t1) fun ev1 t2 => ?_).trans (by omega)
      refine memoryCost_ite_le ?_ (by simp)
      refine (memoryCost_bind_le (k₂ := c.n * (39 * c.n + 5 * c.m + 54 * c.evCap + 10))
        (memoryCost_dfsArbProg_le c (revOffAddr c 0) (revArcAddr c 0) 1 ev1 t2)
        fun ev2 t3 => ?_).trans (by omega)
      exact memoryCost_ite_le (memoryCost_augmentLoopProg_le c ev2 t3) (by simp)
    · dsimp only [c]
      nlinarith
  change 1 + (1 + (1 + memoryCost (algo1Body c) _)) ≤ _
  omega

private theorem validHistory_algo1Prog {w : ℕ} (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hfit : Fits w (24 * (G.n + G.m + 1))) :
    (Memory.spec w).ValidHistory (Memory.State.init G.encodeCSR)
      ((Memory.spec w).clientHistory (Memory.State.init G.encodeCSR) (algo1Prog ())) := by
  obtain ⟨h1, h2, hfr⟩ := init_encodeCSR_header G
  have hwf0 : Memory.WellFormed w (Memory.State.init G.encodeCSR) :=
    Memory.wellFormed_init (G.inputFits_encodeCSR (hfit.of_le (by unfold Graph.wordBound; omega)))
      (hfit.of_le (by rw [encodeCSR_length]; omega))
  unfold algo1Prog
  refine validHistory_read_bind (by rw [hfr]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; omega) ?_
  rw [h1, h2]
  have halloc_fit : Fits w ((Memory.State.init G.encodeCSR).frontier +
      algo1Scratch G.n G.m (3 * G.n)) :=
    hfit.of_le (by rw [hfr]; simp only [algo1Scratch_eq]; omega)
  refine validHistory_allocDirty_bind halloc_fit ?_
  rw [hfr]
  let c : Algo1Ctx := ⟨G.n, G.m, 3 * G.n, 3, 4 + G.n, G.n + G.m + 4⟩
  have hcf : Algo1Fits w c := ⟨by dsimp only [c]; omega, by dsimp only [c]; omega,
    hfit.of_le (by simp only [c, algo1Scratch_eq]; omega)⟩
  have hwf1 : Memory.WellFormed w ⟨(Memory.State.init G.encodeCSR).mem,
      G.n + G.m + 4 + algo1Scratch G.n G.m (3 * G.n)⟩ :=
    ⟨hfit.of_le (by simp only [algo1Scratch_eq]; omega), hwf0.2⟩
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold algo1Body
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf1, le_rfl⟩
    (validHistory_transposeCSRProg hcf hwf1 le_rfl) fun h1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) h1
    (validHistory_dfsArbProg hcf (by simp only [algo1End_eq]; omega)
      (by simp only [algo1End_eq]; omega) h1.1 h1.2) fun h2 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) h2
    (validHistory_dfsArbProg hcf
      (by simp only [revOffAddr_eq, algo1End_eq]; omega)
      (by simp only [revArcAddr_eq, algo1End_eq]; omega) h2.1 h2.2) fun h3 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  exact validHistory_augmentLoopProg hcf h3.1 h3.2

private theorem algo1Prog_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hn : 2 ≤ G.n) (hG_sb : IsStronglyBiconnected (csrDigraph G)) :
    let s0 := Memory.State.init G.encodeCSR
    let evF := (Memory.spec 0).clientResult s0 (algo1Prog ())
    let sf := (Memory.spec 0).clientState s0 (algo1Prog ())
    let base := G.n + G.m + 4
    let H := arcListDigraph G.n (fun i => sf.mem (base + i))
      (fun i => sf.mem (base + 3 * G.n + i)) evF
    H ≤ csrDigraph G ∧
    IsStronglyBiconnected H ∧
    evF ≤ 3 * (G.n - 1) ∧
    arcCount H ≤ 3 * (G.n - 1) ∧
    arcCount H ≤ 3 * optSBSS (csrDigraph G) := by
  obtain ⟨h1, h2, hfr⟩ := init_encodeCSR_header G
  have hcsr0 : CSRAt G.adj 3 (4 + G.n) (Memory.State.init G.encodeCSR).mem := by
    simpa using csrAt_init_append G []
  let c : Algo1Ctx := ⟨G.n, G.m, 3 * G.n, 3, 4 + G.n, G.n + G.m + 4⟩
  dsimp only
  unfold algo1Prog
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    h1, h2, clientResult_bind, clientState_bind, clientResult_allocDirty,
    clientState_allocDirty, hfr, ite_eq_left ⟨hn, by omega⟩]
  set s1 : Memory.State :=
    ⟨(Memory.State.init G.encodeCSR).mem, G.n + G.m + 4 + algo1Scratch G.n G.m (3 * G.n)⟩
  unfold algo1Body
  rw [clientResult_bind, clientState_bind]
  set s2 := (Memory.spec 0).clientState s1 (transposeCSRProg c)
  have hrev2 : RevCSRSpec c G s2.mem :=
    transposeCSRProg_spec rfl rfl (by dsimp only [c]; omega) (by dsimp only [c]; omega) hcsr0
  have hs2_pres : ∀ a < revOffAddr c 0, s2.mem a = s1.mem a :=
    fun a ha => preservesAt_transposeCSRProg ha s1
  have hcsr2 : CSRAt G.adj c.inOff c.inArc s2.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hs2_pres _ (by simp only [c, revOffAddr_eq]; omega)]; exact hcsr0.1 u hu
    · have hkm : csrOffset G.adj u.val + k < G.m := by
        have := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
        have hstep : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
          simp [csrOffset_succ]
        change csrOffset G.adj u.val + k < csrOffset G.adj G.n; omega
      rw [hs2_pres _ (by simp only [c, revOffAddr_eq]; omega)]; exact hcsr0.2 u k hk
  rw [clientResult_bind, clientState_bind]
  have hc_cap : c.evCap = 3 * G.n := rfl
  set ev1 := (Memory.spec 0).clientResult s2 (dfsArbProg ((c, (c.inOff, c.inArc)), (0, 0)))
  set s3 := (Memory.spec 0).clientState s2 (dfsArbProg ((c, (c.inOff, c.inArc)), (0, 0)))
  have hout := dfsArbProg_out_spec (c := c) (G := G) (s := s2) (by omega) rfl rfl
    (by dsimp only [c]; omega) (by dsimp only [c]; omega) (by dsimp only [c]; omega) hcsr2
  obtain ⟨hev1_le, hv1, hsub1, hreach_out1⟩ := hout
  change ev1 ≤ G.n - 1 at hev1_le
  have hev1_cap : ev1 ≤ c.evCap := by omega
  rw [ite_eq_left hev1_cap, clientResult_bind, clientState_bind]
  have hs3_pres : ∀ a, a < c.base ∨ (revOffAddr c 0 ≤ a ∧ a < discAddr c 0) →
      s3.mem a = s2.mem a := fun a ha =>
    preservesAt_dfsArbProg
      (ha.elim Or.inl fun h2 => Or.inr (by simp only [revOffAddr_eq] at h2 ⊢; omega))
      (Or.inl (ha.elim (fun h1 => by simp only [discAddr_eq]; omega) fun h2 => h2.2))
      (Or.inl (ha.elim (fun h1 => by simp only [ptrAddr_eq]; omega) fun h2 => by
        simp only [discAddr_eq, ptrAddr_eq] at h2 ⊢; omega))
      (Or.inl (ha.elim (fun h1 => by simp only [stkAddr_eq]; omega) fun h2 => by
        simp only [discAddr_eq, stkAddr_eq] at h2 ⊢; omega)) s2
  have hrev3 : RevCSRSpec c G s3.mem := by
    obtain ⟨h1, h2, hr0, hrm, hrn, hrlt, hradj⟩ := hrev2
    have hro : ∀ u ≤ c.n, s3.mem (revOffAddr c u) = s2.mem (revOffAddr c u) := fun u hu =>
      hs3_pres _ (Or.inr ⟨by simp only [revOffAddr_eq]; omega,
        by simp only [revOffAddr_eq, discAddr_eq]; omega⟩)
    have hra : ∀ p < c.m, s3.mem (revArcAddr c p) = s2.mem (revArcAddr c p) := fun p hp =>
      hs3_pres _ (Or.inr ⟨by simp only [revOffAddr_eq, revArcAddr_eq]; omega,
        by simp only [revArcAddr_eq, discAddr_eq]; omega⟩)
    have hr_le : ∀ u ≤ c.n, s2.mem (revOffAddr c u) ≤ c.m := fun u hu => by
      suffices ∀ a b, a ≤ b → b ≤ c.n → s2.mem (revOffAddr c a) ≤ s2.mem (revOffAddr c b) from
        (this u c.n hu le_rfl).trans (le_of_eq hrn)
      intro a b hab hb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        exact Nat.le_trans (ih (by omega))
          (by simpa only [Nat.add_assoc] using hrm (a + d) (by omega))
    refine ⟨h1, h2, (hro 0 (Nat.zero_le _)).trans hr0,
      fun u hu => by rw [hro u (by omega), hro (u + 1) (by omega)]; exact hrm u hu,
      (hro c.n le_rfl).trans hrn,
      fun p hp => by rw [hra p hp]; exact hrlt p hp,
      fun u w => ?_⟩
    rw [hro w.val (by omega), hro (w.val + 1) (by omega)]
    constructor
    · rintro ⟨p, hp1, hp2, hpval⟩
      have hp_lt : p < c.m := lt_of_lt_of_le hp2 (hr_le (w.val + 1) (by omega))
      exact (hradj u w).mp ⟨p, hp1, hp2, (hra p hp_lt).symm.trans hpval⟩
    · intro huw
      obtain ⟨p, hp1, hp2, hpval⟩ := (hradj u w).mpr huw
      have hp_lt : p < c.m := lt_of_lt_of_le hp2 (hr_le (w.val + 1) (by omega))
      exact ⟨p, hp1, hp2, (hra p hp_lt).trans hpval⟩
  set ev2 := (Memory.spec 0).clientResult s3
    (dfsArbProg ((c, (revOffAddr c 0, revArcAddr c 0)), (1, ev1)))
  set s4 := (Memory.spec 0).clientState s3
    (dfsArbProg ((c, (revOffAddr c 0, revArcAddr c 0)), (1, ev1)))
  have hin := dfsArbProg_in_spec (by omega) (by omega) hrev3 hv1 hsub1
  obtain ⟨hev1_le2, hev2_le, hold12, hv2, hsub2, hreach_in2⟩ := hin
  change ev1 ≤ ev2 at hev1_le2
  change ev2 ≤ ev1 + (G.n - 1) at hev2_le
  have hev2_cap : ev2 ≤ c.evCap := by omega
  rw [ite_eq_left hev2_cap]
  have hs4_base : ∀ a < c.base, s4.mem a = s1.mem a := fun a ha =>
    (preservesAt_dfsArbProg (Or.inl ha) (Or.inl (by simp only [discAddr_eq]; omega))
      (Or.inl (by rw [ptrAddr_eq]; omega)) (Or.inl (by rw [stkAddr_eq]; omega)) s3).trans
      ((hs3_pres a (Or.inl ha)).trans (hs2_pres a (by simp only [revOffAddr_eq]; omega)))
  have hcsr4 : CSRAt G.adj c.inOff c.inArc s4.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hs4_base _ (by dsimp only [c]; omega)]; exact hcsr0.1 u hu
    · have hkm : csrOffset G.adj u.val + k < G.m := by
        have := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
        have hstep : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
          simp [csrOffset_succ]
        change csrOffset G.adj u.val + k < csrOffset G.adj G.n; omega
      rw [hs4_base _ (by dsimp only [c]; omega)]; exact hcsr0.2 u k hk
  have hsc2 : IsStronglyConnected (arcListDigraph G.n (fun i => s4.mem (evSrcAddr c i))
      (fun i => s4.mem (evDstAddr c i)) ev2) := by
    rw [isStronglyConnected_iff]
    intro x y
    have h12_sub : arcListDigraph G.n (fun i => s3.mem (evSrcAddr c i))
        (fun i => s3.mem (evDstAddr c i)) ev1 ≤
        arcListDigraph G.n (fun i => s4.mem (evSrcAddr c i))
          (fun i => s4.mem (evDstAddr c i)) ev2 :=
      arcListDigraph_mono hev1_le2
        (fun i hi => (hold12 i hi).1.symm) (fun i hi => (hold12 i hi).2.symm)
    have hto0 := hreach_in2 hG_sb.isStronglyConnected x
    have hfrom0 := Relation.ReflTransGen.mono (fun _ _ h => h12_sub h) _ _
      (hreach_out1 hG_sb.isStronglyConnected y)
    exact hto0.trans hfrom0
  have haug := augmentLoopProg_spec (ev0 := ev2) hn rfl rfl (by dsimp only [c]; omega)
    (by dsimp only [c]; omega) hcsr4 hG_sb (by omega) hv2 hsub2 hsc2
  obtain ⟨_, hevF_le, _, hH_sub, hH_sb, _, hH_cnt⟩ := haug
  have hopt_lb : G.n ≤ optSBSS (csrDigraph G) := by
    have h := card_le_optSBSS (by simpa using hn) hG_sb
    rwa [Fintype.card_fin] at h
  have hevF_le' : (Memory.spec 0).clientResult s4 (augmentLoopProg (c, ev2)) ≤
      ev2 + (G.n - 1) := hevF_le
  have hcnt_le : arcCount (arcListDigraph G.n
      (fun i => ((Memory.spec 0).clientState s4 (augmentLoopProg (c, ev2))).mem (evSrcAddr c i))
      (fun i => ((Memory.spec 0).clientState s4 (augmentLoopProg (c, ev2))).mem (evDstAddr c i))
      ((Memory.spec 0).clientResult s4 (augmentLoopProg (c, ev2)))) ≤
      (Memory.spec 0).clientResult s4 (augmentLoopProg (c, ev2)) := hH_cnt
  refine ⟨hH_sub, hH_sb, le_trans hevF_le' (by omega),
    le_trans hcnt_le (le_trans hevF_le' (by omega)),
    le_trans hcnt_le (le_trans hevF_le' (by omega))⟩

private theorem algo1ProgWitness :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ frontier : Fin r, ∃ out : Fin 1 → Fin r,
      ∀ w d words, (∀ j : Fin 0, words.getD j.val 0 = WordEncoding.encode (α := Unit) d j) →
        0 ≤ words.length → Fits w (words.length + 1) → InputFits w words →
        Algo1Safe w d (Memory.State.init words) →
        (Memory.spec w).ValidHistory (Memory.State.init words)
          ((Memory.spec w).clientHistory (Memory.State.init words) (algo1Prog d)) →
        ∃ y n, Runs w prog (State.init words) ⟨pc, y⟩ n ∧
          step w prog ⟨pc, y⟩ =
            .halt (WordEncoding.encode (α := ℕ)
              ((Memory.spec w).clientResult (Memory.State.init words) (algo1Prog d)) 0) ∧
          memoryState frontier y =
            (Memory.spec w).clientState (Memory.State.init words) (algo1Prog d) ∧
          (∀ j, y.regs (out j) =
            WordEncoding.encode (α := ℕ)
              ((Memory.spec w).clientResult (Memory.State.init words) (algo1Prog d)) j) ∧
          n + 1 ≤ C * (memoryCost (algo1Prog d) (Memory.State.init words) + 0 + 1) + 1 :=
  algo1Prog_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)

/-- **Theorem 2.4 (Word-RAM `O(n m)` Time Bound for Algorithm 1, `main.tex:266-271`)**:
There exists a single deterministic, width-blind standard-basis Word-RAM program `prog` and a
constant `C` such that on every strongly biconnected CSR digraph `G` with `2 ≤ G.n` and word width
`w` satisfying `Fits w (24 * (G.n + G.m + 1))`, `prog` runs from `State.init G.encodeCSR` in at
most `C * (G.n * G.m + 1)` instructions, halts returning `evCount`, and leaves a strongly
biconnected spanning subgraph `H ≤ csrDigraph G` encoded at `(base, base + 3 * G.n)`
(`base = G.n + G.m + 4`) with `arcCount H ≤ 3 * (G.n - 1) ≤ 3 * optSBSS (csrDigraph G)`. -/
theorem algorithm1_wordRAM_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (G : Cslib.Algorithms.WordRAM.DFS.Graph) (w : ℕ),
        2 ≤ G.n → IsStronglyBiconnected (csrDigraph G) → Fits w (24 * (G.n + G.m + 1)) →
        ∃ y steps evCount,
          Runs w prog (State.init G.encodeCSR) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt evCount ∧
          let base := G.n + G.m + 4
          let H := arcListDigraph G.n (fun i => y.mem (base + i))
            (fun i => y.mem (base + 3 * G.n + i)) evCount
          H ≤ csrDigraph G ∧
          IsStronglyBiconnected H ∧
          evCount ≤ 3 * (G.n - 1) ∧
          arcCount H ≤ 3 * (G.n - 1) ∧
          arcCount H ≤ 3 * optSBSS (csrDigraph G) ∧
          steps + 1 ≤ C * (G.n * G.m + 1) := by
  obtain ⟨r, C0, pc, prog0, hnw, frontier, out, hrun⟩ := algo1ProgWitness
  refine ⟨r, C0 * 292 + 1, pc, stripRand prog0, not_readsWidth_stripRand hnw,
    isRandFree_stripRand prog0, fun G w hn hG_sb hfit => ?_⟩
  obtain ⟨h1, h2, hfr⟩ := init_encodeCSR_header G
  have hsafe : Algo1Safe w () (Memory.State.init G.encodeCSR) := by
    dsimp only [Algo1Safe]; rw [h1, h2, hfr]
    exact ⟨by omega, hfit.of_le (by simp only [algo1Scratch_eq]; omega)⟩
  have hvh := validHistory_algo1Prog G hfit
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hsteps⟩ := hrun w () G.encodeCSR
    (fun j => Fin.elim0 j) (Nat.zero_le _)
    (hfit.of_le (by rw [encodeCSR_length]; omega))
    (G.inputFits_encodeCSR (hfit.of_le (by unfold Graph.wordBound; omega))) hsafe hvh
  have hspec := algo1Prog_spec G hn hG_sb
  have hnm : G.n ≤ G.m := card_le_m_of_isStronglyConnected G hn hG_sb.isStronglyConnected
  have hcost := memoryCost_algo1Prog_le G hn hnm
  have hres_w : (Memory.spec w).clientResult (Memory.State.init G.encodeCSR) (algo1Prog ()) =
      (Memory.spec 0).clientResult (Memory.State.init G.encodeCSR) (algo1Prog ()) :=
    clientResult_width w (algo1Prog ()) (Memory.State.init G.encodeCSR)
  have hst_w : (Memory.spec w).clientState (Memory.State.init G.encodeCSR) (algo1Prog ()) =
      (Memory.spec 0).clientState (Memory.State.init G.encodeCSR) (algo1Prog ()) :=
    clientState_width w (algo1Prog ()) (Memory.State.init G.encodeCSR)
  have hymem : y.mem =
      ((Memory.spec 0).clientState (Memory.State.init G.encodeCSR) (algo1Prog ())).mem := by
    have := congrArg Memory.State.mem (hmem.trans hst_w)
    simpa [memoryState] using this
  have hhalt_eq : WordEncoding.encode (α := ℕ)
      ((Memory.spec w).clientResult (Memory.State.init G.encodeCSR) (algo1Prog ())) 0 =
      (Memory.spec 0).clientResult (Memory.State.init G.encodeCSR) (algo1Prog ()) := by
    rw [hres_w]; rfl
  refine ⟨y, steps, (Memory.spec 0).clientResult (Memory.State.init G.encodeCSR) (algo1Prog ()),
    runs_stripRand hruns, ?_, ?_, ?_, hspec.2.2.1, ?_, ?_, ?_⟩
  · rw [← hhalt_eq]; exact step_stripRand_of_halt hhalt
  · rw [hymem]; exact hspec.1
  · rw [hymem]; exact hspec.2.1
  · rw [hymem]; exact hspec.2.2.2.1
  · rw [hymem]; exact hspec.2.2.2.2
  · have hpos : 1 ≤ G.n * G.m + 1 := Nat.le_add_left 1 _
    nlinarith

end Algorithm1WordRAM

/-! ### 2. Standalone `O(n m)` Augmentation Program (Lemma 2.5) -/

section AugmentOnlyWordRAM

/-- Copy one `(src, dst)` arc pair from `srcBase + 2 * i` into `(evSrc[i], evDst[i])`. -/
private def loadArcStep (d : ((Algo1Ctx × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((c, srcBase), k), i) := d
  let _ ← Memory.read 0
  if i < k ∧ i < c.evCap then
    let u ← Memory.read (srcBase + 2 * i)
    let v ← Memory.read (srcBase + 2 * i + 1)
    Memory.write (evSrcAddr c i) u
    Memory.write (evDstAddr c i) v
    pure (i + 1)
  else pure i

/-- Body of standalone augmentation given `c` and initial arc count `k` stored at `srcBase`. -/
private def augmentOnlyBody (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, srcBase), k) := d
  let _ ← iterate loadArcStep ((c, srcBase), k) k 0
  augmentLoopProg (c, k)

/-- End-to-end Word-RAM `Memory.Prog` implementing Lemma 2.5 from `encodeAugInput G arcs`. -/
def augmentOnlyProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m ← Memory.read 2
  let k ← Memory.read (4 + n + m)
  let evCap := k + n
  let base ← Memory.allocDirty (algo1Scratch n m evCap)
  if 2 ≤ n ∧ 5 + n + m + 2 * k ≤ base then
    augmentOnlyBody ((⟨n, m, evCap, 3, 4 + n, base⟩, 5 + n + m), k)
  else pure 0

private theorem loadArcStep_realizes :
    Realizes .exact loadArcStep (WordEncoding.encode (α := ((Algo1Ctx × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1.1 ∧ d.1.1.2 + 2 * d.1.2 ≤ d.1.1.1.base ∧
        d.1.2 ≤ d.1.1.1.evCap ∧ d.2 ≤ d.1.2) (fun _ _ => 0) := by
  unfold loadArcStep
  realize
  all_goals
    rcases d with ⟨⟨⟨c, srcBase⟩, k⟩, i⟩
    obtain ⟨hfit, hsrc, hk, hi⟩ := h
    apply hfit.2.2.of_le
    dsimp only at *
    rw [algo1Scratch_eq] at *
    omega

private theorem augmentOnlyBody_realizes :
    Realizes .exact augmentOnlyBody (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.1.2 + 2 * d.2 ≤ d.1.1.base ∧ d.2 ≤ d.1.1.evCap)
      (fun _ _ => 0) := by
  unfold augmentOnlyBody
  realize [loadArcStep_realizes, augmentLoopProg_realizes]
  all_goals
    rcases d with ⟨⟨c, srcBase⟩, k⟩
    obtain ⟨hfit, hsrc, hk⟩ := h
    dsimp -failIfUnchanged only at *
    try exact hfit
    try exact hk
  · refine iterationSafe_of_stepInv _ _ w _ (fun _ (i : ℕ) _ => i ≤ k) ?_ (Nat.zero_le _)
    intro _ i _ hi
    refine ⟨⟨hfit, hsrc, hk, hi⟩, ?_⟩
    unfold loadArcStep
    rw [clientResult_bind_read]
    dsimp only
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
        clientResult_bind_write, clientResult_pure]; omega
    · rw [clientResult_pure]; exact hi

private abbrev AugOnlySafe (w : ℕ) (_ : Unit) (s : Memory.State) : Prop :=
  let n := s.mem 1
  let m := s.mem 2
  let k := s.mem (4 + n + m)
  5 + n + m + 2 * k ≤ s.frontier ∧ Fits w (s.frontier + algo1Scratch n m (k + n) + 16)

private theorem augmentOnlyProg_realizes :
    Realizes .exact augmentOnlyProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) AugOnlySafe (fun _ _ => 0) := by
  unfold augmentOnlyProg
  realize [augmentOnlyBody_realizes]
  all_goals
    obtain ⟨hfr, hfit⟩ := h
    try (simp only [algo1Fits_iff]; exact ⟨by omega, by omega, hfit⟩)
    try omega
  all_goals
    apply hfit.of_le
    rw [algo1Scratch_eq] at *
    omega

private theorem init_encodeAugInput_header (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) :
    (Memory.State.init (encodeAugInput G arcs)).mem 1 = G.n ∧
    (Memory.State.init (encodeAugInput G arcs)).mem 2 = G.m ∧
    (Memory.State.init (encodeAugInput G arcs)).mem (4 + G.n + G.m) = arcs.length ∧
    (Memory.State.init (encodeAugInput G arcs)).frontier = G.n + G.m + 2 * arcs.length + 5 := by
  have h12 := init_mem_one_two G (arcs.length :: arcs.flatMap fun e => [e.1.val, e.2.val])
  have harcs := init_encodeAugInput_arcs G arcs
  exact ⟨h12.1, h12.2, harcs.1, by simp [Memory.State.init, encodeAugInput_length]⟩

private theorem memoryCost_augmentOnlyProg_le (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) (hn : 2 ≤ G.n) (hnm : G.n ≤ G.m) (hk : arcs.length ≤ G.m) :
    memoryCost (augmentOnlyProg ()) (Memory.State.init (encodeAugInput G arcs)) ≤
      170 * (G.n * G.m + 1) := by
  obtain ⟨h1, h2, hk0, hfr⟩ := init_encodeAugInput_header G arcs
  set s0 := Memory.State.init (encodeAugInput G arcs)
  unfold augmentOnlyProg
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    h1, h2, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hk0,
    memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty, hfr]
  let c : Algo1Ctx :=
    ⟨G.n, G.m, arcs.length + G.n, 3, 4 + G.n, G.n + G.m + 2 * arcs.length + 5⟩
  have hcond : 2 ≤ G.n ∧ 5 + G.n + G.m + 2 * arcs.length ≤ G.n + G.m + 2 * arcs.length + 5 :=
    ⟨hn, by omega⟩
  rw [memoryCost_ite, ite_eq_left hcond]
  have hstep : ∀ i t, memoryCost (loadArcStep (((c, 5 + G.n + G.m), arcs.length), i)) t ≤ 5 :=
    fun i t => by
      unfold loadArcStep
      refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
      exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp
  have hbody : memoryCost (augmentOnlyBody ((c, 5 + G.n + G.m), arcs.length))
      ⟨s0.mem,
        G.n + G.m + 2 * arcs.length + 5 + algo1Scratch G.n G.m (arcs.length + G.n)⟩ ≤
      165 * (G.n * G.m + 1) := by
    unfold augmentOnlyBody
    refine (memoryCost_bind_le (k₂ := c.n * (39 * c.n + 5 * c.m + 54 * c.evCap + 10))
      (memoryCost_iterate_le_of loadArcStep 5 ((c, 5 + G.n + G.m), arcs.length) hstep
        arcs.length 0 _)
      fun _ t1 => memoryCost_augmentLoopProg_le c arcs.length t1).trans ?_
    dsimp only [c]
    nlinarith
  change 1 + (1 + (1 + (1 + memoryCost (augmentOnlyBody ((c, 5 + G.n + G.m), arcs.length)) _))) ≤ _
  omega

private theorem validHistory_augmentOnlyProg {w : ℕ} (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) (hk : arcs.length ≤ G.m)
    (hfit : Fits w (24 * (G.n + G.m + 1))) :
    (Memory.spec w).ValidHistory (Memory.State.init (encodeAugInput G arcs))
      ((Memory.spec w).clientHistory (Memory.State.init (encodeAugInput G arcs))
        (augmentOnlyProg ())) := by
  obtain ⟨h1, h2, hk0, hfr⟩ := init_encodeAugInput_header G arcs
  have hwf0 : Memory.WellFormed w (Memory.State.init (encodeAugInput G arcs)) :=
    Memory.wellFormed_init (inputFits_encodeAugInput G arcs hk hfit)
      (hfit.of_le (by rw [encodeAugInput_length]; omega))
  unfold augmentOnlyProg
  refine validHistory_read_bind (by rw [hfr]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; omega) ?_
  refine validHistory_read_bind (by rw [h1, h2, hfr]; omega) ?_
  have halloc_fit : Fits w ((Memory.State.init (encodeAugInput G arcs)).frontier +
      algo1Scratch ((Memory.State.init (encodeAugInput G arcs)).mem 1)
        ((Memory.State.init (encodeAugInput G arcs)).mem 2)
        ((Memory.State.init (encodeAugInput G arcs)).mem
          (4 + (Memory.State.init (encodeAugInput G arcs)).mem 1 +
            (Memory.State.init (encodeAugInput G arcs)).mem 2) +
          (Memory.State.init (encodeAugInput G arcs)).mem 1)) := by
    rw [h1, h2, hk0, hfr]; exact hfit.of_le (by simp only [algo1Scratch_eq]; omega)
  refine validHistory_allocDirty_bind halloc_fit ?_
  rw [h1, h2, hk0, hfr]
  let c : Algo1Ctx :=
    ⟨G.n, G.m, arcs.length + G.n, 3, 4 + G.n, G.n + G.m + 2 * arcs.length + 5⟩
  have hcf : Algo1Fits w c := ⟨by dsimp only [c]; omega, by dsimp only [c]; omega,
    hfit.of_le (by simp only [c, algo1Scratch_eq]; omega)⟩
  have hwf1 : Memory.WellFormed w ⟨(Memory.State.init (encodeAugInput G arcs)).mem,
      G.n + G.m + 2 * arcs.length + 5 + algo1Scratch G.n G.m (arcs.length + G.n)⟩ :=
    ⟨hfit.of_le (by simp only [algo1Scratch_eq]; omega), hwf0.2⟩
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold augmentOnlyBody
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf1, le_rfl⟩
    (validHistory_iterate_inv Inv loadArcStep ((c, 5 + G.n + G.m), arcs.length)
      (fun i t ht => ?_) arcs.length 0 ⟨hwf1, le_rfl⟩)
    fun h1 => validHistory_augmentLoopProg hcf h1.1 h1.2
  unfold loadArcStep
  refine validHistory_read_bind
    (by have := ht.2; simp only [c, algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_ite (fun hi => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := ht.2; simp only [c, algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_read_bind
    (by have := ht.2; simp only [c, algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_bind_inv_step (Inv := Inv) ht
    (validHistory_write
      (by have := ht.2; rw [algo1End_eq] at this; simp only [c, evSrcAddr_eq] at this ⊢; omega)
      (ht.1.mem_fits _)) fun ht1 => ?_
  exact validHistory_bind_inv_step (Inv := Inv) ht1
    (validHistory_write
      (by have := ht1.2; rw [algo1End_eq] at this; simp only [c, evDstAddr_eq] at this ⊢; omega)
      (ht.1.mem_fits _)) fun _ => validHistory_pure _ _ _

private theorem augmentOnlyProg_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (arcs : List (Fin G.n × Fin G.n)) (hn : 2 ≤ G.n)
    (hG_sb : IsStronglyBiconnected (csrDigraph G))
    (hloopless : ∀ e ∈ arcs, e.1 ≠ e.2)
    (H_in : Digraph (Fin G.n))
    (hHin_eq : ∀ u v : Fin G.n, H_in.Adj u v ↔ u ≠ v ∧ (u, v) ∈ arcs)
    (hHin_sub : H_in ≤ csrDigraph G) (hHin_sc : IsStronglyConnected H_in) :
    let s0 := Memory.State.init (encodeAugInput G arcs)
    let evF := (Memory.spec 0).clientResult s0 (augmentOnlyProg ())
    let sf := (Memory.spec 0).clientState s0 (augmentOnlyProg ())
    let base := G.n + G.m + 2 * arcs.length + 5
    let evCap := arcs.length + G.n
    let H := arcListDigraph G.n (fun i => sf.mem (base + i))
      (fun i => sf.mem (base + evCap + i)) evF
    H_in ≤ H ∧ H ≤ csrDigraph G ∧
    IsStronglyBiconnected H ∧
    evF ≤ arcs.length + (G.n - 1) ∧
    arcCount H ≤ arcCount H_in + (G.n - 1) := by
  obtain ⟨h1, h2, hk0, hfr⟩ := init_encodeAugInput_header G arcs
  have harcs := init_encodeAugInput_arcs G arcs
  have hcsr0 : CSRAt G.adj 3 (4 + G.n) (Memory.State.init (encodeAugInput G arcs)).mem :=
    csrAt_init_append G _
  let c : Algo1Ctx :=
    ⟨G.n, G.m, arcs.length + G.n, 3, 4 + G.n, G.n + G.m + 2 * arcs.length + 5⟩
  dsimp only
  unfold augmentOnlyProg
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    h1, h2, clientResult_bind_read, clientState_bind_read, hk0,
    clientResult_bind, clientState_bind, clientResult_allocDirty, clientState_allocDirty, hfr,
    ite_eq_left ⟨hn, by omega⟩]
  set s1 : Memory.State :=
    ⟨(Memory.State.init (encodeAugInput G arcs)).mem,
      G.n + G.m + 2 * arcs.length + 5 + algo1Scratch G.n G.m (arcs.length + G.n)⟩
  unfold augmentOnlyBody
  rw [clientResult_bind, clientState_bind]
  let J : ℕ → ℕ → Memory.State → Prop := fun rem idx t =>
    idx + rem = arcs.length ∧
    (∀ a < c.base, t.mem a = s1.mem a) ∧
    (∀ i (hi : i < arcs.length), i < idx →
      t.mem (evSrcAddr c i) = (arcs[i]'hi).1.val ∧
      t.mem (evDstAddr c i) = (arcs[i]'hi).2.val)
  have hload := iterate_invariant_of loadArcStep ((c, 5 + G.n + G.m), arcs.length) J
    (fun rem idx t ⟨hsum, hbase, hcopied⟩ => by
      have hidx : idx < arcs.length := by omega
      have hcond : idx < arcs.length ∧ idx < c.evCap := ⟨hidx, by dsimp only [c]; omega⟩
      unfold loadArcStep
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hcond,
        clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      have hu_eq : t.mem (5 + G.n + G.m + 2 * idx) = (arcs[idx]'hidx).1.val :=
        (hbase _ (by dsimp only [c]; omega)).trans (harcs.2 idx hidx).1
      have hv_eq : t.mem (5 + G.n + G.m + 2 * idx + 1) = (arcs[idx]'hidx).2.val :=
        (hbase _ (by dsimp only [c]; omega)).trans (harcs.2 idx hidx).2
      dsimp only [J]
      refine ⟨by omega, fun a ha => ?_, fun i hi_len hi => ?_⟩
      · rw [Function.update_of_ne (by simp only [evDstAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq]; omega)]
        exact hbase a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by simp only [evDstAddr_eq, evSrcAddr_eq]; omega),
              Function.update_of_ne (by simp only [evSrcAddr_eq]; omega)]
            exact (hcopied i hi_len hlt).1
          · rw [Function.update_of_ne (by simp only [evDstAddr_eq]; omega),
              Function.update_of_ne (by simp only [evSrcAddr_eq, evDstAddr_eq]; omega)]
            exact (hcopied i hi_len hlt).2
        · refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by simp only [evDstAddr_eq, evSrcAddr_eq]; omega),
              Function.update_self]; exact hu_eq
          · rw [Function.update_self]; exact hv_eq)
    (n := arcs.length) (a := 0) (s := s1)
    (⟨Nat.zero_add _, fun _ _ => rfl, fun _ _ hi => by omega⟩)
  set s2 := (Memory.spec 0).clientState s1
    (iterate loadArcStep ((c, 5 + G.n + G.m), arcs.length) arcs.length 0)
  obtain ⟨hidx_eq, hs2_base, hs2_arcs⟩ := hload
  have hcsr2 : CSRAt G.adj c.inOff c.inArc s2.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hs2_base _ (by dsimp only [c]; omega)]; exact hcsr0.1 u hu
    · have hkm : csrOffset G.adj u.val + k < G.m := by
        have := csrOffset_mono G.adj (show u.val + 1 ≤ G.n by omega)
        have hstep : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
          simp [csrOffset_succ]
        change csrOffset G.adj u.val + k < csrOffset G.adj G.n; omega
      rw [hs2_base _ (by dsimp only [c]; omega)]; exact hcsr0.2 u k hk
  have hs2_arcs' : ∀ i (hi : i < arcs.length),
      s2.mem (evSrcAddr c i) = (arcs[i]'hi).1.val ∧
      s2.mem (evDstAddr c i) = (arcs[i]'hi).2.val := fun i hi =>
    hs2_arcs i hi (by omega)
  have hvalid2 : ∀ i < arcs.length, s2.mem (evSrcAddr c i) < G.n ∧ s2.mem (evDstAddr c i) < G.n ∧
      s2.mem (evSrcAddr c i) ≠ s2.mem (evDstAddr c i) := fun i hi => by
    rw [(hs2_arcs' i hi).1, (hs2_arcs' i hi).2]
    exact ⟨(arcs[i]'hi).1.isLt, (arcs[i]'hi).2.isLt,
      fun h => hloopless _ (List.getElem_mem hi) (Fin.ext h)⟩
  have hH2_eq : arcListDigraph G.n (fun i => s2.mem (evSrcAddr c i))
      (fun i => s2.mem (evDstAddr c i)) arcs.length = H_in := by
    ext u v
    rw [arcListDigraph_adj, hHin_eq]
    constructor
    · rintro ⟨hne, i, hi, hs, hd⟩
      rw [(hs2_arcs' i hi).1] at hs; rw [(hs2_arcs' i hi).2] at hd
      have hpair : (u, v) = arcs[i]'hi := Prod.ext (Fin.ext hs.symm) (Fin.ext hd.symm)
      exact ⟨hne, hpair ▸ List.getElem_mem hi⟩
    · rintro ⟨hne, hmem⟩
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      exact ⟨hne, i, hi, (hs2_arcs' i hi).1.trans (congrArg (fun p => p.1.val) heq),
        (hs2_arcs' i hi).2.trans (congrArg (fun p => p.2.val) heq)⟩
  have haug := augmentLoopProg_spec hn rfl rfl (by dsimp only [c]; omega) (by dsimp only [c]; omega)
    hcsr2 hG_sb (by dsimp only [c]; omega) hvalid2
    (by rw [hH2_eq]; exact hHin_sub) (by rw [hH2_eq]; exact hHin_sc)
  rw [hH2_eq] at haug
  obtain ⟨_, hevF_le, hHin_le, hH_sub, hH_sb, hcnt_le, _⟩ := haug
  exact ⟨hHin_le, hH_sub, hH_sb, hevF_le, hcnt_le⟩

private theorem augmentOnlyProgWitness :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ frontier : Fin r, ∃ out : Fin 1 → Fin r,
      ∀ w d words, (∀ j : Fin 0, words.getD j.val 0 = WordEncoding.encode (α := Unit) d j) →
        0 ≤ words.length → Fits w (words.length + 1) → InputFits w words →
        AugOnlySafe w d (Memory.State.init words) →
        (Memory.spec w).ValidHistory (Memory.State.init words)
          ((Memory.spec w).clientHistory (Memory.State.init words) (augmentOnlyProg d)) →
        ∃ y n, Runs w prog (State.init words) ⟨pc, y⟩ n ∧
          step w prog ⟨pc, y⟩ =
            .halt (WordEncoding.encode (α := ℕ)
              ((Memory.spec w).clientResult (Memory.State.init words) (augmentOnlyProg d)) 0) ∧
          memoryState frontier y =
            (Memory.spec w).clientState (Memory.State.init words) (augmentOnlyProg d) ∧
          (∀ j, y.regs (out j) =
            WordEncoding.encode (α := ℕ)
              ((Memory.spec w).clientResult (Memory.State.init words) (augmentOnlyProg d)) j) ∧
          n + 1 ≤ C * (memoryCost (augmentOnlyProg d) (Memory.State.init words) + 0 + 1) + 1 :=
  augmentOnlyProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)

/-- **Lemma 2.5 (Word-RAM `O(n m)` Time Bound for Augmentation, `main.tex:273-279`)**:
There exists a single deterministic, width-blind standard-basis Word-RAM program `prog` and a
constant `C` such that for every strongly biconnected CSR digraph `G` with `2 ≤ G.n`, every
strongly connected spanning subgraph `H_in ≤ csrDigraph G` presented as a list `arcs` of at most
`G.m` loopless arcs, and every word width `w` with `Fits w (24 * (G.n + G.m + 1))`, `prog` runs
from `State.init (encodeAugInput G arcs)` in at most `C * (G.n * G.m + 1)` instructions and
outputs a strongly biconnected spanning subgraph `H_out` with `H_in ≤ H_out ≤ csrDigraph G` and
`arcCount H_out ≤ arcCount H_in + (G.n - 1)`. -/
theorem augmentLoop_wordRAM_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (G : Cslib.Algorithms.WordRAM.DFS.Graph) (arcs : List (Fin G.n × Fin G.n)) (w : ℕ),
        2 ≤ G.n → IsStronglyBiconnected (csrDigraph G) →
        arcs.length ≤ G.m →
        (∀ e ∈ arcs, e.1 ≠ e.2) →
        ∀ (H_in : Digraph (Fin G.n)),
          (∀ u v : Fin G.n, H_in.Adj u v ↔ u ≠ v ∧ (u, v) ∈ arcs) →
          H_in ≤ csrDigraph G → IsStronglyConnected H_in →
          Fits w (24 * (G.n + G.m + 1)) →
        ∃ y steps evCount,
          Runs w prog (State.init (encodeAugInput G arcs)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt evCount ∧
          let base := G.n + G.m + 2 * arcs.length + 5
          let evCap := arcs.length + G.n
          let H_out := arcListDigraph G.n (fun i => y.mem (base + i))
            (fun i => y.mem (base + evCap + i)) evCount
          H_in ≤ H_out ∧
          H_out ≤ csrDigraph G ∧
          IsStronglyBiconnected H_out ∧
          evCount ≤ arcs.length + (G.n - 1) ∧
          arcCount H_out ≤ arcCount H_in + (G.n - 1) ∧
          steps + 1 ≤ C * (G.n * G.m + 1) := by
  obtain ⟨r, C0, pc, prog0, hnw, frontier, out, hrun⟩ := augmentOnlyProgWitness
  refine ⟨r, C0 * 172 + 1, pc, stripRand prog0, not_readsWidth_stripRand hnw,
    isRandFree_stripRand prog0,
    fun G arcs w hn hG_sb hk hll H_in hHin_eq hHin_sub hHin_sc hfit => ?_⟩
  obtain ⟨h1, h2, hk0, hfr⟩ := init_encodeAugInput_header G arcs
  have hsafe : AugOnlySafe w () (Memory.State.init (encodeAugInput G arcs)) := by
    dsimp only [AugOnlySafe]
    rw [h1, h2, hk0, hfr]
    exact ⟨by omega, hfit.of_le (by simp only [algo1Scratch_eq]; omega)⟩
  have hvh := validHistory_augmentOnlyProg G arcs hk hfit
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hsteps⟩ := hrun w () (encodeAugInput G arcs)
    (fun j => Fin.elim0 j) (Nat.zero_le _)
    (hfit.of_le (by rw [encodeAugInput_length]; omega))
    (inputFits_encodeAugInput G arcs hk hfit) hsafe hvh
  have hspec := augmentOnlyProg_spec G arcs hn hG_sb hll H_in hHin_eq hHin_sub hHin_sc
  have hnm : G.n ≤ G.m := card_le_m_of_isStronglyConnected G hn hG_sb.isStronglyConnected
  have hcost := memoryCost_augmentOnlyProg_le G arcs hn hnm hk
  have hres_w : (Memory.spec w).clientResult (Memory.State.init (encodeAugInput G arcs))
      (augmentOnlyProg ()) =
      (Memory.spec 0).clientResult (Memory.State.init (encodeAugInput G arcs))
        (augmentOnlyProg ()) :=
    clientResult_width w (augmentOnlyProg ()) (Memory.State.init (encodeAugInput G arcs))
  have hst_w : (Memory.spec w).clientState (Memory.State.init (encodeAugInput G arcs))
      (augmentOnlyProg ()) =
      (Memory.spec 0).clientState (Memory.State.init (encodeAugInput G arcs))
        (augmentOnlyProg ()) :=
    clientState_width w (augmentOnlyProg ()) (Memory.State.init (encodeAugInput G arcs))
  have hymem : y.mem =
      ((Memory.spec 0).clientState (Memory.State.init (encodeAugInput G arcs))
        (augmentOnlyProg ())).mem := by
    have := congrArg Memory.State.mem (hmem.trans hst_w)
    simpa [memoryState] using this
  have hhalt_eq : WordEncoding.encode (α := ℕ)
      ((Memory.spec w).clientResult (Memory.State.init (encodeAugInput G arcs))
        (augmentOnlyProg ())) 0 =
      (Memory.spec 0).clientResult (Memory.State.init (encodeAugInput G arcs))
        (augmentOnlyProg ()) := by
    rw [hres_w]; rfl
  refine ⟨y, steps, (Memory.spec 0).clientResult (Memory.State.init (encodeAugInput G arcs))
      (augmentOnlyProg ()),
    runs_stripRand hruns, ?_, ?_, ?_, ?_, hspec.2.2.2.1, ?_, ?_⟩
  · rw [← hhalt_eq]; exact step_stripRand_of_halt hhalt
  · rw [hymem]; exact hspec.1
  · rw [hymem]; exact hspec.2.1
  · rw [hymem]; exact hspec.2.2.1
  · rw [hymem]; exact hspec.2.2.2.2
  · have hpos : 1 ≤ G.n * G.m + 1 := Nat.le_add_left 1 _
    nlinarith

end AugmentOnlyWordRAM

/-! ### 3. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete directed 3-cycle in `Cslib.Algorithms.WordRAM.DFS.Graph` format. -/
private def k3CSRGraph : Cslib.Algorithms.WordRAM.DFS.Graph where
  n := 3
  adj u := [⟨(u.val + 1) % 3, Nat.mod_lt _ (by omega)⟩]

/-- Joint non-vacuity witness for `algorithm1_wordRAM_time` (Theorem 2.4) and
`augmentLoop_wordRAM_time` (Lemma 2.5): the directed 3-cycle at word width `w = 16` satisfies
every hypothesis of both theorems simultaneously. -/
theorem wordRAM_nonvacuity :
    ∃ (G : Cslib.Algorithms.WordRAM.DFS.Graph) (arcs : List (Fin G.n × Fin G.n)) (w : ℕ)
      (H_in : Digraph (Fin G.n)),
      2 ≤ G.n ∧ IsStronglyBiconnected (csrDigraph G) ∧
      arcs.length ≤ G.m ∧ (∀ e ∈ arcs, e.1 ≠ e.2) ∧
      (∀ u v : Fin G.n, H_in.Adj u v ↔ u ≠ v ∧ (u, v) ∈ arcs) ∧
      H_in ≤ csrDigraph G ∧ IsStronglyConnected H_in ∧
      Fits w (24 * (G.n + G.m + 1)) := by
  let arcs : List (Fin k3CSRGraph.n × Fin k3CSRGraph.n) :=
    [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
     (⟨2, by decide⟩, ⟨0, by decide⟩)]
  have hm : k3CSRGraph.m = 3 := rfl
  have hsc : IsStronglyConnected (csrDigraph k3CSRGraph) := by
    rw [isStronglyConnected_iff]
    intro u v
    have h01 : (csrDigraph k3CSRGraph).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      rw [csrDigraph_adj]; decide
    have h12 : (csrDigraph k3CSRGraph).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      rw [csrDigraph_adj]; decide
    have h20 : (csrDigraph k3CSRGraph).Adj ⟨2, by decide⟩ ⟨0, by decide⟩ := by
      rw [csrDigraph_adj]; decide
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact .refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact (Relation.ReflTransGen.single h20).tail h01
    · exact .refl
  have hbi : IsBiconnected (underlyingGraph (csrDigraph k3CSRGraph)) := by
    have : Nonempty (Fin k3CSRGraph.n) := ⟨⟨0, by decide⟩⟩
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨a, b, hac, hbc, _, hall⟩
    have hadj : ∀ x y : Fin k3CSRGraph.n, x ≠ y →
        (underlyingGraph (csrDigraph k3CSRGraph)).Adj x y := by
      intro x y hxy
      rw [underlyingGraph_adj, csrDigraph_adj, csrDigraph_adj]
      fin_cases x <;> fin_cases y <;> (try exact absurd rfl hxy) <;>
        exact (by decide)
    by_cases hab : a = b
    · subst hab
      have hmem := hall (.nil : (underlyingGraph (csrDigraph k3CSRGraph)).Walk a a)
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
      exact hac hmem.symm
    · have hmem := hall (.cons (hadj a b hab) .nil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hac rfl
      · exact hbc rfl
  refine ⟨k3CSRGraph, arcs, 16, csrDigraph k3CSRGraph, by decide,
    isStronglyBiconnected_iff.mpr ⟨hsc, hbi⟩, by simp [arcs, hm],
    by intro e he; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl <;> decide,
    fun u v => ?_, le_rfl, hsc, ?_⟩
  · rw [csrDigraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  · change 24 * (3 + 3 + 1) < 2 ^ 16
    omega

end NonVacuity

end Papers.arxiv_2207_04321
