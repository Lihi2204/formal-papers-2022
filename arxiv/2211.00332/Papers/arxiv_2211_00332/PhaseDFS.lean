module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Inoue, Naoki Kitamura, Taisuke
   Izumi, Toshimitsu Masuzawa, "Computational Power of a Single Oblivious Mobile Agent in
   Two-Edge-Connected Graphs", arXiv:2211.00332, https://arxiv.org/abs/2211.00332. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00332.DFSTrajectory

/-!
# Phase Correctness Criteria, Local Computation, and DFS Phase

Formalizes Definition 6 (`def:correctness`) and Lemma 1 (`lem:dfs`) of
Taichi Inoue, Naoki Kitamura, Taisuke Izumi, and Toshimitsu Masuzawa,
*Computational Power of a Single Oblivious Mobile Agent in Two-Edge-Connected Graphs*
(`arXiv:2211.00332`).

## Main definitions

* `Papers.arxiv_2211_00332.LocalCompPost`, `DfsPhasePost`, `CleanUpPhasePost`,
  `TransMemPhasePost`, `MoveResetPhasePost`: phase correctness postconditions of Definition 6
  (`def:correctness`).
* `Papers.arxiv_2211_00332.ItcCycleOriented`: cyclic `cld`/`par` orientation predicate on the
  Information Transfer Cycle (ITC).
* `Papers.arxiv_2211_00332.DfsPhaseInv`: step-by-step synchronization invariant between
  `simAlg Astar` and the centralized DFS `dfsRun`.

## Main results

* `Papers.arxiv_2211_00332.stepConfig_simAlg_move`, `stepConfig_simAlg_halt`: exact single-step
  reduction of `simAlg Astar` on well-encoded configurations.
* `Papers.arxiv_2211_00332.localComp_phase_correct`: correctness of `LocalComp()` (Def. 6).
* `Papers.arxiv_2211_00332.dfs_phase_correct`: correctness of the DFS Phase (Lemma 1, `lem:dfs`).
-/

public section

namespace Papers.arxiv_2211_00332

open SimpleGraph Cslib.Distributed.LocalGraph

/-! ### Single-step execution lemmas for `simAlg Astar` -/

section SimStep

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

omit [DecidableEq V] in
/-- Decoding a well-encoded node storage produces a value with `InRange B` and `svars.length ≤ lam`.
-/
theorem decodeStorage_wellEncoded {C : Config V} {B lam : ℕ}
    (hwell : IsWellEncodedConfig C B lam) (u : V) :
    (decodeStorage (C.storage u)).InRange B ∧
      (decodeStorage (C.storage u)).svars.length ≤ lam := by
  obtain ⟨st, hst, hrange, hlen⟩ := hwell u
  rw [hst, decodeStorage_encodeStorage hrange.nonNegShift]
  exact ⟨hrange, hlen⟩

/-- Single moving step of `simAlg Astar` from a well-encoded configuration when `mainStep` returns
a valid port `p : Fin (G.degree C.loc)` and an in-range updated storage. -/
theorem stepConfig_simAlg_move (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C : Config V} {B lam : ℕ} (hwell : IsWellEncodedConfig C B lam)
    (p : Fin (G.degree C.loc))
    (hp : (mainStep Astar (G.degree C.loc) C.entryPort (decodeStorage (C.storage C.loc))).1 =
      (p.val : ℤ))
    (hrange :
      (mainStep Astar (G.degree C.loc) C.entryPort
        (decodeStorage (C.storage C.loc))).2.InRange B)
    (hlen :
      (mainStep Astar (G.degree C.loc) C.entryPort
        (decodeStorage (C.storage C.loc))).2.svars.length ≤ lam) :
    let u := C.loc
    let st' := (mainStep Astar (G.degree u) C.entryPort (decodeStorage (C.storage u))).2
    let C' := stepConfig N (simAlg Astar) C
    C' = { storage := Function.update C.storage u (encodeStorage st')
           mem := false
           entryPort := (revPort N u p).val
           loc := portTarget N u p } ∧
    decodeStorage (C'.storage u) = st' ∧
    (∀ w, w ≠ u → C'.storage w = C.storage w) ∧
    IsWellEncodedConfig C' B lam := by
  rcases C with ⟨storage, mem, entryPort, u⟩
  dsimp only at hwell p hp hrange hlen ⊢
  set res := mainStep Astar (G.degree u) entryPort (decodeStorage (storage u))
  have hp_lt : p.val < G.degree u := p.isLt
  have hvalid : 0 ≤ res.1 ∧ res.1 < (G.degree u : ℤ) := by
    rw [hp]; omega
  have hC' : stepConfig N (simAlg Astar) ⟨storage, mem, entryPort, u⟩ =
      { storage := Function.update storage u (encodeStorage res.2)
        mem := false
        entryPort := (revPort N u p).val
        loc := portTarget N u p } := by
    have htr : ((simAlg Astar).trans (G.degree u) entryPort (storage u) mem).1 = (p.val : ℤ) := by
      simpa using hp
    simpa [res] using stepConfig_of_move N (simAlg Astar) ⟨storage, mem, entryPort, u⟩ p htr
  refine ⟨hC', ?_, ?_, ?_⟩
  · rw [hC']
    dsimp only
    rw [Function.update_self, decodeStorage_encodeStorage hrange.nonNegShift]
  · intro w hw
    rw [hC']
    dsimp only
    exact Function.update_of_ne hw _ _
  · intro w
    rw [hC']
    dsimp only
    by_cases hwu : w = u
    · subst hwu
      rw [Function.update_self]
      exact ⟨res.2, rfl, hrange, hlen⟩
    · rw [Function.update_of_ne hwu]
      exact hwell w

/-- Single halting step of `simAlg Astar` when `mainStep` returns `-1`: the configuration is
unchanged. -/
theorem stepConfig_simAlg_halt (N : PortNumbering G) (Astar : MobileAgentAlg) (C : Config V)
    (hhalt : (mainStep Astar (G.degree C.loc) C.entryPort
      (decodeStorage (C.storage C.loc))).1 = -1) :
    stepConfig N (simAlg Astar) C = C := by
  apply stepConfig_of_halt N (simAlg Astar) C
  rw [simAlg_trans]
  dsimp only
  rw [hhalt]
  omega

end SimStep

/-! ### Phase correctness predicates (Definition 6, `def:correctness`) -/

section PhaseDefinitions

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Postcondition of the Local Computation Phase (Definition 6). -/
@[expose] def LocalCompPost (Astar : MobileAgentAlg) (G : SimpleGraph V) [G.LocallyFinite]
    (C C' : Config V) : Prop :=
  let s := C.loc
  let st := decodeStorage (C.storage s)
  let st' := decodeStorage (C'.storage s)
  let res := Astar.trans (G.degree s) st.spin st.svars st.smem
  st'.spout = res.1 ∧ st'.svars = res.2.1 ∧ st'.smem = res.2.2 ∧ C'.IsValid G

/-- Postcondition of the DFS Phase (Definition 6, items 1–3). -/
@[expose] def DfsPhasePost [DecidableEq V] [Nontrivial V] [Finite V]
    (hG : G.IsEdgeConnected 2) (N : PortNumbering G)
    (s : V) (p₀ : Fin (G.degree s)) (stInit : SimStorage) (C_dfs : Config V) : Prop :=
  (∀ u, (decodeStorage (C_dfs.storage u)).sim = false ∧
    (decodeStorage (C_dfs.storage u)).smemupd = false) ∧
  (∀ u, (decodeStorage (C_dfs.storage u)).dfsstat =
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat) ∧
  (let stS := decodeStorage (C_dfs.storage s)
   stS.spout = stInit.spout ∧ stS.svars = stInit.svars ∧ stS.smem = stInit.smem)

/-- Cyclic orientation of the ITC list `itc` stored in `cld` and `par` of `C`. -/
@[expose] def ItcCycleOriented (N : PortNumbering G) (itc : List V) (C : Config V) : Prop :=
  3 ≤ itc.length ∧ itc.Nodup ∧
  ∀ (i : ℕ) (hi : i < itc.length),
    let u := itc[i]
    let st := decodeStorage (C.storage u)
    ∃ (hcld : 0 ≤ st.cld ∧ st.cld < (G.degree u : ℤ))
      (hpar : 0 ≤ st.par ∧ st.par < (G.degree u : ℤ)),
      portTarget N u ⟨st.cld.toNat, by omega⟩ =
        itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega)) ∧
      portTarget N u ⟨st.par.toNat, by omega⟩ =
        itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) ∧
      st.par ≠ st.cld

/-- Postcondition of the Clean-up Phase (Definition 6, items 1–3). -/
@[expose] def CleanUpPhasePost (N : PortNumbering G) (itc : List V) (s : V)
    (stInit : SimStorage) (C_cu : Config V) : Prop :=
  (∀ u, u ∈ itc →
    (decodeStorage (C_cu.storage u)).dfsstat = 0 ∧
    (decodeStorage (C_cu.storage u)).sim = true ∧
    (decodeStorage (C_cu.storage u)).smemupd = false) ∧
  (∀ u, u ∈ itc →
    let st := decodeStorage (C_cu.storage u)
    ∃ (hp : 0 ≤ st.par ∧ st.par < (G.degree u : ℤ))
      (hc : 0 ≤ st.cld ∧ st.cld < (G.degree u : ℤ)),
      let x := portTarget N u ⟨st.par.toNat, by omega⟩
      let y := portTarget N u ⟨st.cld.toNat, by omega⟩
      x ∈ itc ∧ y ∈ itc ∧
      ∃ (hcx : 0 ≤ (decodeStorage (C_cu.storage x)).cld ∧
          (decodeStorage (C_cu.storage x)).cld < (G.degree x : ℤ)),
        portTarget N x ⟨(decodeStorage (C_cu.storage x)).cld.toNat, by omega⟩ = u) ∧
  (∀ u, u ∉ itc → IsLegalStorage (decodeStorage (C_cu.storage u))) ∧
  (let stS := decodeStorage (C_cu.storage s)
   stS.spout = stInit.spout ∧ stS.svars = stInit.svars ∧ stS.smem = stInit.smem)

/-- Postcondition of the Memory Transfer Phase (Definition 6, items 1–2). -/
@[expose] def TransMemPhasePost (itc : List V) (s : V) (stInit : SimStorage) (C_tm : Config V) :
    Prop :=
  (∀ u, u ∈ itc →
    (decodeStorage (C_tm.storage u)).dfsstat = 0 ∧
    (decodeStorage (C_tm.storage u)).sim = true ∧
    (decodeStorage (C_tm.storage u)).smemupd = true ∧
    (decodeStorage (C_tm.storage u)).smem = (decodeStorage (C_tm.storage s)).smem) ∧
  (∀ u, u ∉ itc → IsLegalStorage (decodeStorage (C_tm.storage u))) ∧
  (let stS := decodeStorage (C_tm.storage s)
   stS.spout = stInit.spout ∧ stS.svars = stInit.svars ∧ stS.smem = stInit.smem)

/-- Postcondition of the Move-and-Reset Phase (Definition 6, items 1–3). -/
@[expose] def MoveResetPhasePost (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (smemVal : Bool) (C_mr : Config V) : Prop :=
  IsLegalConfig C_mr ∧
  C_mr.loc = portTarget N s p₀ ∧
  (decodeStorage (C_mr.storage (portTarget N s p₀))).spin = ((revPort N s p₀).val : ℤ) ∧
  (decodeStorage (C_mr.storage (portTarget N s p₀))).smem = smemVal

/-- Correctness of the Local Computation Phase (`LocalComp()`, Definition 6). -/
theorem localComp_phase_correct [DecidableEq V] (Astar : MobileAgentAlg)
    {C : Config V} {B lam : ℕ}
    (hvalidC : C.IsValid G)
    (hwell : IsWellEncodedConfig C B lam)
    (hvalidA : Astar.IsValid)
    (hboundA : Astar.UsesStorageBound lam)
    (hdeg : 0 < G.degree C.loc) (hB : G.degree C.loc ≤ B)
    (hspin : (simGamma.apply C).IsValid G) :
    let stLC := localCompStorage Astar (G.degree C.loc) (decodeStorage (C.storage C.loc))
    let C' : Config V := { C with storage := Function.update C.storage C.loc (encodeStorage stLC) }
    LocalCompPost Astar G C C' ∧ stLC.InRange B ∧ stLC.svars.length ≤ lam := by
  set s := C.loc
  set st := decodeStorage (C.storage s)
  have ⟨hrange, hlen⟩ := decodeStorage_wellEncoded hwell s
  have hspin' : -1 ≤ st.spin ∧ st.spin < (G.degree s : ℤ) := hspin
  have hres_valid := hvalidA (G.degree s) st.spin st.svars st.smem hdeg hspin'.1 hspin'.2
  have hres_len := hboundA.2.2 (G.degree s) st.spin st.svars st.smem hdeg hspin'.1 hspin'.2 hlen
  have hlc_range : (localCompStorage Astar (G.degree s) st).InRange B := by
    rcases hrange with ⟨h1, _, h3, h4, h5, h6⟩
    exact SimStorage.inRange_of_bounds h1
      ⟨hres_valid.1, by simp only [localCompStorage_spout]; omega⟩ h3 h4 h5 h6
  refine ⟨?_, hlc_range, hres_len⟩
  dsimp only [LocalCompPost]
  rw [Function.update_self, decodeStorage_encodeStorage hlc_range.nonNegShift]
  exact ⟨rfl, rfl, rfl, hvalidC⟩

end PhaseDefinitions

/-! ### Lemma 1: Correctness of the DFS Phase (`lem:dfs`) -/

section DfsPhase

variable {V : Type*} [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Step-by-step synchronization invariant between the simulator execution `C_k` and the centralized
DFS state `dfsRun N s p₀ k` for `1 ≤ k ≤ M`. -/
structure DfsPhaseInv (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (C_init : Config V) (stLC : SimStorage) (B lam k : ℕ) (C_k : Config V) : Prop where
  /-- Current location agrees with the centralized DFS. -/
  loc_eq : C_k.loc = (dfsRun N s p₀ k).loc
  /-- Current entry port agrees with the centralized DFS. -/
  entry_eq : C_k.entryPort = ((dfsRun N s p₀ k).entryPort : ℤ)
  /-- Every node storage remains canonically encoded within range `[-1, B]` and `svars ≤ lam`. -/
  well : IsWellEncodedConfig C_k B lam
  /-- Every node keeps `sim = false` throughout the DFS phase. -/
  sim_false : ∀ u, (decodeStorage (C_k.storage u)).sim = false
  /-- Every node keeps `smemupd = false` throughout the DFS phase. -/
  smemupd_false : ∀ u, (decodeStorage (C_k.storage u)).smemupd = false
  /-- Only `s` has `sloc = true`. -/
  sloc_eq : ∀ u, (decodeStorage (C_k.storage u)).sloc = decide (u = s)
  /-- `dfsstat` matches `dfsRun` at every vertex. -/
  dfsstat_eq : ∀ u, (decodeStorage (C_k.storage u)).dfsstat =
    ((dfsRun N s p₀ k).node u).dfsstat
  /-- `cld` matches `dfsRun` at every visited vertex. -/
  cld_eq : ∀ u, ((dfsRun N s p₀ k).node u).dfsstat ≠ 0 →
    (decodeStorage (C_k.storage u)).cld = (((dfsRun N s p₀ k).node u).cld : ℤ)
  /-- `par` matches `dfsRun` at every visited non-root vertex. -/
  par_eq : ∀ u, u ≠ s → ((dfsRun N s p₀ k).node u).dfsstat ≠ 0 →
    (decodeStorage (C_k.storage u)).par = (((dfsRun N s p₀ k).node u).par : ℤ)
  /-- `lastin` matches `dfsRun` at every visited non-root vertex. -/
  lastin_eq : ∀ u, u ≠ s → ((dfsRun N s p₀ k).node u).dfsstat ≠ 0 →
    (decodeStorage (C_k.storage u)).lastin = (((dfsRun N s p₀ k).node u).lastin : ℤ)
  /-- `lastout` matches `dfsRun` at every visited vertex. -/
  lastout_eq : ∀ u, ((dfsRun N s p₀ k).node u).dfsstat ≠ 0 →
    (decodeStorage (C_k.storage u)).lastout = (((dfsRun N s p₀ k).node u).lastout : ℤ)
  /-- Simulated storage `svars` equals `stLC.svars` at `s` and is unchanged elsewhere. -/
  svars_eq : ∀ u, (decodeStorage (C_k.storage u)).svars =
    if u = s then stLC.svars else (decodeStorage (C_init.storage u)).svars
  /-- Local computation outputs `(spout, smem, spin)` at `s` remain intact. -/
  s_preserved :
    (decodeStorage (C_k.storage s)).spout = stLC.spout ∧
    (decodeStorage (C_k.storage s)).smem = stLC.smem ∧
    (decodeStorage (C_k.storage s)).spin = stLC.spin

omit [Nontrivial V] in
private theorem dfsPhaseInv_step1 (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C : Config V} {B lam : ℕ} {s : V} (p₀ : Fin (G.degree s))
    (hloc : C.loc = s) (hlegal : IsLegalConfig C) (hvalidC : C.IsValid G)
    (hwell : IsWellEncodedConfig C B lam) (hB : ∀ u, G.degree u ≤ B)
    (hvalidA : Astar.IsValid) (hboundA : Astar.UsesStorageBound lam)
    (hspin : (simGamma.apply C).IsValid G)
    (hp₀ : (localCompStorage Astar (G.degree s) (decodeStorage (C.storage s))).spout =
      (p₀.val : ℤ)) :
    DfsPhaseInv N s p₀ C (localCompStorage Astar (G.degree s) (decodeStorage (C.storage s)))
      B lam 1 (exec N (simAlg Astar) C 1) := by
  rcases C with ⟨storage, mem, entryPort, loc⟩
  dsimp only at hloc
  cases hloc
  let C : Config V := ⟨storage, mem, entryPort, s⟩
  set st0 := decodeStorage (storage s)
  set stLC := localCompStorage Astar (G.degree s) st0
  have hdeg : 0 < G.degree s := Nat.lt_of_le_of_lt (Nat.zero_le _) p₀.isLt
  have ⟨_, hlc_range, hlc_len⟩ :=
    localComp_phase_correct (C := C) Astar hvalidC hwell hvalidA hboundA hdeg (hB s) hspin
  have hleg_s : IsLegalStorage st0 := hlegal.1 s
  have hsloc_s : st0.sloc = true := hlegal.2.1
  have hmain : mainStep Astar (G.degree s) entryPort st0 =
      ((p₀.val : ℤ),
        { stLC with
          dfsstat := 1, cld := (p₀.val : ℤ),
          lastin := entryPort, lastout := (p₀.val : ℤ) }) := by
    rw [mainStep_of_dfsstat_zero_sloc Astar (G.degree s) entryPort hleg_s.2.2 hleg_s.1
      hleg_s.2.1 hsloc_s]
    have hsloc_lc : stLC.sloc = true := hsloc_s
    rw [dfsStep_of_sloc (G.degree s) entryPort hsloc_lc, hp₀]
  have hrange1 : (mainStep Astar (G.degree s) entryPort st0).2.InRange B := by
    rw [hmain]
    rcases hlc_range with ⟨h1, h2, h3, _, _, _⟩
    have hBs := hB s
    have hvc : -1 ≤ entryPort ∧ entryPort < (G.degree s : ℤ) := hvalidC
    have hp_lt := p₀.isLt
    exact SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩
      ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  have hlen1 : (mainStep Astar (G.degree s) entryPort st0).2.svars.length ≤ lam := by
    rw [hmain]; exact hlc_len
  have hp1 : (mainStep Astar (G.degree s) entryPort st0).1 = (p₀.val : ℤ) := by
    rw [hmain]
  obtain ⟨hC1, hdec_s, hother, hwell1⟩ :=
    stepConfig_simAlg_move (C := C) N Astar hwell p₀ hp1 hrange1 hlen1
  have hst1_s : decodeStorage ((exec N (simAlg Astar) C 1).storage s) =
      { stLC with
        dfsstat := 1, cld := (p₀.val : ℤ),
        lastin := entryPort, lastout := (p₀.val : ℤ) } := by
    rw [exec_succ, exec_zero, hdec_s, hmain]
  have hst1_ne : ∀ u, u ≠ s →
      decodeStorage ((exec N (simAlg Astar) C 1).storage u) = decodeStorage (C.storage u) := by
    intro u hu
    rw [exec_succ, exec_zero, hother u hu]
  have hrun1 := dfsRun_one_eq N s p₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exec_succ, exec_zero, hC1, hrun1]
  · rw [exec_succ, exec_zero, hC1, hrun1]
  · rw [exec_succ, exec_zero]; exact hwell1
  · intro u
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; exact hleg_s.2.1
    · rw [hst1_ne u hu]; exact (hlegal.1 u).2.1
  · intro u
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; exact hleg_s.2.2
    · rw [hst1_ne u hu]; exact (hlegal.1 u).2.2
  · intro u
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; simpa [stLC] using hsloc_s
    · rw [hst1_ne u hu, hlegal.2.2 u hu]; simp [hu]
  · intro u
    rw [hrun1]; dsimp only
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; simp
    · rw [hst1_ne u hu, Function.update_of_ne hu]; exact (hlegal.1 u).1
  · intro u hne
    rw [hrun1] at hne ⊢; dsimp only at hne ⊢
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; simp
    · rw [Function.update_of_ne hu] at hne; exact absurd rfl hne
  · intro u hus hne
    rw [hrun1] at hne; dsimp only at hne
    rw [Function.update_of_ne hus] at hne
    exact absurd rfl hne
  · intro u hus hne
    rw [hrun1] at hne; dsimp only at hne
    rw [Function.update_of_ne hus] at hne
    exact absurd rfl hne
  · intro u hne
    rw [hrun1] at hne ⊢; dsimp only at hne ⊢
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; simp
    · rw [Function.update_of_ne hu] at hne; exact absurd rfl hne
  · intro u
    by_cases hu : u = s
    · subst hu; rw [hst1_s]; simp
    · rw [hst1_ne u hu]; simp [C, hu]
  · rw [hst1_s]; exact ⟨rfl, rfl, rfl⟩

private theorem dfsPhaseInv_step [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C : Config V} {stLC : SimStorage} {B lam k : ℕ} {s : V} (p₀ : Fin (G.degree s))
    (hB : ∀ u, G.degree u ≤ B)
    (hk1 : 1 ≤ k) (hkM : k < dfsTermTime hG N s p₀)
    (hinv : DfsPhaseInv N s p₀ C stLC B lam k (exec N (simAlg Astar) C k)) :
    DfsPhaseInv N s p₀ C stLC B lam (k + 1) (exec N (simAlg Astar) C (k + 1)) := by
  set Ck := exec N (simAlg Astar) C k
  set u := (dfsRun N s p₀ k).loc
  set ep := (dfsRun N s p₀ k).entryPort
  set nu := (dfsRun N s p₀ k).node u
  set st := decodeStorage (Ck.storage u)
  have hloc_u : Ck.loc = u := hinv.loc_eq
  have hep_u : Ck.entryPort = (ep : ℤ) := hinv.entry_eq
  have hu_ne_s : u ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hk1 hkM
  have hdu : 2 ≤ G.degree u := two_le_degree_of_isEdgeConnected hG u
  obtain ⟨stack, isModeB, invDfs⟩ := dfsRun_inv_at hG N s p₀ hk1 (le_of_lt hkM)
  obtain ⟨hout_lt, hdfs_step⟩ := dfsRun_step_eq hG N s p₀ hkM
  have hep_lt : ep < G.degree u := invDfs.entry_lt
  have hsim_u : st.sim = false := hinv.sim_false u
  have hupd_u : st.smemupd = false := hinv.smemupd_false u
  have hsloc_u : st.sloc = false := by rw [hinv.sloc_eq u]; simp [hu_ne_s]
  have hstat_u : st.dfsstat = nu.dfsstat := hinv.dfsstat_eq u
  have hwe_u := decodeStorage_wellEncoded hinv.well u
  have hrange_u : st.InRange B := hwe_u.1
  have hlen_u : st.svars.length ≤ lam := hwe_u.2
  have hmain_eq_dfs :
      mainStep Astar (G.degree u) (ep : ℤ) st = dfsStep (G.degree u) (ep : ℤ) st := by
    by_cases hpos : 0 < st.dfsstat.val
    · have hne0 : nu.dfsstat ≠ 0 := by
        intro h0; rw [hstat_u, h0] at hpos; omega
      have hpar_eq : st.par = (nu.par : ℤ) := hinv.par_eq u hu_ne_s hne0
      have hep_ne_par : ep ≠ nu.par := by
        cases isModeB with
        | false => exact (dfsInv_modeF_old_ports invDfs hu_ne_s hne0).1
        | true =>
          have hm := invDfs.mode_spec
          simp only [↓reduceIte] at hm
          have hmem : (dfsRun N s p₀ k).loc ∈ stack := hm.1.symm ▸ List.head_mem invDfs.stack_ne
          have hb := invDfs.active_bounds _ hmem hu_ne_s
          have hep_eq : ep = nu.cld := hm.2.2.1
          rw [hep_eq]
          exact hb.2.2
      have hne_z : (ep : ℤ) ≠ st.par := by rw [hpar_eq]; exact_mod_cast hep_ne_par
      exact mainStep_of_dfsstat_pos_dfs Astar (G.degree u) (ep : ℤ) hupd_u hpos hsim_u hne_z hsloc_u
    · have h0 : st.dfsstat = 0 := Fin.ext (by omega)
      exact mainStep_of_dfsstat_zero_not_sloc Astar (G.degree u) (ep : ℤ) hupd_u h0 hsim_u hsloc_u
  set resL := dfsLocalStep (G := G) s p₀ u (G.degree u) ep nu
  set resS := dfsStep (G.degree u) (ep : ℤ) st
  have hmatch :
      resS.1 = (resL.1 : ℤ) ∧
      resS.2.sim = false ∧ resS.2.smemupd = false ∧ resS.2.sloc = false ∧
      resS.2.dfsstat = resL.2.dfsstat ∧
      resS.2.cld = (resL.2.cld : ℤ) ∧
      resS.2.par = (resL.2.par : ℤ) ∧
      resS.2.lastin = (resL.2.lastin : ℤ) ∧
      resS.2.lastout = (resL.2.lastout : ℤ) ∧
      resS.2.svars = st.svars ∧
      resS.2.InRange B := by
    have hBu := hB u
    rcases hrange_u with ⟨h1, h2, h3, h4, h5, h6⟩
    by_cases h0 : nu.dfsstat = 0
    · have h0' : st.dfsstat = 0 := hstat_u.trans h0
      set nextN : ℕ := if ep = 0 then 1 else 0
      have hite : (if (ep : ℤ) = 0 then (1 : ℤ) else 0) = (nextN : ℤ) := by
        dsimp only [nextN]; split_ifs <;> omega
      have hnext_le : nextN ≤ B := by dsimp only [nextN]; split_ifs <;> omega
      have hresL_v : resL =
          (nextN,
            { dfsstat := 1, par := ep, cld := nextN,
              lastin := ep, lastout := nextN }) :=
        dfsLocalStep_of_zero s p₀ (G.degree u) ep hu_ne_s h0
      have hresS_v : resS =
          ((nextN : ℤ),
            { st with
              dfsstat := 1, par := (ep : ℤ), cld := (nextN : ℤ),
              lastin := (ep : ℤ), lastout := (nextN : ℤ) }) := by
        simpa only [hite] using dfsStep_of_dfsstat_zero (G.degree u) (ep : ℤ) hsloc_u h0'
      rw [hresS_v, hresL_v]
      exact ⟨rfl, hsim_u, hupd_u, hsloc_u, rfl, rfl, rfl, rfl, rfl, rfl,
        SimStorage.inRange_of_bounds h1 h2 ⟨by dsimp; omega, by dsimp; omega⟩
          ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
          ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · have h0' : st.dfsstat ≠ 0 := by rwa [hstat_u]
      have hcld_eq : st.cld = (nu.cld : ℤ) := hinv.cld_eq u h0
      have hpar_eq : st.par = (nu.par : ℤ) := hinv.par_eq u hu_ne_s h0
      by_cases h1c : nu.dfsstat = 1 ∧ ep = nu.cld
      · have h1c' : st.dfsstat = 1 ∧ (ep : ℤ) = st.cld := by
          rw [hstat_u, hcld_eq]; exact ⟨h1c.1, congrArg Nat.cast h1c.2⟩
        have hpar_lt : nu.par < G.degree u :=
          (invDfs.active_bounds u ((invDfs.active_iff u).mp h1c.1) hu_ne_s).1
        set nextN : ℕ := if nu.par = ep + 1 then ep + 2 else ep + 1
        have hnext_eq :
            (if st.par = (ep : ℤ) + 1 then (ep : ℤ) + 2 else (ep : ℤ) + 1) = (nextN : ℤ) := by
          rw [hpar_eq]; dsimp only [nextN]; split_ifs <;> omega
        have hnext_le : nextN ≤ G.degree u := by dsimp only [nextN]; split_ifs <;> omega
        by_cases hlt : nextN < G.degree u
        · have hlt' : (if st.par = (ep : ℤ) + 1 then (ep : ℤ) + 2 else (ep : ℤ) + 1) <
              (G.degree u : ℤ) := by rw [hnext_eq]; exact Int.ofNat_lt.mpr hlt
          have hresL_v : resL =
              (nextN, { nu with cld := nextN, lastin := ep, lastout := nextN }) :=
            dfsLocalStep_of_one_cld_lt s p₀ (G.degree u) ep hu_ne_s h1c.1 h1c.2 hlt
          have hresS_v : resS =
              ((nextN : ℤ),
                { st with cld := (nextN : ℤ), lastin := (ep : ℤ), lastout := (nextN : ℤ) }) := by
            simpa only [hnext_eq] using
              dfsStep_of_dfsstat_one_cld_lt (G.degree u) (ep : ℤ) hsloc_u h1c'.1 h1c'.2 hlt'
          rw [hresS_v, hresL_v]
          exact ⟨rfl, hsim_u, hupd_u, hsloc_u, hstat_u, rfl, hpar_eq, rfl, rfl, rfl,
            SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩
              ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hlt' : ¬ (if st.par = (ep : ℤ) + 1 then (ep : ℤ) + 2 else (ep : ℤ) + 1) <
              (G.degree u : ℤ) := by rw [hnext_eq]; omega
          have hresL_v : resL =
              (nu.par,
                { nu with dfsstat := 2, cld := nextN, lastin := ep, lastout := nu.par }) :=
            dfsLocalStep_of_one_cld_ge s p₀ (G.degree u) ep hu_ne_s h1c.1 h1c.2 hlt
          have hresS_v : resS =
              (st.par,
                { st with
                  dfsstat := 2, cld := (nextN : ℤ),
                  lastin := (ep : ℤ), lastout := st.par }) := by
            simpa only [hnext_eq] using
              dfsStep_of_dfsstat_one_cld_ge (G.degree u) (ep : ℤ) hsloc_u h1c'.1 h1c'.2 hlt'
          rw [hresS_v, hresL_v]
          exact ⟨hpar_eq, hsim_u, hupd_u, hsloc_u, rfl, rfl, hpar_eq, rfl, hpar_eq, rfl,
            SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩
              ⟨by dsimp; omega, by dsimp; omega⟩ h3⟩
      · have h1c' : ¬ (st.dfsstat = 1 ∧ (ep : ℤ) = st.cld) := by
          rw [hstat_u, hcld_eq]; intro ⟨ha, hb⟩; exact h1c ⟨ha, Int.ofNat.inj hb⟩
        have hresL_v : resL = (ep, { nu with lastin := ep, lastout := ep }) :=
          dfsLocalStep_of_backtrack s p₀ (G.degree u) ep hu_ne_s h0 h1c
        have hresS_v : resS = ((ep : ℤ), { st with lastin := (ep : ℤ), lastout := (ep : ℤ) }) :=
          dfsStep_of_backtrack (G.degree u) (ep : ℤ) hsloc_u h0' h1c'
        rw [hresS_v, hresL_v]
        exact ⟨rfl, hsim_u, hupd_u, hsloc_u, hstat_u, hcld_eq, hpar_eq, rfl, rfl, rfl,
          SimStorage.inRange_of_bounds h1 h2 h3 h4 ⟨by dsimp; omega, by dsimp; omega⟩
            ⟨by dsimp; omega, by dsimp; omega⟩⟩
  have hres_eq : mainStep Astar (G.degree Ck.loc) Ck.entryPort (decodeStorage (Ck.storage Ck.loc)) =
      resS := by
    rw [hloc_u, hep_u]; exact hmain_eq_dfs
  set pOut : Fin (G.degree Ck.loc) := ⟨resL.1, hloc_u.symm ▸ hout_lt⟩
  have hpOut : (mainStep Astar (G.degree Ck.loc) Ck.entryPort
      (decodeStorage (Ck.storage Ck.loc))).1 = (pOut.val : ℤ) := by
    rw [hres_eq]; exact hmatch.1
  have hrange' : (mainStep Astar (G.degree Ck.loc) Ck.entryPort
      (decodeStorage (Ck.storage Ck.loc))).2.InRange B := by
    rw [hres_eq]; exact hmatch.2.2.2.2.2.2.2.2.2.2
  have hlen' : (mainStep Astar (G.degree Ck.loc) Ck.entryPort
      (decodeStorage (Ck.storage Ck.loc))).2.svars.length ≤ lam := by
    rw [hres_eq, hmatch.2.2.2.2.2.2.2.2.2.1]; exact hlen_u
  obtain ⟨hCk1, hdec_loc, hother, hwell'⟩ :=
    stepConfig_simAlg_move N Astar hinv.well pOut hpOut hrange' hlen'
  have hdec_u : decodeStorage ((exec N (simAlg Astar) C (k + 1)).storage u) = resS.2 := by
    rw [exec_succ, ← hloc_u, hdec_loc, hres_eq]
  have hdec_ne : ∀ w, w ≠ u →
      decodeStorage ((exec N (simAlg Astar) C (k + 1)).storage w) =
        decodeStorage (Ck.storage w) := by
    intro w hw
    rw [exec_succ, hother w (hloc_u.symm ▸ hw)]
  dsimp only at hdfs_step
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exec_succ, hCk1, hdfs_step]
    exact portTarget_eq_of_eq hloc_u rfl pOut.isLt hout_lt
  · rw [exec_succ, hCk1, hdfs_step]
    exact congrArg Nat.cast (revPort_val_eq_of_eq hloc_u rfl pOut.isLt hout_lt)
  · rw [exec_succ]; exact hwell'
  · intro w
    by_cases hw : w = u
    · subst hw; rw [hdec_u]; exact hmatch.2.1
    · rw [hdec_ne w hw]; exact hinv.sim_false w
  · intro w
    by_cases hw : w = u
    · subst hw; rw [hdec_u]; exact hmatch.2.2.1
    · rw [hdec_ne w hw]; exact hinv.smemupd_false w
  · intro w
    by_cases hw : w = u
    · subst hw; rw [hdec_u, hmatch.2.2.2.1]; simp [hu_ne_s]
    · rw [hdec_ne w hw]; exact hinv.sloc_eq w
  · intro w
    rw [hdfs_step]; dsimp only
    by_cases hw : w = u
    · subst hw; rw [hdec_u, Function.update_self]; exact hmatch.2.2.2.2.1
    · rw [hdec_ne w hw, Function.update_of_ne hw]; exact hinv.dfsstat_eq w
  · intro w hne
    rw [hdfs_step] at hne ⊢; dsimp only at hne ⊢
    by_cases hw : w = u
    · subst hw; rw [hdec_u, Function.update_self]; exact hmatch.2.2.2.2.2.1
    · rw [Function.update_of_ne hw] at hne ⊢
      rw [hdec_ne w hw]; exact hinv.cld_eq w hne
  · intro w hws hne
    rw [hdfs_step] at hne ⊢; dsimp only at hne ⊢
    by_cases hw : w = u
    · subst hw; rw [hdec_u, Function.update_self]; exact hmatch.2.2.2.2.2.2.1
    · rw [Function.update_of_ne hw] at hne ⊢
      rw [hdec_ne w hw]; exact hinv.par_eq w hws hne
  · intro w hws hne
    rw [hdfs_step] at hne ⊢; dsimp only at hne ⊢
    by_cases hw : w = u
    · subst hw; rw [hdec_u, Function.update_self]; exact hmatch.2.2.2.2.2.2.2.1
    · rw [Function.update_of_ne hw] at hne ⊢
      rw [hdec_ne w hw]; exact hinv.lastin_eq w hws hne
  · intro w hne
    rw [hdfs_step] at hne ⊢; dsimp only at hne ⊢
    by_cases hw : w = u
    · subst hw; rw [hdec_u, Function.update_self]; exact hmatch.2.2.2.2.2.2.2.2.1
    · rw [Function.update_of_ne hw] at hne ⊢
      rw [hdec_ne w hw]; exact hinv.lastout_eq w hne
  · intro w
    by_cases hw : w = u
    · subst hw; rw [hdec_u, hmatch.2.2.2.2.2.2.2.2.2.1]; exact hinv.svars_eq u
    · rw [hdec_ne w hw]; exact hinv.svars_eq w
  · rw [hdec_ne s hu_ne_s.symm]; exact hinv.s_preserved

/-- **Lemma 1 (`lem:dfs`)**: Starting from a valid legal well-encoded configuration `C` at `s`
whose `LocalComp()` output port is `p₀ ∈ [0, Δ_s)`, the DFS phase executes for `M = dfsTermTime`
rounds, maintaining `DfsPhaseInv` (hence well-encoded and non-legal throughout `1 ≤ k ≤ M`), and
reaches `C_dfs = exec N (simAlg Astar) C M` satisfying `DfsPhasePost` (Definition 5). -/
theorem dfs_phase_correct [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C : Config V} {B lam : ℕ} {s : V} (p₀ : Fin (G.degree s))
    (hloc : C.loc = s) (hlegal : IsLegalConfig C) (hvalidC : C.IsValid G)
    (hwell : IsWellEncodedConfig C B lam) (hB : ∀ u, G.degree u ≤ B)
    (hvalidA : Astar.IsValid) (hboundA : Astar.UsesStorageBound lam)
    (hspin : (simGamma.apply C).IsValid G)
    (hp₀ : (localCompStorage Astar (G.degree s) (decodeStorage (C.storage s))).spout =
      (p₀.val : ℤ)) :
    let M := dfsTermTime hG N s p₀
    let stLC := localCompStorage Astar (G.degree s) (decodeStorage (C.storage s))
    (∀ k, 1 ≤ k → k ≤ M →
      DfsPhaseInv N s p₀ C stLC B lam k (exec N (simAlg Astar) C k) ∧
      ¬ IsLegalConfig (exec N (simAlg Astar) C k)) ∧
    DfsPhasePost hG N s p₀ stLC (exec N (simAlg Astar) C M) := by
  set M := dfsTermTime hG N s p₀
  set stLC := localCompStorage Astar (G.degree s) (decodeStorage (C.storage s))
  have hall : ∀ k, 1 ≤ k → k ≤ M →
      DfsPhaseInv N s p₀ C stLC B lam k (exec N (simAlg Astar) C k) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmM
      by_cases hm0 : m = 0
      · subst hm0
        exact dfsPhaseInv_step1 N Astar p₀ hloc hlegal hvalidC hwell hB hvalidA hboundA hspin hp₀
      · exact dfsPhaseInv_step hG N Astar p₀ hB (by omega) (by omega) (ih (by omega) (by omega))
  have hnonleg : ∀ k, 1 ≤ k → k ≤ M → ¬ IsLegalConfig (exec N (simAlg Astar) C k) := by
    intro k hk1 hkM hleg
    have hinv := hall k hk1 hkM
    obtain ⟨stack, _, invDfs⟩ := dfsRun_inv_at hG N s p₀ hk1 hkM
    have hs1 : ((dfsRun N s p₀ k).node s).dfsstat = 1 :=
      (invDfs.active_iff s).mpr (invDfs.stack_last ▸ List.getLast_mem invDfs.stack_ne)
    have h0 := (hleg.1 s).1
    rw [hinv.dfsstat_eq s, hs1] at h0
    exact absurd h0 (by decide)
  have hinvM := hall M (dfsTermTime_spec hG N s p₀).1 le_rfl
  refine ⟨fun k hk1 hkM ↦ ⟨hall k hk1 hkM, hnonleg k hk1 hkM⟩, ?_⟩
  refine ⟨fun u ↦ ⟨hinvM.sim_false u, hinvM.smemupd_false u⟩, hinvM.dfsstat_eq, ?_⟩
  exact ⟨hinvM.s_preserved.1, by simpa using hinvM.svars_eq s, hinvM.s_preserved.2.1⟩

end DfsPhase

end Papers.arxiv_2211_00332
