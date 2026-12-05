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

public import Papers.arxiv_2211_00332.PhaseDFS

/-!
# Clean-up Phase Correctness (Lemma 2)

Formalizes Lemma 2 (`main.tex:706`) of Taichi Inoue, Naoki Kitamura, Taisuke Izumi, and
Toshimitsu Masuzawa, *Computational Power of a Single Oblivious Mobile Agent in
Two-Edge-Connected Graphs* (`arXiv:2211.00332`).

## Main results

* `Papers.arxiv_2211_00332.cleanup_phase_correct`: starting from the resultant configuration of
  the DFS phase, `CleanUp()` retraces the exact DFS trajectory `i_0, ..., i_M` in `M` rounds using
  Claim 1 (`dfs_lastInOut_injective`) to identify the final visit to each node, resets every node
  outside the ITC to legal storage, marks every node on the ITC with `(dfsstat, sim, smemupd) =
  (0, true, false)`, and establishes `CleanUpPhasePost` (Definition 6) together with
  `ItcCycleOriented`.
-/

public section

namespace Papers.arxiv_2211_00332

open SimpleGraph Cslib.Distributed.LocalGraph

section CleanUpPhase

variable {V : Type*} [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]

private def VisitedBefore (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (k : ℕ) (u : V) : Prop :=
  ∃ j, j < k ∧ (dfsRun N s p₀ j).loc = u

private def VisitedFrom (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (M k : ℕ) (u : V) : Prop :=
  ∃ j, k ≤ j ∧ j < M ∧ (dfsRun N s p₀ j).loc = u

private theorem dfsstat_ne_zero_iff_visitedBefore [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hkM : k ≤ dfsTermTime hG N s p₀) (u : V) :
    ((dfsRun N s p₀ k).node u).dfsstat ≠ 0 ↔ VisitedBefore N s p₀ k u := by
  constructor
  · intro hne
    induction k with
    | zero => simp at hne
    | succ m ih =>
      by_cases hloc : (dfsRun N s p₀ m).loc = u
      · exact ⟨m, Nat.lt_succ_self m, hloc⟩
      · have heq := dfsRun_node_ne_loc hG N s p₀ (by omega) (Ne.symm hloc)
        rw [heq] at hne
        obtain ⟨j, hjm, hj⟩ := ih (by omega) hne
        exact ⟨j, Nat.lt_succ_of_lt hjm, hj⟩
  · rintro ⟨j, hjk, hloc⟩
    have h1 := (dfsRun_step_updates_loc hG N s p₀ (by omega : j < dfsTermTime hG N s p₀)).2.2
    rw [hloc] at h1
    have hmono := (dfsRun_monotone hG N s p₀ (by omega : j + 1 ≤ k) hkM).1 u
    intro h0
    rw [h0] at hmono
    exact h1 (Fin.ext (by omega))

/-- Key consequence of Claim 1 (`dfs_lastInOut_injective`): for `1 ≤ k < M` at `u = (dfsRun k).loc`,
the stored pair `(lastin_u, lastout_u)` at termination `M` matches `(entryPort_k, dfsOutPort_k)`
if and only if `k` is the final visit to `u` during `[0, M)`. -/
private theorem lastVisit_iff_lastInOut [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < dfsTermTime hG N s p₀) :
    let M := dfsTermTime hG N s p₀
    let u := (dfsRun N s p₀ k).loc
    (((dfsRun N s p₀ M).node u).lastin = (dfsRun N s p₀ k).entryPort ∧
      ((dfsRun N s p₀ M).node u).lastout = dfsOutPort N s p₀ k) ↔
    ¬ VisitedFrom N s p₀ M (k + 1) u := by
  set M := dfsTermTime hG N s p₀
  set u := (dfsRun N s p₀ k).loc
  constructor
  · rintro ⟨hin, hout⟩ ⟨j₀, hj0_ge, hj0_lt, hj0_loc⟩
    let S : Finset ℕ := (Finset.range M).filter (fun j ↦ (dfsRun N s p₀ j).loc = u)
    have hneS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0_lt, hj0_loc⟩⟩
    set kLast := S.max' hneS
    have hkLast_mem := Finset.max'_mem S hneS
    have hkLast_lt : kLast < M := Finset.mem_range.mp (Finset.mem_filter.mp hkLast_mem).1
    have hkLast_loc : (dfsRun N s p₀ kLast).loc = u := (Finset.mem_filter.mp hkLast_mem).2
    have hj0_le : j₀ ≤ kLast :=
      Finset.le_max' S j₀ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0_lt, hj0_loc⟩)
    have hk_lt_last : k < kLast := by omega
    have hlast_prop : ∀ j, kLast < j → j < M →
        (dfsRun N s p₀ j).loc ≠ (dfsRun N s p₀ kLast).loc := by
      intro j hj1 hj2 heq
      have hmem : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj2, heq.trans hkLast_loc⟩
      have hle := Finset.le_max' S j hmem
      omega
    have hpair := dfsRun_lastVisit_lastInOut hG N s p₀ hkLast_lt hlast_prop
    dsimp only at hpair
    rw [hkLast_loc] at hpair
    have heq_pair : ((dfsRun N s p₀ k).entryPort, dfsOutPort N s p₀ k) =
        ((dfsRun N s p₀ kLast).entryPort, dfsOutPort N s p₀ kLast) :=
      Prod.ext (hin.symm.trans hpair.1) (hout.symm.trans hpair.2)
    exact dfs_lastInOut_injective hG N s p₀ hk1 hk_lt_last hkLast_lt hkLast_loc.symm heq_pair
  · intro hnot
    have hlast : ∀ j, k < j → j < M → (dfsRun N s p₀ j).loc ≠ u := by
      intro j hj1 hj2 heq
      exact hnot ⟨j, by omega, hj2, heq⟩
    exact dfsRun_lastVisit_lastInOut hG N s p₀ hkM hlast

/-- Step-by-step Clean-up Phase invariant at round `1 ≤ k ≤ M` of `exec N (simAlg Astar) C_dfs k`.
-/
private structure CleanUpInv [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (s : V) (p₀ : Fin (G.degree s))
    (C_dfs : Config V) (B lam k : ℕ) (Ck : Config V) : Prop where
  loc_eq : Ck.loc = (dfsRun N s p₀ k).loc
  entry_eq : Ck.entryPort = ((dfsRun N s p₀ k).entryPort : ℤ)
  well : IsWellEncodedConfig Ck B lam
  smemupd_false : ∀ u, (decodeStorage (Ck.storage u)).smemupd = false
  sloc_eq : ∀ u, (decodeStorage (Ck.storage u)).sloc = decide (u = s)
  svars_eq : ∀ u, (decodeStorage (Ck.storage u)).svars =
    (decodeStorage (C_dfs.storage u)).svars
  s_preserved :
    (decodeStorage (Ck.storage s)).spout = (decodeStorage (C_dfs.storage s)).spout ∧
    (decodeStorage (Ck.storage s)).smem = (decodeStorage (C_dfs.storage s)).smem ∧
    (decodeStorage (Ck.storage s)).spin = (decodeStorage (C_dfs.storage s)).spin
  s_state :
    (decodeStorage (Ck.storage s)).dfsstat = 0 ∧
    (decodeStorage (Ck.storage s)).sim = true ∧
    (decodeStorage (Ck.storage s)).par =
      ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).entryPort : ℤ) ∧
    (decodeStorage (Ck.storage s)).cld = (p₀.val : ℤ)
  unvisited_eq : ∀ u, ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat = 0 →
    decodeStorage (Ck.storage u) = decodeStorage (C_dfs.storage u)
  visited_fixed : ∀ u, u ≠ s →
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat ≠ 0 →
    (decodeStorage (Ck.storage u)).par =
      (((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).par : ℤ) ∧
    (decodeStorage (Ck.storage u)).lastin =
      (((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).lastin : ℤ) ∧
    (decodeStorage (Ck.storage u)).lastout =
      (((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).lastout : ℤ)
  before_first : ∀ u, u ≠ s →
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat ≠ 0 →
    ¬ VisitedBefore N s p₀ k u →
    (decodeStorage (Ck.storage u)).sim = false ∧
    (decodeStorage (Ck.storage u)).dfsstat =
      ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat
  in_progress : ∀ u, u ≠ s →
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat ≠ 0 →
    VisitedBefore N s p₀ k u →
    VisitedFrom N s p₀ (dfsTermTime hG N s p₀) k u →
    (decodeStorage (Ck.storage u)).sim = true ∧
    (decodeStorage (Ck.storage u)).dfsstat =
      ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat ∧
    (decodeStorage (Ck.storage u)).cld = (((dfsRun N s p₀ k).node u).cld : ℤ)
  after_last : ∀ u, u ≠ s →
    ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat ≠ 0 →
    VisitedBefore N s p₀ k u →
    ¬ VisitedFrom N s p₀ (dfsTermTime hG N s p₀) k u →
    (decodeStorage (Ck.storage u)).dfsstat = 0 ∧
    (decodeStorage (Ck.storage u)).sim =
      decide (((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat = 1) ∧
    (((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).dfsstat = 1 →
      (decodeStorage (Ck.storage u)).cld =
        (((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node u).cld : ℤ))

private theorem cleanUpInv_step1 [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_init C_dfs : Config V} {stLC : SimStorage} {B lam : ℕ} {s : V} (p₀ : Fin (G.degree s))
    (hB : ∀ u, G.degree u ≤ B)
    (hinvDfs : DfsPhaseInv N s p₀ C_init stLC B lam (dfsTermTime hG N s p₀) C_dfs) :
    CleanUpInv hG N s p₀ C_dfs B lam 1 (exec N (simAlg Astar) C_dfs 1) := by
  set M := dfsTermTime hG N s p₀
  have hMspec := dfsTermTime_spec hG N s p₀
  obtain ⟨stackM, _, invM⟩ := dfsRun_inv_at hG N s p₀ hMspec.1 le_rfl
  have hloc_s : C_dfs.loc = s := hinvDfs.loc_eq.trans hMspec.2
  have hep_M : C_dfs.entryPort = ((dfsRun N s p₀ M).entryPort : ℤ) := hinvDfs.entry_eq
  have hep_lt : (dfsRun N s p₀ M).entryPort < G.degree s := by
    have h := invM.entry_lt; rw [hMspec.2] at h; exact h
  set stS := decodeStorage (C_dfs.storage s)
  have hstat_s : stS.dfsstat = 1 := by
    rw [hinvDfs.dfsstat_eq s]
    exact (invM.active_iff s).mpr (invM.stack_last ▸ List.getLast_mem invM.stack_ne)
  have hsim_s : stS.sim = false := hinvDfs.sim_false s
  have hupd_s : stS.smemupd = false := hinvDfs.smemupd_false s
  have hsloc_s : stS.sloc = true := by rw [hinvDfs.sloc_eq s]; simp
  have hcld_s : stS.cld = (p₀.val : ℤ) := by
    have hne : ((dfsRun N s p₀ M).node s).dfsstat ≠ 0 := by
      rw [(invM.active_iff s).mpr (invM.stack_last ▸ List.getLast_mem invM.stack_ne)]; decide
    rw [hinvDfs.cld_eq s hne, invM.s_cld]
  have hmain : mainStep Astar (G.degree s) ((dfsRun N s p₀ M).entryPort : ℤ) stS =
      ((p₀.val : ℤ),
        { stS with
          par := ((dfsRun N s p₀ M).entryPort : ℤ),
          dfsstat := 0, sim := true }) := by
    have hpos : 0 < stS.dfsstat.val := by rw [hstat_s]; omega
    rw [mainStep_of_dfsstat_pos_cleanUp Astar (G.degree s) _ hupd_s hpos
        (Or.inr (Or.inr hsloc_s)),
      cleanUpStep_of_not_sim_sloc (G.degree s) _ hsim_s hstat_s hsloc_s, hcld_s]
  have hwe_s := decodeStorage_wellEncoded hinvDfs.well s
  have hrange_s : stS.InRange B := hwe_s.1
  have hlen_s : stS.svars.length ≤ lam := hwe_s.2
  have hres_eq : mainStep Astar (G.degree C_dfs.loc) C_dfs.entryPort
      (decodeStorage (C_dfs.storage C_dfs.loc)) =
      ((p₀.val : ℤ),
        { stS with
          par := ((dfsRun N s p₀ M).entryPort : ℤ),
          dfsstat := 0, sim := true }) := by
    rw [hloc_s, hep_M]; exact hmain
  set pOut : Fin (G.degree C_dfs.loc) := ⟨p₀.val, hloc_s.symm ▸ p₀.isLt⟩
  have hrange1 : (mainStep Astar (G.degree C_dfs.loc) C_dfs.entryPort
      (decodeStorage (C_dfs.storage C_dfs.loc))).2.InRange B := by
    rw [hres_eq]
    rcases hrange_s with ⟨h1, h2, _, h4, h5, h6⟩
    have hBs := hB s
    exact SimStorage.inRange_of_bounds h1 h2 ⟨by dsimp; omega, by dsimp; omega⟩ h4 h5 h6
  have hlen1 : (mainStep Astar (G.degree C_dfs.loc) C_dfs.entryPort
      (decodeStorage (C_dfs.storage C_dfs.loc))).2.svars.length ≤ lam := by
    rw [hres_eq]; exact hlen_s
  obtain ⟨hC1, hdec_loc, hother, hwell1⟩ :=
    stepConfig_simAlg_move N Astar hinvDfs.well pOut (by rw [hres_eq]) hrange1 hlen1
  have hdec_s : decodeStorage ((exec N (simAlg Astar) C_dfs 1).storage s) =
      { stS with par := ((dfsRun N s p₀ M).entryPort : ℤ), dfsstat := 0, sim := true } := by
    rw [exec_succ, exec_zero, hC1]
    dsimp only
    rw [hres_eq, hloc_s, Function.update_self]
    have hr : ({ stS with
        par := ((dfsRun N s p₀ M).entryPort : ℤ),
        dfsstat := 0, sim := true } : SimStorage).NonNegShift := by
      have := hrange1.nonNegShift; rw [hres_eq] at this; exact this
    exact decodeStorage_encodeStorage hr
  have hdec_ne : ∀ u, u ≠ s →
      decodeStorage ((exec N (simAlg Astar) C_dfs 1).storage u) =
        decodeStorage (C_dfs.storage u) := by
    intro u hu
    rw [exec_succ, exec_zero, hother u (hloc_s.symm ▸ hu)]
  have hrun1 := dfsRun_one_eq N s p₀
  have hno_vis1 : ∀ u, u ≠ s → ¬ VisitedBefore N s p₀ 1 u := by
    intro u hu ⟨j, hj1, hjl⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact hu (hjl.symm.trans rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exec_succ, exec_zero, hC1, hrun1]
    exact portTarget_eq_of_eq hloc_s rfl pOut.isLt p₀.isLt
  · rw [exec_succ, exec_zero, hC1, hrun1]
    exact congrArg Nat.cast (revPort_val_eq_of_eq hloc_s rfl pOut.isLt p₀.isLt)
  · rw [exec_succ, exec_zero]; exact hwell1
  · intro u
    by_cases hu : u = s
    · rw [hu, hdec_s]; exact hupd_s
    · rw [hdec_ne u hu]; exact hinvDfs.smemupd_false u
  · intro u
    by_cases hu : u = s
    · rw [hu, hdec_s]; simpa using hsloc_s
    · rw [hdec_ne u hu]; exact hinvDfs.sloc_eq u
  · intro u
    by_cases hu : u = s
    · rw [hu, hdec_s]
    · rw [hdec_ne u hu]
  · rw [hdec_s]; exact ⟨rfl, rfl, rfl⟩
  · rw [hdec_s]; exact ⟨rfl, rfl, rfl, hcld_s⟩
  · intro u h0
    have hus : u ≠ s := by
      intro heq
      have hs1 : ((dfsRun N s p₀ M).node s).dfsstat = 1 :=
        (invM.active_iff s).mpr (invM.stack_last ▸ List.getLast_mem invM.stack_ne)
      rw [heq, hs1] at h0; exact absurd h0 (by decide)
    exact hdec_ne u hus
  · intro u hus hne
    rw [hdec_ne u hus]
    exact ⟨hinvDfs.par_eq u hus hne, hinvDfs.lastin_eq u hus hne, hinvDfs.lastout_eq u hne⟩
  · intro u hus _ _
    rw [hdec_ne u hus]
    exact ⟨hinvDfs.sim_false u, hinvDfs.dfsstat_eq u⟩
  · intro u hus _ hvis _
    exact absurd hvis (hno_vis1 u hus)
  · intro u hus _ hvis _
    exact absurd hvis (hno_vis1 u hus)

private theorem cleanUpInv_step [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_dfs : Config V} {B lam k : ℕ} {s : V} (p₀ : Fin (G.degree s))
    (hB : ∀ u, G.degree u ≤ B)
    (hk1 : 1 ≤ k) (hkM : k < dfsTermTime hG N s p₀)
    (hinv : CleanUpInv hG N s p₀ C_dfs B lam k (exec N (simAlg Astar) C_dfs k)) :
    CleanUpInv hG N s p₀ C_dfs B lam (k + 1) (exec N (simAlg Astar) C_dfs (k + 1)) := by
  set M := dfsTermTime hG N s p₀
  set Ck := exec N (simAlg Astar) C_dfs k
  set u := (dfsRun N s p₀ k).loc
  set ep := (dfsRun N s p₀ k).entryPort
  set nu := (dfsRun N s p₀ k).node u
  set nuM := (dfsRun N s p₀ M).node u
  set st := decodeStorage (Ck.storage u)
  have hloc_u : Ck.loc = u := hinv.loc_eq
  have hep_u : Ck.entryPort = (ep : ℤ) := hinv.entry_eq
  have hu_ne_s : u ≠ s := dfsRun_loc_ne_of_lt hG N s p₀ hk1 hkM
  have hdu : 2 ≤ G.degree u := two_le_degree_of_isEdgeConnected hG u
  have hBu : G.degree u ≤ B := hB u
  obtain ⟨stack, _, invDfs⟩ := dfsRun_inv_at hG N s p₀ hk1 (le_of_lt hkM)
  obtain ⟨hout_lt, hdfs_step⟩ := dfsRun_step_eq hG N s p₀ hkM
  have hep_lt : ep < G.degree u := invDfs.entry_lt
  have hupd_u : st.smemupd = false := hinv.smemupd_false u
  have hsloc_u : st.sloc = false := by rw [hinv.sloc_eq u]; simp [hu_ne_s]
  have hvis_from_k : VisitedFrom N s p₀ M k u := ⟨k, le_rfl, hkM, rfl⟩
  have hnuM_ne0 : nuM.dfsstat ≠ 0 := (dfsRun_visited_iff hG N s p₀ u).mpr ⟨k, hkM, rfl⟩
  have hvf_u := hinv.visited_fixed u hu_ne_s hnuM_ne0
  have hpar_u : st.par = (nuM.par : ℤ) := hvf_u.1
  have hlin_u : st.lastin = (nuM.lastin : ℤ) := hvf_u.2.1
  have hlout_u : st.lastout = (nuM.lastout : ℤ) := hvf_u.2.2
  have hwe_u := decodeStorage_wellEncoded hinv.well u
  have hrange_u : st.InRange B := hwe_u.1
  have hlen_u : st.svars.length ≤ lam := hwe_u.2
  have hlast_iff := lastVisit_iff_lastInOut hG N s p₀ hk1 hkM
  dsimp only at hlast_iff
  set resL := dfsLocalStep (G := G) s p₀ u (G.degree u) ep nu
  have hresL_out : resL.1 = dfsOutPort N s p₀ k := rfl
  have hlast_node_eq : ¬ VisitedFrom N s p₀ M (k + 1) u →
      nuM = (dfsRun N s p₀ (k + 1)).node u := by
    intro hnot
    have hconst : ∀ m, k + 1 ≤ m → m ≤ M →
        (dfsRun N s p₀ m).node u = (dfsRun N s p₀ (k + 1)).node u := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ r ih =>
        intro hkr hrM
        by_cases heq : r = k
        · subst heq; rfl
        · have hne : u ≠ (dfsRun N s p₀ r).loc := by
            intro hloc
            exact hnot ⟨r, by omega, by omega, hloc.symm⟩
          rw [dfsRun_node_ne_loc hG N s p₀ (by omega) hne]
          exact ih (by omega) (by omega)
    exact hconst M (by omega) le_rfl
  set resMain := mainStep Astar (G.degree u) (ep : ℤ) st
  have hstep_props :
      resMain.1 = (resL.1 : ℤ) ∧
      resMain.2.smemupd = false ∧ resMain.2.sloc = false ∧
      resMain.2.svars = st.svars ∧
      resMain.2.par = (nuM.par : ℤ) ∧
      resMain.2.lastin = (nuM.lastin : ℤ) ∧
      resMain.2.lastout = (nuM.lastout : ℤ) ∧
      resMain.2.InRange B ∧
      (VisitedFrom N s p₀ M (k + 1) u →
        resMain.2.sim = true ∧ resMain.2.dfsstat = nuM.dfsstat ∧
        resMain.2.cld = (resL.2.cld : ℤ)) ∧
      (¬ VisitedFrom N s p₀ M (k + 1) u →
        resMain.2.dfsstat = 0 ∧ resMain.2.sim = decide (nuM.dfsstat = 1) ∧
        (nuM.dfsstat = 1 → resMain.2.cld = (nuM.cld : ℤ))) := by
    rcases hrange_u with ⟨h1, h2, h3, h4, h5, h6⟩
    by_cases hbf : VisitedBefore N s p₀ k u
    · -- Revisit to `u`: `st.sim = true`, `st.dfsstat = nuM.dfsstat > 0`, `st.cld = nu.cld`.
      have hip := hinv.in_progress u hu_ne_s hnuM_ne0 hbf hvis_from_k
      have hsim_u : st.sim = true := hip.1
      have hstat_u : st.dfsstat = nuM.dfsstat := hip.2.1
      have hcld_u : st.cld = (nu.cld : ℤ) := hip.2.2
      have hnu_ne0 : nu.dfsstat ≠ 0 :=
        (dfsstat_ne_zero_iff_visitedBefore hG N s p₀ (le_of_lt hkM) u).mpr hbf
      have hnu_par_eq : nu.par = nuM.par :=
        ((dfsRun_monotone hG N s p₀ (le_of_lt hkM) le_rfl).2.1 u hnu_ne0 hu_ne_s).symm
      have hpos : 0 < st.dfsstat.val := by
        rw [hstat_u]; exact Fin.val_pos_iff.mpr (Fin.pos_iff_ne_zero.mpr hnuM_ne0)
      have hmain_cu : resMain = cleanUpStep (G.degree u) (ep : ℤ) st :=
        mainStep_of_dfsstat_pos_cleanUp Astar (G.degree u) (ep : ℤ) hupd_u hpos (Or.inl hsim_u)
      by_cases hcld_match : ep = nu.cld
      · -- Subcase B1: `ep = nu.cld` (forces `nu.dfsstat = 1`).
        have hnu_stat1 : nu.dfsstat = 1 := by
          by_contra hne1
          have h2 : nu.dfsstat = 2 := by
            have hlt := nu.dfsstat.isLt
            have hv0 : nu.dfsstat.val ≠ 0 := fun h ↦ hnu_ne0 (Fin.ext h)
            have hv1 : nu.dfsstat.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
            exact Fin.ext (by omega)
          have hcld_d : nu.cld = G.degree u := (invDfs.finished_bounds u h2).2.2
          omega
        have hpar_lt : nu.par < G.degree u :=
          (invDfs.active_bounds u ((invDfs.active_iff u).mp hnu_stat1) hu_ne_s).1
        have hcld_match_z : (ep : ℤ) = st.cld := by rw [hcld_u, hcld_match]
        set nextN : ℕ := if nu.par = ep + 1 then ep + 2 else ep + 1
        have hnext_le : nextN ≤ G.degree u := by dsimp only [nextN]; split_ifs <;> omega
        have hnext_eq :
            (if st.par = (ep : ℤ) + 1 then st.cld + 2 else st.cld + 1) = (nextN : ℤ) := by
          rw [hpar_u, ← hnu_par_eq, hcld_u, ← hcld_match]
          dsimp only [nextN]; split_ifs <;> omega
        by_cases hM1 : nuM.dfsstat = 1
        · -- Subcase B1a: `nuM.dfsstat = 1` (`u ∈ itc`), so `nextN < G.degree u`.
          have hnext_lt : nextN < G.degree u := by
            by_contra hge
            have hresL_2 : resL = (nu.par,
                { nu with dfsstat := 2, cld := nextN, lastin := ep, lastout := nu.par }) :=
              dfsLocalStep_of_one_cld_ge s p₀ (G.degree u) ep hu_ne_s hnu_stat1 hcld_match hge
            have hstat2 : ((dfsRun N s p₀ (k + 1)).node u).dfsstat = 2 := by
              dsimp only at hdfs_step
              rw [hdfs_step]; dsimp only; rw [Function.update_self]
              change resL.2.dfsstat = 2; rw [hresL_2]
            have hmono := (dfsRun_monotone hG N s p₀ (by omega : k + 1 ≤ M) le_rfl).1 u
            rw [hstat2] at hmono
            change (2 : ℕ) ≤ nuM.dfsstat.val at hmono
            rw [hM1] at hmono; omega
          have hresL_v : resL =
              (nextN, { nu with cld := nextN, lastin := ep, lastout := nextN }) :=
            dfsLocalStep_of_one_cld_lt s p₀ (G.degree u) ep hu_ne_s hnu_stat1 hcld_match hnext_lt
          have hst1_stat : st.dfsstat = 1 := hstat_u.trans hM1
          by_cases hcond : st.lastin = (ep : ℤ) ∧ st.lastout = (nextN : ℤ)
          · have hlast : ¬ VisitedFrom N s p₀ M (k + 1) u := by
              apply hlast_iff.mp
              rw [hlin_u, hlout_u] at hcond
              exact ⟨Int.ofNat.inj hcond.1,
                by rw [← hresL_out, hresL_v]; exact Int.ofNat.inj hcond.2⟩
            have hnuM_cld : nuM.cld = nextN := by
              rw [hlast_node_eq hlast]
              dsimp only at hdfs_step
              rw [hdfs_step]; dsimp only; rw [Function.update_self]
              change resL.2.cld = nextN; rw [hresL_v]
            have hresM_v : resMain = ((nextN : ℤ),
                { st with cld := (nextN : ℤ), dfsstat := 0 }) := by
              rw [hmain_cu, cleanUpStep_of_sim_cld_one (G.degree u) (ep : ℤ)
                hsim_u hcld_match_z hst1_stat]
              simp only [hnext_eq, hcond, and_self, ↓reduceIte]
            rw [hresM_v, hresL_v]
            exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
              SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
              fun hv ↦ absurd hv hlast,
              fun _ ↦ ⟨rfl, by rw [hsim_u, hM1]; rfl, fun _ ↦ by rw [hnuM_cld]⟩⟩
          · have hnotlast : VisitedFrom N s p₀ M (k + 1) u := by
              by_contra hnl
              have hpair := hlast_iff.mpr hnl
              rw [← hresL_out, hresL_v] at hpair
              exact hcond ⟨hlin_u.trans (congrArg Nat.cast hpair.1),
                hlout_u.trans (congrArg Nat.cast hpair.2)⟩
            have hresM_v : resMain = ((nextN : ℤ), { st with cld := (nextN : ℤ) }) := by
              rw [hmain_cu, cleanUpStep_of_sim_cld_one (G.degree u) (ep : ℤ)
                hsim_u hcld_match_z hst1_stat]
              simp only [hnext_eq, hcond, ↓reduceIte]
            rw [hresM_v, hresL_v]
            exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
              SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
              fun _ ↦ ⟨hsim_u, hstat_u, rfl⟩,
              fun hnl ↦ absurd hnotlast hnl⟩
        · -- Subcase B1b: `nuM.dfsstat = 2` (`u ∉ itc`).
          have hst1_ne1 : st.dfsstat ≠ 1 := by rw [hstat_u]; exact hM1
          by_cases hnext_lt : nextN < G.degree u
          · have hnext_lt_z : (if st.par = (ep : ℤ) + 1 then st.cld + 2 else st.cld + 1) <
                (G.degree u : ℤ) := by rw [hnext_eq]; exact Int.ofNat_lt.mpr hnext_lt
            have hresL_v : resL =
                (nextN, { nu with cld := nextN, lastin := ep, lastout := nextN }) :=
              dfsLocalStep_of_one_cld_lt s p₀ (G.degree u) ep hu_ne_s hnu_stat1 hcld_match hnext_lt
            have hnotlast : VisitedFrom N s p₀ M (k + 1) u := by
              by_contra hnl
              have hEq := hlast_node_eq hnl
              have h1' : nuM.dfsstat = 1 := by
                rw [hEq]
                dsimp only at hdfs_step
                rw [hdfs_step]; dsimp only; rw [Function.update_self]
                change resL.2.dfsstat = 1; rw [hresL_v]; exact hnu_stat1
              exact hM1 h1'
            have hresM_v : resMain = ((nextN : ℤ), { st with cld := (nextN : ℤ) }) := by
              rw [hmain_cu, cleanUpStep_of_sim_cld_not_one_lt (G.degree u) (ep : ℤ)
                hsim_u hcld_match_z hst1_ne1 hnext_lt_z]
              simp only [hnext_eq]
            rw [hresM_v, hresL_v]
            exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
              SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
              fun _ ↦ ⟨hsim_u, hstat_u, rfl⟩,
              fun hnl ↦ absurd hnotlast hnl⟩
          · have hnext_lt_z : ¬ (if st.par = (ep : ℤ) + 1 then st.cld + 2 else st.cld + 1) <
                (G.degree u : ℤ) := by rw [hnext_eq]; omega
            have hresL_v : resL = (nu.par,
                { nu with dfsstat := 2, cld := nextN, lastin := ep, lastout := nu.par }) :=
              dfsLocalStep_of_one_cld_ge s p₀ (G.degree u) ep hu_ne_s hnu_stat1 hcld_match hnext_lt
            by_cases hcond : st.lastin = (ep : ℤ) ∧ st.lastout = st.par
            · have hlast : ¬ VisitedFrom N s p₀ M (k + 1) u := by
                apply hlast_iff.mp
                rw [hlin_u, hlout_u, hpar_u, ← hnu_par_eq] at hcond
                exact ⟨Int.ofNat.inj hcond.1,
                  by rw [← hresL_out, hresL_v]; exact Int.ofNat.inj hcond.2⟩
              have hresM_v : resMain = (st.par,
                  { st with cld := (nextN : ℤ), dfsstat := 0, sim := false }) := by
                rw [hmain_cu, cleanUpStep_of_sim_cld_not_one_ge (G.degree u) (ep : ℤ)
                  hsim_u hcld_match_z hst1_ne1 hnext_lt_z]
                simp only [hnext_eq, hcond, and_self, ↓reduceIte]
              rw [hresM_v, hresL_v]
              exact ⟨by rw [hpar_u, hnu_par_eq], hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
                SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
                fun hv ↦ absurd hv hlast,
                fun _ ↦ ⟨rfl, by simp [hM1], fun h1' ↦ absurd h1' hM1⟩⟩
            · have hnotlast : VisitedFrom N s p₀ M (k + 1) u := by
                by_contra hnl
                have hpair := hlast_iff.mpr hnl
                rw [← hresL_out, hresL_v] at hpair
                exact hcond ⟨hlin_u.trans (congrArg Nat.cast hpair.1),
                  hlout_u.trans (by rw [hpair.2, hpar_u, hnu_par_eq])⟩
              have hresM_v : resMain = (st.par, { st with cld := (nextN : ℤ) }) := by
                rw [hmain_cu, cleanUpStep_of_sim_cld_not_one_ge (G.degree u) (ep : ℤ)
                  hsim_u hcld_match_z hst1_ne1 hnext_lt_z]
                simp only [hnext_eq, hcond, ↓reduceIte]
              rw [hresM_v, hresL_v]
              exact ⟨by rw [hpar_u, hnu_par_eq], hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
                SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
                fun _ ↦ ⟨hsim_u, hstat_u, rfl⟩,
                fun hnl ↦ absurd hnotlast hnl⟩
      · -- Subcase B2: `ep ≠ nu.cld` (bounce-back).
        have hcld_ne_z : (ep : ℤ) ≠ st.cld := by rw [hcld_u]; exact_mod_cast hcld_match
        have hresL_v : resL = (ep, { nu with lastin := ep, lastout := ep }) :=
          dfsLocalStep_of_backtrack s p₀ (G.degree u) ep hu_ne_s hnu_ne0 (fun h ↦ hcld_match h.2)
        by_cases hcond : st.lastin = (ep : ℤ) ∧ st.lastout = (ep : ℤ)
        · have hlast : ¬ VisitedFrom N s p₀ M (k + 1) u := by
            apply hlast_iff.mp
            rw [hlin_u, hlout_u] at hcond
            exact ⟨Int.ofNat.inj hcond.1,
              by rw [← hresL_out, hresL_v]; exact Int.ofNat.inj hcond.2⟩
          by_cases hM1 : nuM.dfsstat = 1
          · have hst1 : st.dfsstat = 1 := hstat_u.trans hM1
            have hnuM_cld : nuM.cld = nu.cld := by
              rw [hlast_node_eq hlast]
              dsimp only at hdfs_step
              rw [hdfs_step]; dsimp only; rw [Function.update_self]
              change resL.2.cld = nu.cld; rw [hresL_v]
            have hresM_v : resMain = ((ep : ℤ), { st with dfsstat := 0 }) := by
              rw [hmain_cu, cleanUpStep_of_sim_ne_cld (G.degree u) (ep : ℤ) hsim_u hcld_ne_z]
              simp only [hcond, and_self, hst1, ↓reduceIte]
            rw [hresM_v, hresL_v]
            exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
              SimStorage.inRange_of_bounds h1 h2 h3 h4 h5 h6,
              fun hv ↦ absurd hv hlast,
              fun _ ↦ ⟨rfl, by rw [hsim_u, hM1]; rfl,
                fun _ ↦ hcld_u.trans (congrArg Nat.cast hnuM_cld.symm)⟩⟩
          · have hst1 : st.dfsstat ≠ 1 := by rw [hstat_u]; exact hM1
            have hresM_v : resMain = ((ep : ℤ), { st with dfsstat := 0, sim := false }) := by
              rw [hmain_cu, cleanUpStep_of_sim_ne_cld (G.degree u) (ep : ℤ) hsim_u hcld_ne_z]
              simp only [hcond, and_self, hst1, ↓reduceIte]
            rw [hresM_v, hresL_v]
            exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
              SimStorage.inRange_of_bounds h1 h2 h3 h4 h5 h6,
              fun hv ↦ absurd hv hlast,
              fun _ ↦ ⟨rfl, by simp [hM1], fun h1' ↦ absurd h1' hM1⟩⟩
        · have hnotlast : VisitedFrom N s p₀ M (k + 1) u := by
            by_contra hnl
            have hpair := hlast_iff.mpr hnl
            rw [← hresL_out, hresL_v] at hpair
            exact hcond ⟨hlin_u.trans (congrArg Nat.cast hpair.1),
              hlout_u.trans (congrArg Nat.cast hpair.2)⟩
          have hresM_v : resMain = ((ep : ℤ), st) := by
            rw [hmain_cu, cleanUpStep_of_sim_ne_cld (G.degree u) (ep : ℤ) hsim_u hcld_ne_z]
            simp only [hcond, ↓reduceIte]
          rw [hresM_v, hresL_v]
          exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
            SimStorage.inRange_of_bounds h1 h2 h3 h4 h5 h6,
            fun _ ↦ ⟨hsim_u, hstat_u, hcld_u⟩,
            fun hnl ↦ absurd hnotlast hnl⟩
    · -- Case A: First visit to `u`: `nu.dfsstat = 0`, `ep = nuM.par = st.par`.
      have hbf_u := hinv.before_first u hu_ne_s hnuM_ne0 hbf
      have hsim_u : st.sim = false := hbf_u.1
      have hstat_u : st.dfsstat = nuM.dfsstat := hbf_u.2
      have hnu0 : nu.dfsstat = 0 := by
        by_contra hne
        exact hbf ((dfsstat_ne_zero_iff_visitedBefore hG N s p₀ (le_of_lt hkM) u).mp hne)
      set nextN : ℕ := if ep = 0 then 1 else 0
      have hresL_v : resL =
          (nextN,
            { dfsstat := 1, par := ep, cld := nextN,
              lastin := ep, lastout := nextN }) :=
        dfsLocalStep_of_zero s p₀ (G.degree u) ep hu_ne_s hnu0
      have hpar_ep : nuM.par = ep := by
        have hk1_stat : ((dfsRun N s p₀ (k + 1)).node u).dfsstat = 1 := by
          dsimp only at hdfs_step
          rw [hdfs_step]; dsimp only; rw [Function.update_self]
          change resL.2.dfsstat = 1; rw [hresL_v]
        have hk1_par : ((dfsRun N s p₀ (k + 1)).node u).par = ep := by
          dsimp only at hdfs_step
          rw [hdfs_step]; dsimp only; rw [Function.update_self]
          change resL.2.par = ep; rw [hresL_v]
        have hmono := (dfsRun_monotone hG N s p₀ (by omega : k + 1 ≤ M) le_rfl).2.1 u
          (by rw [hk1_stat]; decide) hu_ne_s
        exact hmono.trans hk1_par
      have hep_par_z : (ep : ℤ) = st.par := by rw [hpar_u, hpar_ep]
      have hpos : 0 < st.dfsstat.val := by
        rw [hstat_u]; exact Fin.val_pos_iff.mpr (Fin.pos_iff_ne_zero.mpr hnuM_ne0)
      have hmain_cu : resMain = cleanUpStep (G.degree u) (ep : ℤ) st :=
        mainStep_of_dfsstat_pos_cleanUp Astar (G.degree u) (ep : ℤ) hupd_u hpos
          (Or.inr (Or.inl hep_par_z))
      have hnot_sloc : ¬ (st.dfsstat = 1 ∧ st.sloc = true) := by simp [hsloc_u]
      have hnext_eq : (if st.par = 0 then (1 : ℤ) else 0) = (nextN : ℤ) := by
        rw [← hep_par_z]; dsimp only [nextN]; split_ifs <;> omega
      have hnext_le : nextN ≤ B := by dsimp only [nextN]; split_ifs <;> omega
      by_cases hcond : st.dfsstat = 1 ∧ st.lastin = (ep : ℤ) ∧ st.lastout = (nextN : ℤ)
      · have hlast : ¬ VisitedFrom N s p₀ M (k + 1) u := by
          apply hlast_iff.mp
          rw [hlin_u, hlout_u] at hcond
          exact ⟨Int.ofNat.inj hcond.2.1,
            by rw [← hresL_out, hresL_v]; exact Int.ofNat.inj hcond.2.2⟩
        have hM1 : nuM.dfsstat = 1 := hstat_u.symm.trans hcond.1
        have hnuM_cld : nuM.cld = nextN := by
          rw [hlast_node_eq hlast]
          dsimp only at hdfs_step
          rw [hdfs_step]; dsimp only; rw [Function.update_self]
          change resL.2.cld = nextN; rw [hresL_v]
        have hresM_v : resMain = ((nextN : ℤ),
            { st with sim := true, cld := (nextN : ℤ), dfsstat := 0 }) := by
          rw [hmain_cu, cleanUpStep_of_not_sim_other (G.degree u) (ep : ℤ) hsim_u hnot_sloc]
          simp only [hnext_eq, hcond, and_self, ↓reduceIte]
        rw [hresM_v, hresL_v]
        exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
          SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
          fun hv ↦ absurd hv hlast,
          fun _ ↦ ⟨rfl, by simp [hM1], fun _ ↦ by rw [hnuM_cld]⟩⟩
      · have hnotlast : VisitedFrom N s p₀ M (k + 1) u := by
          by_contra hnl
          have hpair := hlast_iff.mpr hnl
          rw [← hresL_out, hresL_v] at hpair
          have hM1 : nuM.dfsstat = 1 := by
            rw [hlast_node_eq hnl]
            dsimp only at hdfs_step
            rw [hdfs_step]; dsimp only; rw [Function.update_self]
            change resL.2.dfsstat = 1; rw [hresL_v]
          exact hcond ⟨hstat_u.trans hM1, hlin_u.trans (congrArg Nat.cast hpair.1),
            hlout_u.trans (congrArg Nat.cast hpair.2)⟩
        have hresM_v : resMain = ((nextN : ℤ), { st with sim := true, cld := (nextN : ℤ) }) := by
          rw [hmain_cu, cleanUpStep_of_not_sim_other (G.degree u) (ep : ℤ) hsim_u hnot_sloc]
          simp only [hnext_eq, hcond, ↓reduceIte]
        rw [hresM_v, hresL_v]
        exact ⟨rfl, hupd_u, hsloc_u, rfl, hpar_u, hlin_u, hlout_u,
          SimStorage.inRange_of_bounds h1 h2 h3 ⟨by dsimp; omega, by dsimp; omega⟩ h5 h6,
          fun _ ↦ ⟨rfl, hstat_u, rfl⟩,
          fun hnl ↦ absurd hnotlast hnl⟩
  -- Lift `hstep_props` to `exec N (simAlg Astar) C_dfs (k + 1)` via `stepConfig_simAlg_move`.
  have hres_eq : mainStep Astar (G.degree Ck.loc) Ck.entryPort (decodeStorage (Ck.storage Ck.loc)) =
      resMain := by
    rw [hloc_u, hep_u]
  set pOut : Fin (G.degree Ck.loc) := ⟨resL.1, hloc_u.symm ▸ hout_lt⟩
  have hpOut : (mainStep Astar (G.degree Ck.loc) Ck.entryPort
      (decodeStorage (Ck.storage Ck.loc))).1 = (pOut.val : ℤ) := by
    rw [hres_eq]; exact hstep_props.1
  have hrange' : (mainStep Astar (G.degree Ck.loc) Ck.entryPort
      (decodeStorage (Ck.storage Ck.loc))).2.InRange B := by
    rw [hres_eq]; exact hstep_props.2.2.2.2.2.2.2.1
  have hlen' : (mainStep Astar (G.degree Ck.loc) Ck.entryPort
      (decodeStorage (Ck.storage Ck.loc))).2.svars.length ≤ lam := by
    rw [hres_eq, hstep_props.2.2.2.1]; exact hlen_u
  obtain ⟨hCk1, hdec_loc, hother, hwell'⟩ :=
    stepConfig_simAlg_move N Astar hinv.well pOut hpOut hrange' hlen'
  have hdec_u : decodeStorage ((exec N (simAlg Astar) C_dfs (k + 1)).storage u) = resMain.2 := by
    rw [exec_succ, ← hloc_u, hdec_loc, hres_eq]
  have hdec_ne : ∀ w, w ≠ u →
      decodeStorage ((exec N (simAlg Astar) C_dfs (k + 1)).storage w) =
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
    · subst hw; rw [hdec_u]; exact hstep_props.2.1
    · rw [hdec_ne w hw]; exact hinv.smemupd_false w
  · intro w
    by_cases hw : w = u
    · subst hw; rw [hdec_u, hstep_props.2.2.1]; simp [hu_ne_s]
    · rw [hdec_ne w hw]; exact hinv.sloc_eq w
  · intro w
    by_cases hw : w = u
    · subst hw; rw [hdec_u, hstep_props.2.2.2.1]; exact hinv.svars_eq u
    · rw [hdec_ne w hw]; exact hinv.svars_eq w
  · rw [hdec_ne s hu_ne_s.symm]; exact hinv.s_preserved
  · rw [hdec_ne s hu_ne_s.symm]; exact hinv.s_state
  · intro w h0
    have hwu : w ≠ u := by intro h; subst h; exact hnuM_ne0 h0
    rw [hdec_ne w hwu]; exact hinv.unvisited_eq w h0
  · intro w hws hne
    by_cases hw : w = u
    · subst hw; rw [hdec_u]
      exact ⟨hstep_props.2.2.2.2.1, hstep_props.2.2.2.2.2.1, hstep_props.2.2.2.2.2.2.1⟩
    · rw [hdec_ne w hw]; exact hinv.visited_fixed w hws hne
  · intro w hws hne hnotbf
    have hwu : w ≠ u := fun h ↦ hnotbf ⟨k, Nat.lt_succ_self k, h.symm⟩
    have hnotbf_k : ¬ VisitedBefore N s p₀ k w := fun ⟨j, hjk, hjl⟩ ↦
      hnotbf ⟨j, Nat.lt_succ_of_lt hjk, hjl⟩
    rw [hdec_ne w hwu]; exact hinv.before_first w hws hne hnotbf_k
  · intro w hws hne hbf1 hvf1
    by_cases hw : w = u
    · subst hw; rw [hdec_u]
      obtain ⟨ha, hb, hc⟩ := hstep_props.2.2.2.2.2.2.2.2.1 hvf1
      refine ⟨ha, hb, ?_⟩
      rw [hdfs_step]; dsimp only; rw [Function.update_self]; exact hc
    · have hbf_k : VisitedBefore N s p₀ k w := by
        obtain ⟨j, hj, hjl⟩ := hbf1
        have hjk : j < k := by
          by_contra hge
          have heq : j = k := by omega
          exact hw (hjl.symm.trans (heq ▸ rfl))
        exact ⟨j, hjk, hjl⟩
      have hvf_k : VisitedFrom N s p₀ M k w := by
        obtain ⟨j, hj1, hj2, hjl⟩ := hvf1
        exact ⟨j, by omega, hj2, hjl⟩
      rw [hdec_ne w hw, dfsRun_node_ne_loc hG N s p₀ hkM hw]
      exact hinv.in_progress w hws hne hbf_k hvf_k
  · intro w hws hne hbf1 hnotvf1
    by_cases hw : w = u
    · subst hw; rw [hdec_u]
      exact hstep_props.2.2.2.2.2.2.2.2.2 hnotvf1
    · have hbf_k : VisitedBefore N s p₀ k w := by
        obtain ⟨j, hj, hjl⟩ := hbf1
        have hjk : j < k := by
          by_contra hge
          have heq : j = k := by omega
          exact hw (hjl.symm.trans (heq ▸ rfl))
        exact ⟨j, hjk, hjl⟩
      have hnotvf_k : ¬ VisitedFrom N s p₀ M k w := by
        rintro ⟨j, hj1, hj2, hjl⟩
        by_cases hjk : j = k
        · exact hw (hjl.symm.trans (hjk ▸ rfl))
        · exact hnotvf1 ⟨j, by omega, hj2, hjl⟩
      rw [hdec_ne w hw]
      exact hinv.after_last w hws hne hbf_k hnotvf_k

/-- **Lemma 2 (`main.tex:706`)**: Starting from the resultant configuration `C_dfs` of the DFS
phase, the Clean-up Phase executes for `M = dfsTermTime` rounds, stays well-encoded and non-legal
throughout `1 ≤ k ≤ M`, and reaches `C_cu = exec N (simAlg Astar) C_dfs M` at `s` with an oriented
ITC list `itc` (`3 ≤ itc.length`, `itc[0] = s`, `itc[1] = portTarget N s p₀`) satisfying
`CleanUpPhasePost` (Definition 6) and `ItcCycleOriented`. -/
theorem cleanup_phase_correct [Finite V] (hG : G.IsEdgeConnected 2)
    (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_init C_dfs : Config V} {stLC : SimStorage} {B lam : ℕ} {s : V} (p₀ : Fin (G.degree s))
    (hB : ∀ u, G.degree u ≤ B)
    (hinvDfs : DfsPhaseInv N s p₀ C_init stLC B lam (dfsTermTime hG N s p₀) C_dfs) :
    let M := dfsTermTime hG N s p₀
    let C_cu := exec N (simAlg Astar) C_dfs M
    (∀ k, 1 ≤ k → k ≤ M →
      IsWellEncodedConfig (exec N (simAlg Astar) C_dfs k) B lam ∧
      ¬ IsLegalConfig (exec N (simAlg Astar) C_dfs k)) ∧
    C_cu.loc = s ∧
    (∀ u, (decodeStorage (C_cu.storage u)).sloc = decide (u = s)) ∧
    (∀ u, (decodeStorage (C_cu.storage u)).svars =
      (decodeStorage (C_dfs.storage u)).svars) ∧
    (decodeStorage (C_cu.storage s)).spout = stLC.spout ∧
    (decodeStorage (C_cu.storage s)).smem = stLC.smem ∧
    (decodeStorage (C_cu.storage s)).spin = stLC.spin ∧
    ∃ (itc : List V) (_ : 3 ≤ itc.length),
      itc[0]'(by omega) = s ∧
      itc[1]'(by omega) = portTarget N s p₀ ∧
      ItcCycleOriented N itc C_cu ∧
      CleanUpPhasePost N itc s stLC C_cu := by
  set M := dfsTermTime hG N s p₀
  have hMspec := dfsTermTime_spec hG N s p₀
  have hall : ∀ k, 1 ≤ k → k ≤ M →
      CleanUpInv hG N s p₀ C_dfs B lam k (exec N (simAlg Astar) C_dfs k) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmM
      by_cases hm0 : m = 0
      · subst hm0
        exact cleanUpInv_step1 hG N Astar p₀ hB hinvDfs
      · exact cleanUpInv_step hG N Astar p₀ hB (by omega) (by omega) (ih (by omega) (by omega))
  have hnonleg : ∀ k, 1 ≤ k → k ≤ M → ¬ IsLegalConfig (exec N (simAlg Astar) C_dfs k) := by
    intro k hk1 hkM hleg
    have hinv := hall k hk1 hkM
    have h0 := (hleg.1 s).2.1
    rw [hinv.s_state.2.1] at h0
    exact Bool.noConfusion h0
  have hinvM := hall M hMspec.1 le_rfl
  set C_cu := exec N (simAlg Astar) C_dfs M
  obtain ⟨itc, hitc_ge3, hitc_nd, hitc0, hitc1, hitc_iff, hitc_cyc⟩ :=
    dfsItcList_spec hG N s p₀
  obtain ⟨stackM, _, invM⟩ := dfsRun_inv_at hG N s p₀ hMspec.1 le_rfl
  have hpar_itc : ∀ u, u ∈ itc →
      (decodeStorage (C_cu.storage u)).par =
        ((if u = s then (dfsRun N s p₀ M).entryPort
          else ((dfsRun N s p₀ M).node u).par : ℕ) : ℤ) := by
    intro u hu
    by_cases hus : u = s
    · subst hus; simp only [↓reduceIte]; exact hinvM.s_state.2.2.1
    · simp only [hus, ↓reduceIte]
      have h1 : ((dfsRun N s p₀ M).node u).dfsstat = 1 := (hitc_iff u).mpr hu
      exact (hinvM.visited_fixed u hus (by rw [h1]; decide)).1
  have hcld_itc : ∀ u, u ∈ itc →
      (decodeStorage (C_cu.storage u)).cld = (((dfsRun N s p₀ M).node u).cld : ℤ) := by
    intro u hu
    by_cases hus : u = s
    · subst hus
      rw [hinvM.s_state.2.2.2, invM.s_cld]
    · have h1 : ((dfsRun N s p₀ M).node u).dfsstat = 1 := (hitc_iff u).mpr hu
      have hne0 : ((dfsRun N s p₀ M).node u).dfsstat ≠ 0 := by rw [h1]; decide
      have hbf : VisitedBefore N s p₀ M u := (dfsRun_visited_iff hG N s p₀ u).mp hne0
      have hnvf : ¬ VisitedFrom N s p₀ M M u := fun ⟨j, hj1, hj2, _⟩ ↦ by omega
      exact (hinvM.after_last u hus hne0 hbf hnvf).2.2 h1
  have hori : ItcCycleOriented N itc C_cu := by
    refine ⟨hitc_ge3, hitc_nd, fun i hi ↦ ?_⟩
    have hu_mem : itc[i] ∈ itc := List.getElem_mem hi
    obtain ⟨hcld_lt, hpar_lt, hcld_tgt, hpar_tgt, hne_pc⟩ := hitc_cyc i hi
    have hcld_u := hcld_itc itc[i] hu_mem
    have hpar_u := hpar_itc itc[i] hu_mem
    dsimp only [M] at hcld_u hpar_u
    dsimp only at hcld_lt hpar_lt hcld_tgt hpar_tgt hne_pc
    have hcld_b : 0 ≤ (decodeStorage (C_cu.storage itc[i])).cld ∧
        (decodeStorage (C_cu.storage itc[i])).cld < (G.degree itc[i] : ℤ) := by
      rw [hcld_u]; omega
    have hpar_b : 0 ≤ (decodeStorage (C_cu.storage itc[i])).par ∧
        (decodeStorage (C_cu.storage itc[i])).par < (G.degree itc[i] : ℤ) := by
      rw [hpar_u]; omega
    refine ⟨hcld_b, hpar_b, ?_, ?_, ?_⟩
    · have ht := portTarget_congr_val (N := N) (u := itc[i])
        (p := ⟨(decodeStorage (C_cu.storage itc[i])).cld.toNat, by omega⟩)
        (q := ⟨((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node itc[i]).cld, hcld_lt⟩)
        (by dsimp only; rw [hcld_u]; omega)
      exact ht.trans hcld_tgt
    · have ht := portTarget_congr_val (N := N) (u := itc[i])
        (p := ⟨(decodeStorage (C_cu.storage itc[i])).par.toNat, by omega⟩)
        (q := ⟨if itc[i] = s then (dfsRun N s p₀ (dfsTermTime hG N s p₀)).entryPort
          else ((dfsRun N s p₀ (dfsTermTime hG N s p₀)).node itc[i]).par, hpar_lt⟩)
        (by dsimp only; rw [hpar_u]; omega)
      exact ht.trans hpar_tgt
    · rw [hpar_u, hcld_u]; exact_mod_cast hne_pc
  have hpost : CleanUpPhasePost N itc s stLC C_cu := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hus : u = s
      · rw [hus]
        exact ⟨hinvM.s_state.1, hinvM.s_state.2.1, hinvM.smemupd_false s⟩
      · have h1 : ((dfsRun N s p₀ M).node u).dfsstat = 1 := (hitc_iff u).mpr hu
        have hne0 : ((dfsRun N s p₀ M).node u).dfsstat ≠ 0 := by rw [h1]; decide
        have hbf : VisitedBefore N s p₀ M u := (dfsRun_visited_iff hG N s p₀ u).mp hne0
        have hnvf : ¬ VisitedFrom N s p₀ M M u := fun ⟨j, hj1, hj2, _⟩ ↦ by omega
        have hal := hinvM.after_last u hus hne0 hbf hnvf
        exact ⟨hal.1, by rw [hal.2.1, h1]; rfl, hinvM.smemupd_false u⟩
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨hcld, hpar, hcld_t, hpar_t, _⟩ := hori.2.2 i hi
      refine ⟨hpar, hcld, ?_, ?_, ?_⟩
      · rw [hpar_t]; exact List.getElem_mem _
      · rw [hcld_t]; exact List.getElem_mem _
      · set j := (i + itc.length - 1) % itc.length
        have hj : j < itc.length := Nat.mod_lt _ (by omega)
        obtain ⟨hcld_x, _, hcld_xt, _, _⟩ := hori.2.2 j hj
        have hjp1 : (j + 1) % itc.length = i := by
          dsimp only [j]
          rw [Nat.mod_add_mod]
          have hsub : i + itc.length - 1 + 1 = i + itc.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        set x := portTarget N itc[i] ⟨(decodeStorage (C_cu.storage itc[i])).par.toNat, by omega⟩
        have hx_eq : x = itc[j] := hpar_t
        have hcx' : 0 ≤ (decodeStorage (C_cu.storage x)).cld ∧
            (decodeStorage (C_cu.storage x)).cld < (G.degree x : ℤ) :=
          hx_eq.symm ▸ hcld_x
        refine ⟨hcx', ?_⟩
        have hpt := portTarget_eq_of_eq (N := N) hx_eq (by rw [hx_eq])
          (by omega : (decodeStorage (C_cu.storage x)).cld.toNat < G.degree x)
          (by omega : (decodeStorage (C_cu.storage itc[j])).cld.toNat < G.degree itc[j])
        exact hpt.trans (hcld_xt.trans (by congr 1))
    · intro u hnot
      have hne1 : ((dfsRun N s p₀ M).node u).dfsstat ≠ 1 := fun h ↦ hnot ((hitc_iff u).mp h)
      have hus : u ≠ s := fun h ↦ hnot (h.symm ▸ hitc0 ▸ List.getElem_mem (by omega))
      by_cases h0 : ((dfsRun N s p₀ M).node u).dfsstat = 0
      · rw [hinvM.unvisited_eq u h0]
        exact ⟨by rw [hinvDfs.dfsstat_eq u, h0], hinvDfs.sim_false u, hinvDfs.smemupd_false u⟩
      · have hbf : VisitedBefore N s p₀ M u := (dfsRun_visited_iff hG N s p₀ u).mp h0
        have hnvf : ¬ VisitedFrom N s p₀ M M u := fun ⟨j, hj1, hj2, _⟩ ↦ by omega
        have hal := hinvM.after_last u hus h0 hbf hnvf
        dsimp only [M] at hne1
        exact ⟨hal.1, by rw [hal.2.1]; simp [hne1], hinvM.smemupd_false u⟩
    · refine ⟨hinvM.s_preserved.1.trans hinvDfs.s_preserved.1, ?_,
        hinvM.s_preserved.2.1.trans hinvDfs.s_preserved.2.1⟩
      rw [hinvM.svars_eq s, hinvDfs.svars_eq s]; simp
  refine ⟨fun k hk1 hkM ↦ ⟨(hall k hk1 hkM).well, hnonleg k hk1 hkM⟩,
    hinvM.loc_eq.trans hMspec.2, hinvM.sloc_eq, hinvM.svars_eq,
    hinvM.s_preserved.1.trans hinvDfs.s_preserved.1,
    hinvM.s_preserved.2.1.trans hinvDfs.s_preserved.2.1,
    hinvM.s_preserved.2.2.trans hinvDfs.s_preserved.2.2,
    itc, hitc_ge3, hitc0, hitc1, hori, hpost⟩

end CleanUpPhase

end Papers.arxiv_2211_00332
