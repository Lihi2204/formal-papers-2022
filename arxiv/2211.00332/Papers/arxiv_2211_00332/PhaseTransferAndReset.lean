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

public import Papers.arxiv_2211_00332.PhaseCleanUp

/-!
# Memory Transfer Phase and Move-and-Reset Phase Correctness (Lemmas 3–4)

Formalizes Lemma 3 (`main.tex:756`) and Lemma 4 (`main.tex:766`) of Taichi Inoue,
Naoki Kitamura, Taisuke Izumi, and Toshimitsu Masuzawa,
*Computational Power of a Single Oblivious Mobile Agent in Two-Edge-Connected Graphs*
(`arXiv:2211.00332`).

## Main results

* `Papers.arxiv_2211_00332.transMem_phase_correct`: correctness of the Memory Transfer Phase
  (Lemma 3, `main.tex:756`) in `L = itc.length` rounds.
* `Papers.arxiv_2211_00332.moveReset_phase_correct`: correctness of the Move-and-Reset Phase
  (Lemma 4, `main.tex:766`) in `L + 1` rounds, restoring legality at `t = portTarget N s p₀`
  with `(spin_t, smem_t) = (revPort N s p₀, smem_s)`.
-/

public section

namespace Papers.arxiv_2211_00332

open SimpleGraph Cslib.Distributed.LocalGraph

section TransferAndReset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-! ### Cyclic port-transport helpers on an oriented ITC -/

omit [DecidableEq V] [G.LocallyFinite] in
private theorem itc_nodup_ne {itc : List V} (hnd : itc.Nodup) {i j : ℕ}
    (hi : i < itc.length) (hj : j < itc.length) (hne : i ≠ j) : itc[i] ≠ itc[j] := by
  intro heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)

omit [DecidableEq V] in
private theorem itc_revPort_cld {N : PortNumbering G} {itc : List V} {C : Config V}
    (hori : ItcCycleOriented N itc C) {i : ℕ} (hi : i < itc.length)
    (hcld : (decodeStorage (C.storage itc[i])).cld.toNat < G.degree itc[i]) :
    ((revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).cld.toNat, hcld⟩).val : ℤ) =
      (decodeStorage (C.storage (itc[(i + 1) % itc.length]'(Nat.mod_lt _ (by omega))))).par := by
  have hL := hori.1
  obtain ⟨hcld_i, _, hcld_tgt, _, _⟩ := hori.2.2 i hi
  set j := (i + 1) % itc.length
  have hj : j < itc.length := Nat.mod_lt _ (by omega)
  obtain ⟨_, hpar_j, _, hpar_tgt, _⟩ := hori.2.2 j hj
  have hj_prev : (j + itc.length - 1) % itc.length = i := by
    dsimp only [j]
    by_cases h : i + 1 < itc.length
    · rw [Nat.mod_eq_of_lt h]
      have hsub : i + 1 + itc.length - 1 = i + itc.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i + 1 = itc.length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have hrev_tgt : portTarget N (portTarget N itc[i]
        ⟨(decodeStorage (C.storage itc[i])).cld.toNat, hcld⟩)
      (revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).cld.toNat, hcld⟩) = itc[i] :=
    portTarget_revPort N _ _
  have hpar_tgt' : portTarget N itc[j]
      ⟨(decodeStorage (C.storage itc[j])).par.toNat, by omega⟩ = itc[i] := by
    rw [hpar_tgt]; congr 1
  have hrev_lt : (revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).cld.toNat, hcld⟩).val <
      G.degree itc[j] := by
    rw [← hcld_tgt]; exact (revPort N itc[i] _).isLt
  have hpt : portTarget N itc[j]
      ⟨(revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).cld.toNat, hcld⟩).val,
        hrev_lt⟩ = itc[i] := by
    have h1 := portTarget_eq_of_eq (N := N) hcld_tgt.symm rfl hrev_lt (revPort N itc[i] _).isLt
    exact h1.trans hrev_tgt
  have hval : (revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).cld.toNat, hcld⟩).val =
      (decodeStorage (C.storage itc[j])).par.toNat :=
    portTarget_eq_portTarget_iff.mp (hpt.trans hpar_tgt'.symm)
  dsimp only [j] at hpar_j hval
  omega

omit [DecidableEq V] in
private theorem itc_revPort_par {N : PortNumbering G} {itc : List V} {C : Config V}
    (hori : ItcCycleOriented N itc C) {i : ℕ} (hi : i < itc.length)
    (hpar : (decodeStorage (C.storage itc[i])).par.toNat < G.degree itc[i]) :
    ((revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).par.toNat, hpar⟩).val : ℤ) =
      (decodeStorage
        (C.storage (itc[(i + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega))))).cld := by
  have hL := hori.1
  obtain ⟨_, hpar_i, _, hpar_tgt, _⟩ := hori.2.2 i hi
  set j := (i + itc.length - 1) % itc.length
  have hj : j < itc.length := Nat.mod_lt _ (by omega)
  obtain ⟨hcld_j, _, hcld_tgt, _, _⟩ := hori.2.2 j hj
  have hj_next : (j + 1) % itc.length = i := by
    dsimp only [j]
    rw [Nat.mod_add_mod]
    have hsub : i + itc.length - 1 + 1 = i + itc.length := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hrev_tgt : portTarget N (portTarget N itc[i]
        ⟨(decodeStorage (C.storage itc[i])).par.toNat, hpar⟩)
      (revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).par.toNat, hpar⟩) = itc[i] :=
    portTarget_revPort N _ _
  have hcld_tgt' : portTarget N itc[j]
      ⟨(decodeStorage (C.storage itc[j])).cld.toNat, by omega⟩ = itc[i] := by
    rw [hcld_tgt]; congr 1
  have hrev_lt : (revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).par.toNat, hpar⟩).val <
      G.degree itc[j] := by
    rw [← hpar_tgt]; exact (revPort N itc[i] _).isLt
  have hpt : portTarget N itc[j]
      ⟨(revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).par.toNat, hpar⟩).val,
        hrev_lt⟩ = itc[i] := by
    have h1 := portTarget_eq_of_eq (N := N) hpar_tgt.symm rfl hrev_lt (revPort N itc[i] _).isLt
    exact h1.trans hrev_tgt
  have hval : (revPort N itc[i] ⟨(decodeStorage (C.storage itc[i])).par.toNat, hpar⟩).val =
      (decodeStorage (C.storage itc[j])).cld.toNat :=
    portTarget_eq_portTarget_iff.mp (hpt.trans hcld_tgt'.symm)
  dsimp only [j] at hcld_j hval
  omega

/-! ### Lemma 3: Memory Transfer Phase (`main.tex:756`) -/

private theorem stepConfig_simAlg_of_mainStep (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C : Config V} {B lam : ℕ} {u : V} {pVal : ℤ} {st' : SimStorage}
    (hwell : IsWellEncodedConfig C B lam) (hloc : C.loc = u)
    (hres : mainStep Astar (G.degree C.loc) C.entryPort (decodeStorage (C.storage C.loc)) =
      (pVal, st'))
    (hp_b : 0 ≤ pVal ∧ pVal < (G.degree u : ℤ))
    (hrange : st'.InRange B) (hlen : st'.svars.length ≤ lam) :
    let pOut : Fin (G.degree C.loc) := ⟨pVal.toNat, hloc.symm ▸ (by omega)⟩
    stepConfig N (simAlg Astar) C =
      { storage := Function.update C.storage C.loc (encodeStorage st')
        mem := false
        entryPort := (revPort N C.loc pOut).val
        loc := portTarget N C.loc pOut } ∧
    decodeStorage ((stepConfig N (simAlg Astar) C).storage u) = st' ∧
    (∀ w, w ≠ u → (stepConfig N (simAlg Astar) C).storage w = C.storage w) ∧
    IsWellEncodedConfig (stepConfig N (simAlg Astar) C) B lam := by
  set pOut : Fin (G.degree C.loc) := ⟨pVal.toNat, hloc.symm ▸ (by omega)⟩
  have hpOut : (mainStep Astar (G.degree C.loc) C.entryPort
      (decodeStorage (C.storage C.loc))).1 = (pOut.val : ℤ) := by
    rw [hres]; dsimp only [pOut]; omega
  have hrange' : (mainStep Astar (G.degree C.loc) C.entryPort
      (decodeStorage (C.storage C.loc))).2.InRange B := by
    rw [hres]; exact hrange
  have hlen' : (mainStep Astar (G.degree C.loc) C.entryPort
      (decodeStorage (C.storage C.loc))).2.svars.length ≤ lam := by
    rw [hres]; exact hlen
  obtain ⟨hC', hdec_loc, hother, hwell'⟩ :=
    stepConfig_simAlg_move N Astar hwell pOut hpOut hrange' hlen'
  rw [hres] at hC' hdec_loc
  exact ⟨hC', hloc ▸ hdec_loc, fun w hw ↦ hother w (hloc.symm ▸ hw), hwell'⟩

private theorem transMem_false_inv (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_cu : Config V} {B lam : ℕ} {itc : List V} {s : V} {stLC : SimStorage}
    (hwell : IsWellEncodedConfig C_cu B lam)
    (hloc : C_cu.loc = s)
    (hsloc : ∀ u, (decodeStorage (C_cu.storage u)).sloc = decide (u = s))
    (hori : ItcCycleOriented N itc C_cu)
    (hpost : CleanUpPhasePost N itc s stLC C_cu)
    (hitc0 : itc[0]'(by have := hori.1; omega) = s)
    (hsmem : (decodeStorage (C_cu.storage s)).smem = false) :
    ∀ r, r ≤ itc.length →
      let Cr := exec N (simAlg Astar) C_cu r
      Cr.loc = itc[r % itc.length]'(Nat.mod_lt _ (by have := hori.1; omega)) ∧
      (0 < r → Cr.entryPort =
        (decodeStorage
          (C_cu.storage (itc[r % itc.length]'(Nat.mod_lt _ (by have := hori.1; omega))))).par) ∧
      IsWellEncodedConfig Cr B lam ∧
      (∀ u, u ∉ itc → Cr.storage u = C_cu.storage u) ∧
      (∀ (i : ℕ) (hi : i < itc.length),
        if i < r then
          decodeStorage (Cr.storage itc[i]) =
            { decodeStorage (C_cu.storage itc[i]) with smemupd := true, smem := false }
        else
          Cr.storage itc[i] = C_cu.storage itc[i]) := by
  have hL : 3 ≤ itc.length := hori.1
  have hnd : itc.Nodup := hori.2.1
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨?_, fun h ↦ by omega, hwell, fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
    · simp only [exec_zero, Nat.zero_mod, hloc, hitc0]
    · simp only [Nat.not_lt_zero, ↓reduceIte, exec_zero]
  | succ m ih =>
    intro hmL
    have hm_lt : m < itc.length := by omega
    obtain ⟨hloc_m, hep_m, hwell_m, hout_m, hitc_m⟩ := ih (le_of_lt hm_lt)
    set Cm := exec N (simAlg Astar) C_cu m
    set u := itc[m]
    have hmod_m : m % itc.length = m := Nat.mod_eq_of_lt hm_lt
    have hloc_u : Cm.loc = u := by rw [hloc_m]; congr 1
    have hst_eq : Cm.storage u = C_cu.storage u := by
      have h := hitc_m m hm_lt
      simp only [lt_irrefl, ↓reduceIte] at h
      exact h
    set st := decodeStorage (C_cu.storage u)
    have hst_dec : decodeStorage (Cm.storage u) = st := congrArg decodeStorage hst_eq
    have hu_mem : u ∈ itc := List.getElem_mem hm_lt
    obtain ⟨hstat0, hsim1, hupd0⟩ := hpost.1 u hu_mem
    change st.dfsstat = 0 at hstat0
    change st.sim = true at hsim1
    change st.smemupd = false at hupd0
    obtain ⟨hcld_b, hpar_b, hcld_tgt, _, _⟩ := hori.2.2 m hm_lt
    change 0 ≤ st.cld ∧ st.cld < (G.degree u : ℤ) at hcld_b
    change 0 ≤ st.par ∧ st.par < (G.degree u : ℤ) at hpar_b
    have hwe_u := decodeStorage_wellEncoded hwell u
    have hrange_u : st.InRange B := hwe_u.1
    have hlen_u : st.svars.length ≤ lam := hwe_u.2
    have hmain_eq : mainStep Astar (G.degree u) Cm.entryPort st =
        (st.cld, { st with smemupd := true, smem := false }) := by
      rw [mainStep_of_dfsstat_zero_sim Astar (G.degree u) Cm.entryPort hupd0 hstat0 hsim1]
      by_cases hm0 : m = 0
      · have hus : u = s := by dsimp only [u]; rw [← hitc0]; congr 1
        have hsloc_u : st.sloc = true := by dsimp only [st]; rw [hsloc u]; simp [hus]
        have hsmem_u : st.smem = false := by dsimp only [st]; rw [hus]; exact hsmem
        rw [transMemStep_of_sloc_false Cm.entryPort hsloc_u hsmem_u, ← hsmem_u]
      · have hus : u ≠ s := by
          rw [← hitc0]
          exact itc_nodup_ne hnd hm_lt (by omega) hm0
        have hsloc_u : st.sloc = false := by dsimp only [st]; rw [hsloc u]; simp [hus]
        have hep_par : Cm.entryPort = st.par := by
          have h := hep_m (by omega)
          have heq_idx : itc[m % itc.length]'(Nat.mod_lt _ (by omega)) = u := by
            dsimp only [u]; congr 1
          rw [h, heq_idx]
        exact transMemStep_of_not_sloc_par Cm.entryPort hsloc_u hep_par
    have hres_eq : mainStep Astar (G.degree Cm.loc) Cm.entryPort
        (decodeStorage (Cm.storage Cm.loc)) =
        (st.cld, { st with smemupd := true, smem := false }) := by
      rw [hloc_u, hst_dec]; exact hmain_eq
    set pOut : Fin (G.degree Cm.loc) :=
      ⟨st.cld.toNat, hloc_u.symm ▸ (by omega : st.cld.toNat < G.degree u)⟩
    obtain ⟨hCm1, hdec_step, hother, hwell'⟩ :=
      stepConfig_simAlg_of_mainStep N Astar hwell_m hloc_u hres_eq hcld_b hrange_u hlen_u
    have hdec_u : decodeStorage ((exec N (simAlg Astar) C_cu (m + 1)).storage u) =
        { st with smemupd := true, smem := false } := by
      rw [exec_succ]; exact hdec_step
    have hst_ne : ∀ w, w ≠ u →
        (exec N (simAlg Astar) C_cu (m + 1)).storage w = Cm.storage w := by
      intro w hw; rw [exec_succ]; exact hother w hw
    have hcld_lt : st.cld.toNat < G.degree u := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [exec_succ, hCm1]; dsimp only
      have hpt := portTarget_eq_of_eq (N := N) hloc_u rfl pOut.isLt hcld_lt
      exact hpt.trans hcld_tgt
    · intro _
      rw [exec_succ, hCm1]; dsimp only
      have hrv := revPort_val_eq_of_eq (N := N) hloc_u rfl pOut.isLt hcld_lt
      rw [show ((revPort N Cm.loc pOut).val : ℤ) =
        ((revPort N u ⟨st.cld.toNat, hcld_lt⟩).val : ℤ) from congrArg Nat.cast hrv]
      exact itc_revPort_cld hori hm_lt hcld_lt
    · rw [exec_succ]; exact hwell'
    · intro w hw
      have hwu : w ≠ u := fun h ↦ hw (h ▸ hu_mem)
      rw [hst_ne w hwu]; exact hout_m w hw
    · intro i hi
      by_cases him : i = m
      · subst him
        simp only [Nat.lt_succ_self, ↓reduceIte]
        exact hdec_u
      · have hiu : itc[i] ≠ u := itc_nodup_ne hnd hi hm_lt him
        rw [hst_ne itc[i] hiu]
        have hprev := hitc_m i hi
        by_cases hilt : i < m
        · have hilt1 : i < m + 1 := Nat.lt_succ_of_lt hilt
          simp only [hilt, hilt1, ↓reduceIte] at hprev ⊢
          exact hprev
        · have hnlt1 : ¬ (i < m + 1) := by omega
          simp only [hilt, hnlt1, ↓reduceIte] at hprev ⊢
          exact hprev

private theorem transMem_true_inv (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_cu : Config V} {B lam : ℕ} {itc : List V} {s : V} {stLC : SimStorage}
    (hwell : IsWellEncodedConfig C_cu B lam)
    (hloc : C_cu.loc = s)
    (hsloc : ∀ u, (decodeStorage (C_cu.storage u)).sloc = decide (u = s))
    (hori : ItcCycleOriented N itc C_cu)
    (hpost : CleanUpPhasePost N itc s stLC C_cu)
    (hitc0 : itc[0]'(by have := hori.1; omega) = s)
    (hsmem : (decodeStorage (C_cu.storage s)).smem = true) :
    ∀ r, r ≤ itc.length →
      let Cr := exec N (simAlg Astar) C_cu r
      Cr.loc = itc[(itc.length - r) % itc.length]'(Nat.mod_lt _ (by have := hori.1; omega)) ∧
      (0 < r → Cr.entryPort =
        (decodeStorage
          (C_cu.storage
            (itc[(itc.length - r) % itc.length]'(Nat.mod_lt _ (by have := hori.1; omega))))).cld) ∧
      IsWellEncodedConfig Cr B lam ∧
      (∀ u, u ∉ itc → Cr.storage u = C_cu.storage u) ∧
      (∀ (i : ℕ) (hi : i < itc.length),
        if (i = 0 ∧ 0 < r) ∨ itc.length - r < i then
          decodeStorage (Cr.storage itc[i]) =
            { decodeStorage (C_cu.storage itc[i]) with smemupd := true, smem := true }
        else
          Cr.storage itc[i] = C_cu.storage itc[i]) := by
  have hL : 3 ≤ itc.length := hori.1
  have hnd : itc.Nodup := hori.2.1
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨?_, fun h ↦ by omega, hwell, fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
    · simp only [exec_zero, Nat.sub_zero, Nat.mod_self, hloc, hitc0]
    · have hcond : ¬ ((i = 0 ∧ 0 < 0) ∨ itc.length - 0 < i) := by omega
      simp only [hcond, ↓reduceIte, exec_zero]
  | succ m ih =>
    intro hmL
    have hm_lt : m < itc.length := by omega
    obtain ⟨hloc_m, hep_m, hwell_m, hout_m, hitc_m⟩ := ih (le_of_lt hm_lt)
    set Cm := exec N (simAlg Astar) C_cu m
    set idx := (itc.length - m) % itc.length
    have hidx_lt : idx < itc.length := Nat.mod_lt _ (by omega)
    set u := itc[idx]
    have hloc_u : Cm.loc = u := hloc_m
    have hidx_val : idx = if m = 0 then 0 else itc.length - m := by
      dsimp only [idx]
      split_ifs with h
      · subst h; simp
      · exact Nat.mod_eq_of_lt (by omega)
    have hnot_upd : ¬ ((idx = 0 ∧ 0 < m) ∨ itc.length - m < idx) := by
      rw [hidx_val]; split_ifs <;> omega
    have hst_eq : Cm.storage u = C_cu.storage u := by
      have h := hitc_m idx hidx_lt
      simp only [hnot_upd, ↓reduceIte] at h
      exact h
    set st := decodeStorage (C_cu.storage u)
    have hst_dec : decodeStorage (Cm.storage u) = st := congrArg decodeStorage hst_eq
    have hu_mem : u ∈ itc := List.getElem_mem hidx_lt
    obtain ⟨hstat0, hsim1, hupd0⟩ := hpost.1 u hu_mem
    change st.dfsstat = 0 at hstat0
    change st.sim = true at hsim1
    change st.smemupd = false at hupd0
    obtain ⟨hcld_b, hpar_b, _, hpar_tgt, hpar_ne_cld⟩ := hori.2.2 idx hidx_lt
    change 0 ≤ st.cld ∧ st.cld < (G.degree u : ℤ) at hcld_b
    change 0 ≤ st.par ∧ st.par < (G.degree u : ℤ) at hpar_b
    change st.par ≠ st.cld at hpar_ne_cld
    have hwe_u := decodeStorage_wellEncoded hwell u
    have hrange_u : st.InRange B := hwe_u.1
    have hlen_u : st.svars.length ≤ lam := hwe_u.2
    have hmain_eq : mainStep Astar (G.degree u) Cm.entryPort st =
        (st.par, { st with smemupd := true, smem := true }) := by
      rw [mainStep_of_dfsstat_zero_sim Astar (G.degree u) Cm.entryPort hupd0 hstat0 hsim1]
      by_cases hm0 : m = 0
      · have hidx0 : idx = 0 := by rw [hidx_val]; simp [hm0]
        have hus : u = s := by dsimp only [u]; rw [← hitc0]; congr 1
        have hsloc_u : st.sloc = true := by dsimp only [st]; rw [hsloc u]; simp [hus]
        have hsmem_u : st.smem = true := by dsimp only [st]; rw [hus]; exact hsmem
        rw [transMemStep_of_sloc_true Cm.entryPort hsloc_u hsmem_u, ← hsmem_u]
      · have hidx_ne0 : idx ≠ 0 := by rw [hidx_val]; simp [hm0]; omega
        have hus : u ≠ s := by
          rw [← hitc0]
          exact itc_nodup_ne hnd hidx_lt (by omega) hidx_ne0
        have hsloc_u : st.sloc = false := by dsimp only [st]; rw [hsloc u]; simp [hus]
        have hep_cld : Cm.entryPort = st.cld := hep_m (by omega)
        have hep_ne_par : Cm.entryPort ≠ st.par := by rw [hep_cld]; exact hpar_ne_cld.symm
        exact transMemStep_of_not_sloc_ne_par Cm.entryPort hsloc_u hep_ne_par
    have hres_eq : mainStep Astar (G.degree Cm.loc) Cm.entryPort
        (decodeStorage (Cm.storage Cm.loc)) =
        (st.par, { st with smemupd := true, smem := true }) := by
      rw [hloc_u, hst_dec]; exact hmain_eq
    set pOut : Fin (G.degree Cm.loc) :=
      ⟨st.par.toNat, hloc_u.symm ▸ (by omega : st.par.toNat < G.degree u)⟩
    obtain ⟨hCm1, hdec_step, hother, hwell'⟩ :=
      stepConfig_simAlg_of_mainStep N Astar hwell_m hloc_u hres_eq hpar_b hrange_u hlen_u
    have hdec_u : decodeStorage ((exec N (simAlg Astar) C_cu (m + 1)).storage u) =
        { st with smemupd := true, smem := true } := by
      rw [exec_succ]; exact hdec_step
    have hst_ne : ∀ w, w ≠ u →
        (exec N (simAlg Astar) C_cu (m + 1)).storage w = Cm.storage w := by
      intro w hw; rw [exec_succ]; exact hother w hw
    have hnext_idx : (idx + itc.length - 1) % itc.length = (itc.length - (m + 1)) % itc.length := by
      rw [hidx_val]
      split_ifs with h
      · subst h; simp
      · have hsub :
            itc.length - m + itc.length - 1 = (itc.length - (m + 1)) + itc.length := by omega
        rw [hsub, Nat.add_mod_right]
    have hpar_lt : st.par.toNat < G.degree u := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [exec_succ, hCm1]; dsimp only
      have hpt := portTarget_eq_of_eq (N := N) hloc_u rfl pOut.isLt hpar_lt
      exact hpt.trans (hpar_tgt.trans (by congr 1))
    · intro _
      rw [exec_succ, hCm1]; dsimp only
      have hrv := revPort_val_eq_of_eq (N := N) hloc_u rfl pOut.isLt hpar_lt
      rw [show ((revPort N Cm.loc pOut).val : ℤ) =
        ((revPort N u ⟨st.par.toNat, hpar_lt⟩).val : ℤ) from congrArg Nat.cast hrv]
      have h := itc_revPort_par hori hidx_lt hpar_lt
      have heq_idx : itc[(idx + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) =
          itc[(itc.length - (m + 1)) % itc.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      rw [h, heq_idx]
    · rw [exec_succ]; exact hwell'
    · intro w hw
      have hwu : w ≠ u := fun h ↦ hw (h ▸ hu_mem)
      rw [hst_ne w hwu]; exact hout_m w hw
    · intro i hi
      by_cases hi_idx : i = idx
      · subst hi_idx
        have hcond1 : (idx = 0 ∧ 0 < m + 1) ∨ itc.length - (m + 1) < idx := by
          rw [hidx_val]; split_ifs <;> omega
        simp only [hcond1, ↓reduceIte]
        exact hdec_u
      · have hiu : itc[i] ≠ u := itc_nodup_ne hnd hi hidx_lt hi_idx
        rw [hst_ne itc[i] hiu]
        have hprev := hitc_m i hi
        have hiff : ((i = 0 ∧ 0 < m + 1) ∨ itc.length - (m + 1) < i) ↔
            ((i = 0 ∧ 0 < m) ∨ itc.length - m < i) := by
          rw [hidx_val] at hi_idx
          split_ifs at hi_idx <;> omega
        by_cases hc : (i = 0 ∧ 0 < m) ∨ itc.length - m < i
        · have hc1 : (i = 0 ∧ 0 < m + 1) ∨ itc.length - (m + 1) < i := hiff.mpr hc
          simp only [hc, hc1, ↓reduceIte] at hprev ⊢
          exact hprev
        · have hc1 : ¬ ((i = 0 ∧ 0 < m + 1) ∨ itc.length - (m + 1) < i) := fun h ↦ hc (hiff.mp h)
          simp only [hc, hc1, ↓reduceIte] at hprev ⊢
          exact hprev

/-- **Lemma 3 (`main.tex:756`)**: Starting from the resultant configuration `C_cu` of the Clean-up
Phase at `s = itc[0]`, the Memory Transfer Phase executes for `L = itc.length` rounds, stays
well-encoded and non-legal throughout `1 ≤ r ≤ L`, returns to `s`, preserves `ItcCycleOriented`,
and achieves `TransMemPhasePost` (Definition 6). -/
theorem transMem_phase_correct (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_cu : Config V} {B lam : ℕ} {itc : List V} {s : V} {stLC : SimStorage}
    (hwell : IsWellEncodedConfig C_cu B lam)
    (hloc : C_cu.loc = s)
    (hsloc : ∀ u, (decodeStorage (C_cu.storage u)).sloc = decide (u = s))
    (hori : ItcCycleOriented N itc C_cu)
    (hpost : CleanUpPhasePost N itc s stLC C_cu)
    (hitc0 : itc[0]'(by have := hori.1; omega) = s) :
    let L := itc.length
    let C_tm := exec N (simAlg Astar) C_cu L
    let b := (decodeStorage (C_cu.storage s)).smem
    (∀ r, 1 ≤ r → r ≤ L →
      IsWellEncodedConfig (exec N (simAlg Astar) C_cu r) B lam ∧
      ¬ IsLegalConfig (exec N (simAlg Astar) C_cu r)) ∧
    C_tm.loc = s ∧
    (∀ u, u ∉ itc → C_tm.storage u = C_cu.storage u) ∧
    (∀ u, u ∈ itc → decodeStorage (C_tm.storage u) =
      { decodeStorage (C_cu.storage u) with smemupd := true, smem := b }) ∧
    ItcCycleOriented N itc C_tm ∧
    TransMemPhasePost itc s stLC C_tm := by
  have hL : 3 ≤ itc.length := hori.1
  set L := itc.length
  set C_tm := exec N (simAlg Astar) C_cu L
  set b := (decodeStorage (C_cu.storage s)).smem
  have hmain :
      (∀ r, 1 ≤ r → r ≤ L →
        IsWellEncodedConfig (exec N (simAlg Astar) C_cu r) B lam ∧
        ¬ IsLegalConfig (exec N (simAlg Astar) C_cu r)) ∧
      C_tm.loc = s ∧
      (∀ u, u ∉ itc → C_tm.storage u = C_cu.storage u) ∧
      (∀ u, u ∈ itc → decodeStorage (C_tm.storage u) =
        { decodeStorage (C_cu.storage u) with smemupd := true, smem := b }) := by
    cases hb : b with
    | false =>
      have hall := transMem_false_inv N Astar hwell hloc hsloc hori hpost hitc0 hb
      have hL_spec := hall L le_rfl
      refine ⟨fun r hr1 hrL ↦ ?_, ?_, hL_spec.2.2.2.1, fun u hu ↦ ?_⟩
      · have hr := hall r hrL
        refine ⟨hr.2.2.1, fun hleg ↦ ?_⟩
        have h0 := hr.2.2.2.2 0 (by omega)
        have h0r : 0 < r := by omega
        simp only [h0r, ↓reduceIte, hitc0] at h0
        have hsim := (hleg.1 s).2.1
        rw [h0] at hsim
        have h1 := (hpost.1 s (hitc0 ▸ List.getElem_mem (by omega))).2.1
        rw [h1] at hsim; exact Bool.noConfusion hsim
      · rw [hL_spec.1]; dsimp only [L]; simp only [Nat.mod_self, hitc0]
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have h := hL_spec.2.2.2.2 i hi
        have hiL : i < L := hi
        simp only [hiL, ↓reduceIte] at h
        exact h
    | true =>
      have hall := transMem_true_inv N Astar hwell hloc hsloc hori hpost hitc0 hb
      have hL_spec := hall L le_rfl
      refine ⟨fun r hr1 hrL ↦ ?_, ?_, hL_spec.2.2.2.1, fun u hu ↦ ?_⟩
      · have hr := hall r hrL
        refine ⟨hr.2.2.1, fun hleg ↦ ?_⟩
        have h0 := hr.2.2.2.2 0 (by omega)
        have hc : (0 = 0 ∧ 0 < r) ∨ itc.length - r < 0 := Or.inl ⟨rfl, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), hitc0] at h0
        have hsim := (hleg.1 s).2.1
        rw [h0] at hsim
        have h1 := (hpost.1 s (hitc0 ▸ List.getElem_mem (by omega))).2.1
        rw [h1] at hsim; exact Bool.noConfusion hsim
      · rw [hL_spec.1]; dsimp only [L]; simp only [Nat.sub_self, Nat.zero_mod, hitc0]
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have h := hL_spec.2.2.2.2 i hi
        have hc : (i = 0 ∧ 0 < L) ∨ itc.length - L < i := by omega
        simp only [hc, ↓reduceIte] at h
        exact h
  obtain ⟨hr_all, hloc_tm, hout_tm, hitc_tm⟩ := hmain
  have hori_tm : ItcCycleOriented N itc C_tm := by
    refine ⟨hori.1, hori.2.1, fun i hi ↦ ?_⟩
    have hmem : itc[i] ∈ itc := List.getElem_mem hi
    have hdec := hitc_tm itc[i] hmem
    have h := hori.2.2 i hi
    simpa only [hdec] using h
  have hpost_tm : TransMemPhasePost itc s stLC C_tm := by
    have hs_mem : s ∈ itc := hitc0 ▸ List.getElem_mem (by omega)
    have hdec_s := hitc_tm s hs_mem
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · have hdec := hitc_tm u hu
      obtain ⟨h0, h1, _⟩ := hpost.1 u hu
      rw [hdec, hdec_s]
      exact ⟨h0, h1, rfl, rfl⟩
    · rw [hout_tm u hu]; exact hpost.2.2.1 u hu
    · rw [hdec_s]
      exact ⟨hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2⟩
  exact ⟨hr_all, hloc_tm, hout_tm, hitc_tm, hori_tm, hpost_tm⟩

/-! ### Lemma 4: Move-and-Reset Phase (`main.tex:766`) -/

private theorem moveReset_loop_inv (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_tm : Config V} {B lam : ℕ} {itc : List V} {s : V} (p₀ : Fin (G.degree s))
    (hwell : IsWellEncodedConfig C_tm B lam)
    (hloc : C_tm.loc = s)
    (hsloc : ∀ u, (decodeStorage (C_tm.storage u)).sloc = decide (u = s))
    (hori : ItcCycleOriented N itc C_tm)
    (hitc0 : itc[0]'(by have := hori.1; omega) = s)
    (hitc1 : itc[1]'(by have := hori.1; omega) = portTarget N s p₀)
    (hitc_flags : ∀ u, u ∈ itc →
      (decodeStorage (C_tm.storage u)).dfsstat = 0 ∧
      (decodeStorage (C_tm.storage u)).sim = true ∧
      (decodeStorage (C_tm.storage u)).smemupd = true)
    (hspout : (decodeStorage (C_tm.storage s)).spout = (p₀.val : ℤ)) :
    ∀ j, j ≤ itc.length - 1 →
      let Cj := exec N (simAlg Astar) C_tm (j + 2)
      let t := portTarget N s p₀
      Cj.loc = itc[(itc.length - j) % itc.length]'(Nat.mod_lt _ (by have := hori.1; omega)) ∧
      Cj.entryPort =
        (decodeStorage
          (C_tm.storage
            (itc[(itc.length - j) % itc.length]'(Nat.mod_lt _ (by have := hori.1; omega))))).cld ∧
      IsWellEncodedConfig Cj B lam ∧
      (∀ u, u ∉ itc → Cj.storage u = C_tm.storage u) ∧
      decodeStorage (Cj.storage t) =
        { decodeStorage (C_tm.storage t) with
          sloc := true, spin := ((revPort N s p₀).val : ℤ),
          sim := false, smemupd := false } ∧
      decodeStorage (Cj.storage s) =
        (if j = 0 then
          { decodeStorage (C_tm.storage s) with sloc := false }
        else
          { decodeStorage (C_tm.storage s) with
            sloc := false, sim := false, smemupd := false }) ∧
      (∀ (i : ℕ) (hi : i < itc.length), 2 ≤ i →
        if itc.length - j < i then
          decodeStorage (Cj.storage itc[i]) =
            { decodeStorage (C_tm.storage itc[i]) with sim := false, smemupd := false }
        else
          Cj.storage itc[i] = C_tm.storage itc[i]) := by
  have hL : 3 ≤ itc.length := hori.1
  have hnd : itc.Nodup := hori.2.1
  set t := portTarget N s p₀
  have ht_ne_s : t ≠ s := portTarget_ne_self N s p₀
  have hs_mem : s ∈ itc := hitc0 ▸ List.getElem_mem (by omega)
  have ht_mem : t ∈ itc := hitc1 ▸ List.getElem_mem (by omega)
  have hcld_s_eq : (decodeStorage (C_tm.storage s)).cld = (p₀.val : ℤ) := by
    obtain ⟨hcld0, _, hcld0_tgt, _, _⟩ := hori.2.2 0 (by omega)
    have hmod1 : (0 + 1) % itc.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hcld_s_lt : (decodeStorage (C_tm.storage s)).cld.toNat < G.degree s := by
      rw [← hitc0]; omega
    have h0_le : 0 ≤ (decodeStorage (C_tm.storage s)).cld := by
      rw [← hitc0]; exact hcld0.1
    have hpt1 : portTarget N s ⟨(decodeStorage (C_tm.storage s)).cld.toNat, hcld_s_lt⟩ =
        portTarget N s p₀ := by
      have h1 := portTarget_eq_of_eq (N := N) hitc0.symm (by rw [← hitc0]) hcld_s_lt (by omega)
      exact h1.trans (hcld0_tgt.trans (by simpa [hmod1] using hitc1))
    have hval : (decodeStorage (C_tm.storage s)).cld.toNat = p₀.val :=
      portTarget_eq_portTarget_iff.mp hpt1
    omega
  have hpar_t_eq : (decodeStorage (C_tm.storage t)).par = ((revPort N s p₀).val : ℤ) := by
    obtain ⟨hcld0, _, _, _, _⟩ := hori.2.2 0 (by omega)
    have hrev0 := itc_revPort_cld hori (i := 0) (by omega) (by omega)
    have hmod1 : (0 + 1) % itc.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hrv_eq : (revPort N itc[0]
        ⟨(decodeStorage (C_tm.storage itc[0])).cld.toNat, by omega⟩).val =
        (revPort N s p₀).val :=
      revPort_val_eq_of_eq hitc0 (by rw [hitc0, hcld_s_eq]; exact Int.toNat_natCast p₀.val)
        (by omega) p₀.isLt
    have hidx1 : itc[(0 + 1) % itc.length]'(Nat.mod_lt _ (by omega)) = t :=
      (by congr 1 : itc[(0 + 1) % itc.length]'(Nat.mod_lt _ (by omega)) =
        itc[1]'(by omega)).trans hitc1
    rw [hidx1] at hrev0
    rw [← hrev0, hrv_eq]
  -- Step `0 → 1`: leave `s` via `spout = p₀` to `t`, setting `sloc_s := false`.
  have hstep1 :
      let C1 := exec N (simAlg Astar) C_tm 1
      C1.loc = t ∧
      C1.entryPort = ((revPort N s p₀).val : ℤ) ∧
      IsWellEncodedConfig C1 B lam ∧
      decodeStorage (C1.storage s) = { decodeStorage (C_tm.storage s) with sloc := false } ∧
      (∀ w, w ≠ s → C1.storage w = C_tm.storage w) := by
    set stS := decodeStorage (C_tm.storage s)
    obtain ⟨_, _, hupdS⟩ := hitc_flags s hs_mem
    change stS.smemupd = true at hupdS
    have hslocS : stS.sloc = true := by dsimp only [stS]; rw [hsloc s]; simp
    have hspoutS : stS.spout = (p₀.val : ℤ) := hspout
    have hmainS : mainStep Astar (G.degree s) C_tm.entryPort stS =
        ((p₀.val : ℤ), { stS with sloc := false }) := by
      rw [mainStep_of_smemupd Astar (G.degree s) C_tm.entryPort hupdS,
        moveResetStep_of_sloc C_tm.entryPort hslocS, hspoutS]
    have hres_eq : mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc)) =
        ((p₀.val : ℤ), { stS with sloc := false }) := by
      rw [hloc]; exact hmainS
    have hwe_s := decodeStorage_wellEncoded hwell s
    set pOut : Fin (G.degree C_tm.loc) := ⟨p₀.val, hloc.symm ▸ p₀.isLt⟩
    have hrange1 : (mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc))).2.InRange B := by
      rw [hres_eq]; exact hwe_s.1
    have hlen1 : (mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc))).2.svars.length ≤ lam := by
      rw [hres_eq]; exact hwe_s.2
    obtain ⟨hC1, _, hother1, hwell1⟩ :=
      stepConfig_simAlg_move N Astar hwell pOut (by rw [hres_eq]) hrange1 hlen1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [exec_succ, exec_zero, hC1]; dsimp only
      exact portTarget_eq_of_eq hloc rfl pOut.isLt p₀.isLt
    · rw [exec_succ, exec_zero, hC1]; dsimp only
      exact congrArg Nat.cast (revPort_val_eq_of_eq hloc rfl pOut.isLt p₀.isLt)
    · rw [exec_succ, exec_zero]; exact hwell1
    · rw [exec_succ, exec_zero, hC1]; dsimp only
      rw [hres_eq, hloc, Function.update_self]
      exact decodeStorage_encodeStorage hwe_s.1.nonNegShift
    · intro w hw
      rw [exec_succ, exec_zero]; exact hother1 w (hloc.symm ▸ hw)
  -- Step `1 → 2`: at `t`, `entryPort = par_t`, set `(sloc, spin, sim, smemupd)_t`, return to `s`.
  have hstep2 :
      let C2 := exec N (simAlg Astar) C_tm 2
      C2.loc = s ∧
      C2.entryPort = (decodeStorage (C_tm.storage s)).cld ∧
      IsWellEncodedConfig C2 B lam ∧
      decodeStorage (C2.storage t) =
        { decodeStorage (C_tm.storage t) with
          sloc := true, spin := ((revPort N s p₀).val : ℤ),
          sim := false, smemupd := false } ∧
      decodeStorage (C2.storage s) = { decodeStorage (C_tm.storage s) with sloc := false } ∧
      (∀ w, w ≠ s → w ≠ t → C2.storage w = C_tm.storage w) := by
    obtain ⟨hloc1, hep1, hwell1, hdec1_s, hother1⟩ := hstep1
    set C1 := exec N (simAlg Astar) C_tm 1
    set stT := decodeStorage (C_tm.storage t)
    have hst1_t : C1.storage t = C_tm.storage t := hother1 t ht_ne_s
    have hdec1_t : decodeStorage (C1.storage t) = stT := congrArg decodeStorage hst1_t
    obtain ⟨_, _, hupdT⟩ := hitc_flags t ht_mem
    change stT.smemupd = true at hupdT
    have hslocT : stT.sloc = false := by dsimp only [stT]; rw [hsloc t]; simp [ht_ne_s]
    have hep1_par : C1.entryPort = stT.par := hep1.trans hpar_t_eq.symm
    have hmainT : mainStep Astar (G.degree t) C1.entryPort stT =
        (stT.par,
          { stT with
            sloc := true, spin := ((revPort N s p₀).val : ℤ),
            sim := false, smemupd := false }) := by
      rw [mainStep_of_smemupd Astar (G.degree t) C1.entryPort hupdT,
        moveResetStep_of_not_sloc_par C1.entryPort hslocT hep1_par, hep1_par, hpar_t_eq]
    have hres_eq : mainStep Astar (G.degree C1.loc) C1.entryPort
        (decodeStorage (C1.storage C1.loc)) =
        (stT.par,
          { stT with
            sloc := true, spin := ((revPort N s p₀).val : ℤ),
            sim := false, smemupd := false }) := by
      rw [hloc1, hdec1_t]; exact hmainT
    have hwe_t := decodeStorage_wellEncoded hwell t
    obtain ⟨_, hpar1, _, hpar1_tgt, _⟩ := hori.2.2 1 (by omega)
    have hparT_lt : (revPort N s p₀).val < G.degree t := (revPort N s p₀).isLt
    set pOut : Fin (G.degree C1.loc) :=
      ⟨(revPort N s p₀).val, hloc1.symm ▸ hparT_lt⟩
    have hpOut : (mainStep Astar (G.degree C1.loc) C1.entryPort
        (decodeStorage (C1.storage C1.loc))).1 = (pOut.val : ℤ) := by
      rw [hres_eq, hpar_t_eq]
    have hrange2 : (mainStep Astar (G.degree C1.loc) C1.entryPort
        (decodeStorage (C1.storage C1.loc))).2.InRange B := by
      rw [hres_eq]
      rcases hwe_t.1 with ⟨_, h2, h3, h4, h5, h6⟩
      have hpar_r : -1 ≤ stT.par ∧ stT.par ≤ (B : ℤ) := h3
      rw [hpar_t_eq] at hpar_r
      exact SimStorage.inRange_of_bounds hpar_r h2 h3 h4 h5 h6
    have hlen2 : (mainStep Astar (G.degree C1.loc) C1.entryPort
        (decodeStorage (C1.storage C1.loc))).2.svars.length ≤ lam := by
      rw [hres_eq]; exact hwe_t.2
    obtain ⟨hC2, _, hother2, hwell2⟩ :=
      stepConfig_simAlg_move N Astar hwell1 pOut hpOut hrange2 hlen2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [exec_succ, hC2]; dsimp only
      have hpt := portTarget_eq_of_eq (N := N) hloc1 rfl pOut.isLt hparT_lt
      exact hpt.trans (portTarget_revPort N s p₀)
    · rw [exec_succ, hC2]; dsimp only
      have hrv := revPort_val_eq_of_eq (N := N) hloc1 rfl pOut.isLt hparT_lt
      rw [show ((revPort N C1.loc pOut).val : ℤ) =
        ((revPort N t (revPort N s p₀)).val : ℤ) from congrArg Nat.cast hrv,
        revPort_revPort_val, hcld_s_eq]
    · rw [exec_succ]; exact hwell2
    · rw [exec_succ, hC2]; dsimp only
      rw [hres_eq, hloc1, Function.update_self]
      have hr : ({ stT with
          sloc := true, spin := ((revPort N s p₀).val : ℤ),
          sim := false, smemupd := false } : SimStorage).NonNegShift := by
        have := hrange2.nonNegShift; rw [hres_eq] at this; exact this
      exact decodeStorage_encodeStorage hr
    · rw [exec_succ, hother2 s (hloc1.symm ▸ ht_ne_s.symm)]; exact hdec1_s
    · intro w hws hwt
      rw [exec_succ, hother2 w (hloc1.symm ▸ hwt), hother1 w hws]
  -- Induction on `j` for `0 ≤ j ≤ L - 1`.
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hloc2, hep2, hwell2, hdec2_t, hdec2_s, hother2⟩ := hstep2
    refine ⟨?_, ?_, hwell2, ?_, hdec2_t, ?_, ?_⟩
    · simp only [Nat.sub_zero, Nat.mod_self, hitc0]; exact hloc2
    · simp only [Nat.sub_zero, Nat.mod_self, hitc0]; exact hep2
    · intro u hu
      have hus : u ≠ s := fun h ↦ hu (h ▸ hs_mem)
      have hut : u ≠ t := fun h ↦ hu (h ▸ ht_mem)
      exact hother2 u hus hut
    · simp only [↓reduceIte]; exact hdec2_s
    · intro i hi hi2
      have hnot : ¬ (itc.length - 0 < i) := by omega
      simp only [hnot, ↓reduceIte]
      have hus : itc[i] ≠ s := hitc0 ▸ itc_nodup_ne hnd hi (by omega) (by omega)
      have hut : itc[i] ≠ t := hitc1 ▸ itc_nodup_ne hnd hi (by omega) (by omega)
      exact hother2 itc[i] hus hut
  | succ m ih =>
    intro hmL
    have hm_lt : m < itc.length - 1 := by omega
    obtain ⟨hloc_m, hep_m, hwell_m, hout_m, hdec_t_m, hdec_s_m, hitc_m⟩ := ih (le_of_lt hm_lt)
    set Cm := exec N (simAlg Astar) C_tm (m + 2)
    set idx := (itc.length - m) % itc.length
    have hidx_lt : idx < itc.length := Nat.mod_lt _ (by omega)
    have hidx_val : idx = if m = 0 then 0 else itc.length - m := by
      dsimp only [idx]
      split_ifs with h
      · subst h; simp
      · exact Nat.mod_eq_of_lt (by omega)
    set u := itc[idx]
    have hu_mem : u ∈ itc := List.getElem_mem hidx_lt
    have hloc_u : Cm.loc = u := hloc_m
    have hu_ne_t : u ≠ t := by
      rw [← hitc1]
      apply itc_nodup_ne hnd hidx_lt (by omega)
      rw [hidx_val]; split_ifs <;> omega
    set stBase := decodeStorage (C_tm.storage u)
    set stCur := decodeStorage (Cm.storage u)
    have hstCur_eq : stCur = if m = 0 then { stBase with sloc := false } else stBase := by
      dsimp only [stCur, stBase]
      by_cases hm0 : m = 0
      · have hidx0 : idx = 0 := by rw [hidx_val]; simp [hm0]
        have hus : u = s := by dsimp only [u]; rw [← hitc0]; congr 1
        simp only [hm0, ↓reduceIte, hus]
        simpa [hm0] using hdec_s_m
      · have hidx2 : 2 ≤ idx := by rw [hidx_val]; simp [hm0]; omega
        have hnot : ¬ (itc.length - m < idx) := by rw [hidx_val]; simp [hm0]
        have h := hitc_m idx hidx_lt hidx2
        simp only [hnot, ↓reduceIte] at h
        simp only [hm0, ↓reduceIte, u, h]
    obtain ⟨_, _, hupdBase⟩ := hitc_flags u hu_mem
    change stBase.smemupd = true at hupdBase
    obtain ⟨hcld_b, hpar_b, _, hpar_tgt, hpar_ne_cld⟩ := hori.2.2 idx hidx_lt
    change 0 ≤ stBase.cld ∧ stBase.cld < (G.degree u : ℤ) at hcld_b
    change 0 ≤ stBase.par ∧ stBase.par < (G.degree u : ℤ) at hpar_b
    change stBase.par ≠ stBase.cld at hpar_ne_cld
    have hupd_cur : stCur.smemupd = true := by rw [hstCur_eq]; split_ifs <;> exact hupdBase
    have hsloc_cur : stCur.sloc = false := by
      rw [hstCur_eq]
      split_ifs with hm0
      · rfl
      · have hus : u ≠ s := by
          rw [← hitc0]
          apply itc_nodup_ne hnd hidx_lt (by omega)
          rw [hidx_val]; simp [hm0]; omega
        dsimp only [stBase]; rw [hsloc u]; simp [hus]
    have hpar_cur : stCur.par = stBase.par := by rw [hstCur_eq]; split_ifs <;> rfl
    have hep_ne_par : Cm.entryPort ≠ stCur.par := by
      rw [hep_m, hpar_cur]; exact hpar_ne_cld.symm
    have hmain_eq : mainStep Astar (G.degree u) Cm.entryPort stCur =
        (stBase.par, { stCur with sim := false, smemupd := false }) := by
      rw [mainStep_of_smemupd Astar (G.degree u) Cm.entryPort hupd_cur,
        moveResetStep_of_not_sloc_ne_par Cm.entryPort hsloc_cur hep_ne_par, hpar_cur]
    have hres_eq : mainStep Astar (G.degree Cm.loc) Cm.entryPort
        (decodeStorage (Cm.storage Cm.loc)) =
        (stBase.par, { stCur with sim := false, smemupd := false }) := by
      rw [hloc_u]; exact hmain_eq
    have hwe_u := decodeStorage_wellEncoded hwell_m u
    set pOut : Fin (G.degree Cm.loc) :=
      ⟨stBase.par.toNat, hloc_u.symm ▸ (by omega : stBase.par.toNat < G.degree u)⟩
    obtain ⟨hCm1, hdec_step, hother, hwell'⟩ :=
      stepConfig_simAlg_of_mainStep N Astar hwell_m hloc_u hres_eq hpar_b hwe_u.1 hwe_u.2
    have hdec_u : decodeStorage ((exec N (simAlg Astar) C_tm (m + 1 + 2)).storage u) =
        { stCur with sim := false, smemupd := false } := by
      have hsucc : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [hsucc, exec_succ]; exact hdec_step
    have hst_ne : ∀ w, w ≠ u →
        (exec N (simAlg Astar) C_tm (m + 1 + 2)).storage w = Cm.storage w := by
      intro w hw
      have hsucc : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [hsucc, exec_succ]; exact hother w hw
    have hnext_idx :
        (idx + itc.length - 1) % itc.length = (itc.length - (m + 1)) % itc.length := by
      rw [hidx_val]
      split_ifs with h
      · subst h; simp
      · have hsub : itc.length - m + itc.length - 1 = (itc.length - (m + 1)) + itc.length := by
          omega
        rw [hsub, Nat.add_mod_right]
    have hpar_lt : stBase.par.toNat < G.degree u := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsucc : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [hsucc, exec_succ, hCm1]; dsimp only
      have hpt := portTarget_eq_of_eq (N := N) hloc_u rfl pOut.isLt hpar_lt
      exact hpt.trans (hpar_tgt.trans (by congr 1))
    · have hsucc : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [hsucc, exec_succ, hCm1]; dsimp only
      have hrv := revPort_val_eq_of_eq (N := N) hloc_u rfl pOut.isLt hpar_lt
      rw [show ((revPort N Cm.loc pOut).val : ℤ) =
        ((revPort N u ⟨stBase.par.toNat, hpar_lt⟩).val : ℤ) from congrArg Nat.cast hrv]
      have h := itc_revPort_par hori hidx_lt hpar_lt
      have heq_idx : itc[(idx + itc.length - 1) % itc.length]'(Nat.mod_lt _ (by omega)) =
          itc[(itc.length - (m + 1)) % itc.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      rw [h, heq_idx]
    · have hsucc : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [hsucc, exec_succ]; exact hwell'
    · intro w hw
      have hwu : w ≠ u := fun h ↦ hw (h ▸ hu_mem)
      rw [hst_ne w hwu]; exact hout_m w hw
    · rw [hst_ne t hu_ne_t.symm]; exact hdec_t_m
    · have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [hne0, ↓reduceIte]
      by_cases hm0 : m = 0
      · have hidx0 : idx = 0 := by rw [hidx_val]; simp [hm0]
        have hus : u = s := by dsimp only [u]; rw [← hitc0]; congr 1
        rw [← hus, hdec_u, hstCur_eq]
        simp only [hm0, ↓reduceIte, stBase, hus]
      · have hus : s ≠ u := by
          rw [← hitc0]
          apply itc_nodup_ne hnd (by omega) hidx_lt
          rw [hidx_val]; simp [hm0]; omega
        rw [hst_ne s hus]
        simpa [hm0] using hdec_s_m
    · intro i hi hi2
      by_cases hi_idx : i = idx
      · subst hi_idx
        have hm0 : m ≠ 0 := by
          intro h; rw [hidx_val] at hi2; simp [h] at hi2
        have hlt1 : itc.length - (m + 1) < idx := by rw [hidx_val]; simp [hm0]; omega
        simp only [hlt1, ↓reduceIte]
        dsimp only [u] at hdec_u
        rw [hdec_u, hstCur_eq]
        simp only [hm0, ↓reduceIte, stBase, u]
      · have hiu : itc[i] ≠ u := itc_nodup_ne hnd hi hidx_lt hi_idx
        rw [hst_ne itc[i] hiu]
        have hprev := hitc_m i hi hi2
        have hiff : itc.length - (m + 1) < i ↔ itc.length - m < i := by
          rw [hidx_val] at hi_idx
          split_ifs at hi_idx <;> omega
        by_cases hc : itc.length - m < i
        · have hc1 : itc.length - (m + 1) < i := hiff.mpr hc
          simp only [hc, hc1, ↓reduceIte] at hprev ⊢
          exact hprev
        · have hc1 : ¬ (itc.length - (m + 1) < i) := fun h ↦ hc (hiff.mp h)
          simp only [hc, hc1, ↓reduceIte] at hprev ⊢
          exact hprev

/-- **Lemma 4 (`main.tex:766`)**: Starting from the resultant configuration `C_tm` of the Memory
Transfer Phase at `s = itc[0]`, the Move-and-Reset Phase executes for `L + 1` rounds, stays
well-encoded throughout `1 ≤ r ≤ L + 1` and non-legal throughout `1 ≤ r ≤ L`, preserves `svars`
at every vertex, and ends at `C_mr = exec N (simAlg Astar) C_tm (L + 1)` satisfying
`MoveResetPhasePost` (Definition 6). -/
theorem moveReset_phase_correct (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_tm : Config V} {B lam : ℕ} {itc : List V} {s : V} {stLC : SimStorage}
    (p₀ : Fin (G.degree s))
    (hwell : IsWellEncodedConfig C_tm B lam)
    (hloc : C_tm.loc = s)
    (hsloc : ∀ u, (decodeStorage (C_tm.storage u)).sloc = decide (u = s))
    (hori : ItcCycleOriented N itc C_tm)
    (hpost : TransMemPhasePost itc s stLC C_tm)
    (hitc0 : itc[0]'(by have := hori.1; omega) = s)
    (hitc1 : itc[1]'(by have := hori.1; omega) = portTarget N s p₀)
    (hspout : (decodeStorage (C_tm.storage s)).spout = (p₀.val : ℤ)) :
    let L := itc.length
    let C_mr := exec N (simAlg Astar) C_tm (L + 1)
    (∀ r, 1 ≤ r → r ≤ L + 1 →
      IsWellEncodedConfig (exec N (simAlg Astar) C_tm r) B lam) ∧
    (∀ r, 1 ≤ r → r ≤ L →
      ¬ IsLegalConfig (exec N (simAlg Astar) C_tm r)) ∧
    (∀ u, (decodeStorage (C_mr.storage u)).svars = (decodeStorage (C_tm.storage u)).svars) ∧
    MoveResetPhasePost N s p₀ (decodeStorage (C_tm.storage s)).smem C_mr := by
  have hL : 3 ≤ itc.length := hori.1
  have hnd : itc.Nodup := hori.2.1
  set L := itc.length
  set t := portTarget N s p₀
  have ht_ne_s : t ≠ s := portTarget_ne_self N s p₀
  have hs_mem : s ∈ itc := hitc0 ▸ List.getElem_mem (by omega)
  have ht_mem : t ∈ itc := hitc1 ▸ List.getElem_mem (by omega)
  have hitc_flags : ∀ u, u ∈ itc →
      (decodeStorage (C_tm.storage u)).dfsstat = 0 ∧
      (decodeStorage (C_tm.storage u)).sim = true ∧
      (decodeStorage (C_tm.storage u)).smemupd = true :=
    fun u hu ↦ let h := hpost.1 u hu; ⟨h.1, h.2.1, h.2.2.1⟩
  have hloop := moveReset_loop_inv N Astar p₀ hwell hloc hsloc hori hitc0 hitc1 hitc_flags hspout
  -- Handle step `r = 1` separately for well-encodedness and non-legality.
  have hstep1_mr : IsWellEncodedConfig (exec N (simAlg Astar) C_tm 1) B lam ∧
      ¬ IsLegalConfig (exec N (simAlg Astar) C_tm 1) := by
    set stS := decodeStorage (C_tm.storage s)
    obtain ⟨_, hsimS, hupdS⟩ := hitc_flags s hs_mem
    change stS.sim = true at hsimS
    change stS.smemupd = true at hupdS
    have hslocS : stS.sloc = true := by dsimp only [stS]; rw [hsloc s]; simp
    have hspoutS : stS.spout = (p₀.val : ℤ) := hspout
    have hres_eq : mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc)) =
        ((p₀.val : ℤ), { stS with sloc := false }) := by
      rw [hloc]
      change mainStep Astar (G.degree s) C_tm.entryPort stS = _
      rw [mainStep_of_smemupd Astar (G.degree s) C_tm.entryPort hupdS,
        moveResetStep_of_sloc C_tm.entryPort hslocS, hspoutS]
    have hwe_s := decodeStorage_wellEncoded hwell s
    set pOut : Fin (G.degree C_tm.loc) := ⟨p₀.val, hloc.symm ▸ p₀.isLt⟩
    have hrange1 : (mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc))).2.InRange B := by
      rw [hres_eq]; exact hwe_s.1
    have hlen1 : (mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc))).2.svars.length ≤ lam := by
      rw [hres_eq]; exact hwe_s.2
    obtain ⟨hC1, _, _, hwell1⟩ :=
      stepConfig_simAlg_move N Astar hwell pOut (by rw [hres_eq]) hrange1 hlen1
    refine ⟨by rw [exec_succ, exec_zero]; exact hwell1, fun hleg ↦ ?_⟩
    have hdec_s : decodeStorage ((exec N (simAlg Astar) C_tm 1).storage s) =
        { stS with sloc := false } := by
      rw [exec_succ, exec_zero, hC1]; dsimp only
      rw [hres_eq, hloc, Function.update_self]
      exact decodeStorage_encodeStorage hwe_s.1.nonNegShift
    have hsim0 := (hleg.1 s).2.1
    rw [hdec_s] at hsim0
    rw [hsimS] at hsim0
    exact Bool.noConfusion hsim0
  -- Extract final state at `j = L - 1` (`j + 2 = L + 1`).
  have hfinal_idx : L - 1 + 2 = L + 1 := by omega
  have hfin := hloop (L - 1) le_rfl
  rw [hfinal_idx] at hfin
  set C_mr := exec N (simAlg Astar) C_tm (L + 1)
  have hloc_mr : C_mr.loc = t := by
    rw [hfin.1]
    have hmod : (itc.length - (L - 1)) % itc.length = 1 := by
      have : itc.length - (L - 1) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [← hitc1]; congr 1
  have hdec_s_mr : decodeStorage (C_mr.storage s) =
      { decodeStorage (C_tm.storage s) with sloc := false, sim := false, smemupd := false } := by
    have hne : L - 1 ≠ 0 := by omega
    simpa [hne] using hfin.2.2.2.2.2.1
  have hdec_t_mr : decodeStorage (C_mr.storage t) =
      { decodeStorage (C_tm.storage t) with
        sloc := true, spin := ((revPort N s p₀).val : ℤ),
        sim := false, smemupd := false } := hfin.2.2.2.2.1
  have hdec_i_mr : ∀ (i : ℕ) (hi : i < L), 2 ≤ i →
      decodeStorage (C_mr.storage itc[i]) =
        { decodeStorage (C_tm.storage itc[i]) with sim := false, smemupd := false } := by
    intro i hi hi2
    have h := hfin.2.2.2.2.2.2 i hi hi2
    have hlt : itc.length - (L - 1) < i := by omega
    simpa [hlt] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr1 hrL1
    by_cases hr_eq1 : r = 1
    · subst hr_eq1; exact hstep1_mr.1
    · have hj_le : r - 2 ≤ L - 1 := by omega
      have hstep := hloop (r - 2) hj_le
      have hidx : r - 2 + 2 = r := by omega
      rw [hidx] at hstep
      exact hstep.2.2.1
  · intro r hr1 hrL
    by_cases hr_eq1 : r = 1
    · subst hr_eq1; exact hstep1_mr.2
    · have hj_le : r - 2 ≤ L - 1 := by omega
      have hstep := hloop (r - 2) hj_le
      have hidx : r - 2 + 2 = r := by omega
      rw [hidx] at hstep
      intro hleg
      have h2 := hstep.2.2.2.2.2.2 2 (by omega) le_rfl
      have hnot : ¬ (itc.length - (r - 2) < 2) := by omega
      simp only [hnot, ↓reduceIte] at h2
      have hsim0 := (hleg.1 (itc[2]'(by omega))).2.1
      rw [h2] at hsim0
      have hsim1 := (hitc_flags (itc[2]'(by omega)) (List.getElem_mem (by omega))).2.1
      rw [hsim1] at hsim0
      exact Bool.noConfusion hsim0
  · intro u
    by_cases hu : u ∈ itc
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      by_cases hi0 : i = 0
      · subst hi0; rw [hitc0, hdec_s_mr]
      · by_cases hi1 : i = 1
        · subst hi1; rw [hitc1, hdec_t_mr]
        · rw [hdec_i_mr i hi (by omega)]
    · rw [hfin.2.2.2.1 u hu]
  · refine ⟨⟨?_, ?_, ?_⟩, hloc_mr, ?_, ?_⟩
    · intro u
      by_cases hu : u ∈ itc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        by_cases hi0 : i = 0
        · subst hi0; rw [hitc0, hdec_s_mr]
          exact ⟨(hitc_flags s hs_mem).1, rfl, rfl⟩
        · by_cases hi1 : i = 1
          · subst hi1; rw [hitc1, hdec_t_mr]
            exact ⟨(hitc_flags t ht_mem).1, rfl, rfl⟩
          · rw [hdec_i_mr i hi (by omega)]
            exact ⟨(hitc_flags itc[i] (List.getElem_mem hi)).1, rfl, rfl⟩
      · rw [hfin.2.2.2.1 u hu]; exact hpost.2.1 u hu
    · rw [hloc_mr, hdec_t_mr]
    · intro u hu
      rw [hloc_mr] at hu
      by_cases hmem : u ∈ itc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        by_cases hi0 : i = 0
        · subst hi0; rw [hitc0, hdec_s_mr]
        · by_cases hi1 : i = 1
          · subst hi1; exact absurd hitc1 hu
          · rw [hdec_i_mr i hi (by omega)]
            have hus : itc[i] ≠ s := hitc0 ▸ itc_nodup_ne hnd hi (by omega) hi0
            dsimp only
            rw [hsloc itc[i]]; simp [hus]
      · rw [hfin.2.2.2.1 u hmem]
        have hus : u ≠ s := fun h ↦ hmem (h ▸ hs_mem)
        rw [hsloc u]; simp [hus]
    · rw [hdec_t_mr]
    · rw [hdec_t_mr]
      exact (hpost.1 t ht_mem).2.2.2

end TransferAndReset

end Papers.arxiv_2211_00332
