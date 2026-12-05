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

public import Papers.arxiv_2211_00332.PhaseTransferAndReset

/-!
# Main Theorem, Finite-State Uniqueness Counterexample, and Concrete Witness

Formalizes Theorem 1 (`main.tex:780`) of Taichi Inoue, Naoki Kitamura, Taisuke Izumi, and
Toshimitsu Masuzawa, *Computational Power of a Single Oblivious Mobile Agent in
Two-Edge-Connected Graphs* (`arXiv:2211.00332`), together with:

1. `Papers.arxiv_2211_00332.one_round_simulation`: composes Local Computation, DFS (Lemma 1),
   Clean-up (Lemma 2), Memory Transfer (Lemma 3), and Move-and-Reset (Lemma 4) — plus the
   halting `-1` case — to simulate one round of `A*` in `1 ≤ δ ≤ 5 * |V|^2` rounds.
2. `Papers.arxiv_2211_00332.main_theorem`: **Theorem 1 (`main.tex:780`)** — `simAlg Astar` is
   oblivious (0-bit persistent memory), simulates `Astar` with $O(n^2)$ round overhead
   (`≤ 5 * |V|^2` per simulated round), achieves the unique strictly increasing legal-round
   enumeration characterization, and uses at most `λ* + 48 * log₂ Δ` (and
   `λ* + 24 + 12 * log₂ (Δ + 1)`) bits of node storage at every round and vertex.
3. `Papers.arxiv_2211_00332.main_theorem_indepOfInitPort`: agreement with executions of `A*`
   from arbitrary valid initial entry ports when `Astar.IndepOfInitPort` holds.
4. `Papers.arxiv_2211_00332.not_simulatesLiteralUnique_finite`: finite-state pigeonhole
   counterexample showing that the literal `∃! T` wording of Definition 4 (`def:simulation`,
   line 230) is unsatisfiable on any finite graph with bounded node storage (see `README.md`
   `## Formalization Notes`).
5. `Papers.arxiv_2211_00332.main_theorem_nonvacuous_K3`: unconditional non-degenerate witness
   instantiating `main_theorem` on the 2-edge-connected triangle graph `K₃` with a genuinely
   non-oblivious 1-bit memory-toggling algorithm.
-/

public section

namespace Papers.arxiv_2211_00332

open SimpleGraph Cslib.Distributed.LocalGraph

/-! ### Single-round simulation theorem (combining Lemmas 1–4 and halting) -/

section OneRoundSim

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite]

/-- Simulating a single round of `Astar` from any valid, legal, well-encoded configuration `C`
takes `1 ≤ δ ≤ 5 * |V|^2` rounds of `simAlg Astar`, stays well-encoded throughout, visits no
intermediate legal configurations, and reaches a valid legal well-encoded configuration whose
`simGamma`-image equals `stepConfig N Astar (simGamma.apply C)`. -/
theorem one_round_simulation (hG : G.IsEdgeConnected 2) (N : PortNumbering G)
    (Astar : MobileAgentAlg) {C : Config V} {B lam : ℕ}
    (hB : ∀ u, G.degree u ≤ B)
    (hvalidA : Astar.IsValid) (hboundA : Astar.UsesStorageBound lam)
    (hlegal : IsLegalConfig C) (hvalidC : C.IsValid G)
    (hwell : IsWellEncodedConfig C B lam) (hspin : (simGamma.apply C).IsValid G) :
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 5 * (Fintype.card V) ^ 2 ∧
      IsLegalConfig (exec N (simAlg Astar) C δ) ∧
      (exec N (simAlg Astar) C δ).IsValid G ∧
      IsWellEncodedConfig (exec N (simAlg Astar) C δ) B lam ∧
      (simGamma.apply (exec N (simAlg Astar) C δ)).IsValid G ∧
      (∀ r, 0 < r → r < δ → ¬ IsLegalConfig (exec N (simAlg Astar) C r)) ∧
      (∀ r, r ≤ δ → IsWellEncodedConfig (exec N (simAlg Astar) C r) B lam) ∧
      simGamma.apply (exec N (simAlg Astar) C δ) = stepConfig N Astar (simGamma.apply C) := by
  set s := C.loc
  set st0 := decodeStorage (C.storage s)
  set res := Astar.trans (G.degree s) st0.spin st0.svars st0.smem
  have hdeg2 : 2 ≤ G.degree s := two_le_degree_of_isEdgeConnected hG s
  have hdeg_pos : 0 < G.degree s := by omega
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_isEdgeConnected hG
  have hspin' : -1 ≤ st0.spin ∧ st0.spin < (G.degree s : ℤ) := hspin
  have hres_valid := hvalidA (G.degree s) st0.spin st0.svars st0.smem hdeg_pos hspin'.1 hspin'.2
  by_cases hmove : 0 ≤ res.1 ∧ res.1 < (G.degree s : ℤ)
  · -- Non-terminating simulated step: chain Phases 0–4 in `δ = 2 * M + 2 * L + 1` rounds.
    set p₀ : Fin (G.degree s) := ⟨res.1.toNat, by omega⟩
    have hp₀_val : (localCompStorage Astar (G.degree s) st0).spout = (p₀.val : ℤ) := by
      change res.1 = (res.1.toNat : ℤ); omega
    set stLC := localCompStorage Astar (G.degree s) st0
    set M := dfsTermTime hG N s p₀
    have hM_le : M ≤ 2 * (Fintype.card V) ^ 2 := dfsTermTime_le hG N s p₀
    have hM_ge1 : 1 ≤ M := (dfsTermTime_spec hG N s p₀).1
    -- Phase 1 (LocalComp + DFS, Lemma 1).
    obtain ⟨hDfs_all, _⟩ := dfs_phase_correct hG N Astar p₀ rfl hlegal hvalidC hwell hB
      hvalidA hboundA hspin hp₀_val
    set C_dfs := exec N (simAlg Astar) C M
    have hDfsM := (hDfs_all M hM_ge1 le_rfl).1
    -- Phase 2 (Clean-up, Lemma 2).
    obtain ⟨hCu_all, hloc_cu, hsloc_cu, hsvars_cu, hspout_cu, hsmem_cu, _,
      itc, hitc_ge3, hitc0, hitc1, hori_cu, hpost_cu⟩ :=
      cleanup_phase_correct hG N Astar p₀ hB hDfsM
    set C_cu := exec N (simAlg Astar) C_dfs M
    have hwell_cu : IsWellEncodedConfig C_cu B lam := (hCu_all M hM_ge1 le_rfl).1
    -- Phase 3 (Memory Transfer, Lemma 3).
    obtain ⟨hTm_all, hloc_tm, hout_tm, hitc_tm, hori_tm, hpost_tm⟩ :=
      transMem_phase_correct N Astar hwell_cu hloc_cu hsloc_cu hori_cu hpost_cu hitc0
    set L := itc.length
    set C_tm := exec N (simAlg Astar) C_cu L
    have hwell_tm : IsWellEncodedConfig C_tm B lam := (hTm_all L (by omega) le_rfl).1
    have hsloc_tm : ∀ u, (decodeStorage (C_tm.storage u)).sloc = decide (u = s) := by
      intro u
      by_cases hu : u ∈ itc
      · rw [hitc_tm u hu]; exact hsloc_cu u
      · rw [hout_tm u hu]; exact hsloc_cu u
    have hs_mem : s ∈ itc := hitc0 ▸ List.getElem_mem (by omega)
    have hspout_tm : (decodeStorage (C_tm.storage s)).spout = (p₀.val : ℤ) := by
      rw [hitc_tm s hs_mem]; exact hspout_cu.trans hp₀_val
    have hsmem_tm : (decodeStorage (C_tm.storage s)).smem = stLC.smem := by
      rw [hitc_tm s hs_mem]; exact hsmem_cu
    have hsvars_tm : ∀ u, (decodeStorage (C_tm.storage u)).svars =
        (decodeStorage (C_cu.storage u)).svars := by
      intro u
      by_cases hu : u ∈ itc
      · rw [hitc_tm u hu]
      · rw [hout_tm u hu]
    -- Phase 4 (Move-and-Reset, Lemma 4).
    obtain ⟨hMr_well, hMr_nonleg, hsvars_mr, hpost_mr⟩ :=
      moveReset_phase_correct N Astar p₀ hwell_tm hloc_tm hsloc_tm hori_tm hpost_tm
        hitc0 hitc1 hspout_tm
    set C_mr := exec N (simAlg Astar) C_tm (L + 1)
    set δ := M + M + L + (L + 1)
    have hCmr_eq : exec N (simAlg Astar) C δ = C_mr := by
      dsimp only [δ, C_mr, C_tm, C_cu, C_dfs]
      rw [← exec_add, ← exec_add, ← exec_add]
      congr 1; omega
    have hL_le : L ≤ Fintype.card V := List.Nodup.length_le_card hori_cu.2.1
    have hsq : 2 * Fintype.card V + 1 ≤ (Fintype.card V) ^ 2 := by
      have hmul : 3 * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
        Nat.mul_le_mul_right (Fintype.card V) hcard3
      rw [sq]; omega
    have hδ_le : δ ≤ 5 * (Fintype.card V) ^ 2 := by dsimp only [δ]; omega
    -- Verify `simGamma.apply C_mr = stepConfig N Astar (simGamma.apply C)`.
    have hgamma_eq : simGamma.apply C_mr = stepConfig N Astar (simGamma.apply C) := by
      have hstepA : stepConfig N Astar (simGamma.apply C) =
          { storage := Function.update (simGamma.apply C).storage s res.2.1
            mem := res.2.2
            entryPort := (revPort N s p₀).val
            loc := portTarget N s p₀ } :=
        stepConfig_of_move N Astar (simGamma.apply C) p₀
          (by change res.1 = (res.1.toNat : ℤ); omega)
      rw [hstepA]
      apply Config.ext
      · funext u
        simp only [GammaMap.apply_storage, simGamma_gammaM]
        rw [hsvars_mr u, hsvars_tm u, hsvars_cu u, hDfsM.svars_eq u]
        by_cases hu : u = s
        · subst hu; simp only [↓reduceIte, Function.update_self]; rfl
        · simp only [hu, ↓reduceIte, Function.update_of_ne hu, GammaMap.apply_storage,
            simGamma_gammaM]
      · simp only [GammaMap.apply_mem, simGamma_gammaA]
        rw [hpost_mr.2.1, hpost_mr.2.2.2, hsmem_tm]; rfl
      · simp only [GammaMap.apply_entryPort, simGamma_gammaA]
        rw [hpost_mr.2.1, hpost_mr.2.2.1]
      · simp only [GammaMap.apply_loc]
        exact hpost_mr.2.1
    have hwell_all : ∀ r, r ≤ δ → IsWellEncodedConfig (exec N (simAlg Astar) C r) B lam := by
      intro r hr
      by_cases h0 : r = 0
      · subst h0; exact hwell
      · by_cases h1 : r ≤ M
        · exact (hDfs_all r (by omega) h1).1.well
        · by_cases h2 : r ≤ M + M
          · have hsplit : r = M + (r - M) := by omega
            rw [hsplit, exec_add]
            exact (hCu_all (r - M) (by omega) (by omega)).1
          · by_cases h3 : r ≤ M + M + L
            · have hsplit : r = M + M + (r - (M + M)) := by omega
              rw [hsplit, exec_add, exec_add]
              exact (hTm_all (r - (M + M)) (by omega) (by omega)).1
            · have hsplit : r = M + M + L + (r - (M + M + L)) := by omega
              rw [hsplit, exec_add, exec_add, exec_add]
              exact hMr_well (r - (M + M + L)) (by omega) (by omega)
    have hnonleg_all : ∀ r, 0 < r → r < δ → ¬ IsLegalConfig (exec N (simAlg Astar) C r) := by
      intro r hr0 hrδ
      by_cases h1 : r ≤ M
      · exact (hDfs_all r hr0 h1).2
      · by_cases h2 : r ≤ M + M
        · have hsplit : r = M + (r - M) := by omega
          rw [hsplit, exec_add]
          exact (hCu_all (r - M) (by omega) (by omega)).2
        · by_cases h3 : r ≤ M + M + L
          · have hsplit : r = M + M + (r - (M + M)) := by omega
            rw [hsplit, exec_add, exec_add]
            exact (hTm_all (r - (M + M)) (by omega) (by omega)).2
          · have hsplit : r = M + M + L + (r - (M + M + L)) := by omega
            rw [hsplit, exec_add, exec_add, exec_add]
            exact hMr_nonleg (r - (M + M + L)) (by omega) (by omega)
    refine ⟨δ, by omega, hδ_le, hCmr_eq ▸ hpost_mr.1, exec_isValid N (simAlg Astar) hvalidC δ,
      hwell_all δ le_rfl, ?_, hnonleg_all, hwell_all, hCmr_eq ▸ hgamma_eq⟩
    rw [hCmr_eq, hgamma_eq]
    exact stepConfig_isValid N Astar hspin
  · -- Halting step (`res.1 = -1`): `simAlg Astar` outputs `-1`, leaving `C` unchanged in `δ = 1`.
    have hrv : -1 ≤ res.1 ∧ res.1 < (G.degree s : ℤ) := hres_valid
    have hhalt_res : res.1 = -1 := by omega
    have hleg_s : IsLegalStorage st0 := hlegal.1 s
    have hsloc_s : st0.sloc = true := hlegal.2.1
    have hmain_halt : (mainStep Astar (G.degree C.loc) C.entryPort
        (decodeStorage (C.storage C.loc))).1 = -1 := by
      change (mainStep Astar (G.degree s) C.entryPort st0).1 = -1
      rw [mainStep_of_dfsstat_zero_sloc Astar (G.degree s) C.entryPort hleg_s.2.2 hleg_s.1
        hleg_s.2.1 hsloc_s]
      have hsloc_lc : (localCompStorage Astar (G.degree s) st0).sloc = true := hsloc_s
      rw [dfsStep_of_sloc (G.degree s) C.entryPort hsloc_lc]
      exact hhalt_res
    have hC1 : exec N (simAlg Astar) C 1 = C := by
      rw [exec_succ, exec_zero]
      exact stepConfig_simAlg_halt N Astar C hmain_halt
    have hA1 : stepConfig N Astar (simGamma.apply C) = simGamma.apply C :=
      stepConfig_of_halt N Astar (simGamma.apply C) hmove
    have h1_le : 1 ≤ 5 * (Fintype.card V) ^ 2 := by
      have : 1 ≤ (Fintype.card V) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨1, le_rfl, h1_le, by rw [hC1]; exact hlegal, by rw [hC1]; exact hvalidC,
      by rw [hC1]; exact hwell, by rw [hC1]; exact hspin,
      fun r hr0 hr1 ↦ by omega, fun r hr ↦ ?_, by rw [hC1, hA1]⟩
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · exact hwell
    · rw [hC1]; exact hwell

end OneRoundSim

/-! ### Theorem 1 (`main.tex:780`): Full Simulation, Legal-Round Uniqueness, and Storage Bound -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem strictMono_eq_of_range_eq {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hf_mem : f n ∈ Set.range g := hr ▸ Set.mem_range_self n
    have hg_mem : g n ∈ Set.range f := hr.symm ▸ Set.mem_range_self n
    obtain ⟨m, hm⟩ := hf_mem
    obtain ⟨k, hk⟩ := hg_mem
    have hkn : n ≤ k := by
      by_contra hlt
      have hkn' : k < n := Nat.lt_of_not_ge hlt
      have heq : f k = g k := ih k hkn'
      have hgk_lt : g k < g n := hg hkn'
      omega
    have hmn : n ≤ m := by
      by_contra hlt
      have hmn' : m < n := Nat.lt_of_not_ge hlt
      have heq : f m = g m := ih m hmn'
      have hfm_lt : f m < f n := hf hmn'
      omega
    have hle1 : f n ≤ g n := hk ▸ hf.monotone hkn
    have hle2 : g n ≤ f n := hm ▸ hg.monotone hmn
    omega

/-- **Theorem 1 (`main.tex:780`)**: For any nontrivial 2-edge-connected finite graph `(G, N)` and
any valid 1-bit mobile agent algorithm `Astar` using at most `lam` bits of node storage, the
oblivious simulator `simAlg Astar`:

1. uses 0 bits of persistent memory (`(simAlg Astar).IsOblivious`),
2. simulates `Astar` with round overhead at most `5 * |V|^2` (`SimulatesWithBound`),
3. for every initial vertex `v` and valid initial entry port `p₀`, admits a **unique** strictly
   increasing schedule `T` enumerating all legal configurations
   (`IsLegalConfig (C_r) ↔ r ∈ range T`) with `T 0 = 0`, `simGamma.apply (C_{T t}) = C*_t`, and
   `T (t + 1) - T t ≤ 5 * |V|^2`, and
4. uses at most `lam + 48 * Nat.log 2 G.maxDegree` (and
   `lam + 24 + 12 * Nat.log 2 (G.maxDegree + 1)`) bits of storage at every node in every round. -/
theorem main_theorem (hG : G.IsEdgeConnected 2) (N : PortNumbering G)
    (Astar : MobileAgentAlg) (hvalidA : Astar.IsValid)
    {lam : ℕ} (hboundA : Astar.UsesStorageBound lam) :
    (simAlg Astar).IsOblivious ∧
    SimulatesWithBound N (simAlg Astar) Astar (5 * (Fintype.card V) ^ 2) ∧
    (∀ (v : V) (p₀ : ℤ), -1 ≤ p₀ → p₀ < (G.degree v : ℤ) →
      let C₀ := initConfig (simAlg Astar) v p₀
      (∃! T : ℕ → ℕ, StrictMono T ∧
        (∀ r, IsLegalConfig (exec N (simAlg Astar) C₀ r) ↔ r ∈ Set.range T)) ∧
      (∃ T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧
        (∀ r, IsLegalConfig (exec N (simAlg Astar) C₀ r) ↔ r ∈ Set.range T) ∧
        (∀ t, simGamma.apply (exec N (simAlg Astar) C₀ (T t)) =
          exec N Astar (initConfig Astar v 0) t) ∧
        (∀ t, T (t + 1) - T t ≤ 5 * (Fintype.card V) ^ 2)) ∧
      (∀ r u, ((exec N (simAlg Astar) C₀ r).storage u).length ≤
        lam + 48 * Nat.log 2 G.maxDegree) ∧
      (∀ r u, ((exec N (simAlg Astar) C₀ r).storage u).length ≤
        lam + 24 + 12 * Nat.log 2 (G.maxDegree + 1))) := by
  have hmax2 : 2 ≤ G.maxDegree := two_le_maxDegree_of_isEdgeConnected hG
  have hB : ∀ u, G.degree u ≤ G.maxDegree := G.degree_le_maxDegree
  -- Per-initial-configuration construction of the legal-round schedule `T`.
  have hper : ∀ (v : V) (p₀ : ℤ), -1 ≤ p₀ → p₀ < (G.degree v : ℤ) →
      let C₀ := initConfig (simAlg Astar) v p₀
      ∃ T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧
        (∀ r, IsLegalConfig (exec N (simAlg Astar) C₀ r) ↔ r ∈ Set.range T) ∧
        (∀ t, simGamma.apply (exec N (simAlg Astar) C₀ (T t)) =
          exec N Astar (initConfig Astar v 0) t) ∧
        (∀ t, T (t + 1) - T t ≤ 5 * (Fintype.card V) ^ 2) ∧
        (∀ r, IsWellEncodedConfig (exec N (simAlg Astar) C₀ r) G.maxDegree lam) := by
    intro v p₀ hlo hhi
    set C₀ := initConfig (simAlg Astar) v p₀
    let Good (C : Config V) : Prop :=
      IsLegalConfig C ∧ C.IsValid G ∧
        IsWellEncodedConfig C G.maxDegree lam ∧ (simGamma.apply C).IsValid G
    have hstep : ∀ C, Good C →
        ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 5 * (Fintype.card V) ^ 2 ∧
          Good (exec N (simAlg Astar) C δ) ∧
          (∀ r, 0 < r → r < δ → ¬ IsLegalConfig (exec N (simAlg Astar) C r)) ∧
          (∀ r, r ≤ δ → IsWellEncodedConfig (exec N (simAlg Astar) C r) G.maxDegree lam) ∧
          simGamma.apply (exec N (simAlg Astar) C δ) = stepConfig N Astar (simGamma.apply C) := by
      intro C ⟨h1, h2, h3, h4⟩
      obtain ⟨δ, ha, hb, hc, hd, he, hf, hg, hh, hi⟩ :=
        one_round_simulation hG N Astar hB hvalidA hboundA h1 h2 h3 h4
      exact ⟨δ, ha, hb, ⟨hc, hd, he, hf⟩, hg, hh, hi⟩
    classical
    let nextGap (C : Config V) : ℕ :=
      if h : Good C then Classical.choose (hstep C h) else 1
    let T : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ prev + nextGap (exec N (simAlg Astar) C₀ prev))
    have hT0 : T 0 = 0 := rfl
    have hTsucc : ∀ t, T (t + 1) = T t + nextGap (exec N (simAlg Astar) C₀ (T t)) := fun _ ↦ rfl
    have hGood0 : Good C₀ := by
      refine ⟨initConfig_simAlg_isLegal Astar v p₀, initConfig_isValid (simAlg Astar) v hlo hhi,
        initConfig_simAlg_isWellEncoded hboundA G.maxDegree v p₀, ?_⟩
      rw [simGamma_initConfig]
      have hdv : 2 ≤ G.degree v := two_le_degree_of_isEdgeConnected hG v
      exact initConfig_isValid Astar v (by omega) (by omega)
    have hinv : ∀ t, Good (exec N (simAlg Astar) C₀ (T t)) ∧
        simGamma.apply (exec N (simAlg Astar) C₀ (T t)) = exec N Astar (initConfig Astar v 0) t ∧
        1 ≤ nextGap (exec N (simAlg Astar) C₀ (T t)) ∧
        nextGap (exec N (simAlg Astar) C₀ (T t)) ≤ 5 * (Fintype.card V) ^ 2 ∧
        (∀ r, 0 < r → r < nextGap (exec N (simAlg Astar) C₀ (T t)) →
          ¬ IsLegalConfig (exec N (simAlg Astar) C₀ (T t + r))) ∧
        (∀ r, r ≤ nextGap (exec N (simAlg Astar) C₀ (T t)) →
          IsWellEncodedConfig (exec N (simAlg Astar) C₀ (T t + r)) G.maxDegree lam) := by
      intro t
      induction t with
      | zero =>
        have hgap : nextGap C₀ = Classical.choose (hstep C₀ hGood0) := by
          dsimp only [nextGap]; split_ifs; rfl
        have hspec := Classical.choose_spec (hstep C₀ hGood0)
        rw [hT0, exec_zero, hgap]
        refine ⟨hGood0, simGamma_initConfig Astar v p₀, hspec.1, hspec.2.1,
          fun r hr0 hr ↦ by simpa using hspec.2.2.2.1 r hr0 hr,
          fun r hr ↦ by simpa using hspec.2.2.2.2.1 r hr⟩
      | succ m ih =>
        obtain ⟨hGm, hsim_m, _, _, _, _⟩ := ih
        have hgap_m : nextGap (exec N (simAlg Astar) C₀ (T m)) =
            Classical.choose (hstep _ hGm) := by
          dsimp only [nextGap]; split_ifs; rfl
        have hspec_m := Classical.choose_spec (hstep _ hGm)
        have hGm1 : Good (exec N (simAlg Astar) C₀ (T (m + 1))) := by
          rw [hTsucc, hgap_m, exec_add]
          exact hspec_m.2.2.1
        have hsim_m1 : simGamma.apply (exec N (simAlg Astar) C₀ (T (m + 1))) =
            exec N Astar (initConfig Astar v 0) (m + 1) := by
          rw [hTsucc, hgap_m, exec_add, hspec_m.2.2.2.2.2, hsim_m, exec_succ]
        have hgap_m1 : nextGap (exec N (simAlg Astar) C₀ (T (m + 1))) =
            Classical.choose (hstep _ hGm1) := by
          dsimp only [nextGap]; split_ifs; rfl
        have hspec_m1 := Classical.choose_spec (hstep _ hGm1)
        refine ⟨hGm1, hsim_m1, by rw [hgap_m1]; exact hspec_m1.1,
          by rw [hgap_m1]; exact hspec_m1.2.1,
          fun r hr0 hr ↦ ?_, fun r hr ↦ ?_⟩
        · rw [hgap_m1] at hr
          rw [exec_add]
          exact hspec_m1.2.2.2.1 r hr0 hr
        · rw [hgap_m1] at hr
          rw [exec_add]
          exact hspec_m1.2.2.2.2.1 r hr
    have hstrict : StrictMono T := strictMono_nat_of_lt_succ fun t ↦ by
      have h1 := (hinv t).2.2.1
      rw [hTsucc]; omega
    have hcover : ∀ r, ∃ t, T t ≤ r ∧ r < T (t + 1) := by
      intro r
      induction r with
      | zero =>
        refine ⟨0, le_rfl, ?_⟩
        have h1 := (hinv 0).2.2.1
        rw [hTsucc]
        rw [hT0] at h1 ⊢
        omega
      | succ k ih =>
        obtain ⟨t, ht1, ht2⟩ := ih
        by_cases hlt : k + 1 < T (t + 1)
        · exact ⟨t, by omega, hlt⟩
        · have hEq : k + 1 = T (t + 1) := by omega
          exact ⟨t + 1, by omega, by rw [hEq]; exact hstrict (Nat.lt_succ_self (t + 1))⟩
    refine ⟨T, hstrict, hT0, ?_, fun t ↦ (hinv t).2.1, fun t ↦ ?_, fun r ↦ ?_⟩
    · intro r
      constructor
      · intro hleg
        obtain ⟨t, ht1, ht2⟩ := hcover r
        rcases eq_or_ne r (T t) with hrt | hrt
        · exact Set.mem_range.mpr ⟨t, hrt.symm⟩
        · exfalso
          have ht2' : r < T t + nextGap (exec N (simAlg Astar) C₀ (T t)) := by
            rwa [hTsucc] at ht2
          have hgap := (hinv t).2.2.2.2.1 (r - T t) (by omega) (by omega)
          have hadd : T t + (r - T t) = r := by omega
          rw [hadd] at hgap
          exact hgap hleg
      · rintro ⟨t, rfl⟩
        exact (hinv t).1.1
    · rw [hTsucc]; have := (hinv t).2.2.2.1; omega
    · obtain ⟨t, ht1, ht2⟩ := hcover r
      have hwe := (hinv t).2.2.2.2.2 (r - T t) (by rw [hTsucc] at ht2; omega)
      have hadd : T t + (r - T t) = r := by omega
      rwa [hadd] at hwe
  refine ⟨simAlg_isOblivious Astar, ?_, fun v p₀ hlo hhi ↦ ?_⟩
  · refine ⟨simGamma, fun v p₀ hlo hhi ↦ ?_⟩
    obtain ⟨T, hstrict, hT0, _, hsim, hbd, _⟩ := hper v p₀ hlo hhi
    exact ⟨T, hstrict, hT0, hsim, hbd⟩
  · obtain ⟨T, hstrict, hT0, hleg_iff, hsim, hbd, hwell_all⟩ := hper v p₀ hlo hhi
    refine ⟨⟨T, ⟨hstrict, hleg_iff⟩, fun T' ⟨hstrict', hleg_iff'⟩ ↦ ?_⟩,
      ⟨T, hstrict, hT0, hleg_iff, hsim, hbd⟩,
      fun r u ↦ storage_length_le_log_of_wellEncoded hmax2 (hwell_all r) u,
      fun r u ↦ storage_length_le_of_wellEncoded (hwell_all r) u⟩
    apply strictMono_eq_of_range_eq hstrict' hstrict
    ext r
    exact (hleg_iff' r).symm.trans (hleg_iff r)

/-- Companion to Theorem 1 under the paper's initial-port independence assumption (Section 2.2,
line 204): when `Astar.IndepOfInitPort` holds and `Astar`'s round-0 move at `v` is non-terminating,
the simulated execution from any valid initial entry port `p₀` of `simAlg Astar` matches the
execution of `Astar` from any valid initial entry port `p₀*` for all simulated rounds `t ≥ 1`. -/
theorem main_theorem_indepOfInitPort (hG : G.IsEdgeConnected 2) (N : PortNumbering G)
    (Astar : MobileAgentAlg) (hvalidA : Astar.IsValid)
    {lam : ℕ} (hboundA : Astar.UsesStorageBound lam)
    (hind : Astar.IndepOfInitPort) (v : V) {p₀ p₀star : ℤ}
    (hp₀ : -1 ≤ p₀ ∧ p₀ < (G.degree v : ℤ))
    (hp₀s : -1 ≤ p₀star ∧ p₀star < (G.degree v : ℤ))
    (hnonterm : 0 ≤ (Astar.trans (G.degree v) 0 Astar.initLocStorage Astar.initMem).1 ∧
      (Astar.trans (G.degree v) 0 Astar.initLocStorage Astar.initMem).1 < (G.degree v : ℤ)) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧
      (∀ t, 1 ≤ t → simGamma.apply (exec N (simAlg Astar) (initConfig (simAlg Astar) v p₀) (T t)) =
        exec N Astar (initConfig Astar v p₀star) t) ∧
      (∀ t, T (t + 1) - T t ≤ 5 * (Fintype.card V) ^ 2) := by
  have hdv : 2 ≤ G.degree v := two_le_degree_of_isEdgeConnected hG v
  have hmain := (main_theorem hG N Astar hvalidA hboundA).2.2 v p₀ hp₀.1 hp₀.2
  obtain ⟨T, hstrict, hT0, _, hsim, hbd⟩ := hmain.2.1
  refine ⟨T, hstrict, hT0, fun t ht ↦ ?_, hbd⟩
  rw [hsim t]
  exact exec_eq_of_indepOfInitPort N hind v (by omega) ⟨by omega, by omega⟩ hp₀s hnonterm ht

end MainTheorem

/-! ### Case-1 Counterexample: Literal `∃! T` in Definition 4 Fails on Finite Graphs -/

section Counterexample

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem finite_bitString_le (lam : ℕ) :
    Finite { bs : BitString // bs.length ≤ lam } := by
  let f : { bs : BitString // bs.length ≤ lam } → Σ k : Fin (lam + 1), Fin k.val → Bool :=
    fun ⟨bs, hbs⟩ ↦ ⟨⟨bs.length, Nat.lt_succ_of_le hbs⟩, fun i ↦ bs[i.val]'i.isLt⟩
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hlen : a.length = b.length := by
      have hfst := congrArg Sigma.fst h
      exact congrArg Fin.val hfst
    apply Subtype.ext
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hfun : ∀ (x y : Σ k : Fin (lam + 1), Fin k.val → Bool), x = y →
        ∀ (j : ℕ) (hj1 : j < x.1.val) (hj2 : j < y.1.val),
          x.2 ⟨j, hj1⟩ = y.2 ⟨j, hj2⟩ := by
      rintro x _ rfl j hj1 hj2; rfl
    exact hfun (f ⟨a, ha⟩) (f ⟨b, hb⟩) h i hi1 hi2
  exact Finite.of_injective f hf

/-- **Case-1 Counterexample to literal `∃! T` in Definition 4 (`def:simulation`, line 230)**:
On any nonempty finite graph `(G, N)` where every vertex has positive degree, if `Astar` is valid
and uses at most `lam` bits of node storage, then its deterministic execution is eventually
periodic by pigeonhole, so NO algorithm `A` can satisfy `SimulatesLiteralUnique N A Astar`. -/
theorem not_simulatesLiteralUnique_finite (N : PortNumbering G)
    (hdeg : ∀ u : V, 0 < G.degree u)
    (A Astar : MobileAgentAlg) {lam : ℕ}
    (hboundA : Astar.UsesStorageBound lam) :
    ¬ SimulatesLiteralUnique N A Astar := by
  intro ⟨γ, hγ⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have hdv : 0 < G.degree v := hdeg v
  obtain ⟨T, ⟨hstrict, hT0, hsim⟩, huniq⟩ := hγ v 0 (by omega) (by omega)
  set Cstar : ℕ → Config V := fun t ↦ exec N Astar (initConfig Astar v 0) t
  have hvalid_star : ∀ t, (Cstar t).IsValid G :=
    exec_isValid N Astar (initConfig_isValid Astar v (by omega) (by omega))
  have hlen_star : ∀ t u, ((Cstar t).storage u).length ≤ lam := by
    intro t
    induction t with
    | zero =>
      intro u
      by_cases huv : u = v
      · subst huv; simp [Cstar, hboundA.2.1]
      · simp [Cstar, huv, hboundA.1]
    | succ m ih =>
      intro u
      dsimp only [Cstar]
      rw [exec_succ]
      change ((stepConfig N Astar (Cstar m)).storage u).length ≤ lam
      set res := Astar.trans (G.degree (Cstar m).loc) (Cstar m).entryPort
        ((Cstar m).storage (Cstar m).loc) (Cstar m).mem
      by_cases h : 0 ≤ res.1 ∧ res.1 < (G.degree (Cstar m).loc : ℤ)
      · set p : Fin (G.degree (Cstar m).loc) := ⟨res.1.toNat, by omega⟩
        have hp : res.1 = (p.val : ℤ) := by dsimp [p]; omega
        rw [stepConfig_of_move N Astar (Cstar m) p hp]
        dsimp only
        by_cases hu : u = (Cstar m).loc
        · subst hu
          rw [Function.update_self]
          have hvm := hvalid_star m
          exact hboundA.2.2 _ _ _ _ (hdeg _) hvm.1 hvm.2 (ih _)
        · rw [Function.update_of_ne hu]
          exact ih u
      · rw [stepConfig_of_halt N Astar (Cstar m) h]
        exact ih u
  -- Embed `Cstar t` into a finite state space and apply pigeonhole.
  have _ : Finite { bs : BitString // bs.length ≤ lam } := finite_bitString_le lam
  let toState : ℕ →
      (V → { bs : BitString // bs.length ≤ lam }) × Bool × Fin (G.maxDegree + 1) × V :=
    fun t ↦
      (fun u ↦ ⟨(Cstar t).storage u, hlen_star t u⟩,
       (Cstar t).mem,
       ⟨((Cstar t).entryPort + 1).toNat, by
          have hv : -1 ≤ (Cstar t).entryPort ∧ (Cstar t).entryPort < (G.degree (Cstar t).loc : ℤ) :=
            hvalid_star t
          have hle := G.degree_le_maxDegree (Cstar t).loc
          omega⟩,
       (Cstar t).loc)
  obtain ⟨a, b, hab_ne, hst_eq⟩ := Finite.exists_ne_map_eq_of_infinite toState
  have hC_eq : Cstar a = Cstar b := by
    have h1 := congrArg Prod.fst hst_eq
    have h2 := congrArg (fun x ↦ x.2.1) hst_eq
    have h3 := congrArg (fun x ↦ x.2.2.1.val) hst_eq
    have h4 := congrArg (fun x ↦ x.2.2.2) hst_eq
    apply Config.ext
    · funext u
      exact congrArg Subtype.val (congrFun h1 u)
    · exact h2
    · have hva : -1 ≤ (Cstar a).entryPort ∧ (Cstar a).entryPort < (G.degree (Cstar a).loc : ℤ) :=
        hvalid_star a
      have hvb : -1 ≤ (Cstar b).entryPort ∧ (Cstar b).entryPort < (G.degree (Cstar b).loc : ℤ) :=
        hvalid_star b
      dsimp only [toState] at h3
      omega
    · exact h4
  -- WLOG `t₁ < t₂` with `Cstar t₁ = Cstar t₂`; then `Cstar` is periodic of period `p = t₂ - t₁`.
  have hex : ∃ t₁ p : ℕ, 0 < p ∧ Cstar t₁ = Cstar (t₁ + p) := by
    by_cases hlt : a < b
    · refine ⟨a, b - a, by omega, ?_⟩
      have hsub : a + (b - a) = b := by omega
      rwa [hsub]
    · refine ⟨b, a - b, by omega, ?_⟩
      have hsub : b + (a - b) = a := by omega
      rw [hsub]
      exact hC_eq.symm
  obtain ⟨t₁, p, hp_pos, hper0⟩ := hex
  have hper : ∀ d : ℕ, Cstar (t₁ + d + p) = Cstar (t₁ + d) := by
    intro d
    induction d with
    | zero => simpa using hper0.symm
    | succ k ih =>
      have h1 : t₁ + (k + 1) + p = (t₁ + k + p) + 1 := by omega
      have h2 : t₁ + (k + 1) = (t₁ + k) + 1 := by omega
      rw [h1, h2]
      dsimp only [Cstar] at ih ⊢
      rw [exec_succ, exec_succ, ih]
  -- Construct a second strictly increasing schedule `T'` differing from `T` at `t₁ + 1`.
  let T' : ℕ → ℕ := fun t ↦ if t ≤ t₁ then T t else T (t + p)
  have hT'_strict : StrictMono T' := by
    intro i j hij
    dsimp only [T']
    split_ifs with hi hj hj
    · exact hstrict hij
    · exact hstrict (by omega)
    · omega
    · exact hstrict (by omega)
  have hT'_0 : T' 0 = 0 := by dsimp only [T']; simp [hT0]
  have hT'_sim : ∀ t, γ.apply (exec N A (initConfig A v 0) (T' t)) = Cstar t := by
    intro t
    dsimp only [T']
    split_ifs with ht
    · exact hsim t
    · rw [hsim (t + p)]
      change Cstar (t + p) = Cstar t
      have hsplit : t = t₁ + (t - t₁) := by omega
      have hadd : t + p = t₁ + (t - t₁) + p := by omega
      rw [hadd, hper (t - t₁), ← hsplit]
  have hEq : T' = T := huniq T' ⟨hT'_strict, hT'_0, hT'_sim⟩
  have hval := congrFun hEq (t₁ + 1)
  dsimp only [T'] at hval
  have hnot : ¬ (t₁ + 1 ≤ t₁) := by omega
  simp only [hnot, ↓reduceIte] at hval
  have hlt : T (t₁ + 1) < T (t₁ + 1 + p) := hstrict (by omega)
  omega

end Counterexample

/-! ### Unconditional Non-Degenerate Witness on `K₃` (Triangle Graph) -/

section NonVacuityWitness

/-- Complete graph `K₃` on `Fin 3` (isomorphic to the 3-cycle `C₃`), which is nontrivial and
2-edge-connected. -/
private abbrev triangleGraph : SimpleGraph (Fin 3) := ⊤

private theorem triangleGraph_isEdgeConnected : triangleGraph.IsEdgeConnected 2 := by
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
  intro e u v
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · by_cases he : s(u, v) = e
    · -- Pick the unique third vertex `w : Fin 3` distinct from `u` and `v`.
      have hthird : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v
        · exact absurd rfl huv
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact absurd rfl huv
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact absurd rfl huv
      obtain ⟨w, hwu, hwv⟩ := hthird
      have hne1 : s(u, w) ≠ e := by
        rw [← he]; intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwv h2
        · exact huv h1
      have hne2 : s(w, v) ≠ e := by
        rw [← he]; intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwu h1
        · exact huv h2.symm
      have hadj1 : (triangleGraph.deleteEdges {e}).Adj u w :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hwu.symm, hne1⟩
      have hadj2 : (triangleGraph.deleteEdges {e}).Adj w v :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hwv, hne2⟩
      exact hadj1.reachable.trans hadj2.reachable
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩).reachable

private theorem triangleGraph_degree (u : Fin 3) : triangleGraph.degree u = 2 := by
  fin_cases u <;> decide

private def trianglePortNumbering : PortNumbering triangleGraph where
  port u :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨if w = u + 1 then 0 else 1, by rw [triangleGraph_degree u]; split_ifs <;> omega⟩
      invFun := fun p ↦
        if p.val = 0 then ⟨u + 1, by fin_cases u <;> decide⟩
        else ⟨u + 2, by fin_cases u <;> decide⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        have hne : u ≠ w := hw
        dsimp only
        fin_cases u <;> fin_cases w <;> simp_all
      right_inv := fun p ↦ by
        apply Fin.ext
        have hp : p.val < 2 := by rw [← triangleGraph_degree u]; exact p.isLt
        dsimp only
        fin_cases u <;> (split_ifs with h1 h2 <;> simp_all; omega) }

/-- A genuinely non-oblivious 1-bit mobile agent algorithm (`toggleAlg`) that alternates between
clockwise (port `0`) and counterclockwise (port `1 % d`) moves while toggling its 1-bit memory
and writing the new memory bit to 1-bit node storage. -/
private def toggleAlg : MobileAgentAlg where
  initMem := false
  initStorage := [false]
  initLocStorage := [true]
  trans := fun d _ _ m ↦
    if d = 0 then (-1, [!m], !m)
    else (if m then ((1 % d : ℕ) : ℤ) else 0, [!m], !m)

private theorem toggleAlg_isValid : toggleAlg.IsValid := by
  intro d p s m hd _ _
  have hne : d ≠ 0 := by omega
  dsimp only [toggleAlg]
  simp only [hne, ↓reduceIte]
  split_ifs
  · exact ⟨by omega, Int.ofNat_lt.mpr (Nat.mod_lt 1 hd)⟩
  · exact ⟨by omega, by omega⟩

private theorem toggleAlg_usesStorageBound : toggleAlg.UsesStorageBound 1 := by
  refine ⟨by decide, by decide, fun d p s m hd _ _ _ ↦ ?_⟩
  dsimp only [toggleAlg]
  split_ifs <;> simp

private theorem toggleAlg_not_isOblivious : ¬ toggleAlg.IsOblivious := by
  intro ⟨_, h⟩
  have h0 := (h 2 0 [] false).1
  simp [toggleAlg] at h0

private theorem toggleAlg_indepOfInitPort : toggleAlg.IndepOfInitPort :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

/-- Unconditional joint non-vacuity witness for `main_theorem` and
`not_simulatesLiteralUnique_finite`: the triangle graph `K₃` on `Fin 3` with a concrete port
numbering and a genuinely non-oblivious, initial-port-independent 1-bit algorithm satisfies all
standing and local hypotheses of the paper, yields a valid oblivious simulator with storage bound
`≤ 49` bits per node (`1 + 48 * log₂ 2`), and refutes literal `∃! T` simulation for every `A`. -/
theorem main_theorem_nonvacuous_K3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (N : PortNumbering G)
      (Astar : MobileAgentAlg),
      G.IsEdgeConnected 2 ∧ Astar.IsValid ∧ Astar.UsesStorageBound 1 ∧
      Astar.IndepOfInitPort ∧ ¬ Astar.IsOblivious ∧ (simAlg Astar).IsOblivious ∧
      SimulatesWithBound N (simAlg Astar) Astar (5 * (Fintype.card (Fin 3)) ^ 2) ∧
      (∀ A : MobileAgentAlg, ¬ SimulatesLiteralUnique N A Astar) := by
  have h := main_theorem triangleGraph_isEdgeConnected trianglePortNumbering
    toggleAlg toggleAlg_isValid toggleAlg_usesStorageBound
  exact ⟨triangleGraph, inferInstance, trianglePortNumbering, toggleAlg,
    triangleGraph_isEdgeConnected, toggleAlg_isValid, toggleAlg_usesStorageBound,
    toggleAlg_indepOfInitPort, toggleAlg_not_isOblivious, h.1, h.2.1,
    fun A ↦ not_simulatesLiteralUnique_finite trianglePortNumbering
      (fun u ↦ by rw [triangleGraph_degree u]; omega) A toggleAlg toggleAlg_usesStorageBound⟩

end NonVacuityWitness

end Papers.arxiv_2211_00332
