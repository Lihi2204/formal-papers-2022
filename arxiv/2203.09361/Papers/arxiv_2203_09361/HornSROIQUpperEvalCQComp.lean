module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUpperEvalCQBase

/-!
# Completeness of `evalCQB` and Exact Equivalence for `evalUCQB`

Proves `evalCQB_complete`, `evalCQB_iff_steinerWitness`, and `evalUCQB_iff_entailsUCQ`.
-/

public section

namespace Papers.arxiv_2203_09361

theorem evalCQB_complete
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.base.nominals ⊆ OList.toFinset)
    {a₀ : ℕ} (ha₀ : a₀ ∈ OList.toFinset)
    {cq : CQ} {env : List (ℕ × ℕ)}
    (hcqC : ∀ a ∈ cq.atoms, a.consts ⊆ OList.toFinset)
    (hcqV : ∀ v ∈ cq.freeVars, envLookup env v ∈ OList.toFinset)
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P)
    (hP_par : (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤ P)
    (hP_ms : (numMS (canonRootsB (satU OList.length
      (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
      (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P)) ^
      (8 * cq.atoms.length + 1) ≤ P)
    (hP_term : (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤ P)
    (hP_st : ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
      (fun acc A => max acc A.numStates) 2) ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤ P)
    (hP_chain : numMS (canonRootsB (satU OList.length
      (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
      (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P) *
      ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
        (2 * cq.atoms.length) ≤ P) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    Nonempty (SteinerWitness T rank dir B freshBase s OList.toFinset cq (envLookup env)) →
      evalCQB T T' nfaTbl s OList P (satInvTbl T') st roots reach cq env = true := by
  intro T' U st roots reach
  have hwf' : T'.WellFormed := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  have hnomO' : T'.nominals ⊆ OList.toFinset := by rw [unfoldSROIQ_nominals]; exact hnomO
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let K := cq.atoms.length
  let terms := cqTerms cq
  let atomNFAs := cq.atoms.map (atomRoleNFAB T nfaTbl)
  let maxQ := atomNFAs.foldl (fun acc A => max acc A.numStates) 2
  let atomDLs := atomNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots)
  let atomS2Rs := (List.range K).map fun k =>
    subToRootB T' OList.length P (satInvTbl T') st roots
      (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Ss := (List.range K).map fun k =>
    rootToSubB T' OList.length P (satInvTbl T') st roots
      (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
  let atomR2Rs := (List.range K).map fun k =>
    rootToRootB T' OList.length P (satInvTbl T') st roots
      (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k []) (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach
  have hnumR_pos : 0 < numR := by
    obtain ⟨r₀, hr₀, _, _⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha₀
    exact Nat.zero_lt_of_lt hr₀
  have hM_pos : 0 < M := by dsimp only [M, numMS_def]; omega
  have hmaxQ_ge2 : 2 ≤ maxQ := foldl_max_ge_init atomNFAs 2
  have hmaxQ_pos : 0 < maxQ := by omega
  have hatomNFA_getD : ∀ k (hk : k < K),
      atomNFAs.getD k ⟨2, []⟩ = atomRoleNFAB T nfaTbl (cq.atoms.get ⟨k, hk⟩) := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, Option.getD_some]; rfl
  have hatomDL_getD : ∀ k (hk : k < K),
      atomDLs.getD k [] =
        downLoopB T' OList.length P (satInvTbl T') st roots (atomNFAs.getD k ⟨2, []⟩) := by
    intro k hk
    have hk' : k < atomNFAs.length := by simpa [atomNFAs] using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk', Option.getD_some]
  have hatomS2R_getD : ∀ k (hk : k < K),
      atomS2Rs.getD k [] =
        subToRootB T' OList.length P (satInvTbl T') st roots
          (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k []) := by
    intro k hk
    simp [atomS2Rs, List.getD_eq_getElem?_getD, hk]
  have hatomR2S_getD : ∀ k (hk : k < K),
      atomR2Ss.getD k [] =
        rootToSubB T' OList.length P (satInvTbl T') st roots
          (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k []) := by
    intro k hk
    simp [atomR2Ss, List.getD_eq_getElem?_getD, hk]
  have hatomR2R_getD : ∀ k (hk : k < K),
      atomR2Rs.getD k [] =
        rootToRootB T' OList.length P (satInvTbl T') st roots
          (atomNFAs.getD k ⟨2, []⟩) (atomDLs.getD k [])
          (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach := by
    intro k hk
    simp [atomR2Rs, List.getD_eq_getElem?_getD, hk]
  have hNFA_wf : ∀ r ∈ T.base.roles, (buildRoleNFAs T rank dir B r).WellFormed := fun r _ =>
    (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).1
  rintro ⟨W⟩
  -- Build `msIdx : Fin W.N → ℕ` top-down by strong induction on `i.1`
  have hprefix : ∀ m, m ≤ W.N →
      ∃ msIdx : (i : Fin W.N) → i.1 < m → ℕ,
        (∀ i (hi : i.1 < m), msIdx i hi < M ∧
          decodeMS hwf' hnodup hsO hnomO' hPm hPn (msIdx i hi) = W.ms i) ∧
        (∀ i (hi : i.1 < m) j (hij : W.par i = some j),
          let hj : j.1 < m := Nat.lt_trans (W.hpar_lt i j hij) hi
          let uList := edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i
          let dList := edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i
          let uNFAs := uList.map (atomRoleNFA T rank dir B cq)
          let dNFAs := dList.map (atomRoleNFA T rank dir B cq)
          chainEdgeCheckB T' OList.length P maxQ (satInvTbl T') st roots
            uNFAs dNFAs
            (uNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots))
            (dNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots))
            (msIdx j hj) (msIdx i hi)
            (uList.map fun k => W.uSt k j) (dList.map fun k => W.dSt k j)
            (uList.map fun k => W.uSt k i) (dList.map fun k => W.dSt k i) = true) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨prevIdx, hprevMS, hprevEdge⟩ := ih (Nat.le_of_succ_le hm)
      let i0 : Fin W.N := ⟨m, hm⟩
      have hex_i0 : ∃ idx0 < M,
          decodeMS hwf' hnodup hsO hnomO' hPm hPn idx0 = W.ms i0 ∧
          (∀ j (hij : W.par i0 = some j),
            let hj : j.1 < m := W.hpar_lt i0 j hij
            let uList := edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i0
            let dList := edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i0
            let uNFAs := uList.map (atomRoleNFA T rank dir B cq)
            let dNFAs := dList.map (atomRoleNFA T rank dir B cq)
            chainEdgeCheckB T' OList.length P maxQ (satInvTbl T') st roots
              uNFAs dNFAs
              (uNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots))
              (dNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots))
              (prevIdx j hj) idx0
              (uList.map fun k => W.uSt k j) (dList.map fun k => W.dSt k j)
              (uList.map fun k => W.uSt k i0) (dList.map fun k => W.dSt k i0) = true) := by
        rcases Option.eq_none_or_eq_some (W.par i0) with hp | ⟨j, hp⟩
        · obtain ⟨q, hq⟩ := (W.hroot i0).mp hp
          obtain ⟨r, hr, hdec⟩ := decodeRoot_surjective hwf' hnodup hsO hnomO' hPm hPn q
          have hrM : r < M := Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
          refine ⟨r, hrM, ?_, fun j hij => by simp [hp] at hij⟩
          dsimp only [decodeMS_def]; simp only [hr, ↓reduceDIte, hdec, hq]
        · have hj : j.1 < m := W.hpar_lt i0 j hp
          obtain ⟨hjM, hdecJ⟩ := hprevMS j hj
          let uList := edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i0
          let dList := edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i0
          let uNFAs := uList.map (atomRoleNFA T rank dir B cq)
          let dNFAs := dList.map (atomRoleNFA T rank dir B cq)
          obtain ⟨u₀, dEnd, hu₀_len, hdEnd_len, hcr, huDL, hdDL⟩ := W.hedge i0 j hp
          have hWFu : ∀ A ∈ uNFAs, A.WellFormed := by
            intro A hA
            rcases List.mem_map.mp hA with ⟨k, hk, rfl⟩
            simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
            dsimp only [atomRoleNFA_def]
            rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk
            cases hget : cq.atoms[k.1] with
            | top _ | bot _ | concept _ _ => simp [hget] at hk
            | role r t₁ t₂ =>
              rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
              exact hNFA_wf r hk.1.1
          have hWFd : ∀ A ∈ dNFAs, A.WellFormed := by
            intro A hA
            rcases List.mem_map.mp hA with ⟨k, hk, rfl⟩
            simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
            dsimp only [atomRoleNFA_def]
            rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk
            cases hget : cq.atoms[k.1] with
            | top _ | bot _ | concept _ _ => simp [hget] at hk
            | role r t₁ t₂ =>
              rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
              exact hNFA_wf r hk.1.1
          have hQu : ∀ A ∈ uNFAs, A.numStates ≤ maxQ := by
            intro A hA
            rcases List.mem_map.mp hA with ⟨k, hk, rfl⟩
            simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
            have hAeq : atomRoleNFA T rank dir B cq k = atomRoleNFAB T nfaTbl (cq.atoms.get k) := by
              rw [atomRoleNFAB_eq hnfa k]; dsimp only [atomRoleNFA_def]
              rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk
              cases hget : cq.atoms[k.1] with
              | top _ | bot _ | concept _ _ => simp [hget] at hk
              | role r t₁ t₂ =>
                rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
                simp [hk.1.1]
            rw [hAeq]
            exact foldl_max_ge_mem (List.mem_map.mpr ⟨cq.atoms.get k, List.get_mem _ _, rfl⟩) 2
          have hQd : ∀ A ∈ dNFAs, A.numStates ≤ maxQ := by
            intro A hA
            rcases List.mem_map.mp hA with ⟨k, hk, rfl⟩
            simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
            have hAeq : atomRoleNFA T rank dir B cq k = atomRoleNFAB T nfaTbl (cq.atoms.get k) := by
              rw [atomRoleNFAB_eq hnfa k]; dsimp only [atomRoleNFA_def]
              rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk
              cases hget : cq.atoms[k.1] with
              | top _ | bot _ | concept _ _ => simp [hget] at hk
              | role r t₁ t₂ =>
                rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
                simp [hk.1.1]
            rw [hAeq]
            exact foldl_max_ge_mem (List.mem_map.mpr ⟨cq.atoms.get k, List.get_mem _ _, rfl⟩) 2
          have huLen_le : uList.length ≤ K :=
            (List.length_filter_le _ _).trans (by simp [List.length_finRange, K])
          have hdLen_le : dList.length ≤ K :=
            (List.length_filter_le _ _).trans (by simp [List.length_finRange, K])
          have hP_ch_edge : M * maxQ ^ (uNFAs.length + dNFAs.length) ≤ P :=
            le_trans (Nat.mul_le_mul_left M
              (Nat.pow_le_pow_right hmaxQ_pos
                (by simp only [uNFAs, dNFAs, List.length_map]; omega)))
              hP_chain
          have huT_lt : ∀ idx (hidx : idx < uNFAs.length),
              (uList.map fun k => W.uSt k j).getD idx 0 < (uNFAs.get ⟨idx, hidx⟩).numStates := by
            intro idx hidx
            have hidx' : idx < uList.length := by simpa [uNFAs] using hidx
            let k := uList.get ⟨idx, hidx'⟩
            have hk_mem : k ∈ uList := List.get_mem _ _
            simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange,
              true_and] at hk_mem
            have hatk := W.hatom k; dsimp only at hatk
            have hgetU : (uList.map fun k => W.uSt k j).getD idx 0 = W.uSt k j := by
              simp [k, List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
            have hgetA : uNFAs.get ⟨idx, hidx⟩ = atomRoleNFA T rank dir B cq k := by
              simp [uNFAs, k, List.get_eq_getElem]
            rw [hgetU, hgetA]; dsimp only [atomRoleNFA_def]
            rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk_mem hatk
            cases hget : cq.atoms[k.1] with
            | top _ | bot _ | concept _ _ => simp [hget] at hk_mem
            | role r t₁ t₂ =>
              rw [hget] at hk_mem hatk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_mem
              simp only [hk_mem.1.1, ↓reduceIte] at hatk
              exact (hatk.2.2.1 j).1
          have hdB_lt : ∀ idx (hidx : idx < dNFAs.length),
              (dList.map fun k => W.dSt k i0).getD idx 0 < (dNFAs.get ⟨idx, hidx⟩).numStates := by
            intro idx hidx
            have hidx' : idx < dList.length := by simpa [dNFAs] using hidx
            let k := dList.get ⟨idx, hidx'⟩
            have hk_mem : k ∈ dList := List.get_mem _ _
            simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange,
              true_and] at hk_mem
            have hatk := W.hatom k; dsimp only at hatk
            have hgetD : (dList.map fun k => W.dSt k i0).getD idx 0 = W.dSt k i0 := by
              simp [k, List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
            have hgetA : dNFAs.get ⟨idx, hidx⟩ = atomRoleNFA T rank dir B cq k := by
              simp [dNFAs, k, List.get_eq_getElem]
            rw [hgetD, hgetA]; dsimp only [atomRoleNFA_def]
            rw [List.get_eq_getElem]; rw [List.get_eq_getElem] at hk_mem hatk
            cases hget : cq.atoms[k.1] with
            | top _ | bot _ | concept _ _ => simp [hget] at hk_mem
            | role r t₁ t₂ =>
              rw [hget] at hk_mem hatk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_mem
              simp only [hk_mem.1.1, ↓reduceIte] at hatk
              exact (hatk.2.2.1 i0).2
          rw [← hdecJ] at hcr
          obtain ⟨idx₂, h2M, hdec2, hchk2⟩ :=
            chainEdgeCheckB_complete hwf' hnodup hsO hnomO' hPm hPn hmaxQ_pos hWFu hWFd hQu hQd
              hjM (by simp [dNFAs, dList, hdEnd_len]) (by simp [uNFAs, uList]) huT_lt hdB_lt
              hP_ch_edge hcr
              (fun idx hidx => by
                have hidx' : idx < uList.length := by simpa [uNFAs] using hidx
                have h1 := huDL idx hidx'
                have hA : uNFAs.get ⟨idx, hidx⟩ =
                    atomRoleNFA T rank dir B cq (uList.get ⟨idx, hidx'⟩) := by
                  simp [uNFAs, List.get_eq_getElem]
                have hT : (uList.map fun k => W.uSt k j).getD idx 0 =
                    W.uSt (uList.get ⟨idx, hidx'⟩) j := by
                  simp [List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
                rw [hA, hT, hdecJ]; exact h1)
              (fun idx hidx => by
                have hidx' : idx < dList.length := by simpa [dNFAs] using hidx
                have h1 := hdDL idx hidx'
                have hA : dNFAs.get ⟨idx, hidx⟩ =
                    atomRoleNFA T rank dir B cq (dList.get ⟨idx, hidx'⟩) := by
                  simp [dNFAs, List.get_eq_getElem]
                have hB : (dList.map fun k => W.dSt k i0).getD idx 0 =
                    W.dSt (dList.get ⟨idx, hidx'⟩) i0 := by
                  simp [List.getD_eq_getElem?_getD, hidx', List.get_eq_getElem]
                rw [hA, hB]; exact h1)
          refine ⟨idx₂, h2M, hdec2, fun j' hij' => ?_⟩
          rw [hp] at hij'; cases hij'; exact hchk2
      obtain ⟨idx0, h0M, hdec0, hedge0⟩ := hex_i0
      refine ⟨fun i hi => if hlt : i.1 < m then prevIdx i hlt else idx0, fun i hi => ?_,
        fun i hi j hij => ?_⟩
      · by_cases hlt : i.1 < m
        · simp only [hlt, ↓reduceDIte]; exact hprevMS i hlt
        · have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
          simp only [hlt, ↓reduceDIte]; subst hieq; exact ⟨h0M, hdec0⟩
      · by_cases hlt : i.1 < m
        · have hjlt : j.1 < m := Nat.lt_trans (W.hpar_lt i j hij) hlt
          simp only [hlt, hjlt, ↓reduceDIte]
          exact hprevEdge i hlt j hij
        · have hieq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
          subst hieq
          have hjlt : j.1 < m := W.hpar_lt i0 j hij
          simp only [hlt, hjlt, ↓reduceDIte]
          exact hedge0 j hij
  obtain ⟨msIdxF, hmsIdx, hedgeIdx⟩ := hprefix W.N (le_refl _)
  let msIdx : Fin W.N → ℕ := fun i => msIdxF i i.2
  -- Encode all 7 flat witness vectors using `vecEncode`
  let parList : List ℕ := (List.finRange W.N).map fun i =>
    match W.par i with | none => 0 | some j => j.1 + 1
  let msList : List ℕ := (List.finRange W.N).map msIdx
  let termList : List ℕ := terms.map fun t => (W.nodeOf t).1
  let h1List : List ℕ := (List.finRange K).map fun k => (W.h₁ k).1
  let h2List : List ℕ := (List.finRange K).map fun k => (W.h₂ k).1
  let uStList : List ℕ := (List.range (K * W.N)).map fun idx =>
    if h : idx / W.N < K then
      let k : Fin K := ⟨idx / W.N, h⟩
      let i : Fin W.N := ⟨idx % W.N, Nat.mod_lt idx W.hN_pos⟩
      if W.uSt k i < maxQ then W.uSt k i else 0
    else 0
  let dStList : List ℕ := (List.range (K * W.N)).map fun idx =>
    if h : idx / W.N < K then
      let k : Fin K := ⟨idx / W.N, h⟩
      let i : Fin W.N := ⟨idx % W.N, Nat.mod_lt idx W.hN_pos⟩
      if W.dSt k i < maxQ then W.dSt k i else 0
    else 0
  let parCode := vecEncode (W.N + 1) parList
  let msCode := vecEncode M msList
  let termCode := vecEncode W.N termList
  let h1Code := vecEncode W.N h1List
  let h2Code := vecEncode W.N h2List
  let uStCode := vecEncode maxQ uStList
  let dStCode := vecEncode maxQ dStList
  -- Verify each list has all entries `< base` and `base ^ len ≤ P`
  have hpar_all : ∀ x ∈ parList, x < W.N + 1 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    cases W.par i with
    | none => exact Nat.succ_pos _
    | some j => exact Nat.succ_lt_succ j.2
  have hms_all : ∀ x ∈ msList, x < M := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact (hmsIdx i i.2).1
  have hterm_all : ∀ x ∈ termList, x < W.N := by
    intro x hx; rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact (W.nodeOf t).2
  have hh1_all : ∀ x ∈ h1List, x < W.N := by
    intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact (W.h₁ k).2
  have hh2_all : ∀ x ∈ h2List, x < W.N := by
    intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact (W.h₂ k).2
  have huSt_all : ∀ x ∈ uStList, x < maxQ := by
    intro x hx; rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
    dsimp only; split_ifs with h1 h2 <;> omega
  have hdSt_all : ∀ x ∈ dStList, x < maxQ := by
    intro x hx; rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
    dsimp only; split_ifs with h1 h2 <;> omega
  have hP_par' : (W.N + 1) ^ W.N ≤ P :=
    le_trans (le_trans (Nat.pow_le_pow_left (by have := W.hN_le; omega) W.N)
      (Nat.pow_le_pow_right (by omega) W.hN_le)) hP_par
  have hP_ms' : M ^ W.N ≤ P :=
    le_trans (Nat.pow_le_pow_right hM_pos W.hN_le) hP_ms
  have hP_term' : W.N ^ terms.length ≤ P :=
    le_trans (le_trans (Nat.pow_le_pow_left W.hN_le terms.length)
      (Nat.pow_le_pow_right (by omega) (cqTerms_length_le cq))) hP_term
  have hP_h1' : W.N ^ K ≤ P :=
    le_trans (le_trans (Nat.pow_le_pow_left W.hN_le K)
      (Nat.pow_le_pow_right (by omega) (by omega : K ≤ 2 * K))) hP_term
  have hP_st' : maxQ ^ (K * W.N) ≤ P :=
    le_trans (Nat.pow_le_pow_right hmaxQ_pos (Nat.mul_le_mul_left K W.hN_le)) hP_st
  -- Exact `vecGet` equalities
  have hpar_get : ∀ i : Fin W.N, vecGet P (W.N + 1) parCode i.1 =
      match W.par i with | none => 0 | some j => j.1 + 1 := by
    intro i
    have hlen : parList.length = W.N := by simp [parList]
    rw [vecGet_vecEncode (Nat.succ_pos W.N) hpar_all (by rw [hlen]; exact hP_par')
      (by rw [hlen]; exact i.2)]
    simp [parList, List.getD_eq_getElem?_getD, i.2]
  have hms_get : ∀ i : Fin W.N, vecGet P M msCode i.1 = msIdx i := by
    intro i
    have hlen : msList.length = W.N := by simp [msList]
    rw [vecGet_vecEncode hM_pos hms_all (by rw [hlen]; exact hP_ms') (by rw [hlen]; exact i.2)]
    simp [msList, List.getD_eq_getElem?_getD, i.2]
  have hterm_get : ∀ t ∈ terms,
      vecGet P W.N termCode ((terms.idxOf? t).getD 0) = (W.nodeOf t).1 := by
    intro t ht
    have hlen : termList.length = terms.length := by simp [termList]
    cases hio : terms.idxOf? t with
    | none => exact absurd (List.idxOf?_eq_none_iff.mp hio) (fun h => h ht)
    | some idx =>
      have ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp hio
      simp only [Option.getD_some]
      rw [vecGet_vecEncode W.hN_pos hterm_all (by rw [hlen]; exact hP_term')
        (by rw [hlen]; exact hlt)]
      simp [termList, List.getD_eq_getElem?_getD, hlt, hget]
  dsimp only [terms] at hterm_get
  have hh1_get : ∀ k : Fin K, vecGet P W.N h1Code k.1 = (W.h₁ k).1 := by
    intro k
    have hlen : h1List.length = K := by simp [h1List]
    rw [vecGet_vecEncode W.hN_pos hh1_all (by rw [hlen]; exact hP_h1') (by rw [hlen]; exact k.2)]
    simp [h1List, List.getD_eq_getElem?_getD, k.2]
  have hh2_get : ∀ k : Fin K, vecGet P W.N h2Code k.1 = (W.h₂ k).1 := by
    intro k
    have hlen : h2List.length = K := by simp [h2List]
    rw [vecGet_vecEncode W.hN_pos hh2_all (by rw [hlen]; exact hP_h1') (by rw [hlen]; exact k.2)]
    simp [h2List, List.getD_eq_getElem?_getD, k.2]
  have huSt_get : ∀ (k : Fin K) (i : Fin W.N), W.uSt k i < maxQ →
      vecGet P maxQ uStCode (k.1 * W.N + i.1) = W.uSt k i := by
    intro k i hlt
    have hlen : uStList.length = K * W.N := by simp [uStList]
    have hidx : k.1 * W.N + i.1 < K * W.N := by
      calc k.1 * W.N + i.1 < k.1 * W.N + W.N := Nat.add_lt_add_left i.2 _
        _ = (k.1 + 1) * W.N := by rw [Nat.succ_mul]
        _ ≤ K * W.N := Nat.mul_le_mul_right W.N k.2
    rw [vecGet_vecEncode hmaxQ_pos huSt_all (by rw [hlen]; exact hP_st')
      (by rw [hlen]; exact hidx)]
    have hdiv : (k.1 * W.N + i.1) / W.N = k.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div W.hN_pos, Nat.div_eq_of_lt i.2, Nat.add_zero]
    have hmod : (k.1 * W.N + i.1) % W.N = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    simp only [uStList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
      Option.map_some, Option.getD_some, hdiv, hmod, k.2, ↓reduceDIte]
    simp [hlt]
  have hdSt_get : ∀ (k : Fin K) (i : Fin W.N), W.dSt k i < maxQ →
      vecGet P maxQ dStCode (k.1 * W.N + i.1) = W.dSt k i := by
    intro k i hlt
    have hlen : dStList.length = K * W.N := by simp [dStList]
    have hidx : k.1 * W.N + i.1 < K * W.N := by
      calc k.1 * W.N + i.1 < k.1 * W.N + W.N := Nat.add_lt_add_left i.2 _
        _ = (k.1 + 1) * W.N := by rw [Nat.succ_mul]
        _ ≤ K * W.N := Nat.mul_le_mul_right W.N k.2
    rw [vecGet_vecEncode hmaxQ_pos hdSt_all (hlen ▸ hP_st') (hlen ▸ hidx)]
    have hdiv : (k.1 * W.N + i.1) / W.N = k.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div W.hN_pos, Nat.div_eq_of_lt i.2, Nat.add_zero]
    have hmod : (k.1 * W.N + i.1) % W.N = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    simp only [dStList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
      Option.map_some, Option.getD_some, hdiv, hmod, k.2, ↓reduceDIte]
    simp [hlt]
  have hpar_match : ∀ idx : Fin W.N,
      let p := vecGet P (W.N + 1) parCode idx.1
      (p = 0 ∧ W.par idx = none) ∨ (∃ j : Fin W.N, p = j.1 + 1 ∧ W.par idx = some j) := by
    intro idx
    rw [hpar_get idx]
    cases hp : W.par idx with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some j => exact Or.inr ⟨j, rfl, rfl⟩
  have hmem_freeVars : ∀ {a : CQAtom} {v : ℕ}, a ∈ cq.atoms → v ∈ a.vars →
      v ∉ cq.exVars → v ∈ cq.freeVars := by
    intro a v ha hv hne
    rw [CQ.freeVars_def, Finset.mem_sdiff]
    refine ⟨?_, by simpa using hne⟩
    have hfold : ∀ (as : List CQAtom), a ∈ as →
        v ∈ as.foldr (fun x acc => x.vars ∪ acc) ∅ := by
      intro as has
      induction as with
      | nil => cases has
      | cons b bs ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp has with rfl | htl
        · exact Or.inl hv
        · exact Or.inr (ih htl)
    exact hfold cq.atoms ha
  dsimp only [evalCQB_def]
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨W.N - 1, by have := W.hN_pos; have := W.hN_le; omega,
    parCode, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq (Nat.succ_pos W.N) hP_par']
      simpa [parList] using vecEncode_lt (Nat.succ_pos W.N) hpar_all,
    msCode, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq hM_pos hP_ms']
      simpa [msList] using vecEncode_lt hM_pos hms_all,
    termCode, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq W.hN_pos hP_term']
      simpa [termList] using vecEncode_lt W.hN_pos hterm_all,
    h1Code, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq W.hN_pos hP_h1']
      simpa [h1List] using vecEncode_lt W.hN_pos hh1_all,
    h2Code, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq W.hN_pos hP_h1']
      simpa [h2List] using vecEncode_lt W.hN_pos hh2_all,
    uStCode, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq hmaxQ_pos hP_st']
      simpa [uStList] using vecEncode_lt hmaxQ_pos huSt_all,
    dStCode, by
      have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
      rw [hN, powCapP_eq hmaxQ_pos hP_st']
      simpa [dStList] using vecEncode_lt hmaxQ_pos hdSt_all,
    ?_⟩
  have hN : W.N - 1 + 1 = W.N := Nat.sub_add_cancel W.hN_pos
  rw [hN]
  dsimp only [checkSteinerWitnessB_def]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- (A) `okParMs`
    intro i hi
    let fi : Fin W.N := ⟨i, hi⟩
    rw [hpar_get fi, hms_get fi]
    refine ⟨(hmsIdx fi hi).1, ?_⟩
    cases hp : W.par fi with
    | none =>
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
      have ⟨q, hq⟩ := (W.hroot fi).mp hp
      rw [← (hmsIdx fi hi).2] at hq
      exact (decodeMS_is_root_iff hwf' hnodup hsO hnomO' hPm hPn (msIdx fi)).mp ⟨q, hq⟩
    | some j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨W.hpar_lt fi j hp, ?_⟩
      by_contra hlt
      have hlt' : msIdx fi < numR := Nat.lt_of_not_ge hlt
      obtain ⟨q, hq⟩ := (decodeMS_is_root_iff hwf' hnodup hsO hnomO' hPm hPn (msIdx fi)).mpr hlt'
      rw [(hmsIdx fi hi).2] at hq
      have hnone := (W.hroot fi).mpr ⟨q, hq⟩
      rw [hp] at hnone; cases hnone
  · -- (B) `okGround`
    intro t ht
    rw [termGroundValB_eq]
    cases htgv : termGroundVal cq (envLookup env) t with
    | none => rfl
    | some a =>
      obtain ⟨at_, hat, ht_at⟩ := mem_cqTerms_iff.mp ht
      have haO : a ∈ OList.toFinset := by
        cases t with
        | const c =>
          simp only [termGroundVal_eq1, Option.some.injEq] at htgv; subst htgv
          apply hcqC at_ hat
          cases at_ <;> simp only [CQAtom.terms_eq1, CQAtom.terms_eq2, CQAtom.terms_eq3,
            CQAtom.terms_eq4, List.mem_cons, List.not_mem_nil,
            or_false] at ht_at <;>
            rcases ht_at with rfl | rfl <;> simp [CQAtom.consts_eq1, CQAtom.consts_eq2,
              CQAtom.consts_eq3, CQAtom.consts_eq4, Term.consts_eq2]
        | var v =>
          simp only [termGroundVal_eq2] at htgv
          by_cases hv : v ∈ cq.exVars
          · simp only [hv, ↓reduceIte] at htgv; cases htgv
          · simp only [hv, ↓reduceIte, Option.some.injEq] at htgv; subst htgv
            have hv_at : v ∈ at_.vars := by
              cases at_ <;> simp only [CQAtom.terms_eq1, CQAtom.terms_eq2, CQAtom.terms_eq3,
                CQAtom.terms_eq4, List.mem_cons, List.not_mem_nil,
                or_false] at ht_at <;>
                rcases ht_at with rfl | rfl <;> simp [CQAtom.vars_eq1, CQAtom.vars_eq2,
                  CQAtom.vars_eq3, CQAtom.vars_eq4, Term.vars_eq1]
            exact hcqV v (hmem_freeVars hat hv_at hv)
      obtain ⟨r, hr, hri, hdec_r⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn haO
      dsimp only [st, roots]
      rw [hri, hterm_get t ht, hms_get (W.nodeOf t)]
      simp only [beq_iff_eq]
      have hms_eq := W.hground at_ hat t ht_at a haO htgv
      rw [← (hmsIdx (W.nodeOf t) (W.nodeOf t).2).2] at hms_eq
      have hlt_r : msIdx (W.nodeOf t) < numR :=
        (decodeMS_is_root_iff hwf' hnodup hsO hnomO' hPm hPn _).mp ⟨_, hms_eq⟩
      dsimp only [decodeMS_def] at hms_eq
      rw [dite_eq_left hlt_r] at hms_eq
      injection hms_eq with hms_eq
      rw [← hdec_r] at hms_eq
      exact decodeRoot_injective hwf' hnodup hsO hnomO' hPm hPn hlt_r hr hms_eq
  · -- (C) `okAtoms`
    intro k hk
    let fk : Fin K := ⟨k, hk⟩
    have hgetD : cq.atoms.getD k (.top (.const 0)) = cq.atoms.get fk := by
      simp [fk, List.getD_eq_getElem?_getD, hk, List.get_eq_getElem]
    rw [hgetD]
    have hatk := W.hatom fk; dsimp only at hatk
    cases hget : cq.atoms.get fk with
    | top t => rfl
    | bot t => rw [hget] at hatk; exact False.elim hatk
    | concept c t =>
      rw [hget] at hatk; dsimp only at hatk
      have ht_mem : t ∈ terms := mem_cqTerms_iff.mpr
        ⟨cq.atoms.get fk, List.get_mem _ _, by rw [hget]; simp [CQAtom.terms_eq3]⟩
      dsimp only
      rw [hterm_get t ht_mem, hms_get (W.nodeOf t)]
      cases hcIdx : T'.cIdx c with
      | some jc =>
        have hcIdx' : (unfoldSROIQ T rank dir B freshBase).cIdx c = some jc := hcIdx
        rw [hcIdx'] at hatk; dsimp only at hatk
        rw [cIdx_eq_some_iff_idxOf?.mp ⟨jc.2, hcIdx⟩]
        have hu_lt := msNodeU_lt (kO := OList.length) (st := st)
          (idx := msIdx (W.nodeOf t)) hPm
        refine (satClosureB_iff_concept hwf' hnodup hsO hnomO' hPm hPn hu_lt).mpr ?_
        have hne := decodeMS_node_nodeEq hwf' hnodup hsO hnomO' hPm hPn (msIdx (W.nodeOf t))
        rw [(hmsIdx (W.nodeOf t) (W.nodeOf t).2).2] at hne
        exact satFact_con_nodeEq hatk (nodeEq_symm hne)
      | none =>
        have hcIdx' : (unfoldSROIQ T rank dir B freshBase).cIdx c = none := hcIdx
        rw [hcIdx'] at hatk; dsimp only at hatk
        have hio : T'.concepts.idxOf? c = none := by
          cases h : T'.concepts.idxOf? c with
          | none => rfl
          | some j =>
            obtain ⟨_, hc'⟩ := cIdx_eq_some_iff_idxOf?.mpr h; rw [hc'] at hcIdx; cases hcIdx
        rw [hio]
        rcases hatk with ⟨a, haO, hmem_s, hms_eq⟩
        obtain ⟨ia, hia, hget_a⟩ := List.getElem_of_mem (List.mem_toFinset.mp haO)
        obtain ⟨r, hr, hri, hdec_r⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn haO
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
          List.contains_iff_mem, beq_iff_eq]
        have ha_getD : OList.getD ia 0 = a := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some, hget_a]
        refine ⟨ia, hia, ha_getD ▸ hmem_s, ?_⟩
        rw [ha_getD, hri]
        congr 1
        rw [← (hmsIdx (W.nodeOf t) (W.nodeOf t).2).2] at hms_eq
        have hlt_r : msIdx (W.nodeOf t) < numR :=
          (decodeMS_is_root_iff hwf' hnodup hsO hnomO' hPm hPn _).mp ⟨_, hms_eq⟩
        dsimp only [decodeMS_def] at hms_eq
        rw [dite_eq_left hlt_r] at hms_eq
        injection hms_eq with hms_eq
        rw [← hdec_r] at hms_eq
        exact (decodeRoot_injective hwf' hnodup hsO hnomO' hPm hPn hlt_r hr hms_eq).symm
    | role r t₁ t₂ =>
      rw [hget] at hatk
      have ht₁_mem : t₁ ∈ terms := mem_cqTerms_iff.mpr
        ⟨cq.atoms.get fk, List.get_mem _ _, by rw [hget]; simp [CQAtom.terms_eq4]⟩
      have ht₂_mem : t₂ ∈ terms := mem_cqTerms_iff.mpr
        ⟨cq.atoms.get fk, List.get_mem _ _, by rw [hget]; simp [CQAtom.terms_eq4]⟩
      dsimp only
      rw [hterm_get t₁ ht₁_mem, hterm_get t₂ ht₂_mem]
      by_cases hr : r ∈ T.base.roles
      · have hrc : T.base.roles.contains r = true := List.contains_iff_mem.mpr hr
        simp only [hr, ↓reduceIte] at hatk
        simp only [hrc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, decide_eq_true_eq]
        rcases hatk with ⟨hanc1, hanc2, hst_lt, hdl1, hdl2, hbridge⟩
        have hA_eq : atomNFAs.getD k ⟨2, []⟩ = buildRoleNFAs T rank dir B r := by
          rw [hatomNFA_getD k hk, atomRoleNFAB_eq hnfa fk, hget]; simp [hr]
        have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ := by
          rw [← hA_eq]
          exact foldl_max_ge_mem (by
            rw [hatomNFA_getD k hk]
            exact List.mem_map.mpr ⟨cq.atoms.get fk, List.get_mem _ _, rfl⟩) 2
        have hdl_eq : atomDLs.getD k [] =
            downLoopB T' OList.length P (satInvTbl T') st roots
              (buildRoleNFAs T rank dir B r) := by
          rw [hatomDL_getD k hk, hA_eq]
        have hs2r_eq : atomS2Rs.getD k [] =
            subToRootB T' OList.length P (satInvTbl T') st roots
              (buildRoleNFAs T rank dir B r) (atomDLs.getD k []) := by
          rw [hatomS2R_getD k hk, hA_eq]
        have hr2s_eq : atomR2Ss.getD k [] =
            rootToSubB T' OList.length P (satInvTbl T') st roots
              (buildRoleNFAs T rank dir B r) (atomDLs.getD k []) := by
          rw [hatomR2S_getD k hk, hA_eq]
        have hr2r_eq : atomR2Rs.getD k [] =
            rootToRootB T' OList.length P (satInvTbl T') st roots
              (buildRoleNFAs T rank dir B r) (atomDLs.getD k [])
              (atomS2Rs.getD k []) (atomR2Ss.getD k []) reach := by
          rw [hatomR2R_getD k hk, hA_eq]
        have hAwf : (buildRoleNFAs T rank dir B r).WellFormed := hNFA_wf r hr
        have hA2 : 2 ≤ (buildRoleNFAs T rank dir B r).numStates := hAwf.1
        rw [hA_eq, hh1_get fk, hh2_get fk]
        have hu_get : ∀ i : Fin W.N, vecGet P maxQ uStCode (k * W.N + i.1) = W.uSt fk i :=
          fun i => huSt_get fk i (lt_of_lt_of_le (hst_lt i).1 hA_le)
        have hd_get : ∀ i : Fin W.N, vecGet P maxQ dStCode (k * W.N + i.1) = W.dSt fk i :=
          fun i => hdSt_get fk i (lt_of_lt_of_le (hst_lt i).2 hA_le)
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [steinerAncIterB_iff hpar_match]
          exact (steinerAnc_iff_steinerAncB W.hpar_lt _ _).mp hanc1
        · rw [steinerAncIterB_iff hpar_match]
          exact (steinerAnc_iff_steinerAncB W.hpar_lt _ _).mp hanc2
        · intro i hi
          rw [hu_get ⟨i, hi⟩, hd_get ⟨i, hi⟩]; exact hst_lt ⟨i, hi⟩
        · rw [hms_get (W.nodeOf t₁), hu_get (W.nodeOf t₁), hdl_eq]
          refine (downLoopB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
            _ (hmsIdx (W.nodeOf t₁) (W.nodeOf t₁).2).1 0 (by omega)
            _ (hst_lt (W.nodeOf t₁)).1).mpr ?_
          rw [(hmsIdx (W.nodeOf t₁) (W.nodeOf t₁).2).2]; exact hdl1
        · rw [hms_get (W.nodeOf t₂), hd_get (W.nodeOf t₂), hdl_eq]
          refine (downLoopB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
            _ (hmsIdx (W.nodeOf t₂) (W.nodeOf t₂).2).1 _ (hst_lt (W.nodeOf t₂)).2
            1 (by omega)).mpr ?_
          rw [(hmsIdx (W.nodeOf t₂) (W.nodeOf t₂).2).2]; exact hdl2
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            List.any_eq_true, List.mem_range]
          rcases hbridge with ⟨heq12, hdlB⟩ | ⟨q₁, q₂, pm₁, pm₂, hpm₁, hpm₂, hs2r, hr2r, hr2s⟩
          · left
            refine ⟨congrArg Fin.val heq12, ?_⟩
            rw [hms_get (W.h₁ fk), hu_get (W.h₁ fk), hd_get (W.h₂ fk), hdl_eq]
            refine (downLoopB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
              _ (hmsIdx (W.h₁ fk) (W.h₁ fk).2).1 _ (hst_lt (W.h₁ fk)).1
              _ (hst_lt (W.h₂ fk)).2).mpr ?_
            rw [(hmsIdx (W.h₁ fk) (W.h₁ fk).2).2]; exact hdlB
          · right
            obtain ⟨r₁, hr₁, hdec₁⟩ := decodeRoot_surjective hwf' hnodup hsO hnomO' hPm hPn q₁
            obtain ⟨r₂, hr₂, hdec₂⟩ := decodeRoot_surjective hwf' hnodup hsO hnomO' hPm hPn q₂
            refine ⟨r₁, hr₁, r₂, hr₂, pm₁, hpm₁, pm₂, hpm₂, ⟨?_, ?_⟩, ?_⟩
            · rw [hms_get (W.h₁ fk), hu_get (W.h₁ fk), hs2r_eq, hdl_eq]
              refine (subToRootB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                _ (hmsIdx (W.h₁ fk) (W.h₁ fk).2).1 _ (hst_lt (W.h₁ fk)).1 r₁ hr₁ pm₁ hpm₁).mpr ?_
              rw [(hmsIdx (W.h₁ fk) (W.h₁ fk).2).2, hdec₁]; exact hs2r
            · rw [hr2r_eq, hs2r_eq, hr2s_eq, hdl_eq]
              refine (rootToRootB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                r₁ hr₁ pm₁ hpm₁ r₂ hr₂ pm₂ hpm₂).mpr ?_
              rw [hdec₁, hdec₂]; exact hr2r
            · rw [hms_get (W.h₂ fk), hd_get (W.h₂ fk), hr2s_eq, hdl_eq]
              refine (rootToSubB_iff hwf' hnodup hsO hnomO' hPm hPn hAwf
                r₂ hr₂ pm₂ hpm₂ _ (hmsIdx (W.h₂ fk) (W.h₂ fk).2).1
                _ (hst_lt (W.h₂ fk)).2).mpr ?_
              rw [hdec₂, (hmsIdx (W.h₂ fk) (W.h₂ fk).2).2]; exact hr2s
      · have hrc : T.base.roles.contains r = false := by
          rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]; exact hr
        simp only [hr, ↓reduceIte] at hatk
        simp only [hrc, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
          Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq]
        rcases hatk with ⟨a₁, ha₁, a₂, ha₂, hmem_s, hms₁, hms₂⟩
        obtain ⟨ia₁, hia₁, hget₁⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha₁)
        obtain ⟨ia₂, hia₂, hget₂⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha₂)
        obtain ⟨r₁, hr₁, hri₁, hdec₁⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha₁
        obtain ⟨r₂, hr₂, hri₂, hdec₂⟩ := rootIdxOfInd_spec hwf' hnodup hsO hnomO' hPm hPn ha₂
        have ha₁_getD : OList.getD ia₁ 0 = a₁ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia₁, Option.getD_some, hget₁]
        have ha₂_getD : OList.getD ia₂ 0 = a₂ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia₂, Option.getD_some, hget₂]
        refine ⟨ia₁, hia₁, ia₂, hia₂, ⟨ha₁_getD ▸ ha₂_getD ▸ hmem_s, ?_⟩, ?_⟩
        · rw [ha₁_getD, hri₁, hms_get (W.nodeOf t₁)]; congr 1
          rw [← (hmsIdx (W.nodeOf t₁) (W.nodeOf t₁).2).2] at hms₁
          have hlt₁ : msIdx (W.nodeOf t₁) < numR :=
            (decodeMS_is_root_iff hwf' hnodup hsO hnomO' hPm hPn _).mp ⟨_, hms₁⟩
          dsimp only [decodeMS_def] at hms₁
          rw [dite_eq_left hlt₁] at hms₁
          injection hms₁ with hms₁
          rw [← hdec₁] at hms₁
          exact (decodeRoot_injective hwf' hnodup hsO hnomO' hPm hPn hlt₁ hr₁ hms₁).symm
        · rw [ha₂_getD, hri₂, hms_get (W.nodeOf t₂)]; congr 1
          rw [← (hmsIdx (W.nodeOf t₂) (W.nodeOf t₂).2).2] at hms₂
          have hlt₂ : msIdx (W.nodeOf t₂) < numR :=
            (decodeMS_is_root_iff hwf' hnodup hsO hnomO' hPm hPn _).mp ⟨_, hms₂⟩
          dsimp only [decodeMS_def] at hms₂
          rw [dite_eq_left hlt₂] at hms₂
          injection hms₂ with hms₂
          rw [← hdec₂] at hms₂
          exact (decodeRoot_injective hwf' hnodup hsO hnomO' hPm hPn hlt₂ hr₂ hms₂).symm
  · -- (D) `okEdges`
    intro i hi
    let fi : Fin W.N := ⟨i, hi⟩
    rw [hpar_get fi]
    cases hp : W.par fi with
    | none => simp
    | some j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel]
      let uList := edgeUpAtoms T cq W.par W.nodeOf W.h₁ j fi
      let dList := edgeDnAtoms T cq W.par W.nodeOf W.h₂ j fi
      have huKs_eq : ((List.range K).filter fun k =>
          edgeUpAtomB T P W.N parCode termCode h1Code i j.1 terms
            (cq.atoms.getD k (.top (.const 0))) k) = uList.map Fin.val := by
        symm
        refine list_filter_finRange_map_val _ _ fun k => ?_
        have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms.get k := by
          simp [List.getD_eq_getElem?_getD, k.2, List.get_eq_getElem]
        rw [hgetD]
        cases hget : cq.atoms.get k with
        | top _ | bot _ | concept _ _ => rfl
        | role r t₁ t₂ =>
          have ht₁ : t₁ ∈ terms := mem_cqTerms_iff.mpr
            ⟨cq.atoms.get k, List.get_mem _ _, by rw [hget]; simp [CQAtom.terms_eq4]⟩
          dsimp only [edgeUpAtomB_eq1]
          rw [hterm_get t₁ ht₁, hh1_get k]
          rw [Bool.eq_iff_iff, ← steinerAncIterB_iff hpar_match fi (W.nodeOf t₁),
            ← steinerAncIterB_iff hpar_match (W.h₁ k) j]
          simp [fi]
      have hdKs_eq : ((List.range K).filter fun k =>
          edgeDnAtomB T P W.N parCode termCode h2Code i j.1 terms
            (cq.atoms.getD k (.top (.const 0))) k) = dList.map Fin.val := by
        symm
        refine list_filter_finRange_map_val _ _ fun k => ?_
        have hgetD : cq.atoms.getD k.1 (.top (.const 0)) = cq.atoms.get k := by
          simp [List.getD_eq_getElem?_getD, k.2, List.get_eq_getElem]
        rw [hgetD]
        cases hget : cq.atoms.get k with
        | top _ | bot _ | concept _ _ => rfl
        | role r t₁ t₂ =>
          have ht₂ : t₂ ∈ terms := mem_cqTerms_iff.mpr
            ⟨cq.atoms.get k, List.get_mem _ _, by rw [hget]; simp [CQAtom.terms_eq4]⟩
          dsimp only [edgeDnAtomB_eq1]
          rw [hterm_get t₂ ht₂, hh2_get k]
          rw [Bool.eq_iff_iff, ← steinerAncIterB_iff hpar_match fi (W.nodeOf t₂),
            ← steinerAncIterB_iff hpar_match (W.h₂ k) j]
          simp [fi]
      dsimp only [K, terms] at huKs_eq hdKs_eq
      rw [huKs_eq, hdKs_eq, hms_get j, hms_get fi]
      have huNFAs_eq : (uList.map Fin.val).map (fun k => atomNFAs.getD k ⟨2, []⟩) =
          uList.map (atomRoleNFA T rank dir B cq) := by
        rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
        dsimp only [Function.comp_apply, atomRoleNFA_def]
        rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, List.get_eq_getElem]
        rw [List.get_eq_getElem] at hk
        cases hget : cq.atoms[k.1] with
        | top _ | bot _ | concept _ _ => simp [hget] at hk
        | role r t₁ t₂ =>
          rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          simp [hk.1.1]
      have hdNFAs_eq : (dList.map Fin.val).map (fun k => atomNFAs.getD k ⟨2, []⟩) =
          dList.map (atomRoleNFA T rank dir B cq) := by
        rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
        dsimp only [Function.comp_apply, atomRoleNFA_def]
        rw [hatomNFA_getD k.1 k.2, atomRoleNFAB_eq hnfa k, List.get_eq_getElem]
        rw [List.get_eq_getElem] at hk
        cases hget : cq.atoms[k.1] with
        | top _ | bot _ | concept _ _ => simp [hget] at hk
        | role r t₁ t₂ =>
          rw [hget] at hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          simp [hk.1.1]
      have huDLs_eq : (uList.map Fin.val).map (fun k => atomDLs.getD k []) =
          (uList.map (atomRoleNFA T rank dir B cq)).map
            (downLoopB T' OList.length P (satInvTbl T') st roots) := by
        rw [← huNFAs_eq, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun k _ => hatomDL_getD k.1 k.2
      have hdDLs_eq : (dList.map Fin.val).map (fun k => atomDLs.getD k []) =
          (dList.map (atomRoleNFA T rank dir B cq)).map
            (downLoopB T' OList.length P (satInvTbl T') st roots) := by
        rw [← hdNFAs_eq, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun k _ => hatomDL_getD k.1 k.2
      have huTop_eq : (uList.map Fin.val).map (fun k => vecGet P maxQ uStCode (k * W.N + j.1)) =
          uList.map (fun k => W.uSt k j) := by
        rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
        have hatk := W.hatom k; dsimp only at hatk
        rw [List.get_eq_getElem] at hatk hk
        cases hget : cq.atoms[k.1] with
        | top _ | bot _ | concept _ _ => simp [hget] at hk
        | role r t₁ t₂ =>
          rw [hget] at hk hatk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          simp only [hk.1.1, ↓reduceIte] at hatk
          have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ := by
            have hAeq : atomRoleNFAB T nfaTbl (cq.atoms.get k) = buildRoleNFAs T rank dir B r := by
              rw [atomRoleNFAB_eq hnfa k, List.get_eq_getElem, hget]; simp [hk.1.1]
            rw [← hAeq]
            exact foldl_max_ge_mem (List.mem_map.mpr ⟨cq.atoms.get k, List.get_mem _ _, rfl⟩) 2
          exact huSt_get k j (lt_of_lt_of_le (hatk.2.2.1 j).1 hA_le)
      have huBot_eq : (uList.map Fin.val).map (fun k => vecGet P maxQ uStCode (k * W.N + i)) =
          uList.map (fun k => W.uSt k fi) := by
        rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [uList, edgeUpAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
        have hatk := W.hatom k; dsimp only at hatk
        rw [List.get_eq_getElem] at hatk hk
        cases hget : cq.atoms[k.1] with
        | top _ | bot _ | concept _ _ => simp [hget] at hk
        | role r t₁ t₂ =>
          rw [hget] at hk hatk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          simp only [hk.1.1, ↓reduceIte] at hatk
          have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ := by
            have hAeq : atomRoleNFAB T nfaTbl (cq.atoms.get k) = buildRoleNFAs T rank dir B r := by
              rw [atomRoleNFAB_eq hnfa k, List.get_eq_getElem, hget]; simp [hk.1.1]
            rw [← hAeq]
            exact foldl_max_ge_mem (List.mem_map.mpr ⟨cq.atoms.get k, List.get_mem _ _, rfl⟩) 2
          exact huSt_get k fi (lt_of_lt_of_le (hatk.2.2.1 fi).1 hA_le)
      have hdTop_eq : (dList.map Fin.val).map (fun k => vecGet P maxQ dStCode (k * W.N + j.1)) =
          dList.map (fun k => W.dSt k j) := by
        rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
        have hatk := W.hatom k; dsimp only at hatk
        rw [List.get_eq_getElem] at hatk hk
        cases hget : cq.atoms[k.1] with
        | top _ | bot _ | concept _ _ => simp [hget] at hk
        | role r t₁ t₂ =>
          rw [hget] at hk hatk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          simp only [hk.1.1, ↓reduceIte] at hatk
          have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ := by
            have hAeq : atomRoleNFAB T nfaTbl (cq.atoms.get k) = buildRoleNFAs T rank dir B r := by
              rw [atomRoleNFAB_eq hnfa k, List.get_eq_getElem, hget]; simp [hk.1.1]
            rw [← hAeq]
            exact foldl_max_ge_mem (List.mem_map.mpr ⟨cq.atoms.get k, List.get_mem _ _, rfl⟩) 2
          exact hdSt_get k j (lt_of_lt_of_le (hatk.2.2.1 j).2 hA_le)
      have hdBot_eq : (dList.map Fin.val).map (fun k => vecGet P maxQ dStCode (k * W.N + i)) =
          dList.map (fun k => W.dSt k fi) := by
        rw [List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [dList, edgeDnAtoms_def, List.mem_filter, List.mem_finRange, true_and] at hk
        have hatk := W.hatom k; dsimp only at hatk
        rw [List.get_eq_getElem] at hatk hk
        cases hget : cq.atoms[k.1] with
        | top _ | bot _ | concept _ _ => simp [hget] at hk
        | role r t₁ t₂ =>
          rw [hget] at hk hatk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          simp only [hk.1.1, ↓reduceIte] at hatk
          have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ := by
            have hAeq : atomRoleNFAB T nfaTbl (cq.atoms.get k) = buildRoleNFAs T rank dir B r := by
              rw [atomRoleNFAB_eq hnfa k, List.get_eq_getElem, hget]; simp [hk.1.1]
            rw [← hAeq]
            exact foldl_max_ge_mem (List.mem_map.mpr ⟨cq.atoms.get k, List.get_mem _ _, rfl⟩) 2
          exact hdSt_get k fi (lt_of_lt_of_le (hatk.2.2.1 fi).2 hA_le)
      rw [huNFAs_eq, hdNFAs_eq, huDLs_eq, hdDLs_eq, huTop_eq, hdTop_eq, huBot_eq, hdBot_eq]
      exact hedgeIdx fi hi j hp


theorem evalCQB_iff_steinerWitness
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {s : State} {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.base.nominals ⊆ OList.toFinset)
    {a₀ : ℕ} (ha₀ : a₀ ∈ OList.toFinset)
    {cq : CQ} {env : List (ℕ × ℕ)}
    (hcqC : ∀ a ∈ cq.atoms, a.consts ⊆ OList.toFinset)
    (hcqV : ∀ v ∈ cq.freeVars, envLookup env v ∈ OList.toFinset)
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P)
    (hP_par : (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤ P)
    (hP_ms : (numMS (canonRootsB (satU OList.length
      (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
      (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P)) ^
      (8 * cq.atoms.length + 1) ≤ P)
    (hP_term : (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤ P)
    (hP_st : ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
      (fun acc A => max acc A.numStates) 2) ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤ P)
    (hP_chain : numMS (canonRootsB (satU OList.length
      (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
      (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
      (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P) *
      ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
        (2 * cq.atoms.length) ≤ P) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let st := satClosureB T' s OList P
    let roots := canonRootsB (satU OList.length T'.concepts.length P) st
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    evalCQB T T' nfaTbl s OList P (satInvTbl T') st roots reach cq env = true ↔
      Nonempty (SteinerWitness T rank dir B freshBase s OList.toFinset cq (envLookup env)) := by
  exact ⟨evalCQB_sound hwf hfreshT hnfa hnodup hsO hnomO ha₀ hPm hPn hP_chain,
    evalCQB_complete hwf hfreshT hnfa hnodup hsO hnomO ha₀ hcqC hcqV hPm hPn hP_par hP_ms
      hP_term hP_st hP_chain⟩

/-! ### Exact Soundness & Completeness of `evalUCQB` -/

theorem evalUCQB_iff_entailsUCQ
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
      (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.base.nominals ⊆ OList.toFinset)
    {a₀ : ℕ} (ha₀ : a₀ ∈ OList.toFinset)
    {uq : UCQ} {env : List (ℕ × ℕ)}
    (hfreshUQ : ∀ cq ∈ uq, ∀ a ∈ cq.atoms, match a with | .concept c _ => c < freshBase | _ => True)
    (huqC : ∀ cq ∈ uq, ∀ a ∈ cq.atoms, a.consts ⊆ OList.toFinset)
    (huqV : ∀ cq ∈ uq, ∀ v ∈ cq.freeVars, envLookup env v ∈ OList.toFinset)
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P)
    (hP_cq : ∀ cq ∈ uq,
      (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤ P ∧
      (numMS (canonRootsB (satU OList.length
        (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
        (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P)) ^
        (8 * cq.atoms.length + 1) ≤ P ∧
      (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤ P ∧
      ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
        (fun acc A => max acc A.numStates) 2) ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤ P ∧
      numMS (canonRootsB (satU OList.length
        (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
        (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P) *
        ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
          (2 * cq.atoms.length) ≤ P) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    evalUCQB T T' nfaTbl s OList P (satInvTbl T') st roots reach uq env = true ↔
      EntailsUCQ s T.toTBox (envLookup env) uq := by
  intro T' U st roots reach
  have hwf' := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  have hnomO' : T'.nominals ⊆ OList.toFinset := by rw [unfoldSROIQ_nominals]; exact hnomO
  have hiff := hornSROIQ_entailsUCQ_iff hwf hrankInv hdirInv hregSub hregCh hB hfreshT hfreshS
    hsO hnomO ha₀ hfreshUQ huqC huqV
  dsimp only at hiff
  rw [hiff]
  dsimp only [evalUCQB_def]
  simp only [Bool.or_eq_true, List.any_eq_true, UCQ.evalOW_def]
  rw [satClosureB_iff_bot hwf' hsO hnomO' hPm hPn]
  constructor
  · rintro (hbot | ⟨cq, hcq, hev⟩)
    · exact Or.inl hbot
    · right
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP_cq cq hcq
      refine ⟨cq, hcq, (cq_evalOW_sroiqRBoxClosure_iff_steinerWitness hwf rank dir B freshBase
        hsO a₀ ha₀ cq (envLookup env) (huqC cq hcq) (huqV cq hcq)).mpr ?_⟩
      exact (evalCQB_iff_steinerWitness hwf hfreshT hnfa hnodup hsO hnomO ha₀
        (huqC cq hcq) (huqV cq hcq) hPm hPn h1 h2 h3 h4 h5).mp hev
  · rintro (hbot | ⟨cq, hcq, hev⟩)
    · exact Or.inl hbot
    · right
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP_cq cq hcq
      refine ⟨cq, hcq, (evalCQB_iff_steinerWitness hwf hfreshT hnfa hnodup hsO hnomO ha₀
        (huqC cq hcq) (huqV cq hcq) hPm hPn h1 h2 h3 h4 h5).mpr ?_⟩
      exact (cq_evalOW_sroiqRBoxClosure_iff_steinerWitness hwf rank dir B freshBase
        hsO a₀ ha₀ cq (envLookup env) (huqC cq hcq) (huqV cq hcq)).mp hev

end Papers.arxiv_2203_09361
