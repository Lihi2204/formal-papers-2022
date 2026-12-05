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

public import Papers.arxiv_2203_09361.HornSROIQUpperWalk

/-!
# Simultaneous Compressed-Edge Reachability (`chainEdgeCheckB`)

Defines `chainEdgeCheckB` via `boolFixpoint` capped by `P`, and proves soundness and
completeness against `ChainReachPos`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Simultaneous Compressed-Edge Reachability (`chainEdgeCheckB`) -/

/-- Check whether `idx₂` is reachable in `≥ 1` simultaneous Markov steps from
`(idx₁, u₀, dTop)` (for some `u₀` with `DownLoop idx₁ u₀ uTop`) to `(idx₂, uBot, dEnd)`
(for some `dEnd` with `DownLoop idx₂ dEnd dBot`). State space is capped by `P`. -/
@[expose] def chainEdgeCheckB (T' : HornALCHOIQTBox) (kO P maxQ : ℕ) (invTbl : List ℕ)
    (st : List Bool) (roots : List ℕ)
    (uNFAs dNFAs : List RoleNFA) (uDLs dDLs : List (List Bool))
    (idx₁ idx₂ : ℕ) (uTop dTop uBot dBot : List ℕ) : Bool :=
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let uLen := uNFAs.length
  let dLen := dNFAs.length
  let uPow := powCapP P maxQ uLen
  let dPow := powCapP P maxQ dLen
  let V := min P (M * min P (uPow * dPow))
  let vecSpace := min P (uPow * dPow)
  let reach := boolFixpoint V fun cur =>
    (List.range V).map fun code =>
      let idx := code / vecSpace
      let rem := code % vecSpace
      let uVec := rem / dPow
      let dVec := rem % dPow
      let R := msRMask numR twoM twoN idx
      -- Base step: 1 `ChainStep1` from `(idx₁, u₀, dTop)` with `DownLoop idx₁ u₀ uTop`
      (mStepB T' kO P invTbl st roots idx₁ idx &&
        (List.range uLen).all (fun k =>
          let A := uNFAs.getD k ⟨2, []⟩
          let q := A.numStates
          let dl := uDLs.getD k []
          let u2 := vecGet P maxQ uVec k
          let ut := uTop.getD k 0
          decide (u2 < q) &&
          (List.range q).any fun u0 =>
            dl.getD ((idx₁ * q + u0) * q + ut) false &&
            (List.range q).any fun q' =>
              dl.getD ((idx * q + u2) * q + q') false && edgeUpB T' invTbl A R q' u0) &&
        (List.range dLen).all (fun k =>
          let A := dNFAs.getD k ⟨2, []⟩
          let q := A.numStates
          let dl := dDLs.getD k []
          let d1 := dTop.getD k 0
          let d2 := vecGet P maxQ dVec k
          decide (d1 < q) && decide (d2 < q) &&
          (List.range q).any fun p' =>
            dl.getD ((idx₁ * q + d1) * q + p') false && edgeDownB T' A R p' d2)) ||
      -- Inductive step: 1 `ChainStep1` from some reached `code'`
      (List.range V).any fun code' =>
        cur.getD code' false &&
        let idx' := code' / vecSpace
        let rem' := code' % vecSpace
        let uVec' := rem' / dPow
        let dVec' := rem' % dPow
        mStepB T' kO P invTbl st roots idx' idx &&
        (List.range uLen).all (fun k =>
          let A := uNFAs.getD k ⟨2, []⟩
          let q := A.numStates
          let dl := uDLs.getD k []
          let u1 := vecGet P maxQ uVec' k
          let u2 := vecGet P maxQ uVec k
          decide (u1 < q) && decide (u2 < q) &&
          (List.range q).any fun q' =>
            dl.getD ((idx * q + u2) * q + q') false && edgeUpB T' invTbl A R q' u1) &&
        (List.range dLen).all (fun k =>
          let A := dNFAs.getD k ⟨2, []⟩
          let q := A.numStates
          let dl := dDLs.getD k []
          let d1 := vecGet P maxQ dVec' k
          let d2 := vecGet P maxQ dVec k
          decide (d1 < q) && decide (d2 < q) &&
          (List.range q).any fun p' =>
            dl.getD ((idx' * q + d1) * q + p') false && edgeDownB T' A R p' d2)
  -- Final check: some reached `(idx₂, uBot, dEnd)` with `DownLoop idx₂ dEnd dBot`
  (List.range V).any fun code =>
    reach.getD code false &&
    let idx := code / vecSpace
    let rem := code % vecSpace
    let uVec := rem / dPow
    let dVec := rem % dPow
    (idx == idx₂) &&
    (List.range uLen).all (fun k => vecGet P maxQ uVec k == uBot.getD k 0) &&
    (List.range dLen).all (fun k =>
      let A := dNFAs.getD k ⟨2, []⟩
      let q := A.numStates
      let dl := dDLs.getD k []
      dl.getD ((idx₂ * q + vecGet P maxQ dVec k) * q + dBot.getD k 0) false)

theorem chainEdgeCheckB_sound {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P maxQ : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (hmaxQ_pos : 0 < maxQ)
    {uNFAs dNFAs : List RoleNFA}
    (hWFu : ∀ A ∈ uNFAs, A.WellFormed) (hWFd : ∀ A ∈ dNFAs, A.WellFormed)
    {idx₁ idx₂ : ℕ} {uTop dTop uBot dBot : List ℕ}
    (h1M : idx₁ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P))
    (h2M : idx₂ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P))
    (hdT : dTop.length = dNFAs.length) (huB : uBot.length = uNFAs.length)
    (huT_lt : ∀ k (hk : k < uNFAs.length), uTop.getD k 0 < (uNFAs.get ⟨k, hk⟩).numStates)
    (hdB_lt : ∀ k (hk : k < dNFAs.length), dBot.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates)
    (hP_chain : numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P) * maxQ ^ (uNFAs.length + dNFAs.length) ≤ P)
    (hchk : chainEdgeCheckB T' OList.length P maxQ (satInvTbl T') (satClosureB T' s OList P)
      (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))
      uNFAs dNFAs
      (uNFAs.map (downLoopB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
        (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))))
      (dNFAs.map (downLoopB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
        (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))))
      idx₁ idx₂ uTop dTop uBot dBot = true) :
    ∃ u₀ dEnd : List ℕ,
      u₀.length = uNFAs.length ∧ dEnd.length = dNFAs.length ∧
      ChainReachPos T' s OList.toFinset uNFAs dNFAs
        (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁, u₀, dTop)
        (decodeMS hwf hnodup hsO hnomO hPm hPn idx₂, uBot, dEnd) ∧
      (∀ k (hk : k < uNFAs.length),
        DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) (u₀.getD k 0) (uTop.getD k 0)) ∧
      (∀ k (hk : k < dNFAs.length),
        DownLoop T' s OList.toFinset (dNFAs.get ⟨k, hk⟩)
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx₂) (dEnd.getD k 0) (dBot.getD k 0)) := by
  classical
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let uLen := uNFAs.length; let dLen := dNFAs.length
  have hMpos : 0 < M := Nat.zero_lt_of_lt h1M
  have hpow_le : maxQ ^ (uLen + dLen) ≤ P :=
    le_trans (Nat.le_mul_of_pos_left _ hMpos) hP_chain
  have huPow_eq : powCapP P maxQ uLen = maxQ ^ uLen :=
    powCapP_eq hmaxQ_pos (le_trans (Nat.pow_le_pow_right hmaxQ_pos (Nat.le_add_right _ _)) hpow_le)
  have hdPow_eq : powCapP P maxQ dLen = maxQ ^ dLen :=
    powCapP_eq hmaxQ_pos (le_trans (Nat.pow_le_pow_right hmaxQ_pos (Nat.le_add_left _ _)) hpow_le)
  have hvs_eq : min P (powCapP P maxQ uLen * powCapP P maxQ dLen) = maxQ ^ (uLen + dLen) := by
    rw [huPow_eq, hdPow_eq, ← pow_add, min_eq_right hpow_le]
  have hV_eq : min P (M * min P (powCapP P maxQ uLen * powCapP P maxQ dLen)) =
      M * maxQ ^ (uLen + dLen) := by
    rw [hvs_eq, min_eq_right hP_chain]
  have hvs_pos : 0 < maxQ ^ (uLen + dLen) := Nat.pow_pos hmaxQ_pos
  have hdPow_pos : 0 < maxQ ^ dLen := Nat.pow_pos hmaxQ_pos
  let uDLs := uNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots)
  let dDLs := dNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots)
  let V := min P (M * min P (powCapP P maxQ uLen * powCapP P maxQ dLen))
  let vecSpace := min P (powCapP P maxQ uLen * powCapP P maxQ dLen)
  let dPow := powCapP P maxQ dLen
  have hsound_reach : ∀ code < V,
      (boolFixpoint V fun cur =>
        (List.range V).map fun code =>
          let idx := code / vecSpace
          let rem := code % vecSpace
          let uVec := rem / dPow
          let dVec := rem % dPow
          let R := msRMask numR twoM twoN idx
          (mStepB T' OList.length P (satInvTbl T') st roots idx₁ idx &&
            (List.range uLen).all (fun k =>
              let A := uNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := uDLs.getD k []
              let u2 := vecGet P maxQ uVec k; let ut := uTop.getD k 0
              decide (u2 < q) &&
              (List.range q).any fun u0 =>
                dl.getD ((idx₁ * q + u0) * q + ut) false &&
                (List.range q).any fun q' =>
                  dl.getD ((idx * q + u2) * q + q') false &&
                  edgeUpB T' (satInvTbl T') A R q' u0) &&
            (List.range dLen).all (fun k =>
              let A := dNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := dDLs.getD k []
              let d1 := dTop.getD k 0; let d2 := vecGet P maxQ dVec k
              decide (d1 < q) && decide (d2 < q) &&
              (List.range q).any fun p' =>
                dl.getD ((idx₁ * q + d1) * q + p') false && edgeDownB T' A R p' d2)) ||
          (List.range V).any fun code' =>
            cur.getD code' false &&
            let idx' := code' / vecSpace; let rem' := code' % vecSpace
            let uVec' := rem' / dPow; let dVec' := rem' % dPow
            mStepB T' OList.length P (satInvTbl T') st roots idx' idx &&
            (List.range uLen).all (fun k =>
              let A := uNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := uDLs.getD k []
              let u1 := vecGet P maxQ uVec' k; let u2 := vecGet P maxQ uVec k
              decide (u1 < q) && decide (u2 < q) &&
              (List.range q).any fun q' =>
                dl.getD ((idx * q + u2) * q + q') false &&
                edgeUpB T' (satInvTbl T') A R q' u1) &&
            (List.range dLen).all (fun k =>
              let A := dNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := dDLs.getD k []
              let d1 := vecGet P maxQ dVec' k; let d2 := vecGet P maxQ dVec k
              decide (d1 < q) && decide (d2 < q) &&
              (List.range q).any fun p' =>
                dl.getD ((idx' * q + d1) * q + p') false && edgeDownB T' A R p' d2)).getD
          code false = true →
      ∃ u₀ : List ℕ, u₀.length = uLen ∧
        ChainReachPos T' s OList.toFinset uNFAs dNFAs
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁, u₀, dTop)
          (decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace),
            vecDecode P maxQ uLen ((code % vecSpace) / dPow),
            vecDecode P maxQ dLen ((code % vecSpace) % dPow)) ∧
        (∀ k (hk : k < uLen),
          DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
            (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) (u₀.getD k 0) (uTop.getD k 0)) := by
    refine boolFixpoint_sound (P := fun code =>
      ∃ u₀ : List ℕ, u₀.length = uLen ∧
        ChainReachPos T' s OList.toFinset uNFAs dNFAs
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁, u₀, dTop)
          (decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace),
            vecDecode P maxQ uLen ((code % vecSpace) / dPow),
            vecDecode P maxQ dLen ((code % vecSpace) % dPow)) ∧
        (∀ k (hk : k < uLen),
          DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
            (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) (u₀.getD k 0) (uTop.getD k 0))) ?_
    intro cur _hlen hcur code hcode hstep
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcode, Option.map_some,
      Option.getD_some] at hstep
    have hidx_lt : code / vecSpace < M := by
      have : code < M * vecSpace := by
        dsimp only [vecSpace]; rw [hvs_eq]; dsimp only [V] at hcode; rwa [hV_eq] at hcode
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, List.any_eq_true] at hstep
    have hmkStep : ∀ {idx' : ℕ} (hidx' : idx' < M) (u1 d1 : List ℕ)
        (hu1 : u1.length = uLen) (hd1 : d1.length = dLen),
        mStepB T' OList.length P (satInvTbl T') st roots idx' (code / vecSpace) = true →
        (∀ k (hk : k < uLen),
          u1.getD k 0 < (uNFAs.get ⟨k, hk⟩).numStates ∧
          vecGet P maxQ ((code % vecSpace) / dPow) k < (uNFAs.get ⟨k, hk⟩).numStates ∧
          ∃ q' < (uNFAs.get ⟨k, hk⟩).numStates,
            DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
              (decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace))
              (vecGet P maxQ ((code % vecSpace) / dPow) k) q' ∧
            EdgeUp T' (uNFAs.get ⟨k, hk⟩)
              (maskToFinset T'.roles.length (msRMask numR twoM twoN (code / vecSpace)))
              q' (u1.getD k 0)) →
        (∀ k (hk : k < dLen),
          d1.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates ∧
          vecGet P maxQ ((code % vecSpace) % dPow) k < (dNFAs.get ⟨k, hk⟩).numStates ∧
          ∃ p' < (dNFAs.get ⟨k, hk⟩).numStates,
            DownLoop T' s OList.toFinset (dNFAs.get ⟨k, hk⟩)
              (decodeMS hwf hnodup hsO hnomO hPm hPn idx') (d1.getD k 0) p' ∧
            EdgeDown T' (dNFAs.get ⟨k, hk⟩)
              (maskToFinset T'.roles.length (msRMask numR twoM twoN (code / vecSpace)))
              p' (vecGet P maxQ ((code % vecSpace) % dPow) k)) →
        ChainStep1 T' s OList.toFinset uNFAs dNFAs
          (decodeMS hwf hnodup hsO hnomO hPm hPn idx', u1, d1)
          (decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace),
            vecDecode P maxQ uLen ((code % vecSpace) / dPow),
            vecDecode P maxQ dLen ((code % vecSpace) % dPow)) := by
      intro idx' hidx' u1 d1 hu1 hd1 hmst hup hdn
      have hmstep := mStepB_sound hwf hnodup hsO hnomO hPm hPn hidx' hidx_lt hmst
      have hge : ¬ (code / vecSpace < numR) := mStepB_target_ge hmst
      have hdec2 : decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace) =
          .anon (decodeMS hwf hnodup hsO hnomO hPm hPn idx').node
            (maskToFinset T'.roles.length (msRMask numR twoM twoN (code / vecSpace)))
            (maskToFinset T'.concepts.length (msYMask numR twoM (code / vecSpace))) := by
        obtain ⟨_, htmp⟩ : ∃ p, decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace) =
            .anon p (maskToFinset T'.roles.length (msRMask numR twoM twoN (code / vecSpace)))
              (maskToFinset T'.concepts.length (msYMask numR twoM (code / vecSpace))) :=
          ⟨_, by dsimp only [decodeMS_def]; dsimp only [numR, roots, U, st] at hge
                 simp only [hge, ↓reduceDIte]; rfl⟩
        rw [htmp] at hmstep
        cases h1 : decodeMS hwf hnodup hsO hnomO hPm hPn idx' with
        | root q => rw [h1] at hmstep; rw [htmp, hmstep.1]; rfl
        | anon p R Y => rw [h1] at hmstep; rw [htmp, hmstep.1]; rfl
      refine ⟨maskToFinset T'.roles.length (msRMask numR twoM twoN (code / vecSpace)),
        maskToFinset T'.concepts.length (msYMask numR twoM (code / vecSpace)),
        hdec2, hmstep, hu1, vecDecode_length _ _ _ _, hd1, vecDecode_length _ _ _ _,
        fun k hk => ?_, fun k hk => ?_⟩
      · rw [vecDecode_getD hk]; exact hup k hk
      · rw [vecDecode_getD hk]; exact hdn k hk
    rcases hstep with ⟨⟨hmst, hallU⟩, hallD⟩ | ⟨code', hcode', hcur', ⟨hmst, hallU⟩, hallD⟩
    · have hexU : ∀ k : Fin uLen, ∃ u0 < (uNFAs.get k).numStates,
          DownLoop T' s OList.toFinset (uNFAs.get k)
            (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) u0 (uTop.getD k.1 0) ∧
          vecGet P maxQ ((code % vecSpace) / dPow) k.1 < (uNFAs.get k).numStates ∧
          ∃ q' < (uNFAs.get k).numStates,
            DownLoop T' s OList.toFinset (uNFAs.get k)
              (decodeMS hwf hnodup hsO hnomO hPm hPn (code / vecSpace))
              (vecGet P maxQ ((code % vecSpace) / dPow) k.1) q' ∧
            EdgeUp T' (uNFAs.get k)
              (maskToFinset T'.roles.length (msRMask numR twoM twoN (code / vecSpace))) q' u0 := by
        intro k
        have hk := hallU k.1 k.2
        have hA : uNFAs.getD k.1 ⟨2, []⟩ = uNFAs.get k := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]; rfl
        have hdl_k : uDLs.getD k.1 [] =
            downLoopB T' OList.length P (satInvTbl T') st roots (uNFAs.get k) := by
          simp [uDLs, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem k.2]
        rw [hA, hdl_k] at hk
        obtain ⟨hu2, u0, hu0, hdl0, q', hq', hdl2, hup⟩ := hk
        have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn (hWFu _ (List.get_mem uNFAs k))
        exact ⟨u0, hu0, (hdl_i idx₁ h1M u0 hu0 (uTop.getD k.1 0) (huT_lt k.1 k.2)).mp hdl0,
          hu2, q', hq', (hdl_i _ hidx_lt _ hu2 q' hq').mp hdl2, (edgeUpB_iff _ _ _ _ _).mp hup⟩
      let u₀ : List ℕ := (List.finRange uLen).map fun k => Classical.choose (hexU k)
      have hu₀_len : u₀.length = uLen := by simp [u₀]
      have hu₀_get : ∀ k (hk : k < uLen), u₀.getD k 0 = Classical.choose (hexU ⟨k, hk⟩) := by
        intro k hk
        simp [u₀, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show k < (List.finRange uLen).length by simp [hk])]
      refine ⟨u₀, hu₀_len, ChainReachPos.single (hmkStep h1M u₀ dTop hu₀_len hdT hmst ?_ ?_), ?_⟩
      · intro k hk; rw [hu₀_get k hk]
        have hs := Classical.choose_spec (hexU ⟨k, hk⟩)
        exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
      · intro k hk
        have hkd := hallD k hk
        have hA : dNFAs.getD k ⟨2, []⟩ = dNFAs.get ⟨k, hk⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
        have hdl_k : dDLs.getD k [] =
            downLoopB T' OList.length P (satInvTbl T') st roots (dNFAs.get ⟨k, hk⟩) := by
          simp [dDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rw [hA, hdl_k] at hkd
        obtain ⟨⟨hd1, hd2⟩, p', hp', hdl1, hdn⟩ := hkd
        have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
          (hWFd _ (List.get_mem dNFAs ⟨k, hk⟩))
        exact ⟨hd1, hd2, p', hp', (hdl_i idx₁ h1M _ hd1 p' hp').mp hdl1,
          (edgeDownB_iff _ _ _ _ _).mp hdn⟩
      · intro k hk; rw [hu₀_get k hk]; exact (Classical.choose_spec (hexU ⟨k, hk⟩)).2.1
    · obtain ⟨u₀, hu₀_len, hcr', hu₀_dl⟩ := hcur code' hcode' hcur'
      have hidx'_lt : code' / vecSpace < M := by
        have : code' < M * vecSpace := by
          dsimp only [vecSpace]; rw [hvs_eq]; dsimp only [V] at hcode'; rwa [hV_eq] at hcode'
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hstep1 := hmkStep hidx'_lt
        (vecDecode P maxQ uLen ((code' % vecSpace) / dPow))
        (vecDecode P maxQ dLen ((code' % vecSpace) % dPow))
        (vecDecode_length _ _ _ _) (vecDecode_length _ _ _ _) hmst
        (fun k hk => by
          rw [vecDecode_getD hk]
          have hku := hallU k hk
          have hA : uNFAs.getD k ⟨2, []⟩ = uNFAs.get ⟨k, hk⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
          have hdl_k : uDLs.getD k [] =
              downLoopB T' OList.length P (satInvTbl T') st roots (uNFAs.get ⟨k, hk⟩) := by
            simp [uDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
          rw [hA, hdl_k] at hku
          obtain ⟨⟨hu1, hu2⟩, q', hq', hdl2, hup⟩ := hku
          have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
            (hWFu _ (List.get_mem uNFAs ⟨k, hk⟩))
          exact ⟨hu1, hu2, q', hq', (hdl_i _ hidx_lt _ hu2 q' hq').mp hdl2,
            (edgeUpB_iff _ _ _ _ _).mp hup⟩)
        (fun k hk => by
          rw [vecDecode_getD hk]
          have hkd := hallD k hk
          have hA : dNFAs.getD k ⟨2, []⟩ = dNFAs.get ⟨k, hk⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
          have hdl_k : dDLs.getD k [] =
              downLoopB T' OList.length P (satInvTbl T') st roots (dNFAs.get ⟨k, hk⟩) := by
            simp [dDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
          rw [hA, hdl_k] at hkd
          obtain ⟨⟨hd1, hd2⟩, p', hp', hdl1, hdn⟩ := hkd
          have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
            (hWFd _ (List.get_mem dNFAs ⟨k, hk⟩))
          exact ⟨hd1, hd2, p', hp', (hdl_i _ hidx'_lt _ hd1 p' hp').mp hdl1,
            (edgeDownB_iff _ _ _ _ _).mp hdn⟩)
      have hsnoc : ∀ {v₁ v₂ v₃},
          ChainReachPos T' s OList.toFinset uNFAs dNFAs v₁ v₂ →
          ChainStep1 T' s OList.toFinset uNFAs dNFAs v₂ v₃ →
          ChainReachPos T' s OList.toFinset uNFAs dNFAs v₁ v₃ := by
        intro v₁ v₂ v₃ h1 h2
        induction h1 with
        | single hs => exact ChainReachPos.cons hs (ChainReachPos.single h2)
        | cons hs _ ih => exact ChainReachPos.cons hs (ih h2)
      exact ⟨u₀, hu₀_len, hsnoc hcr' hstep1, hu₀_dl⟩
  unfold chainEdgeCheckB at hchk
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hchk
  obtain ⟨code, hcode, hrch, ⟨hidx_eq, hallU⟩, hallD⟩ := hchk
  obtain ⟨u₀, hu₀_len, hcr, hu₀_dl⟩ := hsound_reach code hcode hrch
  rw [hidx_eq] at hcr
  have huBot_eq : vecDecode P maxQ uLen ((code % vecSpace) / dPow) = uBot := by
    apply List.ext_getElem (by rw [vecDecode_length, huB])
    intro k hk1 hk2
    have h1 := hallU k (by rwa [vecDecode_length] at hk1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at h1
    simp only [vecDecode_def, List.getElem_map, List.getElem_range]
    exact h1
  rw [huBot_eq] at hcr
  refine ⟨u₀, vecDecode P maxQ dLen ((code % vecSpace) % dPow), hu₀_len,
    vecDecode_length _ _ _ _, hcr, hu₀_dl, fun k hk => ?_⟩
  rw [vecDecode_getD hk]
  have hkd := hallD k hk
  have hA : dNFAs.getD k ⟨2, []⟩ = dNFAs.get ⟨k, hk⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
  have hdl_k : dDLs.getD k [] =
      downLoopB T' OList.length P (satInvTbl T') st roots (dNFAs.get ⟨k, hk⟩) := by
    simp [dDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rw [hA, hdl_k] at hkd
  have hd_lt : vecGet P maxQ ((code % vecSpace) % dPow) k < (dNFAs.get ⟨k, hk⟩).numStates := by
    have hcr_d : ∀ v₁ v₂, ChainReachPos T' s OList.toFinset uNFAs dNFAs v₁ v₂ →
        v₂.2.2.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates := by
      intro _ _ h; induction h with
      | single hs => obtain ⟨_, _, _, _, _, _, _, _, _, hdn⟩ := hs; exact (hdn k hk).2.1
      | cons _ _ ih => exact ih
    have := hcr_d _ _ hcr
    rwa [vecDecode_getD hk] at this
  exact (downLoopB_iff hwf hnodup hsO hnomO hPm hPn (hWFd _ (List.get_mem _ _))
    idx₂ h2M _ hd_lt _ (hdB_lt k hk)).mp hkd

theorem chainEdgeCheckB_complete {T' : HornALCHOIQTBox} (hwf : T'.WellFormed)
    {s : State} {OList : List ℕ} {P maxQ : ℕ} (hnodup : OList.Nodup)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T'.nominals ⊆ OList.toFinset)
    (hPm : 2 ^ T'.concepts.length ≤ P) (hPn : 2 ^ T'.roles.length ≤ P)
    (hmaxQ_pos : 0 < maxQ)
    {uNFAs dNFAs : List RoleNFA}
    (hWFu : ∀ A ∈ uNFAs, A.WellFormed) (hWFd : ∀ A ∈ dNFAs, A.WellFormed)
    (hQu : ∀ A ∈ uNFAs, A.numStates ≤ maxQ) (hQd : ∀ A ∈ dNFAs, A.numStates ≤ maxQ)
    {idx₁ : ℕ} {m₂ : MState T' s OList.toFinset}
    {u₀ uTop dTop uBot dEnd dBot : List ℕ}
    (h1M : idx₁ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P))
    (hdEnd_len : dEnd.length = dNFAs.length) (huB : uBot.length = uNFAs.length)
    (huT_lt : ∀ k (hk : k < uNFAs.length), uTop.getD k 0 < (uNFAs.get ⟨k, hk⟩).numStates)
    (hdB_lt : ∀ k (hk : k < dNFAs.length), dBot.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates)
    (hP_chain : numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P) * maxQ ^ (uNFAs.length + dNFAs.length) ≤ P)
    (hcr : ChainReachPos T' s OList.toFinset uNFAs dNFAs
      (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁, u₀, dTop) (m₂, uBot, dEnd))
    (huDL : ∀ k (hk : k < uNFAs.length),
      DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
        (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) (u₀.getD k 0) (uTop.getD k 0))
    (hdDL : ∀ k (hk : k < dNFAs.length),
      DownLoop T' s OList.toFinset (dNFAs.get ⟨k, hk⟩)
        m₂ (dEnd.getD k 0) (dBot.getD k 0)) :
    ∃ idx₂ < numMS (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' s OList P)).length (satTwoM T'.concepts.length P)
      (satTwoN T'.roles.length P),
      decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ = m₂ ∧
      chainEdgeCheckB T' OList.length P maxQ (satInvTbl T') (satClosureB T' s OList P)
        (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))
        uNFAs dNFAs
        (uNFAs.map (downLoopB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
          (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))))
        (dNFAs.map (downLoopB T' OList.length P (satInvTbl T') (satClosureB T' s OList P)
          (canonRootsB (satU OList.length T'.concepts.length P) (satClosureB T' s OList P))))
        idx₁ idx₂ uTop dTop uBot dBot = true := by
  let U := satU OList.length T'.concepts.length P
  let st := satClosureB T' s OList P
  let roots := canonRootsB U st
  let numR := roots.length
  let twoM := satTwoM T'.concepts.length P
  let twoN := satTwoN T'.roles.length P
  let M := numMS numR twoM twoN
  let uLen := uNFAs.length; let dLen := dNFAs.length
  have hMpos : 0 < M := Nat.zero_lt_of_lt h1M
  have hpow_le : maxQ ^ (uLen + dLen) ≤ P :=
    le_trans (Nat.le_mul_of_pos_left _ hMpos) hP_chain
  have huPow_le : maxQ ^ uLen ≤ P :=
    le_trans (Nat.pow_le_pow_right hmaxQ_pos (Nat.le_add_right _ _)) hpow_le
  have hdPow_le : maxQ ^ dLen ≤ P :=
    le_trans (Nat.pow_le_pow_right hmaxQ_pos (Nat.le_add_left _ _)) hpow_le
  have huPow_eq : powCapP P maxQ uLen = maxQ ^ uLen := powCapP_eq hmaxQ_pos huPow_le
  have hdPow_eq : powCapP P maxQ dLen = maxQ ^ dLen := powCapP_eq hmaxQ_pos hdPow_le
  have hvs_eq : min P (powCapP P maxQ uLen * powCapP P maxQ dLen) = maxQ ^ (uLen + dLen) := by
    rw [huPow_eq, hdPow_eq, ← pow_add, min_eq_right hpow_le]
  have hV_eq : min P (M * min P (powCapP P maxQ uLen * powCapP P maxQ dLen)) =
      M * maxQ ^ (uLen + dLen) := by
    rw [hvs_eq, min_eq_right hP_chain]
  let uDLs := uNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots)
  let dDLs := dNFAs.map (downLoopB T' OList.length P (satInvTbl T') st roots)
  let V := min P (M * min P (powCapP P maxQ uLen * powCapP P maxQ dLen))
  let vecSpace := min P (powCapP P maxQ uLen * powCapP P maxQ dLen)
  let dPow := powCapP P maxQ dLen
  let stepFn : List Bool → List Bool := fun cur =>
    (List.range V).map fun code =>
      let idx := code / vecSpace; let rem := code % vecSpace
      let uVec := rem / dPow; let dVec := rem % dPow
      let R := msRMask numR twoM twoN idx
      (mStepB T' OList.length P (satInvTbl T') st roots idx₁ idx &&
        (List.range uLen).all (fun k =>
          let A := uNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := uDLs.getD k []
          let u2 := vecGet P maxQ uVec k; let ut := uTop.getD k 0
          decide (u2 < q) &&
          (List.range q).any fun u0 =>
            dl.getD ((idx₁ * q + u0) * q + ut) false &&
            (List.range q).any fun q' =>
              dl.getD ((idx * q + u2) * q + q') false &&
              edgeUpB T' (satInvTbl T') A R q' u0) &&
        (List.range dLen).all (fun k =>
          let A := dNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := dDLs.getD k []
          let d1 := dTop.getD k 0; let d2 := vecGet P maxQ dVec k
          decide (d1 < q) && decide (d2 < q) &&
          (List.range q).any fun p' =>
            dl.getD ((idx₁ * q + d1) * q + p') false && edgeDownB T' A R p' d2)) ||
      (List.range V).any fun code' =>
        cur.getD code' false &&
        let idx' := code' / vecSpace; let rem' := code' % vecSpace
        let uVec' := rem' / dPow; let dVec' := rem' % dPow
        mStepB T' OList.length P (satInvTbl T') st roots idx' idx &&
        (List.range uLen).all (fun k =>
          let A := uNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := uDLs.getD k []
          let u1 := vecGet P maxQ uVec' k; let u2 := vecGet P maxQ uVec k
          decide (u1 < q) && decide (u2 < q) &&
          (List.range q).any fun q' =>
            dl.getD ((idx * q + u2) * q + q') false &&
            edgeUpB T' (satInvTbl T') A R q' u1) &&
        (List.range dLen).all (fun k =>
          let A := dNFAs.getD k ⟨2, []⟩; let q := A.numStates; let dl := dDLs.getD k []
          let d1 := vecGet P maxQ dVec' k; let d2 := vecGet P maxQ dVec k
          decide (d1 < q) && decide (d2 < q) &&
          (List.range q).any fun p' =>
            dl.getD ((idx' * q + d1) * q + p') false && edgeDownB T' A R p' d2)
  let reach := boolFixpoint V stepFn
  have hmkCode : ∀ (idx : ℕ) (u d : List ℕ),
      idx < M → u.length = uLen → d.length = dLen →
      (∀ k (hk : k < uLen), u.getD k 0 < maxQ) → (∀ k (hk : k < dLen), d.getD k 0 < maxQ) →
      let code := idx * vecSpace + (vecEncode maxQ u * dPow + vecEncode maxQ d)
      code < V ∧ code / vecSpace = idx ∧ (code % vecSpace) / dPow = vecEncode maxQ u ∧
        (code % vecSpace) % dPow = vecEncode maxQ d ∧
        (∀ k (hk : k < uLen), vecGet P maxQ (vecEncode maxQ u) k = u.getD k 0) ∧
        (∀ k (hk : k < dLen), vecGet P maxQ (vecEncode maxQ d) k = d.getD k 0) := by
    intro idx u d hidx huL hdL huBnd hdBnd
    have huAll : ∀ x ∈ u, x < maxQ := by
      intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have h1 := huBnd k (huL ▸ hk)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
    have hdAll : ∀ x ∈ d, x < maxQ := by
      intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have h1 := hdBnd k (hdL ▸ hk)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
    have huEnc_lt : vecEncode maxQ u < maxQ ^ uLen := huL ▸ vecEncode_lt hmaxQ_pos huAll
    have hdEnc_lt : vecEncode maxQ d < maxQ ^ dLen := hdL ▸ vecEncode_lt hmaxQ_pos hdAll
    have hrem_lt : vecEncode maxQ u * dPow + vecEncode maxQ d < vecSpace := by
      dsimp only [vecSpace, dPow]; rw [hvs_eq, pow_add, hdPow_eq]
      have h1 : (vecEncode maxQ u + 1) * maxQ ^ dLen ≤ maxQ ^ uLen * maxQ ^ dLen :=
        Nat.mul_le_mul_right _ huEnc_lt
      rw [Nat.add_mul, one_mul] at h1; omega
    have hcode_lt : idx * vecSpace + (vecEncode maxQ u * dPow + vecEncode maxQ d) < V := by
      have h1 : (idx + 1) * vecSpace ≤ M * vecSpace := Nat.mul_le_mul_right _ hidx
      rw [Nat.add_mul, one_mul] at h1
      have hV' : V = M * vecSpace := by dsimp only [V, vecSpace]; rw [hV_eq, hvs_eq]
      omega
    have hvs_pos : 0 < vecSpace := by
      dsimp only [vecSpace]; rw [hvs_eq]; exact Nat.pow_pos hmaxQ_pos
    have hdP_pos : 0 < dPow := by dsimp only [dPow]; rw [hdPow_eq]; exact Nat.pow_pos hmaxQ_pos
    have hdEnc_lt' : vecEncode maxQ d < dPow := by dsimp only [dPow]; rwa [hdPow_eq]
    refine ⟨hcode_lt,
      by rw [Nat.mul_comm idx vecSpace, Nat.mul_add_div hvs_pos, Nat.div_eq_of_lt hrem_lt,
          add_zero],
      by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt,
          Nat.mul_comm (vecEncode maxQ u) dPow, Nat.mul_add_div hdP_pos,
          Nat.div_eq_of_lt hdEnc_lt', add_zero],
      by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdEnc_lt'],
      fun k hk => vecGet_vecEncode hmaxQ_pos huAll (huL ▸ huPow_le) (huL ▸ hk),
      fun k hk => vecGet_vecEncode hmaxQ_pos hdAll (hdL ▸ hdPow_le) (hdL ▸ hk)⟩
  have hstepReach : ∀ {v₁ v₂}, ChainStep1 T' s OList.toFinset uNFAs dNFAs v₁ v₂ →
      ∀ idx' < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx' = v₁.1 →
      ((idx' = idx₁ ∧ v₁.2.2 = dTop ∧
          ∀ k (hk : k < uLen), DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
            (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) (v₁.2.1.getD k 0) (uTop.getD k 0)) ∨
        reach.getD (idx' * vecSpace + (vecEncode maxQ v₁.2.1 * dPow + vecEncode maxQ v₁.2.2))
          false = true) →
      ∃ idx₂ < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ = v₂.1 ∧
        reach.getD (idx₂ * vecSpace + (vecEncode maxQ v₂.2.1 * dPow + vecEncode maxQ v₂.2.2))
          false = true := by
    intro v₁ v₂ hst idx' hidx' hdec' hsrc
    obtain ⟨R, Y, hv2eq, hmstep, hu1L, hu2L, hd1L, hd2L, hup, hdn⟩ := hst
    rw [← hdec'] at hmstep
    obtain ⟨idx₂, h2M, hdec2, hmst⟩ := mStepB_complete hwf hnodup hsO hnomO hPm hPn hidx' hmstep
    have h2ge : ¬ (idx₂ < numR) := mStepB_target_ge hmst
    have hR_eq : maskToFinset T'.roles.length (msRMask numR twoM twoN idx₂) = R := by
      have htmp := hdec2; rw [hv2eq] at htmp
      dsimp only [decodeMS_def] at htmp
      dsimp only [numR, roots, U, st] at h2ge
      simp only [h2ge, ↓reduceDIte, MState.anon.injEq] at htmp
      exact htmp.2.1
    have hu1B : ∀ k (hk : k < uLen), v₁.2.1.getD k 0 < maxQ :=
      fun k hk => lt_of_lt_of_le (hup k hk).1 (hQu _ (List.get_mem _ _))
    have hu2B : ∀ k (hk : k < uLen), v₂.2.1.getD k 0 < maxQ :=
      fun k hk => lt_of_lt_of_le (hup k hk).2.1 (hQu _ (List.get_mem _ _))
    have hd1B : ∀ k (hk : k < dLen), v₁.2.2.getD k 0 < maxQ :=
      fun k hk => lt_of_lt_of_le (hdn k hk).1 (hQd _ (List.get_mem _ _))
    have hd2B : ∀ k (hk : k < dLen), v₂.2.2.getD k 0 < maxQ :=
      fun k hk => lt_of_lt_of_le (hdn k hk).2.1 (hQd _ (List.get_mem _ _))
    have hc2 := hmkCode idx₂ v₂.2.1 v₂.2.2 h2M hu2L hd2L hu2B hd2B
    refine ⟨idx₂, h2M, hdec2, boolFixpoint_closed hc2.1 ?_⟩
    dsimp only [stepFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc2.1, Option.map_some,
      Option.getD_some, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, List.any_eq_true]
    rcases hsrc with ⟨rfl, hdTop_eq, hu0_dl⟩ | hrch'
    · left
      refine ⟨⟨hmst, fun k hk => ?_⟩, fun k hk => ?_⟩
      · have hA : uNFAs.getD k ⟨2, []⟩ = uNFAs.get ⟨k, hk⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
        have hdl_k : uDLs.getD k [] =
            downLoopB T' OList.length P (satInvTbl T') st roots (uNFAs.get ⟨k, hk⟩) := by
          simp [uDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rw [hA, hdl_k, hc2.2.2.2.2.1 k hk]
        obtain ⟨hu1k, hu2k, q', hq', hdl2, hupk⟩ := hup k hk
        have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
          (hWFu _ (List.get_mem uNFAs ⟨k, hk⟩))
        exact ⟨hu2k, v₁.2.1.getD k 0, hu1k,
          (hdl_i idx' hidx' _ hu1k _ (huT_lt k hk)).mpr (hu0_dl k hk),
          q', hq', (hdl_i idx₂ h2M _ hu2k q' hq').mpr (hdec2.symm ▸ hdl2),
          (edgeUpB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hupk)⟩
      · have hA : dNFAs.getD k ⟨2, []⟩ = dNFAs.get ⟨k, hk⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
        have hdl_k : dDLs.getD k [] =
            downLoopB T' OList.length P (satInvTbl T') st roots (dNFAs.get ⟨k, hk⟩) := by
          simp [dDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rw [hA, hdl_k, hc2.2.2.2.2.2 k hk, ← hdTop_eq]
        obtain ⟨hd1k, hd2k, p', hp', hdl1, hdnk⟩ := hdn k hk
        have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
          (hWFd _ (List.get_mem dNFAs ⟨k, hk⟩))
        exact ⟨⟨hd1k, hd2k⟩, p', hp',
          (hdl_i idx' hidx' _ hd1k p' hp').mpr (hdec'.symm ▸ hdl1),
          (edgeDownB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hdnk)⟩
    · right
      have hc1 := hmkCode idx' v₁.2.1 v₁.2.2 hidx' hu1L hd1L hu1B hd1B
      refine ⟨_, hc1.1, hrch', ?_⟩
      rw [hc1.2.1, hc1.2.2.1, hc1.2.2.2.1]
      refine ⟨⟨hmst, fun k hk => ?_⟩, fun k hk => ?_⟩
      · have hA : uNFAs.getD k ⟨2, []⟩ = uNFAs.get ⟨k, hk⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
        have hdl_k : uDLs.getD k [] =
            downLoopB T' OList.length P (satInvTbl T') st roots (uNFAs.get ⟨k, hk⟩) := by
          simp [uDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rw [hA, hdl_k, hc1.2.2.2.2.1 k hk, hc2.2.2.2.2.1 k hk]
        obtain ⟨hu1k, hu2k, q', hq', hdl2, hupk⟩ := hup k hk
        have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
          (hWFu _ (List.get_mem uNFAs ⟨k, hk⟩))
        exact ⟨⟨hu1k, hu2k⟩, q', hq',
          (hdl_i idx₂ h2M _ hu2k q' hq').mpr (hdec2.symm ▸ hdl2),
          (edgeUpB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hupk)⟩
      · have hA : dNFAs.getD k ⟨2, []⟩ = dNFAs.get ⟨k, hk⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
        have hdl_k : dDLs.getD k [] =
            downLoopB T' OList.length P (satInvTbl T') st roots (dNFAs.get ⟨k, hk⟩) := by
          simp [dDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rw [hA, hdl_k, hc1.2.2.2.2.2 k hk, hc2.2.2.2.2.2 k hk]
        obtain ⟨hd1k, hd2k, p', hp', hdl1, hdnk⟩ := hdn k hk
        have hdl_i := downLoopB_iff hwf hnodup hsO hnomO hPm hPn
          (hWFd _ (List.get_mem dNFAs ⟨k, hk⟩))
        exact ⟨⟨hd1k, hd2k⟩, p', hp',
          (hdl_i idx' hidx' _ hd1k p' hp').mpr (hdec'.symm ▸ hdl1),
          (edgeDownB_iff _ _ _ _ _).mpr (hR_eq.symm ▸ hdnk)⟩
  have hgen : ∀ v₁ v₂, ChainReachPos T' s OList.toFinset uNFAs dNFAs v₁ v₂ →
      ∀ idx' < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx' = v₁.1 →
      ((idx' = idx₁ ∧ v₁.2.2 = dTop ∧
          ∀ k (hk : k < uLen), DownLoop T' s OList.toFinset (uNFAs.get ⟨k, hk⟩)
            (decodeMS hwf hnodup hsO hnomO hPm hPn idx₁) (v₁.2.1.getD k 0) (uTop.getD k 0)) ∨
        reach.getD (idx' * vecSpace + (vecEncode maxQ v₁.2.1 * dPow + vecEncode maxQ v₁.2.2))
          false = true) →
      ∃ idx₂ < M, decodeMS hwf hnodup hsO hnomO hPm hPn idx₂ = v₂.1 ∧
        reach.getD (idx₂ * vecSpace + (vecEncode maxQ v₂.2.1 * dPow + vecEncode maxQ v₂.2.2))
          false = true := by
    intro v₁ v₂ h
    induction h with
    | single hst => exact hstepReach hst
    | cons hst _ ih =>
      intro idx' hidx' hdec' hsrc
      obtain ⟨idx_m, hmM, hdecm, hrchm⟩ := hstepReach hst idx' hidx' hdec' hsrc
      exact ih idx_m hmM hdecm (Or.inr hrchm)
  obtain ⟨idx₂, h2M, hdec2, hrch2⟩ := hgen _ _ hcr idx₁ h1M rfl (Or.inl ⟨rfl, rfl, huDL⟩)
  have huBotB : ∀ k (hk : k < uLen), uBot.getD k 0 < maxQ := by
    have hcr_u : ∀ v₁ v₂, ChainReachPos T' s OList.toFinset uNFAs dNFAs v₁ v₂ →
        ∀ k (hk : k < uLen), v₂.2.1.getD k 0 < (uNFAs.get ⟨k, hk⟩).numStates := by
      intro _ _ h; induction h with
      | single hs =>
        intro k hk; obtain ⟨_, _, _, _, _, _, _, _, hup, _⟩ := hs; exact (hup k hk).2.1
      | cons _ _ ih => exact ih
    exact fun k hk => lt_of_lt_of_le (hcr_u _ _ hcr k hk) (hQu _ (List.get_mem _ _))
  have hdEnd_lt : ∀ k (hk : k < dLen), dEnd.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates := by
    have hcr_d : ∀ v₁ v₂, ChainReachPos T' s OList.toFinset uNFAs dNFAs v₁ v₂ →
        ∀ k (hk : k < dLen), v₂.2.2.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates := by
      intro _ _ h; induction h with
      | single hs =>
        intro k hk; obtain ⟨_, _, _, _, _, _, _, _, _, hdn⟩ := hs; exact (hdn k hk).2.1
      | cons _ _ ih => exact ih
    exact hcr_d _ _ hcr
  have hdEndB : ∀ k (hk : k < dLen), dEnd.getD k 0 < maxQ :=
    fun k hk => lt_of_lt_of_le (hdEnd_lt k hk) (hQd _ (List.get_mem _ _))
  have hc2 := hmkCode idx₂ uBot dEnd h2M huB hdEnd_len huBotB hdEndB
  refine ⟨idx₂, h2M, hdec2, ?_⟩
  unfold chainEdgeCheckB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨_, hc2.1, hrch2, ⟨hc2.2.1, fun k hk => ?_⟩, fun k hk => ?_⟩
  · rw [hc2.2.2.1]; exact hc2.2.2.2.2.1 k hk
  · rw [hc2.2.2.2.1, hc2.2.2.2.2.2 k hk]
    have hA : dNFAs.getD k ⟨2, []⟩ = dNFAs.get ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; rfl
    have hdl_k : dDLs.getD k [] =
        downLoopB T' OList.length P (satInvTbl T') st roots (dNFAs.get ⟨k, hk⟩) := by
      simp [dDLs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
    rw [hA, hdl_k]
    exact (downLoopB_iff hwf hnodup hsO hnomO hPm hPn (hWFd _ (List.get_mem dNFAs ⟨k, hk⟩))
      idx₂ h2M _ (hdEnd_lt k hk) _ (hdB_lt k hk)).mpr (hdec2.symm ▸ hdDL k hk)

end Papers.arxiv_2203_09361
